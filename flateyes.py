#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""flateyes - minimal single-instance-per-display image viewer.

Designed for closed-network Linux hosts where only stock GNOME libraries
(GTK3, GdkPixbuf, PyGObject) are available.

Behaviour:
  * One viewer window per DISPLAY.  The first invocation opens the window;
    later invocations on the same DISPLAY hand the image path to the running
    window over a unix socket and exit immediately.
  * Different DISPLAY values get independent windows, so many user displays
    can be served at the same time.
  * --multi opts out of the single-instance behaviour: the process always
    opens its own independent window and never touches the instance socket.

Usage:
  DISPLAY=:1 flateyes.py /path/to/image.jpg
"""

import bisect
import colorsys
import errno
import glob
import hashlib
import io
import json
import math
import os
import re
import shutil
import signal
import socket
import struct
import sys
import tempfile
import threading
import time
import zlib
from concurrent.futures import ThreadPoolExecutor

APP = "flateyes"        # lowercase: socket names, cache dir, CLI messages
APP_TITLE = "FlatEyes"  # display name
VERSION = "1.37.2"

# GTK modules are imported lazily (only when this process becomes the window
# owner) so the frequent "forward and exit" path stays fast.
Gtk = Gdk = GdkPixbuf = GLib = Pango = None


# ---------------------------------------------------------------------------
# LANG=C
# ---------------------------------------------------------------------------

# Python before 3.7 takes LANG=C for ASCII, and that is settled when it
# starts: Korean arguments and file names become lone surrogates.  They
# still open files and can be sent to a running instance byte for byte,
# but GTK does not take them.
ASCII_ONLY = __name__ == "__main__" \
    and sys.getfilesystemencoding() == "ascii"


def restart_in_utf8():
    """Before GTK comes in: if python is ASCII_ONLY, run this command
    again in the place of this process, with LC_CTYPE set to a UTF-8
    locale, as newer versions do on their own (PEP 538).  Returns when
    there is no need, and also when the host has no such locale: ASCII
    names work all the same."""
    if not ASCII_ONLY or "FLATEYES_RESTARTED" in os.environ:
        return
    import locale
    from subprocess import _args_from_interpreter_flags
    # The rest stays "C": with a locale the host lacks anywhere in it
    # setlocale(LC_ALL, "") fails, and python 3.6 reads argv in ASCII.
    env = {key: value for key, value in os.environ.items()
           if not key.startswith("LC_")}
    env.update(LANG="C", FLATEYES_RESTARTED="1")
    for name in ("en_US.UTF-8", "C.UTF-8", "ko_KR.UTF-8"):
        try:
            locale.setlocale(locale.LC_CTYPE, name)
            env["LC_CTYPE"] = name
            # python finds sys.executable by argv[0], which a launcher
            # may have set to anything ("exec -a")
            python = os.readlink("/proc/self/exe")
            if os.path.realpath(sys.executable or "") == python:
                python = sys.executable
            os.execve(python, [python] + _args_from_interpreter_flags()
                      + sys.argv, env)
        except (locale.Error, OSError):
            continue
    sys.stderr.write("%s: no en_US.UTF-8, C.UTF-8 or ko_KR.UTF-8 locale "
                     "here: Korean file names and texts will fail (set LC_ALL "
                     "to another UTF-8 locale, see locale -a)\n" % APP)


def read_stdin():
    """The text on stdin; bytes that are none raise a ValueError.  If
    python is ASCII_ONLY it is read as UTF-8, and stdin is left as it
    was for restart_in_utf8()."""
    data = sys.stdin.buffer.read()
    if not ASCII_ONLY:
        return data.decode(sys.stdin.encoding)
    with tempfile.TemporaryFile() as again:
        again.write(data)
        again.seek(0)
        os.dup2(again.fileno(), 0)
    return data.decode("utf-8")


# ---------------------------------------------------------------------------
# single-instance plumbing
# ---------------------------------------------------------------------------

def normalize_display(display):
    """':1.0' and ':1' are the same X display; drop the screen suffix."""
    display = display.strip()
    host, _, num = display.rpartition(":")
    if "." in num:
        num = num.split(".", 1)[0]
    return "%s:%s" % (host, num)


def socket_address(display):
    key = "%s-%d-%s" % (APP, os.getuid(), normalize_display(display))
    if sys.platform.startswith("linux"):
        # Abstract namespace: no socket file on disk, vanishes with the
        # process, so stale sockets are impossible.
        return "\0" + key
    base = os.environ.get("XDG_RUNTIME_DIR") or tempfile.gettempdir()
    path = os.path.join(base, key.replace("/", "_") + ".sock")
    if len(path.encode("utf-8")) > 96:
        # sun_path holds ~104 bytes on macOS/BSD, and launchd-style
        # DISPLAY values ("/var/run/.../org.xquartz:0") blow past it;
        # fall back to a digest of the key, still deterministic per
        # (uid, DISPLAY) so forwarders find the owner.
        digest = hashlib.sha1(key.encode("utf-8")).hexdigest()[:16]
        path = os.path.join(base, "%s-%d-%s.sock"
                            % (APP, os.getuid(), digest))
    return path


def try_forward(addr, request):
    """Hand the request line ("image[\\tlegend]") to a running instance.

    Returns an exit code if an instance handled (or failed to handle) the
    request, or None when no instance is listening.
    """
    sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    sock.settimeout(5.0)
    try:
        sock.connect(addr)
    except OSError:
        sock.close()
        return None
    try:
        sock.sendall(request.encode("utf-8", "surrogateescape") + b"\n")
        reply = b""
        while b"\n" not in reply and len(reply) < 65536:
            chunk = sock.recv(4096)
            if not chunk:
                break
            reply += chunk
    except OSError:
        sys.stderr.write("%s: existing instance did not respond\n" % APP)
        return 1
    finally:
        sock.close()
    text = reply.decode("utf-8", "replace").strip()
    if text.startswith("OK"):
        return 0
    sys.stderr.write("%s\n" % (text or "%s: empty reply from existing instance" % APP))
    return 1


def try_bind(addr):
    """Become the instance owner.  Returns a listening socket or None if
    another process owns (or just grabbed) the address."""
    for _ in range(2):
        sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        try:
            sock.bind(addr)
            sock.listen(8)
            return sock
        except OSError as exc:
            sock.close()
            if exc.errno != errno.EADDRINUSE:
                raise
            if addr.startswith("\0"):
                return None
            # Filesystem socket: unlink only if nothing is listening there,
            # otherwise we would steal a live instance's socket.
            probe = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
            probe.settimeout(1.0)
            try:
                probe.connect(addr)
            except OSError:
                pass  # dead leftover; safe to remove
            else:
                return None
            finally:
                probe.close()
            try:
                os.unlink(addr)
            except OSError:
                return None
    return None


# ---------------------------------------------------------------------------
# stack manifest (mip-map style multi-magnification sets)
# ---------------------------------------------------------------------------

def parse_stack_file(path):
    """Parse a stack manifest: one key=value per line, "#" comments.

      unit=um            optional, ruler unit for the whole stack
      level=IMAGE_PATH   starts a level (path relative to the manifest)
      ppu=N              required per level: pixels per unit
      center=X,Y         optional per level: center offset in units,
                         to correct slightly misaligned captures

    Returns (levels, unit, error); levels sorted by ascending ppu.
    """
    try:
        with open(path, "r", encoding="utf-8") as handle:
            lines = handle.read().splitlines()
    except (OSError, UnicodeDecodeError) as exc:
        return None, None, "ERR %s: %s" % (path, exc)
    base_dir = os.path.dirname(os.path.abspath(path))
    unit = None
    levels = []
    for number, raw in enumerate(lines, 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        key, sep, value = line.partition("=")
        key, value = key.strip(), value.strip()
        if not sep or not value:
            return None, None, "ERR %s:%d: expected key=value" % (path, number)
        if key == "unit":
            unit = value
        elif key == "level":
            if not os.path.isabs(value):
                value = os.path.normpath(os.path.join(base_dir, value))
            levels.append({"path": value, "ppu": None, "center": (0.0, 0.0)})
        elif key == "ppu":
            if not levels:
                return None, None, "ERR %s:%d: ppu before any level" \
                    % (path, number)
            try:
                ppu = float(value)
            except ValueError:
                ppu = 0
            if ppu <= 0:
                return None, None, "ERR %s:%d: bad ppu: %s" \
                    % (path, number, value)
            levels[-1]["ppu"] = ppu
        elif key == "center":
            if not levels:
                return None, None, "ERR %s:%d: center before any level" \
                    % (path, number)
            try:
                x, y = [float(v) for v in value.split(",")]
            except ValueError:
                return None, None, "ERR %s:%d: bad center: %s" \
                    % (path, number, value)
            levels[-1]["center"] = (x, y)
        # unknown keys are ignored for forward compatibility
    if not levels:
        return None, None, "ERR %s: no levels" % path
    for level in levels:
        if level["ppu"] is None:
            return None, None, "ERR %s: missing ppu for %s" \
                % (path, level["path"])
        if not os.path.isfile(level["path"]):
            return None, None, "ERR no such file: %s" % level["path"]
    levels.sort(key=lambda level: level["ppu"])
    return levels, unit, None


LEGEND_BOX_STYLES = {"solid": "solid", "none": "none", "outline": "none",
                     "empty": "none", "clear": "none", "hatch": "hatch",
                     "cross": "cross", "crosshatch": "cross", "dots": "dots",
                     "dotted": "dots"}
LEGEND_LINE_STYLES = {"solid": "solid", "dash": "dashed", "dashed": "dashed",
                      "dot": "dotted", "dotted": "dotted"}

# floe fill patterns BY NAME (copy of floe's fillpatterns.def:
# 16 u16 rows as 64 hex chars, MSB = leftmost pixel). A box legend
# entry can name one of these instead of carrying a pat:HEX64
# bitmap; keep the table in sync with floe when the .def re-bases.
# solid/clear resolve through LEGEND_BOX_STYLES first.
FILL_PATTERNS = {
    "diagonal_right_wide":
        "0101020204040808101020204040808001010202040408081010202040408080",
    "diagonal_1":
        "1111222244448888111122224444888811112222444488881111222244448888",
    "diagonal_left_wide":
        "8080404020201010080804040202010180804040202010100808040402020101",
    "diagonal_2":
        "8888444422221111888844442222111188884444222211118888444422221111",
    "carets":
        "0000100028004400004400280010000000001000280044000044002800100000",
    "light_speckle":
        "8888000022220000888800002222000088880000222200008888000022220000",
    "speckle":
        "aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555",
    "alt_light_speckle":
        "2222555588885555222255558888555522225555888855552222555588885555",
    "alt_speckle":
        "5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa",
    "triangle_small":
        "00000000100038007c000000000000000000000000100038007c000000000000",
    "wave_small":
        "8888444422224444888844442222444488884444222244448888444422224444",
    "wave":
        "0808101020204040808040402020101008081010202040408080404020201010",
    "right_slope":
        "0003000c003000c003000c003000c0000003000c003000c003000c003000c000",
    "left_slope":
        "c00030000c00030000c00030000c0003c00030000c00030000c00030000c0003",
    "plus":
        "20002000f800200020000000000000000020002000f800200020000000000000",
    "brick":
        "ffff8000800080008000800080008000ffff0080008000800080008000800080",
    "circles":
        "10041004100408080808063001c00000000000000000000001c0063008080808",
    "carpet_1":
        "4444222211112282444488281111228244448828101128224444828811118888",
    "solid":
        "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
    "clear":
        "0000000000000000000000000000000000000000000000000000000000000000",
}


def fill_pattern_token(value):
    """A polygon-fill pattern token: a FILL_PATTERNS name (speckle,
    brick, ...) or a literal pat:HEX64 bitmap.  Returns the canonical
    lowercase token; raises ValueError on anything else."""
    tok = str(value).strip().lower()
    if tok in FILL_PATTERNS:
        return tok
    if tok.startswith("pat:"):
        hexs = tok[4:]
        if len(hexs) == 64 and all(c in "0123456789abcdef"
                                   for c in hexs):
            return tok
    raise ValueError("bad fill pattern: %s (use a floe fill name or "
                     "pat:HEX64)" % value)


def parse_legend_entry(line):
    """One "kind COLOR [STYLE] LABEL..." legend definition line — the
    text legend file format and the legend= metadata value alike.
    Returns (entry, error); whitespace-splitting keeps labels free of
    tabs/newlines, which the request protocol and chunk format need.
    """
    parts = line.split()
    kind = parts[0].lower() if parts else ""
    if kind not in ("box", "line"):
        return None, "expected box or line, got: %s" % (parts[0] if parts
                                                        else "nothing")
    if len(parts) < 2:
        return None, "missing color"
    try:
        color = Viewer.option_color(parts[1])
    except ValueError as exc:
        return None, str(exc)
    styles = LEGEND_BOX_STYLES if kind == "box" else LEGEND_LINE_STYLES
    style = "solid"
    rest = parts[2:]
    if kind == "box" and rest and rest[0].lower().startswith("pat:"):
        # floe fill-pattern swatch: 16x16 bitmap as 16 u16 rows,
        # 4 hex chars each, MSB = leftmost pixel (the
        # fillpatterns.def convention)
        hexs = rest[0][4:].lower()
        if len(hexs) != 64 or any(c not in "0123456789abcdef"
                                  for c in hexs):
            return None, ("bad pat: style (need 64 hex chars = "
                          "16x16 bitmap, MSB left)")
        style = "pat:" + hexs
        rest = rest[1:]
    elif rest and rest[0].lower() in styles:
        style = styles[rest[0].lower()]
        rest = rest[1:]
    elif kind == "box" and rest and rest[0].lower() in FILL_PATTERNS:
        # floe fill pattern BY NAME (speckle, brick, ...): the name
        # itself is the style; the bitmap comes from FILL_PATTERNS
        style = rest[0].lower()
        rest = rest[1:]
    if not rest:
        return None, "missing label"
    return {"kind": kind, "color": color, "style": style,
            "label": " ".join(rest)}, None


def serialize_legend_entry(entry):
    """Canonical definition line: the style always explicit, so a label
    that starts with a style word survives the round trip."""
    return "%s %s %s %s" % (entry["kind"], entry["color"],
                            entry["style"], entry["label"])


def parse_legend_text(text, origin):
    """Parse a text legend definition: one entry per line, "#" comments.

      box COLOR [STYLE] LABEL...     STYLE: solid (default), none
                                     (outline only), hatch, cross, dots,
                                     a floe fill-pattern NAME (speckle,
                                     brick, ... - FILL_PATTERNS), or
                                     pat:HEX64 (literal 16x16 bitmap,
                                     16 u16 rows, MSB = leftmost pixel)
      line COLOR [STYLE] LABEL...    STYLE: solid (default), dashed,
                                     dotted

    COLOR is a palette name or #RRGGBB.  The label runs to the end of
    the line (spaces allowed); a label starting with a style word needs
    an explicit STYLE before it.  Returns (entries, error); origin
    names the source in error messages.
    """
    entries = []
    for number, raw in enumerate(text.splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        entry, error = parse_legend_entry(line)
        if error:
            return None, "ERR %s:%d: %s" % (origin, number, error)
        entries.append(entry)
    if not entries:
        return None, "ERR %s: empty legend" % origin
    return entries, None


def parse_legend_file(path):
    try:
        with open(path, "r", encoding="utf-8") as handle:
            return parse_legend_text(handle.read(), path)
    except (OSError, UnicodeDecodeError) as exc:
        return None, "ERR %s: %s" % (path, exc)


def layer_legend_rows(base_path, entries, manifest=None):
    """Map absolute PNG paths to zero-based rows in a floe2 text legend.
    The manifest lists planes top first, the viewer stacks bottom first,
    and the legend has its own order. Only trust a complete match with
    the displayed legend, which the user may have replaced with -l."""
    if not entries:
        return {}
    folder = os.path.dirname(os.path.abspath(base_path))
    if manifest is None:  # explicit comparison, including legacy view.sh
        path = os.path.join(folder, "layers.json")
        try:
            if not os.path.isfile(path) or os.path.getsize(path) > (128 << 20):
                return {}
            with open(path, "r", encoding="utf-8") as handle:
                manifest = json.load(handle)
        except (OSError, ValueError, RecursionError):
            return {}
    if not isinstance(manifest, dict) \
            or manifest.get("format") != "floe2-layer-pngs-1" \
            or manifest.get("order") != "top-first":
        return {}
    planes = manifest.get("layers")
    if not isinstance(planes, list) or len(planes) != len(entries):
        return {}
    rows = {}
    seen = set()
    for plane in planes:
        if not isinstance(plane, dict):
            return {}
        name = plane.get("file")
        row = plane.get("legend_index")
        line = plane.get("legend")
        if not isinstance(name, str) or os.path.basename(name) != name \
                or not name.endswith(".png"):
            return {}
        filename = os.path.join(folder, name)
        if type(row) is not int or not 0 <= row < len(entries) \
                or row in seen or filename in rows:
            return {}
        if not isinstance(line, str) \
                or parse_legend_entry(line)[0] != entries[row]:
            return {}
        rows[filename] = row
        seen.add(row)
    return rows


# ---------------------------------------------------------------------------
# built-in dubeolsik hangul composer
# ---------------------------------------------------------------------------

class HangulComposer(object):
    """Composes hangul syllables from dubeolsik key strokes.

    The closed-network hosts usually run the viewer through sudo/setsid
    launchers without an input method connection, so GTK entries cannot
    compose hangul on their own.  This is a minimal stand-in: feed() takes
    one compatibility jamo and returns (committed, preedit) where
    committed is finalized text and preedit is the syllable still being
    composed (always the trailing characters of the entry).
    """

    KEYMAP = {
        "q": "ㅂ", "w": "ㅈ", "e": "ㄷ", "r": "ㄱ", "t": "ㅅ",
        "y": "ㅛ", "u": "ㅕ", "i": "ㅑ", "o": "ㅐ", "p": "ㅔ",
        "a": "ㅁ", "s": "ㄴ", "d": "ㅇ", "f": "ㄹ", "g": "ㅎ",
        "h": "ㅗ", "j": "ㅓ", "k": "ㅏ", "l": "ㅣ",
        "z": "ㅋ", "x": "ㅌ", "c": "ㅊ", "v": "ㅍ", "b": "ㅠ",
        "n": "ㅜ", "m": "ㅡ",
        "Q": "ㅃ", "W": "ㅉ", "E": "ㄸ", "R": "ㄲ", "T": "ㅆ",
        "O": "ㅒ", "P": "ㅖ",
    }
    CONSONANTS = set("ㄱㄲㄴㄷㄸㄹㅁㅂㅃㅅㅆㅇㅈㅉㅊㅋㅌㅍㅎ")
    LEADS = "ㄱㄲㄴㄷㄸㄹㅁㅂㅃㅅㅆㅇㅈㅉㅊㅋㅌㅍㅎ"
    VOWEL_ORDER = "ㅏㅐㅑㅒㅓㅔㅕㅖㅗㅘㅙㅚㅛㅜㅝㅞㅟㅠㅡㅢㅣ"
    TAIL_ORDER = "ㄱㄲㄳㄴㄵㄶㄷㄹㄺㄻㄼㄽㄾㄿㅀㅁㅂㅄㅅㅆㅇㅈㅊㅋㅌㅍㅎ"
    VOWEL_COMBO = {("ㅗ", "ㅏ"): "ㅘ", ("ㅗ", "ㅐ"): "ㅙ", ("ㅗ", "ㅣ"): "ㅚ",
                   ("ㅜ", "ㅓ"): "ㅝ", ("ㅜ", "ㅔ"): "ㅞ", ("ㅜ", "ㅣ"): "ㅟ",
                   ("ㅡ", "ㅣ"): "ㅢ"}
    TAIL_COMBO = {("ㄱ", "ㅅ"): "ㄳ", ("ㄴ", "ㅈ"): "ㄵ", ("ㄴ", "ㅎ"): "ㄶ",
                  ("ㄹ", "ㄱ"): "ㄺ", ("ㄹ", "ㅁ"): "ㄻ", ("ㄹ", "ㅂ"): "ㄼ",
                  ("ㄹ", "ㅅ"): "ㄽ", ("ㄹ", "ㅌ"): "ㄾ", ("ㄹ", "ㅍ"): "ㄿ",
                  ("ㄹ", "ㅎ"): "ㅀ", ("ㅂ", "ㅅ"): "ㅄ"}
    TAIL_SPLIT = dict((v, k) for k, v in TAIL_COMBO.items())
    VOWEL_SPLIT = dict((v, k[0]) for k, v in VOWEL_COMBO.items())

    def __init__(self):
        self.reset()

    def reset(self):
        self.lead = self.vowel = self.tail = ""

    def pending(self):
        return bool(self.lead or self.vowel)

    def preedit(self):
        if not self.vowel:
            return self.lead
        if not self.lead:
            return self.vowel
        code = 0xAC00 + (self.LEADS.index(self.lead) * 21
                         + self.VOWEL_ORDER.index(self.vowel)) * 28
        if self.tail:
            code += self.TAIL_ORDER.index(self.tail) + 1
        return chr(code)

    def feed(self, jamo):
        if jamo in self.CONSONANTS:
            if not self.lead and not self.vowel:
                self.lead = jamo
                return "", self.preedit()
            if self.lead and not self.vowel:
                out = self.preedit()      # lone consonant: emit as jamo
                self.lead = jamo
                return out, self.preedit()
            if self.lead and not self.tail and jamo in self.TAIL_ORDER:
                self.tail = jamo
                return "", self.preedit()
            if self.tail:
                combo = self.TAIL_COMBO.get((self.tail, jamo))
                if combo:
                    self.tail = combo
                    return "", self.preedit()
            out = self.preedit()
            self.lead, self.vowel, self.tail = jamo, "", ""
            return out, self.preedit()
        # vowel
        if self.tail:
            # the (last part of the) tail becomes the next syllable's lead
            keep, move = self.TAIL_SPLIT.get(self.tail, ("", self.tail))
            self.tail = keep
            out = self.preedit()
            self.lead, self.vowel, self.tail = move, jamo, ""
            return out, self.preedit()
        if self.vowel:
            combo = self.VOWEL_COMBO.get((self.vowel, jamo))
            if combo:
                self.vowel = combo
                return "", self.preedit()
            out = self.preedit()
            self.lead, self.vowel, self.tail = "", jamo, ""
            return out, self.preedit()
        self.vowel = jamo
        return "", self.preedit()

    def backspace(self):
        """Removes one component; returns the remaining preedit text."""
        if self.tail:
            self.tail = self.TAIL_SPLIT.get(self.tail, ("", ""))[0]
        elif self.vowel:
            self.vowel = self.VOWEL_SPLIT.get(self.vowel, "")
        else:
            self.lead = ""
        return self.preedit()


class TextViewEditable(object):
    """Entry-like facade over a Gtk.TextView for the hangul composer."""

    def __init__(self, view):
        self.view = view
        self.buffer = view.get_buffer()

    def get_text(self):
        return self.buffer.get_text(self.buffer.get_start_iter(),
                                    self.buffer.get_end_iter(), True)

    def set_text(self, text):
        self.buffer.set_text(text)

    def get_position(self):
        return self.buffer.get_property("cursor-position")

    def set_position(self, position):
        if position < 0:
            where = self.buffer.get_end_iter()
        else:
            where = self.buffer.get_iter_at_offset(position)
        self.buffer.place_cursor(where)

    def delete_selection(self):
        self.buffer.delete_selection(True, True)

    def replace_span(self, anchor, old_len, new):
        """Swap just the preedit span, keeping the cursor onscreen.
        Rewriting the whole buffer (set_text) empties it for a moment,
        which collapses the scroll position to the top on multi-line
        content — and a programmatic place_cursor never scrolls back."""
        self.buffer.delete(self.buffer.get_iter_at_offset(anchor),
                           self.buffer.get_iter_at_offset(anchor + old_len))
        self.buffer.insert(self.buffer.get_iter_at_offset(anchor), new)
        self.buffer.place_cursor(
            self.buffer.get_iter_at_offset(anchor + len(new)))
        self.view.scroll_mark_onscreen(self.buffer.get_insert())


# ---------------------------------------------------------------------------
# viewer window (GTK)
# ---------------------------------------------------------------------------

def import_gtk():
    global Gtk, Gdk, GdkPixbuf, GLib, Pango
    try:
        import gi
        import warnings
        # The viewer's stderr is not a dev console: PyGObject's
        # deprecation nags (which names they cover varies wildly by
        # GLib/PyGObject version, and some fire inside PyGObject's own
        # import) stay silent.  Real errors and other warnings still
        # show.
        warnings.simplefilter("ignore", getattr(
            gi, "PyGIDeprecationWarning", DeprecationWarning))
        gi.require_version("Gtk", "3.0")
        gi.require_version("GdkPixbuf", "2.0")
        from gi.repository import Gtk as _Gtk, Gdk as _Gdk, \
            GdkPixbuf as _GdkPixbuf, GLib as _GLib, Pango as _Pango
    except (ImportError, ValueError) as exc:
        sys.stderr.write(
            "%s: PyGObject/GTK3 is required to open a window (%s)\n"
            "  verify with: python3 -c 'import gi; gi.require_version(\"Gtk\", \"3.0\")'\n"
            % (APP, exc))
        sys.exit(3)
    Gtk, Gdk, GdkPixbuf, GLib, Pango = _Gtk, _Gdk, _GdkPixbuf, _GLib, _Pango
    # PyGObject already ran gtk_init_check() while importing; when it
    # failed (DISPLAY set but the X server unreachable: dead or restarted
    # session, xauth mismatch, ...) the first widget would raise a
    # RuntimeError traceback, so report it cleanly here instead.
    ok = Gtk.init_check(sys.argv)  # GTK3 returns (bool, argv)
    if isinstance(ok, tuple):
        ok = ok[0]
    if not ok:
        sys.stderr.write(
            "%s: cannot open display %s (X session not reachable)\n"
            % (APP, os.environ.get("DISPLAY", "")))
        sys.exit(3)


def workarea_size():
    try:
        display = Gdk.Display.get_default()
        monitor = display.get_primary_monitor() or display.get_monitor(0)
        area = monitor.get_workarea()
        return area.width, area.height
    except AttributeError:  # GTK < 3.22
        screen = Gdk.Screen.get_default()
        return screen.get_width(), screen.get_height()


_image_extensions = None


def image_extensions():
    """Lowercase filename extensions GdkPixbuf can decode."""
    global _image_extensions
    if _image_extensions is None:
        _image_extensions = set()
        for fmt in GdkPixbuf.Pixbuf.get_formats():
            _image_extensions.update(fmt.get_extensions())
    return _image_extensions


def px_round(value):
    """Nearest whole pixel, halves up.  Python's round() sends halves to
    the even neighbour, so a shape at x.5 landed 1 px differently on the
    picture whenever the picture itself moved by an odd number of screen
    pixels (re-centered in a 1 px wider window).  This one shifts with
    any whole-pixel move; fe_embed's _px_round mirrors it."""
    return int(math.floor(value + 0.5))


def natural_key(name):
    # "img2" sorts before "img10": with a capture group re.split alternates
    # text and digit parts, so items at the same position share a type.
    return [int(part) if part.isdigit() else part
            for part in re.split(r"(\d+)", name.lower())]


# ---------------------------------------------------------------------------
# png metadata embedding (Ctrl+S)
#
# For PNGs the .fe metadata lives inside the image itself, as an iTXt chunk
# (UTF-8, keyword "flateyes") before IEND, written only on an explicit
# Ctrl+S — no sidecar.  Decoders must skip unknown ancillary chunks, so the
# file stays a plain PNG everywhere else, but a copy carries its annotations
# along.  Other formats have no such slot; Ctrl+S writes their .fe sidecar
# instead (nothing autosaves either way).
# ---------------------------------------------------------------------------

PNG_SIGNATURE = b"\x89PNG\r\n\x1a\n"
PNG_META_KEYWORD = b"flateyes"
LAYER_HEADER = b"floe2.layers\0\0\0\0\0"


def is_png_file(path):
    try:
        with open(path, "rb") as handle:
            return handle.read(8) == PNG_SIGNATURE
    except OSError:
        return False


def parse_itxt(body):
    """Text of a flateyes iTXt chunk body; None when it is not ours."""
    if not body.startswith(PNG_META_KEYWORD + b"\x00") \
            or len(body) < len(PNG_META_KEYWORD) + 3:
        return None
    rest = body[len(PNG_META_KEYWORD) + 1:]
    compressed = rest[0] == 1   # rest[1] is the compression method
    rest = rest[2:]
    for _ in range(2):          # language tag, translated keyword
        _, sep, rest = rest.partition(b"\x00")
        if not sep:
            return None
    try:
        if compressed:
            rest = zlib.decompress(rest)
        return rest.decode("utf-8")
    except (zlib.error, UnicodeDecodeError):
        return None


def read_png_metadata(path, layers=False):
    """Read the annotations or the separate layer list. Seek over image
    data and other keywords, including after Ctrl+S reorders the chunks."""
    prefix = LAYER_HEADER if layers else PNG_META_KEYWORD + b"\0"
    try:
        with open(path, "rb") as handle:
            if handle.read(8) != PNG_SIGNATURE:
                return None
            while True:
                head = handle.read(8)
                if len(head) < 8:
                    return None
                length, ctype = struct.unpack(">I4s", head)
                if ctype == b"IEND":
                    return None
                if ctype == b"iTXt" and length >= len(prefix):
                    if handle.read(len(prefix)) != prefix:
                        handle.seek(length - len(prefix) + 4, 1)
                        continue
                    if layers and length > (128 << 20) + len(prefix):
                        return None
                    body = prefix + handle.read(length - len(prefix))
                    if len(body) < length:
                        return None
                    if layers:
                        crc = zlib.crc32(body, zlib.crc32(ctype))
                        if handle.read(4) != struct.pack(">I", crc):
                            return None
                        return body[len(prefix):].decode("utf-8")
                    text = parse_itxt(body)
                    if text is not None:
                        return text
                    handle.seek(4, 1)           # CRC
                else:
                    handle.seek(length + 4, 1)  # data + CRC
    except (OSError, UnicodeDecodeError):
        return None


def capture_planes(path, width, height):
    """An embedded floe2 manifest and bottom-first specs, or (None, None).
    The only files a PNG can name are generated peers inside PATH.layers.
    Validate the whole set before changing modes. A mismatched export
    must never replace a good composite with a partial comparison."""
    folder = os.path.abspath(path) + ".layers"
    if not os.path.isdir(folder) or os.path.islink(folder):
        return None, None
    text = read_png_metadata(path, layers=True)
    if text is None:
        return None, None
    try:
        manifest = json.loads(text)
    except (ValueError, RecursionError):
        return None, None
    if not isinstance(manifest, dict) \
            or manifest.get("format") != "floe2-layer-pngs-1" \
            or manifest.get("order") != "top-first":
        return None, None
    planes = manifest.get("layers")
    if not isinstance(planes, list) or not planes:
        return None, None
    specs = []
    for rank, plane in enumerate(planes, 1):
        if not isinstance(plane, dict):
            raise ValueError("invalid layer entry")
        fields = [plane.get(k) for k in ("source", "layer", "datatype",
                                         "idat_crc32")]
        if any(type(v) is not int or not 0 <= v <= 0xffffffff for v in fields):
            raise ValueError("invalid layer entry")
        source, layer, datatype, crc = fields
        name = "%06d-s%d-%d_%d.png" % (rank, source, layer, datatype)
        if plane.get("file") != name:
            raise ValueError("invalid layer filename")
        part = os.path.join(folder, name)
        if not os.path.isfile(part) or os.path.islink(part):
            raise ValueError("missing layer " + name)
        # floe2 writes RGBA8 with one IDAT immediately after IHDR. The
        # checksum identifies its pixels even if annotations were edited.
        with open(part, "rb") as f:
            header = f.read(41)
            if len(header) != 41 or header[:16] != PNG_SIGNATURE + b"\0\0\0\rIHDR" \
                    or header[16:29] != struct.pack(">II5B", width, height, 8, 6, 0, 0, 0) \
                    or header[37:41] != b"IDAT":
                raise ValueError("wrong layer size or format " + name)
            f.seek(struct.unpack(">I", header[33:37])[0], 1)
            if f.read(4) != struct.pack(">I", crc):
                raise ValueError("layer changed " + name)
        specs.append({"path": part, "opacity": 100})
    specs.reverse()
    return manifest, specs


def merge_captures(inputs):
    """Expand main PNGs bottom first. Each capture has its own source
    numbers and legend order (deck titles can come before geometry)."""
    specs, entries = [], []
    size = scale = base = None
    sources = {}
    for group, item in enumerate(inputs):
        path = item["path"]
        with open(path, "rb") as handle:
            header = handle.read(24)
        if len(header) != 24 or header[:16] != PNG_SIGNATURE + b"\0\0\0\rIHDR":
            raise ValueError("%s: expected a main PNG from --layer-pngs" % path)
        dims = struct.unpack(">II", header[16:])
        if size is not None and size != dims:
            raise ValueError("%s: different pixel dimensions; use the same "
                             "--bbox and --px for all captures" % path)
        size = dims
        try:
            manifest, parts = capture_planes(path, *dims)
        except ValueError as exc:
            raise ValueError("%s: %s" % (path, exc)) from exc
        if not parts:
            raise ValueError("%s: need a nonempty --layer-pngs capture "
                             "and its .layers folder" % path)
        meta = Viewer.parse_metadata((read_png_metadata(path) or "").splitlines())
        if base is None:
            base = meta
        if meta["ppu"] is not None:
            unit = meta["unit"] or "um"
            if scale and (unit != scale[1] or not math.isclose(
                    meta["ppu"], scale[0], rel_tol=1e-8)):
                raise ValueError("%s: different scale; use the same --bbox "
                                 "and --px for all captures" % path)
            scale = (meta["ppu"], unit)
        if not layer_legend_rows(parts[0]["path"], meta["legend"], manifest):
            raise ValueError("%s: missing or mismatched layer legend" % path)
        for spec, plane in zip(parts, reversed(manifest["layers"])):
            key = (group, plane["source"])
            spec["plane"] = dict(
                plane, source=sources.setdefault(key, len(sources)),
                legend_index=len(entries) + plane["legend_index"])
            specs.append(spec)
        entries.extend(meta["legend"])
    return specs, entries, base, size


def png_chunk(kind, body):
    return (struct.pack(">I", len(body)) + kind + body
            + struct.pack(">I", zlib.crc32(body, zlib.crc32(kind))))


def write_png_metadata(path, text, layer_list=None):
    """Rewrite the PNG at path with our iTXt chunk inserted before IEND
    (a previous flateyes chunk is dropped; text=None just removes it).
    layer_list is for newly encoded composites only. Ordinary annotation
    saves preserve the layer list. The swap is atomic via os.replace,
    so an interrupted save never corrupts the original."""
    with open(path, "rb") as handle:
        blob = handle.read()
    if not blob.startswith(PNG_SIGNATURE):
        raise ValueError("not a PNG")
    out = [PNG_SIGNATURE]
    pos = len(PNG_SIGNATURE)
    done = False
    while pos + 8 <= len(blob):
        length, ctype = struct.unpack(">I4s", blob[pos:pos + 8])
        end = pos + 8 + length + 4
        if end > len(blob):
            raise ValueError("truncated PNG")
        if ctype == b"iTXt" \
                and parse_itxt(blob[pos + 8:end - 4]) is not None:
            pos = end   # drop the previous flateyes chunk
            continue
        if ctype == b"IEND":
            if text is not None:
                # keyword NUL, flag+method 0 (uncompressed), empty
                # language tag and translated keyword, then the text
                body = (PNG_META_KEYWORD + b"\x00\x00\x00\x00\x00"
                        + text.encode("utf-8"))
                out.append(png_chunk(b"iTXt", body))
            if layer_list is not None:
                out.append(png_chunk(b"iTXt", LAYER_HEADER + layer_list))
            out.append(blob[pos:])  # IEND and any trailing bytes verbatim
            done = True
            break
        out.append(blob[pos:end])
        pos = end
    if not done:
        raise ValueError("no IEND chunk")
    folder = os.path.dirname(os.path.abspath(path))
    fd, tmp = tempfile.mkstemp(prefix=".flateyes-", dir=folder)
    try:
        with os.fdopen(fd, "wb") as handle:
            handle.write(b"".join(out))
        os.chmod(tmp, os.stat(path).st_mode & 0o7777)
        os.replace(tmp, path)
    except OSError:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise


def metadata_paths(path):
    """Sidecar and cache candidates for an image's metadata (needs GLib)."""
    digest = hashlib.sha1(path.encode("utf-8")).hexdigest()
    return (path + ".fe",
            os.path.join(GLib.get_user_cache_dir(), "flateyes",
                         digest + ".fe"))


def saved_metadata(path, candidates):
    """An image's metadata lines as Ctrl+S left them, and whether they
    came from the PNG itself: for a PNG the embedded chunk is
    authoritative, otherwise (and for a PNG annotated by an older
    build) the first readable candidate file wins.  (None, False) when
    there is nothing."""
    if is_png_file(path):
        embedded = read_png_metadata(path)
        if embedded is not None:
            return embedded.splitlines(), True
    for meta_path in candidates:
        try:
            with open(meta_path, "r", encoding="utf-8") as handle:
                return handle.read().splitlines(), False
        except OSError:
            continue
    return None, False


# ---------------------------------------------------------------------------
# layer compositing: the viewer's comparison view and -c --composite
# ---------------------------------------------------------------------------

def import_pixbuf():
    """GdkPixbuf and GLib alone - all a --composite needs: no Gtk, so no
    X display either."""
    global GdkPixbuf, GLib
    try:
        import gi
        import warnings
        warnings.simplefilter("ignore", getattr(
            gi, "PyGIDeprecationWarning", DeprecationWarning))
        gi.require_version("GdkPixbuf", "2.0")
        from gi.repository import GdkPixbuf as _GdkPixbuf, GLib as _GLib
    except (ImportError, ValueError) as exc:
        sys.stderr.write("%s: PyGObject with GdkPixbuf is required (%s)\n"
                         % (APP, exc))
        sys.exit(3)
    GdkPixbuf, GLib = _GdkPixbuf, _GLib


def layer_layout(layers):
    """Each layer's top-left in base-image pixels - centered on the base
    (layer 1, rounded down to whole pixels) plus its own offset - and
    the bounds (x, y, w, h) of the canvas holding them all.  Hidden
    layers count too, so switching one off never resizes the view."""
    base = layers[0]["pixbuf"]
    base_w, base_h = base.get_width(), base.get_height()
    spots = [((base_w - layer["pixbuf"].get_width()) // 2
              + layer["offset"][0],
              (base_h - layer["pixbuf"].get_height()) // 2
              + layer["offset"][1]) for layer in layers]
    x0 = min(x for x, _ in spots)
    y0 = min(y for _, y in spots)
    x1 = max(x + layer["pixbuf"].get_width()
             for (x, _), layer in zip(spots, layers))
    y1 = max(y + layer["pixbuf"].get_height()
             for (_, y), layer in zip(spots, layers))
    return spots, (x0, y0, x1 - x0, y1 - y0)


def layer_center(layers, spots, bounds):
    """The canvas middle in base coordinates (pixels about the base's
    center): what the base's annotations shift by on the composite."""
    base = layers[0]["pixbuf"]
    bx, by, bw, bh = bounds
    return (bx + bw / 2.0 - spots[0][0] - base.get_width() / 2.0,
            by + bh / 2.0 - spots[0][1] - base.get_height() / 2.0)


def layer_image(layer):
    """The pixels a layer shows: recolored ones when it was given a
    color.  layer["pixbuf"] stays the file's own, for the diff."""
    tinted = layer.get("tinted")
    return layer["pixbuf"] if tinted is None else tinted


def paint_layer(dest, src, dx=0, dy=0, opacity=100):
    src.composite(dest, dx, dy, src.get_width(), src.get_height(),
                  dx, dy, 1.0, 1.0, GdkPixbuf.InterpType.NEAREST,
                  int(round(opacity * 255 / 100.0)))


# Under floe2 layer planes (transparent outside their shapes), on screen
# and in the composites saved from them, as a layout viewer shows them.
LAYER_BACKDROP = 0x000000FF


def compose_layers(layers, spots, bounds, backdrop=0x00000000):
    """The visible layers alpha-blended bottom up into a pixbuf of the
    bounds (GdkPixbuf's composite: C code, exact at 100%), or None when
    memory runs out.  Uncovered canvas gets the backdrop (0xRRGGBBAA):
    transparent by default, so the view's background shows there."""
    bx, by, bw, bh = bounds
    shown = [(layer, spot) for layer, spot in zip(layers, spots)
             if layer["visible"] and layer["opacity"] > 0]
    dest = None
    if shown:
        src, spot = layer_image(shown[0][0]), shown[0][1]
        if shown[0][0]["opacity"] >= 100 and not src.get_has_alpha() \
                and spot == (bx, by) \
                and (src.get_width(), src.get_height()) == (bw, bh):
            # An opaque bottom layer filling the canvas: start from its
            # pixels, no alpha channel to blend or draw.  Alone it is
            # the picture itself (nothing writes into it).
            shown = shown[1:]
            dest = src.copy() if shown else src
            if dest is None:
                return None
    if dest is None:
        dest = GdkPixbuf.Pixbuf.new(GdkPixbuf.Colorspace.RGB, True, 8,
                                    bw, bh)
        if dest is None:
            return None
        dest.fill(backdrop)
    for layer, (x, y) in shown:
        paint_layer(dest, layer_image(layer), x - bx, y - by,
                    layer["opacity"])
    return dest


def write_view_plane(path, layer, size, origin):
    """Save the actual pixels held by the window, including edits to
    position, opacity and color. capture_planes expects a single RGBA8
    IDAT."""
    width, height = size
    src = layer_image(layer)
    dx, dy = (v - start for v, start in zip(layer["offset"], origin))
    if dx or dy or layer["opacity"] != 100 or \
            (src.get_width(), src.get_height()) != size:
        canvas = GdkPixbuf.Pixbuf.new(GdkPixbuf.Colorspace.RGB, True, 8,
                                      width, height)
        canvas.fill(0)
        paint_layer(canvas, src, dx, dy, layer["opacity"])
        src = canvas
    stride = src.get_rowstride()
    pixels = memoryview(src.get_pixels())
    stream = zlib.compressobj()
    data = bytearray()
    for y in range(height):
        data.extend(stream.compress(b"\0"))
        data.extend(stream.compress(pixels[y * stride:y * stride + width * 4]))
    data.extend(stream.flush())
    with open(path, "wb") as out:
        out.write(PNG_SIGNATURE)
        out.write(png_chunk(b"IHDR", struct.pack(">II5B", width, height,
                                                  8, 6, 0, 0, 0)))
        out.write(png_chunk(b"IDAT", data))
        out.write(png_chunk(b"IEND", b""))
    return zlib.crc32(data, zlib.crc32(b"IDAT"))


def save_merged(path, layers, entries, metadata, size, composite=None,
                origin=(0, 0)):
    """Write a new, independently reopenable capture. In batch mode
    only the destination and one decoded plane need to fit in memory."""
    folder = path + ".layers"
    if os.path.lexists(path) or os.path.lexists(folder):
        raise ValueError("choose a new name: %s or its .layers folder exists"
                         % path)
    layers = [layer for layer in layers if layer.get("visible", True)
              and layer["opacity"] > 0]
    if not layers or any("plane" not in layer for layer in layers):
        raise ValueError("show at least one capture layer and hide any "
                         "extra comparison images before saving")
    # A removed or hidden plane loses its row. Never match on layer ID
    # or label: either can repeat across inputs.
    rows = sorted(layer["plane"]["legend_index"] for layer in layers)
    renumber = {row: i for i, row in enumerate(rows)}
    legend = [serialize_legend_entry(entries[row]) for row in rows]
    lines = [line for line in metadata if not line.startswith("legend=")]
    lines.extend("legend=" + line for line in legend)
    text = "# flateyes annotations\n" + "\n".join(lines) + "\n"
    batch = composite is None
    if batch:
        composite = GdkPixbuf.Pixbuf.new(GdkPixbuf.Colorspace.RGB, True, 8,
                                         *size)
        composite.fill(LAYER_BACKDROP)  # the viewer's Save Composite too
    with tempfile.TemporaryDirectory(prefix=".flateyes-",
                                     dir=os.path.dirname(path)) as tmp:
        main = os.path.join(tmp, "merged.png")
        parts = main + ".layers"
        os.mkdir(parts)
        planes = []
        for index, layer in enumerate(layers):
            p = layer["plane"]
            row = renumber[p["legend_index"]]
            name = "%06d-s%d-%d_%d.png" % (len(layers) - index, p["source"],
                                           p["layer"], p["datatype"])
            part = os.path.join(parts, name)
            if batch:
                # Decode the very copy we publish. Keep its original
                # single IDAT and check it against the input list below.
                shutil.copyfile(layer["path"], part)
                src = GdkPixbuf.Pixbuf.new_from_file(part)
                if (src.get_width(), src.get_height()) != size:
                    raise ValueError("layer size changed: " + layer["path"])
                paint_layer(composite, src)
                del src
                crc = p["idat_crc32"]
            else:
                crc = write_view_plane(part, layer, size, origin)
            planes.append(dict(file=name, source=p["source"], layer=p["layer"],
                               datatype=p["datatype"], idat_crc32=crc,
                               legend=legend[row], legend_index=row))
        manifest = dict(format="floe2-layer-pngs-1", order="top-first",
                        merged=True, layers=planes[::-1])
        encoded = json.dumps(manifest, ensure_ascii=False, indent=2).encode("utf-8")
        with open(os.path.join(parts, "layers.json"), "wb") as handle:
            handle.write(encoded)
        write_png_metadata(os.path.join(parts, planes[0]["file"]), text)
        composite.savev(main, "png", [], [])
        write_png_metadata(main, text, encoded)
        if not capture_planes(main, *size)[1]:
            raise ValueError("could not verify the merged capture")
        os.rename(parts, folder)
        try:
            os.link(main, path)  # publish last, never replace another file
        except OSError:
            os.rename(folder, parts)
            raise
    return len(layers)


# Layer color and emphasis (right-click on a linked legend entry, "v").
# Like the diff below: no numpy, so whole planes go through
# bytes.translate, slices and big integers.  A layer is one bit there, 8
# of them to a byte, so 8 emphasized layers draw as fast as one (~70 ms
# for 16 megapixels).

BRIGHT_LUMINANCE = 0.25   # relative; pure blue is 0.07, magenta 0.28
_INK_KINDS = bytes([0] + [2] * 254 + [1])   # alpha -> 1 opaque, 2 see-through


def split_rgb(color):
    """"#RRGGBB" -> (r, g, b)."""
    return tuple(int(color[i:i + 2], 16) for i in (1, 3, 5))


def brighter_color(color):
    """The same hue made to stand out on black: full brightness and more
    saturation, then as much white as a dark hue (blue, violet) needs to
    reach BRIGHT_LUMINANCE."""
    hue, sat, _ = colorsys.rgb_to_hsv(*[v / 255.0 for v in split_rgb(color)])
    if sat > 0.1:            # leave the grays gray
        sat = min(1.0, sat * 1.5)
    rgb = colorsys.hsv_to_rgb(hue, sat, 1.0)
    for step in range(21):
        mixed = [v + (1 - v) * step / 20.0 for v in rgb]
        linear = [v / 12.92 if v <= 0.04045 else ((v + 0.055) / 1.055) ** 2.4
                  for v in mixed]
        if 0.2126 * linear[0] + 0.7152 * linear[1] + 0.0722 * linear[2] \
                >= BRIGHT_LUMINANCE:
            break
    return "#%02X%02X%02X" % tuple(int(round(v * 255)) for v in mixed)


def recolor_pixbuf(src, old, new):
    """An RGBA copy of a one-color plane with old turned into new.  The
    alpha (so the shape and its fill pattern) stays; darker shades of
    old (smoothed label edges) become the same shades of new."""
    if not src.get_has_alpha():
        src = src.add_alpha(False, 0, 0, 0)
    width, height = src.get_width(), src.get_height()
    data = bytearray(src.get_pixels())   # RGBA rows carry no padding
    old, new = split_rgb(old), split_rgb(new)
    channel = max(range(3), key=lambda i: old[i])
    top = old[channel]
    shade = bytes(data[channel::4])
    if shade.count(0) == len(shade):
        top = 0              # not painted in old at all: flat new
    for i in range(3):
        data[i::4] = shade.translate(bytes(
            new[i] * min(v, top) // top if top else new[i]
            for v in range(256)))
    return GdkPixbuf.Pixbuf.new_from_bytes(
        GLib.Bytes.new(bytes(data)), GdkPixbuf.Colorspace.RGB, True, 8,
        width, height, width * 4)


def ink_planes(layers, spots, bounds):
    """Where which layer paints: [(plane, [(index, paints, hides)])],
    bottom first.  plane has a byte per composite pixel, paints = the bits
    of layers[index] in it, hides = the one of its opaque pixels, which
    cover what is below.  That is one bit for a floe2 plane, so 8 of them
    share a byte, and two for a picture with see-through pixels.  Only
    the places count: hidden layers are in it as well, so showing one
    reads nothing again."""
    bx, by, bw, bh = bounds
    planes, used = [], 8
    for index, (layer, (x, y)) in enumerate(zip(layers, spots)):
        image = layer["pixbuf"]      # a recolored one paints the same
        if (x, y) != (bx, by) or not image.get_has_alpha() or \
                (image.get_width(), image.get_height()) != (bw, bh):
            canvas = GdkPixbuf.Pixbuf.new(GdkPixbuf.Colorspace.RGB, True, 8,
                                          bw, bh)
            if canvas is None:
                raise MemoryError()
            canvas.fill(0)
            paint_layer(canvas, image, x - bx, y - by)
            image = canvas
        kinds = image.get_pixels()[3::4].translate(_INK_KINDS)
        paints = sum(kind for kind in (1, 2) if bytes([kind]) in kinds)
        if not paints:
            continue                 # an empty layer
        width = min(paints, 2)
        if used + width > 8:
            planes.append([0, []])
            used = 0
        planes[-1][0] |= int.from_bytes(kinds, "little") << used
        planes[-1][1].append((index, paints << used, (paints & 1) << used))
        used += width
    return [(ink.to_bytes(bw * bh, "little"), bits) for ink, bits in planes]


def seen_planes(layers, planes):
    """What emphasis_marks draws of ink_planes: [(plane, looks)], looks =
    (bits, color, opacity, px) of the emphasized layers, bottom first, and
    plane those bits alone, without the pixels that a layer above hides."""
    covers = [[(hides, layers[index].get("emphasis", 0))
               for index, _, hides in bits if layers[index]["visible"]
               and layers[index]["opacity"] >= 100] for _, bits in planes]
    seen = []
    for number, (plane, bits) in enumerate(planes):
        looks = [(paints, layer["paint"], layer["opacity"], layer["emphasis"])
                 for layer, paints in ((layers[index], paints)
                                       for index, paints, _ in bits)
                 if layer.get("emphasis") and layer["visible"]
                 and layer["opacity"] > 0]
        if not looks:
            continue
        wanted = sum(look[0] for look in looks)
        hiding = sum(hides for hides, _ in covers[number])
        # of the layers at a pixel: the topmost hiding one and those over it
        plane = plane.translate(bytes(
            value & wanted & -(1 << max((value & hiding).bit_length() - 1, 0))
            for value in range(256)))
        # A higher plane is drawn over this one: where its dots are as
        # large they hide these by themselves.
        largest = max(look[3] for look in looks)
        for above in range(number + 1, len(planes)):
            thin = sum(hides for hides, px in covers[above] if px < largest)
            if thin:
                hidden = planes[above][0].translate(bytes(
                    0xFF if value & thin else 0 for value in range(256)))
                kept = int.from_bytes(plane, "little")
                kept ^= kept & int.from_bytes(hidden, "little")
                plane = kept.to_bytes(len(plane), "little")
        seen.append((plane, looks))
    return seen


def style_layer(layer, entry, color=None, emphasis=None):
    """Give a floe2 layer another color ("#RRGGBB", "original" or
    "brighter"; entry = its legend entry, for the color it has) and / or
    an emphasis (0-3 screen px)."""
    own = entry["color"]
    if color is not None:
        color = {"original": own, "brighter": brighter_color(own)}.get(
            color, color)
        if color.upper() == own.upper():
            color = None
        layer["tinted"] = None if color is None else recolor_pixbuf(
            layer["pixbuf"], own, color)
        layer["color"] = color
    if emphasis is not None:
        layer["emphasis"] = emphasis
    layer["paint"] = layer.get("color") or own


def recolored_entries(layers, rows, entries):
    """The legend entries in the colors their layers show (rows: the
    legend row of each layer, or None)."""
    colors = dict((row, layer["color"]) for layer, row in zip(layers, rows)
                  if row is not None and layer.get("color"))
    return [dict(entry, color=colors[row]) if row in colors else entry
            for row, entry in enumerate(entries or [])]


def parse_layer_style(text):
    """--layer-style N=COLOR|PX[,...] -> (N, color, emphasis), None for
    what is not given.  Raises ValueError."""
    number, _, value = text.partition("=")
    if not number.strip().isdigit():
        raise ValueError("expected N=COLOR, N=PX or N=COLOR,PX, N = the"
                         " legend entry counted from the top; got: %s" % text)
    color = emphasis = None
    for part in value.split(","):
        part = part.strip().lower()
        px = part[:-2] if part.endswith("px") else part
        if px.isdigit():
            emphasis = int(px)
            if emphasis > Viewer.EMPHASIS_MAX:
                raise ValueError("emphasis is 0-%d px, got: %s"
                                 % (Viewer.EMPHASIS_MAX, part))
        elif part in ("original", "brighter"):
            color = part
        else:
            color = dict(Viewer.LAYER_COLORS).get(part)
            if color is None:
                try:
                    color = Viewer.option_color(part)
                except ValueError:
                    raise ValueError(
                        "bad color: %s (use original, brighter, %s or"
                        " #RRGGBB)" % (part, ", ".join(
                            name for name, _ in Viewer.LAYER_COLORS)))
    return int(number), color, emphasis


def parse_layer_order(text):
    """--layer-order N,N,... -> [N].  Raises ValueError."""
    numbers = [part.strip() for part in text.split(",")]
    if not all(number.isdigit() for number in numbers):
        raise ValueError("expected N,N,... from the bottom up, N = the"
                         " legend entry counted from the top; got: %s" % text)
    return [int(number) for number in numbers]


def apply_layer_options(layers, rows, entries, options):
    """Style the layers of a capture as --layer-style says and return
    them restacked as --layer-order says: the ones it names go on top,
    the last named topmost, over the others in their own order.  A layer
    goes by the number of its legend entry, 1 = the top one (rows = the
    legend row of each layer).  Numbers past the legend are skipped: one
    command line serves captures with different layers."""
    numbered = dict((row + 1, index) for index, row in enumerate(rows)
                    if row is not None)
    for number, color, emphasis in options["styles"]:
        if number in numbered:
            style_layer(layers[numbered[number]], entries[number - 1],
                        color, emphasis)
    top = [numbered.pop(number) for number in options["order"]
           if number in numbered]       # pop: named twice, it counts once
    return [layer for index, layer in enumerate(layers) if index not in top] \
        + [layers[index] for index in top]


def pool_spans(size, shown, start, count, grow):
    """The source pixels [a, b) behind each of count screen pixels from
    start on, along one axis drawn size -> shown pixels long.  Reduced,
    every source pixel belongs to the one screen pixel its middle falls
    on, so none is lost; enlarged (in whole steps) as NEAREST draws it.
    grow widens each dot by that many screen pixels."""
    if shown >= size:
        def edges(pos):
            return pos * size // shown, pos * size // shown + 1
    else:
        def edges(pos):
            return (-((shown - 2 * pos * size) // (2 * shown)),
                    -((shown - 2 * (pos + 1) * size) // (2 * shown)))
    before = grow // 2
    return [(edges(max(pos - before, 0))[0],
             edges(min(pos + grow - before, shown - 1))[1])
            for pos in range(start, start + count)]


def pool_rows(data, width, spans):
    """The rows a..b-1 of data OR-ed into one, for each span (a, b)."""
    out = []
    for a, b in spans:
        row = data[a * width:(a + 1) * width]
        if b - a > 1:
            bits = int.from_bytes(row, "little")
            for y in range(a + 1, b):
                bits |= int.from_bytes(data[y * width:(y + 1) * width],
                                       "little")
            row = bits.to_bytes(width, "little")
        out.append(row)
    return b"".join(out)


def pool_mask(mask, size, shown, area, grow):
    """The part area (x, y, w, h) of a byte plane of size drawn at shown
    pixels: a screen pixel has every bit of the plane's pixels that fall
    on it (smoothing would average a lone dot into the black around it)."""
    x, y, w, h = area
    cols = pool_spans(size[0], shown[0], x, w, grow)
    data = pool_rows(mask, size[0], pool_spans(size[1], shown[1], y, h, grow))
    left, right = cols[0][0], cols[-1][1]
    # the same over the columns: transpose, pool the rows, transpose back
    data = b"".join([data[c::size[0]] for c in range(left, right)])
    data = pool_rows(data, h, [(a - left, b - left) for a, b in cols])
    return b"".join([data[row::h] for row in range(h)])


def mark_pixbuf(pooled, width, height, looks):
    """A pooled plane as pixels, each in the color of the topmost layer of
    looks ((bits, color, opacity), bottom first) it has; clear elsewhere."""
    colors = [(0, 0, 0, 0)] * 256
    for bits, color, opacity in looks:
        rgba = split_rgb(color) + (int(round(opacity * 255 / 100.0)),)
        colors = [rgba if value & bits else below
                  for value, below in enumerate(colors)]
    data = bytearray(4 * width * height)
    for i in range(4):
        data[i::4] = pooled.translate(bytes(rgba[i] for rgba in colors))
    return GdkPixbuf.Pixbuf.new_from_bytes(   # bytes: see diff_layers
        GLib.Bytes.new(bytes(data)), GdkPixbuf.Colorspace.RGB, True, 8,
        width, height, width * 4)


def emphasis_marks(seen, size, shown, area):
    """The pixbufs to paint, in this order, over the part area (x, y, w,
    h) of a composite of size drawn at shown (w, h) pixels: the pixels of
    the emphasized layers (seen_planes), each at least that layer's 1-3
    screen pixels large and in its full color.  Reduced to fit, a lone
    pixel of a 4000 px image averages down to 1/25 of its brightness at
    800 px; these put it back.  Empty where the pixels are that large
    already (enlarged, or 1 px at 100%)."""
    zoom = max(shown[0] // size[0], 1)   # whole steps above 100%
    marks = []
    for plane, looks in seen:
        # Neighbours with dots of one size share a pixbuf, where the upper
        # one wins; what lies under a see-through layer is painted first.
        runs = []
        for bits, color, opacity, px in looks:
            if shown[0] >= size[0] and px <= zoom:
                continue
            if not runs or runs[-1][0] != px or opacity < 100:
                runs.append((px, []))
            runs[-1][1].append((bits, color, opacity))
        pooled = dict((px, pool_mask(plane, size, shown, area, px - zoom))
                      for px in set(px for px, _ in runs))
        marks.extend(mark_pixbuf(pooled[px], area[2], area[3], run)
                     for px, run in runs)
    return marks


def stamp_emphasis(composite, seen, shown):
    """The full-size composite with the emphasis as it looks at shown
    (w, h) pixels, for a file: at 20% a dot kept at 1 screen px is 5x5
    image pixels, so the file reduced alike looks like the screen.
    Returns a copy, or composite itself without anything to add."""
    size = (composite.get_width(), composite.get_height())
    if shown[0] > size[0]:
        return composite
    marks = emphasis_marks(seen, size, shown, (0, 0) + tuple(shown))
    if not marks:
        return composite
    composite = composite.copy()
    if composite is None:
        raise MemoryError()
    for mark in marks:
        mark.composite(composite, 0, 0, size[0], size[1], 0, 0,
                       float(size[0]) / shown[0], float(size[1]) / shown[1],
                       GdkPixbuf.InterpType.NEAREST, 255)
    return composite


# Layer diff ("x"): which pixels of two layers differ where they sit now.
# The targets have no numpy, so a whole scanline is one big integer and
# the XOR / per-byte lane arithmetic runs in C: a 4000x3000 pair whose
# every row differs takes ~0.35 s (a bit more with a tolerance), equal
# rows cost a plain bytes compare (~40 ms for a few scattered defects).

DIFF_TOLERANCE_MAX = 64   # per channel, 0-255 levels; 0 = exact
DIFF_BLOCK = 16           # px: differences about this close form one region
DIFF_REGIONS_MAX = 500    # beyond, the regions merge on a coarser grid
DIFF_TINT = (0xFF, 0x00, 0xFF)   # magenta: rare in captures, loud on gray
DIFF_TINT_ALPHA = 0x80     # half: the pixels show through

_DIFF_ANY = bytes([0] + [0xFF] * 255)              # nonzero byte -> 0xFF
_DIFF_ALPHA = bytes([0] + [DIFF_TINT_ALPHA] * 255)  # nonzero -> the tint's


def _diff_lanes(row):
    """Each byte of row in the low half of its own 16-bit lane."""
    lanes = bytearray(len(row) * 2)
    lanes[1::2] = row
    return int.from_bytes(lanes, "big")


def diff_tol_consts(nbytes, tolerance):
    """The lane constants diff_row needs for rows of nbytes."""
    def lanes(value):
        return int.from_bytes(value.to_bytes(2, "big") * nbytes, "big")
    return lanes(256), lanes(255 - tolerance), lanes(767 - tolerance), \
        lanes(512)


def diff_row(ra, rb, n, tol_consts=None):
    """One byte per pixel of two scanlines (n bytes a pixel, the same
    layout): 0xFF where they differ - in any byte, or with tol_consts
    (diff_tol_consts) by more than the tolerance in some byte - else 0."""
    if tol_consts is None:
        x = int.from_bytes(ra, "big") ^ int.from_bytes(rb, "big")
        lane = 1
    else:
        # 16-bit lanes: v = a - b + 256 never borrows across lanes, and
        # bit 9 of v + 255 - tol / 767 - tol - v flags a - b > tol /
        # b - a > tol
        ones, up, down, bit = tol_consts
        v = (_diff_lanes(ra) | ones) - _diff_lanes(rb)
        x = ((v + up) | (down - v)) & bit
        lane = 2
    # fold each pixel's lanes into its last one
    if n == 4:
        x |= x >> 16 * lane
        x |= x >> 8 * lane
    else:
        x |= x >> 8 * lane
        x |= x >> 8 * lane
    return x.to_bytes(len(ra) * lane, "big")[
        (n - 1) * lane::n * lane].translate(_DIFF_ANY)


def _diff_blocks(flags, block):
    """A row of diff_row flags folded per block of pixels: an int whose
    bytes (one per block) are nonzero where the block holds any."""
    pad = -len(flags) % block
    x = int.from_bytes(flags + bytes(pad), "big")
    shift = 8
    while shift < 8 * block:
        x |= x >> shift
        shift *= 2
    return int.from_bytes(
        x.to_bytes(len(flags) + pad, "big")[block - 1::block], "big")


def _diff_clusters(cells):
    """Groups of 8-connected grid cells: [(cx0, cy0, cx1, cy1)]."""
    left = set(cells)
    out = []
    while left:
        seed = left.pop()
        stack = [seed]
        cx0 = cx1 = seed[0]
        cy0 = cy1 = seed[1]
        while stack:
            cx, cy = stack.pop()
            for nx in (cx - 1, cx, cx + 1):
                for ny in (cy - 1, cy, cy + 1):
                    if (nx, ny) in left:
                        left.discard((nx, ny))
                        stack.append((nx, ny))
                        cx0, cx1 = min(cx0, nx), max(cx1, nx)
                        cy0, cy1 = min(cy0, ny), max(cy1, ny)
        out.append((cx0, cy0, cx1, cy1))
    return out


def diff_regions(rows, w, h, block=DIFF_BLOCK, limit=DIFF_REGIONS_MAX):
    """Regions of differing pixels: the cells of a block grid holding
    any, joined with their 8 neighbours (on a coarser grid while there
    are more than limit), each shrunk to the pixels inside it.  rows:
    {y: diff_row flags} of a w x h area.  Boxes (x0, y0, x1, y1, count)
    in that area's pixels, top to bottom."""
    grid = {}
    for y, flags in rows.items():
        grid[y // block] = grid.get(y // block, 0) | _diff_blocks(flags,
                                                                  block)
    width = -(-w // block)
    cells = set()
    for cy, bits in grid.items():
        for cx, hit in enumerate(bits.to_bytes(width, "big")):
            if hit:
                cells.add((cx, cy))
    clusters = _diff_clusters(cells)
    while len(clusters) > limit:
        block *= 2
        cells = set((cx // 2, cy // 2) for cx, cy in cells)
        clusters = _diff_clusters(cells)
    regions = []
    for cx0, cy0, cx1, cy1 in clusters:
        px0, px1 = cx0 * block, min((cx1 + 1) * block, w)
        top = bottom = None
        lo, hi, count = px1, px0, 0
        for y in range(cy0 * block, min((cy1 + 1) * block, h)):
            flags = rows.get(y)
            if flags is None:
                continue
            seg = flags[px0:px1]
            rest = seg.lstrip(b"\0")
            if not rest:
                continue
            lo = min(lo, px1 - len(rest))
            hi = max(hi, px0 + len(seg.rstrip(b"\0")))
            count += len(rest) - rest.count(0)
            if top is None:
                top = y
            bottom = y
        if top is not None:
            regions.append((lo, top, hi, bottom + 1, count))
    regions.sort(key=lambda r: (r[1], r[0]))
    return regions


def diff_layers(pa, spot_a, pb, spot_b, tolerance=0):
    """Where two layers differ, each at its spot (top-left in layout
    pixels): their own pixels compared byte for byte (beyond tolerance
    levels when given) - the view's opacity and on/off play no part -
    and only where both are.  Layout pixels throughout: {overlap: (x, y,
    w, h) or None, count: differing pixels, regions: [(x0, y0, x1, y1,
    count)] (diff_regions), masks: per region its tint (DIFF_TINT at
    DIFF_TINT_ALPHA on every differing pixel inside the box - so where
    boxes overlap, either mask paints the same), extent: (x0, y0, x1,
    y1) around all regions or None}."""
    ax, ay = spot_a
    bx, by = spot_b
    x0, y0 = max(ax, bx), max(ay, by)
    x1 = min(ax + pa.get_width(), bx + pb.get_width())
    y1 = min(ay + pa.get_height(), by + pb.get_height())
    result = {"overlap": None, "count": 0, "regions": [], "masks": [],
              "extent": None}
    if x1 <= x0 or y1 <= y0:
        return result
    w, h = x1 - x0, y1 - y0
    result["overlap"] = (x0, y0, w, h)
    if pa.get_has_alpha() != pb.get_has_alpha():  # RGBA against RGBA
        if pa.get_has_alpha():
            pb = pb.add_alpha(False, 0, 0, 0)
        else:
            pa = pa.add_alpha(False, 0, 0, 0)
    n = pa.get_n_channels()
    span = w * n
    consts = diff_tol_consts(span, tolerance) if tolerance > 0 else None
    da, db = pa.get_pixels(), pb.get_pixels()
    sa, sb = pa.get_rowstride(), pb.get_rowstride()
    ia = (y0 - ay) * sa + (x0 - ax) * n
    ib = (y0 - by) * sb + (x0 - bx) * n
    rows = {}
    count = 0
    for y in range(h):
        ra = da[ia:ia + span]
        rb = db[ib:ib + span]
        ia += sa
        ib += sb
        if ra == rb:
            continue
        flags = diff_row(ra, rb, n, consts)
        rest = flags.lstrip(b"\0")
        if not rest:
            continue  # every byte within the tolerance
        rows[y] = flags
        count += len(rest) - rest.count(0)
    result["count"] = count
    if not rows:
        return result
    tint = bytes(DIFF_TINT + (0,))
    for rx0, ry0, rx1, ry1, cnt in diff_regions(rows, w, h):
        mw = rx1 - rx0
        data = bytearray(tint * (mw * (ry1 - ry0)))
        for y in range(ry0, ry1):
            flags = rows.get(y)
            if flags is not None:
                at = (y - ry0) * mw * 4
                data[at + 3:at + mw * 4:4] = \
                    flags[rx0:rx1].translate(_DIFF_ALPHA)
        # bytes, not the bytearray: PyGObject copies a bytearray byte by
        # byte (~1 s for 45 MB), bytes in one go
        result["masks"].append(GdkPixbuf.Pixbuf.new_from_bytes(
            GLib.Bytes.new(bytes(data)), GdkPixbuf.Colorspace.RGB, True, 8,
            mw, ry1 - ry0, mw * 4))
        result["regions"].append((x0 + rx0, y0 + ry0, x0 + rx1, y0 + ry1,
                                  cnt))
    regions = result["regions"]
    result["extent"] = (min(r[0] for r in regions),
                        min(r[1] for r in regions),
                        max(r[2] for r in regions),
                        max(r[3] for r in regions))
    return result


def export_composite(specs, out_path, ppu=None, unit=None, note=None,
                     legend=None, legend_entries=None, annos=(),
                     options=None):
    """-c ... --composite OUT: write the blend of the layers ({path,
    opacity, offset}, bottom first) as a PNG without opening a window -
    the picture Layers > Save Composite saves, with the same metadata:
    the base's saved annotations, PPU, note and text legend, this
    command's -p/-u/--note/-l/DRAW options over them, all moved to the
    composite's own center.  Merged captures also take options
    (--layer-style/--layer-order), as the window shows them at 100%.
    Returns the exit code."""
    if specs[0].get("merge"):
        try:
            parts, entries, base, size = merge_captures(specs)
            lines = Viewer.metadata_lines(
                ppu if ppu is not None else base["ppu"],
                unit or base["unit"] or "um",
                note.strip() if note and note.strip() else base["note"],
                [], base["annos"] + list(annos))
            composite = None    # save_merged copies the planes as they are
            if options and (options["styles"] or options["order"]):
                parts = [Viewer.new_layer(
                    part["path"], GdkPixbuf.Pixbuf.new_from_file(part["path"]),
                    index, part) for index, part in enumerate(parts)]
                parts = apply_layer_options(
                    parts, [part["plane"]["legend_index"] for part in parts],
                    entries, options)
                entries = recolored_entries(
                    parts, [part["plane"]["legend_index"] for part in parts],
                    entries)
                spots, bounds = layer_layout(parts)
                composite = compose_layers(parts, spots, bounds,
                                           LAYER_BACKDROP)
                if composite is None:
                    raise MemoryError("not enough memory")
                composite = stamp_emphasis(composite, seen_planes(
                    parts, ink_planes(parts, spots, bounds)), size)
            count = save_merged(out_path, parts, entries, lines, size,
                                composite)
        except (GLib.Error, OSError, ValueError, MemoryError) as exc:
            sys.stderr.write("%s: --merge-layers: %s\n" % (APP, exc))
            return 1
        sys.stdout.write("%s: %dx%d, %d layers\n" % (
            out_path, size[0], size[1], count))
        return 0
    layers = []
    for index, spec in enumerate(specs):
        try:
            pixbuf = GdkPixbuf.Pixbuf.new_from_file(spec["path"])
            pixbuf = pixbuf.apply_embedded_orientation() or pixbuf
        except GLib.Error as exc:
            sys.stderr.write("%s: %s: %s\n" % (APP, spec["path"],
                                               exc.message))
            return 1
        layers.append(Viewer.new_layer(spec["path"], pixbuf, index, spec))
    image_legend = False
    if legend is not None:
        info = GdkPixbuf.Pixbuf.get_file_info(legend)
        if (info[0] if isinstance(info, tuple) else info) is None:
            legend_entries, error = parse_legend_file(legend)
            if error:  # the request-style "ERR ..." of the viewer
                sys.stderr.write("%s: %s\n" % (
                    APP, error[4:] if error.startswith("ERR ") else error))
                return 2
        else:  # an image legend only ever overlays the window
            image_legend = True
            sys.stderr.write("%s: an image legend is not part of the "
                             "composite: %s\n" % (APP, legend))
    base = layers[0]["path"]
    lines, _ = saved_metadata(base, metadata_paths(base))
    meta = Viewer.parse_metadata(lines)
    # floe2 planes linked by layers.json: the viewer's black backdrop
    linked = not image_legend and layer_legend_rows(
        base, legend_entries if legend_entries is not None
        else meta["legend"])
    spots, bounds = layer_layout(layers)
    composite = compose_layers(layers, spots, bounds,
                               LAYER_BACKDROP if linked else 0x00000000)
    if composite is None:
        sys.stderr.write("%s: not enough memory to compose %dx%d pixels\n"
                         % ((APP,) + bounds[2:]))
        return 1
    # request fields beat the saved values, as when the viewer opens it
    cx, cy = layer_center(layers, spots, bounds)
    text_lines = Viewer.metadata_lines(
        ppu if ppu is not None else meta["ppu"],
        unit or meta["unit"] or "um",
        note.strip() if note and note.strip() else meta["note"],
        legend_entries if legend_entries is not None else meta["legend"],
        meta["annos"] + list(annos), shift=(-cx, -cy))
    try:
        composite.savev(out_path, "png", [], [])
        if text_lines:
            write_png_metadata(out_path, "# flateyes annotations\n"
                               + "\n".join(text_lines) + "\n")
    except GLib.Error as exc:
        sys.stderr.write("%s: %s: %s\n" % (APP, out_path, exc.message))
        return 1
    except (OSError, ValueError) as exc:
        sys.stderr.write("%s: %s: %s\n" % (APP, out_path, exc))
        return 1
    sys.stdout.write("%s: %dx%d, %d layers\n" % (
        out_path, composite.get_width(), composite.get_height(),
        len(layers)))
    return 0


class Viewer(object):
    ZOOM_STEP = 1.25             # zoom step below 100%
    ZOOM_MIN = 0.05
    ZOOM_MAX = 16.0              # 1600%: an image pixel = 16x16 screen px
    # Enlargements only in whole multiples, so every image pixel is an
    # equal square: the +/- (Ctrl+wheel) steps above 100%.
    ZOOM_LADDER = (1, 2, 3, 4, 5, 6, 8, 10, 12, 16)
    LEVEL_UPSCALE_MAX = 2.0      # stacks: stretch a level covering the
                                 # whole view this far before a sharper
                                 # level showing only part of it wins
    TILE_WHOLE_MAX = 1 << 23     # rendered px shown as one piece; above,
                                 # only the part around the viewport
    TILE_MARGIN = 512            # screen px rendered past each view edge
    HELP_STRIP_CLEARANCE = 48    # top margin of the chips under the key
                                 # strip while it shows
    LEGEND_FRACTION = 1.0 / 3.0  # max image legend width: share of the
                                 # work area (height: the column's)
    WINDOW_MIN = (800, 600)      # smallest window an image opens in (and
                                 # an open narrows to); the work area caps it
    RULER_CORE = 0xFFFFFFFF      # plain white solid ruler, no casing
                                 # (matches floe)
    HANDLE_CASING = 0x000000B4   # selection handles, 0xRRGGBBAA
    HANDLE_CORE = 0xFFD819FF     # yellow, so the white active anchor
                                 # ("e") stays distinguishable
    HINT_CASING = 0x00000090     # next-level coverage outline
    HINT_CORE = 0x33BBFFFF
    DIFF_BOX_CASING = 0x000000A0  # the box around a region of differences
    DIFF_BOX_CORE = 0xFF00FFFF    # magenta, like the tint (DIFF_TINT)
    DIFF_BOX_CURRENT = 0xFFD819FF  # the region g / Shift+G went to
    DIFF_BOX_PAD = 2             # screen px between a box and its pixels
    DIFF_BOX_MIN = 9             # screen px: no box drawn smaller
    DIFF_GOTO_ZOOM_MAX = 8.0     # g zooms in to 800% at most
    DRAG_SLOP = 4                # px: press-release within this is a click
    SNAP_RADIUS = 14             # ruler edge snap: search radius, screen px
    SNAP_MIN_GRAD = 40           # Sobel magnitude below this is "flat"
    SNAP_STICKY = 1.25           # a rival edge must beat the held snap 25%
    THUMB_SIZE = 120             # thumbnail browser: image cell size
    THUMB_CACHE = 128            # freedesktop "normal" thumbnail size
    THUMB_PARALLEL = 4           # async thumbnail decodes in flight
    ANNO_CASING = 0x000000A0     # shape annotation outline
    HIGHLIGHT_CASING = 0x39FF14FF  # "h" highlight: neon-green halo
    # One palette for the line and background pickers ("c" dialog).
    # English labels only: X servers without Hangul fonts (e.g. XQuartz)
    # render Korean UI text as boxes.
    PALETTE = (("black", "#000000"), ("white", "#FFFFFF"),
               ("red", "#FF5040"), ("orange", "#FF9F1A"),
               ("green", "#3DDC55"), ("sky", "#35C5FF"),
               ("pink", "#FF4FD8"))
    # Colors to give a floe2 layer: what stands out on LAYER_BACKDROP.
    LAYER_COLORS = PALETTE[1:4] + (("yellow", "#FFE640"),) + PALETTE[4:]
    EMPHASIS_MAX = 3             # screen px a layer's dots can be kept at
    DEFAULT_LINE = "#FF5040"     # red: visible on most captures
    DEFAULT_BG = "#000000"
    HELP_KEYS = (("+/-", "zoom"), ("0", "1:1"), ("f", "fit"),
                 ("Enter", "full"), (",/.", "file"), ("b", "browse"),
                 ("Ctrl+L", "layers"),
                 ("drag", "pan"), ("Ctrl+wheel", "zoom"),
                 ("right-drag", "zoom box"),
                 ("r", "ruler"), ("d", "draw"), ("t", "text"),
                 ("n", "note"), ("s", "select"), ("u/y", "undo/redo"),
                 ("Ctrl+C", "copy"), ("Ctrl+Shift+C", "path"),
                 ("Ctrl+S", "save"), ("p", "PPU"),
                 ("o", "outline"), ("[/]", "level"),
                 ("i", "legend/note"), ("?", "help/status"),
                 ("Tab", "overlays"), ("q", "quit"))

    def __init__(self, server_sock, first_path, first_legend=None,
                 ppu=None, unit=None, stack=False, levels=None,
                 annos=None, note=None, legend_entries=None, layers=None,
                 layer_options=None):
        self.server_sock = server_sock
        # --layer-style/--layer-order: for every capture opened with its
        # layers in this window (,/. too) until the next request
        self.layer_options = layer_options
        self.path = None
        self.capture_pending = False  # a Ctrl+C grab is waiting to run
        self.pixbuf = None          # active level (already orientation-fixed)
        self.animation = None       # animated image (shown unscaled)
        self.fit_mode = True
        self.scale_shown = 1.0      # rendered scale of the active level
        self.rendered_size = None
        self.ppu = ppu              # pixels per unit (single-image ruler)
        self.unit = unit or "um"
        # A single image is a one-level stack with ppu=1, so "world"
        # coordinates equal its pixels.  Real stacks put every level into
        # a shared world (units around the common capture center) and the
        # zoom state is view_scale: screen pixels per world unit.
        self.stack_mode = False
        self.levels = []            # [{path, ppu, center, pixbuf}] by ppu
        self.level_index = 0
        self.view_scale = 1.0
        self.pending_center = None  # world point to re-center on after render
        # Layer comparison (Ctrl+L, -c, floe2 PNG): images stacked in one
        # view, each with its own visibility, opacity and position.  The
        # bottom one (layer 1) is the base: the coordinates, annotations
        # and saved metadata on screen are its own.  self.pixbuf becomes
        # the composite of the visible layers, rebuilt on every change,
        # so zooming, tiles, edge snap and captures work on what is shown.
        self.layer_mode = False
        self.capture_layers = False  # opened via a composite PNG
        self.merge_base_legend = None
        self.layers = []            # [{path, pixbuf, visible, opacity,
                                    # offset}] bottom first; opacity 0-100,
                                    # offset px off the centered spot
        self.layer_active = 0       # the layer the keys and buttons act on
        self.layer_panel_visible = True  # "l"
        self.layer_align = False    # "a": the left drag moves the active
                                    # layer (the arrows always do)
        self.layer_drag = None      # (x_root, y_root, offset) of a move drag
        self.layer_geom = None      # (canvas bounds, base spot) composed
        self.layer_pending = None   # idle source of a coalesced rebuild
        self.layer_syncing = False  # panel widgets being set from the state
        self.layer_rows = []        # per layer: (check, name, scale, percent)
        self.legend_row_by_path = {}  # fixed for the comparison
        self.layer_by_legend_row = {}  # current indices after adds/removals
        self.composed = None           # what the composite was made of
        self.layer_ink = None          # (positions, ink_planes()), read once
        self.emphasis_seen = []        # seen_planes() of it, for the marks
        self.legend_menu = None        # the last show_layer_menu
        # Diff ("x"): the base and the selected layer compared pixel by
        # pixel where they sit (diff_layers); the marks are an overlay.
        self.diff_mode = False
        self.diff_tolerance = 0     # per channel levels; kept all session
        self.diff_result = None     # diff_layers() + "key", "pair"
        self.diff_index = -1        # region g / Shift+G went to last
        self.diff_pending = None    # idle source of a tolerance change
        self.diff_drawn = None      # geometry of the rendered marks
        # Overlay visibility in three switches: "?" the key strip and the
        # bottom readouts (zoom/size at the left, path at the right), "i"
        # the image's own info (legend, note, next-level outline), Tab the
        # drawing overlays (ruler, annotations) - or all of them at once.
        # "o" keeps its own switch.  The window opens with the image and
        # its own info only: the key strip and readouts wait for "?".
        self.help_visible = False   # "?": key strip, readouts, path
        self.meta_visible = True    # "i": legend, note, level outline
        self.draw_visible = True    # Tab
        self.hint_enabled = True    # "o"
        self.anno_highlight = False  # "h": emphasize the drawn shapes
        self.overlays_hidden = None  # what Tab hid: (draw, meta, help,
                                     # layer panel), the next Tab restores

        self.window = Gtk.Window(title=APP)
        self.window.connect("destroy", lambda *a: Gtk.main_quit())
        self.window.connect("delete-event", self.on_delete_event)
        self.window.connect("key-press-event", self.on_key)
        self.window.connect("focus-in-event", self.on_focus_in)
        self.window.connect("window-state-event", self.on_window_state)
        self.window.connect("configure-event", self.on_configure)

        # Thumbnail browser ("b"): a second screen listing one folder's
        # subfolders and images.  Only a single level is read at a time,
        # so deep trees stay fast (the old Shift+,/. walked them all).
        self.browser_active = False
        self.browser_folder = None
        self.thumb_queue = []       # (row index, path) pending thumbnails
        self.thumb_source = None    # idle handler feeding them
        self.thumb_pending = 0      # decode jobs in flight
        self.thumb_generation = 0   # bumped whenever the queue is replaced
        self.scan_generation = 0    # bumped whenever another scan starts
        self.browser_dir_keys = []  # natural_key of each shown subfolder
        self.thumb_pool = None      # worker threads, created on first browse
        # Cache warming: while an image is on screen its folder's
        # thumbnails are pre-generated in the background, so a later "b"
        # opens with every cell instant.
        self.warm_queue = []        # paths still to warm
        self.warm_source = None     # low-priority idle dispatcher
        self.warm_pending = 0       # warm jobs in flight
        self.warm_folder = None     # folder already warmed (or warming)
        self.icon_cache = {}
        self.browser_store = Gtk.ListStore(GdkPixbuf.Pixbuf, str, str, bool)
        self.browser_view = Gtk.IconView(model=self.browser_store)
        self.browser_view.set_pixbuf_column(0)
        self.browser_view.set_text_column(1)
        self.browser_view.set_item_width(self.THUMB_SIZE + 16)
        # Ctrl/Shift+click pick several images: "c" compares them as layers
        self.browser_view.set_selection_mode(Gtk.SelectionMode.MULTIPLE)
        self.browser_view.connect("item-activated", self.on_browser_activate)
        self.browser_scroll = Gtk.ScrolledWindow()
        self.browser_scroll.set_policy(Gtk.PolicyType.AUTOMATIC,
                                       Gtk.PolicyType.AUTOMATIC)
        self.browser_scroll.add(self.browser_view)
        # Breadcrumb path bar: one button per component of the current
        # folder, so any ancestor is one click away.
        self.browser_crumbs = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL)
        self.browser_crumb_scroll = Gtk.ScrolledWindow()
        self.browser_crumb_scroll.set_policy(Gtk.PolicyType.AUTOMATIC,
                                             Gtk.PolicyType.NEVER)
        self.browser_crumb_scroll.add(self.browser_crumbs)
        # A rebuild or resize changes the range ("changed", not the
        # user's "value-changed"): keep the deepest folder in view.
        self.browser_crumb_scroll.get_hadjustment().connect(
            "changed", lambda adj: adj.set_value(
                max(0.0, adj.get_upper() - adj.get_page_size())))
        self.browser_status = Gtk.Label()
        self.browser_status.set_halign(Gtk.Align.START)
        self.browser_status.set_margin_start(8)
        self.browser_status.set_margin_top(2)
        self.browser_status.set_margin_bottom(2)
        self.browser_box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL)
        self.browser_box.pack_start(self.browser_crumb_scroll,
                                    False, False, 0)
        self.browser_box.pack_start(self.browser_scroll, True, True, 0)
        self.browser_box.pack_start(self.browser_status, False, False, 0)
        self.browser_box.set_no_show_all(True)

        # The scroller holds a canvas the size of the rendered image; the
        # Gtk.Image on it shows the rendered pixels (a tile, see
        # update_tile).  Centered when smaller than the viewport.
        self.image = Gtk.Image()
        self.canvas = Gtk.Fixed()
        self.canvas.set_halign(Gtk.Align.CENTER)
        self.canvas.set_valign(Gtk.Align.CENTER)
        self.canvas.put(self.image, 0, 0)
        self.tile = None  # (pixbuf, rendered size, (x, y, w, h) shown)
        self.scroll = Gtk.ScrolledWindow()
        self.scroll.set_policy(Gtk.PolicyType.AUTOMATIC, Gtk.PolicyType.AUTOMATIC)
        self.scroll.add(self.canvas)
        self.scroll.add_events(Gdk.EventMask.SCROLL_MASK |
                               Gdk.EventMask.SMOOTH_SCROLL_MASK |
                               Gdk.EventMask.BUTTON_PRESS_MASK |
                               Gdk.EventMask.BUTTON_RELEASE_MASK |
                               Gdk.EventMask.POINTER_MOTION_MASK |
                               Gdk.EventMask.BUTTON1_MOTION_MASK |
                               Gdk.EventMask.LEAVE_NOTIFY_MASK)
        self.scroll.connect("scroll-event", self.on_scroll)
        self.scroll.connect("button-press-event", self.on_button_press)
        self.scroll.connect("motion-notify-event", self.on_motion)
        self.scroll.connect("button-release-event", self.on_button_release)
        self.scroll.connect("leave-notify-event", self.on_leave)
        self.scroll.connect("size-allocate", self.on_size_allocate)
        self.drag_origin = None
        self.drag_panned = False
        # Right-drag zooms: viewport points where it began / is now.
        self.zoom_drag = self.zoom_end = None
        self.zoom_center = None     # world point the next zoom centers on
        self.rescale_pending = None
        self.canvas.connect("size-allocate", self.on_image_allocate)

        # Ruler: points live in world coordinates so they stay
        # anchored to the picture across zooming and scrolling.  The line
        # and the readout are overlay widgets placed in viewport
        # coordinates: the target hosts lack pycairo, so nothing can be
        # painted from a "draw" signal handler.
        self.ruler_active = False
        self.ruler_start = None
        self.ruler_end = None       # second point, once fixed
        self.ruler_cursor = None    # live preview point while picking
        self.ruler_axis = None      # snapped axis Ctrl holds on to ("h"/"v")
        self.ruler_dir = None       # free-angle unit vector Ctrl freezes
        self.ruler_drawn = None     # geometry of the rendered overlays
        self.ruler_line = Gtk.Image()
        self.ruler_label = Gtk.Label()
        # Edge snap ("m" toggles, off by default): ruler points attract
        # to the nearest luminance edge; the pointer itself never warps
        # (remote X lag), a crosshair previews where the first click
        # would land.  A plain key, not a modifier: window managers
        # grab Alt+click for window moves.
        self.snap_enabled = False
        self.snap_hover = None      # world point the next click snaps to
        self.snap_last = None       # (level, px point) hysteresis holds
        self.snap_cache = None      # (query key, result) of the last snap
        self.snap_marker = Gtk.Image()
        self.zoom_box = Gtk.Image()  # rubber band of a right-drag zoom
        # Stack hint: outline of the area the next magnification covers.
        self.hint_drawn = None
        self.hint_image = Gtk.Image()
        self.diff_image = Gtk.Image()  # the layer diff's marks
        for widget in (self.ruler_line, self.ruler_label, self.hint_image,
                       self.diff_image, self.snap_marker, self.zoom_box):
            widget.set_halign(Gtk.Align.START)
            widget.set_valign(Gtk.Align.START)
            widget.set_no_show_all(True)
        self.ruler_label.set_name("flateyes-ruler")

        # Key help strip along the top edge; keys colored like the ruler
        # so they stand apart from the descriptions.
        self.help_label = Gtk.Label()
        self.help_label.set_markup(" · ".join(
            '<span foreground="#ffd819" weight="bold">%s</span> %s' % pair
            for pair in self.HELP_KEYS))
        self.help_label.set_name("flateyes-help")
        self.help_label.set_halign(Gtk.Align.CENTER)
        self.help_label.set_valign(Gtk.Align.START)
        self.help_label.set_margin_top(8)
        self.help_label.set_margin_start(8)
        self.help_label.set_margin_end(8)
        self.help_label.set_line_wrap(True)
        self.help_label.set_justify(Gtk.Justification.CENTER)
        self.help_label.set_no_show_all(True)

        # The file's full path sits at the bottom-right, the
        # scale/size/ppu readout at the bottom-left, so the window title
        # only needs to fit the file name.
        self.path_label = Gtk.Label()
        self.path_tooltip = None    # full path when the readout is shortened
        self.path_label.set_name("flateyes-status")
        self.path_label.set_halign(Gtk.Align.END)
        self.path_label.set_valign(Gtk.Align.END)
        self.path_label.set_margin_end(8)
        self.path_label.set_margin_bottom(8)
        self.path_label.set_no_show_all(True)
        self.status_label = Gtk.Label()
        self.status_label.set_name("flateyes-status")
        self.status_label.set_halign(Gtk.Align.START)
        self.status_label.set_valign(Gtk.Align.END)
        self.status_label.set_margin_start(8)
        self.status_label.set_margin_bottom(8)
        self.status_label.set_no_show_all(True)

        # Per-image note ("n"): free-form text without position or
        # style, pinned to the top-left as an info chip and saved into
        # the same metadata (note= line).  The top margin drops it below
        # the key help strip.
        self.note = ""
        self.note_label = Gtk.Label()
        self.note_label.set_name("flateyes-status")
        self.note_label.set_line_wrap(True)
        self.note_label.set_max_width_chars(44)
        self.note_label.set_xalign(0)   # multi-line notes read flush left
        self.note_label.show()  # visibility lives on the scroller
        # A long note scrolls instead of running off the window; the
        # scroller is invisible while the note fits (fit_info_overlays).
        self.note_scroll = self.transparent_scroller()
        self.note_scroll.add(self.note_label)
        self.note_scroll.set_halign(Gtk.Align.START)
        self.note_scroll.set_valign(Gtk.Align.START)
        self.note_scroll.set_margin_start(8)  # top: apply_help_visibility
        self.note_scroll.set_no_show_all(True)
        self.fit_requested = {}  # last size_request per info scroller

        # Transient feedback message (e.g. after copying to the clipboard).
        # While a drawing mode is active, mode_toast holds a persistent
        # text that stays up and returns after transient toasts expire.
        self.toast_timeout = None
        self.mode_toast = None
        self.toast_label = Gtk.Label()
        self.toast_label.set_name("flateyes-toast")
        self.toast_label.set_halign(Gtk.Align.CENTER)
        self.toast_label.set_valign(Gtk.Align.END)
        self.toast_label.set_margin_bottom(24)
        self.toast_label.set_no_show_all(True)

        css = Gtk.CssProvider()
        css.load_from_data(
            b"#flateyes-ruler { background-color: rgba(0,0,0,0.78);"
            b" color: #ffffff; padding: 2px 7px; border-radius: 3px;"
            b" font-weight: bold; }"
            b"#flateyes-help { background-color: rgba(0,0,0,0.6);"
            b" color: #f0f0f0; padding: 2px 9px; border-radius: 4px;"
            b" font-size: 11px; }"
            b"#flateyes-toast { background-color: rgba(0,0,0,0.78);"
            b" color: #ffffff; padding: 4px 12px; border-radius: 4px; }"
            b"#flateyes-status { background-color: rgba(0,0,0,0.6);"
            b" color: #f0f0f0; padding: 2px 9px; border-radius: 4px;"
            b" font-size: 11px; }"
            b"#flateyes-legend { background-color: rgba(0,0,0,0.78); }"
            b"#flateyes-layers { background-color: rgba(0,0,0,0.78); }")
        for widget in (self.ruler_label, self.help_label, self.toast_label,
                       self.status_label, self.path_label, self.note_label):
            widget.get_style_context().add_provider(
                css, Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION)
        self.chip_css = css  # for dynamically created readout labels
        # Annotations: boxes/ellipses stamped into one viewport-sized
        # overlay pixbuf, texts as Pango labels; all anchored in world
        # coordinates like the ruler.
        self.anno_tool = None       # "box" | "ellipse" | "line" | "path"
                                    # | "polygon" | "text"
        self.anno_start = None      # first corner (world); for the path
                                    # tool: the last vertex placed
        self.anno_cursor = None     # preview corner (world)
        self.anno_path = []         # path tool: vertices placed so far
        self.annotations = []       # committed shapes and texts
        self.is_png = False         # PNG: annotations embed on Ctrl+S,
        self.embedded_meta = False  # ... and this file carries a chunk
        self.anno_undo = []         # ("add"|"remove", anno, index) or
        self.anno_redo = []         # ... ("move", anno, (dx, dy) world);
                                    # redo is cleared by any new action
        self.anno_rev = 0           # bumped on any change for the key cache
        self.anno_drawn = None
        self.anno_selected = None   # annotation picked with "s" (keyboard)
        self.anno_edit_anchor = None  # "a"/"b": arrows resize that anchor
        self.anno_dirty = False     # metadata differs from the saved state
        self.anno_notable = False   # ...beyond rulers: prompts and titles
        self.saved_meta = []        # serialization at load/save time
        self.anno_font_size = 16    # last used text size (pt), sticky
        # Shape drawing ("d" dialog): kind, outline color, interior fill.
        self.anno_shape = "box"     # last drawn kind, preselected
        self.anno_line_width = 1    # stroke width px (lines and outlines)
        self.anno_line_dash = 0     # ... and 0 solid | 1 dashed | 2 dotted
        self.anno_casing = True     # dark halo around outlines and lines
        self.anno_line_color = self.DEFAULT_LINE
        self.anno_outline = True                # draw the box/ellipse border
        self.anno_fill = True                   # fill the box/ellipse
        self.anno_fill_color = self.DEFAULT_BG
        self.anno_fill_alpha = 89               # interior alpha, 89 = 0.35
        self.anno_fill_pat = None   # polygon fill pattern, None = wash
        # Text style (text dialog), sticky but separate from the shapes.
        self.anno_text_color = self.DEFAULT_LINE
        self.anno_text_bg = True                # backdrop on/off
        self.anno_text_bg_color = self.DEFAULT_BG
        self.anno_text_bg_opaque = False
        self.anno_image = Gtk.Image()
        self.anno_image.set_halign(Gtk.Align.START)
        self.anno_image.set_valign(Gtk.Align.START)
        self.anno_image.set_no_show_all(True)

        for adj in (self.scroll.get_hadjustment(),
                    self.scroll.get_vadjustment()):
            adj.connect("value-changed", self.on_view_moved)

        # Legend: optional second image, or a text-defined swatch table,
        # right beside the picture and bottom-aligned with it, like
        # fe_embed's export panel; a column of its own right of the view
        # is kept free for it, so the picture never runs under it.
        self.legend_pixbuf = None
        self.legend_entries = None
        self.legend_rendered = None
        self.legend_image = Gtk.Image()
        # Text legend rows: pixbuf swatch + Gtk.Label (no cairo, so the
        # text cannot be stamped into a pixbuf; widgets do the type).
        self.legend_labels = []   # (label, full text) for hover tooltips
        self.legend_cells = []    # (swatch, label) per entry, in order
        # per entry (swatch image, label, swatch pixbuf, entry): what
        # sync_legend_layers dims while the legend lists the layers
        self.legend_items = []
        self.legend_rows = None   # entries per legend column, as laid out
        self.legend_grid = Gtk.Grid()
        self.legend_grid.set_column_spacing(self.LEGEND_LABEL_GAP)
        self.legend_grid.set_row_spacing(self.LEGEND_ROW_GAP)
        for setter in (self.legend_grid.set_margin_start,
                       self.legend_grid.set_margin_end,
                       self.legend_grid.set_margin_top,
                       self.legend_grid.set_margin_bottom):
            setter(self.LEGEND_PAD)
        # A long swatch table wraps into columns (layout_text_legend);
        # only one too wide or too tall even so scrolls inside this
        # capped, transparent scroller (the frame keeps the backdrop).
        self.legend_scroll = self.transparent_scroller()
        self.legend_scroll.set_policy(Gtk.PolicyType.AUTOMATIC,
                                      Gtk.PolicyType.AUTOMATIC)
        self.legend_scroll.add(self.legend_grid)
        legend_box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL)
        legend_box.add(self.legend_image)
        legend_box.add(self.legend_scroll)
        legend_box.show()
        self.legend_frame = Gtk.Frame()
        self.legend_frame.set_name("flateyes-legend")
        self.legend_frame.get_style_context().add_provider(
            css, Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION)
        self.legend_frame.add(legend_box)
        # floats over the image screen (view_area) at the margins
        # place_legend gives it: beside the picture, or in the column
        self.legend_frame.set_halign(Gtk.Align.START)
        self.legend_frame.set_valign(Gtk.Align.START)
        self.legend_frame.set_no_show_all(True)  # shown with the column
        self.legend_frame.connect("size-allocate",
                                  lambda *args: self.queue_legend_place())
        # The column: a spacer right of the view whose width request is
        # the legend's width plus its margins (fit_legend_column).  The
        # frame floats as an overlay and adds nothing to the size
        # request, so a tall legend never holds the window at its height
        # - it wraps into columns or scales down instead.
        self.legend_column = Gtk.Box()
        self.legend_column.set_no_show_all(True)
        self.legend_column.connect("size-allocate",
                                   self.on_legend_column_allocate)
        self.legend_width = 0       # the column's width request, 0 = none
        self.legend_fit_height = None  # column height last fitted to
        self.legend_fit_pending = None  # idle refit after an allocation
        self.legend_place_pending = None  # idle re-place (place_legend)
        self.legend_spot = None     # the frame's (x, y) as last placed
        # An image legend's width cap: a share of the work area, not of
        # the window, so the column keeps its width as the window resizes.
        self.legend_max_w = max(int(workarea_size()[0]
                                    * self.LEGEND_FRACTION), 80)
        self.resize_from = self.resize_target = None  # keep_view_width

        # Layer panel ("l", top-right): a row per layer, the top layer
        # first - visibility box, number and name (a click selects it),
        # opacity slider - then the active layer's buttons and the
        # captures.  Nothing in it takes the keyboard focus, so every key
        # keeps going to the view.  A long list scrolls (fit_layer_panel).
        self.layer_grid = Gtk.Grid()
        self.layer_grid.set_column_spacing(6)
        self.layer_grid.set_row_spacing(2)
        self.layer_scroll = self.transparent_scroller()
        self.layer_scroll.add(self.layer_grid)
        layer_title = Gtk.Label()
        layer_title.set_markup('<span foreground="#f0f0f0" weight="bold">'
                               'Layers</span>')
        layer_title.set_xalign(0)
        self.layer_info = Gtk.Label()   # the active layer: size, offset
        self.layer_info.set_xalign(0)
        self.layer_move_button = self.panel_button(
            "Move", lambda: self.set_layer_align(not self.layer_align),
            toggle=True)
        self.layer_move_button.set_tooltip_text(
            "drag the selected layer with the mouse  (a)\n"
            "the arrows move it anytime  (Shift: 10 px)")
        self.layer_center_button = self.panel_button("Center",
                                                     self.center_layer)
        self.layer_remove_button = self.panel_button("Remove",
                                                     self.remove_layer)
        edit_row = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL,
                           spacing=4)
        for button in (self.layer_move_button, self.layer_center_button,
                       self.layer_remove_button,
                       self.panel_button("Add...", self.ask_add_layers)):
            edit_row.pack_start(button, False, False, 0)
        # Diff: the toggle with its readout, then the tolerance (diff on)
        self.layer_diff_button = self.panel_button(
            "Diff", lambda: self.set_diff_mode(not self.diff_mode),
            toggle=True)
        self.layer_diff_button.set_tooltip_text(
            "mark where the base and the selected layer differ  (x)\n"
            "their own pixels where they sit now; opacity and on/off\n"
            "play no part.  g / Shift+G: next / previous difference")
        self.layer_diff_info = Gtk.Label()
        self.layer_diff_info.set_xalign(0)
        diff_row = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=6)
        diff_row.pack_start(self.layer_diff_button, False, False, 0)
        diff_row.pack_start(self.layer_diff_info, False, False, 0)
        tol_title = Gtk.Label()
        tol_title.set_markup('<span foreground="#f0f0f0" size="small">'
                             'tolerance</span>')
        self.layer_tol_scale = Gtk.Scale.new_with_range(
            Gtk.Orientation.HORIZONTAL, 0, DIFF_TOLERANCE_MAX, 1)
        self.layer_tol_scale.set_digits(0)
        self.layer_tol_scale.set_draw_value(False)
        self.layer_tol_scale.set_can_focus(False)
        self.layer_tol_scale.set_size_request(110, -1)
        self.layer_tol_scale.set_tooltip_text(
            "channel values this close (0-255 levels) count as equal;"
            " 0 = exact")
        self.layer_tol_scale.connect("value-changed", self.on_tol_scale)
        self.layer_tol_value = Gtk.Label()
        self.layer_tol_value.set_width_chars(3)
        self.layer_tol_value.set_xalign(1)
        self.layer_tol_row = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL,
                                     spacing=6)
        for widget in (tol_title, self.layer_tol_scale,
                       self.layer_tol_value):
            self.layer_tol_row.pack_start(widget, False, False, 0)
        capture_row = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL,
                              spacing=4)
        for text, action in (("Copy View", self.copy_view_to_clipboard),
                             ("Save View...", self.save_view_as),
                             ("Save Composite...", self.save_composite_as)):
            capture_row.pack_start(self.panel_button(text, action),
                                   False, False, 0)
        layer_hint = Gtk.Label()
        layer_hint.set_markup(
            '<span foreground="#a8a8a8" size="small">1-9 on/off  ·  [ ] '
            'select  ·  { } opacity  ·  l hides\narrows/a move  ·  x diff'
            '  ·  g/G next/previous difference</span>')
        layer_hint.set_xalign(0)
        self.layer_box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL,
                                 spacing=4)
        for setter in (self.layer_box.set_margin_start,
                       self.layer_box.set_margin_end,
                       self.layer_box.set_margin_top,
                       self.layer_box.set_margin_bottom):
            setter(7)
        for child in (layer_title, self.layer_scroll, self.layer_info,
                      edit_row, diff_row, self.layer_tol_row, capture_row,
                      layer_hint):
            self.layer_box.pack_start(child, False, False, 0)
        self.layer_box.show_all()
        self.layer_tol_row.hide()        # sync_layer_panel: with the diff
        self.layer_diff_info.hide()
        self.layer_frame = Gtk.Frame()
        self.layer_frame.set_name("flateyes-layers")
        self.layer_frame.get_style_context().add_provider(
            css, Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION)
        self.layer_frame.add(self.layer_box)
        self.layer_frame.set_halign(Gtk.Align.END)
        self.layer_frame.set_valign(Gtk.Align.START)
        # (its top margin follows the key strip: apply_help_visibility)
        self.layer_frame.set_margin_end(8)
        self.layer_frame.set_no_show_all(True)

        self.overlay = Gtk.Overlay()
        self.overlay.add(self.scroll)
        self.overlay.add_overlay(self.hint_image)
        self.overlay.add_overlay(self.diff_image)  # under the annotations
        self.overlay.add_overlay(self.anno_image)
        self.overlay.add_overlay(self.ruler_line)
        self.overlay.add_overlay(self.ruler_label)
        self.overlay.add_overlay(self.snap_marker)
        self.overlay.add_overlay(self.zoom_box)
        self.overlay.add_overlay(self.help_label)
        self.overlay.add_overlay(self.status_label)
        self.overlay.add_overlay(self.path_label)
        self.overlay.add_overlay(self.note_scroll)
        self.overlay.add_overlay(self.layer_frame)  # takes clicks
        self.overlay.add_overlay(self.toast_label)
        for child in (self.hint_image, self.diff_image,
                      self.anno_image, self.ruler_line, self.ruler_label,
                      self.snap_marker, self.zoom_box, self.help_label,
                      self.status_label, self.path_label, self.note_scroll,
                      self.toast_label):
            try:
                # Let clicks/wheel over the overlays fall through to the image.
                self.overlay.set_overlay_pass_through(child, True)
            except AttributeError:  # GTK < 3.18
                break
        # Pass-through children never see pointer events, so a tooltip set
        # on the path label itself would never trigger; answer for it here.
        self.overlay.set_has_tooltip(True)
        self.overlay.connect("query-tooltip", self.on_overlay_query_tooltip)
        self.overlay.connect("size-allocate", self.on_overlay_allocate)
        # The image screen: the view, then the legend's column (shown
        # only while there is a legend to show, see fit_legend_column),
        # with the legend floating over both (place_legend).
        self.view_row = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL)
        self.view_row.pack_start(self.overlay, True, True, 0)
        self.view_row.pack_start(self.legend_column, False, False, 0)
        self.view_area = Gtk.Overlay()
        self.view_area.add(self.view_row)
        self.view_area.add_overlay(self.legend_frame)
        # the legend steps aside for these (legend_place): follow them
        for widget in (self.layer_frame, self.path_label):
            for name in ("size-allocate", "map", "unmap"):
                widget.connect(name, lambda *args: self.queue_legend_place())
        # Menu bar: the same commands as the keys, laid out for
        # discovery (build_menubar); it hides while fullscreen.
        self.menubar = self.build_menubar()
        root_box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL)
        root_box.pack_start(self.menubar, False, False, 0)
        root_box.pack_start(self.view_area, True, True, 0)
        root_box.pack_start(self.browser_box, True, True, 0)
        self.window.add(root_box)

        start_folder = None
        if levels is None and not stack and os.path.isdir(first_path):
            start_folder = os.path.abspath(first_path)
        if start_folder is None:
            error = self.load_layered(first_path, first_legend, ppu, unit,
                                      stack=stack,
                                      levels=levels,
                                      legend_entries=legend_entries,
                                      layers=layers)
            if error != "OK":
                sys.stderr.write("%s\n" % error)
                sys.exit(1)
            self.apply_request_annotations(annos or [])
            self.apply_request_note(note)
            self.set_initial_size()
        else:  # folder request: start in the thumbnail browser
            work_w, work_h = workarea_size()
            self.window.set_default_size(int(work_w * 0.72),
                                         int(work_h * 0.85))
        self.window.show_all()
        self.apply_help_visibility()
        self.apply_layer_panel_visibility()
        if start_folder is not None:
            self.enter_browser(start_folder)

        if server_sock is not None:  # None with --multi: no request socket
            GLib.io_add_watch(server_sock.fileno(), GLib.IO_IN,
                              self.on_incoming)
        # SIGINT/SIGTERM end Gtk.main cleanly.  GLib >= 2.80 moved the
        # unix API into its own GLibUnix namespace, but which names the
        # typelib exports (signal_add vs signal_add_full only) varies by
        # GLib version - probe the candidates in order, deprecated shim
        # last.  Merely looking up a deprecated name would warn, but
        # import_gtk() already silenced PyGObject's deprecation nags.
        candidates = []
        try:
            import gi
            gi.require_version("GLibUnix", "2.0")
            from gi.repository import GLibUnix
        except (ImportError, ValueError):
            pass  # no GLibUnix typelib: older PyGObject
        else:
            for name in ("signal_add", "signal_add_full"):
                if hasattr(GLibUnix, name):
                    candidates.append(getattr(GLibUnix, name))
        if hasattr(GLib, "unix_signal_add"):
            candidates.append(GLib.unix_signal_add)
        quit_main = lambda *a: (Gtk.main_quit(), False)[1]  # noqa: E731
        for signum in (signal.SIGINT, signal.SIGTERM):
            for func in candidates:  # empty: terminal ^C only
                try:
                    func(GLib.PRIORITY_DEFAULT, signum, quit_main)
                    break
                except TypeError:   # unexpected introspected signature
                    continue

    # -- image loading -----------------------------------------------------

    def open_request(self, path, legend=None, ppu=None, unit=None,
                     stack=False, levels=None, annos=None, note=None,
                     legend_entries=None, layers=None, layer_options=None):
        """An incoming open: folders switch to the thumbnail browser,
        anything else loads as an image/stack - or, given layers
        ([{path, opacity, offset}], path = the first), as a comparison."""
        before, self.layer_options = self.layer_options, layer_options
        if not layers and levels is None and not stack \
                and os.path.isdir(path):
            if annos or note or legend_entries:
                self.layer_options = before
                return "ERR annotations need an image, not a folder: %s" \
                    % path
            self.enter_browser(os.path.abspath(path))
            return "OK"
        result = self.load_layered(path, legend, ppu, unit, stack, levels,
                                   legend_entries, layers)
        if result == "OK":
            self.apply_request_annotations(annos or [])
            self.apply_request_note(note)
            if self.browser_active:
                self.leave_browser()
        else:   # the window keeps what it shows, and its options
            self.layer_options = before
        return result

    def load_layered(self, path, legend_path=None, ppu=None, unit=None,
                     stack=False, levels=None, legend_entries=None,
                     layers=None):
        """load(), then stack the other layers over it.  Every layer
        image decodes first, so a bad one leaves the window untouched."""
        if layers and layers[0].get("merge"):
            try:
                specs, entries, base, _ = merge_captures(layers)
            except (OSError, ValueError, MemoryError) as exc:
                return "ERR --merge-layers: %s" % exc
            decoded, error = self.decode_layers(specs)
            if error:
                return error
            result = self.load(path, ppu=ppu, unit=unit,
                               legend_entries=entries, auto_layers=False)
            if result != "OK":
                return result
            self.merge_base_legend = base["legend"]
            return self.attach_layers(decoded)
        decoded = None
        if layers and len(layers) > 1:
            decoded, error = self.decode_layers(layers[1:])
            if error:
                return error
        result = self.load(path, legend_path, ppu, unit, stack, levels,
                           legend_entries, auto_layers=not layers)
        if result == "OK" and decoded is not None:
            result = self.attach_layers(decoded, layers[0])
        return result

    def load(self, path, legend_path=None, ppu=None, unit=None, stack=False,
             levels=None, legend_entries=None, auto_layers=True):
        stack = stack or levels is not None
        if not stack and os.path.isdir(path):
            # folders open in the thumbnail browser, never here
            return "ERR is a folder: %s" % path
        if not os.path.isfile(path):
            return "ERR no such file: %s" % path
        # Decode the legend first so a bad legend leaves the window untouched.
        # An image file overlays as-is; anything else is a text definition.
        # legend_entries may also arrive pre-parsed (a --json legend); a
        # text -l file wins over it, matching the other json fields.
        legend_pixbuf = None
        if legend_path:
            if not os.path.isfile(legend_path):
                return "ERR no such file: %s" % legend_path
            info = GdkPixbuf.Pixbuf.get_file_info(legend_path)
            legend_fmt = info[0] if isinstance(info, tuple) else info
            if legend_fmt is None:
                legend_entries, error = parse_legend_file(legend_path)
                if error:
                    return error
            else:
                try:
                    legend_pixbuf = GdkPixbuf.Pixbuf.new_from_file(
                        legend_path)
                    legend_pixbuf = legend_pixbuf.apply_embedded_orientation() \
                        or legend_pixbuf
                except GLib.Error as exc:
                    return "ERR %s: %s" % (legend_path, exc.message)
        animation = None
        stack_unit = None
        if stack:
            if levels is None:  # manifest file
                metas, stack_unit, error = parse_stack_file(path)
                if error:
                    return error
            else:               # inline levels from the command line
                metas = sorted(levels, key=lambda meta: meta["ppu"] or 0)
                for meta in metas:
                    if not meta["ppu"] or meta["ppu"] <= 0:
                        return "ERR missing ppu for %s" % meta["path"]
                    if not os.path.isfile(meta["path"]):
                        return "ERR no such file: %s" % meta["path"]
            levels = []
            for meta in metas:
                try:
                    pixbuf = GdkPixbuf.Pixbuf.new_from_file(meta["path"])
                    pixbuf = pixbuf.apply_embedded_orientation() or pixbuf
                except GLib.Error as exc:
                    return "ERR %s: %s" % (meta["path"], exc.message)
                levels.append(dict(meta, pixbuf=pixbuf))
        else:
            info = GdkPixbuf.Pixbuf.get_file_info(path)
            fmt = info[0] if isinstance(info, tuple) else info
            if fmt is None:
                return "ERR unsupported image format: %s" % path
            try:
                if fmt.get_name() == "gif":
                    animation = GdkPixbuf.PixbufAnimation.new_from_file(path)
                    pixbuf = None
                else:
                    pixbuf = GdkPixbuf.Pixbuf.new_from_file(path)
                    pixbuf = pixbuf.apply_embedded_orientation() or pixbuf
            except GLib.Error as exc:
                return "ERR %s: %s" % (path, exc.message)
            levels = [{"path": path, "ppu": 1.0, "center": (0.0, 0.0),
                       "pixbuf": pixbuf}]

        self.reset_layers()  # a comparison ends with the next image
        self.path = path
        self.stack_mode = stack
        self.levels = levels
        self.level_index = 0
        self.animation = animation
        self.pixbuf = levels[0]["pixbuf"]
        self.fit_mode = True
        self.view_scale = levels[0]["ppu"]
        self.pending_center = None
        self.rendered_size = None
        self.tile = None
        self.set_ruler_active(False)
        self.clear_annotations()
        self.load_annotations()  # may restore this file's saved ppu/unit
        # PPU/unit precedence: an explicit request field beats the file's
        # saved value beats the stack manifest beats stickiness (the value
        # kept from the previous image).
        if stack_unit:
            self.unit = stack_unit
        if ppu is not None:
            self.ppu = ppu
        if unit is not None:
            self.unit = unit
        # A request text legend replaces the embedded one (Ctrl+S then
        # persists it); without one the embedded legend restored above
        # stays.  An image legend is display-only, shown in their place.
        if legend_entries is not None:
            self.legend_entries = legend_entries
        # The as-loaded state (request ppu/legend included) is the clean
        # baseline for the title's unsaved marker.
        self.saved_meta = self.serialize_annotations()
        self.anno_dirty = self.anno_notable = False
        self.legend_pixbuf = legend_pixbuf
        self.legend_rendered = None
        if legend_pixbuf is None:
            self.legend_image.clear()  # else fit_legend_column renders it
        self.build_text_legend()
        legend_before = self.legend_width
        self.apply_legend_visibility()
        self.keep_view_width(legend_before)
        if auto_layers and not stack and self.is_png:
            self.open_capture_layers()
        if self.pixbuf is not None:
            if not self.capture_layers:  # compose_view already scaled it
                self.rescale()
        else:
            self.canvas.set_size_request(-1, -1)  # sized by the animation
            self.canvas.move(self.image, 0, 0)
            self.image.set_from_animation(self.animation)
            self.scale_shown = 1.0
            self.update_title()
        self.start_thumb_warm()   # pre-cache this folder for a later "b"
        return "OK"

    def open_capture_layers(self):
        """Keep the main PNG as the document for titles, browsing and
        Ctrl+S. Only the transparent planes participate in the blend."""
        try:
            manifest, specs = capture_planes(
                self.path, self.pixbuf.get_width(), self.pixbuf.get_height())
            if specs is None:
                return
            if manifest.get("merged") is True and self.legend_pixbuf is None \
                    and layer_legend_rows(specs[0]["path"], self.legend_entries,
                                          manifest):
                for spec, plane in zip(specs, reversed(manifest["layers"])):
                    spec["plane"] = plane
            planes, error = self.decode_layers(specs)
            if error:
                raise ValueError(error)
        except (OSError, ValueError, MemoryError) as exc:
            self.show_toast("showing composite only: %s" % exc)
            return
        self.attach_layers(planes, capture=manifest)

    # -- folder browsing ----------------------------------------------------

    def folder_images(self, folder=None):
        """Decodable images in a folder (default: the current file's)."""
        if folder is None:
            folder = os.path.dirname(os.path.abspath(self.path or ""))
        try:
            names = os.listdir(folder)
        except OSError as exc:
            self.show_toast(str(exc))
            return []
        exts = image_extensions()
        names = [name for name in names if not name.startswith(".")
                 and os.path.splitext(name)[1].lstrip(".").lower() in exts]
        names.sort(key=natural_key)
        return [os.path.join(folder, name) for name in names]

    def browse_folder(self, step):
        if self.stack_mode:  # the folder holds the stack's own level images
            self.show_toast("folder browsing is off in stack mode")
            return
        if self.layer_mode and not self.browsable_capture():
            self.show_toast("folder browsing is off while comparing layers")
            return
        files = self.folder_images()
        current = os.path.abspath(self.path or "")
        if current in files:
            start = files.index(current)
        else:  # hidden/renamed current file: enter the list at its sort slot
            key = natural_key(os.path.basename(current))
            below = sum(1 for path in files
                        if natural_key(os.path.basename(path)) < key)
            start = below - 1 if step > 0 else below
        candidates = [files[(start + step * n) % len(files)]
                      for n in range(1, len(files) + 1)] if files else []
        candidates = [path for path in candidates if path != current]
        if not candidates:
            self.show_toast("no other images in this folder")
            return
        if not self.confirm_unsaved():
            return  # keep the image and its unsaved changes
        error = None
        for target in candidates:  # skip over files that fail to decode
            result = self.load(target)
            if result == "OK":
                self.show_toast("(%d/%d) %s"
                                % (files.index(target) + 1, len(files),
                                   os.path.basename(target)))
                return
            error = result
        self.show_toast(error)

    # -- thumbnail browser ("b") -------------------------------------------

    def browser_icon(self, kind):
        """Fixed cells drawn with pixbuf fills (no cairo, and the icon
        theme may be missing on bare X servers): "folder", "up",
        "loading" and "broken"."""
        if kind in self.icon_cache:
            return self.icon_cache[kind]
        size = self.THUMB_SIZE
        icon = GdkPixbuf.Pixbuf.new(GdkPixbuf.Colorspace.RGB, True, 8,
                                    size, int(size * 0.75))
        icon.fill(0x00000000)
        w, h = icon.get_width(), icon.get_height()
        if kind in ("folder", "up"):
            tab_w, tab_h, top = int(w * 0.38), int(h * 0.16), int(h * 0.08)
            body_top = top + tab_h - 2
            edge, face = 0x8A6D1EFF, 0xE8C15AFF
            icon.new_subpixbuf(4, top, tab_w, tab_h).fill(edge)
            icon.new_subpixbuf(5, top + 1, tab_w - 2, tab_h - 2).fill(face)
            icon.new_subpixbuf(4, body_top, w - 8, h - body_top - 2) \
                .fill(edge)
            icon.new_subpixbuf(5, body_top + 1, w - 10,
                               h - body_top - 4).fill(face)
            if kind == "up":  # a darker chevron block pointing up
                icon.new_subpixbuf(w // 2 - 6, body_top + 8, 12,
                                   h - body_top - 18).fill(edge)
                icon.new_subpixbuf(w // 2 - 12, body_top + 14, 24,
                                   6).fill(edge)
        else:
            shade = 0x555555FF if kind == "broken" else 0x777777FF
            icon.new_subpixbuf(4, 2, w - 8, h - 4).fill(0x333333FF)
            icon.new_subpixbuf(5, 3, w - 10, h - 6).fill(shade)
        self.icon_cache[kind] = icon
        return icon

    def enter_browser(self, folder=None, select=None):
        """Switch to the thumbnail browser (one folder at a time)."""
        if folder is None:
            folder = os.path.dirname(os.path.abspath(self.path or "")) \
                or os.getcwd()
        self.browser_active = True
        self.view_area.hide()
        self.browser_box.set_no_show_all(False)
        self.browser_box.show_all()
        self.populate_browser(folder, select)
        self.browser_view.grab_focus()

    def leave_browser(self):
        """Back to the image screen (only reachable with an image)."""
        self.reset_thumb_work()
        self.browser_active = False
        self.browser_box.hide()
        self.view_area.show()
        self.scroll.grab_focus()  # keys go to the image view again
        self.update_title()
        self.pump_warm()   # resume any cache warming the browser paused

    def update_browser_crumbs(self, folder):
        """Rebuild the path bar: a flat button per component, each a
        direct jump; clicking the current (bold) one re-reads it."""
        for child in self.browser_crumbs.get_children():
            child.destroy()
        parts = []
        path = folder
        while True:
            head, tail = os.path.split(path)
            if not tail:              # reached the root ("/")
                parts.append((head or path, head or path))
                break
            parts.append((tail, path))
            if head == path:          # safety net against odd paths
                break
            path = head
        parts.reverse()
        for index, (name, target) in enumerate(parts):
            if index and not parts[index - 1][0].endswith(os.sep):
                self.browser_crumbs.pack_start(
                    Gtk.Label(label=os.sep), False, False, 0)
            button = Gtk.Button(label=name)
            button.set_relief(Gtk.ReliefStyle.NONE)
            button.set_can_focus(False)  # keys stay on the icon view
            if target == folder:
                button.get_child().set_markup(
                    "<b>%s</b>" % GLib.markup_escape_text(name))
            button.connect("clicked",
                           lambda _b, p=target: self.populate_browser(p))
            self.browser_crumbs.pack_start(button, False, False, 0)
        self.browser_crumbs.show_all()

    def populate_browser(self, folder, select=None):
        """One os.scandir deep: subfolders first, then this folder's
        images.  The scan runs on a worker thread and the rows land via
        idle_add: enumerating a huge folder must not freeze the UI, and
        NFS dirents often carry no d_type, degrading is_dir() to one
        stat round trip per file.  The ".." row goes up at once and
        subfolders stream in as the walk finds them, so a slow folder
        can be left or descended while it still reads; the images land
        together at the end, and their thumbnails then stream in the
        same way."""
        folder = os.path.abspath(folder)
        self.browser_folder = folder
        self.browser_store.clear()
        self.browser_dir_keys = []  # natural_key of each shown subfolder
        self.reset_thumb_work()
        # The browser itself fills this folder's cache; pending warm work
        # is dropped so the workers belong to the visible screen.
        del self.warm_queue[:]
        self.warm_folder = folder
        self.scan_generation += 1
        self.window.set_title("%s - %s" % (folder, APP_TITLE))
        self.update_browser_crumbs(folder)
        self.browser_status.set_text("reading...")
        parent = os.path.dirname(folder)
        if parent and parent != folder:
            self.browser_store.append(
                [self.browser_icon("up"), "..", parent, True])
        threading.Thread(
            target=self.scan_folder_job, name="fe-scan", daemon=True,
            args=(self.scan_generation, folder, select,
                  image_extensions())).start()

    def scan_folder_job(self, gen, folder, select, exts):
        """Worker thread: enumerate and classify one folder, plus the
        cloud-placeholder flags for the decode order (one stat per
        image).  Touches only the filesystem; the store is left to the
        main loop.  Subfolders are handed over one by one as they turn
        up, everything else once the walk is done."""
        error = None
        image_names = []
        try:
            for entry in os.scandir(folder):
                if gen != self.scan_generation:
                    return          # superseded: drop the walk half-way
                name = entry.name
                if name.startswith("."):
                    continue
                try:
                    is_dir = entry.is_dir()
                except OSError:
                    is_dir = False
                if is_dir:
                    GLib.idle_add(self.deliver_folder_dir, gen, folder,
                                  name)
                elif os.path.splitext(name)[1].lstrip(".").lower() in exts:
                    image_names.append(name)
        except OSError as exc:
            error = "cannot read folder: %s" % exc
        image_names.sort(key=natural_key)
        dataless = set()
        for name in image_names:
            if gen != self.scan_generation:
                return
            if self.file_is_dataless(os.path.join(folder, name)):
                dataless.add(name)
        GLib.idle_add(self.deliver_folder_scan, gen, folder, select,
                      image_names, dataless, error)

    def deliver_folder_dir(self, gen, folder, name):
        """Main loop: one subfolder found mid-scan, inserted at its
        sorted slot right away.  The images only land after the last of
        these (idle callbacks fire in post order), so the row indices
        the thumbnail queue keeps stay stable."""
        if gen != self.scan_generation or not self.browser_active \
                or folder != self.browser_folder:
            return False
        key = natural_key(name)
        index = bisect.bisect_left(self.browser_dir_keys, key)
        self.browser_dir_keys.insert(index, key)
        offset = len(self.browser_store) - len(self.browser_dir_keys) + 1
        self.browser_store.insert(
            offset + index, [self.browser_icon("folder"), name,
                             os.path.join(folder, name), True])
        return False

    def deliver_folder_scan(self, gen, folder, select, image_names,
                            dataless, error):
        """Main loop: finish the browser rows from a completed scan; a
        stale scan (folder changed again, browser left) is dropped."""
        if gen != self.scan_generation or not self.browser_active \
                or folder != self.browser_folder:
            return False
        if error:
            self.browser_status.set_text(error)
        images = [os.path.join(folder, name) for name in image_names]
        cursor = None
        for path in images:
            row = len(self.browser_store)
            self.browser_store.append(
                [self.browser_icon("loading"), os.path.basename(path),
                 path, False])
            self.thumb_queue.append((row, path))
            if select and os.path.abspath(select) == os.path.abspath(path):
                cursor = row
        # Cloud placeholders decode last (each blocks a worker on an
        # on-demand download), so the locally-present thumbnails are not
        # stuck queued behind them.  Stable: natural order within groups.
        self.thumb_queue.sort(
            key=lambda rp: os.path.basename(rp[1]) in dataless)
        self.pump_thumbs()
        if cursor is not None:
            tree_path = Gtk.TreePath(cursor)
            self.browser_view.select_path(tree_path)
            self.browser_view.set_cursor(tree_path, None, False)
            GLib.idle_add(self.browser_view.scroll_to_path,
                          tree_path, True, 0.5, 0.5)
        if not error:
            ndirs = len(self.browser_dir_keys)
            self.browser_status.set_text(
                "%d folder%s, %d image%s   "
                "(Enter opens, Ctrl+click picks more and c compares them,"
                " BackSpace up, Esc back, q quits)"
                % (ndirs, "" if ndirs == 1 else "s",
                   len(images), "" if len(images) == 1 else "s"))
        return False

    def reset_thumb_work(self):
        """Drop queued thumbnails and orphan the in-flight decodes: the
        generation bump makes their results land stale and be discarded."""
        del self.thumb_queue[:]
        self.thumb_generation += 1

    def pump_thumbs(self):
        """(Re)arm the idle dispatcher unless it is already running."""
        if self.thumb_source is None and self.thumb_queue \
                and self.browser_active:
            self.thumb_source = GLib.idle_add(self.on_thumb_idle)

    def on_thumb_idle(self):
        """Hand one queue entry to a worker thread per idle pass, up to
        THUMB_PARALLEL in flight.  gdk-pixbuf's own async decoders turn
        out to run effectively serially, so a small pool of plain
        threads decoding synchronously (the C decode releases the GIL)
        is what actually parallelizes; deliver_thumb marshals the result
        back and pumps the next as slots free up."""
        if not self.browser_active or not self.thumb_queue \
                or self.thumb_pending >= self.THUMB_PARALLEL:
            self.thumb_source = None
            return False
        if self.thumb_pool is None:
            self.thumb_pool = ThreadPoolExecutor(
                max_workers=self.THUMB_PARALLEL, thread_name_prefix="fe-thumb")
        row, path = self.pop_thumb()
        self.thumb_pending += 1
        gen = self.thumb_generation
        self.thumb_pool.submit(self.decode_thumb_job, row, path, gen)
        return True

    def decode_thumb_job(self, row, path, gen):
        """Worker thread: cache lookup, else a synchronous decode, then
        cache-fill.  Touches only gdk-pixbuf and the filesystem (both
        thread-safe); the ListStore is left to the main loop.  Always
        delivers exactly once, so an unexpected error frees the slot
        instead of stalling the pipeline."""
        thumb = None
        try:
            thumb, mtime = self.load_thumb_cache(path)
            if thumb is None:
                decoded = GdkPixbuf.Pixbuf.new_from_file_at_scale(
                    path, self.THUMB_CACHE, self.THUMB_CACHE, True)
                decoded = decoded.apply_embedded_orientation() or decoded
                if mtime is not None and self.worth_caching(path):
                    self.save_thumb_cache(path, decoded, mtime)
                thumb = self.fit_thumb(decoded)
        except Exception:       # broken image, race, decode bug: show broken
            thumb = None
        GLib.idle_add(self.deliver_thumb, row, thumb, gen)

    def deliver_thumb(self, row, thumb, gen):
        """Main loop: fill the cell (or a broken icon) and free the slot.
        Stale results from a since-changed folder are dropped."""
        self.thumb_pending -= 1
        if gen == self.thumb_generation and self.browser_active:
            self.set_thumb(row, thumb if thumb is not None
                           else self.browser_icon("broken"))
        self.pump_thumbs()
        return False

    def pop_thumb(self):
        """Next queue entry, preferring rows scrolled into view so the
        user watches their own screen fill first."""
        try:
            rng = self.browser_view.get_visible_range()
        except (TypeError, ValueError):
            rng = None              # return shape varies across minors
        if rng and isinstance(rng[0], bool):
            rng = rng[1:] if rng[0] else None
        if rng:
            lo = rng[0].get_indices()[0]
            hi = rng[1].get_indices()[0]
            for i, (row, _) in enumerate(self.thumb_queue):
                if lo <= row <= hi:
                    return self.thumb_queue.pop(i)
        return self.thumb_queue.pop(0)

    def set_thumb(self, row, thumb):
        if row < len(self.browser_store):
            self.browser_store[row][0] = thumb

    def fit_thumb(self, thumb):
        """Scale a decoded or cached thumbnail into the browser cell."""
        w, h = thumb.get_width(), thumb.get_height()
        scale = min(float(self.THUMB_SIZE) / w, float(self.THUMB_SIZE) / h)
        if abs(scale - 1.0) < 1e-6:
            return thumb
        return thumb.scale_simple(max(1, int(w * scale)),
                                  max(1, int(h * scale)),
                                  GdkPixbuf.InterpType.BILINEAR)

    def thumb_cache_name(self, path):
        """freedesktop thumbnail location: md5 of the file URI under
        ~/.cache/thumbnails.  Sharing the spec cache means folders the
        user already browsed with eog/nautilus show instantly here, and
        our thumbnails help those tools in return."""
        uri = GLib.filename_to_uri(os.path.abspath(path), None)
        # FIPS-mode hosts refuse md5: the ValueError is caught by the
        # callers and thumbnails just stay session-local there.
        name = hashlib.md5(uri.encode("utf-8")).hexdigest() + ".png"
        root = os.environ.get("XDG_CACHE_HOME") \
            or os.path.join(os.path.expanduser("~"), ".cache")
        return os.path.join(root, "thumbnails"), name, uri

    def load_thumb_cache(self, path):
        """Return (thumbnail, mtime-string).  The thumbnail is None
        when missing or stale; mtime rides along so the decode path can
        fill the cache without a second stat."""
        try:
            mtime = str(int(os.stat(path).st_mtime))
        except OSError:
            return None, None
        try:
            root, name, _uri = self.thumb_cache_name(path)
        except (GLib.Error, ValueError):
            return None, mtime
        for level in ("normal", "large"):
            cached = os.path.join(root, level, name)
            if not os.path.exists(cached):
                continue
            try:
                thumb = GdkPixbuf.Pixbuf.new_from_file(cached)
            except GLib.Error:
                continue
            if thumb.get_option("tEXt::Thumb::MTime") == mtime:
                return self.fit_thumb(thumb), mtime
        return None, mtime

    def save_thumb_cache(self, path, thumb, mtime):
        """Write a spec-compliant "normal" thumbnail (Thumb:: keys,
        mode 0600, atomic rename).  Failure only costs persistence."""
        try:
            root, name, uri = self.thumb_cache_name(path)
            folder = os.path.join(root, "normal")
            os.makedirs(folder, 0o700, exist_ok=True)
            # Include the thread id: several workers cache in parallel.
            tmp = os.path.join(folder, "%s.%d.%d.tmp"
                               % (name, os.getpid(), threading.get_ident()))
            thumb.savev(tmp, "png",
                        ["tEXt::Thumb::URI", "tEXt::Thumb::MTime"],
                        [uri, mtime])
            os.chmod(tmp, 0o600)
            os.replace(tmp, os.path.join(folder, name))
        except (GLib.Error, OSError, ValueError):
            pass

    @staticmethod
    def file_is_dataless(path):
        """Cloud-placeholder heuristic: the on-disk blocks cover far less
        than the file size (iCloud optimized storage, and likewise thin
        network files).  Reading one stalls on an on-demand download, so
        background work steers around them.  Sparse or transparently
        compressed files can match too -- being deferred or left uncached
        is harmless there."""
        try:
            st = os.stat(path)
        except OSError:
            return False
        blocks = getattr(st, "st_blocks", None)
        if blocks is None or st.st_size < 65536:
            return False
        return blocks * 512 < st.st_size // 2

    def worth_caching(self, path):
        """Cache only images larger than the thumbnail itself: tiny
        files decode instantly, and an upscaled cache entry would look
        soft in other spec users (nautilus, eog)."""
        info = GdkPixbuf.Pixbuf.get_file_info(path)
        if not info or info[0] is None:
            return False
        return info[1] > self.THUMB_CACHE or info[2] > self.THUMB_CACHE

    # -- background cache warming (image mode) ---------------------------

    def start_thumb_warm(self):
        """Queue the viewed image's folder for thumbnail cache warming.
        Runs through the same worker pool as the browser but from a
        LOW-priority idle, so it never competes with an open browser or
        foreground work; a folder is warmed at most once per visit."""
        if self.stack_mode or not self.path:
            return
        folder = os.path.dirname(os.path.abspath(self.path))
        if folder == self.warm_folder:
            return   # already warmed or warming
        self.warm_folder = folder
        self.warm_queue = self.folder_images(folder)
        self.pump_warm()

    def pump_warm(self):
        if self.warm_source is None and self.warm_queue \
                and not self.browser_active:
            self.warm_source = GLib.idle_add(
                self.on_warm_idle, priority=GLib.PRIORITY_LOW)

    def on_warm_idle(self):
        if self.browser_active or not self.warm_queue \
                or self.warm_pending >= self.THUMB_PARALLEL:
            self.warm_source = None
            return False
        if self.thumb_pool is None:
            self.thumb_pool = ThreadPoolExecutor(
                max_workers=self.THUMB_PARALLEL, thread_name_prefix="fe-thumb")
        path = self.warm_queue.pop(0)
        self.warm_pending += 1
        self.thumb_pool.submit(self.warm_thumb_job, path)
        return True

    def warm_thumb_job(self, path):
        """Worker thread: make sure the spec cache holds a fresh thumbnail
        for path; the pixbuf itself is discarded.  Same decode/cache steps
        as the browser's decode_thumb_job, minus the delivery."""
        try:
            thumb, mtime = self.load_thumb_cache(path)
            if thumb is None and not self.file_is_dataless(path):
                # a cloud placeholder is left alone: speculative warming
                # must not force a bulk download of the whole folder
                decoded = GdkPixbuf.Pixbuf.new_from_file_at_scale(
                    path, self.THUMB_CACHE, self.THUMB_CACHE, True)
                decoded = decoded.apply_embedded_orientation() or decoded
                if mtime is not None and self.worth_caching(path):
                    self.save_thumb_cache(path, decoded, mtime)
        except Exception:   # broken image: the browser will mark it later
            pass
        GLib.idle_add(self.on_warm_done)

    def on_warm_done(self):
        self.warm_pending -= 1
        self.pump_warm()
        return False

    def on_browser_activate(self, view, tree_path):
        row = self.browser_store[tree_path]
        target, is_dir = row[2], row[3]
        if is_dir:
            self.populate_browser(target)
            return
        current = os.path.abspath(self.path) if self.path else None
        if current == os.path.abspath(target) and self.pixbuf is not None:
            self.leave_browser()  # the image already on screen
            return
        if not self.confirm_unsaved():
            return
        result = self.load(target)
        if result == "OK":
            self.leave_browser()
        else:
            self.browser_status.set_text(result)

    def browser_picked(self):
        """The images selected in the browser, in display order."""
        picked = []
        for tree_path in self.browser_view.get_selected_items():
            row = self.browser_store[tree_path]
            if not row[3]:  # folders do not stack
                picked.append((tree_path.get_indices()[0], row[2]))
        return [path for _, path in sorted(picked)]

    def compare_selected(self):
        """Browser "c": open the selected images as layers, the first in
        the list at the bottom."""
        paths = self.browser_picked()
        if len(paths) < 2:
            self.browser_status.set_text(
                "pick two or more images to compare (Ctrl+click), then c")
            return
        if not self.confirm_unsaved():
            return
        result = self.open_request(paths[0], layers=[
            {"path": path, "opacity": None, "offset": None}
            for path in paths])
        if result != "OK":
            self.browser_status.set_text(result)

    def image_size(self):
        if self.pixbuf is not None:
            return self.pixbuf.get_width(), self.pixbuf.get_height()
        return self.animation.get_width(), self.animation.get_height()

    def set_initial_size(self):
        work = workarea_size()
        max_w, max_h = [int(v * 0.9) for v in work]
        # a small image still opens in a window of WINDOW_MIN (centered
        # in the view), unless the screen itself is smaller
        min_w, min_h = [min(m, v) for m, v in zip(self.WINDOW_MIN, work)]
        img_w, img_h = self.image_size()
        # Measured before the window's show_all: with its items still
        # hidden the bar would measure 0 px and the view come out short.
        self.menubar.show_all()
        menu_h = self.menubar.get_preferred_height()[1]

        def fit_scale(legend_w):
            # Follow the image's aspect ratio so the window opens
            # without large empty margins on either axis; a legend
            # takes a column at the right, the image fits what it leaves.
            return min(float(max(max_w - legend_w, 1)) / img_w,
                       float(max_h) / img_h, 1.0)

        legend_w, legend_h = self.fit_legend_column(max_h)
        scale = fit_scale(legend_w)
        view_h = int(img_h * scale) + 4
        if legend_w and self.legend_pixbuf is None:
            # A text legend wraps into columns at the picture's height,
            # like fe_embed's export panel, instead of stretching the
            # window; an image legend taller than the picture makes the
            # window taller (up to the same cap).
            view_h = max(view_h, min_h - menu_h)
            legend_w, legend_h = self.fit_legend_column(view_h)
            scale = fit_scale(legend_w)
        self.window.set_default_size(
            max(int(img_w * scale) + 4 + legend_w, min_w),
            max(max(view_h, legend_h) + menu_h, min_h))

    def keep_view_width(self, legend_before):
        """After an open: the legend column came, went or changed width
        (legend_before = its width until now).  Widen or narrow the
        window by as much, so the view keeps its size and the legend
        gets room of its own - as far as the work area allows, and
        never narrower than WINDOW_MIN (the view then keeps the rest).
        A maximized, tiled or fullscreen window stays: the view gives
        way.  "i" and Tab never resize: they only lend the column's
        room to the view."""
        delta = self.legend_width - legend_before
        win = self.window.get_window()
        if not delta or win is None or not self.window.get_mapped():
            return  # the first open: set_initial_size plans the window
        state = win.get_state()
        for name in ("MAXIMIZED", "FULLSCREEN", "TILED"):
            flag = getattr(Gdk.WindowState, name, None)
            if flag is not None and state & flag:
                return
        # A resize not yet answered by the window manager (remote X is
        # slow, and browsing loads fast) is the base for the next one.
        width, height = self.resize_target or self.window.get_size()
        if delta > 0:
            target = min(width + delta,
                         max(width, int(workarea_size()[0] * 0.9)))
        else:  # never below the opening minimum (unless already so)
            floor = min(self.WINDOW_MIN[0], workarea_size()[0])
            target = max(width + delta, min(width, floor))
        if target != width:
            self.resize_from = self.window.get_size()
            self.resize_target = (target, height)
            self.window.resize(target, height)

    def on_configure(self, widget, event):
        # the window manager answered (or the user resized): sizes from
        # here on start from the real one
        if self.resize_target is not None \
                and self.window.get_size() != self.resize_from:
            self.resize_target = self.resize_from = None
        return False

    # -- scaling -----------------------------------------------------------

    def rescale(self, alloc=None):
        if self.pixbuf is None:
            return
        img_w, img_h = self.pixbuf.get_width(), self.pixbuf.get_height()
        if self.fit_mode:
            if alloc is None:
                alloc = self.scroll.get_allocation()
            if alloc.width < 2 or alloc.height < 2:
                scale = 1.0  # not realized yet; size-allocate will re-fit
            else:
                scale = min((alloc.width - 2.0) / img_w,
                            (alloc.height - 2.0) / img_h, 1.0)
        else:
            scale = self.view_scale / self.active_level()["ppu"]
            scale = max(self.ZOOM_MIN, min(scale, self.ZOOM_MAX))
            if scale > 1:  # a box zoom or a stack level switch lands
                scale = self.ladder_floor(scale)  # between the rungs
        width = max(1, int(round(img_w * scale)))
        height = max(1, int(round(img_h * scale)))
        if (width, height) == self.rendered_size:
            return
        self.rendered_size = (width, height)
        self.scale_shown = scale
        self.canvas.set_size_request(width, height)
        self.update_tile(force=True)
        self.update_title()
        self.update_view_overlays()

    def update_tile(self, force=False):
        """Put the rendered pixels on the canvas.  Up to TILE_WHOLE_MAX
        the whole image is one piece; a larger rendering is cut to the
        viewport plus TILE_MARGIN around it, re-cut once scrolling
        leaves it.  So zooming into a large image never allocates the
        whole scaled picture: a 16-megapixel image at 200% would take a
        64-megapixel buffer plus GTK's copy of it.  Enlarged pixels are
        drawn as plain squares (nearest neighbour, no blending) so every
        image pixel can be read exactly; reductions are smoothed."""
        if self.pixbuf is None or self.rendered_size is None:
            return
        rend_w, rend_h = self.rendered_size
        if rend_w * rend_h <= self.TILE_WHOLE_MAX:
            need = want = (0, 0, rend_w, rend_h)
        else:
            need = self.visible_rect()
            m = self.TILE_MARGIN
            x0, y0 = max(0, need[0] - m), max(0, need[1] - m)
            want = (x0, y0,
                    min(rend_w, need[0] + need[2] + m) - x0,
                    min(rend_h, need[1] + need[3] + m) - y0)
        tile = self.tile
        if not force and tile is not None and tile[0] is self.pixbuf \
                and tile[1] == self.rendered_size:
            x, y, w, h = tile[2]
            if x <= need[0] and y <= need[1] \
                    and need[0] + need[2] <= x + w \
                    and need[1] + need[3] <= y + h:
                return
        x, y, w, h = want
        img_w, img_h = self.pixbuf.get_width(), self.pixbuf.get_height()
        interp = GdkPixbuf.InterpType.NEAREST if rend_w > img_w \
            else GdkPixbuf.InterpType.BILINEAR
        if (rend_w, rend_h) == (img_w, img_h):
            piece = self.pixbuf if (w, h) == (img_w, img_h) \
                else self.pixbuf.new_subpixbuf(x, y, w, h)
        elif (w, h) == (rend_w, rend_h):
            piece = self.pixbuf.scale_simple(w, h, interp)
        else:
            # The same pixels scale_simple() would give for this part.
            piece = GdkPixbuf.Pixbuf.new(GdkPixbuf.Colorspace.RGB,
                                         self.pixbuf.get_has_alpha(), 8,
                                         w, h)
            if piece is not None:
                self.pixbuf.scale(piece, 0, 0, w, h, -x, -y,
                                  float(rend_w) / img_w,
                                  float(rend_h) / img_h, interp)
        if piece is None:  # allocation failed
            self.tile = None
            self.image.clear()
            self.show_toast("Not enough memory to draw %dx%d pixels"
                            % (w, h))
            return
        marks = emphasis_marks(self.emphasis_seen, (img_w, img_h),
                               self.rendered_size, want)
        if marks:
            if (rend_w, rend_h) == (img_w, img_h):
                piece = piece.copy()     # never into the picture itself
            for mark in marks:
                paint_layer(piece, mark)
        self.tile = (self.pixbuf, self.rendered_size, want)
        self.canvas.move(self.image, x, y)
        self.image.set_from_pixbuf(piece)

    def visible_rect(self):
        """(x, y, w, h) of the rendered image the viewport shows - or
        will show once a pending re-center lands.  The scroller's full
        allocation stands in for the page, so scrollbars never make it
        come out short."""
        rend_w, rend_h = self.rendered_size
        view = self.scroll.get_allocation()
        if self.pending_center is not None:
            px = self.px_from_world(self.pending_center)
            left = px[0] * self.scale_shown - view.width / 2.0
            top = px[1] * self.scale_shown - view.height / 2.0
        else:
            origin = self.image_origin()
            left = self.scroll.get_hadjustment().get_value() - origin[0]
            top = self.scroll.get_vadjustment().get_value() - origin[1]
        x = int(min(max(left, 0), max(rend_w - view.width, 0)))
        y = int(min(max(top, 0), max(rend_h - view.height, 0)))
        return (x, y, min(view.width, rend_w - x),
                min(view.height, rend_h - y))

    def image_origin(self, alloc=None):
        """The rendered image's top-left in the scrolled (canvas parent)
        coordinates: the canvas sits centered while it is smaller than
        the viewport."""
        if alloc is None:
            alloc = self.canvas.get_allocation()
        rend_w, rend_h = self.rendered_size
        return (alloc.x + max(0, (alloc.width - rend_w) // 2),
                alloc.y + max(0, (alloc.height - rend_h) // 2))

    def on_view_moved(self, adjustment):
        self.update_tile()
        self.update_view_overlays()

    def active_level(self):
        return self.levels[self.level_index]

    def current_view_scale(self):
        """Zoom target in screen px per world unit, incl. pending ones."""
        if not self.fit_mode and self.rescale_pending is not None:
            return self.view_scale
        return self.scale_shown * self.active_level()["ppu"]

    def ladder_floor(self, scale):
        """The highest ZOOM_LADDER rung not above scale (>= 1)."""
        scale *= 1 + 1e-9  # 2.9999999 after a ppu round trip is 3
        return float(max(z for z in self.ZOOM_LADDER if z <= scale))

    def ladder_above(self, scale):
        """The lowest ZOOM_LADDER rung above scale (the top one at most)."""
        return float(min([z for z in self.ZOOM_LADDER if z > scale + 1e-6]
                         or [self.ZOOM_LADDER[-1]]))

    def zoom_step(self, direction):
        """+/- and Ctrl+wheel: 1.25x steps below 100% (landing on 100%
        exactly), ZOOM_LADDER rungs above.  Relative to the level shown,
        so a stack level's pixels are the ones enlarged whole."""
        ppu = self.active_level()["ppu"]
        scale = self.current_view_scale() / ppu
        eps = 1e-6
        if direction > 0:
            if scale < 1 - eps:
                scale = min(scale * self.ZOOM_STEP, 1.0)
            else:
                scale = self.ladder_above(scale)
        elif scale > 1 + eps:
            scale = max(z for z in self.ZOOM_LADDER if z < scale - eps)
        else:
            scale /= self.ZOOM_STEP
        self.set_view_scale(scale * ppu)

    def set_view_scale(self, value, center=None):
        """Zoom to value screen px per world unit, about the viewport
        center or the given world point."""
        if self.pixbuf is None:
            return
        self.zoom_center = center
        self.fit_mode = False
        self.view_scale = max(self.ZOOM_MIN * self.levels[0]["ppu"],
                              min(value,
                                  self.ZOOM_MAX * self.levels[-1]["ppu"]))
        # Rescaling a large pixbuf is expensive; render once the burst of
        # zoom events (fast wheel spins) has been consumed instead of once
        # per event.
        if self.rescale_pending is None:
            self.rescale_pending = GLib.idle_add(self.on_rescale_idle)

    def on_rescale_idle(self):
        self.rescale_pending = None
        if self.pixbuf is None:
            return False
        center, self.zoom_center = self.zoom_center, None
        if self.fit_mode:
            self.rescale()
            return False
        if center is None:
            center = self.viewport_center_world()
        index = self.select_level(self.view_scale, center)
        if index != self.level_index:
            self.level_index = index
            self.pixbuf = self.levels[index]["pixbuf"]
            self.rendered_size = None
        self.pending_center = center
        before = self.rendered_size
        self.rescale()
        # Reflect the clamps applied while rendering.
        self.view_scale = self.scale_shown * self.active_level()["ppu"]
        if self.rendered_size == before:
            # No allocation change coming; re-center right away.
            self.apply_pending_center()
        return False

    def select_level(self, view_scale, center):
        """Pick the stack level for a target scale.  Prefer levels that
        cover the whole viewport without upscaling; accept center-only
        coverage rather than stalling below the deepest magnification."""
        if len(self.levels) == 1:
            return 0
        if center is None:
            return self.level_index
        view = self.scroll.get_allocation()
        half_w = view.width / 2.0 / view_scale
        half_h = view.height / 2.0 / view_scale
        eps = 2.0 / view_scale  # tolerate a couple of screen pixels
        full = []
        partial = []
        for i, level in enumerate(self.levels):
            ext_x = level["pixbuf"].get_width() / 2.0 / level["ppu"]
            ext_y = level["pixbuf"].get_height() / 2.0 / level["ppu"]
            dx = abs(center[0] - level["center"][0])
            dy = abs(center[1] - level["center"][1])
            if dx <= ext_x + eps and dy <= ext_y + eps:
                partial.append(i)
                if dx + half_w <= ext_x + eps and dy + half_h <= ext_y + eps:
                    full.append(i)
        for i in full:  # sorted by ppu: lowest sufficient level wins
            if self.levels[i]["ppu"] >= view_scale:
                return i
        # No covering level is sharp enough.  Upscaling one beats showing
        # a partial patch as long as it stays within LEVEL_UPSCALE_MAX.
        if full and view_scale / self.levels[full[-1]]["ppu"] \
                <= self.LEVEL_UPSCALE_MAX:
            return full[-1]
        for i in partial:
            if self.levels[i]["ppu"] >= view_scale:
                return i
        if partial:
            return partial[-1]  # deepest magnification that still covers
        return 0

    # -- world coordinates ---------------------------------------------------

    def world_from_px(self, point, index=None):
        level = self.levels[self.level_index if index is None else index]
        pixbuf = level["pixbuf"]
        return ((point[0] - pixbuf.get_width() / 2.0) / level["ppu"]
                + level["center"][0],
                (point[1] - pixbuf.get_height() / 2.0) / level["ppu"]
                + level["center"][1])

    def px_from_world(self, point, index=None):
        level = self.levels[self.level_index if index is None else index]
        pixbuf = level["pixbuf"]
        return ((point[0] - level["center"][0]) * level["ppu"]
                + pixbuf.get_width() / 2.0,
                (point[1] - level["center"][1]) * level["ppu"]
                + pixbuf.get_height() / 2.0)

    def viewport_center_world(self):
        if self.rendered_size is None:
            return None
        origin = self.image_origin()
        hadj = self.scroll.get_hadjustment()
        vadj = self.scroll.get_vadjustment()
        x = hadj.get_value() + hadj.get_page_size() / 2.0 - origin[0]
        y = vadj.get_value() + vadj.get_page_size() / 2.0 - origin[1]
        return self.world_from_px((x / self.scale_shown,
                                   y / self.scale_shown))

    def apply_pending_center(self, alloc=None):
        if self.pending_center is None or self.rendered_size is None:
            return
        center = self.pending_center
        self.pending_center = None
        origin = self.image_origin(alloc)
        px = self.px_from_world(center)
        hadj = self.scroll.get_hadjustment()
        vadj = self.scroll.get_vadjustment()
        hadj.set_value(origin[0] + px[0] * self.scale_shown
                       - hadj.get_page_size() / 2.0)
        vadj.set_value(origin[1] + px[1] * self.scale_shown
                       - vadj.get_page_size() / 2.0)

    def on_image_allocate(self, widget, allocation):
        # Fires after a rescaled/swapped pixbuf got its new allocation and
        # the scroll adjustments were refreshed; safe to re-center now.
        self.apply_pending_center(allocation)
        self.update_tile()
        self.queue_legend_place()  # the picture's edge moved

    @staticmethod
    def shorten_path(path):
        """Very long paths on one short line: keep the head and tail."""
        if len(path) > 72:
            return path[:24] + "…" + path[-47:]
        return path

    def update_title(self):
        name = os.path.basename(self.path or "")
        if self.capture_layers:
            count = len(self.layers)
            if self.merge_base_legend is not None:
                name += " (merged, %d layers)" % count
            else:
                name += " (1 layer)" if count == 1 else " (%d layers)" % count
        elif self.layer_mode:  # the base's name: its annotations are shown
            if len(self.layers) == 2:
                name += " + " + os.path.basename(self.layers[1]["path"])
            else:
                name += " + %d layers" % (len(self.layers) - 1)
        if self.anno_notable:
            name = "*" + name  # unsaved changes beyond mere rulers
        self.window.set_title("%s - %s" % (name, APP_TITLE))
        # the path readout follows the selected layer
        full = self.layers[self.layer_active]["path"] if self.layer_mode \
            else self.path or ""
        shown = self.shorten_path(full)
        self.path_tooltip = full if shown != full else None
        self.path_label.set_text(shown)
        self.update_status()

    def update_status(self):
        """Scale/size/ppu readout at the bottom-left, styled like the
        help strip; the title only carries the file name."""
        value = '<span foreground="#ffd819" weight="bold">%s</span>'
        img_w, img_h = self.image_size()
        parts = []
        if self.stack_mode:
            level = self.active_level()
            parts.append(value % ("%d/%d" % (self.level_index + 1,
                                             len(self.levels)))
                         + " " + GLib.markup_escape_text(
                             os.path.basename(level["path"])))
        elif self.layer_mode:  # the size that follows is the composite's
            layer = self.layers[self.layer_active]
            parts.append("layer " + value % self.active_layer_text()
                + " " + GLib.markup_escape_text(
                    os.path.basename(layer["path"])))
            res = self.diff_result if self.diff_mode else None
            if res is not None:
                parts.append("diff " + value % (
                    "no overlap" if res["overlap"] is None
                    else "%s px" % format(res["count"], ",")
                    if res["count"] else "identical"))
        parts.append(value % ("%dx%d" % (img_w, img_h)))
        if self.animation is not None:
            parts.append("animation")
        else:
            parts.append(value % ("%d%%" % round(self.scale_shown * 100)))
            ppu = self.active_level()["ppu"] if self.stack_mode else self.ppu
            if ppu:
                parts.append(value % self.trim_decimal(ppu, 4) + " px/"
                             + GLib.markup_escape_text(self.unit))
        self.status_label.set_markup(" · ".join(parts))

    # -- layer comparison (Ctrl+L, -c) ---------------------------------------

    def decode_layers(self, specs):
        """Decode the images of layer specs ({path, opacity, offset}):
        ([(spec, pixbuf)], None), or (None, error) at the first that
        fails.  An animation stacks as its first frame."""
        decoded = []
        for spec in specs:
            path = spec["path"]
            if not os.path.isfile(path):
                return None, "ERR no such file: %s" % path
            try:
                pixbuf = GdkPixbuf.Pixbuf.new_from_file(path)
                pixbuf = pixbuf.apply_embedded_orientation() or pixbuf
            except GLib.Error as exc:
                return None, "ERR %s: %s" % (path, exc.message)
            decoded.append((spec, pixbuf))
        return decoded, None

    @staticmethod
    def new_layer(path, pixbuf, index, spec=None):
        """A layer dict.  Without an explicit opacity every layer weighs
        the same in the blend: the k-th from the bottom (0-based) covers
        1/(k+1) of what lies below it - 100, 50, 33, 25 ... percent."""
        spec = spec or {}
        opacity = spec.get("opacity")
        if opacity is None:
            opacity = int(round(100.0 / (index + 1)))
        layer = {"path": os.path.abspath(path), "pixbuf": pixbuf,
                 "visible": True, "opacity": opacity,
                 "offset": tuple(spec.get("offset") or (0, 0))}
        if "plane" in spec:
            layer["plane"] = spec["plane"]
        return layer

    def browsable_capture(self):
        """Keep ,/. for DRC sequences until Ctrl+L adds a comparison."""
        return self.capture_layers and self.merge_base_legend is None and not any(
            layer.get("added") for layer in self.layers)

    def attach_layers(self, decoded, base_spec=None, capture=None):
        """Stack decoded images [(spec, pixbuf)] over the view, the last
        one on top; the first time, the image on screen becomes layer 1,
        the base.  The newest layer ends up selected."""
        if self.stack_mode:
            return "ERR layers need a single image, not a stack"
        if self.pixbuf is None:
            if self.animation is None:
                return "ERR no image to stack layers on"
            # an animated base compares as its first frame
            still = self.animation.get_static_image()
            self.animation = None
            self.levels[0]["pixbuf"] = self.pixbuf = still
            self.rendered_size = None
        opening = not self.layer_mode
        if opening:
            self.capture_layers = (capture is not None or
                                   self.merge_base_legend is not None)
            if self.capture_layers:
                (base_spec, base), decoded = decoded[0], decoded[1:]
                base_path = base_spec["path"]
            else:
                base, base_path = self.levels[0]["pixbuf"], self.path
            self.layers = [self.new_layer(base_path, base, 0, base_spec)]
            if self.legend_pixbuf is None and "plane" not in self.layers[0]:
                self.legend_row_by_path = layer_legend_rows(
                    base_path, self.legend_entries, capture)
            self.layer_mode = True
            self.layer_panel_visible = True
            # the single image's own frame, so the view holds still
            # unless the new layers stick out of it
            self.layer_geom = ((0, 0, base.get_width(), base.get_height()),
                               (0, 0))
        for spec, pixbuf in decoded:
            layer = self.new_layer(spec["path"], pixbuf, len(self.layers), spec)
            if self.capture_layers and capture is None and "plane" not in spec:
                layer["added"] = True
            self.layers.append(layer)
        if opening and self.capture_layers and self.layer_options:
            try:
                self.layers = apply_layer_options(
                    self.layers, self.layer_rows_in_legend(),
                    self.legend_entries, self.layer_options)
            except (GLib.Error, MemoryError):
                self.show_toast("Not enough memory for --layer-style")
        self.layer_active = len(self.layers) - 1
        self.rebuild_layer_controls()
        self.compose_view()
        return "OK"

    def reset_layers(self):
        """Drop the comparison state (load() of the next image)."""
        if self.layer_pending is not None:
            GLib.source_remove(self.layer_pending)
            self.layer_pending = None
        if self.diff_pending is not None:
            GLib.source_remove(self.diff_pending)
            self.diff_pending = None
        self.layer_mode = False
        self.capture_layers = False
        self.merge_base_legend = None
        self.layers = []
        self.legend_row_by_path = {}
        self.layer_by_legend_row = {}
        self.composed = self.layer_ink = None
        self.emphasis_seen = []
        self.layer_active = 0
        self.layer_align = False
        self.layer_drag = None
        self.layer_geom = None
        self.diff_mode = False
        self.diff_result = None     # frees the tint mask
        self.diff_index = -1
        self.diff_drawn = None
        self.diff_image.hide()
        self.layer_rows = []
        for child in self.layer_grid.get_children():
            child.destroy()
        self.layer_frame.hide()
        self.sync_legend_layers()   # the entries read as plain again

    def leave_layer_mode(self):
        """Back to the base image alone, once the others are removed.
        Its coordinates never changed, so the view keeps its spot."""
        world = None
        if not self.fit_mode and self.rendered_size is not None:
            world = self.pending_center or self.viewport_center_world()
        base = self.layers[0]["pixbuf"]
        self.reset_layers()
        level = self.levels[0]
        level["pixbuf"] = self.pixbuf = base
        level["center"] = (0.0, 0.0)
        self.snap_cache = self.snap_last = None
        self.anno_drawn = self.ruler_drawn = self.hint_drawn = None
        self.pending_center = world
        before = self.rendered_size
        self.rendered_size = None
        self.rescale()
        if world is not None and self.rendered_size == before:
            self.apply_pending_center()
        self.set_viewport_cursor(self.tool_cursor())
        self.update_mode_toast()

    def compose_view(self):
        """Rebuild the composite (compose_layers, the same picture a
        --composite writes) and put it on screen.  The canvas grows and
        shrinks with the layer positions; while zoomed in, the spot of
        the layout under the view center stays put, so a moved layer
        slides and everything else holds still."""
        if not self.layer_mode:
            return
        spots, bounds = layer_layout(self.layers)
        geom = (bounds, spots[0])
        moved = geom != self.layer_geom or self.rendered_size is None
        keep = None
        if moved and not self.fit_mode and self.layer_geom is not None:
            world = self.pending_center or self.viewport_center_world()
            if world is not None:
                # world = base pixels about the base center: the same
                # layout point, seen from where the base sits now
                old_x, old_y = self.layer_geom[1]
                keep = (world[0] + old_x - spots[0][0],
                        world[1] + old_y - spots[0][1])
        level = self.levels[0]
        backdrop = self.layer_backdrop()
        shown = (spots, bounds, backdrop, [
            (layer_image(layer), layer["visible"], layer["opacity"])
            for layer in self.layers])
        if shown != self.composed:   # else only the emphasis changed
            composite = compose_layers(self.layers, spots, bounds, backdrop)
            if composite is None:
                self.show_toast("Not enough memory to compose %dx%d pixels"
                                % bounds[2:])
                return
            self.composed = shown
            level["pixbuf"] = self.pixbuf = composite
            self.snap_cache = self.snap_last = None  # new pixels to snap to
        self.update_emphasis(spots, bounds)
        level["center"] = layer_center(self.layers, spots, bounds)
        self.layer_geom = geom
        if moved:
            # the world <-> pixel mapping moved: re-place every overlay
            self.anno_drawn = self.ruler_drawn = self.hint_drawn = None
            if keep is not None:
                self.pending_center = keep
            before = self.rendered_size
            self.rendered_size = None
            self.rescale()
            if keep is not None and self.rendered_size == before:
                self.apply_pending_center()  # no new allocation to wait for
        else:
            self.update_tile(force=True)
        self.update_diff()       # the compared pair may have moved
        self.update_title()
        self.sync_layer_panel()

    def update_emphasis(self, spots, bounds):
        """Work out what update_tile marks.  The layers are read for it
        the first time only, and again after one moved, came or went."""
        key = (spots, bounds, [layer["pixbuf"] for layer in self.layers])
        if self.layer_ink is not None and self.layer_ink[0] != key:
            self.layer_ink = None
        self.emphasis_seen = []
        if not any(layer.get("emphasis") for layer in self.layers):
            return
        try:
            if self.layer_ink is None:
                self.layer_ink = (key, ink_planes(self.layers, spots, bounds))
            self.emphasis_seen = seen_planes(self.layers, self.layer_ink[1])
        except MemoryError:
            self.show_toast("Not enough memory to emphasize the layers")

    def layer_backdrop(self):
        """The fill under the composite (0xRRGGBBAA), on screen and so in
        Ctrl+C and Save Composite.  floe2 layer planes - a capture opened
        from its main PNG, a merge, or a comparison linked by layers.json
        - are transparent outside their shapes and show on black, as a
        layout viewer does (stable while comparison images are added or
        removed); any other comparison stays transparent, so the view's
        background shows.  export_composite and save_merged's batch mode
        pick the same for --composite."""
        if self.capture_layers or self.legend_row_by_path:
            return LAYER_BACKDROP
        return 0x00000000

    def refresh_layers(self):
        """Compose once the pending events are handled: a slider drag or
        a held arrow key brings far more changes than can be drawn, so
        only the latest state is composed."""
        if self.layer_pending is None:
            self.layer_pending = GLib.idle_add(self.on_layer_idle)

    def on_layer_idle(self):
        self.layer_pending = None
        self.compose_view()
        return False

    def flush_layers(self):
        """Compose a change still waiting in refresh_layers right now."""
        if self.layer_pending is not None:
            GLib.source_remove(self.layer_pending)
            self.layer_pending = None
            self.compose_view()

    def panel_button(self, text, action, toggle=False):
        """A small layer-panel button that never takes the focus."""
        button = Gtk.ToggleButton() if toggle else Gtk.Button()
        label = Gtk.Label()
        label.set_markup('<span size="small">%s</span>'
                         % GLib.markup_escape_text(text))
        button.add(label)
        button.set_can_focus(False)
        button.connect("toggled" if toggle else "clicked",
                       self.on_panel_button, action)
        return button

    def on_panel_button(self, button, action):
        if not self.layer_syncing:  # set_active() in a sync toggles too
            action()

    def layer_number(self, index):
        """What a layer is called on screen: while the legend lists the
        layers its entry's place from the top, as --layer-style,
        --layer-order and the keys count, else its place from the bottom."""
        if self.legend_lists_layers():
            return self.layer_legend_row(self.layers[index]) + 1
        return index + 1

    def active_layer_text(self):
        """The selected layer's number out of how many, like "3/4"."""
        count = len(self.legend_entries if self.legend_lists_layers()
                    else self.layers)
        return "%d/%d" % (self.layer_number(self.layer_active), count)

    def layer_legend_row(self, layer):
        """The legend row a floe2 plane belongs to, None for other images."""
        if "plane" in layer:
            return layer["plane"]["legend_index"]
        return self.legend_row_by_path.get(layer["path"])

    def rebuild_layer_controls(self):
        """Resolve stable file bindings to current layer numbers. A missing
        or repeated file needs the panel so every layer has its own switch."""
        self.layer_by_legend_row = {}
        for index, layer in enumerate(self.layers):
            row = self.layer_legend_row(layer)
            if row is None or row in self.layer_by_legend_row:
                self.layer_by_legend_row.clear()
                break
            self.layer_by_legend_row[row] = index
        self.build_layer_panel()
        self.apply_layer_panel_visibility()

    def build_layer_panel(self):
        """One panel row per layer, the top one first (as they stack)."""
        for child in self.layer_grid.get_children():
            child.destroy()
        self.layer_rows = [None] * len(self.layers)
        for row, index in enumerate(reversed(range(len(self.layers)))):
            layer = self.layers[index]
            check = Gtk.CheckButton()
            check.set_can_focus(False)
            check.set_active(layer["visible"])
            check.set_tooltip_text("show / hide" + (
                "  (key %d)" % (index + 1) if index < 9 else ""))
            check.connect("toggled", self.on_layer_check, index)
            name = Gtk.Label()
            name.set_xalign(0)
            name.set_max_width_chars(24)
            name.set_ellipsize(Pango.EllipsizeMode.MIDDLE)
            pick = Gtk.EventBox()
            pick.set_visible_window(False)  # the panel backdrop shows
            pick.add(name)
            pick.set_tooltip_text("%s\n%dx%d" % (
                layer["path"], layer["pixbuf"].get_width(),
                layer["pixbuf"].get_height()))
            pick.connect("button-press-event", self.on_layer_pick, index)
            scale = Gtk.Scale.new_with_range(Gtk.Orientation.HORIZONTAL,
                                             0, 100, 1)
            scale.set_digits(0)
            scale.set_draw_value(False)
            scale.set_can_focus(False)
            scale.set_size_request(110, -1)
            scale.set_value(layer["opacity"])
            scale.connect("value-changed", self.on_layer_scale, index)
            percent = Gtk.Label()
            percent.set_width_chars(4)
            percent.set_xalign(1)
            for col, widget in enumerate((check, pick, scale, percent)):
                self.layer_grid.attach(widget, col, row, 1, 1)
            self.layer_rows[index] = (check, name, scale, percent)
        self.layer_grid.show_all()
        self.sync_layer_panel()
        self.fit_layer_panel()

    def layer_offset_text(self):
        dx, dy = self.layers[self.layer_active]["offset"]
        if not dx and not dy:
            return "centered"
        return "offset %+d, %+d px" % (dx, dy)

    def sync_layer_panel(self):
        """Mirror the layer state in the panel widgets (and the legend,
        when it lists the layers)."""
        self.sync_legend_layers()
        if not self.layer_mode or len(self.layer_rows) != len(self.layers):
            return
        self.layer_syncing = True
        try:
            for index, layer in enumerate(self.layers):
                check, name, scale, percent = self.layer_rows[index]
                check.set_active(layer["visible"])
                if int(round(scale.get_value())) != layer["opacity"]:
                    scale.set_value(layer["opacity"])
                active = index == self.layer_active
                color = "#ffd819" if active else \
                    "#f0f0f0" if layer["visible"] else "#8c8c8c"
                name.set_markup('<span foreground="%s"%s>%d  %s</span>' % (
                    color, ' weight="bold"' if active else "", index + 1,
                    GLib.markup_escape_text(
                        os.path.basename(layer["path"]))))
                percent.set_markup(
                    '<span foreground="%s" size="small">%d%%</span>'
                    % (color, layer["opacity"]))
            layer = self.layers[self.layer_active]
            self.layer_info.set_markup(
                '<span foreground="#f0f0f0" size="small">layer %d: %dx%d,'
                ' %s</span>' % (self.layer_active + 1,
                                layer["pixbuf"].get_width(),
                                layer["pixbuf"].get_height(),
                                self.layer_offset_text()))
            self.layer_move_button.set_active(self.layer_align)
            self.layer_center_button.set_sensitive(layer["offset"] != (0, 0))
            self.layer_remove_button.set_sensitive(self.layer_active > 0)
            self.layer_diff_button.set_sensitive(len(self.layers) > 1)
            self.layer_diff_button.set_active(self.diff_mode)
            self.layer_diff_info.set_visible(self.diff_mode)
            self.layer_tol_row.set_visible(self.diff_mode)
            if self.diff_mode:
                self.layer_diff_info.set_markup(
                    '<span foreground="#f0f0f0" size="small">%s</span>'
                    % GLib.markup_escape_text(self.diff_readout()))
            if int(round(self.layer_tol_scale.get_value())) \
                    != self.diff_tolerance:
                self.layer_tol_scale.set_value(self.diff_tolerance)
            self.layer_tol_value.set_markup(
                '<span foreground="#f0f0f0" size="small">%d</span>'
                % self.diff_tolerance)
        finally:
            self.layer_syncing = False

    def apply_layer_panel_visibility(self):
        self.layer_frame.set_visible(self.layer_panel_shown())
        self.fit_layer_panel()

    def fit_layer_panel(self, alloc=None):
        """Size the row list to its content, capped at a share of the
        window height and at the room the buttons leave (a long list
        scrolls)."""
        if not self.layer_frame.get_visible():
            return
        if alloc is None:
            alloc = self.overlay.get_allocation()
        if alloc.height < 2:
            return  # not laid out yet; size-allocate calls back in
        others = [child for child in self.layer_box.get_children()
                  if child is not self.layer_scroll]
        fixed = sum(child.get_preferred_height()[1] for child in others) \
            + self.layer_box.get_spacing() * len(others) + 2 * 7 + 4
        room = alloc.height - self.layer_frame.get_margin_top() - 8 - fixed
        max_h = max(min(int(alloc.height * 0.45), room), 60)
        w_nat = self.layer_grid.get_preferred_width()[1]
        h_nat = self.layer_grid.get_preferred_height_for_width(w_nat)[1]
        request = (w_nat + (14 if h_nat > max_h else 0), min(h_nat, max_h))
        if self.fit_requested.get(self.layer_scroll) != request:
            self.fit_requested[self.layer_scroll] = request
            self.layer_scroll.set_size_request(*request)

    def toggle_layer_panel(self):
        if not self.layer_mode:
            self.show_toast("no layers: Ctrl+L stacks images over this one")
            return
        if self.legend_lists_layers():
            self.show_toast("the legend lists the layers: click an entry"
                            " to show / hide it")
            return
        self.layer_panel_visible = not self.layer_panel_visible
        self.apply_layer_panel_visibility()

    def on_layer_check(self, check, index):
        if not self.layer_syncing:
            self.set_layer_visible(index, check.get_active())

    def on_layer_scale(self, scale, index):
        if not self.layer_syncing:  # the slider's row is the one in use
            self.set_layer_opacity(index, scale.get_value(), select=True)

    def on_layer_pick(self, widget, event, index):
        if event.button == 1 and event.type == Gdk.EventType.BUTTON_PRESS:
            self.select_layer(index)
        return True

    def select_layer(self, index):
        """Make a layer the one the keys and buttons act on."""
        index = max(0, min(index, len(self.layers) - 1))
        if index == self.layer_active:
            return
        self.layer_active = index
        self.layer_drag = None
        self.sync_layer_panel()
        self.update_title()       # the path and status readouts follow
        self.update_mode_toast()
        if self.diff_mode:        # 3+ layers: the compared pair changes
            self.refresh_diff()

    def set_layer_visible(self, index, visible):
        layer = self.layers[index]
        if layer["visible"] != bool(visible):
            layer["visible"] = bool(visible)
            self.refresh_layers()
        self.sync_layer_panel()

    def toggle_numbered_layer(self, number):
        """Keys 1-9: one layer on/off, numbered as layer_number says."""
        index = self.legend_entry_layer(number - 1) \
            if self.legend_lists_layers() else number - 1
        if index is None or index >= len(self.layers):
            self.show_toast("there is no layer %d" % number)
        else:
            self.toggle_layer(index)

    def toggle_layer(self, index):
        layer = self.layers[index]
        self.set_layer_visible(index, not layer["visible"])
        self.show_toast("layer %d %s: %s" % (
            self.layer_number(index), "on" if layer["visible"] else "off",
            os.path.basename(layer["path"])))

    def set_layer_opacity(self, index, opacity, select=False):
        layer = self.layers[index]
        opacity = max(0, min(100, int(round(opacity))))
        if opacity != layer["opacity"]:
            layer["opacity"] = opacity
            self.refresh_layers()
        if select:
            self.select_layer(index)
        self.sync_layer_panel()

    def step_layer_opacity(self, direction):
        """{ / }: the selected layer's opacity down/up to the next 10%."""
        layer = self.layers[self.layer_active]
        current = layer["opacity"]
        if direction > 0:
            target = min(100, (current // 10 + 1) * 10)
        else:
            target = max(0, (current + 9) // 10 * 10 - 10)
        self.set_layer_opacity(self.layer_active, target)
        self.show_toast("layer %d opacity %d%%%s"
                        % (self.layer_number(self.layer_active), target,
                           self.layer_hidden_note(self.layer_active)))

    def layer_hidden_note(self, index):
        """Toast suffix for a change made to a layer that is off."""
        if self.layers[index]["visible"]:
            return ""
        number = self.layer_number(index)
        return "  (hidden)" if number > 9 \
            else "  (hidden: %d shows it)" % number

    def move_layer_to(self, index, offset):
        layer = self.layers[index]
        offset = (int(offset[0]), int(offset[1]))
        if offset == layer["offset"]:
            return
        layer["offset"] = offset
        self.refresh_layers()
        self.sync_layer_panel()
        self.update_mode_toast()  # the move toast reads the offset

    def nudge_layer(self, dx, dy, fast):
        """Arrows while comparing, in the move mode or not: the selected
        layer moves one image pixel (Shift: 10).  Outside the move mode
        (whose toast reads the offset already) a toast says where it
        went."""
        step = 10 if fast else 1
        index = self.layer_active
        ox, oy = self.layers[index]["offset"]
        self.move_layer_to(index, (ox + dx * step, oy + dy * step))
        if not self.layer_align:
            self.show_toast("layer %d %s%s" % (
                self.layer_number(index), self.layer_offset_text(),
                self.layer_hidden_note(index)))

    def center_layer(self):
        """Back to the centered spot (offset 0, 0)."""
        if not self.layer_mode:
            return
        self.move_layer_to(self.layer_active, (0, 0))
        self.show_toast("layer %d centered"
                        % self.layer_number(self.layer_active))

    def remove_layer(self):
        """Take the selected layer out (the base stays: its annotations
        are the ones on screen)."""
        if not self.layer_mode:
            return
        index = self.layer_active
        number = self.layer_number(index)
        if index == 0:
            self.show_toast("layer %d is the base: open another image to"
                            " replace it" % number)
            return
        if self.capture_layers and len(self.layers) == 2 and self.diff_mode:
            # Diff updates the legend. Stop it while both bindings are live.
            self.set_diff_mode(False)
        layer = self.layers.pop(index)
        if len(self.layers) == 1 and not self.capture_layers:
            self.leave_layer_mode()
        else:
            self.layer_active = min(index, len(self.layers) - 1)
            self.rebuild_layer_controls()
            self.compose_view()
            self.update_mode_toast()
        self.show_toast("layer %d removed: %s"
                        % (number, os.path.basename(layer["path"])))

    def set_layer_align(self, active):
        """"a": the left button drags the selected layer instead of
        panning (the arrows nudge it with or without this mode).
        Measuring, drawing and the selection end; zooming (keys,
        right-drag) keeps working."""
        active = bool(active) and self.layer_mode
        if active:
            if self.ruler_active:
                self.set_ruler_active(False)
            if self.anno_tool is not None:
                self.set_anno_tool(None)
            if self.valid_selection() is not None:
                self.clear_selection()
                self.update_anno_overlay()
        self.layer_align = active
        self.layer_drag = None
        self.set_viewport_cursor(self.tool_cursor())
        self.sync_layer_panel()
        self.update_mode_toast()

    def drop_layer_align(self):
        """End the move mode for another mode (whose caller then sets the
        cursor and the mode toast)."""
        if self.layer_align:
            self.layer_align = False
            self.layer_drag = None
            self.sync_layer_panel()

    # -- layer diff ("x") ------------------------------------------------------

    def diff_pair(self):
        """The two layers a diff compares - never more than two: the base
        and the selected layer (layer 2 while the base is selected)."""
        return (0, self.layer_active if self.layer_active > 0 else 1)

    def set_diff_mode(self, active):
        """"x": mark where the diff_pair layers differ - their own pixels
        where they sit now, whatever their opacity or on/off - with a
        tint on each differing pixel and a box around each region of
        them, the boxes at screen scale so one pixel still shows when
        zoomed out."""
        if not self.layer_mode:
            return
        active = bool(active)
        if active and len(self.layers) < 2:
            self.show_toast("diff needs two layers")
            return
        if active and not self.draw_visible:
            self.draw_visible = True    # the marks are drawings (Tab)
            self.update_view_overlays()
        self.diff_mode = active
        self.diff_index = -1
        if active:
            self.flush_layers()         # compare what a pending move made
            self.update_diff()
            res = self.diff_result
            self.show_toast("diff " + self.diff_readout(True) + (
                "  (g: go to them)" if res["regions"] else ""))
        else:
            if self.diff_pending is not None:
                GLib.source_remove(self.diff_pending)
                self.diff_pending = None
            self.diff_result = None     # frees the tint mask
            self.show_toast("diff off")
        self.update_diff_overlay()
        self.sync_layer_panel()
        self.fit_layer_panel()          # the tolerance row came or went
        self.update_status()

    def update_diff(self):
        """Compare the pair again once it, a position of it or the
        tolerance changed (diff_layers), then redraw the marks."""
        if not (self.diff_mode and self.layer_mode):
            return
        pair = self.diff_pair()
        spots, _ = layer_layout(self.layers)
        a, b = self.layers[pair[0]], self.layers[pair[1]]
        key = (pair, a["pixbuf"], b["pixbuf"], spots[pair[0]],
               spots[pair[1]], self.diff_tolerance)
        if self.diff_result is None or self.diff_result["key"] != key:
            self.diff_result = None     # the old mask goes first
            result = diff_layers(a["pixbuf"], spots[pair[0]], b["pixbuf"],
                                 spots[pair[1]], self.diff_tolerance)
            result["key"] = key
            # as shown now: a compared layer may be removed before the
            # readout is written again
            result["pair"] = tuple(map(self.layer_number, pair))
            self.diff_result = result
            self.diff_index = -1
            self.diff_drawn = None
        self.update_diff_overlay()

    def refresh_diff(self):
        """Compare once the pending events are handled (a tolerance drag
        or a run of layer selections)."""
        if self.diff_pending is None:
            self.diff_pending = GLib.idle_add(self.on_diff_idle)

    def on_diff_idle(self):
        self.diff_pending = None
        self.update_diff()
        self.sync_layer_panel()
        self.update_status()
        return False

    def flush_diff(self):
        if self.diff_pending is not None:
            GLib.source_remove(self.diff_pending)
            self.on_diff_idle()

    def diff_readout(self, long=False):
        """'1 vs 2: 1,234 px in 5 regions' and the like (long: with the
        share of the overlap, for the toast)."""
        res = self.diff_result
        if res is None:
            return ""
        head = "%d vs %d: " % res["pair"]
        if res["overlap"] is None:
            return head + "no overlap"
        if not res["count"]:
            return head + "identical" + (
                " within %d" % self.diff_tolerance
                if self.diff_tolerance else "")
        regions = len(res["regions"])
        share = ""
        if long:
            area = res["overlap"][2] * res["overlap"][3]
            share = " (%s%%)" % self.trim_decimal(
                100.0 * res["count"] / area, 2 if res["count"] * 100 >= area
                else 4)
        return "%s%s px%s in %d region%s" % (
            head, format(res["count"], ","), share, regions,
            "" if regions == 1 else "s")

    def on_tol_scale(self, scale):
        if self.layer_syncing:
            return
        value = int(round(scale.get_value()))
        if value != self.diff_tolerance:
            self.diff_tolerance = value
            self.sync_layer_panel()     # the number beside the slider
            self.refresh_diff()

    def goto_difference(self, step):
        """g / Shift+G: center the next / previous region of differences
        (top to bottom).  From a view it would be lost in (zoomed out,
        or larger than the view) it is zoomed to, up to 800%."""
        if not self.layer_mode:
            self.show_toast("no layers: Ctrl+L stacks images over this one")
            return
        if self.diff_mode:
            self.flush_layers()
            self.flush_diff()
        else:
            self.set_diff_mode(True)
            if not self.diff_mode:
                return
        res = self.diff_result
        regions = res["regions"] if res is not None else []
        if not regions:
            self.show_toast("diff " + self.diff_readout())
            return
        if self.diff_index < 0:
            self.diff_index = 0 if step > 0 else len(regions) - 1
        else:
            self.diff_index = (self.diff_index + step) % len(regions)
        x0, y0, x1, y1, pixels = regions[self.diff_index]
        ox, oy = self.layer_geom[0][:2]
        center = self.world_from_px(((x0 + x1) / 2.0 - ox,
                                     (y0 + y1) / 2.0 - oy), 0)
        page_w = self.scroll.get_hadjustment().get_page_size()
        page_h = self.scroll.get_vadjustment().get_page_size()
        scale = self.scale_shown
        if page_w > 1 and page_h > 1 and (
                self.fit_mode or scale < 1
                or (x1 - x0) * scale > page_w * 0.8
                or (y1 - y0) * scale > page_h * 0.8):
            # the region plus about its own size (48 px at least) around
            scale = min(page_w / ((x1 - x0) * 1.5 + 48),
                        page_h / ((y1 - y0) * 1.5 + 48),
                        self.DIFF_GOTO_ZOOM_MAX)
        self.set_view_scale(scale * self.active_level()["ppu"], center)
        self.update_diff_overlay()      # the box of this one stands out
        self.show_toast("difference %d/%d: %dx%d px, %s px differ" % (
            self.diff_index + 1, len(regions), x1 - x0, y1 - y0,
            format(pixels, ",")))

    def update_diff_overlay(self):
        """The diff marks over the view: each differing pixel tinted
        (zoomed out, any of them under a screen pixel tints it all) and
        each region boxed at screen scale, so a single pixel is still
        found in a fit view.  The tint lines up with the picture's own
        pixel squares: the viewport scrolls by whole pixels."""
        res = self.diff_result
        if not (self.diff_mode and self.layer_mode and self.draw_visible) \
                or res is None or not res["regions"] \
                or self.rendered_size is None or self.layer_geom is None:
            self.diff_drawn = None
            self.diff_image.hide()
            return
        view = self.scroll.get_allocation()
        img_alloc = self.canvas.get_allocation()
        # GtkViewport moves its window by the int() of the adjustments
        scroll_x = int(self.scroll.get_hadjustment().get_value())
        scroll_y = int(self.scroll.get_vadjustment().get_value())
        key = (id(res), self.diff_index, scroll_x, scroll_y,
               self.scale_shown, self.rendered_size, self.layer_geom,
               img_alloc.x, img_alloc.y, img_alloc.width, img_alloc.height,
               view.width, view.height)
        if key == self.diff_drawn:
            return
        self.diff_drawn = key
        scale = self.scale_shown
        origin = self.image_origin()
        lx, ly = self.layer_geom[0][:2]   # the canvas origin in the layout

        def at(x, y):   # layout pixels -> view
            return (origin[0] + (x - lx) * scale - scroll_x,
                    origin[1] + (y - ly) * scale - scroll_y)

        ax, ay = at(*res["extent"][:2])
        bx, by = at(*res["extent"][2:])
        reach = self.DIFF_BOX_MIN + 4      # boxes stick out of the tint
        x0 = max(int(math.floor(ax)) - reach, 0)
        y0 = max(int(math.floor(ay)) - reach, 0)
        x1 = min(int(math.ceil(bx)) + reach, view.width)
        y1 = min(int(math.ceil(by)) + reach, view.height)
        if x1 - x0 < 1 or y1 - y0 < 1:
            self.diff_image.hide()       # every mark is off the view
            return
        w, h = x1 - x0, y1 - y0
        buf = GdkPixbuf.Pixbuf.new(GdkPixbuf.Colorspace.RGB, True, 8, w, h)
        buf.fill(0x00000000)
        for (rx0, ry0, rx1, ry1, _), mask in zip(res["regions"],
                                                 res["masks"]):
            px0, py0 = at(rx0, ry0)
            px1, py1 = at(rx1, ry1)
            dx0 = max(int(math.floor(px0)) - x0, 0)
            dy0 = max(int(math.floor(py0)) - y0, 0)
            dx1 = min(int(math.ceil(px1)) - x0, w)
            dy1 = min(int(math.ceil(py1)) - y0, h)
            if dx1 <= dx0 or dy1 <= dy0:
                continue
            if scale >= 1:   # pixel squares; overlapping masks agree
                mask.scale(buf, dx0, dy0, dx1 - dx0, dy1 - dy0, px0 - x0,
                           py0 - y0, scale, scale,
                           GdkPixbuf.InterpType.NEAREST)
            else:            # added up, for the threshold below
                mask.composite(buf, dx0, dy0, dx1 - dx0, dy1 - dy0,
                               px0 - x0, py0 - y0, scale, scale,
                               GdkPixbuf.InterpType.BILINEAR, 255)
        if scale < 1:
            # reduced: a screen pixel any differing pixel reaches is tinted
            # in full, not averaged away (bytes: see diff_layers)
            tinted = bytearray(bytes(DIFF_TINT + (0,)) * (w * h))
            tinted[3::4] = buf.get_pixels()[3::4].translate(_DIFF_ALPHA)
            buf = GdkPixbuf.Pixbuf.new_from_bytes(
                GLib.Bytes.new(bytes(tinted)), GdkPixbuf.Colorspace.RGB,
                True, 8, w, h, w * 4)
        pad, least = self.DIFF_BOX_PAD, self.DIFF_BOX_MIN
        for index, (rx0, ry0, rx1, ry1, _) in enumerate(res["regions"]):
            px0, py0 = at(rx0, ry0)
            px1, py1 = at(rx1, ry1)
            px0, py0, px1, py1 = (px0 - pad - x0, py0 - pad - y0,
                                  px1 + pad - x0, py1 + pad - y0)
            grow = (least - (px1 - px0)) / 2.0
            if grow > 0:
                px0, px1 = px0 - grow, px1 + grow
            grow = (least - (py1 - py0)) / 2.0
            if grow > 0:
                py0, py1 = py0 - grow, py1 + grow
            if px1 < -4 or py1 < -4 or px0 > w + 4 or py0 > h + 4:
                continue
            if index == self.diff_index:   # where g / Shift+G went
                strokes = ((4, self.DIFF_BOX_CASING),
                           (2, self.DIFF_BOX_CURRENT))
            else:
                strokes = ((3, self.DIFF_BOX_CASING),
                           (1, self.DIFF_BOX_CORE))
            for width, rgba in strokes:
                self.stamp_frame(buf, px0, py0, px1, py1, width, rgba)
        self.diff_image.set_from_pixbuf(buf)
        self.diff_image.set_margin_start(x0)
        self.diff_image.set_margin_top(y0)
        self.diff_image.show()

    def ask_add_layers(self):
        """Layers > Add Layers (Ctrl+L): images to stack over the view
        (Ctrl/Shift+click picks several)."""
        if self.browser_active:
            return
        if self.stack_mode:
            self.show_toast("layers need a single image, not a stack")
            return
        if self.pixbuf is None and self.animation is None:
            return
        dialog = Gtk.FileChooserDialog(title="Add Layers",
                                       transient_for=self.window, modal=True,
                                       action=Gtk.FileChooserAction.OPEN)
        dialog.set_keep_above(True)  # stay over a fullscreen parent
        dialog.set_select_multiple(True)
        dialog.add_button("Cancel", Gtk.ResponseType.CANCEL)
        dialog.add_button("Add", Gtk.ResponseType.OK)
        dialog.set_default_response(Gtk.ResponseType.OK)
        current = self.layers[self.layer_active]["path"] if self.layer_mode \
            else self.path
        folder = os.path.dirname(os.path.abspath(current or ""))
        if folder and os.path.isdir(folder):
            dialog.set_current_folder(folder)
        images = Gtk.FileFilter()
        images.set_name("Images")
        images.add_pixbuf_formats()
        dialog.add_filter(images)
        everything = Gtk.FileFilter()
        everything.set_name("All files")
        everything.add_pattern("*")
        dialog.add_filter(everything)
        response = dialog.run()
        paths = dialog.get_filenames() \
            if response == Gtk.ResponseType.OK else []
        dialog.destroy()
        self.restore_focus()
        if not paths:
            return
        paths = sorted(paths, key=lambda p: natural_key(os.path.basename(p)))
        decoded, error = self.decode_layers(
            [{"path": path, "opacity": None, "offset": None}
             for path in paths])
        result = error or self.attach_layers(decoded)
        if result != "OK":
            self.show_toast(result)
        elif len(paths) == 1:
            self.show_toast("layer %d added: %s"
                            % (len(self.layers), os.path.basename(paths[0])))
        else:
            self.show_toast("%d layers added" % len(paths))

    def ask_save_png(self, title, name, pixbuf, meta=None, merge=None):
        """Save pixbuf as a PNG file picked in a dialog that starts next
        to the image (home when that folder is read-only); meta = the
        metadata lines to embed, as Ctrl+S would."""
        dialog = Gtk.FileChooserDialog(title=title, transient_for=self.window,
                                       modal=True,
                                       action=Gtk.FileChooserAction.SAVE)
        dialog.set_keep_above(True)  # stay over a fullscreen parent
        dialog.add_button("Cancel", Gtk.ResponseType.CANCEL)
        dialog.add_button("Save", Gtk.ResponseType.OK)
        dialog.set_default_response(Gtk.ResponseType.OK)
        dialog.set_do_overwrite_confirmation(True)
        folder = os.path.dirname(os.path.abspath(self.path or ""))
        if not os.path.isdir(folder) or not os.access(folder, os.W_OK):
            folder = os.path.expanduser("~")
        dialog.set_current_folder(folder)
        dialog.set_current_name(name)
        response = dialog.run()
        path = dialog.get_filename()
        dialog.destroy()
        self.restore_focus()
        if response != Gtk.ResponseType.OK or not path:
            return
        try:
            if merge is not None:
                layers, entries, origin = merge
                save_merged(path, layers, entries, meta,
                            (pixbuf.get_width(), pixbuf.get_height()),
                            pixbuf, origin)
            else:
                pixbuf.savev(path, "png", [], [])
                if meta:
                    write_png_metadata(path, "# flateyes annotations\n"
                                       + "\n".join(meta) + "\n")
        except GLib.Error as exc:
            self.show_toast("save failed: %s" % exc.message)
            return
        except (OSError, ValueError, MemoryError) as exc:
            self.show_toast("save failed: %s" % exc)
            return
        self.show_toast("saved %dx%d  %s" % (pixbuf.get_width(),
                                             pixbuf.get_height(),
                                             self.shorten_path(path)))

    def save_view_as(self):
        """File > Save View As (Ctrl+Shift+S): the Ctrl+C capture - the
        view as shown, legend included - into a PNG file."""
        stem = os.path.splitext(os.path.basename(self.path or "view"))[0]
        self.capture_view(lambda pixbuf: self.finish_save_view(pixbuf, stem))

    def finish_save_view(self, pixbuf, stem):
        if pixbuf is None:
            self.show_toast("capture failed")
            return
        self.ask_save_png("Save View", stem + "_view.png", pixbuf)

    def save_composite_as(self):
        """Layers > Save Composite: the blend of the visible layers at
        full resolution as a PNG, layer colors and emphasis as shown.
        The base's annotations, PPU, note and legend go into it as
        metadata, moved to the composite's own center, so flateyes opens
        it with them in place."""
        if not self.layer_mode:
            return
        self.flush_layers()
        cx, cy = self.levels[0]["center"]
        stem = os.path.splitext(os.path.basename(self.path or "layers"))[0]
        entries = self.shown_legend_entries()
        merge = None
        if "plane" in self.layers[0]:
            _, bounds = layer_layout(self.layers)
            merge = ([layer.copy() for layer in self.layers],
                     entries, bounds[:2])
        try:
            pixbuf = stamp_emphasis(self.pixbuf, self.emphasis_seen,
                                    self.rendered_size)
        except MemoryError:
            self.show_toast("Not enough memory to save the emphasis")
            return
        self.ask_save_png("Save Composite", stem + "_composite.png", pixbuf,
                          self.metadata_lines(self.ppu, self.unit, self.note,
                                              entries, self.annotations,
                                              shift=(-cx, -cy)), merge)

    # -- legend overlay ------------------------------------------------------

    LEGEND_SWATCH = (36, 14)  # swatch pixbuf size in the text legend
    LEGEND_LABEL_CHARS = 24   # labels ellipsize past this width
    # the text legend's spacing, fe_embed's _LegendFrame at scale 1
    LEGEND_PAD = 7            # inside the frame, around the rows
    LEGEND_LABEL_GAP = 7      # swatch to label
    LEGEND_ROW_GAP = 4
    LEGEND_COLUMN_GAP = 14    # between wrapped columns
    LEGEND_MIN_ROWS = 8       # a column keeps at least this many rows
    LEGEND_MARGIN = 12        # picture to legend, legend to the edges

    def build_text_legend(self):
        """Rebuild the swatch/label rows from self.legend_entries.
        Long labels ellipsize at a fixed width instead of widening the
        legend; hovering shows the full text (per-label tooltips).  The
        rows go into columns in layout_text_legend."""
        for child in self.legend_grid.get_children():
            child.destroy()
        del self.legend_labels[:]
        del self.legend_cells[:]
        del self.legend_items[:]
        self.legend_rows = None
        if not self.legend_entries:
            return
        for index, entry in enumerate(self.legend_entries):
            pixbuf = self.legend_swatch(entry)
            swatch = Gtk.Image.new_from_pixbuf(pixbuf)
            swatch.set_halign(Gtk.Align.START)
            swatch.set_valign(Gtk.Align.CENTER)
            label = Gtk.Label()
            label.set_markup(
                '<span foreground="#f0f0f0" size="small">%s</span>'
                % GLib.markup_escape_text(entry["label"]))
            label.set_halign(Gtk.Align.START)
            label.set_max_width_chars(self.LEGEND_LABEL_CHARS)
            label.set_ellipsize(Pango.EllipsizeMode.END)
            label.set_has_tooltip(True)
            label.connect("query-tooltip", self.on_legend_label_tooltip)
            self.legend_labels.append((label, entry["label"]))
            # Each cell sits in an input-only box: while the legend lists
            # the layers (legend_lists_layers), a click on an entry shows
            # or hides its layer.
            boxes = []
            for widget in (swatch, label):
                box = Gtk.EventBox()
                box.set_visible_window(False)  # the frame backdrop shows
                box.add(widget)
                box.connect("button-press-event",
                            self.on_legend_entry_press, index)
                box.connect("enter-notify-event",
                            self.on_legend_entry_enter, index)
                boxes.append(box)
            self.legend_cells.append(tuple(boxes))
            self.legend_items.append((swatch, label, pixbuf, entry))
        self.layout_text_legend(len(self.legend_cells))
        self.legend_grid.show_all()
        self.sync_legend_layers()
        self.apply_layer_panel_visibility()

    def legend_lists_layers(self):
        """Only a legend explicitly linked to all open layers replaces
        the panel. Ordinary text and image legends are display-only."""
        return self.layer_mode and bool(self.layer_by_legend_row)

    def layer_panel_shown(self):
        return self.layer_mode and self.layer_panel_visible \
            and not self.legend_lists_layers()

    def sync_legend_layers(self):
        """Dim hidden and removed layers, show a changed color in the
        swatch and an emphasized layer's name in yellow. Only live rows
        have a tooltip with the layer number and shortcut."""
        listing = self.legend_lists_layers()
        # also while a comparison image keeps it from switching layers
        colors = dict((self.layer_legend_row(layer), layer["color"])
                      for layer in self.layers if layer.get("color"))
        for row, (swatch, label, pixbuf, entry) in \
                enumerate(self.legend_items):
            index = self.legend_entry_layer(row)
            layer = self.layers[index] if index is not None else None
            dim = listing and (layer is None or not layer["visible"])
            color = colors.get(row)
            if getattr(swatch, "legend_dim", False) != dim \
                    or getattr(swatch, "legend_color", None) != color:
                swatch.legend_dim = dim
                swatch.legend_color = color
                if color is not None:
                    pixbuf = self.legend_swatch(dict(entry, color=color))
                swatch.set_from_pixbuf(self.faded_pixbuf(pixbuf)
                                       if dim else pixbuf)
            label.set_markup(
                '<span foreground="%s" size="small">%s</span>'
                % ("#8c8c8c" if dim else "#ffe640"
                   if layer is not None and layer.get("emphasis")
                   else "#f0f0f0", GLib.markup_escape_text(entry["label"])))
            tip = None
            if layer is not None:
                filename = os.path.basename(layer["path"])
                if self.merge_base_legend is not None:
                    parent = os.path.basename(os.path.dirname(layer["path"]))
                    filename = os.path.join(parent, filename)
                tip = "layer %d: %s\nclick: show / hide%s" \
                      "\nright-click: color, emphasis" % (
                    row + 1, filename,
                    "  (key %d)" % (row + 1) if row < 9 else "")
            for box in self.legend_cells[row]:
                if box.get_tooltip_text() != tip:
                    box.set_tooltip_text(tip)

    @staticmethod
    def faded_pixbuf(pixbuf, alpha=90):
        """pixbuf at a fraction of its opacity (a hidden layer's swatch);
        composite() onto a clear buffer keeps the colors, scales alpha."""
        faded = GdkPixbuf.Pixbuf.new(GdkPixbuf.Colorspace.RGB, True, 8,
                                     pixbuf.get_width(),
                                     pixbuf.get_height())
        faded.fill(0x00000000)
        pixbuf.composite(faded, 0, 0, pixbuf.get_width(),
                         pixbuf.get_height(), 0, 0, 1, 1,
                         GdkPixbuf.InterpType.NEAREST, alpha)
        return faded

    def legend_entry_layer(self, index):
        """The layer index a legend entry stands for, else None."""
        return self.layer_by_legend_row.get(index)

    def on_legend_entry_press(self, widget, event, index):
        if event.button not in (1, 3) \
                or event.type != Gdk.EventType.BUTTON_PRESS:
            return False
        layer = self.legend_entry_layer(index)
        if layer is None:
            return False
        if event.button == 3:
            self.show_layer_menu(index, event)
        else:
            self.toggle_layer(layer)
        return True

    def layer_rows_in_legend(self):
        return [self.layer_legend_row(layer) for layer in self.layers]

    def shown_legend_entries(self):
        """The legend as displayed, for Save Composite.  Ctrl+S keeps
        self.legend_entries: the capture's own colors."""
        return recolored_entries(self.layers, self.layer_rows_in_legend(),
                                 self.legend_entries)

    def show_layer_menu(self, row, event):
        """Right-click on a legend entry: its layer's color and emphasis."""
        layer = self.layers[self.legend_entry_layer(row)]
        entry = self.legend_entries[row]
        own = entry["color"]
        if self.legend_menu is not None:
            self.legend_menu.destroy()
        self.legend_menu = menu = Gtk.Menu()   # alive while it is up

        def add(text, chosen, action, color=None):
            item = Gtk.CheckMenuItem()
            item.set_draw_as_radio(True)
            item.set_active(chosen)
            box = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=8)
            if color is not None:
                box.pack_start(Gtk.Image.new_from_pixbuf(
                    self.color_swatch(color)), False, False, 0)
            box.pack_start(Gtk.Label(label=text), False, False, 0)
            item.add(box)
            item.connect("activate", lambda *a: action())
            menu.append(item)

        colors = [("original color", own)]
        if brighter_color(own) != own.upper():
            colors.append(("brighter", brighter_color(own)))
        colors.extend(self.LAYER_COLORS)
        now = layer.get("color") or own
        for name, color in colors:
            add(name, color == now, lambda color=color:
                self.set_layer_look(row, color=color), color)
            if color == now:
                now = None           # one radio mark, should two agree
        menu.append(Gtk.SeparatorMenuItem())
        for px in range(self.EMPHASIS_MAX + 1):
            add("keep dots at least %d px on screen" % px if px
                else "no emphasis", px == layer.get("emphasis", 0),
                lambda px=px: self.set_layer_look(row, emphasis=px))
        menu.append(Gtk.SeparatorMenuItem())
        item = Gtk.MenuItem(label="Reset All Layers")
        item.set_sensitive(any(other.get("color") or other.get("emphasis")
                               for other in self.layers))
        item.connect("activate", lambda *a: self.reset_layer_looks())
        menu.append(item)
        menu.show_all()
        menu.attach_to_widget(self.legend_frame, None)
        if hasattr(menu, "popup_at_pointer"):    # GTK 3.22+
            menu.popup_at_pointer(event)
        else:
            menu.popup(None, None, None, None, event.button, event.time)

    def set_layer_look(self, row, color=None, emphasis=None):
        """Show the layer of a legend row in another color and / or keep
        its dots visible when zoomed out.  For this viewing only: nothing
        is written into the capture."""
        index = self.legend_entry_layer(row)
        if index is None:
            return
        layer, entry = self.layers[index], self.legend_entries[row]
        try:
            style_layer(layer, entry, color, emphasis)
        except (GLib.Error, MemoryError):
            self.show_toast("Not enough memory to recolor the layer")
            return
        if color is not None:
            text = "color " + layer["color"] if layer["color"] \
                else "original color"
        else:
            text = "dots at least %d px on screen" % emphasis if emphasis \
                else "no emphasis"
        self.refresh_layers()
        self.sync_legend_layers()
        self.show_toast("layer %d %s: %s%s" % (
            row + 1, text, entry["label"], self.layer_hidden_note(index)))

    def floe2_layers(self):
        """[(layer, legend entry)] of the layers the legend is linked to:
        dots and shapes in one color, not the pictures compared to them."""
        return [(layer, self.legend_entries[row]) for layer, row
                in zip(self.layers, self.layer_rows_in_legend())
                if row is not None]

    def cycle_emphasis(self):
        """"v": the emphasis of the right-click menu for all floe2 layers
        at once, around none, 1, 2, 3 px.  Layers that differ start
        together at 1 px."""
        layers = self.floe2_layers()
        if not layers:
            self.show_toast("no floe2 layers to emphasize")
            return
        now = set(layer.get("emphasis", 0) for layer, _ in layers)
        px = (now.pop() + 1) % (self.EMPHASIS_MAX + 1) if len(now) == 1 else 1
        for layer, entry in layers:
            style_layer(layer, entry, emphasis=px)
        self.refresh_layers()
        self.sync_legend_layers()
        self.show_toast("all layers: dots at least %d px on screen" % px
                        if px else "all layers: no emphasis")

    def reset_layer_looks(self):
        """Every layer back to its own color, without emphasis."""
        for layer in self.layers:
            for key in ("color", "tinted", "emphasis", "paint"):
                layer.pop(key, None)
        self.refresh_layers()
        self.sync_legend_layers()
        self.show_toast("layer colors and emphasis reset")

    def on_legend_entry_enter(self, widget, event, index):
        # a hand over the entries that act as layer switches
        win = event.window
        cursor = None
        if self.legend_entry_layer(index) is not None:
            display = win.get_display()
            cursor = Gdk.Cursor.new_from_name(display, "pointer") \
                or Gdk.Cursor.new_for_display(display, Gdk.CursorType.HAND2)
        win.set_cursor(cursor)
        return False

    def layout_text_legend(self, rows):
        """Lay the swatch/label rows out top to bottom, then left to
        right, rows per column (fe_embed's _LegendFrame wrapping)."""
        if rows == self.legend_rows or not self.legend_cells:
            return
        self.legend_rows = rows
        for child in self.legend_grid.get_children():
            self.legend_grid.remove(child)   # the cells keep them alive
        gap = self.LEGEND_COLUMN_GAP - self.LEGEND_LABEL_GAP
        for index, (swatch, label) in enumerate(self.legend_cells):
            col, row = divmod(index, rows)
            swatch.set_margin_start(gap if col else 0)
            self.legend_grid.attach(swatch, 2 * col, row, 1, 1)
            self.legend_grid.attach(label, 2 * col + 1, row, 1, 1)

    def wrap_text_legend(self, max_h):
        """Wrap the text legend into as many columns as it takes for
        its rows to fit max_h (the grid's height, padding included),
        keeping at least LEGEND_MIN_ROWS per column like the export."""
        count = len(self.legend_cells)
        if not count:
            return
        row_h = max([self.LEGEND_SWATCH[1]]
                    + [label.get_preferred_height()[1]
                       for _, label in self.legend_cells])
        fit = (max_h - 2 * self.LEGEND_PAD + self.LEGEND_ROW_GAP) \
            // (row_h + self.LEGEND_ROW_GAP)
        self.layout_text_legend(min(count, max(fit, self.LEGEND_MIN_ROWS)))

    def legend_label_tooltip(self, label):
        """The full text for an ellipsized legend label, else None."""
        layout = label.get_layout()
        if layout is None or not layout.is_ellipsized():
            return None
        for widget, full in self.legend_labels:
            if widget is label:
                return full
        return None

    def on_legend_label_tooltip(self, label, x, y, keyboard_mode, tooltip):
        text = self.legend_label_tooltip(label)
        if text is None:
            return False
        tooltip.set_text(text)
        return True

    def legend_swatch(self, entry):
        """One swatch pixbuf; the interior stays transparent so the
        frame's dark backdrop reads as the pattern background."""
        w, h = self.LEGEND_SWATCH
        buf = GdkPixbuf.Pixbuf.new(GdkPixbuf.Colorspace.RGB, True, 8, w, h)
        buf.fill(0x00000000)
        rgba = self.color_rgba(entry["color"])
        style = entry["style"]
        if entry["kind"] == "line":
            y = h // 2 - 1
            if style == "solid":
                self.fill_rect(buf, 0, y, w, 2, rgba)
            else:
                on, period = (5, 9) if style == "dashed" else (2, 5)
                for x in range(0, w, period):
                    self.fill_rect(buf, x, y, min(on, w - x), 2, rgba)
            return buf
        if style == "solid":
            buf.fill(rgba)
            return buf
        hexs = (style[4:] if style.startswith("pat:")
                else FILL_PATTERNS.get(style))
        if hexs is not None:
            # floe fill pattern (named or pat:HEX64 literal): tile
            # the 16x16 bitmap over the swatch, on-bits in the
            # entry color (MSB = leftmost)
            rows = [int(hexs[i * 4:i * 4 + 4], 16)
                    for i in range(16)]
            for y in range(h):
                r = rows[y % 16]
                for x in range(w):
                    if (r >> (15 - (x % 16))) & 1:
                        self.fill_rect(buf, x, y, 1, 1, rgba)
        elif style in ("hatch", "cross"):
            for x in range(w):
                for y in range(h):
                    if (x + y) % 5 == 0 or \
                            (style == "cross" and (x - y) % 5 == 0):
                        self.fill_rect(buf, x, y, 1, 1, rgba)
        elif style == "dots":
            for x in range(3, w - 2, 5):
                for y in range(3, h - 2, 5):
                    self.fill_rect(buf, x, y, 2, 2, rgba)
        self.fill_rect(buf, 0, 0, w, 1, rgba)          # outline on top
        self.fill_rect(buf, 0, h - 1, w, 1, rgba)
        self.fill_rect(buf, 0, 0, 1, h, rgba)
        self.fill_rect(buf, w - 1, 0, 1, h, rgba)
        return buf

    def render_legend(self, max_w, max_h):
        """Scale an image legend down (never up) into max_w x max_h."""
        if self.legend_pixbuf is None:
            return
        img_w = self.legend_pixbuf.get_width()
        img_h = self.legend_pixbuf.get_height()
        scale = min(float(max_w) / img_w, float(max_h) / img_h, 1.0)
        width = max(1, int(round(img_w * scale)))
        height = max(1, int(round(img_h * scale)))
        if (width, height) == self.legend_rendered:
            return
        self.legend_rendered = (width, height)
        if (width, height) == (img_w, img_h):
            self.legend_image.set_from_pixbuf(self.legend_pixbuf)
        else:
            self.legend_image.set_from_pixbuf(self.legend_pixbuf.scale_simple(
                width, height, GdkPixbuf.InterpType.BILINEAR))

    def legend_shown(self):
        """The legend column is up: "i" on and a legend to show."""
        return self.meta_visible and (self.legend_pixbuf is not None
                                      or bool(self.legend_entries))

    def legend_frame_size(self):
        """The legend frame's natural (width, height), its placement
        margins left out."""
        frame = self.legend_frame
        return (frame.get_preferred_width()[1] - frame.get_margin_start()
                - frame.get_margin_end(),
                frame.get_preferred_height()[1] - frame.get_margin_top()
                - frame.get_margin_bottom())

    def fit_legend_column(self, height=None):
        """Fit the legend into the image screen's height - an image
        legend scales down, a long text legend wraps into columns - and
        the column to the legend's width.  height: the column's
        (default: the view's, which it shares).  Returns the (width,
        height) the legend wants, margins included; (0, 0) while the
        column is down."""
        if height is None:
            height = self.overlay.get_allocated_height()
        if not self.legend_shown():
            want = (0, 0)
        elif height < 2:
            return (self.legend_width, 0)  # not laid out: planned later
        else:
            self.legend_fit_height = height
            margin = self.LEGEND_MARGIN
            room_w = max(self.legend_max_w - 2 * margin, 16)
            room_h = max(height - 2 * margin, 16)
            frame_w, frame_h = self.legend_frame_size()
            if self.legend_pixbuf is not None:
                # the frame's border around the picture
                chrome_w = frame_w - self.legend_image.get_preferred_width()[1]
                chrome_h = frame_h \
                    - self.legend_image.get_preferred_height()[1]
                self.render_legend(max(room_w - chrome_w, 16),
                                   max(room_h - chrome_h, 16))
            else:
                chrome_w = frame_w - self.legend_scroll.get_preferred_width()[1]
                chrome_h = frame_h \
                    - self.legend_scroll.get_preferred_height()[1]
                self.wrap_text_legend(room_h - chrome_h)
                self.fit_legend_scroll(max(room_w - chrome_w, 40),
                                       max(room_h - chrome_h, 40))
            frame_w, frame_h = self.legend_frame_size()
            want = (frame_w + 2 * margin, frame_h + 2 * margin)
        if want[0] != self.legend_width:
            self.legend_width = want[0]
            self.legend_column.set_size_request(want[0], -1)
        return want

    def fit_legend_scroll(self, max_w, max_h):
        """The text legend's scroller at the wrapped grid's natural
        size, capped at max_w x max_h: only a legend that does not fit
        even in columns scrolls (room left for the bar that shows)."""
        w_nat = self.legend_grid.get_preferred_width()[1]
        h_nat = self.legend_grid.get_preferred_height()[1]
        bar = 14
        over_w = w_nat > max_w
        over_h = h_nat + (bar if over_w else 0) > max_h
        request = (min(w_nat + (bar if over_h else 0), max_w),
                   min(h_nat + (bar if over_w else 0), max_h))
        if self.fit_requested.get(self.legend_scroll) != request:
            self.fit_requested[self.legend_scroll] = request
            self.legend_scroll.set_size_request(*request)

    def queue_legend_place(self):
        """Re-place the legend after this allocation (see place_legend)."""
        if self.legend_place_pending is None \
                and self.legend_column.get_visible():
            self.legend_place_pending = GLib.idle_add(
                self.on_legend_place_idle)

    def on_legend_place_idle(self):
        self.legend_place_pending = None
        self.place_legend()
        return False

    def legend_place(self):
        """Where the legend frame goes on the image screen (view_area
        coordinates): LEGEND_MARGIN right of the picture as shown,
        bottom-aligned LEGEND_MARGIN above its bottom edge - top-aligned
        below its top when the legend is the taller - like fe_embed's
        export panel.  A picture reaching the view's right edge (zoomed
        in) pushes the legend into its column, so the two never
        overlap; so does a legend that would cover the view's scrollbar
        or the layer panel / path readout at the right."""
        margin = self.LEGEND_MARGIN
        area = self.view_area.get_allocation()
        frame_w, frame_h = self.legend_frame_size()
        viewport = self.scroll.get_child()
        spot = viewport.translate_coordinates(self.view_area, 0, 0) \
            if viewport is not None else None
        view_spot = self.overlay.translate_coordinates(self.view_area, 0, 0)
        if not spot or not view_spot:
            return None
        vx, vy = spot[-2:]
        vp_w = viewport.get_allocated_width()
        vp_h = viewport.get_allocated_height()
        view_right = view_spot[-2] + self.overlay.get_allocated_width()
        if self.rendered_size is not None:
            rend_w, rend_h = self.rendered_size
            origin = self.image_origin()
            off_x, off_y = self.scroll_offset()
            right = min(vp_w, origin[0] + rend_w - off_x)
            top = max(0, origin[1] - off_y)
            bottom = min(vp_h, origin[1] + rend_h - off_y)
        else:
            right, top, bottom = vp_w, 0, vp_h
        x = vx + right + margin
        if right >= vp_w or x + frame_w + margin > area.width:
            x = view_right + margin
        top, bottom = vy + top, vy + bottom
        if frame_h + 2 * margin <= bottom - top:
            y = bottom - margin - frame_h
        else:
            y = top + margin
        y = max(0, min(y, area.height - margin - frame_h))
        if x < view_right:
            rect = (x, y, x + frame_w, y + frame_h)
            # a scrollbar beside the viewport (not overlaid), the
            # layer panel and the path readout stay uncovered
            blockers = [(vx + vp_w, 0, view_right, area.height)]
            for widget in (self.layer_frame, self.path_label):
                at = widget.translate_coordinates(self.view_area, 0, 0) \
                    if widget.get_mapped() else None
                if at:
                    blockers.append((at[-2], at[-1],
                                     at[-2] + widget.get_allocated_width(),
                                     at[-1] + widget.get_allocated_height()))
            for bx0, by0, bx1, by1 in blockers:
                if bx0 < bx1 and by0 < by1 and bx0 < rect[2] \
                        and rect[0] < bx1 and by0 < rect[3] \
                        and rect[1] < by1:
                    x = view_right + margin
                    break
        return (int(max(0, x)), int(y))

    def place_legend(self):
        if not self.legend_frame.get_visible():
            return
        spot = self.legend_place()
        if spot is None or spot == self.legend_spot:
            return
        self.legend_spot = spot
        self.legend_frame.set_margin_start(spot[0])
        self.legend_frame.set_margin_top(spot[1])

    def on_legend_column_allocate(self, widget, allocation):
        # Refit right after the allocation, not inside it: GTK drops a
        # resize queued from within a size-allocate (the ancestors clear
        # their "child needs allocation" mark when it returns), so the
        # new size requests would only land with some later relayout.
        if allocation.height != self.legend_fit_height \
                and self.legend_fit_pending is None:
            self.legend_fit_pending = GLib.idle_add(self.on_legend_fit_idle)

    def on_legend_fit_idle(self):
        self.legend_fit_pending = None
        self.fit_legend_column()
        return False

    def capture_view(self, callback):
        """Grab the view as shown and hand the pixbuf to callback: the
        picture with whatever of its own marks is up - drawings, ruler,
        diff marks, note, level outline, and the legend's column beside
        it (the grab widens to take it in).  The viewer's own controls
        leave the shot: key strip, readouts, layer panel, snap marker,
        toast.  Painting only happens on frame clock ticks back in the
        main loop, so the grab runs from a timeout after the hidden
        widgets have actually left the screen."""
        win = self.window.get_window()
        if win is None or self.capture_pending:
            return
        self.capture_pending = True
        self.toast_label.hide()
        hidden = []
        for widget in (self.help_label, self.status_label, self.path_label,
                       self.snap_marker, self.layer_frame):
            if widget.get_visible():
                widget.hide()
                hidden.append(widget)

        def grab():
            # the view and the legend's column (when up) side by side
            alloc = (self.view_area if self.legend_column.get_visible()
                     else self.overlay).get_allocation()
            pixbuf = Gdk.pixbuf_get_from_window(win, alloc.x, alloc.y,
                                                alloc.width, alloc.height)
            for widget in hidden:
                widget.show()
            self.capture_pending = False
            callback(pixbuf)
            return False

        GLib.timeout_add(150, grab)

    def copy_view_to_clipboard(self):
        """Ctrl+C: the view as shown, legend included (capture_view)."""
        self.capture_view(self.finish_copy)

    def finish_copy(self, pixbuf):
        if pixbuf is None:
            self.show_toast("copy failed")
            return
        clipboard = Gtk.Clipboard.get(Gdk.SELECTION_CLIPBOARD)
        clipboard.set_image(pixbuf)
        # No clipboard.store(): handing the data to a clipboard manager
        # (e.g. the Exceed TurboX sync agent) can drop the image targets,
        # leaving "no image in clipboard" on paste.  Serving the selection
        # ourselves works everywhere while the viewer is running; the
        # clipboard just empties when it quits.
        self.show_toast("copied  %dx%d" % (pixbuf.get_width(),
                                           pixbuf.get_height()))

    def copy_path_to_clipboard(self):
        """Ctrl+Shift+C: the viewed image's path as clipboard text
        (stacks: the level on screen, layers: the selected one)."""
        if self.layer_mode:
            path = self.layers[self.layer_active]["path"]
        else:
            path = self.active_level()["path"] if self.stack_mode \
                else self.path
        if not path:
            return
        clipboard = Gtk.Clipboard.get(Gdk.SELECTION_CLIPBOARD)
        clipboard.set_text(path, -1)
        # No clipboard.store(): see finish_copy — the selection is served
        # by the viewer itself, so the copy lives while it runs.
        self.show_toast("path copied  %s" % self.shorten_path(path))

    def embed_annotations(self):
        """PNG branch of save_annotations: embed the metadata into the
        viewed PNG itself, so a copied file carries its annotations along.
        With nothing to embed, an existing chunk is removed."""
        # Ctrl+S targets the first input, never put the other captures'
        # legend rows into it. Keep the on-screen baseline unchanged.
        baseline = lines = self.serialize_annotations()
        if self.merge_base_legend is not None:
            lines = self.metadata_lines(self.ppu, self.unit, self.note,
                                        self.merge_base_legend, self.annotations)
        text = ("# flateyes annotations\n" + "\n".join(lines) + "\n") \
            if lines else None
        if text is None and not self.embedded_meta:
            self.show_toast("no annotations to embed")
            return
        try:
            write_png_metadata(self.path, text)
        except (OSError, ValueError):
            self.show_toast("embed failed (read-only?)")
            return
        self.embedded_meta = text is not None
        for stale in self.annotation_paths():
            try:
                os.unlink(stale)  # sidecar left behind by an older build
            except OSError:
                pass
        self.saved_meta = baseline
        self.update_dirty()
        if text is None:
            self.show_toast("embedded annotations removed")
        else:
            self.show_toast("annotations embedded in %s"
                            % os.path.basename(self.path))

    def toasts_allowed(self):
        """Tab hides every overlay, the toast included."""
        return self.draw_visible or self.meta_visible or self.help_visible

    def show_toast(self, text, markup=False):
        if not self.toasts_allowed():
            return
        if markup:
            self.toast_label.set_markup(text)
        else:
            self.toast_label.set_text(text)
        self.toast_label.show()
        if self.toast_timeout is not None:
            GLib.source_remove(self.toast_timeout)
        self.toast_timeout = GLib.timeout_add(1500, self.hide_toast)

    def hide_toast(self):
        self.toast_timeout = None
        if self.mode_toast and self.toasts_allowed():
            self.toast_label.set_markup(self.mode_toast)  # fall back
        else:
            self.toast_label.hide()
        return False

    def update_mode_toast(self):
        """Keep the active mode visible as a persistent toast — drawing
        tools, the keyboard selection and its resize anchor alike.
        Transient toasts overlay it and it returns when they expire."""
        selected = self.valid_selection()
        if selected is not None:
            if self.anno_edit_anchor is not None:
                if selected["kind"] in ("path", "polygon"):
                    label = ("point %d/%d"
                             % (self.anno_edit_anchor + 1,
                                len(selected["points"])))
                else:
                    part = "endpoint" \
                        if selected["kind"] in ("line", "ruler") \
                        else "corner"
                    label = "%s %s" % (part, self.anno_edit_anchor.upper())
                text = ("resize: %s  (arrows drag it, e next, Esc back)"
                        % label)
            else:
                pos = next(i for i, a in enumerate(self.annotations)
                           if a is selected)
                kind = selected["kind"]
                edits = "e edit" if kind == "text" else "e resize" \
                    if kind == "ruler" else "e resize, Shift+E style"
                text = ("selected %d/%d: %s  (arrows move, %s,"
                        " Delete removes, Esc done)"
                        % (len(self.annotations) - pos,
                           len(self.annotations), kind, edits))
        elif self.ruler_active:
            text = "ruler: click two points  (snap %s: m toggles; " \
                "Esc ends)" % ("on" if self.snap_enabled else "off")
        elif self.anno_tool == "text":
            text = "text: click to place  (Esc ends)"
        elif self.anno_tool in ("path", "polygon"):
            text = self.draw_mode_desc() \
                + "  (click adds a point, double-click/Enter finishes, " \
                "Esc cancels)"
        elif self.anno_tool in ("box", "ellipse", "line"):
            text = self.draw_mode_desc() + "  (Esc ends)"
        elif self.layer_align:
            text = ("move layer %d, %s  (drag or arrows, Shift: 10 px;"
                    " Esc ends)" % (self.layer_number(self.layer_active),
                                    self.layer_offset_text()))
        else:
            text = None
        self.mode_toast = text
        if not self.toasts_allowed():
            self.toast_label.hide()
            return
        if self.toast_timeout is not None:
            return  # a transient toast is up; its expiry restores this
        if text is None:
            self.toast_label.hide()
        else:
            self.toast_label.set_markup(text)
            self.toast_label.show()

    def draw_mode_desc(self):
        """Colored style summary of the active shape tool."""
        stroke = "%dpx %s" % (self.anno_line_width,
                              ("solid", "dashed",
                               "dotted")[self.anno_line_dash])
        if self.anno_tool in ("line", "path"):
            desc = ('draw %s <span foreground="%s">■■</span> %s'
                    % (self.anno_tool, self.anno_line_color, stroke))
            if not self.anno_casing:
                desc += "  no halo"
            return desc
        parts = ["draw %s:" % self.anno_tool]
        if self.anno_outline:
            parts.append('<span foreground="%s">■■</span> %s outline'
                         % (self.anno_line_color, stroke))
        if self.anno_fill:
            pattern = ""
            if self.anno_tool == "polygon" and self.anno_fill_pat:
                pattern = " " + (self.anno_fill_pat
                                 if not self.anno_fill_pat.startswith("pat:")
                                 else "pattern")
            parts.append('<span foreground="%s">■■</span> %d%%%s fill'
                         % (self.anno_fill_color,
                            round(self.anno_fill_alpha * 100 / 255),
                            pattern))
        if self.anno_outline and not self.anno_casing:
            parts.append("no halo")
        return "  ".join(parts)

    def apply_help_visibility(self):
        # "?" owns the key strip and both bottom readouts; "i" the note
        for widget in (self.help_label, self.status_label, self.path_label):
            widget.set_visible(self.help_visible)
        # the note and the layer panel drop below the strip while it shows
        top = self.HELP_STRIP_CLEARANCE if self.help_visible else 8
        for widget in (self.note_scroll, self.layer_frame):
            widget.set_margin_top(top)
        self.update_note_overlay()
        self.fit_layer_panel()  # its room changed with the margin

    def update_note_overlay(self):
        """The note chip at the top-left: follows the info overlays,
        and only exists while the image has a note."""
        if self.note and self.meta_visible:
            self.note_label.set_text(self.note)
            self.note_scroll.show()
        else:
            self.note_scroll.hide()
        self.fit_info_overlays()

    def apply_legend_visibility(self):
        """Show or drop the legend's column.  The view takes or gives
        back its room; the window keeps its size (keep_view_width is
        the opening's part)."""
        if self.legend_shown():
            # A request image legend covers the (still saved) entries.
            self.legend_image.set_visible(self.legend_pixbuf is not None)
            self.legend_scroll.set_visible(self.legend_pixbuf is None)
            self.legend_column.show()
            self.legend_frame.show()
        else:
            self.legend_column.hide()
            self.legend_frame.hide()
        self.fit_legend_column()
        self.queue_legend_place()

    @staticmethod
    def transparent_scroller():
        """A vertical-only ScrolledWindow whose auto-viewport stays
        transparent, so the content's chip/backdrop styling shows
        through instead of the theme background."""
        scroll = Gtk.ScrolledWindow()
        scroll.set_policy(Gtk.PolicyType.NEVER, Gtk.PolicyType.AUTOMATIC)
        scroll.set_shadow_type(Gtk.ShadowType.NONE)
        css = Gtk.CssProvider()
        css.load_from_data(b"* { background-color: transparent; }")
        scroll.get_style_context().add_provider(
            css, Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION)
        scroll.connect("add", lambda sw, child:
                       child.get_style_context().add_provider(
                           css, Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION))
        return scroll

    def fit_info_overlays(self, alloc=None):
        """Size the note to its content, capped at half the view's
        height: a short note looks exactly as before, a longer one gets
        a scrollbar."""
        if alloc is None:
            alloc = self.overlay.get_allocation()
        if alloc.height < 2:
            return  # not laid out yet; size-allocate calls back in
        self.fit_overlay_scroll(self.note_scroll, self.note_label,
                                max(int(alloc.height * 0.5), 60))

    def fit_overlay_scroll(self, scroll, content, max_h):
        """Give one info scroller (an overlay on the view) its content's
        natural size up to max_h.  It stops passing events through while
        capped, so the wheel scrolls the content there instead of the
        image."""
        if scroll.get_visible():
            w_nat = content.get_preferred_width()[1]
            h_nat = content.get_preferred_height_for_width(w_nat)[1]
            overflow = h_nat > max_h
            # room for the scrollbar next to the content when it shows
            request = (w_nat + (14 if overflow else 0),
                       min(h_nat, max_h))
            if self.fit_requested.get(scroll) != request:
                self.fit_requested[scroll] = request
                scroll.set_size_request(*request)
        else:
            overflow = False  # hidden: pass through
        try:
            self.overlay.set_overlay_pass_through(scroll, not overflow)
        except AttributeError:  # GTK < 3.18: overlays take events anyway
            pass

    def on_overlay_allocate(self, widget, allocation):
        self.fit_info_overlays(allocation)
        self.fit_layer_panel(allocation)

    def on_overlay_query_tooltip(self, widget, x, y, keyboard_mode, tooltip):
        def hit(target):
            coords = widget.translate_coordinates(target, int(x), int(y))
            if not coords:
                return False
            tx, ty = coords[-2], coords[-1]
            alloc = target.get_allocation()
            return 0 <= tx < alloc.width and 0 <= ty < alloc.height

        if self.path_tooltip is not None and self.path_label.get_visible() \
                and hit(self.path_label):
            tooltip.set_text(self.path_tooltip)
            return True
        return False

    # -- ruler ---------------------------------------------------------------

    def set_ruler_active(self, active):
        if active and self.pixbuf is None:
            return  # animations are shown unscaled and unmeasured
        if active and self.anno_tool is not None:
            self.anno_tool = None   # tools are exclusive
            self.anno_start = self.anno_cursor = None
            self.update_anno_overlay()
        if active and not self.draw_visible:
            self.draw_visible = True  # measuring needs its overlays back
        if active:
            self.clear_selection()
            self.drop_layer_align()   # modes are exclusive
        self.ruler_active = active
        self.ruler_start = self.ruler_end = self.ruler_cursor = None
        self.ruler_axis = self.ruler_dir = None
        self.snap_hover = self.snap_last = self.snap_cache = None
        self.set_viewport_cursor(self.tool_cursor())
        self.update_view_overlays()
        self.update_mode_toast()

    def view_window(self):
        """The viewport's fixed GdkWindow (None before it is realized):
        the reference for every pointer position.  The window the canvas
        draws on scrolls inside it and so starts up to 65536 px outside
        the toplevel, but X11 carries a window offset as INT16
        (XTranslateCoordinates): past 32767 px of scrolling its
        get_origin() comes back 65536 px off.  Hence the pointer is
        located in this window and the scroll offset added by hand."""
        viewport = self.scroll.get_child()
        return None if viewport is None else viewport.get_view_window()

    def scroll_offset(self):
        """Where the canvas window sits inside view_window(), negated:
        whole pixels, exactly as GtkViewport places it."""
        return (int(self.scroll.get_hadjustment().get_value()),
                int(self.scroll.get_vadjustment().get_value()))

    def event_to_image_px(self, event):
        """Map a pointer event to image-pixel coordinates (clamped)."""
        win = self.view_window()
        if win is None or self.rendered_size is None:
            return None
        _, org_x, org_y = win.get_origin()
        off_x, off_y = self.scroll_offset()
        return self.win_to_image_px(event.x_root - org_x + off_x,
                                    event.y_root - org_y + off_y)

    def win_to_image_px(self, x, y):
        """Canvas-window coordinates -> image pixels (clamped)."""
        origin = self.image_origin()
        x -= origin[0]
        y -= origin[1]
        img_w, img_h = self.image_size()
        return (min(max(x / self.scale_shown, 0.0), img_w),
                min(max(y / self.scale_shown, 0.0), img_h))

    def pointer_state(self):
        """Current pointer position (image px) and modifier mask, read
        directly off the device: pressing/releasing a key generates no
        motion event, so snapping needs the position without one."""
        win = self.view_window()
        if win is None or self.rendered_size is None:
            return None
        display = self.window.get_display()
        try:
            device = display.get_default_seat().get_pointer()
        except AttributeError:  # GTK < 3.20
            device = display.get_device_manager().get_client_pointer()
        _, x, y, state = win.get_device_position(device)
        off_x, off_y = self.scroll_offset()
        return self.win_to_image_px(x + off_x, y + off_y), state

    def event_to_world(self, event):
        point = self.event_to_image_px(event)
        return None if point is None else self.world_from_px(point)

    @staticmethod
    def trim_decimal(value, decimals):
        """Fixed-point text, trailing zeros (and any bare dot) trimmed and
        always plain decimal, so large values never turn into 4.8e+04 the
        way %g does."""
        text = "%.*f" % (decimals, value)
        if "." in text:
            text = text.rstrip("0").rstrip(".")
        return text

    @staticmethod
    def um_decimals(ppu):
        """Decimal places a micron reading is worth: enough that a single
        pixel step (1/ppu um) stays visible, clamped to 2..6.  At a high
        ppu like 48000 that is 5 places, so 0.0065 um no longer rounds to
        0.01."""
        if ppu and ppu > 0:
            return min(6, max(2, int(math.ceil(math.log10(ppu)))))
        return 2

    def format_distance(self, dist_world, pixels=False):
        """Ruler readout.  With a ppu the length reads in units; the pixel
        count is appended only when `pixels` asks for it (the live
        preview while measuring), so committed rulers stay short."""
        if self.stack_mode:
            # world units come straight from the manifest ppu values
            ppu = self.active_level()["ppu"]
            text = "%s %s" % (self.trim_decimal(dist_world,
                                                self.um_decimals(ppu)),
                              self.unit)
            px = dist_world * ppu
        elif self.ppu:
            text = "%s %s" % (self.trim_decimal(dist_world / self.ppu,
                                                self.um_decimals(self.ppu)),
                              self.unit)
            px = dist_world
        else:
            return "%d px" % round(dist_world)
        if pixels:
            text += "  (%d px)" % round(px)
        return text

    def snap_point(self, point, state):
        """Constrain to the dominant axis unless Shift asks for free angle.
        Holding Ctrl freezes the direction the measurement is already on:
        snapped mode keeps its horizontal/vertical axis instead of
        re-picking the dominant one at every motion, and free mode locks
        the current angle, sliding the end along it (only the length still
        follows the mouse)."""
        ax, ay = self.ruler_start
        if state & Gdk.ModifierType.SHIFT_MASK:
            self.ruler_axis = None
            dx, dy = point[0] - ax, point[1] - ay
            if state & Gdk.ModifierType.CONTROL_MASK \
                    and self.ruler_dir is not None:
                ux, uy = self.ruler_dir      # hold the angle, keep the length
                t = dx * ux + dy * uy
                return (ax + t * ux, ay + t * uy)
            length = math.hypot(dx, dy)
            if length:
                self.ruler_dir = (dx / length, dy / length)
            return point
        self.ruler_dir = None
        if not (state & Gdk.ModifierType.CONTROL_MASK) \
                or self.ruler_axis is None:
            self.ruler_axis = "h" \
                if abs(point[0] - ax) >= abs(point[1] - ay) else "v"
        if self.ruler_axis == "h":
            return (point[0], ay)
        return (ax, point[1])

    # -- ruler edge snap -----------------------------------------------------

    def edge_snap_allowed(self):
        return self.snap_enabled

    def edge_snap(self, point, direction=None):
        """Snap an image-px point onto the strongest luminance edge
        nearby: Sobel gradients over a small window, scored with a
        falloff by distance to the cursor.  With a unit direction only
        the gradient component along it counts, so edges running with
        the measurement never attract the point.  Returns a sub-pixel
        point, or None where the neighbourhood is flat (no snap)."""
        if self.pixbuf is None:
            return None
        radius = max(3, min(20, int(round(self.SNAP_RADIUS
                                          / self.scale_shown))))
        img_w, img_h = self.pixbuf.get_width(), self.pixbuf.get_height()
        cx = min(max(int(round(point[0])), 0), img_w - 1)
        cy = min(max(int(round(point[1])), 0), img_h - 1)
        dir_key = None if direction is None \
            else (round(direction[0], 2), round(direction[1], 2))
        key = (self.level_index, cx, cy, radius, dir_key)
        if self.snap_cache is not None and self.snap_cache[0] == key:
            return self.snap_cache[1]
        x0, y0 = max(0, cx - radius - 1), max(0, cy - radius - 1)
        x1, y1 = min(img_w, cx + radius + 2), min(img_h, cy + radius + 2)
        result = None
        if x1 - x0 >= 3 and y1 - y0 >= 3:
            result = self.edge_snap_window(point, direction, radius,
                                           x0, y0, x1 - x0, y1 - y0)
        self.snap_cache = (key, result)
        return result

    def edge_snap_window(self, point, direction, radius, x0, y0, w, h):
        # copy() first: get_pixels() on a bare subpixbuf would copy the
        # parent's full-width rows.
        sub = self.pixbuf.new_subpixbuf(x0, y0, w, h).copy()
        data = sub.get_pixels()
        stride = sub.get_rowstride()
        nch = sub.get_n_channels()
        lum = [0] * (w * h)   # luminance x256 (BT.601 integer weights)
        i = 0
        for row in range(h):
            base = row * stride
            for col in range(w):
                p = base + col * nch
                lum[i] = data[p] * 77 + data[p + 1] * 150 + data[p + 2] * 29
                i += 1
        fx, fy = point[0] - x0, point[1] - y0
        r2 = float(radius * radius)
        ux, uy = direction if direction is not None else (0.0, 0.0)
        directed = direction is not None
        score = [0] * (w * h)  # unweighted, kept for the sub-pixel fit
        best = None            # (weighted, col, row, gx, gy)
        for row in range(1, h - 1):
            up, mid, down = (row - 1) * w, row * w, (row + 1) * w
            dy2 = (row - fy) * (row - fy)
            for col in range(1, w - 1):
                nw, no, ne = lum[up + col - 1], lum[up + col], \
                    lum[up + col + 1]
                we, ea = lum[mid + col - 1], lum[mid + col + 1]
                sw, so, se = lum[down + col - 1], lum[down + col], \
                    lum[down + col + 1]
                gx = (ne + 2 * ea + se) - (nw + 2 * we + sw)
                gy = (sw + 2 * so + se) - (nw + 2 * no + ne)
                if directed:
                    s = gx * ux + gy * uy
                    s = s * s
                else:
                    s = gx * gx + gy * gy
                score[mid + col] = s
                d2 = (col - fx) * (col - fx) + dy2
                if d2 > r2:
                    continue
                weighted = s * (1.0 - d2 / (r2 + 1.0))
                if best is None or weighted > best[0]:
                    best = (weighted, col, row, gx, gy)
        floor = (self.SNAP_MIN_GRAD * 256) ** 2
        if best is None or score[best[2] * w + best[1]] < floor:
            return None
        # Hysteresis: hold the previous snap unless the rival clearly
        # wins, so the point does not hop between parallel edges.
        if self.snap_last is not None and self.snap_last[0] == \
                self.level_index:
            lx, ly = self.snap_last[1]
            pc, pr = int(round(lx)) - x0, int(round(ly)) - y0
            if 1 <= pc < w - 1 and 1 <= pr < h - 1:
                d2 = (pc - fx) * (pc - fx) + (pr - fy) * (pr - fy)
                if d2 <= r2:
                    held = score[pr * w + pc] * (1.0 - d2 / (r2 + 1.0))
                    if held >= floor and best[0] < held * self.SNAP_STICKY:
                        return self.snap_last[1]
        _, col, row, gx, gy = best
        # Sub-pixel: parabola through the scores along the dominant axis
        # of the refinement direction (the measurement direction, or the
        # gradient = the edge normal).
        vx, vy = (ux, uy) if directed else (gx, gy)
        mid = row * w
        if abs(vx) >= abs(vy):
            s_m, s_0, s_p = score[mid + col - 1], score[mid + col], \
                score[mid + col + 1]
        else:
            s_m, s_0, s_p = score[mid - w + col], score[mid + col], \
                score[mid + w + col]
        denom = s_m - 2 * s_0 + s_p
        delta = 0.0 if denom == 0 else \
            max(-0.5, min(0.5, 0.5 * (s_m - s_p) / denom))
        if abs(vx) >= abs(vy):
            result = (x0 + col + delta, y0 + row)
        else:
            result = (x0 + col, y0 + row + delta)
        self.snap_last = (self.level_index, result)
        return result

    def edge_snap_world(self, point, direction=None):
        """edge_snap in world coordinates (the direction passes through
        unchanged: world -> px is a uniform scale)."""
        snapped = self.edge_snap(self.px_from_world(point), direction)
        return None if snapped is None else self.world_from_px(snapped)

    def snap_ruler_end(self, point, state):
        """The ruler end: axis/angle constraint first, then edge snap
        along the measurement direction only -- edges crossing the ruler
        attract the point, edges running with it never do -- projected
        back so a constrained point stays on its line."""
        point = self.snap_point(point, state)
        if not self.edge_snap_allowed():
            return point
        ax, ay = self.ruler_start
        dx, dy = point[0] - ax, point[1] - ay
        length = math.hypot(dx, dy)
        if not length:
            return point
        direction = (dx / length, dy / length)
        snapped = self.edge_snap_world(point, direction)
        if snapped is None:
            return point
        if state & Gdk.ModifierType.SHIFT_MASK \
                and not state & Gdk.ModifierType.CONTROL_MASK:
            return snapped     # free angle: the point may leave the ray
        t = (snapped[0] - ax) * direction[0] \
            + (snapped[1] - ay) * direction[1]
        return (ax + t * direction[0], ay + t * direction[1])

    def update_snap_hover(self, event):
        """Before the first ruler point: preview where a click would
        snap, as a crosshair (the pointer itself never warps)."""
        hover = None
        if self.edge_snap_allowed():
            point = self.event_to_world(event)
            if point is not None:
                hover = self.edge_snap_world(point)
        self.snap_hover = hover
        self.update_snap_marker()

    def refresh_snap_preview(self):
        """Toggling "m" fires no motion event: bring the hover marker or
        the live end point up to date from the pointer position itself."""
        if not self.ruler_active:
            return
        pos = self.pointer_state()
        if pos is None:
            return
        point, state = pos
        if self.ruler_start is None:
            hover = None
            if self.edge_snap_allowed():
                snapped = self.edge_snap(point)
                hover = None if snapped is None \
                    else self.world_from_px(snapped)
            self.snap_hover = hover
            self.update_snap_marker()
        elif self.ruler_end is None and self.ruler_cursor is not None:
            self.ruler_cursor = self.snap_ruler_end(
                self.world_from_px(point), state)
            self.update_ruler_overlay()

    def update_snap_marker(self):
        point = self.snap_hover
        if point is None or not self.ruler_active or not self.draw_visible \
                or self.ruler_start is not None \
                or self.rendered_size is None:
            self.snap_marker.hide()
            return
        x, y = self.image_px_to_view(self.px_from_world(point))
        view = self.scroll.get_allocation()
        if not (0 <= x <= view.width and 0 <= y <= view.height):
            self.snap_marker.hide()
            return
        if self.snap_marker.get_pixbuf() is None:  # draw once, then move
            size, c = 17, 8
            buf = GdkPixbuf.Pixbuf.new(GdkPixbuf.Colorspace.RGB, True, 8,
                                       size, size)
            buf.fill(0x00000000)
            # Four arms with an open centre, so the snapped pixel itself
            # stays visible through the gap.
            for rect in ((0, c, c - 2, 1), (c + 3, c, c - 2, 1),
                         (c, 0, 1, c - 2), (c, c + 3, 1, c - 2)):
                self.fill_rect(buf, *rect, rgba=self.RULER_CORE)
            self.snap_marker.set_from_pixbuf(buf)
        self.snap_marker.set_margin_start(max(0, px_round(x) - 8))
        self.snap_marker.set_margin_top(max(0, px_round(y) - 8))
        self.snap_marker.show()

    def image_px_to_widget(self, point):
        origin = self.image_origin()
        return (origin[0] + point[0] * self.scale_shown,
                origin[1] + point[1] * self.scale_shown)

    def image_px_to_view(self, point):
        """Image pixels -> coordinates inside the visible viewport.  The
        picture moves by whole pixels (scroll_offset), so the overlays
        take the same offset: with the raw adjustment value a fractional
        scroll (after a zoom centers on a point, a drag) put shapes a
        fraction off the picture and changed how they rounded."""
        wx, wy = self.image_px_to_widget(point)
        sx, sy = self.scroll_offset()
        return wx - sx, wy - sy

    def pattern_anchor(self):
        """Where polygon fill patterns start in the view: the top-left
        pixel of the picture the annotations belong to (the base while
        comparing layers), as fe_embed's export anchors them.  Anchored
        to the view instead, the dots shifted against the shape whenever
        the picture landed elsewhere: a 1 px wider window re-centering a
        small image, scrolling, a layer growing the canvas."""
        px, py = 0.0, 0.0
        if self.layer_mode and self.layers:
            base = self.layers[0]["pixbuf"]
            px, py = self.px_from_world((-base.get_width() / 2.0,
                                         -base.get_height() / 2.0))
        x, y = self.image_px_to_view((px, py))
        return px_round(x), px_round(y)

    def update_ruler_overlay(self):
        if not self.ruler_active or not self.draw_visible \
                or self.ruler_start is None or self.rendered_size is None:
            self.ruler_drawn = None
            self.ruler_line.hide()
            self.ruler_label.hide()
            return
        end = self.ruler_end if self.ruler_end is not None \
            else self.ruler_cursor
        view = self.scroll.get_allocation()
        a = self.image_px_to_view(self.px_from_world(self.ruler_start))
        b = self.image_px_to_view(self.px_from_world(end)) \
            if end is not None else a
        key = (a, b, end is None, self.ppu, self.unit, self.level_index,
               view.width, view.height)
        if key == self.ruler_drawn:
            return  # also breaks the redraw->allocate->redraw cycle
        self.ruler_drawn = key
        self.draw_ruler_line(a, b, view)
        if end is None:
            self.ruler_label.hide()
            return
        dist = math.hypot(end[0] - self.ruler_start[0],
                          end[1] - self.ruler_start[1])
        # measuring: the pixel count rides along until the click commits
        self.ruler_label.set_text(self.format_distance(dist, pixels=True))
        # Show before measuring: hidden widgets report a zero preferred
        # size, which would wreck the position after a Tab off/on cycle.
        self.ruler_label.show()
        # get_preferred_size includes the widget margins, and the margins
        # hold the label's PREVIOUS position; measure the text alone or
        # the label bounces between its spot and the top of the window.
        _, nat = self.ruler_label.get_preferred_size()
        text_w = nat.width - self.ruler_label.get_margin_start()
        text_h = nat.height - self.ruler_label.get_margin_top()
        x = (a[0] + b[0]) / 2 + 12
        y = (a[1] + b[1]) / 2 - text_h - 12
        x = max(2, min(x, view.width - text_w - 2))
        y = max(2, min(y, view.height - text_h - 2))
        self.ruler_label.set_margin_start(int(x))
        self.ruler_label.set_margin_top(int(y))

    def draw_ruler_line(self, a, b, view):
        """Render line + end markers into a transparent pixbuf covering
        the viewport-clipped bounding box of the segment."""
        pad = 4
        x0 = int(max(min(a[0], b[0]) - pad, 0))
        y0 = int(max(min(a[1], b[1]) - pad, 0))
        x1 = int(min(max(a[0], b[0]) + pad, view.width))
        y1 = int(min(max(a[1], b[1]) + pad, view.height))
        if x1 - x0 < 1 or y1 - y0 < 1:
            self.ruler_line.hide()  # segment entirely outside the view
            return
        buf = GdkPixbuf.Pixbuf.new(GdkPixbuf.Colorspace.RGB, True, 8,
                                   x1 - x0, y1 - y0)
        buf.fill(0x00000000)
        ax, ay = a[0] - x0, a[1] - y0
        bx, by = b[0] - x0, b[1] - y0
        if a != b:
            if ay == by:    # horizontal
                self.fill_rect(buf, min(ax, bx), ay,
                               abs(bx - ax) + 1, 1, self.RULER_CORE)
            elif ax == bx:  # vertical
                self.fill_rect(buf, ax, min(ay, by),
                               1, abs(by - ay) + 1, self.RULER_CORE)
            else:           # free angle: 1px-spaced dabs, 2x2 solid core
                seg = self.clip_segment((ax, ay), (bx, by),
                                        buf.get_width(), buf.get_height())
                if seg is not None:
                    (ax, ay), (bx, by) = seg
                    steps = min(int(max(abs(bx - ax), abs(by - ay))) + 1,
                                8000)
                    points = [(ax + (bx - ax) * i / steps,
                               ay + (by - ay) * i / steps)
                              for i in range(steps + 1)]
                    for x, y in points:
                        self.fill_rect(buf, x - 1, y - 1, 2, 2,
                                       self.RULER_CORE)
        if a != b:  # outward arrowheads, direction survives clipping
            ang = math.atan2(by - ay, bx - ax)
            self.stamp_arrow(buf, (bx, by), ang, self.RULER_CORE)
            self.stamp_arrow(buf, (ax, ay), ang + math.pi, self.RULER_CORE)
        else:       # single anchor point: no direction yet
            self.fill_rect(buf, ax - 2, ay - 2, 5, 5, self.RULER_CORE)
        self.ruler_line.set_from_pixbuf(buf)
        self.ruler_line.set_margin_start(x0)
        self.ruler_line.set_margin_top(y0)
        self.ruler_line.show()

    def stamp_segment(self, buf, a, b, casing, core, width=1, dash=0):
        """Stamp a segment; width in px, dash 0=solid 1=dashed 2=dotted.
        casing/core may each be None to draw a single pass (multi-segment
        shapes stamp all casing first, then all core, to keep corners).
        The dash phase is anchored at a, so it holds still while panning."""
        ax, ay = a
        bx, by = b
        if dash == 0 and ay == by:    # horizontal, solid: two flat rects
            y0 = ay - width // 2
            if casing is not None:
                self.fill_rect(buf, min(ax, bx), y0 - 1,
                               abs(bx - ax) + 1, width + 2, casing)
            if core is not None:
                self.fill_rect(buf, min(ax, bx), y0,
                               abs(bx - ax) + 1, width, core)
        elif dash == 0 and ax == bx:  # vertical, solid
            x0 = ax - width // 2
            if casing is not None:
                self.fill_rect(buf, x0 - 1, min(ay, by),
                               width + 2, abs(by - ay) + 1, casing)
            if core is not None:
                self.fill_rect(buf, x0, min(ay, by),
                               width, abs(by - ay) + 1, core)
        else:           # free angle or dashed: 1px-spaced dabs
            seg = self.clip_segment(a, b, buf.get_width(),
                                    buf.get_height())
            if seg is None:
                return
            (sx, sy), (ex, ey) = seg
            steps = min(int(max(abs(ex - sx), abs(ey - sy))) + 1, 8000)
            spacing = math.hypot(ex - sx, ey - sy) / max(steps, 1)
            base = math.hypot(sx - ax, sy - ay)  # clipped-away length
            if dash == 1:
                on, period = 3 * width + 3, 5 * width + 6
            elif dash == 2:
                on, period = 1, 3 * width + 3
            else:
                on = period = 1
            points = [(sx + (ex - sx) * i / steps,
                       sy + (ey - sy) * i / steps)
                      for i in range(steps + 1)
                      if not dash or (base + i * spacing) % period < on]
            off = width // 2 + 1
            if casing is not None:
                for x, y in points:
                    self.fill_rect(buf, x - off, y - off,
                                   width + 2, width + 2, casing)
            if core is not None:
                for x, y in points:
                    self.fill_rect(buf, x - off, y - off,
                                   width + 1, width + 1, core)

    def stamp_arrow(self, buf, tip, ang, rgba, size=11, half=4):
        """Solid triangular arrowhead, tip at the given point and
        pointing along ang in screen radians (floe's ruler ends)."""
        ux, uy = math.cos(ang), math.sin(ang)
        bx, by = tip[0] - size * ux, tip[1] - size * uy
        self.fill_polygon(buf, [(tip[0], tip[1]),
                                (bx - half * uy, by + half * ux),
                                (bx + half * uy, by - half * ux)], rgba)

    @staticmethod
    def clip_segment(a, b, width, height, pad=4):
        """Clip a segment to the buffer (Liang-Barsky); None if outside.

        Sampling density is derived from the segment length, so stamping
        an unclipped segment that extends far outside the buffer would
        spread the dabs thin inside it."""
        t0, t1 = 0.0, 1.0
        dx, dy = b[0] - a[0], b[1] - a[1]
        for p, q in ((-dx, a[0] + pad), (dx, width + pad - a[0]),
                     (-dy, a[1] + pad), (dy, height + pad - a[1])):
            if p == 0:
                if q < 0:
                    return None
                continue
            r = q / float(p)
            if p < 0:
                if r > t1:
                    return None
                t0 = max(t0, r)
            else:
                if r < t0:
                    return None
                t1 = min(t1, r)
        if t0 > t1:
            return None
        return ((a[0] + t0 * dx, a[1] + t0 * dy),
                (a[0] + t1 * dx, a[1] + t1 * dy))

    ELLIPSE_BLOCK = 64     # perimeter samples per visibility block

    @classmethod
    def ellipse_dabs(cls, cx, cy, rx, ry, buf_w, buf_h, margin, dash, on,
                     period):
        """Dab centers ~1px apart along an ellipse outline, those within
        margin of the buffer; a dashed outline (dash != 0) keeps the
        ones where the arc length mod period is under on.  Up to 8000
        samples they are all walked; a bigger outline (zoomed in, far
        larger than the view) goes in ELLIPSE_BLOCK-sample blocks and
        only blocks near the buffer are sampled, each starting its dash
        count at the sum of the block chords before it - fixed per
        block, so the dashes hold still while panning."""
        steps = max(int(6.4 * max(rx, ry)), 16)
        block = steps if steps <= 8000 else cls.ELLIPSE_BLOCK
        points = []
        base = 0.0
        for lo in range(0, steps, block):
            hi = min(lo + block, steps)
            t0, t1 = 2 * math.pi * lo / steps, 2 * math.pi * hi / steps
            ax, ay = cx + rx * math.cos(t0), cy + ry * math.sin(t0)
            bx, by = cx + rx * math.cos(t1), cy + ry * math.sin(t1)
            chord = math.hypot(bx - ax, by - ay)
            pad = chord + margin  # the arc strays less than its chord
            if block < steps and (
                    max(ax, bx) < -pad or min(ax, bx) > buf_w + pad
                    or max(ay, by) < -pad or min(ay, by) > buf_h + pad):
                base += chord
                continue
            cum = base
            prev = None
            for i in range(lo, hi):
                x = cx + rx * math.cos(2 * math.pi * i / steps)
                y = cy + ry * math.sin(2 * math.pi * i / steps)
                if prev is not None:
                    cum += math.hypot(x - prev[0], y - prev[1])
                prev = (x, y)
                if dash and cum % period >= on:
                    continue
                if -margin <= x <= buf_w + margin \
                        and -margin <= y <= buf_h + margin:
                    points.append((x, y))
            base += chord
        return points

    @classmethod
    def fill_polygon(cls, buf, pts, rgba):
        """Even-odd scanline fill of a polygon in view coordinates: one
        span per row between successive edge crossings.  fill()
        replaces pixels, so the alpha shows the image through, matching
        the box/ellipse interiors."""
        top = max(int(min(p[1] for p in pts)), 0)
        bottom = min(int(max(p[1] for p in pts)) + 1, buf.get_height())
        edges = list(zip(pts, pts[1:] + pts[:1]))
        for row in range(top, bottom):
            yc = row + 0.5  # half-open rule: vertices count once
            xs = []
            for (x1, y1), (x2, y2) in edges:
                if (y1 <= yc < y2) or (y2 <= yc < y1):
                    xs.append(x1 + (yc - y1) * (x2 - x1) / (y2 - y1))
            xs.sort()
            for i in range(0, len(xs) - 1, 2):
                cls.fill_rect(buf, xs[i], row, xs[i + 1] - xs[i], 1, rgba)

    @staticmethod
    def fill_rect(buf, x, y, w, h, rgba):
        # px_round, not round(): the spot must not depend on where the
        # picture sits in the view (lengths are position-free)
        x, y, w, h = px_round(x), px_round(y), int(round(w)), int(round(h))
        if x < 0:
            w += x
            x = 0
        if y < 0:
            h += y
            y = 0
        w = min(w, buf.get_width() - x)
        h = min(h, buf.get_height() - y)
        if w > 0 and h > 0:
            buf.new_subpixbuf(x, y, w, h).fill(rgba)

    @classmethod
    def stamp_frame(cls, buf, ax, ay, bx, by, width, rgba):
        """A rectangle outline, its lines width wide centered on the
        edges of (ax, ay)-(bx, by)."""
        off = width // 2
        cls.fill_rect(buf, ax - off, ay - off, bx - ax + width, width,
                      rgba)                                        # top
        cls.fill_rect(buf, ax - off, by - off, bx - ax + width, width,
                      rgba)                                        # bottom
        cls.fill_rect(buf, ax - off, ay - off, width, by - ay + width,
                      rgba)                                        # left
        cls.fill_rect(buf, bx - off, ay - off, width, by - ay + width,
                      rgba)                                        # right

    _pat_strips = {}   # (bitmap hex, rgba) -> tiled strip pixbuf

    @classmethod
    def _pat_strip(cls, hexs, rgba, width):
        """Width-spanning 16-row strip of a fill pattern in rgba
        (on-bits colored, off-bits transparent), tiled from one
        16x16 pixbuf and cached per (pattern, color) - so a masked
        polygon fill costs one composite per span, not per pixel."""
        strip = cls._pat_strips.get((hexs, rgba))
        if strip is not None and strip.get_width() >= width:
            return strip
        w = ((max(width, 16) + 15) // 16) * 16
        tile = GdkPixbuf.Pixbuf.new(GdkPixbuf.Colorspace.RGB, True, 8,
                                    16, 16)
        tile.fill(0x00000000)
        for y in range(16):
            r = int(hexs[y * 4:y * 4 + 4], 16)
            for x in range(16):
                if (r >> (15 - x)) & 1:   # MSB = leftmost pixel
                    tile.new_subpixbuf(x, y, 1, 1).fill(rgba)
        strip = GdkPixbuf.Pixbuf.new(GdkPixbuf.Colorspace.RGB, True, 8,
                                     w, 16)
        strip.fill(0x00000000)
        for x in range(0, w, 16):
            tile.composite(strip, x, 0, 16, 16, x, 0, 1, 1,
                           GdkPixbuf.InterpType.NEAREST, 255)
        cls._pat_strips[(hexs, rgba)] = strip
        return strip

    @classmethod
    def fill_polygon_pat(cls, buf, pts, rgba, pat, anchor=(0, 0)):
        """fill_polygon through a 16x16 fill-pattern mask (a floe
        FILL_PATTERNS name or pat:HEX64): on-bits paint rgba, off-bits
        leave the image - a pattern of opaque pixels instead of a
        translucent wash (the floe viewer's DRC error fill).  The
        pattern's top-left bit sits at buf pixel anchor (the picture's
        top-left, see pattern_anchor) and repeats from there, MSB =
        leftmost."""
        hexs = pat[4:] if pat.startswith("pat:") else FILL_PATTERNS[pat]
        top = max(int(min(p[1] for p in pts)), 0)
        bottom = min(int(max(p[1] for p in pts)) + 1, buf.get_height())
        if bottom <= top:
            return
        # The strip is one period wider than buf so it can start up to
        # 15 px left of buf x 0: buf x takes strip x + 16 - ax.
        ax, ay = anchor[0] % 16, anchor[1]
        strip = cls._pat_strip(hexs, rgba, buf.get_width() + 16)
        edges = list(zip(pts, pts[1:] + pts[:1]))
        for row in range(top, bottom):
            yc = row + 0.5  # half-open rule: vertices count once
            xs = []
            for (x1, y1), (x2, y2) in edges:
                if (y1 <= yc < y2) or (y2 <= yc < y1):
                    xs.append(x1 + (yc - y1) * (x2 - x1) / (y2 - y1))
            xs.sort()
            for i in range(0, len(xs) - 1, 2):
                x0 = max(px_round(xs[i]), 0)
                x1 = min(px_round(xs[i + 1]), buf.get_width())
                if x1 > x0:
                    strip.composite(buf, x0, row, x1 - x0, 1,
                                    ax - 16, row - (row - ay) % 16, 1, 1,
                                    GdkPixbuf.InterpType.NEAREST, 255)

    # -- next-level coverage hint --------------------------------------------

    def update_view_overlays(self):
        self.update_ruler_overlay()
        self.update_snap_marker()
        self.update_hint_overlay()
        self.update_diff_overlay()
        self.update_anno_overlay()

    # -- shape/text annotations ------------------------------------------

    def set_anno_tool(self, tool):
        if tool is not None and self.pixbuf is None:
            return  # animations are shown unscaled and unannotated
        if tool is not None:
            if self.ruler_active:   # tools are exclusive
                self.ruler_active = False
                self.ruler_start = self.ruler_end = self.ruler_cursor = None
                self.ruler_axis = self.ruler_dir = None
                self.update_ruler_overlay()
            if not self.draw_visible:
                self.draw_visible = True  # drawing needs its overlays back
            self.clear_selection()
            self.drop_layer_align()
        self.anno_tool = tool
        self.anno_start = self.anno_cursor = None
        del self.anno_path[:]
        self.set_viewport_cursor(self.tool_cursor())
        self.update_view_overlays()
        self.update_mode_toast()

    def anno_color(self):
        return self.anno_line_color

    @staticmethod
    def color_rgba(hex_color, alpha=0xFF):
        """"#RRGGBB" -> the 0xRRGGBBAA pixbuf fill value."""
        return (int(hex_color[1:], 16) << 8) | alpha

    def finish_path(self):
        """Commit the in-progress path/polygon (double-click or Enter);
        too few vertices (2 for a path, 3 for a polygon) is just a
        cancel.  The tool stays active for the next one."""
        kind = self.anno_tool
        points = list(self.anno_path)
        del self.anno_path[:]
        self.anno_start = self.anno_cursor = None
        self.anno_rev += 1
        if len(points) >= (3 if kind == "polygon" else 2):
            anno = {"kind": kind, "points": points,
                    "color": self.anno_color(),
                    "width": self.anno_line_width,
                    "dash": self.anno_line_dash}
            if kind == "polygon":
                if self.anno_fill:
                    anno["fill"] = self.anno_fill_color
                    anno["fill_alpha"] = self.anno_fill_alpha
                    if self.anno_fill_pat:
                        anno["fill_pat"] = self.anno_fill_pat
                if not self.anno_outline:
                    anno["outline"] = False
            if not self.anno_casing:
                anno["casing"] = False
            self.annotations.append(anno)
            self.anno_undo.append(("add", anno, None))
            del self.anno_redo[:]
        self.update_anno_overlay()
        self.update_dirty()
        self.update_mode_toast()

    def constrain_corner(self, point, state):
        """Shift constrains: square/circle for shapes, 0/45/90 for lines."""
        if not state & Gdk.ModifierType.SHIFT_MASK:
            return point
        ax, ay = self.anno_start
        dx, dy = point[0] - ax, point[1] - ay
        if self.anno_tool in ("line", "path", "polygon"):
            if abs(dx) > 2 * abs(dy):
                return (point[0], ay)        # horizontal
            if abs(dy) > 2 * abs(dx):
                return (ax, point[1])        # vertical
        side = max(abs(dx), abs(dy))         # square/circle/45-degree line
        return (ax + (side if dx >= 0 else -side),
                ay + (side if dy >= 0 else -side))

    def update_anno_overlay(self):
        selected = self.valid_selection()
        texts = [x for x in self.annotations if x["kind"] == "text"]
        rulers = [x for x in self.annotations if x["kind"] == "ruler"]
        shapes = [x for x in self.annotations
                  if x["kind"] not in ("text", "ruler")]
        preview = None
        if self.anno_tool in ("box", "ellipse", "line") \
                and self.anno_start is not None \
                and self.anno_cursor is not None:
            preview = {"kind": self.anno_tool, "a": self.anno_start,
                       "b": self.anno_cursor, "color": self.anno_color(),
                       "width": self.anno_line_width,
                       "dash": self.anno_line_dash}
            if self.anno_tool in ("box", "ellipse"):
                if self.anno_fill:
                    preview["fill"] = self.anno_fill_color
                    preview["fill_alpha"] = self.anno_fill_alpha
                if not self.anno_outline:
                    preview["outline"] = False
            if not self.anno_casing:
                preview["casing"] = False
        elif self.anno_tool in ("path", "polygon") and self.anno_path:
            pts = list(self.anno_path)
            if self.anno_cursor is not None:
                pts.append(self.anno_cursor)  # rubber band to the mouse
            if len(pts) >= 2:
                preview = {"kind": self.anno_tool, "points": pts,
                           "color": self.anno_color(),
                           "width": self.anno_line_width,
                           "dash": self.anno_line_dash}
                if self.anno_tool == "polygon":
                    if self.anno_fill:
                        preview["fill"] = self.anno_fill_color
                        preview["fill_alpha"] = self.anno_fill_alpha
                        if self.anno_fill_pat:
                            preview["fill_pat"] = self.anno_fill_pat
                    if not self.anno_outline:
                        preview["outline"] = False
                if not self.anno_casing:
                    preview["casing"] = False
        if not self.draw_visible or self.rendered_size is None \
                or not (shapes or rulers or preview or texts):
            self.anno_drawn = None
            self.anno_image.hide()
            for anno in self.annotations:
                if "label" in anno:
                    anno["label"].hide()
            return
        view = self.scroll.get_allocation()
        # The image allocation belongs in the key: right after a zoom/fit
        # change the overlays are drawn once against the STALE allocation,
        # and without it the corrected layout pass would hit the cache and
        # leave annotations displaced.
        img_alloc = self.canvas.get_allocation()
        key = (self.anno_rev, self.anno_line_color, self.anno_line_width,
               self.anno_line_dash, self.anno_casing, self.anno_outline,
               self.anno_fill, self.anno_fill_color, self.anno_fill_alpha,
               self.anno_fill_pat,
               self.anno_highlight,
               preview and (preview.get("a"), preview.get("b"),
                            tuple(preview.get("points", ()))),
               self.scroll.get_hadjustment().get_value(),
               self.scroll.get_vadjustment().get_value(),
               self.scale_shown, self.level_index, self.rendered_size,
               self.ppu, self.unit,  # the ruler readouts convert with them
               img_alloc.x, img_alloc.y, img_alloc.width, img_alloc.height,
               view.width, view.height)
        if key == self.anno_drawn:
            return  # also breaks the redraw->allocate->redraw cycle
        self.anno_drawn = key
        buf = GdkPixbuf.Pixbuf.new(GdkPixbuf.Colorspace.RGB, True, 8,
                                   max(view.width, 1), max(view.height, 1))
        buf.fill(0x00000000)
        for shape in shapes:
            self.stamp_annotation(buf, shape, self.anno_highlight)
        if preview is not None:
            self.stamp_annotation(buf, preview, self.anno_highlight)
        # Rulers stamp last: fills replace pixels (no blending), so a
        # box drawn later would erase an earlier measurement line.
        # Measurements stay readable above any shape, like the live
        # ruler widget does.
        for anno in rulers:
            self.stamp_annotation(buf, anno)
        if selected is not None and selected["kind"] != "text":
            if selected["kind"] in ("path", "polygon"):
                corners = tuple(
                    self.image_px_to_view(self.px_from_world(p))
                    for p in selected["points"])
                active = corners[self.anno_edit_anchor] \
                    if isinstance(self.anno_edit_anchor, int) else None
            else:
                a = self.image_px_to_view(
                    self.px_from_world(selected["a"]))
                b = self.image_px_to_view(
                    self.px_from_world(selected["b"]))
                if selected["kind"] in ("box", "ellipse"):
                    x0, x1 = sorted((a[0], b[0]))
                    y0, y1 = sorted((a[1], b[1]))
                    corners = ((x0, y0), (x1, y0), (x0, y1), (x1, y1))
                else:
                    corners = (a, b)   # line/ruler: the two endpoints
                active = {"a": a, "b": b}.get(self.anno_edit_anchor)
            self.stamp_selection(buf, corners, active)
        for anno in texts:
            x, y = self.image_px_to_view(self.px_from_world(anno["at"]))
            if -20 <= x <= view.width and -10 <= y <= view.height:
                anno["label"].set_margin_start(int(max(0, x)))
                anno["label"].set_margin_top(int(max(0, y)))
                anno["label"].show()
                if anno is selected:
                    # get_preferred_size reflects the text as it is NOW;
                    # the allocation lags a layout pass and reads 1x1
                    # right after an edit rebuilt the label, which shrank
                    # the handles to a dot.  Margins hold the position
                    # set above, so subtract them for the text itself.
                    _, nat = anno["label"].get_preferred_size()
                    w = max(nat.width
                            - anno["label"].get_margin_start(), 10)
                    h = max(nat.height
                            - anno["label"].get_margin_top(), 10)
                    self.stamp_selection(buf, ((x, y), (x + w, y),
                                               (x, y + h), (x + w, y + h)))
            else:
                anno["label"].hide()
        # Which rulers are on-screen this pass; a single one keeps its plain
        # up-right readout, several switch to spread-out placement + leaders.
        vis = []
        for anno in rulers:
            a = self.image_px_to_view(self.px_from_world(anno["a"]))
            b = self.image_px_to_view(self.px_from_world(anno["b"]))
            mid_x, mid_y = (a[0] + b[0]) / 2, (a[1] + b[1]) / 2
            if -40 <= mid_x <= view.width and -20 <= mid_y <= view.height:
                vis.append((anno, a, b, mid_x, mid_y))
            else:
                anno["label"].hide()
        multi = len(vis) > 1
        segs = [(a, b) for _, a, b, _, _ in vis]
        placed = []    # rects of ruler labels already positioned this pass
        leaders = []   # leader segments already claimed, kept clear of rects
        for idx, (anno, a, b, mid_x, mid_y) in enumerate(vis):
            label = anno["label"]
            dist = math.hypot(anno["b"][0] - anno["a"][0],
                              anno["b"][1] - anno["a"][1])
            label.set_text(self.format_distance(dist))
            label.show()   # a hidden label measures as zero
            # get_preferred_size folds in the margins, which still hold the
            # previous position; subtract them for the text's own size.
            _, nat = label.get_preferred_size()
            text_w = nat.width - label.get_margin_start()
            text_h = nat.height - label.get_margin_top()
            if multi:   # off the shared crossing, beside each own line
                others = segs[:idx] + segs[idx + 1:]
                x, y = self.pick_ruler_label_spot(a, b, text_w, text_h,
                                                  placed, leaders, others,
                                                  view)
            else:
                x, y = self.avoid_label_overlap(mid_x + 10,
                                                mid_y - text_h - 6,
                                                text_w, text_h, placed, view)
            label.set_margin_start(int(x))
            label.set_margin_top(int(y))
            rect = (x, y, x + text_w, y + text_h)
            placed.append(rect)
            if multi:
                seg = self.ruler_leader_seg(a, b, rect)
                if seg is not None:
                    leaders.append(seg)
        # With several rulers a bare readout no longer says which line it
        # measures (crossing rulers especially); tie each back to its own
        # line with a dotted leader, distinct from the solid ruler lines.
        # Labels are widgets stacked above this pixbuf, so a leader can
        # never paint over a chip -- the placement above keeps leaders and
        # foreign chips apart instead.
        for end, foot in leaders:
            self.stamp_segment(buf, end, foot, None,
                               self.RULER_CORE, 1, 2)
        self.anno_image.set_from_pixbuf(buf)
        self.anno_image.set_margin_start(0)
        self.anno_image.set_margin_top(0)
        self.anno_image.show()

    @staticmethod
    def rects_overlap(p, q):
        return (p[0] < q[2] and p[2] > q[0]
                and p[1] < q[3] and p[3] > q[1])

    def avoid_label_overlap(self, x, y, w, h, placed, view):
        """Nudge a w*h label from its desired (x, y) so it clears every
        ruler label already placed this pass: drop it just below the
        blocking label, wrap to a fresh column when one fills, and keep it
        inside the viewport.  Without this, rulers whose midpoints sit close
        together stack their readouts on the same spot and become unreadable.
        Best-effort and bounded: a viewport packed edge-to-edge with labels
        may still leave a residual overlap rather than loop forever."""
        gap = 3
        max_x = max(2, view.width - w - 2)
        max_y = max(2, view.height - h - 2)
        x = min(max(2, x), max_x)
        y = min(max(2, y), max_y)
        for _ in range(len(placed) * 2 + 2):
            rect = (x, y, x + w, y + h)
            hit = next((r for r in placed if self.rects_overlap(rect, r)),
                       None)
            if hit is None:
                break
            y = hit[3] + gap            # just below the blocking label
            if y > max_y:               # column full: start the next one
                x = min(x + w + gap, max_x)
                y = 2
        return x, y

    def ruler_label_spot(self, a, b, mid_x, mid_y, w, h):
        """Desired top-left for a ruler's readout when several rulers share
        the view.  Shift along the line (tangent) so crossing rulers don't
        pile their labels and leaders on the shared crossing, then lift off
        the line (normal) so each chip sits beside its own line.  The leader
        then lands on a distinct stretch of that line, away from the crossing."""
        dvx, dvy = b[0] - a[0], b[1] - a[1]
        length = math.hypot(dvx, dvy) or 1.0
        tx, ty = dvx / length, dvy / length         # unit tangent
        nx, ny = -ty, tx                             # unit normal
        if ny > 0 or (abs(ny) < 1e-9 and nx < 0):    # aim the normal upward
            nx, ny = -nx, -ny
        sdir = 1.0 if tx >= 0 else -1.0              # lean toward the right end
        shift = min(0.30 * length, 64.0)
        foot_x = mid_x + sdir * tx * shift
        foot_y = mid_y + sdir * ty * shift
        lift = (abs(nx) * w + abs(ny) * h) / 2.0 + 12
        return foot_x + nx * lift - w / 2.0, foot_y + ny * lift - h / 2.0

    @staticmethod
    def seg_hits_rect(p, q, rect):
        """Does segment p-q pass through rect?  (Liang-Barsky reject test.)"""
        x0, y0, x1, y1 = rect
        dx, dy = q[0] - p[0], q[1] - p[1]
        t0, t1 = 0.0, 1.0
        for num, den in ((p[0] - x0, -dx), (x1 - p[0], dx),
                         (p[1] - y0, -dy), (y1 - p[1], dy)):
            if den == 0:
                if num < 0:
                    return False
            else:
                r = num / den
                if den < 0:
                    t0 = max(t0, r)   # entering this boundary
                else:
                    t1 = min(t1, r)   # leaving it
                if t0 > t1:
                    return False
        return True

    @staticmethod
    def ruler_leader_seg(a, b, rect):
        """Leader for a readout at rect: from the label edge to the closest
        point of segment a-b.  The foot lands on that specific line (not a
        shared crossing), so crossing rulers stay identifiable.  None when
        the segment already passes under the label -- adjacency says it all."""
        lx0, ly0, lx1, ly1 = rect
        lcx, lcy = (lx0 + lx1) / 2.0, (ly0 + ly1) / 2.0
        dx, dy = b[0] - a[0], b[1] - a[1]
        denom = dx * dx + dy * dy
        t = 0.0 if denom == 0 else \
            ((lcx - a[0]) * dx + (lcy - a[1]) * dy) / denom
        t = max(0.0, min(1.0, t))
        px, py = a[0] + t * dx, a[1] + t * dy
        ex = min(max(px, lx0), lx1)   # stop at the label boundary
        ey = min(max(py, ly0), ly1)
        if abs(ex - px) < 1 and abs(ey - py) < 1:
            return None
        return ((ex, ey), (px, py))

    def pick_ruler_label_spot(self, a, b, w, h, placed, leaders, others,
                              view):
        """Place one ruler's readout so the whole arrangement stays legible:
        try anchor points along the ruler's own line and both sides of it,
        and take the first spot whose chip covers no other chip or leader
        and whose own leader does not run under an earlier chip (chips are
        widgets above the overlay, so anything under one is lost).  The
        strict first sweep also refuses to cover the other rulers' lines
        themselves, which walks chips away from a shared crossing; rulers
        packed too closely for that (near-parallel neighbours) retry without
        it, and the plain spread + shove remains the last resort."""
        dvx, dvy = b[0] - a[0], b[1] - a[1]
        length = math.hypot(dvx, dvy) or 1.0
        tx, ty = dvx / length, dvy / length
        # first side = the upward normal, matching the single-ruler habit
        first = -1.0 if tx > 0 else 1.0
        for strict in (True, False):
            for frac in (0.5, 0.34, 0.66, 0.2, 0.8):
                ax = a[0] + dvx * frac
                ay = a[1] + dvy * frac
                if not (0 <= ax <= view.width and 0 <= ay <= view.height):
                    continue   # anchor scrolled out: label points nowhere
                for side in (first, -first):
                    nx, ny = -ty * side, tx * side
                    lift = (abs(nx) * w + abs(ny) * h) / 2.0 + 12
                    x = ax + nx * lift - w / 2.0
                    y = ay + ny * lift - h / 2.0
                    x = min(max(2, x), max(2, view.width - w - 2))
                    y = min(max(2, y), max(2, view.height - h - 2))
                    rect = (x, y, x + w, y + h)
                    if any(self.rects_overlap(rect, r) for r in placed):
                        continue
                    if any(self.seg_hits_rect(s[0], s[1], rect)
                           for s in leaders):
                        continue   # chip would sit on an earlier leader
                    if strict and any(self.seg_hits_rect(oa, ob, rect)
                                      for oa, ob in others):
                        continue   # chip would cover someone else's line
                    seg = self.ruler_leader_seg(a, b, rect)
                    if seg is not None and any(
                            self.seg_hits_rect(seg[0], seg[1], r)
                            for r in placed):
                        continue   # leader would vanish under a chip
                    return x, y
        mid_x, mid_y = (a[0] + b[0]) / 2, (a[1] + b[1]) / 2
        x, y = self.ruler_label_spot(a, b, mid_x, mid_y, w, h)
        return self.avoid_label_overlap(x, y, w, h, placed, view)

    def stamp_annotation(self, buf, shape, highlight=False):
        """highlight ("h"): thicker stroke under a neon-green halo, so
        the drawn shapes pop on a busy image.  Rulers keep their own
        colors (the branch below returns first) and texts are labels."""
        if shape["kind"] in ("path", "polygon"):
            pts = [self.image_px_to_view(self.px_from_world(p))
                   for p in shape["points"]]
            core = self.color_rgba(shape["color"])
            casing = self.ANNO_CASING if shape.get("casing", True) \
                else None
            width = shape.get("width", 1)
            dash = shape.get("dash", 0)
            if highlight:
                casing = self.HIGHLIGHT_CASING
                width = min(width + 2, 12)
            if shape["kind"] == "polygon":
                # interior first so the outline stays on top (like the
                # box/ellipse fills)
                if shape.get("fill") and len(pts) >= 3:
                    rgba = self.color_rgba(
                        shape["fill"], shape.get("fill_alpha", 0x59))
                    if shape.get("fill_pat"):
                        self.fill_polygon_pat(buf, pts, rgba,
                                              shape["fill_pat"],
                                              self.pattern_anchor())
                    else:
                        self.fill_polygon(buf, pts, rgba)
                if not shape.get("outline", True):
                    return
                segments = list(zip(pts, pts[1:] + pts[:1]))  # closed
            else:
                segments = list(zip(pts, pts[1:]))
            # all casing first, then all core, so a later segment cannot
            # cut into a finished corner's core
            if casing is not None:
                for sa, sb in segments:
                    self.stamp_segment(buf, sa, sb, casing, None,
                                       width, dash)
            for sa, sb in segments:
                self.stamp_segment(buf, sa, sb, None, core, width, dash)
            return
        a = self.image_px_to_view(self.px_from_world(shape["a"]))
        b = self.image_px_to_view(self.px_from_world(shape["b"]))
        if shape["kind"] == "ruler":
            self.stamp_segment(buf, a, b, None, self.RULER_CORE)
            if a != b:  # outward arrowheads at both ends (floe's look)
                ang = math.atan2(b[1] - a[1], b[0] - a[0])
                self.stamp_arrow(buf, b, ang, self.RULER_CORE)
                self.stamp_arrow(buf, a, ang + math.pi, self.RULER_CORE)
            else:
                self.fill_rect(buf, a[0] - 2, a[1] - 2, 5, 5,
                               self.RULER_CORE)
            return
        core = self.color_rgba(shape["color"])
        casing = self.ANNO_CASING if shape.get("casing", True) else None
        stroke_w = shape.get("width", 1)
        if highlight:
            casing = self.HIGHLIGHT_CASING
            stroke_w = min(stroke_w + 2, 12)
        if shape["kind"] == "line":
            self.stamp_segment(buf, a, b, casing, core,
                               stroke_w, shape.get("dash", 0))
            return
        x0, x1 = sorted((a[0], b[0]))
        y0, y1 = sorted((a[1], b[1]))
        # The interior paints first so the outline stays on top; fill()
        # replaces pixels (no blending), so the translucent alpha shows
        # the image through the overlay rather than stacking.
        fill_rgba = None
        if shape.get("fill"):
            fill_rgba = self.color_rgba(
                shape["fill"], shape.get("fill_alpha", 0x59))
        outline = shape.get("outline", True)
        stroke_dash = shape.get("dash", 0)
        if shape["kind"] == "box":
            if fill_rgba is not None:
                self.fill_rect(buf, x0, y0, x1 - x0, y1 - y0, fill_rgba)
            if not outline:
                return
            if stroke_dash == 0:   # solid: flat rects with square corners
                for pass_w, rgba in ((stroke_w + 2, casing),
                                     (stroke_w, core)):
                    if rgba is None:
                        continue  # halo switched off
                    off = pass_w // 2
                    self.fill_rect(buf, x0 - off, y0 - off,
                                   x1 - x0 + pass_w, pass_w, rgba)  # top
                    self.fill_rect(buf, x0 - off, y1 - off,
                                   x1 - x0 + pass_w, pass_w, rgba)  # bottom
                    self.fill_rect(buf, x0 - off, y0 - off,
                                   pass_w, y1 - y0 + pass_w, rgba)  # left
                    self.fill_rect(buf, x1 - off, y0 - off,
                                   pass_w, y1 - y0 + pass_w, rgba)  # right
            else:  # dashed: four edge segments; all casing first so a
                   # later edge cannot cut into a finished corner's core
                corners = ((x0, y0), (x1, y0), (x1, y1), (x0, y1))
                edges = tuple(zip(corners, corners[1:] + corners[:1]))
                if casing is not None:
                    for ea, eb in edges:
                        self.stamp_segment(buf, ea, eb, casing, None,
                                           stroke_w, stroke_dash)
                for ea, eb in edges:
                    self.stamp_segment(buf, ea, eb, None, core,
                                       stroke_w, stroke_dash)
            return
        # ellipse: 1px-spaced dabs along the perimeter
        cx, cy = (x0 + x1) / 2.0, (y0 + y1) / 2.0
        rx, ry = (x1 - x0) / 2.0, (y1 - y0) / 2.0
        buf_w, buf_h = buf.get_width(), buf.get_height()
        if fill_rgba is not None and rx >= 1 and ry >= 1:
            # interior as one span per visible row
            for row in range(max(int(cy - ry) + 1, 0),
                             min(int(cy + ry) + 1, buf_h)):
                offset = (row - cy) / ry
                half = rx * math.sqrt(max(0.0, 1.0 - offset * offset))
                self.fill_rect(buf, cx - half, row, 2 * half, 1, fill_rgba)
        if not outline:
            return
        if stroke_dash == 1:
            on, period = 3 * stroke_w + 3, 5 * stroke_w + 6
        elif stroke_dash == 2:
            on, period = 1, 3 * stroke_w + 3
        else:
            on = period = 1
        points = self.ellipse_dabs(cx, cy, rx, ry, buf_w, buf_h,
                                   3 + stroke_w, stroke_dash, on, period)
        off = stroke_w // 2 + 1
        if casing is not None:
            for x, y in points:
                self.fill_rect(buf, x - off, y - off,
                               stroke_w + 2, stroke_w + 2, casing)
        for x, y in points:
            self.fill_rect(buf, x - off, y - off,
                           stroke_w + 1, stroke_w + 1, core)

    def stamp_selection(self, buf, points, active=None):
        """Corner handles marking the keyboard-selected annotation; the
        anchor the arrows drag ("e") grows a white core."""
        for x, y in points:
            self.fill_rect(buf, x - 5, y - 5, 11, 11, self.HANDLE_CASING)
            self.fill_rect(buf, x - 3, y - 3, 7, 7, self.HANDLE_CORE)
        if active is not None:
            x, y = active
            self.fill_rect(buf, x - 6, y - 6, 13, 13, self.HANDLE_CASING)
            self.fill_rect(buf, x - 4, y - 4, 9, 9, 0xFFFFFFFF)

    def restore_focus(self):
        """Hand the keyboard back to the main window after a modal
        dialog: some backends (macOS quartz notably) fail to refocus the
        parent when a transient closes, leaving every key -- the Esc that
        the mode toast promises included -- dead until a click."""
        self.window.present()
        target = self.browser_view if self.browser_active else self.scroll
        target.grab_focus()

    @staticmethod
    def cancel_on_escape(dialog):
        """Esc cancels the dialog even when the focus sits in a text
        widget whose input method (macOS quartz) would swallow the key
        before the dialog's default Esc-close binding runs: a handler on
        the dialog itself sees the key before the focus-widget forward."""
        def on_dialog_key(widget, event):
            if Gdk.keyval_name(event.keyval) == "Escape":
                dialog.response(Gtk.ResponseType.CANCEL)
                return True
            return False
        dialog.connect("key-press-event", on_dialog_key)

    def ask_annotation_text(self, point, edit=None):
        """Text dialog: creates an annotation at point, or reworks the
        existing one passed as edit (selection + "e")."""
        dialog = Gtk.Dialog(title="Edit Text" if edit else "Text",
                            transient_for=self.window, modal=True)
        self.cancel_on_escape(dialog)
        dialog.set_keep_above(True)  # stay over a fullscreen parent
        dialog.add_button("Cancel", Gtk.ResponseType.CANCEL)
        dialog.add_button("OK", Gtk.ResponseType.OK)
        dialog.set_default_response(Gtk.ResponseType.OK)
        view = Gtk.TextView()
        view.set_wrap_mode(Gtk.WrapMode.WORD_CHAR)
        editable = TextViewEditable(view)
        scroll = Gtk.ScrolledWindow()
        scroll.set_policy(Gtk.PolicyType.AUTOMATIC,
                          Gtk.PolicyType.AUTOMATIC)
        scroll.set_shadow_type(Gtk.ShadowType.IN)
        scroll.set_size_request(340, 90)  # room for a few lines
        scroll.add(view)
        init = edit if edit is not None else {
            "size": self.anno_font_size, "color": self.anno_text_color,
            "bg": self.anno_text_bg, "bg_color": self.anno_text_bg_color,
            "bg_opaque": self.anno_text_bg_opaque}
        if edit is not None:
            editable.set_text(edit["text"])
            editable.set_position(len(edit["text"]))
        spin = Gtk.SpinButton.new_with_range(6, 96, 1)
        spin.set_value(init["size"])
        # Built-in hangul input for hosts without an input method.
        hangul = Gtk.CheckButton(label="Hangul (Shift+Space)")
        state = {"composer": HangulComposer(), "check": hangul,
                 "anchor": None}
        hangul.connect("toggled",
                       lambda *a: state["composer"].reset())

        def on_view_key(widget, event):
            name = Gdk.keyval_name(event.keyval)
            if name in ("Return", "KP_Enter") and \
                    event.state & Gdk.ModifierType.CONTROL_MASK:
                dialog.response(Gtk.ResponseType.OK)  # plain Enter: new line
                return True
            return self.on_text_entry_key(editable, event, state)

        view.connect("key-press-event", on_view_key)
        text_combo = self.color_combo(init["color"])
        bgcheck = Gtk.CheckButton(label="background")
        bgcheck.set_active(init["bg"])
        bg_combo = self.color_combo(init["bg_color"])
        opaque = Gtk.CheckButton(label="opaque")
        opaque.set_active(init["bg_opaque"])

        def sync_bg_widgets(*args):
            for widget in (bg_combo, opaque):
                widget.set_sensitive(bgcheck.get_active())

        bgcheck.connect("toggled", sync_bg_widgets)
        sync_bg_widgets()
        # Live preview: the entered text tracks the chosen size, text
        # color and backdrop settings.  A buffer tag re-applied on every
        # change works on any GTK3, unlike the 3.20+ "textview" CSS node
        # or the deprecated override_font.
        preview_tag = view.get_buffer().create_tag(
            None, size_points=float(init["size"]),
            foreground=init["color"])

        def apply_preview(*args):
            buf = view.get_buffer()
            preview_tag.props.size_points = spin.get_value()
            preview_tag.props.foreground = self.combo_color(text_combo)
            if bgcheck.get_active():
                rgba = Gdk.RGBA()
                rgba.parse(self.combo_color(bg_combo))
                rgba.alpha = 1.0 if opaque.get_active() else 0.35
                preview_tag.props.background_rgba = rgba
                preview_tag.props.background_set = True
            else:
                preview_tag.props.background_set = False
            buf.apply_tag(preview_tag, buf.get_start_iter(),
                          buf.get_end_iter())

        spin.connect("value-changed", apply_preview)
        text_combo.connect("changed", apply_preview)
        bg_combo.connect("changed", apply_preview)
        bgcheck.connect("toggled", apply_preview)
        opaque.connect("toggled", apply_preview)
        view.get_buffer().connect("changed", apply_preview)
        apply_preview()
        row = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=6)
        row.pack_start(Gtk.Label(label="size (pt)"), False, False, 0)
        row.pack_start(spin, False, False, 0)
        row.pack_start(hangul, False, False, 12)
        bgrow = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=6)
        bgrow.pack_start(Gtk.Label(label="text"), False, False, 0)
        bgrow.pack_start(text_combo, False, False, 0)
        bgrow.pack_start(bgcheck, False, False, 6)
        bgrow.pack_start(bg_combo, False, False, 0)
        bgrow.pack_start(opaque, False, False, 6)
        hint = Gtk.Label()
        hint.set_markup("<small>Enter: new line · Ctrl+Enter: OK</small>")
        hint.set_halign(Gtk.Align.START)
        box = dialog.get_content_area()
        box.set_border_width(10)
        box.set_spacing(6)
        box.pack_start(scroll, True, True, 0)
        box.pack_start(row, False, False, 0)
        box.pack_start(bgrow, False, False, 0)
        box.pack_start(hint, False, False, 0)
        dialog.show_all()
        confirmed = dialog.run() == Gtk.ResponseType.OK
        text = editable.get_text().strip()
        size = int(spin.get_value())
        text_color = self.combo_color(text_combo)
        bg = bgcheck.get_active()
        bg_color = self.combo_color(bg_combo)
        bg_opaque = opaque.get_active()
        dialog.destroy()
        self.restore_focus()
        if not confirmed or not text:
            return  # emptied text is a cancel; deleting is the Delete key
        self.anno_font_size = size
        self.anno_text_color = text_color
        self.anno_text_bg = bg
        self.anno_text_bg_color = bg_color
        self.anno_text_bg_opaque = bg_opaque
        new = {"text": text, "size": size, "color": text_color, "bg": bg,
               "bg_color": bg_color, "bg_opaque": bg_opaque}
        if edit is not None:
            old = dict((k, edit[k]) for k in new)
            if new == old:
                return
            self.apply_text_fields(edit, new)
            self.anno_undo.append(("edit", edit, (old, new)))
        else:
            self.add_text_annotation(point, text, size, text_color, bg,
                                     bg_color, bg_opaque)
            self.anno_undo.append(("add", self.annotations[-1], None))
        del self.anno_redo[:]
        self.anno_rev += 1
        self.update_anno_overlay()
        self.update_dirty()

    def ask_note(self):
        """Note dialog ("n"): free-form text for the whole image — no
        position or style, shown at the top-left like the info chips
        and saved into the same metadata on Ctrl+S.  OK with the text
        emptied removes the note; notes bypass the undo stack."""
        if self.pixbuf is None:
            return  # animations carry no metadata (like annotations)
        dialog = Gtk.Dialog(title="Edit Note" if self.note else "Note",
                            transient_for=self.window, modal=True)
        self.cancel_on_escape(dialog)
        dialog.set_keep_above(True)  # stay over a fullscreen parent
        dialog.add_button("Cancel", Gtk.ResponseType.CANCEL)
        dialog.add_button("OK", Gtk.ResponseType.OK)
        dialog.set_default_response(Gtk.ResponseType.OK)
        view = Gtk.TextView()
        view.set_wrap_mode(Gtk.WrapMode.WORD_CHAR)
        editable = TextViewEditable(view)
        scroll = Gtk.ScrolledWindow()
        scroll.set_policy(Gtk.PolicyType.AUTOMATIC,
                          Gtk.PolicyType.AUTOMATIC)
        scroll.set_shadow_type(Gtk.ShadowType.IN)
        scroll.set_size_request(340, 90)  # room for a few lines
        scroll.add(view)
        if self.note:
            editable.set_text(self.note)
            editable.set_position(len(self.note))
        # Built-in hangul input for hosts without an input method.
        hangul = Gtk.CheckButton(label="Hangul (Shift+Space)")
        state = {"composer": HangulComposer(), "check": hangul,
                 "anchor": None}
        hangul.connect("toggled",
                       lambda *a: state["composer"].reset())

        def on_view_key(widget, event):
            name = Gdk.keyval_name(event.keyval)
            if name in ("Return", "KP_Enter") and \
                    event.state & Gdk.ModifierType.CONTROL_MASK:
                dialog.response(Gtk.ResponseType.OK)  # plain Enter: new line
                return True
            return self.on_text_entry_key(editable, event, state)

        view.connect("key-press-event", on_view_key)
        hint = Gtk.Label()
        hint.set_markup("<small>Enter: new line · Ctrl+Enter: OK · "
                        "empty removes the note</small>")
        hint.set_halign(Gtk.Align.START)
        box = dialog.get_content_area()
        box.set_border_width(10)
        box.set_spacing(6)
        box.pack_start(scroll, True, True, 0)
        box.pack_start(hangul, False, False, 0)
        box.pack_start(hint, False, False, 0)
        dialog.show_all()
        confirmed = dialog.run() == Gtk.ResponseType.OK
        text = editable.get_text().strip()
        dialog.destroy()
        self.restore_focus()
        if not confirmed or text == self.note:
            return
        removed = bool(self.note) and not text
        self.note = text
        self.update_note_overlay()
        self.update_dirty()
        self.show_toast("note removed" if removed else "note set")

    def make_text_label(self, text, size, color, bg, bg_color, bg_opaque):
        """A styled overlay label for one text annotation."""
        label = Gtk.Label()
        label.set_halign(Gtk.Align.START)
        label.set_valign(Gtk.Align.START)
        label.set_no_show_all(True)
        label.set_markup('<span font="%d" foreground="%s">%s</span>'
                         % (size, color, GLib.markup_escape_text(text)))
        if bg:
            provider = Gtk.CssProvider()
            provider.load_from_data(
                ("label { background-color: %s; padding: 0px 3px;"
                 " border-radius: 2px; }"
                 % self.css_rgba(bg_color, 1.0 if bg_opaque else 0.35))
                .encode("utf-8"))
            label.get_style_context().add_provider(
                provider, Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION)
        self.overlay.add_overlay(label)
        try:
            self.overlay.set_overlay_pass_through(label, True)
        except AttributeError:  # GTK < 3.18
            pass
        return label

    def apply_text_fields(self, anno, fields):
        """Restyle a text annotation in place (edit, and its undo/redo):
        the label is rebuilt because the backdrop CSS cannot change."""
        anno.update(fields)
        self.overlay.remove(anno["label"])
        anno["label"] = self.make_text_label(
            anno["text"], anno["size"], anno["color"], anno["bg"],
            anno["bg_color"], anno["bg_opaque"])

    def add_text_annotation(self, point, text, size, color, bg=True,
                            bg_color="#000000", bg_opaque=False):
        label = self.make_text_label(text, size, color, bg, bg_color,
                                     bg_opaque)
        self.annotations.append({"kind": "text", "at": point,
                                 "text": text, "size": size,
                                 "color": color, "bg": bg,
                                 "bg_color": bg_color,
                                 "bg_opaque": bg_opaque, "label": label})
        self.anno_rev += 1

    @staticmethod
    def css_rgba(color, alpha):
        """'#RRGGBB' + alpha as a CSS rgba() literal."""
        return "rgba(%d,%d,%d,%.2f)" % (int(color[1:3], 16),
                                        int(color[3:5], 16),
                                        int(color[5:7], 16), alpha)

    @staticmethod
    def color_swatch(color, width=24, height=14):
        """Solid '#RRGGBB' sample pixbuf with a 1px gray frame (so white
        stays visible); fill/subpixbuf only — no cairo on the targets."""
        swatch = GdkPixbuf.Pixbuf.new(GdkPixbuf.Colorspace.RGB, True, 8,
                                      width, height)
        swatch.fill(0x808080FF)
        swatch.new_subpixbuf(1, 1, width - 2, height - 2).fill(
            Viewer.color_rgba(color))
        return swatch

    def color_combo(self, active):
        """Palette dropdown: a swatch pixbuf next to each color name.  A
        color outside the palette (from metadata or a --color option)
        gets a row of its own, so an edit dialog keeps it as it is
        instead of falling back to the first palette entry.  Read the
        choice back with combo_color."""
        store = Gtk.ListStore(GdkPixbuf.Pixbuf, str, str)
        for name, hex_ in self.PALETTE:
            store.append([self.color_swatch(hex_), name, hex_])
        hexes = [hex_ for _, hex_ in self.PALETTE]
        if active not in hexes and active and active.startswith("#") \
                and len(active) == 7:
            try:
                store.append([self.color_swatch(active), active, active])
                hexes.append(active)
            except ValueError:
                pass  # not hex after all: the palette default stands
        combo = Gtk.ComboBox(model=store)
        swatch_cell = Gtk.CellRendererPixbuf()
        combo.pack_start(swatch_cell, False)
        combo.add_attribute(swatch_cell, "pixbuf", 0)
        name_cell = Gtk.CellRendererText()
        combo.pack_start(name_cell, True)
        combo.add_attribute(name_cell, "text", 1)
        combo.set_active(hexes.index(active) if active in hexes else 0)
        return combo

    def combo_color(self, combo):
        """The "#RRGGBB" a color_combo shows."""
        it = combo.get_active_iter()
        if it is None:
            return self.PALETTE[0][1]
        return combo.get_model()[it][2]

    def pattern_swatch(self, token):
        """A 48x16 sample of a polygon fill pattern: light dots on dark;
        None (the plain wash) is a flat gray."""
        buf = GdkPixbuf.Pixbuf.new(GdkPixbuf.Colorspace.RGB, True, 8,
                                   48, 16)
        if token is None:
            buf.fill(0x7A7A7AFF)
            return buf
        buf.fill(0x3C3C3CFF)
        hexs = token[4:] if token.startswith("pat:") \
            else FILL_PATTERNS[token]
        self._pat_strip(hexs, 0xF0F0F0FF, 48).composite(
            buf, 0, 0, 48, 16, 0, 0, 1, 1,
            GdkPixbuf.InterpType.NEAREST, 255)
        return buf

    def pattern_combo(self, active):
        """Polygon fill pattern dropdown: "none (wash)" then the floe
        FILL_PATTERNS, each with a sample.  solid (= a 100% wash) and
        clear (no fill at all) are left out unless the shape already
        has one, and a pat:HEX64 bitmap from metadata gets a row of its
        own, so an edit keeps it.  Read it back with combo_pattern."""
        store = Gtk.ListStore(GdkPixbuf.Pixbuf, str, str)
        store.append([self.pattern_swatch(None), "none (wash)", ""])
        tokens = [None]
        for name in FILL_PATTERNS:
            if name in ("solid", "clear") and name != active:
                continue
            store.append([self.pattern_swatch(name), name, name])
            tokens.append(name)
        if active and active not in tokens:
            try:
                store.append([self.pattern_swatch(active), "custom bitmap",
                              active])
                tokens.append(active)
            except (KeyError, ValueError):
                pass  # unreadable: shown as none, kept by nothing
        combo = Gtk.ComboBox(model=store)
        swatch_cell = Gtk.CellRendererPixbuf()
        combo.pack_start(swatch_cell, False)
        combo.add_attribute(swatch_cell, "pixbuf", 0)
        name_cell = Gtk.CellRendererText()
        combo.pack_start(name_cell, True)
        combo.add_attribute(name_cell, "text", 1)
        combo.set_active(tokens.index(active) if active in tokens else 0)
        return combo

    @staticmethod
    def combo_pattern(combo):
        """The fill pattern token a pattern_combo shows, None = wash."""
        it = combo.get_active_iter()
        if it is None:
            return None
        return combo.get_model()[it][2] or None

    # Style fields of a drawn shape as the "style" undo op records them;
    # None = absent (the default: outline on, no fill, halo on, ...).
    SHAPE_STYLE_KEYS = ("kind", "color", "outline", "fill", "fill_alpha",
                        "fill_pat", "width", "dash", "casing")

    @classmethod
    def shape_style(cls, anno):
        return dict((key, anno.get(key)) for key in cls.SHAPE_STYLE_KEYS)

    @staticmethod
    def apply_shape_style(anno, style):
        for key, value in style.items():
            if value is None:
                anno.pop(key, None)
            else:
                anno[key] = value

    @staticmethod
    def shape_kinds_for(anno):
        """Kinds an existing shape can turn into without new geometry:
        box <-> ellipse (two corners), path <-> polygon (a polygon needs
        three points); a line stays a line."""
        kind = anno["kind"]
        if kind in ("box", "ellipse"):
            return ("box", "ellipse")
        if kind in ("path", "polygon"):
            return ("path", "polygon") if len(anno["points"]) >= 3 \
                else ("path",)
        return (kind,)

    def ask_draw_shape(self, edit=None):
        """"d": the one shape-drawing dialog — pick box/ellipse/line plus
        the style (outline color, box/ellipse interior fill, a polygon's
        fill pattern), OK starts the drawing mode.  Texts pick their own
        colors in the "t" dialog; the ruler keeps its fixed color.  With
        edit (a selected shape, Shift+E) the same dialog restyles that
        shape instead: it opens on the shape's own style, offers only
        the kinds its geometry
        allows, and OK records one undoable "style" op; the drawing
        defaults stay as they are."""
        if self.pixbuf is None:
            return  # animations are shown unscaled and unannotated
        dialog = Gtk.Dialog(title="Edit Shape" if edit else "Draw",
                            transient_for=self.window, modal=True)
        self.cancel_on_escape(dialog)
        dialog.set_keep_above(True)  # stay over a fullscreen parent
        dialog.add_button("Cancel", Gtk.ResponseType.CANCEL)
        dialog.add_button("OK", Gtk.ResponseType.OK)
        dialog.set_default_response(Gtk.ResponseType.OK)
        if edit is not None:
            kinds = self.shape_kinds_for(edit)
            filled = edit["kind"] in ("box", "ellipse", "polygon") \
                and bool(edit.get("fill"))
            init = {"kind": edit["kind"],
                    "color": edit.get("color", self.DEFAULT_LINE),
                    "outline": edit.get("outline", True),
                    "fill": filled,
                    "fill_color": edit["fill"] if filled
                    else self.anno_fill_color,
                    "fill_alpha": edit.get("fill_alpha", 89) if filled
                    else self.anno_fill_alpha,
                    "fill_pat": edit.get("fill_pat") if filled
                    else None,
                    "width": edit.get("width", 1),
                    "dash": edit.get("dash", 0),
                    "casing": edit.get("casing", True)}
        else:
            kinds = ("box", "ellipse", "line", "path", "polygon")
            init = {"kind": self.anno_tool
                    if self.anno_tool in kinds else self.anno_shape,
                    "color": self.anno_line_color,
                    "outline": self.anno_outline,
                    "fill": self.anno_fill,
                    "fill_color": self.anno_fill_color,
                    "fill_alpha": self.anno_fill_alpha,
                    "fill_pat": self.anno_fill_pat,
                    "width": self.anno_line_width,
                    "dash": self.anno_line_dash,
                    "casing": self.anno_casing}
        shape_row = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL,
                            spacing=10)
        radios = {}
        group = None
        for kind in ("box", "ellipse", "line", "path", "polygon"):
            radio = Gtk.RadioButton.new_with_label_from_widget(group, kind)
            group = group if group is not None else radio
            radio.set_active(kind == init["kind"])
            radio.set_sensitive(kind in kinds)
            radios[kind] = radio
            shape_row.pack_start(radio, False, False, 0)
        line_combo = self.color_combo(init["color"])
        fill_combo = self.color_combo(init["fill_color"])
        use_outline = Gtk.CheckButton(label="use")
        use_outline.set_active(init["outline"])
        use_fill = Gtk.CheckButton(label="use")
        use_fill.set_active(init["fill"])
        alpha_spin = Gtk.SpinButton.new_with_range(1, 100, 5)
        alpha_spin.set_value(round(init["fill_alpha"] * 100 / 255))
        alpha_box = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL,
                            spacing=4)
        alpha_box.pack_start(alpha_spin, False, False, 0)
        alpha_box.pack_start(Gtk.Label(label="% opacity"), False, False, 0)
        # Polygon fills only (the metadata, the drawing and fe_embed
        # know patterns for polygons alone).
        pattern_label = Gtk.Label(label="pattern")
        pattern_combo = self.pattern_combo(init["fill_pat"])
        pattern_combo.set_tooltip_text(
            "polygons only: the fill as a floe pattern of solid dots,"
            " the image shows between them")
        # The color row doubles up: the box/ellipse outline, or the line
        # color itself while the line shape is chosen — retitled live.
        outline_label = Gtk.Label(label="outline")
        # Stroke style for lines and box/ellipse outlines.
        width_label = Gtk.Label(label="width (px)")
        width_spin = Gtk.SpinButton.new_with_range(1, 8, 1)
        width_spin.set_value(init["width"])
        type_combo = Gtk.ComboBoxText()
        for name in ("solid", "dashed", "dotted"):
            type_combo.append_text(name)
        type_combo.set_active(init["dash"])
        halo_check = Gtk.CheckButton(label="black halo")
        halo_check.set_active(init["casing"])
        # widget readings as opened: an untouched control keeps the
        # shape's stored value (the % opacity spin rounds the alpha)
        alpha_shown = alpha_spin.get_value()
        # A pattern's off-bits are what lets the image through, so its
        # dots go opaque: picking one from the wash sets 100%, going
        # back to the wash restores the opacity it had (35% if the
        # dialog opened on a pattern).
        pattern_was = [init["fill_pat"]]
        wash_percent = [alpha_spin.get_value() if init["fill_pat"] is None
                        else float(round(89 * 100 / 255))]

        def on_pattern_changed(combo):
            pattern = self.combo_pattern(combo)
            if pattern_was[0] is None and pattern is not None:
                wash_percent[0] = alpha_spin.get_value()
                alpha_spin.set_value(100)
            elif pattern_was[0] is not None and pattern is None:
                alpha_spin.set_value(wash_percent[0])
            pattern_was[0] = pattern

        pattern_combo.connect("changed", on_pattern_changed)

        def sync_style_widgets(*args):
            # A line/path always draws with the line color: its fill and
            # the outline toggle rest while one is chosen.  The stroke
            # style (width/type/halo) follows the outline for box/ellipse.
            is_line = radios["line"].get_active() \
                or radios["path"].get_active()
            stroked = is_line or use_outline.get_active()
            outline_label.set_text("line" if is_line else "outline")
            line_combo.set_sensitive(stroked)
            for widget in (fill_combo, alpha_box):
                widget.set_sensitive(not is_line and use_fill.get_active())
            for widget in (pattern_label, pattern_combo):
                widget.set_sensitive(radios["polygon"].get_active()
                                     and use_fill.get_active())
            for widget in (halo_check, width_label, width_spin,
                           type_combo):
                widget.set_sensitive(stroked)
            # an invisible shape helps nobody: whichever of outline/fill
            # is the last one on cannot be unchecked
            use_outline.set_sensitive(not is_line
                                      and use_fill.get_active())
            use_fill.set_sensitive(not is_line
                                   and use_outline.get_active())

        for radio in radios.values():
            radio.connect("toggled", sync_style_widgets)
        use_outline.connect("toggled", sync_style_widgets)
        use_fill.connect("toggled", sync_style_widgets)
        sync_style_widgets()
        grid = Gtk.Grid()
        grid.set_column_spacing(8)
        grid.set_row_spacing(6)
        for index, (label, combo) in enumerate(
                ((outline_label, line_combo),
                 (Gtk.Label(label="fill"), fill_combo))):
            label.set_halign(Gtk.Align.START)
            grid.attach(label, 0, index, 1, 1)
            grid.attach(combo, 1, index, 1, 1)
        grid.attach(use_outline, 2, 0, 1, 1)
        grid.attach(halo_check, 3, 0, 1, 1)
        grid.attach(use_fill, 2, 1, 1, 1)
        grid.attach(alpha_box, 3, 1, 1, 1)
        pattern_label.set_halign(Gtk.Align.START)
        grid.attach(pattern_label, 0, 2, 1, 1)
        grid.attach(pattern_combo, 1, 2, 1, 1)
        width_label.set_halign(Gtk.Align.START)
        grid.attach(width_label, 0, 3, 1, 1)
        grid.attach(width_spin, 1, 3, 1, 1)
        grid.attach(type_combo, 2, 3, 2, 1)
        box = dialog.get_content_area()
        box.set_border_width(10)
        box.set_spacing(8)
        box.pack_start(shape_row, False, False, 0)
        box.pack_start(grid, False, False, 0)
        dialog.show_all()
        confirmed = dialog.run() == Gtk.ResponseType.OK
        shape = next(kind for kind, radio in radios.items()
                     if radio.get_active())
        line_color = self.combo_color(line_combo)
        fill_color = self.combo_color(fill_combo)
        fill_pat = self.combo_pattern(pattern_combo)
        outline_on = use_outline.get_active()
        fill_on = use_fill.get_active()
        fill_alpha = init["fill_alpha"] \
            if alpha_spin.get_value() == alpha_shown \
            else max(1, min(int(round(
                alpha_spin.get_value() * 255 / 100)), 255))
        line_width = int(width_spin.get_value())
        line_dash = max(type_combo.get_active(), 0)
        halo_on = halo_check.get_active()
        dialog.destroy()
        self.restore_focus()
        if not confirmed:
            return
        if edit is not None:
            self.restyle_shape(edit, {
                "kind": shape, "color": line_color, "outline": outline_on,
                "fill": fill_color if fill_on else None,
                "fill_alpha": fill_alpha, "fill_pat": fill_pat,
                "width": line_width, "dash": line_dash,
                "casing": halo_on})
            return
        self.anno_shape = shape
        self.anno_line_color = line_color
        self.anno_line_width = line_width
        self.anno_line_dash = line_dash
        self.anno_casing = halo_on
        self.anno_outline = outline_on
        self.anno_fill_color = fill_color
        self.anno_fill = fill_on
        self.anno_fill_alpha = fill_alpha
        self.anno_fill_pat = fill_pat   # used by polygons only
        # set_anno_tool shows the mode+style as a persistent toast
        self.set_anno_tool(shape)

    def restyle_shape(self, anno, chosen):
        """Apply the Edit Shape dialog's choices to anno as one undoable
        "style" op.  Fields are stored the way a freshly drawn shape
        stores them (outline/halo only when off, fill only on a
        box/ellipse/polygon, a fill pattern only on a filled polygon)."""
        old = self.shape_style(anno)
        new = {"kind": chosen["kind"], "color": chosen["color"],
               "outline": None, "fill": None, "fill_alpha": None,
               "fill_pat": None, "width": chosen["width"],
               "dash": chosen["dash"],
               "casing": None if chosen["casing"] else False}
        if chosen["kind"] in ("box", "ellipse", "polygon"):
            if not chosen["outline"]:
                new["outline"] = False
            if chosen["fill"]:
                new["fill"] = chosen["fill"]
                new["fill_alpha"] = chosen["fill_alpha"]
                if chosen["kind"] == "polygon":
                    new["fill_pat"] = chosen.get("fill_pat")
        # an absent width/dash reads as 1 px solid: no change to record
        for key, default in (("width", 1), ("dash", 0)):
            if old[key] is None and new[key] == default:
                new[key] = None
        if new == old:
            return
        self.apply_shape_style(anno, new)
        self.anno_undo.append(("style", anno, (old, new)))
        del self.anno_redo[:]
        self.anno_rev += 1
        self.update_anno_overlay()
        self.update_dirty()
        self.update_mode_toast()  # the kind may have changed

    def edit_selection_style(self):
        """Shift+E with a selection: the Edit Shape dialog for a drawn
        shape; a text's own dialog already holds its style."""
        anno = self.valid_selection()
        if anno is None:
            return
        if anno["kind"] == "text":
            self.ask_annotation_text(anno["at"], edit=anno)
        elif anno["kind"] == "ruler":
            self.show_toast("a ruler has no style to edit")
        else:
            self.ask_draw_shape(edit=anno)

    def on_text_entry_key(self, entry, event, state):
        """Hangul composition for the annotation text entry."""
        name = Gdk.keyval_name(event.keyval)
        shift = event.state & Gdk.ModifierType.SHIFT_MASK
        if name in ("Hangul", "Hangul_Hanja") or (name == "space" and shift):
            state["check"].set_active(not state["check"].get_active())
            return True
        if not state["check"].get_active():
            return False
        composer = state["composer"]
        if event.state & (Gdk.ModifierType.CONTROL_MASK |
                          Gdk.ModifierType.MOD1_MASK):
            composer.reset()  # keep shortcuts like Ctrl+A/C/V working
            state["anchor"] = None
            return False
        # A cursor that left the end of the preedit span (click, arrow
        # keys, ...) finishes that syllable; composition then restarts
        # wherever the cursor now is.
        if composer.pending() and entry.get_position() != \
                state["anchor"] + len(composer.preedit()):
            composer.reset()
            state["anchor"] = None
        if name == "BackSpace":
            if not composer.pending():
                return False
            old_len = len(composer.preedit())
            self.entry_replace(entry, state["anchor"], old_len,
                               composer.backspace())
            if not composer.pending():
                state["anchor"] = None
            return True
        code = Gdk.keyval_to_unicode(event.keyval)
        if not code:
            # Keys that carry no character (Shift/Ctrl themselves, arrows,
            # F-keys, ...) must not end the syllable: pressing Shift for a
            # double jamo broke composition, and event.is_modifier is not
            # readable through introspection.  Cursor movement is caught
            # by the position check on the next jamo instead.
            return False
        char = chr(code)
        jamo = HangulComposer.KEYMAP.get(char) \
            or HangulComposer.KEYMAP.get(char.lower())
        if jamo is None:
            composer.reset()  # syllable done; the entry handles the key
            state["anchor"] = None
            return False
        if not composer.pending():
            entry.delete_selection()  # type over a selection, like an IME
            state["anchor"] = entry.get_position()
            old_len = 0
        else:
            old_len = len(composer.preedit())
        committed, preedit = composer.feed(jamo)
        self.entry_replace(entry, state["anchor"], old_len,
                           committed + preedit)
        state["anchor"] += len(committed)
        return True

    @staticmethod
    def entry_replace(entry, anchor, old_len, new):
        """Replace the preedit span at anchor, cursor after it."""
        replace_span = getattr(entry, "replace_span", None)
        if replace_span is not None:
            replace_span(anchor, old_len, new)  # keeps the scroll put
            return
        text = entry.get_text()
        entry.set_text(text[:anchor] + new + text[anchor + old_len:])
        entry.set_position(anchor + len(new))

    def add_ruler_annotation(self, a, b):
        label = Gtk.Label()
        label.set_name("flateyes-ruler")  # same chip as the live readout
        label.set_halign(Gtk.Align.START)
        label.set_valign(Gtk.Align.START)
        label.set_no_show_all(True)
        label.get_style_context().add_provider(
            self.chip_css, Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION)
        self.overlay.add_overlay(label)
        try:
            self.overlay.set_overlay_pass_through(label, True)
        except AttributeError:  # GTK < 3.18
            pass
        self.annotations.append({"kind": "ruler", "a": a, "b": b,
                                 "label": label})
        self.anno_rev += 1

    def undo_annotation(self):
        """Reverts the last add or remove ("u")."""
        if not self.anno_undo:
            self.show_toast("nothing to undo")
            return
        op = self.anno_undo.pop()
        self.apply_annotation_op(op, invert=True)
        self.anno_redo.append(op)

    def redo_annotation(self):
        """Re-applies the last undone operation ("y")."""
        if not self.anno_redo:
            self.show_toast("nothing to redo")
            return
        op = self.anno_redo.pop()
        self.apply_annotation_op(op, invert=False)
        self.anno_undo.append(op)

    # -- keyboard selection ("s"): move or delete drawn annotations --------

    def valid_selection(self):
        """The selected annotation, or None once it left the list (undo,
        image switch, ...).  Identity, not ==: twins must stay apart."""
        if self.anno_selected is not None and \
                not any(a is self.anno_selected for a in self.annotations):
            self.anno_selected = None
            self.anno_edit_anchor = None
        return self.anno_selected

    def clear_selection(self):
        if self.anno_selected is None:
            return
        self.anno_selected = None
        self.anno_edit_anchor = None
        self.anno_rev += 1

    @staticmethod
    def anchor_points(anno):
        if anno["kind"] == "text":
            return (anno["at"],)
        if anno["kind"] in ("path", "polygon"):
            return tuple(anno["points"])
        return (anno["a"], anno["b"])

    # An edit anchor is "a"/"b" for two-point shapes and a vertex index
    # for paths; 0 is a valid anchor, so tests are "is not None".
    @staticmethod
    def anchor_get(anno, which):
        return anno["points"][which] if isinstance(which, int) \
            else anno[which]

    @staticmethod
    def anchor_set(anno, which, point):
        if isinstance(which, int):
            anno["points"][which] = point
        else:
            anno[which] = point

    def cycle_selection(self, step):
        """"s": select annotations newest-first (Shift+s: the other way)."""
        if not self.annotations:
            self.show_toast("no annotations to select")
            return
        cur = self.valid_selection()
        if cur is None:
            pos = len(self.annotations) - 1 if step > 0 else 0
        else:
            pos = next(i for i, a in enumerate(self.annotations)
                       if a is cur)
            pos = (pos - step) % len(self.annotations)
        anno = self.annotations[pos]
        self.anno_selected = anno
        self.anno_edit_anchor = None
        if self.layer_align:        # the arrows move one thing at a time
            self.drop_layer_align()
            self.set_viewport_cursor(self.tool_cursor())
        if not self.draw_visible:   # the markers must be visible
            self.draw_visible = True
        self.anno_rev += 1
        self.scroll_to_selection(anno)
        self.update_view_overlays()
        self.update_mode_toast()  # "selected i/n" stays up while selected

    def scroll_to_selection(self, anno):
        """Center the viewport on a selection that is off-screen."""
        if self.rendered_size is None:
            return
        pts = self.anchor_points(anno)
        center = (sum(p[0] for p in pts) / len(pts),
                  sum(p[1] for p in pts) / len(pts))
        view = self.scroll.get_allocation()
        vx, vy = self.image_px_to_view(self.px_from_world(center))
        if 0 <= vx <= view.width and 0 <= vy <= view.height:
            return
        wx, wy = self.image_px_to_widget(self.px_from_world(center))
        for adj, target in ((self.scroll.get_hadjustment(), wx),
                            (self.scroll.get_vadjustment(), wy)):
            page = adj.get_page_size()
            adj.set_value(max(adj.get_lower(),
                              min(target - page / 2.0,
                                  adj.get_upper() - page)))

    def move_selection(self, dx, dy, fast):
        """Arrow keys: nudge the selection by one screen pixel (Shift: 10),
        so the felt step size is the same at every zoom level.  With an
        edit anchor ("e") only that corner/endpoint moves: a resize."""
        anno = self.valid_selection()
        if anno is None or self.rendered_size is None:
            return
        step = 10.0 if fast else 1.0
        scale = self.current_view_scale()  # screen px per world unit
        dx, dy = dx * step / scale, dy * step / scale
        # Keep every anchor on the image so the shape stays reachable
        # (the widest level bounds the world for stacks).
        base = self.levels[0]["pixbuf"]
        lo = self.world_from_px((0.0, 0.0), 0)
        hi = self.world_from_px((float(base.get_width()),
                                 float(base.get_height())), 0)
        target = self.anno_edit_anchor
        pts = (self.anchor_get(anno, target),) if target is not None \
            else self.anchor_points(anno)
        dx = max(lo[0] - min(p[0] for p in pts),
                 min(dx, hi[0] - max(p[0] for p in pts)))
        dy = max(lo[1] - min(p[1] for p in pts),
                 min(dy, hi[1] - max(p[1] for p in pts)))
        if not dx and not dy:
            return
        # a run of nudges coalesces into a single undo step
        top = self.anno_undo[-1] if self.anno_undo else None
        if target is not None:
            point = self.anchor_get(anno, target)
            self.anchor_set(anno, target, (point[0] + dx, point[1] + dy))
            if top is not None and top[0] == "anchor" and top[1] is anno \
                    and top[2][0] == target:
                self.anno_undo[-1] = ("anchor", anno,
                                      (target, top[2][1] + dx,
                                       top[2][2] + dy))
            else:
                self.anno_undo.append(("anchor", anno, (target, dx, dy)))
        else:
            self.shift_annotation(anno, dx, dy)
            if top is not None and top[0] == "move" and top[1] is anno:
                self.anno_undo[-1] = ("move", anno,
                                      (top[2][0] + dx, top[2][1] + dy))
            else:
                self.anno_undo.append(("move", anno, (dx, dy)))
        del self.anno_redo[:]
        self.anno_rev += 1
        self.update_anno_overlay()
        self.update_dirty()

    def edit_selection(self):
        """"e" with a selection: texts reopen their input dialog, shapes
        cycle what the arrows drag: whole -> anchor b -> anchor a."""
        anno = self.valid_selection()
        if anno is None:
            return
        if anno["kind"] == "text":
            self.ask_annotation_text(anno["at"], edit=anno)
            return
        if anno["kind"] in ("path", "polygon"):  # newest vertex first
            order = (None,) + tuple(range(len(anno["points"]) - 1, -1, -1))
        else:
            order = (None, "b", "a")
        which = order[(order.index(self.anno_edit_anchor) + 1) % len(order)]
        self.anno_edit_anchor = which
        self.anno_rev += 1
        self.update_anno_overlay()
        self.update_mode_toast()  # "resize: ..." / back to "selected i/n"

    @staticmethod
    def shift_annotation(anno, dx, dy):
        for key in ("a", "b", "at"):
            if key in anno:
                anno[key] = (anno[key][0] + dx, anno[key][1] + dy)
        if "points" in anno:
            anno["points"] = [(x + dx, y + dy)
                              for x, y in anno["points"]]

    def delete_selection(self):
        """Delete/BackSpace: remove the selection (undoable with "u")."""
        anno = self.valid_selection()
        if anno is None:
            return
        index = next(i for i, a in enumerate(self.annotations) if a is anno)
        del self.annotations[index]
        if "label" in anno:
            self.overlay.remove(anno["label"])
        self.anno_undo.append(("remove", anno, index))
        del self.anno_redo[:]
        self.anno_selected = None
        self.anno_edit_anchor = None
        self.anno_rev += 1
        self.update_anno_overlay()
        self.update_dirty()
        self.update_mode_toast()  # the fallback once the notice expires
        self.show_toast("annotation removed (u restores it)")

    def apply_annotation_op(self, op, invert):
        """Plays an op forward (redo) or backward (undo)."""
        action, anno, extra = op
        if action == "move":
            sign = -1 if invert else 1
            self.shift_annotation(anno, sign * extra[0], sign * extra[1])
        elif action == "anchor":            # one corner/endpoint dragged
            which, dx, dy = extra
            sign = -1 if invert else 1
            point = self.anchor_get(anno, which)
            self.anchor_set(anno, which, (point[0] + sign * dx,
                                          point[1] + sign * dy))
        elif action == "edit":              # text reworded/restyled
            self.apply_text_fields(anno, extra[0] if invert else extra[1])
        elif action == "style":             # shape restyled (Shift+E)
            self.apply_shape_style(anno, extra[0] if invert else extra[1])
        elif (action == "add") == invert:   # take the annotation out
            if anno in self.annotations:
                self.annotations.remove(anno)
                if "label" in anno:
                    self.overlay.remove(anno["label"])
        else:                               # put it (back) in
            where = len(self.annotations) if extra is None \
                else min(extra, len(self.annotations))
            self.annotations.insert(where, anno)
            if "label" in anno:
                self.overlay.add_overlay(anno["label"])
                try:
                    self.overlay.set_overlay_pass_through(anno["label"],
                                                          True)
                except AttributeError:  # GTK < 3.18
                    pass
        self.anno_rev += 1
        self.update_anno_overlay()
        self.update_dirty()
        self.update_mode_toast()  # undo/redo can renumber the selection

    def clear_annotations(self):
        # runtime state only; the metadata on disk is left untouched
        for anno in self.annotations:
            if "label" in anno:
                self.overlay.remove(anno["label"])
        self.annotations = []
        self.note = ""
        self.legend_entries = None  # like the note: metadata, not request
        self.update_note_overlay()
        self.anno_undo = []
        self.anno_redo = []
        self.anno_selected = None
        self.anno_edit_anchor = None
        self.anno_rev += 1
        self.anno_tool = None
        self.anno_start = self.anno_cursor = None
        del self.anno_path[:]
        self.update_anno_overlay()
        self.update_mode_toast()

    # -- annotation metadata (persistence) ---------------------------------

    def annotation_paths(self):
        """Sidecar and cache candidates for the current path's metadata."""
        return metadata_paths(self.path)

    @staticmethod
    def serialize_anno(anno):
        """One annotation dict as its key=value metadata line — the same
        format in the sidecar file, the PNG chunk and forwarded open
        requests (--box and friends)."""
        if anno["kind"] == "ruler":
            return ("ruler=%.10g,%.10g,%.10g,%.10g"
                    % (anno["a"][0], anno["a"][1],
                       anno["b"][0], anno["b"][1]))
        color = anno.get("color", Viewer.DEFAULT_LINE)
        if anno["kind"] in ("path", "polygon"):
            # variable-length coordinate list, then the same style tail
            # as the fixed shapes (a path's fill slot stays a reserved
            # "0"; a polygon fills like a box)
            if anno["kind"] == "polygon" and anno.get("fill"):
                fill = "%s%02X" % (anno["fill"],
                                   anno.get("fill_alpha", 89))
                if anno.get("fill_pat"):
                    # ":PATTERN" rides inside the comma-free fill slot
                    fill += ":" + anno["fill_pat"]
            else:
                fill = "0"
            if not anno.get("outline", True):
                color = "0"  # polygon without border (needs the fill)
            extra = ",%d,%d" % (anno.get("width", 1), anno.get("dash", 0))
            if not anno.get("casing", True):
                extra += ",0"
            return ("%s=%s,%s,%s%s"
                    % (anno["kind"],
                       ",".join("%.10g,%.10g" % (p[0], p[1])
                                for p in anno["points"]), color, fill,
                       extra))
        if anno["kind"] == "text":
            if anno.get("bg", True):
                # backdrop as #RRGGBBAA (0x59 = the translucent 0.35);
                # older builds read any non-"0" value as their default
                backdrop = "%s%02X" % (
                    anno.get("bg_color", "#000000"),
                    255 if anno.get("bg_opaque") else 89)
            else:
                backdrop = "0"
            return ("text=%.10g,%.10g,%d,%s,%s,%s"
                    % (anno["at"][0], anno["at"][1],
                       anno["size"], color, backdrop,
                       Viewer.escape_meta(anno["text"])))
        if anno.get("fill"):
            # same #RRGGBBAA form as the text backdrop field; AA is the
            # interior alpha verbatim (older builds read >= 80 as their
            # opaque, anything else as their translucent 0.35)
            fill = "%s%02X" % (anno["fill"], anno.get("fill_alpha", 89))
        else:
            fill = "0"
        if not anno.get("outline", True):
            color = "0"  # no border ("0" like an absent fill)
        # 7th/8th field: stroke width and dash type (outlines and
        # lines alike); older builds ignore trailing fields
        extra = ",%d,%d" % (anno.get("width", 1), anno.get("dash", 0))
        if not anno.get("casing", True):
            extra += ",0"  # 9th field: halo off (default on)
        return ("%s=%.10g,%.10g,%.10g,%.10g,%s,%s%s"
                % (anno["kind"], anno["a"][0], anno["a"][1],
                   anno["b"][0], anno["b"][1], color, fill, extra))

    def serialize_annotations(self, shift=None):
        """Metadata lines shared by the sidecar file and the PNG chunk.
        shift (dx, dy) moves the annotations' world coordinates - for a
        composite export, whose center is not the base image's."""
        # The PPU used for this file is part of its metadata, so measurements
        # read the same on the next open.  Stacks take ppu from the manifest.
        return self.metadata_lines(None if self.stack_mode else self.ppu,
                                   self.unit, self.note, self.legend_entries,
                                   self.annotations, shift)

    @classmethod
    def metadata_lines(cls, ppu, unit, note, legend_entries, annos,
                       shift=None):
        """The single writer of the metadata text (serialize_annotations
        for the window, export_composite without one)."""
        lines = []
        if ppu:
            lines.append("ppu=%.10g" % ppu)
            lines.append("unit=%s" % unit)
        if note:
            lines.append("note=%s" % cls.escape_meta(note))
        lines.extend("legend=%s" % serialize_legend_entry(entry)
                     for entry in legend_entries or [])
        for anno in annos:
            if shift is not None:
                anno = dict(anno)  # shift_annotation rebinds, never mutates
                cls.shift_annotation(anno, shift[0], shift[1])
            lines.append(cls.serialize_anno(anno))
        return lines

    @staticmethod
    def notable_lines(lines):
        """Metadata minus the ruler measurements: rulers are transient
        working aids, so a delta made of nothing but rulers is not worth
        a save question (Ctrl+S still stores them)."""
        return [l for l in lines if not l.startswith("ruler=")]

    def update_dirty(self):
        """Retitle ("*name") when the metadata diverges from the saved
        state in a way worth asking about; undoing back to it (or a
        rulers-only delta) clears the marker again."""
        lines = self.serialize_annotations()
        dirty = lines != self.saved_meta
        notable = dirty and \
            self.notable_lines(lines) != self.notable_lines(self.saved_meta)
        if dirty != self.anno_dirty or notable != self.anno_notable:
            self.anno_dirty = dirty
            self.anno_notable = notable
            self.update_title()

    def save_annotations(self):
        """Ctrl+S: persist the annotation metadata.  Nothing autosaves —
        drawings and PPU changes live in memory until this explicit save,
        and are lost when another image is opened without saving."""
        if self.path and self.is_png:
            self.embed_annotations()  # into the PNG itself; no sidecar
        else:
            self.save_sidecar()       # other formats: .fe next to the file

    def save_sidecar(self):
        """Sidecar first, cache as fallback; saving with no annotations
        and no PPU removes the metadata files instead."""
        lines = self.serialize_annotations()
        candidates = self.annotation_paths()
        if not lines:
            removed = False
            for path in candidates:
                try:
                    os.unlink(path)
                    removed = True
                except OSError:
                    pass
            self.saved_meta = lines
            self.update_dirty()
            self.show_toast("saved annotations removed" if removed
                            else "no annotations to save")
            return
        data = "# flateyes annotations\n" \
            + "".join(line + "\n" for line in lines)
        for path in candidates:
            try:
                if path != candidates[0]:
                    os.makedirs(os.path.dirname(path), exist_ok=True)
                with open(path, "w", encoding="utf-8") as handle:
                    handle.write(data)
                self.saved_meta = lines
                self.update_dirty()
                # the cache fallback lives elsewhere: show the full path
                self.show_toast("annotations saved  %s"
                                % (os.path.basename(path)
                                   if path == candidates[0] else path))
                return
            except OSError:
                continue
        self.show_toast("annotations not saved (read-only?)")

    def load_annotations(self):
        self.is_png = bool(self.path) and is_png_file(self.path)
        self.embedded_meta = False
        if self.pixbuf is None:
            return  # animations cannot be annotated
        # For PNGs the embedded chunk is authoritative; the sidecar only
        # catches files annotated by older builds (Ctrl+S migrates them
        # into the PNG).  Every other format saves there on Ctrl+S.
        lines, self.embedded_meta = saved_metadata(self.path,
                                                   self.annotation_paths())
        meta = self.parse_metadata(lines)
        ppu_restored = meta["ppu"] is not None and not self.stack_mode
        if ppu_restored:
            self.ppu = meta["ppu"]
        if meta["unit"] is not None and not self.stack_mode:
            self.unit = meta["unit"]
        if meta["note"] is not None:
            self.note = meta["note"]
        for anno in meta["annos"]:
            self.attach_annotation(anno)
        legend_restored = meta["legend"]
        if legend_restored:
            self.legend_entries = legend_restored
        # Restored annotations enter the undo stack as adds, so "u"
        # deletes newest-first across restored and freshly drawn ones
        # alike (delete-last is folded into undo/redo).
        self.anno_undo.extend(("add", anno, None)
                              for anno in self.annotations)
        self.update_note_overlay()
        if self.annotations or ppu_restored or self.note or legend_restored:
            parts = []
            if self.annotations:
                parts.append("%d annotation%s"
                             % (len(self.annotations),
                                "" if len(self.annotations) == 1 else "s"))
            if ppu_restored:
                parts.append("PPU %s px/%s"
                             % (self.trim_decimal(self.ppu, 4), self.unit))
            if self.note:
                parts.append("note")
            if legend_restored:
                parts.append("legend")
            self.anno_rev += 1
            self.update_anno_overlay()
            self.show_toast(", ".join(parts) + " restored")

    @classmethod
    def parse_metadata(cls, lines):
        """The single reader of the metadata text: {ppu, unit, note,
        legend, annos} - None/[] where absent, the last valid line of a
        kind wins, malformed lines are skipped."""
        meta = {"ppu": None, "unit": None, "note": None, "legend": [],
                "annos": []}
        for raw in lines or []:
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            key, sep, value = line.partition("=")
            if not sep:
                continue
            try:
                if key == "ppu":
                    if float(value) > 0:
                        meta["ppu"] = float(value)
                elif key == "unit":
                    if value.strip():
                        meta["unit"] = value.strip()
                elif key == "note":
                    text = cls.unescape_meta(value)
                    if text.strip():
                        meta["note"] = text.strip()
                elif key == "legend":
                    entry, error = parse_legend_entry(value)
                    if entry is not None:
                        meta["legend"].append(entry)
                elif key in ("box", "ellipse", "line", "path", "polygon",
                             "ruler", "text"):
                    meta["annos"].append(cls.parse_anno_line(key, value))
            except ValueError:
                continue  # skip malformed lines
        return meta

    @staticmethod
    def escape_meta(text):
        """Keep multi-line texts on one metadata line."""
        return text.replace("\\", "\\\\").replace("\n", "\\n")

    @staticmethod
    def unescape_meta(text):
        out, i = [], 0
        while i < len(text):
            if text[i] == "\\" and i + 1 < len(text):
                if text[i + 1] == "n":
                    out.append("\n")
                    i += 2
                    continue
                if text[i + 1] == "\\":
                    out.append("\\")
                    i += 2
                    continue
            out.append(text[i])
            i += 1
        return "".join(out)

    @staticmethod
    def parse_color(text):
        text = text.strip()
        if len(text) == 7 and text.startswith("#"):
            try:
                int(text[1:], 16)
                return text
            except ValueError:
                pass
        return Viewer.DEFAULT_LINE

    @staticmethod
    def parse_anno_line(key, value):
        """One key=value annotation from saved metadata or a forwarded
        request as a plain data dict (no GTK — usable before import_gtk).
        Raises ValueError on malformed input."""
        if key == "ruler":
            ax, ay, bx, by = value.split(",")[:4]
            return {"kind": "ruler", "a": (float(ax), float(ay)),
                    "b": (float(bx), float(by))}
        if key in ("path", "polygon"):
            # the coordinate list runs until the first non-number (the
            # color); the style fields after it match the fixed shapes
            parts = value.split(",")
            coords = []
            index = 0
            while index < len(parts):
                try:
                    coords.append(float(parts[index]))
                except ValueError:
                    break
                index += 1
            if len(coords) % 2 and coords \
                    and parts[index - 1].strip() == "0":
                # the numeric "0" no-outline sentinel in the color slot
                # was scanned as a coordinate; give it back
                coords.pop()
                index -= 1
            if len(coords) < (6 if key == "polygon" else 4) \
                    or len(coords) % 2 or index >= len(parts):
                raise ValueError("bad %s: %s" % (key, value))
            anno = {"kind": key,
                    "points": [(coords[i], coords[i + 1])
                               for i in range(0, len(coords), 2)],
                    "color": Viewer.parse_color(parts[index])}
            if key == "polygon" and parts[index].strip() == "0":
                anno["outline"] = False  # border off, like a box
            tail = parts[index + 1:]   # fill, width, dash, halo (the
            if tail and key == "polygon":  # fill slot is "0" for paths)
                fill = tail[0].strip()
                pat = None
                if ":" in fill:   # "#RRGGBBAA:PATTERN" fill mask
                    fill, pat = fill.split(":", 1)
                if fill.startswith("#") and len(fill) == 9:
                    try:
                        int(fill[1:9], 16)
                    except ValueError:
                        pass
                    else:
                        anno["fill"] = fill[:7]
                        anno["fill_alpha"] = int(fill[7:9], 16)
                        if pat:
                            anno["fill_pat"] = fill_pattern_token(pat)
            if len(tail) > 1:
                try:
                    anno["width"] = max(1, min(int(float(tail[1])), 8))
                    if len(tail) > 2:
                        code = int(float(tail[2]))
                        anno["dash"] = code if code in (1, 2) else 0
                except ValueError:
                    pass  # keep the shape, default 1px solid
            if len(tail) > 3 and tail[3].strip() == "0":
                anno["casing"] = False
            return anno
        if key == "text":
            x, y, size, color, bg, text = value.split(",", 5)
            text = Viewer.unescape_meta(text)
            if not text:
                raise ValueError("empty text")
            bg = bg.strip()
            bg_color, bg_opaque = "#000000", False
            if bg.startswith("#") and len(bg) == 9:
                try:  # "#RRGGBBAA"; "0"/"1" come from older builds
                    int(bg[1:9], 16)
                    bg_color = bg[:7]
                    bg_opaque = int(bg[7:9], 16) >= 0x80
                except ValueError:
                    pass
            return {"kind": "text", "at": (float(x), float(y)),
                    "text": text, "size": max(6, min(int(size), 96)),
                    "color": Viewer.parse_color(color), "bg": bg != "0",
                    "bg_color": bg_color, "bg_opaque": bg_opaque}
        parts = value.split(",")
        ax, ay, bx, by, color = parts[:5]
        anno = {"kind": key,
                "a": (float(ax), float(ay)),
                "b": (float(bx), float(by)),
                "color": Viewer.parse_color(color)}
        if color.strip() == "0" and key != "line":
            anno["outline"] = False  # border switched off
        # 6th field since the fill feature: #RRGGBBAA or "0"
        fill = parts[5].strip() if len(parts) > 5 else "0"
        if fill.startswith("#") and len(fill) == 9:
            try:
                int(fill[1:9], 16)
                anno["fill"] = fill[:7]
                anno["fill_alpha"] = int(fill[7:9], 16)
            except ValueError:
                pass
        if len(parts) > 6:
            try:  # 7th/8th field: stroke width and dash type
                anno["width"] = max(1, min(int(float(parts[6])), 8))
                if len(parts) > 7:
                    code = int(float(parts[7]))
                    anno["dash"] = code if code in (1, 2) else 0
            except ValueError:
                pass  # keep the shape, default 1px solid
        if len(parts) > 8 and parts[8].strip() == "0":
            anno["casing"] = False  # 9th field: halo off
        return anno

    @staticmethod
    def option_color(text):
        """A color from a command-line option: palette name or #RRGGBB."""
        for name, hex_ in Viewer.PALETTE:
            if text.lower() == name:
                return hex_
        if text.startswith("#") and len(text) == 7:
            try:
                int(text[1:], 16)
                return text
            except ValueError:
                pass
        raise ValueError("bad color: %s (use %s or #RRGGBB)"
                         % (text, "/".join(n for n, _ in Viewer.PALETTE)))

    @staticmethod
    def option_fill(text):
        """A fill value: like option_color, but #RRGGBBAA also works —
        the AA byte is the interior alpha.  Returns (color, alpha),
        alpha None when the value does not carry one."""
        if text.startswith("#") and len(text) == 9:
            try:
                int(text[1:], 16)
                return text[:7], int(text[7:9], 16)
            except ValueError:
                pass
        return Viewer.option_color(text), None

    @staticmethod
    def parse_anno_option(kind, value):
        """One --box/--ellipse/--line/--ruler/--text command-line value as
        a full annotation dict (same fields as parse_anno_line yields).
        Friendlier than the metadata format: the style fields are optional
        and colors also take palette names.  Raises ValueError."""
        if kind == "text":
            parts = value.split(",", 2)
            if len(parts) < 3 or not parts[2].strip():
                raise ValueError("expects X,Y[,STYLE...],TEXT")
            try:
                at = (float(parts[0]), float(parts[1]))
            except ValueError:
                raise ValueError("bad position: %s,%s"
                                 % (parts[0], parts[1]))
            anno = {"kind": "text", "at": at, "size": 16,
                    "color": Viewer.DEFAULT_LINE, "bg": True,
                    "bg_color": Viewer.DEFAULT_BG, "bg_opaque": False}
            # Optional size=/color=/bg= fields before the text proper;
            # the text starts at the first field that is none of them
            # (or right after an explicit text=, which lets a note
            # begin with "size=" literally).
            rest = parts[2]
            while True:
                head, sep, tail = rest.partition(",")
                key, eq, val = head.partition("=")
                key = key.strip().lower()
                if eq and key == "text":
                    rest = val + sep + tail
                    break
                if not (eq and key in ("size", "color", "bg")):
                    break
                if not sep or not tail.strip():
                    raise ValueError("TEXT missing after %s" % head)
                val = val.strip()
                if key == "size":
                    try:
                        anno["size"] = int(val)
                    except ValueError:
                        raise ValueError("bad size: %s" % val)
                    if not 6 <= anno["size"] <= 96:
                        raise ValueError("size must be 6-96, got: %s"
                                         % val)
                elif key == "color":
                    anno["color"] = Viewer.option_color(val)
                elif val == "0":    # bg=0: no backdrop
                    anno["bg"] = False
                elif val.startswith("#") and len(val) == 9:
                    try:  # bg=#RRGGBBAA, AA >= 80 = opaque (like FILL)
                        int(val[1:9], 16)
                    except ValueError:
                        raise ValueError("bad bg: %s" % val)
                    anno["bg"] = True
                    anno["bg_color"] = val[:7]
                    anno["bg_opaque"] = int(val[7:9], 16) >= 0x80
                else:
                    anno["bg"] = True
                    anno["bg_color"] = Viewer.option_color(val)
                    anno["bg_opaque"] = False
                rest = tail
            # literal \n starts a new line, like in the metadata format;
            # tabs would break the request protocol
            text = Viewer.unescape_meta(rest).replace("\t", " ")
            if not text.strip():
                raise ValueError("empty text")
            anno["text"] = text
            return anno
        if kind in ("path", "polygon"):
            parts = [part.strip() for part in value.split(",")]
            coords = []
            while parts:
                try:
                    coords.append(float(parts[0]))
                except ValueError:
                    break
                parts.pop(0)
            if len(coords) % 2 and coords and coords[-1] == 0:
                # the "0" no-outline sentinel scanned as a coordinate
                coords.pop()
                parts.insert(0, "0")
            if len(coords) < (6 if kind == "polygon" else 4) \
                    or len(coords) % 2:
                raise ValueError(
                    "expects X1,Y1,X2,Y2,X3,Y3[,X4,Y4...]"
                    if kind == "polygon" else
                    "expects X1,Y1,X2,Y2[,X3,Y3...]")
            anno = {"kind": kind,
                    "points": [(coords[i], coords[i + 1])
                               for i in range(0, len(coords), 2)],
                    "color": Viewer.DEFAULT_LINE}
            if parts:
                color = parts.pop(0)
                if kind == "polygon" and color == "0":
                    anno["outline"] = False
                elif color:
                    anno["color"] = Viewer.option_color(color)
            if kind == "polygon" and parts:  # FILL, like a box
                fill = parts.pop(0)
                if fill not in ("", "0"):
                    pat = None
                    if ":" in fill:   # "COLOR:PATTERN" fill mask
                        fill, pat = fill.split(":", 1)
                    anno["fill"], embedded = Viewer.option_fill(fill)
                    if pat:
                        anno["fill_pat"] = fill_pattern_token(pat)
                        # the pattern IS the transparency: opaque
                        # pixels unless the value carries an alpha
                        anno["fill_alpha"] = 255 if embedded is None \
                            else embedded
                    else:
                        anno["fill_alpha"] = 89 if embedded is None \
                            else embedded
            if not anno.get("outline", True) and "fill" not in anno:
                raise ValueError("0 (no outline) needs a FILL")
            if parts:
                width = parts.pop(0)
                try:
                    anno["width"] = int(width)
                except ValueError:
                    raise ValueError("bad width: %s" % width)
                if not 1 <= anno["width"] <= 8:
                    raise ValueError("width must be 1-8, got: %s" % width)
            if parts:
                dashes = {"solid": 0, "dashed": 1, "dotted": 2,
                          "0": 0, "1": 1, "2": 2}
                dash = parts.pop(0)
                if dash.lower() not in dashes:
                    raise ValueError("dash must be solid/dashed/dotted, "
                                     "got: %s" % dash)
                anno["dash"] = dashes[dash.lower()]
            if parts:
                raise ValueError("too many fields: %s" % ",".join(parts))
            return anno
        parts = [part.strip() for part in value.split(",")]
        if len(parts) < 4:
            raise ValueError("expects X1,Y1,X2,Y2")
        try:
            anno = {"kind": kind,
                    "a": (float(parts[0]), float(parts[1])),
                    "b": (float(parts[2]), float(parts[3]))}
        except ValueError:
            raise ValueError("bad coordinates: %s" % ",".join(parts[:4]))
        rest = parts[4:]
        if kind == "ruler":
            if rest:
                raise ValueError("expects exactly X1,Y1,X2,Y2")
            return anno
        anno["color"] = Viewer.DEFAULT_LINE
        if rest:  # 5th field: outline color, 0 = no outline (fill only)
            color = rest.pop(0)
            if color == "0":
                if kind == "line":
                    raise ValueError("a line needs a color")
                anno["outline"] = False
            elif color:
                anno["color"] = Viewer.option_color(color)
        if rest and kind != "line":  # 6th: fill, AA of #RRGGBBAA = alpha
            fill = rest.pop(0)
            if fill not in ("", "0"):
                anno["fill"], embedded = Viewer.option_fill(fill)
                anno["fill_alpha"] = 89 if embedded is None else embedded
        if not anno.get("outline", True) and "fill" not in anno:
            raise ValueError("0 (no outline) needs a FILL")
        if rest:  # then WIDTH 1-8 and DASH solid/dashed/dotted
            width = rest.pop(0)
            try:
                anno["width"] = int(width)
            except ValueError:
                raise ValueError("bad width: %s" % width)
            if not 1 <= anno["width"] <= 8:
                raise ValueError("width must be 1-8, got: %s" % width)
        if rest:
            dashes = {"solid": 0, "dashed": 1, "dotted": 2,
                      "0": 0, "1": 1, "2": 2}
            dash = rest.pop(0)
            if dash.lower() not in dashes:
                raise ValueError("dash must be solid/dashed/dotted, "
                                 "got: %s" % dash)
            anno["dash"] = dashes[dash.lower()]
        if rest:
            raise ValueError("too many fields: %s" % ",".join(rest))
        return anno

    @staticmethod
    def parse_anno_json(obj):
        """One --json entry as a full annotation dict — the same JSON
        object format fe_embed.py takes: shapes give "a"/"b" pairs or
        x1/y1/x2/y2, texts "at" or x/y plus "text", with the optional
        style fields on top.  Raises ValueError on malformed input."""
        if not isinstance(obj, dict) or "kind" not in obj:
            raise ValueError("each entry needs a \"kind\"")
        obj = dict(obj)
        kind = obj.pop("kind")
        try:
            if kind == "text":
                at = obj.pop("at", None) or (obj.pop("x"), obj.pop("y"))
                anno = {"kind": "text", "at": (float(at[0]), float(at[1])),
                        "text": str(obj.pop("text"))}
                if not anno["text"].strip():
                    raise ValueError("empty text")
                anno["size"] = int(obj.pop("size", 16))
                if not 6 <= anno["size"] <= 96:
                    raise ValueError("size must be 6-96, got: %s"
                                     % anno["size"])
                anno["color"] = Viewer.option_color(
                    str(obj.pop("color", Viewer.DEFAULT_LINE)))
                anno["bg"] = bool(obj.pop("bg", True))
                anno["bg_color"] = Viewer.option_color(
                    str(obj.pop("bg_color", Viewer.DEFAULT_BG)))
                anno["bg_opaque"] = bool(obj.pop("bg_opaque", False))
            elif kind in ("path", "polygon"):
                need = 3 if kind == "polygon" else 2
                points = obj.pop("points")
                if not isinstance(points, list) or len(points) < need:
                    raise ValueError("%s needs a \"points\" array "
                                     "of %d+ [x, y] pairs" % (kind, need))
                anno = {"kind": kind,
                        "points": [(float(p[0]), float(p[1]))
                                   for p in points],
                        "color": Viewer.option_color(
                            str(obj.pop("color", Viewer.DEFAULT_LINE)))}
                anno["width"] = int(obj.pop("width", 1))
                if not 1 <= anno["width"] <= 8:
                    raise ValueError("width must be 1-8, got: %s"
                                     % anno["width"])
                dash = obj.pop("dash", 0)
                dashes = {"solid": 0, "dashed": 1, "dotted": 2}
                if isinstance(dash, str) and dash.lower() in dashes:
                    anno["dash"] = dashes[dash.lower()]
                elif dash in (0, 1, 2):
                    anno["dash"] = int(dash)
                else:
                    raise ValueError("dash must be solid/dashed/"
                                     "dotted, got: %r" % (dash,))
                if not obj.pop("casing", True):
                    anno["casing"] = False
                if kind == "polygon":
                    fill = obj.pop("fill", None)
                    fill_alpha = obj.pop("fill_alpha", None)
                    fill_pat = obj.pop("fill_pat", None)
                    if fill_alpha is not None:
                        try:
                            fill_alpha = int(fill_alpha)
                        except (TypeError, ValueError):
                            fill_alpha = -1
                        if not 0 <= fill_alpha <= 255:
                            raise ValueError("fill_alpha must be 0-255")
                    if fill is not None:
                        # "#RRGGBBAA" carries the alpha in the value;
                        # an explicit fill_alpha wins over it. A
                        # ":PATTERN" suffix names the fill mask
                        fill = str(fill)
                        if ":" in fill:
                            fill, tok = fill.split(":", 1)
                            if fill_pat is None:
                                fill_pat = tok
                        anno["fill"], embedded = Viewer.option_fill(
                            str(fill))
                        if fill_pat is not None:
                            anno["fill_pat"] = fill_pattern_token(
                                str(fill_pat))
                        anno["fill_alpha"] = fill_alpha \
                            if fill_alpha is not None \
                            else (((255 if fill_pat is not None
                                    else 89))
                                  if embedded is None else embedded)
                    elif fill_pat is not None:
                        raise ValueError("fill_pat needs a fill")
                    if not obj.pop("outline", True):
                        if fill is None:
                            raise ValueError("outline=false needs a fill")
                        anno["outline"] = False
            elif kind in ("box", "ellipse", "line", "ruler"):
                a = obj.pop("a", None) or (obj.pop("x1"), obj.pop("y1"))
                b = obj.pop("b", None) or (obj.pop("x2"), obj.pop("y2"))
                anno = {"kind": kind, "a": (float(a[0]), float(a[1])),
                        "b": (float(b[0]), float(b[1]))}
                if kind != "ruler":
                    anno["color"] = Viewer.option_color(
                        str(obj.pop("color", Viewer.DEFAULT_LINE)))
                    anno["width"] = int(obj.pop("width", 1))
                    if not 1 <= anno["width"] <= 8:
                        raise ValueError("width must be 1-8, got: %s"
                                         % anno["width"])
                    dash = obj.pop("dash", 0)
                    dashes = {"solid": 0, "dashed": 1, "dotted": 2}
                    if isinstance(dash, str) and dash.lower() in dashes:
                        anno["dash"] = dashes[dash.lower()]
                    elif dash in (0, 1, 2):
                        anno["dash"] = int(dash)
                    else:
                        raise ValueError("dash must be solid/dashed/"
                                         "dotted, got: %r" % (dash,))
                    if not obj.pop("casing", True):
                        anno["casing"] = False
                if kind in ("box", "ellipse"):
                    fill = obj.pop("fill", None)
                    fill_alpha = obj.pop("fill_alpha", None)
                    if fill_alpha is not None:
                        try:
                            fill_alpha = int(fill_alpha)
                        except (TypeError, ValueError):
                            fill_alpha = -1
                        if not 0 <= fill_alpha <= 255:
                            raise ValueError("fill_alpha must be 0-255")
                    if fill is not None:
                        # "#RRGGBBAA" carries the alpha in the value;
                        # an explicit fill_alpha wins over it
                        anno["fill"], embedded = Viewer.option_fill(
                            str(fill))
                        anno["fill_alpha"] = fill_alpha \
                            if fill_alpha is not None \
                            else (89 if embedded is None else embedded)
                    if not obj.pop("outline", True):
                        if fill is None:
                            raise ValueError("outline=false needs a fill")
                        anno["outline"] = False
            else:
                raise ValueError("unknown kind: %s" % kind)
        except KeyError as exc:
            raise ValueError("%s: missing field %s" % (kind, exc))
        except (TypeError, IndexError):
            raise ValueError("%s: bad coordinates" % kind)
        if obj:
            raise ValueError("%s: unknown fields: %s"
                             % (kind, ", ".join(sorted(obj))))
        return anno

    @staticmethod
    def parse_json_document(data):
        """A --json payload: either a plain array of annotation
        objects, or an object {"ppu": N, "unit": U, "note": TEXT,
        "legend": [LINE, ...], "annotations": [...]} (every key
        optional) so one file carries everything — the same document
        format fe_embed.py takes.  Each legend LINE is one text legend
        definition line ("box COLOR [STYLE] LABEL...").  Returns
        (annos, ppu, unit, note, legend_entries); raises ValueError."""
        if isinstance(data, list):
            return ([Viewer.parse_anno_json(obj) for obj in data],
                    None, None, None, None)
        if not isinstance(data, dict):
            raise ValueError("expected a JSON array or object")
        data = dict(data)
        ppu = data.pop("ppu", None)
        if ppu is not None:
            try:
                ppu = float(ppu)
            except (TypeError, ValueError):
                raise ValueError("bad ppu: %r" % (ppu,))
            if ppu <= 0:
                raise ValueError("ppu must be > 0")
        unit = data.pop("unit", None)
        if unit is not None:
            unit = str(unit).strip()
            if not unit:
                raise ValueError("empty unit")
        note = data.pop("note", None)
        if note is not None:
            note = str(note)
            if not note.strip():
                raise ValueError("empty note")
        legend = data.pop("legend", None)
        if legend is not None:
            if not isinstance(legend, list) or not legend:
                raise ValueError("\"legend\" must be a non-empty array "
                                 "of definition lines")
            parsed = []
            for index, line in enumerate(legend):
                entry, error = parse_legend_entry(str(line))
                if error:
                    raise ValueError("legend[%d]: %s" % (index, error))
                parsed.append(entry)
            legend = parsed
        annos = data.pop("annotations", [])
        if not isinstance(annos, list):
            raise ValueError("\"annotations\" must be an array")
        if data:
            raise ValueError("unknown fields: %s"
                             % ", ".join(sorted(data)))
        return ([Viewer.parse_anno_json(obj) for obj in annos],
                ppu, unit, note, legend)

    def attach_annotation(self, anno):
        """Append one parsed annotation dict; texts and rulers get the
        overlay label they carry at runtime."""
        if anno["kind"] == "text":
            self.add_text_annotation(anno["at"], anno["text"],
                                     anno["size"], anno["color"],
                                     anno["bg"], anno["bg_color"],
                                     anno["bg_opaque"])
        elif anno["kind"] == "ruler":
            self.add_ruler_annotation(anno["a"], anno["b"])
        else:
            self.annotations.append(anno)
            self.anno_rev += 1

    def apply_request_annotations(self, annos):
        """Annotations passed on the command line (--box and friends):
        added on top of the file's saved ones, undoable like drawn
        shapes, and unsaved until Ctrl+S."""
        if not annos:
            return
        if self.pixbuf is None:
            self.show_toast("animations cannot be annotated")
            return
        for anno in annos:
            self.attach_annotation(anno)
            self.anno_undo.append(("add", self.annotations[-1], None))
        del self.anno_redo[:]
        self.anno_rev += 1
        self.update_anno_overlay()
        self.update_dirty()

    def apply_request_note(self, note):
        """A note passed on the command line (--note): replaces the
        file's saved note on screen, unsaved until Ctrl+S."""
        if not note or not note.strip() or self.pixbuf is None:
            return
        self.note = note.strip()
        self.update_note_overlay()
        self.update_dirty()

    def update_hint_overlay(self):
        """Outline the area the next magnification level covers."""
        if not self.stack_mode or not self.hint_enabled \
                or not self.meta_visible or self.rendered_size is None \
                or self.level_index >= len(self.levels) - 1:
            self.hint_drawn = None
            self.hint_image.hide()
            return
        nxt = self.levels[self.level_index + 1]
        ext_x = nxt["pixbuf"].get_width() / 2.0 / nxt["ppu"]
        ext_y = nxt["pixbuf"].get_height() / 2.0 / nxt["ppu"]
        a = self.image_px_to_view(self.px_from_world(
            (nxt["center"][0] - ext_x, nxt["center"][1] - ext_y)))
        b = self.image_px_to_view(self.px_from_world(
            (nxt["center"][0] + ext_x, nxt["center"][1] + ext_y)))
        view = self.scroll.get_allocation()
        key = (a, b, self.level_index, view.width, view.height)
        if key == self.hint_drawn:
            return
        self.hint_drawn = key
        x0 = int(max(a[0] - 2, 0))
        y0 = int(max(a[1] - 2, 0))
        x1 = int(min(b[0] + 2, view.width))
        y1 = int(min(b[1] + 2, view.height))
        if x1 - x0 < 1 or y1 - y0 < 1:
            self.hint_image.hide()  # outline entirely outside the view
            return
        buf = GdkPixbuf.Pixbuf.new(GdkPixbuf.Colorspace.RGB, True, 8,
                                   x1 - x0, y1 - y0)
        buf.fill(0x00000000)
        for width, rgba in ((3, self.HINT_CASING), (1, self.HINT_CORE)):
            self.stamp_frame(buf, a[0] - x0, a[1] - y0, b[0] - x0, b[1] - y0,
                             width, rgba)
        self.hint_image.set_from_pixbuf(buf)
        self.hint_image.set_margin_start(x0)
        self.hint_image.set_margin_top(y0)
        self.hint_image.show()

    def show_about(self, *args):
        """About dialog: F1 or the Help menu."""
        dialog = Gtk.AboutDialog(transient_for=self.window, modal=True)
        dialog.set_keep_above(True)  # stay over a fullscreen parent
        dialog.set_program_name(APP_TITLE)
        dialog.set_version(VERSION)
        dialog.set_comments(
            "Image viewer with ruler measuring and annotations\n"
            "Python %s  \u00b7  GTK %d.%d.%d"
            % (sys.version.split()[0], Gtk.get_major_version(),
               Gtk.get_minor_version(), Gtk.get_micro_version()))
        # Plain text on purpose: a website link cannot open anything on
        # the closed network, so the URL is only shown, not clickable.
        dialog.set_copyright("2026 FLATIDE Inc.\nhttp://flatide.com")
        dialog.run()
        dialog.destroy()
        self.restore_focus()

    # -- menu bar ------------------------------------------------------------

    def build_menubar(self):
        """The top menu bar.  An item with a key runs run_command with
        that very key, so the menus are a discoverable mirror of the
        shortcuts, not a second code path; check marks and sensitivity
        are refreshed each time a menu opens (sync_menus).  Entries:
        (mnemonic label, accelerator, check-state getter, enabled
        getter[, action]) or None for a separator."""
        image = lambda: not self.browser_active           # noqa: E731
        flat = lambda: image() and not self.stack_mode    # noqa: E731
        stack = lambda: image() and self.stack_mode       # noqa: E731
        picked = lambda: image() and self.valid_selection() is not None
        styled = lambda: picked() \
            and self.valid_selection()["kind"] != "ruler"  # noqa: E731
        drawn = lambda: image() and bool(self.annotations)  # noqa: E731
        single = lambda: flat() and (  # noqa: E731
            not self.layer_mode or self.browsable_capture())
        layered = lambda: image() and self.layer_mode      # noqa: E731
        pair = lambda: layered() and len(self.layers) > 1  # noqa: E731
        stackable = lambda: flat() and (                    # noqa: E731
            self.pixbuf is not None or self.animation is not None)
        spec = (
            ("_File", (
                ("_Open...", "<Control>o", None, None),
                ("Thumbnail _Browser", "b", lambda: self.browser_active,
                 lambda: not self.stack_mode and (
                     not self.browser_active or self.pixbuf is not None
                     or self.animation is not None)),
                ("Pa_rent Folder", "BackSpace", None,
                 lambda: self.browser_active),
                ("_Compare Selected", "c", None,
                 lambda: self.browser_active
                 and len(self.browser_picked()) >= 2),
                None,
                ("_Previous Image", "comma", None, single),
                ("_Next Image", "period", None, single),
                None,
                ("_Save Annotations", "<Control>s", None, image),
                ("Save _View As...", "<Control><Shift>s", None, image),
                None,
                ("_Quit", "q", None, None),
            )),
            ("_Edit", (
                ("_Undo", "u", None, lambda: image() and bool(self.anno_undo)),
                ("_Redo", "y", None, lambda: image() and bool(self.anno_redo)),
                None,
                ("Select _Next Annotation", "s", None, drawn),
                ("Select Pre_vious Annotation", "<Shift>s", None, drawn),
                ("_Edit Selection", "e", None, picked),
                ("Edit Selection St_yle...", "<Shift>e", None, styled),
                ("_Delete Selection", "Delete", None, picked),
                None,
                ("_Copy View", "<Control>c", None, image),
                ("Copy _Path", "<Control><Shift>c", None, image),
            )),
            ("_View", (
                ("Zoom _In", "plus", None, image),
                ("Zoom _Out", "minus", None, image),
                ("_Actual Size", "0", None, image),
                ("_Fit to Window", "f", None, image),
                None,
                ("F_ullscreen", "F11", self.is_fullscreen, None),
                None,
                ("Legend and _Note", "i", lambda: self.meta_visible, image),
                ("_Key Help and Readouts", "question",
                 lambda: self.help_visible, image),
                ("A_ll Overlays", "Tab",
                 lambda: self.draw_visible or self.help_visible
                 or self.meta_visible or self.layer_panel_shown(), image),
                ("_Highlight Shapes", "h",
                 lambda: self.anno_highlight, image),
                None,
                ("Ne_xt Level", "bracketright", None, stack),
                ("_Previous Level", "bracketleft", None, stack),
                ("Level Ou_tline", "o", lambda: self.hint_enabled, stack),
            )),
            ("_Annotate", (
                ("_Ruler", "r", lambda: self.ruler_active, image),
                ("Ruler Edge _Snap", "m", lambda: self.snap_enabled, image),
                None,
                ("_Draw Shape...", "d", None, image),
                ("_Text", "t", lambda: self.anno_tool == "text", image),
                None,
                ("_Note...", "n", None, image),
                ("Set _PPU...", "p", None, flat),
            )),
            ("_Layers", (
                ("_Add Layers...", "<Control>l", None, stackable),
                ("Layer _Panel", "l", self.layer_panel_shown,
                 lambda: layered() and not self.legend_lists_layers()),
                None,
                ("Select _Upper Layer", "bracketright", None, layered),
                ("Select _Lower Layer", "bracketleft", None, layered),
                ("_Increase Opacity", "braceright", None, layered),
                ("_Decrease Opacity", "braceleft", None, layered),
                ("Cycle _Emphasis", "v", None,
                 lambda: layered() and bool(self.floe2_layers())),
                None,
                ("_Move Layer", "a", lambda: self.layer_align, layered),
                ("_Center Layer", None, None,
                 lambda: layered()
                 and self.layers[self.layer_active]["offset"] != (0, 0),
                 self.center_layer),
                ("_Remove Layer", None, None,
                 lambda: layered() and self.layer_active > 0,
                 self.remove_layer),
                None,
                ("_Show Differences", "x", lambda: self.diff_mode, pair),
                ("_Next Difference", "g", None, pair),
                ("Pre_vious Difference", "<Shift>g", None, pair),
                None,
                ("Save C_omposite...", None, None, layered,
                 self.save_composite_as),
            )),
            ("_Help", (
                ("_Keyboard Shortcuts...", None, None, None,
                 self.show_shortcuts),
                None,
                ("Open Source _Licenses...", None, None, None,
                 self.show_licenses),
                ("_About %s" % APP_TITLE, "F1", None, None),
            )),
        )
        self.menu_items = []      # (item, check getter, enabled getter)
        self.menu_syncing = False
        bar = Gtk.MenuBar()
        for title, entries in spec:
            menu = Gtk.Menu()
            menu.connect("show", lambda *a: self.sync_menus())
            for entry in entries:
                if entry is None:
                    menu.append(Gtk.SeparatorMenuItem())
                    continue
                label, accel, check, enabled = entry[:4]
                action = entry[4] if len(entry) > 4 else None
                if check is not None:
                    item = Gtk.CheckMenuItem.new_with_mnemonic(label)
                else:
                    item = Gtk.MenuItem.new_with_mnemonic(label)
                if accel:
                    keyval, mods = Gtk.accelerator_parse(accel)
                    try:   # shown beside the label; the keys themselves
                        item.get_child().set_accel(keyval, mods)  # 3.6+
                    except AttributeError:  # are handled by on_key
                        pass
                    if action is None:
                        action = lambda k=Gdk.keyval_name(keyval), m=mods: \
                            self.run_command(k, m)
                item.connect("activate", self.on_menu_activate, action)
                self.menu_items.append((item, check, enabled))
                menu.append(item)
            head = Gtk.MenuItem.new_with_mnemonic(title)
            head.set_submenu(menu)
            bar.append(head)
        return bar

    def on_menu_activate(self, item, action):
        if not self.menu_syncing:  # set_active() in a sync fires it too
            action()

    def sync_menus(self):
        """Reflect the live state in the check marks and grey out what
        the current screen or mode cannot do."""
        self.menu_syncing = True
        try:
            for item, check, enabled in self.menu_items:
                if enabled is not None:
                    item.set_sensitive(bool(enabled()))
                if check is not None:
                    item.set_active(bool(check()))
        finally:
            self.menu_syncing = False

    def is_fullscreen(self):
        win = self.window.get_window()
        return bool(win is not None
                    and win.get_state() & Gdk.WindowState.FULLSCREEN)

    def toggle_fullscreen(self):
        if self.is_fullscreen():
            self.window.unfullscreen()
        else:
            self.window.fullscreen()

    def on_window_state(self, widget, event):
        # Fullscreen is for the picture: the menu bar leaves with the
        # window frame and returns with it (every key keeps working).
        self.menubar.set_visible(
            not event.new_window_state & Gdk.WindowState.FULLSCREEN)
        return False

    def ask_open_file(self):
        """File > Open (Ctrl+O): a file chooser that starts in the folder
        on screen.  Stack manifests (.tds) open as stacks."""
        dialog = Gtk.FileChooserDialog(title="Open", transient_for=self.window,
                                       modal=True,
                                       action=Gtk.FileChooserAction.OPEN)
        dialog.set_keep_above(True)  # stay over a fullscreen parent
        dialog.add_button("Cancel", Gtk.ResponseType.CANCEL)
        dialog.add_button("Open", Gtk.ResponseType.OK)
        dialog.set_default_response(Gtk.ResponseType.OK)
        folder = self.browser_folder if self.browser_active \
            else os.path.dirname(os.path.abspath(self.path or ""))
        if folder and os.path.isdir(folder):
            dialog.set_current_folder(folder)
        images = Gtk.FileFilter()
        images.set_name("Images and stacks")
        images.add_pixbuf_formats()
        images.add_pattern("*.tds")
        dialog.add_filter(images)
        everything = Gtk.FileFilter()
        everything.set_name("All files")
        everything.add_pattern("*")
        dialog.add_filter(everything)
        response = dialog.run()
        path = dialog.get_filename()
        dialog.destroy()
        self.restore_focus()
        if response != Gtk.ResponseType.OK or not path:
            return
        if not self.confirm_unsaved():
            return  # keep the image and its unsaved changes
        result = self.open_request(path,
                                   stack=path.lower().endswith(".tds"))
        if result != "OK":
            if self.browser_active:
                self.browser_status.set_text(result)
            else:
                self.show_toast(result)

    # -- help dialogs --------------------------------------------------------

    SHORTCUTS = (
        ("Viewing", (
            ("+ / -,  Ctrl+wheel", "zoom in / out  (above 100% in whole"
                                   " steps: 2x 3x 4x 5x 6x 8x 10x 12x 16x)"),
            ("right-drag", "zoom: down-right into the box, up-left out"
                           " (the view shrinks into the box)"),
            ("0", "actual size (100%)"),
            ("f", "fit to window"),
            ("Enter / F11", "fullscreen (remote clients may swallow F11)"),
            ("drag, wheel", "pan"),
            (", / .", "previous / next image in the folder"),
            ("b", "thumbnail browser  (Esc/b back, BackSpace parent)"),
            ("[ / ]", "previous / next magnification level (stacks)"),
            ("Ctrl+O", "open an image or stack manifest"),
        )),
        ("Overlays", (
            ("i", "legend, note, level outline"),
            ("?", "key help strip, zoom/size readout, file path"
                  " (off at start)"),
            ("Tab", "hide every overlay / bring back the ones shown"),
            ("o", "next-level outline (stacks)"),
            ("h", "highlight the drawn shapes"),
        )),
        ("Measuring and drawing", (
            ("r", "ruler: click two points  (Shift free angle,"
                  " Ctrl locks the direction)"),
            ("m", "ruler edge snap on / off"),
            ("d", "draw a box, ellipse, line, path or polygon"
                  "  (Shift constrains)"),
            ("click,  double-click / Enter", "path, polygon: add a point,"
                                              " finish"),
            ("t", "text annotation: click to place"),
            ("n", "note for the whole image"),
            ("p", "pixels per unit for the ruler"),
            ("Esc", "leave the selection, ruler or drawing mode"),
        )),
        ("Layers (comparing images)", (
            ("Ctrl+L", "stack images over the one on screen  (browser:"
                       " Ctrl+click several, then c)"),
            ("l", "layer panel on / off  (a linked floe2 legend replaces it)"),
            ("click legend", "show / hide the linked floe2 layer"),
            ("right-click legend", "its color, and emphasis: dots that stay"
                                   " visible zoomed out"),
            ("v", "emphasis of all floe2 layers: dots at least 1, 2, 3 px,"
                  " off"),
            ("1 - 9", "layer on / off  (1 = the base at the bottom, or the"
                      " top entry of a linked legend)"),
            ("[ / ]", "select the layer below / above"),
            ("{ / }", "opacity of the selected layer -/+ 10%"),
            ("arrows,  Shift+arrows", "move the selected layer by 1 / 10"
                                      " px"),
            ("a", "move mode: drag the selected layer with the mouse"),
            ("x", "diff: mark where the base and the selected layer"
                  " differ (their own pixels, as placed)"),
            ("g / Shift+G", "go to the next / previous difference"),
        )),
        ("Editing annotations", (
            ("s / Shift+S", "select, newest first / backwards"),
            ("arrows,  Shift+arrows", "move the selection by 1 / 10 px"),
            ("e", "resize anchors, or the text dialog again"),
            ("Shift+E", "style of the selected shape: color, line, fill,"
                        " pattern"),
            ("Delete / BackSpace", "delete the selection"),
            ("u / y", "undo / redo"),
        )),
        ("File and clipboard", (
            ("Ctrl+S", "save annotations  (PNG: embedded; else .fe sidecar)"),
            ("Ctrl+C", "copy the view as an image"),
            ("Ctrl+Shift+S", "save the view as a PNG file"),
            ("Ctrl+Shift+C", "copy the image path"),
            ("F1", "about"),
            ("q", "quit"),
        )),
    )

    def show_shortcuts(self, *args):
        """Help > Keyboard Shortcuts: the full key and mouse reference
        (the "?" strip lists only the essentials)."""
        dialog = Gtk.Dialog(title="Keyboard Shortcuts",
                            transient_for=self.window, modal=True)
        self.cancel_on_escape(dialog)
        dialog.set_keep_above(True)  # stay over a fullscreen parent
        dialog.add_button("Close", Gtk.ResponseType.CLOSE)
        dialog.set_default_response(Gtk.ResponseType.CLOSE)
        grid = Gtk.Grid()
        grid.set_column_spacing(18)
        grid.set_row_spacing(3)
        grid.set_border_width(12)
        row = 0
        for section, pairs in self.SHORTCUTS:
            head = Gtk.Label()
            head.set_markup("<b>%s</b>" % GLib.markup_escape_text(section))
            head.set_halign(Gtk.Align.START)
            head.set_margin_top(10 if row else 0)
            grid.attach(head, 0, row, 2, 1)
            row += 1
            for keys, desc in pairs:
                key_label = Gtk.Label()
                key_label.set_markup("<tt>%s</tt>"
                                     % GLib.markup_escape_text(keys))
                key_label.set_halign(Gtk.Align.START)
                desc_label = Gtk.Label(label=desc)
                desc_label.set_halign(Gtk.Align.START)
                grid.attach(key_label, 0, row, 1, 1)
                grid.attach(desc_label, 1, row, 1, 1)
                row += 1
        scroll = Gtk.ScrolledWindow()
        scroll.set_policy(Gtk.PolicyType.NEVER, Gtk.PolicyType.AUTOMATIC)
        scroll.add(grid)
        box = dialog.get_content_area()
        box.pack_start(scroll, True, True, 0)
        dialog.show_all()
        # Natural height while it fits the parent window, scrolling after
        # (measured once shown: hidden widgets request no size).
        natural = grid.get_preferred_height()[1] + 4
        limit = max(240, int(self.window.get_allocation().height * 0.85))
        scroll.set_size_request(-1, min(natural, limit))
        dialog.run()
        dialog.destroy()
        self.restore_focus()

    # Open-source components the viewer runs on: name, version, license,
    # homepage, and the package names that locate its license text on
    # the host (rpm/deb layouts) or in the portable bundle (conda names).
    LICENSE_ROOTS = ("/usr/share/licenses", "/usr/share/doc")
    LICENSE_NAMES = ("COPYING*", "LICENSE*", "copyright")

    def oss_components(self):
        import gi
        core = (
            ("Python", sys.version.split()[0], "PSF-2.0",
             "https://www.python.org/",
             ("python3", "python", "libpython3*"),
             (os.path.join(os.path.dirname(os.__file__), "LICENSE.txt"),)),
            ("PyGObject", "%d.%d.%d" % tuple(gi.version_info[:3]),
             "LGPL-2.1-or-later", "https://pygobject.gnome.org/",
             ("pygobject3", "pygobject", "python3-gobject", "python3-gi"),
             (os.path.join(os.path.dirname(os.path.dirname(gi.__file__)),
                           "[Pp]y[Gg][Oo]bject*.dist-info", "*COPYING*"),
              os.path.join(os.path.dirname(os.path.dirname(gi.__file__)),
                           "[Pp]y[Gg][Oo]bject*.dist-info", "licenses",
                           "*"))),
            ("GTK", "%d.%d.%d" % (Gtk.get_major_version(),
                                  Gtk.get_minor_version(),
                                  Gtk.get_micro_version()),
             "LGPL-2.1-or-later", "https://www.gtk.org/",
             ("gtk3", "gtk+3", "gtk+3.0", "libgtk-3-0"), ()),
            ("GLib", "%d.%d.%d" % (GLib.MAJOR_VERSION, GLib.MINOR_VERSION,
                                   GLib.MICRO_VERSION),
             "LGPL-2.1-or-later", "https://gitlab.gnome.org/GNOME/glib",
             ("glib2", "glib", "libglib2.0-0"), ()),
            ("GdkPixbuf", getattr(GdkPixbuf, "PIXBUF_VERSION", ""),
             "LGPL-2.1-or-later",
             "https://gitlab.gnome.org/GNOME/gdk-pixbuf",
             ("gdk-pixbuf2", "gdk-pixbuf", "libgdk-pixbuf2.0-0",
              "libgdk-pixbuf-2.0-0"), ()),
            ("Pango", Pango.version_string(), "LGPL-2.1-or-later",
             "https://pango.gnome.org/", ("pango", "libpango-1.0-0"), ()),
            ("cairo", "", "LGPL-2.1-only OR MPL-1.1",
             "https://www.cairographics.org/", ("cairo", "libcairo2"), ()),
        )
        bundled = self.bundle_licenses()
        by_name = dict((entry[0], entry) for entry in bundled)
        used = set()
        comps = []
        for name, version, license_id, url, pkgs, extra in core:
            source = None
            for pkg in pkgs:
                if pkg in by_name:   # the portable runtime's own copy
                    version = by_name[pkg][1] or version
                    source = by_name[pkg][3]
                    used.add(pkg)
                    break
            else:
                source = self.find_license_file(pkgs, extra)
            comps.append({"name": name, "version": version,
                          "license": license_id, "url": url,
                          "source": source})
        for name, version, license_id, folder in bundled:
            if name not in used:  # the rest of the bundled runtime
                comps.append({"name": name, "version": version,
                              "license": license_id, "url": "",
                              "source": folder})
        return comps

    @classmethod
    def find_license_file(cls, packages, extra=()):
        """First license text found for any of the package names in the
        usual distro places: /usr/share/licenses/<pkg>[-ver]/ (rpm),
        /usr/share/doc/<pkg>[-ver]/ (older rpm, deb)."""
        patterns = list(extra)
        for pkg in packages:
            for root in cls.LICENSE_ROOTS:
                for folder in (pkg, pkg + "-[0-9]*"):
                    for name in cls.LICENSE_NAMES:
                        patterns.append(os.path.join(root, folder, name))
        for pattern in patterns:
            hits = sorted(path for path in glob.glob(pattern)
                          if os.path.isfile(path))
            if hits:
                return hits[0]
        return None

    @staticmethod
    def bundle_licenses():
        """The portable bundle ships its runtime's license files in
        licenses/ next to flateyes.py; make_portable.sh writes INDEX.tsv
        there (name, version, license, folder per package)."""
        root = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                            "licenses")
        entries = []
        try:
            with open(os.path.join(root, "INDEX.tsv"), "rb") as fh:
                lines = fh.read().decode("utf-8", "replace").splitlines()
        except OSError:
            return entries
        for line in lines:
            parts = line.split("\t")
            if len(parts) >= 4 and parts[0]:
                folder = os.path.join(root, parts[3]) if parts[3] else None
                entries.append((parts[0], parts[1], parts[2], folder))
        return entries

    @staticmethod
    def license_text(source, limit=400000):
        """The license text behind a component: one file, or every file
        of a bundle folder (each under its name); None when absent."""
        if not source:
            return None
        paths = [source] if os.path.isfile(source) else sorted(
            os.path.join(source, name) for name in os.listdir(source)
            if os.path.isfile(os.path.join(source, name))) \
            if os.path.isdir(source) else []
        chunks = []
        for path in paths:
            try:
                with open(path, "rb") as fh:
                    text = fh.read(limit).decode("utf-8", "replace")
            except OSError:
                continue
            if len(paths) > 1:
                chunks.append("===== %s =====\n\n" % os.path.basename(path))
            chunks.append(text.rstrip() + "\n\n")
        return "".join(chunks) or None

    def show_licenses(self, *args):
        """Help > Open Source Licenses: the components the viewer runs
        on, with their license texts as found on this host."""
        comps = self.oss_components()
        dialog = Gtk.Dialog(title="Open Source Licenses",
                            transient_for=self.window, modal=True)
        self.cancel_on_escape(dialog)
        dialog.set_keep_above(True)  # stay over a fullscreen parent
        dialog.add_button("Close", Gtk.ResponseType.CLOSE)
        dialog.set_default_response(Gtk.ResponseType.CLOSE)
        alloc = self.window.get_allocation()
        dialog.set_default_size(max(640, int(alloc.width * 0.8)),
                                max(420, int(alloc.height * 0.8)))
        intro = Gtk.Label(label=(
            "%s is built with the open source software below.  Each "
            "component is the work of its own authors and comes under "
            "its own license; the license texts found on this host are "
            "shown on the right." % APP_TITLE))
        intro.set_line_wrap(True)
        intro.set_xalign(0)
        intro.set_margin_start(10)
        intro.set_margin_end(10)
        intro.set_margin_top(8)
        intro.set_margin_bottom(8)
        store = Gtk.ListStore(str, str, str, int)
        for index, comp in enumerate(comps):
            store.append([comp["name"], comp["version"], comp["license"],
                          index])
        tree = Gtk.TreeView(model=store)
        for column, title in enumerate(("Component", "Version", "License")):
            tree.append_column(Gtk.TreeViewColumn(
                title, Gtk.CellRendererText(), text=column))
        left = Gtk.ScrolledWindow()
        left.set_policy(Gtk.PolicyType.AUTOMATIC, Gtk.PolicyType.AUTOMATIC)
        left.set_shadow_type(Gtk.ShadowType.IN)
        left.add(tree)
        view = Gtk.TextView()
        view.set_editable(False)
        view.set_cursor_visible(False)
        view.set_wrap_mode(Gtk.WrapMode.WORD_CHAR)
        view.set_left_margin(8)
        view.set_right_margin(8)
        buf = view.get_buffer()
        bold = buf.create_tag("head", weight=700)
        mono = buf.create_tag("mono", family="monospace")
        right = Gtk.ScrolledWindow()
        right.set_policy(Gtk.PolicyType.AUTOMATIC, Gtk.PolicyType.AUTOMATIC)
        right.set_shadow_type(Gtk.ShadowType.IN)
        right.add(view)
        paned = Gtk.Paned(orientation=Gtk.Orientation.HORIZONTAL)
        paned.pack1(left, False, False)
        paned.pack2(right, True, False)
        paned.set_position(330)
        paned.set_border_width(10)

        def on_select(selection):
            model, it = selection.get_selected()
            if it is None:
                return
            comp = comps[model[it][3]]
            buf.set_text("")
            head = "%s %s\nLicense: %s\n" % (comp["name"], comp["version"],
                                             comp["license"] or "-")
            if comp["url"]:
                head += "Homepage: %s\n" % comp["url"]
            buf.insert_with_tags(buf.get_end_iter(), head, bold)
            text = self.license_text(comp["source"])
            if text is None:
                buf.insert(buf.get_end_iter(),
                           "\nThe full license text was not found on this "
                           "host.  It is distributed with the component "
                           "itself (system package documentation or the "
                           "project's homepage).\n")
            else:
                buf.insert(buf.get_end_iter(),
                           "Text: %s\n\n" % comp["source"])
                buf.insert_with_tags(buf.get_end_iter(), text, mono)

        tree.get_selection().connect("changed", on_select)
        box = dialog.get_content_area()
        box.pack_start(intro, False, False, 0)
        box.pack_start(paned, True, True, 0)
        dialog.show_all()
        tree.get_selection().select_path(Gtk.TreePath.new_first())
        dialog.run()
        dialog.destroy()
        self.restore_focus()

    def ask_ppu(self):
        dialog = Gtk.Dialog(title="PPU", transient_for=self.window,
                            modal=True)
        self.cancel_on_escape(dialog)
        dialog.set_keep_above(True)  # stay over a fullscreen parent
        dialog.add_button("Cancel", Gtk.ResponseType.CANCEL)
        dialog.add_button("OK", Gtk.ResponseType.OK)
        dialog.set_default_response(Gtk.ResponseType.OK)
        entry = Gtk.Entry()
        if self.ppu:
            entry.set_text(self.trim_decimal(self.ppu, 6))
        entry.set_activates_default(True)
        box = dialog.get_content_area()
        box.set_border_width(10)
        box.set_spacing(6)
        box.pack_start(Gtk.Label(label="1 %s = ? pixels" % self.unit),
                       False, False, 0)
        box.pack_start(entry, False, False, 0)
        dialog.show_all()
        if dialog.run() == Gtk.ResponseType.OK:
            text = entry.get_text().strip()
            if not text:
                self.ppu = None  # back to plain pixel readout
            else:
                try:
                    value = float(text)
                except ValueError:
                    value = 0
                if value > 0:
                    self.ppu = value
        dialog.destroy()
        self.restore_focus()
        self.update_ruler_overlay()
        self.update_anno_overlay()  # ruler annotation labels show distances
        self.update_status()
        self.update_dirty()  # the PPU saves with the metadata

    # -- events ------------------------------------------------------------

    def on_size_allocate(self, widget, allocation):
        if self.fit_mode:
            self.rescale(allocation)
        self.update_tile()  # a larger window shows more of the image
        self.update_view_overlays()
        self.queue_legend_place()

    def request_quit(self):
        if self.confirm_unsaved():
            Gtk.main_quit()

    def on_delete_event(self, widget, event):
        """Window close asks like "q"; True keeps the window open."""
        return not self.confirm_unsaved()

    def confirm_unsaved(self):
        """True when leaving the image (quit, close, browse) may proceed:
        clean, saved, or discarded."""
        if not self.anno_notable:
            return True   # clean, or only transient ruler measurements
        dialog = Gtk.Dialog(title="Unsaved annotations",
                            transient_for=self.window, modal=True)
        dialog.set_keep_above(True)  # stay over a fullscreen parent
        dialog.add_button("Cancel", Gtk.ResponseType.CANCEL)
        dialog.add_button("Discard", Gtk.ResponseType.REJECT)
        dialog.add_button("Save", Gtk.ResponseType.OK)
        dialog.set_default_response(Gtk.ResponseType.OK)
        label = Gtk.Label(label="Annotations are not saved (Ctrl+S).\n"
                                "Save them first?")
        label.set_justify(Gtk.Justification.LEFT)
        box = dialog.get_content_area()
        box.set_border_width(12)
        box.set_spacing(6)
        box.pack_start(label, True, True, 0)
        dialog.show_all()
        response = dialog.run()
        dialog.destroy()
        self.restore_focus()
        if response == Gtk.ResponseType.OK:
            self.save_annotations()
            return not self.anno_dirty  # a failed save keeps the window
        return response == Gtk.ResponseType.REJECT

    def command_key(self, event):
        """Key name for shortcut matching.  When a non-Latin layout
        owns the keyboard (e.g. a Hangul xkb group, or the OS IME on a
        remote client), the keyval is a jamo and "q"/"d"/... would go
        dead - so re-translate the hardware keycode against the
        keymap's groups and take the first Latin result.  Special keys
        (Escape, F1, arrows: no unicode) keep their name as is."""
        name = Gdk.keyval_name(event.keyval) or ""
        uni = Gdk.keyval_to_unicode(event.keyval)
        if not uni or uni < 0x80:
            return name  # ASCII or a special key: usable as is
        try:
            keymap = Gdk.Keymap.get_for_display(
                self.window.get_display())
            shift = event.state & Gdk.ModifierType.SHIFT_MASK
            for group in range(4):
                res = keymap.translate_keyboard_state(
                    event.hardware_keycode, shift, group)
                if res[0] and 0 < Gdk.keyval_to_unicode(res[1]) < 0x80:
                    return Gdk.keyval_name(res[1])
        except (AttributeError, TypeError):
            pass  # keymap API surprises: fall back to the raw name
        return name

    def on_key(self, widget, event):
        if event.state & Gdk.ModifierType.MOD1_MASK:
            return False  # Alt+letter: the menu bar's mnemonics
        return self.run_command(self.command_key(event), event.state)

    def run_command(self, key, state):
        """One dispatcher for the keyboard and the menu bar: key is a
        Gdk key name (already layout-corrected, see command_key), state
        the modifier mask.  True when the command was handled."""
        ctrl = state & Gdk.ModifierType.CONTROL_MASK
        shift = state & Gdk.ModifierType.SHIFT_MASK
        if self.browser_active:  # the thumbnail browser has its own keys
            if key in ("q", "Q"):
                self.request_quit()
            elif key in ("Escape", "b", "B"):
                if self.pixbuf is not None or self.animation is not None:
                    self.leave_browser()
            elif key == "BackSpace":
                parent = os.path.dirname(self.browser_folder or "")
                if parent and parent != self.browser_folder:
                    self.populate_browser(parent)
            elif key == "F1":
                self.show_about()
            elif key == "F11":
                self.toggle_fullscreen()
            elif key in ("o", "O") and ctrl:
                self.ask_open_file()  # Ctrl+O
            elif key in ("c", "C") and not ctrl:
                self.compare_selected()  # the picked images as layers
            else:
                return False  # arrows/Enter/typeahead: the icon view's
            return True
        if key in ("q", "Q"):
            self.request_quit()
        elif key in ("i", "I"):  # legend, note, level outline
            self.meta_visible = not self.meta_visible
            self.update_note_overlay()
            self.apply_legend_visibility()
            self.update_hint_overlay()
            self.update_mode_toast()
        elif key in ("question", "slash"):  # key strip, readouts, path
            self.help_visible = not self.help_visible
            self.apply_help_visibility()
            self.update_mode_toast()
        elif key == "Escape":  # leaves selection/tool modes; quitting is "q"
            if self.zoom_drag is not None:  # drop a right-drag zoom
                self.end_zoom_drag()
            elif self.valid_selection() is not None:
                if self.anno_edit_anchor is not None:
                    self.anno_edit_anchor = None   # resize -> move mode
                    self.anno_rev += 1
                else:
                    self.clear_selection()
                self.update_anno_overlay()
                self.update_mode_toast()
            elif self.ruler_active:
                self.set_ruler_active(False)
            elif self.anno_tool in ("path", "polygon") and self.anno_path:
                # drop the unfinished shape; the tool stays for a retry
                del self.anno_path[:]
                self.anno_start = self.anno_cursor = None
                self.anno_rev += 1
                self.update_anno_overlay()
            elif self.anno_tool is not None:
                self.set_anno_tool(None)
            elif self.layer_align:
                self.set_layer_align(False)
            # deliberately NOT a way back to the browser: an Esc reflex
            # with nothing left to cancel must never switch screens ("b")
        elif key in ("r", "R"):
            self.set_ruler_active(not self.ruler_active)
        elif key in ("b", "B"):
            if self.stack_mode:  # the folder holds the stack's levels
                self.show_toast("folder browsing is off in stack mode")
            else:
                self.enter_browser(select=self.path)
        elif key in ("d", "D"):
            self.ask_draw_shape()   # shape + style dialog starts the mode
        elif key in ("e", "E") and shift \
                and self.valid_selection() is not None:
            self.edit_selection_style()  # color/line/fill dialog
        elif key in ("e", "E") and self.valid_selection() is not None:
            self.edit_selection()   # resize anchors / the text dialog
        elif key in ("t", "T"):
            self.set_anno_tool(None if self.anno_tool == "text" else "text")
        elif key in ("n", "N"):
            self.ask_note()
        elif key in ("u", "U"):
            self.undo_annotation()
        elif key in ("y", "Y"):
            self.redo_annotation()
        elif key in ("c", "C") \
                and ctrl \
                and shift:
            self.copy_path_to_clipboard()  # Ctrl+Shift+C
        elif key in ("c", "C") \
                and ctrl:
            self.copy_view_to_clipboard()  # Ctrl+C
        elif key in ("s", "S") \
                and ctrl \
                and shift:
            self.save_view_as()      # Ctrl+Shift+S
        elif key in ("s", "S") \
                and ctrl:
            self.save_annotations()  # Ctrl+S
        elif key in ("o", "O") and ctrl:
            self.ask_open_file()     # Ctrl+O
        elif key in ("l", "L") and ctrl:
            self.ask_add_layers()    # Ctrl+L
        elif key in ("l", "L"):
            self.toggle_layer_panel()
        elif key in ("a", "A") and not ctrl:  # move the selected layer
            if self.layer_mode:
                self.set_layer_align(not self.layer_align)
            else:
                self.show_toast("no layers: Ctrl+L stacks images over"
                                " this one")
        elif key in ("x", "X") and not ctrl:  # where two layers differ
            if self.layer_mode:
                self.set_diff_mode(not self.diff_mode)
            else:
                self.show_toast("no layers: Ctrl+L stacks images over"
                                " this one")
        elif key in ("v", "V") and not ctrl:  # dots stay visible
            self.cycle_emphasis()
        elif key in ("g", "G") and not ctrl:  # to the next difference
            self.goto_difference(-1 if shift else 1)
        elif self.layer_mode and len(key) in (1, 4) \
                and key[-1] in "123456789" \
                and (len(key) == 1 or key.startswith("KP_")):
            self.toggle_numbered_layer(int(key[-1]))   # keypad too
        elif key in ("braceleft", "braceright"):
            if self.layer_mode:
                self.step_layer_opacity(1 if key == "braceright" else -1)
        elif key in ("s", "S"):      # plain s: cycle-select annotations
            self.cycle_selection(
                -1 if shift else 1)
        elif key in ("Delete", "KP_Delete", "BackSpace") \
                and self.valid_selection() is not None:
            self.delete_selection()
        elif key in ("Left", "Right", "Up", "Down",
                     "KP_Left", "KP_Right", "KP_Up", "KP_Down") \
                and self.valid_selection() is not None:
            # with a selection the arrows move it
            self.move_selection(
                key.endswith("Right") - key.endswith("Left"),
                key.endswith("Down") - key.endswith("Up"),
                bool(shift))
        elif key in ("Left", "Right", "Up", "Down",
                     "KP_Left", "KP_Right", "KP_Up", "KP_Down") \
                and self.layer_mode and not ctrl:
            # comparing: the arrows nudge the selected layer, move mode or
            # not (plain arrows have no other use: GTK binds only
            # Ctrl+arrows on the scrolled window, left to it here)
            self.nudge_layer(key.endswith("Right") - key.endswith("Left"),
                             key.endswith("Down") - key.endswith("Up"),
                             bool(shift))
        elif key in ("p", "P"):
            if self.stack_mode:  # the manifest is authoritative for stacks
                self.show_toast("PPU from stack manifest: %s px/%s"
                                % (self.trim_decimal(
                                    self.active_level()["ppu"], 4), self.unit))
            else:
                self.ask_ppu()
        elif key in ("plus", "equal", "KP_Add"):
            self.zoom_step(1)
        elif key in ("minus", "underscore", "KP_Subtract"):
            self.zoom_step(-1)
        elif key in ("0", "KP_0"):
            self.set_view_scale(self.active_level()["ppu"])
        elif key in ("f", "F"):
            self.fit_mode = True
            if self.level_index != 0:
                self.level_index = 0
                self.pixbuf = self.levels[0]["pixbuf"]
                self.rendered_size = None
            self.rescale()
        elif key in ("comma", "less"):
            self.browse_folder(-1)
        elif key in ("period", "greater"):
            self.browse_folder(1)
        elif key in ("bracketright", "bracketleft"):
            step = 1 if key == "bracketright" else -1
            if self.stack_mode:
                # jump to 100% of the neighbouring magnification level
                target = min(max(self.level_index + step, 0),
                             len(self.levels) - 1)
                self.set_view_scale(self.levels[target]["ppu"])
            elif self.layer_mode:  # the layer above / below
                self.select_layer(self.layer_active + step)
                layer = self.layers[self.layer_active]
                self.show_toast("layer %s: %s%s" % (
                    self.active_layer_text(),
                    os.path.basename(layer["path"]),
                    "" if layer["visible"] else "  (hidden)"))
        elif key in ("h", "H"):  # emphasize the drawn shapes
            self.anno_highlight = not self.anno_highlight
            if self.anno_highlight and not self.draw_visible:
                self.draw_visible = True  # highlighting hidden shapes
            self.update_view_overlays()
            self.show_toast("shape highlight %s"
                            % ("on" if self.anno_highlight else "off"))
        elif key in ("m", "M"):  # ruler points snap to the nearest edge
            self.snap_enabled = not self.snap_enabled
            self.update_mode_toast()
            self.refresh_snap_preview()  # react without waiting for motion
            self.show_toast("ruler edge snap %s"
                            % ("on" if self.snap_enabled else "off"))
        elif key in ("o", "O"):
            if self.stack_mode:
                self.hint_enabled = not self.hint_enabled
                self.update_hint_overlay()
        elif key == "Tab":  # every overlay: drawings, info and the toast
            visible = self.draw_visible or self.help_visible \
                or self.meta_visible or self.layer_panel_shown()
            if visible:  # hide them all, remembering which were up
                self.overlays_hidden = (self.draw_visible, self.meta_visible,
                                        self.help_visible,
                                        self.layer_panel_visible)
                state = (False, False, False, False)
            else:  # bring back what was up (the key strip stays off
                   # when "?" had it off), or everything
                state = self.overlays_hidden
                self.overlays_hidden = None
                if state is None or not (any(state[:3]) or (
                        self.layer_mode and state[3]
                        and not self.legend_lists_layers())):
                    state = (True, True, True, True)
            self.draw_visible, self.meta_visible, self.help_visible = \
                state[:3]
            if self.layer_mode:  # the layer panel goes along
                self.layer_panel_visible = state[3]
                self.apply_layer_panel_visibility()
            self.apply_help_visibility()
            self.apply_legend_visibility()
            self.update_view_overlays()
            self.update_mode_toast()
        elif key == "F1":
            self.show_about()
        elif key in ("Return", "KP_Enter") \
                and self.anno_tool in ("path", "polygon") \
                and self.anno_path:
            self.finish_path()  # commit with the points placed so far
        elif key in ("F11", "Return", "KP_Enter"):
            # Enter as well: remote/VNC clients often swallow F11.
            self.toggle_fullscreen()
        else:
            return False
        return True

    def on_scroll(self, widget, event):
        if not event.state & Gdk.ModifierType.CONTROL_MASK:
            return False  # plain wheel keeps panning the scrolled window
        direction = 0
        if event.direction == Gdk.ScrollDirection.UP:
            direction = 1
        elif event.direction == Gdk.ScrollDirection.DOWN:
            direction = -1
        elif event.direction == Gdk.ScrollDirection.SMOOTH:
            ok, _dx, dy = event.get_scroll_deltas()
            if ok and dy:
                direction = 1 if dy < 0 else -1
        if direction:
            self.zoom_step(direction)
        return True

    def tool_click(self, event):
        """True when the press/release places tool points.  Quartz (the
        mac dev environment) turns Ctrl+left-click into a button-3
        event; while measuring/drawing Ctrl is a modifier (direction
        lock), so such an event is a click, not a zoom drag."""
        return event.button == 1 or (
            event.button == 3
            and bool(event.state & Gdk.ModifierType.CONTROL_MASK)
            and (self.ruler_active or self.anno_tool is not None))

    def on_button_press(self, widget, event):
        if event.type == Gdk.EventType.DOUBLE_BUTTON_PRESS \
                and self.anno_tool in ("path", "polygon") \
                and self.anno_path and self.tool_click(event):
            # the pair's first click already placed this vertex
            self.finish_path()
            self.drag_origin = None  # swallow the pair's second release
            return True
        if event.type != Gdk.EventType.BUTTON_PRESS:
            return False
        if self.layer_align and event.button == 1 \
                and self.zoom_drag is None:
            # the move mode: the drag carries the selected layer
            self.layer_drag = (event.x_root, event.y_root,
                               self.layers[self.layer_active]["offset"])
            return True
        if not self.tool_click(event):
            if event.button == 3:
                return self.start_zoom_drag(event)
            return False
        # Dragging pans in BOTH modes; the ruler places its point on the
        # release of a motionless click, so measuring and panning coexist.
        # Root coordinates stay stable while the adjustments move underneath.
        self.drag_origin = (event.x_root, event.y_root,
                            self.scroll.get_hadjustment().get_value(),
                            self.scroll.get_vadjustment().get_value())
        self.drag_panned = False
        if not self.ruler_active:
            self.set_viewport_cursor("grabbing")
        return True

    def on_motion(self, widget, event):
        if self.zoom_drag is not None:
            self.zoom_end = self.event_to_view(event)
            self.update_zoom_box()
            return True
        if self.layer_drag is not None:
            # whole image pixels: the pointer's travel at the zoom shown
            x0, y0, (ox, oy) = self.layer_drag
            scale = self.scale_shown or 1.0
            self.move_layer_to(self.layer_active,
                               (ox + int(round((event.x_root - x0) / scale)),
                                oy + int(round((event.y_root - y0) / scale))))
            return True
        if self.drag_origin is not None:
            x0, y0, h0, v0 = self.drag_origin
            if not self.drag_panned and \
                    abs(event.x_root - x0) + abs(event.y_root - y0) \
                    > self.DRAG_SLOP:
                self.drag_panned = True  # crossed the click/drag threshold
                self.set_viewport_cursor("grabbing")
            if self.drag_panned:
                self.scroll.get_hadjustment().set_value(
                    h0 - (event.x_root - x0))
                self.scroll.get_vadjustment().set_value(
                    v0 - (event.y_root - y0))
            return True
        if self.ruler_active:
            if self.ruler_start is not None and self.ruler_end is None:
                point = self.event_to_world(event)
                if point is not None:
                    self.ruler_cursor = self.snap_ruler_end(point,
                                                            event.state)
                    self.update_ruler_overlay()
            elif self.ruler_start is None:
                self.update_snap_hover(event)
            return True
        if self.anno_tool is not None:
            if self.anno_tool != "text" and self.anno_start is not None:
                point = self.event_to_world(event)
                if point is not None:
                    self.anno_cursor = self.constrain_corner(point,
                                                             event.state)
                    self.update_anno_overlay()
            return True
        return False

    def on_leave(self, widget, event):
        if self.snap_hover is not None:
            self.snap_hover = None
            self.update_snap_marker()
        return False

    def on_button_release(self, widget, event):
        if event.button == 3 and self.zoom_drag is not None:
            self.finish_zoom_drag(self.event_to_view(event))
            return True
        if event.button == 1 and self.layer_drag is not None:
            self.layer_drag = None  # the layer stays where it was dropped
            return True
        if not self.tool_click(event) or self.drag_origin is None:
            return False
        self.drag_origin = None
        panned = self.drag_panned
        self.drag_panned = False
        if not self.ruler_active and self.anno_tool is None:
            self.set_viewport_cursor(None)
            return True
        self.set_viewport_cursor(self.tool_cursor())
        if panned:
            return True
        point = self.event_to_world(event)  # a click places a point
        if point is None:
            return True
        if self.ruler_active:
            if self.ruler_start is None:
                if self.edge_snap_allowed():
                    point = self.edge_snap_world(point) or point
                self.ruler_start = point           # start a new measurement
                self.ruler_end = self.ruler_cursor = None
                self.ruler_axis = self.ruler_dir = None   # re-pick fresh
                self.snap_hover = None
                self.update_snap_marker()
                self.update_ruler_overlay()
            else:
                # second click commits the measurement as an annotation:
                # it persists, undoes and saves like any drawn shape
                self.add_ruler_annotation(
                    self.ruler_start, self.snap_ruler_end(point,
                                                          event.state))
                self.anno_undo.append(("add", self.annotations[-1], None))
                del self.anno_redo[:]
                self.ruler_start = self.ruler_end = self.ruler_cursor = None
                self.ruler_axis = self.ruler_dir = None
                self.update_ruler_overlay()        # clear the live preview
                self.update_anno_overlay()
                self.update_dirty()
        elif self.anno_tool == "text":
            self.ask_annotation_text(point)
        elif self.anno_tool in ("path", "polygon"):
            if self.anno_path:  # Shift constrains against the last vertex
                point = self.constrain_corner(point, event.state)
            self.anno_path.append(point)
            self.anno_start = point    # constraint base and motion gate
            self.anno_cursor = None
            self.anno_rev += 1
            self.update_anno_overlay()
        elif self.anno_start is None:
            self.anno_start = point                # first corner
            self.anno_cursor = None
        else:
            anno = {"kind": self.anno_tool, "a": self.anno_start,
                    "b": self.constrain_corner(point, event.state),
                    "color": self.anno_color(),
                    "width": self.anno_line_width,
                    "dash": self.anno_line_dash}
            if self.anno_tool in ("box", "ellipse"):
                if self.anno_fill:
                    anno["fill"] = self.anno_fill_color
                    anno["fill_alpha"] = self.anno_fill_alpha
                if not self.anno_outline:
                    anno["outline"] = False
            if not self.anno_casing:
                anno["casing"] = False
            self.annotations.append(anno)
            self.anno_undo.append(("add", anno, None))
            del self.anno_redo[:]
            self.anno_rev += 1
            self.anno_start = self.anno_cursor = None
            self.update_anno_overlay()
            self.update_dirty()
        return True

    def event_to_view(self, event):
        """Pointer event -> viewport (overlay) coordinates."""
        _, org_x, org_y = self.view_window().get_origin()
        return (event.x_root - org_x, event.y_root - org_y)

    def start_zoom_drag(self, event):
        """Right button press: the start of a zoom box (finish_zoom_drag).
        Works in every mode, so a measurement or drawing in progress can
        zoom in on its next point."""
        if self.pixbuf is None or self.rendered_size is None \
                or self.drag_origin is not None \
                or self.view_window() is None:
            return True  # animations do not zoom; a pan is under way
        self.zoom_drag = self.zoom_end = self.event_to_view(event)
        self.set_viewport_cursor("crosshair")
        return True

    def update_zoom_box(self):
        """Rubber band of the right-drag, clipped to the view: solid while
        the drag zooms in (down-right), dashed while it zooms out."""
        (x0, y0), (x1, y1) = self.zoom_drag, self.zoom_end
        view = self.scroll.get_allocation()
        left = int(round(max(min(x0, x1), 0)))
        top = int(round(max(min(y0, y1), 0)))
        right = int(round(min(max(x0, x1), view.width - 1)))
        bottom = int(round(min(max(y0, y1), view.height - 1)))
        if abs(x1 - x0) + abs(y1 - y0) <= self.DRAG_SLOP \
                or right < left or bottom < top:
            self.zoom_box.hide()
            return
        w, h = right - left + 3, bottom - top + 3  # 1px casing margin
        buf = GdkPixbuf.Pixbuf.new(GdkPixbuf.Colorspace.RGB, True, 8, w, h)
        buf.fill(0x00000000)
        dash = 0 if (x1 - x0) + (y1 - y0) > 0 else 1
        corners = ((1, 1), (w - 2, 1), (w - 2, h - 2), (1, h - 2))
        edges = tuple(zip(corners, corners[1:] + corners[:1]))
        for a, b in edges:  # all casing first, as for drawn boxes
            self.stamp_segment(buf, a, b, self.ANNO_CASING, None, 1, dash)
        for a, b in edges:
            self.stamp_segment(buf, a, b, None, self.RULER_CORE, 1, dash)
        self.zoom_box.set_from_pixbuf(buf)
        self.zoom_box.set_margin_start(max(0, left - 1))
        self.zoom_box.set_margin_top(max(0, top - 1))
        self.zoom_box.show()

    def end_zoom_drag(self):
        self.zoom_drag = self.zoom_end = None
        self.zoom_box.hide()
        self.set_viewport_cursor(self.tool_cursor())

    def finish_zoom_drag(self, end):
        """Right button release.  Dragged down-right, the box is zoomed
        to fill the view; up-left, the whole view shrinks into the box
        (the reverse of zooming in with that box).  Above 100% both land
        on a ZOOM_LADDER rung.  The box center becomes the view center.
        A click without a drag does nothing."""
        (x0, y0), (x1, y1) = self.zoom_drag, end
        self.end_zoom_drag()
        dx, dy = x1 - x0, y1 - y0
        if abs(dx) + abs(dy) <= self.DRAG_SLOP or self.rendered_size is None:
            return
        hadj = self.scroll.get_hadjustment()
        vadj = self.scroll.get_vadjustment()
        fit = min(hadj.get_page_size() / max(abs(dx), 1.0),
                  vadj.get_page_size() / max(abs(dy), 1.0))
        origin = self.image_origin()
        off_x, off_y = self.scroll_offset()
        center = self.world_from_px(
            (((x0 + x1) / 2.0 + off_x - origin[0]) / self.scale_shown,
             ((y0 + y1) / 2.0 + off_y - origin[1]) / self.scale_shown))
        ppu = self.active_level()["ppu"]
        current = self.current_view_scale() / ppu
        target = current * (fit if dx + dy > 0 else 1.0 / fit)
        # Above 100% the rendering rounds down to a ZOOM_LADDER rung, which
        # keeps the whole box in view; a zoom in still climbs one rung.
        if current < target and 1 < target \
                and self.ladder_floor(target) <= current + 1e-6:
            target = self.ladder_above(current)
        self.set_view_scale(target * ppu, center)

    def tool_cursor(self):
        """Cursor for the active tool, or None for the default pointer."""
        if self.ruler_active:
            return "crosshair"
        if self.layer_align:
            return "move"
        return {"box": "cell", "ellipse": "cell", "line": "cell",
                "path": "cell", "polygon": "cell",
                "text": "text"}.get(self.anno_tool)

    def set_viewport_cursor(self, name):
        win = self.scroll.get_window()
        if win is None:
            return
        cursor = None
        if name:
            display = win.get_display()
            cursor = Gdk.Cursor.new_from_name(display, name)
            if cursor is None:  # theme without named cursors
                fallback = {"grabbing": Gdk.CursorType.FLEUR,
                            "move": Gdk.CursorType.FLEUR,
                            "crosshair": Gdk.CursorType.CROSSHAIR,
                            "cell": Gdk.CursorType.PLUS,
                            "text": Gdk.CursorType.XTERM}[name]
                cursor = Gdk.Cursor.new_for_display(display, fallback)
        win.set_cursor(cursor)

    def on_focus_in(self, widget, event):
        self.window.set_urgency_hint(False)
        return False

    def present(self):
        # show(), not show_all(): the image screen and the thumbnail
        # browser share the window and enter/leave_browser manage which
        # one is visible; show_all would un-hide the inactive screen too
        # (the window splits into image + browser halves).
        self.window.show()
        self.window.deiconify()
        self.window.present_with_time(Gtk.get_current_event_time() or
                                      Gdk.CURRENT_TIME)
        # If the window manager blocks focus stealing, at least flash the
        # taskbar entry.
        self.window.set_urgency_hint(True)

    # -- incoming requests from later invocations ---------------------------

    def on_incoming(self, source, condition):
        try:
            conn, _ = self.server_sock.accept()
        except OSError:
            return True
        conn.settimeout(2.0)
        try:
            data = b""
            while b"\n" not in data and len(data) < 65536:
                chunk = conn.recv(4096)
                if not chunk:
                    break
                data += chunk
            # only the line break goes: inline levels and layers send an
            # empty first field, and a full strip() would eat its tab and
            # take the first level=/layer= field for the path
            line = data.decode("utf-8", "replace").strip("\r\n")
            fields = line.split("\t")
            path = fields[0].strip()
            legend = ppu = unit = note = None
            legend_entries = None
            stack = False
            inline = []   # ppu=/center= after a level= bind to that level
            layers = []   # layer= compares bitmaps, capture= expands planes
            annos = []    # annotations to draw once the image is open
            options = {"styles": [], "order": []}
            bad = None
            for field in fields[1:]:
                key, _, value = field.partition("=")
                key, value = key.strip(), value.strip()
                if key == "legend":
                    legend = value or None
                elif key == "legendtext":
                    # a --json legend: the definition lines themselves,
                    # newline-escaped to fit one request field
                    legend_entries, error = parse_legend_text(
                        self.unescape_meta(value), "legend")
                    if error:
                        bad = error
                elif key == "level":
                    inline.append({"path": value, "ppu": None,
                                   "center": (0.0, 0.0)})
                elif key == "ppu":
                    try:
                        parsed = float(value)
                    except ValueError:
                        parsed = 0
                    if parsed <= 0:
                        bad = "ERR bad ppu: %s" % value
                    elif inline:
                        inline[-1]["ppu"] = parsed
                    else:
                        ppu = parsed
                elif key == "center":
                    if not inline:
                        bad = "ERR center without level"
                    else:
                        try:
                            x, y = [float(v) for v in value.split(",")]
                            inline[-1]["center"] = (x, y)
                        except ValueError:
                            bad = "ERR bad center: %s" % value
                elif key == "unit":
                    unit = value or None
                elif key == "capture":
                    layers.append({"path": value, "merge": True})
                elif key == "layer":
                    layers.append({"path": value, "opacity": None,
                                   "offset": None})
                elif key == "opacity":
                    try:
                        parsed = int(round(float(value)))
                    except ValueError:
                        parsed = -1
                    if not layers:
                        bad = "ERR opacity without layer"
                    elif not 0 <= parsed <= 100:
                        bad = "ERR bad opacity: %s" % value
                    else:
                        layers[-1]["opacity"] = parsed
                elif key == "offset":
                    try:
                        x, y = [int(v) for v in value.split(",")]
                    except ValueError:
                        x = y = None
                    if not layers:
                        bad = "ERR offset without layer"
                    elif x is None:
                        bad = "ERR bad offset: %s" % value
                    else:
                        layers[-1]["offset"] = (x, y)
                elif key in ("layerstyle", "layerorder"):
                    try:
                        if key == "layerstyle":
                            options["styles"].append(parse_layer_style(value))
                        else:
                            options["order"] = parse_layer_order(value)
                    except ValueError as exc:
                        bad = "ERR %s" % exc
                elif key == "stack":
                    stack = value not in ("", "0")
                elif key == "note":
                    note = self.unescape_meta(value)
                elif key in ("box", "ellipse", "line", "path", "polygon",
                             "ruler", "text"):
                    try:
                        annos.append(self.parse_anno_line(key, value))
                    except ValueError:
                        bad = "ERR bad %s: %s" % (key, value)
                # unknown keys are ignored for forward compatibility
            if b"\n" not in data and any(layer.get("merge") for layer in layers):
                bad = "ERR incomplete capture list"
            if bad:
                reply = bad
            elif any(layer.get("merge") for layer in layers) and (
                    len(layers) < 2 or legend or legend_entries or
                    not all(layer.get("merge") for layer in layers)):
                reply = "ERR expected two or more captures with their own legends"
            elif layers:
                reply = self.open_request(layers[0]["path"], legend, ppu,
                                          unit, annos=annos, note=note,
                                          legend_entries=legend_entries,
                                          layers=layers,
                                          layer_options=options)
            elif inline:
                reply = self.open_request(inline[0]["path"], legend, None,
                                          unit, True, inline, annos, note,
                                          legend_entries)
            elif path:
                reply = self.open_request(path, legend, ppu, unit, stack,
                                          annos=annos, note=note,
                                          legend_entries=legend_entries,
                                          layer_options=options)
            else:
                reply = "ERR empty request"
            try:
                conn.sendall(reply.encode("utf-8") + b"\n")
            except OSError:
                pass
            if reply == "OK":
                self.present()
        finally:
            conn.close()
        return True


# ---------------------------------------------------------------------------
# entry point
# ---------------------------------------------------------------------------

def usage(stream):
    stream.write(
        "usage: %s [-m] [-l LEGEND_FILE] [-p PPU] [-u UNIT] [DRAW...]\n"
        "                 [IMAGE_FILE|FOLDER]\n"
        "       %s [-l LEGEND_FILE] [-u UNIT] [DRAW...] -s STACK_FILE\n"
        "       %s [-l LEGEND_FILE] [-u UNIT] [DRAW...] --level IMG -p PPU\n"
        "                 [--center X,Y] [--level IMG -p PPU ...]\n"
        "       %s [-l LEGEND_FILE] [-p PPU] [-u UNIT] [DRAW...] -c\n"
        "                 IMAGE_FILE [--opacity PCT] [--offset X,Y]\n"
        "                 IMAGE_FILE [--opacity PCT] [--offset X,Y] ...\n"
        "                 [--composite OUT.png]\n"
        "       %s --merge-layers A.png B.png ... [--composite OUT.png]\n"
        "\n"
        "Opens IMAGE_FILE in a viewer window on $DISPLAY.  If a viewer is\n"
        "already running on that display, the image replaces the one in the\n"
        "existing window and this process exits immediately.  With a FOLDER\n"
        "(default: the current directory) a thumbnail browser of its\n"
        "images and subfolders opens instead.\n"
        "\n"
        "  -m, --multi               always open a new, independent window\n"
        "                            (any form above accepts it): no\n"
        "                            forwarding to a running viewer, and\n"
        "                            later runs without it still go to the\n"
        "                            primary instance, never to this window\n"
        "  -l, --legend LEGEND_FILE  show LEGEND_FILE right beside the\n"
        "                            image, bottom-aligned, never over it\n"
        "                            (the window widens for it; zoomed in,\n"
        "                            it keeps a column at the right).  An\n"
        "                            image file shows as-is (scaled down\n"
        "                            to fit) for this request only; any\n"
        "                            other file is a text legend definition\n"
        "                            drawn as swatch + label rows (wrapped\n"
        "                            into columns when long), one\n"
        "                            entry per line (\"#\" comments):\n"
        "                              box COLOR [STYLE] LABEL...\n"
        "                              line COLOR [STYLE] LABEL...\n"
        "                            COLOR as in the DRAW options; box\n"
        "                            STYLE: solid (default), none (outline\n"
        "                            only), hatch, cross, dots, a floe\n"
        "                            fill-pattern name (speckle, brick, ...)\n"
        "                            or pat:HEX64 (literal 16x16 fill);\n"
        "                            line STYLE: solid (default), dashed,\n"
        "                            dotted.\n"
        "                            A text legend joins the metadata like\n"
        "                            the drawn shapes: Ctrl+S embeds it\n"
        "                            (legend= lines), and a file opened\n"
        "                            without -l shows its embedded legend\n"
        "  -p, --ppu PPU             pixels per unit: the ruler converts\n"
        "                            distances with it (sticky per window);\n"
        "                            after --level it binds to that level\n"
        "  -u, --unit UNIT           unit name for the ruler (default: um)\n"
        "  -s, --stack STACK_FILE    multi-magnification set: one key=value\n"
        "                            per line (level=IMAGE, ppu=N per level,\n"
        "                            optional center=X,Y and unit=NAME);\n"
        "                            zooming in switches to sharper levels\n"
        "  --level IMAGE_FILE        add one stack level directly on the\n"
        "                            command line (no stack file needed)\n"
        "  --center X,Y              center offset in units of the last\n"
        "                            --level, for misaligned captures\n"
        "  -c, --compare             stack the IMAGE_FILEs (two or more) as\n"
        "                            layers of one view to compare them,\n"
        "                            the first at the bottom: the base,\n"
        "                            whose annotations, PPU and metadata\n"
        "                            are the ones shown (-l, -p, DRAW and\n"
        "                            Ctrl+S apply to it).  Layers center\n"
        "                            on the base; a larger canvas holds\n"
        "                            whatever sticks out\n"
        "  --opacity PCT             opacity 0-100 of the IMAGE_FILE right\n"
        "                            before it (default: an even blend -\n"
        "                            100, 50, 33, 25 ... from the bottom)\n"
        "  --offset X,Y              shift the IMAGE_FILE right before it\n"
        "                            by whole pixels off the centered spot\n"
        "                            (x right, y down)\n"
        "  --merge-layers            stack floe2 --layer-pngs captures at\n"
        "                            100%%, first on bottom, with all legend\n"
        "                            switches in input order. Use the same\n"
        "                            --bbox and --px. With --composite,\n"
        "                            give a new name for the PNG and its\n"
        "                            .layers folder (no window needed)\n"
        "  --layer-style N=COLOR|PX[,...]\n"
        "                            for a floe2 --layer-pngs capture (the\n"
        "                            main PNG with its .layers folder and\n"
        "                            legend; ignored for anything else):\n"
        "                            color and emphasis of the layer at the\n"
        "                            N-th legend entry, counted 1, 2, 3 ...\n"
        "                            from the top.  COLOR: original,\n"
        "                            brighter, white, red, orange, yellow,\n"
        "                            green, sky, pink or #RRGGBB.  PX: 1-3\n"
        "                            keeps every dot at least that large on\n"
        "                            screen when zoomed out, 0 does not.\n"
        "                            May be repeated:\n"
        "                              --layer-style 3=brighter,2\n"
        "  --layer-order N,N,...     restack such a capture: the layers of\n"
        "                            these legend entries go on top, the\n"
        "                            last one topmost, over the others in\n"
        "                            their own order.  Both options skip\n"
        "                            numbers the legend does not have, work\n"
        "                            with --merge-layers too, and stay for\n"
        "                            the captures browsed with ,/.\n"
        "  --composite OUT.png       with -c: write the blend of the layers\n"
        "                            to OUT.png and exit, no window (no X\n"
        "                            display needed) - what Layers > Save\n"
        "                            Composite saves: full resolution, the\n"
        "                            base's annotations, PPU, note and text\n"
        "                            legend (plus -p/-u/--note/-l/DRAW)\n"
        "                            embedded at their spots on it.  To\n"
        "                            draw them into the pixels, run\n"
        "                            fe_embed.py --export on the result\n"
        "\n"
        "DRAW options add annotations onto the opened image, on top of\n"
        "its saved ones; they behave like hand-drawn shapes (select,\n"
        "undo, ...) and stay unsaved until Ctrl+S.  Each may be repeated.\n"
        "Coordinates are image pixels with the origin at the image\n"
        "CENTER, x right / y down (stacks: world units, like the\n"
        "ruler).  COLOR is a palette name (%s)\n"
        "or #RRGGBB; 0 = no outline (needs FILL).  FILL is a color\n"
        "(35%% interior opacity), or #RRGGBBAA with AA = the interior\n"
        "alpha, 00-FF (59 = 35%%, FF = opaque; default no fill).\n"
        "A polygon FILL may add :PATTERN (a floe fill name - speckle,\n"
        "brick, ... - or pat:HEX64): the interior paints as opaque\n"
        "pattern pixels instead of a translucent wash.\n"
        "WIDTH is the stroke width 1-8, DASH is solid, dashed or dotted.\n"
        "\n"
        "  --box X1,Y1,X2,Y2[,COLOR[,FILL[,WIDTH[,DASH]]]]\n"
        "  --ellipse X1,Y1,X2,Y2[,COLOR[,FILL[,WIDTH[,DASH]]]]\n"
        "  --line X1,Y1,X2,Y2[,COLOR[,WIDTH[,DASH]]]\n"
        "  --path X1,Y1,X2,Y2[,X3,Y3...][,COLOR[,WIDTH[,DASH]]]\n"
        "                            connected line segments through\n"
        "                            every X,Y in order (2+ points)\n"
        "  --polygon X1,Y1,X2,Y2,X3,Y3[,X4,Y4...][,COLOR[,FILL[,WIDTH\n"
        "                            [,DASH]]]]\n"
        "                            closed shape through every X,Y in\n"
        "                            order (3+ points), filled like a\n"
        "                            box (COLOR 0 = no outline)\n"
        "  --ruler X1,Y1,X2,Y2       finished ruler measurement (uses\n"
        "                            the PPU/unit in effect)\n"
        "  --text X,Y[,STYLE...],TEXT\n"
        "                            note at X,Y; STYLE fields are\n"
        "                            size=6-96, color=COLOR and\n"
        "                            bg=0|COLOR|#RRGGBBAA (else 16pt,\n"
        "                            default colors).  TEXT runs to the\n"
        "                            end (commas allowed; text= starts\n"
        "                            it explicitly, a literal \\n breaks\n"
        "                            the line)\n"
        "  --note TEXT               one note for the whole image, no\n"
        "                            position or style (the \"n\" key):\n"
        "                            replaces the saved note on screen,\n"
        "                            unsaved until Ctrl+S; a literal \\n\n"
        "                            breaks the line\n"
        "  --json FILE               annotations from a JSON array of\n"
        "                            objects (\"-\" = stdin), the same\n"
        "                            format fe_embed.py takes; added in\n"
        "                            option order like the DRAW options.\n"
        "                            An object {ppu, unit, note, legend,\n"
        "                            annotations} also carries the\n"
        "                            metadata (explicit -p/-u/--note/-l\n"
        "                            win over the document's values);\n"
        "                            legend is an array of the definition\n"
        "                            lines -l takes\n"
        "\n"
        "keys: +/- zoom (whole multiples above 100%%), 0 actual size,\n"
        "      f fit, Enter/F11 fullscreen,\n"
        "      ,/. next/prev image in the folder,\n"
        "      b thumbnail browser: one folder's subfolders and images\n"
        "        (Enter opens, BackSpace goes up, Esc returns),\n"
        "      Ctrl+wheel zoom, drag to pan, right-drag zoom box\n"
        "        (down-right zooms into the box, up-left out),\n"
        "      o next-level outline,\n"
        "      i legend, note and level outline on/off,\n"
        "      ? key help strip, zoom/size readout (bottom-left) and\n"
        "        file path (bottom-right) on/off (off at start),\n"
        "      Tab hides all overlays (drawings, info and readouts),\n"
        "        again brings back the ones that were up,\n"
        "      [/] stack level, p set PPU,\n"
        "      r ruler (Shift = free angle, Esc ends),\n"
        "      m edge snap for the ruler (off by default): the points\n"
        "        snap to the nearest image edge - a crosshair previews\n"
        "        the first point, the end snaps only along the\n"
        "        measuring direction,\n"
        "      d draw shapes: a dialog picks box/ellipse/line/path/\n"
        "        polygon and the style - outline (use, color), stroke\n"
        "        width (1-8 px) and type (solid/dashed/dotted) for\n"
        "        lines and outlines alike, the black halo around\n"
        "        strokes (on/off) and the box/ellipse/polygon fill\n"
        "        (use, color, opacity 1-100%%); one of outline/fill\n"
        "        always stays on and texts style themselves; Shift\n"
        "        while clicking = square/circle/45-degree line; a path\n"
        "        or polygon adds a vertex per click and double-click/\n"
        "        Enter finishes it (Esc drops it),\n"
        "      t text,\n"
        "      n note: one free text per image, no position or style,\n"
        "        shown at the top-left with the info overlays and\n"
        "        saved with the annotations (empty text removes it),\n"
        "      h highlight the drawn shapes on/off: thicker strokes\n"
        "        under a neon-green halo, to spot them on a busy\n"
        "        image (texts and rulers stay as they are),\n"
        "      s select annotations, newest first (Shift+s backwards):\n"
        "        arrows move the selection (Shift = 10 px steps),\n"
        "        e edits it - shapes cycle a resize corner/endpoint\n"
        "          that the arrows then drag, texts reopen their\n"
        "          input dialog prefilled,\n"
        "        Delete/BackSpace removes it, Esc deselects,\n"
        "      u/y undo/redo annotations (u also deletes, newest first),\n"
        "      Ctrl+C copy the view as shown (drawings, note, legend; not\n"
        "        the key strip, readouts or layer panel) to the clipboard,\n"
        "      Ctrl+Shift+S save that view as a PNG file instead,\n"
        "      Ctrl+Shift+C copy the image file path as text (stacks:\n"
        "             the level shown, layers: the selected one),\n"
        "      Ctrl+L stack more images over the view as layers (in the\n"
        "             thumbnail browser: Ctrl+click several, then c),\n"
        "        then: l layer panel on/off (a row per layer - on/off\n"
        "          box, name to select it, opacity slider - and buttons\n"
        "          to move, center or remove the selected layer, add\n"
        "          more, copy or save the view and save the composite),\n"
        "          open a floe2 --layer-pngs capture as OUT.png with\n"
        "          OUT.png.layers beside it. In a linked legend, click a\n"
        "          swatch or label in place of the panel to toggle a layer,\n"
        "          1-9 layer on/off, [/] select the layer below/above,\n"
        "          {/} its opacity -/+10%%, arrows move it by 1 px\n"
        "          (Shift: 10 px), a move mode: drag it with the\n"
        "          mouse (Esc ends), x diff: tint the pixels where the\n"
        "          base and the selected layer differ and box each\n"
        "          cluster of them (their own pixels where they sit\n"
        "          now, opacity and on/off aside; the panel sets a\n"
        "          tolerance), g/G go to the next/previous one,\n"
        "      Ctrl+S save the annotations, PPU and legend (no autosave):\n"
        "             embedded into a PNG image itself, to a .fe\n"
        "             sidecar file for other formats; browsing to\n"
        "             another image with unsaved changes asks first,\n"
        "      F1 About,\n"
        "      q quit - with unsaved annotations (the title shows\n"
        "        *name) a dialog asks to save/discard/cancel first\n"
        % (APP, APP, APP, APP, APP,
           "/".join(name for name, _ in Viewer.PALETTE)))


def parse_args(args):
    """Returns (path, legend, ppu, unit, is_stack, levels, annos, note,
    legend_entries, layer_options, multi, layers, composite) or an exit
    code.

    path is None when inline levels are given; is_stack marks a manifest.
    layers (-c) lists {path, opacity, offset} bottom first, path = the
    first one's; else None.  composite is the --composite output file.
    """
    legend = ppu = unit = stack_file = note = composite = None
    json_ppu = json_unit = json_note = json_legend = None
    multi = compare = merge = False
    levels = []
    annos = []
    paths = []
    specs = []    # per positional image: --opacity/--offset bind to it
    # --layer-style/--layer-order, parsed and as text for a forward
    options = {"styles": [], "order": [], "text": []}
    i = 0
    while i < len(args):
        arg = args[i]
        took_value = None
        if arg in ("-h", "--help"):
            usage(sys.stdout)
            return 0
        elif arg in ("-m", "--multi"):
            multi = True
        elif arg in ("-c", "--compare"):
            compare = True
        elif arg == "--merge-layers":
            merge = True
        elif arg in ("-l", "--legend", "-p", "--ppu", "-u", "--unit",
                     "-s", "--stack", "--level", "--center",
                     "--box", "--ellipse", "--line", "--path", "--polygon",
                     "--ruler", "--text", "--note", "--json",
                     "--opacity", "--offset", "--composite",
                     "--layer-style", "--layer-order"):
            i += 1
            if i == len(args):
                sys.stderr.write("%s: %s requires an argument\n" % (APP, arg))
                return 2
            took_value = args[i]
        elif arg.startswith(("--legend=", "--ppu=", "--unit=", "--stack=",
                             "--level=", "--center=", "--box=",
                             "--ellipse=", "--line=", "--path=",
                             "--polygon=", "--ruler=", "--text=",
                             "--note=", "--json=", "--opacity=",
                             "--offset=", "--composite=",
                             "--layer-style=", "--layer-order=")):
            arg, took_value = arg.split("=", 1)
        elif arg.startswith("-") and arg != "-":
            sys.stderr.write("%s: unknown option: %s\n" % (APP, arg))
            usage(sys.stderr)
            return 2
        else:
            paths.append(arg)
            specs.append({"path": arg, "opacity": None, "offset": None})
        if took_value is not None:
            if arg in ("--opacity", "--offset") and not specs:
                sys.stderr.write("%s: %s before any image\n" % (APP, arg))
                return 2
            if arg == "--opacity":
                try:
                    value = float(took_value)
                except ValueError:
                    value = -1
                if not 0 <= value <= 100:
                    sys.stderr.write("%s: --opacity expects 0-100, got: %s\n"
                                     % (APP, took_value))
                    return 2
                specs[-1]["opacity"] = int(round(value))
            elif arg == "--offset":
                try:
                    x, y = [int(v) for v in took_value.split(",")]
                except ValueError:
                    sys.stderr.write("%s: --offset expects X,Y in whole "
                                     "pixels, got: %s\n" % (APP, took_value))
                    return 2
                specs[-1]["offset"] = (x, y)
            elif arg in ("--layer-style", "--layer-order"):
                try:
                    if arg == "--layer-style":
                        options["styles"].append(
                            parse_layer_style(took_value))
                        options["text"].append(("layerstyle", took_value))
                    else:
                        options["order"] = parse_layer_order(took_value)
                        options["text"].append(("layerorder", took_value))
                except ValueError as exc:
                    sys.stderr.write("%s: %s: %s\n" % (APP, arg, exc))
                    return 2
            elif arg == "--composite":
                if not took_value.lower().endswith(".png"):
                    sys.stderr.write("%s: --composite writes a PNG: give a "
                                     ".png name, got: %s\n"
                                     % (APP, took_value))
                    return 2
                composite = took_value
            elif arg in ("-l", "--legend"):
                legend = took_value
            elif arg in ("-p", "--ppu"):
                try:
                    value = float(took_value)
                except ValueError:
                    value = 0
                if value <= 0:
                    sys.stderr.write("%s: --ppu expects a number > 0, "
                                     "got: %s\n" % (APP, took_value))
                    return 2
                if levels:
                    levels[-1]["ppu"] = value
                else:
                    ppu = value
            elif arg in ("-u", "--unit"):
                unit = took_value
            elif arg == "--level":
                levels.append({"path": took_value, "ppu": None,
                               "center": (0.0, 0.0)})
            elif arg == "--center":
                if not levels:
                    sys.stderr.write("%s: --center before any --level\n"
                                     % APP)
                    return 2
                try:
                    x, y = [float(v) for v in took_value.split(",")]
                except ValueError:
                    sys.stderr.write("%s: --center expects X,Y, got: %s\n"
                                     % (APP, took_value))
                    return 2
                levels[-1]["center"] = (x, y)
            elif arg in ("--box", "--ellipse", "--line", "--path",
                         "--polygon", "--ruler", "--text"):
                try:
                    annos.append(Viewer.parse_anno_option(arg[2:],
                                                          took_value))
                except ValueError as exc:
                    sys.stderr.write("%s: %s: %s\n" % (APP, arg, exc))
                    return 2
            elif arg == "--note":
                # literal \n breaks the line; tabs would break the
                # request protocol
                note = Viewer.unescape_meta(took_value).replace("\t", " ")
                if not note.strip():
                    sys.stderr.write("%s: --note expects a text\n" % APP)
                    return 2
            elif arg == "--json":
                try:
                    if took_value == "-":
                        data = json.loads(read_stdin())
                    else:
                        with open(took_value, "r",
                                  encoding="utf-8") as handle:
                            data = json.load(handle)
                    extra, doc_ppu, doc_unit, doc_note, doc_legend = \
                        Viewer.parse_json_document(data)
                    annos.extend(extra)
                    json_ppu = doc_ppu if doc_ppu is not None else json_ppu
                    json_unit = doc_unit or json_unit
                    json_note = doc_note or json_note
                    json_legend = doc_legend or json_legend
                except (OSError, ValueError) as exc:
                    sys.stderr.write("%s: --json %s: %s\n"
                                     % (APP, took_value, exc))
                    return 2
            else:
                stack_file = took_value
        i += 1
    # explicit command-line options win over the JSON document's values
    # (a json ppu never binds to --level lists: those are per-level)
    if ppu is None and json_ppu is not None and not levels:
        ppu = json_ppu
    if unit is None and json_unit is not None:
        unit = json_unit
    if note is None and json_note is not None:
        note = json_note.replace("\t", " ")  # request protocol safety
    if merge:
        if len(paths) < 2 or stack_file is not None or levels:
            sys.stderr.write("%s: --merge-layers needs two or more main "
                             "PNGs from floe2 --layer-pngs\n" % APP)
            return 2
        if legend is not None or json_legend is not None or any(
                spec["opacity"] is not None or spec["offset"] is not None
                for spec in specs):
            sys.stderr.write("%s: --merge-layers uses the captures' legends, "
                             "100%% opacity and no offsets\n" % APP)
            return 2
        for spec in specs:
            spec["merge"] = True
    if compare or merge:
        if stack_file is not None or levels:
            sys.stderr.write("%s: -c compares plain images; it does not "
                             "combine with -s/--level\n" % APP)
            return 2
        if len(paths) < 2:
            sys.stderr.write("%s: -c needs two or more images\n" % APP)
            return 2
        return (paths[0], legend, ppu, unit, False, None, annos, note,
                json_legend, options, multi, specs, composite)
    if composite is not None or any(
            spec["opacity"] is not None or spec["offset"] is not None
            for spec in specs):
        sys.stderr.write("%s: --opacity/--offset/--composite need -c "
                         "(--compare)\n" % APP)
        return 2
    sources = (1 if paths else 0) + (1 if stack_file else 0) \
        + (1 if levels else 0)
    if sources > 1 or len(paths) > 1:
        usage(sys.stderr)
        return 2
    if sources == 0:  # no input: browse the current folder's images
        paths = ["."]
    if levels:
        if ppu is not None:
            sys.stderr.write("%s: --ppu before the first --level is "
                             "ambiguous\n" % APP)
            return 2
        for meta in levels:
            if meta["ppu"] is None:
                sys.stderr.write("%s: --level %s needs a --ppu\n"
                                 % (APP, meta["path"]))
                return 2
        return (None, legend, None, unit, False, levels, annos, note,
                json_legend, options, multi, None, None)
    if stack_file is not None:
        return (stack_file, legend, ppu, unit, True, None, annos, note,
                json_legend, options, multi, None, None)
    return (paths[0], legend, ppu, unit, False, None, annos, note,
            json_legend, options, multi, None, None)


def main(argv):
    if ASCII_ONLY and sys.stderr:  # names in messages as they were typed
        sys.stderr = io.TextIOWrapper(sys.stderr.buffer, "utf-8",
                                      "surrogateescape", line_buffering=True)
    parsed = parse_args(argv[1:])
    if isinstance(parsed, int):
        return parsed
    path, legend, ppu, unit, stack, levels, annos, note, legend_entries, \
        layer_options, multi, layers, composite = parsed

    if layers is not None:
        for spec in layers:
            spec["path"] = os.path.abspath(spec["path"])
            if not os.path.isfile(spec["path"]):
                sys.stderr.write("%s: no such file: %s\n"
                                 % (APP, spec["path"]))
                return 1
        path = layers[0]["path"]
    elif levels is not None:
        for meta in levels:
            meta["path"] = os.path.abspath(meta["path"])
            if not os.path.isfile(meta["path"]):
                sys.stderr.write("%s: no such file: %s\n"
                                 % (APP, meta["path"]))
                return 1
    else:
        path = os.path.abspath(path)
        if stack:
            if not os.path.isfile(path):
                sys.stderr.write("%s: no such file: %s\n" % (APP, path))
                return 1
        elif not os.path.isfile(path) and not os.path.isdir(path):
            sys.stderr.write("%s: no such file or folder: %s\n"
                             % (APP, path))
            return 1
        if (annos or note or legend_entries) and os.path.isdir(path):
            sys.stderr.write("%s: annotations need an image, not a "
                             "folder: %s\n" % (APP, path))
            return 2
    if legend is not None:
        legend = os.path.abspath(legend)
        if not os.path.isfile(legend):
            sys.stderr.write("%s: no such file: %s\n" % (APP, legend))
            return 1

    if composite is not None:  # write the file and exit: no window
        composite = os.path.abspath(composite)
        names = [composite, legend or ""] + [spec["path"] for spec in layers]
        if any(char > "\x7f" for char in "".join(argv[1:] + names)):
            restart_in_utf8()
        for spec in layers:
            if os.path.exists(composite) \
                    and os.path.samefile(composite, spec["path"]):
                sys.stderr.write("%s: --composite would overwrite an input "
                                 "image: %s\n" % (APP, composite))
                return 2
        import_pixbuf()
        return export_composite(layers, composite, ppu, unit, note, legend,
                                legend_entries, annos, layer_options)

    display = os.environ.get("DISPLAY")
    if not display:
        sys.stderr.write("%s: DISPLAY is not set\n" % APP)
        return 1

    server = None
    if not multi:  # --multi: independent window, no instance socket at all
        addr = socket_address(display)
        # inline levels and layers travel as fields of their own
        fields = [path if levels is None and layers is None else ""]
        if legend is not None:
            fields.append("legend=%s" % legend)
        if legend_entries:
            fields.append("legendtext=%s" % Viewer.escape_meta(
                "\n".join(serialize_legend_entry(entry)
                          for entry in legend_entries)))
        if ppu is not None:
            fields.append("ppu=%.10g" % ppu)
        if unit is not None:
            fields.append("unit=%s" % unit)
        if stack:
            fields.append("stack=1")
        if levels is not None:
            for meta in levels:
                fields.append("level=%s" % meta["path"])
                fields.append("ppu=%.10g" % meta["ppu"])
                if meta["center"] != (0.0, 0.0):
                    fields.append("center=%.10g,%.10g" % meta["center"])
        if layers is not None:
            for spec in layers:
                if spec.get("merge"):
                    fields.append("capture=%s" % spec["path"])
                    continue
                fields.append("layer=%s" % spec["path"])
                if spec["opacity"] is not None:
                    fields.append("opacity=%d" % spec["opacity"])
                if spec["offset"] is not None:
                    fields.append("offset=%d,%d" % spec["offset"])
        fields.extend("%s=%s" % (key, " ".join(text.split()))
                      for key, text in layer_options["text"])
        # annotations travel as the same key=value lines Ctrl+S would write
        fields.extend(Viewer.serialize_anno(anno) for anno in annos)
        if note is not None:
            fields.append("note=%s" % Viewer.escape_meta(note))
        request = "\t".join(fields)
        if layers and layers[0].get("merge") and (
                len(request.encode("utf-8", "surrogateescape")) >= 65536 or
                any(c in spec["path"] for spec in layers for c in "\t\r\n")):
            sys.stderr.write("%s: cannot forward this capture list; "
                             "use --multi to open a new window\n" % APP)
            return 2
        for _ in range(5):
            code = try_forward(addr, request)
            if code is not None:
                return code
            restart_in_utf8()
            server = try_bind(addr)
            if server is not None:
                break
            time.sleep(0.2)
        if server is None:
            sys.stderr.write("%s: could not create or reach the instance "
                             "socket\n" % APP)
            return 1

        if not addr.startswith("\0"):
            import atexit
            atexit.register(lambda: os.path.exists(addr) and os.unlink(addr))

    if multi:
        restart_in_utf8()
    import_gtk()
    Viewer(server, path if levels is None else levels[0]["path"],
           legend, ppu, unit, stack, levels, annos, note, legend_entries,
           layers, layer_options)
    Gtk.main()
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
