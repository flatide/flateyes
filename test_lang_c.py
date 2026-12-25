"""Headless checks of Korean names under LANG=C, which python before 3.7
takes for ASCII. Run with python3 -m unittest."""

import ast
import io
import locale
import os
import socket
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest.mock import Mock, patch

import flateyes as fe


class Restarted(Exception):
    pass


def escaped(text):
    """TEXT as python 3.6 decodes it from the command line under LANG=C."""
    return text.encode("utf-8").decode("ascii", "surrogateescape")


class LangCTest(unittest.TestCase):
    def restart(self, env, missing=(), ascii_only=True, python=sys.executable):
        """What restart_in_utf8() would run on a host without the MISSING
        locales, and what it says."""
        def setlocale(category, name):
            if name in missing:
                raise locale.Error("unsupported locale setting")
            return name

        def readlink(path, *args, **kwargs):
            if path == "/proc/self/exe":
                return os.path.realpath(real)
            return follow(path, *args, **kwargs)

        real, follow = sys.executable, os.readlink
        with patch.object(fe, "ASCII_ONLY", ascii_only), \
                patch.dict(os.environ, env, clear=True), \
                patch.object(locale, "setlocale", setlocale), \
                patch.object(os, "readlink", readlink), \
                patch.object(sys, "executable", python), \
                patch.object(sys, "argv", ["flateyes.py", "a.png"]), \
                patch.object(subprocess, "_args_from_interpreter_flags",
                             lambda: ["-E", "-s"]), \
                patch.object(sys, "stderr", io.StringIO()) as said, \
                patch.object(os, "execve", side_effect=Restarted) as run:
            try:
                fe.restart_in_utf8()
            except Restarted:
                pass
        return run.call_args and run.call_args[0], said.getvalue()

    def test_restart_changes_the_locale_and_nothing_else(self):
        (python, command, env), said = self.restart({
            "LC_ALL": "C", "LC_TIME": "xx_XX", "LANG": "ko_KR.UTF-8",
            "DISPLAY": ":1"})
        self.assertEqual(python, sys.executable)
        self.assertEqual(command, [sys.executable, "-E", "-s",
                                   "flateyes.py", "a.png"])
        # any locale the host lacks would leave the arguments in ASCII
        self.assertEqual(env, {"LANG": "C", "LC_CTYPE": "en_US.UTF-8",
                               "DISPLAY": ":1", "FLATEYES_RESTARTED": "1"})
        self.assertEqual(said, "")

    def test_restart_takes_the_first_locale_there_is(self):
        run, _ = self.restart({}, missing=["en_US.UTF-8"])
        self.assertEqual(run[2]["LC_CTYPE"], "C.UTF-8")
        run, _ = self.restart({}, missing=["en_US.UTF-8", "C.UTF-8"])
        self.assertEqual(run[2]["LC_CTYPE"], "ko_KR.UTF-8")
        run, said = self.restart({}, missing=["en_US.UTF-8", "C.UTF-8",
                                              "ko_KR.UTF-8"])
        self.assertIsNone(run)
        self.assertIn("UTF-8 locale", said)

    def test_restart_runs_the_same_python_whatever_its_argv0(self):
        # "exec -a flateyes python3 ...": sys.executable is the launcher
        run, _ = self.restart({}, python="/usr/local/bin/flateyes")
        self.assertEqual(run[0], os.path.realpath(sys.executable))
        run, _ = self.restart({}, python="")
        self.assertEqual(run[0], os.path.realpath(sys.executable))

    def test_no_restart_twice_or_without_need(self):
        self.assertEqual(self.restart({"FLATEYES_RESTARTED": "1"}), (None, ""))
        self.assertEqual(self.restart({}, ascii_only=False), (None, ""))

    def test_forward_sends_the_bytes_that_were_typed(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        address = os.path.join(temp.name, "s")
        server = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        self.addCleanup(server.close)
        server.bind(address)
        server.listen(1)
        got = []

        def serve():
            conn, _ = server.accept()
            got.append(conn.recv(4096))
            conn.sendall(b"OK\n")
            conn.close()
        thread = threading.Thread(target=serve)
        thread.start()
        # the note from a --json file is proper text already
        code = fe.try_forward(address, escaped("/폴더/칩.png") + "\tnote=확인")
        thread.join()
        self.assertEqual(code, 0)
        self.assertEqual(got, ["/폴더/칩.png\tnote=확인\n".encode("utf-8")])

    def read_stdin(self, ascii_only, data):
        """What read_stdin() makes of DATA and what it leaves to read."""
        out = subprocess.run(
            [sys.executable, "-c",
             "import os, flateyes as fe\n"
             "fe.ASCII_ONLY = %r\n"
             "try:\n"
             "    text = fe.read_stdin()\n"
             "except ValueError:\n"
             "    text = 'no text'\n"
             "print(ascii((text, os.read(0, 99))))" % ascii_only],
            input=data, stdout=subprocess.PIPE, check=True,
            env=dict(os.environ, PYTHONIOENCODING="utf-8:surrogateescape"),
            cwd=os.path.dirname(os.path.abspath(fe.__file__)))
        return ast.literal_eval(out.stdout.decode("ascii"))

    def test_stdin_can_be_read_again_after_a_restart(self):
        text = '{"note": "조도 확인"}'
        data = text.encode("utf-8")
        self.assertEqual(self.read_stdin(True, data), (text, data))
        self.assertEqual(self.read_stdin(False, data), (text, b""))
        for ascii_only in (True, False):
            self.assertEqual(self.read_stdin(ascii_only, b"\xc7\xd1")[0],
                             "no text")

    def test_messages_show_names_as_they_were_typed(self):
        out = subprocess.run(
            [sys.executable, "-c",
             "import flateyes as fe\n"
             "fe.ASCII_ONLY = True\n"
             "fe.main(['flateyes', %a])" % escaped("없는 칩.png")],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            env=dict(os.environ, DISPLAY=":1", PYTHONIOENCODING="ascii"),
            cwd=os.path.dirname(os.path.abspath(fe.__file__)))
        self.assertIn("없는 칩.png\n".encode("utf-8"), out.stderr)

    def run_main(self, args, forwarded, folder="folder"):
        """The steps of main() up to the restart, run in FOLDER."""
        steps = []
        folder, korean, *args = [os.fsdecode(text.encode("utf-8"))
                                 for text in [folder, "칩.png"] + args]

        def step(name, result=None, stop=False):
            def call(*args, **kwargs):
                steps.append(name)
                if stop:
                    raise Restarted
                return result
            return call
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.addCleanup(os.chdir, os.getcwd())
        os.mkdir(os.path.join(temp.name, folder))
        os.chdir(os.path.join(temp.name, folder))
        for name in ("a.png", "b.png", korean):
            open(name, "wb").close()
        with patch.dict(os.environ, {"DISPLAY": ":1"}), patch.multiple(
                fe, try_forward=step("forward", forwarded),
                try_bind=step("bind", Mock()), import_gtk=step("gtk"),
                import_pixbuf=step("pixbuf"),
                export_composite=step("export", 0),
                restart_in_utf8=step("restart", stop=True)):
            try:
                fe.main(["flateyes"] + args)
            except Restarted:
                pass
        return steps

    def test_only_a_window_or_a_korean_composite_restarts(self):
        # forwarding is the fast path: no second start of python
        self.assertEqual(self.run_main(["칩.png"], 0), ["forward"])
        # before the socket is taken, before GTK sees any argument
        self.assertEqual(self.run_main(["a.png"], None),
                         ["forward", "restart"])
        self.assertEqual(self.run_main(["-m", "a.png"], None), ["restart"])
        blend = ["-c", "a.png", "b.png", "--composite", "c.png"]
        self.assertEqual(self.run_main(blend, None), ["pixbuf", "export"])
        self.assertEqual(self.run_main(blend, None, "폴더"), ["restart"])
        for args in (["-c", "a.png", "칩.png", "--composite", "c.png"],
                     ["-c", "a.png", "b.png", "--composite", "합성.png"],
                     blend + ["--note", "확인"]):
            self.assertEqual(self.run_main(args, None), ["restart"])


if __name__ == "__main__":
    unittest.main()
