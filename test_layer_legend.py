"""Headless checks for the floe2 legend switches. Run with python3 -m unittest."""

import json
from pathlib import Path
import random
import struct
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

import flateyes as fe
import fe_embed


class LayerLegendTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.folder = Path(temp.name)
        self.manifest = self.folder / "layers.json"
        self.lines = ["box #ff0000 solid A", "box #00ff00 solid B",
                      "box #0000ff solid C"]
        self.press = SimpleNamespace(button=1, type=1)
        gdk = SimpleNamespace(EventType=SimpleNamespace(BUTTON_PRESS=1),
                              ModifierType=SimpleNamespace(CONTROL_MASK=4, SHIFT_MASK=1))
        glib = SimpleNamespace(markup_escape_text=str)
        gtk = patch.multiple(fe, Gdk=gdk, GLib=glib)
        gtk.start()
        self.addCleanup(gtk.stop)

    def export(self, order=(2, 1, 0)):
        # PNGs stack A, B, C from the bottom. The sidecar lists C first.
        planes = [{"file": name, "legend_index": row, "legend": self.lines[row]}
                  for name, row in zip(("C.png", "B.png", "A.png"), order)]
        doc = {"format": "floe2-layer-pngs-1", "order": "top-first",
               "layers": planes}
        self.manifest.write_text(json.dumps(doc))
        return doc

    def compare(self, options=None):
        # Keep the actual attachment, removal, click and legend sync paths.
        view = object.__new__(fe.Viewer)
        view.stack_mode = view.layer_mode = False
        view.merge_base_legend, view.layer_options = None, options
        view.path = str(self.folder / "A.png")
        view.pixbuf = Mock()
        view.levels = [{"pixbuf": view.pixbuf}]
        view.legend_pixbuf = None
        view.legend_entries, error = fe.parse_legend_text("\n".join(self.lines),
                                                          "test legend")
        self.assertIsNone(error)
        view.legend_items = [(SimpleNamespace(set_from_pixbuf=Mock()), Mock(),
                              Mock(), entry) for entry in view.legend_entries]
        view.legend_cells = [(Mock(), Mock()) for _ in self.lines]
        view.layer_rows = []
        view.layer_frame = Mock()
        view.build_layer_panel = view.sync_legend_layers
        view.faded_pixbuf = view.fit_layer_panel = Mock()
        view.show_toast = view.update_mode_toast = Mock()
        view.refresh_layers = view.compose_view = Mock()
        view.attach_layers([({"path": str(self.folder / name)}, Mock())
                            for name in ("B.png", "C.png")])
        return view

    def test_overlay_and_deck_title_switch_the_top_plane(self):
        for labels in (("50/0", "10/0", "20/0"),
                       ("PRINT 1/0", "base.oas 1/1", "cover.oas 1/2"),
                       ("10/0", "10/0", "20/0")):
            with self.subTest(labels=labels):
                self.lines = ["box #ff0000 solid " + label for label in labels]
                self.export((0, 2, 1))
                view = self.compare()
                self.assertFalse(view.layer_panel_shown())
                for row, index in enumerate((2, 0, 1)):
                    self.assertTrue(view.on_legend_entry_press(None, self.press, row))
                    self.assertEqual([i for i, layer in enumerate(view.layers)
                                      if not layer["visible"]], [index])
                    self.assertTrue(view.legend_items[row][0].legend_dim)
                    view.toggle_layer(index)
                    self.assertFalse(view.legend_items[row][0].legend_dim)

    def test_remove_middle_then_add_it_back_on_top(self):
        self.export()
        view = self.compare()
        view.layer_active = 1
        view.remove_layer()
        self.assertFalse(view.on_legend_entry_press(None, self.press, 1))
        self.assertTrue(view.on_legend_entry_press(None, self.press, 2))
        self.assertFalse(view.layers[1]["visible"])
        for cell in view.legend_cells[2]:
            cell.set_tooltip_text.assert_called_with(
                "layer 3: C.png\nclick: show / hide  (key 3)"
                "\nright-click: color, emphasis")
        view.attach_layers([({"path": str(self.folder / "B.png")}, Mock())])
        self.assertEqual([view.legend_entry_layer(i) for i in range(3)], [0, 2, 1])

    def test_reduction_keeps_every_pixel_of_an_emphasized_layer(self):
        rng = random.Random(3)
        for size, shown in (((41, 30), (9, 7)), ((40, 40), (8, 8)),
                            ((30, 20), (30, 20)), ((10, 8), (30, 24))):
            for grow in (0, 1, 2):
                dots = {(rng.randrange(size[0]), rng.randrange(size[1]))
                        for _ in range(4)}
                mask = bytearray(size[0] * size[1])
                want = set()
                for x, y in dots:
                    mask[y * size[0] + x] = 0xFF
                    # the screen pixels a dot takes: those its middle falls
                    # on (its whole square when enlarged), then grown
                    spots = []
                    for at, src, dst in zip((x, y), size, shown):
                        own = [(2 * at + 1) * dst // (2 * src)] if dst < src \
                            else range(at * dst // src, (at + 1) * dst // src)
                        spots.append({p + g for p in own for g in
                                      range(grow // 2 - grow, grow // 2 + 1)
                                      if 0 <= p + g < dst})
                    want |= {(i, j) for i in spots[0] for j in spots[1]}
                with self.subTest(size=size, shown=shown, grow=grow):
                    whole = fe.pool_mask(bytes(mask), size, shown,
                                         (0, 0) + shown, grow)
                    self.assertEqual({(i % shown[0], i // shown[0]) for i, v
                                      in enumerate(whole) if v}, want)
                    # a tile is the same pixels cut out
                    part = fe.pool_mask(bytes(mask), size, shown,
                                        (2, 1, 5, 4), grow)
                    self.assertEqual(part, b"".join(
                        whole[y * shown[0] + 2:y * shown[0] + 7]
                        for y in range(1, 5)))

    def test_recolor_and_emphasis_leave_the_file_and_the_cover_alone(self):
        try:
            import gi
            gi.require_version("GdkPixbuf", "2.0")
            from gi.repository import GdkPixbuf, GLib
        except (ImportError, ValueError):
            self.skipTest("GdkPixbuf unavailable")

        def plane(*pixels):
            data = b"".join(bytes(p) for p in pixels)
            return GdkPixbuf.Pixbuf.new_from_bytes(
                GLib.Bytes.new(data), GdkPixbuf.Colorspace.RGB, True, 8,
                len(pixels), 1, len(data))

        clear, own, shade = (0, 0, 0, 0), (128, 0, 128, 255), (64, 0, 64, 255)
        with patch.multiple(fe, GdkPixbuf=GdkPixbuf, GLib=GLib):
            low = plane(own, shade, clear, own)
            tinted = fe.recolor_pixbuf(low, "#800080", "#FF4FD8")
            self.assertEqual(tinted.get_pixels(), bytes(
                (255, 79, 216, 255) + (127, 39, 108, 255) + clear
                + (255, 79, 216, 255)))
            self.assertEqual(low.get_pixels()[:4], bytes(own))
            layers = [{"pixbuf": low, "tinted": tinted, "visible": True,
                       "opacity": 100, "offset": (0, 0), "emphasis": 2,
                       "paint": "#FF4FD8"},
                      {"pixbuf": plane((0, 200, 0, 255), clear, clear, clear),
                       "visible": True, "opacity": 100, "offset": (0, 0)}]

            def seen():
                return fe.seen_planes(layers, fe.ink_planes(
                    layers, *fe.layer_layout(layers)))
            self.assertEqual(seen(), [(b"\0\1\0\1", [(1, "#FF4FD8", 100, 2)])])
            layers[1]["offset"] = (1, 0)      # the canvas grows to 5 px
            self.assertEqual(seen()[0][0], b"\1\0\0\1\0")
            layers[1]["opacity"] = 50         # see-through covers nothing
            self.assertEqual(seen()[0][0], b"\1\1\0\1\0")
            # nor do the see-through pixels of a picture
            layers[1] = dict(layers[1], opacity=100, offset=(0, 0), pixbuf=plane(
                (0, 200, 0, 254), (0, 200, 0, 255), clear, (0, 200, 0, 1)))
            self.assertEqual(seen()[0][0], b"\1\0\0\1")
            layers[0]["visible"] = False
            self.assertEqual(seen(), [])
        self.assertEqual(fe.brighter_color("#800080"), "#FF00FF")
        self.assertEqual(fe.brighter_color("#808080"), "#FFFFFF")

    def test_emphasis_of_many_layers_looks_as_if_drawn_one_by_one(self):
        try:
            import gi
            gi.require_version("GdkPixbuf", "2.0")
            from gi.repository import GdkPixbuf, GLib
        except (ImportError, ValueError):
            self.skipTest("GdkPixbuf unavailable")
        rng = random.Random(7)
        size, shown, count = (12, 9), (8, 6), 11       # more than a byte has bits
        for px in (1, 3, None):                        # None: they differ
            alphas = [[rng.choice((0, 0, 0, 255, 255 if i % 4 else 120))
                       for _ in range(size[0] * size[1])] for i in range(count)]
            layers = [{"pixbuf": GdkPixbuf.Pixbuf.new_from_bytes(
                           GLib.Bytes.new(b"".join(bytes((9, 9, 9, a)) for a in alpha)),
                           GdkPixbuf.Colorspace.RGB, True, 8, size[0], size[1],
                           size[0] * 4),
                       "visible": i != 5, "opacity": 100, "offset": (0, 0),
                       "emphasis": i % 4 if px is None else px,
                       "paint": "#%02X0000" % (i + 1)}
                      for i, alpha in enumerate(alphas)]
            want = {}
            for i, layer in enumerate(layers):
                grow = layer["emphasis"] - 1
                for at in range(size[0] * size[1]):
                    if grow < 0 or not layer["visible"] or not alphas[i][at] or any(
                            alphas[k][at] == 255 and layers[k]["visible"]
                            for k in range(i + 1, count)):
                        continue
                    x, y = ((2 * v + 1) * dst // (2 * src) for v, src, dst in
                            zip((at % size[0], at // size[0]), size, shown))
                    steps = range(grow // 2 - grow, grow // 2 + 1)
                    want.update(((x + dx, y + dy), i + 1) for dx in steps for dy in steps
                                if 0 <= x + dx < shown[0] and 0 <= y + dy < shown[1])
            got = {}
            with patch.multiple(fe, GdkPixbuf=GdkPixbuf, GLib=GLib):
                planes = fe.ink_planes(layers, *fe.layer_layout(layers))
                for mark in fe.emphasis_marks(fe.seen_planes(layers, planes), size,
                                              shown, (0, 0) + shown):
                    data = mark.get_pixels()
                    got.update(((at % shown[0], at // shown[0]), data[4 * at])
                               for at in range(shown[0] * shown[1]) if data[4 * at + 3])
            with self.subTest(px=px):
                self.assertEqual(len(planes), 2)
                self.assertEqual(got, want)

    def test_v_cycles_the_emphasis_of_all_floe2_layers(self):
        self.export()
        for view in (self.compare(), self.open_main(self.make_capture()[0])):
            view.browser_active, view.legend_swatch = False, Mock()

            def press():
                self.assertTrue(view.run_command("v", 0))
                return [layer.get("emphasis", 0) for layer in view.layers]
            count = len(view.layers)
            view.layers[0].update(color="#00FFFF", tinted="recolored")
            view.toggle_layer(count - 1)
            for px in (1, 2, 3, 0, 1):
                self.assertEqual(press(), [px] * count)
                view.show_toast.assert_called_with(
                    "all layers: dots at least %d px on screen" % px if px
                    else "all layers: no emphasis")
            # colors and hidden layers stay as they are
            self.assertEqual((view.layers[0]["paint"], view.layers[0]["tinted"]),
                             ("#00FFFF", "recolored"))
            self.assertFalse(view.layers[-1]["visible"])
            view.layers[1]["emphasis"] = 3       # from its own menu
            self.assertEqual(press(), [1] * count)
            view.attach_layers([({"path": "photo.png"}, Mock())])
            self.assertEqual(press(), [2] * count + [0])
        view.layers = []                         # an image without layers
        self.assertEqual(press(), [])
        view.show_toast.assert_called_with("no floe2 layers to emphasize")

    def test_layer_options_count_the_legend_from_the_top(self):
        entries, _ = fe.parse_legend_text("\n".join(self.lines), "test")
        # A deck title is the first entry, whatever its plane covers.
        layers = [{"path": name} for name in ("low", "high", "title", "other")]
        rows = [1, 2, 0, None]
        for order, want in (("1,2,3", "other title low high"),
                            ("2", "high title other low"),
                            ("3, 2", "title other high low"),
                            ("9,0,2,4,2", "high title other low"),
                            ("4", "low high title other")):
            with self.subTest(order=order):
                got = fe.apply_layer_options(layers, rows, entries, {
                    "styles": [], "order": fe.parse_layer_order(order)})
                self.assertEqual([layer["path"] for layer in got], want.split())
        with patch.object(fe, "style_layer") as style:
            fe.apply_layer_options(layers, rows, entries, {"order": [], "styles": [
                fe.parse_layer_style(text) for text in ("1=brighter,2", "4=red", "0=3")]})
        style.assert_called_once_with(layers[2], entries[0], "brighter", 2)

    def test_layer_option_syntax(self):
        for text, want in (("3=2", (3, None, 2)), ("12=Brighter,3px", (12, "brighter", 3)),
                           (" 1 = #a1B2c3", (1, "#a1b2c3", None)),
                           ("1=Yellow,0", (1, "#FFE640", 0))):
            self.assertEqual(fe.parse_layer_style(text), want)
        for bad in ("3", "=2", "3=", "3=4", "3=mauve", "3=red,", "40/0=red",
                    "VIA1=red", "-1=red", "1,2=red"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                fe.parse_layer_style(bad)
        for bad in ("", " , ", "1,", "40/0", "VIA1", "-1"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                fe.parse_layer_order(bad)
        with patch("sys.stderr"):
            for option, bad in (("--layer-style", "1=9"), ("--layer-order", "40/0")):
                self.assertEqual(fe.parse_args(["x.png", option, bad]), 2)

    def test_options_restack_a_capture_and_its_numbers_stay_the_legends(self):
        main, _, _ = self.make_capture()    # entry 1 is the top plane, 3/0
        options = {"styles": [], "order": [2, 9]}
        view = self.open_main(main, options)
        self.assertEqual([fe.os.path.basename(layer["path"]) for layer in view.layers],
                         ["000001-s0-3_0.png", "000002-s0-1_0.png"])
        self.assertEqual([view.layer_number(i) for i in (0, 1)], [1, 2])
        self.assertEqual(view.active_layer_text(), "2/2")
        plain = self.open_main(main)
        self.assertEqual([plain.layer_number(i) for i in (0, 1)], [2, 1])
        for opened in (view, plain):
            for number, name in ((1, "3_0"), (2, "1_0")):
                opened.toggle_numbered_layer(number)
                self.assertEqual([layer["path"][-7:-4] for layer in opened.layers
                                  if not layer["visible"]], [name])
                self.assertIn("layer %d off" % number,
                              opened.show_toast.call_args[0][0])
                opened.toggle_numbered_layer(number)
            opened.toggle_numbered_layer(3)
            opened.show_toast.assert_called_with("there is no layer 3")
        # The same planes as an explicit comparison (view.sh) keep the
        # order given there.
        self.export()
        names = [layer["path"][-5:] for layer in self.compare(options).layers]
        self.assertEqual(names, ["A.png", "B.png", "C.png"])

    def test_diff_readout_outlives_a_removed_layer(self):
        self.export((0, 2, 1))              # C, the top plane, is entry 1
        view = self.compare()
        view.diff_mode, view.diff_result, view.diff_tolerance = True, None, 0
        view.update_diff_overlay = Mock()
        with patch.object(fe, "layer_layout", return_value=([(0, 0)] * 3, None)), \
                patch.object(fe, "diff_layers", return_value={"overlap": None}):
            view.update_diff()
        view.remove_layer()
        self.assertEqual(view.diff_readout(), "2 vs 1: no overlap")

    def test_forwarded_layer_options(self):
        main, _, _ = self.make_capture()
        with patch.dict(fe.os.environ, DISPLAY=":1"), \
                patch.object(fe, "try_forward", return_value=0) as forward:
            self.assertEqual(fe.main(["flateyes", str(main), "--layer-style", "3=red,\t2",
                                      "--layer-order=1, 3", "--layer-style", "1=1"]), 0)
        request = forward.call_args[0][1]
        self.assertEqual(request.split("\t"), [
            str(main), "layerstyle=3=red, 2", "layerorder=1, 3", "layerstyle=1=1"])
        for line, reply in ((request, b"OK\n"),
                            (str(main) + "\tlayerorder=40/0", None)):
            view = self.compare()
            conn = Mock()
            conn.recv.return_value = line.encode("utf-8") + b"\n"
            view.server_sock = Mock()
            view.server_sock.accept.return_value = (conn, None)
            view.present = Mock()
            view.open_request = Mock(return_value="OK")
            view.on_incoming(None, None)
            if reply:
                conn.sendall.assert_called_once_with(reply)
                self.assertEqual(view.open_request.call_args[1]["layer_options"], {
                    "styles": [(3, "#FF5040", 2), (1, None, 1)], "order": [1, 3]})
            else:
                self.assertTrue(conn.sendall.call_args[0][0].startswith(b"ERR "))
                view.open_request.assert_not_called()

    def test_headless_composite_takes_the_layer_options(self):
        try:
            import gi
            gi.require_version("GdkPixbuf", "2.0")
            from gi.repository import GdkPixbuf, GLib
        except (ImportError, ValueError):
            self.skipTest("GdkPixbuf unavailable")
        a, b = self.merge_inputs()       # each: 3/0 (row A) over 1/0 (row B)
        def export(name, *args):
            out = str(self.folder / name)
            parsed = fe.parse_args(["--merge-layers", str(a), str(b),
                                    "--composite", out] + list(args))
            self.assertEqual(fe.export_composite(parsed[-2], out, options=parsed[-4]), 0)
            doc, parts = fe.capture_planes(out, 2, 2)
            meta = fe.Viewer.parse_metadata(fe.read_png_metadata(out).splitlines())
            self.assertEqual(len(fe.layer_legend_rows(
                parts[0]["path"], meta["legend"], doc)), 4)
            top = GdkPixbuf.Pixbuf.new_from_file(out).get_pixels()[:4]
            stack = [(p["source"], p["layer"]) for p in reversed(doc["layers"])]
            return stack, tuple(top), [e["color"] for e in meta["legend"]]
        with patch.multiple(fe, GdkPixbuf=GdkPixbuf, GLib=GLib), patch("sys.stdout"):
            plain = export("plain.png")
            self.assertEqual(plain[0], [(0, 1), (0, 3), (1, 1), (1, 3)])
            # nothing matches: the same picture, no error
            self.assertEqual(export("none.png", "--layer-order", "5,0",
                                    "--layer-style", "9=red,3"), plain)
            # the first input's first entry, its top plane, over the second
            stack, top, legend = export("styled.png", "--layer-order", "7,1",
                                        "--layer-style", "1=#00FFFF")
            self.assertEqual(stack, [(0, 1), (1, 1), (1, 3), (0, 3)])
            # that plane is (3, 0, 0), a dark shade of its legend's red
            self.assertEqual(plain[1], (3, 0, 0, 255))
            self.assertEqual(top, (0, 3, 3, 255))
            self.assertEqual(legend, ["#00ffff"] + plain[2][1:])

    def test_unlinked_and_ambiguous_comparisons_use_panel(self):
        self.assertTrue(self.compare().layer_panel_shown())
        self.export()
        view = self.compare()
        for path in (self.folder / "C.png", self.folder / "other" / "C.png"):
            view.attach_layers([({"path": str(path)}, Mock())])
            self.assertTrue(view.layer_panel_shown())
            self.assertFalse(view.on_legend_entry_press(None, self.press, 2))
            view.remove_layer()
            self.assertFalse(view.layer_panel_shown())

    def test_invalid_or_stale_manifest_never_binds_by_position(self):
        for change in ({"legend_index": None}, {"legend_index": True},
                       {"legend_index": -1}, {"legend_index": 3},
                       {"legend_index": 0}, {"file": "A.png"},
                       {"legend": "box #0000ff solid different"}):
            with self.subTest(change=change):
                doc = self.export()
                doc["layers"][0].update(change)
                self.manifest.write_text(json.dumps(doc))
                view = self.compare()
                self.assertTrue(view.layer_panel_shown())
                self.assertFalse(view.on_legend_entry_press(None, self.press, 0))
        doc = self.export()
        for plane in doc["layers"]:
            del plane["legend_index"]
        self.manifest.write_text(json.dumps(doc))
        self.assertTrue(self.compare().layer_panel_shown())
        self.manifest.write_text("{")
        self.assertTrue(self.compare().layer_panel_shown())

    def make_capture(self, filename="two layers.png"):
        main = self.folder / filename
        folder = self.folder / (main.name + ".layers")
        folder.mkdir()
        doc = {"format": "floe2-layer-pngs-1", "order": "top-first", "layers": []}
        for rank, (layer, row) in enumerate(((3, 0), (1, 1)), 1):
            name = "%06d-s0-%d_0.png" % (rank, layer)
            blob = fe_embed._png_encode(2, 2, bytes([layer, 0, 0, 255] * 4), True)
            (folder / name).write_bytes(blob)
            crc, = struct.unpack(">I", blob[-16:-12])
            doc["layers"].append(dict(file=name, layer=layer, datatype=0,
                                      source=0, idat_crc32=crc,
                                      legend=self.lines[row], legend_index=row))
        self.write_main(main, doc)
        return main, folder, doc

    def write_main(self, main, doc):
        png = fe_embed._sample_png(2, 2)
        chunk = fe_embed._png_chunk(b"iTXt", b"floe2.layers\0\0\0\0\0"
                                    + json.dumps(doc).encode("utf-8"))
        main.write_bytes(png[:-12] + chunk + png[-12:])

    def open_main(self, main, options=None):
        view = self.compare(options)
        view.layer_mode = False
        view.path = str(main)
        view.pixbuf.get_width.return_value = view.pixbuf.get_height.return_value = 2
        view.legend_entries = view.legend_entries[:2]
        view.legend_cells = view.legend_cells[:2]
        view.legend_items = view.legend_items[:2]
        view.decode_layers = lambda specs: ([(spec, Mock()) for spec in specs], None)
        view.open_capture_layers()
        return view

    def test_open_main_without_script_or_sidecar_and_save(self):
        main, folder, doc = self.make_capture()
        fe.write_png_metadata(main, "note=changed\n")
        self.assertEqual(fe.read_png_metadata(main), "note=changed\n")
        self.assertEqual(json.loads(fe.read_png_metadata(main, layers=True)), doc)
        view = self.open_main(main)
        self.assertEqual(view.path, str(main))
        self.assertTrue(view.browsable_capture())
        self.assertEqual([layer["path"] for layer in view.layers],
                         [str(folder / p["file"]) for p in reversed(doc["layers"])])
        self.assertEqual([layer["opacity"] for layer in view.layers], [100, 100])
        self.assertEqual(view.legend_entry_layer(0), 1)
        self.assertTrue(view.on_legend_entry_press(None, self.press, 0))
        self.assertEqual([layer["visible"] for layer in view.layers], [True, False])
        view.diff_mode = True
        view.set_diff_mode = Mock(side_effect=lambda active: view.sync_legend_layers())
        view.remove_layer()
        view.set_diff_mode.assert_called_once_with(False)
        self.assertTrue(view.layer_mode)
        self.assertIsNone(view.legend_entry_layer(0))
        view.attach_layers([({"path": str(main)}, Mock())])
        self.assertFalse(view.browsable_capture())

    def test_missing_changed_or_invalid_plane_never_opens_a_partial_stack(self):
        main, folder, doc = self.make_capture()
        top, base = [folder / p["file"] for p in doc["layers"]]
        with self.assertRaises(ValueError):
            fe.capture_planes(str(main), 4, 2)
        top.write_bytes(base.read_bytes())
        with self.assertRaises(ValueError):
            fe.capture_planes(str(main), 2, 2)
        top.unlink()
        with self.assertRaises(ValueError):
            fe.capture_planes(str(main), 2, 2)
        doc["layers"][0]["file"] = "../two layers.png"
        self.write_main(main, doc)
        with self.assertRaisesRegex(ValueError, "filename"):
            fe.capture_planes(str(main), 2, 2)
        folder.rename(self.folder / "elsewhere")
        self.assertEqual(fe.capture_planes(str(main), 2, 2), (None, None))

    def merge_inputs(self):
        a, _, _ = self.make_capture("first.png")
        b, _, _ = self.make_capture("second.png")
        for path in (a, b):
            fe.write_png_metadata(str(path), "ppu=1\nunit=um\nnote=" + path.name
                                  + "\nlegend=" + "\nlegend=".join(self.lines[:2]))
        return a, b

    def test_merge_keeps_plane_identity_and_base_annotations(self):
        a, b = self.merge_inputs()
        # Identical labels, layer IDs and basenames inside the two folders.
        # Each input's first row is its top plane, as for a deck title.
        specs = fe.parse_args(["--merge-layers", str(a), str(b)])[-2]
        self.lines = self.lines[:2] * 2
        view = self.compare()
        view.layer_mode = False
        view.path = str(a)
        view.load = Mock(return_value="OK")
        view.decode_layers = lambda parts: ([(part, Mock()) for part in parts], None)
        self.assertEqual(view.load_layered(str(a), layers=specs), "OK")
        self.assertEqual(view.load.call_args[1]["legend_entries"], view.legend_entries)
        self.assertFalse(view.browsable_capture())
        self.assertEqual([l["opacity"] for l in view.layers], [100] * 4)
        for row, index in enumerate([1, 0, 3, 2]):
            self.assertTrue(view.on_legend_entry_press(None, self.press, row))
            self.assertEqual([i for i, layer in enumerate(view.layers)
                              if not layer["visible"]], [index])
            view.toggle_layer(index)
        view.cycle_emphasis()
        self.assertEqual([l["emphasis"] for l in view.layers], [1] * 4)
        view.annotation_paths = lambda: []
        view.is_png = True
        view.note, view.ppu, view.unit, view.annotations = "saved", 1, "um", []
        view.update_dirty = Mock()
        view.save_annotations()
        saved = fe.Viewer.parse_metadata(fe.read_png_metadata(str(a)).splitlines())
        self.assertEqual(saved["note"], "saved")
        self.assertEqual(saved["legend"], view.legend_entries[:2])
        self.assertEqual(view.saved_meta, view.serialize_annotations())
        self.assertIn("note=second.png", fe.read_png_metadata(str(b)))

    def test_forward_merge_sends_only_main_paths_and_keeps_compare_separate(self):
        a, b = map(str, self.merge_inputs())
        with patch.dict(fe.os.environ, DISPLAY=":1"), \
                patch.object(fe, "try_forward", return_value=0) as forward:
            self.assertEqual(fe.main(["flateyes", "--merge-layers", a, b]), 0)
            request = forward.call_args[0][1]
            self.assertEqual(request, "\tcapture=" + a + "\tcapture=" + b)
            self.assertEqual(fe.main(["flateyes", "-c", a, b]), 0)
            self.assertEqual(forward.call_args[0][1], "\tlayer=" + a + "\tlayer=" + b)
        view = self.compare()
        conn = Mock()
        conn.recv.return_value = request.encode("utf-8") + b"\n"
        view.server_sock = Mock()
        view.server_sock.accept.return_value = (conn, None)
        view.present = Mock()
        view.open_request = Mock(return_value="OK")
        view.on_incoming(None, None)
        conn.sendall.assert_called_once_with(b"OK\n")
        self.assertEqual(view.open_request.call_args[1]["layers"],
                         [{"path": a, "merge": True}, {"path": b, "merge": True}])

    def test_merge_refuses_unmatched_inputs_before_replacing_the_view(self):
        a, b = self.merge_inputs()
        view = self.compare()
        view.load = Mock()
        specs = fe.parse_args(["--merge-layers", str(a), str(b)])[-2]
        for bad, reason in [("ppu=3", "scale"), ("legend=box red solid A", "legend")]:
            fe.write_png_metadata(str(b), bad)
            self.assertIn(reason, view.load_layered(str(a), layers=specs))
        b.write_bytes(fe_embed._sample_png(3, 2))
        self.assertIn("dimensions", view.load_layered(str(a), layers=specs))
        b.write_bytes(fe_embed._sample_png(2, 2))
        self.assertIn("--layer-pngs", view.load_layered(str(a), layers=specs))
        view.load.assert_not_called()

    def test_export_merge_and_reopen_without_originals(self):
        try:
            import gi
            gi.require_version("GdkPixbuf", "2.0")
            from gi.repository import GdkPixbuf, GLib
        except (ImportError, ValueError):
            self.skipTest("GdkPixbuf unavailable")
        a, b = self.merge_inputs()
        out = self.folder / "output.png"
        # Use the actual batch path and the window's edited-plane writer.
        with patch.multiple(fe, GdkPixbuf=GdkPixbuf, GLib=GLib):
            specs = fe.parse_args(["--merge-layers", str(a), str(b)])[-2]
            self.assertEqual(fe.export_composite(specs, str(out)), 0)
            with self.assertRaises(ValueError):
                fe.save_merged(str(out), [], [], [], (2, 2))
            for path in (a, b):
                path.unlink()
                Path(str(path) + ".layers").rename(self.folder / path.stem)
            manifest, parts = fe.capture_planes(str(out), 2, 2)
            self.assertEqual(manifest, json.loads(
                (self.folder / "output.png.layers" / "layers.json").read_text()))
            self.assertEqual([p["source"] for p in manifest["layers"]], [1, 1, 0, 0])
            meta = fe.Viewer.parse_metadata(fe.read_png_metadata(str(out)).splitlines())
            self.assertEqual(meta["note"], "first.png")
            rows = fe.layer_legend_rows(parts[0]["path"], meta["legend"], manifest)
            self.assertEqual([rows[s["path"]] for s in parts], [1, 0, 3, 2])
            self.lines = self.lines[:2] * 2
            view = self.compare()
            view.layer_mode = False
            view.path = str(out)
            view.pixbuf = GdkPixbuf.Pixbuf.new_from_file(str(out))
            view.open_capture_layers()
            self.assertTrue(view.browsable_capture())
            self.assertEqual([view.legend_entry_layer(i) for i in range(4)],
                             [1, 0, 3, 2])
            layers = view.layers
            layers[1]["visible"] = False
            layers[3].update(offset=(-1, 0), opacity=50)
            spots, bounds = fe.layer_layout(layers)
            image = fe.compose_layers(layers, spots, bounds)
            edited = str(self.folder / "edited.png")
            fe.save_merged(edited, layers, view.legend_entries, [], bounds[2:],
                           image, bounds[:2])
            doc, parts = fe.capture_planes(edited, 3, 2)
            self.assertEqual([p["legend_index"] for p in doc["layers"]], [1, 2, 0])
            saved = [fe.Viewer.new_layer(s["path"], GdkPixbuf.Pixbuf.new_from_file(
                s["path"]), i, s) for i, s in enumerate(parts)]
            reopened = fe.compose_layers(saved, *fe.layer_layout(saved))
            self.assertEqual(image.get_pixels(), reopened.get_pixels())
