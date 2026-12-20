"""Headless checks for the floe2 legend switches. Run with python3 -m unittest."""

import json
from pathlib import Path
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
        gdk = SimpleNamespace(EventType=SimpleNamespace(BUTTON_PRESS=1))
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

    def compare(self):
        # Keep the actual attachment, removal, click and legend sync paths.
        view = object.__new__(fe.Viewer)
        view.stack_mode = view.layer_mode = False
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
                "layer 2: C.png\nclick: show / hide  (key 2)")
        view.attach_layers([({"path": str(self.folder / "B.png")}, Mock())])
        self.assertEqual([view.legend_entry_layer(i) for i in range(3)], [0, 2, 1])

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

    def make_capture(self):
        main = self.folder / "two layers.png"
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

    def test_open_main_without_script_or_sidecar_and_save(self):
        main, folder, doc = self.make_capture()
        fe.write_png_metadata(main, "note=changed\n")
        self.assertEqual(fe.read_png_metadata(main), "note=changed\n")
        self.assertEqual(json.loads(fe.read_png_metadata(main, layers=True)), doc)
        view = self.compare()
        view.layer_mode = False
        view.path = str(main)
        view.pixbuf.get_width.return_value = view.pixbuf.get_height.return_value = 2
        view.legend_entries = view.legend_entries[:2]
        view.legend_cells = view.legend_cells[:2]
        view.legend_items = view.legend_items[:2]
        view.decode_layers = lambda specs: ([(spec, Mock()) for spec in specs], None)
        view.open_capture_layers()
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
