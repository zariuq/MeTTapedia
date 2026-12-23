"""Round trips and failure controls for the setup snapshot tool."""

from contextlib import closing
import json
from pathlib import Path
import sqlite3
import tempfile
import unittest

import lean_setup_store as setup


def module(name, imports, compact=False, flags=False):
    data = {"plugins": ["extra"] if flags else [], "package": "Example",
            "options": {"autoImplicit": not flags}, "name": name, "isModule": True,
            "importArts": {f"Foo.{n}": [[f"pkg/{n}.olean"], [f"pkg/{n}.ir"]]
                           for n in imports}, "dynlibs": ["bar"] if flags else []}
    return (json.dumps(data, separators=(",", ":")) if compact
            else json.dumps(data, indent=1).replace('"importArts": {', '"importArts":\n {')
            .replace('{\n  "Foo', '{"Foo').replace(']\n },\n "dynlibs"', ']},\n "dynlibs"')).encode()


class Setups(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.build = self.root / "build"
        self.path = self.root / "packed"
        self.name = "ir/A.setup.json"
        self.ir = "ir/A.irsetup.json"
        self.files = {self.name: module("A", range(470)),
                      "ir/B.setup.json": module("B", [22, *range(470)], flags=True),
                      self.ir: module("A", range(380), compact=True),
                      "ir/Ω/opaque.setup.json": b"\x00\xff\nunrecognized\n",
                      "ir/empty.setup.json": b""}
        for name, data in self.files.items():
            self.put(name, data)
        for name in (self.name, self.ir):
            for file in setup.markers(name):
                self.put(file, file.name.encode())
        self.stats = setup.pack(self.build, self.path)

    def put(self, rel, data):
        file = self.build / rel
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_bytes(data)

    def test_layouts_share_rows_but_keep_order_and_options(self):
        self.assertEqual(self.stats["pinned_in_snapshot"], 2)
        self.assertEqual(self.stats["literal"], 2)
        self.assertLess(self.stats["unique_rows"], self.stats["encoded_rows"])
        self.assertGreater(self.stats["runs"], 1)
        with setup.Store(self.path) as store:
            self.assertEqual(store.names(), sorted(self.files))
            for name, data in self.files.items():
                self.assertEqual(store.read(name), data)
            output = self.root / "restored"
            store.extract(output)
            for name, data in self.files.items():
                self.assertEqual((output / name).read_bytes(), data)
            with self.assertRaises(FileExistsError):
                store.extract(output)
            with self.assertRaises(KeyError):
                store.read("ir/Missing.setup.json")
            with self.assertRaises(ValueError):
                store.read("ir/B.setup.json", self.build)

    def test_markers_and_live_setup(self):
        with setup.Store(self.path) as store:
            self.assertEqual(store.read(self.name, self.build), self.files[self.name])
            self.put(self.name, module("A", reversed(range(470))))
            with self.assertRaisesRegex(ValueError, "live setup differs"):
                store.read(self.name, self.build)
            (self.build / self.name).unlink()
            self.assertEqual(store.read(self.name, self.build), self.files[self.name])
            for marker in setup.markers(self.name):
                original = (self.build / marker).read_bytes()
                self.put(marker, b"changed")
                with self.assertRaisesRegex(ValueError, "unmatched"):
                    store.read(self.name, self.build)
                self.put(marker, original)
            (self.build / setup.markers(self.ir)[0]).unlink()
            with self.assertRaisesRegex(ValueError, "unmatched"):
                store.read(self.ir, self.build)
            self.assertEqual(store.read(self.ir), self.files[self.ir])

    def test_refresh_is_selective(self):
        saved = self.path.read_bytes()
        new = self.root / "new"
        data = module("A", [*range(200), "β", *range(201, 611)], flags=True)
        self.put(self.name, data)
        self.put("ir/C.setup.json", module("C", [1, 42]))
        with self.assertRaises(ValueError):
            setup.verify(self.build, self.path)
        setup.pack(self.build, new, base=self.path, selected=[self.name, "ir/C.setup.json"])
        self.assertEqual(self.path.read_bytes(), saved)
        with setup.Store(new) as store:
            self.assertEqual(store.read(self.name, self.build), data)
            self.assertEqual(store.read(self.ir), self.files[self.ir])
        setup.verify(self.build, new)
        with self.assertRaises(FileExistsError):
            setup.pack(self.build, new)

    def test_no_mixed_snapshot(self):
        target = self.root / "new"
        for phase in ("packed", "verified"):
            def change(event, i):
                if event == phase and i == len(self.files):
                    self.put(self.name, phase.encode())
            with self.assertRaises(ValueError):
                setup.pack(self.build, target, report=change)
            self.assertFalse(target.exists())

    def test_retry_checks_just_the_concurrent_change(self):
        target = self.root / "current"
        edits = []
        writes = []
        def change(phase, i):
            if phase == "packed":
                writes.append(i)
                if i == len(self.files) and not edits:
                    self.put(self.name, module("New", [3, 5]))
                    edits.append(i)
        setup.pack(self.build, target, report=change, retries=1)
        self.assertEqual(len(writes), len(self.files) + 1)
        setup.verify(self.build, target)
        self.assertEqual(setup.recorded_setup(target, self.build, self.name), module("New", [3, 5]))

    def test_damage_is_detected(self):
        for command in ("UPDATE files SET digest=zeroblob(32)",
                        "UPDATE files SET pin=zeroblob(32)",
                        "DELETE FROM pages",
                        "DELETE FROM runs",
                        "UPDATE files SET runs=x'01'"):
            altered = self.root / "damaged"
            altered.write_bytes(self.path.read_bytes())
            with closing(sqlite3.connect(altered)) as db:
                db.execute(command)
                db.commit()
            with setup.Store(altered) as store, self.assertRaises(ValueError):
                store.read(self.name)

    def test_unsafe_names_and_links(self):
        with setup.Store(self.path) as store:
            for name in ("../A.setup.json", "ir/../A.setup.json", "ir//A.setup.json",
                         "/A.setup.json", r"ir\A.setup.json", "ir/A.lean"):
                with self.assertRaises(ValueError):
                    store.extract(self.root / "unsafe", [name])
                self.assertFalse((self.root / "unsafe").exists())
            link = self.build / "ir/link.setup.json"
            link.symlink_to(self.build / self.name)
            with self.assertRaises(ValueError):
                setup.pack(self.build, self.root / "out")


if __name__ == "__main__":
    unittest.main()
