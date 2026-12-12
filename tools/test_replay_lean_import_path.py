"""Controls for ordered Lean-header paths and their authored coGSLT interpretation."""

import os
from pathlib import Path
import unittest

from lean_import_impact import ordered_import_headers
from replay_lean_import_path import replay, resolve_path


def fixture():
    def row(name, edges):
        return dict(name=name, moduleSystem=True, imports=[e[0] for e in edges], importEdges=[
            dict(module=target, order=i, isExported=public, importAll=private, isMeta=meta)
            for i, (target, public, private, meta) in enumerate(edges)
        ])

    return ordered_import_headers([
        row("Root", [("Bridge", True, False, False), ("Bridge", False, True, True),
                     ("Bridge", False, False, True)]),
        row("Bridge", [("Leaf", False, False, False)]), row("Leaf", []),
    ])


class ImportPathReplayTests(unittest.TestCase):
    def test_positions_need_recorded_modular_headers(self):
        graph = fixture()
        for positions in ([-1], [3], [0, 1]):
            with self.subTest(positions=positions), self.assertRaisesRegex(ValueError, "no import at position"):
                resolve_path(graph.get, "Root", positions)
        graph["Leaf"]["moduleSystem"] = False
        with self.assertRaisesRegex(ValueError, "modular header for Leaf"):
            resolve_path(graph.get, "Root", [0, 0])
        del graph["Leaf"]
        with self.assertRaisesRegex(ValueError, "modular header for Leaf"):
            resolve_path(graph.get, "Root", [0, 0])

    @unittest.skipUnless(os.environ.get("CETTA_BIN"), "set CETTA_BIN to run the authored module")
    def test_authored_paths_distinguish_repeated_imports_and_ir_only_access(self):
        graph = fixture()
        cases = [
            ([], (True, True, True, False)),
            ([0, 0], (False, False, False, False)),
            ([1, 0], (True, False, False, True)),
            ([2, 0], (False, False, False, True)),
        ]
        for slots, expected in cases:
            with self.subTest(slots=slots):
                names, edges = resolve_path(graph.get, "Root", slots)
                self.assertEqual(names, ["Root", "Bridge", "Leaf"] if slots else ["Root"])
                view, _ = replay(Path(os.environ["CETTA_BIN"]).resolve(), edges, 100000)
                self.assertEqual((view["has_data"], view["reads_private"], view["reexports"],
                                  view["requests_meta_ir"]), expected)

    @unittest.skipUnless(os.environ.get("CETTA_BIN"), "set CETTA_BIN to run the authored module")
    def test_exhausted_rewrite_budget_cannot_certify_a_view(self):
        _, edges = resolve_path(fixture().get, "Root", [1, 0])
        with self.assertRaisesRegex(ValueError, "resource_limit"):
            replay(Path(os.environ["CETTA_BIN"]).resolve(), edges, 1)


if __name__ == "__main__":
    unittest.main()
