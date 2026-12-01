#!/usr/bin/env python3
"""Unit tests for the exact position-anchored Lean 4.36 deprecation rewriter."""

from __future__ import annotations

import importlib.util
import tempfile
import unittest
from pathlib import Path

SPEC = importlib.util.spec_from_file_location(
    "fix_deprecations", Path(__file__).with_name("fix_deprecations.py")
)
mod = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(mod)


def make_hint(old: str, new: str) -> str:
    return "".join(c + "\u0335" for c in old) + "".join(c + "\u0332" for c in new)


class FixDeprecationsTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        (self.root / "Mettapedia").mkdir(parents=True)

    def test_parse_diff_hint(self) -> None:
        hint = "i\u0335f\u0335_\u0335p\u0335o\u0335s\u0335i\u0332t\u0332e\u0332_\u0332e\u0332q\u0332_\u0332l\u0332e\u0332f\u0332t\u0332"
        self.assertEqual(mod.parse_diff_hint(hint), ("if_pos", "ite_eq_left"))

    def test_multiple_edits_same_line_right_to_left(self) -> None:
        src = self.root / "Mettapedia/Example.lean"
        src.write_text("theorem t : True := by rw [if_pos, if_neg]\n", encoding="utf-8")
        log = self.root / "build.log"
        log.write_text(
            "warning: Mettapedia/Example.lean:1:27: `if_pos` has been deprecated: Use `ite_eq_left` instead\n\n"
            f"Hint: Replace the deprecated name:\n  {make_hint('if_pos', 'ite_eq_left')}\n"
            "warning: Mettapedia/Example.lean:1:35: `if_neg` has been deprecated: Use `ite_eq_right` instead\n\n"
            f"Hint: Replace the deprecated name:\n  {make_hint('if_neg', 'ite_eq_right')}\n",
            encoding="utf-8",
        )
        edits, counts, skipped = mod.collect_edits([log], self.root, "Mettapedia/")
        self.assertEqual(skipped, 0)
        self.assertEqual(sum(counts.values()), 2)
        files_changed, total = mod.apply_edits(edits, dry_run=True)
        self.assertEqual((files_changed, total), (1, 2))
        self.assertIn("if_pos", src.read_text(encoding="utf-8"))
        files_changed, total = mod.apply_edits(edits, dry_run=False)
        self.assertEqual((files_changed, total), (1, 2))
        self.assertEqual(
            src.read_text(encoding="utf-8"),
            "theorem t : True := by rw [ite_eq_left, ite_eq_right]\n",
        )

    def test_dot_notation_root_replacement_is_skipped_by_default(self) -> None:
        src = self.root / "Mettapedia/Dot.lean"
        src.write_text("example (h : True) := h.old_dot\n", encoding="utf-8")
        log = self.root / "build.log"
        log.write_text(
            "warning: Mettapedia/Dot.lean:1:24: `Foo.old_dot` has been deprecated: Use `new_root` instead\n\n"
            f"Hint: Replace the deprecated name:\n  {make_hint('old_dot', 'new_root')}\n",
            encoding="utf-8",
        )
        edits, counts, skipped = mod.collect_edits([log], self.root, "Mettapedia/")
        self.assertEqual(sum(counts.values()), 0)
        self.assertEqual(skipped, 1)

    def test_prefix_filter_ignores_external_files(self) -> None:
        ext = self.root / "Other/File.lean"
        ext.parent.mkdir(parents=True)
        ext.write_text("example := if_pos\n", encoding="utf-8")
        log = self.root / "build.log"
        log.write_text(
            "warning: Other/File.lean:1:11: `if_pos` has been deprecated: Use `ite_eq_left` instead\n\n"
            f"Hint: Replace the deprecated name:\n  {make_hint('if_pos', 'ite_eq_left')}\n",
            encoding="utf-8",
        )
        edits, counts, _ = mod.collect_edits([log], self.root, "Mettapedia/")
        self.assertEqual(len(edits), 0)
        self.assertEqual(sum(counts.values()), 0)


if __name__ == "__main__":
    unittest.main()
