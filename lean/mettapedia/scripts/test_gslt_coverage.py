"""Mutation controls for declaration, context and native coverage."""

import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

from check_gslt_coverage import strict_selectors
from gslt_applications import Index, inventory_delta, verify_contexts, write_table


class ReadingCounts(unittest.TestCase):
    def test_selectors_and_supplied_arguments(self):
        source = "module/Join.module"
        data = {source: {"imports": [], "theories": [
            {"name": "T", "params": []},
            {"name": "Join", "params": [["x", ["T"]], ["y", ["T"]]]}]}}
        options = SimpleNamespace(gslt_source=Path("."), library=[])
        index = Index(options, {source: Path(source)}, data, [(source, "Use.module", "All", "(f)")])
        rows = [dict(file=source, selector=name, parameters=str(arity))
                for name, arity in [("", 0), ("T", 0), ("Join", 2)]]
        rows.append(dict(file=source, selector="All", application="Use.module", parameters="0", notation="(f)"))
        tested = [(source, "Join", "independent", "Join(T(),T())"),
                  (source, "Join", "shared", "let witness0 = T() in Join(witness0,witness0)")]
        self.assertEqual(inventory_delta(index, rows, tested), [])
        for i in range(len(rows)):
            self.assertTrue(inventory_delta(index, rows[:i] + rows[i + 1:], tested))
            self.assertTrue(inventory_delta(index, rows + [rows[i]], tested))
        for i, changed in [(2, {"parameters": "1"}), (3, {"notation": "(g)"})]:
            self.assertTrue(inventory_delta(index, rows[:i] + [rows[i] | changed] + rows[i + 1:], tested))
        self.assertTrue(inventory_delta(index, rows, tested[:1]))
        replaced = [tested[0], (*tested[1][:3], tested[0][3])]
        self.assertTrue(inventory_delta(index, rows, replaced))

    def test_incomplete_supply(self):
        source = "fixtures/modules/gslt/GenericInstance.module"
        request = (source, "Processes", "independent", "Processes(Channels(Names()))")
        failure = '(lowering (gslt:refused "the rewrite needs a source formation for its carrier occurrences" "Emit"))'
        row = (*request, "review-refusal", "unresolved dependent movement or inference", failure)
        with tempfile.TemporaryDirectory() as temp:
            options = SimpleNamespace(work=Path(temp))
            seen = {request[:2]: {"authored"}}
            self.assertTrue(verify_contexts(options, [row], seen))
            self.assertFalse(verify_contexts(options, [row], {request[:2]: set()}))
            wrong = (*row[:-1], failure.replace("Emit", "Other"))
            self.assertFalse(verify_contexts(options, [wrong], seen))
            self.assertFalse(verify_contexts(options, [(*request, "checked", "", "")], seen))

    def test_library_selection(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "module").mkdir()
            name = "module/T.module"
            (root / name).write_text("Module T { Theory A() {} Theory B() {} }")
            options = SimpleNamespace(gslt_source=root, work=root, strict_ledger=root / "coverage.tsv")
            corpus = SimpleNamespace(FIXTURES=root / "fixtures", TYPED_ENTRIES={},
                                     entry_point=lambda _, __, path, pick: (path, pick, "()"))
            write_table(root / "readings.tsv", ["file", "application", "selector", "notation", "status"],
                        [(name, "", "", "()", "needs-selector"), (name, "", "A", "()", "checked"),
                         (name, "", "B", "()", "checked")])

            def check(rows):
                write_table(options.strict_ledger, ["source", "theory", "result", "interpreted_in"], rows)
                return strict_selectors(options, corpus)

            rows = [(name, pick, "formation", "") for pick in ["A", "B"]]
            self.assertTrue(check(rows))
            self.assertFalse(check(rows[:1]))
            self.assertFalse(check([rows[0], (name, "B", "timeout", "")]))
            with self.assertRaises(ValueError):
                check([rows[0], rows[0]])
            with self.assertRaises(ValueError):
                check([rows[0], (name, "B", "formation", "Other.module B")])


if __name__ == "__main__":
    unittest.main()
