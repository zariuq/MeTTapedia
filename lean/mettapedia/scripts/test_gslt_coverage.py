"""Mutation controls for declaration, context and native coverage."""

import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

from check_gslt_coverage import (INTERFACE_FILE, INTERFACES, changed_readings, expected_requests, interface_agrees,
                                 strict_selectors, verify_applications)
from gslt_applications import Index, inventory_delta, summarize, supplied_requests, verify_contexts, write_table


class ReadingCounts(unittest.TestCase):
    def test_supply_requires_both_reasons_and_the_receiving_declarations(self):
        source = "module/LeanComputation.module"
        columns = ["file", "application", "selector", "notation", "status", "result", "detail", "message", "rules"]
        rows = [(source, "", name, "()", "review-refusal", "refused", f"no formed reading for {step}",
                 f'(lowering (gslt:refused "an inference calls an undeclared judgment" "{missing}"))', '[]')
                for name, step, missing in (("Typing", "SteppedStays", "stays"), ("Computation", "AtData", "way"))]
        rows.append((source, "", "Kernel", "()", "checked", "installed", "", "",
                     '["SteppedStays","AtData","WayCompared"]'))
        with tempfile.TemporaryDirectory() as temp:
            options = SimpleNamespace(work=Path(temp), only=r"^module/LeanComputation\.module$")

            def accepted(data):
                write_table(options.work / "readings.tsv", columns, data)
                return verify_applications(options, SimpleNamespace(APPLY="()"))

            self.assertTrue(accepted(rows))
            self.assertFalse(accepted(rows[1:]))
            self.assertFalse(accepted(rows + [rows[0]]))
            self.assertFalse(accepted(rows[:-1]))
            self.assertFalse(accepted(rows[:-1] + [(*rows[-1][:-1], '["SteppedStays","AtData"]')]))
            for col, value in ((4, "checked"), (6, "unrelated refusal"), (7, "another judgment")):
                replaced = (*rows[0][:col], value, *rows[0][col+1:])
                self.assertFalse(accepted([replaced] + rows[1:]))

    def test_open_interface_needs_the_checked_telescope(self):
        rows = [dict(file=INTERFACE_FILE, application="", selector=selector, notation="()", status="open-interface")
                for selector in INTERFACES]
        cases = [(INTERFACE_FILE, name) for name in ("NatVectors", "SearchTrees", "VectorTrees", "WrongVectors")]
        self.assertTrue(expected_requests(rows, "open-interface", cases, None))
        self.assertFalse(expected_requests(rows[1:], "open-interface", cases, None))
        self.assertFalse(expected_requests([*rows, rows[1]], "open-interface", cases, None))
        source = Path(INTERFACE_FILE)
        row = dict(selector="SearchTrees", obligations=['(telescope "Fold" (result "P"))'], rules=[])
        actual = ["(step one)", "(native-binder lam)", *row["obligations"], "(object-signature)"]
        self.assertTrue(interface_agrees(source, Path("."), row, actual))
        self.assertFalse(interface_agrees(Path("other") / source.name, Path("."), row, actual))
        self.assertFalse(interface_agrees(source, Path("."), row | {"selector": "NatVectors"}, actual))
        self.assertFalse(interface_agrees(source, Path("."), row | {"rules": ["Fold"]}, actual))
        self.assertFalse(interface_agrees(source, Path("."), row, actual + ["(rewrite X)"]))
        self.assertFalse(interface_agrees(source, Path("."), row, [s.replace('"P"', '"Q"') for s in actual]))

    def test_open_interface_cannot_supply_an_application(self):
        source = "examples/Use.module"
        data = {source: {"imports": [], "entry": None, "theories": [
            {"name": "T", "params": [], "body": ["extend", None]},
            {"name": "P", "params": [["x", ["T"]]], "body": ["extend", None]},
            {"name": "Use", "params": [], "body": ["apply", ["T"], []]}]}}
        columns = ["file", "application", "selector", "parameters", "notation", "status", "detail", "message"]
        tested = [(source, "P", "independent", "P(T())", "checked", "", "")]
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            options = SimpleNamespace(work=root, contexts=root / "readings.tsv", gslt_source=root, library=[])
            index = Index(options, {source: root / source}, data, [])
            for status, expected in (("checked", 0), ("open-interface", 1)):
                rows = [(source, "", name, 0, "()", "checked", "", "") for name in ("", "T")]
                rows.append((source, "", "P", 1, "()", "needs-arguments", "wrong number of arguments",
                             "another number of arguments than it takes"))
                rows.append((source, "", "Use", 0, "()", status, "", ""))
                write_table(options.contexts, columns, rows)
                self.assertEqual(summarize(options, index, tested, [], []), expected)

    def test_multiple_repairs_in_one_source(self):
        source = "repairs/short_forms.module"
        app = Path(source)
        default = (source, app, app, None, "()")
        repairs = (source, app, app, {"StepOutside", "RestBelow"}, "()")
        selected = supplied_requests([default, repairs])
        options = SimpleNamespace(gslt_source=Path("."), library=[])
        index = Index(options, {}, {}, selected)
        rows = [dict(file=source, application=app.name, selector=name, parameters="0")
                for name in ("RestBelow", "StepOutside")]
        self.assertEqual(inventory_delta(index, rows, []), [])
        self.assertTrue(inventory_delta(index, rows[:1], []))
        index.supplied = supplied_requests([repairs, repairs])
        self.assertTrue(inventory_delta(index, rows * 2, []))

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
        failure = '(lowering (gslt:refused "the sorts in this rewrite do not fit, or a name in it has none" "Emit"))'
        row = (*request, "review-refusal", "unresolved dependent movement or inference", failure)
        with tempfile.TemporaryDirectory() as temp:
            options = SimpleNamespace(work=Path(temp))
            seen = {request[:2]: {"authored"}}
            self.assertTrue(verify_contexts(options, [row], seen))
            self.assertFalse(verify_contexts(options, [row], {request[:2]: set()}))
            wrong = (*row[:-1], failure.replace("Emit", "Other"))
            self.assertFalse(verify_contexts(options, [wrong], seen))
            wrong_stage = (*row[:-1], failure.replace("lowering", "reader"))
            self.assertFalse(verify_contexts(options, [wrong_stage], seen))
            self.assertFalse(verify_contexts(options, [(*request, "checked", "", "")], seen))

    def test_earlier_readings(self):
        names = ["file", "application", "selector", "notation", "parameters", "status", "native", "result",
                 "parses", "rules", "obligations"]
        row = ("module/T.module", "", "T", "()", "0", "checked", "compiled", "installed", "1", "[]", "[]")
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            options = SimpleNamespace(work=root, earlier=root / "earlier.tsv")

            def check(before, after):
                write_table(options.earlier, names, before)
                write_table(root / "readings.tsv", names, after)
                kept = changed_readings(options)
                return kept, len((root / "changes.tsv").read_text().splitlines()) - 1

            other = (row[0], "", "U", *row[3:])
            self.assertEqual(check([row], [row]), (True, 0))
            self.assertEqual(check([row], [row, other]), (True, 1))
            self.assertEqual(check([row], [(*row[:9], '["Beta"]', "[]")]), (True, 1))
            self.assertEqual(check([row], [(*row[:5], "lean-gap", *row[6:])]), (False, 1))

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
