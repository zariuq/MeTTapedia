import re
import unittest

from share_native_vector_evidence import (
    MODULE,
    PRESENTATION,
    REPLAY_MODULE,
    REPLAY_MODULE_HEADER,
    REPLAY_ROWS_IMPORT,
    SYNTAX_MODULE_HEADER,
    SYNTAX_ROWS_HEADER,
    SYNTAX_SCHEDULE_HEADER,
    expand_private_replay,
    format_private_replay,
    format_syntax_table,
    modular_syntax_header,
    modular_table_header,
    read_constructor,
    read_syntax_table,
    replay_template_entries,
)


class ScopedSyntaxTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        declarations = {}
        term = f"{PRESENTATION}.Tm"
        body = f"{term}.lam ({term}.app ({term}.var 0) ({term}.var 2))"
        for arity in range(3, 9):
            read_constructor(body, f"Tower.Tm {arity}", declarations)
        cls.declarations = declarations
        cls.syntax = SYNTAX_ROWS_HEADER + format_syntax_table(declarations) + f"end {MODULE}\n"

    def test_readback_preserves_order_and_scope(self):
        self.assertIn("declare_tower_syntax", self.syntax)
        self.assertIn("(extra) :", self.syntax)
        self.assertEqual(list(read_syntax_table(self.syntax).items()), list(self.declarations.items()))

    def test_explicit_declaration_layout_is_still_readable(self):
        declarations = {}
        body = f"{PRESENTATION}.Tm.var 0"
        name = read_constructor(body, "Tower.Tm 1", declarations)
        source = SYNTAX_MODULE_HEADER + f"def {name} : Tower.Tm 1 :=\n{body}\n\nend {MODULE}\n"
        self.assertEqual(read_syntax_table(source), declarations)

    def test_missing_row_separator_is_rejected(self):
        malformed = self.syntax.replace(",\n", "\n", 1)
        self.assertNotEqual(malformed, self.syntax)
        with self.assertRaisesRegex(ValueError, "invalid scoped syntax row"):
            read_syntax_table(malformed)

    def test_weakening_argument_must_match_the_declared_scope(self):
        expression = r"( := term_[0-9a-f]{20} )(\d+)(?=,?$)"
        wrong = re.sub(expression, lambda row: row[1] + str(int(row[2]) + 1),
                       self.syntax, count=1, flags=re.M)
        self.assertNotEqual(wrong, self.syntax)
        with self.assertRaisesRegex(ValueError, "invalid scope instance"):
            read_syntax_table(wrong)

    def test_an_instance_needs_its_scope_plan(self):
        wrong = re.sub(r"( := term_)[0-9a-f]{20}", r"\g<1>" + "0" * 20, self.syntax, count=1)
        self.assertNotEqual(wrong, self.syntax)
        with self.assertRaisesRegex(ValueError, "invalid scope instance"):
            read_syntax_table(wrong)

    def test_a_coordinate_must_fit_its_scope(self):
        with self.assertRaisesRegex(ValueError, "variable outside the certificate's scope"):
            read_constructor(f"{PRESENTATION}.Tm.var 2", "Tower.Tm 2", {})


class ScheduledSyntaxTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.declarations = {}
        term = f"{PRESENTATION}.Tm"
        for arity in range(3, 140):
            for variable in (0, 1):
                read_constructor(f"{term}.lam ({term}.var {variable})", f"Tower.Tm {arity}", cls.declarations)
        cls.source = (SYNTAX_SCHEDULE_HEADER + format_syntax_table(cls.declarations, schedule=True)
                      + f"end {MODULE}\n")

    def test_interleaved_aliases_preserve_order_across_chunks(self):
        self.assertIn("towerRows at 128 take ", self.source)
        self.assertEqual(list(read_syntax_table(self.source).items()), list(self.declarations.items()))

    def test_module_rows_share_the_same_scoped_nodes(self):
        body = format_syntax_table(self.declarations, schedule=True, public_templates=True)
        source = modular_syntax_header(SYNTAX_SCHEDULE_HEADER) + body + f"end {MODULE}\n"
        self.assertIn("public meta import ", source)
        self.assertIn("  public term_", body)
        self.assertEqual(list(read_syntax_table(source).items()), list(self.declarations.items()))

    def test_public_modifier_requires_a_scope_template(self):
        body = format_syntax_table(self.declarations, public_templates=True)
        wrong = body.replace("  syntax_", "  public syntax_", 1)
        self.assertNotEqual(wrong, body)
        source = modular_syntax_header(SYNTAX_ROWS_HEADER) + wrong + f"end {MODULE}\n"
        with self.assertRaisesRegex(ValueError, "invalid scoped syntax row"):
            read_syntax_table(source)

    def test_duplicate_alias_position_is_rejected(self):
        slots = list(re.finditer(r"\d+(?=: syntax_[0-9a-f]{20} @ )", self.source))
        first, second = slots[:2]
        malformed = self.source[:second.start()] + first[0] + self.source[second.end():]
        with self.assertRaisesRegex(ValueError, "duplicate or out-of-range syntax alias position"):
            read_syntax_table(malformed)

    def test_reordered_chunk_is_rejected(self):
        malformed = self.source.replace("towerRows at 128 take ", "towerRows at 129 take ", 1)
        with self.assertRaisesRegex(ValueError, "syntax chunks must follow the registered order"):
            read_syntax_table(malformed)


class ScopedReplayTests(unittest.TestCase):
    def test_legacy_replay_reader_rejects_unaccounted_declarations(self):
        name = "replay_" + "a" * 20
        header = REPLAY_MODULE_HEADER.replace(REPLAY_ROWS_IMPORT, "")
        declaration = f"def {name} : T RootCode 0 :=\n.var\n\n"
        footer = f"end {REPLAY_MODULE}\n"
        self.assertEqual(list(replay_template_entries(header + declaration + footer)),
                         [(name, "T", "0", ".var")])
        with self.assertRaisesRegex(ValueError, "unexpected replay declaration"):
            list(replay_template_entries(header + declaration + "def omitted := 1\n" + footer))

    def test_module_replay_table_preserves_scope_and_visibility(self):
        name = "replay_" + "a" * 20
        declaration = f"declare_scoped_replay (RootCode) [\n  {name} : T 0 := .var\n]\n\n"
        source = modular_table_header(REPLAY_MODULE_HEADER) + declaration + f"end {REPLAY_MODULE}\n"
        self.assertEqual(list(replay_template_entries(source)), [(name, "T", "0", ".var")])
        with self.assertRaisesRegex(ValueError, "unexpected replay module header"):
            list(replay_template_entries(source.replace("@[expose] public section", "public section")))

    def test_private_replay_layout_keeps_code_family_and_binding_order(self):
        body = ("private def e2 : T 3 :=\n.var\n\n"
                "private def e3 : T 3 :=\n.cumul (sort) (e2)\n\n")
        source = "import Example\n\n" + body
        packed = format_private_replay(source)
        self.assertIn("declare_private_scoped_replay", packed)
        self.assertEqual(expand_private_replay(packed), "import Example\n" + REPLAY_ROWS_IMPORT + "\n" + body)
        self.assertEqual(format_private_replay(expand_private_replay(packed)), packed)

    def test_malformed_private_replay_scope_is_rejected(self):
        source = "\ndeclare_private_scoped_replay [\n  e2 : T 3 := .var,\n  e3 : T n := .var\n]\n\n"
        with self.assertRaisesRegex(ValueError, "invalid scoped syntax row"):
            expand_private_replay(source)


if __name__ == "__main__":
    unittest.main()
