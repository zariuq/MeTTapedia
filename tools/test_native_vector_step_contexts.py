import unittest

from native_vector_step_contexts import (
    CONTEXT_END,
    CONTEXT_HEADER,
    CONTEXT_MODULE,
    SYNTAX_MODULE,
    instantiate_path,
    modular_table_header,
    read_contexts,
    render_context,
    render_table,
    share_step_contexts,
    signature,
)


class StepContextTests(unittest.TestCase):
    @staticmethod
    def fixture():
        term = f"{SYNTAX_MODULE}.syntax_" + "a" * 20
        return (
            "import Some.Syntax\n\n"
            f"private def e1 : S 4 :=\n.root (first)\n\n"
            f"private def e2 : S 3 :=\n.congPiCod ({term}) (e1)\n\n"
            f"private def e3 : S 2 :=\n.congLam (e2)\n\n"
            f"private def e4 : S 4 :=\n.root (second)\n\n"
            f"private def e5 : S 3 :=\n.congPiCod ({term}) (e4)\n\n"
            f"private def e6 : S 2 :=\n.congLam (e5)\n\n"
            f"private def e7 : S 4 :=\n.root (third)\n\n"
            f"private def e8 : S 3 :=\n.congPiCod ({term}) (e7)\n\n"
            f"private def e9 : S 2 :=\n.congLam (e8)\n\n"
            "def result := (e3, e6, e9)\n"
        )

    def test_exact_order_and_scope_round_trip(self):
        output, table = share_step_contexts({"example": self.fixture()}, "")
        name, path = next(iter(read_contexts(table).items()))
        self.assertEqual([(frame.outer, frame.inner) for frame in path], [(2, 3), (3, 4)])
        self.assertIn(f"{CONTEXT_MODULE}.{name} e1", output["example"])
        self.assertIn(f"{CONTEXT_MODULE}.{name} e4", output["example"])
        self.assertIn(f"{CONTEXT_MODULE}.{name} e7", output["example"])
        self.assertEqual(share_step_contexts(output, table), (output, table))

    def test_existing_scope_is_checked(self):
        _, table = share_step_contexts({"example": self.fixture()}, "")
        with self.assertRaisesRegex(ValueError, "misplaced binder"):
            read_contexts(table.replace("step : S RootCode 4", "step : S RootCode 3"))

    def test_intermediate_with_other_users_is_retained(self):
        body = self.fixture() + "def reused := e2\n"
        output, _ = share_step_contexts({"example": body}, "")
        self.assertIn("private def e2", output["example"])
        self.assertIn("def reused := e2", output["example"])

    def test_existing_contexts_compose_without_retaining_single_use_steps(self):
        first, table = share_step_contexts({"example": self.fixture()}, "")
        source = first["example"].replace(
            "def result := (e3, e6, e9)\n",
            "".join(f"private def e{outer} : S 1 :=\n.congLam (e{inner})\n\n"
                    for outer, inner in [(10, 3), (11, 6), (12, 9)]) +
            "def result := (e10, e11, e12)\n",
        )
        output, composed = share_step_contexts({"example": source}, table)
        name, path = next(iter(read_contexts(composed).items()))
        self.assertEqual([(frame.outer, frame.inner) for frame in path], [(1, 2), (2, 3), (3, 4)])
        self.assertIn(f"{CONTEXT_MODULE}.{name} e1", output["example"])
        self.assertNotIn("private def e3", output["example"])
        self.assertEqual(share_step_contexts(output, composed), (output, composed))

    @staticmethod
    def paths_at_different_scopes():
        constructors = (".congPiCod", ".congPiDom", ".congSigmaCod", ".congAppFun")
        paths = (instantiate_path(constructors, ambient,
                 tuple(f"{SYNTAX_MODULE}.syntax_{(4 * ambient + i):020x}" for i in range(4)))
                 for ambient in range(1, 7))
        return {signature(path): path for path in paths}

    def test_share_one_typed_path_at_distinct_ambient_scopes(self):
        paths = self.paths_at_different_scopes()
        old = CONTEXT_HEADER + "".join(render_context(name, path) for name, path in paths.items()) + CONTEXT_END
        shared = render_table(paths)
        self.assertEqual(shared.count("private def path_"), 1)
        self.assertIn("(sibling1 : Tower.Tm (ambient + 2))", shared)
        self.assertLess(shared.count("\n"), old.count("\n"))
        self.assertEqual(read_contexts(old), paths)
        self.assertEqual(read_contexts(shared), paths)
        self.assertEqual(render_table(read_contexts(shared)), shared)

    def test_module_round_trip_keeps_exposed_path_templates(self):
        contexts = self.paths_at_different_scopes()
        header = modular_table_header(CONTEXT_HEADER)
        source = render_table(contexts, header=header)
        self.assertIn("\ndef path_", source)
        self.assertEqual(read_contexts(source), contexts)
        self.assertEqual(render_table(read_contexts(source), header=header), source)
        with self.assertRaisesRegex(ValueError, "invalid congruence path template"):
            read_contexts(source.replace("\ndef path_", "\nprivate def path_", 1))

    def test_typed_template_disallows_a_changed_sibling_scope(self):
        shared = render_table(self.paths_at_different_scopes())
        changed = shared.replace("(sibling1 : Tower.Tm (ambient + 2))", "(sibling1 : Tower.Tm ambient)")
        with self.assertRaisesRegex(ValueError, "invalid congruence path template"):
            read_contexts(changed)

    def test_equal_scope_siblings_cannot_trade_places(self):
        shared = render_table(self.paths_at_different_scopes())
        row = next(line for line in shared.splitlines() if line.startswith("  path_"))
        arguments = row.split()
        arguments[4], arguments[6] = arguments[6], arguments[4]
        changed = shared.replace(row, "  " + " ".join(arguments), 1)
        with self.assertRaisesRegex(ValueError, "does not match its signature"):
            read_contexts(changed)


if __name__ == "__main__":
    unittest.main()
