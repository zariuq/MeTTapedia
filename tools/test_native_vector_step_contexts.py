import unittest

from native_vector_step_contexts import (
    CONTEXT_MODULE,
    SYNTAX_MODULE,
    read_contexts,
    share_step_contexts,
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


if __name__ == "__main__":
    unittest.main()
