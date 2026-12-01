import unittest

from share_native_vector_evidence import (
    HEAD,
    MODULE,
    TYPING_CONTEXT_END,
    TYPING_CONTEXT_HEADER,
    candidates,
    definition,
    nodes_in,
    read_typing_contexts,
)


class TypingContextTests(unittest.TestCase):
    head = f"{MODULE}.syntax_" + "0" * 20

    def certificate(self, scope):
        return f"""private abbrev S (n : Nat) := StructuralConversionCode.StepCode Tower.Head Example.Code n
private abbrev T (n : Nat) := StructuralTypingReplay.Code Tower.Head C n
private abbrev X (n : Nat) := StructuralTypingReplay.ContextCode Tower.Head C n

private def e1 : T {scope} :=
.headType

private def e2 : T {scope + 1} :=
.headType

private def e3 : T {scope} :=
.piForm ({self.head}) ({self.head}) (e1) (e2)

"""

    def test_plan_reuses_scope_offsets_and_a_repeated_input(self):
        known = {self.head: HEAD}
        (left, (_, left_args, left_scope, _, _)), = candidates(self.certificate(2), known)
        (right, (_, right_args, right_scope, _, _)), = candidates(self.certificate(5), known)
        self.assertEqual(left, right)
        self.assertEqual((left_args, right_args), ((self.head,), (self.head,)))
        self.assertEqual((left_scope, right_scope), (2, 5))

    def test_binder_rejects_the_outer_code_as_its_body(self):
        invalid = self.certificate(5).replace("(e1) (e2)", "(e1) (e1)")
        with self.assertRaisesRegex(ValueError, "wrong binder scope or sort"):
            nodes_in(invalid, {self.head: HEAD})

    def test_table_rejects_a_different_constructor_with_the_same_type(self):
        (tree, _), = candidates(self.certificate(5), {self.head: HEAD})
        name, body = definition(tree)
        table = TYPING_CONTEXT_HEADER + body + TYPING_CONTEXT_END
        self.assertEqual(read_typing_contexts(table), {name: body})
        with self.assertRaisesRegex(ValueError, "Changed structure or scope"):
            read_typing_contexts(table.replace(".piForm", ".sigmaForm"))


if __name__ == "__main__":
    unittest.main()
