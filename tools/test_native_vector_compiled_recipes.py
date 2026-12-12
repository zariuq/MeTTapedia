import unittest

from native_vector_compiled_recipes import MODULE, SlotDemand, emit_chunks, find_site, share_compiled_recipes, slot_demand
from share_native_vector_evidence import expand_private_replay, format_private_replay


def bundle(scope, depth=40):
    rows = [f"  e1 : C {scope} := .refl (term)"]
    rows.extend(f"  e{i} : C {scope} := .symm (e{i-1})" for i in range(2, depth + 1))
    rows.append(f"  e{depth+1} : T {scope} := .convert (type) (universe) (proof) (formation) (e{depth})")
    return f"""declare_private_scoped_replay [
{",\n".join(rows)}
]

"""


class CompiledRecipesTest(unittest.TestCase):
    def test_slot_demand_respects_last_reads_and_requested_row_identity(self):
        refs = [[], [], [0, 1], [2, 2]]
        self.assertEqual(slot_demand(refs, [3, 80, 3]), SlotDemand(3, 2, 2, (0, 1)))
        self.assertEqual(slot_demand([[], [0], [1]], [2]), SlotDemand(2, 1, 1, (0,)))
        self.assertEqual(slot_demand([[], [0], [1]], [0, 2]), SlotDemand(3, 2, 2, (0, 1)))
        self.assertEqual(slot_demand([[], []], []), SlotDemand(1, 1, 0, ()))
        self.assertEqual(slot_demand([], [2, 2]), SlotDemand(0, 0, 0, ()))
        with self.assertRaisesRegex(ValueError, "not an earlier row"):
            slot_demand([[0]], [])
        with self.assertRaisesRegex(ValueError, "negative output"):
            slot_demand([[]], [-1])

    def test_share_closed_recipe_and_regenerate(self):
        sources = {"First": bundle(2), "Second": bundle(5)}
        updated, support = share_compiled_recipes(
            sources, "", expand_private_replay, format_private_replay, minimum_uses=2
        )
        self.assertEqual(support.count("\ndef recipe_"), 1)
        self.assertIn("(terms.get ⟨0, by decide⟩)", support)
        for name, scope in (("First", 2), ("Second", 5)):
            self.assertNotIn(f"e1 : C {scope}", updated[name])
            self.assertIn(f"private def e40 : C {scope} :=\n  {MODULE}.recipe_", updated[name])
            self.assertIn("(term)", updated[name])
        self.assertEqual(
            share_compiled_recipes(
                updated, support, expand_private_replay, format_private_replay, minimum_uses=2
            ),
            (updated, support),
        )

        # A newly encountered use of an installed recipe keeps its original body.
        legacy_support = support.replace("(terms.get ⟨0, by decide⟩)", "terms[0]")
        self.assertNotEqual(legacy_support, support)
        self.assertEqual(
            share_compiled_recipes(
                sources, legacy_support, expand_private_replay, format_private_replay, minimum_uses=2
            ),
            (updated, legacy_support),
        )

    def test_reject_escaping_and_ill_scoped_references(self):
        bodies = {"e1": ("C 2", ".refl (term)"), "e2": ("C 2", ".symm (e1)")}
        offsets = {"e1": 0, "e2": 1}
        uses = {"e1": {"e2"}}
        self.assertIsNotNone(find_site("Test", "e2", bodies, offsets, uses))
        self.assertIsNone(find_site("Test", "e2", bodies, offsets, {"e1": {"e2", "elsewhere"}}))
        self.assertIsNone(find_site("Test", "e2", bodies, {"e1": 2, "e2": 1}, uses))
        self.assertIsNone(find_site("Test", "e2", {**bodies, "e1": ("C 1", ".refl (term)")}, offsets, uses))

    def test_chunks_return_only_codes_needed_later(self):
        rows = [(".single", (0,))] + [(".symm", (i - 1,)) for i in range(1, 130)]
        chunked = emit_chunks(rows)
        self.assertIn("row64 : Code Head RootCode n := Code.symm block0[0]", chunked)
        self.assertIn("row128 : Code Head RootCode n := Code.symm block1[0]", chunked)
        for index in (63, 127, 129):
            self.assertIn(f"⟨#[row{index}], rfl⟩", chunked)

    def test_skip_recipe_without_net_savings(self):
        sources = {"First": bundle(2, depth=2), "Second": bundle(5, depth=2)}
        self.assertEqual(
            share_compiled_recipes(
                sources, "", expand_private_replay, format_private_replay, minimum_uses=2
            ),
            (sources, ""),
        )


if __name__ == "__main__":
    unittest.main()
