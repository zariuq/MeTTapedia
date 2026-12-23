module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.PeanoTheory

/-!
# The clauses of the table state the table

`table_states`: the clauses that are computed from the definitions and axioms of `peano` state these definitions and
axioms, and leave none out. So `agreement` holds for `tablePage`.

Only numbers are allowed as dummy variables (`dummy_sort`): the sorts of formulas and of sets are strict.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness (DummyAllowedVal)

theorem nat_allowed : DummyAllowedVal peano nat := ⟨{}, by kernel_rfl, rfl, rfl⟩

theorem sorts_strict : ∀ p ∈ peano.sorts, p.2.strict = false → p.1 = nat := by decide +kernel

/-- **Only numbers are allowed as dummy variables.** -/
theorem dummy_sort {s : Nat} (allowed : DummyAllowedVal peano s) : s = nat :=
  allowed.elim fun _ h => sorts_strict _ (lookup_mem h.1) h.2.1

theorem definitions_numbered : ∀ p ∈ peano.definitions, ∃ j : Fin 6, defined j = p.1 := by decide +kernel

theorem axioms_numbered : ∀ p ∈ peano.theorems, p.1 < 26 := by decide +kernel

theorem axiom_known : ∀ k : Fin 26, peano.theoremSignature k.val = some (axiomAt k.val) := by
  intro k
  fin_cases k <;> kernel_rfl

theorem axioms_found : ∀ k : Fin 26, (axiomOf k.val).isSome = true := by
  intro k
  fin_cases k <;> kernel_rfl

/-- The axioms bind numbers only. -/
theorem axioms_bind : ∀ k : Fin 26, ∀ x ∈ boundPositions (axiomAt k.val).arguments, sortAt (axiomAt k.val).arguments x = nat := by
  decide +kernel

/-- **The computed clauses state the table.** -/
theorem table_states : tablePage.States peano where
  definitions c mem := by
    obtain ⟨j, found⟩ := (mem_definitions (c := c)).mp mem
    obtain ⟨body, known, clause⟩ := Option.bind_eq_some_iff.mp found
    exact (definitionClause_states peano_uses peano_admitted.sound.defined known clause).2
  every_definition f body known := by
    obtain ⟨j, here⟩ := definitions_numbered _ (lookup_mem known)
    obtain rfl : defined j = f := here
    obtain ⟨_, c, _, found, _⟩ := definitions_compared j
    obtain ⟨body, known, clause⟩ := Option.bind_eq_some_iff.mp found
    exact ⟨c, mem_definitions.mpr ⟨j, found⟩,
      (definitionClause_states peano_uses peano_admitted.sound.defined known clause).1⟩
  axioms c mem := by
    obtain ⟨k, found⟩ := mem_table_axioms.mp mem
    exact ⟨k.val, axiomAt k.val, axiom_known k, axiomClause_states peano_uses found⟩
  every_axiom index decl known := by
    have small : index < 26 := axioms_numbered _ (lookup_mem known)
    obtain ⟨c, found⟩ := Option.isSome_iff_exists.mp (axioms_found ⟨index, small⟩)
    obtain rfl : axiomAt index = decl := Option.some.inj ((axiom_known ⟨index, small⟩).symm.trans known)
    exact ⟨c, mem_table_axioms.mpr ⟨⟨index, small⟩, found⟩, axiomClause_states peano_uses found⟩
  sorts c mem x bound _ := by
    obtain ⟨k, found⟩ := mem_table_axioms.mp mem
    have arguments : c.arguments = (axiomAt k.val).arguments := (axiomClause_states peano_uses found).arguments
    rw [arguments] at bound ⊢
    rw [axioms_bind k x bound]
    exact nat_allowed

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
