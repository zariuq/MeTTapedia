module

public import Mettapedia.Logic.MarkovLogicInfiniteUniqueness

/-!
# Influence under expansion of clause occurrences

An expansion partitions the finite support into fibres. A fibre retains the
atom set of its old clause and splits its absolute log-weight. Thus every
weighted sum that observes only the atom set has the same value.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.MarkovLogicInfiniteUniqueness.ClassicalInfiniteGroundMLNSpec

open scoped BigOperators
open Mettapedia.Logic.MarkovLogicInfiniteSpecification

variable {Atom OldId NewId : Type*} [DecidableEq Atom] [DecidableEq OldId] [DecidableEq NewId]

/-- Split each clause into distinct occurrences with the same atom support. -/
structure InfluenceExpansion
    (old : ClassicalInfiniteGroundMLNSpec Atom OldId)
    (new : ClassicalInfiniteGroundMLNSpec Atom NewId) where
  fibre : OldId → Finset NewId
  support : ∀ a : Atom, new.regionSupport ({a} : Region Atom) =
    (old.regionSupport ({a} : Region Atom)).biUnion fibre
  disjoint : ∀ a : Atom, Set.PairwiseDisjoint (↑(old.regionSupport ({a} : Region Atom))) fibre
  atoms : ∀ j k, k ∈ fibre j → (new.clause k).atoms = (old.clause j).atoms
  weight : ∀ j, ∑ k ∈ fibre j, |new.logWeight k| = |old.logWeight j|

namespace InfluenceExpansion

variable {old : ClassicalInfiniteGroundMLNSpec Atom OldId}
variable {new : ClassicalInfiniteGroundMLNSpec Atom NewId}

theorem sum_support (expansion : InfluenceExpansion old new) (a : Atom)
    (observe : Finset Atom → ℝ) :
    (∑ k ∈ new.regionSupport ({a} : Region Atom), observe (new.clause k).atoms * |new.logWeight k|) =
      ∑ j ∈ old.regionSupport ({a} : Region Atom), observe (old.clause j).atoms * |old.logWeight j| := by
  rw [expansion.support a, Finset.sum_biUnion (expansion.disjoint a)]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ k ∈ expansion.fibre j, observe (old.clause j).atoms * |new.logWeight k| :=
      Finset.sum_congr rfl fun k member => by rw [expansion.atoms j k member]
    _ = _ := by rw [← Finset.mul_sum, expansion.weight]

theorem atomTotalInfluence_eq (expansion : InfluenceExpansion old new) (a : Atom) :
    new.atomTotalInfluence a = old.atomTotalInfluence a :=
  expansion.sum_support a (fun atoms => ((atoms.card - 1 : Nat) : ℝ))

theorem pairwiseInfluence_eq (expansion : InfluenceExpansion old new) (a b : Atom) :
    new.pairwiseInfluence a b = old.pairwiseInfluence a b := by
  simpa only [pairwiseInfluence, ite_mul, one_mul, zero_mul] using
    expansion.sum_support a (fun atoms => if b ∈ atoms.erase a then 1 else 0)

end InfluenceExpansion

/-- The row sum of the Dobrushin coefficients is half the total influence. -/
theorem dobrushinRowSum_eq_half_total (M : ClassicalInfiniteGroundMLNSpec Atom OldId)
    (a : Atom) :
    (∑ b ∈ M.atomInteractionNeighborhood a, M.pairwiseDobrushinCoefficient a b) =
      (1 / 2 : ℝ) * M.atomTotalInfluence a := by
  rw [M.atomTotalInfluence_eq_sum_pairwiseInfluence, Finset.mul_sum]
  rfl

theorem paperUniformSmallTotalInfluence_iff_total (M : ClassicalInfiniteGroundMLNSpec Atom OldId) :
    M.PaperUniformSmallTotalInfluence ↔
      ∃ bound : ℝ, 0 ≤ bound ∧ bound < 2 ∧ ∀ a : Atom, M.atomTotalInfluence a ≤ bound := by
  constructor
  · rintro ⟨bound, nonneg, small, rows⟩
    refine ⟨2 * bound, by linarith, by linarith, ?_⟩
    intro a
    have row := rows a
    rw [M.dobrushinRowSum_eq_half_total a] at row
    linarith
  · rintro ⟨bound, nonneg, small, totals⟩
    refine ⟨bound / 2, by linarith, by linarith, ?_⟩
    intro a
    rw [M.dobrushinRowSum_eq_half_total a]
    linarith [totals a]

theorem InfluenceExpansion.paperUniformSmallTotalInfluence_iff
    {old : ClassicalInfiniteGroundMLNSpec Atom OldId}
    {new : ClassicalInfiniteGroundMLNSpec Atom NewId} (expansion : InfluenceExpansion old new) :
    new.PaperUniformSmallTotalInfluence ↔ old.PaperUniformSmallTotalInfluence := by
  simp only [paperUniformSmallTotalInfluence_iff_total, expansion.atomTotalInfluence_eq]

end Mettapedia.Logic.MarkovLogicInfiniteUniqueness.ClassicalInfiniteGroundMLNSpec
