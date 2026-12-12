module

public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

namespace Mettapedia.ProbabilityTheory

open scoped ENNReal

/-- Uniform sampling of occurrences in a nonempty multiset, grouped by value. -/
noncomputable def empiricalPMF {α : Type*} [DecidableEq α]
    (samples : Multiset α) (nonempty : samples ≠ 0) : PMF α :=
  PMF.ofFinset (fun value => (samples.count value : ℝ≥0∞) / samples.card)
    samples.toFinset (by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, Multiset.toFinset_sum_count_eq]
      exact ENNReal.mul_inv_cancel
        (Nat.cast_ne_zero.mpr fun h => nonempty (Multiset.card_eq_zero.mp h))
        (ENNReal.natCast_ne_top _)) (by
      intro value absent
      simp [Multiset.count_eq_zero_of_notMem (fun mem => absent (Multiset.mem_toFinset.mpr mem))])

@[simp] theorem empiricalPMF_apply {α : Type*} [DecidableEq α]
    (samples : Multiset α) (nonempty : samples ≠ 0) (value : α) :
    empiricalPMF samples nonempty value = (samples.count value : ℝ≥0∞) / samples.card := rfl

example : empiricalPMF ([0, 0, 1] : Multiset ℕ) (by decide) 0 = (2 : ℝ≥0∞) / 3 := by
  simp

example : empiricalPMF ([0, 0, 1] : Multiset ℕ) (by decide) 2 = 0 := by
  simp

end Mettapedia.ProbabilityTheory
