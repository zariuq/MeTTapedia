module

public import Mathlib.Data.ENNReal.BigOperators
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

namespace Mettapedia.Computability.PNP

namespace PMF

open scoped ENNReal

variable {α : Type*} [Fintype α] [Nonempty α]

/-- Uniform probability mass function on a finite nonempty type. -/
noncomputable def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _))

/-- Every PMF on a finite nonempty type places at most the uniform mass
`1 / |α|` on some point. -/
theorem exists_apply_le_inv_card (μ : PMF α) :
    ∃ a : α, μ a ≤ (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical
  have hsumμ : Finset.sum (Finset.univ : Finset α) (fun a => μ a) = 1 := by
    simpa [tsum_fintype] using μ.tsum_coe
  have hsumUniform :
      Finset.sum (Finset.univ : Finset α) (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  have hsum :
      Finset.sum (Finset.univ : Finset α) (fun a => μ a) ≤
        Finset.sum (Finset.univ : Finset α) (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) := by
    exact le_of_eq (hsumμ.trans hsumUniform.symm)
  obtain ⟨a, _ha, hle⟩ :=
    ENNReal.exists_le_of_sum_le
      (s := (Finset.univ : Finset α))
      Finset.univ_nonempty
      hsum
  exact ⟨a, hle⟩

end PMF

end Mettapedia.Computability.PNP
