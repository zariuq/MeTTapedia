module

public import Mettapedia.PLN.TruthValues.PLNDistributionalChainDominance

/-! # Calibration of the confidence product

Centering the two independent inputs separates their contributions to the
deduction variance. With Beta(2,2) inputs and consequent strength ½, the
intermediate strength ¾ separates overestimation from underestimation.
These comparisons concern the real-valued deduction formula.
-/

@[expose] public section

noncomputable section

namespace Mettapedia.PLN.TruthValues.PLNDistributional

/-- With fixed term strengths, sensitivity to either input is proportional to the
other input's mean displacement from its term strength. -/
theorem trueFullDeductionVariance_centered (x y vx vy sB sC : ℝ) (hB : sB ≠ 1) :
    trueFullDeductionVariance x y vx vy sB sC hB =
      ((y - sC)^2 * vx + (x - sB)^2 * vy + vx * vy) / (1 - sB)^2 := by
  simp only [trueFullDeductionVariance, plnDeductionCoeffs, varianceAffineProductIndep_eq_sum_squares]
  field_simp [sub_ne_zero.mpr hB.symm]
  ring

end Mettapedia.PLN.TruthValues.PLNDistributional

namespace Mettapedia.PLN.TruthValues.PLNDistributionalChainDominance

open Mettapedia.PLN.TruthValues.PLNDistributional Set

theorem DistributionalChainStep.outputStrength_centered (step : DistributionalChainStep) :
    step.outputStrength = step.sC +
      (step.evidence_AB.expectedValue - step.sB) * (step.evidence_BC.expectedValue - step.sC) /
        (1 - step.sB) := by
  simp only [DistributionalChainStep.outputStrength, plnDeductionCoeffs]
  field_simp [sub_ne_zero.mpr step.sB_ne_one.symm]
  ring

/-- The signed variance error changes sign at ¾ throughout this family. -/
theorem symmetricStep_variance_error (b : ℝ) (hb : b ∈ Ioo 0 1) :
    varianceApproximationError (symmetricStep b hb) =
      (3 / 4 - b) * ((5 - 2 * b) / (50 * (1 - b)^2)) := by
  have mean : (symmetricStep b hb).toScalar.outputStrength = 1 / 2 := by
    rw [← same_strength_one_step, DistributionalChainStep.outputStrength_centered]
    norm_num [symmetricStep, symmetricEvidence, BetaParams.expectedValue, BetaParams.n]
  simp only [varianceApproximationError, ScalarChainStep.impliedVariance, mean]
  simp only [ScalarChainStep.heuristicConfidence, DistributionalChainStep.toScalar,
    DistributionalChainStep.exactVariance, trueFullDeductionVariance_centered,
    symmetricStep, symmetricEvidence, BetaParams.toSTV, BetaParams.expectedValue,
    BetaParams.variance, BetaParams.n]
  norm_num1
  rw [← div_div (5 - 2 * b) 50 ((1 - b)^2), ← mul_div_assoc (3 / 4 - b) ((5 - 2 * b) / 50) ((1 - b)^2),
    sub_div' (pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt hb.2)))]
  apply congrArg (· / (1 - b)^2)
  ring

private theorem varianceScale_pos {b : ℝ} (hb : b ∈ Ioo 0 1) :
    0 < (5 - 2 * b) / (50 * (1 - b)^2) := by
  exact div_pos (by linarith [hb.2]) (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hb.2)))

theorem symmetricStep_overestimates_iff (b : ℝ) (hb : b ∈ Ioo 0 1) :
    (symmetricStep b hb).exactVariance < (symmetricStep b hb).toScalar.impliedVariance ↔ b < 3 / 4 := by
  rw [← sub_pos, ← varianceApproximationError, symmetricStep_variance_error,
    mul_pos_iff_of_pos_right (varianceScale_pos hb), sub_pos]

theorem symmetricStep_exact_iff (b : ℝ) (hb : b ∈ Ioo 0 1) :
    (symmetricStep b hb).toScalar.impliedVariance = (symmetricStep b hb).exactVariance ↔
      b = 3 / 4 := by
  rw [← sub_eq_zero, ← varianceApproximationError, symmetricStep_variance_error]
  rw [mul_eq_zero]
  simp only [(varianceScale_pos hb).ne', or_false, sub_eq_zero]
  exact eq_comm

theorem symmetricStep_underestimates_iff (b : ℝ) (hb : b ∈ Ioo 0 1) :
    (symmetricStep b hb).toScalar.impliedVariance < (symmetricStep b hb).exactVariance ↔ 3 / 4 < b := by
  rw [← sub_neg, ← varianceApproximationError, symmetricStep_variance_error]
  simpa only [zero_mul, sub_neg] using
    (mul_lt_mul_iff_left₀ (b := 3 / 4 - b) (c := 0) (varianceScale_pos hb))

end Mettapedia.PLN.TruthValues.PLNDistributionalChainDominance
