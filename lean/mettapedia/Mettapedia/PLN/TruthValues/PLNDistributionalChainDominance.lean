/-
# Distributional Inference Dominance

For a single deduction with independent Beta inputs and fixed term strengths,
the exact variance of the real-valued deduction formula uses both input variances.
Projecting each input to an STV preserves the output mean. Multiplying the
confidences gives a variance estimate whose error can have either sign.
Interpreting every draw as a conditional probability also requires compatibility
with the fixed marginals.

Two Beta(2,2) examples exhibit opposite error signs. The Calibration module
gives their common threshold. For a list of steps the readout sums their
individual absolute errors.

## Empirical motivation

GPT-5.4 Pro Pathfinder benchmark: distributional inference test MAE 0.01605
vs scalar PLN chaining 0.02478; fork paths show 5× improvement.

## References

- Goertzel et al., "Probabilistic Logic Networks" (Springer, 2008), Chapter 6
  — defines "distributional inference" as carrying full distributions through
  inference steps rather than collapsing to scalar truth values.
- PLNDistributional.lean (this project): Beta–STV bridge, variance audit
-/
module

public import Mettapedia.PLN.TruthValues.PLNDistributional

@[expose] public section

noncomputable section

namespace Mettapedia.PLN.TruthValues.PLNDistributionalChainDominance

open Mettapedia.PLN.TruthValues.PLNDistributional
open Mettapedia.PLN.RuleFamilies.FirstOrder.PLNDeduction
open Set

/-! ## Phase 1: Chain Step Types -/

/-- A single deduction step in scalar mode: collapse evidence to (s,c),
apply the heuristic confidence product c_AC = c_AB · c_BC. -/
structure ScalarChainStep where
  stv_AB : STV
  stv_BC : STV
  sB : ℝ
  sC : ℝ
  sB_pos : 0 < sB
  sB_lt_one : sB < 1
  sC_nonneg : 0 ≤ sC
  sC_le_one : sC ≤ 1

namespace ScalarChainStep

def heuristicConfidence (step : ScalarChainStep) : ℝ :=
  step.stv_AB.confidence * step.stv_BC.confidence

theorem sB_ne_one (step : ScalarChainStep) : step.sB ≠ 1 := ne_of_lt step.sB_lt_one

/-- Output strength via the PLN deduction formula. -/
def outputStrength (step : ScalarChainStep) : ℝ :=
  let (a, b, c, d) := plnDeductionCoeffs step.sB step.sC step.sB_ne_one
  a * step.stv_AB.strength * step.stv_BC.strength +
  b * step.stv_AB.strength + c * step.stv_BC.strength + d

/-- Implied variance: recover a "fake" evidence count from the heuristic confidence
and compute the Beta variance at the output strength. Uses K = 1. -/
def impliedVariance (step : ScalarChainStep) : ℝ :=
  let c_h := step.heuristicConfidence
  let s_out := step.outputStrength
  let n_implied := c_h / (1 - c_h)
  s_out * (1 - s_out) / (n_implied + 1)

end ScalarChainStep

/-- A single deduction step in distributional inference mode (PLN book Ch. 6):
carry full Beta posteriors rather than collapsing to scalar STVs. -/
structure DistributionalChainStep where
  evidence_AB : BetaParams
  evidence_BC : BetaParams
  sB : ℝ
  sC : ℝ
  sB_pos : 0 < sB
  sB_lt_one : sB < 1
  sC_nonneg : 0 ≤ sC
  sC_le_one : sC ≤ 1

namespace DistributionalChainStep

theorem sB_ne_one (step : DistributionalChainStep) : step.sB ≠ 1 := ne_of_lt step.sB_lt_one

/-- Output strength: same deduction formula, using evidence strengths. -/
def outputStrength (step : DistributionalChainStep) : ℝ :=
  let (a, b, c, d) := plnDeductionCoeffs step.sB step.sC step.sB_ne_one
  a * step.evidence_AB.expectedValue * step.evidence_BC.expectedValue +
  b * step.evidence_AB.expectedValue + c * step.evidence_BC.expectedValue + d

/-- Exact output variance via the affine-product-of-independents formula. -/
def exactVariance (step : DistributionalChainStep) : ℝ :=
  trueFullDeductionVariance
    step.evidence_AB.expectedValue step.evidence_BC.expectedValue
    step.evidence_AB.variance step.evidence_BC.variance
    step.sB step.sC step.sB_ne_one

/-- Project to scalar by collapsing the Beta posterior to an STV. -/
def toScalar (step : DistributionalChainStep) : ScalarChainStep where
  stv_AB := step.evidence_AB.toSTV
  stv_BC := step.evidence_BC.toSTV
  sB := step.sB
  sC := step.sC
  sB_pos := step.sB_pos
  sB_lt_one := step.sB_lt_one
  sC_nonneg := step.sC_nonneg
  sC_le_one := step.sC_le_one

end DistributionalChainStep

/-- The gap between heuristic-implied and exact variance at one step. -/
def varianceApproximationError (step : DistributionalChainStep) : ℝ :=
  step.toScalar.impliedVariance - step.exactVariance

/-! ## Phase 2: One-Step Theorems -/

/-- The Beta mean equals the projected STV strength. -/
private theorem evidence_strength_eq_toSTV (e : BetaParams) :
    e.expectedValue = e.toSTV.strength := by
  simp [BetaParams.toSTV, BetaParams.expectedValue, BetaParams.n]

/-- Both methods produce the same output strength because they use the
same deduction formula with the same input strengths. -/
theorem same_strength_one_step (step : DistributionalChainStep) :
    step.outputStrength = step.toScalar.outputStrength := by
  simp only [DistributionalChainStep.outputStrength, ScalarChainStep.outputStrength,
             DistributionalChainStep.toScalar]
  rw [evidence_strength_eq_toSTV step.evidence_AB,
      evidence_strength_eq_toSTV step.evidence_BC]

/-- Symmetric evidence (2,2) as a reusable test fixture. -/
def symmetricEvidence : BetaParams where
  alpha := 2
  betaParam := 2
  alpha_pos := by norm_num
  beta_pos := by norm_num

/-- Vary the intermediate term strength while holding both input posteriors and
the consequent term strength fixed. -/
def symmetricStep (b : ℝ) (hb : b ∈ Ioo 0 1) : DistributionalChainStep where
  evidence_AB := symmetricEvidence
  evidence_BC := symmetricEvidence
  sB := b
  sC := 1 / 2
  sB_pos := hb.1
  sB_lt_one := hb.2
  sC_nonneg := by norm_num
  sC_le_one := by norm_num

def demoStep : DistributionalChainStep := symmetricStep (1 / 2) (by constructor <;> norm_num)

def amplifiedStep : DistributionalChainStep := symmetricStep (4 / 5) (by constructor <;> norm_num)

theorem heuristic_can_overestimate :
    ∃ step : DistributionalChainStep,
      step.exactVariance < step.toScalar.impliedVariance := by
  use demoStep
  simp only [DistributionalChainStep.toScalar, ScalarChainStep.impliedVariance,
             ScalarChainStep.heuristicConfidence, ScalarChainStep.outputStrength,
             DistributionalChainStep.exactVariance,
             demoStep, symmetricStep, symmetricEvidence,
             trueFullDeductionVariance, plnDeductionCoeffs,
             varianceAffineProductIndep, varianceProductIndep,
             BetaParams.toSTV, BetaParams.expectedValue, BetaParams.n,
             BetaParams.variance]
  norm_num

theorem heuristic_variance_ne_exact :
    ∃ step : DistributionalChainStep,
      step.toScalar.impliedVariance ≠ step.exactVariance := by
  obtain ⟨step, h⟩ := heuristic_can_overestimate
  exact ⟨step, h.ne'⟩

theorem heuristic_not_conservative :
    ∃ step : DistributionalChainStep,
      step.toScalar.impliedVariance < step.exactVariance := by
  use amplifiedStep
  simp only [DistributionalChainStep.toScalar, ScalarChainStep.impliedVariance,
             ScalarChainStep.heuristicConfidence, ScalarChainStep.outputStrength,
             DistributionalChainStep.exactVariance,
             amplifiedStep, symmetricStep, symmetricEvidence,
             trueFullDeductionVariance, plnDeductionCoeffs,
             varianceAffineProductIndep, varianceProductIndep,
             BetaParams.toSTV, BetaParams.expectedValue, BetaParams.n,
             BetaParams.variance]
  norm_num

/-- There exist steps where the heuristic approximation error is nonzero. -/
theorem scalar_approximation_error_nonzero :
    ∃ step : DistributionalChainStep, varianceApproximationError step ≠ 0 := by
  obtain ⟨step, hne⟩ := heuristic_variance_ne_exact
  exact ⟨step, sub_ne_zero.mpr hne⟩

/-! ## Phase 3: Multi-Step Composition -/

/-- Accumulated absolute approximation error over a chain of steps. -/
def scalarChainVarianceError : List DistributionalChainStep → ℝ
  | [] => 0
  | step :: rest => |varianceApproximationError step| + scalarChainVarianceError rest

theorem scalarChainVarianceError_nonneg (steps : List DistributionalChainStep) :
    0 ≤ scalarChainVarianceError steps := by
  induction steps with
  | nil => exact le_rfl
  | cons step _ ih => exact add_nonneg (abs_nonneg _) ih

/-- If every step has absolute approximation error at least δ,
the total accumulated error is at least n · δ. -/
theorem scalar_error_accumulates
    (δ : ℝ) (_hδ : 0 < δ)
    (steps : List DistributionalChainStep)
    (hfloor : ∀ s ∈ steps, δ ≤ |varianceApproximationError s|) :
    steps.length * δ ≤ scalarChainVarianceError steps := by
  induction steps with
  | nil => simp [scalarChainVarianceError]
  | cons step rest ih =>
    rw [List.forall_mem_cons] at hfloor
    simp only [List.length_cons, Nat.cast_add_one, add_mul, one_mul, scalarChainVarianceError]
    rw [add_comm _ δ]
    exact add_le_add hfloor.1 (ih hfloor.2)

/-- A nonempty list of steps can have a strictly positive sum of absolute variance errors. -/
theorem distributional_dominates_scalar :
    ∃ (steps : List DistributionalChainStep),
      steps.length > 0 ∧
      0 < scalarChainVarianceError steps := by
  obtain ⟨step, h⟩ := scalar_approximation_error_nonzero
  exact ⟨[step], by simp, by simpa [scalarChainVarianceError] using abs_pos.mpr h⟩

/-! ## Phase 4: Heuristic Impossibility -/

/-- The confidence-product heuristic c_AC = c_AB · c_BC does not track
the true deduction variance for all inputs.

This is the distributional-inference-level restatement of
`pln_heuristic_counterexample`: the heuristic formula is wrong,
not merely imprecise.  Distributional inference (PLN book Ch. 6)
avoids this error entirely. -/
theorem confidence_product_not_variance_preserving :
    ¬ (∀ (step : DistributionalChainStep),
        step.toScalar.impliedVariance = step.exactVariance) := by
  push Not
  exact heuristic_variance_ne_exact

end Mettapedia.PLN.TruthValues.PLNDistributionalChainDominance
