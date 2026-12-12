module

public import Mettapedia.UniversalAI.UniversalHyperprior.DyadicApproximation

/-!
# Certified posterior parameters on a requested dyadic grid

Cross multiplication gives exact dyadic numerators and denominators for the
real posterior parameters. The only approximation is the final certified division.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAI.UniversalHyperprior.Dyadic

open Mettapedia.UniversalAI.UniversalHyperprior
open Mettapedia.PLN.Bridges.ProbabilityTheory.EvidenceNormalGamma

/-- Every signed power of two has an exact dyadic representation. -/
def powerOfTwo : ℤ → DyadicValue
  | .ofNat n => ⟨(2 : ℤ) ^ n, 0⟩
  | .negSucc n => ⟨1, n + 1⟩

@[simp] theorem powerOfTwo_toReal (exponent : ℤ) :
    (powerOfTwo exponent).toReal = (2 : ℝ) ^ exponent := by
  cases exponent with
  | ofNat n => simp [powerOfTwo, DyadicValue.toReal]
  | negSucc n => simp [powerOfTwo, DyadicValue.toReal, zpow_negSucc, one_div]

/-- Exact positive denominator after clearing the observation and prior
variance denominators of the Normal–Normal posterior mean. -/
def posteriorWeightDenominator (ctx : DyadicContext) (count : ℕ) : DyadicValue :=
  ⟨ctx.σ_sq_num, ctx.σ_sq_denom_pow⟩ + ⟨count, 0⟩ * powerOfTwo ctx.τ₀_sq_pow

@[simp] theorem posteriorWeightDenominator_toReal (ctx : DyadicContext) (count : ℕ) :
    (posteriorWeightDenominator ctx count).toReal =
      ctx.toReal.σ_sq + (count : ℝ) * ctx.toReal.τ₀_sq := by
  rw [posteriorWeightDenominator, DyadicValue.toReal_add, DyadicValue.toReal_mul,
    powerOfTwo_toReal]
  simp [DyadicContext.toReal, DyadicValue.toReal]

private theorem num_pos_of_toReal_pos {value : DyadicValue} (realPositive : 0 < value.toReal) :
    0 < value.num := by
  by_contra notPositive
  have nonpos : (value.num : ℝ) ≤ 0 := by
    exact_mod_cast le_of_not_gt notPositive
  exact (not_le_of_gt realPositive)
    (div_nonpos_of_nonpos_of_nonneg nonpos (pow_nonneg (by norm_num) _))

theorem posteriorWeightDenominator_toReal_pos (ctx : DyadicContext) (count : ℕ) :
    0 < (posteriorWeightDenominator ctx count).toReal := by
  rw [posteriorWeightDenominator_toReal]
  exact add_pos_of_pos_of_nonneg ctx.toReal.σ_sq_pos
    (mul_nonneg (Nat.cast_nonneg _) ctx.toReal.τ₀_sq_pos.le)

theorem posteriorWeightDenominator_num_pos (ctx : DyadicContext) (count : ℕ) :
    0 < (posteriorWeightDenominator ctx count).num :=
  num_pos_of_toReal_pos (posteriorWeightDenominator_toReal_pos ctx count)

/-- The product of the two variances. It is the precision denominator and
the variance numerator before the final division. -/
def posteriorWeightProduct (ctx : DyadicContext) : DyadicValue :=
  powerOfTwo ctx.τ₀_sq_pow * ⟨ctx.σ_sq_num, ctx.σ_sq_denom_pow⟩

@[simp] theorem posteriorWeightProduct_toReal (ctx : DyadicContext) :
    (posteriorWeightProduct ctx).toReal = ctx.toReal.τ₀_sq * ctx.toReal.σ_sq := by
  rw [posteriorWeightProduct, DyadicValue.toReal_mul, powerOfTwo_toReal]
  simp [DyadicContext.toReal, DyadicValue.toReal]

theorem posteriorPrecision_ratio (ctx : DyadicContext) (count : ℕ) :
    (posteriorWeightDenominator ctx count).toReal / (posteriorWeightProduct ctx).toReal =
      posteriorPrecision ctx.toReal count := by
  rw [posteriorWeightDenominator_toReal, posteriorWeightProduct_toReal]
  unfold posteriorPrecision NormalNormalContext.priorPrecision NormalNormalContext.obsPrecision
  field_simp [ctx.toReal.τ₀_sq_pos.ne', ctx.toReal.σ_sq_pos.ne']

theorem posteriorVariance_ratio (ctx : DyadicContext) (count : ℕ) :
    (posteriorWeightProduct ctx).toReal / (posteriorWeightDenominator ctx count).toReal =
      posteriorVariance ctx.toReal count := by
  rw [posteriorVariance, ← posteriorPrecision_ratio]
  simp

def dyadicPosteriorPrecisionAt (ctx : DyadicContext) (count precision : ℕ) : DyadicValue :=
  (posteriorWeightDenominator ctx count).div (posteriorWeightProduct ctx) precision

theorem dyadicPosteriorPrecisionAt_error (ctx : DyadicContext) (count precision : ℕ) :
    0 ≤ posteriorPrecision ctx.toReal count -
        (dyadicPosteriorPrecisionAt ctx count precision).toReal ∧
      posteriorPrecision ctx.toReal count - (dyadicPosteriorPrecisionAt ctx count precision).toReal <
        1 / (2 : ℝ) ^ precision := by
  have positive : 0 < (posteriorWeightProduct ctx).num := by
    apply num_pos_of_toReal_pos
    rw [posteriorWeightProduct_toReal]
    exact mul_pos ctx.toReal.τ₀_sq_pos ctx.toReal.σ_sq_pos
  simpa only [posteriorPrecision_ratio, dyadicPosteriorPrecisionAt] using
    DyadicValue.div_error (posteriorWeightDenominator ctx count) (posteriorWeightProduct ctx)
      precision positive

/-- Compute the variance directly, without inverting a rounded precision. -/
def dyadicPosteriorVariance (ctx : DyadicContext) (n precision : ℕ) : DyadicValue :=
  (posteriorWeightProduct ctx).div (posteriorWeightDenominator ctx n) precision

theorem dyadicPosteriorVariance_error (ctx : DyadicContext) (count precision : ℕ) :
    0 ≤ posteriorVariance ctx.toReal count - (dyadicPosteriorVariance ctx count precision).toReal ∧
      posteriorVariance ctx.toReal count - (dyadicPosteriorVariance ctx count precision).toReal <
        1 / (2 : ℝ) ^ precision := by
  simpa only [posteriorVariance_ratio, dyadicPosteriorVariance] using
    DyadicValue.div_error (posteriorWeightProduct ctx) (posteriorWeightDenominator ctx count)
      precision (posteriorWeightDenominator_num_pos ctx count)

/-- Exact numerator after clearing the same denominators. -/
def posteriorMeanNumerator (ctx : DyadicContext) (ev : DyadicEvidence) : DyadicValue :=
  ⟨ctx.μ₀_num, ctx.μ₀_denom_pow⟩ * ⟨ctx.σ_sq_num, ctx.σ_sq_denom_pow⟩ +
    (⟨ev.n, 0⟩ * ev.toMean) * powerOfTwo ctx.τ₀_sq_pow

@[simp] theorem posteriorMeanNumerator_toReal (ctx : DyadicContext) (ev : DyadicEvidence) :
    (posteriorMeanNumerator ctx ev).toReal =
      ctx.toReal.μ₀ * ctx.toReal.σ_sq + ev.toReal.sum * ctx.toReal.τ₀_sq := by
  simp only [posteriorMeanNumerator, DyadicValue.toReal_add, DyadicValue.toReal_mul,
    powerOfTwo_toReal]
  simp [DyadicContext.toReal, DyadicEvidence.toMean, DyadicEvidence.toReal, DyadicValue.toReal]

/-- The cross-multiplied ratio denotes the existing statistical semantics,
including the zero-sample prior. -/
theorem posteriorMean_ratio (ctx : DyadicContext) (ev : DyadicEvidence) :
    (posteriorMeanNumerator ctx ev).toReal / (posteriorWeightDenominator ctx ev.n).toReal =
      posteriorMean ctx.toReal ev.toReal := by
  rw [posteriorMeanNumerator_toReal, posteriorWeightDenominator_toReal]
  have obs := ctx.toReal.σ_sq_pos.ne'
  have prior := ctx.toReal.τ₀_sq_pos.ne'
  have weight : ctx.toReal.σ_sq + (ev.n : ℝ) * ctx.toReal.τ₀_sq ≠ 0 :=
    (add_pos_of_pos_of_nonneg ctx.toReal.σ_sq_pos
      (mul_nonneg (Nat.cast_nonneg _) ctx.toReal.τ₀_sq_pos.le)).ne'
  by_cases empty : ev.n = 0
  · simp [posteriorMean, DyadicEvidence.toReal, empty, obs]
  · have count : ev.toReal.n = ev.n := rfl
    rw [posteriorMean, count, ite_eq_right empty]
    simp only [posteriorPrecision, NormalNormalContext.priorPrecision,
      NormalNormalContext.obsPrecision]
    field_simp [prior, obs, weight]

/-- Round once, after all exact dyadic products and sums. -/
def dyadicPosteriorMeanAt (ctx : DyadicContext) (ev : DyadicEvidence)
    (precision : ℕ) : DyadicValue :=
  (posteriorMeanNumerator ctx ev).div (posteriorWeightDenominator ctx ev.n) precision

theorem dyadicPosteriorMeanAt_error (ctx : DyadicContext) (ev : DyadicEvidence) (precision : ℕ) :
    0 ≤ posteriorMean ctx.toReal ev.toReal - (dyadicPosteriorMeanAt ctx ev precision).toReal ∧
      posteriorMean ctx.toReal ev.toReal - (dyadicPosteriorMeanAt ctx ev precision).toReal <
        1 / (2 : ℝ) ^ precision := by
  simpa only [posteriorMean_ratio, dyadicPosteriorMeanAt] using
    DyadicValue.div_error (posteriorMeanNumerator ctx ev) (posteriorWeightDenominator ctx ev.n)
      precision (posteriorWeightDenominator_num_pos ctx ev.n)

theorem dyadicPosteriorMeanAt_converges (ctx : DyadicContext) (ev : DyadicEvidence) :
    Filter.Tendsto (fun precision : ℕ => (dyadicPosteriorMeanAt ctx ev precision).toReal)
      Filter.atTop (nhds (posteriorMean ctx.toReal ev.toReal)) := by
  simpa only [posteriorMean_ratio, dyadicPosteriorMeanAt] using
    DyadicValue.tendsto_div (posteriorMeanNumerator ctx ev) (posteriorWeightDenominator ctx ev.n)
      (posteriorWeightDenominator_num_pos ctx ev.n).ne'

/-- The precision-free routine uses the coarser of the two supplied mean
grids and retains its zero answer for empty evidence. Use
`dyadicPosteriorMeanAt` for the general posterior, including the empty prior. -/
def dyadicPosteriorMean (ctx : DyadicContext) (ev : DyadicEvidence) : DyadicValue :=
  if ev.n = 0 then DyadicValue.zero
  else dyadicPosteriorMeanAt ctx ev (min ctx.μ₀_denom_pow ev.mean_denom_pow)

namespace PosteriorGridControls

/-- At sample mean one, prior zero, and observation variance two, the exact
answer is one third. Finer grids must not round it to the same value. -/
example :
    let ctx := DyadicContext.atK 0 2 0 (by decide)
    let sample : DyadicEvidence := ⟨1, 1, 0, 0, 0⟩
    dyadicPosteriorMeanAt ctx sample 2 = ⟨1, 2⟩ ∧
      dyadicPosteriorMeanAt ctx sample 4 = ⟨5, 4⟩ := by
  constructor <;> rfl

/-- Zero samples keep the prior meaning, not a hard-coded zero. -/
example :
    let ctx : DyadicContext := ⟨-1, 1, -2, 3, 0, by decide⟩
    let sample : DyadicEvidence := ⟨0, 9, 0, 0, 0⟩
    dyadicPosteriorMeanAt ctx sample 3 = ⟨-4, 3⟩ := rfl

example :
    let ctx := DyadicContext.atK 0 2 0 (by decide)
    dyadicPosteriorPrecisionAt ctx 1 2 = ⟨6, 2⟩ ∧
      dyadicPosteriorVariance ctx 1 4 = ⟨10, 4⟩ := by
  constructor <;> rfl

/-- On a coarse grid, inverting rounded precision gives a different answer. -/
example :
    let ctx := DyadicContext.atK 0 3 0 (by decide)
    dyadicPosteriorVariance ctx 1 1 = ⟨1, 1⟩ ∧
      DyadicValue.one.div (dyadicPosteriorPrecisionAt ctx 1 1) 1 = ⟨2, 1⟩ := by
  constructor <;> rfl

end PosteriorGridControls

end Mettapedia.UniversalAI.UniversalHyperprior.Dyadic
