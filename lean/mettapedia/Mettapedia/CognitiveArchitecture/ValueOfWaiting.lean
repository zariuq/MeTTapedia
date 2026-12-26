module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Optional action and the value of waiting

A loss can include foregone opportunities, effects on others and recovery.
The comparison is over feasible courses from the same state to a common
horizon. In particular the waiting course can act later. Estimating both
outcomes is a separate empirical problem.

We work in exact rational units. For a fixed scale and linear urgency,
distance in scale units and normalized distance differ by a positive factor
when the target band is proper. Evaluate losses on actual outcomes.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.ValueOfWaiting

/-- Distance to a closed interval with ordered endpoints. -/
def gap (lo hi level : ℚ) : ℚ := max 0 (max (lo - level) (level - hi))

/-- Subtracting the improvement under waiting cancels the shared
initial deficit. The cost is incremental over the waiting course. -/
theorem baseline_cancels (initial wait act cost : ℚ) :
    (initial - act - cost) - (initial - wait) = wait - act - cost := by ring

/-- An immediate decline of any size can be perfectly forecast and have
no incremental benefit. This family permits arbitrary initial levels. -/
theorem parallel_recovery (initial recovery fee : ℚ) (hf : 0 < fee) :
    let later := initial - recovery
    initial - later = recovery ∧ (initial - later - fee) < initial - later := by
  dsimp
  constructor <;> linarith

/-- In a randomized two-arm replay, center the indicator of trying the
move by its probability p. A common response trend cancels exactly.
At p = 0 or p = 1 there is no contrast to estimate. The two payoffs
must refer to the same context and horizon. -/
theorem centered_contrast (p trend move wait : ℚ) :
    p * (1 - p) * (trend + move) + (1 - p) * (0 - p) * (trend + wait) =
      p * (1 - p) * (move - wait) := by ring

/-- A prior with positive weight limits the first observation's influence.
This says nothing about whether the prior is correct. -/
theorem first_sample (prior sample weight : ℚ) (hw : 0 < weight) :
    |(weight * prior + sample) / (weight + 1) - prior| =
      |sample - prior| / (weight + 1) := by
  have pos : 0 < weight + 1 := by linarith
  rw [div_sub' pos.ne', show weight * prior + sample - (weight + 1) * prior =
    sample - prior by ring, abs_div, abs_of_pos pos]

variable {ι : Type}

/-- Convexity at the outcomes. Applies after any physical saturation.
Averaging a move and then clamping it is a separate operation. -/
theorem gap_at_mean_le (s : Finset ι) (w y : ι → ℚ) (lo hi : ℚ)
    (nw : ∀ i ∈ s, 0 ≤ w i) (unit : ∑ i ∈ s, w i = 1) :
    gap lo hi (∑ i ∈ s, w i * y i) ≤ ∑ i ∈ s, w i * gap lo hi (y i) := by
  unfold gap
  apply max_le
  · exact Finset.sum_nonneg fun i h => mul_nonneg (nw i h) (le_max_left _ _)
  apply max_le
  · calc
      _ = ∑ i ∈ s, w i * (lo - y i) := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, unit, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i h =>
        mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (nw i h)
  · calc
      _ = ∑ i ∈ s, w i * (y i - hi) := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, unit, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i h =>
        mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (nw i h)

/-- The same mean forecasts improvement for both actions. A settled
outcome beats waiting, while the two equally likely extremes lose. -/
theorem band_reversal :
    (1 + 9 : ℚ) / 2 = 5 ∧
    gap 4 6 5 < gap 4 6 8 ∧
    gap 4 6 8 < (gap 4 6 1 + gap 4 6 9) / 2 := by
  norm_num [gap, max_def]

/-- In a context, let d be the expected advantage over waiting, net of
incremental costs. Weights can be absorbed into the signed contributions.
The value lost by always acting or always waiting, whichever is better,
is exactly the smaller of the two opposed masses. -/
theorem price_of_pooling (s : Finset ι) (d : ι → ℚ) :
    (∑ i ∈ s, max 0 (d i)) - max 0 (∑ i ∈ s, d i) =
    min (∑ i ∈ s, max 0 (d i)) (∑ i ∈ s, max 0 (-d i)) := by
  have bal : (∑ i ∈ s, d i) =
      (∑ i ∈ s, max 0 (d i)) - (∑ i ∈ s, max 0 (-d i)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total 0 (d i) with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
      ring
  rw [bal]
  generalize (∑ i ∈ s, max 0 (d i)) = a
  generalize (∑ i ∈ s, max 0 (-d i)) = b
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_zero]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    ring

/-- An immediate cost and a delayed gain. A discount factor weights time,
and does not estimate the gain. -/
theorem delayed_pays (fee gain γ : ℚ) (delay : ℕ) :
    0 < -fee + γ ^ delay * gain ↔ fee < γ ^ delay * gain := by
  constructor <;> intro <;> linarith

/-- Local decision rule with uncalibrated point estimates replaced by
sound lower and upper bounds on expected losses. A tie is left open. -/
theorem robust_preference {act wait actUpper waitLower fee : ℚ}
    (ha : act ≤ actUpper) (hw : waitLower ≤ wait) (prefer : actUpper + fee < waitLower) :
    0 < wait - act - fee := by linarith

/-- The asymmetric loss at which fewer extra operations compensate
for more missed operations. The underlying counts must come from
matched trials and this comparison measures timing only. -/
theorem timing_tradeoff (falseA falseB missA missB interrupt delay : ℚ) :
    falseB * interrupt + missB * delay < falseA * interrupt + missA * delay ↔
      (missB - missA) * delay < (falseA - falseB) * interrupt := by
  constructor <;> intro <;> linarith

/-- Each observation gives the remaining loss after one step.
The shaping term uses the same discount as the return. -/
def shaped (γ initial : ℚ) : List ℚ → ℚ
  | [] => 0
  | y :: ys => initial - γ * y + γ * shaped γ y ys

theorem telescopes (γ initial : ℚ) (ys : List ℚ) :
    shaped γ initial ys = initial - γ ^ ys.length * ys.getLastD initial := by
  induction ys generalizing initial with
  | nil => simp [shaped]
  | cons y ys ih =>
    rw [shaped, ih, List.length_cons, pow_succ]
    have last : (y :: ys).getLastD initial = ys.getLastD y := by
      clear ih
      induction ys generalizing initial y with
      | nil => rfl
      | cons z zs h => exact (h z initial).trans (h z y).symm
    rw [last]
    ring

/-- Equal-horizon paths with a common endpoint cannot be distinguished
by this shaping signal alone. Use a separate objective to value the path. -/
theorem common_end (γ initial : ℚ) (a b : List ℚ) (len : a.length = b.length)
    (last : a.getLastD initial = b.getLastD initial) :
    shaped γ initial a = shaped γ initial b := by rw [telescopes, telescopes, len, last]

/-- Discounting successive raw reductions can appear to reward a round
trip over holding at the original level, despite the identical endpoint. -/
theorem round_trip (γ : ℚ) (h : γ < 1) :
    (1 - 0) + γ * (0 - 1) > (1 - 1) + γ * (1 - 1) ∧
    shaped γ 1 [0, 1] = shaped γ 1 [1, 1] := by
  constructor
  · linarith
  · exact common_end _ _ _ _ rfl rfl

end Mettapedia.CognitiveArchitecture.ValueOfWaiting
