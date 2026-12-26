module

public import Mettapedia.Cybernetics.DistinctionCalculus.SanityTheorems

/-!
# Motive, prediction, choice and impact

A state specifies what each available action would bring about. The agent
values those consequences by a motive and anticipates states under a
subjective forecast. The intended action is assumed to be carried out.
An external evaluator supplies a separate impact scale and a reference
law of states. Expected impact assesses the choice before the state is
revealed. Realized impact also depends on which state occurs.

The motive is a model of what the agent pursues on this occasion. A
character assessment would need evidence across occasions. Forecast
accuracy and skill in choosing means are two aspects of practical
competence. The evaluator's choice of whose interests count stays open.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.IntentAndImpact

open Mettapedia.Cybernetics.DistinctionCalculus

variable {Action State : Type*} [Fintype State]

def expected (p : Distribution State) (value : State → ℚ) : ℚ :=
  ∑ s, p.weight s * value s

/-- Slack in choosing means to the agent's own ends under its own beliefs. -/
def ChoosesWithin (forecast : Distribution State) (motive : Action → State → ℚ)
    (chosen : Action) (slack : ℚ) : Prop :=
  ∀ a, expected forecast (motive a) - expected forecast (motive chosen) ≤ slack

/-- Disagreement about the advantage of one action over another, on a
common cardinal scale. Offsets shared by all actions in a state cancel. -/
def MotiveWithin (motive impact : Action → State → ℚ) (m : ℚ) : Prop :=
  ∀ a b s, impact a s - impact b s ≤ motive a s - motive b s + m

private theorem forecast_bound (p q : Distribution State) (value : State → ℚ)
    (unit : ∀ s, 0 ≤ value s ∧ value s ≤ 1) :
    |expected p value - expected q value| ≤ totalVariation p q := by
  simpa only [expected, sub_mul, Finset.sum_sub_distrib] using
    abs_expectation_sub_le p q value unit

/-- Expected regret against any available alternative. Forecast error can
affect both sides of the comparison. The motive bound already compares
the two actions and hence enters only once. -/
theorem regret_le (world forecast : Distribution State) (motive impact : Action → State → ℚ)
    (chosen : Action) {m e c : ℚ}
    (unit : ∀ a s, 0 ≤ impact a s ∧ impact a s ≤ 1)
    (alignment : MotiveWithin motive impact m)
    (accuracy : totalVariation world forecast ≤ e)
    (choice : ChoosesWithin forecast motive chosen c) (other : Action) :
    expected world (impact other) - expected world (impact chosen) ≤ m + 2 * e + c := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun s _ =>
    mul_le_mul_of_nonneg_left (alignment other chosen s) (forecast.nonnegative s)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, forecast.normalized, one_mul] at h
  have upper := (abs_le.mp (forecast_bound world forecast _ (unit other))).2
  have lower := (abs_le.mp (forecast_bound world forecast _ (unit chosen))).1
  have best := choice other
  unfold expected at *
  linarith

/-- Put a fraction of the weight on the external criterion, keeping
beliefs fixed. This is a hypothetical change of ends. -/
def reorient (motive impact : Action → State → ℚ) (r : ℚ) (a : Action) (s : State) : ℚ :=
  (1 - r) * motive a s + r * impact a s

/-- If both choices maximize their respective objectives, shifting
weight toward impact weakly improves *forecast* impact. This transfers
to the world up to twice the forecast error. -/
theorem reorient_gain (world forecast : Distribution State)
    (motive impact : Action → State → ℚ)
    (before after : Action) {r : ℚ} (pos : 0 < r) (cap : r ≤ 1)
    (unit : ∀ a s, 0 ≤ impact a s ∧ impact a s ≤ 1)
    (old : ChoosesWithin forecast motive before 0)
    (new : ChoosesWithin forecast (reorient motive impact r) after 0) :
    expected forecast (impact before) ≤ expected forecast (impact after) ∧
    expected world (impact before) - expected world (impact after) ≤
      2 * totalVariation world forecast := by
  have linear (a : Action) :
      expected forecast (reorient motive impact r a) =
        (1 - r) * expected forecast (motive a) + r * expected forecast (impact a) := by
    simp only [expected, reorient, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  have h := new before
  rw [linear, linear] at h
  have gain : expected forecast (impact before) ≤ expected forecast (impact after) := by
    apply le_of_mul_le_mul_left _ pos
    linarith [mul_le_mul_of_nonneg_left (old after) (sub_nonneg.mpr cap)]
  refine ⟨gain, ?_⟩
  linarith [(abs_le.mp (forecast_bound world forecast _ (unit before))).2,
    (abs_le.mp (forecast_bound world forecast _ (unit after))).1]

section Binary

/-- Two states and two acts. The benefit is one exactly when they match. -/
def benefit (a s : Bool) : ℚ := if a = s then 1 else 0

def harm (a s : Bool) : ℚ := 1 - benefit a s

def coin (t : ℚ) (lo : 0 ≤ t) (hi : t ≤ 1) : Distribution Bool where
  weight s := if s then t else 1 - t
  nonnegative s := by cases s <;> simp [lo, hi]
  normalized := by simp

/-- Joint sharpness up to the unit ceiling. A private bonus favors
`false`. Under the forecast this act trails by exactly the choice slack.
The world shifts probability from its winning state to the other one. -/
theorem regret_attained (m e c : ℚ) (hm : 0 ≤ m) (he : 0 ≤ e) (hc : 0 ≤ c)
    (cap : m + 2 * e + c ≤ 1) :
    ∃ (world forecast : Distribution Bool) (motive : Bool → Bool → ℚ),
      (∀ a s, 0 ≤ benefit a s ∧ benefit a s ≤ 1) ∧
      MotiveWithin motive benefit m ∧ totalVariation world forecast = e ∧
      ChoosesWithin forecast motive false c ∧
      expected world (benefit true) - expected world (benefit false) = m + 2 * e + c := by
  let t := (1 + m + c) / 2
  let forecast := coin t (by unfold t; linarith) (by unfold t; linarith)
  let world := coin (t + e) (by unfold t; linarith) (by unfold t; linarith)
  let motive := fun a s => benefit a s + if a then 0 else m
  refine ⟨world, forecast, motive, ?_, ?_, ?_, ?_, ?_⟩
  · intro a s
    unfold benefit
    split <;> norm_num
  · intro a b s
    cases a <;> cases b <;> simp only [motive, Bool.false_eq_true, ↓reduceIte] <;> linarith
  · have eq : 1 - (t + e) - (1 - t) = -e := by ring
    simp only [totalVariation, world, forecast, coin, Fintype.sum_bool, Bool.false_eq_true,
      ↓reduceIte, eq, add_sub_cancel_left, abs_neg, abs_of_nonneg he]
    ring
  · intro a
    cases a <;> simp [expected, motive, forecast, coin, benefit, t] <;> linarith
  · simp [expected, world, coin, benefit, t]
    ring

/-- The same act `true` is uniquely optimal both for a correctly
informed agent seeking benefit and for a misinformed agent seeking
harm. Their realized impacts agree in every state, including the
possible state where `false` would have been better. Fixing only the
second agent's motive reverses its choice and lowers expected benefit. -/
theorem opposite_motives_same_act :
    ∃ (world mistaken : Distribution Bool),
      expected world (benefit false) < expected world (benefit true) ∧
      expected mistaken (harm false) < expected mistaken (harm true) ∧
      expected mistaken (benefit true) < expected mistaken (benefit false) ∧
      0 < world.weight false ∧ benefit true false < benefit false false := by
  refine ⟨coin (3/4) (by norm_num) (by norm_num), coin (1/4) (by norm_num) (by norm_num), ?_⟩
  norm_num [expected, coin, benefit, harm]

/-- Even given the world law, chosen action and realized state, no
observer can always distinguish these two opposite motives when beliefs
are hidden. The impossibility holds even for strictly optimal choices. -/
theorem motive_not_identified :
    ¬ ∃ judge : Distribution Bool → Bool → Bool → Prop,
      ∀ (world forecast : Distribution Bool) (motive : Bool → Bool → ℚ) (a s : Bool),
        (motive = benefit ∨ motive = harm) → 0 < world.weight s →
        expected forecast (motive (!a)) < expected forecast (motive a) →
        (judge world a s ↔ motive = benefit) := by
  rintro ⟨judge, correct⟩
  obtain ⟨world, mistaken, seek, avoid, _, possible, _⟩ := opposite_motives_same_act
  have yes := (correct world world benefit true false (.inl rfl) possible seek).mpr rfl
  have eq := (correct world mistaken harm true false (.inr rfl) possible avoid).mp yes
  have same := congrFun (congrFun eq true) true
  norm_num [harm, benefit] at same

end Binary

end Mettapedia.CognitiveArchitecture.IntentAndImpact
