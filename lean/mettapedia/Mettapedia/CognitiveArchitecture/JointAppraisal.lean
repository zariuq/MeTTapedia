module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# When the interaction matters to appraisal

X and Y are two binary events, e.g. a chosen path and a destination
both going well, or a facilitator keeping a commitment and a participant
independently endorsing the next step. For one-step expected utility,
the need to model their dependence has an exact test. This is separate
from whether an interaction history improves prediction of either marginal.

The last section evaluates two predictions on the same recorded choice.
An absent label is neither a failure nor a success.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.JointAppraisal

structure Utility where
  neither : ℚ
  first : ℚ
  second : ℚ
  both : ℚ

/-- p = P(X), q = P(Y), joint = P(X and Y). The four cells sum to one. -/
structure Law where
  p : ℚ
  q : ℚ
  joint : ℚ
  cells : 0 ≤ joint ∧ joint ≤ p ∧ joint ≤ q ∧ p + q - 1 ≤ joint

def interaction (u : Utility) := u.both - u.first - u.second + u.neither

def score (u : Utility) (l : Law) :=
  (1 - l.p - l.q + l.joint) * u.neither + (l.p - l.joint) * u.first +
    (l.q - l.joint) * u.second + l.joint * u.both

theorem difference (u : Utility) (l r : Law) (hp : l.p = r.p) (hq : l.q = r.q) :
    score u l - score u r = (l.joint - r.joint) * interaction u := by
  unfold score interaction
  rw [hp, hq]
  ring

def together : Law := ⟨1/2, 1/2, 1/2, by constructor <;> norm_num⟩
def apart : Law := ⟨1/2, 1/2, 0, by constructor <;> norm_num⟩

theorem marginals_suffice_iff (u : Utility) :
    (∀ l r : Law, l.p = r.p → l.q = r.q → score u l = score u r) ↔ interaction u = 0 := by
  constructor
  · intro h
    have d := difference u together apart rfl rfl
    rw [h together apart rfl rfl, sub_self] at d
    unfold together apart at d
    dsimp at d
    linarith
  · intro h l r hp hq
    have d := difference u l r hp hq
    rw [h, mul_zero] at d
    exact sub_eq_zero.mp d

/-- The uncertainty in the joint probability is at most 1/2. -/
theorem joint_width (a b : Law) (hp : a.p = b.p) (hq : a.q = b.q) :
    a.joint - b.joint ≤ 1 / 2 := by
  obtain ⟨_, ap, aq, _⟩ := a.cells
  obtain ⟨bn, _, _, bs⟩ := b.cells
  linarith

/-- Two observationally indistinguishable histories swap which of two
actions pairs the successes. With a nonnegative interaction, one of the
regrets costs at least a quarter of that interaction. A fair coin attains
this bound on these two histories. -/
theorem swapped_regret (u : Utility) (positive : 0 ≤ interaction u) (r : ℚ)
    (lo : 0 ≤ r) (hi : r ≤ 1) :
    let gap := score u together - score u apart
    0 ≤ (1-r)*gap ∧ 0 ≤ r*gap ∧
    interaction u / 4 ≤ max ((1-r)*gap) (r*gap) ∧
    max ((1-1/2)*gap) ((1/2)*gap) = interaction u / 4 := by
  have g : score u together - score u apart = (1/2) * interaction u := by
    rw [difference u together apart rfl rfl]
    simp [together, apart]
  dsimp only
  rw [g]
  have z : 0 ≤ (1/2 : ℚ) * interaction u := by linarith
  refine ⟨mul_nonneg (by linarith) z, mul_nonneg lo z, ?_, ?_⟩
  · have a := le_max_left ((1-r) * (1/2 * interaction u)) (r * (1/2 * interaction u))
    have b := le_max_right ((1-r) * (1/2 * interaction u)) (r * (1/2 * interaction u))
    linarith
  · rw [show (1:ℚ) - 1/2 = 1/2 by norm_num, max_self]
    ring

/-- Brier loss saved by switching from p to q on the same observed outcome. -/
def gain (p q y : ℚ) := (p-y)^2 - (q-y)^2

/-- Bounds for every completion of a missing binary outcome are sharp.
Endpoints are realizable, so they can be summed across independent missing
entries without an assumption about why observations went missing. -/
theorem missing_bounds (p q : ℚ) :
    let c := (p-q)*(p+q-1)
    min (gain p q 0) (gain p q 1) = c - |p-q| ∧
    max (gain p q 0) (gain p q 1) = c + |p-q| := by
  dsimp only
  unfold gain
  rcases le_total p q with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left (by linarith), max_eq_right (by linarith)]
    constructor <;> ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right (by linarith), max_eq_left (by linarith)]
    constructor <;> ring

/-- With one positive label, hiding just one other outcome can flip the verdict. -/
theorem reversal :
    0 < gain (1/2) (3/4) 1 ∧ gain (1/2) (3/4) 1 + gain (1/2) (3/4) 0 < 0 := by
  norm_num [gain]

end Mettapedia.CognitiveArchitecture.JointAppraisal
