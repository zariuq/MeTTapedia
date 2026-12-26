module

public import Mettapedia.CognitiveArchitecture.GoalReadiness
public import Mettapedia.CognitiveArchitecture.ValueOfWaiting

/-!
# Subgoals and the cost of choosing from a compressed observation

A subtask can propose a temporally extended action using a termination
bonus. The parent compares feasible options by their original return,
including the value of the continuation. Waiting can itself be an option.
See Sutton et al., *Reward-Respecting Subtasks for Model-Based
Reinforcement Learning*, https://arxiv.org/abs/2202.03466.

A salience tag is a view of the state. The downstream policy need not
recover a unique answer if several alternatives are equally good. We
characterize when the tag suffices, and bound the loss when a policy uses
approximate scores. This concerns decision quality. It does not derive
values, establish permissions or assume that a learned score is accurate.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.SubgoalChoice

variable {State Tag Action : Type}

/-- A feasible choice within `ε` of every feasible alternative. -/
def Good (allowed : State → Action → Prop) (value : State → Action → ℚ)
    (ε : ℚ) (s : State) (a : Action) :=
  allowed s a ∧ ∀ b, allowed s b → value s b ≤ value s a + ε

/-- A tag is sufficient exactly when the states grouped under each observed
tag admit a common good action. Different tags may choose different actions. -/
theorem tag_suffices_iff (tag : State → Tag)
    (allowed : State → Action → Prop) (value : State → Action → ℚ) (ε : ℚ) :
    (∃ policy : Tag → Action, ∀ s, Good allowed value ε s (policy (tag s))) ↔
      ∀ t, ∃ a, ∀ s, tag s = t → Good allowed value ε s a := by
  constructor
  · rintro ⟨policy, h⟩ t
    exact ⟨policy t, fun s eq => eq ▸ h s⟩
  · intro h
    exact ⟨fun t => (h t).choose, fun s => (h (tag s)).choose_spec s rfl⟩

/-- Under unique acceptable answers this reduces to the observation
criterion used for goal readiness. -/
theorem unique_iff [Nonempty Action] (tag : State → Tag)
    (allowed : State → Action → Prop) (value : State → Action → ℚ) (ε : ℚ)
    (need : State → Action) (unique : ∀ s a, Good allowed value ε s a ↔ a = need s) :
    (∃ policy : Tag → Action, ∀ s, Good allowed value ε s (policy (tag s))) ↔
      Function.FactorsThrough need tag := by
  simp only [unique]
  exact GoalReadiness.observable_iff tag need

/-- Per-option errors compose along the comparison. A number common
to all scores in one state may be removed before bounding errors. -/
theorem score_bound {allowed : State → Action → Prop} {value : State → Action → ℚ}
    {s : State} {a : Action} {ε : ℚ} (estimate : Action → ℚ) (offset : ℚ)
    (accurate : ∀ b, allowed s b → |estimate b - (value s b + offset)| ≤ ε)
    (feasible : allowed s a) (best : ∀ b, allowed s b → estimate b ≤ estimate a) :
    Good allowed value (2 * ε) s a := by
  refine ⟨feasible, fun b hb => ?_⟩
  have up := (abs_le.mp (accurate a feasible)).2
  have low := (abs_le.mp (accurate b hb)).1
  linarith [best b hb]

/-- A high-scoring option for a subsidiary objective can lose parent
value by at most the advantage of its bonus over the other bonus.
Here the bonus already includes any discount to termination. -/
theorem bonus_bound (parent bonus : Action → ℚ) (a b : Action)
    (chosen : parent b + bonus b ≤ parent a + bonus a) :
    parent b - parent a ≤ bonus a - bonus b := by linarith

/-- The subtask may spend the entire bonus margin. The parent remains
free to prefer a different course. -/
theorem bonus_tight (gap : ℚ) (pos : 0 < gap) :
    let parent := fun proceed : Bool => if proceed then (0 : ℚ) else gap
    let bonus := fun proceed : Bool => if proceed then gap else 0
    parent true + bonus true = parent false + bonus false ∧
    parent true < parent false := by simp [pos]

/-- One complete trajectory: reward accumulated while pursuing an
option plus the discounted value on returning control to the parent. -/
def optionValue (γ reward continuation : ℚ) (steps : ℕ) :=
  reward + γ ^ steps * continuation

/-- Revising the continuation after a new observation can reverse a choice
even with identical immediate rewards. -/
theorem continuation_matters (γ : ℚ) (hγ : 0 < γ) (r x y : ℚ) (k : ℕ) :
    optionValue γ r x k < optionValue γ r y k ↔ x < y := by
  unfold optionValue
  exact (add_lt_add_iff_left r).trans (mul_lt_mul_iff_right₀ (pow_pos hγ k))

/-- Let a signal trigger review on a subset of cases. The advantage of
review already accounts for the fallback decision on those cases.
Overhead is paid even on cases that the signal correctly leaves alone. -/
theorem routing_pays_iff {ι : Type} (cases : Finset ι)
    (base gain reviewCost : ι → ℚ) (tagCost : ℚ) :
    (∑ i ∈ cases, base i) <
        (∑ i ∈ cases, (base i + gain i - reviewCost i)) - tagCost ↔
      tagCost + (∑ i ∈ cases, reviewCost i) < ∑ i ∈ cases, gain i := by
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  constructor <;> intro <;> linarith

end Mettapedia.CognitiveArchitecture.SubgoalChoice
