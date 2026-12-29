module

public import Mettapedia.CognitiveArchitecture.InformationAndChoice

/-!
# When a delegated choice is as good as reconsidering

An executable plan induces a decision for each observation at one choice
point. An action can itself be a continuation. The value used here is
negative expected loss, before the costs of computing the decision. There
is no assumption that arbitrary observation policies are executable plans.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.DelegatedChoice

open Mettapedia.MachineLearning.SearchGuidance.ProgramDiscovery.DecisionValueOfInformation
open Mettapedia.CognitiveArchitecture.InformationAndChoice

variable {World Signal Action Program Tag : Type*} [Fintype World] [Fintype Signal]

/-- Comparison with the best program in a specified family. -/
def Best (d : DecisionExperiment World Signal Action) (run : Program → Signal → Action)
    (p : Program) : Prop :=
  ∀ q, signalRisk d (run p) ≤ signalRisk d (run q)

/-- Including a constant program is material. A restricted family that
cannot perform the fixed action need not improve on it. -/
theorem value_bounds (d : DecisionExperiment World Signal Action)
    (run : Program → Signal → Action) (p : Program) (best : Best d run p)
    (a : Action) (constant : ∃ q, run q = fun _ => a)
    (full : Signal → Action) (opt : IsRiskMinimizing d full) :
    -staticRisk d a ≤ -signalRisk d (run p) ∧ -signalRisk d (run p) ≤ -signalRisk d full := by
  obtain ⟨q, hq⟩ := constant
  have h := best q
  rw [hq, signalRisk_constant] at h
  exact ⟨neg_le_neg h, neg_le_neg (opt _)⟩

/-- Equality requires a *single* realizable program that can supply an
optimal answer in every observation cell, allowing ties and null cells. -/
theorem lossless_iff (d : DecisionExperiment World Signal Action)
    (run : Program → Signal → Action) (p : Program) (best : Best d run p)
    (full : Signal → Action) (opt : IsRiskMinimizing d full) :
    signalRisk d (run p) = signalRisk d full ↔
      ∃ q, ∀ s a, cell d s (run q s) ≤ cell d s a := by
  constructor
  · intro eq
    exact ⟨p, (optimal_iff_cells d _).mp fun r => eq.le.trans (opt r)⟩
  · rintro ⟨q, hq⟩
    exact le_antisymm ((best q).trans ((optimal_iff_cells d _).mpr hq full)) (opt _)

/-- For an unrestricted table on a compressed observation, equality means
that a common minimizer exists in each fibre. This is the expected-loss
counterpart of the per-state criterion in SubgoalChoice. -/
theorem table_lossless_iff (d : DecisionExperiment World Signal Action)
    (tag : Signal → Tag) (p : Tag → Action)
    (best : Best d (fun table => table ∘ tag) p)
    (full : Signal → Action) (opt : IsRiskMinimizing d full) :
    signalRisk d (p ∘ tag) = signalRisk d full ↔
      ∀ t, ∃ a, ∀ s, tag s = t → ∀ b, cell d s a ≤ cell d s b := by
  rw [lossless_iff d _ p best full opt]
  constructor
  · rintro ⟨q, hq⟩ t
    exact ⟨q t, fun s eq => eq ▸ hq s⟩
  · intro h
    exact ⟨fun t => (h t).choose, fun s => (h (tag s)).choose_spec s rfl⟩

/-- Cost can reverse the gross comparison. Compare the extra price of
reconsidering against the actual regret of this plan. -/
theorem reconsider_iff (d : DecisionExperiment World Signal Action)
    (plan full : Signal → Action) (planCost fullCost : ℝ) :
    -signalRisk d plan - planCost < -signalRisk d full - fullCost ↔
      fullCost - planCost < ∑ s, (cell d s (plan s) - cell d s (full s)) := by
  rw [Finset.sum_sub_distrib, ← signal_cells d plan, ← signal_cells d full]
  constructor <;> intro h <;> linarith

section Repetition

/- A test for a fast path that reuses the first decision once. The state
   may contain the entire history. The guard sees the initial state, the
   chosen action and the observation. It need not see the next state.
   The same stream of external inputs is used on both sides. -/
variable {S A Input Obs : Type*}
    (choose : S → A) (step : S → A → Input → S × Obs)
    (again : S → A → Obs → Bool)

/-- Reconsider after each result. -/
def deliberate : S → List Input → List A
  | _, [] => []
  | s, u :: us =>
      let a := choose s
      a :: deliberate (step s a u).1 us

/-- An accepted guard delegates one more action before reconsidering. -/
def delegate : S → List Input → List A
  | _, [] => []
  | s, [_] => [choose s]
  | s, u :: v :: us =>
      let a := choose s
      let r := step s a u
      a :: (if again s a r.2 then
              a :: delegate (step r.1 a v).1 us
            else delegate r.1 (v :: us))

/-- The two steps agree precisely when the observed guard never
licenses a different decision. The second input can repeat the first. -/
theorem same_traces_iff :
    (∀ s us, delegate choose step again s us = deliberate choose step s us) ↔
      ∀ s u, again s (choose s) (step s (choose s) u).2 = true →
        choose (step s (choose s) u).1 = choose s := by
  constructor
  · intro eq s u h
    have pair := eq s [u, u]
    simp [delegate, deliberate, h] at pair
    exact pair.symm
  · intro h s us
    induction us using List.twoStepInduction generalizing s with
    | nil => rfl
    | singleton u => rfl
    | cons_cons u v us ih vh =>
      by_cases run : again s (choose s) (step s (choose s) u).2 = true
      · simp only [delegate, deliberate, run, ite_true, h s u run, ih]
      · simp [delegate, run, vh, deliberate]

#print axioms same_traces_iff

end Repetition

#print axioms value_bounds
#print axioms lossless_iff
#print axioms table_lossless_iff
#print axioms reconsider_iff

end Mettapedia.CognitiveArchitecture.DelegatedChoice
