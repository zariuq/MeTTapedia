module

public import Mettapedia.ProbabilityTheory.Hypercube.FiniteBelief
public import Mettapedia.ProbabilityTheory.BeliefFunctions.IncidenceExecution

/-!
# Separation controls for belief, credal prediction and combination
-/


@[expose] public section

namespace Mettapedia.ProbabilityTheory.Hypercube.BeliefControls

open Finset Mettapedia.InformationTheory Mettapedia.ProbabilityTheory.BeliefFunctions
open Mettapedia.ProbabilityTheory.BeliefFunctions.IncidenceExecution.Controls
open Mettapedia.ProbabilityTheory.Hypercube.FiniteCredal
open scoped BigOperators

def twiceWeight (omitted x : Fin 3) : ℤ :=
  if x = omitted then 0 else 1

private theorem normalized : ∀ omitted : Fin 3, ∑ x, twiceWeight omitted x = 2 := by
  decide +kernel

/-- Send an outcome uniformly to the other two outcomes. -/
noncomputable def otherTwo (omitted : Fin 3) : Prob (Fin 3) :=
  ⟨fun x => (twiceWeight omitted x : ℝ) / 2, by
    constructor
    · intro x
      by_cases equal : x = omitted <;> simp [twiceWeight, equal]
    · rw [← Finset.sum_div, ← Int.cast_sum, normalized]
      norm_num⟩

private theorem lowerInteger : ∀ event : Finset (Fin 3),
    (∀ i : Fin 3, twiceCapacity event ≤ ∑ x ∈ event, twiceWeight i x) ∧
      ∃ i : Fin 3, twiceCapacity event = ∑ x ∈ event, twiceWeight i x := by
  decide +kernel

private theorem event_otherTwo (i : Fin 3) (event : Finset (Fin 3)) :
    eventProbability (otherTwo i) event = ((∑ x ∈ event, twiceWeight i x : ℤ) : ℝ) / 2 := by
  rw [eventProbability_eq_sum]
  change (∑ x ∈ event, (twiceWeight i x : ℝ) / 2) = _
  rw [← Finset.sum_div, Int.cast_sum]

theorem lower_otherTwo (event : Finset (Fin 3)) :
    IsLeast ((fun p => eventProbability p event) '' generated otherTwo) (capacity event) := by
  obtain ⟨i, attain⟩ := (lowerInteger event).2
  refine ⟨⟨otherTwo i, generated_contains otherTwo i, ?_⟩, ?_⟩
  · change eventProbability (otherTwo i) event = capacity event
    rw [event_otherTwo, capacity, attain]
  · rintro _ ⟨p, ⟨w, rfl⟩, rfl⟩
    change capacity event ≤ eventProbability (Prob.bind w otherTwo) event
    rw [eventProbability_bind]
    calc
      capacity event = ∑ i, w.1 i * capacity event := by
        rw [← Finset.sum_mul, w.2.2, one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (w.2.1 j)
        rw [event_otherTwo, capacity]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (lowerInteger event).1 j) (by norm_num)

/-- A single vacuous focal set becomes a credal set outside the belief family
after stochastic prediction. -/
theorem prediction_leaves_belief_family :
    ¬ ∃ m : MassFunction (Fin 3),
      (fun p => Prob.bind p otherTwo) ''
        credalSet (MassFunction.singleFocal Finset.univ Finset.univ_nonempty) = credalSet m := by
  rintro ⟨m, image⟩
  rw [credal_singleFocal_univ] at image
  have eq_generated : Set.range (fun p => Prob.bind p otherTwo) = credalSet m := by
    simpa only [Set.image_univ] using image
  apply capacity_not_belief
  refine ⟨m, funext fun event => ?_⟩
  have bound := (credal_belief_plausibility m event).1
  rw [← eq_generated] at bound
  exact bound.unique (lower_otherTwo event)

private theorem intersection_singleFocal {X : Type*} [Fintype X] [DecidableEq X]
    (A B : Finset X) (a : A.Nonempty) (b : B.Nonempty) :
    (MassFunction.singleFocal A a).intersectionLaw (MassFunction.singleFocal B b) =
      Prob.dirac (A ∩ B) := by
  change Prob.bind (Prob.dirac A) (fun C => Prob.coarsen (Prob.dirac B) (C ∩ ·)) = _
  rw [Prob.bind_dirac, Prob.coarsen_dirac]

theorem opposingSingletons_conflict :
    (MassFunction.singleFocal ({false} : Finset Bool) (singleton_nonempty _)).dempster
      (MassFunction.singleFocal {true} (singleton_nonempty _)) = none := by
  apply (MassFunction.dempster_none_iff _ _).2
  rw [intersection_singleFocal]
  simp [show ({false} : Finset Bool) ∩ {true} = ∅ by decide]

theorem coalescedSingletons_agree :
    (MassFunction.singleFocal ({()} : Finset Unit) (singleton_nonempty _)).dempster
      (MassFunction.singleFocal {()} (singleton_nonempty _)) ≠ none := by
  intro conflict
  have mass := (MassFunction.dempster_none_iff _ _).1 conflict
  rw [intersection_singleFocal] at mass
  simp at mass

theorem combination_does_not_commute_with_coalescing :
    let first := MassFunction.singleFocal ({false} : Finset Bool) (singleton_nonempty _)
    let second := MassFunction.singleFocal ({true} : Finset Bool) (singleton_nonempty _)
    let collapse : Bool → Unit := fun _ => ()
    (first.dempster second).map (fun m => m.pushforward collapse) ≠
      (first.pushforward collapse).dempster (second.pushforward collapse) := by
  dsimp only
  rw [opposingSingletons_conflict, MassFunction.pushforward_singleFocal,
    MassFunction.pushforward_singleFocal]
  exact fun equality => coalescedSingletons_agree equality.symm

end Mettapedia.ProbabilityTheory.Hypercube.BeliefControls
