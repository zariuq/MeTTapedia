module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualAnswerRefinement

/-!
# A diagonal application hides a distinction needed by the next packet

These tests use only binding and therefore work over any signature with
a sort. Open solutions also illustrate a distinction which no equation on
the original names can see: a bijective permutation of fresh helpers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualRefinementControls

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open ContextualResidual ContextualFrameWorklist ContextualAnswerRefinement

variable {S : Signature} (s : S.Srt)

abbrev binary (_ : Unit) : MetaArity S := ([s, s], s)
abbrev closed : Empty → MetaArity S := Empty.elim

def left : Assignment (binary s) closed := fun _ => .var .zero
def right : Assignment (binary s) closed := fun _ => .var (.succ .zero)

def diagonal : Term (signature S (binary s)) [s] s :=
  .op (.inr (.mk ())) (.cons (.var .zero) (.cons (.var .zero) .nil))

def firstOnly : Problem (binary s) :=
  [(observe (generator (binary s) ()), observe (.var .zero : Term (signature S (binary s)) [s,s] s))]

theorem same_application :
    instantiate (left s) (diagonal s) = instantiate (right s) (diagonal s) := by
  rfl

theorem distinguished :
    Models (left s) (firstOnly s) ∧ ¬ Models (right s) (firstOnly s) := by
  unfold firstOnly
  rw [models_observed_iff, models_observed_iff, instantiate_generator, instantiate_generator]
  exact ⟨rfl, by intro h; cases h⟩

theorem diagonal_not_enough (result : Result (source := binary s) []) :
    ¬ Filters result (fun a : Assignment (binary s) closed => instantiate a (diagonal s)) := by
  intro filters
  obtain ⟨keep, spec⟩ := filters (firstOnly s)
  have old (a : Assignment (binary s) closed) : Recovered result a :=
    (recovered_iff _ _).mpr (by simp [Models])
  have kept := (spec _ (old (left s))).mpr (distinguished s).1
  change keep (instantiate (left s) (diagonal s)) at kept
  rw [same_application] at kept
  exact (distinguished s).2 ((spec _ (old (right s))).mp kept)

/-- In contrast, the whole body at distinct formal arguments is enough. -/
theorem body_enough (result : Result (source := binary s) []) :
    Filters result (fun a : Assignment (binary s) closed => a ()) := by
  apply (closed_filters_iff _ _).mpr
  intro a _ b _ same
  funext name
  cases name
  exact same

abbrev twins (_ : Bool) : MetaArity S := ([s,s], s)
def swap : Assignment (twins s) (twins s) := fun i => generator (twins s) (!i)

theorem swap_twice (x : Observation S (twins s)) :
    instantiateObservation (swap s) (instantiateObservation (swap s) x) = x := by
  rw [instantiateObservation_comp]
  have inverse : Assignment.compose (swap s) (swap s) = generator (twins s) := by
    funext name
    change instantiate (swap s) (generator (twins s) (!name)) = _
    rw [instantiate_generator]
    cases name <;> rfl
  rw [inverse, instantiateObservation_identity]

theorem different_open_solutions_same_diagram :
    swap s ≠ generator (twins s) ∧ diagram (swap s) = diagram (generator (twins s)) := by
  constructor
  · intro equality
    have same := congrFun equality true
    cases same
  · ext e
    simp only [diagram, Set.mem_ofPred_eq, instantiateObservation_identity]
    constructor
    · intro same
      simpa only [swap_twice] using congrArg (instantiateObservation (swap s)) same
    · exact congrArg (instantiateObservation (swap s))

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualRefinementControls
