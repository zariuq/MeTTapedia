module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEContinuationSupport
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEContinuationSupport
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldRenamingExamples
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldRenamingExamples

/-!
# Retained names of the finite live HE world

The modeled native host has two named spaces and an ordered store of snapshot frames.
An extension of a name correspondence must protect both spaces, including the inactive
one, and the entire captured frame, not just names visible in the active local query.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming.Examples.WorldSupport

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Result Frame)
open Mettapedia.Languages.MeTTa.HE.Spec.Type.Presentation.TypeSubst (typeVars)
open Mettapedia.Languages.MeTTa.HE.Spec.Type.Presentation.ScopeObservation (renameTypeVars_congr_on_typeVars)
open Mettapedia.Languages.MeTTa.HE.Spec.Type.RuntimeRefinement (renameTypeVars)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (WorldConfiguration)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open ContinuationSupport (Agree retainedNames configuration_agrees extends_live_convention)
open TraceExtension (frameNames frame_agrees traceNames)

def worldNames (world : World) : List String :=
  (world.1 false).flatMap typeVars ++ (world.1 true).flatMap typeVars ++ world.2.flatMap frameNames

theorem rename_world_agrees {p q : Equiv.Perm String} (world : World) (same : Agree p q (worldNames world)) :
    renameWorld p world = renameWorld q world := by
  apply Prod.ext
  · funext label
    simp only [renameWorld_base, renameBase_apply]
    apply List.map_congr_left
    intro atom contained
    apply renameTypeVars_congr_on_typeVars atom
    intro name occurs
    have localName : name ∈ (world.1 label).flatMap typeVars := List.mem_flatMap.mpr ⟨atom, contained, occurs⟩
    exact same name (List.mem_append_left _ (by
      cases label with
      | false => exact List.mem_append_left _ localName
      | true => exact List.mem_append_right _ localName))
  · simp only [renameWorld_saved]
    apply List.map_congr_left
    intro frame held
    apply frame_agrees p q frame
    intro name occurs
    exact same name (List.mem_append_right _ (List.mem_flatMap.mpr ⟨frame, held, occurs⟩))

/-- Extend the correspondence of the actual live model without moving either space,
the captured frames, the saved control, or anything already observed. -/
theorem extends_model_convention (prior : Equiv.Perm String) (state : WorldConfiguration Bool World)
    (past : Trace Result) (visible fresh chosen : List String)
    (freshDistinct : fresh.Nodup) (chosenDistinct : chosen.Nodup) (aligned : fresh.length = chosen.length)
    (sourceNew : ∀ name ∈ fresh, name ∉ visible ++ worldNames state.world ++ retainedNames state ++ traceNames past)
    (targetNew : ∀ name ∈ chosen,
      name ∉ (visible ++ worldNames state.world ++ retainedNames state ++ traceNames past).map prior) :
    ∃ next : Equiv.Perm String, Agree next prior visible ∧
      configuration next (renameWorld next) state = configuration prior (renameWorld prior) state ∧
      renameTrace next past = renameTrace prior past ∧ fresh.map next = chosen := by
  obtain ⟨next, fixed, continuation, trace, selected⟩ := extends_live_convention prior (renameWorld prior)
    state past (visible ++ worldNames state.world) fresh chosen freshDistinct chosenDistinct aligned sourceNew targetNew
  have worlds := rename_world_agrees state.world (fun name inWorld => fixed name (List.mem_append_right _ inWorld))
  exact ⟨next, fun name known => fixed name (List.mem_append_left _ known),
    (configuration_agrees (p := next) (q := next) _ _ state worlds (fun _ _ => rfl)).trans continuation, trace, selected⟩

def asleep : World :=
  (fun active => if active then [] else [.var "dormant"], [Completed.Controls.argumentAliasFrame])

theorem ignoring_an_inactive_context_can_change_the_world :
    renameWorld (Equiv.swap "dormant" "new") asleep ≠ asleep := by
  intro same
  have slot := congrArg (fun world : World => world.1 false) same
  simp [asleep, Equiv.swap_apply_left] at slot

#guard (worldNames asleep).contains "dormant" && (worldNames asleep).contains "x" && (worldNames asleep).contains "y"

#print axioms rename_world_agrees
#print axioms extends_model_convention
#print axioms ignoring_an_inactive_context_can_change_the_world

end Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming.Examples.WorldSupport
