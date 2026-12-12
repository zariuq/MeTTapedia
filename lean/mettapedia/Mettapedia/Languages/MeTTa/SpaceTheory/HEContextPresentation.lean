module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusPresentations
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEExecutablePorts

/-! Re-presenting the caller retains context identities, even if two
different identities have the same handle. Entering a child saves the
actual parent continuation and keeps the current world. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEContextPresentation

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Completed
open RecursiveTasks.Contextual (Continuation)
open FramePresentation (Agrees)
open HEContextEntry (Request Resulting)
open HEFocused (Focus Parent)
open HEFocusPresentations

variable {Context World : Type}

theorem moves (env : WorldEnvironment Context World) (p : Policy) {worlds : World → World → Prop}
    {world world' : World} (live : worlds world world') (label : Context) (request : Request)
    {frame : Frame} (same : Agrees request.frame frame)
    {stack stack' : List Continuation} (pending : Stacks stack stack') {parents parents' : List (Parent Context)}
    (saved : Parents Context parents parents') {seen seen' : List Result} (history : Results seen seen')
    {source : Focus Context World}
    (stepped : HEExecutablePorts.Move env p ⟨world, label, .work request.task, stack, parents, seen⟩ source) :
    ∃ target, HEExecutablePorts.Move env p
      ⟨world', label, .work ({request with frame := frame} : Request).task, stack', parents', seen'⟩ target ∧
      FocusAgrees worlds source target := by
  have chosen := (HEContextEntry.step_iff request world label stack parents seen source).mp stepped
  rcases request with ⟨retained, scope, caller, status, instruction, before⟩
  cases instruction with
  | evalc operand handle =>
    obtain ⟨child, named, rfl⟩ := chosen
    refine ⟨_, (HEContextEntry.step_iff _ _ _ _ _ _ _).mpr ⟨child, named, rfl⟩,
      ⟨live, rfl, .work ?_, .nil, .cons ⟨rfl, pending⟩ saved, history⟩⟩
    rw [same.read p operand]
    exact .invocation same
  | metta operand expected handle =>
    obtain ⟨child, named, rfl⟩ := chosen
    exact ⟨_, (HEContextEntry.step_iff _ _ _ _ _ _ _).mpr ⟨child, named, rfl⟩,
      ⟨live, rfl, .work (.atom same), .nil, .cons ⟨rfl, pending⟩ saved, history⟩⟩
  | contextSpace =>
    have exactSource : source = ⟨world, label, .returning [(.grounded (env.services.contextPayload label), before)],
      stack, parents, seen⟩ := chosen
    subst source
    exact ⟨_, (HEContextEntry.step_iff _ _ _ _ _ _ _).mpr rfl,
      ⟨live, rfl, .returning (singleton _ same), pending, saved, history⟩⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HEContextPresentation
