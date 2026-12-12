module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusPresentations
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEExecutablePorts

/-! The same minimal instruction admits the same branch after its frame is
represented differently. In particular no-match quantifies over all
candidate bindings, rather than over a representation's search results. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEMinimalPresentation

open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps (unifyCandidate_congr_incoming unifyNoMatch_congr_incoming)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Task Continuation)
open HEFocused (Focus Leaf NativeRequest)
open HEFocusPresentations

theorem plan {dispatch : GroundedDispatch} {p : Policy} {a b : Task} (entry : TaskAgrees a b)
    {body : Leaf} {front : List Continuation} (chosen : HEMinimalEntry.Plan dispatch p a body front) :
    ∃ body' front', HEMinimalEntry.Plan dispatch p b body' front' ∧ LeafAgrees body body' ∧ Stacks front front' := by
  cases chosen with
  | data bare =>
    cases entry with
    | minimal frame => exact ⟨_, _, .data bare, .returning (singleton _ frame), .nil⟩
  | eval =>
    cases entry with
    | minimal frame => exact ⟨_, _, .eval, .work (by rw [frame.read]; exact .invocation frame), .nil⟩
  | chain =>
    cases entry with
    | minimal frame => exact ⟨_, _, .chain, .work (.minimal frame), .cons (.boundaryBatch _ _ _ _) .nil⟩
  | unify matched annotated =>
    cases entry with
    | minimal frame =>
      have forward := (unifyCandidate_congr_incoming frame.bindings).mp matched
      have read := frame.environment ▸ annotated
      exact ⟨_, _, .unify forward read, .returning (results_refl _), .nil⟩
  | noMatch absent =>
    cases entry with
    | minimal frame =>
      exact ⟨_, _, .noMatch ((unifyNoMatch_congr_incoming frame.bindings).mp absent), .returning (singleton _ frame), .nil⟩
  | badArity arity =>
    cases entry with
    | minimal frame => exact ⟨_, _, .badArity arity, .returning (singleton _ frame), .nil⟩
  | cons =>
    cases entry with
    | minimal frame => exact ⟨_, _, .cons, .returning (singleton _ frame), .nil⟩
  | decons =>
    cases entry with
    | minimal frame => exact ⟨_, _, .decons, .returning (singleton _ frame), .nil⟩
  | function shape =>
    cases entry with
    | minimal frame => exact ⟨_, _, .function shape, .work (.body frame), .cons (.boundaryBatch _ _ _ _) .nil⟩

structure Ordinary (task : Task) : Prop where
  supported : HEMinimalEntry.covered task = true
  native : NativeRequest.recognize task = none
  noScope : HEContextEntry.Request.recognize task = none
  snapshot : HESnapshotEntry.covered task = false

variable {Context World : Type}

theorem moves (env : WorldEnvironment Context World) (p : Policy) {worlds : World → World → Prop}
    {first second : Focus Context World} (same : FocusAgrees worlds first second)
    {a b : Task} (working : first.leaf = .work a) (working' : second.leaf = .work b)
    (guard : Ordinary a) (guard' : Ordinary b) {source : Focus Context World}
    (stepped : HEExecutablePorts.Move env p first source) :
    ∃ target, HEExecutablePorts.Move env p second target ∧ FocusAgrees worlds source target := by
  rcases first with ⟨world, label, leaf, stack, parents, published⟩
  rcases second with ⟨world', label', leaf', stack', parents', published'⟩
  change leaf = .work a at working
  change leaf' = .work b at working'
  subst leaf
  subst leaf'
  obtain ⟨live, labels, current, frames, callers, history⟩ := same
  change label = label' at labels
  subst label'
  cases current with
  | work tasks =>
    obtain ⟨body, front, selected, rfl⟩ := (HEMinimalEntry.step_iff env p _ guard.supported
      guard.native guard.noScope guard.snapshot _ _ _ _ _ source).mp stepped
    obtain ⟨body', front', executed, work, prepared⟩ := plan tasks selected
    exact ⟨_, (HEMinimalEntry.step_iff env p _ guard'.supported guard'.native guard'.noScope guard'.snapshot
      _ _ _ _ _ _).mpr ⟨body', front', executed, rfl⟩, ⟨live, rfl, work, List.rel_append prepared frames, callers, history⟩⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HEMinimalPresentation
