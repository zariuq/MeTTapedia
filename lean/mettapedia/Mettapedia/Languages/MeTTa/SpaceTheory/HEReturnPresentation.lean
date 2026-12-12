module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusPresentations
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEReturnOffers

/-! A related answer batch resumes a related continuation. This includes
success priority, old answers saved during `append`, and joining an inner
context back to its caller. The transport does not rerun producer work. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEReturnPresentation

open Mettapedia.Languages.MeTTa.HE (isErrorAtom)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Continuation)
open Mettapedia.Languages.MeTTa.HE.FramePresentation (Agrees)
open MachineReports.UpToRenaming (Presents)
open HEFocused (Focus Leaf Parent)
open HEFocusPresentations
open Mettapedia.Machines.OrderedProtocol.Completion (SuccessPriorityRel)

theorem read_related (p : Policy) {first second : Result} (same : Presents first second) :
    Presents (readResult p first) (readResult p second) :=
  ⟨by simp only [readResult, same.1, Frame.read, same.2.1], same.2⟩

theorem publish_related (p : Policy) (original : Atom) {first second : Result} (same : Presents first second) :
    Presents (publishResult p original first) (publishResult p original second) :=
  ⟨by simp only [publishResult, Entry.Value.publish, Entry.publish, same.1], same.2⟩

theorem singleton_related {left right : Result} (same : Presents left right) :
    Presents (tupleSingleton left) (tupleSingleton right) := by
  simp only [tupleSingleton, same.1]
  split
  · exact same
  · exact ⟨rfl, same.2⟩

theorem tupleTail_related (head : Entry.Value) {left right : Result} (same : Presents left right) :
    Presents (tuplePrepend head left) (tuplePrepend head right) := by
  simp only [tuplePrepend, same.1]
  split
  · exact same
  · exact ⟨rfl, same.2⟩

theorem argumentTail_related (head : Entry.Value) {left right : Result} (same : Presents left right) :
    Presents (argumentPrepend head left) (argumentPrepend head right) := by
  simp only [argumentPrepend, same.1]
  split
  · exact ⟨rfl, same.2⟩
  · exact same

theorem assemble_related (head : Entry.Value) {left right : Result} (same : Presents left right) :
    Presents (functionAssemble head left) (functionAssemble head right) := by
  simp only [functionAssemble, same.1]
  split
  · exact ⟨rfl, same.2⟩
  · exact same

theorem diagnostics_related (errors : List Atom) {left right : Frame} (same : Agrees left right) :
    Results (diagnosticResults errors left) (diagnosticResults errors right) := by
  induction errors with
  | nil => exact .nil
  | cons error rest ih => exact .cons ⟨rfl, same.environment, same.bindings⟩ ih

variable {Context World : Type}

theorem plan {services : WorldServices Context World} {p : Policy} {frame frame' : Continuation}
    {answers answers' : List Result} (stack : ContinuationAgrees frame frame') (batch : Results answers answers')
    {body : Leaf} {front : List Continuation} (source : HESnapshotEntry.ReturnPlan services p frame answers body front) :
    ∃ body' front', HESnapshotEntry.ReturnPlan services p frame' answers' body' front' ∧
      LeafAgrees body body' ∧ Stacks front front' := by
  cases source with
  | collect enabled =>
    cases stack with
    | collect saved => exact ⟨_, [], .collect enabled, .work (.capture batch saved), .nil⟩
  | ordinary ordinary =>
    cases ordinary with
    | publish priority =>
      cases stack
      have read : Results (answers.map (readResult p)) (answers'.map (readResult p)) :=
        List.rel_map (fun _ _ item => read_related p item) batch
      obtain ⟨_, selected, paired⟩ := priority.transfer read (fun item => congrArg (fun row => isErrorAtom row.erase) item.1)
      exact ⟨_, [], .ordinary (.publish selected), .returning (List.rel_map (fun _ _ item => publish_related p _ item) paired), .nil⟩
    | singleton =>
      cases stack
      exact ⟨_, [], .ordinary .singleton, .returning (List.rel_map (fun _ _ item => singleton_related item) batch), .nil⟩
    | branches =>
      cases stack
      exact ⟨_, [], .ordinary .branches, .work (.branches batch), .nil⟩
    | tupleTail =>
      cases stack
      exact ⟨_, [], .ordinary .tupleTail, .returning (List.rel_map (fun _ _ item => tupleTail_related _ item) batch), .nil⟩
    | arguments =>
      cases stack
      exact ⟨_, [], .ordinary .arguments, .work (.argumentBranches batch), .nil⟩
    | argumentTail =>
      cases stack
      exact ⟨_, [], .ordinary .argumentTail, .returning (List.rel_map (fun _ _ item => argumentTail_related _ item) batch), .nil⟩
    | functionHeads =>
      cases stack
      exact ⟨_, [], .ordinary .functionHeads, .work (.functionBranches batch), .nil⟩
    | functionAssemble =>
      cases stack
      exact ⟨_, [], .ordinary .functionAssemble, .returning (List.rel_map (fun _ _ item => assemble_related _ item) batch), .nil⟩
    | diagnostics =>
      cases stack with
      | diagnostics saved => exact ⟨_, [], .ordinary .diagnostics,
          .returning (List.rel_append batch (diagnostics_related _ saved)), .nil⟩
    | boundaryBatch =>
      cases stack
      exact ⟨_, [], .ordinary .boundaryBatch, .work (.boundaryBatch batch), .nil⟩
    | calls =>
      cases stack
      exact ⟨_, [], .ordinary .calls, .work (.calls batch), .nil⟩
    | append =>
      cases stack with
      | append saved => exact ⟨_, _, .ordinary .append, .work saved, .cons (.prepend batch) .nil⟩
    | prepend =>
      cases stack with
      | prepend saved => exact ⟨_, [], .ordinary .prepend, .returning (List.rel_append saved batch), .nil⟩

theorem moves (env : WorldEnvironment Context World) (p : Policy) {worlds : World → World → Prop}
    {first second : Focus Context World} (same : FocusAgrees worlds first second)
    {answers : List Result} (returned : first.leaf = .returning answers)
    {source : Focus Context World} (stepped : HEExecutablePorts.Move env p first source) :
    ∃ target, HEExecutablePorts.Move env p second target ∧ FocusAgrees worlds source target := by
  rcases first with ⟨world, label, leaf, stack, parents, emitted⟩
  rcases second with ⟨world', label', leaf', stack', parents', emitted'⟩
  change leaf = .returning answers at returned
  subst leaf
  obtain ⟨live, labels, current, frames, callers, history⟩ := same
  change label = label' at labels
  subst label'
  cases current with
  | @returning _ right paired =>
    cases frames with
    | nil =>
      have arrived := (HEFocused.return_step_iff world label answers parents emitted source).mp stepped
      have pairedReturn := returnNext_related live label paired callers history
      rw [arrived] at pairedReturn
      cases resumed : HEFocused.returnNext world' label right parents' emitted' with
      | none => rw [resumed] at pairedReturn; cases pairedReturn
      | some target =>
        rw [resumed] at pairedReturn
        cases pairedReturn with
        | some agreed => exact ⟨target, (HEFocused.return_step_iff _ _ _ _ _ _).mpr resumed, agreed⟩
    | cons linked below =>
      obtain ⟨body, front, following, rfl⟩ := (HESnapshotEntry.return_iff env p _ _ _ _ _ _ _ source).mp stepped
      obtain ⟨body', front', executed, work, prepared⟩ := plan linked paired following
      exact ⟨_, (HESnapshotEntry.return_iff env p _ _ _ _ _ _ _ _).mpr ⟨body', front', executed, rfl⟩,
        ⟨live, rfl, work, List.rel_append prepared below, callers, history⟩⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HEReturnPresentation
