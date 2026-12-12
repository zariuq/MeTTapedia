module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusPresentations
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEExecutablePorts

/-! Application scheduling preserves corresponding pending occurrences,
including a stopped argument and the untried siblings behind it. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEApplicationPresentation

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Completed
open RecursiveTasks.Contextual (Task Continuation)
open HEFocused (Leaf Focus)
open HEFocusPresentations

theorem plan {a b : Task} (input : TaskAgrees a b) {body : Leaf} {front : List Continuation}
    (scheduled : HEApplicationEntry.Plan a body front) :
    ∃ body' front', HEApplicationEntry.Plan b body' front' ∧ LeafAgrees body body' ∧ Stacks front front' := by
  cases scheduled with
  | tupleEmpty =>
    cases input with
    | tuple same => exact ⟨_, _, .tupleEmpty, .returning (singleton _ same), .nil⟩
  | tupleOne =>
    cases input with
    | tuple same => exact ⟨_, _, .tupleOne, .work (.atom same), .cons .singleton .nil⟩
  | tupleMore =>
    cases input with
    | tuple same => exact ⟨_, _, .tupleMore, .work (.atom same), .cons (.branches _ _ _) .nil⟩
  | branchesEnd =>
    cases input with
    | branches rows => cases rows; exact ⟨_, _, .branchesEnd, .returning .nil, .nil⟩
  | branchesStop stopped =>
    cases input with
    | branches rows =>
      cases rows with
      | cons first rest => exact ⟨_, _, .branchesStop (by simpa only [← first.1] using stopped),
          .work (.branches rest), .cons (.prepend (.cons first .nil)) .nil⟩
  | branchesNext kept =>
    cases input with
    | branches rows =>
      cases rows with
      | cons first rest =>
        exact ⟨_, _, .branchesNext (by simpa only [← first.1] using kept),
          .work (by rw [first.1]; exact .tuple (result_frame first)),
          .cons (by rw [first.1]; exact .tupleTail _) (.cons (.append (.branches rest)) .nil)⟩
  | argumentsEnd =>
    cases input with
    | arguments same => exact ⟨_, _, .argumentsEnd, .returning (singleton _ same), .nil⟩
  | argumentsNext =>
    cases input with
    | arguments same => exact ⟨_, _, .argumentsNext, .work (.atom same), .cons (.arguments _ _ _ _) .nil⟩
  | argumentBranchesEnd =>
    cases input with
    | argumentBranches rows => cases rows; exact ⟨_, _, .argumentBranchesEnd, .returning .nil, .nil⟩
  | argumentBranchesStop stopped =>
    cases input with
    | argumentBranches rows =>
      cases rows with
      | cons first rest => exact ⟨_, _, .argumentBranchesStop (by simpa only [ArgumentStopped, ← first.1] using stopped),
          .work (.argumentBranches rest), .cons (.prepend (.cons first .nil)) .nil⟩
  | argumentBranchesNext kept =>
    cases input with
    | argumentBranches rows =>
      cases rows with
      | cons first rest => exact ⟨_, _, .argumentBranchesNext (by simpa only [ArgumentStopped, ← first.1] using kept),
          .work (by rw [first.1]; exact .arguments (result_frame first)),
          .cons (by rw [first.1]; exact .argumentTail _) (.cons (.append (.argumentBranches rest)) .nil)⟩
  | functionStart arity =>
    cases input with
    | function same => exact ⟨_, _, .functionStart arity, .work (.atom same), .cons (.functionHeads _ _ _) .nil⟩
  | functionBranchesEnd =>
    cases input with
    | functionBranches rows => cases rows; exact ⟨_, _, .functionBranchesEnd, .returning .nil, .nil⟩
  | functionBranchesStop stopped =>
    cases input with
    | functionBranches rows =>
      cases rows with
      | cons first rest => exact ⟨_, _, .functionBranchesStop (by simpa only [← first.1] using stopped),
          .work (.functionBranches rest), .cons (.prepend (.cons first .nil)) .nil⟩
  | functionBranchesNext kept =>
    cases input with
    | functionBranches rows =>
      cases rows with
      | cons first rest => exact ⟨_, _, .functionBranchesNext (by simpa only [← first.1] using kept),
          .work (by rw [first.1]; exact .arguments (result_frame first)),
          .cons (by rw [first.1]; exact .functionAssemble _) (.cons (.append (.functionBranches rest)) .nil)⟩
  | invocationsEnd =>
    cases input with
    | invocations frames => cases frames; exact ⟨_, _, .invocationsEnd, .returning .nil, .nil⟩
  | invocationsNext =>
    cases input with
    | invocations frames =>
      cases frames with
      | cons first rest => exact ⟨_, _, .invocationsNext, .work (.function first),
          .cons (.calls _ _ _) (.cons (.append (.invocations rest)) .nil)⟩
  | callsEnd =>
    cases input with
    | calls rows => cases rows; exact ⟨_, _, .callsEnd, .returning .nil, .nil⟩
  | callsNext =>
    cases input with
    | calls rows =>
      cases rows with
      | cons first rest => exact ⟨_, _, .callsNext, .work (by rw [first.1]; exact .call (result_frame first)),
          .cons (.append (.calls rest)) .nil⟩

variable {Context World : Type}

theorem moves (env : WorldEnvironment Context World) (p : Policy) {worlds : World → World → Prop}
    {first second : Focus Context World} (same : FocusAgrees worlds first second)
    {task : Task} (working : first.leaf = .work task) (application : HEApplicationEntry.covered task = true)
    {source : Focus Context World} (stepped : HEExecutablePorts.Move env p first source) :
    ∃ target, HEExecutablePorts.Move env p second target ∧ FocusAgrees worlds source target := by
  rcases first with ⟨world, label, leaf, stack, parents, published⟩
  rcases second with ⟨world', label', leaf', stack', parents', published'⟩
  change leaf = .work task at working
  subst leaf
  obtain ⟨live, labels, current, frames, callers, history⟩ := same
  change label = label' at labels
  subst label'
  cases current with
  | work tasks =>
    obtain ⟨body, front, chosen, rfl⟩ := (HEApplicationEntry.step_iff env p _ application _ _ _ _ _ source).mp stepped
    obtain ⟨body', front', executed, work, pending⟩ := plan tasks chosen
    exact ⟨_, (HEApplicationEntry.step_iff env p _ executed.covered _ _ _ _ _ _).mpr ⟨body', front', executed, rfl⟩,
      ⟨live, rfl, work, List.rel_append pending frames, callers, history⟩⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HEApplicationPresentation
