module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusPresentations
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEExecutablePorts

/-! Snapshot operations depend on program state and an ordered population
of stored frames. Equivalent frames may share a handle without conflating
handle identity or rolling back the current program state. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotPresentation

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Spec.Eval Spec.Eval.Completed
open Spec.Bindings.ScopeObservation (LogicalMergeRel)
open FramePresentation (Agrees)
open RecursiveTasks.Contextual (Task Continuation)
open HEFocused (Focus Leaf)
open HEFocusPresentations

variable {Context World Base : Type}

structure Ports (snapshot : SnapshotServices Context World) (worlds : World → World → Prop) : Prop where
  capture {label : Context} {first second reached : World} {a b : Frame} {key : GroundedValue} :
    worlds first second → Agrees a b → snapshot.capture label first a key reached →
    ∃ reached', snapshot.capture label second b key reached' ∧ worlds reached reached'
  restore {label : Context} {first second : World} {a : Frame} {key : GroundedValue} :
    worlds first second → snapshot.restore label first key a →
    ∃ b, snapshot.restore label second key b ∧ Agrees a b

def AppendWorldAgrees (first second : Base × List Frame) : Prop := first.1 = second.1 ∧ Frames first.2 second.2

theorem appendModel_ports (Context Base : Type) : Ports (SnapshotServices.appendModel Context Base) AppendWorldAgrees where
  capture := by
    intro label first second reached a b key worlds related captured
    obtain ⟨rfl, rfl⟩ := captured
    exact ⟨(second.1, second.2 ++ [b]), ⟨congrArg GroundedValue.int (by exact_mod_cast worlds.2.length_eq), rfl⟩,
      worlds.1, List.rel_append worlds.2 (.cons related .nil)⟩
  restore := by
    intro label first second a key worlds loaded
    obtain ⟨index, rfl, found⟩ := loaded
    obtain ⟨left, same⟩ := List.getElem?_eq_some_iff.mp found
    have right : index < second.2.length := worlds.2.length_eq ▸ left
    let selected := second.2[index]'right
    refine ⟨selected, ⟨index, rfl, List.getElem?_eq_some_iff.mpr ⟨right, rfl⟩⟩, ?_⟩
    exact same ▸ worlds.2.get left right

theorem plan {env : WorldServices Context World} {p : Policy} {worlds : World → World → Prop}
    (services : ∀ {snapshot}, env.snapshots = some snapshot → Ports snapshot worlds)
    {first second next : World} {label : Context} (live : worlds first second) {a b : Task} (tasks : TaskAgrees a b)
    {body : Leaf} {front : List Continuation} (licensed : HESnapshotEntry.Plan env p first label a next body front) :
    ∃ next' body' front', HESnapshotEntry.Plan env p second label b next' body' front' ∧
      worlds next next' ∧ LeafAgrees body body' ∧ Stacks front front' := by
  cases licensed with
  | openCollapse enabled =>
    cases tasks with
    | minimal frame => exact ⟨_, _, _, .openCollapse enabled, live, .work (.minimal frame), .cons (.collect frame) .nil⟩
  | packed enabled =>
    cases tasks with
    | capture related frame => cases related; exact ⟨_, _, _, .packed enabled, live, .returning (singleton _ frame), .nil⟩
  | skipEmpty enabled empty =>
    cases tasks with
    | capture related frame =>
      cases related with
      | cons first tail =>
        exact ⟨_, _, _, .skipEmpty enabled (by simpa only [← first.1] using empty), live, .work (.capture tail frame), .nil⟩
  | capture enabled nonempty captured =>
    cases tasks with
    | capture related frame =>
      cases related with
      | cons first tail =>
        obtain ⟨reached, abstracted, agrees⟩ := (services enabled).capture live (result_frame first) captured
        refine ⟨reached, _, _, .capture enabled (by simpa only [← first.1] using nonempty) abstracted, agrees, .work ?_, .nil⟩
        rw [first.1]
        exact .capture tail frame
  | openSuperpose enabled =>
    cases tasks with
    | minimal frame => exact ⟨_, _, _, .openSuperpose enabled, live, .work (.restore .nil frame), .nil⟩
  | exhausted enabled =>
    cases tasks with
    | restore paired frame => exact ⟨_, _, _, .exhausted enabled, live, .returning (List.rel_reverse paired), .nil⟩
  | restore enabled loaded merged =>
    cases tasks with
    | restore paired frame =>
      obtain ⟨_, equivalent, sameSnapshot⟩ := (services enabled).restore live loaded
      have restored := (Frame.SnapshotMergeRel.represent_inputs_iff sameSnapshot.bindings frame.bindings).mpr merged
      rw [sameSnapshot.represent, frame.represent] at restored
      exact ⟨_, _, _, .restore enabled equivalent restored, live, .work (.restore (.cons (by exact ⟨rfl, rfl, .refl _⟩) paired) frame), .nil⟩
  | reject enabled loaded conflict =>
    cases tasks with
    | restore paired frame =>
      obtain ⟨_, equivalent, sameSnapshot⟩ := (services enabled).restore live loaded
      refine ⟨_, _, _, .reject enabled equivalent ?_, live, .work (.restore paired frame), .nil⟩
      rintro ⟨output, consistent⟩
      exact conflict ⟨output, (LogicalMergeRel.congr_inputs sameSnapshot.bindings frame.bindings).mpr consistent⟩

theorem moves (env : WorldEnvironment Context World) (p : Policy) {worlds : World → World → Prop}
    (services : ∀ {snapshot}, env.services.snapshots = some snapshot → Ports snapshot worlds)
    {first second : Focus Context World} (same : FocusAgrees worlds first second)
    {task : Task} (working : first.leaf = .work task) (snapshot : HESnapshotEntry.covered task = true)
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
    obtain ⟨next, body, front, selected, rfl⟩ := (HESnapshotEntry.step_iff env p _ snapshot _ _ _ _ _ source).mp stepped
    obtain ⟨next', body', front', executed, reached, work, prepared⟩ := plan services live tasks selected
    exact ⟨_, (HESnapshotEntry.step_iff env p _ executed.covered _ _ _ _ _ _).mpr ⟨next', body', front', executed, rfl⟩,
      ⟨reached, rfl, work, List.rel_append prepared frames, callers, history⟩⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotPresentation
