module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusPresentations
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldReportRenaming

/-! The observation of a focused state does not expose the physical
presentation of its binding records. Completion still tests that the
active stack, suspended callers and outstanding answers are absent. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusPresentations

open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Control Continuation)
open Mettapedia.Languages.MeTTa.HE.RecursiveMachine.Contextual (worldObserve)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Result)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (batches)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand observe)
open HEFocused (Focus Parent enclose restore)
open EvaluationObservations (heView heEmit)
open HEWorldStepRenaming (renameFocus restore_renameFocus view_transport renameView)
open HECoherentTraceNames (Views Batches)
open MachineReports.UpToRenaming (Fixes ObservationEquiv)

variable {Context World : Type}

private theorem enclose_history (world : World) (label : Context) (control : Control Context) (stack : List Continuation)
    (parents : List (Parent Context)) (history : List Result) :
    (enclose world label control stack parents history).emitted = history := by
  induction parents generalizing label control stack with
  | nil => rfl
  | cons parent rest ih => exact ih _ _ _

@[simp] theorem published_restore (state : Focus Context World) : (heView (restore state)).published = state.emitted :=
  enclose_history _ _ _ _ _ _

private theorem enclose_pending (world : World) (label child : Context) (control : Control Context)
    (inner stack : List Continuation) (parents : List (Parent Context)) (history : List Result) :
    worldObserve (enclose world label (.context child control inner) stack parents history) = none := by
  induction parents generalizing label child control inner stack with
  | nil => rfl
  | cons parent rest ih => exact ih _ _ _ _ _

theorem FocusAgrees.completion {worlds : World → World → Prop} {first second : Focus Context World}
    (same : FocusAgrees worlds first second) : (heView (restore first)).finished = (heView (restore second)).finished := by
  rcases first with ⟨w, label, leaf, stack, parents, published⟩
  rcases second with ⟨w', label', leaf', stack', parents', published'⟩
  obtain ⟨_, _, current, pending, callers, _⟩ := same
  cases callers with
  | cons parents remaining =>
    change (worldObserve (enclose _ _ (.context _ _ _) _ _ _)).isSome =
      (worldObserve (enclose _ _ (.context _ _ _) _ _ _)).isSome
    rw [enclose_pending, enclose_pending]
  | nil =>
    cases current with
    | work _ => rfl
    | returning rows => cases rows <;> cases pending <;> rfl

theorem named_views {worlds : World → World → Prop} {first second : Focus Context World}
    {names : Equiv.Perm String} {worldMap : Equiv.Perm World}
    (same : FocusAgrees worlds (renameFocus names worldMap first) second) :
    Views names (heView (restore first)) (heView (restore second)) := by
  refine ⟨?_, ?_⟩
  · have published : Results (first.emitted.map (Result.rename names)) second.emitted := same.published
    simpa only [published_restore, HECoherentTraceNames.Row, List.forall₂_map_left_iff] using published
  · have reached := same.completion
    simpa only [restore_renameFocus, view_transport, renameView] using reached

/-- Once the states of two paths correspond under one name relation, every
timed publication and every demand uses that same relation. This theorem
does not assume that the paths have equal printed frame records. -/
theorem path_observations {worlds : World → World → Prop} {first second : List (Focus Context World)}
    {names : Equiv.Perm String} {worldMap : Equiv.Perm World} {visible : Set String}
    (fixed : Fixes visible names)
    (paired : List.Forall₂ (fun a b => FocusAgrees worlds (renameFocus names worldMap a) b) first second)
    (demand : Demand) :
    ObservationEquiv visible demand (observe demand (batches heEmit (first.map (heView ∘ restore))))
      (observe demand (batches heEmit (second.map (heView ∘ restore)))) := by
  have views : List.Forall₂ (Views names) (first.map (heView ∘ restore)) (second.map (heView ∘ restore)) :=
    List.rel_map (fun _ _ same => named_views same) paired
  exact HECoherentTraceNames.observations ⟨names, fixed, HECoherentTraceNames.batches_keep_witness views⟩ demand

end Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusPresentations
