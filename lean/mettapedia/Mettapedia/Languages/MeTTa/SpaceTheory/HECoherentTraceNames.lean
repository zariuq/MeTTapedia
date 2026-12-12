module

public import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReportsUpToRenaming

/-!
# A single name witness for a whole HE trace

Pointwise equivalence is sufficient only when an observation cannot compare fresh names
between answer occurrences. A trace which retains those correlations needs one permutation,
fixing the public names, for all its ticks and all its rows. Publication deltas preserve that
same witness when the source and target run already have coherently related views.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HECoherentTraceNames

open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace Demand observe)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (batches)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE (BindingSourceAgreement)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Frame Result)
open MachineReports.UpToRenaming (Presents Fixes TraceEquiv ObservationEquiv observe_equiv)
open EvaluationObservations (HEView heEmit)

abbrev Row (names : Equiv.Perm String) (first second : Result) : Prop :=
  Presents (Completed.Result.rename names first) second

abbrev Batches (names : Equiv.Perm String) : Trace Result → Trace Result → Prop :=
  List.Forall₂ (List.Forall₂ (Row names))

def Coherent (visible : Set String) (first second : Trace Result) : Prop :=
  ∃ names : Equiv.Perm String, Fixes visible names ∧ Batches names first second

theorem forget_witness {visible : Set String} {first second : Trace Result} (same : Coherent visible first second) :
    TraceEquiv visible first second := by
  obtain ⟨names, fixed, shared⟩ := same
  exact shared.imp fun _ _ tick => tick.imp fun _ _ pair => ⟨names, fixed, pair⟩

theorem observations {visible : Set String} {first second : Trace Result} (same : Coherent visible first second)
    (demand : Demand) : ObservationEquiv visible demand (observe demand first) (observe demand second) :=
  observe_equiv (forget_witness same) demand

/-- Pausing at a tick never needs a new witness for the already published prefix. -/
theorem prefix_closed {visible : Set String} {first second : Trace Result} (same : Coherent visible first second)
    (fuel : Nat) : Coherent visible (first.take fuel) (second.take fuel) := by
  obtain ⟨names, fixed, shared⟩ := same
  exact ⟨names, fixed, List.forall₂_take fuel shared⟩

def Views (names : Equiv.Perm String) (first second : HEView) : Prop :=
  List.Forall₂ (Row names) first.published second.published ∧ first.finished = second.finished

theorem emit_keeps_witness {names : Equiv.Perm String} {a a' b b' : HEView}
    (before : Views names a a') (after : Views names b b') :
    List.Forall₂ (Row names) (heEmit a b) (heEmit a' b') := by
  simpa only [heEmit, before.1.length_eq] using List.forall₂_drop a.published.length after.1

/-- A coherent sequence of views gives a coherent timed publication trace. Pointwise
equivalence of the views cannot be substituted for this premise. -/
theorem batches_keep_witness {names : Equiv.Perm String} {first second : List HEView}
    (same : List.Forall₂ (Views names) first second) : Batches names (batches heEmit first) (batches heEmit second) := by
  induction same with
  | nil => exact .nil
  | cons current tail ih =>
    cases tail with
    | nil => exact .nil
    | cons next _ => exact .cons (emit_keeps_witness current next) ih

namespace Examples

def variableResult (name : String) : Result := (.var name, Frame.empty)

theorem rename_variableResult (names : Equiv.Perm String) (name : String) :
    Completed.Result.rename names (variableResult name) = variableResult (names name) := by
  simp [variableResult, Completed.Result.rename, Entry.Value.rename, Entry.Value.substitute, Frame.rename, Frame.empty]

def repeated : Trace Result := [[variableResult "a"], [variableResult "a"]]
def split : Trace Result := [[variableResult "b"], [variableResult "c"]]

private theorem pointwise_swap (src dst : String) :
    MachineReports.UpToRenaming.ResultEquiv ∅ (variableResult src) (variableResult dst) := by
  refine ⟨Equiv.swap src dst, fun _ inside => (Set.notMem_empty _ inside).elim, ?_⟩
  rw [rename_variableResult, Equiv.swap_apply_left]
  exact Presents.refl _

theorem pointwise_accepts : TraceEquiv ∅ repeated split :=
  .cons (.cons (pointwise_swap "a" "b") .nil) (.cons (.cons (pointwise_swap "a" "c") .nil) .nil)

theorem one_renaming_cannot_split_a_name (visible : Set String) : ¬ Coherent visible repeated split := by
  rintro ⟨names, _, shared⟩
  cases shared with
  | cons first later =>
    cases later with
    | cons second _ =>
      cases first with
      | cons either _ =>
        cases second with
        | cons both _ =>
          have firstName := either.1
          have secondName := both.1
          rw [rename_variableResult] at firstName secondName
          simp only [variableResult, Entry.Value.var.injEq] at firstName secondName
          exact (by decide : ("b" : String) ≠ "c") (firstName.symm.trans secondName)

end Examples

end Mettapedia.Languages.MeTTa.SpaceTheory.HECoherentTraceNames
