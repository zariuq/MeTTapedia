module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEListNativeReports
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldTransformRenaming
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldRenamingExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECoherentTraceNames

/-!
# Coherent native traces for the modeled live host

The finite provider and the world service are executable. Apply one permutation to
the request, the actual world, the enclosing stacks, and the observed word. The machine
has exactly the transported completed traces on the same Transform rules.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEListNativeWorld

open Mettapedia.GSLT.Contracts.OccurrenceExecution (completed readCompleted ofTerm reports)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace Demand observe)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Completed (Policy Result)
open Mettapedia.Languages.MeTTa.HE.Spec.Type.RuntimeRefinement (renameTypeVars)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Control Continuation Task)
open HEFocused (NativeRequest Parent enclose)
open HEWorldStepRenaming (configuration renameControl renameTrace sourceTheory source_trace_iff)
open HEWorldStepRenaming.Examples (World environment fetch renameWorld model_completed)
open HEExecutablePorts (nativeOffers listEnvironment)
open HESnapshotExamples (code)
open HEControlOnTransform (encodeFocus rules)
open EvaluationObservations (heView heEmit)
open MachineReports (heStoreShows single)
open MachineReports.UpToRenaming (Fixes Presents ObservationEquiv forall₂_refl_of)
open Mettapedia.Machines.TIsa.Derivation.Conditions (SpecializedAsks)
open Mettapedia.Machines.TIsa.Derivation.Conditions.Rows (matcher answers machineSystem)
open Mettapedia.Machines.TIsa.Derivation.Conditions.FinitePortQueries (portPoints)
open Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSequence (ScheduledRead compiled_readCompleted_iff)

def renameRequest (p : Equiv.Perm String) (request : NativeRequest) : NativeRequest :=
  ⟨request.live.map (renameTypeVars p), request.scope.map p, request.caller.map (renameTypeVars p),
    request.status, request.name.rename p, request.operation.rename p, request.argument.rename p, request.frame.rename p⟩

@[simp] theorem rename_request_task (p : Equiv.Perm String) (request : NativeRequest) :
    (renameRequest p request).task = request.task.rename p := by
  simp [renameRequest, NativeRequest.task, Task.rename]

def renameParent {Context : Type} (p : Equiv.Perm String) (parent : Parent Context) : Parent Context :=
  ⟨parent.scope, parent.stack.map (Continuation.rename p)⟩

theorem configuration_enclose {Context World : Type} (p : Equiv.Perm String) (worlds : Equiv.Perm World)
    (world : World) (scope : Context) (control : Control Context) (stack : List Continuation)
    (parents : List (Parent Context)) (seen : List Result) :
    configuration p worlds (enclose world scope control stack parents seen) =
      enclose (worlds world) scope (renameControl p control) (stack.map (Continuation.rename p))
        (parents.map (renameParent p)) (seen.map (Result.rename p)) := by
  induction parents generalizing scope control stack with
  | nil => rfl
  | cons parent older ih =>
    simpa only [enclose, List.map_cons, renameParent, renameControl] using
      ih parent.scope (.context scope control stack) parent.stack

theorem renames_entry (p : Equiv.Perm String) (request : NativeRequest) (world : World) (scope : Bool)
    (parents : List (Parent Bool)) (seen : List Result) :
    configuration p (renameWorld p) (HEFocused.restore (HEListNativeReports.entry request world scope parents seen)) =
      HEFocused.restore (HEListNativeReports.entry (renameRequest p request) (renameWorld p world) scope
        (parents.map (renameParent p)) (seen.map (Result.rename p))) := by
  simp only [HEFocused.restore, HEListNativeReports.entry, HEFocused.Leaf.control, configuration_enclose,
    renameControl, List.map_nil, rename_request_task]

def machineTrace (policy : Policy) (request : NativeRequest) (world : World) (scope : Bool)
    (parents : List (Parent Bool)) (seen : List Result) : Trace Result → Prop :=
  let service := portPoints (nativeOffers code environment fetch policy request world scope)
  readCompleted (sys := machineSystem service rules) (ofTerm (heStoreShows code) heView)
    (·.finished = true) heEmit (single (encodeFocus code (HEListNativeReports.entry request world scope parents seen)))

private theorem native_source (policy : Policy) (request : NativeRequest) (world : World) (scope : Bool)
    (parents : List (Parent Bool)) (seen : List Result) (empty : ∀ parent ∈ parents, parent.stack = []) (trace : Trace Result) :
    machineTrace policy request world scope parents seen trace ↔
      completed (sys := sourceTheory environment policy) heView (·.finished = true) heEmit
        (HEFocused.restore (HEListNativeReports.entry request world scope parents seen)) trace := by
  have exactRun : completed (sys := HEControlOnTransform.source environment policy) heView (·.finished = true) heEmit
      (HEFocused.restore (HEListNativeReports.entry request world scope parents seen)) trace ↔
      machineTrace policy request world scope parents seen trace :=
    HEListNativeReports.trace_iff code environment fetch policy request world scope parents seen empty trace
  exact exactRun.symm.trans (source_trace_iff environment policy _ trace).symm

/-- One permutation transports the entire completed machine trace in both directions,
including repeated answer occurrences and returns through enclosing contexts. -/
theorem machine_trace_renamed_iff (names : Equiv.Perm String) (policy : Policy)
    (request : NativeRequest) (world : World) (scope : Bool) (parents : List (Parent Bool))
    (seen : List Result) (empty : ∀ parent ∈ parents, parent.stack = []) (trace : Trace Result) :
    machineTrace policy request world scope parents seen trace ↔
      machineTrace policy (renameRequest names request) (renameWorld names world) scope
        (parents.map (renameParent names)) (seen.map (Result.rename names)) (renameTrace names trace) := by
  let start := HEFocused.restore (HEListNativeReports.entry request world scope parents seen)
  have after := model_completed names policy start trace
  dsimp only [start] at after
  rw [renames_entry] at after
  have stillEmpty : ∀ parent ∈ parents.map (renameParent names), parent.stack = [] := by
    intro parent inside
    obtain ⟨original, saved, rfl⟩ := List.mem_map.mp inside
    simp [renameParent, empty original saved]
  exact (native_source policy request world scope parents seen empty trace).trans (after.trans
    (native_source policy _ _ _ _ _ stillEmpty (renameTrace names trace)).symm)

abbrev Plan (policy : Policy) (request : NativeRequest) (world : World) (scope : Bool) :=
  SpecializedAsks matcher (answers (portPoints (nativeOffers code environment fetch policy request world scope)))

def scheduledTrace (policy : Policy) (request : NativeRequest) (world : World) (scope : Bool)
    (parents : List (Parent Bool)) (seen : List Result) (plan : Plan policy request world scope) : Trace Result → Prop :=
  ScheduledRead matcher _ rules plan (ofTerm (heStoreShows code) heView) (·.finished = true) heEmit
    (single (encodeFocus code (HEListNativeReports.entry request world scope parents seen)))

/-- Recomputing or specializing the finite offers does not change which coherent trace
can be witnessed by actual command execution. The two plans may make different choices
about where to use compiled code. -/
theorem scheduled_trace_renamed_iff (names : Equiv.Perm String) (policy : Policy)
    (request : NativeRequest) (world : World) (scope : Bool) (parents : List (Parent Bool))
    (seen : List Result) (empty : ∀ parent ∈ parents, parent.stack = [])
    (before : Plan policy request world scope) (after : Plan policy (renameRequest names request) (renameWorld names world) scope)
    (trace : Trace Result) :
    scheduledTrace policy request world scope parents seen before trace ↔
      scheduledTrace policy (renameRequest names request) (renameWorld names world) scope
        (parents.map (renameParent names)) (seen.map (Result.rename names)) after (renameTrace names trace) :=
  (compiled_readCompleted_iff matcher _ rules before _ _ _ _ _).symm.trans
    ((machine_trace_renamed_iff names policy request world scope parents seen empty trace).trans
      (compiled_readCompleted_iff matcher _ rules after _ _ _ _ _))

private theorem renamed_batches (p : Equiv.Perm String) (trace : Trace Result) :
    HECoherentTraceNames.Batches p trace (renameTrace p trace) := by
  change List.Forall₂ (List.Forall₂ (HECoherentTraceNames.Row p)) trace (trace.map (List.map (Result.rename p)))
  rw [List.forall₂_map_right_iff]
  apply forall₂_refl_of
  intro tick
  rw [List.forall₂_map_right_iff]
  apply forall₂_refl_of
  intro result
  change Presents (Result.rename p result) (Result.rename p result)
  exact MachineReports.UpToRenaming.Presents.refl (Result.rename p result)

theorem renamed_machine_report {visible : Set String} (names : Equiv.Perm String) (fixed : Fixes visible names)
    (policy : Policy) (request : NativeRequest) (world : World) (scope : Bool) (parents : List (Parent Bool))
    (seen : List Result) (empty : ∀ parent ∈ parents, parent.stack = []) (trace : Trace Result)
    (ran : machineTrace policy request world scope parents seen trace) (demand : Demand) :
    ObservationEquiv visible demand (observe demand trace) (observe demand (renameTrace names trace)) ∧
      reports (machineTrace policy (renameRequest names request) (renameWorld names world) scope
        (parents.map (renameParent names)) (seen.map (Result.rename names))) demand (observe demand (renameTrace names trace)) :=
  ⟨HECoherentTraceNames.observations ⟨names, fixed, renamed_batches names trace⟩ demand, ⟨_,
    (machine_trace_renamed_iff names policy request world scope parents seen empty trace).mp ran, rfl⟩⟩

#print axioms machine_trace_renamed_iff
#print axioms scheduled_trace_renamed_iff
#print axioms renamed_machine_report

end Mettapedia.Languages.MeTTa.SpaceTheory.HEListNativeWorld
