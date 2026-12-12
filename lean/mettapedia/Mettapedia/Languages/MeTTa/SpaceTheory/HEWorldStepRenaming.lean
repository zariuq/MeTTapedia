module

public import Mettapedia.Languages.MeTTa.HE.ArgumentSelectionRenaming
public import Mettapedia.Languages.MeTTa.HE.WorldNativeRenaming

/-!
# Coherent renaming through HE's live world

A renaming acts on the continuation, every published occurrence, and any names retained by the
world. Context identities and opaque handles stay fixed. The host premises below concern each
actual primitive service. They do not assume a simulation, and do not claim an unchanged host
that prints variable spellings is equivariant.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval
open Spec.Eval.Completed (Frame Result WorldEnvironment SnapshotServices Policy NativeReplyPlan renameProducer
  renameCastLookup no_merge_rename CallPlanner)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Bindings.ScopeObservation (renameTypeVars_perm_injective)
open RecursiveTasks.Contextual (Task Continuation Control WorldConfiguration UnscopedControl managedContextControl)
open RecursiveMachine.Contextual (WorldLocalStepWith WorldStepWith LocalStepWith SelectionTransport)

variable {Context World : Type}

structure SnapshotTransport (p : Equiv.Perm String) (mapWorld : Equiv.Perm World)
    (source target : SnapshotServices Context World) : Prop where
  capture : ∀ {label before frame payload after}, source.capture label before frame payload after →
    target.capture label (mapWorld before) (frame.rename p) payload (mapWorld after)
  restore : ∀ {label world payload frame}, source.restore label world payload frame →
    target.restore label (mapWorld world) payload (frame.rename p)

/-- Natural operations at the live boundary. `dispatch` includes the semantics of diagnostic
rendering, so it is an equality to the transported dispatcher, not a promise of invariance. -/
structure Ports (p : Equiv.Perm String) (mapWorld : Equiv.Perm World)
    (source target : WorldEnvironment Context World) : Prop where
  view : ∀ world label, target.view (mapWorld world) label = Renaming.space p (source.view world label)
  contextPayload : target.services.contextPayload = source.services.contextPayload
  dispatch : target.dispatch = Renaming.dispatch p source.dispatch
  lookup : target.lookup = renameCastLookup p source.lookup
  selections : SelectionTransport p source.arguments target.arguments
  native : ∀ {label world name op arg activation results updated},
    source.services.nativeCall label world name op arg activation results updated →
      target.services.nativeCall label (mapWorld world) (renameTypeVars p name) (renameTypeVars p op)
        (renameTypeVars p arg) (activation.rename p) (results.map (Result.rename p)) (mapWorld updated)
  grounded : ∀ {label world live scope activation value outcome updated},
    source.services.groundedAt label world live scope activation value outcome updated →
      target.services.groundedAt label (mapWorld world) (live.map (renameTypeVars p)) (scope.map p)
        (activation.rename p) (value.rename p) (renameProducer p outcome) (mapWorld updated)
  snapshots : ∀ {service}, source.services.snapshots = some service →
    ∃ renamed, target.services.snapshots = some renamed ∧ SnapshotTransport p mapWorld service renamed

/-- Context labels are handles in the world. Only the terms and frames under a label are
renamed; this differs from renaming the closed configuration whose labels are spaces. -/
def renameControl (p : Equiv.Perm String) : Control Context → Control Context
  | .work task => .work (task.rename p)
  | .returning answers => .returning (answers.map (Result.rename p))
  | .context label body stack => .context label (renameControl p body) (stack.map (Continuation.rename p))

@[simp] theorem renameControl_refl (c : Control Context) : renameControl (Equiv.refl String) c = c := by
  induction c with
  | work | returning => simp [renameControl]
  | context _ _ _ ih => simp [renameControl, ih]

theorem renameControl_comp (p q : Equiv.Perm String) (c : Control Context) :
    renameControl q (renameControl p c) = renameControl (q * p) c := by
  induction c with
  | work => simp [renameControl, Task.rename_comp]
  | returning => simp [renameControl, List.map_map, Function.comp_def, Result.rename_comp]
  | context _ _ _ ih => simp [renameControl, ih, List.map_map, Function.comp_def, Continuation.rename_comp]

/-- Rename the live state and any frames stored in its world. Context identities are retained. -/
def configuration (p : Equiv.Perm String) (mapWorld : Equiv.Perm World)
    (state : WorldConfiguration Context World) : WorldConfiguration Context World :=
  ⟨mapWorld state.world, state.context, renameControl p state.control,
    state.stack.map (Continuation.rename p), state.emitted.map (Result.rename p)⟩

theorem configuration_inverse (p : Equiv.Perm String) (mapWorld : Equiv.Perm World)
    (state : WorldConfiguration Context World) :
    configuration p.symm mapWorld.symm (configuration p mapWorld state) = state := by
  rcases state with ⟨world, label, control, stack, published⟩
  simp only [configuration, Equiv.symm_apply_apply, renameControl_comp, List.map_map,
    Function.comp_def, Continuation.rename_cancel, Result.rename_cancel, List.map_id']
  have inverse : p.symm * p = Equiv.refl String := by ext a; simp
  simp only [inverse, renameControl_refl]

private theorem unscoped_renames (p : Equiv.Perm String) {full : Control Context}
    {flat : Control} (covered : UnscopedControl full flat) : UnscopedControl (renameControl p full) (flat.rename p) := by
  cases covered <;> constructor

private theorem managed_true (p : Equiv.Perm String) {control : Control Context}
    (managed : managedContextControl control = true) : managedContextControl (renameControl p control) = true := by
  unfold managedContextControl at managed
  split at managed
  · simp [renameControl, Task.rename, managedContextControl]
  · cases managed

private theorem managed_renames (p : Equiv.Perm String) (control : Control Context) :
    managedContextControl (renameControl p control) = managedContextControl control := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun proof => ?_, managed_true p⟩
  have inverse : p.symm * p = Equiv.refl String := by ext a; simp
  simpa only [renameControl_comp, inverse, renameControl_refl] using managed_true p.symm proof

@[simp] theorem erase_renamed_empty (p : Equiv.Perm String) (v : Entry.Value) :
    (v.rename p).erase = Atom.empty ↔ v.erase = Atom.empty := by
  have same : renameTypeVars p Atom.empty = Atom.empty := by simp [Atom.empty]
  simpa only [Entry.Value.rename_erase, same] using (renameTypeVars_perm_injective p).eq_iff (a := v.erase) (b := Atom.empty)

theorem local_step (p : Equiv.Perm String) (mapWorld : Equiv.Perm World)
    {source target : WorldEnvironment Context World} (laws : Ports p mapWorld source target) {policy : Policy}
    {world afterWorld : World} {context : Context} {before after : Control Context × List Continuation}
    {planning : Option (CallPlanner Context World)}
    (step : WorldLocalStepWith source.arguments source.view source.services source.dispatch source.lookup policy
      world context before afterWorld after (planning := planning))
    (unplanned : planning = none := by rfl) :
    WorldLocalStepWith target.arguments target.view target.services target.dispatch target.lookup policy
      (mapWorld world) context (renameControl p before.1, before.2.map (Continuation.rename p)) (mapWorld afterWorld)
      (renameControl p after.1, after.2.map (Continuation.rename p)) := by
  induction step with
  | core incoming unmanaged inner outgoing =>
    have moved := LocalStepWith.rename p laws.selections inner
    rw [← laws.view, ← laws.dispatch, ← laws.lookup] at moved
    exact .core (unscoped_renames p incoming) (by simpa only [managed_renames] using unmanaged)
      moved (unscoped_renames p outgoing)
  | plannedCore => cases unplanned
  | plan => cases unplanned
  | plannedCast => cases unplanned
  | offersNil => cases unplanned
  | offersDiagnostic => cases unplanned
  | offersInvoke => cases unplanned
  | offersTuple => cases unplanned
  | context _ inside => exact .context (inside unplanned)
  | contextReturn => exact .contextReturn
  | evalc =>
    simp only [renameControl, Task.rename, Entry.Value.rename_expression, Entry.Value.rename_grounded,
      Entry.Value.rename_symbol, List.map_cons, List.map_nil, ← Frame.read_rename, ← laws.contextPayload]
    exact .evalc
  | metta =>
    simp only [renameControl, Task.rename, Entry.Value.rename_expression, Entry.Value.rename_grounded,
      Entry.Value.rename_symbol, List.map_cons, List.map_nil, ← Entry.Value.rename_erase, ← laws.contextPayload]
    exact .metta
  | contextSpace =>
    simpa [renameControl, Task.rename, Result.rename, laws.contextPayload] using
      (WorldLocalStepWith.contextSpace (admission := target.arguments) (view := target.view) (services := target.services)
        (dispatch := target.dispatch) (lookup := target.lookup) (policy := policy))
  | native authorized =>
    simp only [renameControl, Task.rename, Entry.Value.rename_expression, List.map_cons, List.map_nil, Entry.Value.rename_symbol]
    exact .native (by simpa only [Entry.Value.rename_erase] using laws.native authorized)
  | callGroundedDone shape runnable ordinary ran returned =>
    simp only [renameControl, Task.rename]
    apply WorldLocalStepWith.callGroundedDone
      (by simpa only [Entry.Value.rename_erase, renameTypeVars, List.map_cons] using congrArg (renameTypeVars p) shape)
      (by simpa only [laws.dispatch, Renaming.dispatch_executable] using runnable)
      (by simpa only [Entry.Value.rename_erase, Renaming.error_iff] using ordinary)
      (laws.grounded ran)
    simpa only [laws.dispatch, Option.map_some, NativeReplyPlan.rename] using returned.rename p
  | @callGroundedResume _ later label live scope value expected frame op args outcome rows stack _ shape runnable ordinary ran returned =>
    have shape' : (value.rename p).erase = .expression (renameTypeVars p op :: args.map (renameTypeVars p)) := by
      simpa only [Entry.Value.rename_erase, renameTypeVars, List.map_cons] using congrArg (renameTypeVars p) shape
    have runnable' := (Renaming.dispatch_executable p source.dispatch op).mpr runnable
    have ordinary' : ¬ IsErrorRel (value.rename p).erase := by
      simpa only [Entry.Value.rename_erase, Renaming.error_iff] using ordinary
    simpa only [renameControl, Task.rename, Completed.Boundary.rename, laws.dispatch,
      Option.map_none, Option.map_some, Renaming.dispatch_provenance] using
      (WorldLocalStepWith.callGroundedResume (admission := target.arguments) (view := target.view)
        (lookup := target.lookup) (stack := stack.map (Continuation.rename p))
        shape' runnable' ordinary' (laws.grounded ran) (returned.rename p))
  | invocationGroundedDone shape runnable ran returned =>
    simp only [renameControl, Task.rename]
    apply WorldLocalStepWith.invocationGroundedDone
      (by simpa only [Entry.Value.rename_erase, renameTypeVars, List.map_cons] using congrArg (renameTypeVars p) shape)
      (by simpa only [laws.dispatch, Renaming.dispatch_executable] using runnable) (laws.grounded ran)
    simpa only [laws.dispatch, Option.map_none, NativeReplyPlan.rename] using returned.rename p
  | @invocationGroundedResume _ later label live scope caller value frame op args outcome rows stack _ shape runnable ran returned =>
    have shape' : (value.rename p).erase = .expression (renameTypeVars p op :: args.map (renameTypeVars p)) := by
      simpa only [Entry.Value.rename_erase, renameTypeVars, List.map_cons] using congrArg (renameTypeVars p) shape
    have runnable' := (Renaming.dispatch_executable p source.dispatch op).mpr runnable
    simpa only [renameControl, Task.rename, Completed.Boundary.rename, laws.dispatch,
      Option.map_none, Renaming.dispatch_provenance] using
      (WorldLocalStepWith.invocationGroundedResume (admission := target.arguments) (view := target.view)
        (lookup := target.lookup) (caller := caller.map (renameTypeVars p)) (stack := stack.map (Continuation.rename p))
        shape' runnable' (laws.grounded ran) (returned.rename p))
  | collapseEnter enabled =>
    obtain ⟨_, configured, _⟩ := laws.snapshots enabled
    simp only [renameControl, Task.rename, Entry.Value.rename_expression, Entry.Value.rename_symbol, List.map_cons,
      List.map_nil, Continuation.rename]
    exact .collapseEnter configured
  | collectEnter enabled =>
    obtain ⟨_, configured, _⟩ := laws.snapshots enabled
    exact .collectEnter configured
  | captureNil enabled =>
    obtain ⟨_, configured, _⟩ := laws.snapshots enabled
    simpa only [renameControl, Task.rename, Entry.Value.rename_expression, List.map_reverse, Result.rename,
      List.map_nil, List.map_cons] using
      (WorldLocalStepWith.captureNil (admission := target.arguments) (view := target.view) (dispatch := target.dispatch)
        (lookup := target.lookup) configured)
  | captureEmpty enabled vacant =>
    obtain ⟨_, configured, _⟩ := laws.snapshots enabled
    simp only [renameControl, Task.rename, List.map_cons]
    exact .captureEmpty configured ((erase_renamed_empty p _).mpr vacant)
  | captureOne enabled live captured =>
    obtain ⟨_, configured, store⟩ := laws.snapshots enabled
    simp only [renameControl, Task.rename, List.map_cons, List.map_nil,
      Entry.Value.rename_expression, Entry.Value.rename_grounded]
    exact .captureOne configured (fun vacant => live ((erase_renamed_empty p _).mp vacant)) (store.capture captured)
  | superposeEnter enabled =>
    obtain ⟨_, configured, _⟩ := laws.snapshots enabled
    simp only [renameControl, Task.rename, Entry.Value.rename_expression, Entry.Value.rename_symbol, List.map_cons, List.map_nil]
    exact .superposeEnter configured
  | restoreNil enabled =>
    obtain ⟨_, configured, _⟩ := laws.snapshots enabled
    simp only [renameControl, Task.rename, List.map_nil, List.map_reverse]
    exact .restoreNil configured
  | restoreOne enabled restored merged =>
    obtain ⟨_, configured, store⟩ := laws.snapshots enabled
    simp only [renameControl, Task.rename, List.map_cons, List.map_nil, Entry.Value.rename_expression,
      Entry.Value.rename_grounded, Result.rename]
    exact .restoreOne configured (store.restore restored) (merged.rename p)
  | restoreRejected enabled restored conflict =>
    obtain ⟨_, configured, store⟩ := laws.snapshots enabled
    simp only [renameControl, Task.rename, List.map_cons, List.map_nil, Entry.Value.rename_expression, Entry.Value.rename_grounded]
    exact .restoreRejected configured (store.restore restored) (no_merge_rename p conflict)

theorem step (p : Equiv.Perm String) (mapWorld : Equiv.Perm World)
    {source target : WorldEnvironment Context World} (laws : Ports p mapWorld source target) (policy : Policy)
    {before after : WorldConfiguration Context World}
    (moves : WorldStepWith source.arguments source.view source.services source.dispatch source.lookup policy before after) :
    WorldStepWith target.arguments target.view target.services target.dispatch target.lookup policy
      (configuration p mapWorld before) (configuration p mapWorld after) := by
  cases moves with
  | internal ordinary => exact .internal (local_step p mapWorld laws ordinary)
  | publish => simpa [configuration, renameControl, List.map_append] using WorldStepWith.publish

end Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming
