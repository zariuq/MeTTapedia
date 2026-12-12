module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NeedMachineInvariant

/-!
# Selecting Need instructions from the atoms of a Transform state

The source model is used in the proof, not in the selector. A controller
determines what to examine. A heap edit advances one request, one cell,
or one publication at a time.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NeedMachine

open NeedControl
open Mettapedia.Machines.BranchLocalNeed.CallTimeChoice (Program Store Suspension)

/-- Read access is independent of physical occurrence order and addresses.
The selector never consumes an atom; the selected Transform rule does. -/
def ReadsAtoms (atoms : List Row) (world : World) : Prop :=
  ∀ atom, atom ∈ atoms ↔ Has world.present atom

private theorem findSome_exact {α β : Type} {atoms : List α} (f : α → Option β)
    (expected : Option β)
    (sound : ∀ a ∈ atoms, ∀ b, f a = some b → expected = some b)
    (complete : ∀ b, expected = some b → ∃ a ∈ atoms, f a = some b) :
    atoms.findSome? f = expected := by
  cases found : atoms.findSome? f with
  | some b =>
    obtain ⟨a, member, result⟩ := List.exists_of_findSome?_eq_some found
    exact (sound a member b result).symm
  | none =>
    cases value : expected with
    | none => rfl
    | some b =>
      obtain ⟨a, member, result⟩ := complete b value
      have absent := List.findSome?_eq_none_iff.mp found a member
      rw [result] at absent
      cases absent

def metadataAt (atoms : List Row) (name : Nat) : Option (Nat × List Nat) :=
  atoms.findSome? fun
    | .heap (.metadata here count trace) => if here = name then some (count, trace) else none
    | _ => none

def cellAt (atoms : List Row) (name index : Nat) : Option Suspension :=
  atoms.findSome? fun
    | .heap (.cell here slot value) => if here = name ∧ slot = index then some value else none
    | _ => none

theorem ReadsAtoms.metadata {atoms : List Row} {world : World} {name : Nat} {store : Store}
    (represent : ReadsAtoms atoms world)
    (header : SnapshotCopy.Metadata (heapWorld world).present name store.cells.length store.trace) :
    metadataAt atoms name = some (store.cells.length, store.trace) := by
  apply findSome_exact
  · intro a member b found
    cases a with
    | control | waiting => simp at found
    | heap row =>
      cases row <;> try contradiction
      rename_i here count trace
      by_cases equal : here = name
      ·
        subst here
        have chosen : (count, trace) = b := by simpa using found
        subst b
        obtain ⟨equalCount, equalTrace⟩ := header.agreement count trace
          ((has_heap_iff world.present _).mp ((represent _).mp member))
        rw [equalCount, equalTrace]
      · simp [equal] at found
  · intro b found
    cases found
    exact ⟨.heap (.metadata name store.cells.length store.trace),
      (represent _).mpr ((has_heap_iff _ _).mpr header.present), by simp⟩

theorem ReadsAtoms.cell {atoms : List Row} {world : World} {name : Nat} {store : Store}
    (represent : ReadsAtoms atoms world)
    (cells : SnapshotCopy.Cells (heapWorld world).present name store.cells) (index : Nat) :
    cellAt atoms name index = store.cells[index]? := by
  apply findSome_exact
  · intro a member b found
    cases a with
    | control | waiting => simp at found
    | heap row =>
      cases row <;> try contradiction
      rename_i here slot value
      by_cases same : here = name ∧ slot = index
      ·
        obtain ⟨rfl, rfl⟩ := same
        have chosen : value = b := by simpa using found
        subst b
        exact (cells.exact _ _).mp ((has_heap_iff world.present _).mp ((represent _).mp member))
      · simp [same] at found
  · intro b found
    exact ⟨.heap (.cell name index b),
      (represent _).mpr ((has_heap_iff _ _).mpr ((cells.exact _ _).mpr found)), by simp⟩

abbrev Controller := (Nat × Control Nat) ⊕ (Nat × Plan)

def controllerOf : Row → Option Controller
  | .control next c => some (.inl (next, c))
  | .waiting job plan => some (.inr (job, plan))
  | .heap _ => none

private theorem ReadsAtoms.controller {atoms : List Row} {world : World} {row : Row} {c : Controller}
    (represent : ReadsAtoms atoms world) (single : controllerCount world = 1)
    (active : Has world.present row) (decode : controllerOf row = some c) :
    atoms.findSome? controllerOf = some c := by
  have kind : ∀ a v, controllerOf a = some v → a.isController = true := by
    intro a v ok
    cases a <;> simp_all [controllerOf, Row.isController]
  apply findSome_exact
  · intro a member b found
    have equal := controller_unique single ((represent a).mp member) active
      (kind _ _ found) (kind _ _ decode)
    rw [equal, decode] at found
    exact found
  · intro b equal
    cases equal
    exact ⟨row, (represent row).mpr active, decode⟩

def startAt (program : Program) (atoms : List Row) (next : Nat) (control : Control Nat) :
    Option (RuleInstance Row) :=
  (selectWithReads program (metadataAt atoms) (cellAt atoms) control).map (startRule next)

theorem Running.startAt_eq {program : Program} {atoms : List Row} {world : World}
    {next : Nat} {stores : Nat → Store} {control : Control Nat}
    (running : Running world next stores control) (represent : ReadsAtoms atoms world) :
    startAt program atoms next control = (selectForModel program stores control).map (startRule next) := by
  unfold startAt selectForModel
  congr 1
  apply selectWithReads_congr
  · intro name mentioned
    exact represent.metadata (running.published name (running.bounded name mentioned)).metadata
  · intro name mentioned index
    exact represent.cell (running.published name (running.bounded name mentioned)).cells index

def auxiliaryOf : Row → Option (SnapshotCopy.Row Suspension)
  | .heap (row@(.request ..)) | .heap (row@(.cursor ..)) | .heap (row@(.reply ..)) => some row
  | _ => none

private theorem ReadsAtoms.auxiliary {atoms : List Row} {world : World} {bound : Nat}
    {token : SnapshotCopy.Occurrence Suspension} (represent : ReadsAtoms atoms world)
    (frame : NeedHeapFrames.Frame bound (some token) (heapWorld world).present)
    (present : token ∈ (heapWorld world).present)
    (auxiliary : auxiliaryOf (.heap (SnapshotCopy.label token)) = some (SnapshotCopy.label token)) :
    atoms.findSome? auxiliaryOf = some (SnapshotCopy.label token) := by
  have shape : ∀ a row, auxiliaryOf a = some row → a = .heap row ∧ ¬ NeedHeapFrames.DataBelow bound row := by
    intro a row found
    cases a with
    | control | waiting => simp [auxiliaryOf] at found
    | heap data => cases data <;> simp [auxiliaryOf] at found <;> subst row <;> simp [NeedHeapFrames.DataBelow]
  apply findSome_exact
  · intro a member row found
    obtain ⟨rfl, aux⟩ := shape a row found
    obtain ⟨actual, here, label⟩ := (has_heap_iff world.present row).mp ((represent _).mp member)
    have same := frame.token_eq here (label.symm ▸ aux)
    rw [same] at label
    rw [label]
  · intro b found
    cases found
    exact ⟨.heap (SnapshotCopy.label token),
      (represent _).mpr ((has_heap_iff _ _).mpr ⟨token, present, rfl⟩), auxiliary⟩

/-- A completed copy is edited using its physical metadata or addressed
cell. A missing in-bounds cell is not mistaken for an out-of-bounds edit. -/
def editAt (atoms : List Row) (name : Nat) (operation : NeedStoreOperations.Operation) :
    Option NeedStoreOperations.Event :=
  match operation with
  | .allocate code env => (metadataAt atoms name).map fun (count, trace) => .allocate count trace code env
  | .emit event => (metadataAt atoms name).map fun (count, trace) => .emit count trace event
  | .memo index value =>
    match cellAt atoms name index with
    | some old => some (.memo index old value)
    | none => (metadataAt atoms name).bind fun (count, trace) =>
        if outside : count ≤ index then some (.memoOutside index count trace outside value) else none

theorem ReadsAtoms.edit {atoms : List Row} {world : World} {name : Nat} {store : Store}
    (represent : ReadsAtoms atoms world)
    (snapshot : SnapshotCopy.Snapshot (heapWorld world).present name store.cells store.trace)
    (operation : NeedStoreOperations.Operation) :
    editAt atoms name operation = some (operation.eventFor store) := by
  cases operation with
  | allocate | emit => simp [editAt, represent.metadata snapshot.metadata, NeedStoreOperations.Operation.eventFor]
  | memo index value =>
    rw [editAt, represent.cell snapshot.cells index]
    by_cases bound : index < store.cells.length
    · rw [List.getElem?_eq_getElem bound]
      simp [NeedStoreOperations.Operation.eventFor, bound]
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt bound)]
      simp [NeedStoreOperations.Operation.eventFor, bound, represent.metadata snapshot.metadata,
        Nat.le_of_not_gt bound]

/-- The command name and destination must agree with the waiting plan.
Initialization, copying a cell, finishing the copy, and committing the
requested edit are different rules. -/
def waitAt (atoms : List Row) (job : Nat) (plan : Plan) : Option (RuleInstance Row) :=
  match plan.action with
  | .direct _ => none
  | .edit source operation resume =>
    let copy := copyRule job plan.input plan.reads source operation resume
    (atoms.findSome? auxiliaryOf).bind fun
      | .request req origin =>
        if req = job ∧ origin = source then
          (metadataAt atoms source).map fun (count, trace) => copy (.begin count trace)
        else none
      | .cursor req origin dest index remaining =>
        if req = job ∧ origin = source ∧ dest = job then
          match remaining with
          | 0 => (metadataAt atoms source).map fun (count, trace) => copy (.finish count trace)
          | left + 1 => (cellAt atoms source index).map fun value => copy (.copy index left value)
        else none
      | .reply req dest =>
        if req = job ∧ dest = job then
          (editAt atoms job operation).map (commitRule job plan.input plan.reads source resume)
        else none
      | _ => none

/-- A single finite rule generator for both active and suspended controls. -/
def ruleAt (program : Program) (atoms : List Row) : Option (RuleInstance Row) :=
  (atoms.findSome? controllerOf).bind fun
    | .inl (next, control) => startAt program atoms next control
    | .inr (job, plan) => waitAt atoms job plan

theorem Running.ruleAt_eq {program : Program} {atoms : List Row} {world : World}
    {next : Nat} {stores : Nat → Store} {control : Control Nat}
    (running : Running world next stores control) (represent : ReadsAtoms atoms world) :
    ruleAt program atoms = (selectForModel program stores control).map (startRule next) := by
  rw [ruleAt, represent.controller running.single running.active rfl]
  exact running.startAt_eq represent

theorem Running.ruleAt_exists {program : Program} {atoms : List Row} {world : World}
    {next : Nat} {stores : Nat → Store} {control : Control Nat} {rule : RuleInstance Row}
    (running : Running world next stores control) (represent : ReadsAtoms atoms world)
    (selected : ruleAt program atoms = some rule) :
    Catalogue program rule ∧ ∃ after, Step action label rule world after := by
  rw [running.ruleAt_eq represent] at selected
  obtain ⟨intent, chosen, rfl⟩ := Option.map_eq_some_iff.mp selected
  obtain ⟨input, supported⟩ := selectForModel_spec chosen
  subst control
  exact ⟨.start _ _, running.start_exists intent supported⟩

theorem Running.ruleAt_none_iff {program : Program} {atoms : List Row} {world : World}
    {next : Nat} {stores : Nat → Store} {control : Control Nat}
    (running : Running world next stores control) (represent : ReadsAtoms atoms world) :
    ruleAt program atoms = none ↔ ¬ ∃ after, Executes program world after := by
  constructor
  · intro unselected
    have selected : selectForModel program stores control = none := by
      simpa [running.ruleAt_eq represent] using unselected
    exact running.no_execution_of_stuck (no_selection_next_none selected)
  · intro absent
    cases picked : ruleAt program atoms with
    | none => rfl
    | some rule =>
      obtain ⟨member, after, step⟩ := running.ruleAt_exists represent picked
      exact False.elim (absent ⟨after, rule, member, step⟩)

/-- Every enumeration of a pending state's atoms selects the same
admitted rule. No copy or commit phase needs a source-store oracle. -/
theorem Waiting.ruleAt_canonical {program : Program} {world : World}
    {job source rank : Nat} {stores : Nat → Store} {intent : Intent program}
    {operation : NeedStoreOperations.Operation} {resume : Resume}
    (waiting : Waiting world job stores intent source operation resume rank) :
    ∃ rule after, (∀ atoms, ReadsAtoms atoms world → ruleAt program atoms = some rule) ∧
      Catalogue program rule ∧ Step action label rule world after := by
  have selectWait (atoms : List Row) (represent : ReadsAtoms atoms world) :
      ruleAt program atoms = waitAt atoms job intent.plan := by
    rw [ruleAt, represent.controller waiting.single waiting.waiting rfl]
    rfl
  have edit := waiting.edit
  have consistent := waiting.consistent
  have pending : Has world.present (.waiting job ⟨intent.plan.input, intent.plan.reads,
      .edit source operation resume⟩) := by
    rw [← plan_eq_edit edit]
    exact waiting.waiting
  have phase := waiting.phase
  clear waiting
  cases phase with
  | requested token snapshot fresh present tokenLabel frame =>
    let event : SnapshotCopy.Event Suspension := .begin (stores source).cells.length (stores source).trace
    obtain ⟨heapAfter, ⟨firing⟩⟩ := SnapshotCopy.begin_exists (heapWorld world) job source job
      (stores source).cells (stores source).trace snapshot fresh token present tokenLabel (heap_consistent consistent)
    obtain ⟨after, step, _⟩ := copy_lifts job intent.plan.input intent.plan.reads source operation resume
      event consistent pending firing.ordinary
    refine ⟨_, after, ?_, .copy _ _ _ _ _ _ _, step⟩
    intro atoms represent
    have aux := represent.auxiliary frame present (by rw [tokenLabel]; rfl)
    have header := represent.metadata snapshot.metadata
    simp [selectWait atoms represent, waitAt, edit, aux, tokenLabel, header, event]
  | @copying index remaining token progress frame =>
    cases remaining with
    | zero =>
      let event : SnapshotCopy.Event Suspension := .finish (stores source).cells.length (stores source).trace
      obtain ⟨heapAfter, ⟨firing⟩⟩ := SnapshotCopy.finish_exists progress
      obtain ⟨after, step, _⟩ := copy_lifts job intent.plan.input intent.plan.reads source operation resume
        event consistent pending firing.ordinary
      refine ⟨_, after, ?_, .copy _ _ _ _ _ _ _, step⟩
      intro atoms represent
      have aux := represent.auxiliary frame progress.tokenPresent (by rw [progress.tokenLabel]; rfl)
      have header := represent.metadata progress.sourceSnapshot.metadata
      simp [selectWait atoms represent, waitAt, edit, aux, progress.tokenLabel, header, event]
    | succ left =>
      obtain ⟨value, heapAfter, ⟨firing⟩⟩ := SnapshotCopy.progress_has_copy progress
      have cellPresent : SnapshotCopy.Has (heapWorld world).present (.cell source index value) :=
        firing.read_rows _ (by simp [SnapshotCopy.copyRule])
      let event : SnapshotCopy.Event Suspension := .copy index left value
      obtain ⟨after, step, _⟩ := copy_lifts job intent.plan.input intent.plan.reads source operation resume
        event consistent pending firing.ordinary
      refine ⟨_, after, ?_, .copy _ _ _ _ _ _ _, step⟩
      intro atoms represent
      have aux := represent.auxiliary frame progress.tokenPresent (by rw [progress.tokenLabel]; rfl)
      have read := (represent.cell progress.sourceSnapshot.cells index).trans
        ((progress.sourceSnapshot.cells.exact _ _).mp cellPresent)
      simp [selectWait atoms represent, waitAt, edit, aux, progress.tokenLabel, read, event]
  | complete token completed present tokenLabel frame =>
    let event := operation.eventFor (stores source)
    have eventOperation : event.operation = operation := operation.eventFor_operation _
    obtain ⟨after, step⟩ := commit_exists_of_event world job intent.plan.input intent.plan.reads source
      resume event (operation.eventFor_matches _) consistent (NeedStoreOperations.editable_of_completed completed)
      (by simpa only [eventOperation] using pending)
    refine ⟨_, after, ?_, .commit _ _ _ _ _ _, step⟩
    intro atoms represent
    have aux := represent.auxiliary frame present (by rw [tokenLabel]; rfl)
    have read := represent.edit completed.destinationSnapshot operation
    simp [selectWait atoms represent, waitAt, edit, aux, tokenLabel, read, event]

theorem Waiting.ruleAt_exists {program : Program} {atoms : List Row} {world : World}
    {job source rank : Nat} {stores : Nat → Store} {intent : Intent program}
    {operation : NeedStoreOperations.Operation} {resume : Resume}
    (waiting : Waiting world job stores intent source operation resume rank)
    (represent : ReadsAtoms atoms world) :
    ∃ rule after, ruleAt program atoms = some rule ∧ Catalogue program rule ∧
      Step action label rule world after := by
  obtain ⟨rule, after, selected, allowed, step⟩ := waiting.ruleAt_canonical
  exact ⟨rule, after, selected atoms represent, allowed, step⟩

/-- Enumeration order and physical addresses are not inputs to the
selection policy, whether the source is running or waiting. -/
theorem Witness.ruleAt_agrees {program : Program} {world : World} {first second : List Row}
    (w : Witness program world) (left : ReadsAtoms first world) (right : ReadsAtoms second world) :
    ruleAt program first = ruleAt program second := by
  cases w with
  | running _ _ _ ready => rw [ready.ruleAt_eq left, ready.ruleAt_eq right]
  | waiting _ _ _ _ _ _ _ waiting =>
    obtain ⟨_, _, selected, _, _⟩ := waiting.ruleAt_canonical
    rw [selected first left, selected second right]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NeedMachine
