module

meta import Mettapedia.Tools.ExposedRepr
public import Mettapedia.Tools.AuditStandardAxioms
public import Mettapedia.GSLT.Core.InferenceControl
public import Mettapedia.GSLT.Core.DemandExecution
public import Mettapedia.GSLT.Core.InferenceRecordingPrefix
public import Mettapedia.GSLT.Causality.HistoryMonad

/-!
# Bounded recording of controlled inference

Recording extends the existing controller memory. Scheduling sees only the
original memory, so erasing the recorder preserves the complete search state
and controller continuation. The recorder keeps a bounded prefix in order,
with an explicit omitted count; truncation does not stop the search.

Recorded items describe selected inference occurrences, not automatically
committed external effects. A client chooses which existing node information
to materialize. `runSelected` sends an unrecorded request to the original
driver; its recorded worker materializes events only while capacity remains.
The model counts recording requests and retained items, not CPU instructions
or bytes. Concrete allocation, identity and concurrency services need their
own implementation correspondence. Complete payload projections require every
inner decoder to succeed. An abstract retained-storage bound additionally
requires a charge for each retained payload and the owners it keeps alive.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Core.InferenceControl.Recording

open Mettapedia.GSLT.Core.BranchingTemporal

variable {Node Answer Memory Event Payload : Type*}

/-- Observer-state specification for the preservation laws. `runSelected`
chooses the executable ordinary or bounded-recording worker at entry. -/
def controller (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (capacity : Option Nat) : Controller Node Answer (Memory × Option (Prefix Event)) :=
  base.observing observe (initial capacity)
    (fun record event => accept record (fun _ => event))

abbrev erase (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    Snapshot Node Answer Memory := snapshot.mapMemory Prod.fst

/-- Transfer the original continuation and its existing bounded record.
Disabled recording stays disabled; payload transport does not replenish
capacity or hide an omitted occurrence. -/
def transferMemory {NextMemory NextEvent : Type*} (transfer : Memory → NextMemory)
    (mapping : Event → NextEvent) (memory : Memory × Option (Prefix Event)) :
    NextMemory × Option (Prefix NextEvent) :=
  (transfer memory.1, memory.2.map (Prefix.map mapping))

@[simp] theorem transferMemory_id (memory : Memory × Option (Prefix Event)) :
    transferMemory id id memory = memory := by
  rcases memory with ⟨memory, record⟩
  cases record <;> simp [transferMemory]

theorem transferMemory_comp {NextMemory FinalMemory NextEvent FinalEvent : Type*}
    (one : Memory → NextMemory) (two : NextMemory → FinalMemory)
    (first : Event → NextEvent) (second : NextEvent → FinalEvent)
    (memory : Memory × Option (Prefix Event)) :
    transferMemory two second (transferMemory one first memory) =
      transferMemory (two ∘ one) (second ∘ first) memory := by
  rcases memory with ⟨memory, record⟩
  cases record <;> simp [transferMemory, Prefix.map_comp, Function.comp_def]

/-- Erasing before or after transporting a recorded checkpoint gives the
same complete plain checkpoint. -/
theorem erase_mapState {NextNode NextMemory NextEvent : Type*}
    (mapping : Node → NextNode) (transfer : Memory → NextMemory)
    (payloadMap : Event → NextEvent)
    (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    erase (snapshot.mapState mapping (transferMemory transfer payloadMap)) =
      (erase snapshot).mapState mapping transfer := by
  cases snapshot
  rfl

section Transport

variable {NextNode NextMemory NextEvent : Type*}
    (mapping : Node → NextNode) (transfer : Memory → NextMemory)
    (payloadMap : Event → NextEvent)
    (source : BranchingSystem Node Answer) (target : BranchingSystem NextNode Answer)
    (first : Controller Node Answer Memory) (second : Controller NextNode Answer NextMemory)
    (observeSource : Memory → Node → Option Answer → List Node → Event)
    (observeTarget : NextMemory → NextNode → Option Answer → List NextNode → NextEvent)
    (emits : ∀ node, source.emit node = target.emit (mapping node))
    (successors : ∀ node,
      (source.successors node).map mapping = target.successors (mapping node))
    (reorders : ∀ memory nodes,
      ((first.scheduler memory).reorder nodes).map mapping =
        (second.scheduler (transfer memory)).reorder (nodes.map mapping))
    (integrates : ∀ memory pending generated,
      ((first.scheduler memory).integrate pending generated).map mapping =
        (second.scheduler (transfer memory)).integrate
          (pending.map mapping) (generated.map mapping))
    (advances : ∀ memory node emission generated,
      transfer (first.advance memory node emission generated) =
        second.advance (transfer memory) (mapping node) emission (generated.map mapping))
    (observations : ∀ memory node emission generated,
      payloadMap (observeSource memory node emission generated) =
        observeTarget (transfer memory) (mapping node) emission (generated.map mapping))

include advances observations in
theorem controller_advance_transfer (capacity : Option Nat)
    (memory : Memory × Option (Prefix Event)) (node : Node)
    (emission : Option Answer) (generated : List Node) :
    transferMemory transfer payloadMap
        ((controller first observeSource capacity).advance memory node emission generated) =
      (controller second observeTarget capacity).advance
        (transferMemory transfer payloadMap memory) (mapping node) emission
          (generated.map mapping) := by
  simp only [controller, Controller.observing, transferMemory, accept_map, advances, observations]

include emits successors reorders integrates advances observations in
/-- The actual recording controllers commute with state transport. These
are local authority, scheduler, continuation and observation laws, rather
than an assumed equality between complete executions. -/
theorem tick_transport (capacity : Option Nat)
    (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    (Snapshot.tick source (controller first observeSource capacity) snapshot).mapState
        mapping (transferMemory transfer payloadMap) =
      Snapshot.tick target (controller second observeTarget capacity)
        (snapshot.mapState mapping (transferMemory transfer payloadMap)) := by
  apply Snapshot.tick_mapState mapping (transferMemory transfer payloadMap) source target
    (controller first observeSource capacity) (controller second observeTarget capacity)
    emits successors
  · intro memory nodes
    exact reorders memory.1 nodes
  · intro memory pending generated
    exact integrates memory.1 pending generated
  · exact controller_advance_transfer mapping transfer payloadMap first second
      observeSource observeTarget advances observations capacity

include emits successors reorders integrates advances observations in
/-- Every finite recorded prefix transports the whole frontier and both
continuations, including disabled, full and truncated recorder states. -/
theorem run_transport (capacity : Option Nat) (fuel : Nat)
    (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    (Snapshot.run source (controller first observeSource capacity) fuel snapshot).mapState
        mapping (transferMemory transfer payloadMap) =
      Snapshot.run target (controller second observeTarget capacity) fuel
        (snapshot.mapState mapping (transferMemory transfer payloadMap)) := by
  simpa only [controller, transferMemory, Snapshot.mapState, Snapshot.mapMemory] using
    Snapshot.observing_run_transport mapping transfer payloadMap
      (Option.map (Prefix.map payloadMap)) source target first second
      observeSource observeTarget (initial capacity) (initial capacity)
      (fun record event => accept record (fun _ => event))
      (fun record event => accept record (fun _ => event))
      emits successors reorders integrates advances observations
      (fun record event => accept_map payloadMap record (fun _ => event)) fuel snapshot

end Transport

/-- Recording is outside the scheduler's semantic memory. The entire
frontier and ordered emissions are preserved, not merely the final values. -/
theorem tick_erasure (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event) (capacity : Option Nat)
    (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    erase (Snapshot.tick system (controller base observe capacity) snapshot) =
      Snapshot.tick system base (erase snapshot) :=
  Snapshot.observing_tick_erasure system base observe (initial capacity)
    (fun record event => accept record (fun _ => event)) snapshot

theorem run_erasure (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event) (capacity : Option Nat)
    (fuel : Nat) (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    erase (Snapshot.run system (controller base observe capacity) fuel snapshot) =
      Snapshot.run system base fuel (erase snapshot) :=
  Snapshot.observing_run_erasure system base observe (initial capacity)
    (fun record event => accept record (fun _ => event)) fuel snapshot

/-- Independent reference observation of the original controller's next
selection. An exhausted frontier emits no recording request. -/
def next (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (snapshot : Snapshot Node Answer Memory) : Option Event :=
  ((base.scheduler snapshot.memory).reorder snapshot.search.frontier).head?.map
    (fun node => observe snapshot.memory node (system.emit node) (system.successors node))

/-- The complete finite observation stream is specified on the unrecorded
controller. It is not stored by a disabled or bounded recorder. -/
def stream (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event) :
    Nat → Snapshot Node Answer Memory → List Event
  | 0, _ => []
  | fuel + 1, snapshot =>
      stream system base observe fuel snapshot ++
        (next system base observe (Snapshot.run system base fuel snapshot)).toList

/-- The independently specified observation stream composes at the actual
resumed controller snapshot, retaining its scheduling memory and frontier. -/
theorem stream_add (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (first second : Nat) (snapshot : Snapshot Node Answer Memory) :
    stream system base observe (first + second) snapshot =
      stream system base observe first snapshot ++
        stream system base observe second (Snapshot.run system base first snapshot) := by
  induction second with
  | zero => simp only [Nat.add_zero, stream, List.append_nil]
  | succ second ih =>
      change stream system base observe (first + second) snapshot ++
          (next system base observe (Snapshot.run system base (first + second) snapshot)).toList =
        stream system base observe first snapshot ++
          (stream system base observe second (Snapshot.run system base first snapshot) ++
            (next system base observe
              (Snapshot.run system base second (Snapshot.run system base first snapshot))).toList)
      rw [ih, Snapshot.run_add, List.append_assoc]

/-- A complete request records at most one selection per unit of allowance.
If fewer selections were made, the actual controller frontier is exhausted;
a valid proper prefix of an open run cannot certify the whole request. -/
theorem stream_request_boundary
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (fuel : Nat) (snapshot : Snapshot Node Answer Memory) :
    (stream system base observe fuel snapshot).length ≤ fuel ∧
      ((stream system base observe fuel snapshot).length = fuel ∨
        (Snapshot.run system base fuel snapshot).search.frontier = []) := by
  induction fuel with
  | zero => simp [stream]
  | succ fuel ih =>
      obtain ⟨bound, boundary⟩ := ih
      cases selected : (base.scheduler (Snapshot.run system base fuel snapshot).memory).reorder
          (Snapshot.run system base fuel snapshot).search.frontier with
      | nil =>
          have empty : (Snapshot.run system base fuel snapshot).search.frontier = [] :=
            List.length_eq_zero_iff.mp (by
              simpa only [selected, List.length_nil] using
                ((base.scheduler (Snapshot.run system base fuel snapshot).memory).reorder_complete
                  (Snapshot.run system base fuel snapshot).search.frontier).length_eq.symm)
          refine ⟨?_, Or.inr ?_⟩
          · simpa only [stream, next, selected, List.head?_nil, Option.map_none,
              Option.toList_none, List.append_nil] using bound.trans (Nat.le_succ fuel)
          · change (Snapshot.tick system base
                (Snapshot.run system base fuel snapshot)).search.frontier = []
            rw [Snapshot.tick_eq_self_of_frontier_nil system base _ empty]
            exact empty
      | cons node pending =>
          have full : (stream system base observe fuel snapshot).length = fuel := by
            rcases boundary with full | empty
            · exact full
            · have member : node ∈
                  (base.scheduler (Snapshot.run system base fuel snapshot).memory).reorder
                    (Snapshot.run system base fuel snapshot).search.frontier := by
                rw [selected]
                exact List.mem_cons_self
              have original :=
                ((base.scheduler (Snapshot.run system base fuel snapshot).memory).reorder_complete
                  (Snapshot.run system base fuel snapshot).search.frontier).mem_iff.mp member
              simp only [empty, List.not_mem_nil] at original
          simp only [stream, next, selected, List.head?_cons, Option.map_some,
            Option.toList_some, List.length_append, List.length_singleton, full]
          exact ⟨Nat.le_refl _, Or.inl True.intro⟩

/-- A second observation that reads only the original continuation sees
the same chronological stream whether the first observer is attached or
erased. Neither observer may use the other's private accumulated state. -/
theorem observing_stream_erasure {FirstEvent Observer : Type*}
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (first : Memory → Node → Option Answer → List Node → FirstEvent)
    (initial : Observer) (consume : Observer → FirstEvent → Observer)
    (second : Memory → Node → Option Answer → List Node → Event)
    (fuel : Nat) (snapshot : Snapshot Node Answer (Memory × Observer)) :
    stream system (base.observing first initial consume) (fun memory => second memory.1)
        fuel snapshot =
      stream system base second fuel (snapshot.mapMemory Prod.fst) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
      rw [stream, ih]
      change stream system base second fuel (snapshot.mapMemory Prod.fst) ++
          (next system base second
            ((Snapshot.run system (base.observing first initial consume) fuel snapshot).mapMemory
              Prod.fst)).toList = _
      rw [Snapshot.observing_run_erasure]
      rfl

/-- A stateful observer consumes the next original-controller observation.
An exhausted frontier performs no observer update. -/
theorem observer_tick {Observer : Type*}
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (initial : Observer) (consume : Observer → Event → Observer)
    (snapshot : Snapshot Node Answer (Memory × Observer)) :
    (Snapshot.tick system (base.observing observe initial consume) snapshot).memory.2 =
      ((next system base observe (snapshot.mapMemory Prod.fst)).toList).foldl
        consume snapshot.memory.2 := by
  cases snapshot with
  | mk search memory =>
      rcases memory with ⟨memory, observer⟩
      simp only [Snapshot.tick, Controller.observing, Snapshot.mapMemory, next]
      cases (base.scheduler memory).reorder search.frontier <;> rfl

/-- Operational observer accumulation is the fold of an independently
specified unobserved stream. Bounded recording and scoped cost delivery use
this same construction with different state and consume operations. -/
theorem observer_run {Observer : Type*}
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (initial : Observer) (consume : Observer → Event → Observer)
    (fuel : Nat) (snapshot : Snapshot Node Answer (Memory × Observer)) :
    (Snapshot.run system (base.observing observe initial consume) fuel snapshot).memory.2 =
      (stream system base observe fuel (snapshot.mapMemory Prod.fst)).foldl
        consume snapshot.memory.2 := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
      rw [Snapshot.run, observer_tick, ih, Snapshot.observing_run_erasure,
        stream, List.foldl_append]

theorem tick_record (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event) (capacity : Option Nat)
    (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    (Snapshot.tick system (controller base observe capacity) snapshot).memory.2 =
      append snapshot.memory.2 (next system base observe (erase snapshot)).toList := by
  cases snapshot with
  | mk search memory =>
      rcases memory with ⟨memory, record⟩
      simp only [Snapshot.tick, controller, Controller.observing, erase, Snapshot.mapMemory, next]
      cases (base.scheduler memory).reorder search.frontier with
      | nil => exact (append_nil record).symm
      | cons node rest =>
          simp only [List.head?_cons, Option.map_some, Option.toList_some]
          rw [append_cons, append_nil]

/-- The operational recorder retains exactly the declared bounded prefix
of an independently specified execution stream. -/
theorem run_record (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event) (capacity : Option Nat)
    (fuel : Nat) (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    (Snapshot.run system (controller base observe capacity) fuel snapshot).memory.2 =
      append snapshot.memory.2 (stream system base observe fuel (erase snapshot)) := by
  rw [append_foldl]
  exact observer_run system base observe (initial capacity)
    (fun record event => accept record (fun _ => event)) fuel snapshot

theorem disabled_record (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (fuel : Nat) (snapshot : Snapshot Node Answer Memory) :
    (Snapshot.run system (controller base observe none) fuel
      ⟨snapshot.search, (snapshot.memory, none)⟩).memory.2 = none := by
  rw [run_record]
  rfl

/-- The existing resumption law includes retained payloads, unused capacity
and omissions, together with the original complete search and controller. -/
theorem run_split (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event) (capacity : Option Nat)
    (first second : Nat) (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    Snapshot.run system (controller base observe capacity) (first + second) snapshot =
      Snapshot.run system (controller base observe capacity) second
        (Snapshot.run system (controller base observe capacity) first snapshot) :=
  Snapshot.run_add _ _ _ _ _

def start (snapshot : Snapshot Node Answer Memory) (capacity : Option Nat) :
    Snapshot Node Answer (Memory × Option (Prefix Event)) :=
  ⟨snapshot.search, (snapshot.memory, initial capacity)⟩

@[simp] theorem erase_start (snapshot : Snapshot Node Answer Memory)
    (capacity : Option Nat) :
    erase (start (Event := Event) snapshot capacity) = snapshot := by
  cases snapshot
  rfl

/-! ### Entry-selected execution

The ordinary branch uses the original controller and memory directly. The
recorded branch passes an event thunk to `Prefix.push`, so a full prefix does
not materialize another event. Both branches retain the existing complete
snapshot and the same bound on the recorded prefix.
-/

def boundedController (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (record : Prefix Event) : Controller Node Answer (Memory × Prefix Event) :=
  base.observing (fun memory node answer generated _ =>
    observe memory node answer generated) record Prefix.push

private theorem plain_tick_included (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (snapshot : Snapshot Node Answer Memory) :
    (Snapshot.tick system base snapshot).mapMemory (fun memory => (memory, none)) =
      Snapshot.tick system (controller base observe none)
        (snapshot.mapMemory (fun memory => (memory, none))) := by
  rcases snapshot with ⟨search, memory⟩
  simp only [Snapshot.tick, Snapshot.mapMemory, controller, Controller.observing]
  cases (base.scheduler memory).reorder search.frontier <;> rfl

private theorem plain_run_included (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (fuel : Nat) (snapshot : Snapshot Node Answer Memory) :
    (Snapshot.run system base fuel snapshot).mapMemory (fun memory => (memory, none)) =
      Snapshot.run system (controller base observe none) fuel
        (snapshot.mapMemory (fun memory => (memory, none))) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => rw [Snapshot.run, plain_tick_included, ih, Snapshot.run]

private theorem bounded_tick_included (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (record : Prefix Event) (snapshot : Snapshot Node Answer (Memory × Prefix Event)) :
    (Snapshot.tick system (boundedController base observe record) snapshot).mapMemory
        (fun memory => (memory.1, some memory.2)) =
      Snapshot.tick system (controller base observe none)
        (snapshot.mapMemory (fun memory => (memory.1, some memory.2))) := by
  rcases snapshot with ⟨search, memory, retained⟩
  simp only [Snapshot.tick, Snapshot.mapMemory, boundedController, controller,
    Controller.observing]
  cases (base.scheduler memory).reorder search.frontier <;> rfl

private theorem bounded_run_included (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (record : Prefix Event) (fuel : Nat)
    (snapshot : Snapshot Node Answer (Memory × Prefix Event)) :
    (Snapshot.run system (boundedController base observe record) fuel snapshot).mapMemory
        (fun memory => (memory.1, some memory.2)) =
      Snapshot.run system (controller base observe none) fuel
        (snapshot.mapMemory (fun memory => (memory.1, some memory.2))) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => rw [Snapshot.run, bounded_tick_included, ih, Snapshot.run]

/-- Choose the execution loop at a retained boundary. Disabled execution has
no recorder in the loop's controller or memory. Recorded execution retains
the existing prefix, unused capacity and omissions without constructing an
intermediate event list. The common result wrapper is built only on return. -/
def runSelected (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (fuel : Nat) (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    Snapshot Node Answer (Memory × Option (Prefix Event)) :=
  match snapshot.memory.2 with
  | none =>
      (Snapshot.run system base fuel (erase snapshot)).mapMemory (fun memory => (memory, none))
  | some record =>
      (Snapshot.run system (boundedController base observe record) fuel
        ⟨snapshot.search, (snapshot.memory.1, record)⟩).mapMemory
          (fun memory => (memory.1, some memory.2))

/-- The two selected loops implement the existing observer specification,
including the full search frontier, controller memory and bounded record. -/
theorem runSelected_eq_reference (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (fuel : Nat) (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    runSelected system base observe fuel snapshot =
      Snapshot.run system (controller base observe none) fuel snapshot := by
  rcases snapshot with ⟨search, memory, record⟩
  cases record with
  | none => exact plain_run_included system base observe fuel ⟨search, memory⟩
  | some record =>
      exact bounded_run_included system base observe record fuel ⟨search, memory, record⟩

theorem runSelected_erasure (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (fuel : Nat) (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    erase (runSelected system base observe fuel snapshot) =
      Snapshot.run system base fuel (erase snapshot) := by
  rw [runSelected_eq_reference, run_erasure]

theorem runSelected_record (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (fuel : Nat) (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    (runSelected system base observe fuel snapshot).memory.2 =
      append snapshot.memory.2 (stream system base observe fuel (erase snapshot)) := by
  rw [runSelected_eq_reference, run_record]

theorem runSelected_split (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (first second : Nat) (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    runSelected system base observe (first + second) snapshot =
      runSelected system base observe second (runSelected system base observe first snapshot) := by
  simp only [runSelected_eq_reference]
  exact Snapshot.run_add _ _ _ _ _

/-- An unrecorded run does not depend on the event materializer. This is the
direct ordinary loop, not an observer whose retained result is empty. -/
theorem runSelected_unrecorded (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (fuel : Nat) (snapshot : Snapshot Node Answer Memory) :
    runSelected system base observe fuel (start snapshot none) =
      start (Snapshot.run system base fuel snapshot) none := by
  cases snapshot
  rfl

/-- Forget the record at a quiescent boundary, then use the ordinary loop.
The complete operational continuation agrees with continuous execution. -/
theorem runSelected_forget (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (first second : Nat) (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    erase (runSelected system base observe second
        (start (erase (runSelected system base observe first snapshot)) none)) =
      erase (runSelected system base observe (first + second) snapshot) := by
  rw [runSelected_unrecorded, erase_start, runSelected_erasure,
    runSelected_erasure, Snapshot.run_add]

/-- Attaching a recorder after an ordinary prefix stores only the suffix.
The recorded boundary is the actual retained search and controller state. -/
theorem runSelected_late_prefix (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (capacity first second : Nat) (snapshot : Snapshot Node Answer Memory) :
    ((runSelected system base observe second
      (start (Snapshot.run system base first snapshot) (some capacity))).memory.2).map
        Prefix.items =
      some ((stream system base observe second
        (Snapshot.run system base first snapshot)).take capacity) := by
  rw [runSelected_record]
  simp [start, initial, append, erase, Snapshot.mapMemory, Prefix.initial_items]

/-- Entry selection commutes with a change of representation under the
existing local execution, scheduling, memory and observation laws. Disabled
recording remains disabled; retained capacity and omissions transport intact. -/
theorem runSelected_transport {NextNode NextMemory NextEvent : Type*}
    (mapping : Node → NextNode) (transfer : Memory → NextMemory)
    (payloadMap : Event → NextEvent)
    (source : BranchingSystem Node Answer) (target : BranchingSystem NextNode Answer)
    (first : Controller Node Answer Memory) (second : Controller NextNode Answer NextMemory)
    (observeSource : Memory → Node → Option Answer → List Node → Event)
    (observeTarget : NextMemory → NextNode → Option Answer → List NextNode → NextEvent)
    (emits : ∀ node, source.emit node = target.emit (mapping node))
    (successors : ∀ node,
      (source.successors node).map mapping = target.successors (mapping node))
    (reorders : ∀ memory nodes,
      ((first.scheduler memory).reorder nodes).map mapping =
        (second.scheduler (transfer memory)).reorder (nodes.map mapping))
    (integrates : ∀ memory pending generated,
      ((first.scheduler memory).integrate pending generated).map mapping =
        (second.scheduler (transfer memory)).integrate
          (pending.map mapping) (generated.map mapping))
    (advances : ∀ memory node emission generated,
      transfer (first.advance memory node emission generated) =
        second.advance (transfer memory) (mapping node) emission (generated.map mapping))
    (observations : ∀ memory node emission generated,
      payloadMap (observeSource memory node emission generated) =
        observeTarget (transfer memory) (mapping node) emission (generated.map mapping))
    (fuel : Nat) (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    (runSelected source first observeSource fuel snapshot).mapState
        mapping (transferMemory transfer payloadMap) =
      runSelected target second observeTarget fuel
        (snapshot.mapState mapping (transferMemory transfer payloadMap)) := by
  simp only [runSelected_eq_reference]
  exact run_transport mapping transfer payloadMap source target first second observeSource
    observeTarget emits successors reorders integrates advances observations none fuel snapshot

/-- Stop recording at the retained boundary and resume the ordinary driver.
The suffix uses `base`, with no recorder in its memory or controller. Its
entire operational snapshot agrees with erasing a continuously recorded run.
This law concerns semantic state, not compiled instruction counts. -/
theorem forget_to_unrecorded (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event) (capacity : Option Nat)
    (first second : Nat) (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    Snapshot.run system base second
        (erase (Snapshot.run system (controller base observe capacity) first snapshot)) =
      erase (Snapshot.run system (controller base observe capacity) (first + second) snapshot) := by
  rw [Snapshot.run_add]
  exact (run_erasure system base observe capacity second
    (Snapshot.run system (controller base observe capacity) first snapshot)).symm

/-- Start a recorder after an ordinary prefix, retaining the same frontier,
emissions and controller continuation. The prefix ran through the ordinary
driver rather than an observer carrying an empty record. -/
theorem record_after_unrecorded_prefix (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event) (capacity : Option Nat)
    (first second : Nat) (snapshot : Snapshot Node Answer Memory) :
    erase (Snapshot.run system (controller base observe capacity) second
        (start (Snapshot.run system base first snapshot) capacity)) =
      Snapshot.run system base (first + second) snapshot := by
  rw [run_erasure, erase_start, Snapshot.run_add]

theorem start_mapState {NextNode NextMemory NextEvent : Type*}
    (mapping : Node → NextNode) (transfer : Memory → NextMemory)
    (payloadMap : Event → NextEvent) (snapshot : Snapshot Node Answer Memory)
    (capacity : Option Nat) :
    (start snapshot capacity).mapState mapping (transferMemory transfer payloadMap) =
      start (snapshot.mapState mapping transfer) capacity := by
  cases capacity <;> rfl

theorem retained_prefix (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (capacity fuel : Nat) (snapshot : Snapshot Node Answer Memory) :
    ((Snapshot.run system (controller base observe (some capacity)) fuel
      (start snapshot (some capacity))).memory.2).map Prefix.items =
        some ((stream system base observe fuel snapshot).take capacity) := by
  rw [run_record]
  simp [start, initial, append, erase, Snapshot.mapMemory, Prefix.initial_items]

/-- Late recording contains exactly the selected suffix, with its own bound.
No earlier event stream is constructed by the unrecorded prefix. -/
theorem late_recording_retains_only_suffix (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (capacity first second : Nat) (snapshot : Snapshot Node Answer Memory) :
    ((Snapshot.run system (controller base observe (some capacity)) second
      (start (Snapshot.run system base first snapshot) (some capacity))).memory.2).map
        Prefix.items =
      some ((stream system base observe second
        (Snapshot.run system base first snapshot)).take capacity) :=
  retained_prefix system base observe capacity second (Snapshot.run system base first snapshot)

theorem complete_record_iff (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (capacity fuel : Nat) (snapshot : Snapshot Node Answer Memory) :
    ((Snapshot.run system (controller base observe (some capacity)) fuel
      (start snapshot (some capacity))).memory.2).bind Prefix.complete? =
        some (stream system base observe fuel snapshot) ↔
      (stream system base observe fuel snapshot).length ≤ capacity := by
  rw [run_record]
  simpa only [start, initial, Option.map_some, erase, Snapshot.mapMemory,
    append, Option.bind_some] using
      Prefix.complete_iff capacity (stream system base observe fuel snapshot)


/-- Complete payload projection covers the independently specified original
controller stream, and every inner payload must have been decoded. -/
theorem complete_projection_iff (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (decode : Event → Option Payload) (capacity fuel : Nat)
    (snapshot : Snapshot Node Answer Memory) (payloads : List Payload) :
    ((Snapshot.run system (controller base observe (some capacity)) fuel
      (start snapshot (some capacity))).memory.2).bind (Prefix.project? decode) = some payloads ↔
      (stream system base observe fuel snapshot).length ≤ capacity ∧
        List.Forall₂ (fun event payload => decode event = some payload)
          (stream system base observe fuel snapshot) payloads := by
  rw [run_record]
  simpa only [start, initial, Option.map_some, erase, Snapshot.mapMemory,
    append, Option.bind_some] using
    Prefix.initial_project?_iff decode capacity (stream system base observe fuel snapshot) payloads

/-- Retained payload charge for the operational recorder. The charge must
account for any owner whose lifetime recording extends; this abstract bound
makes no assertion about a concrete allocator or physical byte counter. -/
theorem retained_charge_bound (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (charge : Event → Nat) (capacity perItem fuel : Nat)
    (snapshot : Snapshot Node Answer Memory)
    (bounded : ∀ event ∈ (stream system base observe fuel snapshot).take capacity,
      charge event ≤ perItem) (record : Prefix Event)
    (retained : (Snapshot.run system (controller base observe (some capacity)) fuel
      (start snapshot (some capacity))).memory.2 = some record) :
    (record.items.map charge).sum ≤ capacity * perItem := by
  have exactItems := retained_prefix system base observe capacity fuel snapshot
  rw [retained, Option.map_some, Option.some.injEq] at exactItems
  rw [exactItems]
  simpa only [Prefix.initial_items] using
    Prefix.retained_charge_bound charge capacity perItem
      (stream system base observe fuel snapshot) bounded

/-- The graph exported by the actual recorder covers the independently
specified controller stream, with its chosen scope and boundary identities. -/
theorem complete_graph_iff [DecidableEq Event] (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Mettapedia.Machines.CausalEvent Event)
    (boundary roots : List Event) (capacity fuel : Nat) (snapshot : Snapshot Node Answer Memory) :
    ((Snapshot.run system (controller base observe (some capacity)) fuel
      (start snapshot (some capacity))).memory.2).bind (Prefix.graph? boundary roots) =
        some ⟨roots, stream system base observe fuel snapshot⟩ ↔
      (stream system base observe fuel snapshot).length ≤ capacity ∧
        Mettapedia.Machines.CausalReceipt.WellFormed boundary
          ⟨roots, stream system base observe fuel snapshot⟩ := by
  rw [run_record]
  simpa only [start, initial, Option.map_some, erase, Snapshot.mapMemory,
    append, Option.bind_some] using
    Prefix.initial_graph_iff boundary roots capacity (stream system base observe fuel snapshot)

/-- A recorder's readout has exact occurrence coverage up to its capacity,
regardless of equality between payloads. No set or quotient is involved. -/
theorem recorded_requests (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (capacity fuel : Nat) (snapshot : Snapshot Node Answer Memory) :
    ((Snapshot.run system (controller base observe (some capacity)) fuel
      (start snapshot (some capacity))).memory.2).map
        (fun record => record.items.length + record.omitted) =
      some (stream system base observe fuel snapshot).length := by
  rw [run_record]
  simp [start, initial, append, erase, Snapshot.mapMemory, Prefix.request_account]

/-- Materialization is skipped when recording is disabled, independently
of the payload computation. This is a semantic demand fact, not an assertion
about the machine-code cost of a mode check. -/
theorem disabled_ignores_payload (first second : Unit → Event) :
    accept none first = accept none second := rfl

theorem node_stream_generated (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory) (fuel : Nat)
    (snapshot : Snapshot Node Answer Memory) (roots : List Node)
    (sound : snapshot.search.Sound system roots) {node : Node}
    (member : node ∈ stream system base (fun _ selected _ _ => selected) fuel snapshot) :
    Generated system roots node := by
  induction fuel with
  | zero => simp [stream] at member
  | succ fuel ih =>
      rw [stream, List.mem_append] at member
      rcases member with earlier | selected
      · exact ih earlier
      · have runSound := Snapshot.sound_run system base sound fuel
        simp only [next, Option.mem_toList, Option.map_eq_some_iff] at selected
        obtain ⟨selectedNode, found, equal⟩ := selected
        subst node
        apply runSound.1 selectedNode
        apply (base.scheduler (Snapshot.run system base fuel snapshot).memory).mem_reorder_iff.mp
        exact List.mem_of_mem_head? found

/-- A retained selected node comes from the original inference system.
The retained prefix can be incomplete without granting spurious reachability. -/
theorem retained_node_generated (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory) (capacity fuel : Nat)
    (snapshot : Snapshot Node Answer Memory) (roots : List Node)
    (sound : snapshot.search.Sound system roots) (record : Prefix Node)
    (retained : (Snapshot.run system
      (controller base (fun _ selected _ _ => selected) (some capacity)) fuel
        (start snapshot (some capacity))).memory.2 = some record)
    {node : Node} (member : node ∈ record.items) : Generated system roots node := by
  have exactPrefix := retained_prefix system base (fun _ selected _ _ => selected)
    capacity fuel snapshot
  rw [retained, Option.map_some, Option.some.injEq] at exactPrefix
  rw [exactPrefix] at member
  exact node_stream_generated system base fuel snapshot roots sound
    (List.mem_of_mem_take member)

open Mettapedia.Machines

/-- Pure machine replay of each retained occurrence uses the same root,
machine and successor positions as execution. This is not permission to
repeat external effects or to claim completeness after truncation. -/
theorem retained_occurrence_replays {Term State Result : Type}
    (machine : OccurrenceMachineCore Term State Result)
    (base : Controller (WorkOccurrence State) (Result × List Nat) Memory)
    (initialState : State) (capacity fuel : Nat) (record : Prefix (WorkOccurrence State))
    (retained : (Snapshot.run (WorkOccurrence.system machine)
      (controller base (fun _ selected _ _ => selected) (some capacity)) fuel
        (start (Snapshot.initial base [WorkOccurrence.root initialState]) (some capacity))).memory.2 =
          some record)
    {occurrence : WorkOccurrence State} (member : occurrence ∈ record.items) :
    machine.follow initialState occurrence.trace = some occurrence.state := by
  apply WorkOccurrence.generated_valid machine
  exact retained_node_generated (WorkOccurrence.system machine) base capacity fuel
    (Snapshot.initial base [WorkOccurrence.root initialState]) [WorkOccurrence.root initialState]
    (BranchingTemporal.initial_sound _ _) record retained member

/-! ## Checked replay of complete captured expansions

The existing preparation capture is also a replay payload. Reconstruction
uses its recorded emission and ordered children, together with the captured
controller continuation. The authority check compares those observations with
the fixed branching system before accepting the reconstructed step. This is
pure replay; it grants no permission to repeat external effects.
-/

namespace Replay

def observe (_ : Memory) (node : Node) (emission : Option Answer) (generated : List Node) :
    Preparation.Capture Node Answer := ⟨node, emission, generated⟩

/-- The replay frames label genuine steps of the existing controlled GSLT.
A frame identifies the selected expansion; reconstruction still starts from
its complete checkpoint and the fixed controller. It is not a source-state
identity or an execution capability. -/
def labels (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory) :
    Mettapedia.GSLT.Causality.HistoryMonad.EventLabels (Snapshot.toGSLT system base)
      (Preparation.Capture Node Answer) where
  labelled source target frame :=
    source.search.frontier ≠ [] ∧ target = Snapshot.tick system base source ∧
      next system base observe source = some frame
  sound := fun framed => ⟨framed.1, framed.2.1⟩
  resp_left := by
    intro source source' target frame equal framed
    change source = source' at equal
    subst source'
    exact ⟨target, framed, rfl⟩
  resp_right := by
    intro source target target' frame framed equal
    change target = target' at equal
    subst target'
    exact framed

/-- Every actual controlled rewrite has a replay frame. An exhausted
frontier is not padded with a synthetic history event. -/
theorem labels_total (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory) : (labels system base).Total := by
  intro source target step
  obtain ⟨live, targetIsTick⟩ := step
  cases order : (base.scheduler source.memory).reorder source.search.frontier with
  | nil =>
      have empty : source.search.frontier = [] := List.length_eq_zero_iff.mp (by
        simpa only [order, List.length_nil] using
          ((base.scheduler source.memory).reorder_complete source.search.frontier).length_eq.symm)
      exact False.elim (live empty)
  | cons node pending =>
      exact ⟨observe source.memory node (system.emit node) (system.successors node),
        live, targetIsTick, by simp [next, order]⟩

/-- A finite controller run lifts to the existing history construction.
The full reference word is mathematical evidence, not an intermediate value
built by the bounded or disabled execution workers. -/
theorem history_run (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory) (fuel : Nat)
    (snapshot : Snapshot Node Answer Memory)
    (word : FreeMonoid (Preparation.Capture Node Answer)) :
    (Mettapedia.GSLT.Causality.HistoryMonad.history (labels system base)).MultiStep
      (snapshot, word)
      (Snapshot.run system base fuel snapshot,
        word * FreeMonoid.ofList (stream system base observe fuel snapshot)) := by
  induction fuel generalizing snapshot word with
  | zero => simpa [Snapshot.run, stream] using
      (GSLT.MultiStep.refl (S :=
        Mettapedia.GSLT.Causality.HistoryMonad.history (labels system base)) (snapshot, word))
  | succ fuel ih =>
      rw [show fuel + 1 = 1 + fuel by omega, Snapshot.run_add, stream_add]
      cases order : (base.scheduler snapshot.memory).reorder snapshot.search.frontier with
      | nil =>
          have empty : snapshot.search.frontier = [] := List.length_eq_zero_iff.mp (by
            simpa only [order, List.length_nil] using
              ((base.scheduler snapshot.memory).reorder_complete
                snapshot.search.frontier).length_eq.symm)
          simpa [stream, next, order, Snapshot.run,
            Snapshot.tick_eq_self_of_frontier_nil system base snapshot empty] using ih snapshot word
      | cons node pending =>
          let frame := observe snapshot.memory node (system.emit node) (system.successors node)
          have live : snapshot.search.frontier ≠ [] := by
            intro empty
            have present : node ∈ snapshot.search.frontier :=
              ((base.scheduler snapshot.memory).reorder_complete snapshot.search.frontier).mem_iff.mp
                (by simp [order])
            simp [empty] at present
          have first :
              (Mettapedia.GSLT.Causality.HistoryMonad.history (labels system base)).Step
                (snapshot, word) (Snapshot.tick system base snapshot, word * FreeMonoid.of frame) :=
            (Mettapedia.GSLT.Causality.HistoryMonad.history_step_iff _).mpr
              ⟨frame, ⟨live, rfl, by simp [next, order, frame]⟩, rfl⟩
          simpa only [stream, Snapshot.run, next, order, List.head?_cons, Option.map_some,
            Option.toList_some, List.nil_append, FreeMonoid.ofList_append,
            FreeMonoid.ofList_singleton, mul_assoc, frame] using
            GSLT.MultiStep.step first
              (ih (Snapshot.tick system base snapshot) (word * FreeMonoid.of frame))

/-- A complete prefix returned by the selected worker is an actual history
of its erased source execution, not merely a graph with valid-looking edges.
Truncated prefixes remain available for prefix debugging but cannot satisfy
the complete-history premise. -/
theorem selected_recorded_history (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory) (capacity fuel : Nat)
    (snapshot : Snapshot Node Answer Memory) (record : Prefix (Preparation.Capture Node Answer))
    (retained : (runSelected system base observe fuel
      (start snapshot (some capacity))).memory.2 = some record)
    (complete : record.omitted = 0) :
    (Mettapedia.GSLT.Causality.HistoryMonad.history (labels system base)).MultiStep
      (snapshot, 1)
      (erase (runSelected system base observe fuel (start snapshot (some capacity))),
        FreeMonoid.ofList record.items) := by
  have recorded := runSelected_record system base observe fuel (start snapshot (some capacity))
  rw [retained, erase_start] at recorded
  have recordIs : record = (Prefix.initial capacity).append
      (stream system base observe fuel snapshot) := by
    exact Option.some.inj (by simpa [start, initial, append] using recorded)
  have fits : (stream system base observe fuel snapshot).length ≤ capacity := by
    rw [recordIs, Prefix.initial_omitted] at complete
    exact Nat.sub_eq_zero_iff_le.mp complete
  have frames : record.items = stream system base observe fuel snapshot := by
    rw [recordIs, Prefix.initial_items, List.take_of_length_le fits]
  simpa only [runSelected_erasure, erase_start, frames, one_mul] using
    history_run system base fuel snapshot 1

/-- Check the selected occurrence and its complete expansion before using
the recorded payload. Scheduler integration and memory updates still belong
to the captured controller. -/
def step? [DecidableEq Node] [DecidableEq Answer]
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (snapshot : Snapshot Node Answer Memory) (frame : Preparation.Capture Node Answer) :
    Option (Snapshot Node Answer Memory) :=
  match (base.scheduler snapshot.memory).reorder snapshot.search.frontier with
  | [] => none
  | node :: pending =>
      if frame = Preparation.capture system node then
        some {
          search := {
            events := snapshot.search.events ++
              frame.emission.toList.map (fun value => ⟨frame.input, value⟩)
            frontier := (base.scheduler snapshot.memory).integrate pending frame.generated }
          memory := base.advance snapshot.memory frame.input frame.emission frame.generated }
      else none

/-- An accepted reconstruction is the independently defined controller
step, including its ordered frontier, emissions and private continuation. -/
theorem step?_sound [DecidableEq Node] [DecidableEq Answer]
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (snapshot result : Snapshot Node Answer Memory) (frame : Preparation.Capture Node Answer)
    (accepted : step? system base snapshot frame = some result) :
    result = Snapshot.tick system base snapshot := by
  unfold step? at accepted
  cases order : (base.scheduler snapshot.memory).reorder snapshot.search.frontier with
  | nil => simp [order] at accepted
  | cons node pending =>
      simp only [order] at accepted
      split at accepted
      · rename_i same
        subst frame
        cases Option.some.inj accepted
        simp only [Snapshot.tick, BranchingTemporal.tick, order, Preparation.capture]
        cases system.emit node <;> rfl
      · cases accepted

/-- Refusal retains the entire current checkpoint and every unconsumed
frame. The accepted prefix has already been reconstructed and is not reset. -/
def run [DecidableEq Node] [DecidableEq Answer]
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory) :
    List (Preparation.Capture Node Answer) → Snapshot Node Answer Memory →
      Except (Snapshot Node Answer Memory × List (Preparation.Capture Node Answer))
        (Snapshot Node Answer Memory)
  | [], snapshot => .ok snapshot
  | frame :: rest, snapshot =>
      match step? system base snapshot frame with
      | none => .error (snapshot, frame :: rest)
      | some nextState => run system base rest nextState

/-- Joining recorded segments preserves the complete unconsumed suffix
on refusal as well as the complete checkpoint on success. -/
theorem run_append [DecidableEq Node] [DecidableEq Answer]
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (first second : List (Preparation.Capture Node Answer))
    (snapshot : Snapshot Node Answer Memory) :
    run system base (first ++ second) snapshot =
      match run system base first snapshot with
      | .ok cut => run system base second cut
      | .error (cut, remaining) => .error (cut, remaining ++ second) := by
  induction first generalizing snapshot with
  | nil => rfl
  | cons frame rest ih =>
      simp only [List.cons_append, run]
      cases step? system base snapshot frame with
      | none => rfl
      | some nextState => exact ih nextState

/-- Every successful finite replay realizes that many actual expansions
from the supplied checkpoint. It does not infer an earlier initial state. -/
theorem run_sound [DecidableEq Node] [DecidableEq Answer]
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (frames : List (Preparation.Capture Node Answer))
    (snapshot result : Snapshot Node Answer Memory)
    (accepted : run system base frames snapshot = .ok result) :
    result = Snapshot.run system base frames.length snapshot := by
  induction frames generalizing snapshot with
  | nil => exact (Except.ok.inj accepted).symm
  | cons frame rest ih =>
      simp only [run] at accepted
      cases stepped : step? system base snapshot frame with
      | none => simp [stepped] at accepted
      | some nextState =>
          have tail := ih nextState (by simpa only [stepped] using accepted)
          rw [step?_sound system base snapshot nextState frame stepped] at tail
          have splitRun := Snapshot.run_add system base 1 rest.length snapshot
          simpa only [List.length_cons, Nat.add_comm 1, Snapshot.run] using tail.trans splitRun.symm

/-- A refusal identifies an actual accepted prefix, its exact resulting
checkpoint, and the entire remaining suffix headed by the rejected frame. -/
theorem run_refused [DecidableEq Node] [DecidableEq Answer]
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (frames pending : List (Preparation.Capture Node Answer))
    (snapshot cut : Snapshot Node Answer Memory)
    (refused : run system base frames snapshot = .error (cut, pending)) :
    ∃ acceptedFrames frame rest,
      frames = acceptedFrames ++ frame :: rest ∧ pending = frame :: rest ∧
      cut = Snapshot.run system base acceptedFrames.length snapshot ∧
      step? system base cut frame = none := by
  induction frames generalizing snapshot with
  | nil => cases refused
  | cons frame rest ih =>
      simp only [run] at refused
      cases stepped : step? system base snapshot frame with
      | none =>
          simp only [stepped] at refused
          cases Except.error.inj refused
          exact ⟨[], frame, rest, rfl, rfl, rfl, stepped⟩
      | some nextState =>
          obtain ⟨acceptedFrames, rejected, suffix, partition, remaining, state, invalid⟩ :=
            ih nextState (by simpa only [stepped] using refused)
          refine ⟨frame :: acceptedFrames, rejected, suffix, by simp [partition], remaining, ?_, invalid⟩
          rw [step?_sound system base snapshot nextState frame stepped] at state
          have splitRun := Snapshot.run_add system base 1 acceptedFrames.length snapshot
          simpa only [List.length_cons, Nat.add_comm 1, Snapshot.run] using state.trans splitRun.symm

/-- The next reference observation always replays, and an exhausted
frontier contributes no synthetic frame. -/
theorem run_next [DecidableEq Node] [DecidableEq Answer]
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (snapshot : Snapshot Node Answer Memory) :
    run system base (next system base observe snapshot).toList snapshot =
      .ok (Snapshot.tick system base snapshot) := by
  cases order : (base.scheduler snapshot.memory).reorder snapshot.search.frontier with
  | nil =>
      simp [next, order, run, Snapshot.tick, BranchingTemporal.tick]
  | cons node pending =>
      simp only [next, List.head?_cons, Option.map_some, Option.toList_some,
        run, step?, order, observe, Preparation.capture, ↓reduceIte]
      simp only [Snapshot.tick, BranchingTemporal.tick, order]
      cases system.emit node <;> rfl

/-- Replaying the independently specified complete observation stream
recovers the whole controlled run, including a still-live residual. -/
theorem run_stream [DecidableEq Node] [DecidableEq Answer]
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (fuel : Nat) (snapshot : Snapshot Node Answer Memory) :
    run system base (stream system base observe fuel snapshot) snapshot =
      .ok (Snapshot.run system base fuel snapshot) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
      rw [stream, run_append, ih]
      exact run_next system base _

/-- Truncation is a separate failure from a rejected replay frame. The
prefix object retains its omitted count, and a rejected frame retains the
complete checkpoint and unconsumed payloads. -/
def readout [DecidableEq Node] [DecidableEq Answer]
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (record : Prefix (Preparation.Capture Node Answer)) (snapshot : Snapshot Node Answer Memory) :=
  record.complete?.map (fun frames => run system base frames snapshot)

/-- Replay a requested retained prefix from its captured checkpoint. Later
omissions do not invalidate available earlier frames. An unavailable cut
refuses before replay. The original record stays with its caller, including
the unrequested suffix and its omission status. This pure checker grants no
authority to repeat external effects. -/
def readPrefix [DecidableEq Node] [DecidableEq Answer]
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (count : Nat) (record : Prefix (Preparation.Capture Node Answer))
    (snapshot : Snapshot Node Answer Memory) :=
  if count ≤ record.items.length then
    some (run system base (record.items.take count) snapshot)
  else none

theorem readPrefix_available [DecidableEq Node] [DecidableEq Answer]
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (count : Nat) (record : Prefix (Preparation.Capture Node Answer))
    (snapshot : Snapshot Node Answer Memory) (available : count ≤ record.items.length) :
    readPrefix system base count record snapshot =
      some (run system base (record.items.take count) snapshot) := by
  simp only [readPrefix, ite_eq_left available]

theorem readPrefix_missing [DecidableEq Node] [DecidableEq Answer]
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (count : Nat) (record : Prefix (Preparation.Capture Node Answer))
    (snapshot : Snapshot Node Answer Memory) (missing : record.items.length < count) :
    readPrefix system base count record snapshot = none := by
  simp only [readPrefix, ite_eq_right (Nat.not_le.mpr missing)]

theorem readPrefix_zero [DecidableEq Node] [DecidableEq Answer]
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (record : Prefix (Preparation.Capture Node Answer)) (snapshot : Snapshot Node Answer Memory) :
    readPrefix system base 0 record snapshot = some (.ok snapshot) := by
  simp [readPrefix, run]

/-- Accepted prefix replay reconstructs exactly that many authorized steps,
with the complete current frontier and controller continuation. -/
theorem readPrefix_sound [DecidableEq Node] [DecidableEq Answer]
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (count : Nat) (record : Prefix (Preparation.Capture Node Answer))
    (snapshot result : Snapshot Node Answer Memory)
    (accepted : readPrefix system base count record snapshot = some (.ok result)) :
    result = Snapshot.run system base count snapshot := by
  unfold readPrefix at accepted
  split at accepted
  · rename_i available
    have checked := Option.some.inj accepted
    have sound := run_sound system base (record.items.take count) snapshot result checked
    simpa only [List.length_take, Nat.min_eq_left available] using sound
  · cases accepted

theorem readPrefix_complete [DecidableEq Node] [DecidableEq Answer]
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (record : Prefix (Preparation.Capture Node Answer)) (snapshot : Snapshot Node Answer Memory)
    (complete : record.omitted = 0) :
    readPrefix system base record.items.length record snapshot =
      readout system base record snapshot := by
  simp [readPrefix, readout, Prefix.complete?, complete]

theorem readout_truncated [DecidableEq Node] [DecidableEq Answer]
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (record : Prefix (Preparation.Capture Node Answer)) (snapshot : Snapshot Node Answer Memory)
    (omitted : record.omitted ≠ 0) : readout system base record snapshot = none := by
  simp [readout, Prefix.complete?, omitted]

/-- This uses the actual bounded recorder, whose independent stream
correspondence was proved above. No completeness is inferred from answers. -/
theorem recorded_replay [DecidableEq Node] [DecidableEq Answer]
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (capacity fuel : Nat) (snapshot : Snapshot Node Answer Memory)
    (fits : (stream system base observe fuel snapshot).length ≤ capacity) :
    ((Snapshot.run system (controller base observe (some capacity)) fuel
      (start snapshot (some capacity))).memory.2).bind
        (fun record => readout system base record snapshot) =
      some (.ok (Snapshot.run system base fuel snapshot)) := by
  have complete := (complete_record_iff system base observe capacity fuel snapshot).mpr fits
  cases retained : (Snapshot.run system (controller base observe (some capacity)) fuel
      (start snapshot (some capacity))).memory.2 with
  | none => simp [retained] at complete
  | some record =>
      simp only [retained, Option.bind_some] at complete ⊢
      simp [readout, complete, run_stream]

/-- The entry-selected recorder supplies complete replay frames from its
actual bounded prefix. Incomplete recording still cannot replay a whole run. -/
theorem selected_recorded_replay [DecidableEq Node] [DecidableEq Answer]
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (capacity fuel : Nat) (snapshot : Snapshot Node Answer Memory)
    (fits : (stream system base observe fuel snapshot).length ≤ capacity) :
    ((runSelected system base observe fuel
      (start snapshot (some capacity))).memory.2).bind
        (fun record => readout system base record snapshot) =
      some (.ok (Snapshot.run system base fuel snapshot)) := by
  have complete : ((runSelected system base observe fuel
      (start snapshot (some capacity))).memory.2).bind Prefix.complete? =
        some (stream system base observe fuel snapshot) := by
    rw [runSelected_record]
    simpa only [start, initial, Option.map_some, erase, Snapshot.mapMemory,
      append, Option.bind_some] using
      (Prefix.complete_iff capacity (stream system base observe fuel snapshot)).mpr fits
  cases retained : (runSelected system base observe fuel
      (start snapshot (some capacity))).memory.2 with
  | none => simp [retained] at complete
  | some record =>
      simp only [retained, Option.bind_some] at complete ⊢
      simp [readout, complete, run_stream]

/-- An accepted frame names the selected input and its whole authorized
expansion. Equal emitted answers alone do not supply this input evidence. -/
theorem step?_selected [DecidableEq Node] [DecidableEq Answer]
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (snapshot result : Snapshot Node Answer Memory) (frame : Preparation.Capture Node Answer)
    (accepted : step? system base snapshot frame = some result) :
    ∃ node pending, (base.scheduler snapshot.memory).reorder snapshot.search.frontier =
      node :: pending ∧ frame = Preparation.capture system node := by
  unfold step? at accepted
  cases ordered : (base.scheduler snapshot.memory).reorder snapshot.search.frontier with
  | nil => simp [ordered] at accepted
  | cons node pending =>
      simp only [ordered] at accepted
      split at accepted
      · rename_i same
        exact ⟨node, pending, rfl, same⟩
      · cases accepted

theorem step?_capture [DecidableEq Node] [DecidableEq Answer]
    (system : BranchingSystem Node Answer) (base : Controller Node Answer Memory)
    (snapshot : Snapshot Node Answer Memory) (node : Node) (pending : List Node)
    (selected : (base.scheduler snapshot.memory).reorder snapshot.search.frontier =
      node :: pending) :
    step? system base snapshot (Preparation.capture system node) =
      some (Snapshot.tick system base snapshot) := by
  simp only [step?, selected, ↓reduceIte, Snapshot.tick, BranchingTemporal.tick,
    Preparation.capture]
  cases system.emit node <;> rfl

/-- Transport both success and refusal through the same whole-state map.
A refusal carries its exact checkpoint and entire unconsumed frame suffix. -/
def mapResult {NextNode NextMemory : Type*} (mapping : Node → NextNode)
    (transfer : Memory → NextMemory)
    (result : Except (Snapshot Node Answer Memory × List (Preparation.Capture Node Answer))
      (Snapshot Node Answer Memory)) :
    Except (Snapshot NextNode Answer NextMemory × List (Preparation.Capture NextNode Answer))
      (Snapshot NextNode Answer NextMemory) :=
  match result with
  | .ok snapshot => .ok (snapshot.mapState mapping transfer)
  | .error (snapshot, remaining) =>
      .error (snapshot.mapState mapping transfer, remaining.map (Preparation.Capture.mapNodes mapping))

@[simp] theorem mapResult_id
    (result : Except (Snapshot Node Answer Memory × List (Preparation.Capture Node Answer))
      (Snapshot Node Answer Memory)) : mapResult id id result = result := by
  cases result with
  | ok snapshot => simp [mapResult]
  | error remaining =>
      rcases remaining with ⟨snapshot, frames⟩
      have identity : Preparation.Capture.mapNodes (Node := Node) (Answer := Answer) id = id := by
        funext frame
        exact Preparation.Capture.mapNodes_id frame
      simp [mapResult, identity]

theorem mapResult_comp {NextNode FinalNode NextMemory FinalMemory : Type*}
    (first : Node → NextNode) (second : NextNode → FinalNode)
    (one : Memory → NextMemory) (two : NextMemory → FinalMemory)
    (result : Except (Snapshot Node Answer Memory × List (Preparation.Capture Node Answer))
      (Snapshot Node Answer Memory)) :
    mapResult second two (mapResult first one result) =
      mapResult (second ∘ first) (two ∘ one) result := by
  cases result with
  | ok snapshot => simp only [mapResult, Snapshot.mapState_comp]
  | error remaining =>
      rcases remaining with ⟨snapshot, frames⟩
      simp [mapResult, Snapshot.mapState_comp, List.map_map,
        Preparation.Capture.mapNodes_comp, Function.comp_def]

section Translation

variable {NextNode NextMemory : Type*}
variable [DecidableEq Node] [DecidableEq NextNode] [DecidableEq Answer]
variable (mapping : Node → NextNode) (transfer : Memory → NextMemory)
variable (source : BranchingSystem Node Answer) (target : BranchingSystem NextNode Answer)
variable (first : Controller Node Answer Memory) (second : Controller NextNode Answer NextMemory)
variable (emits : ∀ node, source.emit node = target.emit (mapping node))
variable (successors : ∀ node,
  (source.successors node).map mapping = target.successors (mapping node))
variable (reorders : ∀ memory nodes,
  ((first.scheduler memory).reorder nodes).map mapping =
    (second.scheduler (transfer memory)).reorder (nodes.map mapping))
variable (integrates : ∀ memory pending generated,
  ((first.scheduler memory).integrate pending generated).map mapping =
    (second.scheduler (transfer memory)).integrate
      (pending.map mapping) (generated.map mapping))
variable (advances : ∀ memory node emission generated,
  transfer (first.advance memory node emission generated) =
    second.advance (transfer memory) (mapping node) emission (generated.map mapping))

include emits successors reorders integrates advances

/-- Forward replay preservation needs the local execution laws, but no
injectivity: an actually authenticated source frame remains authenticated. -/
theorem step?_accepted_mapState
    (snapshot result : Snapshot Node Answer Memory) (frame : Preparation.Capture Node Answer)
    (accepted : step? source first snapshot frame = some result) :
    step? target second (snapshot.mapState mapping transfer) (frame.mapNodes mapping) =
      some (result.mapState mapping transfer) := by
  obtain ⟨node, pending, selected, same⟩ := step?_selected source first snapshot result frame accepted
  have targetSelected :
      (second.scheduler (transfer snapshot.memory)).reorder
        (snapshot.mapState mapping transfer).search.frontier = mapping node :: pending.map mapping := by
    change (second.scheduler (transfer snapshot.memory)).reorder
      (snapshot.search.frontier.map mapping) = _
    rw [← reorders, selected, List.map_cons]
  rw [same, Preparation.capture_mapNodes mapping source target emits successors,
    step?_sound source first snapshot result frame accepted]
  exact (step?_capture target second (snapshot.mapState mapping transfer) (mapping node)
    (pending.map mapping) targetSelected).trans
      (congrArg some (Snapshot.tick_mapState mapping transfer source target first second
        emits successors reorders integrates advances snapshot).symm)

/-- Injectivity of recorded input representations additionally reflects
refusal. A collapsed input can otherwise authenticate a different frame. -/
theorem step?_mapState (faithful : Function.Injective mapping)
    (snapshot : Snapshot Node Answer Memory) (frame : Preparation.Capture Node Answer) :
    step? target second (snapshot.mapState mapping transfer) (frame.mapNodes mapping) =
      (step? source first snapshot frame).map (Snapshot.mapState mapping transfer) := by
  cases selected : (first.scheduler snapshot.memory).reorder snapshot.search.frontier with
  | nil =>
      have targetSelected :
          (second.scheduler (transfer snapshot.memory)).reorder
            (snapshot.mapState mapping transfer).search.frontier = [] := by
        change (second.scheduler (transfer snapshot.memory)).reorder
          (snapshot.search.frontier.map mapping) = _
        rw [← reorders, selected, List.map_nil]
      change (second.scheduler (transfer snapshot.memory)).reorder
        (snapshot.search.frontier.map mapping) = [] at targetSelected
      simp only [step?, Snapshot.mapState, Snapshot.mapNodes, Snapshot.mapMemory,
        BranchingTemporal.Snapshot.mapNodes, selected, targetSelected, Option.map_none]
  | cons node pending =>
      by_cases same : frame = Preparation.capture source node
      · have accepted : step? source first snapshot frame =
            some (Snapshot.tick source first snapshot) := by
          rw [same]
          exact step?_capture source first snapshot node pending selected
        rw [accepted, Option.map_some]
        exact step?_accepted_mapState mapping transfer source target first second emits successors
          reorders integrates advances snapshot _ frame accepted
      · have targetSelected :
            (second.scheduler (transfer snapshot.memory)).reorder
              (snapshot.mapState mapping transfer).search.frontier =
                mapping node :: pending.map mapping := by
          change (second.scheduler (transfer snapshot.memory)).reorder
            (snapshot.search.frontier.map mapping) = _
          rw [← reorders, selected, List.map_cons]
        have different : frame.mapNodes mapping ≠ Preparation.capture target (mapping node) := by
          intro equal
          apply same
          apply Preparation.Capture.mapNodes_injective mapping faithful
          exact equal.trans (Preparation.capture_mapNodes mapping source target emits successors node).symm
        change (second.scheduler (transfer snapshot.memory)).reorder
          (snapshot.search.frontier.map mapping) = mapping node :: pending.map mapping at targetSelected
        simp only [step?, Snapshot.mapState, Snapshot.mapNodes, Snapshot.mapMemory,
          BranchingTemporal.Snapshot.mapNodes, selected, targetSelected, same, different,
          ↓reduceIte, Option.map_none]

/-- Successful finite replay transports even through a noninjective
observation when the local execution and controller laws hold. -/
theorem run_accepted_mapState
    (frames : List (Preparation.Capture Node Answer)) (snapshot result : Snapshot Node Answer Memory)
    (accepted : run source first frames snapshot = .ok result) :
    run target second (frames.map (Preparation.Capture.mapNodes mapping))
      (snapshot.mapState mapping transfer) = .ok (result.mapState mapping transfer) := by
  induction frames generalizing snapshot with
  | nil =>
      cases Except.ok.inj accepted
      rfl
  | cons frame rest ih =>
      simp only [run] at accepted
      cases stepped : step? source first snapshot frame with
      | none => simp [stepped] at accepted
      | some nextState =>
          have targetStep := step?_accepted_mapState mapping transfer source target first second
            emits successors reorders integrates advances snapshot nextState frame stepped
          simp only [List.map_cons, run, targetStep]
          exact ih nextState (by simpa only [stepped] using accepted)

/-- Faithful translation commutes with the exact replay checker, including
the checkpoint and complete pending suffix at any rejected frame. -/
theorem run_mapState (faithful : Function.Injective mapping)
    (frames : List (Preparation.Capture Node Answer)) (snapshot : Snapshot Node Answer Memory) :
    run target second (frames.map (Preparation.Capture.mapNodes mapping))
      (snapshot.mapState mapping transfer) =
      mapResult mapping transfer (run source first frames snapshot) := by
  induction frames generalizing snapshot with
  | nil => rfl
  | cons frame rest ih =>
      simp only [List.map_cons, run,
        step?_mapState mapping transfer source target first second emits successors
          reorders integrates advances faithful]
      cases step? source first snapshot frame with
      | none => rfl
      | some nextState => exact ih nextState

/-- Bounded-record transport retains incomplete-recording refusal, and a
complete record obeys the same success/refusal state-translation law. -/
theorem readout_mapState (faithful : Function.Injective mapping)
    (record : Prefix (Preparation.Capture Node Answer)) (snapshot : Snapshot Node Answer Memory) :
    readout target second (record.map (Preparation.Capture.mapNodes mapping))
      (snapshot.mapState mapping transfer) =
      (readout source first record snapshot).map (mapResult mapping transfer) := by
  simp only [readout, Prefix.complete?_map, Option.map_map]
  cases record.complete? with
  | none => rfl
  | some frames =>
      simp only [Option.map_some]
      exact congrArg some (run_mapState mapping transfer source target first second emits
        successors reorders integrates advances faithful frames snapshot)

theorem step?_refused_iff (faithful : Function.Injective mapping)
    (snapshot : Snapshot Node Answer Memory) (frame : Preparation.Capture Node Answer) :
    step? target second (snapshot.mapState mapping transfer) (frame.mapNodes mapping) = none ↔
      step? source first snapshot frame = none := by
  rw [step?_mapState mapping transfer source target first second emits successors
    reorders integrates advances faithful]
  cases step? source first snapshot frame <;> simp

/-- No successful target replay of mapped frames can be invented at a
translated checkpoint. The source reconstruction remains available even
when the memory observation itself forgets information. -/
theorem run_success_reflected (faithful : Function.Injective mapping)
    (frames : List (Preparation.Capture Node Answer)) (snapshot : Snapshot Node Answer Memory)
    (result : Snapshot NextNode Answer NextMemory)
    (accepted : run target second (frames.map (Preparation.Capture.mapNodes mapping))
      (snapshot.mapState mapping transfer) = .ok result) :
    ∃ sourceResult, run source first frames snapshot = .ok sourceResult ∧
      result = sourceResult.mapState mapping transfer := by
  rw [run_mapState mapping transfer source target first second emits successors
    reorders integrates advances faithful] at accepted
  cases execution : run source first frames snapshot with
  | error remaining => simp [execution, mapResult] at accepted
  | ok sourceResult =>
      simp only [execution, mapResult] at accepted
      exact ⟨sourceResult, rfl, (Except.ok.inj accepted).symm⟩

/-- Target refusal reconstructs the precise source cut and remaining suffix;
there is no implication that a committed external effect has been undone. -/
theorem run_refusal_reflected (faithful : Function.Injective mapping)
    (frames : List (Preparation.Capture Node Answer)) (snapshot : Snapshot Node Answer Memory)
    (cut : Snapshot NextNode Answer NextMemory) (pending : List (Preparation.Capture NextNode Answer))
    (refused : run target second (frames.map (Preparation.Capture.mapNodes mapping))
      (snapshot.mapState mapping transfer) = .error (cut, pending)) :
    ∃ sourceCut sourcePending, run source first frames snapshot = .error (sourceCut, sourcePending) ∧
      cut = sourceCut.mapState mapping transfer ∧
      pending = sourcePending.map (Preparation.Capture.mapNodes mapping) := by
  rw [run_mapState mapping transfer source target first second emits successors
    reorders integrates advances faithful] at refused
  cases execution : run source first frames snapshot with
  | ok sourceResult => simp [execution, mapResult] at refused
  | error remaining =>
      rcases remaining with ⟨sourceCut, sourcePending⟩
      simp only [execution, mapResult] at refused
      have equal := (Except.error.inj refused).symm
      exact ⟨sourceCut, sourcePending, rfl, congrArg Prod.fst equal, congrArg Prod.snd equal⟩

/-- The existing bounded recorder supplies the source frames. Translation
preserves their completeness boundary and reconstructs the independently
defined target run under the same local execution laws. -/
theorem recorded_replay_mapState (faithful : Function.Injective mapping)
    (capacity fuel : Nat) (snapshot : Snapshot Node Answer Memory)
    (fits : (stream source first observe fuel snapshot).length ≤ capacity) :
    ((Snapshot.run source (controller first observe (some capacity)) fuel
      (start snapshot (some capacity))).memory.2).bind
        (fun record => readout target second (record.map (Preparation.Capture.mapNodes mapping))
          (snapshot.mapState mapping transfer)) =
      some (.ok (Snapshot.run target second fuel (snapshot.mapState mapping transfer))) := by
  have translated :
      ((Snapshot.run source (controller first observe (some capacity)) fuel
        (start snapshot (some capacity))).memory.2).bind
          (fun record => readout target second (record.map (Preparation.Capture.mapNodes mapping))
            (snapshot.mapState mapping transfer)) =
        (((Snapshot.run source (controller first observe (some capacity)) fuel
          (start snapshot (some capacity))).memory.2).bind
            (fun record => readout source first record snapshot)).map (mapResult mapping transfer) := by
    cases (Snapshot.run source (controller first observe (some capacity)) fuel
      (start snapshot (some capacity))).memory.2 with
    | none => rfl
    | some record =>
        exact readout_mapState mapping transfer source target first second emits successors
          reorders integrates advances faithful record snapshot
  rw [translated, recorded_replay source first capacity fuel snapshot fits]
  simp only [Option.map_some, mapResult,
    Snapshot.run_mapState mapping transfer source target first second emits successors
      reorders integrates advances]

end Translation

end Replay

/-! ## Entry-selected demand execution

Both workers use the existing demand loop. Entry selection only chooses
whether that loop carries the maintained bounded Prefix consumer. The goal
is fixed for one request and its allowance slices; a later goal is a new
request at the actual retained boundary.
-/

private theorem plain_demand_included (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (goal : List Answer → Bool) (fuel : Nat) (snapshot : Snapshot Node Answer Memory) :
    (DemandExecution.run system base goal fuel snapshot).mapMemory (fun memory => (memory, none)) =
      DemandExecution.run system (controller base observe none) goal fuel
        (snapshot.mapMemory (fun memory => (memory, none))) :=
  DemandExecution.run_mapMemory _ system base (controller base observe none) goal
    (plain_tick_included system base observe) fuel snapshot

private theorem bounded_demand_included (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (record : Prefix Event) (goal : List Answer → Bool) (fuel : Nat)
    (snapshot : Snapshot Node Answer (Memory × Prefix Event)) :
    (DemandExecution.run system (boundedController base observe record) goal fuel snapshot).mapMemory
        (fun memory => (memory.1, some memory.2)) =
      DemandExecution.run system (controller base observe none) goal fuel
        (snapshot.mapMemory (fun memory => (memory.1, some memory.2))) :=
  DemandExecution.run_mapMemory _ system (boundedController base observe record)
    (controller base observe none) goal (bounded_tick_included system base observe record) fuel snapshot

/-- Disabled recording enters the ordinary demand runner directly. Enabled
recording uses that same demand loop and the existing bounded consumer. -/
def runDemandSelected (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (goal : List Answer → Bool) (fuel : Nat)
    (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    Snapshot Node Answer (Memory × Option (Prefix Event)) :=
  match snapshot.memory.2 with
  | none =>
      (DemandExecution.run system base goal fuel (erase snapshot)).mapMemory (fun memory => (memory, none))
  | some record =>
      (DemandExecution.run system (boundedController base observe record) goal fuel
        ⟨snapshot.search, (snapshot.memory.1, record)⟩).mapMemory
          (fun memory => (memory.1, some memory.2))

theorem runDemandSelected_eq_reference (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (goal : List Answer → Bool) (fuel : Nat)
    (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    runDemandSelected system base observe goal fuel snapshot =
      DemandExecution.run system (controller base observe none) goal fuel snapshot := by
  rcases snapshot with ⟨search, memory, record⟩
  cases record with
  | none => exact plain_demand_included system base observe goal fuel ⟨search, memory⟩
  | some record => exact bounded_demand_included system base observe record goal fuel ⟨search, memory, record⟩

/-- Exhaustive demand has the existing complete-run behavior, including
its whole bounded record. Closure only removes inert terminal iterations. -/
theorem runDemandSelected_all (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (fuel : Nat) (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    runDemandSelected system base observe (fun _ => false) fuel snapshot =
      runSelected system base observe fuel snapshot := by
  rw [runDemandSelected_eq_reference, runSelected_eq_reference]
  exact DemandExecution.unsatisfied_eq_full_run system (controller base observe none) (fun _ => false) fuel snapshot rfl

theorem runDemandSelected_erasure (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (goal : List Answer → Bool) (fuel : Nat)
    (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    erase (runDemandSelected system base observe goal fuel snapshot) =
      DemandExecution.run system base goal fuel (erase snapshot) := by
  rw [runDemandSelected_eq_reference]
  exact DemandExecution.run_mapMemory Prod.fst system (controller base observe none) base goal
    (tick_erasure system base observe none) fuel snapshot

theorem runDemandSelected_unrecorded (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (goal : List Answer → Bool) (fuel : Nat) (snapshot : Snapshot Node Answer Memory) :
    runDemandSelected system base observe goal fuel (start snapshot none) =
      start (DemandExecution.run system base goal fuel snapshot) none := by
  cases snapshot
  rfl

theorem runDemandSelected_split (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (goal : List Answer → Bool) (earlier later : Nat)
    (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    runDemandSelected system base observe goal (earlier + later) snapshot =
      runDemandSelected system base observe goal later
        (runDemandSelected system base observe goal earlier snapshot) := by
  simp only [runDemandSelected_eq_reference]
  exact DemandExecution.run_add _ _ _ _ _ _

theorem runDemandSelected_zero (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (goal : List Answer → Bool) (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    runDemandSelected system base observe goal 0 snapshot = snapshot := by
  rw [runDemandSelected_eq_reference]
  rfl

theorem runDemandSelected_of_stopped (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node →Option Answer → List Node → Event)
    (goal : List Answer → Bool) (fuel : Nat)
    (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event)))
    (done : DemandExecution.stopped goal (erase snapshot) = true) :
    runDemandSelected system base observe goal fuel snapshot = snapshot := by
  rw [runDemandSelected_eq_reference]
  exact DemandExecution.run_of_stopped system (controller base observe none) goal fuel snapshot done

/-- The witness is proof-only: neither worker evaluates a future stream to
determine its stopping point. One actual prefix determines state and record. -/
theorem runDemandSelected_prefix (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (goal : List Answer → Bool) (fuel : Nat)
    (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    ∃ used ≤ fuel, runDemandSelected system base observe goal fuel snapshot =
      runSelected system base observe used snapshot := by
  rw [runDemandSelected_eq_reference]
  obtain ⟨used, bound, same⟩ := DemandExecution.run_prefix system (controller base observe none) goal fuel snapshot
  exact ⟨used, bound, same.trans (runSelected_eq_reference system base observe used snapshot).symm⟩

theorem runDemandSelected_record (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (goal : List Answer → Bool) (fuel : Nat)
    (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    ∃ used ≤ fuel,
      erase (runDemandSelected system base observe goal fuel snapshot) = Snapshot.run system base used (erase snapshot) ∧
      (runDemandSelected system base observe goal fuel snapshot).memory.2 =
        append snapshot.memory.2 (stream system base observe used (erase snapshot)) := by
  obtain ⟨used, bound, actual⟩ := runDemandSelected_prefix system base observe goal fuel snapshot
  refine ⟨used, bound, ?_, ?_⟩
  · rw [actual, runSelected_erasure]
  · rw [actual, runSelected_record]

theorem runDemandSelected_forget (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (goal : List Answer → Bool) (earlier later : Nat)
    (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event))) :
    DemandExecution.run system base goal later
        (erase (runDemandSelected system base observe goal earlier snapshot)) =
      erase (runDemandSelected system base observe goal (earlier + later) snapshot) := by
  rw [runDemandSelected_erasure, runDemandSelected_erasure, DemandExecution.run_add]

theorem runDemandSelected_late (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (goal : List Answer → Bool) (capacity : Option Nat) (earlier later : Nat)
    (snapshot : Snapshot Node Answer Memory) :
    erase (runDemandSelected system base observe goal later
        (start (DemandExecution.run system base goal earlier snapshot) capacity)) =
      DemandExecution.run system base goal (earlier + later) snapshot := by
  rw [runDemandSelected_erasure, erase_start, DemandExecution.run_add]

/-- Demand satisfaction is an exact occurrence count when approached from
below. It makes no assertion that the residual frontier is empty. -/
theorem runDemandSelected_exact_count (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory)
    (observe : Memory → Node → Option Answer → List Node → Event)
    (requested fuel : Nat) (snapshot : Snapshot Node Answer (Memory × Option (Prefix Event)))
    (before : snapshot.search.events.length ≤ requested)
    (enough : DemandExecution.satisfied (DemandExecution.atLeast requested)
      (runDemandSelected system base observe (DemandExecution.atLeast requested) fuel snapshot) = true) :
    (runDemandSelected system base observe (DemandExecution.atLeast requested) fuel snapshot).search.events.length = requested := by
  have actual := runDemandSelected_erasure system base observe (DemandExecution.atLeast requested) fuel snapshot
  change DemandExecution.satisfied (DemandExecution.atLeast requested)
    (erase (runDemandSelected system base observe (DemandExecution.atLeast requested) fuel snapshot)) = true at enough
  rw [actual] at enough
  change (erase (runDemandSelected system base observe (DemandExecution.atLeast requested) fuel snapshot)).search.events.length = requested
  rw [actual]
  exact DemandExecution.atLeast_satisfied_exact system base requested fuel (erase snapshot) before enough

/-- A complete demanded recording is an authentic history of its actual
interval; a short satisfied prefix is not relabelled as source closure. -/
theorem runDemandSelected_history (system : BranchingSystem Node Answer)
    (base : Controller Node Answer Memory) (goal : List Answer → Bool)
    (capacity fuel : Nat) (snapshot : Snapshot Node Answer Memory)
    (record : Prefix (Preparation.Capture Node Answer))
    (retained : (runDemandSelected system base Replay.observe goal fuel (start snapshot (some capacity))).memory.2 = some record)
    (complete : record.omitted = 0) :
    (Mettapedia.GSLT.Causality.HistoryMonad.history (Replay.labels system base)).MultiStep
      (snapshot, 1)
      (erase (runDemandSelected system base Replay.observe goal fuel (start snapshot (some capacity))),
        FreeMonoid.ofList record.items) := by
  obtain ⟨used, _, same⟩ := runDemandSelected_prefix system base Replay.observe goal fuel (start snapshot (some capacity))
  rw [same] at retained ⊢
  exact Replay.selected_recorded_history system base capacity used snapshot record retained complete

namespace Controls

abbrev TestNode := WorkOccurrence OccurrenceMachineCore.DuplicateExampleState
abbrev TestAnswer := Nat × List Nat

def base : Controller TestNode TestAnswer Unit := Controller.fixed Scheduler.breadthFirst
def system := WorkOccurrence.system OccurrenceMachineCore.duplicateExample
def observe (_ : Unit) (node : TestNode) (_ : Option TestAnswer) (_ : List TestNode) := node
def point : Snapshot TestNode TestAnswer Unit :=
  Snapshot.initial base [WorkOccurrence.root .root]
def execute (capacity : Option Nat) (fuel : Nat) :=
  runSelected system base observe fuel (start point capacity)

theorem duplicate_occurrences_remain_distinct :
    ((execute (some 3) 3).memory.2).map
      (fun record => record.items.map WorkOccurrence.trace) = some [[], [0], [1]] ∧
    (execute (some 3) 3).search.events.map Emission.value = [(7, [0]), (7, [1])] := by
  exact ⟨rfl, rfl⟩

theorem truncation_preserves_complete_search :
    (execute (some 1) 3).search = (Snapshot.run system base 3 point).search ∧
      ((execute (some 1) 3).memory.2).map
        (fun record => (record.items.map WorkOccurrence.trace, record.omitted)) =
          some ([[]], 2) ∧
      ((execute (some 1) 3).memory.2).bind Prefix.complete? = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem resume_retains_prefix_and_omissions :
    runSelected system base observe 2 (execute (some 1) 1) =
      execute (some 1) 3 := by
  simpa only [execute] using
    (runSelected_split system base observe 1 2 (start point (some 1))).symm

theorem disabled_and_zero_capacity_differ :
    (execute none 3).memory.2 = none ∧
      ((execute (some 0) 3).memory.2).map Prefix.omitted = some 3 ∧
      (execute none 3).search = (execute (some 0) 3).search := by
  exact ⟨rfl, rfl, rfl⟩

/-- Leaving the recorder resumes the ordinary controller without identifying
the two equal answers or losing their distinct pending occurrences. -/
theorem forgetting_keeps_both_answer_occurrences :
    let unrecorded := Snapshot.run system base 2 (erase (execute (some 3) 1))
    unrecorded = erase (execute (some 3) 3) ∧
      unrecorded.search.events.map Emission.value = [(7, [0]), (7, [1])] := by
  exact ⟨rfl, rfl⟩

/-- Forget a recorded root, run one answer without a recorder, then start a
new recording. The new record contains only the remaining occurrence; the
whole operational result still contains both answers. -/
theorem restarting_recording_does_not_invent_the_forgotten_prefix :
    let middle := Snapshot.run system base 1 (erase (execute (some 3) 1))
    let restarted := Snapshot.run system (controller base observe (some 2)) 1
      (start middle (some 2))
    (restarted.memory.2.map fun record => record.items.map WorkOccurrence.trace) =
        some [[1]] ∧
      (restarted.memory.2.map fun record => record.items.map WorkOccurrence.trace) ≠
        some [[], [0], [1]] ∧
      restarted.search.events.map Emission.value = [(7, [0]), (7, [1])] := by
  exact ⟨rfl, by decide, rfl⟩

/-- Equal retained prefixes can hide different amounts of computation.
An incomplete recording cannot explain the complete observed run by itself. -/
theorem retained_items_do_not_determine_completion :
    ((execute (some 1) 1).memory.2).map Prefix.items =
      ((execute (some 1) 3).memory.2).map Prefix.items ∧
      (execute (some 1) 1).search.frontier ≠ [] ∧
      (execute (some 1) 3).search.frontier = [] := by
  exact ⟨rfl, by decide, rfl⟩

theorem resetting_recorder_on_resume_loses_prefix :
    let cut := execute (some 3) 1
    let reset : Snapshot TestNode TestAnswer (Unit × Option (Prefix TestNode)) :=
      ⟨cut.search, (cut.memory.1, initial (some 3))⟩
    (Snapshot.run system (controller base observe (some 3)) 2 reset).memory.2 ≠
      (execute (some 3) 3).memory.2 := by
  decide

theorem completion_creates_no_recording_requests :
    execute (some 3) 7 = execute (some 3) 3 := by
  rfl

def graphObserve (_ : Unit) (node : TestNode) (_ : Option TestAnswer) (_ : List TestNode) :
    CausalEvent (List Nat) :=
  ⟨node.trace, if node.trace.isEmpty then [] else [node.trace.dropLast]⟩

def graphExecute (capacity fuel : Nat) :=
  runSelected system base graphObserve fuel
    (start point (some capacity))

theorem complete_graph_keeps_duplicate_answer_occurrences :
    ((graphExecute 3 3).memory.2).bind (Prefix.graph? [] [[0], [1]]) =
      some ⟨[[0], [1]], [⟨[], []⟩, ⟨[0], [[]]⟩, ⟨[1], [[]]⟩]⟩ := by
  decide

theorem truncated_graph_does_not_certify_complete_run :
    (graphExecute 1 3).search = (graphExecute 3 3).search ∧
      ((graphExecute 1 3).memory.2).bind (Prefix.graph? [] [[0], [1]]) = none := by
  exact ⟨rfl, rfl⟩

theorem late_graph_needs_captured_boundary :
    let suffix : List (CausalEvent (List Nat)) := [⟨[0], [[]]⟩, ⟨[1], [[]]⟩]
    let recorded := (Prefix.initial 2).append suffix
    Prefix.graph? [[]] [[0], [1]] recorded = some ⟨[[0], [1]], suffix⟩ ∧
      Prefix.graph? [] [[0], [1]] recorded = none := by
  decide

def captureExecute (capacity fuel : Nat) :=
  runSelected system base Replay.observe fuel
    (start point (some capacity))

/-- Replay recovers two answer occurrences with the same payload, together
with the exact exhausted frontier. -/
theorem replay_preserves_duplicate_occurrences :
    ((captureExecute 3 3).memory.2).bind (fun record => Replay.readout system base record point) =
      some (.ok (Snapshot.run system base 3 point)) ∧
    (Snapshot.run system base 3 point).search.events.map Emission.value =
      [(7, [0]), (7, [1])] := by
  exact ⟨Replay.selected_recorded_replay system base 3 3 point (by decide), rfl⟩

/-- A complete recording of a finite prefix may reconstruct an open run.
Replay completeness and search completion are different observations. -/
theorem replay_preserves_open_residual :
    ((captureExecute 2 2).memory.2).bind (fun record => Replay.readout system base record point) =
      some (.ok (Snapshot.run system base 2 point)) ∧
    ((Snapshot.run system base 2 point).search.frontier.map WorkOccurrence.trace) = [[1]] := by
  exact ⟨Replay.selected_recorded_replay system base 2 2 point (by decide), rfl⟩

def firstCapture : Preparation.Capture TestNode TestAnswer :=
  Preparation.capture system (WorkOccurrence.root .root)
def secondCapture : Preparation.Capture TestNode TestAnswer :=
  Preparation.capture system ⟨.done, [0]⟩
def thirdCapture : Preparation.Capture TestNode TestAnswer :=
  Preparation.capture system ⟨.done, [1]⟩
def changedCapture : Preparation.Capture TestNode TestAnswer :=
  { secondCapture with emission := some (99, [0]) }

theorem replay_refusal_keeps_checkpoint_and_suffix :
    Replay.run system base [firstCapture, changedCapture, thirdCapture] point =
      .error (Snapshot.run system base 1 point, [changedCapture, thirdCapture]) := by
  rfl

/-- A later recording overflow does not prevent inspecting its valid first
step. It still cannot supply the missing second frame or replay the whole
three-step execution. -/
theorem prefix_replay_of_truncated_record :
    ((captureExecute 1 3).memory.2).bind
        (fun record => Replay.readPrefix system base 1 record point) =
      some (.ok (Snapshot.run system base 1 point)) ∧
      ((captureExecute 1 3).memory.2).bind
        (fun record => Replay.readPrefix system base 2 record point) = none ∧
      ((captureExecute 1 3).memory.2).bind
        (fun record => Replay.readout system base record point) = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem prefix_replay_refusal_retains_requested_suffix :
    Replay.readPrefix system base 3
      ((Prefix.initial 3).append [firstCapture, changedCapture, thirdCapture]) point =
        some (.error (Snapshot.run system base 1 point, [changedCapture, thirdCapture])) := by
  rfl

theorem replay_does_not_exchange_equal_answer_occurrences :
    Replay.run system base [firstCapture, thirdCapture, secondCapture] point =
      .error (Snapshot.run system base 1 point, [thirdCapture, secondCapture]) := by
  rfl

def changedSystem : BranchingSystem TestNode TestAnswer :=
  { system with successors := fun _ => [] }

theorem replay_changed_authority_refused :
    Replay.run changedSystem base [firstCapture, secondCapture, thirdCapture] point =
      .error (point, [firstCapture, secondCapture, thirdCapture]) := by
  rfl

theorem truncated_record_does_not_replay_complete_search :
    ((captureExecute 1 3).memory.2).bind (fun record => Replay.readout system base record point) =
      none ∧ (captureExecute 1 3).search.frontier = [] := by
  exact ⟨rfl, rfl⟩

def switchingController : Controller TestNode TestAnswer Nat where
  initialMemory := 0
  scheduler count := if count = 0 then Scheduler.breadthFirst else Scheduler.reverseBreadthFirst
  advance count _ _ _ := count + 1

def switchingPoint : Snapshot TestNode TestAnswer Nat :=
  Snapshot.initial switchingController [WorkOccurrence.root .root]

/-- Controller memory changes the second selected occurrence. Both the
selection order and the final continuation survive recording and replay. -/
theorem replay_recovers_controller_memory :
    ((Snapshot.run system (controller switchingController Replay.observe (some 3)) 3
      (start switchingPoint (some 3))).memory.2).bind
        (fun record => Replay.readout system switchingController record switchingPoint) =
      some (.ok (Snapshot.run system switchingController 3 switchingPoint)) ∧
    (Snapshot.run system switchingController 3 switchingPoint).memory = 3 ∧
    (Snapshot.run system switchingController 3 switchingPoint).search.events.map Emission.value =
      [(7, [1]), (7, [0])] := by
  exact ⟨Replay.recorded_replay system switchingController 3 3 switchingPoint (by decide), rfl, rfl⟩

theorem replay_wrong_controller_refused :
    Replay.run system switchingController [firstCapture, secondCapture, thirdCapture]
      switchingPoint =
      .error (Snapshot.run system switchingController 1 switchingPoint,
        [secondCapture, thirdCapture]) := by
  rfl

theorem replay_missing_occurrence_refused :
    Replay.run system base [firstCapture, thirdCapture] point =
      .error (Snapshot.run system base 1 point, [thirdCapture]) := by
  rfl

theorem replay_duplicated_occurrence_refused :
    Replay.run system base [firstCapture, secondCapture, secondCapture, thirdCapture] point =
      .error (Snapshot.run system base 2 point, [secondCapture, thirdCapture]) := by
  rfl

theorem late_recording_requires_its_captured_checkpoint :
    let cut := Snapshot.run system base 1 point
    let record := (Prefix.initial 2).append [secondCapture, thirdCapture]
    Replay.readout system base record cut = some (.ok (Snapshot.run system base 3 point)) ∧
      Replay.readout system base record point =
        some (.error (point, [secondCapture, thirdCapture])) := by
  exact ⟨rfl, rfl⟩

namespace Translation

inductive RelocatedNode where
  | word : Nat → RelocatedNode
  | external
deriving DecidableEq

derive_exposed_repr_with_labels _root_.Mettapedia.GSLT.Core.InferenceControl.Recording.Controls.Translation.RelocatedNode from "_private.Mettapedia.GSLT.Core.InferenceRecording.0.Mettapedia.GSLT.Core.InferenceControl.Recording.Controls.Translation.RelocatedNode"

def relocate (node : Nat) : RelocatedNode := .word (node + 10)
def transfer (memory : Nat) : Nat × Nat := (memory, memory + 4)

def source : BranchingSystem Nat Nat where
  emit node := if node = 1 ∨ node = 2 then some 7 else none
  successors node := if node = 0 then [1, 2] else []

/-- An independent target authority with an explicit extra behavior outside
the translated image. No target operation is defined by invoking the source. -/
def target : BranchingSystem RelocatedNode Nat where
  emit
    | .word index => if index = 11 ∨ index = 12 then some 7 else none
    | .external => some 99
  successors
    | .word index => if index = 10 then [.word 11, .word 12] else []
    | .external => []

def first : Controller Nat Nat Nat where
  initialMemory := 0
  scheduler memory := if memory % 2 = 0 then Scheduler.breadthFirst else Scheduler.reverseBreadthFirst
  advance memory _ _ _ := memory + 1

def second : Controller RelocatedNode Nat (Nat × Nat) where
  initialMemory := (0, 4)
  scheduler memory := if memory.1 % 2 = 0 then Scheduler.breadthFirst else Scheduler.reverseBreadthFirst
  advance memory _ _ _ := (memory.1 + 1, memory.2 + 1)

private theorem relocate_injective : Function.Injective relocate := by
  intro one two equal
  have indices := RelocatedNode.word.inj equal
  omega

private theorem emits (node : Nat) : source.emit node = target.emit (relocate node) := by
  have one : node + 10 = 11 ↔ node = 1 := by omega
  have two : node + 10 = 12 ↔ node = 2 := by omega
  simp [source, target, relocate, one, two]

private theorem successors (node : Nat) :
    (source.successors node).map relocate = target.successors (relocate node) := by
  by_cases zero : node = 0 <;> simp [source, target, relocate, zero]

private theorem reorders (memory : Nat) (nodes : List Nat) :
    ((first.scheduler memory).reorder nodes).map relocate =
      (second.scheduler (transfer memory)).reorder (nodes.map relocate) := by
  by_cases even : memory % 2 = 0 <;>
    simp [first, second, transfer, even, Scheduler.breadthFirst,
      Scheduler.reverseBreadthFirst, List.map_reverse]

private theorem integrates (memory : Nat) (pending generated : List Nat) :
    ((first.scheduler memory).integrate pending generated).map relocate =
      (second.scheduler (transfer memory)).integrate
        (pending.map relocate) (generated.map relocate) := by
  by_cases even : memory % 2 = 0 <;>
    simp [first, second, transfer, even, Scheduler.breadthFirst, Scheduler.reverseBreadthFirst]

private theorem advances (memory node : Nat) (emission : Option Nat) (generated : List Nat) :
    transfer (first.advance memory node emission generated) =
      second.advance (transfer memory) (relocate node) emission (generated.map relocate) := by
  change (memory + 1, memory + 1 + 4) = (memory + 1, memory + 4 + 1)
  rfl

def point : Snapshot Nat Nat Nat := Snapshot.initial first [0]
def frames : List (Preparation.Capture Nat Nat) :=
  [Preparation.capture source 0, Preparation.capture source 2, Preparation.capture source 1]

private theorem observations (memory node : Nat) (emission : Option Nat)
    (generated : List Nat) :
    (Replay.observe memory node emission generated).mapNodes relocate =
      Replay.observe (transfer memory) (relocate node) emission (generated.map relocate) := by
  rfl

/-- Transport compares the actual two recording controllers at every fuel
and capacity. The target independently chooses its own selected occurrences
and updates its two-component continuation. -/
theorem relocated_recording_law (capacity : Option Nat) (fuel : Nat)
    (snapshot : Snapshot Nat Nat Nat) :
    (Snapshot.run source (controller first Replay.observe capacity) fuel
      (start snapshot capacity)).mapState relocate
        (transferMemory transfer (Preparation.Capture.mapNodes relocate)) =
      Snapshot.run target (controller second Replay.observe capacity) fuel
        (start (snapshot.mapState relocate transfer) capacity) := by
  rw [run_transport relocate transfer (Preparation.Capture.mapNodes relocate)
    source target first second Replay.observe Replay.observe emits successors reorders
      integrates advances observations, start_mapState]

theorem relocated_recording_erasure (capacity : Option Nat) (fuel : Nat)
    (snapshot : Snapshot Nat Nat Nat) :
    erase ((Snapshot.run source (controller first Replay.observe capacity) fuel
      (start snapshot capacity)).mapState relocate
        (transferMemory transfer (Preparation.Capture.mapNodes relocate))) =
      Snapshot.run target second fuel (snapshot.mapState relocate transfer) := by
  rw [erase_mapState, run_erasure, Snapshot.run_mapState relocate transfer source target
    first second emits successors reorders integrates advances]
  rfl

theorem relocation_retains_disabled_and_zero_capacity_status :
    (Snapshot.run target (controller second Replay.observe none) 3
      (start (point.mapState relocate transfer) none)).memory.2 = none ∧
    (Snapshot.run target (controller second Replay.observe (some 0)) 3
      (start (point.mapState relocate transfer) (some 0))).memory.2 =
        some ⟨[], 0, 3⟩ := by
  exact ⟨rfl, rfl⟩

theorem relocation_retains_prefix_and_omissions :
    (Snapshot.run target (controller second Replay.observe (some 1)) 3
      (start (point.mapState relocate transfer) (some 1))).memory.2 =
        some ⟨[Preparation.capture target (.word 10)], 0, 2⟩ ∧
    (Snapshot.run target (controller second Replay.observe (some 1)) 3
      (start (point.mapState relocate transfer) (some 1))).search =
        ⟨[⟨.word 12, 7⟩, ⟨.word 11, 7⟩], []⟩ := by
  exact ⟨rfl, rfl⟩

/-- Literal target operations satisfy the general translation law for every
source checkpoint and every supplied frame sequence, not just this fixture. -/
theorem relocated_replay_law (recorded : List (Preparation.Capture Nat Nat))
    (snapshot : Snapshot Nat Nat Nat) :
    Replay.run target second (recorded.map (Preparation.Capture.mapNodes relocate))
      (snapshot.mapState relocate transfer) =
      Replay.mapResult relocate transfer (Replay.run source first recorded snapshot) :=
  Replay.run_mapState relocate transfer source target first second emits successors reorders
    integrates advances relocate_injective recorded snapshot

theorem relocated_replay_preserves_occurrences_and_memory :
    Replay.run target second (frames.map (Preparation.Capture.mapNodes relocate))
      (point.mapState relocate transfer) =
      .ok ⟨⟨[⟨.word 12, 7⟩, ⟨.word 11, 7⟩], []⟩, (3, 7)⟩ := by
  rw [relocated_replay_law]
  rfl

theorem relocated_open_replay_preserves_complete_residual :
    Replay.run target second ((frames.take 2).map (Preparation.Capture.mapNodes relocate))
      (point.mapState relocate transfer) =
      .ok ⟨⟨[⟨.word 12, 7⟩], [.word 11]⟩, (2, 6)⟩ := by
  rw [relocated_replay_law]
  rfl

theorem relocated_wrong_order_keeps_checkpoint_and_suffix :
    let wrong := [Preparation.capture source 0, Preparation.capture source 1,
      Preparation.capture source 2]
    Replay.run target second (wrong.map (Preparation.Capture.mapNodes relocate))
      (point.mapState relocate transfer) =
      .error (⟨⟨[], [.word 11, .word 12]⟩, (1, 5)⟩,
        [Preparation.capture target (.word 11), Preparation.capture target (.word 12)]) := by
  dsimp only
  rw [relocated_replay_law]
  rfl

theorem relocated_actual_recorder_replays :
    ((Snapshot.run source (controller first Replay.observe (some 3)) 3
      (start point (some 3))).memory.2).bind
        (fun record => Replay.readout target second
          (record.map (Preparation.Capture.mapNodes relocate)) (point.mapState relocate transfer)) =
      some (.ok (Snapshot.run target second 3 (point.mapState relocate transfer))) :=
  Replay.recorded_replay_mapState relocate transfer source target first second emits successors
    reorders integrates advances relocate_injective 3 3 point (by decide)

theorem relocation_does_not_complete_a_truncated_record :
    ((Snapshot.run source (controller first Replay.observe (some 1)) 3
      (start point (some 1))).memory.2).bind
        (fun record => Replay.readout target second
          (record.map (Preparation.Capture.mapNodes relocate)) (point.mapState relocate transfer)) = none := by
  rfl

/-- Reflection is restricted to translated checkpoints. Arbitrary target
states may have behavior that the source authority does not authorize. -/
theorem target_behavior_outside_image_is_not_source_behavior :
    target.emit .external = some 99 ∧ ∀ node, source.emit node ≠ some 99 := by
  constructor
  · rfl
  · intro node
    simp [source]

def twinSource : BranchingSystem Bool Nat where
  emit _ := some 7
  successors _ := []

def collapsedTarget : BranchingSystem Nat Nat where
  emit _ := some 7
  successors _ := []

def twins : Controller Bool Nat Unit := Controller.fixed Scheduler.breadthFirst
def collapsed : Controller Nat Nat Unit := Controller.fixed Scheduler.breadthFirst
def collapse (_ : Bool) : Nat := 0
def twinPoint : Snapshot Bool Nat Unit := Snapshot.initial twins [false]

theorem collapsed_input_preserves_forward_steps (snapshot : Snapshot Bool Nat Unit) :
    (Snapshot.tick twinSource twins snapshot).mapState collapse id =
      Snapshot.tick collapsedTarget collapsed (snapshot.mapState collapse id) := by
  apply Snapshot.tick_mapState collapse id twinSource collapsedTarget twins collapsed
  · intro node; rfl
  · intro node; rfl
  · intro memory nodes; rfl
  · intro memory pending generated
    simp [twins, collapsed, Controller.fixed, Scheduler.breadthFirst, List.map_append]
  · intro memory node emission generated; rfl

/-- All forward local laws hold above, but the collapsed input accepts a
forged occurrence. This discriminates the injectivity premise of reflection. -/
theorem collapsed_input_accepts_a_refused_source_frame :
    let wrong := Preparation.capture twinSource true
    Replay.step? twinSource twins twinPoint wrong = none ∧
      Replay.step? collapsedTarget collapsed (twinPoint.mapState collapse id)
        (wrong.mapNodes collapse) = some ⟨⟨[⟨0, 7⟩], []⟩, ()⟩ := by
  exact ⟨rfl, rfl⟩

end Translation

def payloadGraph : CausalReceipt Nat := ⟨[1], [⟨1, []⟩]⟩
def payloadEntries : List (Nat × Option (CausalReceipt Nat)) :=
  [(10, some payloadGraph), (11, some payloadGraph)]
def payloadDecode (entry : Nat × Option (CausalReceipt Nat)) :
    Option (Nat × CausalReceipt Nat) := do
  let payload ← entry.2
  if payload.check [] then some (entry.1, payload) else none

theorem equal_graphs_keep_occurrences :
    Prefix.project? payloadDecode ((Prefix.initial 2).append payloadEntries) =
      some [(10, payloadGraph), (11, payloadGraph)] ∧
      (10 : Nat) ≠ 11 := by decide

theorem inner_refusal_is_not_complete :
    let events : List (Nat × Option (CausalReceipt Nat)) := [(10, some payloadGraph), (11, none)]
    let record := (Prefix.initial 2).append events
    record.complete? = some events ∧ Prefix.project? payloadDecode record = none ∧
      events.filterMap payloadDecode = [(10, payloadGraph)] := by decide

theorem outer_truncation_is_not_complete :
    Prefix.project? payloadDecode ((Prefix.initial 1).append payloadEntries) = none := by decide

/-- One retained entry can have arbitrarily large payload charge. -/
theorem item_bound_does_not_bound_payload (bound : Nat) :
    let record := (Prefix.initial 1 : Prefix Nat).append [bound + 1]
    record.items.length = 1 ∧ bound < (record.items.map id).sum := by
  exact ⟨rfl, Nat.lt_succ_self bound⟩

/-- Structural failure inside a retained graph also refuses the whole
projection. It does not become an absent answer occurrence. -/
theorem invalid_inner_graph_is_not_complete :
    let malformed : CausalReceipt Nat := ⟨[1], []⟩
    let events : List (Nat × Option (CausalReceipt Nat)) :=
      [(10, some payloadGraph), (11, some malformed)]
    let record := (Prefix.initial 2).append events
    record.complete? = some events ∧ Prefix.project? payloadDecode record = none := by decide

def partialGraph (node : TestNode) : Option (List Nat × CausalReceipt Nat) :=
  if node.trace = [0] then none else some (node.trace, payloadGraph)

/-- Refusing one inner graph leaves both equal-valued answer occurrences
and the original complete search unchanged. -/
theorem inner_refusal_preserves_complete_search :
    (execute (some 3) 3).search = (Snapshot.run system base 3 point).search ∧
      (execute (some 3) 3).search.events.map Emission.value = [(7, [0]), (7, [1])] ∧
      ((execute (some 3) 3).memory.2).bind (Prefix.project? partialGraph) = none := by
  exact ⟨rfl, rfl, rfl⟩

end Controls

#audit_current_standard_axioms
#audit_standard_axioms [Mettapedia.GSLT.Core.InferenceRecordingPrefix]

end Mettapedia.GSLT.Core.InferenceControl.Recording
