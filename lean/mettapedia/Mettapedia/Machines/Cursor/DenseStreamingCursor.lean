module

meta import MeTTailCore.Tools.ReprMatchers
public import Mettapedia.Machines.Cursor.StampedSnapshots

/-!
# Epoch-Gated Doubly-Linked FIFO Dense Streaming Cursor

Models an epoch-gated doubly-linked FIFO store with lasting monotonic occurrence
identifiers (`occId`) separated from physical storage tier/position
(`StorageClass` + `slotPos`), scalar-only readers (zero copied tail), O(1)
position-preserving and rewinding reader clones, and deferred epoch-gated
reclamation.

Each allocated occurrence transitions monotonically through four disjoint states:
1. `live`: `death = none`, present in `linked`, absent from `retired`.
2. `retiredQueued`: `death = some d` with `horizon < d`, present in both
   `linked` and `retired`.
3. `retiredPinned`: `death = some d` with `d ≤ horizon`, popped from `retired`
   but retained in `linked` solely because at least one active reader currently
   pins it (`r.cursor = some id`).
4. `unlinked`: `death = some d` with `d ≤ horizon`, absent from both `linked`
   and `retired`, and unpinned by every active reader.

Main theorems:
- Theorem 1 (`wellFormed_step`, `horizon_mono_step`, `occId_immutable_step`,
  `four_state_partition`): invariant preservation, horizon monotonicity,
  lasting `occId` immutability, and exact 4-state partition.
- Theorem 2 (`refines_execOp`, `every_schedule_refines_entry_snapshot`,
  `reader_delivered_eq_entry_snapshot`): lockstep stuttering simulation against
  an eager FIFO entry-snapshot reference across arbitrary interleavings
  including clones and rewinds.
- Theorem 3 (`live_remove_yielded_exact`: `drainAndRemove_exact`,
  `onceAndRemoveLoop_exact`): streaming drain-with-remove and repeated
  `once`-and-remove loops deliver the exact live FIFO stream with `0` dead
  skips, `0` tail copies, and total work `≤ 3 * numOps`.
- Theorem 4 (`local_potential_bound`, `amortized_work_bound`,
  `amortized_full_work_bound`, `no_dead_skips_when_at_horizon`,
  `single_reader_zero_skips_and_linear_cost`, `general_dead_skip_bound`):
  separated `StepWork` accounting (`lookupWork`, `reclaimWork`, `deadSkips`,
  `tailCopies`), potential-based `≤ 3 * m` amortized work bound, zero dead-slot
  skips at horizon without pinned dead nodes, and exact skip/dead-node bounds
  under arbitrary overlapping readers.
- Theorem 5 (`bucket_projection_exact`): predicate-restricted writes commute
  with predicate-filtered entry snapshots, preserving refinement and
  `≤ 3 * m_p` amortized work over matching entries only.
- Theorem 6 (`relocate_observational_invisibility`,
  `addSplit_preserves_packedDistinct`, `remove_packed_preserves_ordinary_copy`,
  `remove_ordinary_preserves_packed_copy`): physical placement / two-tier
  (`packed` vs `ordinary`) promote/demote invisibility and cross-tier duplicate
  preservation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.DenseStreamingCursor

open Mettapedia.Machines.Cursor

variable {Value : Type}

/-! ## Section 1: Core State, Physical Placement, Work Accounting, and 4-State Lifecycle -/

/-- Physical storage tier for two-tier split storage: at most one live copy of
a value resides in `packed`, while duplicate copies reside in `ordinary`. -/
inductive StorageClass where
  | packed
  | ordinary
derive_exposed_repr _root_.Mettapedia.Machines.Cursor.DenseStreamingCursor.StorageClass
deriving instance DecidableEq for _root_.Mettapedia.Machines.Cursor.DenseStreamingCursor.StorageClass

/-- Physical placement of an occurrence, completely separated from its lasting
logical `occId`. -/
structure PhysicalPlacement where
  storage : StorageClass
  slotPos : Nat
derive_exposed_repr _root_.Mettapedia.Machines.Cursor.DenseStreamingCursor.PhysicalPlacement
deriving instance DecidableEq for _root_.Mettapedia.Machines.Cursor.DenseStreamingCursor.PhysicalPlacement

/-- Separated work accounting:
- `lookupWork`: base mutable-store / cursor-inspection work
- `reclaimWork`: linked-chain unlink work
- `deadSkips`: dead-occurrence skip steps
- `tailCopies`: copied remainder entries (always `0` for scalar-only readers) -/
structure StepWork where
  lookupWork : Nat
  reclaimWork : Nat
  deadSkips : Nat
  tailCopies : Nat
derive_exposed_repr _root_.Mettapedia.Machines.Cursor.DenseStreamingCursor.StepWork
deriving instance DecidableEq for _root_.Mettapedia.Machines.Cursor.DenseStreamingCursor.StepWork

def StepWork.zero : StepWork := ⟨0, 0, 0, 0⟩

def StepWork.total (w : StepWork) : Nat :=
  w.lookupWork + w.reclaimWork + w.deadSkips + w.tailCopies

def StepWork.add (a b : StepWork) : StepWork :=
  ⟨a.lookupWork + b.lookupWork,
   a.reclaimWork + b.reclaimWork,
   a.deadSkips + b.deadSkips,
   a.tailCopies + b.tailCopies⟩

theorem StepWork.total_zero : StepWork.zero.total = 0 := rfl

theorem StepWork.total_add (a b : StepWork) :
    (a.add b).total = a.total + b.total := by
  simp only [StepWork.total, StepWork.add]; omega

/-- A dense cursor reader holds only three scalars: entry logical time,
allocation ceiling, and current linked-list occurrence cursor. Zero copied tail. -/
structure Reader where
  openTime : Nat
  ceiling : Nat
  cursor : Option Nat
derive_exposed_repr _root_.Mettapedia.Machines.Cursor.DenseStreamingCursor.Reader
deriving instance DecidableEq for _root_.Mettapedia.Machines.Cursor.DenseStreamingCursor.Reader

/-- State of the epoch-gated doubly-linked FIFO dense cursor system. -/
structure System (Value : Type) where
  clock : Nat
  nextId : Nat
  records : Nat → Option (StampedSnapshots.Row Value)
  placement : Nat → Option PhysicalPlacement
  linked : List Nat
  retired : List Nat
  readers : List (Nat × Reader)
  nextReader : Nat

/-- Logical timestamped store view shared with `StampedSnapshots`. -/
def System.toStamped (s : System Value) : StampedSnapshots.Store Value :=
  ⟨s.clock, s.nextId, s.records⟩

abbrev toStamped := @System.toStamped

/-- Empty initial system. -/
def empty : System Value :=
  ⟨0, 0, fun _ => none, fun _ => none, [], [], [], 0⟩

/-- Minimum of `clock` and all `r.openTime` for active readers in `readers`. -/
def horizonOf (clock : Nat) : List (Nat × Reader) → Nat
  | [] => clock
  | (_, r) :: rest => min r.openTime (horizonOf clock rest)

/-- Active reclamation horizon of a system. -/
def horizon (s : System Value) : Nat :=
  horizonOf s.clock s.readers

/-- Reader table helpers over association lists of `(rid, Reader)`. -/
def getReader (rs : List (Nat × Reader)) (rid : Nat) : Option Reader :=
  match rs with
  | [] => none
  | (k, r) :: rest => if k = rid then some r else getReader rest rid

def updateReader (rs : List (Nat × Reader)) (rid : Nat) (r' : Reader) : List (Nat × Reader) :=
  match rs with
  | [] => []
  | (k, r) :: rest => if k = rid then (k, r') :: rest else (k, r) :: updateReader rest rid r'

def eraseReader (rs : List (Nat × Reader)) (rid : Nat) : List (Nat × Reader) :=
  match rs with
  | [] => []
  | (k, r) :: rest => if k = rid then rest else (k, r) :: eraseReader rest rid

/-- Whether an active reader currently pins occurrence `id`. -/
def isPinned (readers : List (Nat × Reader)) (id : Nat) : Bool :=
  readers.any (fun entry => entry.2.cursor == some id)

/-- Propositional version of pinning. -/
def Pinned (s : System Value) (id : Nat) : Prop :=
  ∃ rid r, (rid, r) ∈ s.readers ∧ r.cursor = some id

/-- Whether `id` has a death timestamp `d ≤ h`. -/
def isDeadAtOrBefore (records : Nat → Option (StampedSnapshots.Row Value)) (h id : Nat) : Bool :=
  match records id with
  | some row =>
      match row.death with
      | some d => decide (d ≤ h)
      | none => false
  | none => false

/-- Whether `id` currently points to a live (`death = none`) record. -/
def isLiveRecord (records : Nat → Option (StampedSnapshots.Row Value)) (id : Nat) : Bool :=
  match records id with
  | some row => row.death.isNone
  | none => false

/-- Immediate successor of `id` in the strictly ascending `linked` chain. -/
def nextInLinked (linked : List Nat) (id : Nat) : Option Nat :=
  match linked with
  | [] => none
  | x :: xs => if x = id then xs.head? else nextInLinked xs id

/-- Immediate successor of `id` in `linked`, clamped to `< ceiling`. -/
def boundedNext (linked : List Nat) (id ceiling : Nat) : Option Nat :=
  match nextInLinked linked id with
  | none => none
  | some nxt => if nxt < ceiling then some nxt else none

/-- The 4 lifecycle states of an allocated occurrence. -/
inductive LifecycleState where
  | live
  | retiredQueued
  | retiredPinned
  | unlinked
derive_exposed_repr _root_.Mettapedia.Machines.Cursor.DenseStreamingCursor.LifecycleState
deriving instance DecidableEq for _root_.Mettapedia.Machines.Cursor.DenseStreamingCursor.LifecycleState

/-- State predicate for each of the 4 lifecycle states. -/
def InLifecycle (s : System Value) (id : Nat) : LifecycleState → Prop
  | .live =>
      (∃ row, s.records id = some row ∧ row.death = none) ∧
      id ∈ s.linked ∧ id ∉ s.retired
  | .retiredQueued =>
      (∃ row d, s.records id = some row ∧ row.death = some d ∧ horizon s < d) ∧
      id ∈ s.linked ∧ id ∈ s.retired
  | .retiredPinned =>
      (∃ row d, s.records id = some row ∧ row.death = some d ∧ d ≤ horizon s) ∧
      id ∈ s.linked ∧ id ∉ s.retired ∧ Pinned s id
  | .unlinked =>
      (∃ row d, s.records id = some row ∧ row.death = some d ∧ d ≤ horizon s) ∧
      id ∉ s.linked ∧ id ∉ s.retired ∧ ¬ Pinned s id

/-! ## Section 2: Operations and Separated Work Accounting -/

/-- Drain the prefix of `retired` whose `death ≤ h`, unlinking every popped
occurrence not pinned by an active reader.
Returns `(linked', retired', unlinkedCount, poppedCount)`. -/
def reclaimCore (records : Nat → Option (StampedSnapshots.Row Value))
    (readers : List (Nat × Reader)) (h : Nat)
    (linked retired : List Nat) : List Nat × List Nat × Nat × Nat :=
  match retired with
  | [] => (linked, [], 0, 0)
  | id :: rest =>
      if isDeadAtOrBefore records h id then
        if isPinned readers id then
          let r := reclaimCore records readers h linked rest
          (r.1, r.2.1, r.2.2.1, 1 + r.2.2.2)
        else
          let r := reclaimCore records readers h (linked.filter (· != id)) rest
          (r.1, r.2.1, 1 + r.2.2.1, 1 + r.2.2.2)
      else
        (linked, id :: rest, 0, 0)

/-- Reclamation returning `(linked', retired', unlinkedCount)`. -/
def reclaim (records : Nat → Option (StampedSnapshots.Row Value))
    (readers : List (Nat × Reader)) (h : Nat)
    (linked retired : List Nat) : List Nat × List Nat × Nat :=
  let (linked', retired', u, _) := reclaimCore records readers h linked retired
  (linked', retired', u)

/-- Result returned by a single machine operation. -/
inductive StepResult (Value : Type) where
  | added (id : Nat)
  | removed (changed : Bool)
  | opened (rid : Nat)
  | deliver (id : Nat) (value : Value)
  | skip
  | exhausted
  | closed
  | relocated (changed : Bool)
  | missing
derive_exposed_repr _root_.Mettapedia.Machines.Cursor.DenseStreamingCursor.StepResult
deriving instance DecidableEq for _root_.Mettapedia.Machines.Cursor.DenseStreamingCursor.StepResult

/-- Machine operations. -/
inductive Op (Value : Type) where
  | add (value : Value)
  | addPlaced (value : Value) (placement : PhysicalPlacement)
  | remove (id : Nat)
  | openReader
  | cloneReader (rid : Nat) (rewind : Bool)
  | stepReader (rid : Nat)
  | closeReader (rid : Nat)
  | relocate (id : Nat) (placement : PhysicalPlacement)
derive_exposed_repr _root_.Mettapedia.Machines.Cursor.DenseStreamingCursor.Op
deriving instance DecidableEq for _root_.Mettapedia.Machines.Cursor.DenseStreamingCursor.Op

/-- Append a new occurrence with lasting monotonic ID `s.nextId` and an explicit
physical placement. Work = `⟨1, 0, 0, 0⟩`. -/
def addPlaced (s : System Value) (v : Value) (pl : PhysicalPlacement) :
    Nat × System Value × StepWork :=
  let id := s.nextId
  let clock' := s.clock + 1
  let records' := Function.update s.records id (some ⟨v, clock', none⟩)
  let placement' := Function.update s.placement id (some pl)
  let s' : System Value :=
    { clock := clock'
      nextId := id + 1
      records := records'
      placement := placement'
      linked := s.linked ++ [id]
      retired := s.retired
      readers := s.readers
      nextReader := s.nextReader }
  (id, s', ⟨1, 0, 0, 0⟩)

/-- Append a new occurrence in ordinary storage at slot `s.nextId`. -/
def add (s : System Value) (v : Value) : Nat × System Value × StepWork :=
  addPlaced s v ⟨.ordinary, s.nextId⟩

/-- Stamp a live occurrence dead, enqueue it in `retired`, and run `reclaim`.
Work = `⟨1, unlinkedCount, 0, 0⟩`. -/
def remove (s : System Value) (id : Nat) : Bool × System Value × StepWork :=
  match s.records id with
  | none => (false, s, ⟨1, 0, 0, 0⟩)
  | some row =>
      match row.death with
      | some _ => (false, s, ⟨1, 0, 0, 0⟩)
      | none =>
          let clock' := s.clock + 1
          let records' := Function.update s.records id (some { row with death := some clock' })
          let retired1 := s.retired ++ [id]
          let h' := horizonOf clock' s.readers
          let (linked', retired', u) := reclaim records' s.readers h' s.linked retired1
          let s' : System Value :=
            { clock := clock'
              nextId := s.nextId
              records := records'
              placement := s.placement
              linked := linked'
              retired := retired'
              readers := s.readers
              nextReader := s.nextReader }
          (true, s', ⟨1, u, 0, 0⟩)

/-- Register a scalar-only reader at `(s.clock, s.nextId, s.linked.head?)`.
Zero copied tail; work = `⟨1, 0, 0, 0⟩`. -/
def openReader (s : System Value) : Nat × System Value × StepWork :=
  let rid := s.nextReader
  let r : Reader := ⟨s.clock, s.nextId, s.linked.head?⟩
  let s' : System Value :=
    { s with
      readers := (rid, r) :: s.readers
      nextReader := rid + 1 }
  (rid, s', ⟨1, 0, 0, 0⟩)

/-- Clone an active reader `rid` in O(1) (copying only the 3 scalars, zero tail
copies). When `rewind = false`, keeps `rid`'s current cursor position; when
`rewind = true`, rewinds to the start of `rid`'s entry snapshot (`s.linked.head?`). -/
def cloneReader (s : System Value) (rid : Nat) (rewind : Bool) :
    StepResult Value × System Value × StepWork :=
  match getReader s.readers rid with
  | none => (.missing, s, ⟨1, 0, 0, 0⟩)
  | some r =>
      let newRid := s.nextReader
      let r' : Reader := if rewind then { r with cursor := s.linked.head? } else r
      let s' : System Value :=
        { s with
          readers := (newRid, r') :: s.readers
          nextReader := newRid + 1 }
      (.opened newRid, s', ⟨1, 0, 0, 0⟩)

/-- Advance reader `rid` by one linked node, immediately self-unlinking its
departed cursor if dead at or before `horizon` and no remaining reader pins it.
Separates lookup work, reclaim work, and dead skips cleanly. -/
def stepReader (s : System Value) (rid : Nat) : StepResult Value × System Value × StepWork :=
  match getReader s.readers rid with
  | none => (.missing, s, ⟨1, 0, 0, 0⟩)
  | some r =>
      match r.cursor with
      | none => (.exhausted, s, ⟨1, 0, 0, 0⟩)
      | some id =>
          let h := horizon s
          if r.ceiling ≤ id then
            let readers' := updateReader s.readers rid { r with cursor := none }
            let (linked', u) :=
              if decide (id ∈ s.linked) && isDeadAtOrBefore s.records h id && !isPinned readers' id then
                (s.linked.filter (· != id), 1)
              else
                (s.linked, 0)
            (.exhausted, { s with linked := linked', readers := readers' }, ⟨1, u, 0, 0⟩)
          else
            let nextCur := boundedNext s.linked id r.ceiling
            let readers' := updateReader s.readers rid { r with cursor := nextCur }
            let (linked', u) :=
              if decide (id ∈ s.linked) && isDeadAtOrBefore s.records h id && !isPinned readers' id then
                (s.linked.filter (· != id), 1)
              else
                (s.linked, 0)
            match StampedSnapshots.atTime s.toStamped r.openTime id with
            | some (occ, val) =>
                (.deliver occ val, { s with linked := linked', readers := readers' }, ⟨1, u, 0, 0⟩)
            | none =>
                (.skip, { s with linked := linked', readers := readers' }, ⟨0, u, 1, 0⟩)

/-- Close reader `rid`, reclaim newly eligible retired nodes under the new
horizon, and self-unlink `r.cursor` if it was previously pinned and now unpinned.
Work = `⟨1, unlinkedCount, 0, 0⟩`. -/
def closeReader (s : System Value) (rid : Nat) : StepResult Value × System Value × StepWork :=
  match getReader s.readers rid with
  | none => (.missing, s, ⟨1, 0, 0, 0⟩)
  | some r =>
      let readers' := eraseReader s.readers rid
      let h' := horizonOf s.clock readers'
      let (linked1, retired1, u1) := reclaim s.records readers' h' s.linked s.retired
      let (linked2, u2) :=
        match r.cursor with
        | none => (linked1, 0)
        | some cid =>
            if decide (cid ∈ linked1) && isDeadAtOrBefore s.records h' cid && !isPinned readers' cid then
              (linked1.filter (· != cid), 1)
            else
              (linked1, 0)
      (.closed, { s with linked := linked2, retired := retired1, readers := readers' },
        ⟨1, u1 + u2, 0, 0⟩)

/-- Relocate an allocated occurrence to a new physical tier/slot without
changing its lasting `occId`, stamps, value, or FIFO position. -/
def relocate (s : System Value) (id : Nat) (pl : PhysicalPlacement) :
    Bool × System Value × StepWork :=
  match s.records id with
  | none => (false, s, ⟨1, 0, 0, 0⟩)
  | some _ =>
      (true, { s with placement := Function.update s.placement id (some pl) }, ⟨1, 0, 0, 0⟩)

/-- Promote occurrence `id` into the `packed` tier at `newSlot`. -/
def promote (s : System Value) (id newSlot : Nat) : Bool × System Value × StepWork :=
  relocate s id ⟨.packed, newSlot⟩

/-- Demote occurrence `id` into the `ordinary` tier at `newSlot`. -/
def demote (s : System Value) (id newSlot : Nat) : Bool × System Value × StepWork :=
  relocate s id ⟨.ordinary, newSlot⟩

/-- Execute one operation, returning `(result, nextState, stepWork)`. -/
def execOp (s : System Value) : Op Value → StepResult Value × System Value × StepWork
  | .add v =>
      let (id, s', w) := add s v
      (.added id, s', w)
  | .addPlaced v pl =>
      let (id, s', w) := addPlaced s v pl
      (.added id, s', w)
  | .remove id =>
      let (changed, s', w) := remove s id
      (.removed changed, s', w)
  | .openReader =>
      let (rid, s', w) := openReader s
      (.opened rid, s', w)
  | .cloneReader rid rewind => cloneReader s rid rewind
  | .stepReader rid => stepReader s rid
  | .closeReader rid => closeReader s rid
  | .relocate id pl =>
      let (changed, s', w) := relocate s id pl
      (.relocated changed, s', w)

/-- Extended step cost additionally charging every popped retired-queue entry
(even if retained as `retiredPinned`). -/
def fullStepCost (s : System Value) : Op Value → Nat
  | .add _ | .addPlaced _ _ | .openReader | .cloneReader _ _ | .relocate _ _ => 1
  | .remove id =>
      match s.records id with
      | some row =>
          match row.death with
          | none =>
              let clock' := s.clock + 1
              let records' := Function.update s.records id (some { row with death := some clock' })
              let h' := horizonOf clock' s.readers
              let (_, _, u, p) := reclaimCore records' s.readers h' s.linked (s.retired ++ [id])
              1 + u + p
          | some _ => 1
      | none => 1
  | .stepReader rid => (stepReader s rid).2.2.total
  | .closeReader rid =>
      match getReader s.readers rid with
      | none => 1
      | some r =>
          let readers' := eraseReader s.readers rid
          let h' := horizonOf s.clock readers'
          let (linked1, _, u1, p1) := reclaimCore s.records readers' h' s.linked s.retired
          let u2 :=
            match r.cursor with
            | none => 0
            | some cid =>
                if decide (cid ∈ linked1) && isDeadAtOrBefore s.records h' cid && !isPinned readers' cid then
                  1
                else
                  0
          1 + (u1 + u2) + p1

/-- Execute a finite schedule of operations, accumulating results and separated `StepWork`. -/
def runOps (s : System Value) : List (Op Value) → System Value × List (StepResult Value) × StepWork
  | [] => (s, [], StepWork.zero)
  | op :: ops =>
      let r1 := execOp s op
      let r2 := runOps r1.2.1 ops
      (r2.1, r1.1 :: r2.2.1, r1.2.2.add r2.2.2)

/-- Total full cost (charging base op + every unlink + every retired pop) across a schedule. -/
def runFullCost (s : System Value) : List (Op Value) → Nat
  | [] => 0
  | op :: ops =>
      fullStepCost s op + runFullCost (execOp s op).2.1 ops

/-- Whether a step result is `.skip` (computable without `DecidableEq Value`). -/
def StepResult.isSkip : StepResult Value → Bool
  | .skip => true
  | _ => false

theorem StepResult.isSkip_eq_true_iff (r : StepResult Value) :
    r.isSkip = true ↔ r = .skip := by
  cases r <;> simp [StepResult.isSkip]

/-- Every single operation performs zero tail copies. -/
theorem tailCopies_execOp (s : System Value) (op : Op Value) :
    (execOp s op).2.2.tailCopies = 0 := by
  cases op with
  | add _ | addPlaced _ _ | openReader => rfl
  | remove id =>
      cases h : s.records id with
      | none => simp [execOp, remove, h]
      | some row =>
          cases hd : row.death with
          | none => simp [execOp, remove, h, hd]
          | some _ => simp [execOp, remove, h, hd]
  | cloneReader rid rewind =>
      cases h : getReader s.readers rid <;> simp [execOp, cloneReader, h]
  | stepReader rid =>
      cases h : getReader s.readers rid with
      | none => simp [execOp, stepReader, h]
      | some r =>
          cases hc : r.cursor with
          | none => simp [execOp, stepReader, h, hc]
          | some id =>
              by_cases hge : r.ceiling ≤ id
              · simp [execOp, stepReader, h, hc, hge]
              · cases hat : StampedSnapshots.atTime s.toStamped r.openTime id <;>
                  simp [execOp, stepReader, h, hc, hge, hat]
  | closeReader rid =>
      cases h : getReader s.readers rid <;> simp [execOp, closeReader, h]
  | relocate id pl =>
      cases h : s.records id <;> simp [execOp, relocate, h]

/-- Across EVERY schedule, `tailCopies = 0`. -/
theorem tailCopies_runOps (s : System Value) (ops : List (Op Value)) :
    (runOps s ops).2.2.tailCopies = 0 := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
      simp only [runOps, StepWork.add, tailCopies_execOp, ih]

/-- Every `.skip` step increments `deadSkips` by 1 and every non-skip step by 0. -/
theorem deadSkips_execOp (s : System Value) (op : Op Value) :
    (execOp s op).2.2.deadSkips = (if (execOp s op).1.isSkip then 1 else 0) := by
  cases op with
  | add _ | addPlaced _ _ | openReader => rfl
  | remove id =>
      cases h : s.records id with
      | none => simp [execOp, remove, h, StepResult.isSkip]
      | some row =>
          cases hd : row.death with
          | none => simp [execOp, remove, h, hd, StepResult.isSkip]
          | some _ => simp [execOp, remove, h, hd, StepResult.isSkip]
  | cloneReader rid rewind =>
      cases h : getReader s.readers rid <;> simp [execOp, cloneReader, h, StepResult.isSkip]
  | stepReader rid =>
      cases h : getReader s.readers rid with
      | none => simp [execOp, stepReader, h, StepResult.isSkip]
      | some r =>
          cases hc : r.cursor with
          | none => simp [execOp, stepReader, h, hc, StepResult.isSkip]
          | some id =>
              by_cases hge : r.ceiling ≤ id
              · simp [execOp, stepReader, h, hc, hge, StepResult.isSkip]
              · cases hat : StampedSnapshots.atTime s.toStamped r.openTime id <;>
                  simp [execOp, stepReader, h, hc, hge, hat, StepResult.isSkip]
  | closeReader rid =>
      cases h : getReader s.readers rid <;> simp [execOp, closeReader, h, StepResult.isSkip]
  | relocate id pl =>
      cases h : s.records id <;> simp [execOp, relocate, h, StepResult.isSkip]

/-! ## Section 3: Basic Structural Lemmas (Horizon, Readers, Lists, Linked) -/

theorem horizonOf_le_clock (c : Nat) (rs : List (Nat × Reader)) :
    horizonOf c rs ≤ c := by
  induction rs with
  | nil => exact le_rfl
  | cons e rest ih =>
      rcases e with ⟨_, r⟩
      exact (Nat.min_le_right _ _).trans ih

theorem horizonOf_le_mem (c : Nat) (rs : List (Nat × Reader))
    {e : Nat × Reader} (he : e ∈ rs) :
    horizonOf c rs ≤ e.2.openTime := by
  induction rs with
  | nil => cases he
  | cons hd rest ih =>
      rcases hd with ⟨k, r⟩
      simp only [List.mem_cons] at he
      rcases he with rfl | hmem
      · exact Nat.min_le_left _ _
      · exact (Nat.min_le_right _ _).trans (ih hmem)

theorem le_horizonOf {n c : Nat} {rs : List (Nat × Reader)}
    (hc : n ≤ c) (hrs : ∀ e ∈ rs, n ≤ e.2.openTime) :
    n ≤ horizonOf c rs := by
  induction rs with
  | nil => exact hc
  | cons hd rest ih =>
      rcases hd with ⟨k, r⟩
      exact Nat.le_min.mpr
        ⟨hrs (k, r) (List.mem_cons_self ..),
         ih (fun e he => hrs e (List.mem_cons_of_mem _ he))⟩

theorem horizonOf_mono {c₁ c₂ : Nat} {rs₁ rs₂ : List (Nat × Reader)}
    (hc : c₁ ≤ c₂) (hsub : ∀ e ∈ rs₂, ∃ e' ∈ rs₁, e'.2.openTime ≤ e.2.openTime) :
    horizonOf c₁ rs₁ ≤ horizonOf c₂ rs₂ := by
  apply le_horizonOf ((horizonOf_le_clock c₁ rs₁).trans hc)
  intro e he
  rcases hsub e he with ⟨e', he', hle⟩
  exact (horizonOf_le_mem c₁ rs₁ he').trans hle

theorem horizonOf_cons_eq_of_le (c : Nat) (rid : Nat) (r : Reader)
    (rs : List (Nat × Reader)) (hge : horizonOf c rs ≤ r.openTime) :
    horizonOf c ((rid, r) :: rs) = horizonOf c rs := by
  simp only [horizonOf]
  exact Nat.min_eq_right hge

theorem horizonOf_singleton (c rid : Nat) (r : Reader) (hr : r.openTime ≤ c) :
    horizonOf c [(rid, r)] = r.openTime := by
  simp only [horizonOf]
  exact Nat.min_eq_left hr

theorem horizon_le_clock (s : System Value) : horizon s ≤ s.clock :=
  horizonOf_le_clock s.clock s.readers

theorem horizon_le_openTime (s : System Value) {e : Nat × Reader} (he : e ∈ s.readers) :
    horizon s ≤ e.2.openTime :=
  horizonOf_le_mem s.clock s.readers he

theorem getReader_mem {rs : List (Nat × Reader)} {rid : Nat} {r : Reader}
    (h : getReader rs rid = some r) : (rid, r) ∈ rs := by
  induction rs with
  | nil => simp [getReader] at h
  | cons hd rest ih =>
      rcases hd with ⟨k, r₀⟩
      simp only [getReader] at h
      split at h
      · rename_i heq
        subst heq
        injection h with hr
        subst hr
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)

theorem getReader_of_mem {rs : List (Nat × Reader)} (hnodup : (rs.map Prod.fst).Nodup)
    {rid : Nat} {r : Reader} (hmem : (rid, r) ∈ rs) :
    getReader rs rid = some r := by
  induction rs with
  | nil => cases hmem
  | cons hd rest ih =>
      rcases hd with ⟨k, r₀⟩
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hknot, hrest⟩
      simp only [List.mem_cons] at hmem
      simp only [getReader]
      rcases hmem with hhead | htail
      · injection hhead with hk hr
        subst hk; subst hr
        simp
      · have hne : k ≠ rid := by
          intro heq
          subst heq
          exact hknot (List.mem_map.mpr ⟨(k, r), htail, rfl⟩)
        simp [hne, ih hrest htail]

theorem map_fst_updateReader (rs : List (Nat × Reader)) (rid : Nat) (r' : Reader) :
    (updateReader rs rid r').map Prod.fst = rs.map Prod.fst := by
  induction rs with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨k, r₀⟩
      simp only [updateReader]
      split <;> simp [ih]

theorem mem_updateReader_iff {rs : List (Nat × Reader)} (hnodup : (rs.map Prod.fst).Nodup)
    {rid : Nat} {r' : Reader} {k : Nat} {v : Reader} :
    (k, v) ∈ updateReader rs rid r' ↔
      (k ≠ rid ∧ (k, v) ∈ rs) ∨ (k = rid ∧ v = r' ∧ ∃ old, (rid, old) ∈ rs) := by
  induction rs with
  | nil => simp [updateReader]
  | cons hd rest ih =>
      rcases hd with ⟨k₀, r₀⟩
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hknot, hrest⟩
      simp only [updateReader]
      by_cases hkr : k₀ = rid
      · subst hkr
        simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro (⟨rfl, rfl⟩ | hmem)
          · exact Or.inr ⟨rfl, rfl, r₀, Or.inl ⟨trivial, rfl⟩⟩
          · have hne : k ≠ k₀ := by
              intro heq; subst heq
              exact hknot (List.mem_map.mpr ⟨(k, v), hmem, rfl⟩)
            exact Or.inl ⟨hne, Or.inr hmem⟩
        · rintro (⟨hne, ⟨rfl, rfl⟩ | hmem⟩ | ⟨rfl, rfl, _⟩)
          · exact absurd rfl hne
          · exact Or.inr hmem
          · exact Or.inl ⟨rfl, rfl⟩
      · simp only [hkr, ↓reduceIte, List.mem_cons, Prod.mk.injEq, ih hrest]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨hne, hmem⟩ | ⟨rfl, rfl, old, hold⟩)
          · exact Or.inl ⟨hkr, Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨hne, Or.inr hmem⟩
          · exact Or.inr ⟨rfl, rfl, old, Or.inr hold⟩
        · rintro (⟨hne, ⟨rfl, rfl⟩ | hmem⟩ | ⟨rfl, rfl, old, ⟨hk', _⟩ | hold⟩)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨hne, hmem⟩)
          · exact absurd hk'.symm hkr
          · exact Or.inr (Or.inr ⟨rfl, rfl, old, hold⟩)

theorem horizonOf_updateReader (c : Nat) (rs : List (Nat × Reader)) (rid : Nat) (r' : Reader)
    (hsame : ∀ old, getReader rs rid = some old → r'.openTime = old.openTime) :
    horizonOf c (updateReader rs rid r') = horizonOf c rs := by
  induction rs with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨k, r₀⟩
      simp only [updateReader, horizonOf]
      by_cases h : k = rid
      · subst h
        have hget : getReader ((k, r₀) :: rest) k = some r₀ := by simp [getReader]
        simp only [↓reduceIte, horizonOf, hsame r₀ hget]
      · simp only [h, ↓reduceIte, horizonOf]
        rw [ih]
        intro old hold
        apply hsame old
        simp [getReader, h, hold]

theorem mem_eraseReader_iff {rs : List (Nat × Reader)} (hnodup : (rs.map Prod.fst).Nodup)
    {rid k : Nat} {v : Reader} :
    (k, v) ∈ eraseReader rs rid ↔ (k, v) ∈ rs ∧ k ≠ rid := by
  induction rs with
  | nil => simp [eraseReader]
  | cons hd rest ih =>
      rcases hd with ⟨k₀, r₀⟩
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hknot, hrest⟩
      simp only [eraseReader]
      by_cases h : k₀ = rid
      · subst h
        simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq]
        constructor
        · intro hmem
          have hne : k ≠ k₀ := by
            intro heq; subst heq
            exact hknot (List.mem_map.mpr ⟨(k, v), hmem, rfl⟩)
          exact ⟨Or.inr hmem, hne⟩
        · rintro ⟨⟨rfl, rfl⟩ | hmem, hne⟩
          · exact absurd rfl hne
          · exact hmem
      · simp only [h, ↓reduceIte, List.mem_cons, Prod.mk.injEq, ih hrest]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨hmem, hne⟩)
          · exact ⟨Or.inl ⟨rfl, rfl⟩, h⟩
          · exact ⟨Or.inr hmem, hne⟩
        · rintro ⟨⟨rfl, rfl⟩ | hmem, hne⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨hmem, hne⟩

theorem map_fst_eraseReader_sublist (rs : List (Nat × Reader)) (rid : Nat) :
    ((eraseReader rs rid).map Prod.fst).Sublist (rs.map Prod.fst) := by
  induction rs with
  | nil => exact List.Sublist.slnil
  | cons hd rest ih =>
      rcases hd with ⟨k, r₀⟩
      simp only [eraseReader]
      split
      · exact List.Sublist.cons _ (List.Sublist.refl _)
      · exact List.Sublist.cons_cons _ ih

theorem nodup_eraseReader {rs : List (Nat × Reader)} (hnodup : (rs.map Prod.fst).Nodup)
    (rid : Nat) : ((eraseReader rs rid).map Prod.fst).Nodup :=
  hnodup.sublist (map_fst_eraseReader_sublist rs rid)

theorem horizonOf_le_eraseReader (c : Nat) {rs : List (Nat × Reader)}
    (hnodup : (rs.map Prod.fst).Nodup) (rid : Nat) :
    horizonOf c rs ≤ horizonOf c (eraseReader rs rid) := by
  apply horizonOf_mono le_rfl
  intro e he
  rcases e with ⟨k, v⟩
  exact ⟨(k, v), ((mem_eraseReader_iff hnodup).mp he).1, le_rfl⟩

theorem isPinned_eq_true_iff (rs : List (Nat × Reader)) (id : Nat) :
    isPinned rs id = true ↔ ∃ rid r, (rid, r) ∈ rs ∧ r.cursor = some id := by
  simp only [isPinned, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨rid, r⟩, hmem, hcur⟩
    exact ⟨rid, r, hmem, hcur⟩
  · rintro ⟨rid, r, hmem, hcur⟩
    exact ⟨(rid, r), hmem, hcur⟩

theorem isDeadAtOrBefore_eq_true_iff
    (records : Nat → Option (StampedSnapshots.Row Value)) (h id : Nat) :
    isDeadAtOrBefore records h id = true ↔
      ∃ row d, records id = some row ∧ row.death = some d ∧ d ≤ h := by
  unfold isDeadAtOrBefore
  cases hrec : records id with
  | none => simp
  | some row =>
      cases hd : row.death with
      | none =>
          simp only [hd]
          constructor
          · intro hfalse; cases hfalse
          · rintro ⟨r', d', hr', hd', _⟩
            injection hr' with hr'; subst hr'; rw [hd] at hd'; cases hd'
      | some d =>
          simp only [hd]
          constructor
          · intro hle
            exact ⟨row, d, rfl, hd, of_decide_eq_true hle⟩
          · rintro ⟨r', d', hr', hd', hle⟩
            injection hr' with hr'; subst hr'
            rw [hd] at hd'; injection hd' with hd'; subst hd'
            exact decide_eq_true hle

theorem pairwise_lt_eq_of_mem_iff {l₁ l₂ : List Nat}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => rfl
      | cons y ys =>
          exfalso
          have := (hmem y).mpr (List.mem_cons_self ..)
          cases this
  | cons x xs ih =>
      cases l₂ with
      | nil =>
          exfalso
          have := (hmem x).mp (List.mem_cons_self ..)
          cases this
      | cons y ys =>
          rw [List.pairwise_cons] at h₁ h₂
          have hx_in : x ∈ y :: ys := (hmem x).mp (List.mem_cons_self ..)
          have hy_in : y ∈ x :: xs := (hmem y).mpr (List.mem_cons_self ..)
          have hxy : x = y := by
            rcases List.mem_cons.mp hx_in with rfl | hx_ys
            · rfl
            · rcases List.mem_cons.mp hy_in with rfl | hy_xs
              · rfl
              · have h1 := h₁.1 y hy_xs
                have h2 := h₂.1 x hx_ys
                omega
          subst hxy
          congr 1
          apply ih h₁.2 h₂.2
          intro z
          constructor
          · intro hz
            have hne : x ≠ z := Nat.ne_of_lt (h₁.1 z hz)
            have hz' := (hmem z).mp (List.mem_cons_of_mem _ hz)
            rcases List.mem_cons.mp hz' with rfl | hzy
            · exact absurd rfl hne
            · exact hzy
          · intro hz
            have hne : x ≠ z := Nat.ne_of_lt (h₂.1 z hz)
            have hz' := (hmem z).mpr (List.mem_cons_of_mem _ hz)
            rcases List.mem_cons.mp hz' with rfl | hzx
            · exact absurd rfl hne
            · exact hzx

theorem filterMap_eq_filter_filterMap {α β : Type} (l : List α) (f : α → Option β) :
    l.filterMap f = (l.filter (fun x => (f x).isSome)).filterMap f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      cases hfx : f x with
      | none => simp [hfx, ih]
      | some v => simp [hfx, ih]

theorem filterMap_eq_of_pairwise_lt {β : Type} {l₁ l₂ : List Nat}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (f : Nat → Option β)
    (hsub : ∀ x ∈ l₁, x ∈ l₂)
    (hcomp : ∀ x ∈ l₂, (f x).isSome → x ∈ l₁) :
    l₁.filterMap f = l₂.filterMap f := by
  rw [filterMap_eq_filter_filterMap l₁ f, filterMap_eq_filter_filterMap l₂ f]
  congr 1
  apply pairwise_lt_eq_of_mem_iff (h₁.filter _) (h₂.filter _)
  intro x
  simp only [List.mem_filter]
  constructor
  · rintro ⟨hx, hsome⟩
    exact ⟨hsub x hx, hsome⟩
  · rintro ⟨hx, hsome⟩
    exact ⟨hcomp x hx hsome, hsome⟩

private theorem mem_of_nextInLinked_some {l : List Nat} {id nxt : Nat}
    (h : nextInLinked l id = some nxt) : id ∈ l := by
  induction l with
  | nil => simp [nextInLinked] at h
  | cons c cs ih =>
      simp only [nextInLinked] at h
      split at h
      · rename_i hc; subst hc; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)

theorem nextInLinked_spec {l : List Nat} (hsort : l.Pairwise (· < ·)) {id : Nat} :
    (∀ nxt, nextInLinked l id = some nxt →
      nxt ∈ l ∧ id < nxt ∧ ∀ x ∈ l, id < x → nxt ≤ x) ∧
    (id ∈ l → nextInLinked l id = none → ∀ x ∈ l, ¬ (id < x)) := by
  induction l with
  | nil =>
      constructor
      · intro nxt h; simp [nextInLinked] at h
      · intro hmem; cases hmem
  | cons a xs ih =>
      rw [List.pairwise_cons] at hsort
      rcases hsort with ⟨ha_lt, hxs_sort⟩
      rcases ih hxs_sort with ⟨ih_some, ih_none⟩
      constructor
      · intro nxt h
        simp only [nextInLinked] at h
        by_cases hEq : a = id
        · subst hEq
          simp only [↓reduceIte] at h
          cases xs with
          | nil => simp at h
          | cons b ys =>
              simp only [List.head?_cons, Option.some.injEq] at h
              subst h
              rw [List.pairwise_cons] at hxs_sort
              refine ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..),
                      ha_lt b (List.mem_cons_self ..), ?_⟩
              intro x hx hax
              rcases List.mem_cons.mp hx with rfl | hx'
              · omega
              · rcases List.mem_cons.mp hx' with rfl | hxy
                · exact le_rfl
                · exact Nat.le_of_lt (hxs_sort.1 x hxy)
        · simp only [hEq, ↓reduceIte] at h
          rcases ih_some nxt h with ⟨hnxt_xs, hid_lt, hmin⟩
          refine ⟨List.mem_cons_of_mem _ hnxt_xs, hid_lt, ?_⟩
          intro x hx hidx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exfalso
            have := ha_lt id (mem_of_nextInLinked_some h)
            omega
          · exact hmin x hx' hidx
      · intro hmem hnone x hx hidx
        simp only [nextInLinked] at hnone
        by_cases hEq : a = id
        · subst hEq
          simp only [↓reduceIte] at hnone
          cases xs with
          | nil =>
              rcases List.mem_cons.mp hx with rfl | hnil
              · omega
              · cases hnil
          | cons b ys => simp at hnone
        · simp only [hEq, ↓reduceIte] at hnone
          have hid_xs : id ∈ xs := by
            rcases List.mem_cons.mp hmem with rfl | hxs
            · exact absurd rfl hEq
            · exact hxs
          rcases List.mem_cons.mp hx with rfl | hx'
          · have := ha_lt id hid_xs
            omega
          · exact ih_none hid_xs hnone x hx' hidx

theorem boundedNext_mem {l : List Nat} (hsort : l.Pairwise (· < ·)) {id ceiling nxt : Nat}
    (h : boundedNext l id ceiling = some nxt) : nxt ∈ l ∧ id < nxt ∧ nxt < ceiling := by
  unfold boundedNext at h
  cases hn : nextInLinked l id with
  | none => simp [hn] at h
  | some y =>
      simp only [hn] at h
      by_cases hlt : y < ceiling
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
        subst h
        rcases (nextInLinked_spec hsort).1 y hn with ⟨hmem, hid, _⟩
        exact ⟨hmem, hid, hlt⟩
      · simp [hlt] at h

/-! ## Section 4: `WellFormed` Invariant and Theorem 1 -/

/-- Complete structural and semantic invariant for `System Value`. -/
structure WellFormed (s : System Value) : Prop where
  linked_sorted : s.linked.Pairwise (· < ·)
  linked_lt_next : ∀ id ∈ s.linked, id < s.nextId
  retired_nodup : s.retired.Nodup
  retired_subset_linked : ∀ id ∈ s.retired, id ∈ s.linked
  retired_death_gt_horizon : ∀ id ∈ s.retired,
    ∃ row d, s.records id = some row ∧ row.death = some d ∧ horizon s < d
  retired_death_sorted : s.retired.Pairwise (fun a b =>
    ∃ ra da rb db, s.records a = some ra ∧ ra.death = some da ∧
      s.records b = some rb ∧ rb.death = some db ∧ da < db)
  complete_live : ∀ id row, s.records id = some row → row.death = none → id ∈ s.linked
  complete_post_horizon : ∀ id row d, s.records id = some row → row.death = some d →
    horizon s < d → id ∈ s.retired
  linked_tight : ∀ id ∈ s.linked,
    (∃ row, s.records id = some row ∧ row.death = none) ∨
    (id ∈ s.retired) ∨
    (∃ row d, s.records id = some row ∧ row.death = some d ∧ d ≤ horizon s ∧ Pinned s id)
  readers_nodup : (s.readers.map Prod.fst).Nodup
  readers_id_lt : ∀ e ∈ s.readers, e.1 < s.nextReader
  readers_admissible : ∀ e ∈ s.readers,
    e.2.openTime ≤ s.clock ∧ e.2.ceiling ≤ s.nextId
  readers_cursor_linked : ∀ e ∈ s.readers, ∀ id,
    e.2.cursor = some id → id ∈ s.linked
  readers_born_le : ∀ e ∈ s.readers, ∀ id < e.2.ceiling, ∀ row,
    s.records id = some row → row.born ≤ e.2.openTime
  records_dom : ∀ id, (s.records id).isSome ↔ id < s.nextId
  placement_dom : ∀ id, (s.placement id).isSome ↔ id < s.nextId
  records_stamps : ∀ id row, s.records id = some row →
    row.born ≤ s.clock ∧ (∀ d, row.death = some d → row.born < d ∧ d ≤ s.clock)
  records_born_mono : ∀ id₁ id₂ r₁ r₂,
    id₁ < id₂ → s.records id₁ = some r₁ → s.records id₂ = some r₂ → r₁.born < r₂.born

/-- Every allocated occurrence in a well-formed state is in exactly one of the
four lifecycle states. -/
theorem four_state_partition {s : System Value} (wf : WellFormed s)
    {id : Nat} (hid : id < s.nextId) :
    ∃! st : LifecycleState, InLifecycle s id st := by
  have hsome : (s.records id).isSome := (wf.records_dom id).mpr hid
  cases hrec : s.records id with
  | none => simp [hrec] at hsome
  | some row =>
      cases hd : row.death with
      | none =>
          have hlink : id ∈ s.linked := wf.complete_live id row hrec hd
          have hnret : id ∉ s.retired := by
            intro hret
            rcases wf.retired_death_gt_horizon id hret with ⟨r', d', hr', hd', _⟩
            rw [hrec] at hr'; injection hr' with hr'; subst hr'; rw [hd] at hd'; cases hd'
          refine ⟨.live, ⟨⟨row, hrec, hd⟩, hlink, hnret⟩, ?_⟩
          intro st hst
          cases st with
          | live => rfl
          | retiredQueued | retiredPinned | unlinked =>
              rcases hst.1 with ⟨r', d', hr', hd', _⟩
              rw [hrec] at hr'; injection hr' with hr'; subst hr'; rw [hd] at hd'; cases hd'
      | some d =>
          by_cases hgt : horizon s < d
          · have hret : id ∈ s.retired := wf.complete_post_horizon id row d hrec hd hgt
            have hlink : id ∈ s.linked := wf.retired_subset_linked id hret
            refine ⟨.retiredQueued, ⟨⟨row, d, hrec, hd, hgt⟩, hlink, hret⟩, ?_⟩
            intro st hst
            cases st with
            | retiredQueued => rfl
            | live =>
                rcases hst.1 with ⟨r', hr', hd'⟩
                rw [hrec] at hr'; injection hr' with hr'; subst hr'; rw [hd] at hd'; cases hd'
            | retiredPinned | unlinked =>
                exact absurd hret hst.2.2.1
          · have hle : d ≤ horizon s := Nat.le_of_not_lt hgt
            have hnret : id ∉ s.retired := by
              intro hret
              rcases wf.retired_death_gt_horizon id hret with ⟨r', d', hr', hd', hlt'⟩
              rw [hrec] at hr'; injection hr' with hr'; subst hr'
              rw [hd] at hd'; injection hd' with hd'; subst hd'; omega
            by_cases hlink : id ∈ s.linked
            · have hpin : Pinned s id := by
                rcases wf.linked_tight id hlink with h1 | h2 | h3
                · rcases h1 with ⟨r', hr', hd'⟩
                  rw [hrec] at hr'; injection hr' with hr'; subst hr'; rw [hd] at hd'; cases hd'
                · exact absurd h2 hnret
                · rcases h3 with ⟨_, _, _, _, _, hpin⟩
                  exact hpin
              refine ⟨.retiredPinned, ⟨⟨row, d, hrec, hd, hle⟩, hlink, hnret, hpin⟩, ?_⟩
              intro st hst
              cases st with
              | retiredPinned => rfl
              | live =>
                  rcases hst.1 with ⟨r', hr', hd'⟩
                  rw [hrec] at hr'; injection hr' with hr'; subst hr'; rw [hd] at hd'; cases hd'
              | retiredQueued => exact absurd hst.2.2 hnret
              | unlinked => exact absurd hlink hst.2.1
            · have hnpin : ¬ Pinned s id := by
                rintro ⟨rid, r, hmem, hcur⟩
                exact hlink (wf.readers_cursor_linked (rid, r) hmem id hcur)
              refine ⟨.unlinked, ⟨⟨row, d, hrec, hd, hle⟩, hlink, hnret, hnpin⟩, ?_⟩
              intro st hst
              cases st with
              | unlinked => rfl
              | live => exact absurd hst.2.1 hlink
              | retiredQueued => exact absurd hst.2.1 hlink
              | retiredPinned => exact absurd hst.2.1 hlink

theorem wellFormed_empty : WellFormed (empty : System Value) where
  linked_sorted := List.Pairwise.nil
  linked_lt_next := by intro _ h; cases h
  retired_nodup := List.nodup_nil
  retired_subset_linked := by intro _ h; cases h
  retired_death_gt_horizon := by intro _ h; cases h
  retired_death_sorted := List.Pairwise.nil
  complete_live := by intro _ _ h; cases h
  complete_post_horizon := by intro _ _ _ h; cases h
  linked_tight := by intro _ h; cases h
  readers_nodup := List.nodup_nil
  readers_id_lt := by intro _ h; cases h
  readers_admissible := by intro _ h; cases h
  readers_cursor_linked := by intro _ h; cases h
  readers_born_le := by intro _ h; cases h
  records_dom := by intro id; simp [empty]
  placement_dom := by intro id; simp [empty]
  records_stamps := by intro _ _ h; cases h
  records_born_mono := by intro _ _ _ _ _ h; cases h

/-! ### Exact Specification of `reclaimCore` and Single-Node Unlink Counts -/

private theorem length_filter_add_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.filter_cons]
      cases p a <;> simp <;> omega

private theorem length_filter_ne_of_nodup {α : Type} [DecidableEq α] {l : List α}
    (hnodup : l.Nodup) {id : α} (hin : id ∈ l) :
    (l.filter (· != id)).length + 1 = l.length := by
  induction l with
  | nil => cases hin
  | cons a as ih =>
      rw [List.nodup_cons] at hnodup
      rcases List.mem_cons.mp hin with rfl | hmem
      · simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have hfilt : as.filter (· != id) = as := by
          rw [List.filter_eq_self]
          intro x hx
          have hne : x ≠ id := fun hEq => hnodup.1 (hEq ▸ hx)
          simp [hne]
        rw [hfilt]
      · have hne : a ≠ id := fun hEq => hnodup.1 (hEq ▸ hmem)
        have hbne : (a != id) = true := bne_iff_ne.mpr hne
        simp only [List.filter_cons, hbne, ↓reduceIte, List.length_cons]
        have := ih hnodup.2 hmem
        omega

theorem filter_ne_counts {records : Nat → Option (StampedSnapshots.Row Value)}
    {linked : List Nat} (hsort : linked.Pairwise (· < ·)) {id : Nat}
    (hin : id ∈ linked) (hnotlive : isLiveRecord records id = false) :
    (linked.filter (· != id)).length + 1 = linked.length ∧
    ((linked.filter (· != id)).filter (isLiveRecord records)).length =
      (linked.filter (isLiveRecord records)).length ∧
    ((linked.filter (· != id)).filter (fun x => !isLiveRecord records x)).length + 1 =
      (linked.filter (fun x => !isLiveRecord records x)).length := by
  have hnodup : linked.Nodup := hsort.imp (fun {a b} hlt => Nat.ne_of_lt hlt)
  have hlen : (linked.filter (· != id)).length + 1 = linked.length :=
    length_filter_ne_of_nodup hnodup hin
  have hlive : ((linked.filter (· != id)).filter (isLiveRecord records)).length =
      (linked.filter (isLiveRecord records)).length := by
    congr 1
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hEq : x = id
    · subst hEq; simp [hnotlive]
    · simp [bne_iff_ne, hEq]
  have hdead : ((linked.filter (· != id)).filter (fun x => !isLiveRecord records x)).length + 1 =
      (linked.filter (fun x => !isLiveRecord records x)).length := by
    have htot := length_filter_add_not (isLiveRecord records) linked
    have htot1 := length_filter_add_not (isLiveRecord records) (linked.filter (· != id))
    omega
  exact ⟨hlen, hlive, hdead⟩

theorem reclaimCore_spec
    (records : Nat → Option (StampedSnapshots.Row Value))
    (readers : List (Nat × Reader)) (h : Nat)
    (linked retired : List Nat)
    (hlink_sort : linked.Pairwise (· < ·))
    (hret_nodup : retired.Nodup)
    (hret_sub : ∀ id ∈ retired, id ∈ linked)
    (hret_dead : ∀ id ∈ retired, ∃ row d, records id = some row ∧ row.death = some d)
    (hret_sort : retired.Pairwise (fun a b =>
      ∃ ra da rb db, records a = some ra ∧ ra.death = some da ∧
        records b = some rb ∧ rb.death = some db ∧ da < db)) :
    let res := reclaimCore records readers h linked retired
    let linked' := res.1
    let retired' := res.2.1
    let u := res.2.2.1
    let p := res.2.2.2
    linked'.Pairwise (· < ·) ∧
    (∀ id ∈ linked', id ∈ linked) ∧
    retired'.Nodup ∧
    retired'.Sublist retired ∧
    (∀ id ∈ retired', id ∈ linked') ∧
    (∀ id ∈ retired', ∃ row d, records id = some row ∧ row.death = some d ∧ h < d) ∧
    retired'.Pairwise (fun a b =>
      ∃ ra da rb db, records a = some ra ∧ ra.death = some da ∧
        records b = some rb ∧ rb.death = some db ∧ da < db) ∧
    (∀ id ∈ retired, (∃ row d, records id = some row ∧ row.death = some d ∧ h < d) →
      id ∈ retired') ∧
    (∀ id ∈ linked, id ∉ linked' →
      id ∈ retired ∧ isDeadAtOrBefore records h id = true ∧ isPinned readers id = false) ∧
    (∀ id ∈ retired, id ∉ retired' →
      isDeadAtOrBefore records h id = true ∧
      (id ∈ linked' ↔ isPinned readers id = true)) ∧
    linked'.length + u = linked.length ∧
    retired'.length + p = retired.length ∧
    (linked'.filter (isLiveRecord records)).length = (linked.filter (isLiveRecord records)).length ∧
    (linked'.filter (fun id => !isLiveRecord records id)).length + u =
      (linked.filter (fun id => !isLiveRecord records id)).length := by
  induction retired generalizing linked with
  | nil =>
      refine ⟨hlink_sort, fun _ h => h, List.nodup_nil, List.Sublist.slnil,
        (by intro _ h; cases h), (by intro _ h; cases h), List.Pairwise.nil,
        (by intro _ h; cases h), (by intro _ h h'; exact absurd h h'),
        (by intro _ h; cases h), by simp [reclaimCore], by simp [reclaimCore],
        by simp [reclaimCore], by simp [reclaimCore]⟩
  | cons id rest ih =>
      rw [List.nodup_cons] at hret_nodup
      rcases hret_nodup with ⟨hid_nrest, hrest_nodup⟩
      rw [List.pairwise_cons] at hret_sort
      rcases hret_sort with ⟨hid_lt_rest, hrest_sort⟩
      have hid_in_linked : id ∈ linked := hret_sub id (List.mem_cons_self ..)
      have hrest_sub : ∀ x ∈ rest, x ∈ linked := fun x hx => hret_sub x (List.mem_cons_of_mem _ hx)
      have hrest_dead : ∀ x ∈ rest, ∃ row d, records x = some row ∧ row.death = some d :=
        fun x hx => hret_dead x (List.mem_cons_of_mem _ hx)
      by_cases hdead : isDeadAtOrBefore records h id = true
      · by_cases hpin : isPinned readers id = true
        · have hih := ih linked hlink_sort hrest_nodup hrest_sub hrest_dead hrest_sort
          dsimp only at hih ⊢
          rcases hih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
          simp only [reclaimCore, hdead, hpin, ↓reduceIte]
          refine ⟨h1, h2, h3, List.Sublist.cons _ h4, h5, h6, h7, ?_, ?_, ?_,
            by omega, by simp only [List.length_cons]; omega, h13, by omega⟩
          · intro x hx hgt
            rcases List.mem_cons.mp hx with rfl | hxrest
            · rcases (isDeadAtOrBefore_eq_true_iff records h x).mp hdead with ⟨r1, d1, hr1, hd1, hle1⟩
              rcases hgt with ⟨r2, d2, hr2, hd2, hgt2⟩
              rw [hr1] at hr2; injection hr2 with hr2; subst hr2
              rw [hd1] at hd2; injection hd2 with hd2; subst hd2; omega
            · exact h8 x hxrest hgt
          · intro x hx hnx
            rcases h9 x hx hnx with ⟨hxrest, hdx, hnpx⟩
            exact ⟨List.mem_cons_of_mem _ hxrest, hdx, hnpx⟩
          · intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hxrest
            · refine ⟨hdead, ?_⟩
              have hin' : x ∈ (reclaimCore records readers h linked rest).1 := by
                by_contra hnout
                rcases h9 x hid_in_linked hnout with ⟨hxrest, _, _⟩
                exact hid_nrest hxrest
              simp [hin', hpin]
            · exact h10 x hxrest hnx
        · have hpin_false : isPinned readers id = false := Bool.eq_false_iff.mpr hpin
          set linked1 := linked.filter (· != id)
          have hlink1_sort : linked1.Pairwise (· < ·) := hlink_sort.filter _
          have hrest_sub1 : ∀ x ∈ rest, x ∈ linked1 := by
            intro x hx
            have hne : x ≠ id := fun hEq => hid_nrest (hEq ▸ hx)
            exact List.mem_filter.mpr ⟨hrest_sub x hx, bne_iff_ne.mpr hne⟩
          have hih := ih linked1 hlink1_sort hrest_nodup hrest_sub1 hrest_dead hrest_sort
          dsimp only at hih ⊢
          rcases hih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
          have hid_not_live : isLiveRecord records id = false := by
            rcases (isDeadAtOrBefore_eq_true_iff records h id).mp hdead with ⟨row, d, hrec, hd, _⟩
            simp [isLiveRecord, hrec, hd]
          rcases filter_ne_counts hlink_sort hid_in_linked hid_not_live with ⟨hlen1, hlive1, hdead1⟩
          change linked1.length + 1 = linked.length at hlen1
          change (linked1.filter (isLiveRecord records)).length = (linked.filter (isLiveRecord records)).length at hlive1
          change (linked1.filter (fun x => !isLiveRecord records x)).length + 1 = (linked.filter (fun x => !isLiveRecord records x)).length at hdead1
          simp only [reclaimCore, hdead, hpin_false, Bool.false_eq_true, ↓reduceIte]
          change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
            (reclaimCore records readers h linked1 rest).1.length + (1 + (reclaimCore records readers h linked1 rest).2.2.1) = linked.length ∧
            (reclaimCore records readers h linked1 rest).2.1.length + (1 + (reclaimCore records readers h linked1 rest).2.2.2) = (id :: rest).length ∧
            ((reclaimCore records readers h linked1 rest).1.filter (isLiveRecord records)).length = (linked.filter (isLiveRecord records)).length ∧
            ((reclaimCore records readers h linked1 rest).1.filter (fun id => !isLiveRecord records id)).length + (1 + (reclaimCore records readers h linked1 rest).2.2.1) = (linked.filter (fun id => !isLiveRecord records id)).length
          refine ⟨h1, fun x hx => (List.mem_filter.mp (h2 x hx)).1, h3,
            List.Sublist.cons _ h4, h5, h6, h7, ?_, ?_, ?_,
            by omega, by simp only [List.length_cons]; omega, by omega, by omega⟩
          · intro x hx hgt
            rcases List.mem_cons.mp hx with rfl | hxrest
            · rcases (isDeadAtOrBefore_eq_true_iff records h x).mp hdead with ⟨r1, d1, hr1, hd1, hle1⟩
              rcases hgt with ⟨r2, d2, hr2, hd2, hgt2⟩
              rw [hr1] at hr2; injection hr2 with hr2; subst hr2
              rw [hd1] at hd2; injection hd2 with hd2; subst hd2; omega
            · exact h8 x hxrest hgt
          · intro x hx hnx
            by_cases hEq : x = id
            · subst hEq
              exact ⟨List.mem_cons_self .., hdead, hpin_false⟩
            · have hx1 : x ∈ linked1 := List.mem_filter.mpr ⟨hx, bne_iff_ne.mpr hEq⟩
              rcases h9 x hx1 hnx with ⟨hxrest, hdx, hnpx⟩
              exact ⟨List.mem_cons_of_mem _ hxrest, hdx, hnpx⟩
          · intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hxrest
            · refine ⟨hdead, ?_⟩
              have hnout : x ∉ (reclaimCore records readers h linked1 rest).1 := by
                intro hin
                have := (List.mem_filter.mp (h2 x hin)).2
                simp at this
              exact ⟨fun hin => absurd hin hnout, fun ht => by rw [hpin_false] at ht; cases ht⟩
            · exact h10 x hxrest hnx
      · have hdead_f : isDeadAtOrBefore records h id = false := Bool.eq_false_iff.mpr hdead
        dsimp only
        simp only [reclaimCore, hdead_f, Bool.false_eq_true, ↓reduceIte]
        have hid_gt : ∃ row d, records id = some row ∧ row.death = some d ∧ h < d := by
          rcases hret_dead id (List.mem_cons_self ..) with ⟨row, d, hrec, hd⟩
          have hnotle : ¬ (d ≤ h) := by
            intro hle
            exact hdead ((isDeadAtOrBefore_eq_true_iff records h id).mpr ⟨row, d, hrec, hd, hle⟩)
          exact ⟨row, d, hrec, hd, Nat.lt_of_not_le hnotle⟩
        have hall_gt : ∀ x ∈ id :: rest, ∃ row d, records x = some row ∧ row.death = some d ∧ h < d := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxrest
          · exact hid_gt
          · rcases hid_gt with ⟨r0, d0, hr0, hd0, hlt0⟩
            rcases hid_lt_rest x hxrest with ⟨r1, d1, r2, d2, hr1, hd1, hr2, hd2, hdlt⟩
            rw [hr0] at hr1; injection hr1 with hr1; subst hr1
            rw [hd0] at hd1; injection hd1 with hd1; subst hd1
            exact ⟨r2, d2, hr2, hd2, Nat.lt_trans hlt0 hdlt⟩
        refine ⟨hlink_sort, fun _ hx => hx, List.nodup_cons.mpr ⟨hid_nrest, hrest_nodup⟩,
          List.Sublist.refl _, hret_sub, hall_gt, List.pairwise_cons.mpr ⟨hid_lt_rest, hrest_sort⟩,
          fun _ hx _ => hx, fun _ hx hnx => absurd hx hnx, fun _ hx hnx => absurd hx hnx,
          Nat.add_zero _, Nat.add_zero _, trivial, Nat.add_zero _⟩

/-! ### Per-Operation Preservation of `WellFormed`, `horizon`, and Lasting `occId` Immutability -/

theorem wellFormed_addPlaced {s : System Value} (wf : WellFormed s)
    (v : Value) (pl : PhysicalPlacement) :
    WellFormed (addPlaced s v pl).2.1 ∧ horizon s ≤ horizon (addPlaced s v pl).2.1 := by
  have hhor : horizon s ≤ horizon (addPlaced s v pl).2.1 := by
    apply horizonOf_mono (Nat.le_succ _)
    intro e he; exact ⟨e, he, le_rfl⟩
  have hhor_eq_or_nil : horizon (addPlaced s v pl).2.1 = horizon s ∨ s.readers = [] := by
    cases hrs : s.readers with
    | nil => exact Or.inr rfl
    | cons e rest =>
        left
        have he_le : e.2.openTime ≤ s.clock :=
          (wf.readers_admissible e (by rw [hrs]; exact List.mem_cons_self ..)).1
        have h1 : horizonOf (s.clock + 1) (e :: rest) ≤ e.2.openTime :=
          horizonOf_le_mem (s.clock + 1) (e :: rest) (List.mem_cons_self ..)
        apply Nat.le_antisymm
        · simp only [horizon, addPlaced, hrs]
          apply le_horizonOf (h1.trans he_le)
          intro e' he'
          exact horizonOf_le_mem (s.clock + 1) (e :: rest) he'
        · exact hhor
  refine ⟨?_, hhor⟩
  refine {
    linked_sorted := by
      simp only [addPlaced]
      rw [List.pairwise_append]
      refine ⟨wf.linked_sorted, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb; subst hb
      exact wf.linked_lt_next a ha
    linked_lt_next := by
      intro id hid
      simp only [addPlaced, List.mem_append, List.mem_singleton] at hid ⊢
      rcases hid with hid | rfl
      · exact Nat.lt_succ_of_lt (wf.linked_lt_next id hid)
      · exact Nat.lt_succ_self _
    retired_nodup := wf.retired_nodup
    retired_subset_linked := by
      intro id hid
      simp only [addPlaced, List.mem_append]
      exact Or.inl (wf.retired_subset_linked id hid)
    retired_death_gt_horizon := by
      intro id hid
      rcases wf.retired_death_gt_horizon id hid with ⟨row, d, hrec, hd, hgt⟩
      have hne : id ≠ s.nextId := Nat.ne_of_lt (wf.linked_lt_next id (wf.retired_subset_linked id hid))
      have hgt' : horizon (addPlaced s v pl).2.1 < d := by
        rcases hhor_eq_or_nil with heq | hnil
        · rw [heq]; exact hgt
        · exfalso
          have hdle := (wf.records_stamps id row hrec).2 d hd |>.2
          have hhor_c : horizon s = s.clock := by simp [horizon, hnil, horizonOf]
          omega
      exact ⟨row, d, by simp [addPlaced, Function.update_of_ne hne, hrec], hd, hgt'⟩
    retired_death_sorted := by
      apply wf.retired_death_sorted.imp_of_mem
      intro a b ha hb ⟨ra, da, rb, db, hra, hda, hrb, hdb, hlt⟩
      have hna : a ≠ s.nextId := Nat.ne_of_lt (wf.linked_lt_next a (wf.retired_subset_linked a ha))
      have hnb : b ≠ s.nextId := Nat.ne_of_lt (wf.linked_lt_next b (wf.retired_subset_linked b hb))
      exact ⟨ra, da, rb, db, by simp [addPlaced, Function.update_of_ne hna, hra], hda,
        by simp [addPlaced, Function.update_of_ne hnb, hrb], hdb, hlt⟩
    complete_live := by
      intro id row hrec hd
      simp only [addPlaced, List.mem_append, List.mem_singleton] at hrec ⊢
      by_cases hEq : id = s.nextId
      · exact Or.inr hEq
      · rw [Function.update_of_ne hEq] at hrec
        exact Or.inl (wf.complete_live id row hrec hd)
    complete_post_horizon := by
      intro id row d hrec hd hgt
      simp only [addPlaced] at hrec ⊢
      by_cases hEq : id = s.nextId
      · subst hEq
        simp only [Function.update_self, Option.some.injEq] at hrec
        subst hrec; cases hd
      · rw [Function.update_of_ne hEq] at hrec
        exact wf.complete_post_horizon id row d hrec hd (Nat.lt_of_le_of_lt hhor hgt)
    linked_tight := by
      intro id hid
      simp only [addPlaced, List.mem_append, List.mem_singleton] at hid ⊢
      rcases hid with hid | rfl
      · have hne : id ≠ s.nextId := Nat.ne_of_lt (wf.linked_lt_next id hid)
        rcases wf.linked_tight id hid with ⟨row, hrec, hd⟩ | hret | ⟨row, d, hrec, hd, hle, hpin⟩
        · exact Or.inl ⟨row, by simp [Function.update_of_ne hne, hrec], hd⟩
        · exact Or.inr (Or.inl hret)
        · exact Or.inr (Or.inr ⟨row, d, by simp [Function.update_of_ne hne, hrec], hd,
            hle.trans hhor, hpin⟩)
      · exact Or.inl ⟨⟨v, s.clock + 1, none⟩, by simp, rfl⟩
    readers_nodup := wf.readers_nodup
    readers_id_lt := wf.readers_id_lt
    readers_admissible := by
      intro e he
      rcases wf.readers_admissible e he with ⟨ht, hc⟩
      exact ⟨ht.trans (Nat.le_succ _), hc.trans (Nat.le_succ _)⟩
    readers_cursor_linked := by
      intro e he id hcur
      simp only [addPlaced, List.mem_append]
      exact Or.inl (wf.readers_cursor_linked e he id hcur)
    readers_born_le := by
      intro e he id hid row hrec
      have hlt : id < s.nextId := Nat.lt_of_lt_of_le hid (wf.readers_admissible e he).2
      have hne : id ≠ s.nextId := Nat.ne_of_lt hlt
      simp only [addPlaced, Function.update_of_ne hne] at hrec
      exact wf.readers_born_le e he id hid row hrec
    records_dom := by
      intro id
      simp only [addPlaced]
      by_cases hEq : id = s.nextId
      · subst hEq; simp
      · simp only [Function.update_of_ne hEq, wf.records_dom]; omega
    placement_dom := by
      intro id
      simp only [addPlaced]
      by_cases hEq : id = s.nextId
      · subst hEq; simp
      · simp only [Function.update_of_ne hEq, wf.placement_dom]; omega
    records_stamps := by
      intro id row hrec
      simp only [addPlaced] at hrec ⊢
      by_cases hEq : id = s.nextId
      · subst hEq
        simp only [Function.update_self, Option.some.injEq] at hrec
        subst hrec
        exact ⟨le_rfl, fun d hd => by cases hd⟩
      · rw [Function.update_of_ne hEq] at hrec
        rcases wf.records_stamps id row hrec with ⟨hb, hd⟩
        exact ⟨hb.trans (Nat.le_succ _), fun d hdd =>
          let ⟨h1, h2⟩ := hd d hdd
          ⟨h1, h2.trans (Nat.le_succ _)⟩⟩
    records_born_mono := by
      intro id₁ id₂ r₁ r₂ hlt h1 h2
      simp only [addPlaced] at h1 h2
      by_cases h2Eq : id₂ = s.nextId
      · subst h2Eq
        simp only [Function.update_self, Option.some.injEq] at h2
        subst h2
        have h1ne : id₁ ≠ s.nextId := Nat.ne_of_lt hlt
        rw [Function.update_of_ne h1ne] at h1
        have hb1 := (wf.records_stamps id₁ r₁ h1).1
        dsimp only
        omega
      · rw [Function.update_of_ne h2Eq] at h2
        have h2lt : id₂ < s.nextId := (wf.records_dom id₂).mp (by simp [h2])
        have h1ne : id₁ ≠ s.nextId := Nat.ne_of_lt (Nat.lt_trans hlt h2lt)
        rw [Function.update_of_ne h1ne] at h1
        exact wf.records_born_mono id₁ id₂ r₁ r₂ hlt h1 h2
  }

theorem wellFormed_add {s : System Value} (wf : WellFormed s) (v : Value) :
    WellFormed (add s v).2.1 ∧ horizon s ≤ horizon (add s v).2.1 :=
  wellFormed_addPlaced wf v ⟨.ordinary, s.nextId⟩

theorem wellFormed_remove {s : System Value} (wf : WellFormed s) (target : Nat) :
    WellFormed (remove s target).2.1 ∧ horizon s ≤ horizon (remove s target).2.1 := by
  cases hrec : s.records target with
  | none =>
      simp only [remove, hrec]
      exact ⟨wf, le_rfl⟩
  | some row =>
      cases hd : row.death with
      | some _ =>
          simp only [remove, hrec, hd]
          exact ⟨wf, le_rfl⟩
      | none =>
          simp only [remove, hrec, hd]
          set clock' := s.clock + 1
          set records' := Function.update s.records target (some { row with death := some clock' })
          set retired1 := s.retired ++ [target]
          set h' := horizonOf clock' s.readers
          have hhor : horizon s ≤ h' := by
            apply horizonOf_mono (Nat.le_succ _)
            intro e he; exact ⟨e, he, le_rfl⟩
          have htarget_linked : target ∈ s.linked := wf.complete_live target row hrec hd
          have htarget_nret : target ∉ s.retired := by
            intro hin
            rcases wf.retired_death_gt_horizon target hin with ⟨r', d', hr', hd', _⟩
            rw [hrec] at hr'; injection hr' with hr'; subst hr'; rw [hd] at hd'; cases hd'
          have hret1_nodup : retired1.Nodup := by
            rw [List.nodup_append]
            refine ⟨wf.retired_nodup, List.nodup_singleton _, ?_⟩
            intro a ha b hb hEq
            have hbEq : b = target := List.mem_singleton.mp hb
            subst b; subst a
            exact htarget_nret ha
          have hret1_sub : ∀ id ∈ retired1, id ∈ s.linked := by
            intro id hid
            rcases List.mem_append.mp hid with hid | hmem
            · exact wf.retired_subset_linked id hid
            · have hidEq : id = target := List.mem_singleton.mp hmem
              subst id; exact htarget_linked
          have hret1_dead : ∀ id ∈ retired1, ∃ r d, records' id = some r ∧ r.death = some d := by
            intro id hid
            rcases List.mem_append.mp hid with hid | hmem
            · have hne : id ≠ target := fun hEq => htarget_nret (hEq ▸ hid)
              rcases wf.retired_death_gt_horizon id hid with ⟨r', d', hr', hd', _⟩
              exact ⟨r', d', by simp [records', Function.update_of_ne hne, hr'], hd'⟩
            · have hidEq : id = target := List.mem_singleton.mp hmem
              subst id
              exact ⟨{ row with death := some clock' }, clock', by simp [records'], rfl⟩
          have hret1_sort : retired1.Pairwise (fun a b =>
              ∃ ra da rb db, records' a = some ra ∧ ra.death = some da ∧
                records' b = some rb ∧ rb.death = some db ∧ da < db) := by
            rw [List.pairwise_append]
            refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
            · apply wf.retired_death_sorted.imp_of_mem
              intro a b ha hb ⟨ra, da, rb, db, hra, hda, hrb, hdb, hlt⟩
              have hna : a ≠ target := fun hEq => htarget_nret (hEq ▸ ha)
              have hnb : b ≠ target := fun hEq => htarget_nret (hEq ▸ hb)
              exact ⟨ra, da, rb, db, by simp [records', Function.update_of_ne hna, hra], hda,
                by simp [records', Function.update_of_ne hnb, hrb], hdb, hlt⟩
            · intro a ha b hb
              have hbEq : b = target := List.mem_singleton.mp hb
              subst b
              have hna : a ≠ target := fun hEq => htarget_nret (hEq ▸ ha)
              rcases wf.retired_death_gt_horizon a ha with ⟨ra, da, hra, hda, _⟩
              have hdale : da ≤ s.clock := (wf.records_stamps a ra hra).2 da hda |>.2
              exact ⟨ra, da, { row with death := some clock' }, clock',
                by simp [records', Function.update_of_ne hna, hra], hda,
                by simp [records'], rfl, Nat.lt_succ_of_le hdale⟩
          have hrc := reclaimCore_spec records' s.readers h' s.linked retired1
            wf.linked_sorted hret1_nodup hret1_sub hret1_dead hret1_sort
          dsimp only at hrc
          rcases hrc with ⟨h1, h2, h3, _, h5, h6, h7, h8, h9, h10, _, _, _, _⟩
          simp only [reclaim]
          refine ⟨?_, hhor⟩
          refine {
            linked_sorted := h1
            linked_lt_next := fun id hid => wf.linked_lt_next id (h2 id hid)
            retired_nodup := h3
            retired_subset_linked := h5
            retired_death_gt_horizon := h6
            retired_death_sorted := h7
            complete_live := by
              intro id r' hr' hd'
              have hne : id ≠ target := by
                intro hEq; subst hEq
                simp only [records', Function.update_self, Option.some.injEq] at hr'
                subst hr'; cases hd'
              simp only [records', Function.update_of_ne hne] at hr'
              have hin := wf.complete_live id r' hr' hd'
              by_contra hnout
              rcases h9 id hin hnout with ⟨_, hdead', _⟩
              rcases (isDeadAtOrBefore_eq_true_iff records' h' id).mp hdead' with ⟨r2, d2, hr2, hd2, _⟩
              simp only [records', Function.update_of_ne hne] at hr2
              rw [hr'] at hr2; injection hr2 with hr2; subst hr2
              rw [hd'] at hd2; cases hd2
            complete_post_horizon := by
              intro id r' d' hr' hd' hgt'
              by_cases hEq : id = target
              · subst hEq
                exact h8 id (List.mem_append.mpr (Or.inr (List.mem_singleton_self _))) ⟨r', d', hr', hd', hgt'⟩
              · have hr_old : s.records id = some r' := by
                  simpa [records', Function.update_of_ne hEq] using hr'
                have hin_old : id ∈ s.retired :=
                  wf.complete_post_horizon id r' d' hr_old hd' (Nat.lt_of_le_of_lt hhor hgt')
                exact h8 id (List.mem_append.mpr (Or.inl hin_old)) ⟨r', d', hr', hd', hgt'⟩
            linked_tight := by
              intro id hid
              have hold : id ∈ s.linked := h2 id hid
              by_cases hret' : id ∈ (reclaimCore records' s.readers h' s.linked retired1).2.1
              · exact Or.inr (Or.inl hret')
              · by_cases hret1 : id ∈ retired1
                · rcases h10 id hret1 hret' with ⟨hdead', hiff⟩
                  rcases (isDeadAtOrBefore_eq_true_iff records' h' id).mp hdead' with ⟨r', d', hr', hd', hle'⟩
                  have hpin : isPinned s.readers id = true := hiff.mp hid
                  exact Or.inr (Or.inr ⟨r', d', hr', hd', hle', (isPinned_eq_true_iff s.readers id).mp hpin⟩)
                · have hne : id ≠ target := fun hEq =>
                    hret1 (List.mem_append.mpr (Or.inr (by simp [hEq])))
                  have hnret : id ∉ s.retired := fun hin =>
                    hret1 (List.mem_append.mpr (Or.inl hin))
                  rcases wf.linked_tight id hold with ⟨r', hr', hd'⟩ | hret | ⟨r', d', hr', hd', hle', hpin⟩
                  · exact Or.inl ⟨r', by simp [records', Function.update_of_ne hne, hr'], hd'⟩
                  · exact absurd hret hnret
                  · exact Or.inr (Or.inr ⟨r', d', by simp [records', Function.update_of_ne hne, hr'],
                      hd', hle'.trans hhor, hpin⟩)
            readers_nodup := wf.readers_nodup
            readers_id_lt := wf.readers_id_lt
            readers_admissible := by
              intro e he
              rcases wf.readers_admissible e he with ⟨ht, hc⟩
              exact ⟨ht.trans (Nat.le_succ _), hc⟩
            readers_cursor_linked := by
              intro e he id hcur
              have hold := wf.readers_cursor_linked e he id hcur
              by_contra hnout
              rcases h9 id hold hnout with ⟨_, _, hnpin⟩
              have hpin : isPinned s.readers id = true :=
                (isPinned_eq_true_iff s.readers id).mpr ⟨e.1, e.2, he, hcur⟩
              rw [hpin] at hnpin; cases hnpin
            readers_born_le := by
              intro e he id hid r' hr'
              by_cases hEq : id = target
              · subst hEq
                simp only [records', Function.update_self, Option.some.injEq] at hr'
                subst hr'
                exact wf.readers_born_le e he id hid row hrec
              · simp only [records', Function.update_of_ne hEq] at hr'
                exact wf.readers_born_le e he id hid r' hr'
            records_dom := by
              intro id
              by_cases hEq : id = target
              · subst hEq
                simp only [records', Function.update_self, Option.isSome_some, true_iff]
                exact (wf.records_dom id).mp (by simp [hrec])
              · simp [records', Function.update_of_ne hEq, wf.records_dom]
            placement_dom := wf.placement_dom
            records_stamps := by
              intro id r' hr'
              by_cases hEq : id = target
              · subst hEq
                simp only [records', Function.update_self, Option.some.injEq] at hr'
                subst hr'
                have hborn := (wf.records_stamps id row hrec).1
                refine ⟨hborn.trans (Nat.le_succ _), ?_⟩
                intro d hdd
                injection hdd with hdd; subst hdd
                exact ⟨Nat.lt_succ_of_le hborn, le_rfl⟩
              · simp only [records', Function.update_of_ne hEq] at hr'
                rcases wf.records_stamps id r' hr' with ⟨hb, hds⟩
                exact ⟨hb.trans (Nat.le_succ _), fun d hdd =>
                  let ⟨h1', h2'⟩ := hds d hdd
                  ⟨h1', h2'.trans (Nat.le_succ _)⟩⟩
            records_born_mono := by
              intro id₁ id₂ r₁ r₂ hlt h1' h2'
              have hb1 : ∃ r₁', s.records id₁ = some r₁' ∧ r₁'.born = r₁.born := by
                by_cases hEq : id₁ = target
                · subst hEq
                  simp only [records', Function.update_self, Option.some.injEq] at h1'
                  subst h1'; exact ⟨row, hrec, rfl⟩
                · simp only [records', Function.update_of_ne hEq] at h1'
                  exact ⟨r₁, h1', rfl⟩
              have hb2 : ∃ r₂', s.records id₂ = some r₂' ∧ r₂'.born = r₂.born := by
                by_cases hEq : id₂ = target
                · subst hEq
                  simp only [records', Function.update_self, Option.some.injEq] at h2'
                  subst h2'; exact ⟨row, hrec, rfl⟩
                · simp only [records', Function.update_of_ne hEq] at h2'
                  exact ⟨r₂, h2', rfl⟩
              rcases hb1 with ⟨r₁', hr₁', hbe1⟩
              rcases hb2 with ⟨r₂', hr₂', hbe2⟩
              rw [← hbe1, ← hbe2]
              exact wf.records_born_mono id₁ id₂ r₁' r₂' hlt hr₁' hr₂'
          }

theorem wellFormed_openReader {s : System Value} (wf : WellFormed s) :
    WellFormed (openReader s).2.1 ∧ horizon (openReader s).2.1 = horizon s := by
  have hhor : horizon (openReader s).2.1 = horizon s :=
    horizonOf_cons_eq_of_le s.clock s.nextReader ⟨s.clock, s.nextId, s.linked.head?⟩ s.readers
      (horizon_le_clock s)
  refine ⟨?_, hhor⟩
  refine {
    linked_sorted := wf.linked_sorted
    linked_lt_next := wf.linked_lt_next
    retired_nodup := wf.retired_nodup
    retired_subset_linked := wf.retired_subset_linked
    retired_death_gt_horizon := by
      intro id hid; rw [hhor]; exact wf.retired_death_gt_horizon id hid
    retired_death_sorted := wf.retired_death_sorted
    complete_live := wf.complete_live
    complete_post_horizon := by
      intro id row d hrec hd hgt; rw [hhor] at hgt
      exact wf.complete_post_horizon id row d hrec hd hgt
    linked_tight := by
      intro id hid
      rcases wf.linked_tight id hid with h1 | h2 | ⟨row, d, hrec, hd, hle, ⟨rid, r, hmem, hcur⟩⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨row, d, hrec, hd, by rw [hhor]; exact hle,
          ⟨rid, r, List.mem_cons_of_mem _ hmem, hcur⟩⟩)
    readers_nodup := by
      simp only [openReader, List.map_cons, List.nodup_cons]
      refine ⟨?_, wf.readers_nodup⟩
      intro hin
      rcases List.mem_map.mp hin with ⟨e, he, hEq⟩
      have := wf.readers_id_lt e he
      omega
    readers_id_lt := by
      intro e he
      simp only [openReader, List.mem_cons] at he ⊢
      rcases he with rfl | he
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (wf.readers_id_lt e he)
    readers_admissible := by
      intro e he
      simp only [openReader, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨le_rfl, le_rfl⟩
      · exact wf.readers_admissible e he
    readers_cursor_linked := by
      intro e he id hcur
      simp only [openReader, List.mem_cons] at he
      rcases he with rfl | he
      · exact List.mem_of_head? hcur
      · exact wf.readers_cursor_linked e he id hcur
    readers_born_le := by
      intro e he id hid row hrec
      simp only [openReader, List.mem_cons] at he
      rcases he with rfl | he
      · exact (wf.records_stamps id row hrec).1
      · exact wf.readers_born_le e he id hid row hrec
    records_dom := wf.records_dom
    placement_dom := wf.placement_dom
    records_stamps := wf.records_stamps
    records_born_mono := wf.records_born_mono
  }

theorem wellFormed_cloneReader {s : System Value} (wf : WellFormed s) (rid : Nat) (rewind : Bool) :
    WellFormed (cloneReader s rid rewind).2.1 ∧ horizon (cloneReader s rid rewind).2.1 = horizon s := by
  unfold cloneReader
  cases hget : getReader s.readers rid with
  | none => exact ⟨wf, rfl⟩
  | some r =>
      have hr_mem : (rid, r) ∈ s.readers := getReader_mem hget
      set r' : Reader := if rewind then { r with cursor := s.linked.head? } else r
      have hr'_ot : r'.openTime = r.openTime := by cases rewind <;> rfl
      have hr'_ceil : r'.ceiling = r.ceiling := by cases rewind <;> rfl
      have hhor : horizon { s with readers := (s.nextReader, r') :: s.readers, nextReader := s.nextReader + 1 } =
          horizon s := by
        apply horizonOf_cons_eq_of_le
        rw [hr'_ot]
        exact horizon_le_openTime s hr_mem
      refine ⟨?_, hhor⟩
      refine {
        linked_sorted := wf.linked_sorted
        linked_lt_next := wf.linked_lt_next
        retired_nodup := wf.retired_nodup
        retired_subset_linked := wf.retired_subset_linked
        retired_death_gt_horizon := by
          intro id hid; rw [hhor]; exact wf.retired_death_gt_horizon id hid
        retired_death_sorted := wf.retired_death_sorted
        complete_live := wf.complete_live
        complete_post_horizon := by
          intro id row d hrec hd hgt; rw [hhor] at hgt
          exact wf.complete_post_horizon id row d hrec hd hgt
        linked_tight := by
          intro id hid
          rcases wf.linked_tight id hid with h1 | h2 | ⟨row, d, hrec, hd, hle, ⟨k, v, hmem, hcur⟩⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨row, d, hrec, hd, by rw [hhor]; exact hle,
              ⟨k, v, List.mem_cons_of_mem _ hmem, hcur⟩⟩)
        readers_nodup := by
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, wf.readers_nodup⟩
          intro hin
          rcases List.mem_map.mp hin with ⟨e, he, hEq⟩
          have := wf.readers_id_lt e he
          omega
        readers_id_lt := by
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (wf.readers_id_lt e he)
        readers_admissible := by
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · rw [hr'_ot, hr'_ceil]; exact wf.readers_admissible (rid, r) hr_mem
          · exact wf.readers_admissible e he
        readers_cursor_linked := by
          intro e he id hcur
          rcases List.mem_cons.mp he with rfl | he
          · cases rewind with
            | true => exact List.mem_of_head? hcur
            | false => exact wf.readers_cursor_linked (rid, r) hr_mem id hcur
          · exact wf.readers_cursor_linked e he id hcur
        readers_born_le := by
          intro e he id hid row hrec
          rcases List.mem_cons.mp he with rfl | he
          · rw [hr'_ot]; rw [hr'_ceil] at hid
            exact wf.readers_born_le (rid, r) hr_mem id hid row hrec
          · exact wf.readers_born_le e he id hid row hrec
        records_dom := wf.records_dom
        placement_dom := wf.placement_dom
        records_stamps := wf.records_stamps
        records_born_mono := wf.records_born_mono
      }

private theorem wellFormed_advanceCursor {s : System Value} (wf : WellFormed s)
    {rid id : Nat} {r : Reader} (hget : getReader s.readers rid = some r)
    (hcur : r.cursor = some id) (nextCur : Option Nat)
    (hnext_linked : ∀ nxt, nextCur = some nxt → nxt ∈ s.linked ∧ nxt ≠ id) :
    let readers' := updateReader s.readers rid { r with cursor := nextCur }
    let h := horizon s
    let linked' :=
      if decide (id ∈ s.linked) && isDeadAtOrBefore s.records h id && !isPinned readers' id then
        s.linked.filter (· != id)
      else
        s.linked
    let s' : System Value := { s with linked := linked', readers := readers' }
    WellFormed s' ∧ horizon s' = horizon s := by
  intro readers' h linked' s'
  have hr_mem : (rid, r) ∈ s.readers := getReader_mem hget
  have hhor : horizon s' = horizon s := by
    apply horizonOf_updateReader
    intro old hold
    rw [hget] at hold; injection hold with hold; subst hold; rfl
  have hnodup' : (readers'.map Prod.fst).Nodup := by
    rw [map_fst_updateReader]; exact wf.readers_nodup
  have hreaders_admissible' : ∀ e ∈ readers', e.2.openTime ≤ s.clock ∧ e.2.ceiling ≤ s.nextId := by
    intro ⟨k, v⟩ hmem
    rcases (mem_updateReader_iff wf.readers_nodup).mp hmem with ⟨_, hold⟩ | ⟨hk, hv, _⟩
    · exact wf.readers_admissible (k, v) hold
    · subst k; subst v; exact wf.readers_admissible (rid, r) hr_mem
  have hreaders_born' : ∀ e ∈ readers', ∀ x < e.2.ceiling, ∀ row,
      s.records x = some row → row.born ≤ e.2.openTime := by
    intro ⟨k, v⟩ hmem x hx row hrec
    rcases (mem_updateReader_iff wf.readers_nodup).mp hmem with ⟨_, hold⟩ | ⟨hk, hv, _⟩
    · exact wf.readers_born_le (k, v) hold x hx row hrec
    · subst k; subst v; exact wf.readers_born_le (rid, r) hr_mem x hx row hrec
  have hreaders_id_lt' : ∀ e ∈ readers', e.1 < s.nextReader := by
    intro ⟨k, v⟩ hmem
    rcases (mem_updateReader_iff wf.readers_nodup).mp hmem with ⟨_, hold⟩ | ⟨hk, hv, _⟩
    · exact wf.readers_id_lt (k, v) hold
    · subst k; exact wf.readers_id_lt (rid, r) hr_mem
  have hpin_preserve : ∀ x, x ≠ id → Pinned s x → Pinned s' x := by
    intro x hne ⟨k, v, hmem, hcx⟩
    by_cases hk : k = rid
    · subst k
      have hv : v = r := by
        have h1 := getReader_of_mem wf.readers_nodup hmem
        rw [hget] at h1; injection h1 with h1; exact h1.symm
      subst v; rw [hcur] at hcx; injection hcx with hcx; exact absurd hcx.symm hne
    · exact ⟨k, v, (mem_updateReader_iff wf.readers_nodup).mpr (Or.inl ⟨hk, hmem⟩), hcx⟩
  by_cases hunlink : (decide (id ∈ s.linked) && isDeadAtOrBefore s.records h id && !isPinned readers' id) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hunlink
    rcases hunlink with ⟨⟨hid_link, hdead⟩, hnpin⟩
    have hlinked'_eq : linked' = s.linked.filter (· != id) := by
      simp [linked', hid_link, hdead, hnpin]
    have hid_nret : id ∉ s.retired := by
      intro hin
      rcases wf.retired_death_gt_horizon id hin with ⟨r1, d1, hr1, hd1, hgt1⟩
      rcases (isDeadAtOrBefore_eq_true_iff s.records h id).mp hdead with ⟨r2, d2, hr2, hd2, hle2⟩
      rw [hr1] at hr2; injection hr2 with hr2; subst hr2
      rw [hd1] at hd2; injection hd2 with hd2; subst hd2; omega
    refine ⟨?_, hhor⟩
    refine {
      linked_sorted := by dsimp only [s']; rw [hlinked'_eq]; exact wf.linked_sorted.filter _
      linked_lt_next := by
        intro x hx; dsimp only [s'] at hx; rw [hlinked'_eq] at hx
        exact wf.linked_lt_next x (List.mem_filter.mp hx).1
      retired_nodup := wf.retired_nodup
      retired_subset_linked := by
        intro x hx
        dsimp only [s']; rw [hlinked'_eq]
        have hne : x ≠ id := fun hEq => hid_nret (hEq ▸ hx)
        exact List.mem_filter.mpr ⟨wf.retired_subset_linked x hx, bne_iff_ne.mpr hne⟩
      retired_death_gt_horizon := by
        intro x hx; rw [hhor]; exact wf.retired_death_gt_horizon x hx
      retired_death_sorted := wf.retired_death_sorted
      complete_live := by
        intro x row hrec hd
        dsimp only [s']; rw [hlinked'_eq]
        have hne : x ≠ id := by
          intro hEq; subst hEq
          rcases (isDeadAtOrBefore_eq_true_iff s.records h x).mp hdead with ⟨r2, d2, hr2, hd2, _⟩
          rw [hrec] at hr2; injection hr2 with hr2; subst hr2; rw [hd] at hd2; cases hd2
        exact List.mem_filter.mpr ⟨wf.complete_live x row hrec hd, bne_iff_ne.mpr hne⟩
      complete_post_horizon := by
        intro x row d hrec hd hgt; rw [hhor] at hgt
        exact wf.complete_post_horizon x row d hrec hd hgt
      linked_tight := by
        intro x hx
        dsimp only [s'] at hx; rw [hlinked'_eq] at hx
        rcases List.mem_filter.mp hx with ⟨hx_old, hne_b⟩
        have hne : x ≠ id := bne_iff_ne.mp hne_b
        rcases wf.linked_tight x hx_old with h1 | h2 | ⟨row, d, hrec, hd, hle, hpin⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨row, d, hrec, hd, by rw [hhor]; exact hle, hpin_preserve x hne hpin⟩)
      readers_nodup := hnodup'
      readers_id_lt := hreaders_id_lt'
      readers_admissible := hreaders_admissible'
      readers_cursor_linked := by
        intro ⟨k, v⟩ hmem x hcx
        dsimp only [s']; rw [hlinked'_eq]
        have hne : x ≠ id := by
          intro hEq; subst hEq
          have hpin_true : isPinned readers' x = true :=
            (isPinned_eq_true_iff readers' x).mpr ⟨k, v, hmem, hcx⟩
          rw [hpin_true] at hnpin; cases hnpin
        rcases (mem_updateReader_iff wf.readers_nodup).mp hmem with ⟨_, hold⟩ | ⟨rfl, rfl, _⟩
        · exact List.mem_filter.mpr ⟨wf.readers_cursor_linked (k, v) hold x hcx, bne_iff_ne.mpr hne⟩
        · exact List.mem_filter.mpr ⟨(hnext_linked x hcx).1, bne_iff_ne.mpr hne⟩
      readers_born_le := hreaders_born'
      records_dom := wf.records_dom
      placement_dom := wf.placement_dom
      records_stamps := wf.records_stamps
      records_born_mono := wf.records_born_mono
    }
  · have hlinked'_eq : linked' = s.linked := by simp [linked', hunlink]
    refine ⟨?_, hhor⟩
    refine {
      linked_sorted := by dsimp only [s']; rw [hlinked'_eq]; exact wf.linked_sorted
      linked_lt_next := by intro x hx; dsimp only [s'] at hx; rw [hlinked'_eq] at hx; exact wf.linked_lt_next x hx
      retired_nodup := wf.retired_nodup
      retired_subset_linked := by intro x hx; dsimp only [s']; rw [hlinked'_eq]; exact wf.retired_subset_linked x hx
      retired_death_gt_horizon := by
        intro x hx; rw [hhor]; exact wf.retired_death_gt_horizon x hx
      retired_death_sorted := wf.retired_death_sorted
      complete_live := by intro x row hrec hd; dsimp only [s']; rw [hlinked'_eq]; exact wf.complete_live x row hrec hd
      complete_post_horizon := by
        intro x row d hrec hd hgt; rw [hhor] at hgt
        exact wf.complete_post_horizon x row d hrec hd hgt
      linked_tight := by
        intro x hx
        dsimp only [s'] at hx; rw [hlinked'_eq] at hx
        rcases wf.linked_tight x hx with h1 | h2 | ⟨row, d, hrec, hd, hle, hpin⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · by_cases hEq : x = id
          · subst hEq
            have hdead : isDeadAtOrBefore s.records h x = true :=
              (isDeadAtOrBefore_eq_true_iff s.records h x).mpr ⟨row, d, hrec, hd, hle⟩
            have hpin' : isPinned readers' x = true := by
              by_contra hnp
              have hnp' : isPinned readers' x = false := Bool.eq_false_iff.mpr hnp
              have : (decide (x ∈ s.linked) && isDeadAtOrBefore s.records h x && !isPinned readers' x) = true := by
                simp [hx, hdead, hnp']
              exact hunlink this
            exact Or.inr (Or.inr ⟨row, d, hrec, hd, by rw [hhor]; exact hle,
              (isPinned_eq_true_iff readers' x).mp hpin'⟩)
          · exact Or.inr (Or.inr ⟨row, d, hrec, hd, by rw [hhor]; exact hle, hpin_preserve x hEq hpin⟩)
      readers_nodup := hnodup'
      readers_id_lt := hreaders_id_lt'
      readers_admissible := hreaders_admissible'
      readers_cursor_linked := by
        intro ⟨k, v⟩ hmem x hcx
        dsimp only [s']; rw [hlinked'_eq]
        rcases (mem_updateReader_iff wf.readers_nodup).mp hmem with ⟨_, hold⟩ | ⟨rfl, rfl, _⟩
        · exact wf.readers_cursor_linked (k, v) hold x hcx
        · exact (hnext_linked x hcx).1
      readers_born_le := hreaders_born'
      records_dom := wf.records_dom
      placement_dom := wf.placement_dom
      records_stamps := wf.records_stamps
      records_born_mono := wf.records_born_mono
    }

theorem wellFormed_stepReader {s : System Value} (wf : WellFormed s) (rid : Nat) :
    WellFormed (stepReader s rid).2.1 ∧ horizon (stepReader s rid).2.1 = horizon s := by
  have hite_fst : ∀ (c : Bool) (a b : List Nat), (if c = true then (a, 1) else (b, 0)).1 = if c = true then a else b := by
    intro c a b; cases c <;> rfl
  cases hget : getReader s.readers rid with
  | none =>
      simp [stepReader, hget, wf]
  | some r =>
      cases hcur : r.cursor with
      | none =>
          simp [stepReader, hget, hcur, wf]
      | some id =>
          simp only [stepReader, hget, hcur]
          by_cases hge : r.ceiling ≤ id
          · simp only [hge, ↓reduceIte, hite_fst]
            exact wellFormed_advanceCursor wf hget hcur none (fun _ h => by cases h)
          · simp only [hge, ↓reduceIte]
            have h := wellFormed_advanceCursor wf hget hcur (boundedNext s.linked id r.ceiling)
              (fun nxt hnxt =>
                let ⟨hm, hlt, _⟩ := boundedNext_mem wf.linked_sorted hnxt
                ⟨hm, Nat.ne_of_gt hlt⟩)
            cases hat : StampedSnapshots.atTime s.toStamped r.openTime id <;>
              (simp only [hite_fst]; exact h)

theorem wellFormed_closeReader {s : System Value} (wf : WellFormed s) (rid : Nat) :
    WellFormed (closeReader s rid).2.1 ∧ horizon s ≤ horizon (closeReader s rid).2.1 := by
  cases hget : getReader s.readers rid with
  | none =>
      simp only [closeReader, hget]
      exact ⟨wf, le_rfl⟩
  | some r =>
      simp only [closeReader, hget]
      set readers' := eraseReader s.readers rid
      set h' := horizonOf s.clock readers'
      have hhor : horizon s ≤ h' := horizonOf_le_eraseReader s.clock wf.readers_nodup rid
      have hret_dead : ∀ id ∈ s.retired, ∃ row d, s.records id = some row ∧ row.death = some d := by
        intro id hid
        rcases wf.retired_death_gt_horizon id hid with ⟨row, d, hrec, hd, _⟩
        exact ⟨row, d, hrec, hd⟩
      have hrc := reclaimCore_spec s.records readers' h' s.linked s.retired
        wf.linked_sorted wf.retired_nodup wf.retired_subset_linked hret_dead wf.retired_death_sorted
      dsimp only at hrc
      rcases hrc with ⟨h1, h2, h3, _, h5, h6, h7, h8, h9, h10, _, _, _, _⟩
      set res1 := reclaimCore s.records readers' h' s.linked s.retired
      set linked1 := res1.1
      set retired1 := res1.2.1
      have hpin_other : ∀ x, r.cursor ≠ some x → Pinned s x →
          ∃ rid' r', (rid', r') ∈ readers' ∧ r'.cursor = some x := by
        intro x hne ⟨k, v, hmem, hcx⟩
        by_cases hk : k = rid
        · subst k
          have hv : v = r := by
            have h1' := getReader_of_mem wf.readers_nodup hmem
            rw [hget] at h1'; injection h1' with h1'; exact h1'.symm
          subst v; exact absurd hcx hne
        · exact ⟨k, v, (mem_eraseReader_iff wf.readers_nodup).mpr ⟨hmem, hk⟩, hcx⟩
      have hreaders_nodup' := nodup_eraseReader wf.readers_nodup rid
      have hreaders_id_lt' : ∀ e ∈ readers', e.1 < s.nextReader := by
        intro ⟨k, v⟩ hm
        exact wf.readers_id_lt (k, v) ((mem_eraseReader_iff wf.readers_nodup).mp hm).1
      have hreaders_adm' : ∀ e ∈ readers', e.2.openTime ≤ s.clock ∧ e.2.ceiling ≤ s.nextId := by
        intro ⟨k, v⟩ hm
        exact wf.readers_admissible (k, v) ((mem_eraseReader_iff wf.readers_nodup).mp hm).1
      have hreaders_born' : ∀ e ∈ readers', ∀ x < e.2.ceiling, ∀ row,
          s.records x = some row → row.born ≤ e.2.openTime := by
        intro ⟨k, v⟩ hm
        exact wf.readers_born_le (k, v) ((mem_eraseReader_iff wf.readers_nodup).mp hm).1
      have hcur_linked1 : ∀ e ∈ readers', ∀ x, e.2.cursor = some x → x ∈ linked1 := by
        intro ⟨k, v⟩ hm x hcx
        have hold := wf.readers_cursor_linked (k, v) ((mem_eraseReader_iff wf.readers_nodup).mp hm).1 x hcx
        by_contra hnout
        rcases h9 x hold hnout with ⟨_, _, hnpin⟩
        have hpin : isPinned readers' x = true :=
          (isPinned_eq_true_iff readers' x).mpr ⟨k, v, hm, hcx⟩
        rw [hpin] at hnpin; cases hnpin
      have hlive_linked1 : ∀ x row, s.records x = some row → row.death = none → x ∈ linked1 := by
        intro x row hrec hd
        have hold := wf.complete_live x row hrec hd
        by_contra hnout
        rcases h9 x hold hnout with ⟨_, hdead', _⟩
        rcases (isDeadAtOrBefore_eq_true_iff s.records h' x).mp hdead' with ⟨r2, d2, hr2, hd2, _⟩
        rw [hrec] at hr2; injection hr2 with hr2; subst hr2; rw [hd] at hd2; cases hd2
      have htight1 : ∀ x ∈ linked1,
          (∃ row, s.records x = some row ∧ row.death = none) ∨
          (x ∈ retired1) ∨
          (∃ row d, s.records x = some row ∧ row.death = some d ∧ d ≤ h' ∧
            ((∃ rid' r', (rid', r') ∈ readers' ∧ r'.cursor = some x) ∨ r.cursor = some x)) := by
        intro x hx
        by_cases hret1 : x ∈ retired1
        · exact Or.inr (Or.inl hret1)
        · by_cases hret0 : x ∈ s.retired
          · rcases h10 x hret0 hret1 with ⟨hdead', hiff⟩
            rcases (isDeadAtOrBefore_eq_true_iff s.records h' x).mp hdead' with ⟨row, d, hrec, hd, hle⟩
            have hpin := (isPinned_eq_true_iff readers' x).mp (hiff.mp hx)
            exact Or.inr (Or.inr ⟨row, d, hrec, hd, hle, Or.inl hpin⟩)
          · rcases wf.linked_tight x (h2 x hx) with hlive | hret | ⟨row, d, hrec, hd, hle, hpin⟩
            · exact Or.inl hlive
            · exact absurd hret hret0
            · by_cases hrcur : r.cursor = some x
              · exact Or.inr (Or.inr ⟨row, d, hrec, hd, hle.trans hhor, Or.inr hrcur⟩)
              · exact Or.inr (Or.inr ⟨row, d, hrec, hd, hle.trans hhor, Or.inl (hpin_other x hrcur hpin)⟩)
      simp only [reclaim]
      cases hrcur : r.cursor with
      | none =>
          refine ⟨?_, hhor⟩
          refine {
            linked_sorted := h1
            linked_lt_next := fun x hx => wf.linked_lt_next x (h2 x hx)
            retired_nodup := h3
            retired_subset_linked := h5
            retired_death_gt_horizon := h6
            retired_death_sorted := h7
            complete_live := hlive_linked1
            complete_post_horizon := fun x row d hrec hd hgt =>
              h8 x (wf.complete_post_horizon x row d hrec hd (Nat.lt_of_le_of_lt hhor hgt)) ⟨row, d, hrec, hd, hgt⟩
            linked_tight := by
              intro x hx
              rcases htight1 x hx with hlive | hret | ⟨row, d, hrec, hd, hle, hpin | hbad⟩
              · exact Or.inl hlive
              · exact Or.inr (Or.inl hret)
              · exact Or.inr (Or.inr ⟨row, d, hrec, hd, hle, hpin⟩)
              · rw [hrcur] at hbad; cases hbad
            readers_nodup := hreaders_nodup'
            readers_id_lt := hreaders_id_lt'
            readers_admissible := hreaders_adm'
            readers_cursor_linked := hcur_linked1
            readers_born_le := hreaders_born'
            records_dom := wf.records_dom
            placement_dom := wf.placement_dom
            records_stamps := wf.records_stamps
            records_born_mono := wf.records_born_mono
          }
      | some cid =>
          change WellFormed
              { s with
                linked :=
                  (if decide (cid ∈ linked1) && isDeadAtOrBefore s.records h' cid && !isPinned readers' cid then
                    (linked1.filter (· != cid), 1)
                  else
                    (linked1, 0)).1,
                retired := retired1, readers := readers' } ∧
            horizon s ≤ h'
          by_cases hunlink : (decide (cid ∈ linked1) && isDeadAtOrBefore s.records h' cid && !isPinned readers' cid) = true
          · simp only [hunlink, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hunlink
            rcases hunlink with ⟨⟨hcid_l1, hdead⟩, hnpin⟩
            have hcid_nret1 : cid ∉ retired1 := by
              intro hin
              rcases h6 cid hin with ⟨r1, d1, hr1, hd1, hgt1⟩
              rcases (isDeadAtOrBefore_eq_true_iff s.records h' cid).mp hdead with ⟨r2, d2, hr2, hd2, hle2⟩
              rw [hr1] at hr2; injection hr2 with hr2; subst hr2
              rw [hd1] at hd2; injection hd2 with hd2; subst hd2; omega
            refine ⟨?_, hhor⟩
            refine {
              linked_sorted := h1.filter _
              linked_lt_next := fun x hx => wf.linked_lt_next x (h2 x (List.mem_filter.mp hx).1)
              retired_nodup := h3
              retired_subset_linked := by
                intro x hx
                have hne : x ≠ cid := fun hEq => hcid_nret1 (hEq ▸ hx)
                exact List.mem_filter.mpr ⟨h5 x hx, bne_iff_ne.mpr hne⟩
              retired_death_gt_horizon := h6
              retired_death_sorted := h7
              complete_live := by
                intro x row hrec hd
                have hne : x ≠ cid := by
                  intro hEq; subst hEq
                  rcases (isDeadAtOrBefore_eq_true_iff s.records h' x).mp hdead with ⟨r2, d2, hr2, hd2, _⟩
                  rw [hrec] at hr2; injection hr2 with hr2; subst hr2; rw [hd] at hd2; cases hd2
                exact List.mem_filter.mpr ⟨hlive_linked1 x row hrec hd, bne_iff_ne.mpr hne⟩
              complete_post_horizon := fun x row d hrec hd hgt =>
                h8 x (wf.complete_post_horizon x row d hrec hd (Nat.lt_of_le_of_lt hhor hgt)) ⟨row, d, hrec, hd, hgt⟩
              linked_tight := by
                intro x hx
                rcases List.mem_filter.mp hx with ⟨hx1, hneb⟩
                have hne : x ≠ cid := bne_iff_ne.mp hneb
                rcases htight1 x hx1 with hlive | hret | ⟨row, d, hrec, hd, hle, hpin | hbad⟩
                · exact Or.inl hlive
                · exact Or.inr (Or.inl hret)
                · exact Or.inr (Or.inr ⟨row, d, hrec, hd, hle, hpin⟩)
                · rw [hrcur] at hbad; injection hbad with hbad; exact absurd hbad.symm hne
              readers_nodup := hreaders_nodup'
              readers_id_lt := hreaders_id_lt'
              readers_admissible := hreaders_adm'
              readers_cursor_linked := by
                intro ⟨k, v⟩ hm x hcx
                have hne : x ≠ cid := by
                  intro hEq; subst hEq
                  have hpin : isPinned readers' x = true :=
                    (isPinned_eq_true_iff readers' x).mpr ⟨k, v, hm, hcx⟩
                  rw [hpin] at hnpin; cases hnpin
                exact List.mem_filter.mpr ⟨hcur_linked1 (k, v) hm x hcx, bne_iff_ne.mpr hne⟩
              readers_born_le := hreaders_born'
              records_dom := wf.records_dom
              placement_dom := wf.placement_dom
              records_stamps := wf.records_stamps
              records_born_mono := wf.records_born_mono
            }
          · simp only [hunlink]
            refine ⟨?_, hhor⟩
            refine {
              linked_sorted := h1
              linked_lt_next := fun x hx => wf.linked_lt_next x (h2 x hx)
              retired_nodup := h3
              retired_subset_linked := h5
              retired_death_gt_horizon := h6
              retired_death_sorted := h7
              complete_live := hlive_linked1
              complete_post_horizon := fun x row d hrec hd hgt =>
                h8 x (wf.complete_post_horizon x row d hrec hd (Nat.lt_of_le_of_lt hhor hgt)) ⟨row, d, hrec, hd, hgt⟩
              linked_tight := by
                intro x hx
                rcases htight1 x hx with hlive | hret | ⟨row, d, hrec, hd, hle, hpin | hbad⟩
                · exact Or.inl hlive
                · exact Or.inr (Or.inl hret)
                · exact Or.inr (Or.inr ⟨row, d, hrec, hd, hle, hpin⟩)
                · rw [hrcur] at hbad; injection hbad with hbad; subst hbad
                  have hdead : isDeadAtOrBefore s.records h' cid = true :=
                    (isDeadAtOrBefore_eq_true_iff s.records h' cid).mpr ⟨row, d, hrec, hd, hle⟩
                  have hpin' : isPinned readers' cid = true := by
                    by_contra hnp
                    have hnp' : isPinned readers' cid = false := Bool.eq_false_iff.mpr hnp
                    have hmem1 : cid ∈ linked1 := hx
                    have : (decide (cid ∈ linked1) && isDeadAtOrBefore s.records h' cid && !isPinned readers' cid) = true := by
                      simp [hmem1, hdead, hnp']
                    exact hunlink this
                  exact Or.inr (Or.inr ⟨row, d, hrec, hd, hle, (isPinned_eq_true_iff readers' cid).mp hpin'⟩)
              readers_nodup := hreaders_nodup'
              readers_id_lt := hreaders_id_lt'
              readers_admissible := hreaders_adm'
              readers_cursor_linked := hcur_linked1
              readers_born_le := hreaders_born'
              records_dom := wf.records_dom
              placement_dom := wf.placement_dom
              records_stamps := wf.records_stamps
              records_born_mono := wf.records_born_mono
            }

theorem wellFormed_relocate {s : System Value} (wf : WellFormed s)
    (id : Nat) (pl : PhysicalPlacement) :
    WellFormed (relocate s id pl).2.1 ∧ horizon (relocate s id pl).2.1 = horizon s := by
  unfold relocate
  cases hrec : s.records id with
  | none => exact ⟨wf, rfl⟩
  | some row =>
      refine ⟨?_, rfl⟩
      have hid_lt : id < s.nextId := (wf.records_dom id).mp (by simp [hrec])
      refine {
        linked_sorted := wf.linked_sorted
        linked_lt_next := wf.linked_lt_next
        retired_nodup := wf.retired_nodup
        retired_subset_linked := wf.retired_subset_linked
        retired_death_gt_horizon := wf.retired_death_gt_horizon
        retired_death_sorted := wf.retired_death_sorted
        complete_live := wf.complete_live
        complete_post_horizon := wf.complete_post_horizon
        linked_tight := wf.linked_tight
        readers_nodup := wf.readers_nodup
        readers_id_lt := wf.readers_id_lt
        readers_admissible := wf.readers_admissible
        readers_cursor_linked := wf.readers_cursor_linked
        readers_born_le := wf.readers_born_le
        records_dom := wf.records_dom
        placement_dom := by
          intro x
          by_cases hEq : x = id
          · subst hEq; simp [hid_lt]
          · simp [Function.update_of_ne hEq, wf.placement_dom]
        records_stamps := wf.records_stamps
        records_born_mono := wf.records_born_mono
      }

/-- Lasting occurrence-ID immutability across a step. -/
def OccImmutable (s s' : System Value) : Prop :=
  s.nextId ≤ s'.nextId ∧
  s.clock ≤ s'.clock ∧
  ∀ id row, s.records id = some row →
    ∃ row', s'.records id = some row' ∧
      row'.value = row.value ∧
      row'.born = row.born ∧
      (∀ d, row.death = some d → row'.death = some d)

theorem occImmutable_refl (s : System Value) : OccImmutable s s :=
  ⟨le_rfl, le_rfl, fun _ row h => ⟨row, h, rfl, rfl, fun _ hd => hd⟩⟩

theorem occImmutable_trans {s₁ s₂ s₃ : System Value}
    (h12 : OccImmutable s₁ s₂) (h23 : OccImmutable s₂ s₃) : OccImmutable s₁ s₃ := by
  refine ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1, ?_⟩
  intro id row hrec
  rcases h12.2.2 id row hrec with ⟨r2, hr2, hv2, hb2, hd2⟩
  rcases h23.2.2 id r2 hr2 with ⟨r3, hr3, hv3, hb3, hd3⟩
  exact ⟨r3, hr3, hv3.trans hv2, hb3.trans hb2, fun d hd => hd3 d (hd2 d hd)⟩

/-- Theorem 1 (`wellFormed_step`): every operation preserves `WellFormed`,
monotone `horizon`, and lasting `occId` immutability (with `add`/`addPlaced`
strictly growing `nextId`). -/
theorem wellFormed_step {s : System Value} (wf : WellFormed s) (op : Op Value) :
    let s' := (execOp s op).2.1
    WellFormed s' ∧ horizon s ≤ horizon s' ∧ OccImmutable s s' ∧
    (∀ v, op = .add v → s.nextId < s'.nextId) ∧
    (∀ v pl, op = .addPlaced v pl → s.nextId < s'.nextId) := by
  cases op with
  | add v =>
      rcases wellFormed_add wf v with ⟨wf', hhor⟩
      refine ⟨wf', hhor, ?_, (fun _ _ => Nat.lt_succ_self _), (by intro _ _ h; cases h)⟩
      refine ⟨Nat.le_succ _, Nat.le_succ _, ?_⟩
      intro id row hrec
      have hne : id ≠ s.nextId := Nat.ne_of_lt ((wf.records_dom id).mp (by simp [hrec]))
      exact ⟨row, by simp [execOp, add, addPlaced, Function.update_of_ne hne, hrec], rfl, rfl, fun _ hd => hd⟩
  | addPlaced v pl =>
      rcases wellFormed_addPlaced wf v pl with ⟨wf', hhor⟩
      refine ⟨wf', hhor, ?_, (by intro _ h; cases h), (fun _ _ _ => Nat.lt_succ_self _)⟩
      refine ⟨Nat.le_succ _, Nat.le_succ _, ?_⟩
      intro id row hrec
      have hne : id ≠ s.nextId := Nat.ne_of_lt ((wf.records_dom id).mp (by simp [hrec]))
      exact ⟨row, by simp [execOp, addPlaced, Function.update_of_ne hne, hrec], rfl, rfl, fun _ hd => hd⟩
  | remove target =>
      rcases wellFormed_remove wf target with ⟨wf', hhor⟩
      refine ⟨wf', hhor, ?_, (by intro _ h; cases h), (by intro _ _ h; cases h)⟩
      cases hrec : s.records target with
      | none =>
          simp only [execOp, remove, hrec]
          exact occImmutable_refl s
      | some row =>
          cases hd : row.death with
          | some _ =>
              simp only [execOp, remove, hrec, hd]
              exact occImmutable_refl s
          | none =>
              simp only [execOp, remove, hrec, hd]
              refine ⟨le_rfl, Nat.le_succ _, ?_⟩
              intro id r₀ hr₀
              by_cases hEq : id = target
              · subst hEq
                rw [hrec] at hr₀; injection hr₀ with hr₀; subst hr₀
                refine ⟨{ row with death := some (s.clock + 1) }, by simp, rfl, rfl, ?_⟩
                intro d hdd; rw [hd] at hdd; cases hdd
              · exact ⟨r₀, by simp [Function.update_of_ne hEq, hr₀], rfl, rfl, fun _ hdd => hdd⟩
  | openReader =>
      rcases wellFormed_openReader wf with ⟨wf', hhor⟩
      exact ⟨wf', le_of_eq hhor.symm, occImmutable_refl s,
        (by intro _ h; cases h), (by intro _ _ h; cases h)⟩
  | cloneReader rid rewind =>
      rcases wellFormed_cloneReader wf rid rewind with ⟨wf', hhor⟩
      have hrec_eq : (cloneReader s rid rewind).2.1.records = s.records ∧
          (cloneReader s rid rewind).2.1.nextId = s.nextId ∧
          (cloneReader s rid rewind).2.1.clock = s.clock := by
        cases h : getReader s.readers rid <;> simp [cloneReader, h]
      exact ⟨wf', le_of_eq hhor.symm,
        ⟨le_of_eq hrec_eq.2.1.symm, le_of_eq hrec_eq.2.2.symm,
          fun id row hrec => ⟨row, by simp only [execOp]; rw [hrec_eq.1]; exact hrec, rfl, rfl, fun _ hd => hd⟩⟩,
        (by intro _ h; cases h), (by intro _ _ h; cases h)⟩
  | stepReader rid =>
      rcases wellFormed_stepReader wf rid with ⟨wf', hhor⟩
      have hrec_eq : (stepReader s rid).2.1.records = s.records ∧
          (stepReader s rid).2.1.nextId = s.nextId ∧
          (stepReader s rid).2.1.clock = s.clock := by
        cases h : getReader s.readers rid with
        | none => simp [stepReader, h]
        | some r =>
            cases hc : r.cursor with
            | none => simp [stepReader, h, hc]
            | some id =>
                by_cases hge : r.ceiling ≤ id
                · simp [stepReader, h, hc, hge]
                · simp only [stepReader, h, hc, hge, ↓reduceIte]
                  cases StampedSnapshots.atTime s.toStamped r.openTime id <;> simp
      exact ⟨wf', le_of_eq hhor.symm,
        ⟨le_of_eq hrec_eq.2.1.symm, le_of_eq hrec_eq.2.2.symm,
          fun id row hrec => ⟨row, by simp only [execOp]; rw [hrec_eq.1]; exact hrec, rfl, rfl, fun _ hd => hd⟩⟩,
        (by intro _ h; cases h), (by intro _ _ h; cases h)⟩
  | closeReader rid =>
      rcases wellFormed_closeReader wf rid with ⟨wf', hhor⟩
      have hrec_eq : (closeReader s rid).2.1.records = s.records ∧
          (closeReader s rid).2.1.nextId = s.nextId ∧
          (closeReader s rid).2.1.clock = s.clock := by
        cases h : getReader s.readers rid <;> simp [closeReader, h]
      exact ⟨wf', hhor,
        ⟨le_of_eq hrec_eq.2.1.symm, le_of_eq hrec_eq.2.2.symm,
          fun id row hrec => ⟨row, by simp only [execOp]; rw [hrec_eq.1]; exact hrec, rfl, rfl, fun _ hd => hd⟩⟩,
        (by intro _ h; cases h), (by intro _ _ h; cases h)⟩
  | relocate id pl =>
      rcases wellFormed_relocate wf id pl with ⟨wf', hhor⟩
      have hrec_eq : (relocate s id pl).2.1.records = s.records ∧
          (relocate s id pl).2.1.nextId = s.nextId ∧
          (relocate s id pl).2.1.clock = s.clock := by
        cases h : s.records id <;> simp [relocate, h]
      exact ⟨wf', le_of_eq hhor.symm,
        ⟨le_of_eq hrec_eq.2.1.symm, le_of_eq hrec_eq.2.2.symm,
          fun x row hrec => ⟨row, by simp only [execOp]; rw [hrec_eq.1]; exact hrec, rfl, rfl, fun _ hd => hd⟩⟩,
        (by intro _ h; cases h), (by intro _ _ h; cases h)⟩

theorem horizon_mono_step {s : System Value} (wf : WellFormed s) (op : Op Value) :
    horizon s ≤ horizon (execOp s op).2.1 :=
  (wellFormed_step wf op).2.1

theorem occId_immutable_step {s : System Value} (wf : WellFormed s) (op : Op Value) :
    OccImmutable s (execOp s op).2.1 :=
  (wellFormed_step wf op).2.2.1

theorem wellFormed_runOps {s : System Value} (wf : WellFormed s) (ops : List (Op Value)) :
    let s' := (runOps s ops).1
    WellFormed s' ∧ horizon s ≤ horizon s' ∧ OccImmutable s s' := by
  induction ops generalizing s with
  | nil => exact ⟨wf, le_rfl, occImmutable_refl s⟩
  | cons op ops ih =>
      rcases wellFormed_step wf op with ⟨wf1, hhor1, himm1, _, _⟩
      rcases ih wf1 with ⟨wf2, hhor2, himm2⟩
      exact ⟨wf2, hhor1.trans hhor2, occImmutable_trans himm1 himm2⟩

/-! ## Section 5: Eager FIFO Entry-Snapshot Reference & Theorem 2 -/

/-- Eager FIFO entry snapshot at `(openTime, ceiling)` in logical store `store`. -/
def entrySnapshot (store : StampedSnapshots.Store Value) (openTime ceiling : Nat) :
    List (Nat × Value) :=
  (List.range ceiling).filterMap (StampedSnapshots.atTime store openTime)

/-- Remaining linked IDs from cursor `cur` onward. -/
def linkedFrom (linked : List Nat) : Option Nat → List Nat
  | none => []
  | some id => linked.filter (id ≤ ·)

/-- Remaining deliverable `(occId, value)` pairs for reader `r` in system `s`. -/
def readerView (s : System Value) (r : Reader) : List (Nat × Value) :=
  ((linkedFrom s.linked r.cursor).filter (· < r.ceiling)).filterMap
    (StampedSnapshots.atTime s.toStamped r.openTime)

/-- Eager reference reader holding its full captured entry snapshot (for rewinds)
and its current remaining deliverable tail. -/
structure RefReader (Value : Type) where
  entrySnap : List (Nat × Value)
  remaining : List (Nat × Value)
derive_exposed_repr _root_.Mettapedia.Machines.Cursor.DenseStreamingCursor.RefReader
deriving instance DecidableEq for _root_.Mettapedia.Machines.Cursor.DenseStreamingCursor.RefReader

/-- Eager reference system retaining the exact captured FIFO entry snapshots. -/
structure RefSystem (Value : Type) where
  store : StampedSnapshots.Store Value
  readers : List (Nat × RefReader Value)
  nextReader : Nat

def refEmpty : RefSystem Value :=
  ⟨StampedSnapshots.empty, [], 0⟩

def getRefReader (rs : List (Nat × RefReader Value)) (rid : Nat) : Option (RefReader Value) :=
  match rs with
  | [] => none
  | (k, v) :: rest => if k = rid then some v else getRefReader rest rid

def updateRefReader (rs : List (Nat × RefReader Value)) (rid : Nat)
    (v' : RefReader Value) : List (Nat × RefReader Value) :=
  match rs with
  | [] => []
  | (k, v) :: rest => if k = rid then (k, v') :: rest else (k, v) :: updateRefReader rest rid v'

def eraseRefReader (rs : List (Nat × RefReader Value)) (rid : Nat) :
    List (Nat × RefReader Value) :=
  match rs with
  | [] => []
  | (k, v) :: rest => if k = rid then rest else (k, v) :: eraseRefReader rest rid

/-- Eager reference step: writes never touch reader lists, `openReader` captures
the full FIFO entry snapshot, `cloneReader` clones the captured snapshot (at
current position or rewound), `relocate` is a logical no-op, and `stepReader`
pops the remaining list head or returns `.exhausted`. -/
def refExecOp (ref : RefSystem Value) : Op Value → StepResult Value × RefSystem Value
  | .add v | .addPlaced v _ =>
      let id := ref.store.next
      (.added id, { ref with store := StampedSnapshots.add ref.store v })
  | .remove id =>
      let changed :=
        match ref.store.row id with
        | some row => row.death.isNone
        | none => false
      (.removed changed, { ref with store := StampedSnapshots.remove ref.store id })
  | .openReader =>
      let rid := ref.nextReader
      let snap := entrySnapshot ref.store ref.store.clock ref.store.next
      (.opened rid,
        { ref with
          readers := (rid, ⟨snap, snap⟩) :: ref.readers
          nextReader := rid + 1 })
  | .cloneReader rid rewind =>
      match getRefReader ref.readers rid with
      | none => (.missing, ref)
      | some rr =>
          let newRid := ref.nextReader
          let rr' := if rewind then ⟨rr.entrySnap, rr.entrySnap⟩ else rr
          (.opened newRid,
            { ref with
              readers := (newRid, rr') :: ref.readers
              nextReader := newRid + 1 })
  | .stepReader rid =>
      match getRefReader ref.readers rid with
      | none => (.missing, ref)
      | some rr =>
          match rr.remaining with
          | [] => (.exhausted, ref)
          | (id, val) :: rest =>
              (.deliver id val,
                { ref with readers := updateRefReader ref.readers rid { rr with remaining := rest } })
  | .closeReader rid =>
      match getRefReader ref.readers rid with
      | none => (.missing, ref)
      | some _ => (.closed, { ref with readers := eraseRefReader ref.readers rid })
  | .relocate id _ =>
      (.relocated (ref.store.row id).isSome, ref)

/-- Map an implementation reader to its logical reference state. -/
def toRefReader (s : System Value) (r : Reader) : RefReader Value :=
  ⟨entrySnapshot s.toStamped r.openTime r.ceiling, readerView s r⟩

/-- Lockstep simulation relation between `System Value` and `RefSystem Value`. -/
def Refines (s : System Value) (ref : RefSystem Value) : Prop :=
  WellFormed s ∧
  s.toStamped = ref.store ∧
  s.nextReader = ref.nextReader ∧
  s.readers.map (fun e => (e.1, toRefReader s e.2)) = ref.readers

theorem refines_empty : Refines (empty : System Value) (refEmpty : RefSystem Value) :=
  ⟨wellFormed_empty, rfl, rfl, rfl⟩

/-! ### Helper Lemmas for `readerView`, Rewind, and `toStamped` -/

theorem toStamped_addPlaced (s : System Value) (v : Value) (pl : PhysicalPlacement) :
    (addPlaced s v pl).2.1.toStamped = StampedSnapshots.add s.toStamped v := rfl

theorem toStamped_remove (s : System Value) (id : Nat) :
    (remove s id).2.1.toStamped = StampedSnapshots.remove s.toStamped id := by
  cases hrec : s.records id with
  | none => simp [remove, StampedSnapshots.remove, System.toStamped, hrec]
  | some row =>
      cases hd : row.death with
      | some _ => simp [remove, StampedSnapshots.remove, System.toStamped, hrec, hd]
      | none => simp [remove, StampedSnapshots.remove, System.toStamped, hrec, hd]

/-- Key completeness theorem for BOTH `openReader` and `cloneReader _ true`
(rewind!): for ANY `openTime ≥ horizon s` and `ceiling ≤ s.nextId`, starting at
`s.linked.head?` yields the exact eager FIFO `entrySnapshot s.toStamped openTime ceiling`! -/
theorem readerView_head_eq_entrySnapshot {s : System Value} (wf : WellFormed s)
    {openTime ceiling : Nat} (hhor : horizon s ≤ openTime) :
    readerView s ⟨openTime, ceiling, s.linked.head?⟩ =
      entrySnapshot s.toStamped openTime ceiling := by
  unfold readerView entrySnapshot
  have hlinked_from : linkedFrom s.linked s.linked.head? = s.linked := by
    cases hl : s.linked with
    | nil => rfl
    | cons a xs =>
        simp only [List.head?_cons, linkedFrom]
        have hsort := wf.linked_sorted
        rw [hl, List.pairwise_cons] at hsort
        rw [List.filter_eq_self]
        intro x hx
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact le_rfl
        · exact Nat.le_of_lt (hsort.1 x hxs)
  rw [hlinked_from]
  apply filterMap_eq_of_pairwise_lt (wf.linked_sorted.filter _) List.pairwise_lt_range
  · intro x hx
    exact List.mem_range.mpr (by simpa using (List.mem_filter.mp hx).2)
  · intro x hx hsome
    have hxlt : x < ceiling := List.mem_range.mp hx
    simp only [StampedSnapshots.atTime, Option.bind_eq_bind, System.toStamped] at hsome
    cases hrec : s.records x with
    | none => simp [hrec] at hsome
    | some row =>
        simp only [hrec, Option.bind_some] at hsome
        by_cases hvis : StampedSnapshots.visible openTime row = true
        · refine List.mem_filter.mpr ⟨?_, by simp [hxlt]⟩
          cases hd : row.death with
          | none => exact wf.complete_live x row hrec hd
          | some d =>
              simp only [StampedSnapshots.visible, hd, Option.map_some, Option.getD_some,
                Bool.and_eq_true, decide_eq_true_eq] at hvis
              have hgt : horizon s < d := Nat.lt_of_le_of_lt hhor hvis.2
              exact wf.retired_subset_linked x (wf.complete_post_horizon x row d hrec hd hgt)
        · simp [hvis] at hsome

theorem readerView_of_head {s : System Value} (wf : WellFormed s) :
    readerView s ⟨s.clock, s.nextId, s.linked.head?⟩ =
      entrySnapshot s.toStamped s.clock s.nextId :=
  readerView_head_eq_entrySnapshot wf (horizon_le_clock s)

theorem entrySnapshot_add (store : StampedSnapshots.Store Value) (v : Value)
    {openTime ceiling : Nat} (hceil : ceiling ≤ store.next) :
    entrySnapshot (StampedSnapshots.add store v) openTime ceiling =
      entrySnapshot store openTime ceiling := by
  unfold entrySnapshot
  apply List.filterMap_congr
  intro x hx
  have hxlt : x < store.next := Nat.lt_of_lt_of_le (List.mem_range.mp hx) hceil
  simp only [StampedSnapshots.atTime, StampedSnapshots.add_keeps_old_slot store v x hxlt]

theorem entrySnapshot_remove (store : StampedSnapshots.Store Value) (id : Nat)
    {openTime ceiling : Nat} (htime : openTime ≤ store.clock) :
    entrySnapshot (StampedSnapshots.remove store id) openTime ceiling =
      entrySnapshot store openTime ceiling := by
  unfold entrySnapshot
  apply List.filterMap_congr
  intro x _
  exact StampedSnapshots.remove_keeps_past store id openTime x htime

theorem readerView_unlink_invisible {s : System Value} {linked' : List Nat}
    {r : Reader} (hsub : ∀ x, x ∈ linked' → x ∈ s.linked)
    (hdrop : ∀ x ∈ s.linked, x ∉ linked' → StampedSnapshots.atTime s.toStamped r.openTime x = none)
    (hsort : s.linked.Pairwise (· < ·)) (hsort' : linked'.Pairwise (· < ·)) :
    ((linkedFrom linked' r.cursor).filter (· < r.ceiling)).filterMap
      (StampedSnapshots.atTime s.toStamped r.openTime) = readerView s r := by
  unfold readerView
  cases hcur : r.cursor with
  | none => rfl
  | some c =>
      simp only [linkedFrom]
      apply filterMap_eq_of_pairwise_lt ((hsort'.filter _).filter _) ((hsort.filter _).filter _)
      · intro x hx
        simp only [List.mem_filter, decide_eq_true_eq] at hx ⊢
        exact ⟨⟨hsub x hx.1.1, hx.1.2⟩, hx.2⟩
      · intro x hx hsome
        simp only [List.mem_filter, decide_eq_true_eq] at hx ⊢
        refine ⟨⟨?_, hx.1.2⟩, hx.2⟩
        by_contra hnout
        have hnone := hdrop x hx.1.1 hnout
        simp [hnone] at hsome

theorem atTime_none_of_dead_le_openTime {s : System Value} {id openTime : Nat}
    (hdead : isDeadAtOrBefore s.records (horizon s) id = true)
    (hle : horizon s ≤ openTime) :
    StampedSnapshots.atTime s.toStamped openTime id = none := by
  rcases (isDeadAtOrBefore_eq_true_iff s.records (horizon s) id).mp hdead with ⟨row, d, hrec, hd, hdh⟩
  have hdle : d ≤ openTime := hdh.trans hle
  simp [StampedSnapshots.atTime, System.toStamped, hrec, StampedSnapshots.visible, hd,
    show ¬ (openTime < d) by omega]

theorem readerView_step_cons {s : System Value} (wf : WellFormed s) {r : Reader} {id : Nat}
    (hcur : r.cursor = some id) (hid_link : id ∈ s.linked) (hlt : id < r.ceiling) :
    let tailIds := (linkedFrom s.linked (boundedNext s.linked id r.ceiling)).filter (· < r.ceiling)
    (linkedFrom s.linked r.cursor).filter (· < r.ceiling) = id :: tailIds := by
  intro tailIds
  rw [hcur]
  simp only [linkedFrom]
  have hsort_l : ((s.linked.filter (id ≤ ·)).filter (· < r.ceiling)).Pairwise (· < ·) :=
    (wf.linked_sorted.filter _).filter _
  have htail_sort : tailIds.Pairwise (· < ·) := by
    unfold tailIds
    cases boundedNext s.linked id r.ceiling with
    | none => exact List.Pairwise.nil
    | some nxt => exact (wf.linked_sorted.filter _).filter _
  have htail_mem : ∀ x, x ∈ tailIds ↔ x ∈ s.linked ∧ id < x ∧ x < r.ceiling := by
    intro x
    unfold tailIds boundedNext
    cases hnxt : nextInLinked s.linked id with
    | none =>
        simp only [linkedFrom, List.filter_nil, List.not_mem_nil, false_iff]
        rintro ⟨hx, hidx, _⟩
        exact (nextInLinked_spec wf.linked_sorted).2 hid_link hnxt x hx hidx
    | some nxt =>
        rcases (nextInLinked_spec wf.linked_sorted).1 nxt hnxt with ⟨_, hid_nxt, hmin⟩
        by_cases hnc : nxt < r.ceiling
        · simp only [hnc, ↓reduceIte, linkedFrom, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨hx, hnx⟩, hxc⟩
            exact ⟨hx, Nat.lt_of_lt_of_le hid_nxt hnx, hxc⟩
          · rintro ⟨hx, hidx, hxc⟩
            exact ⟨⟨hx, hmin x hx hidx⟩, hxc⟩
        · simp only [hnc, ↓reduceIte, linkedFrom, List.filter_nil, List.not_mem_nil, false_iff]
          rintro ⟨hx, hidx, hxc⟩
          have := hmin x hx hidx
          omega
  have hcons_sort : (id :: tailIds).Pairwise (· < ·) := by
    rw [List.pairwise_cons]
    exact ⟨fun x hx => (htail_mem x).mp hx |>.2.1, htail_sort⟩
  apply pairwise_lt_eq_of_mem_iff hsort_l hcons_sort
  intro x
  simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons, htail_mem]
  constructor
  · rintro ⟨⟨hx, hge⟩, hxc⟩
    rcases Nat.eq_or_lt_of_le hge with rfl | hgt
    · exact Or.inl rfl
    · exact Or.inr ⟨hx, hgt, hxc⟩
  · rintro (rfl | ⟨hx, hgt, hxc⟩)
    · exact ⟨⟨hid_link, le_rfl⟩, hlt⟩
    · exact ⟨⟨hx, Nat.le_of_lt hgt⟩, hxc⟩

theorem getRefReader_map {s : System Value} {rs : List (Nat × Reader)} (rid : Nat) :
    getRefReader (rs.map (fun e => (e.1, toRefReader s e.2))) rid =
      (getReader rs rid).map (toRefReader s) := by
  induction rs with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨k, r⟩
      simp only [List.map_cons, getRefReader, getReader]
      split <;> simp [ih]

theorem updateRefReader_map {s : System Value} {rs : List (Nat × Reader)} (rid : Nat)
    (r' : Reader) :
    (updateReader rs rid r').map (fun e => (e.1, toRefReader s e.2)) =
      updateRefReader (rs.map (fun e => (e.1, toRefReader s e.2))) rid (toRefReader s r') := by
  induction rs with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨k, r⟩
      simp only [updateReader, List.map_cons, updateRefReader]
      split <;> simp [ih]

theorem eraseRefReader_map {s : System Value} {rs : List (Nat × Reader)} (rid : Nat) :
    (eraseReader rs rid).map (fun e => (e.1, toRefReader s e.2)) =
      eraseRefReader (rs.map (fun e => (e.1, toRefReader s e.2))) rid := by
  induction rs with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨k, r⟩
      simp only [eraseReader, List.map_cons, eraseRefReader]
      split <;> simp [ih]

/-- Helper for `add` / `addPlaced` refinement. -/
private theorem refines_addPlaced {s : System Value} {ref : RefSystem Value}
    (href : Refines s ref) (v : Value) (pl : PhysicalPlacement) :
    (addPlaced s v pl).1 = ref.store.next ∧
    Refines (addPlaced s v pl).2.1 { ref with store := StampedSnapshots.add ref.store v } := by
  rcases href with ⟨wf, hstore, hnr, hreaders⟩
  have hwf' := (wellFormed_addPlaced wf v pl).1
  have hnext : s.nextId = ref.store.next := congrArg StampedSnapshots.Store.next hstore
  refine ⟨hnext, hwf', by rw [toStamped_addPlaced, hstore], hnr, ?_⟩
  rw [← hreaders]
  apply List.map_congr_left
  intro ⟨k, r⟩ hmem
  simp only [Prod.mk.injEq, true_and, toRefReader]
  have hceil : r.ceiling ≤ s.nextId := (wf.readers_admissible (k, r) hmem).2
  congr 1
  · exact entrySnapshot_add s.toStamped v hceil
  · unfold readerView
    have hfilt : (linkedFrom (s.linked ++ [s.nextId]) r.cursor).filter (· < r.ceiling) =
        (linkedFrom s.linked r.cursor).filter (· < r.ceiling) := by
      cases hcur : r.cursor with
      | none => rfl
      | some c =>
          simp only [linkedFrom, List.filter_append, List.filter_cons, List.filter_nil]
          have hnot : ¬ (s.nextId < r.ceiling) := by omega
          by_cases hc : c ≤ s.nextId
          · simp [hc, hnot]
          · simp [hc]
    simp only [addPlaced]
    rw [hfilt]
    apply List.filterMap_congr
    intro x hx
    have hxlt : x < s.nextId := Nat.lt_of_lt_of_le (by
      have := (List.mem_filter.mp hx).2; simpa using this) hceil
    have hne : x ≠ s.nextId := Nat.ne_of_lt hxlt
    simp [StampedSnapshots.atTime, System.toStamped, Function.update_of_ne hne]

/-- Lockstep stuttering simulation for a single operation:
- On `.skip`, the reference stutters (`Refines s' ref`) and consumes nothing.
- On every non-skip operation, `(execOp s op).1 = (refExecOp ref op).1` and
  `Refines s' ref'`. -/
theorem refines_execOp {s : System Value} {ref : RefSystem Value}
    (href : Refines s ref) (op : Op Value) :
    if (execOp s op).1.isSkip then
      Refines (execOp s op).2.1 ref
    else
      (execOp s op).1 = (refExecOp ref op).1 ∧
      Refines (execOp s op).2.1 (refExecOp ref op).2 := by
  rcases href with ⟨wf, hstore, hnr, hreaders⟩
  have href : Refines s ref := ⟨wf, hstore, hnr, hreaders⟩
  cases op with
  | add v =>
      rcases refines_addPlaced href v ⟨.ordinary, s.nextId⟩ with ⟨hid, hrf⟩
      simpa [execOp, add, refExecOp, StepResult.isSkip, hid] using hrf
  | addPlaced v pl =>
      rcases refines_addPlaced href v pl with ⟨hid, hrf⟩
      simpa [execOp, refExecOp, StepResult.isSkip, hid] using hrf
  | remove target =>
      simp only [execOp, refExecOp, StepResult.isSkip, Bool.false_eq_true, ↓reduceIte]
      have hwf' := (wellFormed_remove wf target).1
      have hrow_eq : s.records target = ref.store.row target :=
        congrFun (congrArg StampedSnapshots.Store.row hstore) target
      have hres_eq : (remove s target).1 =
          match ref.store.row target with
          | some row => row.death.isNone
          | none => false := by
        rw [← hrow_eq]
        cases hrec : s.records target with
        | none => simp [remove, hrec]
        | some row => cases hd : row.death <;> simp [remove, hrec, hd]
      have hnr_rem : (remove s target).2.1.nextReader = s.nextReader := by
        cases hrec : s.records target with
        | none => simp [remove, hrec]
        | some row => cases hd : row.death <;> simp [remove, hrec, hd]
      have hreaders_rem : (remove s target).2.1.readers = s.readers := by
        cases hrec : s.records target with
        | none => simp [remove, hrec]
        | some row => cases hd : row.death <;> simp [remove, hrec, hd]
      refine ⟨by rw [hres_eq], hwf', by rw [toStamped_remove, hstore], by rw [hnr_rem, hnr], ?_⟩
      rw [hreaders_rem, ← hreaders]
      apply List.map_congr_left
      intro ⟨k, r⟩ hmem
      simp only [Prod.mk.injEq, true_and, toRefReader]
      have htime : r.openTime ≤ s.clock := (wf.readers_admissible (k, r) hmem).1
      congr 1
      · rw [toStamped_remove]
        exact entrySnapshot_remove s.toStamped target htime
      · cases hrec : s.records target with
        | none => simp [remove, hrec]
        | some row =>
            cases hd : row.death with
            | some _ => simp [remove, hrec, hd]
            | none =>
                simp only [remove, hrec, hd]
                set clock' := s.clock + 1
                set records' := Function.update s.records target (some { row with death := some clock' })
                set retired1 := s.retired ++ [target]
                set h' := horizonOf clock' s.readers
                have htarget_linked : target ∈ s.linked := wf.complete_live target row hrec hd
                have htarget_nret : target ∉ s.retired := by
                  intro hin
                  rcases wf.retired_death_gt_horizon target hin with ⟨r', d', hr', hd', _⟩
                  rw [hrec] at hr'; injection hr' with hr'; subst hr'; rw [hd] at hd'; cases hd'
                have hret1_nodup : retired1.Nodup := by
                  rw [List.nodup_append]
                  refine ⟨wf.retired_nodup, List.nodup_singleton _, ?_⟩
                  intro a ha b hb hEq
                  have hbEq : b = target := List.mem_singleton.mp hb
                  subst b; subst a; exact htarget_nret ha
                have hret1_sub : ∀ id ∈ retired1, id ∈ s.linked := by
                  intro id hid
                  rcases List.mem_append.mp hid with hid | hmem'
                  · exact wf.retired_subset_linked id hid
                  · have hidEq : id = target := List.mem_singleton.mp hmem'
                    subst id; exact htarget_linked
                have hret1_dead : ∀ id ∈ retired1, ∃ r' d', records' id = some r' ∧ r'.death = some d' := by
                  intro id hid
                  rcases List.mem_append.mp hid with hid | hmem'
                  · have hne : id ≠ target := fun hEq => htarget_nret (hEq ▸ hid)
                    rcases wf.retired_death_gt_horizon id hid with ⟨r', d', hr', hd', _⟩
                    exact ⟨r', d', by simp [records', Function.update_of_ne hne, hr'], hd'⟩
                  · have hidEq : id = target := List.mem_singleton.mp hmem'
                    subst id
                    exact ⟨{ row with death := some clock' }, clock', by simp [records'], rfl⟩
                have hret1_sort : retired1.Pairwise (fun a b =>
                    ∃ ra da rb db, records' a = some ra ∧ ra.death = some da ∧
                      records' b = some rb ∧ rb.death = some db ∧ da < db) := by
                  rw [List.pairwise_append]
                  refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
                  · apply wf.retired_death_sorted.imp_of_mem
                    intro a b ha hb ⟨ra, da, rb, db, hra, hda, hrb, hdb, hlt⟩
                    have hna : a ≠ target := fun hEq => htarget_nret (hEq ▸ ha)
                    have hnb : b ≠ target := fun hEq => htarget_nret (hEq ▸ hb)
                    exact ⟨ra, da, rb, db, by simp [records', Function.update_of_ne hna, hra], hda,
                      by simp [records', Function.update_of_ne hnb, hrb], hdb, hlt⟩
                  · intro a ha b hb
                    have hbEq : b = target := List.mem_singleton.mp hb
                    subst b
                    have hna : a ≠ target := fun hEq => htarget_nret (hEq ▸ ha)
                    rcases wf.retired_death_gt_horizon a ha with ⟨ra, da, hra, hda, _⟩
                    have hdale : da ≤ s.clock := (wf.records_stamps a ra hra).2 da hda |>.2
                    exact ⟨ra, da, { row with death := some clock' }, clock',
                      by simp [records', Function.update_of_ne hna, hra], hda,
                      by simp [records'], rfl, Nat.lt_succ_of_le hdale⟩
                have hrc := reclaimCore_spec records' s.readers h' s.linked retired1
                  wf.linked_sorted hret1_nodup hret1_sub hret1_dead hret1_sort
                dsimp only at hrc
                rcases hrc with ⟨h1, h2, _, _, _, _, _, _, h9, _, _, _, _, _⟩
                simp only [reclaim]
                set s_mid : System Value :=
                  { clock := clock', nextId := s.nextId, records := records',
                    placement := s.placement, linked := s.linked, retired := retired1,
                    readers := s.readers, nextReader := s.nextReader }
                have hat_eq : ∀ x, StampedSnapshots.atTime s_mid.toStamped r.openTime x =
                    StampedSnapshots.atTime s.toStamped r.openTime x := by
                  intro x
                  have hrem : s_mid.toStamped = StampedSnapshots.remove s.toStamped target := by
                    simp [s_mid, System.toStamped, StampedSnapshots.remove, hrec, hd, records', clock']
                  rw [hrem]
                  exact StampedSnapshots.remove_keeps_past s.toStamped target r.openTime x htime
                have hdrop_inv : ∀ x ∈ s.linked, x ∉ (reclaimCore records' s.readers h' s.linked retired1).1 →
                    StampedSnapshots.atTime s_mid.toStamped r.openTime x = none := by
                  intro x hx hnout
                  rcases h9 x hx hnout with ⟨_, hdead', _⟩
                  have hhor_le : h' ≤ r.openTime := horizonOf_le_mem clock' s.readers hmem
                  exact atTime_none_of_dead_le_openTime (s := s_mid) hdead' hhor_le
                have hstep1 := readerView_unlink_invisible (s := s_mid)
                  (linked' := (reclaimCore records' s.readers h' s.linked retired1).1)
                  (r := r) h2 hdrop_inv wf.linked_sorted h1
                change readerView
                    { clock := clock', nextId := s.nextId, records := records',
                      placement := s.placement,
                      linked := (reclaimCore records' s.readers h' s.linked retired1).1,
                      retired := (reclaimCore records' s.readers h' s.linked retired1).2.1,
                      readers := s.readers, nextReader := s.nextReader } r = readerView s r
                calc
                  readerView
                    { clock := clock', nextId := s.nextId, records := records',
                      placement := s.placement,
                      linked := (reclaimCore records' s.readers h' s.linked retired1).1,
                      retired := (reclaimCore records' s.readers h' s.linked retired1).2.1,
                      readers := s.readers, nextReader := s.nextReader } r
                      = readerView s_mid r := hstep1
                  _ = readerView s r := by
                      unfold readerView
                      apply List.filterMap_congr
                      intro x _; exact hat_eq x
  | openReader =>
      simp only [execOp, refExecOp, StepResult.isSkip, Bool.false_eq_true, ↓reduceIte]
      have hwf' := (wellFormed_openReader wf).1
      refine ⟨by simp [openReader, hnr], hwf', hstore, by simp [openReader, hnr], ?_⟩
      simp only [openReader, List.map_cons]
      have hv : readerView
          { s with
            readers := (s.nextReader, ⟨s.clock, s.nextId, s.linked.head?⟩) :: s.readers,
            nextReader := s.nextReader + 1 }
          ⟨s.clock, s.nextId, s.linked.head?⟩ =
          entrySnapshot s.toStamped s.clock s.nextId := by
        simpa [readerView, System.toStamped] using readerView_of_head wf
      have hst' : ({ s with
          readers := (s.nextReader, ⟨s.clock, s.nextId, s.linked.head?⟩) :: s.readers,
          nextReader := s.nextReader + 1 } : System Value).toStamped = s.toStamped := rfl
      rw [← hreaders]
      congr 1
      · simp only [Prod.mk.injEq, toRefReader]
        have hc : s.clock = ref.store.clock := congrArg StampedSnapshots.Store.clock hstore
        have hn : s.nextId = ref.store.next := congrArg StampedSnapshots.Store.next hstore
        refine ⟨hnr, ?_⟩
        rw [hv, hst', hstore, hc, hn]
  | cloneReader rid rewind =>
      have hwf' := (wellFormed_cloneReader wf rid rewind).1
      cases hget : getReader s.readers rid with
      | none =>
          have href_get : getRefReader ref.readers rid = none := by
            rw [← hreaders, getRefReader_map, hget]; rfl
          simp only [execOp, cloneReader, hget, StepResult.isSkip, Bool.false_eq_true, ↓reduceIte,
            refExecOp, href_get]
          exact ⟨trivial, wf, hstore, hnr, hreaders⟩
      | some r =>
          have hr_mem : (rid, r) ∈ s.readers := getReader_mem hget
          have href_get : getRefReader ref.readers rid = some (toRefReader s r) := by
            rw [← hreaders, getRefReader_map, hget]; rfl
          simp only [execOp, cloneReader, hget, StepResult.isSkip, Bool.false_eq_true, ↓reduceIte,
            refExecOp, href_get]
          have hwf_this : WellFormed { s with
              readers := (s.nextReader, if rewind then { r with cursor := s.linked.head? } else r) :: s.readers,
              nextReader := s.nextReader + 1 } := by
            simpa [cloneReader, hget] using hwf'
          refine ⟨by rw [hnr], hwf_this, hstore, by rw [hnr], ?_⟩
          simp only [List.map_cons]
          rw [hnr, ← hreaders]
          congr 1
          · congr 1
            cases rewind with
            | false => rfl
            | true =>
                simp only [↓reduceIte, toRefReader]
                congr 1
                simpa [readerView, System.toStamped] using
                  readerView_head_eq_entrySnapshot wf (horizon_le_openTime s hr_mem) (ceiling := r.ceiling)
  | stepReader rid =>
      have hwf' := (wellFormed_stepReader wf rid).1
      have hite_fst : ∀ (c : Bool) (a b : List Nat),
          (if c = true then (a, 1) else (b, 0)).1 = if c = true then a else b := by
        intro c a b; cases c <;> rfl
      cases hget : getReader s.readers rid with
      | none =>
          have href_get : getRefReader ref.readers rid = none := by
            rw [← hreaders, getRefReader_map, hget]; rfl
          simp only [execOp, stepReader, hget, StepResult.isSkip, Bool.false_eq_true, ↓reduceIte,
            refExecOp, href_get]
          exact ⟨trivial, wf, hstore, hnr, hreaders⟩
      | some r =>
          have href_get : getRefReader ref.readers rid = some (toRefReader s r) := by
            rw [← hreaders, getRefReader_map, hget]; rfl
          cases hcur : r.cursor with
          | none =>
              have hview_nil : readerView s r = [] := by simp [readerView, linkedFrom, hcur]
              simp only [execOp, stepReader, hget, hcur, StepResult.isSkip, Bool.false_eq_true, ↓reduceIte,
                refExecOp, href_get, toRefReader, hview_nil]
              exact ⟨trivial, wf, hstore, hnr, hreaders⟩
          | some id =>
              have hr_mem : (rid, r) ∈ s.readers := getReader_mem hget
              have hid_link : id ∈ s.linked := wf.readers_cursor_linked (rid, r) hr_mem id hcur
              simp only [execOp, stepReader, hget, hcur]
              by_cases hge : r.ceiling ≤ id
              · simp only [hge, ↓reduceIte, StepResult.isSkip, Bool.false_eq_true, hite_fst]
                have hview_nil : readerView s r = [] := by
                  unfold readerView
                  rw [hcur]
                  have hfilt_nil : ((linkedFrom s.linked (some id)).filter (· < r.ceiling)) = [] := by
                    rw [List.filter_eq_nil_iff]
                    intro x hx
                    have hxge : id ≤ x := by simpa [linkedFrom] using (List.mem_filter.mp hx).2
                    simp [show ¬ (x < r.ceiling) by omega]
                  rw [hfilt_nil]; rfl
                set readers' := updateReader s.readers rid { r with cursor := none }
                set linked' :=
                  if decide (id ∈ s.linked) && isDeadAtOrBefore s.records (horizon s) id && !isPinned readers' id then
                    s.linked.filter (· != id)
                  else
                    s.linked
                have hwf_this : WellFormed { s with linked := linked', readers := readers' } :=
                  (wellFormed_advanceCursor wf hget hcur none (fun _ h => by cases h)).1
                simp only [refExecOp, href_get, toRefReader, hview_nil]
                refine ⟨trivial, hwf_this, hstore, hnr, ?_⟩
                change readers'.map (fun e => (e.1, toRefReader { s with linked := linked', readers := readers' } e.2)) = ref.readers
                rw [← hreaders]
                have hview_unlink : ∀ e ∈ readers',
                    toRefReader { s with linked := linked', readers := readers' } e.2 =
                      toRefReader s e.2 := by
                  intro ⟨k, v⟩ hmem'
                  simp only [toRefReader]; congr 1
                  have hle_h : horizon s ≤ v.openTime := by
                    rcases (mem_updateReader_iff wf.readers_nodup).mp hmem' with ⟨_, hold⟩ | ⟨hk, hv, _⟩
                    · exact horizon_le_openTime s hold
                    · subst k; subst v; exact horizon_le_openTime s hr_mem
                  by_cases hunlink : (decide (id ∈ s.linked) && isDeadAtOrBefore s.records (horizon s) id && !isPinned readers' id) = true
                  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hunlink
                    have hl' : linked' = s.linked.filter (· != id) := by
                      simp [linked', hunlink.1.1, hunlink.1.2, hunlink.2]
                    apply readerView_unlink_invisible (s := s) (linked' := linked') (r := v)
                    · intro x hx; rw [hl'] at hx; exact (List.mem_filter.mp hx).1
                    · intro x hx hnout
                      rw [hl'] at hnout
                      have hxEq : x = id := by
                        by_contra hne
                        exact hnout (List.mem_filter.mpr ⟨hx, bne_iff_ne.mpr hne⟩)
                      subst hxEq
                      exact atTime_none_of_dead_le_openTime hunlink.1.2 hle_h
                    · exact wf.linked_sorted
                    · rw [hl']; exact wf.linked_sorted.filter _
                  · have hl' : linked' = s.linked := by simp [linked', hunlink]
                    simp [readerView, hl', System.toStamped]
                have hmap_eq : readers'.map (fun e => (e.1, toRefReader { s with linked := linked', readers := readers' } e.2)) =
                    readers'.map (fun e => (e.1, toRefReader s e.2)) :=
                  List.map_congr_left (fun e he => by simp [hview_unlink e he])
                rw [hmap_eq]
                dsimp only [readers']
                rw [updateRefReader_map]
                have hsame_rr : toRefReader s { r with cursor := none } = toRefReader s r := by
                  simp only [toRefReader, hview_nil]
                  rfl
                rw [hsame_rr]
                have hupd_id : ∀ (rs : List (Nat × Reader)), (rs.map Prod.fst).Nodup →
                    getReader rs rid = some r →
                    updateRefReader (rs.map (fun e => (e.1, toRefReader s e.2))) rid (toRefReader s r) =
                      rs.map (fun e => (e.1, toRefReader s e.2)) := by
                  intro rs
                  induction rs with
                  | nil => intro _ hg; simp [getReader] at hg
                  | cons hd rest ih =>
                      intro hnd hg
                      rcases hd with ⟨k, v⟩
                      simp only [List.map_cons, updateRefReader, getReader] at hg ⊢
                      by_cases hk : k = rid
                      · subst k
                        simp only [↓reduceIte, Option.some.injEq] at hg
                        subst v; simp
                      · simp only [hk, ↓reduceIte] at hg ⊢
                        congr 1
                        exact ih (List.nodup_cons.mp hnd).2 hg
                exact hupd_id s.readers wf.readers_nodup hget
              · simp only [hge, ↓reduceIte]
                have hlt : id < r.ceiling := Nat.lt_of_not_le hge
                set nextCur := boundedNext s.linked id r.ceiling
                set readers' := updateReader s.readers rid { r with cursor := nextCur }
                set linked' :=
                  if decide (id ∈ s.linked) && isDeadAtOrBefore s.records (horizon s) id && !isPinned readers' id then
                    s.linked.filter (· != id)
                  else
                    s.linked
                have hwf_this : WellFormed { s with linked := linked', readers := readers' } := by
                  have h := wellFormed_advanceCursor wf hget hcur nextCur
                    (fun nxt hnxt =>
                      let ⟨hm, hlt', _⟩ := boundedNext_mem wf.linked_sorted hnxt
                      ⟨hm, Nat.ne_of_gt hlt'⟩)
                  exact h.1
                have hview_unlink : ∀ e ∈ readers',
                    toRefReader { s with linked := linked', readers := readers' } e.2 =
                      toRefReader s e.2 := by
                  intro ⟨k, v⟩ hmem'
                  simp only [toRefReader]; congr 1
                  have hle_h : horizon s ≤ v.openTime := by
                    rcases (mem_updateReader_iff wf.readers_nodup).mp hmem' with ⟨_, hold⟩ | ⟨hk, hv, _⟩
                    · exact horizon_le_openTime s hold
                    · subst k; subst v; exact horizon_le_openTime s hr_mem
                  by_cases hunlink : (decide (id ∈ s.linked) && isDeadAtOrBefore s.records (horizon s) id && !isPinned readers' id) = true
                  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hunlink
                    have hl' : linked' = s.linked.filter (· != id) := by
                      simp [linked', hunlink.1.1, hunlink.1.2, hunlink.2]
                    apply readerView_unlink_invisible (s := s) (linked' := linked') (r := v)
                    · intro x hx; rw [hl'] at hx; exact (List.mem_filter.mp hx).1
                    · intro x hx hnout
                      rw [hl'] at hnout
                      have hxEq : x = id := by
                        by_contra hne
                        exact hnout (List.mem_filter.mpr ⟨hx, bne_iff_ne.mpr hne⟩)
                      subst hxEq
                      exact atTime_none_of_dead_le_openTime hunlink.1.2 hle_h
                    · exact wf.linked_sorted
                    · rw [hl']; exact wf.linked_sorted.filter _
                  · have hl' : linked' = s.linked := by simp [linked', hunlink]
                    simp [readerView, hl', System.toStamped]
                have hmap_eq : readers'.map (fun e => (e.1, toRefReader { s with linked := linked', readers := readers' } e.2)) =
                    updateRefReader (s.readers.map (fun e => (e.1, toRefReader s e.2))) rid
                      (toRefReader s { r with cursor := nextCur }) := by
                  rw [← updateRefReader_map]
                  exact List.map_congr_left (fun e he => by simp [hview_unlink e he])
                have hcons := readerView_step_cons wf hcur hid_link hlt
                have hview_split : readerView s r =
                    (id :: (linkedFrom s.linked nextCur).filter (· < r.ceiling)).filterMap
                      (StampedSnapshots.atTime s.toStamped r.openTime) := by
                  unfold readerView; rw [hcons]
                cases hat : StampedSnapshots.atTime s.toStamped r.openTime id with
                | none =>
                    simp only [StepResult.isSkip, ↓reduceIte, hite_fst]
                    have hrr_same : toRefReader s { r with cursor := nextCur } = toRefReader s r := by
                      simp only [toRefReader]; congr 1
                      rw [hview_split, List.filterMap_cons, hat]; rfl
                    refine ⟨hwf_this, hstore, hnr, ?_⟩
                    change readers'.map (fun e => (e.1, toRefReader { s with linked := linked', readers := readers' } e.2)) = ref.readers
                    rw [hmap_eq, hrr_same, ← hreaders]
                    have hupd_id : ∀ (rs : List (Nat × Reader)), (rs.map Prod.fst).Nodup →
                        getReader rs rid = some r →
                        updateRefReader (rs.map (fun e => (e.1, toRefReader s e.2))) rid (toRefReader s r) =
                          rs.map (fun e => (e.1, toRefReader s e.2)) := by
                      intro rs
                      induction rs with
                      | nil => intro _ hg; simp [getReader] at hg
                      | cons hd rest ih =>
                          intro hnd hg
                          rcases hd with ⟨k, v⟩
                          simp only [List.map_cons, updateRefReader, getReader] at hg ⊢
                          by_cases hk : k = rid
                          · subst k
                            simp only [↓reduceIte, Option.some.injEq] at hg
                            subst v; simp
                          · simp only [hk, ↓reduceIte] at hg ⊢
                            congr 1
                            exact ih (List.nodup_cons.mp hnd).2 hg
                    exact hupd_id s.readers wf.readers_nodup hget
                | some pair =>
                    rcases pair with ⟨occ, val⟩
                    simp only [StepResult.isSkip, Bool.false_eq_true, ↓reduceIte, hite_fst]
                    have hview_cons : readerView s r =
                        (occ, val) :: readerView s { r with cursor := nextCur } := by
                      rw [hview_split, List.filterMap_cons, hat]; rfl
                    simp only [refExecOp, href_get, toRefReader, hview_cons]
                    refine ⟨trivial, hwf_this, hstore, hnr, ?_⟩
                    change readers'.map (fun e => (e.1, toRefReader { s with linked := linked', readers := readers' } e.2)) = _
                    rw [hmap_eq, ← hreaders]
                    rfl
  | closeReader rid =>
      have hwf' := (wellFormed_closeReader wf rid).1
      have hite_fst : ∀ (c : Bool) (a b : List Nat),
          (if c = true then (a, 1) else (b, 0)).1 = if c = true then a else b := by
        intro c a b; cases c <;> rfl
      cases hget : getReader s.readers rid with
      | none =>
          have href_get : getRefReader ref.readers rid = none := by
            rw [← hreaders, getRefReader_map, hget]; rfl
          simp only [execOp, closeReader, hget, StepResult.isSkip, Bool.false_eq_true, ↓reduceIte,
            refExecOp, href_get]
          exact ⟨trivial, wf, hstore, hnr, hreaders⟩
      | some r =>
          have href_get : getRefReader ref.readers rid = some (toRefReader s r) := by
            rw [← hreaders, getRefReader_map, hget]; rfl
          simp only [execOp, closeReader, hget, StepResult.isSkip, Bool.false_eq_true, ↓reduceIte, refExecOp]
          set readers' := eraseReader s.readers rid
          set h' := horizonOf s.clock readers'
          have hret_dead : ∀ id ∈ s.retired, ∃ row d, s.records id = some row ∧ row.death = some d := by
            intro id hid
            rcases wf.retired_death_gt_horizon id hid with ⟨row, d, hrec, hd, _⟩
            exact ⟨row, d, hrec, hd⟩
          have hrc := reclaimCore_spec s.records readers' h' s.linked s.retired
            wf.linked_sorted wf.retired_nodup wf.retired_subset_linked hret_dead wf.retired_death_sorted
          dsimp only at hrc
          rcases hrc with ⟨_, h2, _, _, _, _, _, _, h9, _, _, _, _, _⟩
          set linked1 := (reclaimCore s.records readers' h' s.linked s.retired).1
          set retired1 := (reclaimCore s.records readers' h' s.linked s.retired).2.1
          set linked2 :=
            match r.cursor with
            | none => linked1
            | some cid =>
                if decide (cid ∈ linked1) && isDeadAtOrBefore s.records h' cid && !isPinned readers' cid then
                  linked1.filter (· != cid)
                else
                  linked1
          have hclose_eq :
              { s with linked := linked2, retired := retired1, readers := readers' } =
                (closeReader s rid).2.1 := by
            simp only [closeReader, hget, reclaim, linked2, linked1, retired1, readers', h']
            cases hrcur : r.cursor with
            | none => rfl
            | some cid => simp only [hite_fst]; rfl
          have hwf_this : WellFormed { s with linked := linked2, retired := retired1, readers := readers' } := by
            rw [hclose_eq]; exact hwf'
          have hsub2 : ∀ x ∈ linked2, x ∈ s.linked := by
            intro x hx
            cases hrcur : r.cursor with
            | none => simp only [linked2, hrcur] at hx; exact h2 x hx
            | some cid =>
                simp only [linked2, hrcur] at hx
                split at hx
                · exact h2 x (List.mem_filter.mp hx).1
                · exact h2 x hx
          have hdrop2 : ∀ x ∈ s.linked, x ∉ linked2 → isDeadAtOrBefore s.records h' x = true := by
            intro x hx hnout
            by_cases hx1 : x ∈ linked1
            · cases hrcur : r.cursor with
              | none => simp only [linked2, hrcur] at hnout; exact absurd hx1 hnout
              | some cid =>
                  simp only [linked2, hrcur] at hnout
                  split at hnout
                  · rename_i hunl
                    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hunl
                    have hxEq : x = cid := by
                      by_contra hne
                      exact hnout (List.mem_filter.mpr ⟨hx1, bne_iff_ne.mpr hne⟩)
                    subst hxEq; exact hunl.1.2
                  · exact absurd hx1 hnout
            · exact (h9 x hx hx1).2.1
          simp only [href_get, reclaim]
          have hs_close :
              ({ s with
                  linked := (match r.cursor with
                    | none => (linked1, 0)
                    | some cid =>
                        if decide (cid ∈ linked1) && isDeadAtOrBefore s.records h' cid && !isPinned readers' cid then
                          (linked1.filter (· != cid), 1)
                        else (linked1, 0)).1,
                  retired := retired1, readers := readers' } : System Value) =
                { s with linked := linked2, retired := retired1, readers := readers' } := by
            cases hrcur : r.cursor with
            | none => simp only [linked2, hrcur]
            | some cid => simp only [linked2, hrcur, hite_fst]
          refine ⟨trivial, ?_⟩
          change Refines
              ({ s with
                linked := (match r.cursor with
                  | none => (linked1, 0)
                  | some cid =>
                      if decide (cid ∈ linked1) && isDeadAtOrBefore s.records h' cid && !isPinned readers' cid then
                        (linked1.filter (· != cid), 1)
                      else (linked1, 0)).1,
                retired := retired1, readers := readers' })
              { ref with readers := eraseRefReader ref.readers rid }
          rw [hs_close]
          refine ⟨hwf_this, hstore, hnr, ?_⟩
          rw [← hreaders, ← eraseRefReader_map]
          apply List.map_congr_left
          intro ⟨k, v⟩ hmem'
          simp only [Prod.mk.injEq, true_and, toRefReader]
          congr 1
          apply readerView_unlink_invisible (s := s) (linked' := linked2) (r := v)
            hsub2 _ wf.linked_sorted hwf_this.linked_sorted
          intro x hx hnout
          have hdead := hdrop2 x hx hnout
          have hle_v : h' ≤ v.openTime := horizonOf_le_mem s.clock readers' hmem'
          rcases (isDeadAtOrBefore_eq_true_iff s.records h' x).mp hdead with ⟨row, d, hrec, hd, hdh⟩
          simp [StampedSnapshots.atTime, System.toStamped, hrec, StampedSnapshots.visible, hd,
            show ¬ (v.openTime < d) by omega]
  | relocate id pl =>
      have hwf' := (wellFormed_relocate wf id pl).1
      have hrow_eq : s.records id = ref.store.row id :=
        congrFun (congrArg StampedSnapshots.Store.row hstore) id
      cases hrec : s.records id with
      | none =>
          simp only [execOp, relocate, StepResult.isSkip, Bool.false_eq_true, ↓reduceIte,
            refExecOp, ← hrow_eq, hrec, Option.isSome_none]
          exact ⟨trivial, wf, hstore, hnr, hreaders⟩
      | some row =>
          simp only [execOp, relocate, StepResult.isSkip, Bool.false_eq_true, ↓reduceIte,
            refExecOp, ← hrow_eq, hrec, Option.isSome_some]
          refine ⟨trivial, by simpa [relocate, hrec] using hwf', hstore, hnr, hreaders⟩

/-- Drive the eager reference along the exact non-skip steps observed during an
implementation schedule. -/
def refRunGuided (s : System Value) (ref : RefSystem Value) :
    List (Op Value) → RefSystem Value × List (StepResult Value)
  | [] => (ref, [])
  | op :: ops =>
      let r1 := execOp s op
      if r1.1.isSkip then
        refRunGuided r1.2.1 ref ops
      else
        let rr := refExecOp ref op
        let rest := refRunGuided r1.2.1 rr.2 ops
        (rest.1, rr.1 :: rest.2)

/-- Filter `.skip` out of a result trace. -/
def nonSkipResults (results : List (StepResult Value)) : List (StepResult Value) :=
  results.filter (fun r => !r.isSkip)

/-- Theorem 2 (`every_schedule_refines_entry_snapshot`): across EVERY arbitrary
finite schedule, the dense cursor refines the eager FIFO entry-snapshot
reference identically on all non-skip outputs. -/
theorem every_schedule_refines_entry_snapshot_from
    {s : System Value} {ref : RefSystem Value} (href : Refines s ref) (ops : List (Op Value)) :
    Refines (runOps s ops).1 (refRunGuided s ref ops).1 ∧
    nonSkipResults (runOps s ops).2.1 = (refRunGuided s ref ops).2 := by
  induction ops generalizing s ref with
  | nil => exact ⟨href, rfl⟩
  | cons op ops ih =>
      have hstep := refines_execOp href op
      simp only [runOps, refRunGuided]
      by_cases hskip : (execOp s op).1.isSkip = true
      · simp only [hskip, ↓reduceIte] at hstep ⊢
        rcases ih hstep with ⟨href', htrace⟩
        refine ⟨href', ?_⟩
        rw [nonSkipResults, List.filter_cons, hskip]
        exact htrace
      · have hskip_f : (execOp s op).1.isSkip = false := Bool.eq_false_iff.mpr hskip
        simp only [hskip_f, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        rcases hstep with ⟨hres, href1⟩
        rcases ih href1 with ⟨href', htrace⟩
        refine ⟨href', ?_⟩
        rw [nonSkipResults, List.filter_cons, hskip_f]
        simp only [Bool.not_false, ↓reduceIte, hres]
        exact congrArg _ htrace

theorem every_schedule_refines_entry_snapshot (ops : List (Op Value)) :
    Refines (runOps (empty : System Value) ops).1
      (refRunGuided (empty : System Value) (refEmpty : RefSystem Value) ops).1 ∧
    nonSkipResults (runOps (empty : System Value) ops).2.1 =
      (refRunGuided (empty : System Value) (refEmpty : RefSystem Value) ops).2 :=
  every_schedule_refines_entry_snapshot_from refines_empty ops

/-- Extract the exact sequence of `(occId, value)` pairs delivered to reader `rid`. -/
def deliveredFor (rid : Nat) : List (Op Value) → List (StepResult Value) → List (Nat × Value)
  | [], _ => []
  | _, [] => []
  | op :: ops, res :: ress =>
      match op, res with
      | .stepReader k, .deliver id val =>
          if k = rid then (id, val) :: deliveredFor rid ops ress
          else deliveredFor rid ops ress
      | _, _ => deliveredFor rid ops ress

/-- Whether reader `rid` observed `.exhausted` during the schedule. -/
def observedExhausted (rid : Nat) : List (Op Value) → List (StepResult Value) → Bool
  | [], _ => false
  | _, [] => false
  | op :: ops, res :: ress =>
      match op, res with
      | .stepReader k, .exhausted => (k == rid) || observedExhausted rid ops ress
      | _, _ => observedExhausted rid ops ress

/-- Whether `closeReader rid` appears in `ops`. -/
def hasClose (rid : Nat) (ops : List (Op Value)) : Bool :=
  ops.any (fun op => match op with | .closeReader k => k == rid | _ => false)

/-- Conservation law for an active reader `rid`: across ANY schedule not closing
`rid`, `deliveredFor rid ops trace ++ readerView s' r' = readerView s r`, and
once `.exhausted` is observed, `deliveredFor rid ops trace = readerView s r`. -/
theorem reader_conservation_law {s : System Value} (wf : WellFormed s)
    {rid : Nat} {r : Reader} (hget : getReader s.readers rid = some r)
    (ops : List (Op Value)) (hnoClose : hasClose rid ops = false) :
    ∃ r', getReader (runOps s ops).1.readers rid = some r' ∧
      deliveredFor rid ops (runOps s ops).2.1 ++ readerView (runOps s ops).1 r' = readerView s r ∧
      (observedExhausted rid ops (runOps s ops).2.1 = true →
        deliveredFor rid ops (runOps s ops).2.1 = readerView s r) := by
  induction ops generalizing s r with
  | nil => exact ⟨r, hget, rfl, fun h => by cases h⟩
  | cons op ops ih =>
      simp only [hasClose, List.any_cons, Bool.or_eq_false_iff] at hnoClose
      rcases hnoClose with ⟨hnotCloseOp, hnoCloseRest⟩
      set ref0 : RefSystem Value :=
        ⟨s.toStamped, s.readers.map (fun e => (e.1, toRefReader s e.2)), s.nextReader⟩
      have href0 : Refines s ref0 := ⟨wf, rfl, rfl, rfl⟩
      have hstep := refines_execOp href0 op
      have hget_ref0 : getRefReader ref0.readers rid = some (toRefReader s r) := by
        simp [ref0, getRefReader_map, hget]
      have hrecover : ∀ (s1 : System Value) (ref1 : RefSystem Value) (rr1 : RefReader Value),
          Refines s1 ref1 → getRefReader ref1.readers rid = some rr1 →
          ∃ r1, getReader s1.readers rid = some r1 ∧ readerView s1 r1 = rr1.remaining := by
        intro s1 ref1 rr1 ⟨_, _, _, hrm⟩ hgr
        rw [← hrm, getRefReader_map] at hgr
        cases hg : getReader s1.readers rid with
        | none => simp [hg] at hgr
        | some r1 =>
            simp only [hg, Option.map_some, Option.some.injEq] at hgr
            exact ⟨r1, rfl, by rw [← hgr]; rfl⟩
      by_cases hskip : (execOp s op).1.isSkip = true
      · have hskip_eq : (execOp s op).1 = .skip := (StepResult.isSkip_eq_true_iff _).mp hskip
        simp only [hskip, ↓reduceIte] at hstep
        rcases hrecover _ _ _ hstep hget_ref0 with ⟨r1, hget1, hview1⟩
        rcases ih hstep.1 hget1 hnoCloseRest with ⟨r2, hget2, hcons2, hexh2⟩
        refine ⟨r2, hget2, ?_, ?_⟩
        · simp only [runOps, deliveredFor, hskip_eq]
          cases op <;> simp_all [toRefReader]
        · intro hexh
          simp only [runOps, observedExhausted, hskip_eq] at hexh
          have hexh' : observedExhausted rid ops (runOps (execOp s op).2.1 ops).2.1 = true := by
            cases op <;> simp_all
          have := hexh2 hexh'
          simp only [runOps, deliveredFor, hskip_eq]
          cases op <;> simp_all [toRefReader]
      · have hskip_f : (execOp s op).1.isSkip = false := Bool.eq_false_iff.mpr hskip
        simp only [hskip_f, Bool.false_eq_true, ↓reduceIte] at hstep
        rcases hstep with ⟨hres, href1⟩
        cases op with
        | add v =>
            rcases hrecover _ _ _ href1 hget_ref0 with ⟨r1, hget1, hview1⟩
            rcases ih href1.1 hget1 hnoCloseRest with ⟨r2, hget2, hcons2, hexh2⟩
            refine ⟨r2, hget2, ?_, ?_⟩
            · simp only [runOps, deliveredFor]; rw [hcons2, hview1]; rfl
            · intro hexh; simp only [runOps, observedExhausted] at hexh
              simp only [runOps, deliveredFor]; rw [hexh2 hexh, hview1]; rfl
        | addPlaced v pl =>
            rcases hrecover _ _ _ href1 hget_ref0 with ⟨r1, hget1, hview1⟩
            rcases ih href1.1 hget1 hnoCloseRest with ⟨r2, hget2, hcons2, hexh2⟩
            refine ⟨r2, hget2, ?_, ?_⟩
            · simp only [runOps, deliveredFor]; rw [hcons2, hview1]; rfl
            · intro hexh; simp only [runOps, observedExhausted] at hexh
              simp only [runOps, deliveredFor]; rw [hexh2 hexh, hview1]; rfl
        | remove id =>
            rcases hrecover _ _ _ href1 hget_ref0 with ⟨r1, hget1, hview1⟩
            rcases ih href1.1 hget1 hnoCloseRest with ⟨r2, hget2, hcons2, hexh2⟩
            refine ⟨r2, hget2, ?_, ?_⟩
            · simp only [runOps, deliveredFor]; rw [hcons2, hview1]; rfl
            · intro hexh; simp only [runOps, observedExhausted] at hexh
              simp only [runOps, deliveredFor]; rw [hexh2 hexh, hview1]; rfl
        | relocate id pl =>
            rcases hrecover _ _ _ href1 hget_ref0 with ⟨r1, hget1, hview1⟩
            rcases ih href1.1 hget1 hnoCloseRest with ⟨r2, hget2, hcons2, hexh2⟩
            refine ⟨r2, hget2, ?_, ?_⟩
            · simp only [runOps, deliveredFor]; rw [hcons2, hview1]; rfl
            · intro hexh; simp only [runOps, observedExhausted] at hexh
              simp only [runOps, deliveredFor]; rw [hexh2 hexh, hview1]; rfl
        | openReader =>
            have hne : ref0.nextReader ≠ rid :=
              Nat.ne_of_gt (wf.readers_id_lt (rid, r) (getReader_mem hget))
            have hgr1 : getRefReader (refExecOp ref0 .openReader).2.readers rid = some (toRefReader s r) := by
              simp [refExecOp, getRefReader, hne, hget_ref0]
            rcases hrecover _ _ _ href1 hgr1 with ⟨r1, hget1, hview1⟩
            rcases ih href1.1 hget1 hnoCloseRest with ⟨r2, hget2, hcons2, hexh2⟩
            refine ⟨r2, hget2, ?_, ?_⟩
            · simp only [runOps, deliveredFor]; rw [hcons2, hview1]; rfl
            · intro hexh; simp only [runOps, observedExhausted] at hexh
              simp only [runOps, deliveredFor]; rw [hexh2 hexh, hview1]; rfl
        | cloneReader src rewind =>
            have hne : ref0.nextReader ≠ rid :=
              Nat.ne_of_gt (wf.readers_id_lt (rid, r) (getReader_mem hget))
            have hgr1 : getRefReader (refExecOp ref0 (.cloneReader src rewind)).2.readers rid =
                some (toRefReader s r) := by
              simp only [refExecOp]
              cases hgk : getRefReader ref0.readers src with
              | none => exact hget_ref0
              | some _ => simp [getRefReader, hne, hget_ref0]
            rcases hrecover _ _ _ href1 hgr1 with ⟨r1, hget1, hview1⟩
            rcases ih href1.1 hget1 hnoCloseRest with ⟨r2, hget2, hcons2, hexh2⟩
            refine ⟨r2, hget2, ?_, ?_⟩
            · simp only [runOps, deliveredFor]; rw [hcons2, hview1]; rfl
            · intro hexh; simp only [runOps, observedExhausted] at hexh
              simp only [runOps, deliveredFor]; rw [hexh2 hexh, hview1]; rfl
        | closeReader k =>
            have hne : k ≠ rid := by simpa using hnotCloseOp
            have hgr1 : getRefReader (refExecOp ref0 (.closeReader k)).2.readers rid =
                some (toRefReader s r) := by
              simp only [refExecOp]
              cases hgk : getRefReader ref0.readers k with
              | none => exact hget_ref0
              | some _ =>
                  have he : ∀ (rs : List (Nat × RefReader Value)),
                      getRefReader (eraseRefReader rs k) rid = getRefReader rs rid := by
                    intro rs
                    induction rs with
                    | nil => rfl
                    | cons hd rest ihr =>
                        rcases hd with ⟨a, b⟩
                        simp only [eraseRefReader, getRefReader]
                        by_cases hak : a = k
                        · subst a; simp [hne]
                        · simp only [hak, ↓reduceIte, getRefReader]
                          split <;> [rfl; exact ihr]
                  simpa [he ref0.readers] using hget_ref0
            rcases hrecover _ _ _ href1 hgr1 with ⟨r1, hget1, hview1⟩
            rcases ih href1.1 hget1 hnoCloseRest with ⟨r2, hget2, hcons2, hexh2⟩
            refine ⟨r2, hget2, ?_, ?_⟩
            · simp only [runOps, deliveredFor]; rw [hcons2, hview1]; rfl
            · intro hexh; simp only [runOps, observedExhausted] at hexh
              simp only [runOps, deliveredFor]; rw [hexh2 hexh, hview1]; rfl
        | stepReader k =>
            by_cases hk : k = rid
            · subst k
              cases hv : readerView s r with
              | nil =>
                  have hres_exh : (execOp s (.stepReader rid)).1 = .exhausted := by
                    rw [hres]; simp [refExecOp, hget_ref0, toRefReader, hv]
                  have hgr1 : getRefReader (refExecOp ref0 (.stepReader rid)).2.readers rid =
                      some (toRefReader s r) := by
                    simp [refExecOp, hget_ref0, toRefReader, hv]
                  rcases hrecover _ _ _ href1 hgr1 with ⟨r1, hget1, hview1⟩
                  rcases ih href1.1 hget1 hnoCloseRest with ⟨r2, hget2, hcons2, _⟩
                  have hview1_nil : readerView (execOp s (.stepReader rid)).2.1 r1 = [] := by
                    simpa [toRefReader, hv] using hview1
                  have hdel_nil : deliveredFor rid ops (runOps (execOp s (.stepReader rid)).2.1 ops).2.1 = [] := by
                    rw [hview1_nil] at hcons2
                    exact (List.append_eq_nil_iff.mp hcons2).1
                  refine ⟨r2, hget2, ?_, ?_⟩
                  · simp [runOps, deliveredFor, hres_exh, hcons2, hview1_nil]
                  · intro _; simp [runOps, deliveredFor, hres_exh, hdel_nil]
              | cons pair rest =>
                  rcases pair with ⟨id, val⟩
                  have hres_del : (execOp s (.stepReader rid)).1 = .deliver id val := by
                    rw [hres]; simp [refExecOp, hget_ref0, toRefReader, hv]
                  have hgr1 : getRefReader (refExecOp ref0 (.stepReader rid)).2.readers rid =
                      some { toRefReader s r with remaining := rest } := by
                    simp only [refExecOp, hget_ref0, toRefReader, hv]
                    have hupd_self : ∀ (rs : List (Nat × RefReader Value)) (x : RefReader Value),
                        (getRefReader rs rid).isSome →
                        getRefReader (updateRefReader rs rid x) rid = some x := by
                      intro rs x
                      induction rs with
                      | nil => intro h; simp [getRefReader] at h
                      | cons hd tl ihr =>
                          rcases hd with ⟨a, b⟩
                          intro h
                          simp only [getRefReader, updateRefReader] at h ⊢
                          by_cases ha : a = rid
                          · subst a; simp [getRefReader]
                          · simp only [ha, ↓reduceIte] at h ⊢
                            simp only [getRefReader, ha, ↓reduceIte]
                            exact ihr h
                    exact hupd_self ref0.readers _ (by simp [hget_ref0])
                  rcases hrecover _ _ _ href1 hgr1 with ⟨r1, hget1, hview1⟩
                  rcases ih href1.1 hget1 hnoCloseRest with ⟨r2, hget2, hcons2, hexh2⟩
                  refine ⟨r2, hget2, ?_, ?_⟩
                  · simp only [runOps, deliveredFor, hres_del, ↓reduceIte, List.cons_append]
                    rw [hcons2, hview1]
                  · intro hexh
                    simp only [runOps, observedExhausted, hres_del] at hexh
                    simp only [runOps, deliveredFor, hres_del, ↓reduceIte]
                    rw [hexh2 hexh, hview1]
            · have hgr1 : getRefReader (refExecOp ref0 (.stepReader k)).2.readers rid =
                  some (toRefReader s r) := by
                simp only [refExecOp]
                cases hgk : getRefReader ref0.readers k with
                | none => dsimp only; exact hget_ref0
                | some rr =>
                    dsimp only
                    cases hrem : rr.remaining with
                    | nil => dsimp only; exact hget_ref0
                    | cons _ rest =>
                        dsimp only
                        have hu : ∀ (rs : List (Nat × RefReader Value)) (x : RefReader Value),
                            getRefReader (updateRefReader rs k x) rid = getRefReader rs rid := by
                          intro rs x
                          induction rs with
                          | nil => rfl
                          | cons hd tl ihr =>
                              rcases hd with ⟨a, b⟩
                              simp only [updateRefReader, getRefReader]
                              by_cases hak : a = k
                              · subst a; simp [getRefReader, hk]
                              · simp only [hak, ↓reduceIte, getRefReader]
                                split <;> [rfl; exact ihr]
                        simpa [hu ref0.readers _] using hget_ref0
              rcases hrecover _ _ _ href1 hgr1 with ⟨r1, hget1, hview1⟩
              rcases ih href1.1 hget1 hnoCloseRest with ⟨r2, hget2, hcons2, hexh2⟩
              refine ⟨r2, hget2, ?_, ?_⟩
              · simp only [runOps, deliveredFor]
                cases (execOp s (.stepReader k)).1 <;> simp [hk, hcons2, hview1, toRefReader]
              · intro hexh
                have hexh' : observedExhausted rid ops (runOps (execOp s (.stepReader k)).2.1 ops).2.1 = true := by
                  simp only [runOps, observedExhausted] at hexh
                  cases hres' : (execOp s (.stepReader k)).1 with
                  | exhausted => rw [hres'] at hexh; simp [hk] at hexh; exact hexh
                  | _ => rw [hres'] at hexh; exact hexh
                simp only [runOps, deliveredFor]
                cases (execOp s (.stepReader k)).1 <;> simp [hk, hexh2 hexh', hview1, toRefReader]

/-- Corollary of Theorem 2 (`reader_delivered_eq_entry_snapshot`): opening a
reader at any well-formed state `s`, then running any schedule not closing it,
delivers an exact prefix of its eager FIFO entry snapshot, and upon `.exhausted`
delivers `entrySnapshot s.toStamped s.clock s.nextId` identically. -/
theorem reader_delivered_eq_entry_snapshot {s : System Value} (wf : WellFormed s)
    (ops : List (Op Value)) (hnoClose : hasClose s.nextReader ops = false) :
    let rid := (openReader s).1
    let s0 := (openReader s).2.1
    let s' := (runOps s0 ops).1
    let trace := (runOps s0 ops).2.1
    let snap := entrySnapshot s.toStamped s.clock s.nextId
    ∃ r', getReader s'.readers rid = some r' ∧
      deliveredFor rid ops trace ++ readerView s' r' = snap ∧
      (observedExhausted rid ops trace = true → deliveredFor rid ops trace = snap) := by
  have hwf0 := (wellFormed_openReader wf).1
  have hget0 : getReader (openReader s).2.1.readers s.nextReader =
      some ⟨s.clock, s.nextId, s.linked.head?⟩ := by
    simp [openReader, getReader]
  have hview0 : readerView (openReader s).2.1 ⟨s.clock, s.nextId, s.linked.head?⟩ =
      entrySnapshot s.toStamped s.clock s.nextId := by
    simpa [readerView, openReader, System.toStamped] using readerView_of_head wf
  rcases reader_conservation_law hwf0 hget0 ops hnoClose with ⟨r', hget', hcons, hexh⟩
  exact ⟨r', hget', hcons.trans hview0, fun h => (hexh h).trans hview0⟩

/-! ## Section 6: Potential, Amortized Bounds, Zero-Skip Horizon & Skip Bounds (Theorem 4) -/

/-- Number of live nodes currently linked in `s.linked`. -/
def liveLinkedCount (s : System Value) : Nat :=
  (s.linked.filter (isLiveRecord s.records)).length

/-- Number of dead (retired-queued or retired-pinned) nodes currently in `s.linked`. -/
def deadLinkedCount (s : System Value) : Nat :=
  (s.linked.filter (fun id => !isLiveRecord s.records id)).length

/-- Potential function `Φ(s) = 2 * liveLinkedCount s + deadLinkedCount s`. -/
def potential (s : System Value) : Nat :=
  2 * liveLinkedCount s + deadLinkedCount s

/-- Extended potential `Φ_full(s) = potential s + s.retired.length`, paying for
both every retired-queue pop and every unlink. -/
def fullPotential (s : System Value) : Nat :=
  potential s + s.retired.length

theorem potential_empty : potential (empty : System Value) = 0 := rfl
theorem fullPotential_empty : fullPotential (empty : System Value) = 0 := rfl

private theorem mark_dead_counts {records : Nat → Option (StampedSnapshots.Row Value)}
    {linked : List Nat} (hsort : linked.Pairwise (· < ·))
    {target clock' : Nat} {row : StampedSnapshots.Row Value}
    (hin : target ∈ linked) (hrec : records target = some row) (hd : row.death = none) :
    let records' := Function.update records target (some { row with death := some clock' })
    (linked.filter (isLiveRecord records')).length + 1 =
      (linked.filter (isLiveRecord records)).length ∧
    (linked.filter (fun x => !isLiveRecord records' x)).length =
      (linked.filter (fun x => !isLiveRecord records x)).length + 1 := by
  intro records'
  have hnodup : linked.Nodup := hsort.imp (fun {a b} hlt => Nat.ne_of_lt hlt)
  have hlive : (linked.filter (isLiveRecord records')).length + 1 =
      (linked.filter (isLiveRecord records)).length := by
    clear hsort
    induction linked with
    | nil => cases hin
    | cons a as ih =>
        rw [List.nodup_cons] at hnodup
        rcases List.mem_cons.mp hin with rfl | hmem
        · have htail_eq : as.filter (isLiveRecord records') = as.filter (isLiveRecord records) := by
            apply List.filter_congr
            intro x hx
            have hne : x ≠ target := fun hEq => hnodup.1 (hEq ▸ hx)
            simp [isLiveRecord, records', Function.update_of_ne hne]
          have h1 : isLiveRecord records' target = false := by simp [isLiveRecord, records']
          have h2 : isLiveRecord records target = true := by simp [isLiveRecord, hrec, hd]
          simp [h1, h2, htail_eq]
        · have hne : a ≠ target := fun hEq => hnodup.1 (hEq ▸ hmem)
          have ha_eq : isLiveRecord records' a = isLiveRecord records a := by
            simp [isLiveRecord, records', Function.update_of_ne hne]
          have ih' := ih hmem hnodup.2
          simp only [List.filter_cons, ha_eq]
          cases isLiveRecord records a <;> simp <;> omega
  have htot := length_filter_add_not (isLiveRecord records) linked
  have htot' := length_filter_add_not (isLiveRecord records') linked
  exact ⟨hlive, by omega⟩

private theorem local_potential_addPlaced {s : System Value} (wf : WellFormed s)
    (v : Value) (pl : PhysicalPlacement) :
    (addPlaced s v pl).2.2.total + potential (addPlaced s v pl).2.1 ≤ potential s + 3 ∧
    1 + fullPotential (addPlaced s v pl).2.1 ≤ fullPotential s + 3 := by
  simp only [addPlaced, StepWork.total, potential, fullPotential,
    liveLinkedCount, deadLinkedCount, List.filter_append, List.length_append]
  have hlive_old : (s.linked.filter (isLiveRecord (Function.update s.records s.nextId (some ⟨v, s.clock + 1, none⟩)))).length =
      (s.linked.filter (isLiveRecord s.records)).length := by
    congr 1
    apply List.filter_congr
    intro x hx
    have hne : x ≠ s.nextId := Nat.ne_of_lt (wf.linked_lt_next x hx)
    simp [isLiveRecord, Function.update_of_ne hne]
  have hdead_old : (s.linked.filter (fun id => !isLiveRecord (Function.update s.records s.nextId (some ⟨v, s.clock + 1, none⟩)) id)).length =
      (s.linked.filter (fun id => !isLiveRecord s.records id)).length := by
    congr 1
    apply List.filter_congr
    intro x hx
    have hne : x ≠ s.nextId := Nat.ne_of_lt (wf.linked_lt_next x hx)
    simp [isLiveRecord, Function.update_of_ne hne]
  have hnew_live : ([s.nextId].filter (isLiveRecord (Function.update s.records s.nextId (some ⟨v, s.clock + 1, none⟩)))).length = 1 := by
    simp [isLiveRecord]
  have hnew_dead : ([s.nextId].filter (fun id => !isLiveRecord (Function.update s.records s.nextId (some ⟨v, s.clock + 1, none⟩)) id)).length = 0 := by
    simp [isLiveRecord]
  omega

/-- Local exact potential bounds for EVERY operation (charging lookup work,
every unlinked node, and every `.skip`, plus extended `fullStepCost` charging
every retired-queue pop). -/
theorem local_potential_bound {s : System Value} (wf : WellFormed s) (op : Op Value) :
    (execOp s op).2.2.total + potential (execOp s op).2.1 ≤ potential s + 3 ∧
    fullStepCost s op + fullPotential (execOp s op).2.1 ≤ fullPotential s + 3 := by
  cases op with
  | add v => exact local_potential_addPlaced wf v ⟨.ordinary, s.nextId⟩
  | addPlaced v pl => exact local_potential_addPlaced wf v pl
  | remove target =>
      cases hrec : s.records target with
      | none =>
          simp only [execOp, remove, fullStepCost, hrec, StepWork.total]; omega
      | some row =>
          cases hd : row.death with
          | some _ =>
              simp only [execOp, remove, fullStepCost, hrec, hd, StepWork.total]; omega
          | none =>
              simp only [execOp, remove, fullStepCost, hrec, hd]
              set clock' := s.clock + 1
              set records' := Function.update s.records target (some { row with death := some clock' })
              set retired1 := s.retired ++ [target]
              set h' := horizonOf clock' s.readers
              have htarget_linked : target ∈ s.linked := wf.complete_live target row hrec hd
              have htarget_nret : target ∉ s.retired := by
                intro hin
                rcases wf.retired_death_gt_horizon target hin with ⟨r', d', hr', hd', _⟩
                rw [hrec] at hr'; injection hr' with hr'; subst hr'; rw [hd] at hd'; cases hd'
              have hret1_nodup : retired1.Nodup := by
                rw [List.nodup_append]
                refine ⟨wf.retired_nodup, List.nodup_singleton _, ?_⟩
                intro a ha b hb hEq
                have hbEq : b = target := List.mem_singleton.mp hb
                subst b; subst a; exact htarget_nret ha
              have hret1_sub : ∀ id ∈ retired1, id ∈ s.linked := by
                intro id hid
                rcases List.mem_append.mp hid with hid | hmem'
                · exact wf.retired_subset_linked id hid
                · have hidEq : id = target := List.mem_singleton.mp hmem'
                  subst id; exact htarget_linked
              have hret1_dead : ∀ id ∈ retired1, ∃ r' d', records' id = some r' ∧ r'.death = some d' := by
                intro id hid
                rcases List.mem_append.mp hid with hid | hmem'
                · have hne : id ≠ target := fun hEq => htarget_nret (hEq ▸ hid)
                  rcases wf.retired_death_gt_horizon id hid with ⟨r', d', hr', hd', _⟩
                  exact ⟨r', d', by simp [records', Function.update_of_ne hne, hr'], hd'⟩
                · have hidEq : id = target := List.mem_singleton.mp hmem'
                  subst id
                  exact ⟨{ row with death := some clock' }, clock', by simp [records'], rfl⟩
              have hret1_sort : retired1.Pairwise (fun a b =>
                  ∃ ra da rb db, records' a = some ra ∧ ra.death = some da ∧
                    records' b = some rb ∧ rb.death = some db ∧ da < db) := by
                rw [List.pairwise_append]
                refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
                · apply wf.retired_death_sorted.imp_of_mem
                  intro a b ha hb ⟨ra, da, rb, db, hra, hda, hrb, hdb, hlt⟩
                  have hna : a ≠ target := fun hEq => htarget_nret (hEq ▸ ha)
                  have hnb : b ≠ target := fun hEq => htarget_nret (hEq ▸ hb)
                  exact ⟨ra, da, rb, db, by simp [records', Function.update_of_ne hna, hra], hda,
                    by simp [records', Function.update_of_ne hnb, hrb], hdb, hlt⟩
                · intro a ha b hb
                  have hbEq : b = target := List.mem_singleton.mp hb
                  subst b
                  have hna : a ≠ target := fun hEq => htarget_nret (hEq ▸ ha)
                  rcases wf.retired_death_gt_horizon a ha with ⟨ra, da, hra, hda, _⟩
                  have hdale : da ≤ s.clock := (wf.records_stamps a ra hra).2 da hda |>.2
                  exact ⟨ra, da, { row with death := some clock' }, clock',
                    by simp [records', Function.update_of_ne hna, hra], hda,
                    by simp [records'], rfl, Nat.lt_succ_of_le hdale⟩
              have hrc := reclaimCore_spec records' s.readers h' s.linked retired1
                wf.linked_sorted hret1_nodup hret1_sub hret1_dead hret1_sort
              dsimp only at hrc
              rcases hrc with ⟨_, _, _, _, _, _, _, _, _, _, _, hret_len, hlive_rc, hdead_rc⟩
              have hmark := mark_dead_counts wf.linked_sorted htarget_linked hrec hd (clock' := clock')
              rcases hmark with ⟨hml, hmd⟩
              change (s.linked.filter (isLiveRecord records')).length + 1 =
                (s.linked.filter (isLiveRecord s.records)).length at hml
              change (s.linked.filter (fun id => !isLiveRecord records' id)).length =
                (s.linked.filter (fun id => !isLiveRecord s.records id)).length + 1 at hmd
              have hret1_len : retired1.length = s.retired.length + 1 := by simp [retired1]
              set res1 := reclaimCore records' s.readers h' s.linked retired1
              change (⟨1, res1.2.2.1, 0, 0⟩ : StepWork).total +
                  potential { clock := clock', nextId := s.nextId, records := records',
                              placement := s.placement, linked := res1.1, retired := res1.2.1,
                              readers := s.readers, nextReader := s.nextReader } ≤ potential s + 3 ∧
                (1 + res1.2.2.1 + res1.2.2.2) +
                  fullPotential { clock := clock', nextId := s.nextId, records := records',
                                  placement := s.placement, linked := res1.1, retired := res1.2.1,
                                  readers := s.readers, nextReader := s.nextReader } ≤ fullPotential s + 3
              simp only [StepWork.total, potential, fullPotential, liveLinkedCount, deadLinkedCount]
              omega
  | openReader =>
      simp only [execOp, openReader, fullStepCost, StepWork.total, potential, fullPotential,
        liveLinkedCount, deadLinkedCount]
      omega
  | cloneReader rid rewind =>
      cases hget : getReader s.readers rid <;>
        (simp only [execOp, cloneReader, fullStepCost, hget, StepWork.total, potential, fullPotential,
          liveLinkedCount, deadLinkedCount]; omega)
  | stepReader rid =>
      cases hget : getReader s.readers rid with
      | none =>
          simp only [execOp, stepReader, fullStepCost, hget, StepWork.total]; omega
      | some r =>
          cases hcur : r.cursor with
          | none =>
              simp only [execOp, stepReader, fullStepCost, hget, hcur, StepWork.total]; omega
          | some id =>
              simp only [execOp, stepReader, fullStepCost, hget, hcur]
              have hbranch : ∀ (nextCur : Option Nat),
                  let readers' := updateReader s.readers rid { r with cursor := nextCur }
                  let pair :=
                    if decide (id ∈ s.linked) && isDeadAtOrBefore s.records (horizon s) id && !isPinned readers' id then
                      (s.linked.filter (· != id), 1)
                    else
                      (s.linked, 0)
                  let s' : System Value := { s with linked := pair.1, readers := readers' }
                  (1 + pair.2) + potential s' ≤ potential s + 3 ∧
                  (1 + pair.2) + fullPotential s' ≤ fullPotential s + 3 := by
                intro nextCur readers' pair s'
                by_cases hunl : (decide (id ∈ s.linked) && isDeadAtOrBefore s.records (horizon s) id && !isPinned readers' id) = true
                · simp only [pair, hunl, ↓reduceIte, s', potential, fullPotential,
                    liveLinkedCount, deadLinkedCount]
                  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hunl
                  have hnotlive : isLiveRecord s.records id = false := by
                    rcases (isDeadAtOrBefore_eq_true_iff s.records (horizon s) id).mp hunl.1.2 with ⟨row, d, hrec, hd, _⟩
                    simp [isLiveRecord, hrec, hd]
                  rcases filter_ne_counts wf.linked_sorted hunl.1.1 hnotlive with ⟨_, hlv, hdd⟩
                  omega
                · have hunl_f : (decide (id ∈ s.linked) && isDeadAtOrBefore s.records (horizon s) id && !isPinned readers' id) = false :=
                    Bool.eq_false_iff.mpr hunl
                  simp only [pair, hunl_f, Bool.false_eq_true, ↓reduceIte, s', potential, fullPotential,
                    liveLinkedCount, deadLinkedCount]
                  omega
              by_cases hge : r.ceiling ≤ id
              · simp only [hge, ↓reduceIte, StepWork.total]
                have := hbranch none; dsimp only at this; omega
              · simp only [hge, ↓reduceIte]
                have := hbranch (boundedNext s.linked id r.ceiling); dsimp only at this
                cases hat : StampedSnapshots.atTime s.toStamped r.openTime id <;>
                  (simp only [StepWork.total]; omega)
  | closeReader rid =>
      cases hget : getReader s.readers rid with
      | none =>
          simp only [execOp, closeReader, fullStepCost, hget, StepWork.total]
          omega
      | some r =>
          simp only [execOp, closeReader, fullStepCost, hget]
          set readers' := eraseReader s.readers rid
          set h' := horizonOf s.clock readers'
          have hret_dead : ∀ id ∈ s.retired, ∃ row d, s.records id = some row ∧ row.death = some d := by
            intro id hid
            rcases wf.retired_death_gt_horizon id hid with ⟨row, d, hrec, hd, _⟩
            exact ⟨row, d, hrec, hd⟩
          have hrc := reclaimCore_spec s.records readers' h' s.linked s.retired
            wf.linked_sorted wf.retired_nodup wf.retired_subset_linked hret_dead wf.retired_death_sorted
          dsimp only at hrc
          rcases hrc with ⟨h1, _, _, _, _, _, _, _, _, _, _, hret_len, hlive_rc, hdead_rc⟩
          set res1 := reclaimCore s.records readers' h' s.linked s.retired
          simp only [reclaim]
          cases hrcur : r.cursor with
          | none =>
              change (⟨1, res1.2.2.1 + 0, 0, 0⟩ : StepWork).total +
                  potential { s with linked := res1.1, retired := res1.2.1, readers := readers' } ≤
                    potential s + 3 ∧
                (1 + (res1.2.2.1 + 0) + res1.2.2.2) +
                  fullPotential { s with linked := res1.1, retired := res1.2.1, readers := readers' } ≤
                    fullPotential s + 3
              simp only [StepWork.total, potential, fullPotential, liveLinkedCount, deadLinkedCount]
              omega
          | some cid =>
              by_cases hunl : (decide (cid ∈ res1.1) && isDeadAtOrBefore s.records h' cid && !isPinned readers' cid) = true
              · change (⟨1, res1.2.2.1 + (if decide (cid ∈ res1.1) && isDeadAtOrBefore s.records h' cid && !isPinned readers' cid then (res1.1.filter (· != cid), 1) else (res1.1, 0)).2, 0, 0⟩ : StepWork).total +
                    potential { s with linked := (if decide (cid ∈ res1.1) && isDeadAtOrBefore s.records h' cid && !isPinned readers' cid then (res1.1.filter (· != cid), 1) else (res1.1, 0)).1, retired := res1.2.1, readers := readers' } ≤
                      potential s + 3 ∧
                  (1 + (res1.2.2.1 + (if decide (cid ∈ res1.1) && isDeadAtOrBefore s.records h' cid && !isPinned readers' cid then 1 else 0)) + res1.2.2.2) +
                    fullPotential { s with linked := (if decide (cid ∈ res1.1) && isDeadAtOrBefore s.records h' cid && !isPinned readers' cid then (res1.1.filter (· != cid), 1) else (res1.1, 0)).1, retired := res1.2.1, readers := readers' } ≤
                      fullPotential s + 3
                simp only [hunl, ↓reduceIte, StepWork.total, potential, fullPotential,
                  liveLinkedCount, deadLinkedCount]
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hunl
                have hnotlive : isLiveRecord s.records cid = false := by
                  rcases (isDeadAtOrBefore_eq_true_iff s.records h' cid).mp hunl.1.2 with ⟨row, d, hrec, hd, _⟩
                  simp [isLiveRecord, hrec, hd]
                rcases filter_ne_counts h1 hunl.1.1 hnotlive with ⟨_, hlv, hdd⟩
                omega
              · have hunl_f : (decide (cid ∈ res1.1) && isDeadAtOrBefore s.records h' cid && !isPinned readers' cid) = false :=
                  Bool.eq_false_iff.mpr hunl
                change (⟨1, res1.2.2.1 + (if decide (cid ∈ res1.1) && isDeadAtOrBefore s.records h' cid && !isPinned readers' cid then (res1.1.filter (· != cid), 1) else (res1.1, 0)).2, 0, 0⟩ : StepWork).total +
                    potential { s with linked := (if decide (cid ∈ res1.1) && isDeadAtOrBefore s.records h' cid && !isPinned readers' cid then (res1.1.filter (· != cid), 1) else (res1.1, 0)).1, retired := res1.2.1, readers := readers' } ≤
                      potential s + 3 ∧
                  (1 + (res1.2.2.1 + (if decide (cid ∈ res1.1) && isDeadAtOrBefore s.records h' cid && !isPinned readers' cid then 1 else 0)) + res1.2.2.2) +
                    fullPotential { s with linked := (if decide (cid ∈ res1.1) && isDeadAtOrBefore s.records h' cid && !isPinned readers' cid then (res1.1.filter (· != cid), 1) else (res1.1, 0)).1, retired := res1.2.1, readers := readers' } ≤
                      fullPotential s + 3
                simp only [hunl_f, Bool.false_eq_true, ↓reduceIte, StepWork.total, potential, fullPotential,
                  liveLinkedCount, deadLinkedCount]
                omega
  | relocate id pl =>
      cases hrec : s.records id <;>
        (simp only [execOp, relocate, fullStepCost, hrec, StepWork.total, potential, fullPotential,
          liveLinkedCount, deadLinkedCount]; omega)

theorem amortized_work_bound_from {s : System Value} (wf : WellFormed s) (ops : List (Op Value)) :
    (runOps s ops).2.2.total + potential (runOps s ops).1 ≤ potential s + 3 * ops.length := by
  induction ops generalizing s with
  | nil => simp [runOps, StepWork.total_zero]
  | cons op ops ih =>
      have hwf1 := (wellFormed_step wf op).1
      have hloc := (local_potential_bound wf op).1
      have hih := ih hwf1
      simp only [runOps, StepWork.total_add, List.length_cons]
      omega

theorem amortized_full_work_bound_from {s : System Value} (wf : WellFormed s) (ops : List (Op Value)) :
    runFullCost s ops + fullPotential (runOps s ops).1 ≤ fullPotential s + 3 * ops.length := by
  induction ops generalizing s with
  | nil => simp [runFullCost, runOps]
  | cons op ops ih =>
      have hwf1 := (wellFormed_step wf op).1
      have hloc := (local_potential_bound wf op).2
      have hih := ih hwf1
      simp only [runFullCost, runOps, List.length_cons]
      omega

/-- Theorem 4a (`amortized_work_bound`): across EVERY arbitrary finite schedule
of `m` operations starting from `empty`, total separated work satisfies
`work.total ≤ 3 * m` and `work.tailCopies = 0`. -/
theorem amortized_work_bound (ops : List (Op Value)) :
    (runOps (empty : System Value) ops).2.2.total ≤ 3 * ops.length ∧
    (runOps (empty : System Value) ops).2.2.tailCopies = 0 := by
  have h := amortized_work_bound_from (s := (empty : System Value)) wellFormed_empty ops
  simp only [potential_empty, Nat.zero_add] at h
  exact ⟨by omega, tailCopies_runOps empty ops⟩

/-- Theorem 4a' (`amortized_full_work_bound`): even when additionally charging
every popped retired-queue entry, `runFullCost empty ops ≤ 3 * m`. -/
theorem amortized_full_work_bound (ops : List (Op Value)) :
    runFullCost (empty : System Value) ops ≤ 3 * ops.length := by
  have h := amortized_full_work_bound_from (s := (empty : System Value)) wellFormed_empty ops
  simp only [fullPotential_empty, Nat.zero_add] at h
  omega

/-! ### Zero Dead Skips When At Horizon & Single-Reader Linear Cost -/

/-- State invariant: no linked node is in the `retiredPinned` state
(every dead linked node died strictly after `horizon s`). -/
def NoPinnedDead (s : System Value) : Prop :=
  ∀ id ∈ s.linked, ∀ row d, s.records id = some row → row.death = some d → horizon s < d

theorem noPinnedDead_empty : NoPinnedDead (empty : System Value) := by
  intro _ h; cases h

theorem no_dead_when_no_readers {s : System Value} (wf : WellFormed s) (hnil : s.readers = []) :
    s.retired = [] ∧ deadLinkedCount s = 0 ∧ NoPinnedDead s := by
  have hhor : horizon s = s.clock := by simp [horizon, hnil, horizonOf]
  have hret_nil : s.retired = [] := by
    cases hr : s.retired with
    | nil => rfl
    | cons id rest =>
        exfalso
        rcases wf.retired_death_gt_horizon id (by rw [hr]; exact List.mem_cons_self ..) with ⟨row, d, hrec, hd, hgt⟩
        have hdle := (wf.records_stamps id row hrec).2 d hd |>.2
        omega
  have hall_live : ∀ id ∈ s.linked, isLiveRecord s.records id = true := by
    intro id hid
    rcases wf.linked_tight id hid with ⟨row, hrec, hd⟩ | hret | ⟨_, _, _, _, _, ⟨rid, r, hmem, _⟩⟩
    · simp [isLiveRecord, hrec, hd]
    · rw [hret_nil] at hret; cases hret
    · rw [hnil] at hmem; cases hmem
  have hdead_zero : deadLinkedCount s = 0 := by
    unfold deadLinkedCount
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro id hid
    simp [hall_live id hid]
  have hnpd : NoPinnedDead s := by
    intro id hid row d hrec hd
    have hlv := hall_live id hid
    simp [isLiveRecord, hrec, hd] at hlv
  exact ⟨hret_nil, hdead_zero, hnpd⟩

/-- Theorem 4b (`no_dead_skips_when_at_horizon`): whenever an active reader `r`
has `r.openTime = horizon s` and `NoPinnedDead s` holds (which holds
automatically in every state of any schedule maintaining `readers.length ≤ 1`),
`stepReader s rid` NEVER returns `.skip` (`deadSkips = 0`). -/
theorem no_dead_skips_when_at_horizon {s : System Value} (wf : WellFormed s)
    (hnpd : NoPinnedDead s) {rid : Nat} {r : Reader}
    (hget : getReader s.readers rid = some r)
    (hhor : r.openTime = horizon s) :
    (stepReader s rid).1 ≠ .skip ∧ (stepReader s rid).2.2.deadSkips = 0 := by
  have hne : (stepReader s rid).1 ≠ .skip := by
    cases hcur : r.cursor with
    | none => simp [stepReader, hget, hcur]
    | some id =>
        by_cases hge : r.ceiling ≤ id
        · simp [stepReader, hget, hcur, hge]
        · have hr_mem : (rid, r) ∈ s.readers := getReader_mem hget
          have hid_link : id ∈ s.linked := wf.readers_cursor_linked (rid, r) hr_mem id hcur
          have hsome : (s.records id).isSome := (wf.records_dom id).mpr (wf.linked_lt_next id hid_link)
          cases hrec : s.records id with
          | none => simp [hrec] at hsome
          | some row =>
              have hborn : row.born ≤ r.openTime :=
                wf.readers_born_le (rid, r) hr_mem id (Nat.lt_of_not_le hge) row hrec
              have hvis : StampedSnapshots.visible r.openTime row = true := by
                unfold StampedSnapshots.visible
                cases hd : row.death with
                | none => simp [hborn]
                | some d =>
                    have hgt : horizon s < d := hnpd id hid_link row d hrec hd
                    rw [hhor] at hborn
                    simp [hborn, hhor, hgt]
              have hat : StampedSnapshots.atTime s.toStamped r.openTime id = some (id, row.value) := by
                unfold StampedSnapshots.atTime
                simp [System.toStamped, hrec, hvis]
              simp [stepReader, hget, hcur, hge, hat]
  refine ⟨hne, ?_⟩
  have hnf : (stepReader s rid).1.isSkip = false := by
    cases h : (stepReader s rid).1 with
    | skip => exact absurd h hne
    | _ => rfl
  have hds := deadSkips_execOp s (.stepReader rid)
  simpa [execOp, hnf] using hds

theorem noPinnedDead_step_single_reader {s : System Value} (wf : WellFormed s)
    (hnpd : NoPinnedDead s) (hsingle : s.readers.length ≤ 1)
    (op : Op Value) (hsingle' : (execOp s op).2.1.readers.length ≤ 1) :
    NoPinnedDead (execOp s op).2.1 := by
  have hwf' := (wellFormed_step wf op).1
  cases hnil : (execOp s op).2.1.readers with
  | nil => exact (no_dead_when_no_readers hwf' hnil).2.2
  | cons e rest =>
      have hrest_nil : rest = [] := by
        rw [hnil] at hsingle'
        cases rest with
        | nil => rfl
        | cons _ _ => simp at hsingle'
      subst hrest_nil
      cases op with
      | add v =>
          intro id hid row d hrec hd
          have hhor_eq : horizon (execOp s (.add v)).2.1 = horizon s := by
            have hreaders_eq : s.readers = [e] := hnil
            have he_le : e.2.openTime ≤ s.clock :=
              (wf.readers_admissible e (by rw [hreaders_eq]; exact List.mem_cons_self ..)).1
            simp only [horizon, execOp, add, addPlaced, hreaders_eq, horizonOf]
            rw [Nat.min_eq_left he_le, Nat.min_eq_left (he_le.trans (Nat.le_succ _))]
          rw [hhor_eq]
          simp only [execOp, add, addPlaced, List.mem_append, List.mem_singleton] at hid hrec
          rcases hid with hid | rfl
          · have hne : id ≠ s.nextId := Nat.ne_of_lt (wf.linked_lt_next id hid)
            rw [Function.update_of_ne hne] at hrec
            exact hnpd id hid row d hrec hd
          · simp only [Function.update_self, Option.some.injEq] at hrec
            subst hrec; cases hd
      | addPlaced v pl =>
          intro id hid row d hrec hd
          have hhor_eq : horizon (execOp s (.addPlaced v pl)).2.1 = horizon s := by
            have hreaders_eq : s.readers = [e] := hnil
            have he_le : e.2.openTime ≤ s.clock :=
              (wf.readers_admissible e (by rw [hreaders_eq]; exact List.mem_cons_self ..)).1
            simp only [horizon, execOp, addPlaced, hreaders_eq, horizonOf]
            rw [Nat.min_eq_left he_le, Nat.min_eq_left (he_le.trans (Nat.le_succ _))]
          rw [hhor_eq]
          simp only [execOp, addPlaced, List.mem_append, List.mem_singleton] at hid hrec
          rcases hid with hid | rfl
          · have hne : id ≠ s.nextId := Nat.ne_of_lt (wf.linked_lt_next id hid)
            rw [Function.update_of_ne hne] at hrec
            exact hnpd id hid row d hrec hd
          · simp only [Function.update_self, Option.some.injEq] at hrec
            subst hrec; cases hd
      | remove target =>
          have hreaders_eq : s.readers = [e] := by
            have : (execOp s (.remove target)).2.1.readers = s.readers := by
              cases h : s.records target with
              | none => simp [execOp, remove, h]
              | some row => cases hd : row.death <;> simp [execOp, remove, h, hd]
            rw [← this, hnil]
          have he_le : e.2.openTime ≤ s.clock :=
            (wf.readers_admissible e (by rw [hreaders_eq]; exact List.mem_cons_self ..)).1
          have hhor_s : horizon s = e.2.openTime := by
            simp [horizon, hreaders_eq, horizonOf, Nat.min_eq_left he_le]
          have hhor_s' : horizon (execOp s (.remove target)).2.1 = e.2.openTime := by
            have hle' : e.2.openTime ≤ (execOp s (.remove target)).2.1.clock :=
              (hwf'.readers_admissible e (by rw [hnil]; exact List.mem_cons_self ..)).1
            simp [horizon, hnil, horizonOf, Nat.min_eq_left hle']
          intro id hid row d hrec hd
          rw [hhor_s']
          simp only [execOp, remove] at hid hrec
          cases hrec0 : s.records target with
          | none =>
              simp only [hrec0] at hid hrec
              rw [← hhor_s]; exact hnpd id hid row d hrec hd
          | some row0 =>
              simp only [hrec0] at hid hrec
              cases hd0 : row0.death with
              | some _ =>
                  simp only [hd0] at hid hrec
                  rw [← hhor_s]; exact hnpd id hid row d hrec hd
              | none =>
                  simp only [hd0] at hid hrec
                  by_cases hEq : id = target
                  · subst hEq
                    simp only [Function.update_self, Option.some.injEq] at hrec
                    subst hrec; injection hd with hd; subst hd; omega
                  · rw [Function.update_of_ne hEq] at hrec
                    have hid_old : id ∈ s.linked := by
                      have hsub : ∀ x ∈ (reclaimCore (Function.update s.records target (some { row0 with death := some (s.clock + 1) }))
                          s.readers (horizonOf (s.clock + 1) s.readers) s.linked (s.retired ++ [target])).1,
                          x ∈ s.linked := by
                        clear hnpd hwf' hsingle hsingle' hnil hreaders_eq he_le hhor_s hhor_s' hid hrec hd hEq hrec0 hd0
                        generalize s.retired ++ [target] = ret
                        generalize s.linked = l
                        induction ret generalizing l with
                        | nil => intro x hx; exact hx
                        | cons a as iha =>
                            intro x hx
                            simp only [reclaimCore] at hx
                            split at hx
                            · split at hx
                              · exact iha l x hx
                              · exact (List.mem_filter.mp (iha (l.filter (· != a)) x hx)).1
                            · exact hx
                      exact hsub id hid
                    rw [← hhor_s]; exact hnpd id hid_old row d hrec hd
      | openReader =>
          have hs_nil : s.readers = [] := by
            simp only [execOp, openReader, List.cons.injEq] at hnil
            exact hnil.2
          have hdead0 := (no_dead_when_no_readers wf hs_nil).2.2
          have hhor_eq : horizon (execOp s .openReader).2.1 = horizon s :=
            (wellFormed_openReader wf).2
          intro id hid row d hrec hd
          rw [hhor_eq]; exact hdead0 id hid row d hrec hd
      | cloneReader rid rewind =>
          -- If `getReader s.readers rid = some _`, `s.readers` had length ≥ 1, so `s'.readers` would have length ≥ 2!
          have hget_none : getReader s.readers rid = none := by
            cases hget : getReader s.readers rid with
            | none => rfl
            | some r =>
                exfalso
                have hmem : (rid, r) ∈ s.readers := getReader_mem hget
                simp only [execOp, cloneReader, hget, List.cons.injEq] at hnil
                rw [hnil.2] at hmem; cases hmem
          have hs'_eq : (execOp s (.cloneReader rid rewind)).2.1 = s := by
            simp [execOp, cloneReader, hget_none]
          rw [hs'_eq]; exact hnpd
      | stepReader rid =>
          have hhor_eq : horizon (execOp s (.stepReader rid)).2.1 = horizon s :=
            (wellFormed_stepReader wf rid).2
          intro id hid row d hrec hd
          rw [hhor_eq]
          have hsub : id ∈ s.linked ∧ s.records id = some row := by
            simp only [execOp, stepReader] at hid hrec
            cases hget : getReader s.readers rid with
            | none => simp only [hget] at hid hrec; exact ⟨hid, hrec⟩
            | some r =>
                simp only [hget] at hid hrec
                cases hcur : r.cursor with
                | none => simp only [hcur] at hid hrec; exact ⟨hid, hrec⟩
                | some c =>
                    simp only [hcur] at hid hrec
                    by_cases hge : r.ceiling ≤ c
                    · simp only [hge, ↓reduceIte] at hid hrec
                      split at hid
                      · exact ⟨(List.mem_filter.mp hid).1, hrec⟩
                      · exact ⟨hid, hrec⟩
                    · simp only [hge, ↓reduceIte] at hid hrec
                      cases hat : StampedSnapshots.atTime s.toStamped r.openTime c with
                      | none =>
                          simp only [hat] at hid hrec
                          split at hid
                          · exact ⟨(List.mem_filter.mp hid).1, hrec⟩
                          · exact ⟨hid, hrec⟩
                      | some pair =>
                          simp only [hat] at hid hrec
                          split at hid
                          · exact ⟨(List.mem_filter.mp hid).1, hrec⟩
                          · exact ⟨hid, hrec⟩
          exact hnpd id hsub.1 row d hsub.2 hd
      | closeReader rid =>
          have hget_none : getReader s.readers rid = none := by
            cases hget : getReader s.readers rid with
            | none => rfl
            | some r =>
                exfalso
                have hmem : (rid, r) ∈ s.readers := getReader_mem hget
                cases hrs : s.readers with
                | nil => rw [hrs] at hmem; cases hmem
                | cons a tl =>
                    rw [hrs] at hsingle
                    cases tl with
                    | cons _ _ => simp at hsingle
                    | nil =>
                        rw [hrs, List.mem_singleton] at hmem; subst hmem
                        simp [execOp, closeReader, hrs, getReader, eraseReader] at hnil
          have hs'_eq : (execOp s (.closeReader rid)).2.1 = s := by
            simp [execOp, closeReader, hget_none]
          rw [hs'_eq]; exact hnpd
      | relocate id pl =>
          have hhor_eq : horizon (execOp s (.relocate id pl)).2.1 = horizon s :=
            (wellFormed_relocate wf id pl).2
          intro x hx row d hrec hd
          rw [hhor_eq]
          cases hri : s.records id <;>
            (simp only [execOp, relocate, hri] at hx hrec; exact hnpd x hx row d hrec hd)

/-- Predicate that a schedule keeps `readers.length ≤ 1` at every step. -/
def SingleReaderSchedule (s : System Value) : List (Op Value) → Prop
  | [] => s.readers.length ≤ 1
  | op :: ops => s.readers.length ≤ 1 ∧ SingleReaderSchedule (execOp s op).2.1 ops

/-- Count of `.skip` results in a trace. -/
def skipCount (results : List (StepResult Value)) : Nat :=
  (results.filter (fun r => match r with | .skip => true | _ => false)).length

theorem deadSkips_eq_skipCount (s : System Value) (ops : List (Op Value)) :
    (runOps s ops).2.2.deadSkips = skipCount (runOps s ops).2.1 := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
      simp only [runOps, StepWork.add, deadSkips_execOp, ih, skipCount, List.filter_cons]
      cases (execOp s op).1 <;> simp [StepResult.isSkip, Nat.add_comm]

theorem single_reader_zero_skips_from {s : System Value} (wf : WellFormed s)
    (hnpd : NoPinnedDead s) (ops : List (Op Value))
    (hsr : SingleReaderSchedule s ops) :
    (runOps s ops).2.2.deadSkips = 0 ∧ skipCount (runOps s ops).2.1 = 0 := by
  suffices h : skipCount (runOps s ops).2.1 = 0 by
    exact ⟨by rw [deadSkips_eq_skipCount, h], h⟩
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
      rcases hsr with ⟨hsingle, hsr_rest⟩
      have hsingle' : (execOp s op).2.1.readers.length ≤ 1 := by
        cases ops with
        | nil => exact hsr_rest
        | cons _ _ => exact hsr_rest.1
      have hwf1 := (wellFormed_step wf op).1
      have hnpd1 := noPinnedDead_step_single_reader wf hnpd hsingle op hsingle'
      have hrest := ih hwf1 hnpd1 hsr_rest
      have hnot_skip : (execOp s op).1 ≠ .skip := by
        cases op with
        | add _ | addPlaced _ _ | openReader => simp [execOp]
        | remove id =>
            simp only [execOp, remove]
            cases s.records id with
            | none => simp
            | some row => cases row.death <;> simp
        | cloneReader rid rewind =>
            simp only [execOp, cloneReader]
            cases getReader s.readers rid <;> simp
        | closeReader rid =>
            simp only [execOp, closeReader]
            cases getReader s.readers rid <;> simp
        | relocate id pl =>
            simp only [execOp, relocate]
            cases s.records id <;> simp
        | stepReader rid =>
            cases hget : getReader s.readers rid with
            | none => simp [execOp, stepReader, hget]
            | some r =>
                have hr_mem : (rid, r) ∈ s.readers := getReader_mem hget
                have hs_eq : s.readers = [(rid, r)] := by
                  cases hrs : s.readers with
                  | nil => rw [hrs] at hr_mem; cases hr_mem
                  | cons a tl =>
                      rw [hrs] at hsingle
                      cases tl with
                      | cons _ _ => simp at hsingle
                      | nil =>
                          rw [hrs, List.mem_singleton] at hr_mem
                          rw [hr_mem]
                have hhor : r.openTime = horizon s := by
                  have hle := (wf.readers_admissible (rid, r) hr_mem).1
                  simp [horizon, hs_eq, horizonOf, Nat.min_eq_left hle]
                exact (no_dead_skips_when_at_horizon wf hnpd hget hhor).1
      simp only [runOps, skipCount, List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact hrest

/-- Theorem 4c (`single_reader_zero_skips_and_linear_cost`): across ANY schedule
of `m` operations from `empty` with `readers.length ≤ 1` at every step,
`deadSkips = 0`, `tailCopies = 0`, and `work.total ≤ 3 * m`. -/
theorem single_reader_zero_skips_and_linear_cost (ops : List (Op Value))
    (hsr : SingleReaderSchedule (empty : System Value) ops) :
    let (_, trace, work) := runOps (empty : System Value) ops
    work.deadSkips = 0 ∧ skipCount trace = 0 ∧ work.tailCopies = 0 ∧ work.total ≤ 3 * ops.length := by
  rcases single_reader_zero_skips_from wellFormed_empty noPinnedDead_empty ops hsr with ⟨hds, hsc⟩
  rcases amortized_work_bound ops with ⟨htot, htc⟩
  exact ⟨hds, hsc, htc, htot⟩

/-- Theorem 4d (`general_dead_skip_bound`): even under arbitrary overlapping
readers,
(1) any `.skip` in `stepReader s rid` occurs on an occurrence `id` with
    `death = some d` satisfying EITHER `horizon s < d ≤ r.openTime` or
    `d ≤ horizon s ∧ Pinned s id`; AND
(2) `deadLinkedCount s ≤ s.retired.length + s.readers.length`. -/
theorem general_dead_skip_bound {s : System Value} (wf : WellFormed s) :
    (∀ rid r, getReader s.readers rid = some r → (stepReader s rid).1 = .skip →
      ∃ id row d, r.cursor = some id ∧ id < r.ceiling ∧ s.records id = some row ∧
        row.death = some d ∧ d ≤ r.openTime ∧
        ((horizon s < d ∧ id ∈ s.retired) ∨ (d ≤ horizon s ∧ Pinned s id))) ∧
    deadLinkedCount s ≤ s.retired.length + s.readers.length := by
  constructor
  · intro rid r hget hskip
    unfold stepReader at hskip
    rw [hget] at hskip
    cases hcur : r.cursor with
    | none => simp [hcur] at hskip
    | some id =>
        simp only [hcur] at hskip
        by_cases hge : r.ceiling ≤ id
        · simp [hge] at hskip
        · simp only [hge, ↓reduceIte] at hskip
          have hlt : id < r.ceiling := Nat.lt_of_not_le hge
          have hr_mem : (rid, r) ∈ s.readers := getReader_mem hget
          have hid_link : id ∈ s.linked := wf.readers_cursor_linked (rid, r) hr_mem id hcur
          have hsome : (s.records id).isSome := (wf.records_dom id).mpr (wf.linked_lt_next id hid_link)
          cases hrec : s.records id with
          | none => simp [hrec] at hsome
          | some row =>
              have hborn : row.born ≤ r.openTime := wf.readers_born_le (rid, r) hr_mem id hlt row hrec
              have hat_none : StampedSnapshots.atTime s.toStamped r.openTime id = none := by
                cases hat : StampedSnapshots.atTime s.toStamped r.openTime id with
                | none => rfl
                | some pair => rcases pair with ⟨occ, val⟩; simp [hat] at hskip
              cases hd : row.death with
              | none =>
                  simp [StampedSnapshots.atTime, System.toStamped, hrec, StampedSnapshots.visible,
                    hborn, hd] at hat_none
              | some d =>
                  have hdle : d ≤ r.openTime := by
                    by_contra hgt
                    have hlt' : r.openTime < d := Nat.lt_of_not_le hgt
                    simp [StampedSnapshots.atTime, System.toStamped, hrec, StampedSnapshots.visible,
                      hborn, hd, hlt'] at hat_none
                  refine ⟨id, row, d, rfl, hlt, hrec, hd, hdle, ?_⟩
                  by_cases hgt : horizon s < d
                  · exact Or.inl ⟨hgt, wf.complete_post_horizon id row d hrec hd hgt⟩
                  · exact Or.inr ⟨Nat.le_of_not_lt hgt, ⟨rid, r, hr_mem, hcur⟩⟩
  · set deadList := s.linked.filter (fun id => !isLiveRecord s.records id)
    have hdead_nodup : deadList.Nodup :=
      (wf.linked_sorted.imp (fun {a b} hlt => Nat.ne_of_lt hlt)).filter _
    set pinnedCursors := s.readers.filterMap (fun e => e.2.cursor)
    have hsub : ∀ id ∈ deadList, id ∈ s.retired ++ pinnedCursors := by
      intro id hid
      rcases List.mem_filter.mp hid with ⟨hlink, hnotlive⟩
      rcases wf.linked_tight id hlink with ⟨row, hrec, hd⟩ | hret | ⟨_, _, _, _, _, ⟨rid, r, hmem, hcur⟩⟩
      · simp [isLiveRecord, hrec, hd] at hnotlive
      · exact List.mem_append.mpr (Or.inl hret)
      · exact List.mem_append.mpr (Or.inr (List.mem_filterMap.mpr ⟨(rid, r), hmem, hcur⟩))
    have hlen_le : deadList.length ≤ (s.retired ++ pinnedCursors).length :=
      List.Nodup.length_le_of_subset hdead_nodup hsub
    have hpinned_le : pinnedCursors.length ≤ s.readers.length :=
      List.length_filterMap_le _ _
    change deadLinkedCount s ≤ (s.retired ++ pinnedCursors).length at hlen_le
    simp only [List.length_append] at hlen_le
    omega

/-! ## Section 7: Live Drain-With-Remove & Fresh-Cursor-After-Remove Loops (Theorem 3) -/

/-- Kept-cursor streaming drain-and-remove loop on an already-open reader `rid`:
steps `rid`, immediately removes each yielded `occId`, and closes `rid` upon
`.exhausted`. Returns `(delivered, finalState, totalWork, opCount)`. -/
def drainReaderLoop (rid : Nat) :
    Nat → System Value → List (Nat × Value) × System Value × StepWork × Nat
  | 0, s => ([], s, StepWork.zero, 0)
  | fuel + 1, s =>
      let r1 := stepReader s rid
      match r1.1 with
      | .deliver id val =>
          let r2 := remove r1.2.1 id
          let r3 := drainReaderLoop rid fuel r2.2.1
          ((id, val) :: r3.1, r3.2.1, (r1.2.2.add r2.2.2).add r3.2.2.1, 2 + r3.2.2.2)
      | .skip =>
          let r2 := drainReaderLoop rid fuel r1.2.1
          (r2.1, r2.2.1, r1.2.2.add r2.2.2.1, 1 + r2.2.2.2)
      | .exhausted =>
          let r2 := closeReader r1.2.1 rid
          ([], r2.2.1, r1.2.2.add r2.2.2, 2)
      | _ => ([], r1.2.1, r1.2.2, 1)

/-- Full kept-cursor streaming `open; (step; remove)*; close`. -/
def drainAndRemove (s : System Value) : List (Nat × Value) × System Value × StepWork × Nat :=
  let r0 := openReader s
  let r1 := drainReaderLoop r0.1 (s.linked.length + 1) r0.2.1
  (r1.1, r1.2.1, r0.2.2.add r1.2.2.1, 1 + r1.2.2.2)

/-- Fresh-cursor-after-each-removal loop (`open; step; close; remove` repeated
until exhausted). Returns `(delivered, finalState, totalWork, opCount)`. -/
def onceAndRemoveLoop : Nat → System Value → List (Nat × Value) × System Value × StepWork × Nat
  | 0, s => ([], s, StepWork.zero, 0)
  | fuel + 1, s =>
      let r0 := openReader s
      let r1 := stepReader r0.2.1 r0.1
      let r2 := closeReader r1.2.1 r0.1
      match r1.1 with
      | .deliver id val =>
          let r3 := remove r2.2.1 id
          let r4 := onceAndRemoveLoop fuel r3.2.1
          ((id, val) :: r4.1, r4.2.1, ((r0.2.2.add r1.2.2).add (r2.2.2.add r3.2.2)).add r4.2.2.1, 4 + r4.2.2.2)
      | .skip =>
          let r3 := onceAndRemoveLoop fuel r2.2.1
          (r3.1, r3.2.1, (r0.2.2.add r1.2.2).add (r2.2.2.add r3.2.2.1), 3 + r3.2.2.2)
      | .exhausted =>
          ([], r2.2.1, (r0.2.2.add r1.2.2).add r2.2.2, 3)
      | _ => ([], r2.2.1, (r0.2.2.add r1.2.2).add r2.2.2, 3)

/-- Helper: in `reclaimCore` with `readers = []`, if every element in `ret` is
dead at or before `clock`, all of `ret` is popped and unlinked (`u = ret.length`). -/
private theorem reclaimCore_nil_readers_all_dead
    (records : Nat → Option (StampedSnapshots.Row Value)) (clock : Nat)
    (l ret : List Nat) (hall : ∀ x ∈ ret, isDeadAtOrBefore records clock x = true) :
    (reclaimCore records [] clock l ret).2.1 = [] ∧
    (reclaimCore records [] clock l ret).2.2.1 = ret.length := by
  induction ret generalizing l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih =>
      have ha := hall a (List.mem_cons_self ..)
      simp only [reclaimCore, ha, ↓reduceIte, isPinned, List.any_nil, Bool.false_eq_true]
      rcases ih (l.filter (· != a)) (fun x hx => hall x (List.mem_cons_of_mem _ hx)) with ⟨h1, h2⟩
      exact ⟨h1, by simp [h2]; omega⟩

private theorem drainReaderLoop_exhausted {rid fuel : Nat} {s s1 : System Value} {w1 : StepWork}
    (hstep : stepReader s rid = (.exhausted, s1, w1)) :
    drainReaderLoop rid (fuel + 1) s =
      let r2 := closeReader s1 rid
      ([], r2.2.1, w1.add r2.2.2, 2) := by
  rw [drainReaderLoop]; simp only [hstep]

private theorem drainReaderLoop_deliver {rid fuel id : Nat} {val : Value}
    {s s1 s2 : System Value} {w1 w2 : StepWork} {b : Bool}
    (hstep : stepReader s rid = (.deliver id val, s1, w1))
    (hrem : remove s1 id = (b, s2, w2)) :
    drainReaderLoop rid (fuel + 1) s =
      let r3 := drainReaderLoop rid fuel s2
      ((id, val) :: r3.1, r3.2.1, (w1.add w2).add r3.2.2.1, 2 + r3.2.2.2) := by
  rw [drainReaderLoop]; simp only [hstep, hrem]

private theorem onceAndRemoveLoop_exhausted {fuel : Nat} {s s1 s2 : System Value} {w1 w2 : StepWork} {res2 : StepResult Value}
    (hstep : stepReader (openReader s).2.1 (openReader s).1 = (.exhausted, s1, w1))
    (hclose : closeReader s1 (openReader s).1 = (res2, s2, w2)) :
    onceAndRemoveLoop (fuel + 1) s =
      ([], s2, ((openReader s).2.2.add w1).add w2, 3) := by
  rw [onceAndRemoveLoop]; simp only [hstep, hclose]

private theorem onceAndRemoveLoop_deliver {fuel id : Nat} {val : Value}
    {s s1 s2 s3 : System Value} {w1 w2 w3 : StepWork} {res2 : StepResult Value} {b : Bool}
    (hstep : stepReader (openReader s).2.1 (openReader s).1 = (.deliver id val, s1, w1))
    (hclose : closeReader s1 (openReader s).1 = (res2, s2, w2))
    (hrem : remove s2 id = (b, s3, w3)) :
    onceAndRemoveLoop (fuel + 1) s =
      let r4 := onceAndRemoveLoop fuel s3
      ((id, val) :: r4.1, r4.2.1, (((openReader s).2.2.add w1).add (w2.add w3)).add r4.2.2.1, 4 + r4.2.2.2) := by
  rw [onceAndRemoveLoop]; simp only [hstep, hclose, hrem]

/-- Helper for `drainReaderLoop` when `rid` is the sole active reader and every
remaining node `< r.ceiling` is currently live. -/
private theorem drainReaderLoop_sole_live :
    ∀ (k : Nat) (s : System Value) (rid : Nat) (r : Reader),
      WellFormed s → NoPinnedDead s →
      s.readers = [(rid, r)] →
      (∀ id ∈ (linkedFrom s.linked r.cursor).filter (· < r.ceiling),
        isLiveRecord s.records id = true) →
      ((linkedFrom s.linked r.cursor).filter (· < r.ceiling)).length = k →
    let res := drainReaderLoop rid (k + 1) s
    res.1 = readerView s r ∧
    res.2.2.1.deadSkips = 0 ∧
    res.2.2.1.tailCopies = 0 ∧
    res.2.2.2 = 2 * k + 2 ∧
    res.2.2.1.total = 3 * k + 2 + s.retired.length ∧
    WellFormed res.2.1 ∧
    res.2.1.readers = [] ∧
    res.2.1.retired = [] ∧
    OccImmutable s res.2.1 ∧
    (∀ id, id ∉ (linkedFrom s.linked r.cursor).filter (· < r.ceiling) → res.2.1.records id = s.records id) ∧
    (∀ id ∈ (linkedFrom s.linked r.cursor).filter (· < r.ceiling),
      ∃ row d, res.2.1.records id = some row ∧ row.death = some d) := by
  intro k
  induction k with
  | zero =>
      intro s rid r wf hnpd hsole _ hlen
      have hnil_ids : (linkedFrom s.linked r.cursor).filter (· < r.ceiling) = [] :=
        List.eq_nil_of_length_eq_zero hlen
      have hr_mem : (rid, r) ∈ s.readers := by simp [hsole]
      have hstep_exh : stepReader s rid =
          (.exhausted, { s with readers := [(rid, { r with cursor := none })] }, ⟨1, 0, 0, 0⟩) := by
        cases hcur : r.cursor with
        | none =>
            have hr_eq : { r with cursor := none } = r := by cases r; simp_all
            have hs_eq : s = { s with readers := [(rid, r)] } := by cases s; simp_all
            simp [stepReader, hsole, getReader, hcur, hr_eq, ← hs_eq]
        | some id =>
            have hid_link : id ∈ s.linked := wf.readers_cursor_linked (rid, r) hr_mem id hcur
            have hge : r.ceiling ≤ id := by
              by_contra hlt
              have hmem : id ∈ (linkedFrom s.linked r.cursor).filter (· < r.ceiling) := by
                simp [hcur, linkedFrom, hid_link, Nat.lt_of_not_le hlt]
              rw [hnil_ids] at hmem; cases hmem
            have hnotdead : isDeadAtOrBefore s.records (horizon s) id = false := by
              by_contra hd
              have hdt := Bool.eq_true_of_not_eq_false hd
              rcases (isDeadAtOrBefore_eq_true_iff s.records (horizon s) id).mp hdt with ⟨row, d, hrec, hdd, hle⟩
              have hgt := hnpd id hid_link row d hrec hdd
              omega
            simp [stepReader, hsole, getReader, hcur, hge, hnotdead, updateReader]
      set s1 : System Value := { s with readers := [(rid, { r with cursor := none })] }
      have hwf1 : WellFormed s1 := by
        have := (wellFormed_stepReader wf rid).1; rw [hstep_exh] at this; exact this
      have hwf2 : WellFormed (closeReader s1 rid).2.1 := (wellFormed_closeReader hwf1 rid).1
      have hret_dead : ∀ x ∈ s.retired, isDeadAtOrBefore s.records s.clock x = true := by
        intro x hx
        rcases wf.retired_death_gt_horizon x hx with ⟨row, d, hrec, hd, _⟩
        have hdle := (wf.records_stamps x row hrec).2 d hd |>.2
        exact (isDeadAtOrBefore_eq_true_iff s.records s.clock x).mpr ⟨row, d, hrec, hd, hdle⟩
      have hrc_nil := reclaimCore_nil_readers_all_dead s.records s.clock s.linked s.retired hret_dead
      have hclose_eq :
          (closeReader s1 rid).2.1.readers = [] ∧
          (closeReader s1 rid).2.1.retired = [] ∧
          (closeReader s1 rid).2.1.records = s.records ∧
          (closeReader s1 rid).2.2 = ⟨1, s.retired.length, 0, 0⟩ := by
        have hget1 : getReader s1.readers rid = some { r with cursor := none } := by simp [s1, getReader]
        simp [closeReader, hget1, s1, eraseReader, horizonOf, reclaim, hrc_nil.1, hrc_nil.2]
      have hview_nil : readerView s r = [] := by unfold readerView; rw [hnil_ids]; rfl
      have himm1 : OccImmutable s s1 := by
        have := occId_immutable_step wf (.stepReader rid); simpa [execOp, hstep_exh] using this
      have himm2 : OccImmutable s1 (closeReader s1 rid).2.1 := occId_immutable_step hwf1 (.closeReader rid)
      dsimp only
      rw [drainReaderLoop_exhausted hstep_exh, hview_nil]
      refine ⟨rfl, by simp [StepWork.add, hclose_eq.2.2.2], by simp [StepWork.add, hclose_eq.2.2.2],
        rfl, by simp [StepWork.total, StepWork.add, hclose_eq.2.2.2],
        hwf2, hclose_eq.1, hclose_eq.2.1, occImmutable_trans himm1 himm2,
        fun id _ => hclose_eq.2.2.1 ▸ rfl, fun id hid => by rw [hnil_ids] at hid; cases hid⟩
  | succ k ih =>
      intro s rid r wf hnpd hsole hallLive hlen
      have hr_mem : (rid, r) ∈ s.readers := by simp [hsole]
      have hle_clock : r.openTime ≤ s.clock := (wf.readers_admissible (rid, r) hr_mem).1
      have hhor_eq : horizon s = r.openTime := by
        simp [horizon, hsole, horizonOf, Nat.min_eq_left hle_clock]
      cases hcur : r.cursor with
      | none => simp [linkedFrom, hcur] at hlen
      | some id =>
          have hid_link : id ∈ s.linked := wf.readers_cursor_linked (rid, r) hr_mem id hcur
          have hlt : id < r.ceiling := by
            by_contra hge
            have hnil : (linkedFrom s.linked r.cursor).filter (· < r.ceiling) = [] := by
              rw [hcur, List.filter_eq_nil_iff]
              intro x hx
              have hxge : id ≤ x := by simpa [linkedFrom] using (List.mem_filter.mp hx).2
              simp [show ¬ (x < r.ceiling) by omega]
            rw [hnil] at hlen; cases hlen
          have hcons := readerView_step_cons wf hcur hid_link hlt
          set nextCur := boundedNext s.linked id r.ceiling
          set tailIds := (linkedFrom s.linked nextCur).filter (· < r.ceiling)
          have htail_len : tailIds.length = k := by
            rw [hcons, List.length_cons] at hlen; omega
          have hid_live : isLiveRecord s.records id = true :=
            hallLive id (by rw [hcons]; exact List.mem_cons_self ..)
          cases hrec : s.records id with
          | none => simp [isLiveRecord, hrec] at hid_live
          | some row =>
              have hd : row.death = none := by
                cases hd' : row.death with
                | none => rfl
                | some _ => simp [isLiveRecord, hrec, hd'] at hid_live
              have hborn : row.born ≤ r.openTime := wf.readers_born_le (rid, r) hr_mem id hlt row hrec
              have hat : StampedSnapshots.atTime s.toStamped r.openTime id = some (id, row.value) := by
                simp [StampedSnapshots.atTime, System.toStamped, hrec, StampedSnapshots.visible, hborn, hd]
              have hnotdead : isDeadAtOrBefore s.records (horizon s) id = false := by
                simp [isDeadAtOrBefore, hrec, hd]
              have hstep1 : stepReader s rid =
                  (.deliver id row.value, { s with readers := [(rid, { r with cursor := nextCur })] }, ⟨1, 0, 0, 0⟩) := by
                simp [stepReader, hsole, getReader, hcur, show ¬ (r.ceiling ≤ id) by omega,
                  hnotdead, hat, updateReader, nextCur]
              set s1 : System Value := { s with readers := [(rid, { r with cursor := nextCur })] }
              have hwf1 : WellFormed s1 := by
                have := (wellFormed_stepReader wf rid).1; rw [hstep1] at this; exact this
              have hnpd1 : NoPinnedDead s1 := by
                have := noPinnedDead_step_single_reader wf hnpd (by simp [hsole]) (.stepReader rid)
                  (by simp [execOp, hstep1, s1])
                simpa [execOp, hstep1] using this
              have hhor2 : horizonOf (s.clock + 1) [(rid, { r with cursor := nextCur })] = r.openTime := by
                simp [horizonOf, Nat.min_eq_left (hle_clock.trans (Nat.le_succ _))]
              set records2 := Function.update s.records id (some { row with death := some (s.clock + 1) })
              have hrc2_nop : reclaimCore records2 [(rid, { r with cursor := nextCur })] r.openTime
                  s.linked (s.retired ++ [id]) = (s.linked, s.retired ++ [id], 0, 0) := by
                cases hret : s.retired with
                | nil =>
                    have hnd : isDeadAtOrBefore records2 r.openTime id = false := by
                      simp [isDeadAtOrBefore, records2, show ¬ (s.clock + 1 ≤ r.openTime) by omega]
                    simp [reclaimCore, hnd]
                | cons a as =>
                    have ha_mem : a ∈ s.retired := by rw [hret]; exact List.mem_cons_self ..
                    rcases wf.retired_death_gt_horizon a ha_mem with ⟨ra, da, hra, hda, hgta⟩
                    have hna : a ≠ id := by
                      intro hEq; subst hEq
                      rw [hrec] at hra; injection hra with hra; subst hra; rw [hd] at hda; cases hda
                    have hnd : isDeadAtOrBefore records2 r.openTime a = false := by
                      simp [isDeadAtOrBefore, records2, Function.update_of_ne hna, hra, hda,
                        show ¬ (da ≤ r.openTime) by omega]
                    simp [reclaimCore, hnd]
              have hrem2 : remove s1 id =
                  (true,
                   { clock := s.clock + 1, nextId := s.nextId, records := records2,
                     placement := s.placement, linked := s.linked, retired := s.retired ++ [id],
                     readers := [(rid, { r with cursor := nextCur })], nextReader := s.nextReader },
                   ⟨1, 0, 0, 0⟩) := by
                simp [remove, s1, hrec, hd, hhor2, reclaim, hrc2_nop, records2]
              set s2 := (remove s1 id).2.1
              have hwf2 : WellFormed s2 := (wellFormed_remove hwf1 id).1
              have hnpd2 : NoPinnedDead s2 := by
                have := noPinnedDead_step_single_reader hwf1 hnpd1 (by simp [s1]) (.remove id)
                  (by simp [execOp, hrem2])
                simpa [execOp] using this
              have hs2_fields : s2.linked = s.linked ∧ s2.readers = [(rid, { r with cursor := nextCur })] ∧
                  s2.retired = s.retired ++ [id] ∧ s2.records = records2 := by
                simp [s2, hrem2]
              have hrem2' : remove s1 id = (true, s2, ⟨1, 0, 0, 0⟩) := by
                simp [s2, hrem2]
              have htail_gt : ∀ x ∈ tailIds, id < x := by
                intro x hx
                have hsort : ((linkedFrom s.linked r.cursor).filter (· < r.ceiling)).Pairwise (· < ·) := by
                  rw [hcur]; exact (wf.linked_sorted.filter _).filter _
                rw [hcons, List.pairwise_cons] at hsort
                exact hsort.1 x hx
              have hallLive2 : ∀ x ∈ (linkedFrom s2.linked nextCur).filter (· < r.ceiling),
                  isLiveRecord s2.records x = true := by
                intro x hx
                rw [hs2_fields.1] at hx
                have hne : x ≠ id := Nat.ne_of_gt (htail_gt x hx)
                rw [hs2_fields.2.2.2]
                simpa [isLiveRecord, records2, Function.update_of_ne hne] using
                  hallLive x (by rw [hcons]; exact List.mem_cons_of_mem _ hx)
              have hih := ih s2 rid { r with cursor := nextCur } hwf2 hnpd2 hs2_fields.2.1
                hallLive2 (by rw [hs2_fields.1]; exact htail_len)
              rcases hih with ⟨hout, hds, htc, hops, htot, hwf3, hr3, hret3, himm3, hkeep3, hdead3⟩
              have hview_s2 : readerView s2 { r with cursor := nextCur } =
                  readerView s { r with cursor := nextCur } := by
                unfold readerView
                rw [hs2_fields.1]
                apply List.filterMap_congr
                intro x hx
                have hne : x ≠ id := Nat.ne_of_gt (htail_gt x hx)
                simp [StampedSnapshots.atTime, System.toStamped, hs2_fields.2.2.2, records2, Function.update_of_ne hne]
              have hview_cons : readerView s r =
                  (id, row.value) :: readerView s { r with cursor := nextCur } := by
                unfold readerView; rw [hcons, List.filterMap_cons, hat]
              have himm1 : OccImmutable s s1 := by
                have := occId_immutable_step wf (.stepReader rid); simpa [execOp, hstep1] using this
              have himm2 : OccImmutable s1 s2 := occId_immutable_step hwf1 (.remove id)
              dsimp only
              rw [drainReaderLoop_deliver hstep1 hrem2']
              dsimp only
              refine ⟨by rw [hout, hview_s2, hview_cons],
                by simp [StepWork.add, hds],
                by simp [StepWork.add, htc],
                by omega,
                by rw [StepWork.total_add, StepWork.total_add, htot, hs2_fields.2.2.1]; simp [StepWork.total]; omega,
                hwf3, hr3, hret3, occImmutable_trans himm1 (occImmutable_trans himm2 himm3), ?_, ?_⟩
              · intro x hx
                rw [← hcur, hcons, List.mem_cons, not_or] at hx
                have hx_keep := hkeep3 x (by rw [hs2_fields.1]; exact hx.2)
                rw [hx_keep, hs2_fields.2.2.2]
                simp [records2, Function.update_of_ne hx.1]
              · intro x hx
                rw [← hcur, hcons, List.mem_cons] at hx
                rcases hx with hxEq | hx_tail
                · subst x
                  have hx_nid : id ∉ tailIds := fun hm => Nat.lt_irrefl id (htail_gt id hm)
                  have hrec3 := hkeep3 id (by rw [hs2_fields.1]; exact hx_nid)
                  exact ⟨{ row with death := some (s.clock + 1) }, s.clock + 1,
                    by rw [hrec3, hs2_fields.2.2.2]; simp [records2], rfl⟩
                · exact hdead3 x (by rw [hs2_fields.1]; exact hx_tail)

/-- Theorem 3a (`drainAndRemove_exact`, kept-cursor streaming `open; (step; remove)*; close`):
starting from ANY well-formed state `s` with no other open readers (`s.readers = []`),
`drainAndRemove s` delivers the exact live FIFO stream `entrySnapshot s.toStamped s.clock s.nextId`
(preserving duplicate copies with distinct lasting IDs), incurs `0` dead skips, `0` tail copies,
total work `= 3 * n + 3 ≤ 3 * numOps` (where `numOps = 2 * n + 3`), leaves `linked = []` and
`retired = []`, and leaves all non-live records untouched. -/
theorem drainAndRemove_exact {s : System Value} (wf : WellFormed s) (hnil : s.readers = []) :
    let snap := entrySnapshot s.toStamped s.clock s.nextId
    let res := drainAndRemove s
    res.1 = snap ∧
    res.2.2.1.deadSkips = 0 ∧
    res.2.2.1.tailCopies = 0 ∧
    res.2.2.2 = 2 * snap.length + 3 ∧
    res.2.2.1.total = 3 * snap.length + 3 ∧
    res.2.2.1.total ≤ 3 * res.2.2.2 ∧
    WellFormed res.2.1 ∧
    res.2.1.linked = [] ∧
    res.2.1.retired = [] ∧
    res.2.1.readers = [] ∧
    OccImmutable s res.2.1 ∧
    (∀ id, id ∉ s.linked → res.2.1.records id = s.records id) := by
  rcases no_dead_when_no_readers wf hnil with ⟨hret_nil, hdead0, hnpd⟩
  have hwf0 := (wellFormed_openReader wf).1
  have hnpd0 : NoPinnedDead (openReader s).2.1 :=
    noPinnedDead_step_single_reader wf hnpd (by simp [hnil]) .openReader (by simp [execOp, openReader, hnil])
  set s0 := (openReader s).2.1
  set r0 : Reader := ⟨s.clock, s.nextId, s.linked.head?⟩
  have hsole0 : s0.readers = [(s.nextReader, r0)] := by simp [s0, openReader, hnil, r0]
  have hids_eq : (linkedFrom s0.linked r0.cursor).filter (· < r0.ceiling) = s.linked := by
    have hlf : linkedFrom s.linked s.linked.head? = s.linked := by
      cases hl : s.linked with
      | nil => rfl
      | cons a xs =>
          simp only [List.head?_cons, linkedFrom]
          have hsort := wf.linked_sorted; rw [hl, List.pairwise_cons] at hsort
          rw [List.filter_eq_self]
          intro x hx; simp only [decide_eq_true_eq]
          rcases List.mem_cons.mp hx with rfl | hxs
          · exact le_rfl
          · exact Nat.le_of_lt (hsort.1 x hxs)
    simp only [s0, openReader, r0, hlf]
    rw [List.filter_eq_self]
    intro x hx; simp [wf.linked_lt_next x hx]
  have hallLive0 : ∀ id ∈ (linkedFrom s0.linked r0.cursor).filter (· < r0.ceiling),
      isLiveRecord s0.records id = true := by
    intro id hid
    rw [hids_eq] at hid
    rcases wf.linked_tight id hid with ⟨row, hrec, hd⟩ | hret | ⟨_, _, _, _, _, ⟨_, _, hm, _⟩⟩
    · simp [s0, openReader, isLiveRecord, hrec, hd]
    · rw [hret_nil] at hret; cases hret
    · rw [hnil] at hm; cases hm
  have hloop := drainReaderLoop_sole_live s.linked.length s0 s.nextReader r0 hwf0 hnpd0
    hsole0 hallLive0 (by rw [hids_eq])
  rcases hloop with ⟨hout, hds, htc, hops, htot, hwf', hr', hret', himm', hkeep', hdead'⟩
  have hview0 : readerView s0 r0 = entrySnapshot s.toStamped s.clock s.nextId := by
    simpa [s0, openReader, readerView, System.toStamped, r0] using readerView_of_head wf
  have hsnap_len : (entrySnapshot s.toStamped s.clock s.nextId).length = s.linked.length := by
    rw [← hview0]
    unfold readerView
    rw [hids_eq]
    have hsome : ∀ id ∈ s.linked, (StampedSnapshots.atTime s0.toStamped r0.openTime id).isSome := by
      intro id hid
      have hlv := hallLive0 id (by rw [hids_eq]; exact hid)
      cases hrec : s.records id with
      | none => simp [s0, openReader, isLiveRecord, hrec] at hlv
      | some row =>
          have hd : row.death = none := by
            cases hd' : row.death with
            | none => rfl
            | some _ => simp [s0, openReader, isLiveRecord, hrec, hd'] at hlv
          have hborn := (wf.records_stamps id row hrec).1
          simp [s0, openReader, r0, StampedSnapshots.atTime, System.toStamped, hrec,
            StampedSnapshots.visible, hborn, hd]
    have hlen_fm : ∀ (l : List Nat),
        (∀ id ∈ l, (StampedSnapshots.atTime s0.toStamped r0.openTime id).isSome) →
        (l.filterMap (StampedSnapshots.atTime s0.toStamped r0.openTime)).length = l.length := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a as ih =>
          intro hsm
          have ha := hsm a (List.mem_cons_self ..)
          cases h : StampedSnapshots.atTime s0.toStamped r0.openTime a with
          | none => simp [h] at ha
          | some v =>
              simp only [List.filterMap_cons, h, List.length_cons]
              exact congrArg Nat.succ (ih (fun x hx => hsm x (List.mem_cons_of_mem _ hx)))
    exact hlen_fm s.linked hsome
  set loopRes := drainReaderLoop s.nextReader (s.linked.length + 1) s0
  have hdrain_eq : drainAndRemove s =
      (loopRes.1, loopRes.2.1, (⟨1, 0, 0, 0⟩ : StepWork).add loopRes.2.2.1, 1 + loopRes.2.2.2) := by
    rfl
  have hlinked'_nil : loopRes.2.1.linked = [] := by
    have hdead'_all := (no_dead_when_no_readers hwf' hr').2.1
    cases hl : loopRes.2.1.linked with
    | nil => rfl
    | cons id rest =>
        exfalso
        have hid_in : id ∈ loopRes.2.1.linked := by rw [hl]; exact List.mem_cons_self ..
        have hid_live : isLiveRecord loopRes.2.1.records id = true := by
          unfold deadLinkedCount at hdead'_all
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hdead'_all
          have := hdead'_all id hid_in
          simpa using this
        by_cases hin : id ∈ s.linked
        · rcases hdead' id (by rw [hids_eq]; exact hin) with ⟨row, d, hrec', hd'⟩
          simp [loopRes, isLiveRecord, hrec', hd'] at hid_live
        · have heq := hkeep' id (by rw [hids_eq]; exact hin)
          have hlv_s : isLiveRecord s.records id = true := by
            have hs0r : s0.records = s.records := rfl
            simpa [isLiveRecord, heq, hs0r] using hid_live
          cases hr : s.records id with
          | none => simp [isLiveRecord, hr] at hlv_s
          | some row =>
              have hd : row.death = none := by
                cases hd' : row.death with
                | none => rfl
                | some _ => simp [isLiveRecord, hr, hd'] at hlv_s
              exact hin (wf.complete_live id row hr hd)
  dsimp only
  rw [hdrain_eq]
  dsimp only
  refine ⟨by rw [hout, hview0],
    by simp [StepWork.add, hds],
    by simp [StepWork.add, htc],
    by rw [hops, hsnap_len]; omega,
    by rw [StepWork.total_add, htot, hsnap_len]; simp [StepWork.total, s0, openReader, hret_nil]; omega,
    by rw [StepWork.total_add, htot, hops]; simp [StepWork.total, s0, openReader, hret_nil]; omega,
    hwf', hlinked'_nil, hret', hr', himm', ?_⟩
  intro id hin
  exact hkeep' id (by rw [hids_eq]; exact hin)

/-- Theorem 3b (`onceAndRemoveLoop_exact`, fresh-cursor-after-each-removal
`open; step; close; remove` repeated until exhausted):
starting from ANY well-formed state `s` with `s.readers = []`, delivers the
exact live FIFO stream `entrySnapshot s.toStamped s.clock s.nextId` with `0`
dead skips, `0` tail copies, `numOps = 4 * n + 3`, and total work
`= 5 * n + 3 ≤ 3 * numOps` (strictly linear O(n), eliminating dead-prefix
rescans!). -/
theorem onceAndRemoveLoop_exact :
    ∀ (k : Nat) (s : System Value),
      WellFormed s → s.readers = [] → s.linked.length = k →
    let snap := entrySnapshot s.toStamped s.clock s.nextId
    let res := onceAndRemoveLoop (k + 1) s
    res.1 = snap ∧
    res.2.2.1.deadSkips = 0 ∧
    res.2.2.1.tailCopies = 0 ∧
    res.2.2.2 = 4 * k + 3 ∧
    res.2.2.1.total = 5 * k + 3 ∧
    res.2.2.1.total ≤ 3 * res.2.2.2 ∧
    WellFormed res.2.1 ∧
    res.2.1.linked = [] ∧
    res.2.1.retired = [] ∧
    res.2.1.readers = [] ∧
    OccImmutable s res.2.1 ∧
    (∀ id, id ∉ s.linked → res.2.1.records id = s.records id) := by
  intro k
  induction k with
  | zero =>
      intro s wf hnil hlen
      have hl_nil : s.linked = [] := List.eq_nil_of_length_eq_zero hlen
      have hret_nil := (no_dead_when_no_readers wf hnil).1
      have hsnap_nil : entrySnapshot s.toStamped s.clock s.nextId = [] := by
        rw [← readerView_of_head wf]; simp [readerView, linkedFrom, hl_nil]
      have hstep : stepReader (openReader s).2.1 (openReader s).1 =
          (.exhausted, (openReader s).2.1, ⟨1, 0, 0, 0⟩) := by
        simp [openReader, stepReader, getReader, hl_nil]
      have hclose : closeReader (openReader s).2.1 (openReader s).1 =
          (.closed, { s with nextReader := s.nextReader + 1 }, ⟨1, 0, 0, 0⟩) := by
        simp [openReader, closeReader, getReader, eraseReader, hnil, hl_nil, hret_nil,
          reclaim, reclaimCore]
      have hwf' : WellFormed { s with nextReader := s.nextReader + 1 } := by
        have h1 := (wellFormed_openReader wf).1
        have h2 := (wellFormed_closeReader h1 (openReader s).1).1
        rw [hclose] at h2; exact h2
      dsimp only
      rw [onceAndRemoveLoop_exhausted hstep hclose, hsnap_nil]
      dsimp only
      exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [StepWork.total, StepWork.add, openReader], hwf', hl_nil, hret_nil, hnil,
        occImmutable_refl s, fun _ _ => rfl⟩
  | succ k ih =>
      intro s wf hnil hlen
      rcases no_dead_when_no_readers wf hnil with ⟨hret_nil, _, hnpd⟩
      cases hl : s.linked with
      | nil => rw [hl] at hlen; cases hlen
      | cons id rest =>
          have hrest_len : rest.length = k := by rw [hl, List.length_cons] at hlen; omega
          have hid_link : id ∈ s.linked := by rw [hl]; exact List.mem_cons_self ..
          have hid_lt : id < s.nextId := wf.linked_lt_next id hid_link
          have hid_live : ∃ row, s.records id = some row ∧ row.death = none := by
            rcases wf.linked_tight id hid_link with h1 | h2 | ⟨_, _, _, _, _, ⟨_, _, hm, _⟩⟩
            · exact h1
            · rw [hret_nil] at h2; cases h2
            · rw [hnil] at hm; cases hm
          rcases hid_live with ⟨row, hrec, hd⟩
          have hborn := (wf.records_stamps id row hrec).1
          have hat : StampedSnapshots.atTime s.toStamped s.clock id = some (id, row.value) := by
            simp [StampedSnapshots.atTime, System.toStamped, hrec, StampedSnapshots.visible, hborn, hd]
          have hnotdead : isDeadAtOrBefore s.records s.clock id = false := by
            simp [isDeadAtOrBefore, hrec, hd]
          set s0 := (openReader s).2.1
          have hhor0 : horizon s0 = s.clock := by
            simp [s0, openReader, horizon, hnil, horizonOf]
          have hstep1 : stepReader (openReader s).2.1 (openReader s).1 =
              (.deliver id row.value,
               { s0 with readers := [(s.nextReader, ⟨s.clock, s.nextId, boundedNext (id :: rest) id s.nextId⟩)] },
               ⟨1, 0, 0, 0⟩) := by
            simp [stepReader, s0, openReader, hl, getReader, show ¬ (s.nextId ≤ id) by omega,
              horizon, hnil, horizonOf, hnotdead, System.toStamped, StampedSnapshots.atTime,
              hrec, StampedSnapshots.visible, hborn, hd, updateReader]
          set s1 := (stepReader (openReader s).2.1 (openReader s).1).2.1
          have hstep1' : stepReader (openReader s).2.1 (openReader s).1 =
              (.deliver id row.value, s1, ⟨1, 0, 0, 0⟩) := by
            simp [s1, hstep1]
          have hclose2 : closeReader s1 (openReader s).1 =
              (.closed, { s with nextReader := s.nextReader + 1 }, ⟨1, 0, 0, 0⟩) := by
            have hcur_not_dead : ∀ cid, boundedNext (id :: rest) id s.nextId = some cid →
                isDeadAtOrBefore s.records s.clock cid = false := by
              intro cid hcid
              have hcmem : cid ∈ s.linked := by
                rw [hl]; exact (boundedNext_mem (by rw [← hl]; exact wf.linked_sorted) hcid).1
              rcases wf.linked_tight cid hcmem with ⟨rc, hrc, hdc⟩ | hret | ⟨_, _, _, _, _, ⟨_, _, hm, _⟩⟩
              · simp [isDeadAtOrBefore, hrc, hdc]
              · rw [hret_nil] at hret; cases hret
              · rw [hnil] at hm; cases hm
            have hs1_eq : s1 =
                { s0 with readers := [(s.nextReader, ⟨s.clock, s.nextId, boundedNext (id :: rest) id s.nextId⟩)] } := by
              simp [s1, hstep1]
            rw [hs1_eq]
            simp only [closeReader, s0, openReader, getReader, eraseReader, hnil,
              hret_nil, reclaim, reclaimCore, horizonOf, ↓reduceIte]
            cases hbn : boundedNext (id :: rest) id s.nextId with
            | none => rfl
            | some cid =>
                simp [hcur_not_dead cid hbn]
          set s2 : System Value := { s with nextReader := s.nextReader + 1 }
          have hfilt_rest : (id :: rest).filter (· != id) = rest := by
            have hsort := wf.linked_sorted; rw [hl, List.pairwise_cons] at hsort
            simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            rw [List.filter_eq_self]
            intro x hx; simp [bne_iff_ne, Nat.ne_of_gt (hsort.1 x hx)]
          set records3 := Function.update s.records id (some { row with death := some (s.clock + 1) })
          have hrem3 : remove s2 id =
              (true,
               { clock := s.clock + 1, nextId := s.nextId, records := records3,
                 placement := s.placement, linked := rest, retired := [],
                 readers := [], nextReader := s.nextReader + 1 },
               ⟨1, 1, 0, 0⟩) := by
            simp [remove, s2, hrec, hd, hret_nil, hnil, horizonOf, reclaim, reclaimCore,
              isDeadAtOrBefore, isPinned, hl, hfilt_rest, records3]
          set s3 := (remove s2 id).2.1
          have hrem3' : remove s2 id = (true, s3, ⟨1, 1, 0, 0⟩) := by
            simp [s3, hrem3]
          have hwf2 : WellFormed s2 := by
            have h1 := (wellFormed_openReader wf).1
            have h2 := (wellFormed_stepReader h1 s.nextReader).1
            have h3 := (wellFormed_closeReader h2 s.nextReader).1
            change WellFormed (closeReader s1 (openReader s).1).2.1 at h3
            rw [hclose2] at h3; exact h3
          have hwf3 : WellFormed s3 := (wellFormed_remove hwf2 id).1
          have hs3_fields : s3.linked = rest ∧ s3.readers = [] ∧ s3.records = records3 := by
            simp [s3, hrem3]
          have hih := ih s3 hwf3 hs3_fields.2.1 (by rw [hs3_fields.1]; exact hrest_len)
          rcases hih with ⟨hout, hds, htc, hops, htot, _, hwf4, hl4, hret4, hr4, himm4, hkeep4⟩
          have hsnap_cons : entrySnapshot s.toStamped s.clock s.nextId =
              (id, row.value) :: entrySnapshot s3.toStamped s3.clock s3.nextId := by
            rw [← readerView_of_head wf, ← readerView_of_head hwf3]
            unfold readerView
            have hids_s : (linkedFrom s.linked s.linked.head?).filter (· < s.nextId) = id :: rest := by
              have hlf : linkedFrom s.linked s.linked.head? = id :: rest := by
                rw [hl]; simp only [List.head?_cons, linkedFrom]
                have hsort := wf.linked_sorted; rw [hl, List.pairwise_cons] at hsort
                rw [List.filter_eq_self]
                intro x hx; simp only [decide_eq_true_eq]
                rcases List.mem_cons.mp hx with rfl | hxs
                · exact le_rfl
                · exact Nat.le_of_lt (hsort.1 x hxs)
              rw [hlf, List.filter_eq_self]
              intro x hx; simp [wf.linked_lt_next x (by rw [hl]; exact hx)]
            have hids_s3 : (linkedFrom s3.linked s3.linked.head?).filter (· < s3.nextId) = rest := by
              have hlf : linkedFrom s3.linked s3.linked.head? = rest := by
                rw [hs3_fields.1]
                cases hrl : rest with
                | nil => rfl
                | cons b bs =>
                    simp only [List.head?_cons, linkedFrom]
                    have hsort := hwf3.linked_sorted; rw [hs3_fields.1, hrl, List.pairwise_cons] at hsort
                    rw [List.filter_eq_self]
                    intro x hx; simp only [decide_eq_true_eq]
                    rcases List.mem_cons.mp hx with rfl | hxs
                    · exact le_rfl
                    · exact Nat.le_of_lt (hsort.1 x hxs)
              rw [hlf, List.filter_eq_self]
              intro x hx; simp [hwf3.linked_lt_next x (by rw [hs3_fields.1]; exact hx)]
            rw [hids_s, hids_s3, List.filterMap_cons, hat]
            dsimp only
            congr 1
            apply List.filterMap_congr
            intro x hx
            have hsort := wf.linked_sorted; rw [hl, List.pairwise_cons] at hsort
            have hne : x ≠ id := Nat.ne_of_gt (hsort.1 x hx)
            have hx_s : x ∈ s.linked := by rw [hl]; exact List.mem_cons_of_mem _ hx
            rcases wf.linked_tight x hx_s with ⟨rx, hrx, hdx⟩ | hret | ⟨_, _, _, _, _, ⟨_, _, hm, _⟩⟩
            · have hbx := (wf.records_stamps x rx hrx).1
              have hbx' : rx.born ≤ s3.clock := by
                have hc : s3.clock = s.clock + 1 := by simp [s3, hrem3]
                omega
              simp [StampedSnapshots.atTime, System.toStamped, hs3_fields.2.2, records3,
                Function.update_of_ne hne, hrx, StampedSnapshots.visible, hbx, hbx', hdx]
            · rw [hret_nil] at hret; cases hret
            · rw [hnil] at hm; cases hm
          have himm3 : OccImmutable s s3 := by
            have := occId_immutable_step hwf2 (.remove id)
            simpa [execOp, s3, OccImmutable, s2] using this
          dsimp only
          rw [onceAndRemoveLoop_deliver hstep1' hclose2 hrem3']
          dsimp only
          refine ⟨by rw [hout, hsnap_cons],
            by simp [StepWork.add, openReader, hds],
            by simp [StepWork.add, openReader, htc],
            by omega,
            by rw [StepWork.total_add, StepWork.total_add, StepWork.total_add, StepWork.total_add, htot]
               simp [StepWork.total, openReader]; omega,
            by rw [StepWork.total_add, StepWork.total_add, StepWork.total_add, StepWork.total_add, htot, hops]
               simp [StepWork.total, openReader]; omega,
            hwf4, hl4, hret4, hr4, occImmutable_trans himm3 himm4, ?_⟩
          intro x hx
          rw [List.mem_cons, not_or] at hx
          have hk4 := hkeep4 x (by rw [hs3_fields.1]; exact hx.2)
          rw [hk4, hs3_fields.2.2]
          simp [records3, Function.update_of_ne hx.1]

/-- Unified alias for Theorem 3 (`live_remove_yielded_exact`) bundling BOTH
kept-cursor streaming drain-with-remove AND fresh-cursor-after-each-removal. -/
theorem live_remove_yielded_exact {s : System Value} (wf : WellFormed s) (hnil : s.readers = []) :
    let snap := entrySnapshot s.toStamped s.clock s.nextId
    let resD := drainAndRemove s
    let resO := onceAndRemoveLoop (s.linked.length + 1) s
    (resD.1 = snap ∧ resD.2.2.1.deadSkips = 0 ∧ resD.2.2.1.tailCopies = 0 ∧
      resD.2.2.1.total ≤ 3 * resD.2.2.2 ∧ resD.2.1.linked = []) ∧
    (resO.1 = snap ∧ resO.2.2.1.deadSkips = 0 ∧ resO.2.2.1.tailCopies = 0 ∧
      resO.2.2.1.total ≤ 3 * resO.2.2.2 ∧ resO.2.1.linked = []) := by
  have hD := drainAndRemove_exact wf hnil
  have hO := onceAndRemoveLoop_exact s.linked.length s wf hnil rfl
  exact ⟨⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.1⟩,
         ⟨hO.1, hO.2.1, hO.2.2.1, hO.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.1⟩⟩

/-! ## Section 8: Bucket Projection Exactness (Theorem 5) -/

/-- State carried while projecting a global operation schedule onto a bucket
selected by predicate `p : Value → Bool` (modeling column chains `col_c = v`). -/
structure BucketProjState where
  gNext : Nat
  bNext : Nat
  idMap : Nat → Option Nat

def BucketProjState.empty : BucketProjState :=
  ⟨0, 0, fun _ => none⟩

/-- Project a schedule of operations onto the bucket for predicate `p`:
- Matching `add`/`addPlaced` enter the bucket with monotonic bucket ID `bNext`.
- Non-matching `add`/`addPlaced` are omitted (zero bucket work!).
- `remove`/`relocate` on a mapped global ID act on its bucket ID; unmapped IDs are omitted.
- Reader operations pass through untouched. -/
def projectOpsWith (p : Value → Bool) (st : BucketProjState) :
    List (Op Value) → BucketProjState × List (Op Value)
  | [] => (st, [])
  | op :: ops =>
      match op with
      | .add v =>
          if p v then
            let st1 : BucketProjState :=
              ⟨st.gNext + 1, st.bNext + 1, Function.update st.idMap st.gNext (some st.bNext)⟩
            let r := projectOpsWith p st1 ops
            (r.1, .add v :: r.2)
          else
            let st1 : BucketProjState := ⟨st.gNext + 1, st.bNext, st.idMap⟩
            projectOpsWith p st1 ops
      | .addPlaced v pl =>
          if p v then
            let st1 : BucketProjState :=
              ⟨st.gNext + 1, st.bNext + 1, Function.update st.idMap st.gNext (some st.bNext)⟩
            let r := projectOpsWith p st1 ops
            (r.1, .addPlaced v pl :: r.2)
          else
            let st1 : BucketProjState := ⟨st.gNext + 1, st.bNext, st.idMap⟩
            projectOpsWith p st1 ops
      | .remove gid =>
          match st.idMap gid with
          | some bid =>
              let r := projectOpsWith p st ops
              (r.1, .remove bid :: r.2)
          | none => projectOpsWith p st ops
      | .relocate gid pl =>
          match st.idMap gid with
          | some bid =>
              let r := projectOpsWith p st ops
              (r.1, .relocate bid pl :: r.2)
          | none => projectOpsWith p st ops
      | .openReader =>
          let r := projectOpsWith p st ops
          (r.1, .openReader :: r.2)
      | .cloneReader rid rewind =>
          let r := projectOpsWith p st ops
          (r.1, .cloneReader rid rewind :: r.2)
      | .stepReader rid =>
          let r := projectOpsWith p st ops
          (r.1, .stepReader rid :: r.2)
      | .closeReader rid =>
          let r := projectOpsWith p st ops
          (r.1, .closeReader rid :: r.2)

def projectOps (p : Value → Bool) (ops : List (Op Value)) : List (Op Value) :=
  (projectOpsWith p BucketProjState.empty ops).2

def projectIdMap (p : Value → Bool) (ops : List (Op Value)) : Nat → Option Nat :=
  (projectOpsWith p BucketProjState.empty ops).1.idMap

/-- Store correspondence between a full table `sFull` and its `p`-projected bucket `sBucket`. -/
structure BucketStoreRel (p : Value → Bool) (st : BucketProjState)
    (sFull sBucket : System Value) : Prop where
  gNext_eq : st.gNext = sFull.nextId
  bNext_eq : st.bNext = sBucket.nextId
  none_ge : ∀ gid, sFull.nextId ≤ gid → st.idMap gid = none
  match_row : ∀ gid rf, sFull.records gid = some rf →
    (p rf.value = true →
      ∃ bid rb, st.idMap gid = some bid ∧ bid < sBucket.nextId ∧
        sBucket.records bid = some rb ∧ rb.value = rf.value ∧
        (rb.death.isNone ↔ rf.death.isNone)) ∧
    (p rf.value = false → st.idMap gid = none)
  mono : ∀ g₁ g₂ b₁ b₂, g₁ < g₂ → st.idMap g₁ = some b₁ → st.idMap g₂ = some b₂ → b₁ < b₂
  surj : ∀ bid < sBucket.nextId, ∃ gid < sFull.nextId, st.idMap gid = some bid

theorem bucketStoreRel_empty (p : Value → Bool) :
    BucketStoreRel p BucketProjState.empty (empty : System Value) (empty : System Value) where
  gNext_eq := rfl
  bNext_eq := rfl
  none_ge := fun _ _ => rfl
  match_row := fun _ _ h => by cases h
  mono := fun _ _ _ _ _ h => by cases h
  surj := fun _ h => by cases h

/-- Helper: in any well-formed state, `atTime` at the current `clock` selects
exactly the live (`death = none`) rows. -/
theorem atTime_current_iff {s : System Value} (wf : WellFormed s) (id : Nat) :
    StampedSnapshots.atTime s.toStamped s.clock id =
      match s.records id with
      | some row => if row.death.isNone then some (id, row.value) else none
      | none => none := by
  cases hrec : s.records id with
  | none => simp [StampedSnapshots.atTime, System.toStamped, hrec]
  | some row =>
      have hborn := (wf.records_stamps id row hrec).1
      cases hd : row.death with
      | none => simp [StampedSnapshots.atTime, System.toStamped, hrec, StampedSnapshots.visible, hborn, hd]
      | some d =>
          have hdle := (wf.records_stamps id row hrec).2 d hd |>.2
          simp [StampedSnapshots.atTime, System.toStamped, hrec, StampedSnapshots.visible, hd,
            show ¬ (s.clock < d) by omega]

/-- Snapshot commutation lemma: whenever `BucketStoreRel p st sFull sBucket` holds
on well-formed states, translating `sFull`'s current entry snapshot through
`st.idMap` produces `sBucket`'s current entry snapshot identically (and the
payloads match `(entrySnapshot sFull).filter (fun (_, v) => p v)` identically!). -/
theorem bucketStoreRel_snapshot_commute {p : Value → Bool} {st : BucketProjState}
    {sFull sBucket : System Value}
    (wfFull : WellFormed sFull) (wfBucket : WellFormed sBucket)
    (hrel : BucketStoreRel p st sFull sBucket) :
    (entrySnapshot sFull.toStamped sFull.clock sFull.nextId).filterMap
        (fun (gid, v) => (st.idMap gid).map (fun bid => (bid, v))) =
      entrySnapshot sBucket.toStamped sBucket.clock sBucket.nextId ∧
    ((entrySnapshot sFull.toStamped sFull.clock sFull.nextId).filter (fun (_, v) => p v)).map Prod.snd =
      (entrySnapshot sBucket.toStamped sBucket.clock sBucket.nextId).map Prod.snd := by
  -- Prove that mapped live IDs in `List.range sFull.nextId` form a strictly ascending list with the exact same elements as live IDs in `List.range sBucket.nextId`!
  set liveFull := (List.range sFull.nextId).filter (fun gid =>
    match sFull.records gid with
    | some row => row.death.isNone && p row.value
    | none => false)
  set liveBucket := (List.range sBucket.nextId).filter (fun bid =>
    match sBucket.records bid with
    | some row => row.death.isNone
    | none => false)
  -- Helper: `liveFull.filterMap st.idMap` is `Pairwise (· < ·)` and has exact same elements as `liveBucket`!
  have hliveFull_sort : liveFull.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hliveBucket_sort : liveBucket.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hmapped_sort : (liveFull.filterMap st.idMap).Pairwise (· < ·) := by
    have hgen : ∀ (l : List Nat), l.Pairwise (· < ·) → (l.filterMap st.idMap).Pairwise (· < ·) := by
      intro l hs
      induction l with
      | nil => exact List.Pairwise.nil
      | cons a as ih =>
          rw [List.pairwise_cons] at hs
          cases hm : st.idMap a with
          | none => simp [hm, ih hs.2]
          | some ba =>
              simp only [List.filterMap_cons, hm, List.pairwise_cons]
              refine ⟨?_, ih hs.2⟩
              intro bb hbb
              rcases List.mem_filterMap.mp hbb with ⟨b, hb_as, hmb⟩
              exact hrel.mono a b ba bb (hs.1 b hb_as) hm hmb
    exact hgen liveFull hliveFull_sort
  have hmapped_eq : liveFull.filterMap st.idMap = liveBucket := by
    apply pairwise_lt_eq_of_mem_iff hmapped_sort hliveBucket_sort
    intro bid
    constructor
    · intro hmem
      rcases List.mem_filterMap.mp hmem with ⟨gid, hgid, hmap⟩
      rcases List.mem_filter.mp hgid with ⟨_, hcond⟩
      cases hrf : sFull.records gid with
      | none => simp [hrf] at hcond
      | some rf =>
          simp only [hrf, Bool.and_eq_true] at hcond
          rcases (hrel.match_row gid rf hrf).1 hcond.2 with ⟨bid', rb, hmap', hlt', hrb, _, hlive_iff⟩
          rw [hmap] at hmap'; injection hmap' with hEq; subst hEq
          refine List.mem_filter.mpr ⟨List.mem_range.mpr hlt', ?_⟩
          simp [hrb, hlive_iff.mpr hcond.1]
    · intro hmem
      rcases List.mem_filter.mp hmem with ⟨hbid_rng, hcond⟩
      have hbid_lt : bid < sBucket.nextId := List.mem_range.mp hbid_rng
      rcases hrel.surj bid hbid_lt with ⟨gid, hgid_lt, hmap⟩
      have hsome : (sFull.records gid).isSome := (wfFull.records_dom gid).mpr hgid_lt
      cases hrf : sFull.records gid with
      | none => simp [hrf] at hsome
      | some rf =>
          have hpv : p rf.value = true := by
            by_contra hpf
            have hnone := (hrel.match_row gid rf hrf).2 (Bool.eq_false_iff.mpr hpf)
            rw [hnone] at hmap; cases hmap
          rcases (hrel.match_row gid rf hrf).1 hpv with ⟨bid', rb, hmap', _, hrb, _, hlive_iff⟩
          rw [hmap] at hmap'; injection hmap' with hEq; subst hEq
          simp only [hrb] at hcond
          refine List.mem_filterMap.mpr ⟨gid, ?_, hmap⟩
          exact List.mem_filter.mpr ⟨List.mem_range.mpr hgid_lt, by simp [hrf, hpv, hlive_iff.mp hcond]⟩
  -- Express both sides via `liveFull` and `liveBucket`!
  have h1 : (entrySnapshot sFull.toStamped sFull.clock sFull.nextId).filterMap
      (fun (gid, v) => (st.idMap gid).map (fun bid => (bid, v))) =
      liveFull.filterMap (fun gid =>
        match st.idMap gid, sFull.records gid with
        | some bid, some rf => some (bid, rf.value)
        | _, _ => none) := by
    unfold entrySnapshot liveFull
    clear hmapped_eq hmapped_sort hliveBucket_sort hliveFull_sort
    induction (List.range sFull.nextId) with
    | nil => rfl
    | cons gid rest ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        rw [atTime_current_iff wfFull gid]
        cases hrf : sFull.records gid with
        | none => simpa [hrf] using ih
        | some rf =>
            cases hd : rf.death with
            | some _ => simpa [hrf, hd] using ih
            | none =>
                cases hpv : p rf.value with
                | false =>
                    have hnone := (hrel.match_row gid rf hrf).2 hpv
                    simpa [hrf, hd, hpv, hnone] using ih
                | true =>
                    rcases (hrel.match_row gid rf hrf).1 hpv with ⟨bid, _, hmap, _, _, _, _⟩
                    simp [hrf, hd, hpv, hmap, ih]
  have h2 : entrySnapshot sBucket.toStamped sBucket.clock sBucket.nextId =
      liveBucket.filterMap (fun bid =>
        match sBucket.records bid with
        | some rb => some (bid, rb.value)
        | none => none) := by
    unfold entrySnapshot liveBucket
    clear h1 hmapped_eq hmapped_sort hliveBucket_sort hliveFull_sort
    induction (List.range sBucket.nextId) with
    | nil => rfl
    | cons bid rest ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        rw [atTime_current_iff wfBucket bid]
        cases hrb : sBucket.records bid with
        | none => simpa [hrb] using ih
        | some rb =>
            cases hd : rb.death with
            | some _ => simpa [hrb, hd] using ih
            | none => simp [hrb, hd, ih]
  have hcomm1 : (entrySnapshot sFull.toStamped sFull.clock sFull.nextId).filterMap
      (fun (gid, v) => (st.idMap gid).map (fun bid => (bid, v))) =
      entrySnapshot sBucket.toStamped sBucket.clock sBucket.nextId := by
    rw [h1, h2, ← hmapped_eq]
    have haux : ∀ (l : List Nat),
        (∀ gid ∈ l, ∃ rf, sFull.records gid = some rf ∧ p rf.value = true) →
        l.filterMap (fun gid =>
          match st.idMap gid, sFull.records gid with
          | some bid, some rf => some (bid, rf.value)
          | _, _ => none) =
        (l.filterMap st.idMap).filterMap (fun bid =>
          match sBucket.records bid with
          | some rb => some (bid, rb.value)
          | none => none) := by
      intro l hall
      induction l with
      | nil => rfl
      | cons gid rest ih =>
          rcases hall gid (List.mem_cons_self ..) with ⟨rf, hrf, hpv⟩
          rcases (hrel.match_row gid rf hrf).1 hpv with ⟨bid, rb, hmap, _, hrb, hv, _⟩
          simp only [List.filterMap_cons, hmap, hrf, hrb, hv]
          exact congrArg _ (ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)))
    apply haux
    intro gid hgid
    have hcond := (List.mem_filter.mp hgid).2
    cases hrf : sFull.records gid with
    | none => simp [hrf] at hcond
    | some rf =>
        simp only [hrf, Bool.and_eq_true] at hcond
        exact ⟨rf, rfl, hcond.2⟩
  refine ⟨hcomm1, ?_⟩
  rw [← hcomm1]
  have h3 : ∀ (l : List (Nat × Value)),
      (∀ pair ∈ l, ∃ rf, sFull.records pair.1 = some rf ∧ rf.value = pair.2) →
      (l.filter (fun (_, v) => p v)).map Prod.snd =
      (l.filterMap (fun (gid, v) => (st.idMap gid).map (fun bid => (bid, v)))).map Prod.snd := by
    intro l hall
    induction l with
    | nil => rfl
    | cons pair rest ih =>
        rcases pair with ⟨gid, v⟩
        rcases hall (gid, v) (List.mem_cons_self ..) with ⟨rf, hrf, hv⟩
        subst hv
        cases hpv : p rf.value with
        | false =>
            have hnone := (hrel.match_row gid rf hrf).2 hpv
            simp [hpv, hnone, ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
        | true =>
            rcases (hrel.match_row gid rf hrf).1 hpv with ⟨bid, _, hmap, _, _, _, _⟩
            simp [hpv, hmap, ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
  apply h3
  intro ⟨gid, v⟩ hmem
  rcases List.mem_filterMap.mp hmem with ⟨x, _, hx⟩
  rw [atTime_current_iff wfFull] at hx
  cases hrf : sFull.records x with
  | none => simp [hrf] at hx
  | some rf =>
      simp only [hrf] at hx
      split at hx
      · injection hx with hpair; injection hpair with hx1 hx2
        subst hx1; subst hx2; exact ⟨rf, hrf, rfl⟩
      · cases hx

private theorem remove_nextId (s : System Value) (gid : Nat) :
    (remove s gid).2.1.nextId = s.nextId := by
  cases hrec : s.records gid with
  | none => simp [remove, hrec]
  | some row =>
      cases hd : row.death with
      | some _ => simp [remove, hrec, hd]
      | none => simp [remove, hrec, hd]

private theorem remove_records_ne (s : System Value) {gid x : Nat} (hne : x ≠ gid) :
    (remove s gid).2.1.records x = s.records x := by
  cases hrec : s.records gid with
  | none => simp [remove, hrec]
  | some row =>
      cases hd : row.death with
      | some _ => simp [remove, hrec, hd]
      | none => simp [remove, hrec, hd, Function.update_of_ne hne]

private theorem stepReader_records_nextId (s : System Value) (rid : Nat) :
    (stepReader s rid).2.1.records = s.records ∧ (stepReader s rid).2.1.nextId = s.nextId := by
  cases hget : getReader s.readers rid with
  | none => simp [stepReader, hget]
  | some r =>
      cases hcur : r.cursor with
      | none => simp [stepReader, hget, hcur]
      | some id =>
          by_cases hge : r.ceiling ≤ id
          · simp [stepReader, hget, hcur, hge]
          · cases hat : StampedSnapshots.atTime s.toStamped r.openTime id with
            | none => simp [stepReader, hget, hcur, hge, hat]
            | some pair => simp [stepReader, hget, hcur, hge, hat]

private theorem closeReader_records_nextId (s : System Value) (rid : Nat) :
    (closeReader s rid).2.1.records = s.records ∧ (closeReader s rid).2.1.nextId = s.nextId := by
  cases hget : getReader s.readers rid with
  | none => simp [closeReader, hget]
  | some r => simp [closeReader, hget]

private theorem cloneReader_records_nextId (s : System Value) (rid : Nat) (rewind : Bool) :
    (cloneReader s rid rewind).2.1.records = s.records ∧ (cloneReader s rid rewind).2.1.nextId = s.nextId := by
  cases hget : getReader s.readers rid with
  | none => simp [cloneReader, hget]
  | some r => simp [cloneReader, hget]

private theorem relocate_records_nextId (s : System Value) (gid : Nat) (pl : PhysicalPlacement) :
    (relocate s gid pl).2.1.records = s.records ∧ (relocate s gid pl).2.1.nextId = s.nextId := by
  cases hrec : s.records gid with
  | none => simp [relocate, hrec]
  | some r => simp [relocate, hrec]

/-- Single-step preservation of `BucketStoreRel` under `projectOpsWith`. -/
private theorem bucketStoreRel_step (p : Value → Bool) {st : BucketProjState}
    {sFull sBucket : System Value}
    (wfFull : WellFormed sFull) (wfBucket : WellFormed sBucket)
    (hrel : BucketStoreRel p st sFull sBucket) (ops : List (Op Value)) :
    let r := projectOpsWith p st ops
    BucketStoreRel p r.1 (runOps sFull ops).1 (runOps sBucket r.2).1 := by
  induction ops generalizing st sFull sBucket with
  | nil => exact hrel
  | cons op ops ih =>
      have hadd_step : ∀ (v : Value) (pl : PhysicalPlacement),
          let sFull1 := (addPlaced sFull v pl).2.1
          let wfFull1 := (wellFormed_addPlaced wfFull v pl).1
          (p v = true →
            let st1 : BucketProjState :=
              ⟨st.gNext + 1, st.bNext + 1, Function.update st.idMap st.gNext (some st.bNext)⟩
            let sBucket1 := (addPlaced sBucket v pl).2.1
            BucketStoreRel p st1 sFull1 sBucket1) ∧
          (p v = false →
            let st1 : BucketProjState := ⟨st.gNext + 1, st.bNext, st.idMap⟩
            BucketStoreRel p st1 sFull1 sBucket) := by
        intro v pl sFull1 wfFull1
        constructor
        · intro hpv st1 sBucket1
          refine {
            gNext_eq := by simp [st1, sFull1, addPlaced, hrel.gNext_eq]
            bNext_eq := by simp [st1, sBucket1, addPlaced, hrel.bNext_eq]
            none_ge := by
              intro gid hge
              have hne : gid ≠ st.gNext := by simp [sFull1, addPlaced] at hge; have := hrel.gNext_eq; omega
              simp only [st1, Function.update_of_ne hne]
              exact hrel.none_ge gid (by simp [sFull1, addPlaced] at hge; omega)
            match_row := by
              intro gid rf hrf
              by_cases hEq : gid = sFull.nextId
              · subst hEq
                simp only [sFull1, addPlaced, Function.update_self, Option.some.injEq] at hrf
                subst hrf
                refine ⟨fun _ => ⟨sBucket.nextId, ⟨v, sBucket.clock + 1, none⟩,
                  by simp [st1, hrel.gNext_eq, hrel.bNext_eq], Nat.lt_succ_self _,
                  by simp [sBucket1, addPlaced], rfl, by simp⟩,
                  fun hpf => by rw [hpv] at hpf; cases hpf⟩
              · have hne_g : gid ≠ st.gNext := by rw [hrel.gNext_eq]; exact hEq
                simp only [sFull1, addPlaced, Function.update_of_ne hEq] at hrf
                rcases hrel.match_row gid rf hrf with ⟨ht, hf⟩
                refine ⟨?_, fun hpf => by simp [st1, Function.update_of_ne hne_g, hf hpf]⟩
                intro hpt
                rcases ht hpt with ⟨bid, rb, hmap, hlt, hrb, hv, hliff⟩
                have hne_b : bid ≠ sBucket.nextId := Nat.ne_of_lt hlt
                exact ⟨bid, rb, by simp [st1, Function.update_of_ne hne_g, hmap],
                  Nat.lt_succ_of_lt hlt, by simp [sBucket1, addPlaced, Function.update_of_ne hne_b, hrb],
                  hv, hliff⟩
            mono := by
              intro g₁ g₂ b₁ b₂ hlt h1 h2
              by_cases hg2 : g₂ = st.gNext
              · subst hg2
                have hg1_ne : g₁ ≠ st.gNext := Nat.ne_of_lt hlt
                simp only [st1, Function.update_self, Option.some.injEq] at h2; subst h2
                simp only [st1, Function.update_of_ne hg1_ne] at h1
                have hg1_lt : g₁ < sFull.nextId := by rw [← hrel.gNext_eq]; exact hlt
                have hsome : (sFull.records g₁).isSome := (wfFull.records_dom g₁).mpr hg1_lt
                cases hrf : sFull.records g₁ with
                | none => simp [hrf] at hsome
                | some rf =>
                    have hp1 : p rf.value = true := by
                      by_contra hpf
                      rw [(hrel.match_row g₁ rf hrf).2 (Bool.eq_false_iff.mpr hpf)] at h1; cases h1
                    rcases (hrel.match_row g₁ rf hrf).1 hp1 with ⟨b1', _, h1', hlt', _, _, _⟩
                    rw [h1] at h1'; injection h1' with hEq; subst hEq
                    rw [hrel.bNext_eq]; exact hlt'
              · simp only [st1, Function.update_of_ne hg2] at h2
                have hg2_lt : g₂ < sFull.nextId := by
                  by_contra hge; rw [hrel.none_ge g₂ (Nat.le_of_not_lt hge)] at h2; cases h2
                have hg1_ne : g₁ ≠ st.gNext := by rw [hrel.gNext_eq]; omega
                simp only [st1, Function.update_of_ne hg1_ne] at h1
                exact hrel.mono g₁ g₂ b₁ b₂ hlt h1 h2
            surj := by
              intro bid hlt
              simp only [sBucket1, addPlaced] at hlt
              by_cases hEq : bid = sBucket.nextId
              · subst hEq
                exact ⟨sFull.nextId, Nat.lt_succ_self _, by simp [st1, hrel.gNext_eq, hrel.bNext_eq]⟩
              · have hlt' : bid < sBucket.nextId := by omega
                rcases hrel.surj bid hlt' with ⟨gid, hgid_lt, hmap⟩
                have hne : gid ≠ st.gNext := by rw [hrel.gNext_eq]; exact Nat.ne_of_lt hgid_lt
                exact ⟨gid, Nat.lt_succ_of_lt hgid_lt, by simp [st1, Function.update_of_ne hne, hmap]⟩
          }
        · intro hpf st1
          refine {
            gNext_eq := by simp [st1, sFull1, addPlaced, hrel.gNext_eq]
            bNext_eq := hrel.bNext_eq
            none_ge := fun gid hge => hrel.none_ge gid (by simp [sFull1, addPlaced] at hge; omega)
            match_row := by
              intro gid rf hrf
              by_cases hEq : gid = sFull.nextId
              · subst hEq
                simp only [sFull1, addPlaced, Function.update_self, Option.some.injEq] at hrf
                subst hrf
                exact ⟨fun hpt => (by rw [hpf] at hpt; cases hpt),
                       fun _ => hrel.none_ge sFull.nextId le_rfl⟩
              · simp only [sFull1, addPlaced, Function.update_of_ne hEq] at hrf
                exact hrel.match_row gid rf hrf
            mono := hrel.mono
            surj := fun bid hlt =>
              let ⟨gid, hgid, hm⟩ := hrel.surj bid hlt
              ⟨gid, Nat.lt_succ_of_lt hgid, hm⟩
          }
      cases op with
      | add v =>
          have hwfF1 := (wellFormed_add wfFull v).1
          simp only [projectOpsWith, runOps, execOp, add]
          by_cases hpv : p v = true
          · simp only [hpv, ↓reduceIte]
            have hwfB1 := (wellFormed_add wfBucket v).1
            have hrel1 := (hadd_step v ⟨.ordinary, sFull.nextId⟩).1 hpv
            -- Note `addPlaced sBucket v ⟨.ordinary, sBucket.nextId⟩` has identical records/nextId/clock to `addPlaced sBucket v ⟨.ordinary, sFull.nextId⟩`!
            have hrel1' : BucketStoreRel p
                ⟨st.gNext + 1, st.bNext + 1, Function.update st.idMap st.gNext (some st.bNext)⟩
                (addPlaced sFull v ⟨.ordinary, sFull.nextId⟩).2.1
                (addPlaced sBucket v ⟨.ordinary, sBucket.nextId⟩).2.1 := {
              gNext_eq := hrel1.gNext_eq
              bNext_eq := hrel1.bNext_eq
              none_ge := hrel1.none_ge
              match_row := hrel1.match_row
              mono := hrel1.mono
              surj := hrel1.surj
            }
            exact ih hwfF1 hwfB1 hrel1'
          · have hpf : p v = false := Bool.eq_false_iff.mpr hpv
            simp only [hpf, Bool.false_eq_true, ↓reduceIte]
            exact ih hwfF1 wfBucket ((hadd_step v ⟨.ordinary, sFull.nextId⟩).2 hpf)
      | addPlaced v pl =>
          have hwfF1 := (wellFormed_addPlaced wfFull v pl).1
          simp only [projectOpsWith, runOps, execOp]
          by_cases hpv : p v = true
          · simp only [hpv, ↓reduceIte]
            exact ih hwfF1 (wellFormed_addPlaced wfBucket v pl).1 ((hadd_step v pl).1 hpv)
          · have hpf : p v = false := Bool.eq_false_iff.mpr hpv
            simp only [hpf, Bool.false_eq_true, ↓reduceIte]
            exact ih hwfF1 wfBucket ((hadd_step v pl).2 hpf)
      | remove gid =>
          have hwfF1 := (wellFormed_remove wfFull gid).1
          simp only [projectOpsWith, runOps, execOp]
          cases hmap : st.idMap gid with
          | none =>
              have hrel1 : BucketStoreRel p st (remove sFull gid).2.1 sBucket := {
                gNext_eq := by rw [remove_nextId, hrel.gNext_eq]
                bNext_eq := hrel.bNext_eq
                none_ge := by intro x hx; rw [remove_nextId] at hx; exact hrel.none_ge x hx
                match_row := by
                  intro x rf hrf
                  by_cases hEq : x = gid
                  · subst hEq
                    have hp_false : p rf.value = false := by
                      have hold : ∃ rf0, sFull.records x = some rf0 ∧ rf0.value = rf.value := by
                        unfold remove at hrf
                        cases h0 : sFull.records x with
                        | none => simp [h0] at hrf
                        | some r0 =>
                            cases hd0 : r0.death with
                            | some _ => simp [h0, hd0] at hrf; exact ⟨r0, rfl, congrArg StampedSnapshots.Row.value hrf⟩
                            | none => simp [h0, hd0] at hrf; subst hrf; exact ⟨r0, rfl, rfl⟩
                      rcases hold with ⟨rf0, hrf0, hv0⟩
                      by_contra hpt
                      rcases (hrel.match_row x rf0 hrf0).1 (by rw [hv0]; exact Bool.eq_true_of_not_eq_false hpt) with ⟨_, _, hm, _, _, _, _⟩
                      rw [hmap] at hm; cases hm
                    exact ⟨fun hpt => (by rw [hp_false] at hpt; cases hpt), fun _ => hmap⟩
                  · rw [remove_records_ne sFull hEq] at hrf
                    exact hrel.match_row x rf hrf
                mono := hrel.mono
                surj := by intro bid hlt; rw [remove_nextId]; exact hrel.surj bid hlt
              }
              exact ih hwfF1 wfBucket hrel1
          | some bid =>
              have hwfB1 := (wellFormed_remove wfBucket bid).1
              have hnxF : (remove sFull gid).2.1.nextId = sFull.nextId := remove_nextId sFull gid
              have hnxB : (remove sBucket bid).2.1.nextId = sBucket.nextId := remove_nextId sBucket bid
              have hrel1 : BucketStoreRel p st (remove sFull gid).2.1 (remove sBucket bid).2.1 := {
                gNext_eq := by rw [hnxF, hrel.gNext_eq]
                bNext_eq := by rw [hnxB, hrel.bNext_eq]
                none_ge := by intro x hx; rw [hnxF] at hx; exact hrel.none_ge x hx
                match_row := by
                  intro x rf hrf
                  by_cases hEq : x = gid
                  · subst hEq
                    -- Both `gid` and `bid` existed before and are now dead!
                    have hgid_lt : x < sFull.nextId := by
                      by_contra hge; rw [hrel.none_ge x (Nat.le_of_not_lt hge)] at hmap; cases hmap
                    have hsome : (sFull.records x).isSome := (wfFull.records_dom x).mpr hgid_lt
                    cases hrf0 : sFull.records x with
                    | none => simp [hrf0] at hsome
                    | some rf0 =>
                        have hp0 : p rf0.value = true := by
                          by_contra hpf
                          rw [(hrel.match_row x rf0 hrf0).2 (Bool.eq_false_iff.mpr hpf)] at hmap; cases hmap
                        rcases (hrel.match_row x rf0 hrf0).1 hp0 with ⟨bid', rb0, hmap', hblt, hrb0, hv0, hlive0⟩
                        rw [hmap] at hmap'; injection hmap' with hbEq; subst hbEq
                        -- Analyze `rf0.death` vs `rb0.death`
                        cases hdf : rf0.death with
                        | some df =>
                            have hdb : rb0.death.isNone = false := by
                              cases h : rb0.death <;> simp [h, hdf] at hlive0 ⊢
                            have hrf_eq : rf = rf0 := by
                              have : (remove sFull x).2.1.records x = sFull.records x := by simp [remove, hrf0, hdf]
                              rw [this, hrf0] at hrf; injection hrf with hrf; exact hrf.symm
                            subst hrf_eq
                            have hrb_eq : (remove sBucket bid).2.1.records bid = some rb0 := by
                              cases hdb' : rb0.death with
                              | none => simp [hdb'] at hdb
                              | some _ => simp [remove, hrb0, hdb']
                            exact ⟨fun _ => ⟨bid, rb0, hmap, by rw [hnxB]; exact hblt, hrb_eq, hv0,
                              by simp [hdb, hdf]⟩, fun hpf => by rw [hp0] at hpf; cases hpf⟩
                        | none =>
                            have hdb : rb0.death = none := Option.isNone_iff_eq_none.mp (hlive0.mpr (by simp [hdf]))
                            have hrf_eq : rf = { rf0 with death := some (sFull.clock + 1) } := by
                              simp [remove, hrf0, hdf] at hrf; exact hrf.symm
                            subst hrf_eq
                            have hrb_eq : (remove sBucket bid).2.1.records bid =
                                some { rb0 with death := some (sBucket.clock + 1) } := by
                              simp [remove, hrb0, hdb]
                            exact ⟨fun _ => ⟨bid, { rb0 with death := some (sBucket.clock + 1) },
                              hmap, by rw [hnxB]; exact hblt, hrb_eq, hv0, by simp⟩,
                              fun hpf => by simp only at hpf; rw [hp0] at hpf; cases hpf⟩
                  · rw [remove_records_ne sFull hEq] at hrf
                    rcases hrel.match_row x rf hrf with ⟨ht, hf⟩
                    refine ⟨?_, hf⟩
                    intro hpt
                    rcases ht hpt with ⟨bx, rbx, hmx, hblt, hrbx, hvx, hlivex⟩
                    have hne_b : bx ≠ bid := by
                      intro hbEq; subst hbEq
                      rcases Nat.lt_trichotomy x gid with hlt | heq | hgt
                      · exact Nat.lt_irrefl bx (hrel.mono x gid bx bx hlt hmx hmap)
                      · exact hEq heq
                      · exact Nat.lt_irrefl bx (hrel.mono gid x bx bx hgt hmap hmx)
                    exact ⟨bx, rbx, hmx, by rw [hnxB]; exact hblt,
                      by rw [remove_records_ne sBucket hne_b]; exact hrbx, hvx, hlivex⟩
                mono := hrel.mono
                surj := by rw [hnxF, hnxB]; exact hrel.surj
              }
              exact ih hwfF1 hwfB1 hrel1
      | openReader =>
          simp only [projectOpsWith, runOps, execOp]
          exact ih (wellFormed_openReader wfFull).1 (wellFormed_openReader wfBucket).1 {
            gNext_eq := hrel.gNext_eq, bNext_eq := hrel.bNext_eq, none_ge := hrel.none_ge,
            match_row := hrel.match_row, mono := hrel.mono, surj := hrel.surj }
      | cloneReader rid rewind =>
          have hrcF := cloneReader_records_nextId sFull rid rewind
          have hrcB := cloneReader_records_nextId sBucket rid rewind
          simp only [projectOpsWith, runOps, execOp]
          exact ih (wellFormed_cloneReader wfFull rid rewind).1 (wellFormed_cloneReader wfBucket rid rewind).1 {
            gNext_eq := by rw [hrcF.2]; exact hrel.gNext_eq
            bNext_eq := by rw [hrcB.2]; exact hrel.bNext_eq
            none_ge := by rw [hrcF.2]; exact hrel.none_ge
            match_row := by rw [hrcF.1, hrcB.1, hrcB.2]; exact hrel.match_row
            mono := hrel.mono
            surj := by rw [hrcF.2, hrcB.2]; exact hrel.surj }
      | stepReader rid =>
          have hrcF := stepReader_records_nextId sFull rid
          have hrcB := stepReader_records_nextId sBucket rid
          simp only [projectOpsWith, runOps, execOp]
          exact ih (wellFormed_stepReader wfFull rid).1 (wellFormed_stepReader wfBucket rid).1 {
            gNext_eq := by rw [hrcF.2]; exact hrel.gNext_eq
            bNext_eq := by rw [hrcB.2]; exact hrel.bNext_eq
            none_ge := by rw [hrcF.2]; exact hrel.none_ge
            match_row := by rw [hrcF.1, hrcB.1, hrcB.2]; exact hrel.match_row
            mono := hrel.mono
            surj := by rw [hrcF.2, hrcB.2]; exact hrel.surj }
      | closeReader rid =>
          have hrcF := closeReader_records_nextId sFull rid
          have hrcB := closeReader_records_nextId sBucket rid
          simp only [projectOpsWith, runOps, execOp]
          exact ih (wellFormed_closeReader wfFull rid).1 (wellFormed_closeReader wfBucket rid).1 {
            gNext_eq := by rw [hrcF.2]; exact hrel.gNext_eq
            bNext_eq := by rw [hrcB.2]; exact hrel.bNext_eq
            none_ge := by rw [hrcF.2]; exact hrel.none_ge
            match_row := by rw [hrcF.1, hrcB.1, hrcB.2]; exact hrel.match_row
            mono := hrel.mono
            surj := by rw [hrcF.2, hrcB.2]; exact hrel.surj }
      | relocate gid pl =>
          have hrcF := relocate_records_nextId sFull gid pl
          simp only [projectOpsWith, runOps, execOp]
          cases hmap : st.idMap gid with
          | none =>
              exact ih (wellFormed_relocate wfFull gid pl).1 wfBucket {
                gNext_eq := by rw [hrcF.2]; exact hrel.gNext_eq
                bNext_eq := hrel.bNext_eq
                none_ge := by rw [hrcF.2]; exact hrel.none_ge
                match_row := by rw [hrcF.1]; exact hrel.match_row
                mono := hrel.mono
                surj := by rw [hrcF.2]; exact hrel.surj }
          | some bid =>
              have hrcB := relocate_records_nextId sBucket bid pl
              simp only [runOps, execOp]
              exact ih (wellFormed_relocate wfFull gid pl).1 (wellFormed_relocate wfBucket bid pl).1 {
                gNext_eq := by rw [hrcF.2]; exact hrel.gNext_eq
                bNext_eq := by rw [hrcB.2]; exact hrel.bNext_eq
                none_ge := by rw [hrcF.2]; exact hrel.none_ge
                match_row := by rw [hrcF.1, hrcB.1, hrcB.2]; exact hrel.match_row
                mono := hrel.mono
                surj := by rw [hrcF.2, hrcB.2]; exact hrel.surj }

/-- Theorem 5 (`bucket_projection_exact`): for any bucket predicate
`p : Value → Bool` and any schedule `ops`, projecting writes to entries
satisfying `p` commutes identically with filtering the entry snapshot by `p`,
preserves full lockstep refinement against the bucket's eager entry snapshots,
incurs `0` tail copies, and satisfies `work.total ≤ 3 * (projectOps p ops).length`
over ONLY the operations touching entries matching `p`. -/
theorem bucket_projection_exact (p : Value → Bool) (ops : List (Op Value)) :
    let pops := projectOps p ops
    let idMap := projectIdMap p ops
    let sFull := (runOps (empty : System Value) ops).1
    let rB := runOps (empty : System Value) pops
    let rRef := refRunGuided (empty : System Value) (refEmpty : RefSystem Value) pops
    -- (1) Exact ID-mapped entry-snapshot commutation
    (entrySnapshot sFull.toStamped sFull.clock sFull.nextId).filterMap
        (fun (gid, v) => (idMap gid).map (fun bid => (bid, v))) =
      entrySnapshot rB.1.toStamped rB.1.clock rB.1.nextId ∧
    -- (2) Exact payload-filtered entry-snapshot commutation
    ((entrySnapshot sFull.toStamped sFull.clock sFull.nextId).filter (fun (_, v) => p v)).map Prod.snd =
      (entrySnapshot rB.1.toStamped rB.1.clock rB.1.nextId).map Prod.snd ∧
    -- (3) Exact lockstep refinement of the bucket cursor
    Refines rB.1 rRef.1 ∧ nonSkipResults rB.2.1 = rRef.2 ∧
    -- (4) Exact ≤ 3 * m_p amortized bound over ONLY matching bucket ops
    rB.2.2.total ≤ 3 * pops.length ∧ rB.2.2.tailCopies = 0 := by
  have hwfF := (wellFormed_runOps (s := (empty : System Value)) wellFormed_empty ops).1
  have hwfB := (wellFormed_runOps (s := (empty : System Value)) wellFormed_empty (projectOps p ops)).1
  have hrel := bucketStoreRel_step p wellFormed_empty wellFormed_empty (bucketStoreRel_empty p) ops
  rcases bucketStoreRel_snapshot_commute hwfF hwfB hrel with ⟨hc1, hc2⟩
  rcases every_schedule_refines_entry_snapshot (projectOps p ops) with ⟨hrefB, htrB⟩
  rcases amortized_work_bound (projectOps p ops) with ⟨hworkB, htcB⟩
  exact ⟨hc1, hc2, hrefB, htrB, hworkB, htcB⟩

/-! ## Section 9: Physical Placement, Two-Tier Split Storage (`packed` vs `ordinary`), Promote/Demote (Theorem 6) -/

/-- Two-tier distinct-packed invariant: at most one live occurrence of any value
resides in `packed`; all additional equal live copies reside in `ordinary`. -/
def PackedDistinct (s : System Value) : Prop :=
  ∀ id₁ id₂ r₁ r₂ p₁ p₂,
    s.records id₁ = some r₁ → r₁.death = none →
    s.records id₂ = some r₂ → r₂.death = none →
    s.placement id₁ = some p₁ → p₁.storage = .packed →
    s.placement id₂ = some p₂ → p₂.storage = .packed →
    r₁.value = r₂.value → id₁ = id₂

theorem packedDistinct_empty : PackedDistinct (empty : System Value) := by
  intro _ _ _ _ _ _ h; cases h

/-- Whether a live occurrence of `v` is currently stored in the `packed` tier. -/
def hasLivePacked [DecidableEq Value] (s : System Value) (v : Value) : Bool :=
  s.linked.any (fun id =>
    match s.records id, s.placement id with
    | some row, some pl => row.death.isNone && decide (row.value = v) && (pl.storage == .packed)
    | _, _ => false)

/-- Two-tier split-storage insertion: places the first live copy of `v` in
`packed` at `packedSlot`, and any duplicate copy in `ordinary` at `ordinarySlot`. -/
def addSplit [DecidableEq Value] (s : System Value) (v : Value)
    (packedSlot ordinarySlot : Nat) : Nat × System Value × StepWork :=
  if hasLivePacked s v then
    addPlaced s v ⟨.ordinary, ordinarySlot⟩
  else
    addPlaced s v ⟨.packed, packedSlot⟩

/-- Theorem 6a (`relocate_observational_invisibility`): moving an occurrence
between physical positions or storage tiers (`relocate` / `promote` / `demote`)
preserves `WellFormed`, leaves its lasting `occId`, stamps, payload, `linked`
chain, `horizon`, `potential`, every active reader's `readerView`, every future
`entrySnapshot`, and every `stepReader` output/work completely unchanged! -/
theorem relocate_observational_invisibility {s : System Value} (wf : WellFormed s)
    (id : Nat) (pl : PhysicalPlacement) :
    let s' := (relocate s id pl).2.1
    WellFormed s' ∧
    s'.toStamped = s.toStamped ∧
    s'.linked = s.linked ∧
    s'.retired = s.retired ∧
    s'.readers = s.readers ∧
    horizon s' = horizon s ∧
    potential s' = potential s ∧
    (∀ r, readerView s' r = readerView s r) ∧
    (∀ openTime ceiling,
      entrySnapshot s'.toStamped openTime ceiling = entrySnapshot s.toStamped openTime ceiling) ∧
    (∀ rid, stepReader s' rid =
      let (res, s1, w) := stepReader s rid
      (res, { s1 with placement := s'.placement }, w)) := by
  have hwf' := (wellFormed_relocate wf id pl).1
  have hbase : (relocate s id pl).2.1.toStamped = s.toStamped ∧
      (relocate s id pl).2.1.linked = s.linked ∧
      (relocate s id pl).2.1.retired = s.retired ∧
      (relocate s id pl).2.1.readers = s.readers ∧
      (relocate s id pl).2.1.records = s.records ∧
      (relocate s id pl).2.1.clock = s.clock ∧
      (relocate s id pl).2.1.nextId = s.nextId := by
    unfold relocate; cases s.records id <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hwf', hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1,
    (wellFormed_relocate wf id pl).2,
    by simp [potential, liveLinkedCount, deadLinkedCount, hbase.2.1, hbase.2.2.2.2.1],
    fun r => by simp [readerView, hbase.1, hbase.2.1],
    fun t c => by rw [hbase.1], ?_⟩
  intro rid
  have hstep_pl : ∀ (p' : Nat → Option PhysicalPlacement),
      stepReader { s with placement := p' } rid =
        let r := stepReader s rid
        (r.1, { r.2.1 with placement := p' }, r.2.2) := by
    intro p'
    cases hget : getReader s.readers rid with
    | none => simp [stepReader, hget]
    | some r =>
        cases hcur : r.cursor with
        | none => simp [stepReader, hget, hcur]
        | some cid =>
            by_cases hge : r.ceiling ≤ cid
            · simp [stepReader, hget, hcur, hge, horizon]
            · have hst : ({ s with placement := p' } : System Value).toStamped = s.toStamped := rfl
              cases hat : StampedSnapshots.atTime s.toStamped r.openTime cid with
              | none => simp [stepReader, hget, hcur, hge, horizon, hst, hat]
              | some pair => simp [stepReader, hget, hcur, hge, horizon, hst, hat]
  cases hrec : s.records id with
  | none =>
      simp only [relocate, hrec]
      have h := hstep_pl s.placement
      have hs_eq : { s with placement := s.placement } = s := by cases s; rfl
      rw [hs_eq] at h
      simpa using h
  | some _ =>
      simp only [relocate, hrec]
      simpa using hstep_pl (Function.update s.placement id (some pl))

/-- `addSplit` preserves `PackedDistinct` (and `WellFormed`). -/
theorem addSplit_preserves_packedDistinct [DecidableEq Value] {s : System Value}
    (wf : WellFormed s) (hpd : PackedDistinct s) (v : Value)
    (packedSlot ordinarySlot : Nat) :
    WellFormed (addSplit s v packedSlot ordinarySlot).2.1 ∧
    PackedDistinct (addSplit s v packedSlot ordinarySlot).2.1 := by
  unfold addSplit
  cases hhas : hasLivePacked s v with
  | true =>
      simp only [↓reduceIte]
      refine ⟨(wellFormed_addPlaced wf v ⟨.ordinary, ordinarySlot⟩).1, ?_⟩
      intro id₁ id₂ r₁ r₂ p₁ p₂ hr₁ hd₁ hr₂ hd₂ hp₁ hst₁ hp₂ hst₂ hv
      have h1ne : id₁ ≠ s.nextId := by
        intro hEq; subst hEq
        simp only [addPlaced, Function.update_self, Option.some.injEq] at hp₁
        subst hp₁; cases hst₁
      have h2ne : id₂ ≠ s.nextId := by
        intro hEq; subst hEq
        simp only [addPlaced, Function.update_self, Option.some.injEq] at hp₂
        subst hp₂; cases hst₂
      simp only [addPlaced, Function.update_of_ne h1ne, Function.update_of_ne h2ne] at hr₁ hr₂ hp₁ hp₂
      exact hpd id₁ id₂ r₁ r₂ p₁ p₂ hr₁ hd₁ hr₂ hd₂ hp₁ hst₁ hp₂ hst₂ hv
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨(wellFormed_addPlaced wf v ⟨.packed, packedSlot⟩).1, ?_⟩
      have hno_live : ∀ id r p, s.records id = some r → r.death = none →
          s.placement id = some p → p.storage = .packed → r.value ≠ v := by
        intro id r p hr hd hp hst hveq
        have hin : id ∈ s.linked := wf.complete_live id r hr hd
        have htrue : hasLivePacked s v = true := by
          unfold hasLivePacked
          rw [List.any_eq_true]
          exact ⟨id, hin, by simp [hr, hp, hd, hveq, hst]⟩
        rw [hhas] at htrue; cases htrue
      intro id₁ id₂ r₁ r₂ p₁ p₂ hr₁ hd₁ hr₂ hd₂ hp₁ hst₁ hp₂ hst₂ hv
      by_cases h1 : id₁ = s.nextId <;> by_cases h2 : id₂ = s.nextId
      · omega
      · subst h1
        simp only [addPlaced, Function.update_self, Option.some.injEq] at hr₁; subst hr₁
        simp only [addPlaced, Function.update_of_ne h2] at hr₂ hp₂
        exact absurd hv.symm (hno_live id₂ r₂ p₂ hr₂ hd₂ hp₂ hst₂)
      · subst h2
        simp only [addPlaced, Function.update_self, Option.some.injEq] at hr₂; subst hr₂
        simp only [addPlaced, Function.update_of_ne h1] at hr₁ hp₁
        exact absurd hv (hno_live id₁ r₁ p₁ hr₁ hd₁ hp₁ hst₁)
      · simp only [addPlaced, Function.update_of_ne h1, Function.update_of_ne h2] at hr₁ hr₂ hp₁ hp₂
        exact hpd id₁ id₂ r₁ r₂ p₁ p₂ hr₁ hd₁ hr₂ hd₂ hp₁ hst₁ hp₂ hst₂ hv

/-- `remove` always preserves `PackedDistinct`. -/
theorem remove_preserves_packedDistinct {s : System Value} (hpd : PackedDistinct s) (target : Nat) :
    PackedDistinct (remove s target).2.1 := by
  cases hrec : s.records target with
  | none => simpa [remove, hrec] using hpd
  | some row =>
      cases hd : row.death with
      | some _ => simpa [remove, hrec, hd] using hpd
      | none =>
          intro id₁ id₂ r₁ r₂ p₁ p₂ hr₁ hd₁ hr₂ hd₂ hp₁ hst₁ hp₂ hst₂ hv
          have h1ne : id₁ ≠ target := by
            intro hEq; subst hEq
            simp only [remove, hrec, hd, Function.update_self, Option.some.injEq] at hr₁
            subst hr₁; cases hd₁
          have h2ne : id₂ ≠ target := by
            intro hEq; subst hEq
            simp only [remove, hrec, hd, Function.update_self, Option.some.injEq] at hr₂
            subst hr₂; cases hd₂
          simp only [remove, hrec, hd, Function.update_of_ne h1ne, Function.update_of_ne h2ne] at hr₁ hr₂ hp₁ hp₂
          exact hpd id₁ id₂ r₁ r₂ p₁ p₂ hr₁ hd₁ hr₂ hd₂ hp₁ hst₁ hp₂ hst₂ hv

/-- `demote` always preserves `PackedDistinct`. -/
theorem demote_preserves_packedDistinct {s : System Value} (hpd : PackedDistinct s)
    (id newSlot : Nat) : PackedDistinct (demote s id newSlot).2.1 := by
  unfold demote relocate
  cases s.records id with
  | none => exact hpd
  | some _ =>
      intro id₁ id₂ r₁ r₂ p₁ p₂ hr₁ hd₁ hr₂ hd₂ hp₁ hst₁ hp₂ hst₂ hv
      have h1ne : id₁ ≠ id := by
        intro hEq; subst hEq; simp only [Function.update_self, Option.some.injEq] at hp₁
        subst hp₁; cases hst₁
      have h2ne : id₂ ≠ id := by
        intro hEq; subst hEq; simp only [Function.update_self, Option.some.injEq] at hp₂
        subst hp₂; cases hst₂
      simp only [Function.update_of_ne h1ne, Function.update_of_ne h2ne] at hp₁ hp₂
      exact hpd id₁ id₂ r₁ r₂ p₁ p₂ hr₁ hd₁ hr₂ hd₂ hp₁ hst₁ hp₂ hst₂ hv

/-- `promote` preserves `PackedDistinct` whenever no other live copy of the
same value is currently in `packed` (e.g., right after removing the old packed copy). -/
theorem promote_preserves_packedDistinct {s : System Value} (hpd : PackedDistinct s)
    (id newSlot : Nat)
    (hunique : ∀ row, s.records id = some row → row.death = none →
      ∀ other rOther pOther, other ≠ id → s.records other = some rOther → rOther.death = none →
        s.placement other = some pOther → pOther.storage = .packed → rOther.value ≠ row.value) :
    PackedDistinct (promote s id newSlot).2.1 := by
  unfold promote relocate
  cases hrec : s.records id with
  | none => exact hpd
  | some row =>
      intro id₁ id₂ r₁ r₂ p₁ p₂ hr₁ hd₁ hr₂ hd₂ hp₁ hst₁ hp₂ hst₂ hv
      by_cases h1 : id₁ = id <;> by_cases h2 : id₂ = id
      · omega
      · subst h1
        rw [hrec] at hr₁; injection hr₁ with hr₁; subst hr₁
        simp only [Function.update_of_ne h2] at hp₂
        exact absurd hv.symm (hunique row hrec hd₁ id₂ r₂ p₂ h2 hr₂ hd₂ hp₂ hst₂)
      · subst h2
        rw [hrec] at hr₂; injection hr₂ with hr₂; subst hr₂
        simp only [Function.update_of_ne h1] at hp₁
        exact absurd hv (hunique row hrec hd₂ id₁ r₁ p₁ h1 hr₁ hd₁ hp₁ hst₁)
      · simp only [Function.update_of_ne h1, Function.update_of_ne h2] at hp₁ hp₂
        exact hpd id₁ id₂ r₁ r₂ p₁ p₂ hr₁ hd₁ hr₂ hd₂ hp₁ hst₁ hp₂ hst₂ hv

/-- Theorem 6b (`remove_packed_preserves_ordinary_copy`): removing a `packed`
copy of value `v` (occurrence `idPacked`) leaves any `ordinary` duplicate copy
(`idOrd ≠ idPacked`) completely intact — still live, still in `linked`, with
the same `occId`, `value`, `born`, `placement`, and present in the new entry
snapshot! (And symmetrically for removing `ordinary` when `packed` exists.) -/
theorem remove_cross_tier_preserves_duplicate {s : System Value} (wf : WellFormed s)
    {idDrop idKeep : Nat} {rDrop rKeep : StampedSnapshots.Row Value}
    {pDrop pKeep : PhysicalPlacement}
    (hne : idDrop ≠ idKeep)
    (hrDrop : s.records idDrop = some rDrop) (hdDrop : rDrop.death = none)
    (_hpDrop : s.placement idDrop = some pDrop)
    (hrKeep : s.records idKeep = some rKeep) (hdKeep : rKeep.death = none)
    (hpKeep : s.placement idKeep = some pKeep)
    (_hsameVal : rDrop.value = rKeep.value) :
    let s' := (remove s idDrop).2.1
    s'.records idKeep = some rKeep ∧
    s'.placement idKeep = some pKeep ∧
    idKeep ∈ s'.linked ∧
    (idKeep, rKeep.value) ∈ entrySnapshot s'.toStamped s'.clock s'.nextId := by
  have hwf' := (wellFormed_remove wf idDrop).1
  have hrec' : (remove s idDrop).2.1.records idKeep = some rKeep := by
    simp [remove, hrDrop, hdDrop, Function.update_of_ne hne.symm, hrKeep]
  have hpl' : (remove s idDrop).2.1.placement idKeep = some pKeep := by
    simp [remove, hrDrop, hdDrop, hpKeep]
  have hlink' : idKeep ∈ (remove s idDrop).2.1.linked :=
    hwf'.complete_live idKeep rKeep hrec' hdKeep
  have hsnap' : (idKeep, rKeep.value) ∈
      entrySnapshot (remove s idDrop).2.1.toStamped (remove s idDrop).2.1.clock (remove s idDrop).2.1.nextId := by
    unfold entrySnapshot
    refine List.mem_filterMap.mpr ⟨idKeep, List.mem_range.mpr (hwf'.linked_lt_next idKeep hlink'), ?_⟩
    rw [atTime_current_iff hwf' idKeep, hrec']
    simp [hdKeep]
  exact ⟨hrec', hpl', hlink', hsnap'⟩

/-! ## Section 10: Positive & Negative Controls (Kernel-Checked) -/

namespace Controls

/-- Linear-reduction evaluator matching `runOps` (avoids call-by-name `let`
duplication when checking multi-step controls by `decide`). -/
private def runOpsEval (s : System Value) :
    List (Op Value) → System Value × List (StepResult Value) × StepWork
  | [] => (s, [], StepWork.zero)
  | op :: ops =>
      match execOp s op with
      | (res, s1, w1) =>
          match runOpsEval s1 ops with
          | (s2, tr, w2) => (s2, res :: tr, w1.add w2)

private theorem runOps_eq_eval (s : System Value) (ops : List (Op Value)) :
    runOps s ops = runOpsEval s ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
      simp only [runOps, runOpsEval]
      rw [ih (execOp s op).2.1]

def emitted (results : List (StepResult Nat)) : List (Nat × Nat) :=
  results.filterMap fun r => match r with
    | .deliver id val => some (id, val)
    | _ => none

/-! ### Positive Controls -/

/-- Positive (a): two identical values (`7`, `7`) get distinct lasting IDs (`0`, `1`),
and removing the first leaves the second intact (even across `packed` vs `ordinary` tiers!). -/
def duplicateIdsOps : List (Op Nat) :=
  [.addPlaced 7 ⟨.packed, 0⟩, .addPlaced 7 ⟨.ordinary, 10⟩,
   .remove 0, .openReader, .stepReader 0, .stepReader 0, .closeReader 0]

theorem positive_duplicate_ids_and_cross_tier_remove :
    let (s', tr, work) := runOps (empty : System Nat) duplicateIdsOps
    tr[0]? = some (.added 0) ∧
    tr[1]? = some (.added 1) ∧
    emitted tr = [(1, 7)] ∧
    s'.placement 1 = some ⟨.ordinary, 10⟩ ∧
    work.deadSkips = 0 ∧ work.tailCopies = 0 := by
  rw [runOps_eq_eval]; decide

/-- Positive (b1): repeated `once`-and-remove (`open; step; close; remove`)
over 4 items (including duplicates!) incurs `0` dead skips, `0` tail copies,
and `work.total ≤ 3 * ops.length`. -/
def onceRemoveOps : List (Op Nat) :=
  [.add 10, .add 10, .add 20, .add 30,
   .openReader, .stepReader 0, .closeReader 0, .remove 0,
   .openReader, .stepReader 1, .closeReader 1, .remove 1,
   .openReader, .stepReader 2, .closeReader 2, .remove 2,
   .openReader, .stepReader 3, .closeReader 3, .remove 3,
   .openReader, .stepReader 4, .closeReader 4]

theorem positive_once_remove_zero_skips :
    let (s', tr, work) := runOps (empty : System Nat) onceRemoveOps
    emitted tr = [(0, 10), (1, 10), (2, 20), (3, 30)] ∧
    s'.linked = [] ∧ s'.retired = [] ∧
    work.deadSkips = 0 ∧ work.tailCopies = 0 ∧
    work.total ≤ 3 * onceRemoveOps.length := by
  rw [runOps_eq_eval]; decide

/-- Positive (b2): kept-cursor streaming drain-with-remove (`open; (step; remove)*; close`)
over 4 items incurs `0` dead skips, `0` tail copies, and `work.total ≤ 3 * ops.length`. -/
def streamingDrainOps : List (Op Nat) :=
  [.add 10, .add 10, .add 20, .add 30,
   .openReader,
   .stepReader 0, .remove 0,
   .stepReader 0, .remove 1,
   .stepReader 0, .remove 2,
   .stepReader 0, .remove 3,
   .stepReader 0, .closeReader 0]

theorem positive_streaming_drain_zero_skips :
    let (s', tr, work) := runOps (empty : System Nat) streamingDrainOps
    emitted tr = [(0, 10), (1, 10), (2, 20), (3, 30)] ∧
    s'.linked = [] ∧ s'.retired = [] ∧
    work.deadSkips = 0 ∧ work.tailCopies = 0 ∧
    work.total ≤ 3 * streamingDrainOps.length := by
  rw [runOps_eq_eval]; decide

/-- Positive (c): concurrent older reader keeps its full entry snapshot after
removal and concurrent adds, while a newer reader sees the updated store. -/
def concurrentReadersOps : List (Op Nat) :=
  [.add 7, .add 7, .add 9,
   .openReader,           -- rid 0: snapshot [(0,7), (1,7), (2,9)]
   .stepReader 0,         -- delivers (0, 7)
   .remove 1,             -- removes second copy of 7
   .add 99,               -- adds (3, 99) after rid 0's ceiling
   .openReader,           -- rid 1: snapshot [(0,7), (2,9), (3,99)]
   .stepReader 0, .stepReader 0, .stepReader 0,
   .stepReader 1, .stepReader 1, .stepReader 1, .stepReader 1, .stepReader 1,
   .closeReader 0, .closeReader 1]

theorem positive_concurrent_readers_snapshot :
    let (s', tr, work) := runOps (empty : System Nat) concurrentReadersOps
    deliveredFor 0 concurrentReadersOps tr = [(0, 7), (1, 7), (2, 9)] ∧
    deliveredFor 1 concurrentReadersOps tr = [(0, 7), (2, 9), (3, 99)] ∧
    s'.linked = [0, 2, 3] ∧ s'.retired = [] ∧
    work.tailCopies = 0 ∧ work.total ≤ 3 * concurrentReadersOps.length := by
  rw [runOps_eq_eval]; decide

/-- Positive (d): `cloneReader` (both position-preserving AND rewinding) allows
a cloned reader `r1` to demand and receive an ALREADY-YIELDED and ALREADY-REMOVED
occurrence `id = 0` intact from its entry snapshot, while `relocate` (promote/demote)
is completely invisible! -/
def cloneAndRewindOps : List (Op Nat) :=
  [.addPlaced 7 ⟨.packed, 0⟩, .addPlaced 8 ⟨.ordinary, 1⟩,
   .openReader,                 -- rid 0 at cursor 0
   .cloneReader 0 false,        -- rid 1 (position-preserving clone at cursor 0)
   .stepReader 0,               -- rid 0 yields (0, 7)
   .remove 0,                   -- rid 0 removes 0 (still linked because horizon ≤ 2 < 3!)
   .relocate 1 ⟨.packed, 42⟩,   -- promote id 1 to packed slot 42 (invisible!)
   .cloneReader 0 true,         -- rid 2 (rewound clone of rid 0 AFTER 0 was yielded & removed!)
   .stepReader 1, .stepReader 1, .stepReader 1,
   .stepReader 2, .stepReader 2, .stepReader 2,
   .stepReader 0, .stepReader 0,
   .closeReader 0, .closeReader 1, .closeReader 2]

theorem positive_clone_rewind_demands_removed_id :
    let (s', tr, work) := runOps (empty : System Nat) cloneAndRewindOps
    deliveredFor 0 cloneAndRewindOps tr = [(0, 7), (1, 8)] ∧
    deliveredFor 1 cloneAndRewindOps tr = [(0, 7), (1, 8)] ∧
    deliveredFor 2 cloneAndRewindOps tr = [(0, 7), (1, 8)] ∧
    s'.linked = [1] ∧ s'.retired = [] ∧
    s'.placement 1 = some ⟨.packed, 42⟩ ∧
    work.tailCopies = 0 ∧ work.total ≤ 3 * cloneAndRewindOps.length := by
  rw [runOps_eq_eval]; decide

/-! ### Negative Controls -/

/-- Negative (a): removing an *unread* future occurrence separates historical
entry-snapshot delivery (reader 0 opened before removal) from live view
(reader 1 opened after removal). -/
def unreadRemoveOps : List (Op Nat) :=
  [.add 1, .add 2,
   .openReader,        -- rid 0: sees [(0, 1), (1, 2)]
   .remove 1,          -- removes unread occurrence 1!
   .openReader,        -- rid 1: live view is ONLY [(0, 1)]
   .stepReader 0, .stepReader 0, .stepReader 0,
   .stepReader 1, .stepReader 1, .stepReader 1,
   .closeReader 0, .closeReader 1]

theorem negative_unread_remove_separates_live_vs_snapshot :
    let (_, trace, _) := runOps (empty : System Nat) unreadRemoveOps
    deliveredFor 0 unreadRemoveOps trace = [(0, 1), (1, 2)] ∧
    deliveredFor 1 unreadRemoveOps trace = [(0, 1)] ∧
    deliveredFor 0 unreadRemoveOps trace ≠ deliveredFor 1 unreadRemoveOps trace := by decide

/-- Negative (b): holding an older reader open across removals keeps retired
entries in `linked` and `retired` until `closeReader` releases the horizon;
moreover, if a younger reader still pins a retired node when the older reader
closes, that node transitions to `retiredPinned` until the younger reader steps
past it (incurring 1 dead skip and self-unlinking it). -/
def pinnedHorizonOpsBeforeClose : List (Op Nat) :=
  [.add 5, .add 6,
   .openReader,        -- rid 0 (openTime = 2, cursor = some 0)
   .remove 0,          -- death = 3 > horizon 2 -> retiredQueued
   .remove 1,          -- death = 4 > horizon 2 -> retiredQueued
   .openReader]        -- rid 1 (openTime = 4, cursor = some 0)

theorem negative_older_reader_holds_retired_and_pinned_lifecycle :
    let sBefore := (runOps (empty : System Nat) pinnedHorizonOpsBeforeClose).1
    let (_, sAfterClose0, wClose) := closeReader sBefore 0
    let (resStep1, sAfterStep1, wStep) := stepReader sAfterClose0 1
    -- While rid 0 is open, both 0 and 1 stay in `linked` and `retired`
    sBefore.linked = [0, 1] ∧ sBefore.retired = [0, 1] ∧
    -- Closing rid 0 unlinks unpinned node 1 immediately (`reclaimWork = 1`),
    -- pops both from `retired`, and keeps ONLY node 0 as `retiredPinned` (pinned by rid 1)!
    sAfterClose0.linked = [0] ∧ sAfterClose0.retired = [] ∧ wClose.reclaimWork = 1 ∧
    -- Stepping rid 1 incurs 1 dead skip and immediately self-unlinks node 0!
    resStep1 = .skip ∧ wStep.deadSkips = 1 ∧ wStep.reclaimWork = 1 ∧
    sAfterStep1.linked = [] := by decide

end Controls

end Mettapedia.Machines.Cursor.DenseStreamingCursor
