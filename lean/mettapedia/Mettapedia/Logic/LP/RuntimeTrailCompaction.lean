module

public import Mettapedia.Logic.LP.RuntimeProtectedUndo
public import Mettapedia.Machines.MarkedUndoLog
public import Mathlib.Data.Finset.Card

/-!
# Marked compaction of the chronological source trail

The abstract marked undo log explains which old payload is relevant.
Here its boundaries are interpreted as the positions actually used by
the source heap's checked reverse undo. Payloads are full cells; moving
or coalescing history must not turn a saved link into a fresh variable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.RuntimeTrailCompaction

open RuntimeTerm (Cell Heap Memory TrailEntry)
open RuntimeProtectedUndo (withHistory unwind_last_entry)
open Mettapedia.Machines
open MarkedUndoLog (boundaryMark rollback)

variable {σ : LPSignature}

protected def asPair (entry : TrailEntry σ) : Nat × Cell σ :=
  (entry.address, entry.previous)
open Mettapedia.Logic.LP.RuntimeTrailCompaction (asPair)

protected def asEntry (entry : Nat × Cell σ) : TrailEntry σ :=
  ⟨entry.1, entry.2⟩
open Mettapedia.Logic.LP.RuntimeTrailCompaction (asEntry)

protected def readLog (log : List (TrailEntry σ)) : List (Nat × Option (Cell σ)) :=
  log.map fun entry => (entry.address, some entry.previous)
open Mettapedia.Logic.LP.RuntimeTrailCompaction (readLog)

def compactInterval (log : List (TrailEntry σ)) : List (TrailEntry σ) :=
  (MarkedUndoLog.coalesce (log.map asPair)).map asEntry

theorem compact_sublist (log : List (TrailEntry σ)) :
    (compactInterval log).Sublist log := by
  have kept := (MarkedUndoLog.coalesceFrom_sublist (log.map asPair) []).map asEntry
  simpa [compactInterval, MarkedUndoLog.coalesce, List.map_map, Function.comp_def, asEntry, asPair] using kept

theorem compact_interval_keeps_addresses (log : List (TrailEntry σ)) (address : Nat) :
    address ∈ (compactInterval log).map TrailEntry.address ↔ address ∈ log.map TrailEntry.address := by
  simpa [compactInterval, List.map_map, Function.comp_def, asEntry, asPair] using
    MarkedUndoLog.coalesce_slot_support (log.map asPair) address

theorem compacted_interval_bound (log : List (TrailEntry σ)) (height : Nat)
    (live : ∀ entry ∈ log, entry.address < height) :
    (compactInterval log).length ≤ height := by
  let addresses := (compactInterval log).map TrailEntry.address
  have unique : addresses.Nodup := by
    simpa [addresses, List.Nodup, compactInterval, MarkedUndoLog.coalesce,
      List.map_map, Function.comp_def, List.pairwise_map, asEntry] using
      MarkedUndoLog.coalesceFrom_distinct_slots (log.map asPair) []
  have inside : addresses.toFinset ⊆ Finset.range height := by
    intro address found
    obtain ⟨entry, logged, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp found)
    exact Finset.mem_range.mpr (live entry ((compact_sublist log).subset logged))
  have count := Finset.card_le_card inside
  rw [List.toFinset_card_of_nodup unique, Finset.card_range] at count
  simpa only [addresses, List.length_map] using count

private theorem read_compact (log : List (TrailEntry σ)) :
    readLog (compactInterval log) = MarkedUndoLog.coalesce (readLog log) := by
  have moved := MarkedUndoLog.coalesce_map_payload (Payload := Cell σ) some (log.map asPair)
  simpa [readLog, compactInterval, List.map_map, Function.comp_def, asEntry, asPair] using moved

private theorem read_after_undo (heap : Heap σ) (entry : TrailEntry σ)
    (live : entry.address < heap.size) :
    (fun address => (heap.set entry.address entry.previous live)[address]?) =
      MarkedUndoLog.restore (entry.address, some entry.previous) (fun address => heap[address]?) := by
  funext slot
  by_cases same : slot = entry.address
  · subst slot
    simp [Array.getElem?_set_self live, MarkedUndoLog.restore]
  · rw [Array.getElem?_set_ne live (Ne.symm same)]
    simp [MarkedUndoLog.restore, same]

/-- The actual source loop pops precisely the chosen suffix, in reverse
chronological order. It restores the same full payloads as the abstract
undo log and does not inspect the older prefix. -/
theorem unwind_history (heap : Heap σ) (older recent : List (TrailEntry σ))
    (legal : ∀ entry ∈ recent, entry.address < heap.size) :
    ∃ result, Memory.unwindLoop recent.length (withHistory heap older recent) = .ok result ∧
      result.trail = older.toArray ∧ result.heap.size = heap.size ∧
      ∀ slot, result.heap[slot]? = rollback (readLog recent) (fun address => heap[address]?) slot := by
  induction recent using List.reverseRecOn generalizing heap with
  | nil => exact ⟨withHistory heap older [], rfl, by simp [withHistory], rfl, fun _ => rfl⟩
  | append_singleton recent entry ih =>
    have live := legal entry (List.mem_append_right _ List.mem_cons_self)
    let next := heap.set entry.address entry.previous live
    have earlier : ∀ e ∈ recent, e.address < next.size := by
      intro e inLog
      simpa only [next,Array.size_set] using legal e (List.mem_append_left _ inLog)
    obtain ⟨result, ran, history, size, cells⟩ := ih next earlier
    rw [unwind_last_entry heap older recent entry live]
    refine ⟨result,ran,history,by simpa only [next,Array.size_set] using size,?_⟩
    intro slot
    calc
      result.heap[slot]? = rollback (readLog recent) (fun address => next[address]?) slot := cells slot
      _ = rollback (readLog recent)
          (MarkedUndoLog.restore (entry.address, some entry.previous) (fun address => heap[address]?)) slot := by
        rw [read_after_undo heap entry live]
      _ = rollback (readLog (recent ++ [entry])) (fun address => heap[address]?) slot := by
        simp [readLog, MarkedUndoLog.rollback]

theorem unwind_at_split (heap : Heap σ) (older recent : List (TrailEntry σ)) :
    (withHistory heap older recent).unwindTrail older.length =
      Memory.unwindLoop recent.length (withHistory heap older recent) := by
  have size : (withHistory heap older recent).trail.size = older.length + recent.length := by
    simp [withHistory]
  have live : older.length ≤ (withHistory heap older recent).trail.size := by
    rw [size]
    omega
  have difference : (withHistory heap older recent).trail.size - older.length = recent.length := by
    rw [size]
    omega
  simp only [Memory.unwindTrail, dite_eq_left live, difference]

def compactIntervals (intervals : List (List (TrailEntry σ))) : List (List (TrailEntry σ)) :=
  intervals.map compactInterval

theorem compact_intervals_keep_addresses (intervals : List (List (TrailEntry σ))) (address : Nat) :
    address ∈ (compactIntervals intervals).flatten.map TrailEntry.address ↔
      address ∈ intervals.flatten.map TrailEntry.address := by
  induction intervals with
  | nil => rfl
  | cons interval rest ih =>
    simp only [compactIntervals, List.map_cons, List.flatten_cons, List.map_append, List.mem_append]
    exact or_congr (compact_interval_keeps_addresses interval address) ih

theorem compacted_intervals_bound (intervals : List (List (TrailEntry σ))) (height : Nat)
    (live : ∀ entry ∈ intervals.flatten, entry.address < height) :
    (compactIntervals intervals).flatten.length ≤ intervals.length * height := by
  induction intervals with
  | nil => simp [compactIntervals]
  | cons interval rest ih =>
    have first := compacted_interval_bound interval height
      (fun entry seen => live entry (List.mem_flatten.mpr ⟨interval,List.mem_cons_self,seen⟩))
    have later := ih (fun entry seen => by
      obtain ⟨other, member, logged⟩ := List.mem_flatten.mp seen
      exact live entry (List.mem_flatten.mpr ⟨other,List.mem_cons_of_mem _ member,logged⟩))
    simp only [compactIntervals, List.map_cons,List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
    change (compactInterval interval).length + (compactIntervals rest).flatten.length ≤ rest.length * height + height
    omega

/-- Compaction at a heap of height `n` leaves at most `n` records per
represented interval. A checked sequence of writes is a separate
charge, even if those writes allocate no cells. -/
theorem later_writes_have_their_own_history_bound (heap : Heap σ) (intervals : List (List (TrailEntry σ)))
    (live : ∀ entry ∈ intervals.flatten, entry.address < heap.size)
    (count allowance : Nat) (reached : Memory σ)
    (writes : RuntimeTerm.Memory.WritesN count (withHistory heap (compactIntervals intervals).flatten []) reached)
    (budget : count ≤ allowance) :
    reached.trail.size ≤ intervals.length * heap.size + allowance := by
  have exactHistory := RuntimeTerm.Memory.WritesN.trailMark_exact writes
  simp only [Memory.trailMark,withHistory,List.append_nil,List.size_toArray] at exactHistory
  rw [exactHistory]
  exact Nat.add_le_add (compacted_intervals_bound intervals heap.size live) budget

def checkpointAt (intervals : List (List (TrailEntry σ))) (choice height : Nat) : Memory.Checkpoint :=
  ⟨height,boundaryMark intervals choice⟩

private theorem boundary_succ (interval : List (TrailEntry σ)) (rest : List (List (TrailEntry σ))) (k : Nat) :
    boundaryMark (interval :: rest) (k + 1) = interval.length + boundaryMark rest k := by
  simp [boundaryMark]

/-- Interpret an actual old trail position, not a supplied choice ordinal.
Offsets strictly inside an interval are not authorized by this partition.
An empty interval adds zero width on either side. -/
def remapMark : List (List (TrailEntry σ)) → Nat → Option Nat
  | [], mark => if mark = 0 then some 0 else none
  | interval :: rest, mark =>
    if interval.length ≤ mark then
      (remapMark rest (mark - interval.length)).map (fun tail => (compactInterval interval).length + tail)
    else if mark = 0 then some 0 else none

@[simp]
theorem remap_mark_zero (intervals : List (List (TrailEntry σ))) : remapMark intervals 0 = some 0 := by
  induction intervals with
  | nil => rfl
  | cons interval rest ih =>
    by_cases empty : interval.length ≤ 0
    · have width : (compactInterval interval).length = 0 :=
        Nat.eq_zero_of_le_zero ((compact_sublist interval).length_le.trans empty)
      simp [remapMark, empty, ih, width]
    · simp [remapMark, empty]

theorem remap_mark_at_boundary (intervals : List (List (TrailEntry σ))) (boundary : Nat) :
    remapMark intervals (boundaryMark intervals boundary) =
      some (boundaryMark (compactIntervals intervals) boundary) := by
  induction intervals generalizing boundary with
  | nil => simp [boundaryMark, compactIntervals]
  | cons interval rest ih =>
    cases boundary with
    | zero => exact remap_mark_zero _
    | succ k =>
      simp only [boundary_succ, compactIntervals, List.map_cons]
      have whole : interval.length ≤ interval.length + boundaryMark rest k := Nat.le_add_right _ _
      simp only [remapMark, ite_eq_left whole, Nat.add_sub_cancel_left, ih, Option.map_some, compactIntervals]

/-- No interior position is silently treated as another live mark. The
existence of its preimage is proved from the actual scan. -/
theorem remap_mark_has_boundary {intervals : List (List (TrailEntry σ))} {old moved : Nat}
    (accepted : remapMark intervals old = some moved) :
    ∃ k ≤ intervals.length, old = boundaryMark intervals k ∧ moved = boundaryMark (compactIntervals intervals) k := by
  induction intervals generalizing old moved with
  | nil =>
    by_cases first : old = 0
    · simp only [remapMark, ite_eq_left first, Option.some.injEq] at accepted
      exact ⟨0,Nat.le_refl 0,first,accepted.symm⟩
    · simp [remapMark, first] at accepted
  | cons interval rest ih =>
    by_cases across : interval.length ≤ old
    · cases tail : remapMark rest (old - interval.length) with
      | none => simp [remapMark, across, tail] at accepted
      | some offset =>
        have movedSum : (compactInterval interval).length + offset = moved := by
          simpa only [remapMark, ite_eq_left across, tail, Option.map_some, Option.some.injEq] using accepted
        obtain ⟨k,valid,source,target⟩ := ih tail
        refine ⟨k+1,Nat.succ_le_succ valid,?_,?_⟩
        · rw [boundary_succ,← source]
          omega
        · rw [compactIntervals,List.map_cons,boundary_succ]
          change moved = (compactInterval interval).length + boundaryMark (compactIntervals rest) k
          rw [← target, movedSum]
    · by_cases first : old = 0
      · have isZero : 0 = moved := by
          simpa only [remapMark, ite_eq_right across, ite_eq_left first, Option.some.injEq] using accepted
        exact ⟨0,Nat.zero_le _,first,isZero.symm⟩
      · simp [remapMark, across, first] at accepted

def remapCheckpoint (intervals : List (List (TrailEntry σ))) (saved : Memory.Checkpoint) :
    Option Memory.Checkpoint :=
  (remapMark intervals saved.trailSize).map (fun mark => {saved with trailSize := mark})

theorem remap_checkpoint_at_boundary (intervals : List (List (TrailEntry σ))) (boundary height : Nat) :
    remapCheckpoint intervals (checkpointAt intervals boundary height) =
      some (checkpointAt (compactIntervals intervals) boundary height) := by
  simp only [remapCheckpoint,checkpointAt,remap_mark_at_boundary,Option.map_some]

private theorem with_history_split (heap : Heap σ) (intervals : List (List (TrailEntry σ)))
    (boundary : Nat) (later : List (TrailEntry σ)) :
    withHistory heap intervals.flatten later =
      withHistory heap (intervals.take boundary).flatten ((intervals.drop boundary).flatten ++ later) := by
  unfold withHistory
  rw [← List.append_assoc,← List.flatten_append,List.take_append_drop]

/-- A numeric mark is always taken from the prefix of the represented
intervals; subsequent writes may be arbitrary live writes. -/
theorem unwind_at_boundary (heap : Heap σ) (intervals : List (List (TrailEntry σ))) (boundary : Nat)
    (later : List (TrailEntry σ))
    (legal : ∀ entry ∈ (intervals.drop boundary).flatten ++ later, entry.address < heap.size) :
    ∃ result, (withHistory heap intervals.flatten later).unwindTrail (boundaryMark intervals boundary) = .ok result ∧
      result.trail = (intervals.take boundary).flatten.toArray ∧ result.heap.size = heap.size ∧
      ∀ slot, result.heap[slot]? =
        rollback (readLog ((intervals.drop boundary).flatten ++ later)) (fun address => heap[address]?) slot := by
  rw [with_history_split heap intervals boundary later]
  exact (unwind_at_split heap _ _) ▸ unwind_history heap _ _ legal

private theorem history_bound (heap : Heap σ) (intervals : List (List (TrailEntry σ)))
    (boundary : Nat) (later : List (TrailEntry σ)) :
    boundaryMark intervals boundary ≤ (withHistory heap intervals.flatten later).trail.size := by
  simp only [withHistory,List.size_toArray,List.length_append]
  exact (MarkedUndoLog.boundaryMark_le _ _).trans (Nat.le_add_right _ _)

private theorem history_from_mark (heap : Heap σ) (intervals : List (List (TrailEntry σ)))
    (boundary : Nat) (later : List (TrailEntry σ)) :
    (withHistory heap intervals.flatten later).trail.toList.drop (boundaryMark intervals boundary) =
      (intervals.drop boundary).flatten ++ later := by
  simp only [withHistory, List.toList_toArray,
    List.drop_append_of_le_length (MarkedUndoLog.boundaryMark_le _ _), MarkedUndoLog.drop_boundaryMark]

private theorem all_addresses_congr {old moved : List (TrailEntry σ)} (tests : Nat → Prop)
    (support : ∀ address, address ∈ moved.map TrailEntry.address ↔ address ∈ old.map TrailEntry.address) :
    (∀ written ∈ moved, tests written.address) ↔ (∀ written ∈ old, tests written.address) := by
  constructor
  · intro ok written logged
    obtain ⟨other, seen, same⟩ := List.mem_map.mp
      ((support written.address).mpr (List.mem_map.mpr ⟨written,logged,rfl⟩))
    simpa only [same] using ok other seen
  · intro ok written logged
    obtain ⟨other, seen, same⟩ := List.mem_map.mp
      ((support written.address).mp (List.mem_map.mpr ⟨written,logged,rfl⟩))
    simpa only [same] using ok other seen

/-- The single-sided matcher asks whether a protected address was ever
written, not how often. Coalescing preserves this source check exactly
when its private mark is among the represented boundaries. This is
intentionally separate from filtering entries by an undo cutoff. -/
theorem protects_heap_prefix_after_compaction (heap : Heap σ) (intervals : List (List (TrailEntry σ)))
    (boundary protectedHeight : Nat) (later : List (TrailEntry σ)) :
    (withHistory heap (compactIntervals intervals).flatten later).protectsHeapPrefixSince
      (boundaryMark (compactIntervals intervals) boundary) protectedHeight =
    (withHistory heap intervals.flatten later).protectsHeapPrefixSince
      (boundaryMark intervals boundary) protectedHeight := by
  apply Bool.eq_iff_iff.mpr
  simp only [Memory.protectsHeapPrefixSince_eq_true_iff, history_bound, true_and, history_from_mark]
  have remainder : (compactIntervals intervals).drop boundary = compactIntervals (intervals.drop boundary) := by
    simp only [compactIntervals, List.map_drop]
  rw [remainder]
  apply all_addresses_congr
  intro address
  simp only [List.map_append, List.mem_append,
    compact_intervals_keep_addresses (intervals.drop boundary) address]

private theorem read_flatten (intervals : List (List (TrailEntry σ))) :
    readLog intervals.flatten = (intervals.map readLog).flatten := by
  exact List.map_flatten

private theorem read_compact_intervals (intervals : List (List (TrailEntry σ))) :
    readLog (compactIntervals intervals).flatten = (MarkedUndoLog.coalesceIntervals (intervals.map readLog)).flatten := by
  simp [read_flatten, compactIntervals, MarkedUndoLog.coalesceIntervals,
    List.map_map, Function.comp_def, read_compact]

theorem compactIntervals_member {intervals : List (List (TrailEntry σ))} {entry : TrailEntry σ}
    (present : entry ∈ (compactIntervals intervals).flatten) : entry ∈ intervals.flatten := by
  obtain ⟨interval,member,logged⟩ := List.mem_flatten.mp present
  obtain ⟨original, source, rfl⟩ := List.mem_map.mp member
  exact List.mem_flatten.mpr ⟨original,source,(compact_sublist original).subset logged⟩

private theorem read_after_compacting (intervals : List (List (TrailEntry σ)))
    (later : List (TrailEntry σ)) (store : Nat → Option (Cell σ)) :
    rollback (readLog ((compactIntervals intervals).flatten ++ later)) store =
      rollback (readLog (intervals.flatten ++ later)) store := by
  have split (older newer : List (TrailEntry σ)) : readLog (older ++ newer) = readLog older ++ readLog newer := by
    simp [readLog]
  rw [split,split,read_compact_intervals,read_flatten]
  exact MarkedUndoLog.rollback_coalesceIntervals_append _ _ _

/-- Two complete source unwinds reach the same array of cells. Each
retains its own history prefix; hence the saved mark depends on the
representation, while the restored cells do not. -/
theorem unwind_compacted_boundary (heap : Heap σ) (intervals : List (List (TrailEntry σ))) (boundary : Nat)
    (later : List (TrailEntry σ))
    (legal : ∀ entry ∈ (intervals.drop boundary).flatten ++ later, entry.address < heap.size) :
    ∃ cells : Heap σ, cells.size = heap.size ∧
      (withHistory heap intervals.flatten later).unwindTrail (boundaryMark intervals boundary) =
        .ok ⟨cells,(intervals.take boundary).flatten.toArray⟩ ∧
      (withHistory heap (compactIntervals intervals).flatten later).unwindTrail
        (boundaryMark (compactIntervals intervals) boundary) =
        .ok ⟨cells,((compactIntervals intervals).take boundary).flatten.toArray⟩ := by
  have remainder : (compactIntervals intervals).drop boundary = compactIntervals (intervals.drop boundary) := by
    simp only [compactIntervals, List.map_drop]
  have compactLegal : ∀ entry ∈ ((compactIntervals intervals).drop boundary).flatten ++ later,
      entry.address < heap.size := by
    rw [remainder]
    intro entry present
    rcases List.mem_append.mp present with present | present
    · exact legal entry (List.mem_append_left _ (compactIntervals_member present))
    · exact legal entry (List.mem_append_right _ present)
  obtain ⟨original, originalRun, originalHistory, size, oldRead⟩ :=
    unwind_at_boundary heap intervals boundary later legal
  obtain ⟨compacted, compactedRun, compactedHistory, _, newRead⟩ :=
    unwind_at_boundary heap (compactIntervals intervals) boundary later compactLegal
  have same : compacted.heap = original.heap := by
    apply Array.ext_getElem?
    intro slot
    rw [newRead, oldRead, remainder, read_after_compacting]
  refine ⟨original.heap, size, ?_, ?_⟩
  · rw [originalRun, ← originalHistory]
  · rw [compactedRun, ← compactedHistory, ← same]

private theorem checked_result_remaps_trail (heap : Heap σ) (old moved : Array (TrailEntry σ)) :
    (if Heap.checkWellFormed heap then
      if Heap.checkWellShaped heap then Except.ok (⟨heap,moved⟩ : Memory σ)
        else Except.error RuntimeTerm.MemoryError.illFormedHeap
      else Except.error RuntimeTerm.MemoryError.illFormedHeap) =
    ((if Heap.checkWellFormed heap then
      if Heap.checkWellShaped heap then Except.ok (⟨heap,old⟩ : Memory σ)
        else Except.error RuntimeTerm.MemoryError.illFormedHeap
      else Except.error RuntimeTerm.MemoryError.illFormedHeap)).map
        (fun restored => {restored with trail := moved}) := by
  by_cases well : Heap.checkWellFormed heap = true
  · by_cases shape : Heap.checkWellShaped heap = true <;> simp [well,shape,Except.map]
  · simp [well,Except.map]

/-- The actual protected restore sees the same final cells and the
same shape and reference checks. The compacted result retains the
corresponding chronological prefix, not the old numeric trail mark. -/
theorem restore_compacted_boundary (heap : Heap σ) (intervals : List (List (TrailEntry σ)))
    (boundary height floor : Nat) (later : List (TrailEntry σ))
    (inside : max height floor ≤ heap.size)
    (legal : ∀ entry ∈ (intervals.drop boundary).flatten ++ later, entry.address < heap.size) :
    (withHistory heap (compactIntervals intervals).flatten later).restorePreserving floor
      (checkpointAt (compactIntervals intervals) boundary height) =
    ((withHistory heap intervals.flatten later).restorePreserving floor (checkpointAt intervals boundary height)).map
      (fun restored => {restored with trail := ((compactIntervals intervals).take boundary).flatten.toArray}) := by
  obtain ⟨cells, _, originalRun, compactedRun⟩ := unwind_compacted_boundary heap intervals boundary later legal
  simp only [Memory.restorePreserving, Memory.restore, checkpointAt,
    ite_eq_left (show max height floor ≤ (withHistory heap intervals.flatten later).heap.size from inside),
    ite_eq_left (show max height floor ≤ (withHistory heap (compactIntervals intervals).flatten later).heap.size from inside),
    originalRun, compactedRun]
  exact checked_result_remaps_trail (cells.extract 0 (max height floor)) _ _

/-- Merge only the suffix whose interior marks no longer have clients.
The boundary at the beginning of that suffix is still live. -/
def mergeAfter (intervals : List (List (TrailEntry σ))) (survivor : Nat) : List (List (TrailEntry σ)) :=
  intervals.take survivor ++ [(intervals.drop survivor).flatten]

theorem merge_flatten (intervals : List (List (TrailEntry σ))) (survivor : Nat) :
    (mergeAfter intervals survivor).flatten = intervals.flatten := by
  simp only [mergeAfter, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [← List.flatten_append, List.take_append_drop]

theorem merge_keeps_prefix (intervals : List (List (TrailEntry σ))) {survivor boundary : Nat}
    (live : boundary ≤ survivor) (within : survivor ≤ intervals.length) :
    (mergeAfter intervals survivor).take boundary = intervals.take boundary := by
  have below : boundary ≤ (intervals.take survivor).length := by simpa [Nat.min_eq_left within] using live
  rw [mergeAfter, List.take_append_of_le_length below, List.take_take]
  simp [Nat.min_eq_left live]

theorem remap_checkpoint_after_merge (intervals : List (List (TrailEntry σ))) (height : Nat)
    {survivor boundary : Nat} (live : boundary ≤ survivor) (within : survivor ≤ intervals.length) :
    remapCheckpoint (mergeAfter intervals survivor) (checkpointAt intervals boundary height) =
      some (checkpointAt (compactIntervals (mergeAfter intervals survivor)) boundary height) := by
  have same : checkpointAt (mergeAfter intervals survivor) boundary height = checkpointAt intervals boundary height := by
    simp only [checkpointAt,boundaryMark,merge_keeps_prefix intervals live within]
  rw [← same, remap_checkpoint_at_boundary]

/-- Coalescing after a cut may cross the erased choice boundaries, but
every surviving boundary, including an outer cleanup boundary, keeps
source retry exact at its remapped position. Address filtering is a
separate license; here no protected heap floor is assumed stable. -/
theorem restore_after_merging_and_compacting (heap : Heap σ) (intervals : List (List (TrailEntry σ)))
    (survivor boundary height floor : Nat) (later : List (TrailEntry σ))
    (live : boundary ≤ survivor) (within : survivor ≤ intervals.length)
    (inside : max height floor ≤ heap.size)
    (legal : ∀ entry ∈ intervals.flatten ++ later, entry.address < heap.size) :
    let compacted := compactIntervals (mergeAfter intervals survivor)
    (withHistory heap compacted.flatten later).restorePreserving floor (checkpointAt compacted boundary height) =
      ((withHistory heap intervals.flatten later).restorePreserving floor
        (checkpointAt intervals boundary height)).map
        (fun restored => {restored with trail := (compacted.take boundary).flatten.toArray}) := by
  have oldPrefix := merge_keeps_prefix intervals live within
  have oldMark : checkpointAt (mergeAfter intervals survivor) boundary height =
      checkpointAt intervals boundary height := by
    simp only [checkpointAt, boundaryMark, oldPrefix]
  have suffixLegal : ∀ entry ∈ ((mergeAfter intervals survivor).drop boundary).flatten ++ later,
      entry.address < heap.size := by
    intro entry present
    rcases List.mem_append.mp present with inSuffix | extra
    · obtain ⟨interval,member,inInterval⟩ := List.mem_flatten.mp inSuffix
      have all : entry ∈ (mergeAfter intervals survivor).flatten :=
        List.mem_flatten.mpr ⟨interval, List.mem_of_mem_drop member, inInterval⟩
      rw [merge_flatten] at all
      exact legal entry (List.mem_append_left _ all)
    · exact legal entry (List.mem_append_right _ extra)
  have restores := restore_compacted_boundary heap (mergeAfter intervals survivor) boundary height floor later
    inside suffixLegal
  exact restores.trans (by rw [merge_flatten, oldMark])

#print axioms compact_sublist
#print axioms compact_interval_keeps_addresses
#print axioms compact_intervals_keep_addresses
#print axioms compacted_interval_bound
#print axioms compacted_intervals_bound
#print axioms later_writes_have_their_own_history_bound
#print axioms unwind_history
#print axioms unwind_at_split
#print axioms remap_mark_at_boundary
#print axioms remap_mark_has_boundary
#print axioms remap_checkpoint_at_boundary
#print axioms unwind_at_boundary
#print axioms protects_heap_prefix_after_compaction
#print axioms compactIntervals_member
#print axioms unwind_compacted_boundary
#print axioms restore_compacted_boundary
#print axioms merge_keeps_prefix
#print axioms remap_checkpoint_after_merge
#print axioms restore_after_merging_and_compacting

end Mettapedia.Logic.LP.RuntimeTrailCompaction
