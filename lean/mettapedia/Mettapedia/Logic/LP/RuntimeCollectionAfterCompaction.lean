module

public import Mettapedia.Logic.LP.RuntimeCheckpointCollection
public import Mettapedia.Logic.LP.RuntimeTrailCompaction

/-!
# Collection after normalizing the source trail

The collector roots the history that survived interval-local
coalescing. The trail position of a saved retry comes from the
history transformation; its heap mark and persistent floor come
from the separate address forwarding map.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.RuntimeCollectionAfterCompaction

open Mettapedia.Machines
open CellHeapCollection (Mode TermNode ReferencesLive collect)
open CellHeapReachability (Generations Roots)
open CellHeapPacking (rank)
open RuntimeTerm (Heap Memory TrailEntry)
open RuntimeProtectedUndo (withHistory)
open RuntimeTrailCompaction (compactIntervals checkpointAt remapCheckpoint remap_checkpoint_at_boundary
  restore_compacted_boundary)
open RuntimeMemoryPacking (packMemory packCheckpoint)
open RuntimeCellRelocation (Label cells compactIdentities readWithIdentities)
open RuntimeCheckpointCollection (undoRoots protectUndo collection_fits_retry collected_source_memory_read)
open RuntimeCheckpointPacking (pack_restore_preserving)

variable {σ : LPSignature.{0,0,0,0}}

/-- Either collector sees only the retained records. Given live references
and retained root support, the same source retry restores the old payloads
at their forwarded addresses, with the new chronological prefix. -/
theorem restore_after_compacting_and_collecting
    (mode : Mode) (heap : Heap σ) (intervals : List (List (TrailEntry σ)))
    (boundary height floor : Nat) (later : List (TrailEntry σ))
    (state : Generations (TermNode (Label σ))) (roots : Roots)
    (represented : state.machine.heap = cells heap)
    (barrier : state.valid TermNode.children) (edgesLive : ReferencesLive state.machine.heap)
    (historyLive : ∀ address ∈ undoRoots (withHistory heap (compactIntervals intervals).flatten later), address < heap.size)
    (inside : max height floor ≤ heap.size)
    (legal : ∀ entry ∈ (intervals.drop boundary).flatten ++ later, entry.address < heap.size)
    (recovered : Memory σ)
    (sourceRestore : (withHistory heap intervals.flatten later).restorePreserving floor
      (checkpointAt intervals boundary height) = .ok recovered) :
    let compacted := compactIntervals intervals
    let normalized := withHistory heap compacted.flatten later
    let result := collect mode state (protectUndo normalized roots)
    let mark := checkpointAt compacted boundary height
    let moved := packMemory result.retained normalized
    let restored := {recovered with trail := (compacted.take boundary).flatten.toArray}
    remapCheckpoint intervals (checkpointAt intervals boundary height) = some mark ∧
    (∀ address, moved.heap[address]? =
      readWithIdentities result.state.machine.heap (compactIdentities heap result.retained) address) ∧
    moved.restorePreserving (rank result.retained floor) (packCheckpoint result.retained mark) =
      .ok (packMemory result.retained restored) := by
  let compacted := compactIntervals intervals
  let normalized := withHistory heap compacted.flatten later
  have restored : normalized.restorePreserving floor (checkpointAt compacted boundary height) =
      .ok {recovered with trail := (compacted.take boundary).flatten.toArray} := by
    have planned := restore_compacted_boundary heap intervals boundary height floor later inside legal
    rw [sourceRestore] at planned
    exact planned
  refine ⟨remap_checkpoint_at_boundary intervals boundary height,
    collected_source_memory_read mode normalized state (protectUndo normalized roots) represented, ?_⟩
  exact pack_restore_preserving
    (collection_fits_retry mode normalized state roots represented barrier edgesLive historyLive) restored

#print axioms restore_after_compacting_and_collecting

end Mettapedia.Logic.LP.RuntimeCollectionAfterCompaction
