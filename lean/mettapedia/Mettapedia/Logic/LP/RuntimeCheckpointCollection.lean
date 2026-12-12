module

public import Mettapedia.Logic.LP.RuntimeCheckpointPacking

/-!
# Protecting source retry history in a collection

Use every supplied undo address and saved reference as a conservative
root. A caller can first normalize a marked source history under a
separate exactness theorem. Neither form of the trail replaces the
generational barrier, which still covers current old-to-young edges.
The decoded collection enters the same source retry on the
transported checkpoint and floor.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.RuntimeCheckpointCollection

open Mettapedia.Machines
open CellHeapCollection (Mode Collection TermNode ReferencesLive collect)
open CellHeapReachability (Roots Generations graph)
open CellHeapPacking (rank pack)
open RuntimeTerm (Memory Cell TrailEntry)
open RuntimeMemoryPacking
open RuntimeCheckpointPacking (Fits)
open RuntimeCellRelocation (Label cells readWithIdentities compactIdentities relocate)

variable {σ : LPSignature.{0,0,0,0}}

def undoRoots (before : Memory σ) : List Nat :=
  before.trail.toList.flatMap fun entry => entry.address :: entry.previous.references

def protectUndo (before : Memory σ) (roots : Roots) : Roots :=
  {roots with alternatives := roots.alternatives ++ undoRoots before}

theorem undo_address_is_protected {before : Memory σ} {entry : TrailEntry σ} (saved : entry ∈ before.trail) :
    entry.address ∈ undoRoots before :=
  List.mem_flatMap.mpr ⟨entry,by simpa using saved,List.mem_cons_self⟩

theorem undo_payload_is_protected {before : Memory σ} {entry : TrailEntry σ} (saved : entry ∈ before.trail)
    {target : Nat} (referenced : target ∈ entry.previous.references) :
    target ∈ undoRoots before :=
  List.mem_flatMap.mpr ⟨entry,by simpa using saved,List.mem_cons_of_mem _ referenced⟩

theorem collection_fits_retry (mode : Mode) (before : Memory σ)
    (state : Generations (TermNode (Label σ))) (roots : Roots)
    (represents : state.machine.heap = cells before.heap)
    (barrier : state.valid TermNode.children) (edgesLive : ReferencesLive state.machine.heap)
    (historyLive : ∀ slot ∈ undoRoots before, slot < before.heap.size) :
    Fits (collect mode state (protectUndo before roots)).retained before := by
  let protectedRoots := protectUndo before roots
  have closed := mode.closed state protectedRoots barrier edgesLive
  have historyKept (slot : Nat) (part : slot ∈ undoRoots before) :
      slot ∈ mode.retained state protectedRoots := by
    have allocated : slot < state.machine.heap.top := by
      rw [represents]
      exact historyLive slot part
    have root : protectedRoots.all TermNode.children state.machine slot := by
      left
      simp [protectedRoots,protectUndo,Roots.current,part]
    exact mode.reachable_kept state protectedRoots barrier allocated ⟨slot,root,.refl _⟩
  constructor
  · intro slot kept cell stored target reference
    apply closed slot target kept
    have encoded : state.machine.heap.read slot = some (RuntimeCellRelocation.encode cell) := by
      rw [represents,RuntimeCellRelocation.cells_read,stored]
      rfl
    exact ⟨_,encoded,by simpa only [RuntimeCellRelocation.encoded_references] using reference⟩
  · intro entry saved
    exact ⟨historyKept _ (undo_address_is_protected saved),
      fun _ reference => historyKept _ (undo_payload_is_protected saved reference)⟩

theorem collected_source_memory_size (mode : Mode) (before : Memory σ)
    (state : Generations (TermNode (Label σ))) (roots : Roots)
    (represents : state.machine.heap = cells before.heap) :
    let next := collect mode state roots
    (packMemory next.retained before).heap.size = next.state.machine.heap.top := by
  let retained := mode.retained state roots
  change (packHeap retained before.heap).size = retained.card
  rw [packHeap_size,rank]
  congr 1
  apply Finset.filter_eq_self.mpr
  intro slot kept
  have allocated := ((mode.retained_iff state roots slot).mp kept).1
  rw [represents] at allocated
  exact allocated

theorem collected_source_memory_read (mode : Mode) (before : Memory σ)
    (state : Generations (TermNode (Label σ))) (roots : Roots)
    (represents : state.machine.heap = cells before.heap) (dense : Nat) :
    let next := collect mode state roots
    (packMemory next.retained before).heap[dense]? =
      readWithIdentities next.state.machine.heap (compactIdentities before.heap next.retained) dense := by
  let next := collect mode state roots
  let retained := next.retained
  have size : (packHeap retained before.heap).size = next.state.machine.heap.top :=
    collected_source_memory_size mode before state roots represents
  change (packHeap retained before.heap)[dense]? =
    readWithIdentities next.state.machine.heap (compactIdentities before.heap retained) dense
  by_cases live : dense < (packHeap retained before.heap).size
  · obtain ⟨slot,kept,allocated,atRank⟩ := packed_address_source retained before.heap live
    have read : before.heap[slot]? = some before.heap[slot] := Array.getElem?_eq_getElem allocated
    rw [← atRank,packHeap_read kept read]
    change some (relocate (rank retained) before.heap[slot]) =
      readWithIdentities (pack retained TermNode.relocate state.machine.heap) (compactIdentities before.heap retained)
        (rank retained slot)
    rw [represents]
    exact (RuntimeCellRelocation.packed_source_read kept read).symm
  · rw [Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt live)]
    have outside : ¬dense < next.state.machine.heap.top := by rwa [← size]
    simp [readWithIdentities,OrderedCellHeap.Heap.read,outside]

/-- Either collection mode produces a decoded memory that can enter the
same saved source retry. The logical world still supplies the checkpoint;
the child's later heap frontier is not used as the persistent floor. -/
theorem rewind_after_collection [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (mode : Mode) (before saved after : Memory σ) (floor : Nat)
    (state : Generations (TermNode (Label σ))) (roots : Roots)
    (represents : state.machine.heap = cells before.heap)
    (barrier : state.valid TermNode.children) (edgesLive : ReferencesLive state.machine.heap)
    (historyLive : ∀ slot ∈ undoRoots before, slot < before.heap.size)
    (sourceRetry : (RuntimeRetainedCheckpoint.rewindSaved before saved floor).map Subtype.val = .ok after) :
    let next := collect mode state (protectUndo before roots)
    let moved := packMemory next.retained before
    (∀ address, moved.heap[address]? =
      readWithIdentities next.state.machine.heap (compactIdentities before.heap next.retained) address) ∧
    (RuntimeRetainedCheckpoint.rewindSaved moved (packMemory next.retained saved)
      (rank next.retained floor)).map Subtype.val = .ok (packMemory next.retained after) := by
  exact ⟨collected_source_memory_read mode before state _ represents,
    RuntimeCheckpointPacking.pack_rewind_saved
      (collection_fits_retry mode before state roots represents barrier edgesLive historyLive) sourceRetry⟩

#print axioms undo_address_is_protected
#print axioms undo_payload_is_protected
#print axioms collection_fits_retry
#print axioms collected_source_memory_size
#print axioms collected_source_memory_read
#print axioms rewind_after_collection

end Mettapedia.Logic.LP.RuntimeCheckpointCollection
