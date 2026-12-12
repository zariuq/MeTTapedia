module

public import Mettapedia.Logic.LP.RuntimeCellRelocation
public import Mettapedia.Logic.LP.RuntimeRetainedCheckpoint

/-!
# Packing live and saved logic-programming memories

Fix the survivor set of the live heap. A saved heap uses the subset
below its frontier, but links, restore addresses and marks all use the
same rank map. The chronological source trail is transported without
coalescing or filtering it. These laws apply before normalizing the
source trail into intervals that omit writes outside a saved prefix.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.RuntimeMemoryPacking

open Mettapedia.Machines.CellHeapPacking
open RuntimeTerm (Heap Memory Cell TrailEntry)
open RuntimeCellRelocation (relocate)

variable {σ : LPSignature.{0,0,0,0}}

def retainedBelow (retained : Finset Nat) (frontier : Nat) : Finset Nat :=
  retained.filter (· < frontier)

theorem rank_prefix (retained : Finset Nat) {frontier slot : Nat} (before : slot ≤ frontier) :
    rank (retainedBelow retained frontier) slot = rank retained slot := by
  unfold rank
  congr 1
  ext address
  simp only [retainedBelow,Finset.mem_filter]
  exact ⟨fun ⟨⟨kept,_⟩,lower⟩ => ⟨kept,lower⟩,
    fun ⟨kept,lower⟩ => ⟨⟨kept,lower.trans_le before⟩,lower⟩⟩

theorem rank_max (retained : Finset Nat) (first second : Nat) :
    rank retained (max first second) = max (rank retained first) (rank retained second) := by
  rcases Nat.le_total first second with ordered | ordered
  · rw [max_eq_right ordered,max_eq_right (rank_mono retained ordered)]
  · rw [max_eq_left ordered,max_eq_left (rank_mono retained ordered)]

/-- Materialize the source prefix as an array of the actually retained
cells. Even when a saved prefix is shorter than the live heap, every
payload uses the live heap's forwarding map. -/
def packHeap (retained : Finset Nat) (heap : Heap σ) : Heap σ :=
  Array.ofFn fun address : Fin (retainedBelow retained heap.size).card =>
    let source := originalAddress (retainedBelow retained heap.size) address
    let live := (Finset.mem_filter.mp (original_kept _ address)).2
    relocate (rank retained) (heap[source]'live)

@[simp] theorem packHeap_size (retained : Finset Nat) (heap : Heap σ) :
    (packHeap retained heap).size = rank retained heap.size := by
  simp [packHeap,retainedBelow,rank]

theorem packed_address_source (retained : Finset Nat) (heap : Heap σ) {dense : Nat}
    (live : dense < (packHeap retained heap).size) :
    ∃ source ∈ retained, source < heap.size ∧ rank retained source = dense := by
  let address : Fin (retainedBelow retained heap.size).card :=
    ⟨dense,by simpa only [packHeap_size,rank,retainedBelow] using live⟩
  let source := originalAddress (retainedBelow retained heap.size) address
  obtain ⟨kept,before⟩ := Finset.mem_filter.mp (original_kept _ address)
  refine ⟨source,kept,before,?_⟩
  rw [← rank_prefix retained before.le]
  exact rank_original_address _ address

theorem packHeap_read {retained : Finset Nat} {heap : Heap σ} {slot : Nat} {cell : Cell σ}
    (kept : slot ∈ retained) (stored : heap[slot]? = some cell) :
    (packHeap retained heap)[rank retained slot]? = some (relocate (rank retained) cell) := by
  obtain ⟨before,entry⟩ := Array.getElem?_eq_some_iff.mp stored
  have inPrefix : slot ∈ retainedBelow retained heap.size := Finset.mem_filter.mpr ⟨kept,before⟩
  obtain ⟨address,original⟩ := original_address_exists inPrefix
  have ranked : rank retained slot = address.val := by
    rw [← rank_prefix retained before.le,← original,rank_original_address]
  have live : address.val < (packHeap retained heap).size := by
    simpa only [packHeap_size,rank,retainedBelow] using address.isLt
  rw [ranked,Array.getElem?_eq_getElem live]
  simp [packHeap,original,entry]

theorem packHeap_extract (retained : Finset Nat) (heap : Heap σ) {mark : Nat} (inHeap : mark ≤ heap.size) :
    (packHeap retained heap).extract 0 (rank retained mark) = packHeap retained (heap.extract 0 mark) := by
  have sizePrefix : (heap.extract 0 mark).size = mark := by simp [Array.size_extract,min_eq_left inHeap]
  have rankInHeap := rank_mono retained inHeap
  have sizeLeft : ((packHeap retained heap).extract 0 (rank retained mark)).size = rank retained mark := by
    simp [Array.size_extract,min_eq_left rankInHeap]
  apply Array.ext_getElem?
  intro dense
  by_cases valid : dense < rank retained mark
  · obtain ⟨source,kept,live,atRank⟩ := packed_address_source retained (heap.extract 0 mark)
      (show dense < (packHeap retained (heap.extract 0 mark)).size from by simpa only [packHeap_size,sizePrefix] using valid)
    have earlier : source < mark := by simpa only [sizePrefix] using live
    have original : heap[source]? = some (heap[source]'(earlier.trans_le inHeap)) := Array.getElem?_eq_getElem _
    have extracted : (heap.extract 0 mark)[source]? = some (heap[source]'(earlier.trans_le inHeap)) := by
      simpa only [Nat.zero_add] using Array.getElem?_extract_of_lt (as := heap) (i := 0) (j := mark) (k := source)
        (by simpa [min_eq_left inHeap] using earlier)
    have packedIndex : dense < (packHeap retained heap).size := by
      rw [packHeap_size]
      exact valid.trans_le rankInHeap
    have head :
        ((packHeap retained heap).extract 0 (rank retained mark))[dense]? = (packHeap retained heap)[dense]? := by
      rw [Array.getElem?_eq_getElem packedIndex]
      simpa only [Nat.zero_add] using Array.getElem?_extract_of_lt
        (as := packHeap retained heap) (i := 0) (j := rank retained mark) (k := dense)
        (by simpa [min_eq_left rankInHeap] using valid)
    rw [head,← atRank,packHeap_read kept original,packHeap_read kept extracted]
  · rw [Array.getElem?_eq_none_iff.mpr (by simpa only [sizeLeft] using Nat.le_of_not_gt valid),
      Array.getElem?_eq_none_iff.mpr (by simpa only [packHeap_size,sizePrefix] using Nat.le_of_not_gt valid)]

theorem packHeap_set (retained : Finset Nat) (heap : Heap σ) {slot : Nat}
    (live : slot < heap.size) (kept : slot ∈ retained) (cell : Cell σ) :
    packHeap retained (heap.set slot cell live) =
      (packHeap retained heap).set (rank retained slot) (relocate (rank retained) cell)
        (by simpa only [packHeap_size] using retained_rank_lt_of_lt kept live) := by
  have rankLive : rank retained slot < (packHeap retained heap).size := by
    simpa only [packHeap_size] using retained_rank_lt_of_lt kept live
  apply Array.ext_getElem?
  intro dense
  by_cases valid : dense < (packHeap retained heap).size
  · obtain ⟨source,member,before,ranked⟩ := packed_address_source retained heap valid
    rw [← ranked]
    by_cases same : source = slot
    · subst source
      rw [packHeap_read kept (Array.getElem?_set_self live),Array.getElem?_set_self rankLive]
    · have distinct : rank retained slot ≠ rank retained source :=
        fun equal => same (ranks_injective_on_retained kept member equal).symm
      have original : heap[source]? = some heap[source] := Array.getElem?_eq_getElem before
      have updated : (heap.set slot cell live)[source]? = some heap[source] := by
        rw [Array.getElem?_set_ne live (Ne.symm same),original]
      rw [packHeap_read member updated,Array.getElem?_set_ne rankLive distinct,packHeap_read member original]
  · have outside := Nat.le_of_not_gt valid
    rw [Array.getElem?_eq_none_iff.mpr (by simpa only [packHeap_size,Array.size_set] using outside),
      Array.getElem?_eq_none_iff.mpr (by simpa only [Array.size_set] using outside)]

def packEntry (retained : Finset Nat) (entry : TrailEntry σ) : TrailEntry σ :=
  ⟨rank retained entry.address,relocate (rank retained) entry.previous⟩

def packMemory (retained : Finset Nat) (memory : Memory σ) : Memory σ :=
  ⟨packHeap retained memory.heap,memory.trail.map (packEntry retained)⟩

def packCheckpoint (retained : Finset Nat) (mark : Memory.Checkpoint) : Memory.Checkpoint :=
  ⟨rank retained mark.heapSize,mark.trailSize⟩

theorem packMemory_checkpoint (retained : Finset Nat) (memory : Memory σ) :
    (packMemory retained memory).checkpoint = packCheckpoint retained memory.checkpoint := by
  simp [packMemory,Memory.checkpoint,packCheckpoint]

theorem packed_extends {saved restored : Memory σ} (retained : Finset Nat)
    (prefixOf : RuntimeRetainedCheckpoint.Extends saved restored) :
    RuntimeRetainedCheckpoint.Extends (packMemory retained saved) (packMemory retained restored) := by
  constructor
  · change (packHeap retained restored.heap).extract 0 (packHeap retained saved.heap).size =
      packHeap retained saved.heap
    rw [packHeap_size,packHeap_extract retained restored.heap prefixOf.size_le,prefixOf.heap]
  · change restored.trail.map (packEntry retained) = saved.trail.map (packEntry retained)
    rw [prefixOf.trail]

#print axioms rank_prefix
#print axioms rank_max
#print axioms packed_address_source
#print axioms packHeap_read
#print axioms packHeap_extract
#print axioms packHeap_set
#print axioms packMemory_checkpoint
#print axioms packed_extends

end Mettapedia.Logic.LP.RuntimeMemoryPacking
