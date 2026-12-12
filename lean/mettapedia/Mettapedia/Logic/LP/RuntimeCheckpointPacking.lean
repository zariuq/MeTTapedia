module

public import Mettapedia.Logic.LP.RuntimeMemoryPacking

/-!
# Collection commutes with a protected source retry

Undo visits the saved payloads in the original order. Its restore
addresses and every reference in each payload are protected by the
survivor set. The retained floor and both saved frontiers are then
transported together rather than recomputed from the child heap.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.RuntimeCheckpointPacking

open Mettapedia.Machines.CellHeapPacking
open RuntimeTerm (Heap Memory Cell TrailEntry)
open RuntimeCellRelocation (relocate relocated_shape)
open RuntimeMemoryPacking

variable {σ : LPSignature.{0,0,0,0}}

def ReachedEdges (retained : Finset Nat) (heap : Heap σ) : Prop :=
  ∀ slot ∈ retained, ∀ cell, heap[slot]? = some cell → ∀ target ∈ cell.references, target ∈ retained

/-- The current cells and the chronological undo log are two distinct
sources of live references. A saved payload is protected even if a write
has removed its references from the current heap. -/
structure Fits (retained : Finset Nat) (memory : Memory σ) : Prop where
  current : ReachedEdges retained memory.heap
  prior : ∀ entry ∈ memory.trail,
    entry.address ∈ retained ∧ ∀ target ∈ entry.previous.references, target ∈ retained

private theorem references_relocate (move : Nat → Nat) (cell : Cell σ) :
    (relocate move cell).references = cell.references.map move := by
  cases cell with
  | var name link => cases link <;> rfl
  | const => rfl
  | app symbol args => simp [relocate,RuntimeTerm.Cell.references]

private theorem back_member {trail : Array (TrailEntry σ)} {entry : TrailEntry σ}
    (last : trail.back? = some entry) : entry ∈ trail :=
  Array.mem_iff_getElem?.mpr ⟨trail.size - 1,(Array.back?_eq_getElem?.symm.trans last)⟩

private theorem pop_member {trail : Array (TrailEntry σ)} {entry : TrailEntry σ}
    (member : entry ∈ trail.pop) : entry ∈ trail := by
  obtain ⟨i,live,stored⟩ := Array.mem_iff_getElem.mp member
  have earlier : i < trail.size := live.trans_le (by simp)
  exact Array.mem_iff_getElem.mpr ⟨i,earlier,by simpa using stored⟩

private theorem fits_after_undo {retained : Finset Nat} {memory : Memory σ} {entry : TrailEntry σ}
    (fits : Fits retained memory) (stored : entry ∈ memory.trail) (live : entry.address < memory.heap.size) :
    Fits retained ⟨memory.heap.set entry.address entry.previous live,memory.trail.pop⟩ := by
  constructor
  · intro slot kept cell read target reference
    change (memory.heap.set entry.address entry.previous live)[slot]? = some cell at read
    by_cases here : slot = entry.address
    · subst slot
      rw [Array.getElem?_set_self live] at read
      cases read
      exact (fits.prior entry stored).2 target reference
    · rw [Array.getElem?_set_ne live (Ne.symm here)] at read
      exact fits.current slot kept cell read target reference
  · intro written present
    exact fits.prior written (pop_member present)

/-- The actual source undo loop, including repeated writes to one cell,
commutes with relocation. It visits full previous cells, not just an
unbind code, and preserves the certificate for the remaining log. -/
theorem pack_unwind_loop {retained : Finset Nat} {steps : Nat} {before after : Memory σ}
    (fits : Fits retained before) (ran : Memory.unwindLoop steps before = .ok after) :
    Memory.unwindLoop steps (packMemory retained before) = .ok (packMemory retained after) ∧
      Fits retained after := by
  induction steps generalizing before after with
  | zero =>
    change Except.ok before = .ok after at ran
    cases ran
    exact ⟨rfl,fits⟩
  | succ steps ih =>
    cases last : before.trail.back? with
    | none => simp [Memory.unwindLoop,last] at ran
    | some entry =>
      simp only [Memory.unwindLoop,last] at ran
      split at ran
      · rename_i live
        let next : Memory σ := ⟨before.heap.set entry.address entry.previous live,before.trail.pop⟩
        change Memory.unwindLoop steps next = .ok after at ran
        have member := back_member last
        have kept := (fits.prior entry member).1
        obtain ⟨continues,remaining⟩ := ih (fits_after_undo fits member live) ran
        have packedBack : (packMemory retained before).trail.back? = some (packEntry retained entry) := by
          simp only [packMemory,Array.back?_map,last,Option.map_some]
        have packedLive : (packEntry retained entry).address < (packMemory retained before).heap.size := by
          simpa only [packEntry,packMemory,packHeap_size] using retained_rank_lt_of_lt kept live
        have packedNext :
            (⟨(packMemory retained before).heap.set (packEntry retained entry).address
                (packEntry retained entry).previous packedLive,(packMemory retained before).trail.pop⟩ : Memory σ) =
              packMemory retained next := by
          simp only [packMemory,packEntry,next,packHeap_set retained before.heap live kept,Array.map_pop]
        refine ⟨?_,remaining⟩
        simp only [Memory.unwindLoop,packedBack,dite_eq_left packedLive,packedNext]
        exact continues
      · contradiction

theorem pack_unwind_trail {retained : Finset Nat} {mark : Nat} {before after : Memory σ}
    (fits : Fits retained before) (ran : before.unwindTrail mark = .ok after) :
    (packMemory retained before).unwindTrail mark = .ok (packMemory retained after) ∧ Fits retained after := by
  have sizes : (packMemory retained before).trail.size = before.trail.size := by simp [packMemory]
  unfold Memory.unwindTrail at ran ⊢
  rw [sizes]
  split at ran
  · split
    · exact pack_unwind_loop fits ran
    · contradiction
  · contradiction

private theorem prefix_edges {retained : Finset Nat} {heap : Heap σ} {mark : Nat}
    (inHeap : mark ≤ heap.size) (edges : ReachedEdges retained heap) :
    ReachedEdges retained (heap.extract 0 mark) := by
  intro slot kept cell stored target reference
  have earlier := (Array.getElem?_eq_some_iff.mp stored).1
  have live : slot < mark := by simpa [Array.size_extract,min_eq_left inHeap] using earlier
  have atSource : (heap.extract 0 mark)[slot]? = heap[slot]? := by
    rw [Array.getElem?_eq_getElem (live.trans_le inHeap)]
    simpa only [Nat.zero_add] using Array.getElem?_extract_of_lt (as := heap) (i := 0) (j := mark) (k := slot)
      (by simpa [min_eq_left inHeap] using live)
  exact edges slot kept cell (atSource.symm.trans stored) target reference

theorem packed_checks {retained : Finset Nat} {heap : Heap σ}
    (closed : ReachedEdges retained heap) (live : heap.checkWellFormed = true) (shape : heap.checkWellShaped = true) :
    (packHeap retained heap).checkWellFormed = true ∧ (packHeap retained heap).checkWellShaped = true := by
  have original (dense : Nat) (allocated : dense < (packHeap retained heap).size) :
      ∃ addr ∈ retained, ∃ cell, heap[addr]? = some cell ∧ (packHeap retained heap)[dense] = relocate (rank retained) cell := by
    obtain ⟨addr,kept,before,ranked⟩ := packed_address_source retained heap allocated
    have read : heap[addr]? = some heap[addr] := Array.getElem?_eq_getElem before
    have encoded := packHeap_read kept read
    rw [ranked,Array.getElem?_eq_getElem allocated] at encoded
    exact ⟨addr,kept,_,read,Option.some.inj encoded⟩
  constructor <;> apply Array.all_eq_true.mpr <;> intro dense occupied
  · apply List.all_eq_true.mpr
    intro target member
    obtain ⟨addr,kept,cell,read,encoded⟩ := original dense occupied
    rw [encoded,references_relocate] at member
    obtain ⟨old,edge,rfl⟩ := List.mem_map.mp member
    apply decide_eq_true
    rw [packHeap_size]
    exact retained_rank_lt_of_lt (closed addr kept cell read old edge)
      (RuntimeTerm.Heap.wellFormed_of_check live addr cell read old edge)
  · obtain ⟨addr,_,cell,read,encoded⟩ := original dense occupied
    rw [encoded]
    have valid := (relocated_shape (rank retained) cell).mpr
      (RuntimeTerm.Heap.wellShaped_of_check shape addr cell read)
    cases relocated : relocate (rank retained) cell with
    | var name link => rfl
    | const name => rfl
    | app name arguments =>
      exact beq_iff_eq.mpr (by simpa only [relocated,RuntimeTerm.Cell.ShapeCorrect] using valid)

private theorem restore_word {before after : Memory σ} {mark : Memory.Checkpoint} :
    before.restore mark = .ok after ↔
      mark.heapSize ≤ before.heap.size ∧ ∃ unwound, before.unwindTrail mark.trailSize = .ok unwound ∧
        after = ⟨unwound.heap.extract 0 mark.heapSize,unwound.trail⟩ ∧
        after.heap.checkWellFormed = true ∧ after.heap.checkWellShaped = true := by
  constructor
  · intro result
    unfold Memory.restore at result
    split at result
    · rename_i inHeap
      cases undo : before.unwindTrail mark.trailSize with
      | error _ => simp [undo] at result
      | ok unwound =>
        rw [undo] at result
        dsimp only at result
        split at result
        · rename_i live
          split at result
          · rename_i shape
            cases result
            exact ⟨inHeap,unwound,rfl,rfl,live,shape⟩
          · contradiction
        · contradiction
    · contradiction
  · rintro ⟨inHeap,unwound,undo,rfl,live,shape⟩
    simp [Memory.restore,inHeap,undo,live,shape]

theorem pack_restore {retained : Finset Nat} {before after : Memory σ} {mark : Memory.Checkpoint}
    (fits : Fits retained before) (restores : before.restore mark = .ok after) :
    (packMemory retained before).restore (packCheckpoint retained mark) = .ok (packMemory retained after) := by
  obtain ⟨inHeap,unwound,undo,rfl,live,shape⟩ := restore_word.mp restores
  obtain ⟨packedUndo,ready⟩ := pack_unwind_trail fits undo
  have reachedSize : unwound.heap.size = before.heap.size := Memory.unwindTrail_heap_size undo
  have markKept : mark.heapSize ≤ unwound.heap.size := by rwa [reachedSize]
  apply restore_word.mpr
  refine ⟨by simpa only [packMemory,packCheckpoint,packHeap_size] using rank_mono retained inHeap,
    packMemory retained unwound,packedUndo,?_,?_⟩
  · simp only [packMemory,packCheckpoint,packHeap_extract retained unwound.heap markKept]
  · exact packed_checks (prefix_edges markKept ready.current) live shape

theorem pack_restore_preserving {retained : Finset Nat} {before after : Memory σ}
    {floor : Nat} {mark : Memory.Checkpoint}
    (fits : Fits retained before) (restores : before.restorePreserving floor mark = .ok after) :
    (packMemory retained before).restorePreserving (rank retained floor) (packCheckpoint retained mark) =
      .ok (packMemory retained after) := by
  have packed := pack_restore fits restores
  rw [Memory.restorePreserving]
  simpa only [packCheckpoint,rank_max] using packed

theorem pack_rewind_saved [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {retained : Finset Nat} {before saved after : Memory σ} {floor : Nat}
    (fits : Fits retained before)
    (rewinds : (RuntimeRetainedCheckpoint.rewindSaved before saved floor).map Subtype.val = .ok after) :
    (RuntimeRetainedCheckpoint.rewindSaved (packMemory retained before) (packMemory retained saved)
      (rank retained floor)).map Subtype.val = .ok (packMemory retained after) := by
  obtain ⟨restores,extendsSaved⟩ := (RuntimeRetainedCheckpoint.rewindSaved_characterization ..).mp rewinds
  apply (RuntimeRetainedCheckpoint.rewindSaved_characterization ..).mpr
  rw [packMemory_checkpoint]
  exact ⟨pack_restore_preserving fits restores,packed_extends retained extendsSaved⟩

#print axioms pack_unwind_loop
#print axioms pack_unwind_trail
#print axioms packed_checks
#print axioms pack_restore
#print axioms pack_restore_preserving
#print axioms pack_rewind_saved

end Mettapedia.Logic.LP.RuntimeCheckpointPacking
