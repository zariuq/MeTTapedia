module

public import Mettapedia.Logic.LP.RuntimePackedDeref
public import Mettapedia.Logic.LP.RuntimeUnification

/-!
# Packing the source unifier's state and local memory operations

Pending and visited pairs are ordered lists of addresses. The unifier's
rollback mark counts chronological trail records, not heap cells. Moving
the heap with the whole trail must leave this mark unchanged.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.RuntimeUnifierPacking

open Mettapedia.Machines.CellHeapPacking
open RuntimeTerm (Memory Addr)
open RuntimeUnification
open RuntimeCellRelocation (relocate)
open RuntimeMemoryPacking (packMemory packEntry packHeap_size packHeap_read packHeap_set)
open RuntimePackedDeref (moveError)
open RuntimeCheckpointPacking (Fits pack_unwind_loop)

variable {σ : LPSignature.{0,0,0,0}}

def moveReason (move : Nat → Nat) : RollbackReason → RollbackReason
  | .unificationFailure => .unificationFailure
  | .runtimeError reason => .runtimeError (moveError move reason)

def movePhase (move : Nat → Nat) : Phase → Phase
  | .compare => .compare
  | .rollback reason => .rollback (moveReason move reason)

def movePair (move : Nat → Nat) (pair : Nat × Nat) : Nat × Nat :=
  (move pair.1,move pair.2)

def packPairs (retained : Finset Nat) (pairs : List (Nat × Nat)) : List (Nat × Nat) :=
  pairs.map (movePair (rank retained))

def PairSupport (retained : Finset Nat) (pairs : List (Nat × Nat)) : Prop :=
  ∀ pair ∈ pairs, pair.1 ∈ retained ∧ pair.2 ∈ retained

def packConfig (retained : Finset Nat) (active : Configuration σ) : Configuration σ :=
  {active with
    memory := packMemory retained active.memory
    agenda := packPairs retained active.agenda
    visited := packPairs retained active.visited
    phase := movePhase (rank retained) active.phase}

def packMachine (retained : Finset Nat) : Machine σ → Machine σ
  | .running active => .running (packConfig retained active)
  | .terminal (.success memory) => .terminal (.success (packMemory retained memory))
  | .terminal (.failure memory) => .terminal (.failure (packMemory retained memory))
  | .terminal (.runtimeError reason memory) =>
    .terminal (.runtimeError (moveError (rank retained) reason) (packMemory retained memory))

theorem pack_begin_rollback (retained : Finset Nat) (active : Configuration σ) (reason : RollbackReason) :
    packMachine retained (beginRollback active reason) =
      beginRollback (packConfig retained active) (moveReason (rank retained) reason) := rfl

theorem pack_rollback_terminal (retained : Finset Nat) (memory : Memory σ) (reason : RollbackReason) :
    packMachine retained (rollbackTerminal reason memory) =
      rollbackTerminal (moveReason (rank retained) reason) (packMemory retained memory) := by
  cases reason <;> rfl

theorem write_live_link_layout (memory : Memory σ) (slot : Addr) (name : σ.vars) (target : Addr)
    (live : slot < memory.heap.size) (targetLive : target < memory.heap.size) :
    memory.write slot (.var name (some target)) =
      .ok ⟨memory.heap.set slot (.var name (some target)) live,memory.trail.push ⟨slot,memory.heap[slot]⟩⟩ := by
  simp [Memory.write,live,targetLive,RuntimeTerm.Cell.checkShape,RuntimeTerm.Cell.references]

theorem pack_write_link (retained : Finset Nat) (memory : Memory σ) (slot : Addr) (name : σ.vars) (target : Addr)
    (keepsSlot : slot ∈ retained) (keepsTarget : target ∈ retained)
    (live : slot < memory.heap.size) (targetLive : target < memory.heap.size) :
    (packMemory retained memory).write (rank retained slot) (.var name (some (rank retained target))) =
      (memory.write slot (.var name (some target))).map (packMemory retained) := by
  have slotMoved : rank retained slot < (packMemory retained memory).heap.size := by
    simpa only [packMemory,packHeap_size] using retained_rank_lt_of_lt keepsSlot live
  have targetMoved : rank retained target < (packMemory retained memory).heap.size := by
    simpa only [packMemory,packHeap_size] using retained_rank_lt_of_lt keepsTarget targetLive
  have sourceRead : memory.heap[slot]? = some memory.heap[slot] := Array.getElem?_eq_getElem live
  have keptRead := packHeap_read keepsSlot sourceRead
  change (packMemory retained memory).heap[rank retained slot]? =
    some (relocate (rank retained) memory.heap[slot]) at keptRead
  rw [Array.getElem?_eq_getElem slotMoved] at keptRead
  have previous := Option.some.inj keptRead
  change (RuntimeMemoryPacking.packHeap retained memory.heap)[rank retained slot] =
    relocate (rank retained) memory.heap[slot] at previous
  rw [write_live_link_layout _ _ _ _ slotMoved targetMoved,write_live_link_layout _ _ _ _ live targetLive]
  simp only [Except.map,packMemory,packHeap_set retained memory.heap live keepsSlot,Array.map_push,
    packEntry,relocate,Option.map_some]
  exact congrArg (fun payload =>
    (.ok ⟨(packMemory retained memory).heap.set (rank retained slot)
      (.var name (some (rank retained target))) slotMoved,
      (packMemory retained memory).trail.push ⟨rank retained slot,payload⟩⟩ :
      Except RuntimeTerm.MemoryError (Memory σ))) previous

theorem pack_after_binding (retained : Finset Nat) (active : Configuration σ) (rest : List (Nat × Nat))
    (slot : Addr) (name : σ.vars) (target : Addr) (keepsSlot : slot ∈ retained) (keepsTarget : target ∈ retained)
    (live : slot < active.memory.heap.size) (targetLive : target < active.memory.heap.size) :
    afterBinding (packConfig retained active) (packPairs retained rest) (rank retained slot) name (rank retained target) =
      packMachine retained (afterBinding active rest slot name target) := by
  unfold afterBinding
  change (match (packMemory retained active.memory).write (rank retained slot) (.var name (some (rank retained target))) with
    | .ok memory => Machine.running {packConfig retained active with memory,agenda := packPairs retained rest}
    | .error error => beginRollback (packConfig retained active) (.runtimeError error)) = _
  rw [pack_write_link retained active.memory slot name target keepsSlot keepsTarget live targetLive,
    write_live_link_layout _ _ _ _ live targetLive]
  rfl

theorem unwind_once (memory : Memory σ) : Memory.unwindLoop 1 memory = memory.undoLast := by
  unfold Memory.unwindLoop Memory.undoLast
  cases last : memory.trail.back? with
  | none => rfl
  | some entry => split <;> rfl

theorem pack_undo_last (retained : Finset Nat) (memory : Memory σ)
    (fits : Fits retained memory) (allocated : ∀ slot ∈ retained, slot < memory.heap.size) :
    (packMemory retained memory).undoLast = memory.undoLast.map (packMemory retained) := by
  cases last : memory.trail.back? with
  | none =>
    have packed : (packMemory retained memory).trail.back? = none := by simp [packMemory,last]
    simp [Memory.undoLast,last,packed,Except.map]
  | some entry =>
    have member : entry ∈ memory.trail :=
      Array.mem_iff_getElem?.mpr ⟨memory.trail.size - 1,Array.back?_eq_getElem?.symm.trans last⟩
    have live := allocated entry.address (fits.prior entry member).1
    let previous : Memory σ := ⟨memory.heap.set entry.address entry.previous live,memory.trail.pop⟩
    have undoes : memory.undoLast = .ok previous := by simp [Memory.undoLast,last,live,previous]
    have precise := (pack_unwind_loop fits ((unwind_once memory).trans undoes)).1
    rw [unwind_once] at precise
    simpa only [undoes,Except.map] using precise

#print axioms pack_begin_rollback
#print axioms pack_rollback_terminal
#print axioms pack_write_link
#print axioms pack_after_binding
#print axioms pack_undo_last

end Mettapedia.Logic.LP.RuntimeUnifierPacking
