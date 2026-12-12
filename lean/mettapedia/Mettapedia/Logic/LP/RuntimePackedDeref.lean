module

public import Mettapedia.Logic.LP.RuntimeCheckpointPacking
public import Mathlib.Logic.Relation

/-!
# Dereferencing a packed source heap

The source fuel is the number of allocated cells plus one. Packing
changes this number, so equality at a fixed fuel alone does not prove
equality of the public dereference. A retained variable path without
repetition fits in the retained heap, even if the data graph has a
cycle through a compound term.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.RuntimePackedDeref

open Mettapedia.Machines.CellHeapPacking
open RuntimeTerm (Heap Cell DerefResult MemoryError)
open RuntimeCellRelocation (relocate)
open RuntimeMemoryPacking (packHeap packHeap_size packHeap_read)
open RuntimeCheckpointPacking (ReachedEdges)

variable {σ : LPSignature.{0,0,0,0}}

def moveError (move : Nat → Nat) : MemoryError → MemoryError
  | .invalidAddress address => .invalidAddress (move address)
  | .danglingReference address => .danglingReference (move address)
  | .variableReferenceCycle address => .variableReferenceCycle (move address)
  | .invalidTrailMark mark current => .invalidTrailMark mark current
  | .invalidHeapMark mark current => .invalidHeapMark (move mark) (move current)
  | .corruptTrailAddress address => .corruptTrailAddress (move address)
  | .illShapedCell => .illShapedCell
  | .illFormedHeap => .illFormedHeap

def moveRead (move : Nat → Nat) : Except MemoryError DerefResult → Except MemoryError DerefResult
  | .ok (.root address) => .ok (.root (move address))
  | .ok (.variableCycle address) => .ok (.variableCycle (move address))
  | .error error => .error (moveError move error)

def VariableEdge (heap : Heap σ) (source target : Nat) : Prop :=
  ∃ name, heap[source]? = some (.var name (some target))

def NoVariableCycles (heap : Heap σ) : Prop :=
  ∀ slot, ¬ Relation.TransGen (VariableEdge heap) slot slot

def TerminalCell (cell : Cell σ) : Prop :=
  ∀ name target, cell ≠ .var name (some target)

private theorem packed_miss {retained : Finset Nat} {heap : Heap σ} {slot : Nat} (source : heap[slot]? = none) :
    (packHeap retained heap)[rank retained slot]? = none := by
  apply Array.getElem?_eq_none_iff.mpr
  rw [packHeap_size]
  exact rank_mono retained (Array.getElem?_eq_none_iff.mp source)

/-- With the same explicit budget, packed lookup even transports the
particular corrupt-link or exhaustion address. -/
theorem packed_derefLoop {retained : Finset Nat} {heap : Heap σ}
    (closed : ReachedEdges retained heap) (fuel : Nat) {slot : Nat} (kept : slot ∈ retained) :
    (packHeap retained heap).derefLoop fuel (rank retained slot) =
      moveRead (rank retained) (heap.derefLoop fuel slot) := by
  induction fuel generalizing slot with
  | zero => rfl
  | succ fuel ih =>
    cases stored : heap[slot]? with
    | none => simp only [Heap.derefLoop,stored,packed_miss stored,moveRead,moveError]
    | some cell =>
      have moved := packHeap_read kept stored
      cases cell with
      | const _ => simp only [Heap.derefLoop,stored,moved,relocate,moveRead]
      | app _ _ => simp only [Heap.derefLoop,stored,moved,relocate,moveRead]
      | var name link =>
        cases link with
        | none => simp only [Heap.derefLoop,stored,moved,relocate,Option.map_none,moveRead]
        | some target =>
          simp only [Heap.derefLoop,stored,moved,relocate,Option.map_some]
          exact ih (closed slot kept (.var name (some target)) stored target (by simp [RuntimeTerm.Cell.references]))

theorem retained_alias_path {retained : Finset Nat} {heap : Heap σ}
    (closed : ReachedEdges retained heap) (allocated : ∀ slot ∈ retained, slot < heap.size)
    {start finish : Nat} (entry : start ∈ retained)
    (path : Relation.ReflTransGen (VariableEdge heap) start finish) :
    finish ∈ retained ∧ finish < heap.size := by
  induction path with
  | refl => exact ⟨entry,allocated _ entry⟩
  | @tail source target _ edge earlier =>
    obtain ⟨name,stored⟩ := edge
    have kept := closed _ earlier.1 _ stored target (by simp [RuntimeTerm.Cell.references])
    exact ⟨kept,allocated _ kept⟩

private theorem bounded_root (heap : Heap σ) (acyclic : NoVariableCycles heap) (fuel : Nat)
    (remaining : Finset Nat) (start : Nat) (enough : remaining.card < fuel)
    (covers : ∀ address, Relation.ReflTransGen (VariableEdge heap) start address →
      address ∈ remaining ∧ address < heap.size) :
    ∃ root ∈ remaining, ∃ cell,
      heap[root]? = some cell ∧ TerminalCell cell ∧ heap.derefLoop fuel start = .ok (.root root) := by
  induction fuel generalizing start remaining with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨kept,live⟩ := covers start .refl
    let cell := heap[start]'live
    have read : heap[start]? = some cell := Array.getElem?_eq_getElem live
    cases shape : cell with
    | const symbol =>
      rw [shape] at read
      refine ⟨start,kept,_,read,?_,?_⟩
      · intro _ _ impossible; cases impossible
      · simp only [Heap.derefLoop,read]
    | app symbol args =>
      rw [shape] at read
      refine ⟨start,kept,_,read,?_,?_⟩
      · intro _ _ impossible; cases impossible
      · simp only [Heap.derefLoop,read]
    | var name link =>
      cases link with
      | none =>
        rw [shape] at read
        refine ⟨start,kept,_,read,?_,?_⟩
        · intro _ _ impossible; cases impossible
        · simp only [Heap.derefLoop,read]
      | some target =>
        rw [shape] at read
        have step : VariableEdge heap start target := ⟨name,read⟩
        have smaller : (remaining.erase start).card < fuel := by
          have erased := Finset.card_erase_lt_of_mem kept
          omega
        have admissible (address : Nat) (path : Relation.ReflTransGen (VariableEdge heap) target address) :
            address ∈ remaining.erase start ∧ address < heap.size := by
          obtain ⟨present,valid⟩ := covers address (path.head step)
          have separate : address ≠ start := by
            intro loop
            subst address
            exact acyclic start (Relation.TransGen.head' step path)
          exact ⟨Finset.mem_erase.mpr ⟨separate,present⟩,valid⟩
        obtain ⟨root,present,value,stored,terminal,result⟩ := ih (remaining.erase start) target smaller admissible
        exact ⟨root,(Finset.mem_erase.mp present).2,value,stored,terminal,
          by simp only [Heap.derefLoop,read,result]⟩

private theorem root_independent {heap : Heap σ} {first second start left right : Nat}
    (one : heap.derefLoop first start = .ok (.root left)) (two : heap.derefLoop second start = .ok (.root right)) :
    left = right := by
  induction first generalizing second start with
  | zero => cases one
  | succ first ih =>
    cases second with
    | zero => cases two
    | succ second =>
      cases seen : heap[start]? with
      | none => simp [Heap.derefLoop,seen] at one
      | some cell =>
        cases cell with
        | const _ => simp [Heap.derefLoop,seen] at one two; exact one.symm.trans two
        | app _ _ => simp [Heap.derefLoop,seen] at one two; exact one.symm.trans two
        | var name link =>
          cases link with
          | none => simp [Heap.derefLoop,seen] at one two; exact one.symm.trans two
          | some target =>
            apply ih (second := second) (start := target)
            · simpa only [Heap.derefLoop,seen] using one
            · simpa only [Heap.derefLoop,seen] using two

theorem packHeap_full_width {retained : Finset Nat} {heap : Heap σ}
    (allocated : ∀ slot ∈ retained, slot < heap.size) : (packHeap retained heap).size = retained.card := by
  rw [packHeap_size,rank,(Finset.filter_eq_self.mpr allocated)]

/-- Both public dereferences use their own heap-sized budget. Under the
variable-link invariant they stop at the same logical root. The
terminal witness may be a compound with a cyclic child graph. -/
theorem packed_deref_roots {retained : Finset Nat} {heap : Heap σ} {start : Nat}
    (closed : ReachedEdges retained heap) (allocated : ∀ slot ∈ retained, slot < heap.size)
    (acyclic : NoVariableCycles heap) (entry : start ∈ retained) :
    ∃ root ∈ retained, ∃ cell, heap[root]? = some cell ∧ TerminalCell cell ∧
      heap.deref start = .ok (.root root) ∧
      (packHeap retained heap).deref (rank retained start) = .ok (.root (rank retained root)) := by
  have count : retained.card ≤ heap.size :=
    (Finset.card_le_card (show retained ⊆ Finset.range heap.size from
      fun slot kept => Finset.mem_range.mpr (allocated slot kept))).trans_eq (Finset.card_range _)
  have cover := fun address path => retained_alias_path closed allocated entry (finish := address) path
  obtain ⟨root,kept,cell,stored,terminal,source⟩ :=
    bounded_root heap acyclic (heap.size + 1) retained start (by omega) cover
  obtain ⟨same,_,_,_,_,short⟩ :=
    bounded_root heap acyclic (retained.card + 1) retained start (Nat.lt_succ_self _) cover
  have sameRoot := root_independent short source
  subst same
  have mapped := packed_derefLoop closed (retained.card + 1) entry
  rw [short] at mapped
  exact ⟨root,kept,cell,stored,terminal,source,
    by simpa only [Heap.deref,packHeap_full_width allocated,moveRead] using mapped⟩

#print axioms packed_derefLoop
#print axioms retained_alias_path
#print axioms packHeap_full_width
#print axioms packed_deref_roots

end Mettapedia.Logic.LP.RuntimePackedDeref
