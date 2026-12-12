module

public import Mettapedia.Machines.CellHeapCollection

/-!
# Detached answers outlive a backtrack

An observer of a published batch owns a finite, independent copy of the
answer's reachable graph. Copy the entire batch together: repeated roots
and references keep their identity within it. This is a snapshot contract;
an observer of future mutations needs a live holder rather than this copy.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CellHeapHeldAnswers

open OrderedCellHeap CellHeapTrail CellHeapReachability CellHeapCollection CellHeapPacking

variable {Label : Type}

structure Holder (Label : Type) where
  cells : List (Cell (TermNode Label))
  published : List Nat

def Holder.heap (holder : Holder Label) : Heap (TermNode Label) :=
  ⟨holder.cells.length, fun slot => (holder.cells[slot]?).getD .free⟩

def Holder.views (holder : Holder Label) (depth : Nat) : List (MovingCollectionHolders.View (CellLabel Label)) :=
  holder.published.map (MovingCollectionHolders.unfold (asGraph holder.heap) depth)

def freeze (heap : Heap (TermNode Label)) (published : List Nat) : Holder Label :=
  ⟨List.ofFn (fun slot : Fin heap.top => heap.cells slot.val), published⟩

theorem freeze_exact (heap : Heap (TermNode Label)) (published : List Nat) (slot : Nat) :
    (freeze heap published).heap.read slot = heap.read slot := by
  by_cases allocated : slot < heap.top
  · simp [freeze, Holder.heap, Heap.read, allocated, List.getElem?_ofFn]
  · simp [freeze, Holder.heap, Heap.read, allocated]

private theorem graph_freeze (heap : Heap (TermNode Label)) (published : List Nat) :
    asGraph (freeze heap published).heap = asGraph heap := by
  funext slot
  simp only [asGraph, freeze_exact]

def answerSource (heap : Heap (TermNode Label)) : Generations (TermNode Label) :=
  ⟨⟨heap, []⟩, 0, ∅⟩

def answerRoots (published : List Nat) : Roots := ⟨[], [], published⟩

/-- A separate namespace and heap for the answer batch, with no allocation
mark from the producing branch in its ownership state. -/
noncomputable def detach (heap : Heap (TermNode Label)) (published : List Nat) : Holder Label :=
  let copy := collect .major (answerSource heap) (answerRoots published)
  freeze copy.state.machine.heap copy.roots.held

theorem detached_view_exact (heap : Heap (TermNode Label)) (published : List Nat)
    (live : ReferencesLive heap) (rootLive : ∀ slot ∈ published, slot < heap.top) (depth : Nat) :
    (detach heap published).views depth = published.map (MovingCollectionHolders.unfold (asGraph heap) depth) := by
  have barrier : (answerSource heap).valid TermNode.children :=
    fun source _ _ old => (Nat.not_lt_zero source old).elim
  have roots : ∀ slot, (answerRoots published).all TermNode.children (answerSource heap).machine slot → slot < heap.top := by
    intro slot present
    change slot ∈ published ∨ slot ∈ [] at present
    exact rootLive slot (present.resolve_right List.not_mem_nil)
  have exactCopy := collect_keeps_held_views .major (answerSource heap) (answerRoots published) barrier live roots depth
  simp only [detach, Holder.views, graph_freeze]
  exact exactCopy

/-- The detached value contains only its reachable source cells, not the
whole producing branch or its undo continuation. -/
theorem detached_cell_count (heap : Heap (TermNode Label)) (published : List Nat) :
    (detach heap published).cells.length = (Mode.major.retained (answerSource heap) (answerRoots published)).card := by
  simp [detach, freeze, collect_frontier]

structure Owned (Label : Type) where
  machine : Machine (TermNode Label)
  holders : List (Holder Label)

noncomputable def Owned.publish (state : Owned Label) (published : List Nat) : Owned Label :=
  ⟨state.machine, detach state.machine.heap published :: state.holders⟩

def Owned.backtrackTo (state : Owned Label) (depth : Nat) : Option (Owned Label) :=
  (state.machine.backtrackTo depth).map fun machine => ⟨machine, state.holders⟩

/-- Backtracking a producing branch neither retains its discarded suffix nor
loses the exact answer readout already published to the outer observer. -/
theorem published_answer_survives_reset (state : Owned Label) (published : List Nat)
    (live : ReferencesLive state.machine.heap) (rootLive : ∀ slot ∈ published, slot < state.machine.heap.top)
    {depth : Nat} {after : Machine (TermNode Label)} (backtrack : state.machine.backtrackTo depth = some after)
    (viewDepth : Nat) :
    ((state.publish published).backtrackTo depth).map (fun next => next.holders.head?.map (·.views viewDepth)) =
      some (some (published.map (MovingCollectionHolders.unfold (asGraph state.machine.heap) viewDepth))) := by
  simp only [Owned.backtrackTo, Owned.publish, backtrack, List.head?_cons, Option.map_some]
  rw [detached_view_exact state.machine.heap published live rootLive viewDepth]

namespace Examples

def producer : Machine (TermNode Nat) :=
  (Machine.mk Heap.empty []).push.allocate.write 0 (.value ⟨7, []⟩)

theorem a_borrowed_address_is_lost_at_reset :
    producer.heap.read 0 = some (.value ⟨7, []⟩) ∧
      (producer.backtrackTo 0).map (fun resumed => resumed.heap.read 0) = some none := ⟨rfl, rfl⟩

theorem the_copied_answer_is_not_lost :
    let state : Owned Nat := ⟨producer, []⟩
    ((state.publish [0]).backtrackTo 0).map (fun next => next.holders.head?.map (·.views 1)) =
      some (some [.node (.compound 7) []]) := by
  let state : Owned Nat := ⟨producer, []⟩
  have dropped : state.machine.backtrackTo 0 = some ⟨restore producer.heap 0 [], []⟩ := rfl
  have live : ReferencesLive producer.heap := by
    intro source target edge
    obtain ⟨cell, found, member⟩ := edge
    have inside := producer.heap.read_bound found
    change source < 1 at inside
    have only : source = 0 := by omega
    subst source
    rw [a_borrowed_address_is_lost_at_reset.1] at found
    obtain rfl := (Option.some.inj found).symm
    exact (List.not_mem_nil member).elim
  have roots : ∀ slot ∈ [0], slot < producer.heap.top := by
    intro slot member
    obtain rfl := List.mem_singleton.mp member
    decide +kernel
  exact published_answer_survives_reset state [0] live roots dropped 1

end Examples

#print axioms freeze_exact
#print axioms detached_view_exact
#print axioms detached_cell_count
#print axioms published_answer_survives_reset
#print axioms Examples.a_borrowed_address_is_lost_at_reset
#print axioms Examples.the_copied_answer_is_not_lost

end Mettapedia.Machines.CellHeapHeldAnswers
