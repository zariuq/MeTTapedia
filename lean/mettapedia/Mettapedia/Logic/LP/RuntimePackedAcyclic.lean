module

public import Mettapedia.Logic.LP.RuntimePackedDeref
public import Mettapedia.Logic.LP.RuntimeTermAcyclic

/-!
# The active-path graph check on a packed source heap

Unlike variable fuel exhaustion, this check names the first repeated
cell of its ordered traversal. Both heap-sized budgets suffice for the
same traversal of retained cells, so that witness is transported too.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.RuntimePackedAcyclic

open Mettapedia.Machines
open Mettapedia.Machines.CellHeapPacking (rank ranks_injective_on_retained)
open RuntimeTerm (Cell Heap)
open RuntimeTermAcyclic
open RuntimeMemoryPacking (packHeap packHeap_read)
open RuntimeCellRelocation (relocate encode encoded_references)
open RuntimePackedDeref (packHeap_full_width)
open RuntimeCheckpointPacking (ReachedEdges)

variable {σ : LPSignature.{0,0,0,0}}

def moveVerdict (move : Nat → Nat) : Verdict → Verdict
  | .clear => .clear
  | .cycle witness => .cycle (move witness)
  | .badAddress address => .badAddress (move address)
  | .depthLimit => .depthLimit

private theorem forwarding_encodes (move : Nat → Nat) (cell : Cell σ) :
    encode (relocate move cell) =
      CellHeapPacking.relocateCell Machines.CellHeapCollection.TermNode.relocate move (encode cell) := by
  cases cell with
  | var name link => cases link <;> rfl
  | const _ => rfl
  | app _ _ =>
    simp [encode,relocate,CellHeapPacking.relocateCell,Machines.CellHeapCollection.TermNode.relocate]

private theorem forwards_references (move : Nat → Nat) (cell : Cell σ) :
    (relocate move cell).references = cell.references.map move := by
  rw [← encoded_references (relocate move cell),forwarding_encodes,
    Machines.CellHeapCollection.relocated_references,encoded_references]

private theorem children_congr (before after : Nat → Verdict) (children : List Nat)
    (same : ∀ child ∈ children, before child = after child) :
    scanChildren before children = scanChildren after children := by
  induction children with
  | nil => rfl
  | cons child rest ih =>
    have first := same child List.mem_cons_self
    simp only [scanChildren,first]
    cases after child with
    | clear => exact ih fun address present => same address (List.mem_cons_of_mem _ present)
    | cycle _ | badAddress _ | depthLimit => rfl

private theorem moved_children (move : Nat → Nat) (before after : Nat → Verdict) (children : List Nat)
    (same : ∀ child ∈ children, after (move child) = moveVerdict move (before child)) :
    scanChildren after (children.map move) = moveVerdict move (scanChildren before children) := by
  induction children with
  | nil => rfl
  | cons child rest ih =>
    have first := same child List.mem_cons_self
    simp only [List.map_cons,scanChildren,first]
    cases before child with
    | clear => exact ih fun address present => same address (List.mem_cons_of_mem _ present)
    | cycle _ | badAddress _ | depthLimit => rfl

private theorem path_membership {retained : Finset Nat} {active : List Nat} {root : Nat}
    (kept : root ∈ retained) (path : ∀ address ∈ active, address ∈ retained) :
    rank retained root ∈ active.map (rank retained) ↔ root ∈ active := by
  constructor
  · intro seen
    obtain ⟨other,there,equalRank⟩ := List.mem_map.mp seen
    have same := ranks_injective_on_retained (path other there) kept equalRank
    exact same ▸ there
  · intro seen
    exact List.mem_map.mpr ⟨root,seen,rfl⟩

theorem packed_scan {retained : Finset Nat} {heap : Heap σ}
    (closed : ReachedEdges retained heap) (allocated : ∀ slot ∈ retained, slot < heap.size)
    (budget : Nat) (active : List Nat) (root : Nat)
    (kept : root ∈ retained) (path : ∀ address ∈ active, address ∈ retained) :
    scan (packHeap retained heap) budget (active.map (rank retained)) (rank retained root) =
      moveVerdict (rank retained) (scan heap budget active root) := by
  induction budget generalizing active root with
  | zero => rfl
  | succ budget ih =>
    have circles := path_membership kept path
    by_cases revisits : root ∈ active
    · simp [scan,revisits,circles,moveVerdict]
    · have ready := allocated root kept
      have stored : heap[root]? = some heap[root] := Array.getElem?_eq_getElem ready
      have moved := packHeap_read kept stored
      simp only [scan,circles,ite_eq_right revisits,stored,moved,forwards_references]
      apply moved_children
      intro child edge
      have childKept := closed root kept _ stored child edge
      have pathNext : ∀ address ∈ root :: active, address ∈ retained := by
        intro address contained
        rcases List.mem_cons.mp contained with rfl | earlier
        · exact kept
        · exact path address earlier
      exact ih (root :: active) child childKept pathNext

private theorem active_erase (retained : Finset Nat) (active : List Nat) (root : Nat) :
    retained \ (root :: active).toFinset = (retained \ active.toFinset).erase root := by
  rw [List.toFinset_cons,Finset.sdiff_insert]

/-- A fresh descent removes one available address from the current
path. Any two budgets exceeding the remaining cardinality give the
same verdict and the same first back edge. -/
theorem scan_stable_at_sufficient_budgets {retained : Finset Nat} {heap : Heap σ}
    (closed : ReachedEdges retained heap) (allocated : ∀ slot ∈ retained, slot < heap.size)
    (first second : Nat) (active : List Nat) (root : Nat) (kept : root ∈ retained)
    (firstCovers : (retained \ active.toFinset).card < first)
    (secondCovers : (retained \ active.toFinset).card < second) :
    scan heap first active root = scan heap second active root := by
  induction first generalizing second active root with
  | zero => omega
  | succ first ih =>
    cases second with
    | zero => omega
    | succ second =>
      by_cases revisit : root ∈ active
      · simp [scan,revisit]
      · have live := allocated root kept
        have stored : heap[root]? = some heap[root] := Array.getElem?_eq_getElem live
        have remaining : root ∈ retained \ active.toFinset :=
          Finset.mem_sdiff.mpr ⟨kept,by simpa using revisit⟩
        have reduced : (retained \ (root :: active).toFinset).card < (retained \ active.toFinset).card := by
          rw [active_erase]
          exact Finset.card_erase_lt_of_mem remaining
        simp only [scan,ite_eq_right revisit,stored]
        apply children_congr
        intro child edge
        exact ih second (root :: active) child (closed root kept _ stored child edge)
          (by omega) (by omega)

theorem packed_graph_check {retained : Finset Nat} {heap : Heap σ} {root : Nat}
    (closed : ReachedEdges retained heap) (allocated : ∀ slot ∈ retained, slot < heap.size) (kept : root ∈ retained) :
    check (packHeap retained heap) (rank retained root) = moveVerdict (rank retained) (check heap root) := by
  have count : retained.card ≤ heap.size :=
    (Finset.card_le_card (show retained ⊆ Finset.range heap.size from
      fun address stays => Finset.mem_range.mpr (allocated address stays))).trans_eq (Finset.card_range _)
  have same := scan_stable_at_sufficient_budgets closed allocated (retained.card + 1) (heap.size + 1)
    [] root kept (by simp) (by simpa using Nat.lt_succ_of_le count)
  unfold check
  rw [packHeap_full_width allocated]
  have transported := packed_scan closed allocated (retained.card + 1) [] root kept (by intro _ absent; cases absent)
  simpa only [List.map_nil,same] using transported

#print axioms packed_scan
#print axioms scan_stable_at_sufficient_budgets
#print axioms packed_graph_check

end Mettapedia.Logic.LP.RuntimePackedAcyclic
