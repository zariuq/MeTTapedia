module

public import Mettapedia.Logic.LP.RuntimeTerm
public import Mettapedia.Machines.CellHeapCollection

/-!
# Source variable identities in a moving cell heap

The shared collector moves the graph of free cells, references and term
nodes. A logic-programming cell also carries the source identity of a
variable, even when it is linked. Transport this information by the same
rank map. Otherwise two distinct variables can acquire indistinguishable
readback even though every graph edge was preserved.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.RuntimeCellRelocation

open Mettapedia.Machines
open CellHeapCollection (TermNode)
open CellHeapPacking (rank pack pack_read relocateCell originalAddress)

variable {σ : LPSignature.{0,0,0,0}}

abbrev Label (σ : LPSignature.{0,0,0,0}) := σ.constants ⊕ σ.functionSymbols
abbrev Slot (σ : LPSignature.{0,0,0,0}) := OrderedCellHeap.Cell (TermNode (Label σ))

def encode : RuntimeTerm.Cell σ → Slot σ
  | .var _ none => .free
  | .var _ (some target) => .alias target
  | .const symbol => .value ⟨.inl symbol,[]⟩
  | .app symbol args => .value ⟨.inr symbol,args.toList⟩

def variableIdentity : RuntimeTerm.Cell σ → Option σ.vars
  | .var name _ => some name
  | _ => none

def decode : Slot σ → Option σ.vars → Option (RuntimeTerm.Cell σ)
  | .free, some name => some (.var name none)
  | .alias target, some name => some (.var name (some target))
  | .value ⟨.inl symbol,[]⟩, none => some (.const symbol)
  | .value ⟨.inr symbol,args⟩, none => some (.app symbol args.toArray)
  | _,_ => none

def relocate (move : Nat → Nat) : RuntimeTerm.Cell σ → RuntimeTerm.Cell σ
  | .var name link => .var name (link.map move)
  | .const symbol => .const symbol
  | .app symbol args => .app symbol (args.map move)

theorem encoded_references (cell : RuntimeTerm.Cell σ) :
    CellHeapReachability.references TermNode.children (encode cell) = cell.references := by
  cases cell with
  | var name link => cases link <;> rfl
  | const | app => rfl

theorem decode_relocated (move : Nat → Nat) (cell : RuntimeTerm.Cell σ) :
    decode (relocateCell TermNode.relocate move (encode cell)) (variableIdentity cell) =
      some (relocate move cell) := by
  cases cell with
  | var name link => cases link <;> rfl
  | const => rfl
  | app symbol args =>
    simp [decode,relocateCell,TermNode.relocate,encode,variableIdentity,relocate]
    rw [← Array.toList_map,Array.toArray_toList]

theorem relocated_shape (move : Nat → Nat) (cell : RuntimeTerm.Cell σ) :
    (relocate move cell).ShapeCorrect ↔ cell.ShapeCorrect := by
  cases cell <;> simp [relocate,RuntimeTerm.Cell.ShapeCorrect]

def cells (heap : RuntimeTerm.Heap σ) : OrderedCellHeap.Heap (TermNode (Label σ)) :=
  ⟨heap.size,fun slot => (heap[slot]?.map encode).getD .free⟩

theorem cells_read (heap : RuntimeTerm.Heap σ) (slot : Nat) :
    (cells heap).read slot = heap[slot]?.map encode := by
  by_cases live : slot < heap.size <;> simp [cells,OrderedCellHeap.Heap.read,live]

def originalIdentity (heap : RuntimeTerm.Heap σ) (slot : Nat) : Option σ.vars :=
  heap[slot]?.bind variableIdentity

def compactIdentities (heap : RuntimeTerm.Heap σ) (retained : Finset Nat) : Array (Option σ.vars) :=
  Array.ofFn (fun address : Fin retained.card => originalIdentity heap (originalAddress retained address))

theorem compact_identity_size (heap : RuntimeTerm.Heap σ) (retained : Finset Nat) :
    (compactIdentities heap retained).size = retained.card := by simp [compactIdentities]

def packedIdentity (heap : RuntimeTerm.Heap σ) (retained : Finset Nat) (slot : Nat) : Option σ.vars :=
  (compactIdentities heap retained)[slot]?.join

def readWithIdentities (heap : OrderedCellHeap.Heap (TermNode (Label σ)))
    (identities : Array (Option σ.vars)) (slot : Nat) : Option (RuntimeTerm.Cell σ) :=
  (heap.read slot).bind (decode · identities[slot]?.join)

theorem packed_identity_here (heap : RuntimeTerm.Heap σ) {retained : Finset Nat} {slot : Nat} (kept : slot ∈ retained) :
    packedIdentity heap retained (rank retained slot) = originalIdentity heap slot := by
  obtain ⟨address,found⟩ := CellHeapPacking.original_address_exists kept
  have ranked : rank retained slot = address.val := by rw [← found,CellHeapPacking.rank_original_address]
  have live : address.val < (compactIdentities heap retained).size := by simpa only [compact_identity_size] using address.isLt
  rw [ranked,packedIdentity,Array.getElem?_eq_getElem live]
  simpa [compactIdentities] using congrArg (originalIdentity heap) found

def packedRead (heap : RuntimeTerm.Heap σ) (retained : Finset Nat) (slot : Nat) : Option (RuntimeTerm.Cell σ) :=
  readWithIdentities (pack retained TermNode.relocate (cells heap)) (compactIdentities heap retained) slot

/-- The actual packed cell and the carried identity recover the original
source cell with precisely its references renamed. No finite-tree
assumption is needed; cyclic compound edges are transported, not unfolded. -/
theorem packed_source_read {heap : RuntimeTerm.Heap σ} {retained : Finset Nat}
    {slot : Nat} {cell : RuntimeTerm.Cell σ} (kept : slot ∈ retained) (stored : heap[slot]? = some cell) :
    packedRead heap retained (rank retained slot) = some (relocate (rank retained) cell) := by
  have before : (cells heap).read slot = some (encode cell) := by rw [cells_read,stored]; rfl
  have physical := pack_read TermNode.relocate kept before
  change ((pack retained TermNode.relocate (cells heap)).read (rank retained slot)).bind
    (decode · (packedIdentity heap retained (rank retained slot))) = _
  simp only [physical,Option.bind_some,packed_identity_here heap kept,originalIdentity,stored,decode_relocated]

/-- The identity array uses the actual survivor set of a minor or major
collection. A reachable source cell keeps its complete source readback,
with no change to its identity or argument order. -/
theorem collected_source_read (mode : CellHeapCollection.Mode) (source : RuntimeTerm.Heap σ)
    (state : CellHeapReachability.Generations (TermNode (Label σ))) (roots : CellHeapReachability.Roots)
    (encoded : state.machine.heap = cells source) (barrier : state.valid TermNode.children)
    {slot : Nat} {cell : RuntimeTerm.Cell σ} (stored : source[slot]? = some cell)
    (reachable : RememberedSetTrace.fullSurvivor (CellHeapReachability.graph TermNode.children state.machine.heap)
      (roots.all TermNode.children state.machine) slot) :
    let next := CellHeapCollection.collect mode state roots
    readWithIdentities next.state.machine.heap (compactIdentities source next.retained) (rank next.retained slot) =
      some (relocate (rank next.retained) cell) := by
  have live : slot < state.machine.heap.top := by
    rw [encoded]
    exact (Array.getElem?_eq_some_iff.mp stored).1
  have kept := mode.reachable_kept state roots barrier live reachable
  change readWithIdentities (pack (mode.retained state roots) TermNode.relocate state.machine.heap)
    (compactIdentities source (mode.retained state roots)) (rank (mode.retained state roots) slot) = _
  rw [encoded]
  exact packed_source_read kept stored

theorem collection_identity_capacity (mode : CellHeapCollection.Mode) (source : RuntimeTerm.Heap σ)
    (state : CellHeapReachability.Generations (TermNode (Label σ))) (roots : CellHeapReachability.Roots) :
    let next := CellHeapCollection.collect mode state roots
    (compactIdentities source next.retained).size = next.state.machine.heap.top :=
  (compact_identity_size ..).trans (CellHeapCollection.collect_frontier ..).symm

def encodeUndo (entry : RuntimeTerm.TrailEntry σ) : Nat × Slot σ :=
  (entry.address,encode entry.previous)

def decodeUndo (entry : Nat × Slot σ) (identity : Option σ.vars) : Option (RuntimeTerm.TrailEntry σ) :=
  (decode entry.2 identity).map (RuntimeTerm.TrailEntry.mk entry.1)

/-- The write log carries the identity of the saved payload, not a read
of whatever current cell happens to occupy the restore slot. -/
theorem packed_undo_reads_the_saved_source_cell (retained : Finset Nat) (entry : RuntimeTerm.TrailEntry σ) :
    decodeUndo (CellHeapPacking.relocateEntry retained TermNode.relocate (encodeUndo entry))
        (variableIdentity entry.previous) =
      some ⟨rank retained entry.address,relocate (rank retained) entry.previous⟩ := by
  simp only [decodeUndo,CellHeapPacking.relocateEntry,encodeUndo,decode_relocated,Option.map_some]

theorem a_saved_source_address_stays_on_the_same_side_of_a_mark (retained : Finset Nat)
    (entry : RuntimeTerm.TrailEntry σ) (mark : Nat) (stored : entry.address ∈ retained) :
    (CellHeapPacking.relocateEntry retained TermNode.relocate (encodeUndo entry)).1 < rank retained mark ↔
      entry.address < mark :=
  CellHeapPacking.below_mark_iff stored

def signature : LPSignature.{0,0,0,0} :=
  ⟨Nat,Bool,Unit,fun _ => 1,Unit,fun _ => 2⟩

def exampleHeap : RuntimeTerm.Heap signature :=
  #[.const (99 : Nat),.var false (some 3),.const (77 : Nat),.app () #[1,4],.var true none]

theorem sparse_packing_keeps_two_identities_and_a_compound_cycle :
    let retained : Finset Nat := {1,3,4}
    packedRead exampleHeap retained 0 = some (.var false (some 1)) ∧
    packedRead exampleHeap retained 1 = some (.app () #[0,2]) ∧
    packedRead exampleHeap retained 2 = some (.var true none) := by
  let retained : Finset Nat := {1,3,4}
  change packedRead exampleHeap retained 0 = _ ∧ packedRead exampleHeap retained 1 = _ ∧
    packedRead exampleHeap retained 2 = _
  have first : rank retained 1 = 0 := by decide +kernel
  have second : rank retained 3 = 1 := by decide +kernel
  have third : rank retained 4 = 2 := by decide +kernel
  have children : (#[1,4] : Array Nat).map (rank retained) = #[0,2] := by decide +kernel
  have linked := packed_source_read (heap := exampleHeap) (retained := retained) (slot := 1)
    (cell := .var false (some 3)) (by decide) rfl
  have term := packed_source_read (heap := exampleHeap) (retained := retained) (slot := 3)
    (cell := .app () #[1,4]) (by decide) rfl
  have openName := packed_source_read (heap := exampleHeap) (retained := retained) (slot := 4)
    (cell := .var true none) (by decide) rfl
  exact ⟨by simpa only [relocate,Option.map_some,first,second] using linked,
    by simpa only [relocate,children,second] using term,
    by simpa only [relocate,Option.map_none,third] using openName⟩

def exampleGeneration : CellHeapReachability.Generations (TermNode (Label signature)) :=
  ⟨⟨cells exampleHeap,[]⟩,0,∅⟩

def heldRoot : CellHeapReachability.Roots := ⟨[],[],[1]⟩

theorem a_held_variable_keeps_its_identity_in_both_modes (mode : CellHeapCollection.Mode) :
    let next := CellHeapCollection.collect mode exampleGeneration heldRoot
    readWithIdentities next.state.machine.heap (compactIdentities exampleHeap next.retained) (rank next.retained 1) =
      some (.var false (some (rank next.retained 3))) := by
  have barrier : exampleGeneration.valid TermNode.children := by
    intro source target edge old young
    exact ((Nat.not_lt_zero source) old).elim
  have root : heldRoot.all TermNode.children exampleGeneration.machine 1 :=
    .inl (by simp [heldRoot,CellHeapReachability.Roots.current])
  exact collected_source_read mode exampleHeap exampleGeneration heldRoot rfl barrier
    (slot := 1) (cell := .var false (some 3)) rfl ⟨1,root,.refl _⟩

theorem discarding_identity_cannot_decode_both_free_cells :
    ¬ ∃ read : Slot signature → Option (RuntimeTerm.Cell signature),
      read (encode (.var false none)) = some (.var false none) ∧
      read (encode (.var true none)) = some (.var true none) := by
  rintro ⟨read,first,second⟩
  change read .free = _ at first second
  have different := Option.some.inj (first.symm.trans second)
  cases different

#print axioms encoded_references
#print axioms decode_relocated
#print axioms relocated_shape
#print axioms cells_read
#print axioms compact_identity_size
#print axioms packed_identity_here
#print axioms packed_source_read
#print axioms collected_source_read
#print axioms collection_identity_capacity
#print axioms packed_undo_reads_the_saved_source_cell
#print axioms a_saved_source_address_stays_on_the_same_side_of_a_mark
#print axioms sparse_packing_keeps_two_identities_and_a_compound_cycle
#print axioms a_held_variable_keeps_its_identity_in_both_modes
#print axioms discarding_identity_cannot_decode_both_free_cells

end Mettapedia.Logic.LP.RuntimeCellRelocation
