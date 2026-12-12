module

public import Mettapedia.Machines.CellHeapEnvironmentPacking

/-!
# Collection preserves the live map and every saved map

At a checkpoint only cells below its mark exist. A saved alias comes either
from a retained undo record or from a current cell that was not overwritten.
The collector must keep the targets in both cases. Under that condition it
represents the same finite map of the retained checkpoint, with all marks
and references relocated together.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CellHeapPackedCheckpoints

open OrderedCellHeap CellHeapTrail CellHeapEnvironment CellHeapPacking CellHeapSnapshots
open FiniteBindingEnvironment
open CellHeapControlState CellHeapEnvironmentPacking CellHeapReachability

universe u
variable {Term : Type u}

def throughMark (retained : Finset Nat) (mark : Nat) : Finset Nat := retained.filter (· < mark)

theorem throughMark_member (retained : Finset Nat) (mark slot : Nat) :
    slot ∈ throughMark retained mark ↔ slot ∈ retained ∧ slot < mark := Finset.mem_filter

theorem rank_through_mark {retained : Finset Nat} {slot mark : Nat} (within : slot < mark) :
    rank (throughMark retained mark) slot = rank retained slot := by
  unfold rank throughMark
  congr 1
  ext address
  simp only [Finset.mem_filter]
  constructor
  · exact fun both => ⟨both.1.1, both.2⟩
  · exact fun both => ⟨⟨both.1, Nat.lt_trans both.2 within⟩, both.2⟩

theorem rank_within (retained : Finset Nat) (mark : Nat) : rank retained mark ≤ retained.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

def UndoAliases (history : Undo Term) (retained : Finset Nat) : Prop :=
  ∀ record ∈ history, record.1 ∈ retained ∧ ∀ child, record.2 = .alias child → child ∈ retained

private theorem restored_cell_origin (history : Undo Term) (cells : Nat → Cell Term) (slot : Nat) :
    MarkedUndoLog.rollback history cells slot = cells slot ∨
      ∃ record ∈ history, record.1 = slot ∧ MarkedUndoLog.rollback history cells slot = record.2 := by
  induction history with
  | nil => exact Or.inl rfl
  | cons first tail later =>
    by_cases hit : slot = first.1
    · exact Or.inr ⟨first, List.mem_cons_self, hit.symm, by simp [MarkedUndoLog.rollback, MarkedUndoLog.restore, hit]⟩
    · have unchanged : MarkedUndoLog.rollback (first :: tail) cells slot = MarkedUndoLog.rollback tail cells slot := by
        simp [MarkedUndoLog.rollback, MarkedUndoLog.restore, hit]
      rw [unchanged]
      rcases later with same | ⟨record, present, key, old⟩
      · exact Or.inl same
      · exact Or.inr ⟨record, List.mem_cons_of_mem _ present, key, old⟩

theorem restored_alias_closure {heap : Heap Term} {retained : Finset Nat} {history : Undo Term} {mark : Nat}
    (current : AliasClosed retained heap) (saved : UndoAliases history retained)
    (ordered : Backwards (restore heap mark history)) :
    AliasClosed (throughMark retained (restore heap mark history).top) (restore heap mark history) := by
  intro source child kept edge
  obtain ⟨retainedSource, valid⟩ := (throughMark_member _ _ _).mp kept
  have prior : source < heap.top := Nat.lt_of_lt_of_le valid (Nat.min_le_right _ _)
  have oldCell : MarkedUndoLog.rollback history heap.cells source = .alias child := by
    have query : (restore heap mark history).read source = some (MarkedUndoLog.rollback history heap.cells source) :=
      ite_eq_left valid
    exact Option.some.inj (query.symm.trans edge)
  have targetKept : child ∈ retained := by
    rcases restored_cell_origin history heap.cells source with unchanged | ⟨record, member, _, comesFrom⟩
    · have actual : Edge heap source child := by simp [Edge, Heap.read, prior, ← unchanged, oldCell]
      exact current _ _ retainedSource actual
    · exact (saved record member).2 _ (comesFrom.symm.trans oldCell)
  exact (throughMark_member _ _ _).mpr ⟨targetKept, Nat.lt_trans (ordered source child edge) valid⟩

def narrowedPayload (retained : Finset Nat) (renameTerm : (Nat → Nat) → Term → Term) : (Nat → Nat) → Term → Term :=
  fun _ term => renameTerm (rank retained) term

/-- Restoring the packed heap agrees with packing the restored prefix. The
physical alias map for a saved prefix is the restriction of the global map.
Compound payloads retain the global address translation. -/
theorem restore_pack_live {heap : Heap Term} (retained : Finset Nat)
    (renameTerm : (Nat → Nat) → Term → Term) (history : Undo Term) (mark : Nat)
    (fits : mark ≤ heap.top) (entries : ∀ saved ∈ history, saved.1 ∈ retained)
    (ordered : Backwards (restore heap mark history)) :
    let saved := restore heap mark history
    EqualLive (restore (pack retained renameTerm heap) (rank retained mark)
        (history.map (relocateEntry retained renameTerm)))
      (pack (throughMark retained saved.top) (narrowedPayload retained renameTerm) saved) := by
  let old := restore heap mark history
  let restricted := throughMark retained old.top
  let left := restore (pack retained renameTerm heap) (rank retained mark) (history.map (relocateEntry retained renameTerm))
  let right := pack restricted (narrowedPayload retained renameTerm) old
  have savedMark : old.top = mark := Nat.min_eq_left fits
  have leftMark : left.top = rank retained mark := Nat.min_eq_left (rank_within retained mark)
  have sizes : left.top = right.top := by
    change left.top = rank retained old.top
    rw [leftMark, savedMark]
  refine ⟨sizes, ?_⟩
  intro packedAddress
  by_cases fitsHere : packedAddress < left.top
  · have below : packedAddress < restricted.card := by rw [sizes] at fitsHere; exact fitsHere
    let origin := originalAddress restricted ⟨packedAddress, below⟩
    have member := original_kept restricted ⟨packedAddress, below⟩
    have ⟨kept, originalLive⟩ := (throughMark_member _ _ _).mp member
    have rankLocal : rank restricted origin = packedAddress := rank_original_address restricted ⟨packedAddress, below⟩
    have rankGlobal : rank retained origin = packedAddress := (rank_through_mark originalLive).symm.trans rankLocal
    have originalRead : old.read origin = some (old.cells origin) := ite_eq_left originalLive
    have moved := restore_after_pack renameTerm heap history fits kept entries
    change left.read (rank retained origin) = (old.read origin).map (relocateCell renameTerm (rank retained)) at moved
    rw [rankGlobal, originalRead, Option.map_some] at moved
    have packed := pack_read (narrowedPayload retained renameTerm) member originalRead
    change right.read (rank restricted origin) = some (relocateCell (narrowedPayload retained renameTerm)
      (rank restricted) (old.cells origin)) at packed
    rw [rankLocal] at packed
    rw [moved, packed]
    cases payload : old.cells origin with
    | free => rfl
    | value term => rfl
    | «alias» child =>
      have edge : Edge old origin child := originalRead.trans (congrArg some payload)
      have age := Nat.lt_trans (ordered origin child edge) originalLive
      rw [relocateCell, relocateCell, rank_through_mark age]
  · have missingLeft : left.read packedAddress = none := ite_eq_right fitsHere
    have missingRight : right.read packedAddress = none := ite_eq_right (by rwa [← sizes])
    exact missingLeft.trans missingRight.symm

def restrict_checkpoint (env : FiniteEnv Term) (retained : Finset Nat)
    (renameTerm : (Nat → Nat) → Term → Term) : FiniteEnv Term :=
  let restricted := throughMark retained env.length
  restrict env restricted (narrowedPayload retained renameTerm) (rank restricted)

def restrict_machine (state : EnvironmentMachine Term) (retained : Finset Nat)
    (renameTerm : (Nat → Nat) → Term → Term) : EnvironmentMachine Term :=
  ⟨restrict state.current retained renameTerm (rank retained),
    state.choices.map (fun env => restrict_checkpoint env retained renameTerm)⟩

private theorem taken_trail_mem {machine : Machine Term} {depth : Nat} {saved : Nat × Cell Term}
    (indicated : saved ∈ trail (machine.choices.take depth)) : saved ∈ trail machine.choices := by
  have whole := trail_append (machine.choices.take depth) (machine.choices.drop depth)
  rw [List.take_append_drop] at whole
  rw [whole]
  exact List.mem_append_right _ indicated

theorem packed_saved_maps {machine : Machine Term} {state : EnvironmentMachine Term} {retained : Finset Nat}
    (renameTerm : (Nat → Nat) → Term → Term) (related : Matches machine state)
    (current : AliasClosed retained machine.heap) (records : UndoAliases (trail machine.choices) retained)
    (depth : Nat) :
    Option.Rel HeapMatches (savedHeap (packMachine retained renameTerm machine) depth)
      (restrict_machine state retained renameTerm).choices[depth]? := by
  have memories := related.saved depth
  cases choiceRead : machine.choices[depth]? with
  | none =>
    simp only [savedHeap, Machine.backtrackTo, choiceRead, Option.map_none] at memories
    simp only [savedHeap, Machine.backtrackTo, packMachine, List.getElem?_map, choiceRead, Option.map_none,
      restrict_machine]
    generalize state.choices[depth]? = result at memories ⊢
    cases memories
    exact .none
  | some choice =>
    let history := trail (machine.choices.take (depth + 1))
    let saved := restore machine.heap choice.heapMark history
    have stored : savedHeap machine depth = some saved := by simp [savedHeap, Machine.backtrackTo, choiceRead, saved, history]
    rw [stored] at memories
    simp only [savedHeap, Machine.backtrackTo, packMachine, List.getElem?_map, choiceRead, Option.map_some,
      ← List.map_take, trail_relocated, relocateChoice, restrict_machine]
    generalize state.choices[depth]? = result at memories ⊢
    cases memories with
    | some nearby =>
      let trimmed := throughMark retained saved.top
      have fits := mark_fits related.bounded choice (List.mem_of_getElem? choiceRead)
      have kept : UndoAliases history retained := fun record present => records record (taken_trail_mem present)
      have closed := restored_alias_closure current kept nearby.1
      have allocated : ∀ slot ∈ trimmed, slot < saved.top := fun slot present => ((throughMark_member _ _ _).mp present).2
      have encoded := pack_represents_restriction (narrowedPayload retained renameTerm) nearby.2 allocated closed
      have order := pack_preserves_alias_order (narrowedPayload retained renameTerm) nearby.1 allocated closed
      have agree := restore_pack_live retained renameTerm history choice.heapMark fits (fun record present => (kept record present).1) nearby.1
      refine .some ?_
      simp only [restrict_checkpoint, nearby.2.width]
      exact HeapMatches.transport ⟨order, encoded⟩ agree

theorem packing_preserves_matches {machine : Machine Term} {state : EnvironmentMachine Term} {retained : Finset Nat}
    (renameTerm : (Nat → Nat) → Term → Term) (related : Matches machine state)
    (allocated : ∀ slot ∈ retained, slot < machine.heap.top) (closed : AliasClosed retained machine.heap)
    (records : UndoAliases (trail machine.choices) retained) :
    Matches (packMachine retained renameTerm machine) (restrict_machine state retained renameTerm) := by
  have rankedMarks : marks (packMachine retained renameTerm machine) = (marks machine).map (rank retained) := by
    simp only [marks, packMachine, List.map_map, Function.comp_def, relocateChoice]
  refine ⟨⟨pack_preserves_alias_order renameTerm related.current.1 allocated closed,
    pack_represents_restriction renameTerm related.current.2 allocated closed⟩,
    by simp [packMachine, restrict_machine, related.stackSize], ?_, ?_, ?_⟩
  · rw [MarksOrdered, rankedMarks, List.pairwise_map]
    exact related.ordered.imp (fun age => rank_mono retained age)
  · intro mark inBounds
    rw [rankedMarks] at inBounds
    obtain ⟨previous, _, rfl⟩ := List.mem_map.mp inBounds
    exact rank_within retained previous
  · exact packed_saved_maps renameTerm related closed records

open CellHeapCollection (Mode TermNode ReferencesLive collect)

/-- Both modes keep exactly the dependencies needed by the finite-map
simulation, including the aliases stored in historical undo payloads. -/
theorem collection_preserves_matches {Label : Type} (mode : Mode) (state : Generations (TermNode Label))
    (roots : Roots) (env : EnvironmentMachine (TermNode Label)) (related : Matches state.machine env)
    (barrier : state.valid TermNode.children) (live : ReferencesLive state.machine.heap)
    (rootLive : ∀ cell, roots.all TermNode.children state.machine cell → cell < state.machine.heap.top) :
    let next := collect mode state roots
    Matches next.state.machine (restrict_machine env next.retained TermNode.relocate) := by
  let retained := mode.retained state roots
  refine packing_preserves_matches TermNode.relocate related (fun slot kept => ((mode.retained_iff state roots slot).mp kept).1)
    (mode.closed state roots barrier live).aliases ?_
  intro entry saved
  refine ⟨CellHeapCollection.collect_keeps_undo_slots mode state roots barrier rootLive entry saved, ?_⟩
  intro child aliasRead
  have member : child ∈ references TermNode.children entry.2 := by simp [aliasRead, references]
  have root := saved_payload_reference_is_a_root roots TermNode.children state.machine saved member
  exact mode.reachable_kept state roots barrier (rootLive child root) ⟨child, root, .refl _⟩

#print axioms restored_alias_closure
#print axioms restore_pack_live
#print axioms packed_saved_maps
#print axioms packing_preserves_matches
#print axioms collection_preserves_matches

end Mettapedia.Machines.CellHeapPackedCheckpoints
