module

public import Mettapedia.Machines.CellHeapCollectionSchedule
public import Mettapedia.Machines.CellHeapControlState

/-! Coalescing the undo intervals removes redundant saved payloads. The
scope of coalescing is one choice interval; two choices can need different
saved payloads for the same cell. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CellHeapUndoCompaction

open OrderedCellHeap CellHeapTrail CellHeapControlState CellHeapSnapshots
open FiniteBindingEnvironment (EnvironmentMachine)
open CellHeapCollection (TermNode)

variable {Term Label : Type}

def coalesceChoice (choice : ChoicePoint Term) : ChoicePoint Term :=
  {choice with undo := MarkedUndoLog.coalesce choice.undo}

def compactUndo (machine : Machine Term) : Machine Term :=
  {machine with choices := machine.choices.map coalesceChoice}

theorem rollback_compacted_choices (choices : List (ChoicePoint Term)) (cells : Nat → Cell Term) :
    MarkedUndoLog.rollback (trail (choices.map coalesceChoice)) cells = MarkedUndoLog.rollback (trail choices) cells := by
  induction choices generalizing cells with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.map_cons, trail_cons, MarkedUndoLog.rollback_append, coalesceChoice,
      MarkedUndoLog.rollback_coalesce]
    exact ih _

theorem compact_undo_keeps_saved_heap (machine : Machine Term) (depth : Nat) :
    savedHeap (compactUndo machine) depth = savedHeap machine depth := by
  cases found : machine.choices[depth]? with
  | none => simp [savedHeap, compactUndo, Machine.backtrackTo, List.getElem?_map, found]
  | some choice =>
    simp only [savedHeap, compactUndo, Machine.backtrackTo, List.getElem?_map, found, Option.map_some, ← List.map_take]
    simp only [coalesceChoice, restore, rollback_compacted_choices]

theorem compact_undo_preserves_matches {machine : Machine Term} {state : EnvironmentMachine Term}
    (before : Matches machine state) : Matches (compactUndo machine) state := by
  have sameMarks : marks (compactUndo machine) = marks machine := by
    simp only [marks, compactUndo, List.map_map, Function.comp_def, coalesceChoice]
  have sameHeap : (compactUndo machine).heap = machine.heap := rfl
  refine ⟨before.current, by simpa only [compactUndo, List.length_map] using before.stackSize, ?_, ?_, ?_⟩
  · simpa only [MarksOrdered, sameMarks] using before.ordered
  · simpa only [MarksFit, sameMarks, sameHeap] using before.bounded
  · intro depth
    rw [compact_undo_keeps_saved_heap]
    exact before.saved depth

/-- The representation actually produced by compaction is bounded at
that instant. No write budget or bound on choice depth is implicit. -/
theorem compacted_undo_count {machine : Machine (TermNode Label)} (marksFit : MarksFit machine)
    (validEntries : ∀ choice ∈ machine.choices, ∀ entry ∈ choice.undo, entry.1 < choice.heapMark) :
    (trail (compactUndo machine).choices).length ≤ machine.choices.length * machine.heap.top :=
  CellHeapCollectionSchedule.coalesced_history_bound machine.choices machine.heap.top (mark_fits marksFit) validEntries

namespace Examples

def nested : Machine Nat :=
  (Machine.mk Heap.empty []).allocate.push.write 0 (.value 1) |>.write 0 (.value 2) |>.push
    |>.write 0 (.value 3) |>.write 0 (.value 4)

/-- Two intervals may save different values for the very same cell. -/
theorem per_interval_coalescing_keeps_both_saved_values :
    (trail nested.choices).length = 4 ∧ (trail (compactUndo nested).choices).length = 2 ∧
      (savedHeap (compactUndo nested) 0).bind (fun heap => heap.read 0) = some (.value 2) ∧
      (savedHeap (compactUndo nested) 1).bind (fun heap => heap.read 0) = some .free :=
  ⟨rfl, rfl, rfl, rfl⟩

def losesInnerUndo : Machine Nat :=
  match (compactUndo nested).choices with
  | [] => compactUndo nested
  | inner :: older => {compactUndo nested with choices := {inner with undo := []} :: older}

theorem coalescing_across_choices_loses_a_saved_value :
    (savedHeap losesInnerUndo 0).bind (fun heap => heap.read 0) = some (.value 4) ∧
      savedHeap losesInnerUndo 0 ≠ savedHeap nested 0 := by
  refine ⟨rfl, ?_⟩
  intro same
  have read := congrArg (fun stored => stored.bind fun heap => heap.read 0) same
  cases read

end Examples

end Mettapedia.Machines.CellHeapUndoCompaction
