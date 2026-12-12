module

public import Mettapedia.Machines.CellHeapScheduledExecution

/-! Cell allocation and undo history have different costs. A valid
schedule which limits new undo entries between undo compactions has a
separate history bound, including prefixes that contain a collection. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CellHeapHistoryHeadroom

open OrderedCellHeap CellHeapTrail CellHeapEnvSteps CellHeapCollection CellHeapPacking CellHeapControlState
open CellHeapCollectionSchedule (State Limits atCheckpoint perform_projection)
open CellHeapScheduledExecution CellHeapUndoCompaction

variable {Term Label : Type}

def entries (machine : Machine Term) : Nat := (trail machine.choices).length

private theorem write_adds_at_most_one (machine : Machine Term) (slot : Nat) (payload : Cell Term) :
    entries (machine.write slot payload) ≤ entries machine + 1 := by
  cases read : machine.heap.read slot with
  | none => simp [Machine.write, read]
  | some saved =>
    cases stack : machine.choices with
    | nil => simp [Machine.write, read, stack, entries]
    | cons choice older =>
      by_cases within : slot < choice.heapMark <;>
        simp [Machine.write, read, stack, entries, trail_cons, ChoicePoint.record, within, Nat.add_assoc]

private theorem compress_adds_at_most_one (machine : Machine Term) (slot : Nat) :
    entries (machine.compress slot) ≤ entries machine + 1 := by
  rcases compress_self_or_write machine slot with unchanged | ⟨root, forward⟩
  · rw [unchanged]
    exact Nat.le_succ _
  · rw [forward]
    exact write_adds_at_most_one machine slot (.alias root)

private theorem removing_choices_cannot_add_entries (choices : List (ChoicePoint Term)) (count : Nat) :
    (trail (choices.drop count)).length ≤ (trail choices).length := by
  have split := congrArg (fun stack => (trail stack).length) (List.take_append_drop count choices)
  rw [trail_append, List.length_append] at split
  omega

private theorem backtrack_does_not_add {machine restored : Machine Term} {depth : Nat}
    (succeeded : machine.backtrackTo depth = some restored) : entries restored ≤ entries machine := by
  cases found : machine.choices[depth]? with
  | none => simp [Machine.backtrackTo, found] at succeeded
  | some choice =>
    simp only [Machine.backtrackTo, found, Option.map_some, Option.some.injEq] at succeeded
    subst restored
    exact removing_choices_cannot_add_entries machine.choices (depth + 1)

private theorem cut_does_not_add (machine : Machine Term) (bypass : Nat) :
    entries (machine.cut bypass) ≤ entries machine := by
  cases earlier : machine.choices.drop bypass with
  | nil => simp [entries, Machine.cut, earlier, trail]
  | cons survivor older =>
    have split := congrArg (fun stack => (trail stack).length) (List.take_append_drop bypass machine.choices)
    rw [trail_append, earlier, trail_cons, List.length_append, List.length_append] at split
    have tightened := List.length_filter_le
      (fun (entry : Nat × Cell Term) => decide (entry.1 < survivor.heapMark))
        (survivor.undo ++ trail (machine.choices.take bypass))
    simp only [List.length_append] at tightened
    simp only [entries, Machine.cut, earlier, trail_cons, List.length_append, ChoicePoint.absorb, MarkedUndoLog.retainLive]
    omega

private theorem packing_preserves_count (mode : Mode) (state : State Label) :
    entries (atCheckpoint mode state).generation.machine = entries state.generation.machine := by
  have packed (survivors : Finset Nat) :
      entries (packMachine survivors TermNode.relocate state.generation.machine) = entries state.generation.machine := by
    simp only [entries, packMachine, trail_relocated, List.length_map]
  cases mode <;> apply packed

private theorem compacting_cannot_add_entries (machine : Machine Term) :
    entries (compactUndo machine) ≤ entries machine := by
  simp only [entries, compactUndo]
  induction machine.choices with
  | nil => exact Nat.le_refl _
  | cons choice older ih =>
    simp only [List.map_cons, trail_cons, List.length_append, coalesceChoice]
    exact Nat.add_le_add ih (MarkedUndoLog.coalesce_length_le choice.undo)

/-- Budget one record for a possibly writing edit, none for allocation
or for any report, choice operation, or checkpoint. -/
def undoCharge : Instruction Label → Nat
  | .ordinary (.edit .allocate) => 0
  | .ordinary (.edit _) => 1
  | _ => 0

theorem step_undo_charge {limits : Limits} {state next : State Label} {instruction : Instruction Label}
    {frame : Frame Label} (step : Step limits state instruction frame next) :
    entries next.generation.machine ≤ entries state.generation.machine + undoCharge instruction := by
  cases step with
  | @edit edit operation chosen _ =>
    change entries (CellHeapCollectionSchedule.perform state.generation operation).machine ≤
      entries state.generation.machine + undoCharge (.ordinary (.edit edit))
    rw [perform_projection]
    cases edit with
    | allocate =>
      change some .allocate = some operation at chosen
      cases chosen
      exact Nat.le_refl _
    | assign slot payload =>
      cases operation with
      | allocate => exact Nat.le_succ _
      | write slot payload => exact write_adds_at_most_one _ slot payload
      | compress slot => exact compress_adds_at_most_one _ slot
    | identify left right =>
      cases operation with
      | allocate => exact Nat.le_succ _
      | write slot payload => exact write_adds_at_most_one _ slot payload
      | compress slot => exact compress_adds_at_most_one _ slot
    | compress slot =>
      change some (.compress slot) = some operation at chosen
      cases chosen
      exact compress_adds_at_most_one _ slot
  | enter => simp [entries, Machine.push, trail_cons, undoCharge]
  | cut => exact cut_does_not_add _ _
  | read => exact Nat.le_refl _
  | backtrack restored => exact backtrack_does_not_add restored
  | replaceRoots => exact Nat.le_refl _
  | hold _ _ _ => exact Nat.le_refl _
  | keepFirstHolders => exact Nat.le_refl _
  | readHolder _ => exact Nat.le_refl _
  | compactHistory => exact compacting_cannot_add_entries _
  | checkpoint _ _ _ _ => exact (packing_preserves_count _ _).le

def undoBudget (instructions : List (Instruction Label)) : Nat := (instructions.map undoCharge).sum

theorem run_undo_charge {limits : Limits} {initial final : State Label} {instructions : List (Instruction Label)}
    {trace : CellHeapReportedExecution.Trace (TermNode Label)} (run : Run limits initial instructions trace final) :
    entries final.generation.machine ≤ entries initial.generation.machine + undoBudget instructions := by
  induction run with
  | nil => exact Nat.le_refl _
  | cons first _ ih =>
    have charge := step_undo_charge first
    simp only [undoBudget, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem undoBudget_take (instructions : List (Instruction Label)) (count : Nat) :
    undoBudget (instructions.take count) ≤ undoBudget instructions := by
  have split := congrArg undoBudget (List.take_append_drop count instructions)
  simp only [undoBudget, List.map_append, List.sum_append] at split ⊢
  omega

/-- Following an actual compaction, an explicit write allowance bounds
the number of stored undo entries at every prefix of this window. -/
theorem bounded_history_window {limits : Limits} {state final : State Label} {instructions : List (Instruction Label)}
    {trace : CellHeapReportedExecution.Trace (TermNode Label)} {allowance : Nat}
    (marksFit : MarksFit state.generation.machine)
    (validEntries : ∀ choice ∈ state.generation.machine.choices, ∀ entry ∈ choice.undo, entry.1 < choice.heapMark)
    (run : Run limits {state with generation := {state.generation with machine := compactUndo state.generation.machine}}
      instructions trace final) (budget : undoBudget instructions ≤ allowance) (count : Nat) :
    ∃ reached prefixTrace,
      Run limits {state with generation := {state.generation with machine := compactUndo state.generation.machine}}
        (instructions.take count) prefixTrace reached ∧
      entries reached.generation.machine ≤ state.generation.machine.choices.length * state.generation.machine.heap.top + allowance := by
  obtain ⟨reached, prefixTrace, prefixRun⟩ := run_prefix run count
  have initial := compacted_undo_count marksFit validEntries
  have added := run_undo_charge prefixRun
  have used := (undoBudget_take instructions count).trans budget
  exact ⟨reached, prefixTrace, prefixRun, added.trans (Nat.add_le_add initial used)⟩

namespace Examples

def limits : Limits := ⟨1, 0, 0⟩
def start : State Nat := ⟨⟨(Machine.mk Heap.empty []).allocate.push, 0, ∅⟩, ⟨[], [], []⟩, [], 1, 0⟩
def assign : Edit (TermNode Nat) := .assign 0 ⟨11, []⟩
def after : State Nat :=
  {start with generation := CellHeapCollectionSchedule.perform start.generation (.write 0 (.value ⟨11, []⟩))}

/-- A bind below a choice mark may consume undo allowance with zero cell
allocation allowance. The separate charge is attained in this run. -/
theorem an_edit_without_allocation_can_add_undo :
    Run limits start [.compactHistory, .ordinary (.edit assign)] [[]] after ∧
      after.spent = start.spent ∧ entries after.generation.machine = entries start.generation.machine + 1 := by
  refine ⟨.cons .compactHistory (.cons (.edit ?_ ?_) (.nil _)), rfl, rfl⟩
  · rfl
  · decide +kernel

end Examples

end Mettapedia.Machines.CellHeapHistoryHeadroom
