module

public import Mettapedia.Machines.CellHeapTrail

/-!
# All the saved prefixes of a cell heap

A physical choice records a frontier and an undo interval. Its snapshot is
the live heap obtained by executing that undo. The lemmas concern every
older choice, including after new allocations, payload writes, and nested
backtracking. Unallocated suffix payloads are not snapshot observations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CellHeapSnapshots

open OrderedCellHeap CellHeapTrail

universe u
variable {Term : Type u}

def EqualLive (left right : Heap Term) : Prop :=
  left.top = right.top ∧ ∀ slot, left.read slot = right.read slot

theorem EqualLive.refl (heap : Heap Term) : EqualLive heap heap := ⟨rfl, fun _ => rfl⟩

theorem EqualLive.of_cells {left right : Heap Term} (top : left.top = right.top)
    (cells : ∀ slot < left.top, left.cells slot = right.cells slot) : EqualLive left right := by
  refine ⟨top, ?_⟩
  intro slot
  unfold Heap.read
  rw [← top]
  by_cases inside : slot < left.top
  · rw [ite_eq_left inside, ite_eq_left inside, cells slot inside]
  · rw [ite_eq_right inside, ite_eq_right inside]

def savedHeap (machine : Machine Term) (depth : Nat) : Option (Heap Term) :=
  (machine.backtrackTo depth).map Machine.heap

theorem push_saves_current (machine : Machine Term) : machine.push.backtrackTo 0 = some machine := by
  cases machine with
  | mk heap choices => cases heap with
    | mk top cells => simp [Machine.push, Machine.backtrackTo, restore, Heap.rewind, MarkedUndoLog.rollback]

theorem push_preserves_outer (machine : Machine Term) (depth : Nat) :
    machine.push.backtrackTo (depth + 1) = machine.backtrackTo depth := by
  simp [Machine.push, Machine.backtrackTo, List.take_succ_cons, trail_cons]

theorem allocation_preserves_restored_prefix (heap : Heap Term) (history : Undo Term) {mark : Nat}
    (fits : mark ≤ heap.top) : EqualLive (restore heap.allocate mark history) (restore heap mark history) := by
  have room : mark ≤ heap.top + 1 := Nat.le_trans fits (Nat.le_succ _)
  refine EqualLive.of_cells ?_ ?_
  · change min mark (heap.top + 1) = min mark heap.top
    rw [Nat.min_eq_left room, Nat.min_eq_left fits]
  · intro slot below
    have prior : slot < heap.top := Nat.lt_of_lt_of_le below (Nat.le_trans (Nat.min_le_left _ _) fits)
    exact MarkedUndoLog.rollback_congr_at history _ _ slot (by
      simp [Heap.allocate, MarkedUndoLog.restore, Nat.ne_of_lt prior])

theorem allocation_preserves_saved_heaps (machine : Machine Term) (depth : Nat)
    (fits : ∀ choice ∈ machine.choices, choice.heapMark ≤ machine.heap.top) :
    Option.Rel EqualLive (savedHeap machine.allocate depth) (savedHeap machine depth) := by
  unfold savedHeap Machine.allocate Machine.backtrackTo
  cases atDepth : machine.choices[depth]? with
  | none => exact .none
  | some choice =>
    have member : choice ∈ machine.choices := List.mem_of_getElem? atDepth
    exact .some (allocation_preserves_restored_prefix _ _ (fits choice member))

/-- Recording a write in the youngest interval preserves a restored outer
prefix as well as the youngest one. A possible tail of older records need
not be inspected or re-recorded. -/
theorem write_preserves_older_restore (heap : Heap Term) (youngest : ChoicePoint Term)
    (olderHistory : Undo Term) {olderMark slot : Nat} {prior : Cell Term}
    (ages : olderMark ≤ youngest.heapMark) (stored : heap.read slot = some prior) (value : Cell Term) :
    EqualLive (restore (heap.write slot value) olderMark (olderHistory ++ (youngest.record slot prior).undo))
      (restore heap olderMark (olderHistory ++ youngest.undo)) := by
  refine EqualLive.of_cells rfl ?_
  intro query visible
  have before : query < youngest.heapMark :=
    Nat.lt_of_lt_of_le visible (Nat.le_trans (Nat.min_le_left _ _) ages)
  simp only [restore, MarkedUndoLog.rollback_append]
  exact MarkedUndoLog.rollback_congr_at olderHistory _ _ query
    (rollback_write_below_mark heap youngest stored value before)

theorem writing_preserves_saved_heaps (machine : Machine Term) (youngest : ChoicePoint Term)
    (older : List (ChoicePoint Term)) (stack : machine.choices = youngest :: older)
    (ages : ∀ choice ∈ older, choice.heapMark ≤ youngest.heapMark)
    {slot : Nat} {prior : Cell Term} (stored : machine.heap.read slot = some prior)
    (value : Cell Term) (depth : Nat) :
    Option.Rel EqualLive (savedHeap (machine.write slot value) depth) (savedHeap machine depth) := by
  cases depth with
  | zero =>
    simp only [savedHeap, Machine.write, stored, stack, Machine.backtrackTo, List.getElem?_cons_zero,
      Option.map_some, List.take_succ_cons, List.take_zero, trail_single, ChoicePoint.record_mark]
    exact .some (write_preserves_older_restore machine.heap youngest [] (Nat.le_refl _) stored value)
  | succ depth =>
    simp only [savedHeap, Machine.write, stored, stack, Machine.backtrackTo, List.getElem?_cons_succ,
      List.take_succ_cons, trail_cons]
    cases atDepth : older[depth]? with
    | none => exact .none
    | some choice =>
      have member : choice ∈ older := List.mem_of_getElem? atDepth
      exact .some (write_preserves_older_restore machine.heap youngest (trail (older.take (depth + 1)))
        (ages choice member) stored value)

/-- Chronological log concatenation commutes with restoring to an earlier
frontier. This covers complete payloads, not just clearing free variables. -/
theorem restore_twice (heap : Heap Term) (innerLog outerLog : Undo Term) {inner outer : Nat}
    (age : outer ≤ inner) :
    restore (restore heap inner innerLog) outer outerLog = restore heap outer (outerLog ++ innerLog) := by
  simp [restore, Heap.rewind, MarkedUndoLog.rollback_append, ← Nat.min_assoc, Nat.min_eq_left age]

theorem nested_backtrack_is_direct (machine : Machine Term) (newer between : List (ChoicePoint Term))
    (inner outer : ChoicePoint Term) (older : List (ChoicePoint Term))
    (stack : machine.choices = newer ++ inner :: (between ++ outer :: older)) (age : outer.heapMark ≤ inner.heapMark) :
    (machine.backtrackTo newer.length).bind (fun middle => middle.backtrackTo between.length) =
      machine.backtrackTo (newer ++ inner :: between).length := by
  have all : machine.choices = (newer ++ inner :: between) ++ outer :: older := by
    simpa only [List.append_assoc, List.cons_append] using stack
  rw [backtrack_from_split machine newer inner (between ++ outer :: older) stack,
    backtrack_from_split machine (newer ++ inner :: between) outer older all]
  change (⟨restore machine.heap inner.heapMark (inner.undo ++ trail newer),
    between ++ outer :: older⟩ : Machine Term).backtrackTo between.length = _
  rw [backtrack_from_split _ between outer older rfl, restore_twice _ _ _ age]
  simp only [trail_append, trail_cons, List.append_assoc]

def OrderedChoices (machine : Machine Term) : Prop :=
  machine.choices.Pairwise fun newer older => older.heapMark ≤ newer.heapMark

theorem split_at_selected {Entry : Type u} (stack : List Entry) (depth : Nat) {selected : Entry}
    (found : stack[depth]? = some selected) :
    stack = stack.take depth ++ selected :: stack.drop (depth + 1) := by
  obtain ⟨within, exactEntry⟩ := List.getElem?_eq_some_iff.mp found
  have tail := List.drop_eq_getElem_cons within
  rw [exactEntry] at tail
  exact (List.take_append_drop depth stack).symm.trans (congrArg (stack.take depth ++ ·) tail)

theorem cut_marks (machine : Machine Term) (bypass : Nat) :
    (machine.cut bypass).choices.map ChoicePoint.heapMark = (machine.choices.map ChoicePoint.heapMark).drop bypass := by
  rw [← List.map_drop]
  cases remaining : machine.choices.drop bypass <;> simp only [Machine.cut, remaining]
  rfl

/-- New depth `n` after the cut observes precisely old depth `bypass + n`,
including when no such old choice exists. -/
theorem cutting_preserves_saved_heaps (machine : Machine Term) (ordered : OrderedChoices machine)
    (bypass depth : Nat) : Option.Rel EqualLive (savedHeap (machine.cut bypass) depth)
      (savedHeap machine (bypass + depth)) := by
  cases remainder : machine.choices.drop bypass with
  | nil =>
    have absent : machine.choices[bypass + depth]? = none := by
      rw [← List.getElem?_drop, remainder]; rfl
    simp only [savedHeap, Machine.backtrackTo, Machine.cut, remainder, absent]
    exact .none
  | cons kept older =>
    let discarded := machine.choices.take bypass
    have split : machine.choices = discarded ++ kept :: older := by
      simpa only [discarded, remainder] using (List.take_append_drop bypass machine.choices).symm
    have found : machine.choices[bypass]? = some kept := by
      rw [show bypass = bypass + 0 by omega, ← List.getElem?_drop, remainder]; rfl
    have length : discarded.length = bypass :=
      List.length_take_of_le (Nat.le_of_lt (List.getElem?_eq_some_iff.mp found).choose)
    cases depth with
    | zero =>
      obtain ⟨original, compacted, previous, next, _, size, cells⟩ :=
        cut_preserves_survivor machine discarded kept older split
      rw [length] at previous next
      simpa only [savedHeap, Nat.add_zero, previous, next, Option.map_some] using
        (Option.Rel.some (r := EqualLive) ⟨size, cells⟩)
    | succ depth =>
      cases atDepth : older[depth]? with
      | none =>
        have absent : machine.choices[bypass + (depth + 1)]? = none := by
          rw [← List.getElem?_drop, remainder]
          simpa using atDepth
        simp only [savedHeap, Machine.backtrackTo, Machine.cut, remainder, absent, List.getElem?_cons_succ, atDepth]
        exact .none
      | some chosen =>
        let between := older.take depth
        let rest := older.drop (depth + 1)
        have lengthMiddle : between.length = depth :=
          List.length_take_of_le (Nat.le_of_lt (List.getElem?_eq_some_iff.mp atDepth).choose)
        have separated : machine.choices = discarded ++ kept :: (between ++ chosen :: rest) := by
          conv_lhs => rw [split]
          rw [← split_at_selected older depth atDepth]
        have chronological := List.Pairwise.drop (i := bypass) ordered
        rw [remainder] at chronological
        have age := (List.pairwise_cons.mp chronological).1 chosen (List.mem_of_getElem? atDepth)
        obtain ⟨original, compacted, previous, next, _, size, cells⟩ :=
          cut_preserves_older machine discarded between kept chosen rest separated age
        have originalDepth : (discarded ++ kept :: between).length = bypass + (depth + 1) := by
          simp only [List.length_append, List.length_cons, length, lengthMiddle]
        have compactDepth : (kept :: between).length = depth + 1 := by simp [lengthMiddle]
        rw [originalDepth] at previous
        rw [length, compactDepth] at next
        simpa only [savedHeap, previous, next, Option.map_some] using
          (Option.Rel.some (r := EqualLive) ⟨size, cells⟩)

/-- Choosing one checkpoint leaves exactly the older checkpoints that a
subsequent direct rollback would reach. -/
theorem older_backtrack_after_restore {machine restored : Machine Term} {depth : Nat}
    (ordered : OrderedChoices machine) (chosen : machine.backtrackTo depth = some restored) (olderDepth : Nat) :
    restored.backtrackTo olderDepth = machine.backtrackTo (depth + 1 + olderDepth) := by
  cases read : machine.choices[depth]? with
  | none => simp [Machine.backtrackTo, read] at chosen
  | some inner =>
    let newer := machine.choices.take depth
    let older := machine.choices.drop (depth + 1)
    have length : newer.length = depth :=
      List.length_take_of_le (Nat.le_of_lt (List.getElem?_eq_some_iff.mp read).choose)
    have shape : machine.choices = newer ++ inner :: older := split_at_selected _ _ read
    have run := backtrack_from_split machine newer inner older shape
    rw [length, chosen] at run
    have frame := Option.some.inj run
    subst restored
    cases olderRead : older[olderDepth]? with
    | none =>
      have absent : machine.choices[depth + 1 + olderDepth]? = none := by
        rw [← List.getElem?_drop]
        exact olderRead
      simp [Machine.backtrackTo, olderRead, absent]
    | some outer =>
      let between := older.take olderDepth
      let rest := older.drop (olderDepth + 1)
      have lengthMiddle : between.length = olderDepth :=
        List.length_take_of_le (Nat.le_of_lt (List.getElem?_eq_some_iff.mp olderRead).choose)
      have full : machine.choices = newer ++ inner :: (between ++ outer :: rest) := by
        conv_lhs => rw [shape]
        rw [← split_at_selected older olderDepth olderRead]
      have suffix := List.Pairwise.drop (i := depth) ordered
      have tail := List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp read).choose
      rw [(List.getElem?_eq_some_iff.mp read).choose_spec] at tail
      rw [tail] at suffix
      have age := (List.pairwise_cons.mp suffix).1 outer (List.mem_of_getElem? olderRead)
      have direct := nested_backtrack_is_direct machine newer between inner outer rest full age
      have targetDepth : (newer ++ inner :: between).length = depth + 1 + olderDepth := by
        simp only [List.length_append, List.length_cons, length, lengthMiddle]; omega
      rw [length, chosen, lengthMiddle, targetDepth] at direct
      exact direct

namespace Examples

def initial : Machine Nat := ⟨Heap.empty.allocate, []⟩
def older : ChoicePoint Nat := ⟨1, []⟩
def writable : Machine Nat := (initial.push.allocate).write 0 (.value 7)
def newer : ChoicePoint Nat := ⟨2, [(0, .value 7)]⟩
def current := writable.push.write 0 (.value 9)

theorem nested_choices_restore_both_earlier_values :
    (current.backtrackTo 0).map (fun state => state.heap.read 0) = some (some (.value 7)) ∧
      (current.backtrackTo 1).map (fun state => state.heap.read 0) = some (some .free) := ⟨rfl, rfl⟩

theorem reversing_chronological_intervals_loses_the_original_payload :
    (restore current.heap 1 [(0, .value 7), (0, .free)]).read 0 = some (.value 7) ∧
      (restore current.heap 1 [(0, .free), (0, .value 7)]).read 0 = some .free := ⟨rfl, rfl⟩

end Examples

#print axioms push_saves_current
#print axioms allocation_preserves_saved_heaps
#print axioms writing_preserves_saved_heaps
#print axioms nested_backtrack_is_direct
#print axioms cutting_preserves_saved_heaps
#print axioms older_backtrack_after_restore
#print axioms Examples.reversing_chronological_intervals_loses_the_original_payload

end Mettapedia.Machines.CellHeapSnapshots
