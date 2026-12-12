module

public import Mettapedia.Machines.CellHeapEnvSteps
public import Mettapedia.Machines.CellHeapSnapshots

/-!
# The cell choice stack represents nested saved environments

The reference machine saves a whole finite environment at each choice.
The cell machine saves a mark and records only writes that matter to
rollback. Their invariant relates each saved environment to the result of
executing the corresponding undo, not to the current values of its cells.
This compares nested retries; it does not make discarded choices resumable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CellHeapControlState

open OrderedCellHeap CellHeapTrail CellHeapEnvironment CellHeapEnvSteps CellHeapSnapshots FiniteBindingEnvironment

universe u
variable {Term : Type u}

def marks (machine : Machine Term) : List Nat := machine.choices.map ChoicePoint.heapMark

def MarksOrdered (machine : Machine Term) : Prop := (marks machine).Pairwise (fun newer older => older ≤ newer)
def MarksFit (machine : Machine Term) : Prop := ∀ height ∈ marks machine, height ≤ machine.heap.top

theorem marks_ordered_iff (machine : Machine Term) : MarksOrdered machine ↔ OrderedChoices machine := by
  simp [MarksOrdered, OrderedChoices, marks, List.pairwise_map]

theorem mark_fits {machine : Machine Term} (bounds : MarksFit machine) (choice : ChoicePoint Term)
    (present : choice ∈ machine.choices) : choice.heapMark ≤ machine.heap.top :=
  bounds _ (List.mem_map_of_mem present)

def HeapMatches (heap : Heap Term) (env : FiniteEnv Term) : Prop := Backwards heap ∧ Represents heap env

theorem HeapMatches.transport {before after : Heap Term} {env : FiniteEnv Term}
    (related : HeapMatches before env) (retained : EqualLive after before) : HeapMatches after env := by
  refine ⟨?_, related.2.of_equal_heap_reads retained.1.symm (fun slot => (retained.2 slot).symm)⟩
  intro source target edge
  exact related.1 source target ((retained.2 source).symm.trans edge)

theorem relocate_saved_read {before after : Option (Heap Term)} {env : Option (FiniteEnv Term)}
    (retained : Option.Rel EqualLive after before) (related : Option.Rel HeapMatches before env) :
    Option.Rel HeapMatches after env := by
  cases retained with
  | none => cases related; exact .none
  | some snapshot => cases related with
    | some original => exact .some (original.transport snapshot)

def applyEdit (state : EnvironmentMachine Term) (edit : Edit Term) : Option (EnvironmentMachine Term) :=
  (edit.onEnv state.current).map fun reached => ⟨reached, state.choices⟩

structure Matches (machine : Machine Term) (state : EnvironmentMachine Term) : Prop where
  current : Related machine state.current
  stackSize : machine.choices.length = state.choices.length
  ordered : MarksOrdered machine
  bounded : MarksFit machine
  saved : ∀ depth, Option.Rel HeapMatches (savedHeap machine depth) state.choices[depth]?

/-- Read the saved alternative, not the current cell at a reused address. -/
theorem saved_observation_exact {machine : Machine Term} {state : EnvironmentMachine Term}
    (related : Matches machine state) (depth : Nat) (names : List Nat) :
    (savedHeap machine depth).map (fun heap => names.map (observe heap)) =
      state.savedRead depth names := by
  unfold EnvironmentMachine.savedRead
  have pair := related.saved depth
  generalize savedHeap machine depth = physical at pair ⊢
  generalize state.choices[depth]? = logical at pair ⊢
  cases pair with
  | none => rfl
  | some saved =>
    exact congrArg some (List.map_congr_left fun name _ => observe_eq_lookup saved.1 saved.2 name)

/-- A local edit may change the current substitution, but cannot change
any saved substitution. Newly allocated cells are outside every old mark. -/
structure StableChoices (before after : Machine Term) : Prop where
  heights : marks after = marks before
  frontier : before.heap.top ≤ after.heap.top
  snapshots : ∀ depth, Option.Rel EqualLive (savedHeap after depth) (savedHeap before depth)

theorem StableChoices.refl (machine : Machine Term) : StableChoices machine machine := by
  refine ⟨rfl, Nat.le_refl _, ?_⟩
  intro depth
  cases savedHeap machine depth with
  | none => exact .none
  | some heap => exact .some (.refl heap)

theorem allocation_keeps_choices (machine : Machine Term) (bounded : MarksFit machine) :
    StableChoices machine machine.allocate :=
  ⟨rfl, Nat.le_succ _, fun depth => allocation_preserves_saved_heaps machine depth (mark_fits bounded)⟩

theorem writing_keeps_choices (machine : Machine Term) (ordered : MarksOrdered machine)
    (slot : Nat) (value : Cell Term) : StableChoices machine (machine.write slot value) := by
  cases stored : machine.heap.read slot with
  | none => simpa only [Machine.write, stored] using StableChoices.refl machine
  | some old =>
    have height : machine.heap.top ≤ (machine.write slot value).heap.top := by simp
    cases stack : machine.choices with
    | nil =>
      refine ⟨?_, height, ?_⟩
      · simp [marks, Machine.write, stored, stack]
      · intro depth
        simp only [savedHeap, Machine.write, stored, stack, Machine.backtrackTo, List.getElem?_nil]
        exact .none
    | cons youngest older =>
      have ages := (marks_ordered_iff machine).mp ordered
      rw [OrderedChoices, stack, List.pairwise_cons] at ages
      refine ⟨by simp [marks, Machine.write, stored, stack], height, ?_⟩
      exact writing_preserves_saved_heaps machine youngest older stack ages.1 stored value

theorem edit_keeps_choices {before after : Machine Term} {edit : Edit Term}
    (ordered : MarksOrdered before) (bounded : MarksFit before) (ran : edit.onHeap before = some after) :
    StableChoices before after := by
  cases edit with
  | allocate =>
    cases ran
    exact allocation_keeps_choices before bounded
  | assign slot value =>
    simp only [Edit.onHeap] at ran
    split at ran
    · cases ran
      exact writing_keeps_choices before ordered slot _
    · cases ran
  | identify left right =>
    simp only [Edit.onHeap] at ran
    split at ran
    · cases ran
      unfold linkRepresentatives
      split
      · exact writing_keeps_choices before ordered right _
      · split
        · exact writing_keeps_choices before ordered left _
        · exact .refl before
    · cases ran
  | compress slot =>
    cases ran
    rcases compress_self_or_write before slot with unchanged | ⟨_, changed⟩
    · rw [unchanged]; exact .refl before
    · rw [changed]; exact writing_keeps_choices before ordered slot _

theorem edit_preserves_matches {machine : Machine Term} {state : EnvironmentMachine Term}
    (before : Matches machine state) (edit : Edit Term) :
    Option.Rel Matches (edit.onHeap machine) (applyEdit state edit) := by
  have paired := edit_simulates before.current edit
  unfold applyEdit
  cases h : edit.onHeap machine <;> cases e : edit.onEnv state.current <;> rw [h, e] at paired
  · exact .none
  · cases paired
  · cases paired
  · cases paired with
    | some reaches =>
      have saved := edit_keeps_choices before.ordered before.bounded h
      have size := congrArg List.length saved.heights
      simp only [marks, List.length_map] at size
      exact .some ⟨reaches, size.trans before.stackSize,
        by rw [MarksOrdered, saved.heights]; exact before.ordered,
        by
          intro mark present
          rw [saved.heights] at present
          exact Nat.le_trans (before.bounded mark present) saved.frontier,
        fun depth => relocate_saved_read (saved.snapshots depth) (before.saved depth)⟩

theorem push_preserves_matches {machine : Machine Term} {state : EnvironmentMachine Term}
    (before : Matches machine state) : Matches machine.push state.push := by
  refine ⟨before.current, by simp [Machine.push, EnvironmentMachine.push, before.stackSize], ?_, ?_, ?_⟩
  · exact List.pairwise_cons.mpr ⟨fun mark present => before.bounded mark present, before.ordered⟩
  · intro mark present
    change mark ∈ machine.heap.top :: marks machine at present
    rcases List.mem_cons.mp present with same | other
    · rw [same]; exact Nat.le_refl _
    · exact before.bounded mark other
  · intro depth
    cases depth with
    | zero =>
      simp only [savedHeap, push_saves_current, EnvironmentMachine.push, List.getElem?_cons_zero, Option.map_some]
      exact .some before.current
    | succ depth =>
      simpa only [savedHeap, push_preserves_outer, EnvironmentMachine.push, List.getElem?_cons_succ] using before.saved depth

theorem cut_preserves_matches {machine : Machine Term} {state : EnvironmentMachine Term}
    (before : Matches machine state) (bypass : Nat) : Matches (machine.cut bypass) (state.cut bypass) := by
  have height : marks (machine.cut bypass) = (marks machine).drop bypass := cut_marks machine bypass
  have width := congrArg List.length height
  have current : Related (machine.cut bypass) state.current := by simpa only [Related, cut_keeps_current_cells] using before.current
  refine ⟨current, ?_, ?_, ?_, ?_⟩
  · simpa only [marks, List.length_map, List.length_drop, EnvironmentMachine.cut, before.stackSize] using width
  · rw [MarksOrdered, height]
    exact List.Pairwise.drop before.ordered
  · intro mark present
    rw [height] at present
    rw [cut_keeps_current_cells]
    exact before.bounded mark (List.mem_of_mem_drop present)
  · intro depth
    rw [EnvironmentMachine.cut, List.getElem?_drop]
    exact relocate_saved_read (cutting_preserves_saved_heaps machine ((marks_ordered_iff machine).mp before.ordered) bypass depth)
      (before.saved (bypass + depth))

private theorem backtrack_shape {machine restored : Machine Term} {depth : Nat}
    (ran : machine.backtrackTo depth = some restored) :
    ∃ checkpoint, machine.choices[depth]? = some checkpoint ∧
      restored.choices = machine.choices.drop (depth + 1) ∧
      restored.heap.top = min checkpoint.heapMark machine.heap.top := by
  unfold Machine.backtrackTo at ran
  cases read : machine.choices[depth]? with
  | none => simp [read] at ran
  | some checkpoint =>
    simp only [read, Option.map_some, Option.some.injEq] at ran
    subst restored
    exact ⟨checkpoint, rfl, rfl, rfl⟩

/-- Restoring any checkpoint consumes it and all younger choices in both
machines. Invalid depths decline identically. -/
theorem backtrack_preserves_matches {machine : Machine Term} {state : EnvironmentMachine Term}
    (before : Matches machine state) (depth : Nat) :
    Option.Rel Matches (machine.backtrackTo depth) (state.backtrack depth) := by
  have paired := before.saved depth
  unfold savedHeap at paired
  unfold EnvironmentMachine.backtrack
  cases h : machine.backtrackTo depth <;> cases e : state.choices[depth]? <;>
    simp only [h, e, Option.map_none, Option.map_some] at paired
  · exact .none
  · cases paired
  · cases paired
  · rename_i restored remembered
    cases paired with
    | some current =>
      obtain ⟨selected, read, stack, frontier⟩ := backtrack_shape h
      have order := (marks_ordered_iff machine).mp before.ordered
      have restoredOrder : OrderedChoices restored := by
        rw [OrderedChoices, stack]
        exact List.Pairwise.drop order
      have fits := mark_fits before.bounded selected (List.mem_of_getElem? read)
      have top : restored.heap.top = selected.heapMark := frontier.trans (Nat.min_eq_left fits)
      have suffix := List.Pairwise.drop (i := depth) order
      have split := List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp read).choose
      rw [(List.getElem?_eq_some_iff.mp read).choose_spec] at split
      rw [split] at suffix
      have age := (List.pairwise_cons.mp suffix).1
      refine .some ⟨current, by simp [stack, before.stackSize],
        (marks_ordered_iff restored).mpr restoredOrder, ?_, ?_⟩
      · intro height present
        obtain ⟨choice, member, rfl⟩ := List.mem_map.mp present
        rw [top]
        exact age choice (stack ▸ member)
      · intro olderDepth
        have direct := older_backtrack_after_restore order h olderDepth
        simpa only [savedHeap, direct, List.getElem?_drop] using before.saved (depth + 1 + olderDepth)

#print axioms edit_preserves_matches
#print axioms saved_observation_exact
#print axioms push_preserves_matches
#print axioms cut_preserves_matches
#print axioms backtrack_preserves_matches

end Mettapedia.Machines.CellHeapControlState
