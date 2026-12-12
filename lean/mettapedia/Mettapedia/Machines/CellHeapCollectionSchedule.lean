module

public import Mettapedia.Machines.CellHeapHeadroom

/-!
# A repeated collection schedule for the ordered cell heap

A major checkpoint reserves at most a declared live-cell limit. A finite
allocation allowance covers the entire interval until the next major
checkpoint. Minor checkpoints promote their survivors but do not refill
this allowance: some of the cells they retain may already be unreachable.
Independent answer copies receive their own space allowance.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CellHeapCollectionSchedule

open OrderedCellHeap CellHeapTrail CellHeapReachability CellHeapCollection CellHeapHeldAnswers
open CellHeapHeadroom

variable {Label : Type}

theorem retained_below_frontier (mode : Mode) (state : Generations (TermNode Label)) (roots : Roots) :
    (mode.retained state roots).card ≤ state.machine.heap.top := by
  simpa only [Finset.card_range] using Finset.card_le_card
    (show mode.retained state roots ⊆ Finset.range state.machine.heap.top from fun slot kept =>
      Finset.mem_range.mpr ((mode.retained_iff state roots slot).mp kept).1)

noncomputable def minorYoung (state : Generations (TermNode Label)) (roots : Roots) : Finset Nat :=
  (Mode.minor.retained state roots).filter fun slot => state.oldLimit ≤ slot

/-- All allocated old cells are charged even if no saved or current root
can reach them. The young support uses the minor traversal's roots and
remembered set, not just the roots of a full collection. -/
theorem minor_checkpoint_exact (state : Generations (TermNode Label)) (roots : Roots) :
    (collect .minor state roots).state.machine.heap.top =
      min state.oldLimit state.machine.heap.top + (minorYoung state roots).card := by
  have split : (Mode.minor.retained state roots).filter (· < state.oldLimit) =
      Finset.range (min state.oldLimit state.machine.heap.top) := by
    ext slot
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_min, Mode.retained_iff]
    exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, Or.inl h.1⟩, h.1⟩⟩
  have total := Finset.card_filter_add_card_filter_not (s := Mode.minor.retained state roots)
    (fun slot => slot < state.oldLimit)
  rw [split, Finset.card_range] at total
  simpa only [collect_frontier, minorYoung, Nat.not_lt] using total.symm

/-- Execute a local action through the generational write barrier. A path
compression which makes a write is subject to the same barrier. -/
def perform (state : Generations (TermNode Label)) (action : LocalAction (TermNode Label)) :
    Generations (TermNode Label) :=
  match action with
  | .allocate => {state with machine := state.machine.allocate}
  | .write slot payload => state.write slot payload
  | .compress slot =>
    match state.machine.heap.read slot with
    | some (.alias direct) =>
      match derefFuel state.machine.heap state.machine.heap.top slot with
      | some root => if root = direct then state else state.write slot (.alias root)
      | none => state
    | _ => state

private theorem write_projection (state : Generations (TermNode Label)) (slot : Nat) (payload : Cell (TermNode Label)) :
    (state.write slot payload).machine = state.machine.write slot payload := by
  cases read : state.machine.heap.read slot <;> simp [Generations.write, Machine.write, read]

theorem perform_projection (state : Generations (TermNode Label)) (action : LocalAction (TermNode Label)) :
    (perform state action).machine = state.machine.perform action := by
  cases action with
  | allocate => rfl
  | write slot payload => exact write_projection state slot payload
  | compress slot =>
    cases stored : state.machine.heap.read slot with
    | none => simp [perform, Machine.perform, Machine.compress, stored]
    | some cell =>
      cases cell with
      | free => simp [perform, Machine.perform, Machine.compress, stored]
      | value term => simp [perform, Machine.perform, Machine.compress, stored]
      | «alias» direct =>
        cases reached : derefFuel state.machine.heap state.machine.heap.top slot with
        | none => simp [perform, Machine.perform, Machine.compress, stored, reached]
        | some root =>
          by_cases same : root = direct <;>
            simp [perform, Machine.perform, Machine.compress, stored, reached, same, write_projection]

theorem perform_preserves_barrier (state : Generations (TermNode Label)) (action : LocalAction (TermNode Label))
    (before : state.valid TermNode.children) : (perform state action).valid TermNode.children := by
  cases action with
  | allocate =>
    intro source target ⟨payload, stored, referenced⟩ old young
    change state.machine.heap.allocate.read source = some payload at stored
    by_cases endCell : source = state.machine.heap.top
    · rw [endCell, Heap.allocate_at_end] at stored
      have same := Option.some.inj stored
      subst payload
      exact (List.not_mem_nil referenced).elim
    · have allocated := Heap.read_bound stored
      rw [Heap.allocate_top] at allocated
      rw [Heap.allocate_preserves _ (by omega)] at stored
      exact before source target ⟨payload, stored, referenced⟩ old young
  | write slot payload => exact state.write_preserves_barrier TermNode.children before slot payload
  | compress slot =>
    cases stored : state.machine.heap.read slot with
    | none => simpa only [perform, stored] using before
    | some payload =>
      cases payload with
      | free => simpa only [perform, stored] using before
      | value _ => simpa only [perform, stored] using before
      | «alias» direct =>
        cases reached : derefFuel state.machine.heap state.machine.heap.top slot with
        | none => simpa only [perform, stored, reached] using before
        | some root =>
          by_cases unchanged : root = direct
          · simpa only [perform, stored, reached, unchanged, ite_true] using before
          · simpa only [perform, stored, reached, ite_eq_right unchanged] using
              state.write_preserves_barrier TermNode.children before slot (.alias root)

structure Limits where
  majorLive : Nat
  allocation : Nat
  detached : Nat

structure State (Label : Type) where
  generation : Generations (TermNode Label)
  roots : Roots
  holders : List (Holder Label)
  majorBase : Nat
  spent : Nat

def State.occupied (state : State Label) : Nat := state.generation.machine.heap.top + heldCells state.holders

def Within (limits : Limits) (state : State Label) : Prop :=
  state.majorBase ≤ limits.majorLive ∧ state.spent ≤ limits.allocation ∧
  heldCells state.holders ≤ limits.detached ∧ state.generation.machine.heap.top ≤ state.majorBase + state.spent

noncomputable def atCheckpoint (mode : Mode) (state : State Label) : State Label :=
  let saved := collect mode state.generation state.roots
  match mode with
  | .minor => {state with generation := saved.state, roots := saved.roots}
  | .major => {state with generation := saved.state, roots := saved.roots, majorBase := saved.retained.card, spent := 0}

theorem checkpoint_has_barrier (mode : Mode) (state : State Label)
    (before : state.generation.valid TermNode.children) (live : ReferencesLive state.generation.machine.heap) :
    (atCheckpoint mode state).generation.valid TermNode.children := by
  have keeps := collect_references_live mode state.generation state.roots before live
  cases mode <;> intro source target edge _ young <;> exact (young (keeps source target edge)).elim

inductive Action (Label : Type) where
  | advance (operation : LocalAction (TermNode Label))
  | enterChoice
  | commitChoices (bypassed : Nat)
  | backtrack (depth : Nat) (atSavedChoice : Roots)
  | roots (current : Roots)
  | hold (published : List Nat)
  | keepFirstHolders (count : Nat)
  | collect (mode : Mode)

/-- A conservative remembered set after restoring a saved heap. It need
not be the smallest set; rollback may restore edges absent immediately
before it, so keeping just the old edge trace would not suffice. -/
def restoredGeneration (old : Generations (TermNode Label)) (restored : Machine (TermNode Label)) :
    Generations (TermNode Label) :=
  let oldLimit := min old.oldLimit restored.heap.top
  ⟨restored, oldLimit, Finset.range oldLimit⟩

theorem restored_generation_has_barrier (old : Generations (TermNode Label)) (restored : Machine (TermNode Label)) :
    (restoredGeneration old restored).valid TermNode.children := by
  intro source _ _ before _
  exact Finset.mem_range.mpr before

theorem rollback_frontier {machine restored : Machine (TermNode Label)} {depth : Nat}
    (rolledBack : machine.backtrackTo depth = some restored) : restored.heap.top ≤ machine.heap.top := by
  cases chosen : machine.choices[depth]? with
  | none => simp [Machine.backtrackTo, chosen] at rolledBack
  | some choice =>
    simp only [Machine.backtrackTo, chosen, Option.map_some, Option.some.injEq] at rolledBack
    subst restored
    exact Nat.min_le_right _ _

inductive Step (limits : Limits) : State Label → Action Label → State Label → Prop where
  | advance {state operation} : state.spent + CellHeapHeadroom.allocation operation ≤ limits.allocation →
      Step limits state (.advance operation)
        {state with generation := perform state.generation operation, spent := state.spent + CellHeapHeadroom.allocation operation}
  | enterChoice {state} : Step limits state .enterChoice
      {state with generation := {state.generation with machine := state.generation.machine.push}}
  | commitChoices {state bypassed} : Step limits state (.commitChoices bypassed)
      {state with generation := state.generation.cut bypassed}
  | backtrack {state depth atSavedChoice restored} : state.generation.machine.backtrackTo depth = some restored →
      Step limits state (.backtrack depth atSavedChoice)
        {state with generation := restoredGeneration state.generation restored, roots := atSavedChoice}
  | setRoots {state roots} : Step limits state (.roots roots) {state with roots := roots}
  | hold {state published} :
      heldCells (detach state.generation.machine.heap published :: state.holders) ≤ limits.detached →
      Step limits state (.hold published) {state with holders := detach state.generation.machine.heap published :: state.holders}
  | keepFirst {state count} : Step limits state (.keepFirstHolders count) {state with holders := state.holders.take count}
  | minor {state} : Step limits state (.collect .minor) (atCheckpoint .minor state)
  | major {state} :
      (Mode.major.retained state.generation state.roots).card ≤ limits.majorLive →
      Step limits state (.collect .major) (atCheckpoint .major state)

theorem step_bounded {limits : Limits} {state next : State Label} {action : Action Label}
    (valid : Within limits state) (step : Step limits state action next) : Within limits next := by
  obtain ⟨baseline, charged, detached, bound⟩ := valid
  cases step with
  | @advance operation within =>
    refine ⟨baseline, within, detached, ?_⟩
    simp only [perform_projection, perform_frontier]
    omega
  | enterChoice => exact ⟨baseline, charged, detached, bound⟩
  | commitChoices => exact ⟨baseline, charged, detached, by simpa [Generations.cut] using bound⟩
  | backtrack rolledBack => exact ⟨baseline, charged, detached, (rollback_frontier rolledBack).trans bound⟩
  | setRoots => exact ⟨baseline, charged, detached, bound⟩
  | hold within => exact ⟨baseline, charged, within, bound⟩
  | @keepFirst count =>
    refine ⟨baseline, charged, ?_, bound⟩
    apply Nat.le_trans _ detached
    simp only [heldCells, List.map_take]
    have split := congrArg List.sum (List.take_append_drop count (state.holders.map fun holder => holder.cells.length))
    rw [List.sum_append] at split
    omega
  | minor =>
    exact ⟨baseline, charged, detached, (retained_below_frontier .minor state.generation state.roots).trans bound⟩
  | major within =>
    refine ⟨within, Nat.zero_le _, detached, ?_⟩
    change (Mode.major.retained state.generation state.roots).card ≤ (Mode.major.retained state.generation state.roots).card + 0
    omega

inductive Run (limits : Limits) : State Label → List (Action Label) → State Label → Prop where
  | nil (state : State Label) : Run limits state [] state
  | cons {initial middle final action actions} :
      Step limits initial action middle → Run limits middle actions final →
      Run limits initial (action :: actions) final

theorem Run.append {limits : Limits} {initial middle final : State Label} {left right : List (Action Label)}
    (first : Run limits initial left middle) (rest : Run limits middle right final) :
    Run limits initial (left ++ right) final := by
  induction first with
  | nil _ => exact rest
  | cons first _ later => exact .cons first (later rest)

theorem run_bounded {limits : Limits} {initial final : State Label} {actions : List (Action Label)}
    (valid : Within limits initial) (run : Run limits initial actions final) : Within limits final := by
  induction run with
  | nil => exact valid
  | cons step _ later => exact later (step_bounded valid step)

theorem physical_cell_bound {limits : Limits} {initial final : State Label} {actions : List (Action Label)}
    (valid : Within limits initial) (run : Run limits initial actions final) :
    final.occupied ≤ limits.majorLive + limits.allocation + limits.detached := by
  have ⟨baseline, charged, detached, bound⟩ := run_bounded valid run
  unfold State.occupied
  omega

theorem run_take {limits : Limits} {initial final : State Label} {actions : List (Action Label)}
    (run : Run limits initial actions final) (count : Nat) : ∃ reached, Run limits initial (actions.take count) reached := by
  induction run generalizing count with
  | nil state => exact ⟨state, by simpa using (Run.nil (limits := limits) state)⟩
  | cons step _ later =>
    cases count with
    | zero => exact ⟨_, .nil _⟩
    | succ rest =>
      obtain ⟨reached, taken⟩ := later rest
      exact ⟨reached, .cons step taken⟩

theorem every_prefix_is_bounded {limits : Limits} {initial final : State Label} {actions : List (Action Label)}
    (valid : Within limits initial) (run : Run limits initial actions final) (count : Nat) :
    ∃ reached, Run limits initial (actions.take count) reached ∧
      reached.occupied ≤ limits.majorLive + limits.allocation + limits.detached := by
  obtain ⟨reached, walked⟩ := run_take run count
  exact ⟨reached, walked, physical_cell_bound valid walked⟩

theorem no_allocation_after_minor {limits : Limits} {state : State Label}
    (spent : limits.allocation ≤ state.spent) :
    ¬∃ next, Step limits (atCheckpoint .minor state) (.advance .allocate) next := by
  rintro ⟨_, step⟩
  cases step with
  | advance guard =>
    change state.spent + 1 ≤ limits.allocation at guard
    omega

/-- Keeping the first saved payload for each distinct cell gives a bound
per choice interval and restores the same heap at its saved mark. This is
independent of how often the same old cell was written. -/
theorem coalesced_interval_bound (choice : ChoicePoint (TermNode Label))
    (within : ∀ entry ∈ choice.undo, entry.1 < choice.heapMark) :
    (MarkedUndoLog.coalesce choice.undo).length ≤ choice.heapMark ∧
      ∀ heap, restore heap choice.heapMark (MarkedUndoLog.coalesce choice.undo) = restore heap choice.heapMark choice.undo := by
  let slots := (MarkedUndoLog.coalesce choice.undo).map Prod.fst
  have distinct : slots.Nodup := by
    simpa only [slots, List.nodup_iff_pairwise_ne, List.pairwise_map, MarkedUndoLog.coalesce] using
      MarkedUndoLog.coalesceFrom_distinct_slots choice.undo []
  have range : slots.toFinset ⊆ Finset.range choice.heapMark := by
    intro slot present
    obtain ⟨entry, saved, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp present)
    exact Finset.mem_range.mpr (within entry ((MarkedUndoLog.coalesceFrom_sublist choice.undo []).subset saved))
  refine ⟨?_, fun heap => by simp only [restore, MarkedUndoLog.rollback_coalesce]⟩
  simpa only [List.toFinset_card_of_nodup distinct, slots, Finset.card_range, List.length_map] using Finset.card_le_card range

def coalescedTrail (choices : List (ChoicePoint (TermNode Label))) : Undo (TermNode Label) :=
  trail (choices.map fun choice => {choice with undo := MarkedUndoLog.coalesce choice.undo})

/-- Choice depth and the allocated frontier independently limit compacted
undo records. Merely bounding the heap frontier cannot bound choice depth. -/
theorem coalesced_history_bound (choices : List (ChoicePoint (TermNode Label))) (frontier : Nat)
    (marks : ∀ choice ∈ choices, choice.heapMark ≤ frontier)
    (entries : ∀ choice ∈ choices, ∀ entry ∈ choice.undo, entry.1 < choice.heapMark) :
    (coalescedTrail choices).length ≤ choices.length * frontier := by
  induction choices with
  | nil => simp [coalescedTrail, trail]
  | cons first rest ih =>
    have tail := ih (fun choice seen => marks choice (List.mem_cons_of_mem _ seen))
      (fun choice seen => entries choice (List.mem_cons_of_mem _ seen))
    have saving := (coalesced_interval_bound first (entries first List.mem_cons_self)).1.trans
      (marks first List.mem_cons_self)
    change (trail ({first with undo := MarkedUndoLog.coalesce first.undo} :: _)).length ≤ _
    rw [trail_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add tail saving

namespace Examples

def limits : Limits := ⟨1, 1, 0⟩

def first : State Nat :=
  ⟨⟨⟨Heap.empty.allocate, []⟩, 1, ∅⟩, ⟨[], [], []⟩, [], 1, 0⟩

def allocated : State Nat :=
  {first with generation := perform first.generation .allocate, spent := 1}

noncomputable def minor := atCheckpoint .minor allocated

noncomputable def major := atCheckpoint .major minor

theorem nothing_is_reachable (state : Generations (TermNode Nat)) (empty : state.machine.choices = []) :
    Mode.major.retained state ⟨[], [], []⟩ = ∅ := by
  ext slot
  constructor
  · intro kept
    obtain ⟨_, root, visible, _⟩ := (Mode.retained_iff .major state ⟨[], [], []⟩ slot).mp kept
    simp [Roots.all, Roots.current, trailRoots, empty, trail] at visible
  · simp

theorem the_minor_keeps_an_unreachable_old_cell : 0 < minor.generation.machine.heap.top := by
  change 0 < (Mode.minor.retained allocated.generation allocated.roots).card
  exact Finset.card_pos.mpr ⟨0, (Mode.retained_iff _ _ _ _).mpr (by exact ⟨by decide, Or.inl (by decide)⟩)⟩

theorem the_next_major_reclaims_the_old_cell : major.generation.machine.heap.top = 0 := by
  change (Mode.major.retained minor.generation ⟨[], [], []⟩).card = 0
  rw [nothing_is_reachable minor.generation rfl, Finset.card_empty]

theorem the_minor_does_not_buy_a_new_allocation :
    ¬∃ next, Step limits minor (.advance .allocate) next :=
  no_allocation_after_minor (by decide : limits.allocation ≤ allocated.spent)

noncomputable def after : State Nat :=
  {major with generation := perform major.generation .allocate, spent := 1}

theorem successive_checkpoints_admit_the_next_window :
    Run limits first [.advance .allocate, .collect .minor, .collect .major, .advance .allocate] after ∧
      after.occupied ≤ 2 := by
  have run : Run limits first [.advance .allocate, .collect .minor, .collect .major, .advance .allocate] after := by
    apply Run.cons (middle := allocated) (.advance (by decide))
    apply Run.cons (middle := minor) .minor
    apply Run.cons (middle := major)
    · exact .major (by change major.generation.machine.heap.top ≤ 1; rw [the_next_major_reclaims_the_old_cell]; decide)
    · exact .cons (.advance (by decide)) (.nil _)
  have initial : Within limits first := ⟨by decide, by decide, by decide, by decide⟩
  exact ⟨run, physical_cell_bound initial run⟩

theorem an_abandoned_branch_restores_cells_without_refilling_the_allowance :
    ∃ reached, Run limits first [.enterChoice, .advance .allocate, .backtrack 0 first.roots] reached ∧
      reached.generation.machine.heap.top = first.generation.machine.heap.top ∧ reached.spent = limits.allocation := by
  let opened := {first with generation := {first.generation with machine := first.generation.machine.push}}
  let branch := {opened with generation := perform opened.generation .allocate, spent := 1}
  obtain ⟨restored, rolledBack, _, sameTop, _⟩ := backtrack_interval_exact first.generation.machine [.allocate]
  have rolled : branch.generation.machine.backtrackTo 0 = some restored := rolledBack
  refine ⟨{branch with generation := restoredGeneration branch.generation restored, roots := first.roots}, ?_, sameTop, rfl⟩
  exact .cons .enterChoice (.cons (Step.advance (state := opened) (operation := .allocate) (by decide))
    (.cons (.backtrack rolled) (.nil _)))

def writeAgain : LocalAction (TermNode Nat) := .write 0 (.value ⟨7, []⟩)

def afterWrites : Nat → State Nat
  | 0 => {first with generation := {first.generation with machine := first.generation.machine.push}}
  | count + 1 =>
      let active := afterWrites count
      {active with generation := perform active.generation writeAgain}

theorem writes_spend_no_cell_allowance (count : Nat) : (afterWrites count).spent = 0 := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih

theorem writes_schedule (count : Nat) :
    Run limits first (.enterChoice :: List.replicate count (.advance writeAgain)) (afterWrites count) := by
  induction count with
  | zero => exact .cons .enterChoice (.nil _)
  | succ count earlier =>
    have one : Step limits (afterWrites count) (.advance writeAgain) (afterWrites (count + 1)) := by
      have guard : (afterWrites count).spent + allocation writeAgain ≤ limits.allocation := by
        rw [writes_spend_no_cell_allowance]
        decide
      simpa only [afterWrites, allocation, writeAgain, Nat.add_zero] using Step.advance (limits := limits) guard
    rw [List.replicate_succ', ← List.cons_append]
    exact earlier.append (.cons one (.nil _))

theorem writes_history (count : Nat) :
    let current := (afterWrites count).generation.machine
    current.heap.top = 1 ∧ ∃ choice, current.choices = [choice] ∧ choice.heapMark = 1 ∧ choice.undo.length = count := by
  induction count with
  | zero => exact ⟨rfl, _, rfl, rfl, rfl⟩
  | succ count ih =>
    let current := (afterWrites count).generation.machine
    obtain ⟨height, choice, stack, mark, recorded⟩ := ih
    have known : current.heap.read 0 = some (current.heap.cells 0) := by
      have allocated : 0 < current.heap.top := by rw [show current.heap.top = 1 from height]; decide
      exact ite_eq_left allocated
    have grew : (current.write 0 (.value ⟨7, []⟩)).choices = [choice.record 0 (current.heap.cells 0)] := by
      have stack' : current.choices = [choice] := stack
      simp only [Machine.write, known, stack']
    change let next := (perform (afterWrites count).generation writeAgain).machine
      next.heap.top = 1 ∧ ∃ choice, next.choices = [choice] ∧ choice.heapMark = 1 ∧ choice.undo.length = count + 1
    simp only [perform_projection, Machine.perform, writeAgain, Machine.write_frontier]
    exact ⟨height, _, grew, by simp [mark], by simp [ChoicePoint.record, mark, recorded]⟩

/-- A bound on cell occupancy alone is not a bound on total storage. -/
theorem even_one_cell_can_carry_arbitrarily_much_uncoalesced_undo (count : Nat) :
    ∃ reached, Run limits first (.enterChoice :: List.replicate count (.advance writeAgain)) reached ∧
      reached.occupied = 1 ∧ (trail reached.generation.machine.choices).length = count := by
  have holders : (afterWrites count).holders = [] := by
    induction count with
    | zero => rfl
    | succ count ih => exact ih
  obtain ⟨height, _, stack, _, recorded⟩ := writes_history count
  exact ⟨afterWrites count, writes_schedule count, by simp [State.occupied, height, holders, heldCells],
    by simp [stack, recorded]⟩

end Examples

#print axioms minor_checkpoint_exact
#print axioms perform_projection
#print axioms restored_generation_has_barrier
#print axioms step_bounded
#print axioms physical_cell_bound
#print axioms every_prefix_is_bounded
#print axioms no_allocation_after_minor
#print axioms coalesced_interval_bound
#print axioms coalesced_history_bound
#print axioms Examples.the_minor_keeps_an_unreachable_old_cell
#print axioms Examples.the_next_major_reclaims_the_old_cell
#print axioms Examples.successive_checkpoints_admit_the_next_window
#print axioms Examples.an_abandoned_branch_restores_cells_without_refilling_the_allowance
#print axioms Examples.even_one_cell_can_carry_arbitrarily_much_uncoalesced_undo

end Mettapedia.Machines.CellHeapCollectionSchedule
