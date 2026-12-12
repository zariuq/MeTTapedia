module

public import Mettapedia.Machines.OrderedCellHeap

/-!
# Conditional undo on a logical cell heap

Each choice owns a chronological interval of saved payloads. The intervals
are a partition of one trail, not independent backtracking stores. A write
to a cell allocated after the latest choice needs no record for that choice.
A cut absorbs the bypassed intervals into the surviving one, retaining
the history of cells that will survive its reset.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CellHeapTrail

open OrderedCellHeap

universe u
variable {Term : Type u}

abbrev Undo (Term : Type u) := List (Nat × Cell Term)

structure ChoicePoint (Term : Type u) where
  heapMark : Nat
  undo : Undo Term

structure Machine (Term : Type u) where
  heap : Heap Term
  /-- Most recently entered choice first. -/
  choices : List (ChoicePoint Term)

def trail (choices : List (ChoicePoint Term)) : Undo Term :=
  choices.reverse.flatMap ChoicePoint.undo

theorem trail_append (newer older : List (ChoicePoint Term)) :
    trail (newer ++ older) = trail older ++ trail newer := by
  simp only [trail, List.reverse_append, List.flatMap_append]

@[simp] theorem trail_single (choice : ChoicePoint Term) : trail [choice] = choice.undo := by
  simp [trail]

theorem trail_cons (front : ChoicePoint Term) (older : List (ChoicePoint Term)) :
    trail (front :: older) = trail older ++ front.undo := by
  simpa only [List.singleton_append, trail_single] using trail_append [front] older

def ChoicePoint.record (choice : ChoicePoint Term) (slot : Nat) (prior : Cell Term) : ChoicePoint Term :=
  if slot < choice.heapMark then { choice with undo := choice.undo ++ [(slot, prior)] }
  else choice

@[simp] theorem ChoicePoint.record_mark (choice : ChoicePoint Term) (slot : Nat) (prior : Cell Term) :
    (choice.record slot prior).heapMark = choice.heapMark := by
  simp only [record]; split <;> rfl

theorem ChoicePoint.records_iff (choice : ChoicePoint Term) (slot : Nat) (prior : Cell Term) :
    choice.undo.length < (choice.record slot prior).undo.length ↔ slot < choice.heapMark := by
  by_cases below : slot < choice.heapMark <;> simp [record, below]

def Machine.push (machine : Machine Term) : Machine Term :=
  { machine with choices := ⟨machine.heap.top, []⟩ :: machine.choices }

def Machine.allocate (machine : Machine Term) : Machine Term :=
  { machine with heap := machine.heap.allocate }

/-- Binding and compression use the same reversible write. Addresses outside
the currently allocated prefix are not writable. -/
def Machine.write (machine : Machine Term) (slot : Nat) (next : Cell Term) : Machine Term :=
  match machine.heap.read slot with
  | none => machine
  | some prior =>
    ⟨machine.heap.write slot next,
      match machine.choices with
      | [] => []
      | choice :: older => choice.record slot prior :: older⟩

/-- Shorten a nontrivial alias path through the same checked write as a
binding. A direct link already at its representative needs no write. -/
def Machine.compress (machine : Machine Term) (slot : Nat) : Machine Term :=
  match machine.heap.read slot with
  | some (.alias direct) =>
    match derefFuel machine.heap machine.heap.top slot with
    | none => machine
    | some root => if root = direct then machine else machine.write slot (.alias root)
  | _ => machine

theorem compress_self_or_write (machine : Machine Term) (slot : Nat) :
    machine.compress slot = machine ∨ ∃ root, machine.compress slot = machine.write slot (.alias root) := by
  unfold Machine.compress
  split
  · split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

@[simp] theorem Machine.write_frontier (machine : Machine Term) (slot : Nat) (next : Cell Term) :
    (machine.write slot next).heap.top = machine.heap.top := by
  unfold Machine.write
  split <;> rfl

@[simp] theorem Machine.compress_frontier (machine : Machine Term) (slot : Nat) :
    (machine.compress slot).heap.top = machine.heap.top := by
  rcases compress_self_or_write machine slot with unchanged | ⟨_, shortcut⟩
  · rw [unchanged]
  · rw [shortcut, Machine.write_frontier]

theorem compress_resolves_iff (machine : Machine Term) (slot : Nat)
    (oriented : Backwards machine.heap) (start root : Nat) :
    Resolves (machine.compress slot).heap start root ↔ Resolves machine.heap start root := by
  unfold Machine.compress
  split
  · rename_i direct stored
    split
    · rfl
    · rename_i representative arrived
      split
      · rfl
      · simp only [Machine.write, stored]
        exact resolves_shortcut_iff (backwards_live oriented) (backwards_acyclic oriented) stored
          (derefFuel_sound arrived)
  · rfl

theorem compress_records_prior_alias (machine : Machine Term) (choice : ChoicePoint Term)
    (older : List (ChoicePoint Term)) (head : machine.choices = choice :: older)
    {slot direct root : Nat} (stored : machine.heap.read slot = some (.alias direct))
    (resolves : derefFuel machine.heap machine.heap.top slot = some root) (shortcut : root ≠ direct) :
    (machine.compress slot).choices = choice.record slot (.alias direct) :: older := by
  simp only [Machine.compress, stored, resolves, ite_eq_right shortcut, Machine.write, head]

def Machine.trailMark (machine : Machine Term) (depth : Nat) : Nat :=
  (trail (machine.choices.drop (depth + 1))).length

theorem Machine.trail_suffix (machine : Machine Term) (depth : Nat) :
    (trail machine.choices).drop (machine.trailMark depth) = trail (machine.choices.take (depth + 1)) := by
  have whole := trail_append (machine.choices.take (depth + 1)) (machine.choices.drop (depth + 1))
  rw [List.take_append_drop] at whole
  simp [Machine.trailMark, whole]

def restore (heap : Heap Term) (mark : Nat) (undo : Undo Term) : Heap Term :=
  { heap.rewind mark with cells := MarkedUndoLog.rollback undo heap.cells }

/-- Consume the chosen alternative, unwinding its interval and all younger
intervals, then reset the allocation frontier. -/
def Machine.backtrackTo (machine : Machine Term) (depth : Nat) : Option (Machine Term) :=
  machine.choices[depth]?.map fun chosen =>
    ⟨restore machine.heap chosen.heapMark (trail (machine.choices.take (depth + 1))),
      machine.choices.drop (depth + 1)⟩

def ChoicePoint.absorb (survivor : ChoicePoint Term) (bypassed : List (ChoicePoint Term)) : ChoicePoint Term :=
  let history := survivor.undo ++ trail bypassed
  { survivor with undo := MarkedUndoLog.retainLive (fun slot => decide (slot < survivor.heapMark)) history }

def Machine.cut (machine : Machine Term) (bypass : Nat) : Machine Term :=
  match machine.choices.drop bypass with
  | [] => { machine with choices := [] }
  | survivor :: older =>
    { machine with choices := survivor.absorb (machine.choices.take bypass) :: older }

private theorem cells_of_read {heap : Heap Term} {slot : Nat} {value : Cell Term}
    (readout : heap.read slot = some value) : heap.cells slot = value := by
  simpa [Heap.read, heap.read_bound readout] using readout

/-- A write to a protected cell records its exact old payload; a write to any
other cell cannot change the selected slot's restored value. -/
theorem rollback_write_below_mark (heap : Heap Term) (choice : ChoicePoint Term)
    {slot watched : Nat} {prior : Cell Term} (stored : heap.read slot = some prior)
    (fresh : Cell Term) (inside : watched < choice.heapMark) :
    MarkedUndoLog.rollback (choice.record slot prior).undo (heap.write slot fresh).cells watched =
      MarkedUndoLog.rollback choice.undo heap.cells watched := by
  by_cases record : slot < choice.heapMark
  · simp only [ChoicePoint.record, ite_eq_left record, MarkedUndoLog.rollback_append]
    apply MarkedUndoLog.rollback_congr_at
    by_cases hit : watched = slot
    · simp [MarkedUndoLog.rollback, MarkedUndoLog.restore, Heap.write, hit, cells_of_read stored]
    · simp [MarkedUndoLog.rollback, MarkedUndoLog.restore, Heap.write, hit]
  · simp only [ChoicePoint.record, ite_eq_right record]
    apply MarkedUndoLog.rollback_congr_at
    have miss : watched ≠ slot := fun same => record (same ▸ inside)
    simp [Heap.write, MarkedUndoLog.restore, miss]

inductive LocalAction (Term : Type u) where
  | allocate
  | write (slot : Nat) (payload : Cell Term)
  | compress (slot : Nat)

def Machine.perform (machine : Machine Term) : LocalAction Term → Machine Term
  | .allocate => machine.allocate
  | .write slot payload => machine.write slot payload
  | .compress slot => machine.compress slot

def Machine.performAll (machine : Machine Term) (actions : List (LocalAction Term)) : Machine Term :=
  actions.foldl Machine.perform machine

/-- Induction invariant against an independent saved snapshot. It specifies
only the top choice's protected prefix, not the discarded heap suffix. -/
private def Remembers (machine : Machine Term) (snapshot : Heap Term)
    (older : List (ChoicePoint Term)) : Prop :=
  ∃ choice, machine.choices = choice :: older ∧ choice.heapMark = snapshot.top ∧
    snapshot.top ≤ machine.heap.top ∧
    ∀ watched < snapshot.top, MarkedUndoLog.rollback choice.undo machine.heap.cells watched = snapshot.cells watched

private theorem push_remembers (machine : Machine Term) : Remembers machine.push machine.heap machine.choices :=
  ⟨⟨machine.heap.top, []⟩, rfl, rfl, Nat.le_refl _, fun _ _ => rfl⟩

private theorem write_remembers {machine : Machine Term} {snapshot : Heap Term}
    {older : List (ChoicePoint Term)} (invariant : Remembers machine snapshot older) (slot : Nat)
    (payload : Cell Term) : Remembers (machine.write slot payload) snapshot older := by
  obtain ⟨choice, head, mark, bound, restored⟩ := invariant
  cases stored : machine.heap.read slot with
  | none =>
    simpa only [Machine.write, stored] using
      (show Remembers machine snapshot older from ⟨choice, head, mark, bound, restored⟩)
  | some previous =>
    simp only [Machine.write, stored, head]
    refine ⟨choice.record slot previous, rfl, (ChoicePoint.record_mark _ _ _).trans mark, bound, ?_⟩
    intro watched inside
    have below : watched < choice.heapMark := by simpa only [mark] using inside
    exact (rollback_write_below_mark machine.heap choice stored payload below).trans (restored watched inside)

private theorem perform_remembers {machine : Machine Term} {snapshot : Heap Term}
    {older : List (ChoicePoint Term)} (invariant : Remembers machine snapshot older)
    (action : LocalAction Term) : Remembers (machine.perform action) snapshot older := by
  cases action with
  | allocate =>
    obtain ⟨choice, head, mark, bound, restored⟩ := invariant
    refine ⟨choice, head, mark, Nat.le_trans bound (Nat.le_succ _), ?_⟩
    intro slot inside
    rw [← restored slot inside]
    apply MarkedUndoLog.rollback_congr_at
    have below : slot < machine.heap.top := Nat.lt_of_lt_of_le inside bound
    simp [Machine.perform, Machine.allocate, Heap.allocate, MarkedUndoLog.restore, Nat.ne_of_lt below]
  | write slot payload => exact write_remembers invariant slot payload
  | compress slot =>
    change Remembers (machine.compress slot) snapshot older
    rcases compress_self_or_write machine slot with unchanged | ⟨root, shortened⟩
    · rw [unchanged]; exact invariant
    · rw [shortened]; exact write_remembers invariant slot (.alias root)

private theorem performAll_remembers {machine : Machine Term} {snapshot : Heap Term}
    {older : List (ChoicePoint Term)} (invariant : Remembers machine snapshot older)
    (actions : List (LocalAction Term)) : Remembers (machine.performAll actions) snapshot older := by
  induction actions generalizing machine with
  | nil => exact invariant
  | cons action remaining ih => exact ih (perform_remembers invariant action)

/-- After any interval of local writes and allocations, backtracking to the
entered choice restores every live cell of the independent saved snapshot. -/
theorem backtrack_interval_exact (initial : Machine Term) (events : List (LocalAction Term)) :
    ∃ after, (initial.push.performAll events).backtrackTo 0 = some after ∧
      after.choices = initial.choices ∧ after.heap.top = initial.heap.top ∧
      ∀ slot, after.heap.read slot = initial.heap.read slot := by
  let finished := initial.push.performAll events
  obtain ⟨choice, head, mark, bound, saved⟩ := performAll_remembers (push_remembers initial) events
  change finished.choices = choice :: initial.choices at head
  change initial.heap.top ≤ finished.heap.top at bound
  change ∀ slot < initial.heap.top, MarkedUndoLog.rollback choice.undo finished.heap.cells slot = initial.heap.cells slot at saved
  refine ⟨⟨restore finished.heap choice.heapMark choice.undo, initial.choices⟩, ?_, rfl, ?_, ?_⟩
  · change finished.backtrackTo 0 = _
    simp [Machine.backtrackTo, head]
  · exact (congrArg (fun height => min height finished.heap.top) mark).trans (Nat.min_eq_left bound)
  · intro slot
    have sameTop : (restore finished.heap choice.heapMark choice.undo).top = initial.heap.top :=
      (congrArg (fun height => min height finished.heap.top) mark).trans (Nat.min_eq_left bound)
    unfold Heap.read
    rw [sameTop]
    split
    · rename_i inside
      exact congrArg some (saved slot inside)
    · rfl

/-- Every surviving choice has a mark no greater than the cut's survivor.
Its earlier interval(s) can be arbitrary: it still reads identical live
cells after unwinding the compacted suffix. -/
theorem absorb_preserves_outer_read (heap : Heap Term) (survivor : ChoicePoint Term)
    (bypassed : List (ChoicePoint Term)) (earlier : Undo Term) (outerMark : Nat)
    (ordered : outerMark ≤ survivor.heapMark) (slot : Nat) :
    (restore heap outerMark (earlier ++ (survivor.absorb bypassed).undo)).read slot =
      (restore heap outerMark (earlier ++ survivor.undo ++ trail bypassed)).read slot := by
  by_cases within : slot < min outerMark heap.top
  · have below : slot < survivor.heapMark :=
      Nat.lt_of_lt_of_le within (Nat.le_trans (Nat.min_le_left _ _) ordered)
    simp only [restore, Heap.read, Heap.rewind, ChoicePoint.absorb, List.append_assoc]
    simp only [ite_eq_left within, Option.some.injEq, MarkedUndoLog.rollback_append earlier]
    apply MarkedUndoLog.rollback_congr_at
    exact MarkedUndoLog.rollback_retainLive _ _ heap.cells slot (by simp [below])
  · have absent (history : Undo Term) : (restore heap outerMark history).read slot = none :=
      ite_eq_right (show ¬slot < (restore heap outerMark history).top from within)
    simp only [absent]

@[simp] theorem cut_keeps_current_cells (machine : Machine Term) (bypass : Nat) :
    (machine.cut bypass).heap = machine.heap := by
  unfold Machine.cut
  split <;> rfl

theorem backtrack_from_split (machine : Machine Term)
    (newer : List (ChoicePoint Term)) (target : ChoicePoint Term) (older : List (ChoicePoint Term))
    (splitChoices : machine.choices = newer ++ target :: older) :
    machine.backtrackTo newer.length =
      some ⟨restore machine.heap target.heapMark (target.undo ++ trail newer), older⟩ := by
  rw [Machine.backtrackTo, splitChoices]
  have takeAll : newer.take (newer.length + 1) = newer := List.take_of_length_le (Nat.le_succ _)
  simp [List.take_append, List.drop_append, trail_append, takeAll]

private theorem cut_from_split (machine : Machine Term)
    (bypassed : List (ChoicePoint Term)) (survivor : ChoicePoint Term) (older : List (ChoicePoint Term))
    (splitChoices : machine.choices = bypassed ++ survivor :: older) :
    machine.cut bypassed.length = ⟨machine.heap, survivor.absorb bypassed :: older⟩ := by
  rw [Machine.cut, splitChoices]
  simp

/-- Undo to the cut's survivor satisfies the original rollback observation. -/
theorem cut_preserves_survivor (machine : Machine Term)
    (bypassed : List (ChoicePoint Term)) (survivor : ChoicePoint Term) (older : List (ChoicePoint Term))
    (splitChoices : machine.choices = bypassed ++ survivor :: older) :
    ∃ original compacted,
      machine.backtrackTo bypassed.length = some original ∧
      (machine.cut bypassed.length).backtrackTo 0 = some compacted ∧
      compacted.choices = original.choices ∧
      compacted.heap.top = original.heap.top ∧
      ∀ slot, compacted.heap.read slot = original.heap.read slot := by
  rw [backtrack_from_split machine bypassed survivor older splitChoices,
    cut_from_split machine bypassed survivor older splitChoices]
  refine ⟨_, ⟨restore machine.heap survivor.heapMark (survivor.absorb bypassed).undo, older⟩,
    rfl, ?_, rfl, rfl, ?_⟩
  · simp [Machine.backtrackTo, ChoicePoint.absorb]
  · intro slot
    simpa only [List.nil_append] using
      absorb_preserves_outer_read machine.heap survivor bypassed [] survivor.heapMark (Nat.le_refl _) slot

/-- Undo to a choice older than the cut's survivor is also exact. The list
between the two choices is unconstrained; its records retain their order. -/
theorem cut_preserves_older (machine : Machine Term)
    (bypassed between : List (ChoicePoint Term)) (survivor chosen : ChoicePoint Term)
    (older : List (ChoicePoint Term))
    (splitChoices : machine.choices = bypassed ++ survivor :: (between ++ chosen :: older))
    (ordered : chosen.heapMark ≤ survivor.heapMark) :
    ∃ original compacted,
      machine.backtrackTo (bypassed ++ survivor :: between).length = some original ∧
      (machine.cut bypassed.length).backtrackTo (survivor :: between).length = some compacted ∧
      compacted.choices = original.choices ∧
      compacted.heap.top = original.heap.top ∧
      ∀ slot, compacted.heap.read slot = original.heap.read slot := by
  have outer : machine.choices = (bypassed ++ survivor :: between) ++ chosen :: older := by
    simpa only [List.append_assoc, List.cons_append] using splitChoices
  have kept := cut_from_split machine bypassed survivor (between ++ chosen :: older) splitChoices
  have selected : (machine.cut bypassed.length).choices =
      ((survivor.absorb bypassed) :: between) ++ chosen :: older := by rw [kept]; rfl
  have before := backtrack_from_split machine (bypassed ++ survivor :: between) chosen older outer
  have after := backtrack_from_split (machine.cut bypassed.length) ((survivor.absorb bypassed) :: between)
    chosen older selected
  change (machine.cut bypassed.length).backtrackTo (survivor :: between).length = _ at after
  refine ⟨_, _, before, after, rfl, ?_, ?_⟩
  · rw [cut_keeps_current_cells]
    rfl
  · intro slot
    simp only [cut_keeps_current_cells, trail_cons, trail_append, ← List.append_assoc]
    exact absorb_preserves_outer_read machine.heap survivor bypassed (chosen.undo ++ trail between)
      chosen.heapMark ordered slot

namespace Examples

def initial : Machine Nat := ⟨Heap.empty.allocate, []⟩

def writes : List (LocalAction Nat) := [.allocate, .write 1 (.value 4), .write 0 (.value 7)]

theorem conditional_trailing_skips_post_choice_cells :
    trail (initial.push.performAll writes).choices = [(0, .free)] := rfl

theorem recording_every_write_is_sound_but_larger :
    let full := TrialRollback.recordWrites [(1, Cell.value 4), (0, Cell.value 7)] initial.heap.allocate.cells
    (MarkedUndoLog.rollback full.2 full.1) 0 = initial.heap.cells 0 ∧
      (trail (initial.push.performAll writes).choices).length < full.2.length := ⟨rfl, by decide⟩

theorem resetting_without_trailing_an_old_binding_changes_the_snapshot :
    ((initial.push.performAll writes).heap.rewind 1).read 0 = some (.value 7) ∧
      initial.heap.read 0 = some .free := ⟨rfl, rfl⟩

def linked : Machine Nat := initial.allocate.allocate |>.write 1 (.alias 0) |>.write 2 (.alias 1)

theorem undo_of_compression_restores_an_alias_not_a_free_cell :
    ((linked.push.compress 2).backtrackTo 0).map (fun machine => machine.heap.read 2) =
      some (some (.alias 1)) := rfl

theorem compression_saves_the_previous_payload :
    trail (linked.push.compress 2).choices = [(2, .alias 1)] ∧
      (linked.push.compress 2).heap.read 2 = some (.alias 0) := ⟨rfl, rfl⟩

def nested : Machine Nat := initial.push.allocate.push |>.write 0 (.value 7) |>.write 1 (.value 4)

theorem cut_drops_younger_history_and_preserves_the_outer_snapshot :
    trail (nested.cut 1).choices = [(0, .free)] ∧
      ((nested.cut 1).backtrackTo 0).map (fun machine => machine.heap.read 0) = some (some .free) :=
  ⟨rfl, rfl⟩

theorem dropping_the_outer_record_corrupts_undo :
    let incorrect : Machine Nat := ⟨nested.heap, [⟨1, []⟩]⟩
    (incorrect.backtrackTo 0).map (fun machine => machine.heap.read 0) = some (some (.value 7)) := rfl

end Examples

#print axioms ChoicePoint.records_iff
#print axioms compress_resolves_iff
#print axioms compress_records_prior_alias
#print axioms Machine.trail_suffix
#print axioms backtrack_interval_exact
#print axioms cut_preserves_survivor
#print axioms cut_preserves_older
#print axioms Examples.undo_of_compression_restores_an_alias_not_a_free_cell
#print axioms Examples.dropping_the_outer_record_corrupts_undo

end Mettapedia.Machines.CellHeapTrail
