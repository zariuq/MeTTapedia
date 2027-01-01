module

public import Mettapedia.Machines.VariableCells.WrittenOut
public import Mettapedia.Machines.VariableCells.Costs

/-!
# What it costs to write out when somebody looks

Counted is what is written into the shared store or taken out of it (`OnCells.writes`), by all branches of a run
together.

* **`writes_in_a_run`**: two entries for each variable that is made and two for each binding, two for each change since
  an alternative was left that goes on by itself, and one for each variable that is copied. How often somebody looks
  does not matter. A change is written once, and once more if it is undone after a look; a variable is written once and
  taken out once.
* **`at_most_twice`**: if no alternative goes on by itself, or each does as soon as it is left (`all_go_on_at_once`),
  that is two for each variable and each binding. So a search that lets all alternatives go on at once, as a fair one
  does, pays nothing for their number.
* **`alternatives_that_go_on`**: in any case the same once more for each alternative that goes on by itself. This is
  the price of a second worker who takes an old alternative: what has changed since it was left is written out again.
* `nothing_twice`: a second look right after the first one writes nothing.

How large a version is:

* **`size_after_a_look`**: the version of a look has exactly the variables that are there.
* `size_between_looks`, `standing`: until the next look it has at most as many as there were at the last one.
* `size_from_a_version`: a branch that began with a version of somebody else may in addition have what stood there and
  is not its own.
* `FrameTree.above_lt`, `FrameTree.above_le`: in a tree of frames that is copied where it changes, a look makes new the
  nodes above the frames that change, come in or go. These are less than two nodes for each frame of the tree, and at
  most the height of the tree for each such frame.

What is not counted: the handle that each look makes, finding the entries of the version again when a branch reads
through it, and copying what lies in the same frame as a changed variable, if the store copies whole frames.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VariableCells

open Mettapedia.Machines.MarkedUndoLog (Logged)
open Mettapedia.Machines.MarkedUndoLog.Logged (Keyed restore)

universe u v w

variable {X : Type u} {T : Type v} {S : Type w} [DecidableEq X]

/-- Does an alternative go on by itself? -/
def Op.isDetach : Op X T → Bool
  | .detach _ => true
  | _ => false

omit [DecidableEq X] in
/-- **Counted along a run of all branches**: what each operation costs the branch that does it. -/
def along {B : Type*} (step : B → Op X T → B × List B) (count : B → Op X T → ℕ) :
    List B → List (ℕ × Op X T) → ℕ
  | _, [] => 0
  | bs, o :: ops => bs[o.1]?.elim 0 (count · o.2) + along step count (act step bs o) ops

namespace OnCells

variable (store : DroppingVersions X T S) (vars : T → List X)

/-- **How many entries an operation writes into the shared store or takes out of it.** -/
def writes (b : OnCells X T S) : Op X T → ℕ
  | .escape t => if ∀ y ∈ vars t, y ∈ b.known then b.changed.length + b.gone.length else 0
  | .detach i => match b.left[i]? with
    | none => 0
    | some a => (b.goBackTo a.1 a.2 []).changed.length + (b.goBackTo a.1 a.2 []).gone.length
  | _ => 0

/-- What has changed since an alternative was left that goes on by itself now: the records since then, and the
variables that were made since. -/
def since (b : OnCells X T S) : Op X T → ℕ
  | .detach i => match b.left[i]? with
    | none => 0
    | some a => (b.cells.log.length - a.1) + (b.known.length - a.2)
  | _ => 0

/-- How many variables a copy has that goes out. -/
def copies (b : OnCells X T S) : Op X T → ℕ
  | .copy t => if ∀ y ∈ vars t, y ∈ b.known then ((b.now store).part vars t).known.length else 0
  | _ => 0

/-- What a branch holds with a log of the length `log` and `known` variables: the records and the variables since its
oldest alternative. -/
def heldSince (log known : ℕ) (left : List (ℕ × ℕ)) : ℕ :=
  left.getLast?.elim 0 fun a => (log - a.1) + (known - a.2)

/-- **What can still be undone, and what can still go.** -/
def held (b : OnCells X T S) : ℕ := heldSince b.cells.log.length b.known.length b.left

/-- **What a branch may still have to write**: what has changed, what has gone, and what is held. -/
def owed (b : OnCells X T S) : ℕ := b.changed.length + b.gone.length + b.held

end OnCells

section Counting

variable {store : DroppingVersions X T S} {vars : T → List X} {b : OnCells X T S} {s : Separate X T}

/-- A look writes what is noted and what was made since the last look. -/
theorem changed_length (order : b.InOrder store) :
    b.changed.length = (b.known.length - b.seen) + b.notes.length := by
  have split : b.known.take (b.known.length - b.seen) ++ oldest b.known b.seen = b.known :=
    List.take_append_drop _ _
  have distinct := order.distinct
  rw [← split] at distinct
  obtain ⟨-, old, apart⟩ := List.nodup_append.mp distinct
  have young : (b.known.take (b.known.length - b.seen)).filter
      (fun x => decide (x ∉ oldest b.known b.seen ∨ x ∈ b.notes)) =
        b.known.take (b.known.length - b.seen) :=
    List.filter_eq_self.mpr fun x h => by
      simpa using Or.inl fun inside => apart x h x inside rfl
  have noted : ((oldest b.known b.seen).filter
      (fun x => decide (x ∉ oldest b.known b.seen ∨ x ∈ b.notes))).Perm b.notes := by
    refine (List.perm_ext_iff_of_nodup (old.filter _) order.notes_once).mpr fun x => ?_
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2.resolve_left fun out => out h.1, fun h => ⟨order.notes_seen x h, .inr h⟩⟩
  have both : b.changed = (b.known.take (b.known.length - b.seen)).filter
      (fun x => decide (x ∉ oldest b.known b.seen ∨ x ∈ b.notes)) ++ (oldest b.known b.seen).filter
        fun x => decide (x ∉ oldest b.known b.seen ∨ x ∈ b.notes) := by
    rw [← List.filter_append, split]
    rfl
  rw [both, List.length_append, young, noted.length_eq, List.length_take]
  omega

/-- A second look right after the first one writes nothing. -/
theorem nothing_twice (r : Stands store b s) :
    (b.written store).changed.length + (b.written store).gone.length = 0 := by
  have after := changed_length r.written.order
  have same : (b.written store).known.length = b.known.length ∧ (b.written store).seen = b.known.length ∧
      (b.written store).notes = [] ∧ (b.written store).gone = [] := ⟨rfl, rfl, rfl, rfl⟩
  rw [after, same.1, same.2.1, same.2.2.1, same.2.2.2]
  simp

section Held

variable {log known : ℕ} {left rest : List (ℕ × ℕ)}

/-- The alternatives as they lie on the stack: an older one has neither more records nor more variables. -/
abbrev Nested (left : List (ℕ × ℕ)) : Prop :=
  left.Pairwise fun newer older => older.1 ≤ newer.1 ∧ older.2 ≤ newer.2

/-- What has changed since an alternative was left is held. -/
theorem held_since (nested : Nested left) {a : ℕ × ℕ} (mem : a ∈ left) :
    (log - a.1) + (known - a.2) ≤ OnCells.heldSince log known left := by
  unfold OnCells.heldSince
  cases last : left.getLast? with
  | none => rw [List.getLast?_eq_none_iff.mp last] at mem; cases mem
  | some oldest =>
      obtain ⟨newer, rfl⟩ := List.getLast?_eq_some_iff.mp last
      have le : oldest.1 ≤ a.1 ∧ oldest.2 ≤ a.2 := by
        rcases List.mem_append.mp mem with h | h
        · exact (List.pairwise_append.mp nested).2.2 a h oldest (List.mem_singleton_self _)
        · rw [List.mem_singleton.mp h]; exact ⟨le_rfl, le_rfl⟩
      simp only [Option.elim_some]
      omega

/-- With fewer alternatives nothing more is held. -/
theorem held_fewer (nested : Nested left) (sub : rest.Sublist left) :
    OnCells.heldSince log known rest ≤ OnCells.heldSince log known left := by
  conv_lhs => unfold OnCells.heldSince
  cases last : rest.getLast? with
  | none => exact Nat.zero_le _
  | some a => exact held_since nested (sub.subset (List.mem_of_getLast? last))

/-- **Going back** pays for what it undoes with what was held. -/
theorem held_back (nested : Nested left) {a : ℕ × ℕ} (mem : a ∈ left) (sub : ∀ a' ∈ rest, a' ∈ left)
    (older : ∀ a' ∈ rest, a'.1 ≤ a.1 ∧ a'.2 ≤ a.2) (mark : a.1 ≤ log) (count : a.2 ≤ known) :
    OnCells.heldSince a.1 a.2 rest + (log - a.1) + (known - a.2) ≤ OnCells.heldSince log known left := by
  conv_lhs => unfold OnCells.heldSince
  cases last : rest.getLast? with
  | none =>
      have := held_since (log := log) (known := known) nested mem
      simpa [Nat.add_assoc] using this
  | some a' =>
      have inside := List.mem_of_getLast? last
      have := held_since (log := log) (known := known) nested (sub a' inside)
      have := older a' inside
      simp only [Option.elim_some]
      omega

/-- An alternative that has just been left holds nothing. -/
theorem held_leave : OnCells.heldSince log known ((log, known) :: left) = OnCells.heldSince log known left := by
  unfold OnCells.heldSince
  rw [List.getLast?_cons]
  cases left.getLast? <;> simp

/-- Each record and each variable adds one at most. -/
theorem held_more {log' known' i j : ℕ} (records : log' ≤ log + i) (made : known' ≤ known + j) :
    OnCells.heldSince log' known' left ≤ OnCells.heldSince log known left + i + j := by
  unfold OnCells.heldSince
  cases left.getLast? with
  | none => exact Nat.zero_le _
  | some a => simp only [Option.elim_some]; omega

end Held

/-- **What goes when a branch goes back**: of the variables that were there at the last look, those that are younger
than the alternative. -/
theorem gone_length {known : List X} (distinct : known.Nodup) {m n : ℕ} (le : m ≤ known.length) :
    ((oldest known m).filter fun x => decide (x ∉ oldest known n)).length + min m n = m := by
  rcases le_total m n with less | less
  · have none : (oldest known m).filter (fun x => decide (x ∉ oldest known n)) = [] :=
      List.filter_eq_nil_iff.mpr fun x h => by simpa using oldest_mono less h
    rw [none, min_eq_left less]
    exact Nat.zero_add _
  · have split : (oldest known m).take (m - n) ++ oldest known n = oldest known m := by
      have here : oldest known n = (oldest known m).drop (m - n) := by
        rw [← oldest_oldest (known := known) less]
        unfold oldest
        rw [List.length_drop]
        congr 1; omega
      rw [here, List.take_append_drop]
    have old : (oldest known n).filter (fun x => decide (x ∉ oldest known n)) = [] :=
      List.filter_eq_nil_iff.mpr fun x h => by simpa using h
    have apart : (oldest known m).Nodup := distinct.sublist (List.drop_sublist _ _)
    rw [← split] at apart
    have young : ((oldest known m).take (m - n)).filter (fun x => decide (x ∉ oldest known n)) =
        (oldest known m).take (m - n) :=
      List.filter_eq_self.mpr fun x h => by
        simpa using fun inside => (List.nodup_append.mp apart).2.2 x h x inside rfl
    have whole : (oldest known m).filter (fun x => decide (x ∉ oldest known n)) =
        (oldest known m).take (m - n) := by
      conv_lhs => rw [← split]
      rw [List.filter_append, old, List.append_nil, young]
    rw [whole, List.length_take, oldest_length le, min_eq_right less]
    omega

/-- What a branch has to write after going back. -/
theorem goBackTo_changes (r : Stands store b s) {a : ℕ × ℕ} (mem : a ∈ b.left) (rest : List (ℕ × ℕ)) :
    (b.goBackTo a.1 a.2 rest).changed.length + (b.goBackTo a.1 a.2 rest).gone.length ≤
      (a.2 - min b.seen a.2) + b.notes.length + (b.cells.log.length - a.1) + b.gone.length +
        (b.seen - min b.seen a.2) := by
  have order := r.order
  obtain ⟨i, here⟩ := List.getElem?_of_mem mem
  obtain ⟨e, -, finds⟩ := forall₂_getElem? r.left here
  have there : Stands store (b.goBackTo a.1 a.2 []) ⟨e, []⟩ :=
    r.goBackTo mem finds (List.forall_mem_nil _) .nil (List.forall_mem_nil _) .nil
  change (b.goBackTo a.1 a.2 []).changed.length + (b.goBackTo a.1 a.2 []).gone.length ≤ _
  have changes : (b.goBackTo a.1 a.2 []).changed.length =
      ((oldest b.known a.2).length - min b.seen a.2) + (b.goBackTo a.1 a.2 []).notes.length :=
    changed_length there.order
  have notes : (b.goBackTo a.1 a.2 []).notes.length ≤
      b.notes.length + (b.cells.log.length - a.1) := by
    refine (List.length_filter_le _ _).trans ((List.dedup_sublist _).length_le.trans ?_)
    simp [OnCells.undone]
  have gone : (b.goBackTo a.1 a.2 []).gone.length ≤ (b.seen - min b.seen a.2) + b.gone.length := by
    change (List.filter _ _ ++ b.gone).length ≤ _
    rw [List.length_append]
    have := gone_length order.distinct (n := a.2) order.seen_le
    omega
  rw [oldest_length (order.marks a mem).2] at changes
  omega

/-- A run that begins with nothing has nothing to write. -/
theorem begin_owes_nothing (store : DroppingVersions X T S) :
    ∀ b ∈ OnCells.begin store, b.owed = 0 := by
  intro b h
  obtain rfl := List.mem_singleton.mp h
  rfl

/-- Whoever begins with a version has nothing to write. -/
theorem from_version_owes_nothing (known : List X) (v : S) :
    (OnCells.fromVersion (T := T) known v).owed = 0 := by
  have none : (OnCells.fromVersion (T := T) known v).changed = [] :=
    List.filter_eq_nil_iff.mpr fun x h => by
      simp [OnCells.fromVersion, oldest_all le_rfl, show x ∈ known from h]
  unfold OnCells.owed
  rw [none]
  rfl

/-- **Each operation pays for what it leaves to be written**, by the branch that does it and by those that it makes:
two entries for a variable or a binding, two for all that has changed since an alternative was left that goes on by
itself, and one for each variable that is copied. -/
theorem step_owes (r : Stands store b s) (op : Op X T) :
    b.writes vars op + (b.step store vars op).1.owed + ((b.step store vars op).2.map OnCells.owed).sum ≤
      b.owed + 2 * ((if op.isMake then 1 else 0) + if op.isBind then 1 else 0) + 2 * b.since op +
        b.copies store vars op := by
  have order := r.order
  have now := changed_length order
  have seen_le := order.seen_le
  cases op with
  | make x =>
      simp only [OnCells.step, OnCells.writes, OnCells.since, OnCells.copies, Op.isMake, Op.isBind, ite_true,
        List.map_nil, List.sum_nil]
      split
      · omega
      · next new =>
          have after : ({ b with known := x :: b.known, cells := ObservedUndoLog.replace b.cells x .free } :
              OnCells X T S).changed.length = (b.known.length + 1 - b.seen) + b.notes.length :=
            changed_length (r.make new).order
          have held : OnCells.heldSince b.cells.log.length (b.known.length + 1) b.left ≤ b.held + 0 + 1 :=
            held_more le_rfl le_rfl
          change 0 + (_ + b.gone.length + OnCells.heldSince b.cells.log.length (b.known.length + 1) b.left) + 0 ≤ _
          rw [after]
          simp only [OnCells.owed, now, Bool.false_eq_true, ite_false]
          omega
  | bind x t =>
      simp only [OnCells.step, OnCells.writes, OnCells.since, OnCells.copies, Op.isMake, Op.isBind, ite_true,
        List.map_nil, List.sum_nil]
      split
      · next known =>
          have after := changed_length (r.bind known.1 t).order
          have notes : (b.write store x t).notes.length ≤ b.notes.length + 1 := by
            simp only [OnCells.write]; split <;> simp
          have log : (b.write store x t).cells.log.length ≤ b.cells.log.length + 1 := by
            simp only [OnCells.write]; split <;> simp [ObservedUndoLog.replace]
          have held : (b.write store x t).held ≤ b.held + 1 + 0 := held_more log le_rfl
          have same : (b.write store x t).known.length = b.known.length ∧
              (b.write store x t).seen = b.seen ∧ (b.write store x t).gone = b.gone := ⟨rfl, rfl, rfl⟩
          simp only [OnCells.owed, after, now, same.1, same.2.1, same.2.2, Bool.false_eq_true, ite_false]
          omega
      · omega
  | read x => simp [OnCells.step, OnCells.writes, OnCells.since, OnCells.copies, Op.isMake, Op.isBind]
  | leave =>
      have held : ({ b with left := (b.cells.log.length, b.known.length) :: b.left } : OnCells X T S).held =
          b.held := held_leave
      have same : ({ b with left := (b.cells.log.length, b.known.length) :: b.left } : OnCells X T S).owed =
          b.owed := by
        change b.changed.length + b.gone.length + _ = _
        rw [held]; rfl
      simp only [OnCells.step, OnCells.writes, OnCells.since, OnCells.copies, Op.isMake, Op.isBind, same]
      simp
  | back =>
      simp only [OnCells.step, OnCells.writes, OnCells.since, OnCells.copies, Op.isMake, Op.isBind, List.map_nil,
        List.sum_nil]
      split
      · simp
      · next a rest is =>
          have mem : a ∈ b.left := is ▸ List.mem_cons_self ..
          have nested := order.nested
          have after := goBackTo_changes r mem rest
          obtain ⟨mark, count⟩ := order.marks a mem
          have older : ∀ a' ∈ rest, a'.1 ≤ a.1 ∧ a'.2 ≤ a.2 := by
            rw [is] at nested; exact (List.pairwise_cons.mp nested).1
          have held := held_back nested mem (fun a' h => is ▸ List.mem_cons_of_mem _ h) older mark count
          have log : (b.goBackTo a.1 a.2 rest).cells.log.length = a.1 := by
            change (b.cells.log.take a.1).length = a.1
            rw [List.length_take, min_eq_left mark]
          have there : (b.goBackTo a.1 a.2 rest).held = OnCells.heldSince a.1 a.2 rest := by
            unfold OnCells.held
            rw [log]
            exact congrArg (OnCells.heldSince a.1 · rest) (oldest_length count)
          have here : OnCells.heldSince b.cells.log.length b.known.length b.left = b.held := rfl
          rw [here] at held
          simp only [OnCells.owed, there, now, Bool.false_eq_true, ite_false]
          rcases le_total b.seen a.2 with le | le
          · rw [min_eq_left le] at after; omega
          · rw [min_eq_right le] at after; omega
  | cut n =>
      have held : ({ b with left := b.left.drop n } : OnCells X T S).held ≤ b.held :=
        held_fewer order.nested (List.drop_sublist _ _)
      have same : ({ b with left := b.left.drop n } : OnCells X T S).owed ≤ b.owed :=
        Nat.add_le_add_left held _
      simp only [OnCells.step, OnCells.writes, OnCells.since, OnCells.copies, Op.isMake, Op.isBind, List.map_nil,
        List.sum_nil, Bool.false_eq_true, ite_false]
      omega
  | escape t =>
      simp only [OnCells.step, OnCells.writes, OnCells.since, OnCells.copies, Op.isMake, Op.isBind]
      split
      · have none := nothing_twice r
        have held : (b.written store).held = b.held := rfl
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, from_version_owes_nothing]
        simp only [OnCells.owed, none, held, Bool.false_eq_true, ite_false]
        omega
      · simp
  | copy t =>
      simp only [OnCells.step, OnCells.writes, OnCells.since, OnCells.copies, Op.isMake, Op.isBind]
      split
      · have length (known : List X) (cells : Keyed (fun _ : X => Cell T)) :
            ({ known, cells, base := store.start } : OnCells X T S).owed = known.length := by
          have all : ({ known, cells, base := store.start } : OnCells X T S).changed = known :=
            List.filter_eq_self.mpr fun x _ => by simp [oldest_none]
          simp [OnCells.owed, all, OnCells.held, OnCells.heldSince]
        simp [length]
      · simp
  | detach i =>
      cases here : b.left[i]? with
      | none => simp [OnCells.step, OnCells.writes, OnCells.since, OnCells.copies, Op.isMake, Op.isBind, here]
      | some a =>
          have mem : a ∈ b.left := List.mem_of_getElem? here
          obtain ⟨e, -, finds⟩ := forall₂_getElem? r.left here
          have written := goBackTo_changes r mem []
          have after := changed_length (r.detached here finds).1.order
          obtain ⟨mark, count⟩ := order.marks a mem
          have notes : ((b.undone a.1).dedup.filter fun x => decide (x ∈ oldest b.known a.2)).length ≤
              b.cells.log.length - a.1 := by
            refine (List.length_filter_le _ _).trans ((List.dedup_sublist _).length_le.trans ?_)
            simp [OnCells.undone]
          have held : OnCells.heldSince b.cells.log.length b.known.length (b.left.eraseIdx i) ≤ b.held :=
            held_fewer order.nested (List.eraseIdx_sublist ..)
          simp only [OnCells.step, OnCells.writes, OnCells.since, OnCells.copies, here, Op.isMake, Op.isBind,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, from_version_owes_nothing]
          simp only [OnCells.owed, after, now, List.length_nil, Bool.false_eq_true, ite_false]
          simp only [OnCells.held] at held ⊢
          rcases le_total b.seen a.2 with le | le
          · rw [min_eq_left le] at written; omega
          · rw [min_eq_right le] at written; omega
  | tidy =>
      have log : b.tidy.cells.log.length ≤ b.cells.log.length := by
        unfold OnCells.tidy
        split
        · exact Nat.zero_le _
        · next mark n rest is =>
            have short := (order.marks (mark, n) (is ▸ List.mem_cons_self ..)).1
            have less := List.length_filter_le (fun r : (_ : X) × Cell T => decide (r.1 ∈ oldest b.known n))
              (b.cells.log.drop mark)
            simp only [List.length_append, List.length_take, List.length_drop] at less ⊢
            omega
      have same : b.tidy.known = b.known ∧ b.tidy.changed = b.changed ∧ b.tidy.gone = b.gone ∧
          b.tidy.left = b.left := by
        unfold OnCells.tidy; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      have held : b.tidy.held ≤ b.held := by
        unfold OnCells.held
        rw [same.1, same.2.2.2]
        exact held_more (i := 0) (j := 0) log le_rfl
      simp only [OnCells.step, OnCells.writes, OnCells.since, OnCells.copies, Op.isMake, Op.isBind, OnCells.owed,
        same.2.1, same.2.2.1, List.map_nil, List.sum_nil, Bool.false_eq_true, ite_false]
      omega

/-! ### Whole runs of all branches -/

/-- One of a list is replaced by another one. -/
theorem sum_set {A : Type*} (f : A → ℕ) {l : List A} {i : ℕ} {a : A} (here : l[i]? = some a) (a' : A) :
    ((l.set i a').map f).sum + f a = (l.map f).sum + f a' := by
  induction l generalizing i with
  | nil => simp at here
  | cons first rest ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at here
          subst here
          simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
          omega
      | succ i =>
          have := ih (i := i) (by simpa using here)
          simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
          omega

variable {bs : List (OnCells X T S)} {ss : List (Separate X T)}

/-- **What a run writes, all branches together**, and what they still have to write in the end: two entries for each
variable that is made and for each binding, two for what has changed since an alternative was left that goes on by
itself, and one for each variable that is copied. How often somebody looks does not matter. -/
theorem writes_in_a_run (start : List.Forall₂ (Stands store) bs ss) (ops : List (ℕ × Op X T)) :
    along (OnCells.step store vars) (OnCells.writes vars) bs ops +
        ((run (OnCells.step store vars) bs ops).map OnCells.owed).sum ≤
      (bs.map OnCells.owed).sum +
        2 * (ops.countP (fun o => o.2.isMake) + ops.countP fun o => o.2.isBind) +
          2 * along (OnCells.step store vars) OnCells.since bs ops +
            along (OnCells.step store vars) (OnCells.copies store vars) bs ops := by
  induction ops generalizing bs ss with
  | nil => simp [along, run]
  | cons o ops ih =>
      have rest := ih (act_related (fun _ _ op r => step_stands (vars := vars) r op) start o)
      have again : run (OnCells.step store vars) bs (o :: ops) =
          run (OnCells.step store vars) (act (OnCells.step store vars) bs o) ops := rfl
      rw [again]
      simp only [along, List.countP_cons]
      cases here : bs[o.1]? with
      | none =>
          have same : act (OnCells.step store vars) bs o = bs := by simp only [act, here]
          rw [same] at rest ⊢
          simp only [Option.elim_none]
          omega
      | some b =>
          obtain ⟨s, -, r⟩ := forall₂_getElem? start here
          have one := step_owes (vars := vars) r o.2
          have sum := sum_set OnCells.owed here (b.step store vars o.2).1
          have next : ((act (OnCells.step store vars) bs o).map OnCells.owed).sum =
              ((bs.set o.1 (b.step store vars o.2).1).map OnCells.owed).sum +
                ((b.step store vars o.2).2.map OnCells.owed).sum := by
            simp only [act, here, List.map_append, List.sum_append]
          rw [next] at rest
          simp only [Option.elim_some]
          omega

/-- What a branch holds grows by one with each variable and each binding, and a new branch holds nothing. -/
theorem step_held (r : Stands store b s) (op : Op X T) :
    (b.step store vars op).1.held ≤ b.held + (if op.isMake then 1 else 0) + (if op.isBind then 1 else 0) ∧
      ∀ c ∈ (b.step store vars op).2, c.held = 0 := by
  have order := r.order
  cases op with
  | make x =>
      refine ⟨?_, List.forall_mem_nil _⟩
      simp only [OnCells.step, Op.isMake, Op.isBind, ite_true]; split
      · omega
      · have : OnCells.heldSince b.cells.log.length (b.known.length + 1) b.left ≤ b.held + 0 + 1 :=
          held_more le_rfl le_rfl
        exact this
  | bind x t =>
      refine ⟨?_, List.forall_mem_nil _⟩
      simp only [OnCells.step, Op.isMake, Op.isBind, ite_true]; split
      · have log : (b.write store x t).cells.log.length ≤ b.cells.log.length + 1 := by
          simp only [OnCells.write]; split <;> simp [ObservedUndoLog.replace]
        have : (b.write store x t).held ≤ b.held + 1 + 0 := held_more log le_rfl
        simp only [Bool.false_eq_true, ite_false]
        omega
      · omega
  | leave => exact ⟨held_leave.le, List.forall_mem_nil _⟩
  | back =>
      refine ⟨?_, List.forall_mem_nil _⟩
      simp only [OnCells.step]; split
      · exact le_rfl
      · next a rest is =>
          have mem : a ∈ b.left := is ▸ List.mem_cons_self ..
          have nested := order.nested
          obtain ⟨mark, count⟩ := order.marks a mem
          have older : ∀ a' ∈ rest, a'.1 ≤ a.1 ∧ a'.2 ≤ a.2 := by
            rw [is] at nested; exact (List.pairwise_cons.mp nested).1
          have held := held_back nested mem (fun a' h => is ▸ List.mem_cons_of_mem _ h) older mark count
          have log : (b.goBackTo a.1 a.2 rest).cells.log.length = a.1 := by
            change (b.cells.log.take a.1).length = a.1
            rw [List.length_take, min_eq_left mark]
          have there : (b.goBackTo a.1 a.2 rest).held = OnCells.heldSince a.1 a.2 rest := by
            unfold OnCells.held
            rw [log]
            exact congrArg (OnCells.heldSince a.1 · rest) (oldest_length count)
          rw [there]
          exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans held
  | cut n => exact ⟨held_fewer order.nested (List.drop_sublist _ _), List.forall_mem_nil _⟩
  | escape t =>
      simp only [OnCells.step]; split
      · exact ⟨le_rfl, fun c h => by obtain rfl := List.mem_singleton.mp h; rfl⟩
      · exact ⟨le_rfl, List.forall_mem_nil _⟩
  | copy t =>
      refine ⟨le_rfl, fun c h => ?_⟩
      simp only [OnCells.step] at h
      split at h
      · obtain rfl := List.mem_singleton.mp h; rfl
      · cases h
  | detach i =>
      simp only [OnCells.step]; split
      · exact ⟨le_rfl, List.forall_mem_nil _⟩
      · exact ⟨held_fewer order.nested (List.eraseIdx_sublist ..),
          fun c h => by obtain rfl := List.mem_singleton.mp h; rfl⟩
  | tidy =>
      refine ⟨?_, List.forall_mem_nil _⟩
      have log : b.tidy.cells.log.length ≤ b.cells.log.length + 0 := by
        unfold OnCells.tidy
        split
        · exact Nat.zero_le _
        · next mark n rest is =>
            have short := (order.marks (mark, n) (is ▸ List.mem_cons_self ..)).1
            have less := List.length_filter_le (fun r : (_ : X) × Cell T => decide (r.1 ∈ oldest b.known n))
              (b.cells.log.drop mark)
            simp only [List.length_append, List.length_take, List.length_drop] at less ⊢
            omega
      have same : b.tidy.known = b.known ∧ b.tidy.left = b.left := by
        unfold OnCells.tidy; split <;> exact ⟨rfl, rfl⟩
      change OnCells.heldSince b.tidy.cells.log.length b.tidy.known.length b.tidy.left ≤ _
      rw [same.1, same.2]
      exact held_more (j := 0) log le_rfl
  | read x => exact ⟨le_rfl, List.forall_mem_nil _⟩

/-- What has changed since an alternative was left is at most what the whole run has made and bound. -/
theorem since_le (start : List.Forall₂ (Stands store) bs ss) {h : ℕ} (held : ∀ b ∈ bs, b.held ≤ h)
    (ops : List (ℕ × Op X T)) :
    along (OnCells.step store vars) OnCells.since bs ops ≤ ops.countP (fun o => o.2.isDetach) *
      (h + ops.countP (fun o => o.2.isMake) + ops.countP fun o => o.2.isBind) := by
  induction ops generalizing bs ss h with
  | nil => simp [along]
  | cons o ops ih =>
      have related := act_related (fun _ _ op r => step_stands (vars := vars) r op) start o
      have rest := ih (h := h + (if o.2.isMake then 1 else 0) + if o.2.isBind then 1 else 0) related (by
        intro c inside
        simp only [act] at inside
        split at inside
        · exact (held c inside).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
        · next b here =>
            obtain ⟨s, -, r⟩ := forall₂_getElem? start here
            obtain ⟨own, new⟩ := step_held (vars := vars) r o.2
            have old := held b (List.mem_of_getElem? here)
            rcases List.mem_append.mp inside with inside | inside
            · rcases List.mem_or_eq_of_mem_set inside with inside | rfl
              · have := held c inside; omega
              · omega
            · rw [new c inside]; exact Nat.zero_le _)
      have here : (bs[o.1]?.elim 0 fun b => b.since o.2) ≤ (if o.2.isDetach then 1 else 0) * h := by
        cases here : bs[o.1]? with
        | none => exact Nat.zero_le _
        | some b =>
            obtain ⟨s, -, r⟩ := forall₂_getElem? start here
            have old := held b (List.mem_of_getElem? here)
            obtain ⟨j, op⟩ := o
            cases op with
            | detach i =>
                simp only [Option.elim_some, OnCells.since, Op.isDetach, ite_true, Nat.one_mul]
                split
                · exact Nat.zero_le _
                · next a is => exact (held_since r.order.nested (List.mem_of_getElem? is)).trans old
            | _ => exact Nat.zero_le _
      simp only [along, List.countP_cons]
      refine (Nat.add_le_add here rest).trans ?_
      rw [Nat.add_mul, Nat.add_comm (List.countP _ ops * _)]
      refine Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ ?_)
      omega

/-- **Alternatives that go on by themselves.** A run whose branches begin with nothing to write writes at most two
entries for each variable that is made and for each binding, the same once more for each alternative that goes on
by itself, and what is copied. (`writes_in_a_run` has what each of them costs.) -/
theorem alternatives_that_go_on (start : List.Forall₂ (Stands store) bs ss) (nothing : ∀ b ∈ bs, b.owed = 0)
    (ops : List (ℕ × Op X T)) :
    along (OnCells.step store vars) (OnCells.writes vars) bs ops ≤
      2 * (1 + ops.countP fun o => o.2.isDetach) *
          (ops.countP (fun o => o.2.isMake) + ops.countP fun o => o.2.isBind) +
        along (OnCells.step store vars) (OnCells.copies store vars) bs ops := by
  have total := writes_in_a_run (vars := vars) start ops
  have none : (bs.map OnCells.owed).sum = 0 :=
    List.sum_eq_zero fun n h => by obtain ⟨b, inside, rfl⟩ := List.mem_map.mp h; exact nothing b inside
  have since := since_le (vars := vars) (h := 0) start
    (fun b inside => ((Nat.le_add_left _ _).trans (nothing b inside).le)) ops
  rw [none] at total
  rw [Nat.zero_add] at since
  generalize ops.countP (fun o => o.2.isMake) = makes at *
  generalize ops.countP (fun o => o.2.isBind) = binds at *
  generalize ops.countP (fun o => o.2.isDetach) = alternatives at *
  have split : 2 * (1 + alternatives) * (makes + binds) =
      2 * (makes + binds) + 2 * (alternatives * (makes + binds)) := by ring
  omega

/-- **However often somebody looks**, the branches of a run write at most two entries for each variable that is made
and for each binding, and what is copied, if no alternative goes on by itself after something has changed. -/
theorem at_most_twice (start : List.Forall₂ (Stands store) bs ss) (nothing : ∀ b ∈ bs, b.owed = 0)
    {ops : List (ℕ × Op X T)} (none : along (OnCells.step store vars) OnCells.since bs ops = 0) :
    along (OnCells.step store vars) (OnCells.writes vars) bs ops ≤
      2 * (ops.countP (fun o => o.2.isMake) + ops.countP fun o => o.2.isBind) +
        along (OnCells.step store vars) (OnCells.copies store vars) bs ops := by
  have total := writes_in_a_run (vars := vars) start ops
  have clean : (bs.map OnCells.owed).sum = 0 :=
    List.sum_eq_zero fun n h => by obtain ⟨b, inside, rfl⟩ := List.mem_map.mp h; exact nothing b inside
  omega

/-- No alternative goes on by itself. -/
theorem nobody_goes_on (bs : List (OnCells X T S)) {ops : List (ℕ × Op X T)}
    (stay : ∀ o ∈ ops, o.2.isDetach = false) : along (OnCells.step store vars) OnCells.since bs ops = 0 := by
  induction ops generalizing bs with
  | nil => rfl
  | cons o ops ih =>
      simp only [along, ih _ fun o h => stay o (List.mem_cons_of_mem _ h), Nat.add_zero]
      have := stay o (List.mem_cons_self ..)
      obtain ⟨j, op⟩ := o
      cases bs[j]? with
      | none => rfl
      | some b =>
          cases op with
          | detach i => cases this
          | _ => rfl

/-- **Every alternative goes on as soon as it is left**, as in a fair search. Each piece of the run is one operation,
or a branch leaves an alternative that goes on at once. Then nothing has changed since, however many alternatives
there are, and the bound is that of `at_most_twice`. -/
theorem all_go_on_at_once (bs : List (OnCells X T S)) {pieces : List (List (ℕ × Op X T))}
    (each : ∀ p ∈ pieces, (∃ i, p = [(i, .leave), (i, .detach 0)]) ∨ ∃ o, p = [o] ∧ o.2.isDetach = false) :
    along (OnCells.step store vars) OnCells.since bs pieces.flatten = 0 := by
  induction pieces generalizing bs with
  | nil => rfl
  | cons p pieces ih =>
      have rest (bs : List (OnCells X T S)) := ih bs fun p h => each p (List.mem_cons_of_mem _ h)
      rcases each p (List.mem_cons_self ..) with ⟨i, rfl⟩ | ⟨o, rfl, stays⟩
      · simp only [List.flatten_cons, List.cons_append, List.nil_append, along, rest, Nat.add_zero]
        cases here : bs[i]? with
        | none => simp [act, here]
        | some b =>
            have short : i < bs.length := (List.getElem?_eq_some_iff.mp here).1
            simp [act, OnCells.step, OnCells.since, short]
      · have one := nobody_goes_on (store := store) (vars := vars) bs (ops := [o]) (by simpa using stays)
        simp only [along, Nat.add_zero] at one
        simp only [List.flatten_cons, List.cons_append, List.nil_append, along, rest, one]

/-! ## How large a version is -/

/-- **What stands in the version of a look**: the variables of the branch, and what stood in the last version
without having been noted as gone. -/
theorem version_after_a_look (r : Stands store b s) (x : X) :
    store.find (b.written store).base x ≠ none ↔
      x ∈ b.known ∨ x ∉ b.gone ∧ store.find b.base x ≠ none := by
  by_cases known : x ∈ b.known
  · simp [r.find_written known, known]
  · have unchanged : x ∉ b.changed := fun h => known (List.mem_of_mem_filter h)
    change store.find (writeOut store _ b.base b.gone b.changed) x ≠ none ↔ _
    rw [find_writeOut]
    by_cases gone : x ∈ b.gone <;> simp [unchanged, gone, known]

/-- Nothing stands in the version of the branch but variables of the last look, some of which may have gone, and
what stood in the version with which it began without being its own (`E`). -/
def Within (store : DroppingVersions X T S) (E : X → Prop) (b : OnCells X T S) : Prop :=
  ∀ x, store.find b.base x ≠ none → x ∈ oldest b.known b.seen ∨ x ∈ b.gone ∨ E x

variable {E : X → Prop}

theorem Within.goBackTo (within : Within store E b) (mark n : ℕ) (rest : List (ℕ × ℕ)) :
    Within store E (b.goBackTo mark n rest) := by
  intro x stands
  rcases within x stands with inside | gone | other
  · by_cases there : x ∈ oldest b.known n
    · refine .inl ?_
      change x ∈ oldest (oldest b.known n) (min b.seen n)
      rw [oldest_oldest (min_le_right _ _)]
      exact mem_oldest_min inside there
    · exact .inr (.inl (List.mem_append_left _ (List.mem_filter.mpr ⟨inside, by simpa using there⟩)))
  · exact .inr (.inl (List.mem_append_right _ gone))
  · exact .inr (.inr other)

theorem Within.written (within : Within store E b) (r : Stands store b s) (x : X)
    (stands : store.find (b.written store).base x ≠ none) : x ∈ b.known ∨ E x := by
  rcases (version_after_a_look r x).mp stands with known | ⟨here, old⟩
  · exact .inl known
  · rcases within x old with inside | gone | other
    · exact .inl (mem_of_oldest inside)
    · exact absurd gone here
    · exact .inr other

theorem step_within (r : Stands store b s) (within : Within store E b) (op : Op X T) :
    Within store E (b.step store vars op).1 := by
  cases op with
  | make x =>
      simp only [OnCells.step]; split
      · exact within
      · intro y stands
        refine (within y stands).imp_left fun inside => ?_
        change y ∈ oldest (x :: b.known) b.seen
        rwa [oldest_cons r.order.seen_le]
  | bind x t => simp only [OnCells.step]; split <;> exact within
  | back => simp only [OnCells.step]; split; exacts [within, within.goBackTo _ _ _]
  | escape t =>
      simp only [OnCells.step]; split
      · intro x stands
        refine (within.written r x stands).imp (fun known => ?_) .inr
        change x ∈ oldest b.known b.known.length
        rwa [oldest_all le_rfl]
      · exact within
  | detach i =>
      cases here : b.left[i]? with
      | none => simpa only [OnCells.step, here] using within
      | some a =>
          simp only [OnCells.step, here]
          obtain ⟨e, -, finds⟩ := forall₂_getElem? r.left here
          have there : Stands store (b.goBackTo a.1 a.2 []) ⟨e, []⟩ :=
            r.goBackTo (List.mem_of_getElem? here) finds (List.forall_mem_nil _) .nil
              (List.forall_mem_nil _) .nil
          exact fun x stands => ((within.goBackTo a.1 a.2 []).written there x stands).imp id .inr
  | tidy => simp only [OnCells.step, OnCells.tidy]; split <;> exact within
  | _ => exact within

theorem after_within (r : Stands store b s) (within : Within store E b) (ops : List (Op X T)) :
    Within store E (b.after store vars ops) := by
  induction ops generalizing b s with
  | nil => exact within
  | cons op ops ih => exact ih (step_stands r op).1 (step_within r within op)

/-- A run that begins with nothing. -/
theorem first_stands (store : DroppingVersions X T S) :
    Stands store ({ base := store.start } : OnCells X T S) ({} : Separate X T) := by
  cases begin_stands store with
  | cons first _ => exact first

/-- **The version of a look has exactly the variables that are there**, whatever the branch has made, looked at and
undone before, if it began with nothing. -/
theorem size_after_a_look (store : DroppingVersions X T S) (vars : T → List X) (ops : List (Op X T)) :
    let b := ({ base := store.start } : OnCells X T S).after store vars ops
    (∀ x, store.find (b.written store).base x ≠ none ↔ x ∈ b.known) ∧
      {x | store.find (b.written store).base x ≠ none}.ncard = b.known.length := by
  intro b
  have r := (first_stands store).after (vars := vars) ops
  have within : Within store (fun _ => False) b :=
    after_within (first_stands store) (fun x stands => absurd (store.find_start x) stands) ops
  have exactly (x : X) : store.find (b.written store).base x ≠ none ↔ x ∈ b.known :=
    ⟨fun stands => (within.written r x stands).resolve_right not_false,
      fun known => (version_after_a_look r x).mpr (.inl known)⟩
  refine ⟨exactly, ?_⟩
  have same : {x | store.find (b.written store).base x ≠ none} = (b.known.toFinset : Set X) := by
    ext x; simpa using exactly x
  rw [same, Set.ncard_coe_finset, List.toFinset_card_of_nodup r.order.distinct]

/-- **Between two looks** the version has at most `seen + gone.length` variables: those that were seen and are still
there, and those that have gone. This number is that of the last look (`standing`). -/
theorem size_between_looks (store : DroppingVersions X T S) (vars : T → List X) (ops : List (Op X T)) :
    let b := ({ base := store.start } : OnCells X T S).after store vars ops
    {x | store.find b.base x ≠ none}.ncard ≤ b.seen + b.gone.length := by
  intro b
  have r := (first_stands store).after (vars := vars) ops
  have within : Within store (fun _ => False) b :=
    after_within (first_stands store) (fun x stands => absurd (store.find_start x) stands) ops
  have inside : {x | store.find b.base x ≠ none} ⊆
      (((oldest b.known b.seen).toFinset ∪ b.gone.toFinset : Finset X) : Set X) := fun x stands => by
    simpa using within x stands
  refine (Set.ncard_le_ncard inside (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (List.toFinset_card_le _))
  exact (List.toFinset_card_le _).trans (oldest_length r.order.seen_le).le

/-- `seen + gone.length` is the number of variables at the last look: a look makes it that, and no operation at which
nobody looks changes it. -/
theorem standing (r : Stands store b s) :
    (b.written store).seen + (b.written store).gone.length = b.known.length ∧
      ∀ op : Op X T, op.looks = false → (b.step store vars op).1.seen + (b.step store vars op).1.gone.length =
        b.seen + b.gone.length := by
  refine ⟨rfl, fun op quiet => ?_⟩
  cases op with
  | make x => simp only [OnCells.step]; split <;> rfl
  | bind x t => simp only [OnCells.step]; split <;> rfl
  | back =>
      simp only [OnCells.step]
      split
      · rfl
      · next a rest _ =>
          change min b.seen a.2 + (List.filter _ _ ++ b.gone).length = _
          have := gone_length r.order.distinct (n := a.2) r.order.seen_le
          rw [List.length_append]
          omega
  | tidy => simp only [OnCells.step, OnCells.tidy]; split <;> rfl
  | escape t | detach n => cases quiet
  | _ => rfl

/-- **A branch that began with a version of somebody else** keeps in its own versions what stood there and is not its
own. A look finds nothing there but that and its variables. -/
theorem size_from_a_version {e : Env X T} {v : S} (distinct : e.known.Nodup)
    (fits : Fits store v (fun _ => False) e) (ops : List (Op X T)) (x : X) :
    let b := (OnCells.fromVersion e.known v).after store vars ops
    store.find (b.written store).base x ≠ none → x ∈ b.known ∨ store.find v x ≠ none ∧ x ∉ e.known := by
  intro b stands
  have start : Stands store (.fromVersion e.known v) ⟨e, []⟩ := .from_version distinct fits
  have within : Within store (fun x => store.find v x ≠ none ∧ x ∉ e.known) (.fromVersion e.known v) := by
    intro y there
    by_cases own : y ∈ e.known
    · refine .inl ?_
      change y ∈ oldest e.known e.known.length
      rwa [oldest_all le_rfl]
    · exact .inr (.inr ⟨there, own⟩)
  exact (after_within start within ops).written (start.after (vars := vars) ops) x stands

end Counting

/-! ## A tree of frames that is copied where it changes

A version may be a tree with frames at its leaves, each with the contents of some variables. A new version shares with
the old one every node that has no change below it. So a look makes new the nodes above the frames that change, come in
or go, each of them once, however many frames below it do. How many are these? Mark the frames that change or go in the
old tree, and those that come in in the new one. -/

mutual

/-- **A tree of frames.** A lowest node holds one frame at least, and every other node has two nodes below it at
least. Each frame says whether it is marked. -/
inductive FrameTree where
  | lowest (first : Bool) (more : List Bool)
  | inner (first second : FrameTree) (more : FrameTrees)

/-- Some of them. -/
inductive FrameTrees where
  | none
  | and (tree : FrameTree) (rest : FrameTrees)

end

mutual

/-- How many frames there are. -/
def FrameTree.frames : FrameTree → ℕ
  | .lowest _ more => more.length + 1
  | .inner a b more => a.frames + b.frames + more.frames

def FrameTrees.frames : FrameTrees → ℕ
  | .none => 0
  | .and t rest => t.frames + rest.frames

end

mutual

/-- How many of them are marked. -/
def FrameTree.marked : FrameTree → ℕ
  | .lowest first more => (first :: more).countP id
  | .inner a b more => a.marked + b.marked + more.marked

def FrameTrees.marked : FrameTrees → ℕ
  | .none => 0
  | .and t rest => t.marked + rest.marked

end

mutual

/-- How many nodes there are on the way down at most. -/
def FrameTree.height : FrameTree → ℕ
  | .lowest _ _ => 1
  | .inner a b more => max (max a.height b.height) more.height + 1

def FrameTrees.height : FrameTrees → ℕ
  | .none => 0
  | .and t rest => max t.height rest.height

end

mutual

/-- **The nodes above marked frames**, each of them counted once. -/
def FrameTree.above : FrameTree → ℕ
  | .lowest first more => if (first :: more).countP id = 0 then 0 else 1
  | .inner a b more =>
      if a.above + b.above + more.above = 0 then 0 else a.above + b.above + more.above + 1

def FrameTrees.above : FrameTrees → ℕ
  | .none => 0
  | .and t rest => t.above + rest.above

end

mutual

/-- **Less than two nodes for each frame of the tree**, even if all frames are marked. -/
theorem FrameTree.above_lt : (t : FrameTree) → t.above + 1 ≤ 2 * t.frames
  | .lowest first more => by
      simp only [FrameTree.above, FrameTree.frames]
      split <;> omega
  | .inner a b more => by
      have one := a.above_lt
      have two := b.above_lt
      have rest := more.above_le_frames
      simp only [FrameTree.above, FrameTree.frames]
      split <;> omega

theorem FrameTrees.above_le_frames : (m : FrameTrees) → m.above ≤ 2 * m.frames
  | .none => le_rfl
  | .and t rest => by
      have one := t.above_lt
      have others := rest.above_le_frames
      simp only [FrameTrees.above, FrameTrees.frames]
      omega

end

mutual

/-- **At most the way down for each marked frame.** -/
theorem FrameTree.above_le : (t : FrameTree) → t.above ≤ t.height * t.marked
  | .lowest first more => by
      simp only [FrameTree.above, FrameTree.height, FrameTree.marked, Nat.one_mul]
      split <;> omega
  | .inner a b more => by
      have one := a.above_le.trans (Nat.mul_le_mul_right a.marked
        ((le_max_left a.height b.height).trans (le_max_left _ more.height)))
      have two := b.above_le.trans (Nat.mul_le_mul_right b.marked
        ((le_max_right a.height b.height).trans (le_max_left _ more.height)))
      have rest := more.above_le.trans (Nat.mul_le_mul_right more.marked
        (le_max_right (max a.height b.height) more.height))
      simp only [FrameTree.above, FrameTree.height, FrameTree.marked]
      generalize max (max a.height b.height) more.height = h at one two rest ⊢
      have all : a.above + b.above + more.above ≤ h * (a.marked + b.marked + more.marked) := by
        rw [Nat.mul_add, Nat.mul_add]; omega
      split
      · exact Nat.zero_le _
      · next some =>
          have positive : 1 ≤ a.marked + b.marked + more.marked := by
            by_contra none
            have zero : a.marked + b.marked + more.marked = 0 := by omega
            rw [zero, Nat.mul_zero] at all
            omega
          rw [Nat.add_mul, Nat.one_mul]
          omega

theorem FrameTrees.above_le : (m : FrameTrees) → m.above ≤ m.height * m.marked
  | .none => le_rfl
  | .and t rest => by
      have one := t.above_le.trans (Nat.mul_le_mul_right t.marked (le_max_left t.height rest.height))
      have others := rest.above_le.trans (Nat.mul_le_mul_right rest.marked (le_max_right t.height rest.height))
      simp only [FrameTrees.above, FrameTrees.height, FrameTrees.marked, Nat.mul_add]
      omega

end

end Mettapedia.Machines.VariableCells
