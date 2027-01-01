module

public import Mettapedia.Machines.VariableCells.OwnEnvironments

/-!
# Nothing that others can read mentions a cell

A version is read by others, who cannot see the cells of the branch that made it. So nothing in a
version may mention a variable that is not there as well (`Apart`). Every operation keeps this, for the
version that a branch has and for those that its alternatives keep (`shared_mentions_no_cell`). The two
operations that write into a version move what the written values reach first.

It follows that whoever gets a term finds every variable to which the bindings lead from it in the version
that comes with it, with what the branch read at the moment when it handed the term out. What the branch
and everybody else do afterwards changes nothing (`reader_finds_everything`).

The walk of an escape may stop at a variable that has moved: all that it reaches has moved with it
(`nothing_behind`). What has still to move is found by following the cells alone (`walk_stops_at_moved`),
and moving that is all that an escape has to do (`move_congr`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VariableCells

open Mettapedia.Machines.MarkedUndoLog.Logged (restore)

universe u v w

variable {X : Type u} {T : Type v} {S : Type w} [DecidableEq X] {store : Versions X T S}
  {vars : T → List X}

/-- Every branch that occurs in a run of the machine stands for one with separate environments. -/
theorem represents_of_run {ops : List (ℕ × Op X T)} {i : ℕ} {b : Branch X T S}
    (here : (run (Branch.step store vars) (begin store) ops)[i]? = some b) :
    ∃ s, (run (Separate.step vars) [{}] ops)[i]? = some s ∧ Represents store vars b s := by
  have all := run_represents store vars ops
  obtain ⟨lt, get⟩ := List.getElem?_eq_some_iff.1 here
  have lt' := all.length_eq ▸ lt
  refine ⟨_, List.getElem?_eq_getElem lt', ?_⟩
  have := (List.forall₂_iff_get.1 all).2 i lt lt'
  rwa [List.get_eq_getElem, List.get_eq_getElem, get] at this

/-- **Nothing in a version mentions a variable that is not in it**, after every run: neither in the
version that a branch has, nor in one that an alternative keeps. -/
theorem shared_mentions_no_cell (store : Versions X T S) (vars : T → List X)
    (ops : List (ℕ × Op X T)) {i : ℕ} {b : Branch X T S}
    (here : (run (Branch.step store vars) (begin store) ops)[i]? = some b) :
    Apart store vars b.shared ∧ ∀ a ∈ b.left, Apart store vars a.shared :=
  (represents_of_run here).choose_spec.2.apart

/-- **Whoever gets a term finds everything in the version that comes with it.** Branch `i` hands out
`t` after any run. The new branch has exactly the variables to which the bindings lead from `t`. Each of
them has moved, and in its version it finds what branch `i` read for it at that moment. This stays so,
whatever all the others do `later`. -/
theorem reader_finds_everything (store : Versions X T S) (vars : T → List X)
    (ops later : List (ℕ × Op X T)) {i : ℕ} {b : Branch X T S} {t : T}
    (here : (run (Branch.step store vars) (begin store) ops)[i]? = some b)
    (has : ∀ y ∈ vars t, y ∈ b.known)
    (others : ∀ o ∈ later, o.1 ≠ (run (Branch.step store vars) (begin store) ops).length) :
    ∃ r, (run (Branch.step store vars) (begin store) (ops ++ (i, .escape t) :: later))[
          (run (Branch.step store vars) (begin store) ops).length]? = some r ∧
      (∀ x, x ∈ r.known ↔ Reaches vars (bindings (b.look store)) t x) ∧
      ∀ x ∈ r.known, r.cells.store x = .moved ∧ store.find r.shared x = b.look store x := by
  obtain ⟨s, _, rep⟩ := represents_of_run here
  obtain ⟨moves, gone⟩ := rep.move has
  set l := run (Branch.step store vars) (begin store) ops with hl
  let r : Branch X T S := ⟨b.known.filter (· ∈ b.reached store vars t), ⟨fun _ => .moved, []⟩,
    (b.move store (b.reached store vars t)).shared, []⟩
  have stepped : b.step store vars (.escape t) = (b.move store (b.reached store vars t), [r]) :=
    ite_eq_left has
  have made : (act (Branch.step store vars) l (i, .escape t))[l.length]? = some r := by
    simp only [act, here, stepped]
    rw [List.getElem?_append_right (by simp)]
    simp
  have kept : (run (Branch.step store vars) (begin store) (ops ++ (i, .escape t) :: later))[
      l.length]? = some r := by
    rw [run_append, ← hl]
    exact run_other (l := act (Branch.step store vars) l (i, .escape t)) made others
  have found : ∀ x, x ∈ r.known ↔ x ∈ b.known ∧ x ∈ b.reached store vars t := fun x => by
    simp [r]
  refine ⟨r, kept, fun x => ?_, fun x mem => ⟨rfl, ?_⟩⟩
  · rw [found, rep.look_eq, ← Env.mem_part_iff rep.closed.1 (rep.known ▸ has), Env.mem_part, rep.known,
      rep.reached_eq]
  · obtain ⟨known, reached⟩ := (found x).1 mem
    have known' : x ∈ s.now.known := rep.known ▸ known
    have moved := gone x reached
    have there := moves.now.there x known' moved
    have reads := moves.now.reads x known'
    simp only [content, moved] at reads
    have value := rep.now.reads x known'
    change store.find (b.move store (b.reached store vars t)).shared x = _
    rw [Branch.look, ite_eq_left known, value, ← reads]
    cases entry : store.find (b.move store (b.reached store vars t)).shared x with
    | none => rw [entry] at there; cases there
    | some c => rfl

/-! ## The walk of an escape -/

section Walk

variable {ops : List (ℕ × Op X T)} {i : ℕ} {b : Branch X T S}

/-- **Nothing behind a variable that has moved is in a cell**: in every branch of every run, what it is
bound to mentions only variables that have moved. -/
theorem nothing_behind (here : (run (Branch.step store vars) (begin store) ops)[i]? = some b) :
    Closed vars (b.look store) fun x => x ∈ b.known ∧ b.cells.store x = .moved := by
  obtain ⟨s, _, r⟩ := represents_of_run here
  rw [r.look_eq]
  intro x t bound gone y occurs
  obtain ⟨known, value⟩ := Env.bindings_look.1 bound
  exact ⟨r.known ▸ r.closed.1 x known t value y occurs, r.now.apart x known gone.2 t value y occurs⟩

/-- The bindings that stand in the cells of a branch. A variable that has moved has none there. -/
def Branch.inCell (b : Branch X T S) (x : X) : Option T :=
  match b.cells.store x with
  | .bound t => some t
  | _ => none

/-- **The walk may stop at a variable that has moved.** A variable that has not moved is reached by the term if
and only if it is reached through the cells alone. So whoever hands out a term need not look into a
version to find what has still to move. -/
theorem walk_stops_at_moved (here : (run (Branch.step store vars) (begin store) ops)[i]? = some b)
    {t : T} (has : ∀ y ∈ vars t, y ∈ b.known) {x : X} (still : b.cells.store x ≠ .moved) :
    Reaches vars (bindings (b.look store)) t x ↔ Reaches vars b.inCell t x := by
  have behind := nothing_behind here
  obtain ⟨s, _, r⟩ := represents_of_run here
  have closed : Closed vars (b.look store) (· ∈ b.known) := by
    rw [r.look_eq, r.known]
    exact r.closed.1.outClosed
  constructor
  · intro reach
    have either : x ∈ b.known ∧ b.cells.store x = .moved ∨ Reaches vars b.inCell t x :=
      reach.mem (L := fun z => z ∈ b.known ∧ b.cells.store z = .moved ∨ Reaches vars b.inCell t z)
        (fun z u bound mem y occurs => by
          by_cases gone : z ∈ b.known ∧ b.cells.store z = .moved
          · exact .inl (behind z u bound gone y occurs)
          · have reach := mem.resolve_left gone
            have known : z ∈ b.known := by
              by_contra unknown
              simp [bindings, Branch.look, unknown] at bound
            have cell : b.inCell z = some u := by
              simp only [bindings, Branch.look, known, ite_true, Option.join_some, content] at bound
              unfold Branch.inCell
              cases here : b.cells.store z with
              | free => rw [here] at bound; cases bound
              | bound v => rw [here] at bound; exact bound
              | moved => exact absurd ⟨known, here⟩ gone
            exact .inr (reach.trans cell (.of_mem occurs)))
        fun y mem => .inr (.of_mem mem)
    exact either.resolve_left fun gone => still gone.2
  · intro reach
    refine (reach.mem (L := fun z => z ∈ b.known ∧ Reaches vars (bindings (b.look store)) t z)
      (fun z u cell mem y occurs => ?_) fun y mem => ⟨has y mem, .of_mem mem⟩).2
    have bound : bindings (b.look store) z = some u := by
      unfold Branch.inCell at cell
      simp only [bindings, Branch.look, mem.1, ite_true, Option.join_some, content]
      split at cell
      · next here => rw [here]; exact cell
      · cases cell
    exact ⟨closed z u bound mem.1 y occurs, mem.2.trans bound (.of_mem occurs)⟩

private theorem fold_congr {R R' : Finset X} (l : List X) : ∀ (b : Branch X T S),
    (∀ x ∈ l, b.cells.store x ≠ .moved → (x ∈ R ↔ x ∈ R')) →
      (l.filter (· ∈ R)).foldl (Branch.moveOne store) b =
        (l.filter (· ∈ R')).foldl (Branch.moveOne store) b := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons x l ih =>
    intro b same
    have later := fun y mem => same y (List.mem_cons_of_mem x mem)
    by_cases gone : b.cells.store x = .moved
    · have stays : b.moveOne store x = b := by simp [Branch.moveOne, gone]
      have drop : ∀ R : Finset X, ((x :: l).filter (· ∈ R)).foldl (Branch.moveOne store) b =
          (l.filter (· ∈ R)).foldl (Branch.moveOne store) b := by
        intro R
        by_cases mem : x ∈ R <;> simp [mem, stays]
      rw [drop, drop]
      exact ih b later
    · have both := same x List.mem_cons_self gone
      by_cases mem : x ∈ R
      · simp only [List.filter_cons, mem, both.1 mem, decide_true, ite_true, List.foldl_cons]
        refine ih _ fun y inside still => later y inside fun gone' => still ?_
        rw [moveOne_store]
        by_cases eq : y = x
        · subst eq; simp
        · rw [Function.update_of_ne eq]; exact gone'
      · have mem' : x ∉ R' := fun other => mem (both.2 other)
        simp only [List.filter_cons, mem, mem', decide_false, Bool.false_eq_true, ite_false]
        exact ih b later

/-- **To move is to move what has not moved.** Two sets with the same variables that are still in cells give the
same branch, the same version and the same log. So an escape may move what the shorter walk finds. -/
theorem move_congr {b : Branch X T S} {R R' : Finset X}
    (same : ∀ x ∈ b.known, b.cells.store x ≠ .moved → (x ∈ R ↔ x ∈ R')) : b.move store R = b.move store R' :=
  fold_congr b.known b same

end Walk

end Mettapedia.Machines.VariableCells
