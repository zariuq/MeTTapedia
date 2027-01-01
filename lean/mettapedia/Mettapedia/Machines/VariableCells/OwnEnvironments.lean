module

public import Mettapedia.Machines.VariableCells.Reached

/-!
# Every branch reads what it would read with an environment of its own

`Represents` says when a branch of the machine stands for a branch with separate environments: its cells
and its version hold the environment of now, and the cells after undoing the log down to a mark, with
the version kept there, hold the environment of that alternative. Every operation keeps this
(`step_represents`), so it holds after every run (`run_represents`), and then every question gets the
same answer in both:

* `every_branch_reads_its_own`: for every run, every branch and every variable;
* `every_alternative_finds_its_own`: going back to an alternative gives the environment of that
  alternative. In terms of the machine alone: whoever goes back finds everything as it was when the
  alternative was left, whatever happened since (`back_finds_what_was_left`);
* `same_branches`: both have the same branches, with the same variables in the same order of age;
* `same_answers`: a program learns the same, and so it does the same (`same_run`).

What an operation means is what it does to separate environments. There whoever gets a term has exactly
what the term reaches (`Env.mem_part_iff`). Operations that mean the same can replace each other in any run
(`replace_operations`). Handing out a term and handing out a copy of what it reaches have the same meaning
by definition (`escape_means_copy`). The machine does different things for them, and everybody reads the
same (`escape_reads_as_copy`): which of the two is done is a question of cost.

Nothing is assumed about the bindings. They may be cyclic, a bound variable may get another value, and a
name may be used again as soon as its variable is gone, even if somebody else still has a variable of
that name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VariableCells

open Mettapedia.Machines.MarkedUndoLog (Logged)
open Mettapedia.Machines.MarkedUndoLog.Logged (Keyed restore restore_keyed)

universe u v w

variable {X : Type u} {T : Type v} {S : Type w} [DecidableEq X] {store : Versions X T S}
  {vars : T → List X}

private theorem forall₂_imp_mem {A B : Type*} {R Q : A → B → Prop} {l : List A} {l' : List B}
    (all : List.Forall₂ R l l') (imp : ∀ a ∈ l, ∀ b ∈ l', R a b → Q a b) : List.Forall₂ Q l l' := by
  induction all with
  | nil => exact .nil
  | cons first _ ih =>
    exact .cons (imp _ List.mem_cons_self _ List.mem_cons_self first)
      (ih fun a ha b hb => imp a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

/-! ## What the invariant says -/

/-- The bindings of an environment lead only to variables that it has. -/
def Env.Closed (vars : T → List X) (e : Env X T) : Prop :=
  ∀ x ∈ e.known, ∀ t, e.value x = some t → ∀ y ∈ vars t, y ∈ e.known

/-- **Nothing in a version mentions a variable that is not there.** -/
def Apart (store : Versions X T S) (vars : T → List X) (v : S) : Prop :=
  ∀ x t, store.find v x = some (some t) → ∀ y ∈ vars t, (store.find v y).isSome

/-- The cells `c` and the version `v` hold the environment `e`. -/
structure Holds (store : Versions X T S) (vars : T → List X) (c : X → Cell T) (v : S)
    (e : Env X T) : Prop where
  /-- Every variable reads as it should. -/
  reads : ∀ x ∈ e.known, content store c v x = e.value x
  /-- A variable that has moved is in the version. -/
  there : ∀ x ∈ e.known, c x = .moved → (store.find v x).isSome
  /-- What a variable that has moved is bound to mentions only variables that have moved. -/
  apart : ∀ x ∈ e.known, c x = .moved → ∀ t, e.value x = some t → ∀ y ∈ vars t, c y = .moved

/-- A branch of the machine stands for a branch with separate environments. -/
structure Represents (store : Versions X T S) (vars : T → List X) (b : Branch X T S)
    (s : Separate X T) : Prop where
  known : b.known = s.now.known
  now : Holds store vars b.cells.store b.shared s.now
  /-- Undoing the log down to the mark of an alternative gives its environment. -/
  left : List.Forall₂ (fun a e => a.known = e.known ∧
    Holds store vars (b.cells.rollback restore a.mark).store a.shared e) b.left s.left
  marks : ∀ a ∈ b.left, a.mark ≤ b.cells.log.length ∧ a.known ⊆ b.known
  stacked : b.left.Pairwise fun newer older => older.mark ≤ newer.mark ∧ older.known ⊆ newer.known
  closed : s.now.Closed vars ∧ ∀ e ∈ s.left, e.Closed vars
  apart : Apart store vars b.shared ∧ ∀ a ∈ b.left, Apart store vars a.shared

theorem content_congr {c c' : X → Cell T} {v : S} {x : X} (same : c' x = c x) :
    content store c' v x = content store c v x := by
  simp only [content, same]

/-- Cells into which values were copied have these values. -/
theorem content_copy (value : X → Option T) (v : S) (x : X) :
    content store (fun x => .of (value x)) v x = value x := by
  cases h : value x <;> simp [content, Cell.of, h]

/-- What is held depends only on the cells of the variables that the environment has. -/
theorem Holds.congr {c c' : X → Cell T} {v : S} {e : Env X T} (holds : Holds store vars c v e)
    (closed : e.Closed vars) (same : ∀ x ∈ e.known, c' x = c x) : Holds store vars c' v e where
  reads x mem := (content_congr (same x mem)).trans (holds.reads x mem)
  there x mem moved := holds.there x mem ((same x mem).symm.trans moved)
  apart x mem moved t bound y occurs :=
    (same y (closed x mem t bound y occurs)).trans
      (holds.apart x mem ((same x mem).symm.trans moved) t bound y occurs)

/-- Both machines get the same answer now. -/
theorem Represents.look_eq {b : Branch X T S} {s : Separate X T} (r : Represents store vars b s) :
    b.look store = s.now.look := by
  funext x
  simp only [Branch.look, Env.look, r.known]
  split
  · next mem => rw [r.now.reads x mem]
  · rfl

theorem Represents.reached_eq {b : Branch X T S} {s : Separate X T} (r : Represents store vars b s)
    (t : T) : b.reached store vars t = reached vars s.now.look s.now.known.length t := by
  rw [Branch.reached, r.look_eq, r.known]

/-! ## Closed environments -/

namespace Env

variable {e : Env X T}

theorem bindings_look {x : X} {t : T} :
    bindings e.look x = some t ↔ x ∈ e.known ∧ e.value x = some t := by
  by_cases mem : x ∈ e.known <;> simp [bindings, look, mem]

theorem Closed.outClosed (closed : e.Closed vars) : VariableCells.Closed vars e.look (· ∈ e.known) :=
  fun x t bound mem y occurs => closed x mem t (bindings_look.1 bound).2 y occurs

omit [DecidableEq X] in
theorem closed_empty : ({} : Env X T).Closed vars := fun _ mem => by cases mem

theorem Closed.make (closed : e.Closed vars) (x : X) : (e.make x).Closed vars := by
  intro z mem t bound y occurs
  by_cases same : z = x
  · subst same
    simp [Env.make] at bound
  · have old : z ∈ e.known := (List.mem_cons.1 mem).resolve_left same
    simp only [Env.make, Function.update_of_ne same] at bound
    exact List.mem_cons_of_mem _ (closed z old t bound y occurs)

theorem Closed.bind (closed : e.Closed vars) (x : X) {t : T} (inside : ∀ y ∈ vars t, y ∈ e.known) :
    (e.bind x t).Closed vars := by
  intro z mem u bound y occurs
  by_cases same : z = x
  · subst same
    simp only [Env.bind, Function.update_self, Option.some.injEq] at bound
    exact inside y (bound ▸ occurs)
  · simp only [Env.bind, Function.update_of_ne same] at bound
    exact closed z mem u bound y occurs

theorem mem_part {t : T} {y : X} : y ∈ (e.part vars t).known ↔
    y ∈ e.known ∧ y ∈ reached vars e.look e.known.length t := by
  simp [part]

/-- **Whoever gets `t` has exactly the variables that `t` reaches.** -/
theorem mem_part_iff (closed : e.Closed vars) {t : T} (inside : ∀ y ∈ vars t, y ∈ e.known) {y : X} :
    y ∈ (e.part vars t).known ↔ Reaches vars (bindings e.look) t y := by
  rw [mem_part, mem_reached closed.outClosed inside le_rfl]
  exact ⟨And.right, fun reach => ⟨reach.mem closed.outClosed inside, reach⟩⟩

theorem Closed.part (closed : e.Closed vars) {t : T} (inside : ∀ y ∈ vars t, y ∈ e.known) :
    (e.part vars t).Closed vars := by
  intro x mem u bound y occurs
  obtain ⟨old, found⟩ := mem_part.1 mem
  exact mem_part.2 ⟨closed x old u bound y occurs,
    closed_reached closed.outClosed inside le_rfl x u (bindings_look.2 ⟨old, bound⟩) found y occurs⟩

end Env

/-! ## Changes of cells -/

/-- `b'` has come out of `b`, and every alternative of `b` still finds what it found. -/
structure Keeps (b b' : Branch X T S) : Prop where
  known : b.known ⊆ b'.known
  left : b'.left = b.left
  longer : b.cells.log.length ≤ b'.cells.log.length
  same : ∀ a ∈ b.left, ∀ y ∈ a.known, (b'.cells.rollback restore a.mark).store y =
    (b.cells.rollback restore a.mark).store y

theorem Keeps.refl (b : Branch X T S) : Keeps b b :=
  ⟨fun _ mem => mem, rfl, Nat.le_refl _, fun _ _ _ _ => rfl⟩

theorem Keeps.trans {b b' b'' : Branch X T S} (one : Keeps b b') (two : Keeps b' b'') : Keeps b b'' where
  known := List.Subset.trans one.known two.known
  left := two.left.trans one.left
  longer := one.longer.trans two.longer
  same a mem y old := (two.same a (one.left ▸ mem) y old).trans (one.same a mem y old)

/-- The marks and the variables of the alternatives are nested. -/
structure Stacked (b : Branch X T S) : Prop where
  marks : ∀ a ∈ b.left, a.mark ≤ b.cells.log.length ∧ a.known ⊆ b.known
  stacked : b.left.Pairwise fun newer older => older.mark ≤ newer.mark ∧ older.known ⊆ newer.known

theorem Stacked.keeps {b b' : Branch X T S} (stacked : Stacked b) (keeps : Keeps b b') : Stacked b' where
  marks a mem := by
    rw [keeps.left] at mem
    exact ⟨(stacked.marks a mem).1.trans keeps.longer, List.Subset.trans (stacked.marks a mem).2 keeps.known⟩
  stacked := by rw [keeps.left]; exact stacked.stacked

/-- A variable that the newest alternative does not have is unknown to all of them. -/
theorem Stacked.younger {b : Branch X T S} (stacked : Stacked b) {x : X} (young : b.older x = false) :
    ∀ a ∈ b.left, x ∉ a.known := by
  have order := stacked.stacked
  cases left : b.left with
  | nil => simp
  | cons first rest =>
    rw [left, List.pairwise_cons] at order
    have unknown : x ∉ first.known := by simpa [Branch.older, left] using young
    intro a mem
    rcases List.mem_cons.1 mem with rfl | later
    · exact unknown
    · exact fun known => unknown ((order.1 a later).2 known)

theorem write_store (b : Branch X T S) (x : X) (c : Cell T) :
    (b.write x c).cells.store = Function.update b.cells.store x c := by
  unfold Branch.write
  split <;> rfl

/-- **To bind a variable that has a cell is one write**, also if the value has moved. So if two free variables
meet and one of them has moved, nothing has to move if the other one is bound to it. -/
theorem bind_in_cell {b : Branch X T S} {x : X} (still : b.cells.store x ≠ .moved) (t : T) :
    b.bind store vars x t = b.write x (.bound t) := by
  unfold Branch.bind
  split
  · next moved => exact absurd moved still
  · rfl

/-- A change that nobody recorded is not seen by those who do not have the variable. -/
theorem rollback_replace {L : Keyed (fun _ : X => Cell T)} {x y : X} (other : y ≠ x) (c : Cell T)
    (mark : ℕ) : ((ObservedUndoLog.replace L x c).rollback restore mark).store y =
      (L.rollback restore mark).store y :=
  Logged.rollback_congr_at (L := ObservedUndoLog.replace L x c) (L' := L)
    (restore_keyed (Value := fun _ : X => Cell T)) rfl mark (k := y)
    (.inl (Function.update_of_ne other _ _))

/-- **Every change of a cell keeps what the alternatives find**: the record gives an older variable its
content back, and the others are unknown to them. -/
theorem write_keeps {b : Branch X T S} (stacked : Stacked b) (x : X) (c : Cell T) :
    Keeps b (b.write x c) := by
  cases older : b.older x with
  | true =>
    refine ⟨fun _ mem => mem, rfl, by simp [Branch.write, older, Logged.write], fun a mem y _ => ?_⟩
    have undone : (b.cells.write x c).rollback restore b.cells.log.length = b.cells :=
      Logged.rollback_restores restore (b.cells.write_undoes x c)
    simp only [Branch.write, older, ite_true]
    rw [← Logged.rollback_rollback restore _ (stacked.marks a mem).1, undone]
  | false =>
    refine ⟨fun _ mem => mem, rfl, by simp [Branch.write, older, ObservedUndoLog.replace], ?_⟩
    intro a mem y known
    simp only [Branch.write, older, Bool.false_eq_true, ite_false]
    have other : y ≠ x := by
      rintro rfl
      exact stacked.younger older a mem known
    exact rollback_replace other c a.mark

/-! ## Variables that move -/

section Move

variable (store)

theorem moveOne_keeps {b : Branch X T S} (stacked : Stacked b) (x : X) : Keeps b (b.moveOne store x) := by
  unfold Branch.moveOne
  split
  · exact .refl b
  · obtain ⟨known, left, longer, same⟩ := write_keeps stacked x (.moved : Cell T)
    exact ⟨known, left, longer, same⟩

theorem moveOne_known (b : Branch X T S) (x : X) : (b.moveOne store x).known = b.known := by
  unfold Branch.moveOne
  split <;> rfl

theorem moveOne_store (b : Branch X T S) (x : X) :
    (b.moveOne store x).cells.store = Function.update b.cells.store x .moved := by
  unfold Branch.moveOne
  split
  · next moved => rw [← moved, Function.update_eq_self]
  · exact write_store b x .moved

/-- Moving changes nothing that the branch reads. -/
theorem moveOne_content (b : Branch X T S) (x y : X) :
    content store (b.moveOne store x).cells.store (b.moveOne store x).shared y =
      content store b.cells.store b.shared y := by
  unfold Branch.moveOne
  split
  · rfl
  · by_cases same : y = x
    · subst same
      simp [content, write_store, store.find_add]
    · simp [content, write_store, store.find_add, Function.update_of_ne same]

theorem moveOne_find (b : Branch X T S) (x y : X) :
    store.find (b.moveOne store x).shared y =
      if y = x ∧ (b.cells.store x).gone = false then some (content store b.cells.store b.shared x)
      else store.find b.shared y := by
  unfold Branch.moveOne
  split
  · next moved => simp [moved, Cell.gone]
  · next still =>
    have cell : (b.cells.store x).gone = false := by
      unfold Cell.gone
      split
      · next moved => exact absurd moved still
      · rfl
    by_cases same : y = x
    · subst same
      simp [store.find_add, cell]
    · simp [store.find_add, same]

variable {store}

private theorem fold_spec (l : List X) : ∀ {b : Branch X T S}, Stacked b →
    let b' := l.foldl (Branch.moveOne store) b
    Keeps b b' ∧ b'.known = b.known ∧
      (∀ y, b'.cells.store y = if y ∈ l then .moved else b.cells.store y) ∧
      (∀ y, content store b'.cells.store b'.shared y = content store b.cells.store b.shared y) ∧
      ∀ y, store.find b'.shared y =
        if y ∈ l ∧ (b.cells.store y).gone = false then some (content store b.cells.store b.shared y)
        else store.find b.shared y := by
  induction l with
  | nil => exact fun {b} _ => ⟨.refl b, rfl, by simp, fun _ => rfl, by simp⟩
  | cons x l ih =>
    intro b stacked
    have first := moveOne_keeps store stacked x
    obtain ⟨keeps, known, cells, reads, finds⟩ := ih (stacked.keeps first)
    refine ⟨first.trans keeps, known.trans (moveOne_known store b x), fun y => ?_,
      fun y => (reads y).trans (moveOne_content store b x y), fun y => ?_⟩
    · rw [List.foldl_cons, cells, moveOne_store]
      by_cases same : y = x
      · subst same; simp
      · simp [same]
    · rw [List.foldl_cons, finds, moveOne_content, moveOne_store, moveOne_find]
      by_cases same : y = x
      · subst same; simp [Cell.gone]
      · simp [same]

/-- **What moving a set of variables does**: their cells say so, the version has their values, nothing
reads differently, and the alternatives still find what they found. -/
theorem move_spec {b : Branch X T S} (stacked : Stacked b) (R : Finset X) :
    Keeps b (b.move store R) ∧ (b.move store R).known = b.known ∧
      (∀ y, (b.move store R).cells.store y =
        if y ∈ b.known ∧ y ∈ R then .moved else b.cells.store y) ∧
      (∀ y, content store (b.move store R).cells.store (b.move store R).shared y =
        content store b.cells.store b.shared y) ∧
      ∀ y, store.find (b.move store R).shared y =
        if (y ∈ b.known ∧ y ∈ R) ∧ (b.cells.store y).gone = false
        then some (content store b.cells.store b.shared y) else store.find b.shared y := by
  simpa [Branch.move] using fold_spec (store := store) (b.known.filter (· ∈ R)) stacked

end Move

/-! ## One operation -/

namespace Represents

variable {b b' : Branch X T S} {s : Separate X T}

theorem stackedBranch (r : Represents store vars b s) : Stacked b := ⟨r.marks, r.stacked⟩

/-- A change that keeps what the alternatives find has to be right only for the branch itself. -/
theorem change (r : Represents store vars b s) (keeps : Keeps b b') {e : Env X T}
    (known : b'.known = e.known) (now : Holds store vars b'.cells.store b'.shared e)
    (closed : e.Closed vars) (apart : Apart store vars b'.shared) :
    Represents store vars b' {s with now := e} where
  known := known
  now := now
  left := by
    rw [keeps.left]
    refine forall₂_imp_mem r.left fun a mem e' mem' ⟨same, holds⟩ => ⟨same, ?_⟩
    exact holds.congr (r.closed.2 e' mem') fun y old => keeps.same a mem y (same ▸ old)
  marks := (r.stackedBranch.keeps keeps).marks
  stacked := (r.stackedBranch.keeps keeps).stacked
  closed := ⟨closed, r.closed.2⟩
  apart := ⟨apart, by rw [keeps.left]; exact r.apart.2⟩

/-- **Moving keeps everything, for any set of variables that no binding leaves**: the version mentions only
what is there, and the branch reads what it read before. So a machine may move more than a term needs, for
instance all variables of an activation, if it moves what they reach as well. -/
theorem move_closed (r : Represents store vars b s) {R : Finset X}
    (within : ∀ y ∈ R, y ∈ s.now.known) (closedR : Closed vars s.now.look (· ∈ R)) :
    Represents store vars (b.move store R) s ∧ ∀ y ∈ R, (b.move store R).cells.store y = .moved := by
  obtain ⟨keeps, known, cells, reads, finds⟩ := move_spec (store := store) r.stackedBranch R
  have moved : ∀ y ∈ R, (b.move store R).cells.store y = .moved := fun y mem => by
    rw [cells, ite_eq_left ⟨r.known ▸ within y mem, mem⟩]
  have there : ∀ y ∈ s.now.known, (b.move store R).cells.store y = .moved →
      (store.find (b.move store R).shared y).isSome := by
    intro y old here
    rw [finds]
    split
    · rfl
    · next not =>
      rw [cells] at here
      split at here
      · next mem =>
        have gone : (b.cells.store y).gone = true := by
          cases h : (b.cells.store y).gone
          · exact absurd ⟨mem, h⟩ not
          · rfl
        refine r.now.there y old ?_
        cases h : b.cells.store y <;> simp [h, Cell.gone] at gone ⊢
      · exact r.now.there y old here
  refine ⟨r.change keeps (known.trans r.known) ⟨?_, there, ?_⟩ r.closed.1 ?_, moved⟩
  · exact fun x mem => (reads x).trans (r.now.reads x mem)
  · intro x mem here t bound y occurs
    by_cases found : x ∈ R
    · exact moved y (closedR x t (Env.bindings_look.2 ⟨mem, bound⟩) found y occurs)
    · rw [cells, ite_eq_right fun both => found both.2] at here
      have before := r.now.apart x mem here t bound y occurs
      rw [cells]
      split
      · rfl
      · exact before
  · intro x t bound y occurs
    have grows : ∀ z, (store.find b.shared z).isSome → (store.find (b.move store R).shared z).isSome := by
      intro z old
      rw [finds]
      split
      · rfl
      · exact old
    rw [finds] at bound
    split at bound
    · next new =>
      have value : s.now.value x = some t :=
        (r.now.reads x (r.known ▸ new.1.1)).symm.trans (Option.some.inj bound)
      have mem := closedR x t (Env.bindings_look.2 ⟨r.known ▸ new.1.1, value⟩) new.1.2 y occurs
      exact there y (within y mem) (moved y mem)
    · exact grows y (r.apart.1 x t bound y occurs)

/-- What a term reaches is such a set. -/
theorem move (r : Represents store vars b s) {t : T} (inside : ∀ y ∈ vars t, y ∈ b.known) :
    Represents store vars (b.move store (b.reached store vars t)) s ∧
      ∀ y ∈ b.reached store vars t,
        (b.move store (b.reached store vars t)).cells.store y = .moved := by
  have inside' : ∀ y ∈ vars t, y ∈ s.now.known := r.known ▸ inside
  rw [r.reached_eq]
  exact r.move_closed (reached_subset r.closed.1.outClosed inside' _)
    (closed_reached r.closed.1.outClosed inside' le_rfl)

theorem make (r : Represents store vars b s) {x : X} (new : x ∉ b.known) :
    Represents store vars
      {b with known := x :: b.known, cells := ObservedUndoLog.replace b.cells x .free}
      {s with now := s.now.make x} := by
  refine r.change (b' := {b with
      known := x :: b.known, cells := ObservedUndoLog.replace b.cells x .free})
    ⟨List.subset_cons_self _ _, rfl, Nat.le_refl _, ?_⟩ ?_ ⟨?_, ?_, ?_⟩
    (r.closed.1.make x) r.apart.1
  · intro a mem y known
    have other : y ≠ x := by
      rintro rfl
      exact new ((r.marks a mem).2 known)
    exact rollback_replace other .free a.mark
  · simp [Env.make, r.known]
  all_goals
    intro z mem
    by_cases same : z = x
    · subst same
      simp [ObservedUndoLog.replace, content, Env.make]
  · have old : z ∈ s.now.known := (List.mem_cons.1 mem).resolve_left same
    simpa [ObservedUndoLog.replace, content, Env.make, same] using r.now.reads z old
  · have old : z ∈ s.now.known := (List.mem_cons.1 mem).resolve_left same
    simpa [ObservedUndoLog.replace, same] using r.now.there z old
  · have old : z ∈ s.now.known := (List.mem_cons.1 mem).resolve_left same
    intro moved t bound y occurs
    simp only [ObservedUndoLog.replace, Function.update_of_ne same] at moved
    simp only [Env.make, Function.update_of_ne same] at bound
    have known : y ∈ s.now.known := r.closed.1 z old t bound y occurs
    have other : y ≠ x := fun eq => new (r.known ▸ eq ▸ known)
    simpa [ObservedUndoLog.replace, other] using r.now.apart z old moved t bound y occurs

theorem bind (r : Represents store vars b s) {x : X} {t : T} (known : x ∈ b.known)
    (inside : ∀ y ∈ vars t, y ∈ b.known) :
    Represents store vars (b.bind store vars x t) {s with now := s.now.bind x t} := by
  have known' : x ∈ s.now.known := r.known ▸ known
  have closed := r.closed.1.bind x (t := t) fun y mem => r.known ▸ inside y mem
  unfold Branch.bind
  split
  · next gone =>
    obtain ⟨q, moved⟩ := r.move inside
    set b' := b.move store (b.reached store vars t)
    have there : ∀ y ∈ vars t, (store.find b'.shared y).isSome := fun y occurs =>
      q.now.there y (r.known ▸ inside y occurs) (moved y (vars_subset_reached t _ y occurs))
    have goneNow : b'.cells.store x = .moved := by
      have := (move_spec (store := store) r.stackedBranch (b.reached store vars t)).2.2.1 x
      rw [this, gone, ite_self]
    refine q.change (b' := {b' with shared := store.add b'.shared x (some t)})
      ⟨fun _ mem => mem, rfl, Nat.le_refl _, fun _ _ _ _ => rfl⟩ q.known ⟨?_, ?_, ?_⟩ closed ?_
    · intro z mem
      by_cases same : z = x
      · subst same
        simp [content, goneNow, store.find_add, Env.bind]
      · have before := q.now.reads z mem
        simpa [content, store.find_add, Env.bind, same] using before
    · intro z mem moved
      by_cases same : z = x
      · subst same; simp [store.find_add]
      · simpa [store.find_add, same] using q.now.there z mem moved
    · intro z mem gone' u bound y occurs
      by_cases same : z = x
      · subst same
        simp only [Env.bind, Function.update_self, Option.some.injEq] at bound
        exact moved y (vars_subset_reached t _ y (bound ▸ occurs))
      · simp only [Env.bind, Function.update_of_ne same] at bound
        exact q.now.apart z mem gone' u bound y occurs
    · intro z u bound y occurs
      have grows : (store.find b'.shared y).isSome →
          (store.find (store.add b'.shared x (some t)) y).isSome := by
        intro old
        by_cases same : y = x
        · subst same; simp [store.find_add]
        · simpa [store.find_add, same] using old
      by_cases same : z = x
      · subst same
        simp only [store.find_add, Function.update_self, Option.some.injEq] at bound
        exact grows (there y (bound ▸ occurs))
      · simp only [store.find_add, Function.update_of_ne same] at bound
        exact grows (q.apart.1 z u bound y occurs)
  · next still =>
    have keeps := write_keeps r.stackedBranch x (.bound t : Cell T)
    refine r.change keeps r.known ⟨?_, ?_, ?_⟩ closed r.apart.1
    · intro z mem
      by_cases same : z = x
      · subst same
        simp [content, write_store, Env.bind]
      · have cell : (b.write x (.bound t : Cell T)).cells.store z = b.cells.store z := by
          rw [write_store, Function.update_of_ne same]
        exact ((content_congr cell).trans (r.now.reads z mem)).trans (by simp [Env.bind, same])
    · intro z mem moved
      by_cases same : z = x
      · subst same; simp [write_store] at moved
      · rw [write_store, Function.update_of_ne same] at moved
        exact r.now.there z mem moved
    · intro z mem moved u bound y occurs
      by_cases same : z = x
      · subst same; simp [write_store] at moved
      · rw [write_store, Function.update_of_ne same] at moved
        simp only [Env.bind, Function.update_of_ne same] at bound
        have before := r.now.apart z mem moved u bound y occurs
        have other : y ≠ x := by
          rintro rfl
          exact still before
        rw [write_store, Function.update_of_ne other]
        exact before

theorem leave (r : Represents store vars b s) :
    Represents store vars {b with left := ⟨b.cells.log.length, b.known, b.shared⟩ :: b.left}
      {s with left := s.now :: s.left} where
  known := r.known
  now := r.now
  left := .cons ⟨r.known, by rw [Logged.rollback_length]; exact r.now⟩ r.left
  marks := List.forall_mem_cons.2 ⟨⟨Nat.le_refl _, fun _ mem => mem⟩, r.marks⟩
  stacked := List.pairwise_cons.2 ⟨r.marks, r.stacked⟩
  closed := ⟨r.closed.1, List.forall_mem_cons.2 ⟨r.closed.1, r.closed.2⟩⟩
  apart := ⟨r.apart.1, List.forall_mem_cons.2 ⟨r.apart.1, r.apart.2⟩⟩

theorem back (r : Represents store vars b s) :
    Represents store vars b.back (match s.left with | [] => s | e :: older => ⟨e, older⟩) := by
  have pairs := r.left
  have marks := r.marks
  have stacked := r.stacked
  have closed := r.closed.2
  have apart := r.apart.2
  unfold Branch.back
  cases left : b.left with
  | nil =>
    rw [left] at pairs
    cases left' : s.left with
    | nil => exact r
    | cons e older => rw [left'] at pairs; cases pairs
  | cons a rest =>
    rw [left] at pairs marks stacked apart
    cases left' : s.left with
    | nil => rw [left'] at pairs; cases pairs
    | cons e older =>
      rw [left'] at pairs closed
      obtain ⟨⟨known, holds⟩, others⟩ := List.forall₂_cons.1 pairs
      obtain ⟨here, further⟩ := List.pairwise_cons.1 stacked
      have fits := (marks a List.mem_cons_self).1
      refine ⟨known, holds, ?_, fun a' mem => ⟨?_, (here a' mem).2⟩, further,
        ⟨closed e List.mem_cons_self, fun e' mem => closed e' (List.mem_cons_of_mem _ mem)⟩,
        ⟨apart a List.mem_cons_self, fun a' mem => apart a' (List.mem_cons_of_mem _ mem)⟩⟩
      · refine forall₂_imp_mem others fun a' mem _ _ found => ?_
        rw [Logged.rollback_rollback restore _ (here a' mem).1]
        exact found
      · have : (b.cells.rollback restore a.mark).log.length = a.mark := by
          simp [Logged.rollback, fits]
        rw [this]
        exact (here a' mem).1

theorem cut (r : Represents store vars b s) (n : ℕ) :
    Represents store vars {b with left := b.left.drop n} {s with left := s.left.drop n} where
  known := r.known
  now := r.now
  left := List.forall₂_drop n r.left
  marks a mem := r.marks a (List.mem_of_mem_drop mem)
  stacked := r.stacked.drop
  closed := ⟨r.closed.1, fun e mem => r.closed.2 e (List.mem_of_mem_drop mem)⟩
  apart := ⟨r.apart.1, fun a mem => r.apart.2 a (List.mem_of_mem_drop mem)⟩

/-- What a term reaches, taken together with the version, is a branch that has its part of the
environment and no cell of its own. -/
theorem handed (r : Represents store vars b s) {t : T} (inside : ∀ y ∈ vars t, y ∈ b.known)
    (gone : ∀ y ∈ b.reached store vars t, b.cells.store y = .moved) :
    Represents store vars
      ⟨b.known.filter (· ∈ b.reached store vars t), ⟨fun _ => .moved, []⟩, b.shared, []⟩
      ⟨s.now.part vars t, []⟩ := by
  have found : ∀ y ∈ (s.now.part vars t).known,
      y ∈ s.now.known ∧ b.cells.store y = .moved := fun y mem => by
    have both := Env.mem_part.1 mem
    exact ⟨both.1, gone y (by rw [r.reached_eq]; exact both.2)⟩
  refine ⟨?_, ⟨fun x mem => ?_, fun x mem _ => ?_, fun _ _ _ _ _ _ _ => rfl⟩, .nil, nofun, .nil,
    ⟨r.closed.1.part (r.known ▸ inside), nofun⟩, ⟨r.apart.1, nofun⟩⟩
  · simp [Env.part, r.known, r.reached_eq]
  · obtain ⟨old, moved⟩ := found x mem
    have reads := r.now.reads x old
    simp only [content, moved] at reads
    exact reads
  · obtain ⟨old, moved⟩ := found x mem
    exact r.now.there x old moved

/-- A copy of what a term reaches is a branch that has its part of the environment in cells of its
own. -/
theorem copied (r : Represents store vars b s) {t : T} (inside : ∀ y ∈ vars t, y ∈ b.known) :
    Represents store vars
      ⟨b.known.filter (· ∈ b.reached store vars t),
        ⟨fun x => .of (content store b.cells.store b.shared x), []⟩, store.start, []⟩
      ⟨s.now.part vars t, []⟩ := by
  have cell : ∀ x, Cell.of (content store b.cells.store b.shared x) ≠ .moved := by
    intro x
    cases content store b.cells.store b.shared x <;> simp [Cell.of]
  refine ⟨?_, ⟨fun x mem => ?_, fun x _ moved => absurd moved (cell x),
      fun x _ moved => absurd moved (cell x)⟩, .nil, nofun, .nil,
    ⟨r.closed.1.part (r.known ▸ inside), nofun⟩, ⟨fun x t there => ?_, nofun⟩⟩
  · simp [Env.part, r.known, r.reached_eq]
  · exact (content_copy _ _ x).trans (r.now.reads x (Env.mem_part.1 mem).1)
  · rw [store.find_start] at there
    cases there

/-- An alternative with the cells as they were for it is a branch with its environment. -/
theorem detached (r : Represents store vars b s) {n : ℕ} {a : Alternative X S} {e : Env X T}
    (here : b.left[n]? = some a) (there : s.left[n]? = some e) :
    Represents store vars ⟨a.known, ⟨(b.cells.rollback restore a.mark).store, []⟩, a.shared, []⟩
      ⟨e, []⟩ := by
  have pair : a.known = e.known ∧
      Holds store vars (b.cells.rollback restore a.mark).store a.shared e := by
    have all := (List.forall₂_iff_get.1 r.left).2
    obtain ⟨lt, get⟩ := List.getElem?_eq_some_iff.1 here
    obtain ⟨lt', get'⟩ := List.getElem?_eq_some_iff.1 there
    have := all n lt lt'
    rwa [List.get_eq_getElem, List.get_eq_getElem, get, get'] at this
  exact ⟨pair.1, pair.2, .nil, nofun, .nil,
    ⟨r.closed.2 e (List.mem_of_getElem? there), nofun⟩,
    ⟨r.apart.2 a (List.mem_of_getElem? here), nofun⟩⟩

theorem without (r : Represents store vars b s) (n : ℕ) :
    Represents store vars {b with left := b.left.eraseIdx n} {s with left := s.left.eraseIdx n} where
  known := r.known
  now := r.now
  left := by
    have all : ∀ (l : List (Alternative X S)) (l' : List (Env X T)) (n : ℕ),
        List.Forall₂ (fun a e => a.known = e.known ∧
          Holds store vars (b.cells.rollback restore a.mark).store a.shared e) l l' →
        List.Forall₂ (fun a e => a.known = e.known ∧
          Holds store vars (b.cells.rollback restore a.mark).store a.shared e)
          (l.eraseIdx n) (l'.eraseIdx n) := by
      intro l l' n pairs
      induction pairs generalizing n with
      | nil => simp
      | cons first rest ih =>
        cases n with
        | zero => simpa using rest
        | succ n => simpa using ⟨first, ih n⟩
    exact all _ _ n r.left
  marks a mem := r.marks a (List.mem_of_mem_eraseIdx mem)
  stacked := r.stacked.sublist (List.eraseIdx_sublist ..)
  closed := ⟨r.closed.1, fun e mem => r.closed.2 e (List.mem_of_mem_eraseIdx mem)⟩
  apart := ⟨r.apart.1, fun a mem => r.apart.2 a (List.mem_of_mem_eraseIdx mem)⟩

/-- **Records of variables that the newest alternative does not have can go.** -/
theorem tidy (r : Represents store vars b s) : Represents store vars b.tidy s := by
  have pairs := r.left
  have marks := r.marks
  have stacked := r.stacked
  have apart := r.apart
  unfold Branch.tidy
  split
  · next none =>
    rw [none, List.forall₂_nil_left_iff] at pairs
    exact ⟨r.known, r.now, by rw [none, List.forall₂_nil_left_iff]; exact pairs, by rw [none]; nofun,
      by rw [none]; exact .nil, r.closed, ⟨apart.1, by rw [none]; nofun⟩⟩
  · next a rest left =>
    have fits := (marks a (left ▸ List.mem_cons_self)).1
    have below : ∀ a' ∈ b.left, a'.mark ≤ a.mark ∧ a'.known ⊆ a.known := by
      rw [left] at stacked ⊢
      exact List.forall_mem_cons.2 ⟨⟨Nat.le_refl _, fun _ mem => mem⟩, (List.pairwise_cons.1 stacked).1⟩
    refine ⟨r.known, r.now, ?_, fun a' mem => ⟨?_, (marks a' mem).2⟩, stacked, r.closed, apart⟩
    · refine forall₂_imp_mem pairs fun a' mem e mem' ⟨known, holds⟩ => ⟨known, ?_⟩
      refine holds.congr (r.closed.2 e mem') fun y old => ?_
      have seen : decide (y ∈ a.known) = true := by simpa using (below a' mem).2 (known ▸ old)
      have loc := (restore_keyed (Value := fun _ : X => Cell T)).toLocalUndo
      have short : a'.mark ≤ (b.cells.log.take a.mark).length := by
        simpa [fits] using (below a' mem).1
      simp only [Logged.rollback]
      conv_rhs => rw [← List.take_append_drop a.mark b.cells.log]
      rw [List.drop_append_of_le_length short, List.drop_append_of_le_length short,
        List.foldr_append, List.foldr_append]
      exact loc.foldr_congr _ (loc.foldr_filter (fun z => decide (z ∈ a.known)) _ _ seen)
    · have := (below a' mem).1
      simp only [List.length_append, List.length_take, Nat.min_eq_left fits]
      omega

end Represents

/-- **Every operation keeps it**, for the branch that does it and for the branches that it makes. -/
theorem step_represents {b : Branch X T S} {s : Separate X T} (r : Represents store vars b s)
    (op : Op X T) :
    Represents store vars (b.step store vars op).1 (s.step vars op).1 ∧
      List.Forall₂ (Represents store vars) (b.step store vars op).2 (s.step vars op).2 := by
  have known := r.known
  cases op with
  | make x =>
    refine ⟨?_, .nil⟩
    simp only [Branch.step, Separate.step, known]
    split
    · exact r
    · next new =>
      have := r.make (x := x) (by rw [known]; exact new)
      rwa [known] at this
  | bind x t =>
    refine ⟨?_, .nil⟩
    simp only [Branch.step, Separate.step, known]
    split
    · next can => exact r.bind (by rw [known]; exact can.1) (by rw [known]; exact can.2)
    · exact r
  | read x => exact ⟨r, .nil⟩
  | leave => exact ⟨r.leave, .nil⟩
  | back => exact ⟨r.back, .nil⟩
  | cut n => exact ⟨r.cut n, .nil⟩
  | escape t =>
    simp only [Branch.step, Separate.step, known]
    split
    · next can =>
      have inside : ∀ y ∈ vars t, y ∈ b.known := by rw [known]; exact can
      obtain ⟨q, gone⟩ := r.move inside
      have same : (b.move store (b.reached store vars t)).reached store vars t =
          b.reached store vars t := by rw [q.reached_eq, r.reached_eq]
      have out := q.handed (t := t) (by rw [q.known]; exact can) (by rw [same]; exact gone)
      rw [same, q.known] at out
      exact ⟨q, .cons out .nil⟩
    · exact ⟨r, .nil⟩
  | copy t =>
    simp only [Branch.step, Separate.step, known]
    split
    · next can =>
      have out := r.copied (t := t) (by rw [known]; exact can)
      rw [known] at out
      exact ⟨r, .cons out .nil⟩
    · exact ⟨r, .nil⟩
  | detach n =>
    have same : b.left[n]? = none ↔ s.left[n]? = none := by
      rw [List.getElem?_eq_none_iff, List.getElem?_eq_none_iff, r.left.length_eq]
    simp only [Branch.step, Separate.step]
    cases here : b.left[n]? with
    | none => rw [same.1 here]; exact ⟨r, .nil⟩
    | some a =>
      cases there : s.left[n]? with
      | none => rw [same.2 there] at here; cases here
      | some e => exact ⟨r.without n, .cons (r.detached here there) .nil⟩
  | tidy => exact ⟨r.tidy, .nil⟩

/-! ## Runs -/

section OneRun

variable {B : Type*} {step : B → Op X T → B × List B}

omit [DecidableEq X] in
theorem run_append (l : List B) (first last : List (ℕ × Op X T)) :
    run step l (first ++ last) = run step (run step l first) last := List.foldl_append

omit [DecidableEq X] in
/-- The branch that does an operation. -/
theorem act_here {l : List B} {i : ℕ} {b : B} (here : l[i]? = some b) (op : Op X T) :
    (act step l (i, op))[i]? = some (step b op).1 := by
  have lt := (List.getElem?_eq_some_iff.1 here).1
  simp only [act, here]
  rw [List.getElem?_append_left (by simpa using lt), List.getElem?_set_self lt]

omit [DecidableEq X] in
/-- What one branch does leaves the others as they are. -/
theorem act_other {l : List B} {o : ℕ × Op X T} {j : ℕ} {b : B} (here : l[j]? = some b)
    (other : o.1 ≠ j) : (act step l o)[j]? = some b := by
  have lt := (List.getElem?_eq_some_iff.1 here).1
  unfold act
  split
  · exact here
  · rw [List.getElem?_append_left (by simpa using lt), List.getElem?_set_ne other, here]

omit [DecidableEq X] in
theorem run_other {l : List B} {ops : List (ℕ × Op X T)} {j : ℕ} {b : B} (here : l[j]? = some b)
    (others : ∀ o ∈ ops, o.1 ≠ j) : (run step l ops)[j]? = some b := by
  induction ops generalizing l with
  | nil => exact here
  | cons o rest ih =>
    exact ih (act_other here (others o List.mem_cons_self))
      fun o' mem => others o' (List.mem_cons_of_mem _ mem)

omit [DecidableEq X] in
/-- A run in which only branch `i` does something is what this branch does. -/
theorem run_one {i : ℕ} (ops : List (Op X T)) : ∀ {l : List B} {b : B}, l[i]? = some b →
    (run step l (ops.map fun op => (i, op)))[i]? = some (ops.foldl (fun b op => (step b op).1) b) := by
  induction ops with
  | nil => exact fun here => here
  | cons op ops ih => exact fun here => ih (act_here here op)

omit [DecidableEq X] in
/-- **What the others do does not touch a branch.** After a run of all branches, branch `i` is what its own operations
have made of it. -/
theorem run_own {i : ℕ} (ops : List (ℕ × Op X T)) : ∀ {l : List B} {b : B}, l[i]? = some b →
    (run step l ops)[i]? =
      some (((ops.filter fun o => o.1 = i).map (·.2)).foldl (fun b op => (step b op).1) b) := by
  induction ops with
  | nil => exact fun here => here
  | cons o ops ih =>
    intro l b here
    obtain ⟨j, op⟩ := o
    by_cases own : j = i
    · subst own
      rw [List.filter_cons_of_pos (by simp)]
      exact ih (act_here here op)
    · rw [List.filter_cons_of_neg (by simpa using own)]
      exact ih (act_other here own)

omit [DecidableEq X] in
/-- What every operation of a run keeps, for the branch that does it and for those that it makes, holds of
all branches after the run. -/
theorem run_invariant {P : B → Prop} {ops : List (ℕ × Op X T)}
    (each : ∀ b, P b → ∀ o ∈ ops, P (step b o.2).1 ∧ ∀ n ∈ (step b o.2).2, P n) {l : List B}
    (start : ∀ b ∈ l, P b) : ∀ b ∈ run step l ops, P b := by
  induction ops generalizing l with
  | nil => exact start
  | cons o rest ih =>
    refine ih (fun b holds o' mem => each b holds o' (List.mem_cons_of_mem _ mem)) ?_
    intro b mem
    simp only [act] at mem
    split at mem
    · exact start b mem
    · next b' here =>
      have both := each b' (start b' (List.mem_of_getElem? here)) o List.mem_cons_self
      rcases List.mem_append.1 mem with old | new
      · rcases List.mem_or_eq_of_mem_set old with old | rfl
        · exact start b old
        · exact both.1
      · exact both.2 b new

end OneRun

section Runs

variable {A B : Type*} {R : A → B → Prop} {step : A → Op X T → A × List A}
  {step' : B → Op X T → B × List B}

omit [DecidableEq X] in
private theorem forall₂_set {l : List A} {l' : List B} (all : List.Forall₂ R l l') {a : A} {b : B}
    (new : R a b) (i : ℕ) : List.Forall₂ R (l.set i a) (l'.set i b) := by
  induction all generalizing i with
  | nil => exact .nil
  | cons first rest ih =>
    cases i with
    | zero => exact .cons new rest
    | succ i => exact .cons first (ih i)

omit [DecidableEq X] in
/-- Two machines whose branches are related before an operation have related branches after it. -/
theorem act_related
    (each : ∀ a b op, R a b → R (step a op).1 (step' b op).1 ∧ List.Forall₂ R (step a op).2 (step' b op).2)
    {l : List A} {l' : List B} (all : List.Forall₂ R l l') (o : ℕ × Op X T) :
    List.Forall₂ R (act step l o) (act step' l' o) := by
  unfold act
  have len := all.length_eq
  cases here : l[o.1]? with
  | none =>
    have there : l'[o.1]? = none := by
      rw [List.getElem?_eq_none_iff] at here ⊢
      omega
    rw [there]
    exact all
  | some a =>
    cases there : l'[o.1]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at there
      have := (List.getElem?_eq_some_iff.1 here).1
      omega
    | some b =>
      obtain ⟨lt, get⟩ := List.getElem?_eq_some_iff.1 here
      obtain ⟨lt', get'⟩ := List.getElem?_eq_some_iff.1 there
      have pair := (List.forall₂_iff_get.1 all).2 o.1 lt lt'
      rw [List.get_eq_getElem, List.get_eq_getElem, get, get'] at pair
      obtain ⟨one, new⟩ := each a b o.2 pair
      exact List.rel_append (forall₂_set all one o.1) new

omit [DecidableEq X] in
/-- And after a run. -/
theorem run_related
    (each : ∀ a b op, R a b → R (step a op).1 (step' b op).1 ∧ List.Forall₂ R (step a op).2 (step' b op).2)
    (ops : List (ℕ × Op X T)) {l : List A} {l' : List B} (all : List.Forall₂ R l l') :
    List.Forall₂ R (run step l ops) (run step' l' ops) := by
  induction ops generalizing l l' with
  | nil => exact all
  | cons o rest ih => exact ih (act_related each all o)

omit [DecidableEq X] in
/-- If related branches read the same, whoever asks gets the same answer. -/
theorem ask_related {look : A → X → Option (Option T)} {look' : B → X → Option (Option T)}
    (same : ∀ a b, R a b → look a = look' b) {l : List A} {l' : List B} (all : List.Forall₂ R l l')
    (i : ℕ) (x : X) : ask look l i x = ask look' l' i x := by
  unfold ask
  induction all generalizing i with
  | nil => rfl
  | cons first rest ih =>
    cases i with
    | zero => simp [same _ _ first]
    | succ i => simpa using ih i

end Runs

theorem begin_represents : List.Forall₂ (Represents store vars) (begin store) [{}] :=
  .cons ⟨rfl, ⟨nofun, nofun, nofun⟩, .nil, nofun, .nil, ⟨Env.closed_empty, nofun⟩,
    ⟨fun x t there => absurd (store.find_start x) (by rw [there]; simp), nofun⟩⟩ .nil

/-- **After every run each branch of the machine stands for its branch with separate
environments.** -/
theorem run_represents (store : Versions X T S) (vars : T → List X) (ops : List (ℕ × Op X T)) :
    List.Forall₂ (Represents store vars) (run (Branch.step store vars) (begin store) ops)
      (run (Separate.step vars) [{}] ops) :=
  run_related (fun _ _ op r => step_represents r op) ops begin_represents

/-- **Both machines have the same branches.** After every run there are as many, each has the same
variables in the same order of age, gets the same answers, and has left as many alternatives. -/
theorem same_branches (store : Versions X T S) (vars : T → List X) (ops : List (ℕ × Op X T)) :
    (run (Branch.step store vars) (begin store) ops).map
        (fun b => (b.known, b.look store, b.left.length)) =
      (run (Separate.step vars) [{}] ops).map fun s => (s.now.known, s.look, s.left.length) := by
  have all := run_represents store vars ops
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact all.imp fun b s r => by rw [r.known, r.look_eq, r.left.length_eq]; rfl

/-- **Every branch reads what it would read if it had an environment of its own.** For every sequence
of operations, whoever does them, every branch `i` and every variable `x`: the cells, the log and the
shared versions give the same answer as separate environments. -/
theorem every_branch_reads_its_own (store : Versions X T S) (vars : T → List X)
    (ops : List (ℕ × Op X T)) (i : ℕ) (x : X) :
    ask (Branch.look store) (run (Branch.step store vars) (begin store) ops) i x =
      ask Separate.look (run (Separate.step vars) [{}] ops) i x :=
  ask_related (fun _ _ r => r.look_eq) (run_represents store vars ops) i x

/-- Going back `n + 1` times takes alternative `n`, and leaves the older ones. -/
theorem run_backs {i : ℕ} {e : Env X T} (n : ℕ) : ∀ {l : List (Separate X T)} {s : Separate X T},
    l[i]? = some s → s.left[n]? = some e →
      (run (Separate.step vars) l (List.replicate (n + 1) (i, .back)))[i]? =
        some ⟨e, s.left.drop (n + 1)⟩ := by
  induction n with
  | zero =>
    intro l s here left
    obtain ⟨now, _ | ⟨first, older⟩⟩ := s
    · simp at left
    · obtain rfl : first = e := by simpa using left
      exact act_here here .back
  | succ n ih =>
    intro l s here left
    obtain ⟨now, _ | ⟨first, older⟩⟩ := s
    · simp at left
    · rw [List.replicate_succ]
      exact ih (act_here here .back) (by simpa [Separate.step] using left)

/-- **Every alternative finds its own environment.** For every sequence of operations: if branch `i` has
left alternative `n`, counted from the newest, and `e` is the environment that belongs to it, then the
machine reads `e` after going back to it. -/
theorem every_alternative_finds_its_own (store : Versions X T S) (vars : T → List X)
    (ops : List (ℕ × Op X T)) {i n : ℕ} {s : Separate X T} {e : Env X T}
    (here : (run (Separate.step vars) [{}] ops)[i]? = some s) (left : s.left[n]? = some e) (x : X) :
    ask (Branch.look store)
        (run (Branch.step store vars) (begin store) (ops ++ List.replicate (n + 1) (i, .back))) i x =
      e.look x := by
  rw [every_branch_reads_its_own, run_append, ask, run_backs n here left]
  rfl

/-- An alternative has `d` newer ones above it on the stack of its branch. How many are there after this
operation of the branch? `none` if the alternative is not on the stack any more: the branch has gone back to
it, has discarded it, or has taken it off. -/
def Op.newer (d : ℕ) : Op X T → Option ℕ
  | .leave => some (d + 1)
  | .back => if d = 0 then none else some (d - 1)
  | .cut n => if n ≤ d then some (d - n) else none
  | .detach n => if n < d then some (d - 1) else if n = d then none else some d
  | _ => some d

/-- The same after a run, for an alternative of branch `i`. What the others do does not matter. -/
def newerAfter (i : ℕ) : List (ℕ × Op X T) → ℕ → Option ℕ
  | [], d => some d
  | o :: ops, d => if o.1 = i then (o.2.newer d).bind (newerAfter i ops) else newerAfter i ops d

private theorem step_newer {s : Separate X T} {e : Env X T} {d d' : ℕ} (left : s.left[d]? = some e)
    {op : Op X T} (stays : op.newer d = some d') : (s.step vars op).1.left[d']? = some e := by
  cases op with
  | make x | bind x t =>
    obtain rfl : d = d' := by simpa [Op.newer] using stays
    simp only [Separate.step]
    split <;> exact left
  | read x | escape t | copy t | tidy =>
    obtain rfl : d = d' := by simpa [Op.newer] using stays
    exact left
  | leave =>
    obtain rfl : d + 1 = d' := by simpa [Op.newer] using stays
    simpa [Separate.step] using left
  | back =>
    obtain ⟨some, rfl⟩ : d ≠ 0 ∧ d - 1 = d' := by simpa [Op.newer] using stays
    obtain ⟨d, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    obtain ⟨now, _ | ⟨first, older⟩⟩ := s
    · simp at left
    · simpa [Separate.step] using left
  | cut n =>
    obtain ⟨le, rfl⟩ : n ≤ d ∧ d - n = d' := by simpa [Op.newer] using stays
    simpa [Separate.step, List.getElem?_drop, Nat.add_sub_cancel' le] using left
  | detach n =>
    have inside : d < s.left.length := (List.getElem?_eq_some_iff.1 left).1
    simp only [Op.newer] at stays
    simp only [Separate.step]
    by_cases below : n < d
    · rw [ite_eq_left below, Option.some.injEq] at stays
      subst stays
      rw [List.getElem?_eq_getElem (below.trans inside)]
      simp only [List.getElem?_eraseIdx]
      rw [ite_eq_right (by omega), Nat.sub_add_cancel (by omega)]
      exact left
    · rw [ite_eq_right below] at stays
      split at stays
      · cases stays
      · obtain rfl := Option.some.inj stays
        split
        · exact left
        · simp only [List.getElem?_eraseIdx]
          rw [ite_eq_left (by omega)]
          exact left

/-- An alternative that stays on the stack keeps its environment. -/
theorem run_newer {i : ℕ} {e : Env X T} (ops : List (ℕ × Op X T)) :
    ∀ {l : List (Separate X T)} {s : Separate X T} {d n : ℕ}, l[i]? = some s → s.left[d]? = some e →
      newerAfter i ops d = some n →
      ∃ s', (run (Separate.step vars) l ops)[i]? = some s' ∧ s'.left[n]? = some e := by
  induction ops with
  | nil =>
    intro l s d n here left stays
    obtain rfl := Option.some.inj stays
    exact ⟨s, here, left⟩
  | cons o rest ih =>
    intro l s d n here left stays
    obtain ⟨j, op⟩ := o
    simp only [newerAfter] at stays
    split at stays
    · next own =>
      subst own
      obtain ⟨d', once, later⟩ := Option.bind_eq_some_iff.1 stays
      exact ih (act_here here op) (step_newer left once) later
    · next own => exact ih (act_other (o := (j, op)) here own) left stays

/-- **Whoever goes back finds everything as it was when the alternative was left.** This speaks of the machine
alone. After `before`, branch `i` leaves an alternative. Then anybody does anything (`later`). The branch may
leave more alternatives, go back to them, discard them, bind and hand out what it likes. If the alternative
is still there, with `n` newer ones above it, then after going back over these and to it the branch reads
for every variable what it read when it left it. -/
theorem back_finds_what_was_left (store : Versions X T S) (vars : T → List X)
    (before later : List (ℕ × Op X T)) {i n : ℕ} {b : Branch X T S}
    (here : (run (Branch.step store vars) (begin store) before)[i]? = some b)
    (stays : newerAfter i later 0 = some n) (x : X) :
    ask (Branch.look store) (run (Branch.step store vars) (begin store)
        ((before ++ (i, .leave) :: later) ++ List.replicate (n + 1) (i, .back))) i x = b.look store x := by
  have reads := every_branch_reads_its_own store vars before i x
  obtain ⟨s, there⟩ : ∃ s, (run (Separate.step vars) [{}] before)[i]? = some s := by
    have lt := (List.getElem?_eq_some_iff.1 here).1
    rw [(run_represents store vars before).length_eq] at lt
    exact ⟨_, List.getElem?_eq_getElem lt⟩
  simp only [ask, here, there, Option.bind_some] at reads
  obtain ⟨s', after, left⟩ := run_newer later (act_here (step := Separate.step vars) there .leave) rfl stays
  rw [reads]
  refine every_alternative_finds_its_own store vars _ (s := s') ?_ left x
  rw [run_append]
  exact after

/-- **The programs learn the same.** Every read of a run gets the same answer. -/
theorem same_answers (store : Versions X T S) (vars : T → List X) (ops : List (ℕ × Op X T)) :
    answers (Branch.step store vars) (Branch.look store) (begin store) ops =
      answers (Separate.step vars) Separate.look [{}] ops := by
  suffices ∀ (l : List (Branch X T S)) (l' : List (Separate X T)),
      List.Forall₂ (Represents store vars) l l' →
      answers (Branch.step store vars) (Branch.look store) l ops =
        answers (Separate.step vars) Separate.look l' ops from this _ _ begin_represents
  induction ops with
  | nil => exact fun _ _ _ => rfl
  | cons o rest ih =>
    intro l l' all
    have next := act_related (fun _ _ op r => step_represents r op) all o
    obtain ⟨i, op⟩ := o
    cases op with
    | read x =>
      exact congrArg₂ List.cons (ask_related (fun _ _ r => r.look_eq) all i x) (ih _ _ next)
    | _ => exact ih _ _ next

/-- What a program gets to know by an operation: the answer, if it reads a variable, and else nothing. -/
def told {B : Type*} (look : B → X → Option (Option T)) (bs : List B) : ℕ × Op X T → Option (Option T)
  | (i, .read x) => ask look bs i x
  | _ => none

/-- What a program does. It has a state `p`, from which it chooses the next operation (`does`), and it goes on
from what it is told (`goesOn`). These are its first `n` operations. -/
def performs {P B : Type*} (does : P → Option (ℕ × Op X T)) (goesOn : P → Option (Option T) → P)
    (step : B → Op X T → B × List B) (look : B → X → Option (Option T)) :
    ℕ → P → List B → List (ℕ × Op X T)
  | 0, _, _ => []
  | n + 1, p, bs => match does p with
    | none => []
    | some o => o :: performs does goesOn step look n (goesOn p (told look bs o)) (act step bs o)

/-- **So they do the same.** Whatever a program does next, if it chooses by what its reads have told it, it does
the same operations on both machines. -/
theorem same_run {P : Type*} (does : P → Option (ℕ × Op X T)) (goesOn : P → Option (Option T) → P)
    (store : Versions X T S) (vars : T → List X) (n : ℕ) (p : P) :
    performs does goesOn (Branch.step store vars) (Branch.look store) n p (begin store) =
      performs does goesOn (Separate.step vars) Separate.look n p [{}] := by
  suffices ∀ (l : List (Branch X T S)) (l' : List (Separate X T)),
      List.Forall₂ (Represents store vars) l l' →
      performs does goesOn (Branch.step store vars) (Branch.look store) n p l =
        performs does goesOn (Separate.step vars) Separate.look n p l' from this _ _ begin_represents
  induction n generalizing p with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    intro l l' all
    simp only [performs]
    cases does p with
    | none => rfl
    | some o =>
      have next := act_related (fun _ _ op r => step_represents r op) all o
      have same : told (Branch.look store) l o = told Separate.look l' o := by
        obtain ⟨i, op⟩ := o
        cases op with
        | read x => exact ask_related (fun _ _ r => r.look_eq) all i x
        | _ => rfl
      show o :: _ = o :: _
      rw [same, ih _ _ _ next]

/-! ## Operations with the same meaning -/

/-- Two operations mean the same if they do the same to separate environments. -/
def SameMeaning (vars : T → List X) (op op' : Op X T) : Prop :=
  ∀ s : Separate X T, s.step vars op = s.step vars op'

/-- To hand out a term and to hand out a copy of it mean the same. This is how the meaning of the two was
chosen (`Separate.step`): whoever gets the term has the variables that it reaches, with their values of
this moment, and is a branch of its own. What the machine does for them is not the same, and that is what
`escape_reads_as_copy` and `replace_operations` are about. -/
theorem escape_means_copy (t : T) : SameMeaning vars (.escape t) (.copy t) := fun _ => rfl

/-- **Everybody reads the same after a term went out itself and after a copy went out**: the branch, and
whoever gets the term. In the first case variables have moved, in the second cells were copied. -/
theorem escape_reads_as_copy {b : Branch X T S} {s : Separate X T} (r : Represents store vars b s) (t : T) :
    (b.step store vars (.escape t)).1.look store = (b.step store vars (.copy t)).1.look store ∧
      (b.step store vars (.escape t)).2.map (Branch.look store) =
        (b.step store vars (.copy t)).2.map (Branch.look store) := by
  have looks : ∀ {l : List (Branch X T S)} {l' : List (Separate X T)},
      List.Forall₂ (Represents store vars) l l' → l.map (Branch.look store) = l'.map Separate.look := by
    intro l l' all
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact all.imp fun _ _ r => r.look_eq
  obtain ⟨own, others⟩ := step_represents r (.escape t)
  obtain ⟨own', others'⟩ := step_represents r (.copy t)
  exact ⟨own.look_eq.trans own'.look_eq.symm, (looks others).trans (looks others').symm⟩

/-- Tidying the log means nothing. -/
theorem tidy_means_nothing (s : Separate X T) : s.step vars .tidy = (s, []) := rfl

/-- **Operations that mean the same can replace each other**, anywhere in a run and any number of them:
every branch gets the same answers. So at each place where a term goes out the machine may choose
whether the variables move or a copy is made. -/
theorem replace_operations (store : Versions X T S) {ops ops' : List (ℕ × Op X T)}
    (same : List.Forall₂ (fun o o' => o.1 = o'.1 ∧ SameMeaning vars o.2 o'.2) ops ops') (i : ℕ) (x : X) :
    ask (Branch.look store) (run (Branch.step store vars) (begin store) ops) i x =
      ask (Branch.look store) (run (Branch.step store vars) (begin store) ops') i x := by
  have runs : ∀ l : List (Separate X T),
      run (Separate.step vars) l ops = run (Separate.step vars) l ops' := by
    induction same with
    | nil => exact fun _ => rfl
    | @cons o o' _ _ first _ ih =>
      intro l
      have one : act (Separate.step vars) l o = act (Separate.step vars) l o' := by
        unfold act
        rw [first.1]
        split
        · rfl
        · next s _ => rw [first.2 s]
      simp only [run, List.foldl_cons, one] at ih ⊢
      exact ih _
  rw [every_branch_reads_its_own, every_branch_reads_its_own, runs]

end Mettapedia.Machines.VariableCells
