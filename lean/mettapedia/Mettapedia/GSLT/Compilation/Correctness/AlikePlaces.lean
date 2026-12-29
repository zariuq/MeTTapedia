module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Relation

/-!
# Places that are alike in a term

A program rewrites a term.  Many parts of the term may wait for the same treatment: a request below one binder, two
more below another one.  When does it not matter which of them has got how far?

A term is a constructor with a label and parts.  A bound variable is a constructor without parts that counts the binders
above it, so terms that differ in the names of bound variables are equal.  The binders at a port, all of them in a row,
belong to the constructor that binds.  The rules of a program are any relation at all, and `through` says into which ports a
step may go.

* **Parts are on their own** (`step_fill_iff`, `runs_fill_iff`).  If no rule starts at any constructor of a frame, then
  each step of the whole term is a step of one part, and a run is a choice of runs, one for each part.
  So a term is reached exactly if each part of it is, and the least numbers of steps add up.
* **Labels can be exchanged** (`Exchange.step`).  If the rules for a constructor only change its label and do not look at
  the parts, then exchanging the labels of two such places in a frame commutes with every step of the program.
* **Searching classes loses nothing** (`run_lifts`, `reaches_class_iff`).  A run of the classes can be
  taken by every term of its first class, with the same number of steps.
* **A class and a term are different goals** (`changed_over`).  Up to an exchange, places are given to
  places: this is possible exactly if no set of places is crowded (`reaches_up_to_exchange_iff_hall`).
* **A bag of labels and holes says all that there is to say about a class** (`exchanged_of_same_labels`).  A step changes one
  label in the bag, or it is a step of another part (`step_labelled_iff`); and every change of the bag that the rules
  allow is made by some place (`bag_step_lifts`).
* **Places in bags** (`reaches_in_bags_iff`).  If the rules treat all members of a bag in the same way, then the order in bags
  and exchanges of labels can be forgotten together.  Rules may not start at the bag.
* **A closed list of pairs proves never** (`Refutes.not_reached`), also when the term can grow for ever: pairs of a part and
  what it should become, such that no step and no part leads out of the list.
* **Sharing** (`sharing_lifts`).  If rules for the members of a bag exchange labels against each other, places are
  not on their own any more, but which arguments belong to which label still does not matter.

The conditions are needed.  If a constructor above a place can turn into one that lets no steps through, exchanging
labels changes what can be reached (`boxes_are_not_alike`).

Nothing is said here about places below a constructor with laws that merge or drop its parts: equal members of a set are
one, and the unit of a bag vanishes.  A place that turns into such a unit is not alike with the others.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.AlikePlaces

open Relation (ReflTransGen)

/-! ## Runs with a number of steps -/

/-- `Runs step n t u`: there are `n` steps from `t` to `u`. -/
inductive Runs {α : Type*} (step : α → α → Prop) : ℕ → α → α → Prop
  | refl (t : α) : Runs step 0 t t
  | head {n : ℕ} {t u v : α} : step t u → Runs step n u v → Runs step (n + 1) t v

theorem exists_runs_iff {α : Type*} {step : α → α → Prop} {t u : α} :
    (∃ n, Runs step n t u) ↔ ReflTransGen step t u := by
  constructor
  · rintro ⟨n, run⟩
    induction run with
    | refl => exact .refl
    | head first _ ih => exact .head first ih
  · intro reach
    induction reach using ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .refl _⟩
    | head first _ ih => exact ⟨_, .head first ih.choose_spec⟩

theorem runs_zero_iff {α : Type*} {step : α → α → Prop} {t u : α} : Runs step 0 t u ↔ t = u :=
  ⟨fun run => by cases run; rfl, fun same => same ▸ .refl _⟩

/-! ## Terms, programs and frames -/

variable {C : Type*} {ar : C → ℕ} {Lab : C → Type*}

/-- A constructor with a label and its parts. -/
inductive Term (ar : C → ℕ) (Lab : C → Type*)
  | node (c : C) (label : Lab c) (parts : Fin (ar c) → Term ar Lab) : Term ar Lab

/-- Rules, and the ports below which steps are allowed. -/
structure Program (ar : C → ℕ) (Lab : C → Type*) where
  rule : Term ar Lab → Term ar Lab → Prop
  through : (c : C) → Lab c → Fin (ar c) → Prop

/-- One step: a rule at the root, or a step in a part that lets it through. -/
inductive Program.Step (P : Program ar Lab) : Term ar Lab → Term ar Lab → Prop
  | here {t u : Term ar Lab} : P.rule t u → P.Step t u
  | inside {c : C} {h : Lab c} {parts : Fin (ar c) → Term ar Lab} {i : Fin (ar c)} {v : Term ar Lab} :
      P.through c h i → P.Step (parts i) v → P.Step (.node c h parts) (.node c h (Function.update parts i v))

/-- The upper end of a term, with places for the parts that hang below it. -/
inductive Frame (ar : C → ℕ) (Lab : C → Type*)
  | part : Frame ar Lab
  | node (c : C) (label : Lab c) (below : Fin (ar c) → Frame ar Lab) : Frame ar Lab

namespace Frame

/-- Each place is reached by one path of ports, so no place is used twice. -/
@[reducible] def Place : Frame ar Lab → Type
  | part => Unit
  | node c _ below => Σ i : Fin (ar c), (below i).Place

instance fintypePlace : (s : Frame ar Lab) → Fintype s.Place
  | part => inferInstanceAs (Fintype Unit)
  | node c _ below =>
    haveI := fun i => fintypePlace (below i)
    inferInstanceAs (Fintype (Σ i : Fin (ar c), (below i).Place))

instance decidableEqPlace : (s : Frame ar Lab) → DecidableEq s.Place
  | part => inferInstanceAs (DecidableEq Unit)
  | node c _ below =>
    haveI := fun i => decidableEqPlace (below i)
    inferInstanceAs (DecidableEq (Σ i : Fin (ar c), (below i).Place))

/-- The term with these parts. -/
def fill : (s : Frame ar Lab) → (s.Place → Term ar Lab) → Term ar Lab
  | part, f => f ()
  | node c h below, f => .node c h fun i => (below i).fill fun p => f ⟨i, p⟩

theorem fill_injective : (s : Frame ar Lab) → Function.Injective s.fill
  | part => fun f g same => funext fun _ => same
  | node c h below => fun f g same => by
      simp only [fill, Term.node.injEq, heq_eq_eq, true_and] at same
      funext ⟨i, p⟩
      exact congrFun (fill_injective (below i) (congrFun same i)) p

theorem fill_update_node {c : C} {h : Lab c} {below : Fin (ar c) → Frame ar Lab}
    (f : (node c h below).Place → Term ar Lab) (i : Fin (ar c)) (p : (below i).Place) (v : Term ar Lab) :
    (node c h below).fill (Function.update f ⟨i, p⟩ v) =
      .node c h (Function.update (fun j => (below j).fill fun q => f ⟨j, q⟩) i
        ((below i).fill (Function.update (fun q => f ⟨i, q⟩) p v))) := by
  simp only [fill, Term.node.injEq, heq_eq_eq, true_and]
  funext j
  by_cases same : j = i
  · subst same
    rw [Function.update_self]
    congr 1
    funext q
    by_cases eq : q = p
    · subst eq
      simp
    · rw [Function.update_of_ne eq, Function.update_of_ne]
      intro bad
      exact eq (eq_of_heq (Sigma.mk.inj bad).2)
  · rw [Function.update_of_ne same]
    congr 1
    funext q
    rw [Function.update_of_ne]
    intro bad
    exact same (Sigma.mk.inj bad).1

end Frame

namespace Program

variable (P : Program ar Lab)

/-- Steps are let through all the way down to the place. -/
def Open : (s : Frame ar Lab) → s.Place → Prop
  | .part, _ => True
  | .node c h below, ⟨i, p⟩ => P.through c h i ∧ Open (below i) p

/-- No rule starts at any constructor of the frame, whatever hangs below it. -/
def Holds : Frame ar Lab → Prop
  | .part => True
  | .node c h below => (∀ parts u, ¬ P.rule (.node c h parts) u) ∧ ∀ i, Holds (below i)

variable {P}

/-! ## Parts are on their own -/

/-- **A step of the whole term is a step of one part.** -/
theorem step_fill_iff : {s : Frame ar Lab} → P.Holds s → {f : s.Place → Term ar Lab} → {u : Term ar Lab} →
    (P.Step (s.fill f) u ↔ ∃ p v, P.Open s p ∧ P.Step (f p) v ∧ u = s.fill (Function.update f p v))
  | .part, _, f, u => by
      constructor
      · exact fun step => ⟨(), u, trivial, step, by simp [Frame.fill]⟩
      · rintro ⟨⟨⟩, v, _, step, rfl⟩
        simpa [Frame.fill] using step
  | .node c h below, holds, f, u => by
      constructor
      · intro step
        cases step with
        | here rule => exact absurd rule (holds.1 _ _)
        | @inside _ _ _ i v lets step =>
          obtain ⟨p, w, lets', step', rfl⟩ := (step_fill_iff (holds.2 i)).mp step
          exact ⟨⟨i, p⟩, w, ⟨lets, lets'⟩, step', (Frame.fill_update_node f i p w).symm⟩
      · rintro ⟨⟨i, p⟩, v, ⟨lets, lets'⟩, step, rfl⟩
        rw [Frame.fill_update_node]
        exact .inside lets ((step_fill_iff (holds.2 i)).mpr ⟨p, v, lets', step, rfl⟩)

/-- **A run of the whole term is a run of each part**, and the numbers of steps add up.  Parts to which no step is let
through stay as they are. -/
theorem runs_fill_iff {s : Frame ar Lab} (holds : P.Holds s) {n : ℕ} {f : s.Place → Term ar Lab} {u : Term ar Lab} :
    Runs P.Step n (s.fill f) u ↔ ∃ (g : s.Place → Term ar Lab) (k : s.Place → ℕ),
      u = s.fill g ∧ ∑ p, k p = n ∧ ∀ p, Runs P.Step (k p) (f p) (g p) ∧ (k p ≠ 0 → P.Open s p) := by
  constructor
  · intro run
    induction n generalizing f with
    | zero =>
      cases run
      exact ⟨f, fun _ => 0, rfl, by simp, fun p => ⟨.refl _, fun wrong => absurd rfl wrong⟩⟩
    | succ n ih =>
      cases run with
      | head first rest =>
        obtain ⟨p, v, lets, step, rfl⟩ := (step_fill_iff holds).mp first
        obtain ⟨g, k, rfl, sum, runs⟩ := ih rest
        refine ⟨g, Function.update k p (k p + 1), rfl, ?_, fun q => ?_⟩
        · rw [Finset.sum_update_of_mem (Finset.mem_univ p), ← sum,
            ← Finset.add_sum_erase Finset.univ k (Finset.mem_univ p), Finset.sdiff_singleton_eq_erase]
          omega
        · by_cases same : q = p
          · subst same
            have := (runs q).1
            rw [Function.update_self] at this ⊢
            exact ⟨.head step this, fun _ => lets⟩
          · have := runs q
            rw [Function.update_of_ne same] at this ⊢
            exact this
  · rintro ⟨g, k, rfl, rfl, runs⟩
    -- one part after the other
    suffices all : ∀ (done : Finset s.Place), Runs P.Step (∑ p ∈ done, k p) (s.fill fun p => if p ∈ done then f p else g p) (s.fill g) by
      simpa using all Finset.univ
    intro done
    induction done using Finset.induction_on with
    | empty => simpa using Runs.refl (s.fill g)
    | @insert p done new ih =>
      rw [Finset.sum_insert new]
      have start : (fun q => if q ∈ insert p done then f q else g q) =
          Function.update (fun q => if q ∈ done then f q else g q) p (f p) := by
        funext q
        by_cases same : q = p
        · subst same
          simp
        · simp [same]
      have finish : (fun q => if q ∈ done then f q else g q) =
          Function.update (fun q => if q ∈ done then f q else g q) p (g p) := by
        funext q
        by_cases same : q = p
        · subst same
          simp [new]
        · simp [same]
      rw [start]
      have walk : ∀ {m : ℕ} {x y : Term ar Lab}, Runs P.Step m x y → y = g p → (m ≠ 0 → P.Open s p) →
          Runs P.Step (m + ∑ q ∈ done, k q) (s.fill (Function.update (fun q => if q ∈ done then f q else g q) p x)) (s.fill g) := by
        intro m x y run
        induction run with
        | refl =>
          intro last _
          rw [last, ← finish, Nat.zero_add]
          exact ih
        | @head m x y _ first _ ih' =>
          intro last lets
          have opened := lets (Nat.succ_ne_zero m)
          rw [Nat.add_right_comm]
          refine .head ((step_fill_iff holds).mpr ⟨p, y, opened, by simpa using first, ?_⟩) (ih' last fun _ => opened)
          simp
      exact walk (runs p).1 rfl (runs p).2

/-- **A term is reached exactly if each part of it is.** -/
theorem reach_fill_iff {s : Frame ar Lab} (holds : P.Holds s) {f g : s.Place → Term ar Lab} :
    ReflTransGen P.Step (s.fill f) (s.fill g) ↔ ∀ p, f p = g p ∨ P.Open s p ∧ ReflTransGen P.Step (f p) (g p) := by
  constructor
  · intro reach
    obtain ⟨n, run⟩ := exists_runs_iff.mpr reach
    obtain ⟨g', k, same, _, runs⟩ := (runs_fill_iff holds).mp run
    obtain rfl := s.fill_injective same
    intro p
    by_cases none : k p = 0
    · left
      have := (runs p).1
      rw [none] at this
      exact runs_zero_iff.mp this
    · exact .inr ⟨(runs p).2 none, exists_runs_iff.mp ⟨_, (runs p).1⟩⟩
  · intro each
    have number (p : s.Place) : ∃ k, Runs P.Step k (f p) (g p) ∧ (k ≠ 0 → P.Open s p) := by
      rcases each p with same | ⟨lets, reach⟩
      · exact ⟨0, same ▸ .refl _, fun wrong => absurd rfl wrong⟩
      · obtain ⟨k, run⟩ := exists_runs_iff.mpr reach
        exact ⟨k, run, fun _ => lets⟩
    choose k runs using number
    exact exists_runs_iff.mp ⟨_, (runs_fill_iff holds).mpr ⟨g, k, rfl, rfl, runs⟩⟩

/-- The least number of steps to a term is the sum of the least numbers for its parts. -/
theorem isLeast_runs_fill {s : Frame ar Lab} (holds : P.Holds s) {f g : s.Place → Term ar Lab} {d : s.Place → ℕ}
    (least : ∀ p, IsLeast {k | Runs P.Step k (f p) (g p) ∧ (k ≠ 0 → P.Open s p)} (d p)) :
    IsLeast {n | Runs P.Step n (s.fill f) (s.fill g)} (∑ p, d p) := by
  constructor
  · exact (runs_fill_iff holds).mpr ⟨g, d, rfl, rfl, fun p => (least p).1⟩
  · intro n run
    obtain ⟨g', k, same, sum, runs⟩ := (runs_fill_iff holds).mp run
    obtain rfl := s.fill_injective same
    rw [← sum]
    exact Finset.sum_le_sum fun p _ => (least p).2 (runs p)

/-! ## Places that are alike -/

variable (P) in
/-- The rules for `c` turn one label into another one, whatever the parts are, and a step inside goes on whatever the
label is. -/
structure Alike (c : C) (turn : Lab c → Lab c → Prop) : Prop where
  rule_iff : ∀ {a : Lab c} {x : Fin (ar c) → Term ar Lab} {u : Term ar Lab},
    P.rule (.node c a x) u ↔ ∃ b, turn a b ∧ u = .node c b x
  through_iff : ∀ {a b : Lab c} {i : Fin (ar c)}, P.through c a i ↔ P.through c b i

variable {ι : Type*} {Q : ι → Program ar Lab}

variable (Q) in
/-- Two places of one constructor, below a frame at which no rule starts, have changed their labels over.  This is said for
several programs at once: beside the rules there can be laws, such as the one that equal members of a set are one, which
are applied everywhere and count as no step. -/
inductive Exchange : Term ar Lab → Term ar Lab → Prop
  | swap {s : Frame ar Lab} {f : s.Place → Term ar Lab} {p q : s.Place} {c : C} {turn : ι → Lab c → Lab c → Prop}
      {a b : Lab c} {x y : Fin (ar c) → Term ar Lab} :
      (∀ i, (Q i).Holds s) → (∀ i, (Q i).Open s p) → (∀ i, (Q i).Open s q) → p ≠ q → (∀ i, (Q i).Alike c (turn i)) →
      f p = .node c a x → f q = .node c b y →
      Exchange (s.fill f) (s.fill (Function.update (Function.update f p (.node c b x)) q (.node c a y)))

theorem Exchange.symm {t t' : Term ar Lab} (ex : Exchange Q t t') : Exchange Q t' t := by
  obtain @⟨s, f, p, q, c, turn, a, b, x, y, holds, op, oq, ne, alike, hp, hq⟩ := ex
  have back := Exchange.swap (f := Function.update (Function.update f p (.node c b x)) q (.node c a y))
    holds op oq ne alike (a := b) (b := a) (x := x) (y := y) (by simp [Function.update_of_ne ne]) (by simp)
  convert back using 2
  funext r
  by_cases rq : r = q
  · subst rq
    simp [hq]
  · by_cases rp : r = p
    · subst rp
      simp [Function.update_of_ne rq, hp]
    · simp [Function.update_of_ne rq, Function.update_of_ne rp]

/-- **Exchanging two labels commutes with every step**: what one term can do, the other one can do as well, and then they
still differ by such an exchange. -/
theorem Exchange.step {t t' u : Term ar Lab} (ex : Exchange Q t t') {i : ι} (go : (Q i).Step t u) :
    ∃ u', (Q i).Step t' u' ∧ Exchange Q u u' := by
  obtain @⟨s, f, p, q, c, turn, a, b, x, y, holds, op, oq, ne, alike, hp, hq⟩ := ex
  obtain ⟨r, v, or, own, rfl⟩ := (step_fill_iff (holds i)).mp go
  -- a step at `p`, where `p` and `q` can play either part
  have at_place : ∀ {p q : s.Place} {a b : Lab c} {x y : Fin (ar c) → Term ar Lab} {v : Term ar Lab},
      (∀ i, (Q i).Open s p) → (∀ i, (Q i).Open s q) → p ≠ q → f p = .node c a x → f q = .node c b y →
      (Q i).Step (.node c a x) v →
      ∃ u', (Q i).Step (s.fill (Function.update (Function.update f p (.node c b x)) q (.node c a y))) u' ∧
        Exchange Q (s.fill (Function.update f p v)) u' := by
    intro p q a b x y v op oq ne hp hq go
    cases go with
    | here rule =>
      obtain ⟨a', turns, rfl⟩ := (alike i).rule_iff.mp rule
      refine ⟨_, (step_fill_iff (holds i)).mpr ⟨q, .node c a' y, oq i, ?_, rfl⟩, ?_⟩
      · rw [Function.update_self]
        exact .here ((alike i).rule_iff.mpr ⟨a', turns, rfl⟩)
      · have := Exchange.swap (f := Function.update f p (.node c a' x)) holds op oq ne alike
          (a := a') (b := b) (x := x) (y := y) (by simp) (by simpa [Function.update_of_ne ne.symm] using hq)
        simpa [Function.update_idem] using this
    | @inside _ _ _ j w lets go =>
      refine ⟨_, (step_fill_iff (holds i)).mpr ⟨p, .node c b (Function.update x j w), op i, ?_, rfl⟩, ?_⟩
      · rw [Function.update_of_ne ne, Function.update_self]
        exact .inside ((alike i).through_iff.mp lets) go
      · have := Exchange.swap (f := Function.update f p (.node c a (Function.update x j w))) holds op oq ne alike
          (a := a) (b := b) (x := Function.update x j w) (y := y) (by simp) (by simpa [Function.update_of_ne ne.symm] using hq)
        rw [Function.update_comm ne] at this ⊢
        simpa [Function.update_idem, Function.update_comm ne] using this
  by_cases rp : r = p
  · subst rp
    rw [hp] at own
    exact at_place op oq ne hp hq own
  by_cases rq : r = q
  · subst rq
    rw [hq] at own
    obtain ⟨u', go', ex'⟩ := at_place oq op ne.symm hq hp own
    rw [Function.update_comm ne.symm] at go'
    exact ⟨u', go', ex'⟩
  · refine ⟨_, (step_fill_iff (holds i)).mpr ⟨r, v, or, ?_, rfl⟩, ?_⟩
    · rw [Function.update_of_ne rq, Function.update_of_ne rp]
      exact own
    · have := Exchange.swap (f := Function.update f r v) holds op oq ne alike (a := a) (b := b) (x := x) (y := y)
        ((Function.update_of_ne (Ne.symm rp) _ _).trans hp) ((Function.update_of_ne (Ne.symm rq) _ _).trans hq)
      rw [Function.update_comm (Ne.symm rq), Function.update_comm (Ne.symm rp)]
      exact this

end Program

/-! ## Searching classes instead of terms -/

section Classes

variable {α : Type*} {step r : α → α → Prop}

/-- What two related states can do is related again. -/
def Simulates (step r : α → α → Prop) : Prop := ∀ ⦃t t' u⦄, r t t' → step t u → ∃ u', step t' u' ∧ r u u'

theorem Simulates.or {r₁ r₂ : α → α → Prop} (h₁ : Simulates step r₁) (h₂ : Simulates step r₂) :
    Simulates step fun t t' => r₁ t t' ∨ r₂ t t' := by
  rintro t t' u (r | r) go
  · obtain ⟨u', go', r'⟩ := h₁ r go
    exact ⟨u', go', .inl r'⟩
  · obtain ⟨u', go', r'⟩ := h₂ r go
    exact ⟨u', go', .inr r'⟩

/-- A few exchanges, one after the other. -/
theorem Simulates.star (h : Simulates step r) : Simulates step (ReflTransGen r) := by
  intro t t' u related go
  induction related with
  | refl => exact ⟨u, go, .refl⟩
  | tail _ last ih =>
    obtain ⟨u', go', r'⟩ := ih
    obtain ⟨u'', go'', last'⟩ := h last go'
    exact ⟨u'', go'', r'.tail last'⟩

/-- One step, with laws applied before and after it as often as one likes. -/
def Modulo (law step : α → α → Prop) (t u : α) : Prop := ∃ t₁ u₁, ReflTransGen law t t₁ ∧ step t₁ u₁ ∧ ReflTransGen law u₁ u

theorem Simulates.along (h : Simulates step r) {t t' u : α} (related : r t t') (path : ReflTransGen step t u) :
    ∃ u', ReflTransGen step t' u' ∧ r u u' := by
  induction path with
  | refl => exact ⟨t', .refl, related⟩
  | tail _ last ih =>
    obtain ⟨u', path', related'⟩ := ih
    obtain ⟨u'', go, related''⟩ := h related' last
    exact ⟨u'', path'.tail go, related''⟩

theorem Simulates.modulo {law : α → α → Prop} (laws : Simulates law r) (h : Simulates step r) :
    Simulates (Modulo law step) r := by
  rintro t t' u related ⟨t₁, u₁, before, go, after⟩
  obtain ⟨t₁', before', related₁⟩ := laws.along related before
  obtain ⟨u₁', go', related₂⟩ := h related₁ go
  obtain ⟨u', after', related₃⟩ := laws.along related₂ after
  exact ⟨u', ⟨t₁', u₁', before', go', after'⟩, related₃⟩

/-- One step from a class to a class: some term of the one leads to some term of the other. -/
def ClassStep (step : α → α → Prop) (S : Setoid α) (X Y : Quotient S) : Prop :=
  ∃ t u, Quotient.mk S t = X ∧ Quotient.mk S u = Y ∧ step t u

/-- **Every representative will do**: each run of the classes is a run of whatever term one starts with, step by step. -/
theorem run_lifts {S : Setoid α} (h : Simulates step S.r) {n : ℕ} {X Y : Quotient S} (run : Runs (ClassStep step S) n X Y)
    {t : α} (at_start : Quotient.mk S t = X) : ∃ u, Runs step n t u ∧ Quotient.mk S u = Y := by
  induction run generalizing t with
  | refl => exact ⟨t, .refl t, at_start⟩
  | head first _ ih =>
    obtain ⟨t₀, u₀, rfl, rfl, go⟩ := first
    obtain ⟨u, go', related⟩ := h (Quotient.exact at_start.symm) go
    obtain ⟨v, run, same⟩ := ih (Quotient.sound (S.symm related))
    exact ⟨v, .head go' run, same⟩

theorem run_projects {S : Setoid α} {n : ℕ} {t u : α} (run : Runs step n t u) :
    Runs (ClassStep step S) n (Quotient.mk S t) (Quotient.mk S u) := by
  induction run with
  | refl => exact .refl _
  | head first _ ih => exact .head ⟨_, _, rfl, rfl, first⟩ ih

/-- **A class is reached exactly if one of its terms is**, and in the same number of steps. -/
theorem reaches_class_iff {S : Setoid α} (h : Simulates step S.r) {n : ℕ} {t goal : α} :
    Runs (ClassStep step S) n (Quotient.mk S t) (Quotient.mk S goal) ↔ ∃ u, S.r u goal ∧ Runs step n t u := by
  constructor
  · intro run
    obtain ⟨u, run', same⟩ := run_lifts h run rfl
    exact ⟨u, Quotient.exact same, run'⟩
  · rintro ⟨u, related, run⟩
    rw [← Quotient.sound related]
    exact run_projects run

/-- An observer who cannot see an exchange learns the same from the classes: a term that it accepts is reached exactly if a
class of such terms is. -/
theorem observer_descends {S : Setoid α} (h : Simulates step S.r) {accepts : α → Prop}
    (blind : ∀ t u, S.r t u → (accepts t ↔ accepts u)) {n : ℕ} {t : α} :
    (∃ u, accepts u ∧ Runs step n t u) ↔
      ∃ Y : Quotient S, Quotient.lift accepts (fun a b r => propext (blind a b r)) Y ∧ Runs (ClassStep step S) n (Quotient.mk S t) Y := by
  constructor
  · rintro ⟨u, yes, run⟩
    exact ⟨Quotient.mk S u, yes, run_projects run⟩
  · rintro ⟨Y, yes, run⟩
    obtain ⟨u, run', rfl⟩ := run_lifts h run rfl
    exact ⟨u, yes, run'⟩

end Classes

namespace Program

variable {P : Program ar Lab} {ι : Type*} {Q : ι → Program ar Lab}

theorem exchange_simulates (i : ι) : Simulates (Q i).Step (Exchange Q) := fun _ _ _ ex go => ex.step go

variable (Q) in
/-- Terms that become equal by exchanges of labels between places that are alike. -/
def upToExchange : Setoid (Term ar Lab) where
  r := ReflTransGen (Exchange Q)
  iseqv := ⟨fun _ => .refl, fun h => by
    induction h with
    | refl => exact .refl
    | tail _ last ih => exact .head last.symm ih, fun h h' => h.trans h'⟩

/-- **Searching up to exchange is searching.**  A class is reached exactly if the goal is, up to exchanges, and in the
same number of steps. -/
theorem reaches_up_to_exchange_iff {n : ℕ} {t goal : Term ar Lab} (i : ι) :
    Runs (ClassStep (Q i).Step (upToExchange Q)) n (Quotient.mk _ t) (Quotient.mk _ goal) ↔
      ∃ u, ReflTransGen (Exchange Q) u goal ∧ Runs (Q i).Step n t u :=
  reaches_class_iff (S := upToExchange Q) (exchange_simulates i).star

/-- The same with laws `law` that are applied everywhere and count as no step. -/
theorem reaches_modulo_iff {n : ℕ} {t goal : Term ar Lab} (law i : ι) :
    Runs (ClassStep (Modulo (Q law).Step (Q i).Step) (upToExchange Q)) n (Quotient.mk _ t) (Quotient.mk _ goal) ↔
      ∃ u, ReflTransGen (Exchange Q) u goal ∧ Runs (Modulo (Q law).Step (Q i).Step) n t u :=
  reaches_class_iff (S := upToExchange Q) ((exchange_simulates law).modulo (exchange_simulates i)).star

/-! ## Giving places to places -/

section Assignment

variable {s : Frame ar Lab} {c : C} {turn : Lab c → Lab c → Prop}

/-- A frame in which every part is a place of one constructor. -/
def places (s : Frame ar Lab) (c : C) (h : s.Place → Lab c) (x : s.Place → Fin (ar c) → Term ar Lab) : Term ar Lab :=
  s.fill fun p => .node c (h p) (x p)

/-- Whatever happens inside, the label of a place goes its own way. -/
theorem Alike.reach_node (alike : P.Alike c turn) {a : Lab c} {x : Fin (ar c) → Term ar Lab} {u : Term ar Lab}
    (reach : ReflTransGen P.Step (.node c a x) u) : ∃ b y, u = .node c b y ∧ ReflTransGen turn a b := by
  induction reach with
  | refl => exact ⟨a, x, rfl, .refl⟩
  | tail _ last ih =>
    obtain ⟨b, y, rfl, turns⟩ := ih
    cases last with
    | here rule =>
      obtain ⟨b', last, rfl⟩ := alike.rule_iff.mp rule
      exact ⟨b', y, rfl, turns.tail last⟩
    | inside => exact ⟨b, _, rfl, turns⟩

theorem Alike.reach_iff (alike : P.Alike c turn) {a b : Lab c} {x : Fin (ar c) → Term ar Lab} :
    ReflTransGen P.Step (.node c a x) (.node c b x) ↔ ReflTransGen turn a b := by
  constructor
  · intro reach
    obtain ⟨b', y, same, turns⟩ := alike.reach_node reach
    simp only [Term.node.injEq, heq_eq_eq, true_and] at same
    rw [same.1]
    exact turns
  · intro turns
    induction turns with
    | refl => exact .refl
    | tail _ last ih => exact ih.tail (.here (alike.rule_iff.mpr ⟨_, last, rfl⟩))

/-- With names, every place has to reach its own label. -/
theorem reach_places_iff (holds : P.Holds s) (lets : ∀ p, P.Open s p) (alike : P.Alike c turn)
    {h h' : s.Place → Lab c} {x : s.Place → Fin (ar c) → Term ar Lab} :
    ReflTransGen P.Step (places s c h x) (places s c h' x) ↔ ∀ p, ReflTransGen turn (h p) (h' p) := by
  rw [places, places, reach_fill_iff holds]
  refine forall_congr' fun p => ?_
  rw [← alike.reach_iff (x := x p)]
  exact ⟨fun h => h.elim (fun same => same ▸ .refl) And.right, fun h => .inr ⟨lets p, h⟩⟩

open Classical in
/-- **Without names, places are given to places.**  Some exchange of the goal is reached exactly if no set of places is
crowded: together they can reach at least as many places of the goal as they are.  A crowded set is a short proof that
the goal is out of reach, however the labels are exchanged. -/
theorem reaches_up_to_exchange_iff_hall (holds : P.Holds s) (lets : ∀ p, P.Open s p) (alike : P.Alike c turn)
    {h h' : s.Place → Lab c} {x : s.Place → Fin (ar c) → Term ar Lab} :
    (∃ σ : Equiv.Perm s.Place, ReflTransGen P.Step (places s c h x) (places s c (h' ∘ σ) x)) ↔
      ∀ S : Finset s.Place, S.card ≤ (S.biUnion fun p => {q | ReflTransGen turn (h p) (h' q)}).card := by
  rw [Finset.all_card_le_biUnion_card_iff_exists_injective]
  constructor
  · rintro ⟨σ, reach⟩
    exact ⟨σ, σ.injective, fun p => by simpa using (reach_places_iff holds lets alike).mp reach p⟩
  · rintro ⟨f, inj, each⟩
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_⟩
    exact (reach_places_iff holds lets alike).mpr fun p => by simpa using each p

end Assignment

/-! ## A bag of labels, and holes -/

section Labelled

variable {s : Frame ar Lab} {D : Finset s.Place} {f : s.Place → Term ar Lab} {c : C} {x : s.Place → Fin (ar c) → Term ar Lab}
  {turn : Lab c → Lab c → Prop} {turns : ι → Lab c → Lab c → Prop}

/-- A term whose places `D` have the constructor `c`, with parts `x` and these labels.  The other parts are given by `f`. -/
def labelled (D : Finset s.Place) (f : s.Place → Term ar Lab) (c : C) (x : s.Place → Fin (ar c) → Term ar Lab) (h : D → Lab c) :
    Term ar Lab :=
  s.fill fun p => if here : p ∈ D then .node c (h ⟨p, here⟩) (x p) else f p

/-- All labels, without their places. -/
def labels (h : D → Lab c) : Multiset (Lab c) := Finset.univ.val.map h

theorem labelled_swap (holds : ∀ i, (Q i).Holds s) (lets : ∀ i, ∀ p ∈ D, (Q i).Open s p) (alike : ∀ i, (Q i).Alike c (turns i))
    (h : D → Lab c) {p q : D} (ne : p ≠ q) :
    Exchange Q (labelled D f c x h) (labelled D f c x (h ∘ Equiv.swap p q)) := by
  have := Exchange.swap (Q := Q) (s := s) (f := fun p => if here : p ∈ D then .node c (h ⟨p, here⟩) (x p) else f p)
    (p := p.1) (q := q.1) holds (fun i => lets i _ p.2) (fun i => lets i _ q.2) (fun same => ne (Subtype.ext same)) alike
    (a := h p) (b := h q) (x := x p) (y := x q) (by simp) (by simp)
  have after : labelled D f c x (h ∘ Equiv.swap p q) = s.fill (Function.update (Function.update
      (fun p => if here : p ∈ D then .node c (h ⟨p, here⟩) (x p) else f p) p.1 (.node c (h q) (x p))) q.1 (.node c (h p) (x q))) := by
    refine congrArg s.fill (funext fun r => ?_)
    by_cases rq : r = q.1
    · subst rq
      simp
    · rw [Function.update_of_ne rq]
      by_cases rp : r = p.1
      · subst rp
        simp
      · rw [Function.update_of_ne rp]
        by_cases here : r ∈ D
        · have np : (⟨r, here⟩ : D) ≠ p := fun same => rp (congrArg Subtype.val same)
          have nq : (⟨r, here⟩ : D) ≠ q := fun same => rq (congrArg Subtype.val same)
          simp [here, Equiv.swap_apply_of_ne_of_ne np nq]
        · simp [here]
  rw [after]
  exact this

/-- Any rearrangement of the labels is made of such exchanges. -/
theorem labelled_perm (holds : ∀ i, (Q i).Holds s) (lets : ∀ i, ∀ p ∈ D, (Q i).Open s p) (alike : ∀ i, (Q i).Alike c (turns i))
    (σ : Equiv.Perm D) : ∀ h : D → Lab c, ReflTransGen (Exchange Q) (labelled D f c x h) (labelled D f c x (h ∘ σ)) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact fun h => .refl
  | swap_mul σ p q ne ih => exact fun h => .head (labelled_swap holds lets alike h ne) (ih (h ∘ Equiv.swap p q))

/-- **The bag of labels and the holes determine the class.** -/
theorem exchanged_of_same_labels (holds : ∀ i, (Q i).Holds s) (lets : ∀ i, ∀ p ∈ D, (Q i).Open s p)
    (alike : ∀ i, (Q i).Alike c (turns i)) {h h' : D → Lab c} (same : labels h = labels h') :
    ReflTransGen (Exchange Q) (labelled D f c x h) (labelled D f c x h') := by
  classical
  have fibres (b : Lab c) : Nonempty ({p // h' p = b} ≃ {p // h p = b}) := by
    refine Fintype.card_eq.mp ?_
    have count := congrArg (Multiset.count b) same
    simp only [labels, Multiset.count_map, eq_comm (a := b)] at count
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact count.symm
  let σ : Equiv.Perm D := Equiv.ofFiberEquiv fun b => (fibres b).some
  have : h' = h ∘ σ := funext fun p => (Equiv.ofFiberEquiv_map (fun b => (fibres b).some) p).symm
  rw [this]
  exact labelled_perm holds lets alike σ h

/-- **All that can happen to such a term**: one label changes, or another part takes a step. -/
theorem step_labelled_iff (holds : P.Holds s) (lets : ∀ p ∈ D, P.Open s p) (alike : P.Alike c turn)
    (shut : ∀ a i, ¬ P.through c a i) {h : D → Lab c} {u : Term ar Lab} :
    P.Step (labelled D f c x h) u ↔
      (∃ (p : D) (b : Lab c), turn (h p) b ∧ u = labelled D f c x (Function.update h p b)) ∨
        ∃ r, r ∉ D ∧ ∃ v, P.Open s r ∧ P.Step (f r) v ∧ u = labelled D (Function.update f r v) c x h := by
  have place (p : D) (b : Lab c) : labelled D f c x (Function.update h p b) =
      s.fill (Function.update (fun p => if here : p ∈ D then .node c (h ⟨p, here⟩) (x p) else f p) p.1 (.node c b (x p))) := by
    refine congrArg s.fill (funext fun r => ?_)
    by_cases rp : r = p.1
    · subst rp
      simp
    · rw [Function.update_of_ne rp]
      by_cases here : r ∈ D
      · have np : (⟨r, here⟩ : D) ≠ p := fun same => rp (congrArg Subtype.val same)
        simp [here, Function.update_of_ne np]
      · simp [here]
  have other {r : s.Place} (out : r ∉ D) (v : Term ar Lab) : labelled D (Function.update f r v) c x h =
      s.fill (Function.update (fun p => if here : p ∈ D then .node c (h ⟨p, here⟩) (x p) else f p) r v) := by
    refine congrArg s.fill (funext fun q => ?_)
    by_cases qr : q = r
    · subst qr
      simp [out]
    · simp [Function.update_of_ne qr]
  rw [labelled, step_fill_iff holds]
  constructor
  · rintro ⟨r, v, opened, step, rfl⟩
    by_cases here : r ∈ D
    · left
      simp only [here, dite_true] at step
      cases step with
      | here rule =>
        obtain ⟨b, turns, rfl⟩ := alike.rule_iff.mp rule
        exact ⟨⟨r, here⟩, b, turns, (place ⟨r, here⟩ b).symm⟩
      | inside through => exact absurd through (shut _ _)
    · right
      simp only [here, dite_false] at step
      exact ⟨r, here, v, opened, step, (other here v).symm⟩
  · rintro (⟨p, b, turns, rfl⟩ | ⟨r, out, v, opened, step, rfl⟩)
    · exact ⟨p.1, _, lets _ p.2, by simpa using .here (alike.rule_iff.mpr ⟨b, turns, rfl⟩), place p b⟩
    · exact ⟨r, v, opened, by simpa [out] using step, other out v⟩

theorem labels_update (h : D → Lab c) (p : D) (b : Lab c) :
    ∃ rest, labels h = h p ::ₘ rest ∧ labels (Function.update h p b) = b ::ₘ rest := by
  classical
  refine ⟨(Finset.univ.erase p).val.map h, ?_, ?_⟩
  · rw [labels, ← Multiset.map_cons, ← Finset.insert_val_of_notMem (Finset.notMem_erase p _), Finset.insert_erase (Finset.mem_univ p)]
  · have same : (Finset.univ.erase p).val.map (Function.update h p b) = (Finset.univ.erase p).val.map h :=
      Multiset.map_congr rfl fun q inside => Function.update_of_ne (Finset.ne_of_mem_erase inside) _ _
    have whole : (Finset.univ : Finset D).val = p ::ₘ (Finset.univ.erase p).val := by
      rw [← Finset.insert_val_of_notMem (Finset.notMem_erase p _), Finset.insert_erase (Finset.mem_univ p)]
    rw [labels, whole, Multiset.map_cons, same, Function.update_self]

/-- **What a rule can do to the bag of labels, some place can do.** -/
theorem bag_step_lifts {h : D → Lab c} {a b : Lab c} {rest : Multiset (Lab c)} (there : labels h = a ::ₘ rest) :
    ∃ p : D, h p = a ∧ labels (Function.update h p b) = b ::ₘ rest := by
  have : a ∈ labels h := there ▸ Multiset.mem_cons_self a rest
  obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp this
  obtain ⟨rest', before, after⟩ := labels_update h p b
  exact ⟨p, rfl, by rw [after, (Multiset.cons_inj_right _).mp (before.symm.trans there)]⟩

end Labelled

end Program

/-! ## Never, with a finite proof -/

section Refutation

variable {P : Program ar Lab} {Bag : C → Prop}

/-- Equal but for the order of the parts of a bag. -/
inductive Same (Bag : C → Prop) : Term ar Lab → Term ar Lab → Prop
  | node {c : C} {h : Lab c} {f g : Fin (ar c) → Term ar Lab} (σ : Equiv.Perm (Fin (ar c))) :
      (Bag c ∨ σ = 1) → (∀ i, Same Bag (f i) (g (σ i))) → Same Bag (.node c h f) (.node c h g)

theorem Same.refl : (t : Term ar Lab) → Same Bag t t
  | .node _ _ f => .node 1 (.inr rfl) fun i => Same.refl (f i)

theorem Same.symm {t u : Term ar Lab} (same : Same Bag t u) : Same Bag u t := by
  induction same with
  | node σ fine _ ih =>
    refine .node σ⁻¹ (fine.imp_right fun one => by rw [one, inv_one]) fun i => ?_
    simpa using ih (σ⁻¹ i)

theorem Same.trans {t u v : Term ar Lab} (same : Same Bag t u) (same' : Same Bag u v) : Same Bag t v := by
  induction same generalizing v with
  | node σ fine _ ih =>
    cases same' with
    | node τ fine' each =>
      refine .node (τ * σ) ?_ fun i => ih i (each (σ i))
      rcases fine with bag | rfl
      · exact .inl bag
      · exact fine'.imp_right fun one => by rw [one, one_mul]

/-- **Order in bags and exchanges of labels, forgotten together.**  A class is reached exactly if one of its terms is, in the
same number of steps, for rules that treat the members of a bag alike. -/
theorem reaches_in_bags_iff {ι : Type*} {Q : ι → Program ar Lab} (i : ι) (alike : Simulates (Q i).Step (Same Bag)) {S : Setoid (Term ar Lab)}
    (classes : S.r = ReflTransGen fun t u => Program.Exchange Q t u ∨ Same Bag t u) {n : ℕ} {t goal : Term ar Lab} :
    Runs (ClassStep (Q i).Step S) n (Quotient.mk S t) (Quotient.mk S goal) ↔ ∃ u, S.r u goal ∧ Runs (Q i).Step n t u :=
  reaches_class_iff (classes ▸ ((Program.exchange_simulates i).or alike).star)

variable (Bag) in
/-- There is such an equality of terms. -/
def upToOrder {ι : Type*} (Q : ι → Program ar Lab) : Setoid (Term ar Lab) where
  r := ReflTransGen fun t u => Program.Exchange Q t u ∨ Same Bag t u
  iseqv := ⟨fun _ => .refl, fun h => by
    induction h with
    | refl => exact .refl
    | tail _ last ih => exact .head (last.imp Program.Exchange.symm Same.symm) ih, fun h h' => h.trans h'⟩

/-- A run of a term at whose head no rule starts is a run of its parts. -/
theorem runs_node {c : C} {h : Lab c} (starts : ∀ parts u, ¬ P.rule (.node c h parts) u) {n : ℕ}
    {f : Fin (ar c) → Term ar Lab} {u : Term ar Lab} (run : Runs P.Step n (.node c h f) u) :
    ∃ g, u = .node c h g ∧ ∀ i, ∃ k, Runs P.Step k (f i) (g i) ∧ (k ≠ 0 → P.through c h i) := by
  obtain ⟨g, k, rfl, _, runs⟩ := (Program.runs_fill_iff (s := .node c h fun _ => .part) (f := fun p => f p.1)
    ⟨starts, fun _ => trivial⟩).mp run
  exact ⟨fun i => g ⟨i, ()⟩, rfl, fun i => ⟨k ⟨i, ()⟩, (runs ⟨i, ()⟩).1, fun some => ((runs ⟨i, ()⟩).2 some).1⟩⟩

/-- An equality of terms that the program respects.  At a head where no rule starts it says no more than that the parts are
equal, in some order if the head is a bag.  Heads with laws of their own, such as sets, are not among these. -/
structure Respects (P : Program ar Lab) (Bag Head : C → Prop) (E : Term ar Lab → Term ar Lab → Prop) : Prop where
  refl : ∀ t, E t t
  symm : ∀ {t u}, E t u → E u t
  trans : ∀ {t u v}, E t u → E u v → E t v
  simulates : Simulates P.Step E
  parts : ∀ {c : C} {h : Lab c} {f : Fin (ar c) → Term ar Lab} {v : Term ar Lab}, Head c → E (.node c h f) v →
    ∃ (g : Fin (ar c) → Term ar Lab) (σ : Equiv.Perm (Fin (ar c))), v = .node c h g ∧ (Bag c ∨ σ = 1) ∧ ∀ i, E (f i) (g (σ i))

/-- Equality up to the order in bags is such an equality, if the program treats all members of a bag in the same way. -/
theorem Same.respects (simulates : Simulates P.Step (Same Bag)) : Respects P Bag (fun _ => True) (Same Bag) where
  refl := Same.refl
  symm := Same.symm
  trans := Same.trans
  simulates := simulates
  parts := by
    intro c h f v _ same
    cases same with
    | @node _ _ _ g σ fine each => exact ⟨g, σ, rfl, fine, each⟩

/-- A list of pairs, a part and what it should become, that does not lead out of itself.  Either every step of the part is
in the list again, or no rule starts at the part, and then its own parts have to be looked at: one of them that is in the
list, or members of a bag that are more than the members of the goal which they may become. -/
def Refutes (P : Program ar Lab) (Bag Head : C → Prop) (E : Term ar Lab → Term ar Lab → Prop)
    (N : Set (Term ar Lab × Term ar Lab)) : Prop :=
  ∀ t v, (t, v) ∈ N →
    (¬ E t v ∧ ∀ u, P.Step t u → ∃ u', E u u' ∧ (u', v) ∈ N) ∨
    ∃ (c : C) (h : Lab c) (f : Fin (ar c) → Term ar Lab), t = .node c h f ∧ Head c ∧ (∀ parts u, ¬ P.rule (.node c h parts) u) ∧
      ∀ g, v = .node c h g →
        ∃ X Y : Finset (Fin (ar c)), Y.card < X.card ∧ ∀ i ∈ X, ∀ j ∉ Y, (Bag c ∨ i = j) →
          (f i, g j) ∈ N ∨ ¬ P.through c h i ∧ ¬ E (f i) (g j)

/-- **No pair of such a list ever comes true.**  So a finite list settles a question about infinitely many terms. -/
theorem Refutes.not_reached {Head : C → Prop} {E : Term ar Lab → Term ar Lab → Prop} {N : Set (Term ar Lab × Term ar Lab)}
    (list : Refutes P Bag Head E N) (equal : Respects P Bag Head E) {t v : Term ar Lab} (pair : (t, v) ∈ N) :
    ¬ ∃ v', ReflTransGen P.Step t v' ∧ E v' v := by
  rintro ⟨v', reach, same⟩
  obtain ⟨n, run⟩ := exists_runs_iff.mpr reach
  clear reach
  induction v generalizing n t v' with
  | node c₀ h₀ g₀ smaller =>
    induction n generalizing t v' with
    | zero =>
      rcases list t _ pair with ⟨no, _⟩ | ⟨c, h, f, rfl, head, starts, others⟩
      · exact no (runs_zero_iff.mp run ▸ same)
      · obtain rfl := runs_zero_iff.mp run
        obtain ⟨g, σ, eq, fine, each⟩ := equal.parts head same
        cases eq
        obtain ⟨X, Y, less, away⟩ := others g₀ rfl
        have into : X.map σ.toEmbedding ⊆ Y := by
          intro j hj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
          by_contra out
          rcases away i hi (σ i) out (fine.imp_right fun one => by simp [one]) with again | ⟨_, no⟩
          · exact smaller (σ i) again _ (each i) 0 (.refl _)
          · exact no (each i)
        exact absurd (Finset.card_le_card into) (by simpa using less)
    | succ n ih =>
      rcases list t _ pair with ⟨no, closed⟩ | ⟨c, h, f, rfl, head, starts, others⟩
      · cases run with
        | head first rest =>
          obtain ⟨u', alike, again⟩ := closed _ first
          obtain ⟨w, run', same'⟩ : ∃ w, Runs P.Step n u' w ∧ E v' w := by
            clear ih no closed first same again pair
            induction rest generalizing u' with
            | refl => exact ⟨u', .refl _, alike⟩
            | head first _ ih =>
              obtain ⟨u'', go, alike'⟩ := equal.simulates alike first
              obtain ⟨w, run, same⟩ := ih _ alike'
              exact ⟨w, .head go run, same⟩
          exact ih again _ (equal.trans (equal.symm same') same) run'
      · obtain ⟨g', rfl, runs⟩ := runs_node starts run
        obtain ⟨g, σ, eq, fine, each⟩ := equal.parts head same
        cases eq
        obtain ⟨X, Y, less, away⟩ := others g₀ rfl
        have into : X.map σ.toEmbedding ⊆ Y := by
          intro j hj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
          by_contra out
          obtain ⟨k, run, lets⟩ := runs i
          rcases away i hi (σ i) out (fine.imp_right fun one => by simp [one]) with again | ⟨shut, no⟩
          · exact smaller (σ i) again _ (each i) k run
          · obtain rfl : k = 0 := by_contra fun some => shut (lets some)
            exact no (runs_zero_iff.mp run ▸ each i)
        exact absurd (Finset.card_le_card into) (by simpa using less)

end Refutation

/-! ## Sharing: places that are not on their own -/

section Sharing

variable {H A W : Type*}

/-- One rule for the members of a bag.  A member is a label with arguments, and beside them there are tools.  The rule changes
the labels of some members, each `m` in `turns` from `m.1` to `m.2`, and exchanges some tools for others.  What the arguments are does not
matter to it. -/
def ShareStep (turns : Multiset (H × H)) (takes gives : Multiset W) (before after : Multiset (H × A) × Multiset W) : Prop :=
  ∃ (moved : Multiset ((H × H) × A)) (rest : Multiset (H × A)) (left : Multiset W), moved.map Prod.fst = turns ∧
    before = (moved.map (fun m => (m.1.1, m.2)) + rest, takes + left) ∧
    after = (moved.map (fun m => (m.1.2, m.2)) + rest, gives + left)

/-- The same rule for an observer who only counts labels. -/
def CountStep (turns : Multiset (H × H)) (takes gives : Multiset W) (before after : Multiset H × Multiset W) : Prop :=
  ∃ (rest : Multiset H) (left : Multiset W), before = (turns.map Prod.fst + rest, takes + left) ∧
    after = (turns.map Prod.snd + rest, gives + left)

/-- Each step is seen in the counts, and the arguments stay the same all together. -/
theorem ShareStep.counts {turns : Multiset (H × H)} {takes gives : Multiset W} {before after : Multiset (H × A) × Multiset W}
    (step : ShareStep turns takes gives before after) :
    CountStep turns takes gives (before.1.map Prod.fst, before.2) (after.1.map Prod.fst, after.2) ∧
      after.1.map Prod.snd = before.1.map Prod.snd := by
  obtain ⟨moved, rest, left, rfl, rfl, rfl⟩ := step
  refine ⟨⟨rest.map Prod.fst, left, ?_, ?_⟩, ?_⟩ <;> simp [Multiset.map_map]

/-- **Whoever counts right can act right**: a step of the counts is made by members that are there, whatever their
arguments are.  So the counts of the labels are enough to know, although the members depend on each other. -/
theorem sharing_lifts {turns : Multiset (H × H)} {takes gives : Multiset W} {members : Multiset (H × A)} {tools : Multiset W}
    {after : Multiset H × Multiset W} (step : CountStep turns takes gives (members.map Prod.fst, tools) after) :
    ∃ members', ShareStep turns takes gives (members, tools) (members', after.2) ∧ members'.map Prod.fst = after.1 ∧
      members'.map Prod.snd = members.map Prod.snd := by
  obtain ⟨rest, left, same, rfl⟩ := step
  obtain ⟨labels, rfl⟩ := Prod.mk.inj same
  obtain ⟨moved, others, turned, rfl, rfl⟩ : ∃ (moved : Multiset ((H × H) × A)) (others : Multiset (H × A)),
      moved.map Prod.fst = turns ∧ members = moved.map (fun m => (m.1.1, m.2)) + others ∧ others.map Prod.fst = rest := by
    clear same
    induction turns using Multiset.induction_on generalizing members with
    | empty => exact ⟨0, members, rfl, by simp, by simpa using labels⟩
    | cons turn turns ih =>
      rw [Multiset.map_cons, Multiset.cons_add] at labels
      have there : turn.1 ∈ members.map Prod.fst := labels ▸ Multiset.mem_cons_self _ _
      obtain ⟨⟨a, x⟩, there, rfl⟩ := Multiset.mem_map.mp there
      obtain ⟨members, rfl⟩ := Multiset.exists_cons_of_mem there
      rw [Multiset.map_cons, Multiset.cons_inj_right] at labels
      obtain ⟨moved, others, turned, rfl, same⟩ := ih labels
      exact ⟨(turn, x) ::ₘ moved, others, by simp [turned], by simp, same⟩
  have step : ShareStep turns takes gives (moved.map (fun m => (m.1.1, m.2)) + others, takes + left)
      (moved.map (fun m => (m.1.2, m.2)) + others, gives + left) := ⟨moved, others, left, turned, rfl, rfl⟩
  refine ⟨_, step, ?_, step.counts.2⟩
  simp [← turned, Multiset.map_map]

/-- **A rule that compares arguments is not of this kind.**  Let two members act together if they have the same argument.
Here are two bags with the same labels and the same arguments, and only in one of them somebody can act. -/
theorem comparing_is_not_counting :
    let act (members : Multiset (Bool × Bool)) : Prop := ∃ x, (true, x) ∈ members ∧ (false, x) ∈ members
    let one : Multiset (Bool × Bool) := {(true, false), (false, false), (true, true)}
    let other : Multiset (Bool × Bool) := {(true, false), (true, false), (false, true)}
    one.map Prod.fst = other.map Prod.fst ∧ one.map Prod.snd = other.map Prod.snd ∧ act one ∧ ¬ act other := by
  decide

end Sharing

/-! ## Jobs in boxes, and a door -/

namespace Examples

/-- Two things beside each other, a box that is open or shut, a job that waits or is done, and a door. -/
inductive Op
  | pair | box | job | door

def arity : Op → ℕ
  | .pair => 2
  | .box => 1
  | .job => 0
  | .door => 0

/-- Boxes and jobs have a label: open (`true`) or shut, done (`true`) or waiting. -/
def Label : Op → Type
  | .pair => Unit
  | .box => Bool
  | .job => Bool
  | .door => Unit

abbrev Thing := Term arity Label

def beside (a b : Thing) : Thing := .node .pair () (![a, b] : Fin 2 → Thing)
def boxed (opened : Bool) (a : Thing) : Thing := .node .box opened (fun _ : Fin 1 => a)
def job (done : Bool) : Thing := .node .job done (fun i : Fin 0 => i.elim0)
def door : Thing := .node .door () (fun i : Fin 0 => i.elim0)

theorem node_pair (h : Label .pair) (parts : Fin (arity .pair) → Thing) :
    Term.node .pair h parts = beside (parts (0 : Fin 2)) (parts (1 : Fin 2)) := by
  unfold beside
  congr 1
  funext i
  exact Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i

theorem node_box (h : Label .box) (parts : Fin (arity .box) → Thing) : Term.node .box h parts = boxed h (parts (0 : Fin 1)) := by
  unfold boxed
  congr 1
  funext i
  exact congrArg parts (Subsingleton.elim (α := Fin 1) i 0)

theorem node_job (h : Label .job) (parts : Fin (arity .job) → Thing) : Term.node .job h parts = job h := by
  unfold job
  congr 1
  funext i
  exact (show Fin 0 from i).elim0

theorem beside_injective {a b a' b' : Thing} (same : beside a b = beside a' b') : a = a' ∧ b = b' := by
  have parts := eq_of_heq (Term.node.inj same).2.2
  exact ⟨congrFun parts (0 : Fin 2), congrFun parts (1 : Fin 2)⟩

theorem boxed_injective {o o' : Bool} {a a' : Thing} (same : boxed o a = boxed o' a') : o = o' ∧ a = a' :=
  ⟨eq_of_heq (Term.node.inj same).2.1, congrFun (eq_of_heq (Term.node.inj same).2.2) (0 : Fin 1)⟩

def BoxRule (t u : Thing) : Prop :=
  (∃ a, t = boxed true a ∧ u = boxed false a) ∨ t = job false ∧ u = job true

/-- An open box can be shut, and nothing happens in a box that is shut. -/
def boxes : Program arity Label where
  rule := BoxRule
  through
    | .pair, _, _ => True
    | .box, h, _ => h = true
    | .job, _, _ => False
    | .door, _, _ => False

/-- Somebody waits here. -/
inductive Waits : Thing → Prop
  | here : Waits (job false)
  | left {a b : Thing} : Waits a → Waits (beside a b)
  | right {a b : Thing} : Waits b → Waits (beside a b)
  | inside {o : Bool} {a : Thing} : Waits a → Waits (boxed o a)

theorem step_beside {a b u : Thing} (step : boxes.Step (beside a b) u) :
    (∃ a', boxes.Step a a' ∧ u = beside a' b) ∨ ∃ b', boxes.Step b b' ∧ u = beside a b' := by
  unfold beside at step
  cases step with
  | here rule =>
    rcases rule with ⟨_, same, _⟩ | ⟨same, _⟩ <;> cases (Term.node.inj same).1
  | @inside _ _ _ i v _ step =>
    refine Fin.cases (motive := fun i : Fin 2 => ∀ v, boxes.Step ((![a, b] : Fin 2 → Thing) i) v →
      (∃ a', boxes.Step a a' ∧ Term.node (.pair : Op) () (Function.update (![a, b] : Fin 2 → Thing) i v) = beside a' b) ∨
        ∃ b', boxes.Step b b' ∧ Term.node (.pair : Op) () (Function.update (![a, b] : Fin 2 → Thing) i v) = beside a b') ?_ ?_ i v step
    · intro v step
      exact .inl ⟨v, step, node_pair () _⟩
    · intro i v step
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact .inr ⟨v, step, node_pair () _⟩

theorem step_boxed {o : Bool} {a u : Thing} (step : boxes.Step (boxed o a) u) :
    o = true ∧ (u = boxed false a ∨ ∃ a', boxes.Step a a' ∧ u = boxed o a') := by
  unfold boxed at step
  cases step with
  | here rule =>
    rcases rule with ⟨_, same, rfl⟩ | ⟨same, _⟩
    · obtain ⟨rfl, rfl⟩ := boxed_injective same
      exact ⟨rfl, .inl rfl⟩
    · cases (Term.node.inj same).1
  | @inside _ _ _ i v lets step =>
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨lets, .inr ⟨v, step, node_box o _⟩⟩

theorem step_job {d : Bool} {u : Thing} (step : boxes.Step (job d) u) : d = false ∧ u = job true := by
  unfold job at step
  cases step with
  | here rule =>
    rcases rule with ⟨_, same, _⟩ | ⟨same, rfl⟩
    · cases (Term.node.inj same).1
    · exact ⟨eq_of_heq (Term.node.inj same).2.1, rfl⟩
  | @inside _ _ _ i => exact (show Fin 0 from i).elim0

theorem reach_beside {a b u : Thing} (reach : ReflTransGen boxes.Step (beside a b) u) :
    ∃ a' b', u = beside a' b' ∧ ReflTransGen boxes.Step a a' ∧ ReflTransGen boxes.Step b b' := by
  induction reach with
  | refl => exact ⟨a, b, rfl, .refl, .refl⟩
  | tail _ last ih =>
    obtain ⟨a', b', rfl, ha, hb⟩ := ih
    rcases step_beside last with ⟨a'', step, rfl⟩ | ⟨b'', step, rfl⟩
    · exact ⟨a'', b', rfl, ha.tail step, hb⟩
    · exact ⟨a', b'', rfl, ha, hb.tail step⟩

theorem reach_job {d : Bool} {u : Thing} (reach : ReflTransGen boxes.Step (job d) u) : u = job d ∨ u = job true := by
  induction reach with
  | refl => exact .inl rfl
  | tail _ last ih => rcases ih with rfl | rfl <;> exact .inr (step_job last).2

theorem job_injective {d e : Bool} (same : job d = job e) : d = e := eq_of_heq (Term.node.inj same).2.1

/-- Two places beside each other. -/
def row : Frame arity Label := .node .pair () fun _ => .part

theorem fill_row (f : row.Place → Thing) : row.fill f = beside (f ⟨(0 : Fin 2), ()⟩) (f ⟨(1 : Fin 2), ()⟩) := node_pair () _

theorem row_holds : boxes.Holds row := by
  refine ⟨fun parts u rule => ?_, fun _ => trivial⟩
  rcases rule with ⟨_, same, _⟩ | ⟨same, _⟩ <;> cases (Term.node.inj same).1

theorem jobs_alike : boxes.Alike .job fun a b => a = false ∧ b = true where
  rule_iff := by
    intro a x u
    constructor
    · rintro (⟨_, same, _⟩ | ⟨same, rfl⟩)
      · cases (Term.node.inj same).1
      · exact ⟨true, ⟨eq_of_heq (Term.node.inj same).2.1, rfl⟩, (node_job true x).symm⟩
    · rintro ⟨b, ⟨rfl, rfl⟩, rfl⟩
      exact .inr ⟨node_job false x, node_job true x⟩
  through_iff := Iff.rfl

/-- **A class and a term are different goals.**  One job waits and one is done.  To change the two over is an exchange of
labels, so as a class the goal is reached without a step.  The term itself is never reached: what is done stays done. -/
theorem changed_over : Program.Exchange (fun _ : Unit => boxes) (beside (job false) (job true)) (beside (job true) (job false)) ∧
    ¬ ReflTransGen boxes.Step (beside (job false) (job true)) (beside (job true) (job false)) := by
  constructor
  · have := Program.Exchange.swap (Q := fun _ : Unit => boxes) (s := row) (p := ⟨(0 : Fin 2), ()⟩) (q := ⟨(1 : Fin 2), ()⟩)
      (f := fun p => (![job false, job true] : Fin 2 → Thing) p.1) (fun _ => row_holds) (fun _ => ⟨trivial, trivial⟩)
      (fun _ => ⟨trivial, trivial⟩) (by intro same; cases (Sigma.mk.inj same).1) (fun _ => jobs_alike) rfl rfl
    rw [fill_row, fill_row] at this
    exact this
  · intro reach
    obtain ⟨a, b, same, _, hb⟩ := reach_beside reach
    obtain ⟨_, rfl⟩ := beside_injective same
    rcases reach_job hb with same | same <;> cases job_injective same

theorem nobody_waits (o : Bool) : ¬ Waits (beside (boxed o (job true)) (job true)) := by
  have done : ∀ {t}, Waits t → t ≠ job true := by
    rintro _ (_ | _ | _ | _) same
    · cases job_injective same
    all_goals cases (Term.node.inj same).1
  intro waits
  generalize same : beside (boxed o (job true)) (job true) = t at waits
  cases waits with
  | here => cases (Term.node.inj same).1
  | left waits =>
    obtain ⟨rfl, _⟩ := beside_injective same
    generalize same : boxed o (job true) = t at waits
    cases waits with
    | here => cases (Term.node.inj same).1
    | left => cases (Term.node.inj same).1
    | right => cases (Term.node.inj same).1
    | inside waits => exact done waits (boxed_injective same).2.symm
  | right waits => exact done waits (beside_injective same).2.symm
  | inside => cases (Term.node.inj same).1

/-- **What holds a place must not turn into something else.**  One job waits in an open box and another one, outside, is done.
If the box is shut now, somebody waits for ever.  With the two labels changed over nobody can be left behind like that. So
these places are not alike, although each of them has the same rule and both can be reached at the start. -/
theorem boxes_are_not_alike :
    let forgotten (t : Thing) : Prop := ∃ u, ReflTransGen boxes.Step t u ∧ Waits u ∧ ∀ v, ¬ boxes.Step u v
    forgotten (beside (boxed true (job false)) (job true)) ∧ ¬ forgotten (beside (boxed true (job true)) (job false)) := by
  constructor
  · refine ⟨beside (boxed false (job false)) (job true), .single ?_, .left (.inside .here), fun v step => ?_⟩
    · have := (Program.step_fill_iff row_holds (f := fun p => (![boxed true (job false), job true] : Fin 2 → Thing) p.1)).mpr
        ⟨⟨(0 : Fin 2), ()⟩, boxed false (job false), ⟨trivial, trivial⟩, .here (.inl ⟨_, rfl, rfl⟩), rfl⟩
      rw [fill_row, fill_row] at this
      exact this
    · rcases step_beside step with ⟨_, step, _⟩ | ⟨_, step, _⟩
      · cases (step_boxed step).1
      · cases (step_job step).1
  · rintro ⟨u, reach, waits, stuck⟩
    obtain ⟨a, b, rfl, ha, hb⟩ := reach_beside reach
    have inner : ∃ o, a = boxed o (job true) := by
      clear waits stuck reach hb
      induction ha with
      | refl => exact ⟨true, rfl⟩
      | tail _ last ih =>
        obtain ⟨o, rfl⟩ := ih
        rcases (step_boxed last).2 with rfl | ⟨a', step, _⟩
        · exact ⟨false, rfl⟩
        · cases (step_job step).1
    obtain ⟨o, rfl⟩ := inner
    rcases reach_job hb with rfl | rfl
    · -- the one outside can still go
      have := (Program.step_fill_iff row_holds (f := fun p => (![boxed o (job true), job false] : Fin 2 → Thing) p.1)).mpr
        ⟨⟨(1 : Fin 2), ()⟩, job true, ⟨trivial, trivial⟩, .here (.inr ⟨rfl, rfl⟩), rfl⟩
      rw [fill_row] at this
      exact stuck _ this
    · -- and otherwise nobody waits
      exact nobody_waits o waits

/-- Through the door comes one job after the other, and the door is still there. -/
def doorway : Program arity Label where
  rule t u := t = door ∧ u = beside (job false) door ∨ t = job false ∧ u = job true
  through
    | .pair, _, _ => True
    | _, _, _ => False

/-- **Four pairs settle what no search can.**  Terms without end can be reached from the door, and in none of them the door has
gone.  The door can only become a job beside a door.  So where the goal ends with a job, there is always a door left. -/
theorem door_never_goes : ¬ ReflTransGen doorway.Step door (beside (job false) (job true)) := by
  intro reach
  have no_head : ∀ {h : Label .pair} {parts u}, ¬ doorway.rule (.node .pair h parts) u := by
    rintro h parts u (⟨same, _⟩ | ⟨same, _⟩) <;> cases (Term.node.inj same).1
  have door_steps : ∀ {u}, doorway.Step door u → u = beside (job false) door := by
    intro u step
    generalize same : door = t at step
    cases step with
    | here rule =>
      rcases rule with ⟨_, rfl⟩ | ⟨is_job, _⟩
      · exact congrArg _ same
      · cases (Term.node.inj (same.trans is_job)).1
    | inside lets =>
      cases (Term.node.inj same).1
      exact lets.elim
  have not_beside : ∀ {a b}, door ≠ beside a b := fun same => by cases (Term.node.inj same).1
  have not_job : ∀ {d}, door ≠ job d := fun same => by cases (Term.node.inj same).1
  let goal := beside (job false) (job true)
  let list : Set (Thing × Thing) :=
    {(door, goal), (beside (job false) door, goal), (door, job true), (beside (job false) door, job true)}
  have refutes : Refutes doorway (fun _ => False) (fun _ => True) Eq list := by
    rintro t v (pair | pair | pair | pair) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    · exact .inl ⟨not_beside, fun u step => ⟨_, door_steps step, by simp [list]⟩⟩
    · refine .inr ⟨.pair, (), _, rfl, trivial, fun _ _ => no_head, fun g same => ⟨{(1 : Fin 2)}, ∅, Finset.card_pos.mpr ⟨_, Finset.mem_singleton_self _⟩, ?_⟩⟩
      intro i hi j _ ij
      obtain rfl := Finset.mem_singleton.mp hi
      obtain rfl : (1 : Fin 2) = j := ij.resolve_left id
      have : g (1 : Fin 2) = job true := (congrFun (eq_of_heq (Term.node.inj same).2.2) (1 : Fin 2)).symm
      rw [this]
      exact .inl (by simp [list])
    · exact .inl ⟨not_job, fun u step => ⟨_, door_steps step, by simp [list]⟩⟩
    · exact .inr ⟨.pair, (), _, rfl, trivial, fun _ _ => no_head, fun g same => by cases (Term.node.inj same).1⟩
  have equal : Respects doorway (fun _ => False) (fun _ => True) Eq :=
    ⟨fun _ => rfl, Eq.symm, Eq.trans, fun _ _ u same step => ⟨u, same ▸ step, rfl⟩,
      fun {_ _ f _} _ same => ⟨f, 1, same.symm, .inr rfl, fun _ => rfl⟩⟩
  exact refutes.not_reached equal (.inl rfl : (door, goal) ∈ list) ⟨_, reach, rfl⟩

end Examples

end Mettapedia.GSLT.AlikePlaces
