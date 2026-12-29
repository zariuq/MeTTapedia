module

public import Mettapedia.GSLT.Compilation.Correctness.AlikePlaces
public import Mathlib.Data.Fintype.BigOperators

/-!
# A program for a bag of labels and a term with holes

Places that are alike need not be told apart (`AlikePlaces`).  So a search can take a term apart: what the rules can see of
each place goes into a bag, and a hole stays where the place was.  One step is then a change of one entry in the bag, or a
step of the term with holes, which is taken apart again, since it can have new places.

What has to be known about the program is a `Reading`: which constructors only ever change their label, what the rules ask
about their parts, and at which other nodes a rule starts.  `PlacesOfScopedRules` reads this off the rules.

* `step_view_iff`, `runs_view_iff`: **the program for the bag does exactly what the program does to the term**, with the same
  number of steps.  Every step of the bag can be taken by the term, whatever term it is.
* `view_eq_iff`: two terms look the same exactly if labels have been changed over between places that are alike.
* `goal_reached_iff`: so a goal is found exactly if the program reaches it up to such changes.

A place is taken out only if steps get to it and no rule can start above it.  Without that condition the entries of the bag
could change while a rule above looks at the place, or no step could get to it any more (`boxes_are_not_alike`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.AlikePlaces

open Relation (ReflTransGen)

universe u v w x

variable {C : Type u} {ar : C → ℕ} {Lab : C → Type v}

/-! ## Terms with holes -/

/-- A term in which labels may be missing.  A hole keeps its constructor and its parts. -/
abbrev Holey (ar : C → ℕ) (Lab : C → Type v) := Term ar fun c => Option (Lab c)

/-- A term has no holes. -/
def Term.holey : Term ar Lab → Holey ar Lab
  | node c h parts => node c (some h) fun i => (parts i).holey

theorem Term.holey_injective : Function.Injective (Term.holey (ar := ar) (Lab := Lab)) := by
  intro t
  induction t with
  | node c h parts ih =>
    rintro ⟨c', h', parts'⟩ same
    simp only [Term.holey, Term.node.injEq] at same
    obtain ⟨rfl, labels, below⟩ := same
    rw [heq_eq_eq, Option.some.injEq] at labels
    rw [heq_eq_eq] at below
    subst labels
    exact congrArg _ (funext fun i => ih i (congrFun below i))

namespace Program

variable {P : Program ar Lab}

/-- What has to be known about the rules of a program.

* `place` are the constructors whose rules only turn their label into another one.  No step goes on below them.  Whether a
  rule may do so can depend on the parts, and `look` is what it asks about them.  This has to be right for parts that
  `fits` admits.
* `starts` are the other nodes at which a rule can start. -/
structure Reading (P : Program ar Lab) where
  place : C → Prop
  starts : (c : C) → Lab c → Prop
  Look : C → Type w
  look : (c : C) → (Fin (ar c) → Holey ar Lab) → Look c
  fits : (c : C) → (Fin (ar c) → Holey ar Lab) → Prop
  turn : (c : C) → Look c → Lab c → Lab c → Prop
  turns : ∀ {c : C} {parts : Fin (ar c) → Term ar Lab}, place c → (fits c fun i => (parts i).holey) → ∀ {a : Lab c} {u : Term ar Lab},
    P.rule (.node c a parts) u ↔ ∃ b, turn c (look c fun i => (parts i).holey) a b ∧ u = .node c b parts
  shut : ∀ {c : C}, place c → ∀ a i, ¬ P.through c a i
  free : ∀ {c : C} {h : Lab c}, ¬ place c → ¬ starts c h → ∀ parts u, ¬ P.rule (.node c h parts) u

/-- A program for terms with holes that does the same to a term without holes, and nothing at a hole or below one.  What
its rules would do to terms with holes inside does not matter, except that no rule starts where none did before. -/
structure Reading.Goes (R : P.Reading) (Q : Program ar fun c => Option (Lab c)) : Prop where
  rule_iff : ∀ {t : Term ar Lab} {u : Holey ar Lab}, Q.rule t.holey u ↔ ∃ v : Term ar Lab, P.rule t v ∧ u = v.holey
  hole : ∀ {c : C} {parts : Fin (ar c) → Holey ar Lab} {u : Holey ar Lab}, ¬ Q.rule (.node c none parts) u
  free : ∀ {c : C} {h : Lab c}, ¬ R.place c → ¬ R.starts c h → ∀ parts u, ¬ Q.rule (.node c (some h) parts) u
  through_iff : ∀ {c : C} {h : Lab c} {i : Fin (ar c)}, Q.through c (some h) i ↔ P.through c h i
  below : ∀ {c : C} {i : Fin (ar c)}, ¬ Q.through c none i

/-- There is one. -/
def holey (P : Program ar Lab) : Program ar fun c => Option (Lab c) where
  rule t u := ∃ t' u' : Term ar Lab, t = t'.holey ∧ u = u'.holey ∧ P.rule t' u'
  through c h i := ∃ a, h = some a ∧ P.through c a i

theorem holey_goes (R : P.Reading) : R.Goes P.holey where
  rule_iff := by
    intro t u
    constructor
    · rintro ⟨t', u', same, rfl, rule⟩
      exact ⟨u', Term.holey_injective same ▸ rule, rfl⟩
    · rintro ⟨v, rule, rfl⟩
      exact ⟨t, v, rfl, rfl, rule⟩
  hole := by
    rintro c parts u ⟨⟨c', h, parts'⟩, u', same, -, -⟩
    simp only [Term.holey, Term.node.injEq] at same
    obtain ⟨rfl, labels, -⟩ := same
    exact absurd (eq_of_heq labels) (by simp)
  free := by
    rintro c h notPlace quiet parts u ⟨⟨c', h', parts'⟩, u', same, -, rule⟩
    simp only [Term.holey, Term.node.injEq] at same
    obtain ⟨rfl, labels, -⟩ := same
    obtain rfl : h = h' := Option.some.inj (eq_of_heq labels)
    exact R.free notPlace quiet _ _ rule
  through_iff := by
    intro c h i
    exact ⟨fun ⟨a, same, lets⟩ => Option.some.inj same ▸ lets, fun lets => ⟨h, rfl, lets⟩⟩
  below := by
    rintro c i ⟨a, same, -⟩
    exact absurd same (by simp)

namespace Reading

variable (R : P.Reading) {Q : Program ar fun c => Option (Lab c)}

/-- What the rules can see of a place. -/
abbrev Entry := Σ c : C, R.Look c × Lab c

open Classical in
/-- A term taken apart, if steps get to it (`free`): the entries of all places that no rule can touch from above, and the
term with holes there. -/
noncomputable def strip : Holey ar Lab → Prop → Multiset R.Entry × Holey ar Lab
  | .node c none parts, _ => (0, .node c none parts)
  | .node c (some h) parts, free =>
    if free ∧ R.place c ∧ R.fits c parts then ({⟨c, R.look c parts, h⟩}, .node c none parts)
    else (∑ i, (strip (parts i) (free ∧ ¬ R.starts c h ∧ P.through c h i)).1,
      .node c (some h) fun i => (strip (parts i) (free ∧ ¬ R.starts c h ∧ P.through c h i)).2)

/-- Where no steps get, nothing is taken apart. -/
theorem strip_false : ∀ s : Holey ar Lab, R.strip s False = (0, s)
  | .node c none parts => by rw [strip]
  | .node c (some h) parts => by
      rw [strip, ite_eq_right (fun both => both.1)]
      simp only [false_and, strip_false, Finset.sum_const_zero]

/-- Nor below a node at which a rule starts, or a place that does not fit. -/
theorem strip_whole {c : C} {h : Lab c} {parts : Fin (ar c) → Holey ar Lab} (whole : (R.place c ∧ ¬ R.fits c parts) ∨ (¬ R.place c ∧ R.starts c h))
    (free : Prop) : R.strip (.node c (some h) parts) free = (0, .node c (some h) parts) := by
  have flags (i : Fin (ar c)) : (free ∧ ¬ R.starts c h ∧ P.through c h i) = False := by
    rcases whole with ⟨place, -⟩ | ⟨-, starts⟩
    · exact eq_false fun ⟨_, _, lets⟩ => R.shut place _ _ lets
    · exact eq_false fun ⟨_, quiet, _⟩ => quiet starts
  rw [strip, ite_eq_right (fun ⟨_, place, fits⟩ => whole.elim (fun bad => bad.2 fits) fun bad => bad.1 place)]
  simp only [flags, strip_false, Finset.sum_const_zero]

/-- What is taken apart has nothing more to take. -/
theorem strip_strip : ∀ (s : Holey ar Lab) (free : Prop), R.strip (R.strip s free).2 free = (0, (R.strip s free).2)
  | .node c none parts, free => by rw [strip, strip]
  | .node c (some h) parts, free => by
      rw [strip]
      split_ifs with place
      · rw [strip]
      · by_cases own : R.place c
        · have flags (i : Fin (ar c)) : (free ∧ ¬ R.starts c h ∧ P.through c h i) = False := eq_false fun ⟨_, _, lets⟩ => R.shut own _ _ lets
          simp only [flags, strip_false]
          rw [strip, ite_eq_right place]
          simp only [flags, strip_false, Finset.sum_const_zero]
        · rw [strip, ite_eq_right fun both => own both.2.1]
          simp only [strip_strip, Finset.sum_const_zero]

/-- The bag and the term with holes. -/
noncomputable def view (t : Term ar Lab) : Multiset R.Entry × Holey ar Lab := R.strip t.holey True

/-- One step of the bag and the term with holes: an entry turns, or the term takes a step and is taken apart again,
since it can have new places. -/
inductive Step (Q : Program ar fun c => Option (Lab c)) : Multiset R.Entry × Holey ar Lab → Multiset R.Entry × Holey ar Lab → Prop
  | turn {c : C} {k : R.Look c} {a b : Lab c} {rest : Multiset R.Entry} {s : Holey ar Lab} :
      R.turn c k a b → Step Q (⟨c, k, a⟩ ::ₘ rest, s) (⟨c, k, b⟩ ::ₘ rest, s)
  | step {bag : Multiset R.Entry} {s s' : Holey ar Lab} :
      Q.Step s s' → Step Q (bag, s) (bag + (R.strip s' True).1, (R.strip s' True).2)

/-- Terms without holes take the same steps as before. -/
theorem Goes.step_iff {R : P.Reading} (goes : R.Goes Q) {t : Term ar Lab} {u : Holey ar Lab} :
    Q.Step t.holey u ↔ ∃ v, P.Step t v ∧ u = v.holey := by
  induction t generalizing u with
  | node c h parts ih =>
    constructor
    · intro step
      rw [Term.holey] at step
      cases step with
      | here rule =>
        have there : Q.rule (Term.node c h parts).holey u := rule
        obtain ⟨v, own, rfl⟩ := goes.rule_iff.mp there
        exact ⟨v, .here own, rfl⟩
      | @inside _ _ _ i w lets step =>
        obtain ⟨v, below, rfl⟩ := (ih i).mp step
        refine ⟨.node c h (Function.update parts i v), .inside (goes.through_iff.mp lets) below, ?_⟩
        rw [Term.holey]
        congr 1
        funext j
        by_cases same : j = i
        · subst same
          simp
        · simp [Function.update_of_ne same]
    · rintro ⟨v, step, rfl⟩
      cases step with
      | here rule => exact .here (goes.rule_iff.mpr ⟨v, rule, rfl⟩)
      | @inside _ _ _ i w lets step =>
        have := Program.Step.inside (P := Q) (parts := fun j => (parts j).holey) (goes.through_iff.mpr lets) ((ih i).mpr ⟨w, step, rfl⟩)
        have after : (Function.update (fun j => (parts j).holey) i w.holey) = fun j => (Function.update parts i w j).holey := by
          funext j
          by_cases same : j = i
          · subst same
            simp
          · simp [Function.update_of_ne same]
        rw [after] at this
        exact this

section Node

variable {R} {c : C} {h : Lab c} {parts : Fin (ar c) → Term ar Lab} {i : Fin (ar c)}

/-- What a part gives to the bag, if its node lets steps through. -/
noncomputable abbrev bagOf (R : P.Reading) (h : Lab c) (parts : Fin (ar c) → Term ar Lab) (j : Fin (ar c)) : Multiset R.Entry :=
  (R.strip (parts j).holey (P.through c h j)).1

/-- What is left of a part then. -/
noncomputable abbrev restOf (R : P.Reading) (h : Lab c) (parts : Fin (ar c) → Term ar Lab) (j : Fin (ar c)) : Holey ar Lab :=
  (R.strip (parts j).holey (P.through c h j)).2

private theorem node_congr {x y : Fin (ar c) → Holey ar Lab} (same : ∀ j, x j = y j) :
    (Term.node c (some h) x : Holey ar Lab) = .node c (some h) y := by
  rw [funext same]

theorem view_node (notPlace : ¬ R.place c) (quiet : ¬ R.starts c h) :
    R.view (.node c h parts) = (∑ j, bagOf R h parts j, .node c (some h) (restOf R h parts)) := by
  rw [view, Term.holey, strip, ite_eq_right (fun both => notPlace both.2.1)]
  simp only [quiet, not_false_eq_true, true_and]

private theorem strip_open (lets : P.through c h i) (s : Holey ar Lab) : R.strip s (P.through c h i) = R.strip s True := by
  rw [eq_true lets]

theorem view_node_update (notPlace : ¬ R.place c) (quiet : ¬ R.starts c h) (lets : P.through c h i) (v : Term ar Lab) :
    R.view (.node c h (Function.update parts i v)) =
      ((R.view v).1 + ∑ j ∈ Finset.univ.erase i, bagOf R h parts j, .node c (some h) (Function.update (restOf R h parts) i (R.view v).2)) := by
  rw [view_node notPlace quiet, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  refine congrArg₂ Prod.mk ?_ (node_congr fun j => ?_)
  · refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j inside => ?_)
    · simp only [bagOf, Function.update_self, strip_open lets, view]
    · simp only [bagOf, Function.update_of_ne (Finset.ne_of_mem_erase inside)]
  · by_cases same : j = i
    · subst same
      simp only [restOf, Function.update_self, strip_open lets, view]
    · simp only [restOf, Function.update_of_ne same]

theorem strip_node_update (notPlace : ¬ R.place c) (quiet : ¬ R.starts c h) (lets : P.through c h i) (w : Holey ar Lab) :
    R.strip (.node c (some h) (Function.update (restOf R h parts) i w)) True =
      ((R.strip w True).1, .node c (some h) (Function.update (restOf R h parts) i (R.strip w True).2)) := by
  rw [strip, ite_eq_right (fun both => notPlace both.2.1)]
  simp only [quiet, not_false_eq_true, true_and]
  refine congrArg₂ Prod.mk ?_ (node_congr fun j => ?_)
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self, strip_open lets]
    rw [Finset.sum_eq_zero, add_zero]
    intro j inside
    rw [Function.update_of_ne (Finset.ne_of_mem_erase inside), restOf, strip_strip]
  · by_cases same : j = i
    · subst same
      simp only [Function.update_self, strip_open lets]
    · simp only [Function.update_of_ne same, restOf, strip_strip]

/-- A step of one part is a step of the whole. -/
theorem Step.up (goes : R.Goes Q) (notPlace : ¬ R.place c) (quiet : ¬ R.starts c h) (lets : P.through c h i)
    {Y : Multiset R.Entry × Holey ar Lab} (step : R.Step Q (R.view (parts i)) Y) :
    R.Step Q (R.view (.node c h parts))
      (Y.1 + ∑ j ∈ Finset.univ.erase i, bagOf R h parts j, .node c (some h) (Function.update (restOf R h parts) i Y.2)) := by
  have own : R.view (parts i) = (bagOf R h parts i, restOf R h parts i) := by rw [view, bagOf, restOf, strip_open lets]
  rw [own] at step
  rw [view_node notPlace quiet, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  generalize bagOf R h parts i = bag at step ⊢
  generalize ∑ j ∈ Finset.univ.erase i, bagOf R h parts j = others at step ⊢
  generalize same : restOf R h parts i = s at step
  cases step with
  | turn turns =>
    rw [← same, Function.update_eq_self]
    simp only [Multiset.cons_add]
    exact .turn turns
  | @step _ _ w step =>
    have up := Program.Step.inside (P := Q) (h := some h) (parts := restOf R h parts) (goes.through_iff.mpr lets) (same ▸ step)
    have := Step.step (R := R) (bag := bag + others) up
    rw [strip_node_update notPlace quiet lets] at this
    simpa only [add_right_comm] using this

end Node

/-- **A step of a term is a step of its bag and its rest.** -/
theorem step_view {R : P.Reading} (goes : R.Goes Q) {t u : Term ar Lab} (step : P.Step t u) : R.Step Q (R.view t) (R.view u) := by
  induction t generalizing u with
  | node c h parts ih =>
    by_cases fits : R.place c ∧ R.fits c fun i => (parts i).holey
    · cases step with
      | here rule =>
        obtain ⟨b, turns, rfl⟩ := (R.turns fits.1 fits.2).mp rule
        have view (a : Lab c) : R.view (.node c a parts) = (⟨c, R.look c fun i => (parts i).holey, a⟩ ::ₘ 0, .node c none fun i => (parts i).holey) := by
          rw [Reading.view, Term.holey, strip, ite_eq_left ⟨trivial, fits⟩, Multiset.cons_zero]
        rw [view, view]
        exact .turn turns
      | inside lets => exact absurd lets (R.shut fits.1 _ _)
    by_cases whole : (R.place c ∧ ¬ R.fits c fun i => (parts i).holey) ∨ (¬ R.place c ∧ R.starts c h)
    · have own : R.view (.node c h parts) = (0, (Term.node c h parts).holey) := by rw [view, Term.holey, strip_whole R whole]
      have := Step.step (R := R) (bag := 0) (goes.step_iff.mpr ⟨u, step, rfl⟩)
      rw [own, view]
      simpa only [zero_add] using this
    · have place : ¬ R.place c := fun place => fits ⟨place, by_contra fun bad => whole (.inl ⟨place, bad⟩)⟩
      have starts : ¬ R.starts c h := fun starts => whole (.inr ⟨place, starts⟩)
      cases step with
      | here rule => exact absurd rule (R.free place starts _ _)
      | @inside _ _ _ i v lets step =>
        rw [view_node_update place starts lets]
        exact Step.up goes place starts lets (ih i step)

/-- **A step of the bag and the rest is a step of the term**, whatever term they belong to. -/
theorem step_of_view {R : P.Reading} (goes : R.Goes Q) {t : Term ar Lab} {X : Multiset R.Entry × Holey ar Lab}
    (step : R.Step Q (R.view t) X) : ∃ u, P.Step t u ∧ X = R.view u := by
  induction t generalizing X with
  | node c h parts ih =>
    by_cases fits : R.place c ∧ R.fits c fun i => (parts i).holey
    · have view (a : Lab c) : R.view (.node c a parts) = ({⟨c, R.look c fun i => (parts i).holey, a⟩}, .node c none fun i => (parts i).holey) := by
        rw [Reading.view, Term.holey, strip, ite_eq_left ⟨trivial, fits⟩]
      rw [view] at step
      generalize bagIs : ({⟨c, R.look c fun i => (parts i).holey, h⟩} : Multiset R.Entry) = bag at step
      cases step with
      | @turn c' k a b rest _ turns =>
        obtain ⟨same, none⟩ := (Multiset.singleton_eq_cons_iff ..).mp bagIs
        obtain ⟨rfl, same⟩ := Sigma.mk.inj same
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq same)
        subst none
        exact ⟨.node _ b parts, .here ((R.turns fits.1 fits.2).mpr ⟨b, turns, rfl⟩), by rw [view, Multiset.cons_zero]⟩
      | step own =>
        cases own with
        | here rule => exact absurd rule goes.hole
        | inside lets => exact absurd lets goes.below
    by_cases whole : (R.place c ∧ ¬ R.fits c fun i => (parts i).holey) ∨ (¬ R.place c ∧ R.starts c h)
    · have own : R.view (.node c h parts) = (0, (Term.node c h parts).holey) := by rw [view, Term.holey, strip_whole R whole]
      rw [own] at step
      generalize bagIs : (0 : Multiset R.Entry) = bag at step
      cases step with
      | turn => exact absurd bagIs.symm (Multiset.cons_ne_zero)
      | step own =>
        obtain ⟨v, first, rfl⟩ := goes.step_iff.mp own
        exact ⟨v, first, by rw [← bagIs, zero_add]; rfl⟩
    · have place : ¬ R.place c := fun place => fits ⟨place, by_contra fun bad => whole (.inl ⟨place, bad⟩)⟩
      have starts : ¬ R.starts c h := fun starts => whole (.inr ⟨place, starts⟩)
      have lift {i : Fin (ar c)} (lets : P.through c h i) {Y : Multiset R.Entry × Holey ar Lab} (step : R.Step Q (R.view (parts i)) Y) :
          ∃ u, P.Step (.node c h parts) u ∧
            (Y.1 + ∑ j ∈ Finset.univ.erase i, bagOf R h parts j, Term.node c (some h) (Function.update (restOf R h parts) i Y.2)) = R.view u := by
        obtain ⟨v, first, rfl⟩ := ih i step
        exact ⟨_, .inside lets first, (view_node_update place starts lets v).symm⟩
      have own {i : Fin (ar c)} (lets : P.through c h i) : R.view (parts i) = (bagOf R h parts i, restOf R h parts i) := by
        rw [view, bagOf, restOf, strip_open lets]
      rw [view_node place starts] at step
      generalize bagIs : ∑ j, bagOf R h parts j = bag at step
      cases step with
      | @turn c' k a b rest _ turns =>
        have there : (⟨c', k, a⟩ : R.Entry) ∈ ∑ j, bagOf R h parts j := bagIs ▸ Multiset.mem_cons_self _ _
        obtain ⟨i, -, inside⟩ := Multiset.mem_sum.mp there
        obtain ⟨rest', split⟩ := Multiset.exists_cons_of_mem inside
        have lets : P.through c h i := by
          by_contra shut
          simp only [bagOf, eq_false shut, strip_false] at inside
          exact absurd inside (Multiset.notMem_zero _)
        obtain ⟨u, first, same⟩ := lift lets (Y := (⟨c', k, b⟩ ::ₘ rest', restOf R h parts i)) (by rw [own lets, split]; exact .turn turns)
        refine ⟨u, first, ?_⟩
        rw [← same, Function.update_eq_self]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), split, Multiset.cons_add, Multiset.cons_inj_right] at bagIs
        rw [← bagIs, Multiset.cons_add]
      | step whole =>
        cases whole with
        | here rule => exact absurd rule (goes.free place starts _ _)
        | @inside _ _ _ i w lets below =>
          have lets := goes.through_iff.mp lets
          obtain ⟨u, first, same⟩ := lift lets (Y := (bagOf R h parts i + (R.strip w True).1, (R.strip w True).2)) (by rw [own lets]; exact .step below)
          refine ⟨u, first, ?_⟩
          rw [← same, strip_node_update place starts lets, ← bagIs, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_right_comm]

/-- **The program for the bag does exactly what the program does to the term.** -/
theorem step_view_iff {R : P.Reading} (goes : R.Goes Q) {t : Term ar Lab} {X : Multiset R.Entry × Holey ar Lab} :
    R.Step Q (R.view t) X ↔ ∃ u, P.Step t u ∧ X = R.view u :=
  ⟨step_of_view goes, fun ⟨_, step, same⟩ => same ▸ step_view goes step⟩

/-- The same for runs, with the same number of steps. -/
theorem runs_view_iff {R : P.Reading} (goes : R.Goes Q) {n : ℕ} {t : Term ar Lab} {X : Multiset R.Entry × Holey ar Lab} :
    Runs (R.Step Q) n (R.view t) X ↔ ∃ u, Runs P.Step n t u ∧ X = R.view u := by
  constructor
  · intro run
    generalize same : R.view t = Y at run
    induction run generalizing t with
    | refl => exact ⟨t, .refl t, same.symm⟩
    | head first _ ih =>
      subst same
      obtain ⟨v, step, rfl⟩ := step_of_view goes first
      obtain ⟨u, run, same⟩ := ih rfl
      exact ⟨u, .head step run, same⟩
  · rintro ⟨u, run, rfl⟩
    induction run with
    | refl => exact .refl _
    | head first _ ih => exact .head (step_view goes first) ih

/-! ## Which terms look the same -/

variable {R}

/-- No constructor of the frame is a place, and no rule starts at one. -/
def Quiet (R : P.Reading) : Frame ar Lab → Prop
  | .part => True
  | .node c h below => ¬ R.place c ∧ ¬ R.starts c h ∧ ∀ i, Quiet R (below i)

variable (R) in
/-- Two places of one constructor, which the rules ask the same about, have changed their labels over. -/
inductive Swap : Term ar Lab → Term ar Lab → Prop
  | swap {s : Frame ar Lab} {f : s.Place → Term ar Lab} {p q : s.Place} {c : C} {a b : Lab c} {x y : Fin (ar c) → Term ar Lab} :
      R.Quiet s → P.Open s p → P.Open s q → p ≠ q → R.place c → (R.fits c fun i => (x i).holey) → (R.fits c fun i => (y i).holey) →
      (R.look c fun i => (x i).holey) = (R.look c fun i => (y i).holey) → f p = .node c a x → f q = .node c b y →
      Swap (s.fill f) (s.fill (Function.update (Function.update f p (.node c b x)) q (.node c a y)))

theorem strip_place {c : C} {parts : Fin (ar c) → Term ar Lab} (place : R.place c) (fits : R.fits c fun i => (parts i).holey) (h : Lab c) :
    R.strip (Term.node c h parts).holey True =
      ({⟨c, R.look c fun i => (parts i).holey, h⟩}, .node c none fun i => (parts i).holey) := by
  rw [Term.holey, strip, ite_eq_left ⟨trivial, place, fits⟩]

/-- What the parts of a quiet frame give to the bag. -/
theorem bag_fill : (s : Frame ar Lab) → R.Quiet s → (f : s.Place → Term ar Lab) → (free : Prop) →
    (R.strip (s.fill f).holey free).1 = ∑ p, (R.strip (f p).holey (free ∧ P.Open s p)).1
  | .part, _, f, free => by
      simp only [Frame.fill, Program.Open, and_true]
      exact (Finset.sum_singleton (fun p : Unit => (R.strip (f p).holey free).1) ()).symm
  | .node c h below, quiet, f, free => by
      rw [Frame.fill, Term.holey, strip, ite_eq_right (fun both => quiet.1 both.2.1)]
      simp only [bag_fill (below _) (quiet.2.2 _)]
      refine Eq.trans ?_ (Fintype.sum_sigma _).symm
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
      have same : ((free ∧ ¬ R.starts c h ∧ P.through c h i) ∧ P.Open (below i) p) = (free ∧ P.Open (.node c h below) ⟨i, p⟩) :=
        propext ⟨fun ⟨⟨a, _, b⟩, d⟩ => ⟨a, b, d⟩, fun ⟨a, b, d⟩ => ⟨⟨a, quiet.2.1, b⟩, d⟩⟩
      rw [same]

/-- What is left of a quiet frame depends on what is left of its parts. -/
theorem rest_fill : (s : Frame ar Lab) → R.Quiet s → {f g : s.Place → Term ar Lab} → (free : Prop) →
    (∀ p, (R.strip (f p).holey (free ∧ P.Open s p)).2 = (R.strip (g p).holey (free ∧ P.Open s p)).2) →
    (R.strip (s.fill f).holey free).2 = (R.strip (s.fill g).holey free).2
  | .part, _, f, g, free, same => by simpa only [Frame.fill, Program.Open, and_true] using same ()
  | .node c h below, quiet, f, g, free, same => by
      rw [Frame.fill, Frame.fill, Term.holey, Term.holey, strip, strip, ite_eq_right (fun both => quiet.1 both.2.1),
        ite_eq_right (fun both => quiet.1 both.2.1)]
      refine node_congr fun i => rest_fill (below i) (quiet.2.2 i) _ fun p => ?_
      have flag : ((free ∧ ¬ R.starts c h ∧ P.through c h i) ∧ P.Open (below i) p) = (free ∧ P.Open (.node c h below) ⟨i, p⟩) :=
        propext ⟨fun ⟨⟨a, _, b⟩, d⟩ => ⟨a, b, d⟩, fun ⟨a, b, d⟩ => ⟨⟨a, quiet.2.1, b⟩, d⟩⟩
      rw [flag]
      exact same ⟨i, p⟩

/-- Nothing of such an exchange can be seen. -/
theorem Swap.view {t u : Term ar Lab} (swap : R.Swap t u) : R.view t = R.view u := by
  classical
  obtain @⟨s, f, p, q, c, a, b, x, y, quiet, op, oq, ne, place, fx, fy, look, hp, hq⟩ := swap
  refine Prod.ext ?_ (rest_fill s quiet _ fun r => ?_)
  · rw [Reading.view, Reading.view, bag_fill s quiet, bag_fill s quiet,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ne.symm, Finset.mem_univ q⟩),
      ← Finset.add_sum_erase (Finset.univ : Finset s.Place) _ (Finset.mem_univ p),
      ← Finset.add_sum_erase (Finset.univ.erase p) (fun r => (R.strip (Function.update (Function.update f p _) q _ r).holey _).1)
        (Finset.mem_erase.mpr ⟨ne.symm, Finset.mem_univ q⟩), ← add_assoc, ← add_assoc]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun r inside => ?_)
    · simp only [op, oq, and_self, hp, hq, Function.update_self, Function.update_of_ne ne, strip_place place fx, strip_place place fy, look]
      exact add_comm _ _
    · obtain ⟨rq, rest⟩ := Finset.mem_erase.mp inside
      rw [Function.update_of_ne rq, Function.update_of_ne (Finset.ne_of_mem_erase rest)]
  · by_cases rq : r = q
    · subst rq
      simp only [oq, and_self, hq, Function.update_self, strip_place place fy]
    · by_cases rp : r = p
      · subst rp
        simp only [op, and_self, hp, Function.update_of_ne rq, Function.update_self, strip_place place fx]
      · rw [Function.update_of_ne rq, Function.update_of_ne rp]

/-- If the same is left of two terms, then they differ in the labels of places only. -/
theorem exists_common_frame : (t u : Term ar Lab) → (R.view t).2 = (R.view u).2 →
    ∃ (s : Frame ar Lab) (f g : s.Place → Term ar Lab), t = s.fill f ∧ u = s.fill g ∧ R.Quiet s ∧
      ∀ p, f p = g p ∨ P.Open s p ∧ ∃ (c : C) (a b : Lab c) (x : Fin (ar c) → Term ar Lab),
        (R.place c ∧ R.fits c fun i => (x i).holey) ∧ f p = .node c a x ∧ g p = .node c b x
  | .node c h parts, .node c' h' parts', same => by
      by_cases fits : R.place c ∧ R.fits c fun i => (parts i).holey
      · rw [view, strip_place fits.1 fits.2] at same
        by_cases fits' : R.place c' ∧ R.fits c' fun i => (parts' i).holey
        · rw [view, strip_place fits'.1 fits'.2] at same
          simp only [Term.node.injEq] at same
          obtain ⟨rfl, -, below⟩ := same
          have below : parts = parts' := funext fun i => Term.holey_injective (congrFun (eq_of_heq below) i)
          subst below
          exact ⟨.part, fun _ => .node c h parts, fun _ => .node c h' parts, rfl, rfl, trivial, fun _ => .inr ⟨trivial, c, h, h', parts, fits, rfl, rfl⟩⟩
        · rw [view, Term.holey, strip, ite_eq_right (fun both => fits' both.2)] at same
          simp only [Term.node.injEq] at same
          obtain ⟨rfl, labels, -⟩ := same
          exact absurd (eq_of_heq labels) (by simp)
      · have some : ∃ below, (R.view (.node c h parts)).2 = .node c (some h) below := by
          rw [view, Term.holey, strip, ite_eq_right (fun both => fits both.2)]
          exact ⟨_, rfl⟩
        obtain ⟨below, some⟩ := some
        have fits' : ¬ (R.place c' ∧ R.fits c' fun i => (parts' i).holey) := by
          intro fits'
          rw [some, view, strip_place fits'.1 fits'.2] at same
          simp only [Term.node.injEq] at same
          obtain ⟨rfl, labels, -⟩ := same
          exact absurd (eq_of_heq labels) (by simp)
        clear some below
        rw [view, view, Term.holey, Term.holey, strip, strip, ite_eq_right (fun both => fits both.2), ite_eq_right (fun both => fits' both.2)] at same
        simp only [true_and, Term.node.injEq] at same
        obtain ⟨rfl, labels, below⟩ := same
        obtain rfl : h = h' := Option.some.inj (eq_of_heq labels)
        have below := fun i => congrFun (eq_of_heq below) i
        by_cases whole : R.place c ∨ R.starts c h
        · have flags (i : Fin (ar c)) : (¬ R.starts c h ∧ P.through c h i) = False := by
            rcases whole with place | starts
            · exact eq_false fun ⟨_, lets⟩ => R.shut place _ _ lets
            · exact eq_false fun ⟨quiet, _⟩ => quiet starts
          simp only [flags, strip_false] at below
          have : parts = parts' := funext fun i => Term.holey_injective (below i)
          subst this
          exact ⟨.part, fun _ => .node c h parts, fun _ => .node c h parts, rfl, rfl, trivial, fun _ => .inl rfl⟩
        · have place : ¬ R.place c := fun place => whole (.inl place)
          have starts : ¬ R.starts c h := fun starts => whole (.inr starts)
          simp only [starts, not_false_eq_true, true_and] at below
          have each (i : Fin (ar c)) : ∃ (s : Frame ar Lab) (f g : s.Place → Term ar Lab), parts i = s.fill f ∧ parts' i = s.fill g ∧ R.Quiet s ∧
              ∀ p, f p = g p ∨ (P.through c h i ∧ P.Open s p) ∧
                ∃ (c : C) (a b : Lab c) (x : Fin (ar c) → Term ar Lab), (R.place c ∧ R.fits c fun i => (x i).holey) ∧ f p = .node c a x ∧ g p = .node c b x := by
            by_cases lets : P.through c h i
            · have := below i
              rw [eq_true lets] at this
              obtain ⟨s, f, g, ht, hu, quiet, all⟩ := exists_common_frame (parts i) (parts' i) this
              exact ⟨s, f, g, ht, hu, quiet, fun p => (all p).imp id fun ⟨opened, rest⟩ => ⟨⟨lets, opened⟩, rest⟩⟩
            · have := below i
              rw [eq_false lets, strip_false, strip_false] at this
              exact ⟨.part, fun _ => parts i, fun _ => parts' i, rfl, rfl, trivial, fun _ => .inl (Term.holey_injective this)⟩
          choose s f g ht hu quiet all using each
          refine ⟨.node c h s, fun p => f p.1 p.2, fun p => g p.1 p.2, ?_, ?_, ⟨place, starts, quiet⟩, fun p => all p.1 p.2⟩
          · rw [Frame.fill, funext ht]
          · rw [Frame.fill, funext hu]

/-- **Two terms look the same exactly if places that are alike have changed their labels over.** -/
theorem view_eq_iff {t u : Term ar Lab} : R.view t = R.view u ↔ ReflTransGen R.Swap t u := by
  classical
  constructor
  · intro same
    obtain ⟨s, f, g, rfl, rfl, quiet, all⟩ := exists_common_frame t u (congrArg Prod.snd same)
    replace same := congrArg Prod.fst same
    rw [view, view] at same
    generalize count : (Finset.univ.filter fun p => f p ≠ g p).card = n
    induction n using Nat.strong_induction_on generalizing f with
    | _ n ih =>
      by_cases equal : f = g
      · rw [equal]
      obtain ⟨p, differ⟩ := Function.ne_iff.mp equal
      obtain ⟨op, c, a, b, x, ⟨place, fx⟩, hp, gp⟩ := (all p).resolve_left differ
      have ab : a ≠ b := fun ab => differ (by rw [hp, gp, ab])
      let e : R.Entry := ⟨c, R.look c fun i => (x i).holey, b⟩
      -- somebody else has the label that is wanted here
      obtain ⟨q, qp, wrong, oq, y, fy, look, hq⟩ : ∃ q, q ≠ p ∧ f q ≠ g q ∧ P.Open s q ∧ ∃ y : Fin (ar c) → Term ar Lab,
          (R.fits c fun i => (y i).holey) ∧ (R.look c fun i => (x i).holey) = (R.look c fun i => (y i).holey) ∧ f q = .node c b y := by
        rw [bag_fill s quiet, bag_fill s quiet] at same
        replace same := congrArg (Multiset.count e) same
        rw [Multiset.count_sum', Multiset.count_sum'] at same
        have less : ∃ q ∈ Finset.univ, Multiset.count e (R.strip (g q).holey (True ∧ P.Open s q)).1 < Multiset.count e (R.strip (f q).holey (True ∧ P.Open s q)).1 := by
          by_contra none
          push Not at none
          have := Finset.sum_lt_sum none ⟨p, Finset.mem_univ p, ?_⟩
          · omega
          · have here : (True ∧ P.Open s p) = True := by simp [op]
            rw [here, hp, gp, strip_place place fx, strip_place place fx, Multiset.count_singleton_self, Multiset.count_singleton, ite_eq_right]
            · exact Nat.zero_lt_one
            · intro bad
              exact ab (Prod.mk.inj (eq_of_heq (Sigma.mk.inj bad).2)).2.symm
        obtain ⟨q, -, less⟩ := less
        have wrong : f q ≠ g q := fun same => by rw [same] at less; exact absurd less (Nat.lt_irrefl _)
        obtain ⟨oq, c', a', b', y, ⟨place', fy⟩, hq, gq⟩ := (all q).resolve_left wrong
        have here : (True ∧ P.Open s q) = True := by simp [oq]
        rw [here, hq, gq, strip_place place' fy, strip_place place' fy, Multiset.count_singleton, Multiset.count_singleton] at less
        have there : e = ⟨c', R.look c' fun i => (y i).holey, a'⟩ := by
          by_contra other
          rw [ite_eq_right other] at less
          exact absurd less (Nat.not_lt_zero _)
        obtain ⟨rfl, there⟩ := Sigma.mk.inj there
        obtain ⟨look, rfl⟩ := Prod.mk.inj (eq_of_heq there)
        refine ⟨q, ?_, wrong, oq, y, fy, look, hq⟩
        rintro rfl
        rw [hp] at hq
        simp only [Term.node.injEq, heq_eq_eq, true_and] at hq
        exact ab hq.1
      have swap := Swap.swap quiet op oq qp.symm place fx fy look hp hq
      refine .head swap (ih _ ?_ _ (fun r => ?_) ?_ rfl)
      · rw [← count]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun r inside => ?_, fun bad => ?_⟩)
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
          have inside := (Finset.mem_filter.mp inside).2
          by_cases rq : r = q
          · exact rq ▸ wrong
          by_cases rp : r = p
          · exact rp ▸ differ
          · rwa [Function.update_of_ne rq, Function.update_of_ne rp] at inside
        · have : p ∈ Finset.univ.filter fun p => f p ≠ g p := Finset.mem_filter.mpr ⟨Finset.mem_univ p, differ⟩
          rw [← bad] at this
          refine (Finset.mem_filter.mp this).2 ?_
          rw [Function.update_of_ne qp.symm, Function.update_self, gp]
      · by_cases rq : r = q
        · subst rq
          obtain ⟨_, c', a', b', z, place', hq', gq⟩ := (all r).resolve_left wrong
          rw [hq] at hq'
          simp only [Term.node.injEq] at hq'
          obtain ⟨rfl, -, parts⟩ := hq'
          obtain rfl := eq_of_heq parts
          exact .inr ⟨oq, c, a, b', y, ⟨place, fy⟩, Function.update_self .., gq⟩
        by_cases rp : r = p
        · subst rp
          exact .inl (by rw [Function.update_of_ne rq, Function.update_self, gp])
        · rw [Function.update_of_ne rq, Function.update_of_ne rp]
          exact all r
      · rw [← same]
        exact (congrArg Prod.fst swap.view).symm
  · intro swaps
    induction swaps with
    | refl => rfl
    | tail _ last ih => exact ih.trans last.view

/-- **Searching with the bag answers which goals can be reached up to an exchange**, and with how many steps. -/
theorem goal_reached_iff (goes : R.Goes Q) {n : ℕ} {t goal : Term ar Lab} :
    Runs (R.Step Q) n (R.view t) (R.view goal) ↔ ∃ u, Runs P.Step n t u ∧ ReflTransGen R.Swap u goal := by
  rw [runs_view_iff goes]
  exact exists_congr fun u => and_congr_right fun _ => ⟨fun same => view_eq_iff.mp same.symm, fun swaps => (view_eq_iff.mpr swaps).symm⟩

end Reading

end Program

end Mettapedia.GSLT.AlikePlaces
