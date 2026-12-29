module

public import Mettapedia.GSLT.Core.IndModal
public import Mettapedia.GSLT.Core.OperationalColimitGraphs

/-!
# One point of a stage, seen from the limit

What happens at a point in the limit of a filtered diagram happens at some later stage. A statement about everything
that can happen there is therefore a statement about all later stages.

* `answers_iff`: all that a point reaches in the limit is in a given list, or class, exactly when this is so at each
  later stage. The equation that puts a new answer into the class may come later than the answer
  (`PointControls.late_equation`). So it is not necessary that each map of the diagram covers the steps.
* `nothing_iff`: nothing is reached from a point in the limit exactly when nothing is at any later stage.
* `distinct_iff`: two points of a stage are different in the limit exactly when no later stage identifies them
  (`PointControls.late_equal`).
* `atLast`: if each stage has exactly one route to a last stage, the limit is the last stage. Then all observations of
  the limit are made there, also the negative and the universal ones, and nothing is asked of the maps
  (`tests_at_last`, `formulas_at_last`, `behaviour_at_last`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational.OperationalColimits

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (EquationPredicate semanticBox)
open HennessyMilner (Formula)

universe u v

variable {J : Type u} [SmallCategory J] (D : J ⥤ OperationalTheory.{u})

section Filtered

variable [IsFiltered J] {i : J}

/-- **All that a point reaches in the limit is in the class `Z`** exactly when this holds at each later stage. The
equation with a member of `Z` may hold later still. -/
theorem reached_iff (R : StageRelation D)
    (forward : ∀ {j k : J} (v : j ⟶ k) {s t : (D.obj j).theory.Term},
      R j s t → R k ((D.map v).mapTerm s) ((D.map v).mapTerm t))
    (x : (D.obj i).theory.Term) (Z : (D.obj i).theory.Term → Prop) :
    (∀ y, HasStageRelation D R (inject D i x) y → ∃ z, Z z ∧ (theory D).Equiv (inject D i z) y) ↔
      ∀ {j : J} (u : i ⟶ j) (y : (D.obj j).theory.Term), R j ((D.map u).mapTerm x) y →
        ∃ z, Z z ∧ ∃ (k : J) (v : j ⟶ k),
          (D.obj k).theory.Equiv ((D.map v).mapTerm ((D.map u).mapTerm z)) ((D.map v).mapTerm y) := by
  constructor
  · intro all j u y seen
    obtain ⟨z, inside, same⟩ := all (inject D j y) ⟨j, _, y, (inject_along D u x).symm, rfl, seen⟩
    refine ⟨z, inside, ?_⟩
    rw [inject_along D u z] at same
    exact (stage_relation_same_route_iff D _ (fun {_ _} f {_ _} => (D.map f).mapEquiv) _ _).mp
      ((equivalent_iff_has_stage_equation D).mp same)
  · intro all y seen
    obtain ⟨j, u, y, there, rfl⟩ := stage_relation_from_inject D R forward x seen
    obtain ⟨z, inside, k, v, same⟩ := all u y there
    refine ⟨z, inside, ?_⟩
    rw [inject_along D u z, inject_along D v, inject_along D v y]
    exact (inclusion D k).mapEquiv same

/-- `reached_iff` for steps, runs, runs up to the equations, conversion and identity. -/
theorem answers_iff (test : Test) (x : (D.obj i).theory.Term) (Z : (D.obj i).theory.Term → Prop) :
    (∀ y, test.holds (theory D) (inject D i x) y → ∃ z, Z z ∧ (theory D).Equiv (inject D i z) y) ↔
      ∀ {j : J} (u : i ⟶ j) (y : (D.obj j).theory.Term), test.holds (D.obj j).theory ((D.map u).mapTerm x) y →
        ∃ z, Z z ∧ ∃ (k : J) (v : j ⟶ k),
          (D.obj k).theory.Equiv ((D.map v).mapTerm ((D.map u).mapTerm z)) ((D.map v).mapTerm y) :=
  (forall_congr' fun _ => imp_congr (test.local_iff D) Iff.rfl).trans
    (reached_iff D _ (fun {_ _} v {_ _} => test.carry (D.map v)) x Z)

/-- The same for what a point is reached from. -/
theorem sources_iff (test : Test) (x : (D.obj i).theory.Term) (Z : (D.obj i).theory.Term → Prop) :
    (∀ y, test.holds (theory D) y (inject D i x) → ∃ z, Z z ∧ (theory D).Equiv (inject D i z) y) ↔
      ∀ {j : J} (u : i ⟶ j) (y : (D.obj j).theory.Term), test.holds (D.obj j).theory y ((D.map u).mapTerm x) →
        ∃ z, Z z ∧ ∃ (k : J) (v : j ⟶ k),
          (D.obj k).theory.Equiv ((D.map v).mapTerm ((D.map u).mapTerm z)) ((D.map v).mapTerm y) := by
  refine Iff.trans (forall_congr' fun y => imp_congr ?_ Iff.rfl)
    (reached_iff D (fun j s t => test.holds (D.obj j).theory t s) (fun {_ _} v {_ _} => test.carry (D.map v)) x Z)
  refine (test.local_iff D).trans ⟨?_, ?_⟩
  · exact fun ⟨j, a, b, first, last, seen⟩ => ⟨j, b, a, last, first, seen⟩
  · exact fun ⟨j, a, b, first, last, seen⟩ => ⟨j, b, a, last, first, seen⟩

/-- **Nothing is reached from a point in the limit** exactly when nothing is reached from it at any later stage. -/
theorem nothing_iff (test : Test) (x : (D.obj i).theory.Term) :
    (∀ y, ¬ test.holds (theory D) (inject D i x) y) ↔
      ∀ {j : J} (u : i ⟶ j) (y : (D.obj j).theory.Term), ¬ test.holds (D.obj j).theory ((D.map u).mapTerm x) y := by
  have all := answers_iff D test x fun _ => False
  simp only [false_and, exists_false] at all
  exact all

/-- Two points of a stage are equal in the limit exactly when a later stage identifies them. -/
theorem equal_iff (x y : (D.obj i).theory.Term) :
    (theory D).Equiv (inject D i x) (inject D i y) ↔
      ∃ (j : J) (u : i ⟶ j), (D.obj j).theory.Equiv ((D.map u).mapTerm x) ((D.map u).mapTerm y) :=
  (equivalent_iff_has_stage_equation D).trans
    (stage_relation_same_route_iff D _ (fun {_ _} f {_ _} => (D.map f).mapEquiv) x y)

/-- **Two points of a stage are different in the limit** exactly when no later stage identifies them. -/
theorem distinct_iff (x y : (D.obj i).theory.Term) :
    ¬ (theory D).Equiv (inject D i x) (inject D i y) ↔
      ∀ {j : J} (u : i ⟶ j), ¬ (D.obj j).theory.Equiv ((D.map u).mapTerm x) ((D.map u).mapTerm y) := by
  rw [equal_iff]
  exact ⟨fun no j u same => no ⟨j, u, same⟩, fun no ⟨_, u, same⟩ => no u same⟩

end Filtered

/-! ### A last stage -/

section Last

variable {t : J} (last : IsTerminal t)

/-- **If each stage has exactly one route to a last stage, the limit is the last stage.** -/
noncomputable def atLast : D.obj t ≅ ⟨theory D⟩ :=
  @asIso _ _ _ _ ((cocone D).ι.app t) (IsColimit.isIso_ι_app_of_isTerminal (isColimit D) t last)

theorem atLast_term (x : (D.obj t).theory.Term) : (atLast D last).hom.mapTerm x = inject D t x := rfl

include last in
/-- A step, a run, a conversion or an identity holds in the limit exactly when it holds at the last stage. -/
theorem tests_at_last (test : Test) (x y : (D.obj t).theory.Term) :
    test.holds (theory D) (inject D t x) (inject D t y) ↔ test.holds (D.obj t).theory x y := by
  refine ⟨fun seen => ?_, test.carry (inclusion D t)⟩
  have back := test.carry (atLast D last).inv seen
  rw [← atLast_term D last x, ← atLast_term D last y, OperationalTheory.inverse, OperationalTheory.inverse] at back
  exact back

include last in
/-- A modal formula has the same answer in the limit as at the last stage. -/
theorem formulas_at_last {Atom : Type v} (V : Atom → EquationPredicate (theory D)) (φ : Formula Atom Unit)
    (x : (D.obj t).theory.Term) :
    (logic V).sat φ (inject D t x) ↔ (logic fun a => (inclusion D t).equationMap.pullback (V a)).sat φ x :=
  (OperationalTheory.modal (atLast D last)).toCoveredTranslation.formula_iff V φ x

include last in
/-- Two points behave alike in the limit exactly when they do so at the last stage. -/
theorem behaviour_at_last {Atom : Type v} (V : Atom → EquationPredicate (theory D)) (x y : (D.obj t).theory.Term) :
    (observed V).Bisimilar (inject D t x) (inject D t y) ↔
      (observed fun a => (inclusion D t).equationMap.pullback (V a)).Bisimilar x y :=
  (OperationalTheory.modal (atLast D last)).toCoveredTranslation.observed_iff V x y

end Last

/-! ### Controls -/

namespace PointControls

/-- One point with a result, and a second result that may be added. -/
inductive Point where
  | start
  | old
  | new
  deriving DecidableEq

/-- `new` can be reached if `extra` holds, and it equals `old` if `same` holds. -/
def stage (extra same : Prop) : OperationalTheory where
  theory :=
    { Term := Point
      equations :=
        { r x y := x = y ∨ (same ∧ x ≠ .start ∧ y ≠ .start)
          iseqv := by
            refine ⟨fun _ => .inl rfl, ?_, ?_⟩
            · rintro x y (rfl | ⟨yes, left, right⟩)
              · exact .inl rfl
              · exact .inr ⟨yes, right, left⟩
            · rintro x y z (rfl | ⟨yes, left, _⟩) (rfl | ⟨yes', left', right'⟩)
              · exact .inl rfl
              · exact .inr ⟨yes', left', right'⟩
              · exact .inr ⟨yes, left, by assumption⟩
              · exact .inr ⟨yes, left, right'⟩ }
      rewrites x y := x = .start ∧ y ≠ .start ∧ (y = .old ∨ extra ∨ same)
      rewrites_resp_left := by
        rintro x x' y (rfl | ⟨_, no, _⟩) ⟨rfl, rest⟩
        · exact ⟨y, ⟨rfl, rest⟩, .inl rfl⟩
        · exact (no rfl).elim
      rewrites_resp_right := by
        rintro x y y' ⟨rfl, rest⟩ (rfl | ⟨yes, _, no⟩)
        · exact ⟨rfl, rest⟩
        · exact ⟨rfl, no, .inr (.inr yes)⟩ }

/-- The result `new` comes at stage 1, and the equation `new = old` at stage `late`. -/
def twoResults (late : ℕ → Prop) (mono : ∀ {m n : ℕ}, m ≤ n → late m → late n) : ℕ ⥤ OperationalTheory where
  obj n := stage (1 ≤ n) (late n)
  map {m n} f :=
    { mapTerm := id
      mapEquiv := by
        rintro x y (rfl | ⟨yes, rest⟩)
        · exact .inl rfl
        · exact .inr ⟨mono (leOfHom f) yes, rest⟩
      mapStep := by
        rintro x y ⟨rfl, no, rest⟩
        exact ⟨rfl, no, rest.imp_right (Or.imp (fun h => h.trans (leOfHom f)) (mono (leOfHom f)))⟩ }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The first map does not cover the steps from `start`: at stage 1 the result `new` has no counterpart. At stage 2 it
equals `old`. So each step in the limit comes from the one step at stage 0. -/
theorem late_equation :
    let D := twoResults (2 ≤ ·) (fun le two => le_trans two le)
    ¬ (∀ y, (D.obj 1).theory.Step ((D.map (homOfLE (Nat.zero_le 1))).mapTerm Point.start) y →
      ∃ z, (D.obj 0).theory.Step Point.start z ∧ (D.obj 1).theory.Equiv z y) ∧
    ∀ y, (theory D).Step (inject D 0 Point.start) y →
      ∃ z, (D.obj 0).theory.Step Point.start z ∧ (theory D).Equiv (inject D 0 z) y := by
  intro D
  constructor
  · intro all
    obtain ⟨z, ⟨_, no, atZero⟩, same⟩ := all Point.new ⟨rfl, nofun, .inr (.inl le_rfl)⟩
    have first : z = Point.old := by
      rcases atZero with h | h | h
      · exact h
      · exact (Nat.not_succ_le_zero 0 h).elim
      · exact (Nat.not_succ_le_zero 1 h).elim
    subst first
    rcases same with h | ⟨h, _⟩
    · cases h
    · exact absurd h (by decide)
  · refine (answers_iff D .contraction (i := 0) Point.start ((D.obj 0).theory.Step Point.start)).mpr ?_
    intro j u y step
    obtain ⟨_, no, _⟩ := step
    refine ⟨Point.old, ⟨rfl, nofun, .inl rfl⟩, j + 2, homOfLE (Nat.le_add_right j 2), .inr ⟨?_, nofun, no⟩⟩
    exact Nat.le_add_left 2 j

/-- Two points that are different at stage 1 are equal in the limit, because stage 2 identifies them. -/
theorem late_equal :
    let D := twoResults (2 ≤ ·) (fun le two => le_trans two le)
    ¬ (D.obj 1).theory.Equiv Point.old Point.new ∧
      (theory D).Equiv (inject D 1 Point.old) (inject D 1 Point.new) := by
  intro D
  refine ⟨?_, (equal_iff D (i := 1) Point.old Point.new).mpr ⟨2, homOfLE (Nat.le_succ 1), .inr ⟨le_rfl, nofun, nofun⟩⟩⟩
  rintro (same | ⟨two, _⟩)
  · cases same
  · exact absurd two (by decide)

/-- Without the equation the result `new` is a step of the limit that stage 0 does not have. -/
theorem new_result :
    let D := twoResults (fun _ => False) (fun _ no => no)
    (theory D).Step (inject D 0 Point.start) (inject D 1 Point.new) ∧
    ∀ z, (D.obj 0).theory.Step Point.start z → ¬ (theory D).Equiv (inject D 0 z) (inject D 1 Point.new) := by
  intro D
  have move : (theory D).Step (inject D 1 Point.start) (inject D 1 Point.new) :=
    (inclusion D 1).mapStep ⟨rfl, nofun, .inr (.inl le_rfl)⟩
  constructor
  · rw [inject_along D (homOfLE (Nat.zero_le 1)) Point.start]
    exact move
  · rintro z ⟨_, _, atZero⟩ same
    have first : z = Point.old := by
      rcases atZero with h | h | h
      · exact h
      · exact (Nat.not_succ_le_zero 0 h).elim
      · exact h.elim
    subst first
    rw [inject_along D (homOfLE (Nat.zero_le 1)) Point.old] at same
    obtain ⟨j, u, equal⟩ := (equal_iff D (i := 1) Point.old Point.new).mp same
    rcases equal with h | ⟨h, _⟩
    · cases h
    · exact h

end PointControls

end Mettapedia.GSLT.IndexedOperational.OperationalColimits
