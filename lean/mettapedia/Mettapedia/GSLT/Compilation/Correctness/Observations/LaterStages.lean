module

public import Mettapedia.GSLT.Core.OperationalColimitPoints
public import Mettapedia.GSLT.Compilation.Correctness.Observations.FamilyCoverage
public import Mettapedia.GSLT.Compilation.Correctness.Observations.RegionalBehavior
public import Mettapedia.GSLT.Compilation.Correctness.Families.WrittenQuestions
public import Mettapedia.GSLT.Compilation.Correctness.Families.ListedDisplays

/-!
# What a question about one point asks of the later stages

A path, an equation or a step that is found at a stage of a family is kept by the arrows. A question can also say that
nothing else happens, that two points are different, or that every step leads to a certain place. A later stage can
answer it in another way. The theorems below say exactly what has to hold at the later stages. They ask it of the points
of the question alone, and not of every point of every arrow.

* **All answers** (`answers_iff`). In the whole family a point has no other steps, or runs, than those of a given class
  exactly when no later stage has another one. A new step does no harm if a still later stage identifies its end with
  an old one.
* **Different points** (`distinct_iff`). They are different in the family exactly when no later stage identifies them.
* **Modal formulas** (`modal_at`). The sign of a formula decides which of the two it needs, and at which points.
  A formula without negation and without `□` needs neither (`possible_at`). For `□` the condition is also necessary
  (`boxes_iff`).
* **Behaviour** (`behaviour_at`). Two points of a region that no step leaves behave alike in the family exactly when
  they do so at their own stage, if no later stage gives a point of the region a new successor.
* **What can be checked** (`coveredAt_of_arrows`). No later stage adds a step if the steps are covered by each arrow
  that leaves a stage which can be reached.
* **A last stage.** If the legs of a cone agree and the leg of its tip is the empty path, the family is what the tip
  says (`tip_is_last`). Then the negative and the universal questions are asked there, and nothing more is asked of the
  arrows (`tests_at_tip`, `formulas_at_tip`, `behaviour_at_tip`). A written cone is of this kind if no arrow leaves its
  tip and comes back to it (`Problem.site_is_last`).

The stages can be read in several ways. A step can be one step of the definition, a run, or a path, and points can be
compared by the equations alone or also by the way in which they are written. A modal question does the latter. The
statements hold for each such reading that the arrows keep (`Family.dynamics`, `Family.displays`). Every accepted arrow
keeps paths and the ways to write a point (`Families.ListedDisplays`). So every accepted family keeps the truth of a
formula without negation and `□`, if `◇` is read as "some path leads to" (`Family.possible_by_paths`).
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.Observations.LaterStages

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open LocalModal
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.Control.ListedStageRoutes (listed)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (EquationPredicate)
open PresentedRoutes
open OperationalColimits (inject theory inclusion Test)

variable {J : Type} [SmallCategory J] [DecidableEq J] {P : PresentedRoutes.Presentation J}
  (D : J ⥤ OperationalTheory.{0}) (respects : P.Respects D) (free : P.Free) (support : P.Supported)

/-- The stages, with routes identified by the declared equations. -/
noncomputable abbrev whole := (P.diagram free support D respects).F

/-- The points and steps of the whole family. -/
noncomputable abbrev limit : GSLT := theory (whole D respects free support)

/-- A point of a stage as a point of the family. -/
noncomputable def place (i : J) : OperationalTranslation (D.obj i).theory (limit D respects free support) :=
  inclusion (whole D respects free support) (P.project.obj i)

variable {i : J}

/-- **No other answers.** What a point reaches in the family is in the class `Z` exactly when this is so at each later
stage. The equation with a member of `Z` may hold later still. -/
theorem answers_iff (test : Test) (x : (D.obj i).theory.Term) (Z : (D.obj i).theory.Term → Prop) :
    (∀ y, test.holds (limit D respects free support) ((place D respects free support i).mapTerm x) y →
      ∃ z, Z z ∧ (limit D respects free support).Equiv ((place D respects free support i).mapTerm z) y) ↔
    ∀ {j : J} (u : i ⟶ j) (y : (D.obj j).theory.Term), test.holds (D.obj j).theory ((D.map u).mapTerm x) y →
      ∃ z, Z z ∧ ∃ (k : J) (v : j ⟶ k),
        (D.obj k).theory.Equiv ((D.map v).mapTerm ((D.map u).mapTerm z)) ((D.map v).mapTerm y) := by
  let _ := P.filtered free support
  refine (OperationalColimits.answers_iff (whole D respects free support) (i := P.project.obj i) test x Z).trans ?_
  constructor
  · intro all j u y seen
    obtain ⟨z, inside, ⟨k⟩, v, same⟩ := all (P.project.map u) y seen
    obtain ⟨v, rfl⟩ := P.project.map_surjective (X := j) (Y := k) v
    exact ⟨z, inside, k, v, same⟩
  · rintro all ⟨j⟩ u y seen
    obtain ⟨u, rfl⟩ := P.project.map_surjective (X := i) (Y := j) u
    obtain ⟨z, inside, k, v, same⟩ := all u y seen
    exact ⟨z, inside, P.project.obj k, P.project.map v, same⟩

/-- **Nothing happens at a point** in the family exactly when nothing happens there at any later stage. -/
theorem nothing_iff (test : Test) (x : (D.obj i).theory.Term) :
    (∀ y, ¬ test.holds (limit D respects free support) ((place D respects free support i).mapTerm x) y) ↔
      ∀ {j : J} (u : i ⟶ j) (y : (D.obj j).theory.Term), ¬ test.holds (D.obj j).theory ((D.map u).mapTerm x) y := by
  have all := answers_iff D respects free support test x fun _ => False
  simp only [false_and, exists_false] at all
  exact all

/-- **Two points of a stage are different in the family** exactly when no later stage identifies them. -/
theorem distinct_iff (x y : (D.obj i).theory.Term) :
    ¬ (limit D respects free support).Equiv ((place D respects free support i).mapTerm x)
        ((place D respects free support i).mapTerm y) ↔
      ∀ {j : J} (u : i ⟶ j), ¬ (D.obj j).theory.Equiv ((D.map u).mapTerm x) ((D.map u).mapTerm y) := by
  let _ := P.filtered free support
  refine (OperationalColimits.distinct_iff (whole D respects free support) (i := P.project.obj i) x y).trans ?_
  constructor
  · exact fun all j u => all (P.project.map u)
  · rintro all ⟨j⟩ u
    obtain ⟨u, rfl⟩ := P.project.map_surjective (X := i) (Y := j) u
    exact all u

/-! ### Modal formulas -/

/-- Each step of a later stage from the image of `x` ends, up to equations that may come later still, at the image of a
step from `x`. -/
def CoveredAt (i : J) (x : (D.obj i).theory.Term) : Prop :=
  ∀ {j : J} (u : i ⟶ j) (y : (D.obj j).theory.Term), (D.obj j).theory.Step ((D.map u).mapTerm x) y →
    ∃ z, (D.obj i).theory.Step x z ∧ ∃ (k : J) (v : j ⟶ k),
      (D.obj k).theory.Equiv ((D.map v).mapTerm ((D.map u).mapTerm z)) ((D.map v).mapTerm y)

theorem covered_iff (x : (D.obj i).theory.Term) :
    CoversOutgoingAt (D.obj i).theory (limit D respects free support) (place D respects free support i).mapTerm x ↔
      CoveredAt D i x :=
  answers_iff D respects free support .contraction x ((D.obj i).theory.Step x)

/-- **It is enough to look at the arrows** that leave a stage which can be reached from `i`: each of them covers the
steps. If no arrow leaves `i`, nothing has to be covered. -/
theorem coveredAt_of_arrows (free : P.Free) (reached : J → Prop) (start : reached i)
    (next : ∀ {j k : J} (e : j ⟶ k), listed P.arrows e → reached j →
      reached k ∧ OperationalTranslation.CoversClasses (D.map e)) (x : (D.obj i).theory.Term) : CoveredAt D i x := by
  have along : ∀ {i j : J} (u : i ⟶ j), reached i → reached j ∧ ∀ (x : (D.obj i).theory.Term)
      (y : (D.obj j).theory.Term), (D.obj j).theory.Step ((D.map u).mapTerm x) y →
        ∃ z, (D.obj i).theory.Step x z ∧ (D.obj j).theory.Equiv ((D.map u).mapTerm z) y := by
    intro i j u
    induction free.generated u with
    | of e given => exact fun here => next e given here
    | id =>
      refine fun here => ⟨here, fun x y go => ⟨y, ?_, ?_⟩⟩
      · erw [D.map_id] at go
        exact go
      · erw [D.map_id]
        exact (D.obj _).theory.equations.iseqv.refl _
    | comp_of u v _ given ih =>
      intro here
      obtain ⟨middle, early⟩ := ih here
      obtain ⟨last, late⟩ := next v given middle
      refine ⟨last, fun x y go => ?_⟩
      erw [D.map_comp] at go
      obtain ⟨w, go, same⟩ := late _ y go
      obtain ⟨z, go, first⟩ := early x w go
      refine ⟨z, go, ?_⟩
      erw [D.map_comp]
      exact (D.obj _).theory.equations.iseqv.trans ((D.map v).mapEquiv first) same
  intro j u y go
  obtain ⟨z, step, same⟩ := (along u start).2 x y go
  exact ⟨z, step, j, 𝟙 j, (D.map (𝟙 j)).mapEquiv same⟩

/-- **A modal formula at a point of a stage.** With the sign `pos` its truth at the stage gives its truth in the family,
with the sign `neg` its falsity does. A negated point asks that the two points stay different, `□` and a negated `◇` ask
that no later stage adds a step. This is asked only of the points which the formula visits with that sign. -/
theorem modal_at {pol : Polarity} {φ : PointFormula (D.obj i).theory} {s : (D.obj i).theory.Term}
    (different : ∀ x t, NeedsEqRefl (D.obj i).theory φ pol s x t → ∀ {j : J} (u : i ⟶ j),
      (D.obj j).theory.Equiv ((D.map u).mapTerm x) ((D.map u).mapTerm t) → (D.obj i).theory.Equiv x t)
    (covered : ∀ x, NeedsOutCover (D.obj i).theory φ pol s x → CoveredAt D i x) :
    pol.implies (satPoint (D.obj i).theory φ s) (satPoint (limit D respects free support)
      (φ.map (place D respects free support i).mapTerm) ((place D respects free support i).mapTerm s)) := by
  refine transport_point ⟨fun _ _ _ => (place D respects free support i).mapEquiv, fun x t needs same => ?_,
    fun _ _ _ => (place D respects free support i).mapStep, fun x needs =>
      (covered_iff D respects free support x).mpr (covered x needs)⟩
  by_contra apart
  refine (distinct_iff D respects free support x t).mpr ?_ same
  exact fun u later => apart (different x t needs u later)

/-- A formula without negation and without `□` keeps its truth. Nothing is asked of the later stages. -/
theorem possible_at {φ : PointFormula (D.obj i).theory} (possible : φ.isExistentialPositive)
    {s : (D.obj i).theory.Term} (holds : satPoint (D.obj i).theory φ s) :
    satPoint (limit D respects free support) (φ.map (place D respects free support i).mapTerm)
      ((place D respects free support i).mapTerm s) :=
  modal_at D respects free support (pol := .pos)
    (fun x t needs => (isPositive_no_atomNeg _ (LocalFormula.isPositive_of_existentialPositive possible) s x t
      needs).elim)
    (fun x needs => (isExistentialPositive_no_outCover _ possible s x needs).elim) holds

/-- For `□` the condition is also necessary: if a later stage adds a step from `x`, some property holds after each step
of the stage and not after each step in the family. -/
theorem boxes_iff (x : (D.obj i).theory.Term) :
    (∀ V : EquationPredicate (limit D respects free support),
      (∀ y, (D.obj i).theory.Step x y → V ((place D respects free support i).mapTerm y)) →
        allNext V ((place D respects free support i).mapTerm x)) ↔ CoveredAt D i x :=
  (coversOutgoingAt_iff_allNext (D.obj i).theory (limit D respects free support)
    (place D respects free support i).mapTerm x).symm.trans (covered_iff D respects free support x)

/-! ### Behaviour -/

/-- **Two points of a region behave alike in the family exactly when they do so at their stage.** No step leaves the
region, and no later stage gives a point of it a new successor. The region can be infinite. -/
theorem behaviour_at (inside : (D.obj i).theory.Term → Prop)
    (closed : ∀ x, inside x → ∀ y, (D.obj i).theory.Step x y → ∃ z, inside z ∧ (D.obj i).theory.Equiv y z)
    (covered : ∀ x, inside x → CoveredAt D i x) {x y : (D.obj i).theory.Term} (hx : inside x) (hy : inside y) :
    (limit D respects free support).Bisimilar ((place D respects free support i).mapTerm x)
      ((place D respects free support i).mapTerm y) ↔ (D.obj i).theory.Bisimilar x y :=
  FamilyInterpretation.Frames.region_bisimilar (S := (D.obj i).theory) (T := limit D respects free support)
    (place D respects free support i).mapTerm inside (place D respects free support i).mapEquiv
    (fun x here => ⟨closed x here, fun _ => (place D respects free support i).mapStep,
      (covered_iff D respects free support x).mpr (covered x here)⟩) hx hy

/-! ### A last stage -/

/-- **The tip of a cone is the last stage** if the leg of the tip is the empty path up to the declared equations. -/
theorem tip_is_last {t : J} {legs : ∀ i, i ⟶ t} (cone : FamilyInterpretation.Positive.Family.Cone P legs)
    (still : P.project.map (legs t) = 𝟙 (P.project.obj t)) : Nonempty (IsTerminal (P.project.obj t)) := by
  refine ⟨IsTerminal.ofUniqueHom (fun X => P.project.map (legs X.as)) ?_⟩
  rintro ⟨i⟩ f
  obtain ⟨w, rfl⟩ := P.project.map_surjective (X := i) (Y := t) f
  have here := cone i t w
  rw [P.project.map_comp, still, Category.comp_id] at here
  exact here

variable {t : J} (last : IsTerminal (P.project.obj t))

include last in
/-- A step, a run, a conversion or an identity holds in the family exactly when it holds at the last stage. -/
theorem tests_at_tip (test : Test) (x y : (D.obj t).theory.Term) :
    test.holds (limit D respects free support) ((place D respects free support t).mapTerm x)
      ((place D respects free support t).mapTerm y) ↔ test.holds (D.obj t).theory x y :=
  OperationalColimits.tests_at_last (whole D respects free support) last test x y

include last in
/-- Every modal formula has the same answer in the family as at the last stage. -/
theorem formulas_at_tip {Atom : Type*} (V : Atom → EquationPredicate (limit D respects free support))
    (φ : HennessyMilner.Formula Atom Unit) (x : (D.obj t).theory.Term) :
    (logic V).sat φ ((place D respects free support t).mapTerm x) ↔
      (logic fun a => (place D respects free support t).equationMap.pullback (V a)).sat φ x :=
  OperationalColimits.formulas_at_last (whole D respects free support) last V φ x

include last in
/-- Two points behave alike in the family exactly when they do so at the last stage. -/
theorem behaviour_at_tip {Atom : Type*} (V : Atom → EquationPredicate (limit D respects free support))
    (x y : (D.obj t).theory.Term) :
    (observed V).Bisimilar ((place D respects free support t).mapTerm x)
        ((place D respects free support t).mapTerm y) ↔
      (observed fun a => (place D respects free support t).equationMap.pullback (V a)).Bisimilar x y :=
  OperationalColimits.behaviour_at_last (whole D respects free support) last V x y

end Mettapedia.GSLT.Compilation.Correctness.Observations.LaterStages

/-! ### The families of checked definitions -/

namespace Mettapedia.GSLT.FamilyInterpretation

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.GSLT.Compilation.Correctness.Observations
open Observations.LocalModal (satPoint PointFormula)
open Observations.ConservativeGrowth (DisplayPointRelated displayGraph)
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.Control.ListedStageRoutes (listed)
open PresentedRoutes IndCompiler IndCompiler.Contextual
open Program (Reading)
open Receiving (Plan KeepsDisplays)

namespace Positive

/-- The points and steps of a definition, where points are compared by the equations and by the way in which they are
written. -/
def shown {A : Program} (r : Reading A) : GSLT :=
  generated (fun x y => A.sourceGraph.Equiv x y ∨ DisplayPointRelated A x y) r.step

/-- With single steps this is the graph on which a modal question is asked. -/
theorem shown_one (A : Program) : shown (.one A) = displayGraph A := by
  have steps : (fun x y => ∃ a b, Relation.EqvGen (fun x y => A.sourceGraph.Equiv x y ∨ DisplayPointRelated A x y) x a ∧
      (Reading.one A).step a b ∧ Relation.EqvGen (fun x y => A.sourceGraph.Equiv x y ∨ DisplayPointRelated A x y) b y) =
      fun x y => ∃ a b, Relation.EqvGen (fun x y => A.sourceGraph.Equiv x y ∨ DisplayPointRelated A x y) x a ∧
        PathPremises.Edge A.view A.closed a b ∧
          Relation.EqvGen (fun x y => A.sourceGraph.Equiv x y ∨ DisplayPointRelated A x y) b y := by
    funext x y
    refine propext ⟨?_, ?_⟩
    · rintro ⟨a, b, first, ⟨c, d, before, go, after⟩, last⟩
      exact ⟨c, d, .trans _ _ _ first (.rel _ _ (.inl before)), go, .trans _ _ _ (.rel _ _ (.inl after)) last⟩
    · rintro ⟨a, b, first, go, last⟩
      exact ⟨a, b, first, ⟨a, b, .refl _, go, .refl _⟩, last⟩
  unfold shown displayGraph generated
  congr 1

namespace Family

variable {J : Type} [SmallCategory J] [DecidableEq J] {P : Presentation J} (F : Family P) (free : P.Free)
  {r : ∀ A : Program, Reading A} (keeps : F.Carries r)

include free in
/-- The arrows keep the ways to write a point, if each listed arrow does. -/
theorem displays_kept (written : ∀ {i j : J} (u : i ⟶ j), listed P.arrows u → KeepsDisplays (F.action u)) {i j : J}
    (u : i ⟶ j) {x y : (F.input i).program.State} (same : DisplayPointRelated (F.input i).program x y) :
    DisplayPointRelated (F.input j).program ((F.action u).state x) ((F.action u).state y) := by
  induction free.generated u with
  | of e given => exact (written e given).point same
  | id => rwa [F.state_unit, F.state_unit]
  | comp_of u v _ given ih => rw [F.state_comp, F.state_comp]; exact (written v given).point (ih same)

/-- **The stages with points compared as a modal question compares them.** -/
def displays (written : ∀ {i j : J} (u : i ⟶ j), listed P.arrows u → KeepsDisplays (F.action u)) :
    J ⥤ OperationalTheory where
  obj i := ⟨shown (r (F.input i).program)⟩
  map u := generatedMap (F.action u).state
    (fun _ _ same => same.imp (F.preserves free u).conversion (F.displays_kept free written u))
    (fun _ _ => (F.movement free keeps u).mapStep)
  map_id i := OperationalTranslation.ext (funext (F.state_unit i))
  map_comp u v := OperationalTranslation.ext (funext (F.state_comp u v))

theorem respects_displays (written : ∀ {i j : J} (u : i ⟶ j), listed P.arrows u → KeepsDisplays (F.action u)) :
    P.Respects (F.displays free keeps written) :=
  fun _ _ u v h => OperationalTranslation.ext (funext (F.state_agree u v h))

/-- **Every accepted family keeps the truth of a formula without negation and `□`**, if `◇` is read as "some path leads
to". -/
theorem possible_by_paths (support : P.Supported)
    (written : ∀ {i j : J} (u : i ⟶ j), listed P.arrows u → KeepsDisplays (F.action u)) {i : J}
    {φ : PointFormula ((F.displays free F.carries_paths written).obj i).theory} (possible : φ.isExistentialPositive)
    {s : (F.input i).program.State} (holds : satPoint ((F.displays free F.carries_paths written).obj i).theory φ s) :
    let place := LaterStages.place (F.displays free F.carries_paths written)
      (F.respects_displays free F.carries_paths written) free support i
    satPoint (LaterStages.limit (F.displays free F.carries_paths written)
      (F.respects_displays free F.carries_paths written) free support) (φ.map place.mapTerm) (place.mapTerm s) :=
  LaterStages.possible_at _ _ free support possible holds

end Family
end Positive

/-- **The tip of a written cone is the last stage** if no arrow leaves it and comes back to it. -/
theorem Problem.site_is_last {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {q : Inquiry}
    (p : Problem r lookup q) (still : ∀ u : p.site.val ⟶ p.site.val, u = 𝟙 _) :
    Nonempty (IsTerminal (p.plan.square.shape.index.project.obj p.site.val)) := by
  obtain ⟨legs, _, cone⟩ := p.plan.square.legs p.diagram.source.cone
  refine LaterStages.tip_is_last (P := p.plan.square.shape.index) (t := p.site.val) (legs := legs) cone ?_
  have empty : legs p.site.val = 𝟙 _ := still _
  rw [empty]
  exact p.plan.square.shape.index.project.map_id _

end Mettapedia.GSLT.FamilyInterpretation
