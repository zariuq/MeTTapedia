module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedObservations

/-!
# Observations on filtered presentations of scoped languages

For one-step behavior the morphisms lift outgoing steps. Passing to
ind-objects preserves these lifts, so an arbitrary map acts exactly on
may, must and reachability observations with the pulled-back valuation.

Path-valued diagrams have a different observation. Their stage predicates
descend to the compiled ambient system precisely when they commute with
the stage action and respect the compiled conditional equations in context.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndObservations

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (mapDiagram mapHom Represents)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open IndexedOperational IndexedOperational.OperationalColimits
open Ultrainfinite (StepCover)
open ScopedObservations (steps compile readback)
open HennessyMilner (Formula)

/-- Authored languages with morphisms preserving equations and lifting
all outgoing primitive steps. -/
structure Language where
  data : IndExecution.Language

instance : Category Language where
  Hom A B := CoveredTranslation A.data.stage.source B.data.stage.source
  id A := CoveredTranslation.id A.data.stage.source
  comp := CoveredTranslation.comp
  id_comp _ := CoveredTranslation.ext rfl
  comp_id _ := CoveredTranslation.ext rfl
  assoc _ _ _ := CoveredTranslation.ext rfl

def source : Language ⥤ CoveredTheory where
  obj A := ⟨A.data.stage.source⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def program : Language ⥤ CoveredTheory where
  obj A := ⟨steps A.data⟩
  map {A B} f := ((readback A.data).toCoveredTranslation.comp f).comp
    (compile B.data).toCoveredTranslation
  map_id _ := CoveredTranslation.ext rfl
  map_comp _ _ := CoveredTranslation.ext rfl

def comparison : source ≅ program :=
  NatIso.ofComponents (fun A =>
    { hom := (compile A.data).toCoveredTranslation
      inv := (readback A.data).toCoveredTranslation
      hom_inv_id := CoveredTranslation.ext rfl
      inv_hom_id := CoveredTranslation.ext rfl })
    (fun _ => CoveredTranslation.ext rfl)

/-- The given path diagram may be upgraded to a diagram of primitive
observations when its term maps actually preserve and lift single steps. -/
abbrev ofDiagram {J : Type} [SmallCategory J] [IsFiltered J]
    (D : FilteredExecution.Diagram J) (select : J → Nat → Bool)
    (h : ∀ {i j : J} (f : i ⟶ j),
      StepCover (D.stage i).source (D.stage j).source (D.arrow f).mapTerm) :
    IndDiagram Language where
  I := J
  F :=
    { obj := fun i => ⟨⟨D.stage i, select i⟩⟩
      map := fun f => ⟨(D.arrow f).mapTerm, (D.arrow f).mapEquiv, h f⟩
      map_id := fun i => CoveredTranslation.ext (funext (D.identity i))
      map_comp := fun f g => CoveredTranslation.ext (funext (D.compose f g)) }

noncomputable section

/-- The comparison at an arbitrary ind-object, including behavior. -/
def comparisonInd : IndDiagram.lift source ⋙ covered ≅ IndDiagram.lift program ⋙ covered :=
  Functor.isoWhiskerRight (IndDiagram.liftFunctor.mapIso comparison) covered

variable {X Y : IndDiagram Language}

abbrev system (X : IndDiagram Language) := (mapDiagram program X).F ⋙ forgetCoverage

abbrev atStage (X : IndDiagram Language) (i : X.I) (x : Pattern) := inject (system X) i x

/-- The interpretation of the ind-morphism on the computed step systems. -/
def action (f : X.value ⟶ Y.value) :
    CoveredTranslation (theory (system X)) (theory (system Y)) :=
  IndDiagram.descend (𝟭 _) (coveredRealization (mapDiagram program X))
    (coveredRealization (mapDiagram program Y)) (mapHom program f)

theorem action_at {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (h : Represents f i j a) (x : Pattern) :
    (action f).mapTerm (atStage X i x) = atStage Y j (a.mapTerm x) :=
  congrArg (fun g : program.obj (X.F.obj i) ⟶ (coveredCocone (mapDiagram program Y).F).pt =>
    g.mapTerm x) (IndDiagram.ι_descend (𝟭 _) (coveredRealization (mapDiagram program X))
      (coveredRealization (mapDiagram program Y)) (h.map program))

/-- The primitive-step colimit preserves all three success observations.
The target can identify several source states, so the property is pulled
back along the term action. -/
theorem success (f : X.value ⟶ Y.value) (P : EquationPredicate (theory (system Y)))
    (x : Term (system X)) :
    let S := theory (system X)
    let T := theory (system Y)
    let m := action f
    let Q := m.toOperational.equationMap.pullback P
    (semanticDiamond S Q x ↔ semanticDiamond T P (m.mapTerm x)) ∧
    (semanticReach S Q x ↔ semanticReach T P (m.mapTerm x)) ∧
    (mustReach Q x ↔ mustReach P (m.mapTerm x)) :=
  ⟨(action f).semanticDiamond_iff P x, (action f).semanticReach_iff P x,
    (action f).mustReach_iff P x⟩

theorem formula_at {Atom : Type} {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (h : Represents f i j a)
    (V : Atom → EquationPredicate (theory (system Y))) (φ : Formula Atom Unit) (x : Pattern) :
    (logic V).sat φ (atStage Y j (a.mapTerm x)) ↔
      (logic ((action f).valuation V)).sat φ (atStage X i x) := by
  rw [← action_at h]
  exact (action f).formula_iff _ _ _

/-- Two states at a represented stage have exactly their original strong
bisimilarity even after translation into the receiving colimit. -/
theorem behavior_at {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (h : Represents f i j a) (x y : Pattern) :
    (theory (system Y)).Bisimilar (atStage Y j (a.mapTerm x)) (atStage Y j (a.mapTerm y)) ↔
      (X.F.obj i).data.stage.source.Bisimilar x y := by
  rw [← action_at h, ← action_at h, ← ScopedObservations.bisimilar_iff]
  have lift := (injection_cover (mapDiagram program X).F i).comp (action f).cover
  exact ⟨lift.reflectsBisimilar, lift.preservesBisimilar⟩

/-- A target execution of unbounded length lifts as one consistent
stream. This is stronger than separately lifting every finite prefix. -/
theorem infinite_execution (f : X.value ⟶ Y.value) (x : Term (system X))
    (path : Nat → Term (system Y)) (start : (action f).mapTerm x = path 0)
    (next : ∀ n, Reduction (system Y) (path n) (path (n + 1))) :
    ∃ run : Nat → Term (system X), run 0 = x ∧
      (∀ n, Reduction (system X) (run n) (run (n + 1))) ∧
      ∀ n, (action f).mapTerm (run n) = path n :=
  (action f).lift_stream x path start next

end

section Predicates

open IndExecution (identify identify_at programs runAt)

variable {J : Type} [SmallCategory J] [IsFiltered J]
    (D : FilteredExecution.Diagram J) (select : J → Nat → Bool) (P : J → Pattern → Prop)

theorem identify_inverse (i : J) (x : Pattern) :
    (identify D select).inv.mapTerm (runAt D select i x) = D.atStage i x := by
  rw [← identify_at]
  exact congrArg (fun f : (cocone D.system).pt ⟶ (cocone D.system).pt =>
    f.mapTerm (D.atStage i x)) (identify D select).hom_inv_id

/-- Compatibility at generators is necessary and sufficient on the
*compiled* quotient of a path-valued diagram. -/
theorem descends_iff :
    (∃! Q : EquationPredicate (theory (programs D select).F),
      ∀ i x, Q.val (runAt D select i x) ↔ P i x) ↔ StagePredicates.Coherent D P := by
  constructor
  · rintro ⟨Q, h, _⟩
    let V := (identify D select).hom.equationMap.pullback Q
    apply (StagePredicates.descends_iff D P).mp
    have same (i : J) (x : Pattern) : V.val (D.atStage i x) ↔ P i x := by
      change Q.val ((identify D select).hom.mapTerm (D.atStage i x)) ↔ P i x
      rw [identify_at]
      exact h i x
    refine ⟨V, same, ?_⟩
    intro W hw
    apply Subtype.ext
    funext z
    obtain ⟨i, x, rfl⟩ := term_from_stage D.system z
    exact propext ((hw i x).trans (same i x).symm)
  · intro coherent
    let V := StagePredicates.predicate D P coherent
    let Q := (identify D select).inv.equationMap.pullback V
    have same (i : J) (x : Pattern) : Q.val (runAt D select i x) ↔ P i x := by
      change V.val ((identify D select).inv.mapTerm (runAt D select i x)) ↔ P i x
      rw [identify_inverse]
      exact Iff.rfl
    refine ⟨Q, same, ?_⟩
    intro W hw
    apply Subtype.ext
    funext z
    obtain ⟨i, x, rfl⟩ := term_from_stage (programs D select).F z
    exact propext ((hw i x).trans (same i x).symm)

end Predicates

end Mettapedia.GSLT.Compilation.Correctness.IndObservations
