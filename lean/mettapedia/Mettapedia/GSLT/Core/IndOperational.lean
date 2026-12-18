module

public import Mettapedia.CategoryTheory.IndFunctoriality
public import Mettapedia.GSLT.Core.OperationalPathColimits
public import Mettapedia.GSLT.Core.CoveredExecutionPaths

/-!
# Realizing ind-objects of operational theories

The same construction acts on a step diagram, on a path diagram after
closure, and on a diagram admitting local lifts. A general ind-morphism
is evaluated at any representative of the source term. No global
synchronization of the two presentations is required.

For covered maps the colimit itself has the local lifting property.
Filteredness gathers a target step at a later stage, then the transition
map lifts that step back to the original stage. Consequently every path
leaving the image of an ind-morphism of covered theories lifts exactly,
including its full sequence of intermediate states.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Ultrainfinite.FilteredGrowth

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)

universe u v

variable {C : Type u} [Category.{v} C]

/-- Every filtered family gives a compact-stage presentation in the
ind-category, before choosing a concrete operational realization. -/
noncomputable def formal (D : IndDiagram C) : FilteredGrowth (D.F ⋙ Ind.yoneda) where
  cocone := colimit.cocone _
  isColimit := colimit.isColimit _
  stage_compact i := IndDiagram.yoneda_compact (D.F.obj i)

/-- A compact request and its image under any ind-morphism can be
witnessed simultaneously at a pair of finite stages. -/
theorem map_probe {D E : IndDiagram C} (f : D.value ⟶ E.value) {A : Ind C}
    [IsFinitelyPresentable.{v} A] (request : A ⟶ D.value) :
    ∃ (i : D.I) (j : E.I) (b : A ⟶ Ind.yoneda.obj (D.F.obj i))
      (a : D.F.obj i ⟶ E.F.obj j), b ≫ D.ι i = request ∧
        IndDiagram.Represents f i j a ∧ b ≫ Ind.yoneda.map a ≫ E.ι j = request ≫ f := by
  obtain ⟨i, b, hb⟩ := (formal D).compact_factor request
  obtain ⟨j, a, ha⟩ := IndDiagram.exists_rep f i
  refine ⟨i, j, b, a, hb, ha, ?_⟩
  have h : b ≫ D.ι i = request := hb
  rw [ha, ← Category.assoc, h]

end Mettapedia.GSLT.Ultrainfinite.FilteredGrowth

namespace Mettapedia.GSLT.IndexedOperational

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents extend ι_descend)
open Mettapedia.GSLT.Ultrainfinite (StepCover)

universe u w

namespace OperationalColimits

section Covered

variable {J : Type u} [SmallCategory J] [IsFiltered J] (D : J ⥤ CoveredTheory.{u})

/-- The inclusion from each stage lifts every step from an image state. -/
theorem injection_cover (i : J) :
    StepCover (D.obj i).theory (theory (D ⋙ forgetCoverage))
      (inject (D ⋙ forgetCoverage) i) where
  mapStep := (inclusion (D ⋙ forgetCoverage) i).mapStep
  liftStep := by
    intro x z step
    obtain ⟨j, f, y, h, rfl⟩ :=
      (reduction_from_stage_iff (D ⋙ forgetCoverage) x z).mp step
    obtain ⟨x', hx, same⟩ := (D.map f).cover.liftStep h
    exact ⟨x', hx, (inject_along (D ⋙ forgetCoverage) f x').trans
      (congrArg (inject (D ⋙ forgetCoverage) j) same)⟩

def coveredCocone : Cocone D where
  pt := ⟨theory (D ⋙ forgetCoverage)⟩
  ι :=
    { app := fun i =>
        { mapTerm := inject (D ⋙ forgetCoverage) i
          mapEquiv := (inclusion (D ⋙ forgetCoverage) i).mapEquiv
          cover := injection_cover D i }
      naturality := by
        intro i j f
        apply CoveredTranslation.ext
        funext x
        exact (inject_along (D ⋙ forgetCoverage) f x).symm }

/-- Descent into another covered cocone also lifts steps. A source
representative supplies the leg at which to use the target lift. -/
def coveredDesc (t : Cocone D) : (coveredCocone D).pt ⟶ t.pt where
  mapTerm := descendTerm (forgetCoverage.mapCocone t)
  mapEquiv := descend_equations (forgetCoverage.mapCocone t)
  cover :=
    { mapStep := descend_steps (forgetCoverage.mapCocone t)
      liftStep := by
        intro x z step
        obtain ⟨i, a, rfl⟩ := term_from_stage (D ⋙ forgetCoverage) x
        obtain ⟨b, ab, same⟩ := (t.ι.app i).cover.liftStep step
        exact ⟨inject (D ⋙ forgetCoverage) i b, (inclusion (D ⋙ forgetCoverage) i).mapStep ab,
          same⟩ }

def coveredIsColimit : IsColimit (coveredCocone D) where
  desc := coveredDesc D
  fac _ _ := CoveredTranslation.ext rfl
  uniq := by
    intro t f hf
    apply CoveredTranslation.ext
    funext x
    obtain ⟨i, a, rfl⟩ := term_from_stage (D ⋙ forgetCoverage) x
    exact congrArg (fun g : D.obj i ⟶ t.pt => g.mapTerm a) (hf i)

end Covered

noncomputable section

/-- A stage translation into operational theories extends by the explicit
carrier quotient and its induced, equation-saturated step. -/
abbrev realization {C : Type w} [Category.{u} C] (F : C ⥤ OperationalTheory.{u}) :
    IndDiagram.Realization F := fun X => colimitCocone (X.F ⋙ F)

abbrev steps : Ind OperationalTheory.{u} ⥤ OperationalTheory.{u} :=
  extend (𝟭 _) (realization _)

abbrev paths : Ind PathTheory.{u} ⥤ OperationalTheory.{u} :=
  extend PathTheory.closure (realization _)

abbrev coveredRealization : IndDiagram.Realization (𝟭 CoveredTheory.{u}) :=
  fun X => ⟨coveredCocone X.F, coveredIsColimit X.F⟩

abbrev covered : Ind CoveredTheory.{u} ⥤ CoveredTheory.{u} :=
  extend (𝟭 _) coveredRealization

/-- Forming path closure stage by stage reflects every ind-morphism
between the resulting systems, up to the path observation. -/
def closureFullyFaithful :
    (IndDiagram.lift (PathTheory.closure.{u})).FullyFaithful :=
  IndDiagram.liftFullyFaithful PathTheory.closureFullyFaithful

/-- Realizing paths and taking colimits of the stage closures give
naturally isomorphic operational theories. -/
def closureComparison : IndDiagram.lift PathTheory.closure ⋙ steps.{u} ≅ paths :=
  IndDiagram.liftExtend PathTheory.closure (𝟭 _) (realization _)

variable {C : Type w} [Category.{u} C] {X Y : IndDiagram C}
  (F : C ⥤ OperationalTheory.{u})

/-- The map of the ambient operational theories for arbitrary presentations. -/
def transport (f : X.value ⟶ Y.value) :
    OperationalTranslation (theory (X.F ⋙ F)) (theory (Y.F ⋙ F)) :=
  IndDiagram.descend F (realization F X) (realization F Y) f

theorem transport_inject {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (h : Represents f i j a)
    (x : (F.obj (X.F.obj i)).theory.Term) :
    (transport F f).mapTerm (inject (X.F ⋙ F) i x) =
      inject (Y.F ⋙ F) j ((F.map a).mapTerm x) :=
  congrArg (fun g : F.obj (X.F.obj i) ⟶ (cocone (Y.F ⋙ F)).pt => g.mapTerm x)
    (ι_descend F (realization F X) (realization F Y) h)

/-- An isomorphism of ind-objects gives inverse term maps in every
operational realization, including path closure. -/
theorem inverse_term (e : X.value ≅ Y.value) (x : Term (X.F ⋙ F)) :
    (transport F e.inv).mapTerm ((transport F e.hom).mapTerm x) = x :=
  congrArg (fun g : (cocone (X.F ⋙ F)).pt ⟶ (cocone (X.F ⋙ F)).pt => g.mapTerm x)
    (IndDiagram.descendIso F (realization F X) (realization F Y) e).hom_inv_id

theorem iso_cover (e : X.value ≅ Y.value) :
    StepCover (theory (X.F ⋙ F)) (theory (Y.F ⋙ F)) (transport F e.hom).mapTerm where
  mapStep := (transport F e.hom).mapStep
  liftStep := by
    intro x z h
    have back := (transport F e.inv).mapStep h
    erw [inverse_term F e x] at back
    exact ⟨_, back, inverse_term F e.symm z⟩

/-- Two represented endpoints have the same step test before and after
an arbitrary change of filtered presentation. -/
theorem step_iff_iso (e : X.value ≅ Y.value) (x y : Term (X.F ⋙ F)) :
    Reduction (X.F ⋙ F) x y ↔ Reduction (Y.F ⋙ F)
      ((transport F e.hom).mapTerm x) ((transport F e.hom).mapTerm y) := by
  refine ⟨fun h => (transport F e.hom).mapStep h, fun h => ?_⟩
  have back := (transport F e.inv).mapStep h
  rw [inverse_term, inverse_term] at back
  exact back

/-- Cofinal reindexing at arbitrary forward stages reflects the same
observation. With `PathTheory.closure` this is a path test. -/
theorem reindex_reduction (D : IndDiagram C) {J : Type u} [SmallCategory J] [IsFiltered J]
    (p : J ⥤ D.I) [p.Final] (i j : J)
    (x : (F.obj (D.F.obj (p.obj i))).theory.Term)
    (y : (F.obj (D.F.obj (p.obj j))).theory.Term) :
    Reduction ((D.reindex p).F ⋙ F)
      (inject _ i x) (inject _ j y) ↔
      Reduction (D.F ⋙ F) (inject _ (p.obj i) x) (inject _ (p.obj j) y) := by
  have along (k : J) (z : (F.obj (D.F.obj (p.obj k))).theory.Term) :
      (transport F (D.reindexIso p).hom).mapTerm (inject _ k z) =
        inject (D.F ⋙ F) (p.obj k) z := by
    have h := transport_inject F (D.reindex_rep p k) z
    erw [F.map_id] at h
    exact h
  rw [step_iff_iso F (D.reindexIso p), along i, along j]

section Exact

variable {P Q : IndDiagram CoveredTheory.{u}} (f : P.value ⟶ Q.value)

/-- Forgetting lifts after descent gives the same carrier map as descending
the underlying forward interpretations. -/
theorem forget_descend :
    forgetCoverage.map (IndDiagram.descend (𝟭 _) (coveredRealization P) (coveredRealization Q) f) =
      transport forgetCoverage f := by
  apply OperationalTranslation.ext
  funext x
  obtain ⟨i, a, rfl⟩ := term_from_stage (P.F ⋙ forgetCoverage) x
  obtain ⟨j, b, hb⟩ := IndDiagram.exists_rep f i
  exact (congrArg (fun g : P.F.obj i ⟶ (coveredCocone Q.F).pt => g.mapTerm a)
    (ι_descend (𝟭 _) (coveredRealization P) (coveredRealization Q) hb)).trans
      (transport_inject forgetCoverage hb a).symm

/-- The forward map obtained by forgetting lifts still has a lift for every step. -/
theorem transport_cover :
    StepCover (theory (P.F ⋙ forgetCoverage)) (theory (Q.F ⋙ forgetCoverage))
      (transport forgetCoverage f).mapTerm := by
  rw [← forget_descend]
  exact (IndDiagram.descend (𝟭 _) (coveredRealization P) (coveredRealization Q) f).cover

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

/-- The step and reachability modalities both pull back exactly along covered maps. -/
theorem modalities (predicate : EquationPredicate (theory (Q.F ⋙ forgetCoverage)))
    (x : Term (P.F ⋙ forgetCoverage)) :
    let m := (transport forgetCoverage f).equationMap
    (semanticDiamond _ (m.pullback predicate) x ↔ m.pullback (semanticDiamond _ predicate) x) ∧
    (semanticReach _ (m.pullback predicate) x ↔ m.pullback (semanticReach _ predicate) x) := by
  let g : CoveredTranslation (theory (P.F ⋙ forgetCoverage)) (theory (Q.F ⋙ forgetCoverage)) :=
    ⟨_, (transport forgetCoverage f).mapEquiv, transport_cover f⟩
  exact ⟨g.semanticDiamond_iff predicate x, g.semanticReach_iff predicate x⟩

theorem lift_execution {x : Term (P.F ⋙ forgetCoverage)} {z : Term (Q.F ⋙ forgetCoverage)}
    (path : ExecutionPath (theory (Q.F ⋙ forgetCoverage))
      ((transport forgetCoverage f).mapTerm x) z) :
    ∃ y, ∃ actual : ExecutionPath (theory (P.F ⋙ forgetCoverage)) x y,
      (transport forgetCoverage f).mapTerm y = z ∧
        HEq ((transport forgetCoverage f).mapRoute actual) path ∧ actual.length = path.length :=
  (transport_cover f).liftExecutionPath_exact (transport forgetCoverage f) path

end Exact

end

end OperationalColimits

end Mettapedia.GSLT.IndexedOperational
