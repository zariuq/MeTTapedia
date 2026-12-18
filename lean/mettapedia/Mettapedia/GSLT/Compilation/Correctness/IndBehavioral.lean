module

public import Mettapedia.GSLT.Core.IndOperational
public import Mettapedia.GSLT.Compilation.Correctness.BehavioralSearch

/-!
# Behavioral observations and lifts

Every ind-morphism in the behavioral category acts on the filtered colimit
of strong bisimulation classes. This action need only preserve existing
identifications. If the arrows lift steps, each map on classes is injective
and the classes of the operational colimit are precisely this colimit of
classes. The comparison is natural on arbitrary ind-morphisms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents canonical extend ι_descend)
open IndexedOperational IndexedOperational.OperationalColimits Meredith.Bisimulation

universe u

/-- Pull a bisimulation back along a map that lifts steps. -/
theorem Ultrainfinite.StepCover.reflectsBisimilar {S T : GSLT.{u}} {f : S.Term → T.Term}
    (h : StepCover S T f) {x y : S.Term} (pair : T.Bisimilar (f x) (f y)) :
    S.Bisimilar x y := by
  obtain ⟨R, ⟨forth, back⟩, related⟩ := pair
  refine ⟨fun a b => R (f a) (f b), ⟨?_, ?_⟩, related⟩
  · intro a b hab a' step
    obtain ⟨z, edge, haz⟩ := forth hab (h.mapStep step)
    obtain ⟨b', ab', rfl⟩ := h.liftStep edge
    exact ⟨b', ab', haz⟩
  · intro a b hab b' step
    obtain ⟨z, edge, hzb⟩ := back hab (h.mapStep step)
    obtain ⟨a', aa', rfl⟩ := h.liftStep edge
    exact ⟨a', aa', hzb⟩

namespace Compilation.Correctness.BehavioralSearch

noncomputable section

/-- Bisimulation classes through the whole behavioral ind-category. -/
abbrev behaviors : Ind GSLT.{u} ⥤ Type u := extend classes (canonical _)

variable {X Y : IndDiagram GSLT.{u}}

def transportClasses (f : X.value ⟶ Y.value) :
    colimit (X.F ⋙ classes) ⟶ colimit (Y.F ⋙ classes) :=
  IndDiagram.descend classes (canonical _ X) (canonical _ Y) f

theorem transport_atStage {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (h : Represents f i j a) (x : (X.F.obj i).Term) :
    transportClasses f (atStage X.F i x) = atStage Y.F j (a.toFun x) :=
  ConcreteCategory.congr_hom (ι_descend classes (canonical _ X) (canonical _ Y) h)
    (toBisimClass _ x)

/-- Reindexing by a final functor leaves the behavioral test unchanged. -/
theorem reindex_iff (D : IndDiagram GSLT.{u}) {J : Type u}
    [SmallCategory J] [IsFiltered J] (p : J ⥤ D.I) [p.Final] (i j : J)
    (x : (D.F.obj (p.obj i)).Term) (y : (D.F.obj (p.obj j)).Term) :
    atStage (D.reindex p).F i x = atStage (D.reindex p).F j y ↔
      atStage D.F (p.obj i) x = atStage D.F (p.obj j) y := by
  let e := Functor.Final.colimitIso p (D.F ⋙ classes)
  have he (k : J) (z : (D.F.obj (p.obj k)).Term) :
      e.hom (atStage (D.reindex p).F k z) = atStage D.F (p.obj k) z :=
    ConcreteCategory.congr_hom (Functor.Final.ι_colimitIso_hom p (D.F ⋙ classes) k)
      (toBisimClass _ z)
  rw [← he i x, ← he j y]
  exact e.toEquiv.injective.eq_iff.symm

abbrev coveredClasses : CoveredTheory.{u} ⥤ Type u :=
  IndexedOperational.forget ⋙ classes

theorem classes_injective {S T : CoveredTheory.{u}} (f : S ⟶ T) :
    Function.Injective (coveredClasses.map f) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b h
  exact (bisimClass_eq_iff _ _ _).mpr
    (f.cover.reflectsBisimilar ((bisimClass_eq_iff _ _ _).mp h))

section Compare

variable {J : Type u} [SmallCategory J] [IsFiltered J] (D : J ⥤ CoveredTheory.{u})

/-- An element comes from a stage. Equality of elements of one stage
is reflected already there, by the covering map into the colimit. -/
def coveredClassColimit :
    IsColimit (coveredClasses.mapCocone (coveredCocone D)) := by
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro b
    refine Quotient.inductionOn b ?_
    intro x
    obtain ⟨i, a, rfl⟩ := term_from_stage (D ⋙ forgetCoverage) x
    exact ⟨i, toBisimClass _ a, rfl⟩
  · intro i x y h
    have same : x = y := classes_injective ((coveredCocone D).ι.app i) h
    exact ⟨i, 𝟙 _, congrArg _ same⟩

def comparison : colimit (D ⋙ coveredClasses) ≅
    BisimQuotient (theory (D ⋙ forgetCoverage)) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (coveredClassColimit D)

theorem comparison_inject (i : J) (x : (D.obj i).theory.Term) :
    (comparison D).hom (colimit.ι (D ⋙ coveredClasses) i (toBisimClass _ x)) =
      toBisimClass _ (inject (D ⋙ forgetCoverage) i x) :=
  ConcreteCategory.congr_hom
    ((colimit.isColimit _).comp_coconePointUniqueUpToIso_hom (coveredClassColimit D) i)
    (toBisimClass _ x)

end Compare

/-- Computing behavior after realization or realizing behavior classes
first gives the same result on arbitrary maps of covered ind-objects. -/
theorem comparison_natural {P Q : IndDiagram CoveredTheory.{u}} (f : P.value ⟶ Q.value) :
    transportClasses (IndDiagram.mapHom IndexedOperational.forget f) ≫ (comparison Q.F).hom =
      (comparison P.F).hom ≫
        coveredClasses.map (IndDiagram.descend (𝟭 _) (coveredRealization P) (coveredRealization Q) f) := by
  apply colimit.hom_ext (F := P.F ⋙ coveredClasses)
  intro i
  obtain ⟨j, a, ha⟩ := IndDiagram.exists_rep f i
  have h := ι_descend classes (canonical _ (IndDiagram.mapDiagram IndexedOperational.forget P))
    (canonical _ (IndDiagram.mapDiagram IndexedOperational.forget Q))
    (ha.map IndexedOperational.forget)
  have k := ι_descend (𝟭 _) (coveredRealization P) (coveredRealization Q) ha
  have hi : colimit.ι (P.F ⋙ coveredClasses) i ≫
      transportClasses (IndDiagram.mapHom IndexedOperational.forget f) =
        coveredClasses.map a ≫ colimit.ι (Q.F ⋙ coveredClasses) j := h
  have hj (D : IndDiagram CoveredTheory.{u}) (d : D.I) :
      colimit.ι (D.F ⋙ coveredClasses) d ≫ (comparison D.F).hom =
        coveredClasses.map ((coveredCocone D.F).ι.app d) :=
    (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom (coveredClassColimit D.F) d
  erw [← Category.assoc, hi, Category.assoc, hj, ← Category.assoc _ (comparison P.F).hom, hj,
    ← coveredClasses.map_comp, ← coveredClasses.map_comp]
  exact congrArg coveredClasses.map k.symm

end

end Compilation.Correctness.BehavioralSearch

end Mettapedia.GSLT
