module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofFiniteImages

/-!
# Coreflection into diagrams of finite proof tables

Every map from a diagram of tables into the original proof families
factors uniquely through the selected occurrences. The factorization
is natural on both sides, including postcomposition with arbitrary
ind-morphisms. When the source has finite images, compilation induces
a bijection on its maps to each target.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Fragments

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (mapDiagram mapHom mapHom_comp mapHom_injective
  pullMap mapHom_pullMap)

noncomputable section

variable {X Y : IndDiagram Family} (D : Fragments X) (E : Fragments Y)
    (P Q : IndDiagram Table.Object)

def toFamily (f : P.value ⟶ D.diagram.value) :
    (mapDiagram Table.underlying P).value ⟶ X.value :=
  mapHom Table.underlying f ≫ D.project.hom

theorem toFamily_bijective : Function.Bijective (D.toFamily P) := by
  let _ := D.projection_mono
  let full : Table.underlying.FullyFaithful := fullyFaithfulInducedFunctor Table.Data.family
  constructor
  · intro f g same
    exact mapHom_injective full ((cancel_mono D.project.hom).mp same)
  · intro f
    obtain ⟨g,eq,_⟩ := D.universal P f
    refine ⟨pullMap full (X := P) (Y := D.diagram) g,?_⟩
    rw [toFamily,mapHom_pullMap]
    exact eq

def coreflection :
    (P.value ⟶ D.diagram.value) ≃ ((mapDiagram Table.underlying P).value ⟶ X.value) :=
  Equiv.ofBijective _ (D.toFamily_bijective P)

theorem precompose (f : P.value ⟶ Q.value) (g : Q.value ⟶ D.diagram.value) :
    D.coreflection P (f ≫ g) = mapHom Table.underlying f ≫ D.coreflection Q g := by
  change D.toFamily P (f ≫ g) = _ ≫ D.toFamily Q g
  rw [toFamily,toFamily,mapHom_comp,Category.assoc]

theorem postcompose (f : P.value ⟶ D.diagram.value) (g : X.value ⟶ Y.value) :
    E.coreflection P (f ≫ D.compile E g) = D.coreflection P f ≫ g := by
  change E.toFamily P _ = D.toFamily P _ ≫ g
  rw [toFamily,toFamily,mapHom_comp,Category.assoc,D.square,Category.assoc]

theorem compile_bijective (small : FiniteImages X) : Function.Bijective (D.compile E) := by
  let _ := D.iso_iff.mpr small
  constructor
  · intro f g eq
    exact (cancel_epi D.project.hom).mp
      ((D.square E f).symm.trans ((congrArg (E.toFamily D.diagram) eq).trans (D.square E g)))
  · intro g
    refine ⟨inv D.project.hom ≫ E.toFamily D.diagram g,?_⟩
    apply E.toFamily_bijective D.diagram |>.injective
    change IndDiagram.mapHom _ (D.compile E _) ≫ _ = _
    erw [D.square,IsIso.hom_inv_id_assoc]

theorem finite_stages (small : ∀ i, Finite (X.F.obj i).Original) : FiniteImages X :=
  fun i => by
    let _ := small i
    exact ⟨i,𝟙 _,Set.finite_range _⟩

theorem tables : FiniteImages (mapDiagram Table.underlying P) :=
  finite_stages fun i => finite_slots (P.F.obj i)

#print axioms coreflection
#print axioms precompose
#print axioms postcompose
#print axioms compile_bijective
#print axioms tables

end
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Fragments
