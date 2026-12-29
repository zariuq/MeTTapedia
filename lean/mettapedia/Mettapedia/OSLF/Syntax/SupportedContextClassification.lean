module

public import Mettapedia.OSLF.Syntax.SupportedContextMaps
public import Mettapedia.OSLF.Syntax.CartesianContextModels

/-!
# Classification for an interpreted fragment of a binding signature

The carrier algebras for supported terms and homomorphisms are equivalent
to the existing category of product-preserving set-valued models. This
classifies the substitution theory of the fragment, before imposing any
extra equations, operational laws or capabilities.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.Syntactic.Pointwise

open CategoryTheory CategoryTheory.Limits

variable {S : Signature} {P : MorphismProperty (Ctxt S)} [P.IsMultiplicative]
  {D : Pointwise P} {F G : WideSubcategory P ⥤ Type} {A B : S.Srt → Type}
  {Γ : Ctx S} {s : S.Srt}

open Mettapedia.OSLF.CartesianContextModels

structure Realization (D : Pointwise P) where
  values : S.Srt → Type
  operations : Algebra D values

namespace Realization

def id (X : Realization D) : Hom X.operations X.operations :=
  ⟨fun _ v => v, fun _ _ => rfl⟩

def comp {X Y Z : Realization D}
    (f : Hom X.operations Y.operations) (g : Hom Y.operations Z.operations) :
    Hom X.operations Z.operations where
  app s x := g.app s (f.app s x)
  respects h v := (congrArg (g.app _) (f.respects h v)).trans (g.respects h _)

instance : Category (Realization D) where
  Hom X Y := Hom X.operations Y.operations
  id := id
  comp := comp
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

variable (D : Pointwise P)

def interpret : Realization D ⥤ (WideSubcategory P ⥤ Type) where
  obj X := X.operations.model
  map {X Y} f := X.operations.coordinates.transform Y.operations.coordinates f
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (interpret D).Full where
  map_surjective {X Y} f :=
    (X.operations.coordinates.maps Y.operations.coordinates).surjective f

instance : (interpret D).Faithful where
  map_injective {X Y} := (X.operations.coordinates.maps Y.operations.coordinates).injective

def semantics : Realization D ⥤ Models (WideSubcategory P) :=
  (ProductModel _).lift (interpret D) fun X => X.operations.preserves

instance : (semantics D).Full where
  map_surjective {X Y} f := by
    obtain ⟨g, hg⟩ := (interpret D).map_surjective (X := X) (Y := Y) f.hom
    exact ⟨g, (ProductModel _).ι.map_injective hg⟩

instance : (semantics D).Faithful where
  map_injective h := (interpret D).map_injective (congrArg (ProductModel _).ι.map h)

instance : (semantics D).EssSurj := by
  constructor
  intro F
  have keeps : PreservesFiniteProducts F.obj := F.property
  obtain ⟨L, ⟨iso⟩⟩ := (algebra_iff D F.obj).mp keeps
  exact ⟨⟨_, L⟩, ⟨ObjectProperty.isoMk _ iso.symm⟩⟩

instance : (semantics D).IsEquivalence where

noncomputable def classification : Realization D ≌ Models (WideSubcategory P) :=
  (semantics D).asEquivalence

end Realization

end Mettapedia.OSLF.Binding.Syntactic.Pointwise

