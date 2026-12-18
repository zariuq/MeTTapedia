module

public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.Retracts
public import Mettapedia.CategoryTheory.IndExtensionColimits

/-!
# Composition and full faithfulness of ind-extensions

Translating stages and then taking a realization yields the same functor,
up to natural isomorphism, as taking the ind-extension of the translation
and then realizing it. Full faithfulness is retained by the ind-extension:
eventual equalities are reflected at their witness stage, so a coherent
family of image maps can be pulled back one leg at a time.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.IndDiagram

open _root_.CategoryTheory _root_.CategoryTheory.Limits

noncomputable section

universe v u w z t

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{v} D]
  {E : Type z} [Category.{t} E] {X Y : IndDiagram C} (F : C ⥤ D)

/-- A representable is compact in the ind-category. This property is
relative to that category, and says nothing about the size of the stage
viewed in some other realization. -/
lemma yoneda_compact (x : C) : IsFinitelyPresentable.{v} (Ind.yoneda.obj x) :=
  isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr
    ⟨fun J _ _ => preservesFiltered x J⟩

/-- The compact objects are exactly the retracts of single stages from
any chosen presentation. -/
lemma compact_iff_retract (X : IndDiagram C) :
    IsFinitelyPresentable.{v} X.value ↔
      ∃ i, Nonempty (Retract X.value (Ind.yoneda.obj (X.F.obj i))) := by
  constructor
  · intro h
    obtain ⟨i, a, ha⟩ :=
      IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit (X.F ⋙ Ind.yoneda))
        (𝟙 X.value)
    exact ⟨i, ⟨⟨a, X.ι i, ha⟩⟩⟩
  · rintro ⟨i, ⟨r⟩⟩
    have := yoneda_compact (X.F.obj i)
    let := Cardinal.fact_isRegular_aleph0.{v}
    exact r.isCardinalPresentable Cardinal.aleph0

lemma mapHom_identity (f : X.value ⟶ Y.value) : mapHom (𝟭 C) f = f := by
  apply hom_ext (X := X)
  intro i
  obtain ⟨j, a, ha⟩ := exists_rep f i
  exact (ha.map (𝟭 C)).symm.trans ha

/-- Extending the identity functor. -/
def liftIdentity (C : Type u) [Category.{v} C] : lift (𝟭 C) ≅ 𝟭 (Ind C) :=
  NatIso.ofComponents presentationIso (by
    intro A B f
    change mapHom (𝟭 C) ((presentationIso A).hom ≫ f ≫ (presentationIso B).inv) ≫
      (presentationIso B).hom = (presentationIso A).hom ≫ f
    rw [mapHom_identity]
    simp)

section Composition

variable (G : D ⥤ E) (R : Realization G)

abbrev throughFunctor : Realization (F ⋙ G) := fun X => R (mapDiagram F X)

lemma descend_mapHom (f : X.value ⟶ Y.value) :
    descend G (R (mapDiagram F X)) (R (mapDiagram F Y)) (mapHom F f) =
      descend (F ⋙ G) (throughFunctor F G R X) (throughFunctor F G R Y) f := by
  apply (R (mapDiagram F X)).isColimit.hom_ext
  intro i
  obtain ⟨j, a, ha⟩ := exists_rep f i
  exact (ι_descend G _ _ (ha.map F)).trans
    (ι_descend (F ⋙ G) (throughFunctor F G R X) (throughFunctor F G R Y) ha).symm

/-- Extending then realizing agrees with translating before realization. -/
def liftExtend : lift F ⋙ extend G R ≅ extend (F ⋙ G) (throughFunctor F G R) :=
  NatIso.ofComponents (fun A => extendIso G R (mapDiagram F (ofInd A))) (by
    intro A B f
    let a := (presentationIso A).hom ≫ f ≫ (presentationIso B).inv
    exact (extendIso_naturality G R (mapHom F a)).trans
      (congrArg ((extendIso G R (mapDiagram F (ofInd A))).hom ≫ ·) (descend_mapHom F G R a)))

/-- The extension of a composite, with no restriction on the objects. -/
def liftComp {U : Type z} [Category.{v} U] (H : D ⥤ U) :
    lift F ⋙ lift H ≅ lift (F ⋙ H) :=
  liftExtend F (H ⋙ Ind.yoneda) (canonical _)

end Composition

section FullyFaithful

variable {F} (hF : F.FullyFaithful)

include hF in
lemma eventual_map_iff {x : C} {j k : Y.I} (a : x ⟶ Y.F.obj j) (b : x ⟶ Y.F.obj k) :
    (mapDiagram F Y).EventuallyEqual (F.map a) (F.map b) ↔ Y.EventuallyEqual a b := by
  constructor
  · rintro ⟨l, u, v, h⟩
    refine ⟨l, u, v, hF.map_injective ?_⟩
    rw [Functor.map_comp, Functor.map_comp]
    exact h
  · rintro ⟨l, u, v, h⟩
    refine ⟨l, u, v, ?_⟩
    have e := congrArg F.map h
    rw [Functor.map_comp, Functor.map_comp] at e
    exact e

include hF in
theorem mapHom_injective :
    Function.Injective (mapHom F (X := X) (Y := Y)) := by
  intro f g h
  apply hom_ext (X := X)
  intro i
  obtain ⟨j, a, ha⟩ := exists_rep f i
  obtain ⟨k, b, hb⟩ := exists_rep g i
  have he := ha.map F
  rw [h] at he
  exact ha.symm.trans ((hb.iff a).mpr
    ((eventual_map_iff hF a b).mp (((hb.map F).iff _).mp he)))

/-- Pull a family in the image back to the original stages. -/
def pullFamily (r : Family (mapDiagram F X) (mapDiagram F Y)) : Family X Y where
  stage := r.stage
  leg i := hF.preimage (r.leg i)
  commutes := by
    intro i j u
    apply (eventual_map_iff hF _ _).mp
    rw [Functor.map_comp, hF.map_preimage, hF.map_preimage]
    exact r.commutes u

def pullMap (f : (mapDiagram F X).value ⟶ (mapDiagram F Y).value) : X.value ⟶ Y.value :=
  (pullFamily hF (Family.ofHom f)).hom

@[simp]
lemma mapHom_pullMap (f : (mapDiagram F X).value ⟶ (mapDiagram F Y).value) :
    mapHom F (pullMap hF f) = f := by
  apply hom_ext (X := mapDiagram F X)
  intro i
  let r := Family.ofHom f
  have h := ((pullFamily hF r).rep i).map F
  change Represents (mapHom F (pullMap hF f)) i (r.stage i) (F.map (hF.preimage (r.leg i))) at h
  rw [hF.map_preimage] at h
  exact h.symm.trans (Family.ofHom_rep f i)

@[simp]
lemma pullMap_mapHom (f : X.value ⟶ Y.value) : pullMap hF (mapHom F f) = f :=
  mapHom_injective hF (mapHom_pullMap hF _)

def liftFullyFaithful : (lift F).FullyFaithful where
  preimage {A B} f :=
    (presentationIso A).inv ≫ pullMap hF (X := ofInd A) (Y := ofInd B) f ≫ (presentationIso B).hom
  map_preimage {A B} f := by
    change mapHom F ((presentationIso A).hom ≫
      ((presentationIso A).inv ≫ pullMap hF _ ≫ (presentationIso B).hom) ≫ (presentationIso B).inv) = f
    simp
    exact mapHom_pullMap hF (X := ofInd A) (Y := ofInd B) f
  preimage_map {A B} f := by
    change (presentationIso A).inv ≫
      pullMap hF (mapHom F ((presentationIso A).hom ≫ f ≫ (presentationIso B).inv)) ≫
        (presentationIso B).hom = f
    simp

end FullyFaithful

end

end Mettapedia.CategoryTheory.IndDiagram
