module

public import Mettapedia.CategoryTheory.IndRelationActions

/-!
# Changing the representation of related evidence

A bijective encoding at each stage induces a bijection on supported
families of alternatives. It is enough to preserve and reflect the
relation on individual legs. Naturality holds for all ind-morphisms,
including those specified only up to later agreement.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.LaxRelFunctor

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory.IndDiagram (Represents)

universe u v

variable {C : Type u} [Category.{v} C]
variable {R S : LaxRelFunctor.{v} C}

structure Correspondence (R S : LaxRelFunctor.{v} C) where
  encode : ∀ i, R.obj i ≃ S.obj i
  matches_iff : ∀ {i j : C} (a : i ⟶ j) (p : R.obj i) (q : R.obj j),
    S.rel a (encode i p) (encode j q) ↔ R.rel a p q

namespace Correspondence

variable (E : Correspondence R S)

def symm : Correspondence S R where
  encode i := (E.encode i).symm
  matches_iff a p q := by
    rw [← E.matches_iff a,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

include E in
theorem strict (H : R.Strict) : S.Strict where
  normal i := by
    intro x y r
    have eq := H.normal _ _ _ ((E.symm.matches_iff _ _ _).mpr r)
    exact (E.encode i).symm.injective eq
  factor := by
    intro i j k a b x y r
    obtain ⟨p,rfl⟩ := (E.encode i).surjective x
    obtain ⟨q,rfl⟩ := (E.encode k).surjective y
    obtain ⟨t,l,m⟩ := H.factor a b p q ((E.matches_iff _ p q).mp r)
    exact ⟨E.encode j t,(E.matches_iff ..).mpr l,(E.matches_iff ..).mpr m⟩

theorem direct {i j : C} (a : i ⟶ j) (s : Set (R.obj i)) :
    E.encode j '' (R.direct a s) = S.direct a (E.encode i '' s) := by
  ext y
  obtain ⟨q,rfl⟩ := (E.encode j).surjective y
  constructor
  · rintro ⟨z,⟨p,h,r⟩,eq⟩
    cases (E.encode j).injective eq
    exact ⟨_,⟨p,h,rfl⟩,(E.matches_iff ..).mpr r⟩
  · rintro ⟨_,⟨p,h,rfl⟩,r⟩
    exact ⟨q,⟨p,h,(E.matches_iff ..).mp r⟩,rfl⟩

include E in
theorem serial {X : IndDiagram C} (s : R.Serial X) : S.Serial X := by
  intro i j u x
  obtain ⟨p,rfl⟩ := (E.encode _).surjective x
  obtain ⟨q,r⟩ := s u p
  exact ⟨_,(E.matches_iff ..).mpr r⟩

include E in
theorem absorbs {X : IndDiagram C} (h : R.Absorbs X) : S.Absorbs X := by
  intro i j u x y r
  obtain ⟨p,rfl⟩ := (E.encode _).surjective x
  obtain ⟨q,rfl⟩ := (E.encode _).surjective y
  obtain ⟨k,v,ok⟩ := h u p q ((E.matches_iff ..).mp r)
  refine ⟨k,v,?_⟩
  intro z a
  obtain ⟨t,rfl⟩ := (E.encode _).surjective z
  exact (E.matches_iff ..).mpr (ok t ((E.matches_iff ..).mp a))


open Presentation (Components Linked)

/-- The map on components is obtained directly by transporting linked
pairs. It needs no assumption of functional transition maps. -/
def forward (X : IndDiagram C) : Components R X → Components S X :=
  Quot.lift (fun t : Σ i : X.I, R.obj (X.F.obj i) => S.component X t.1 (E.encode _ t.2)) (by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨u,h⟩
    exact S.component_step u ((E.matches_iff _ _ _).mpr h))

theorem forward_component (X : IndDiagram C) (i : X.I) (x : R.obj (X.F.obj i)) :
    E.forward X (R.component X i x) = S.component X i (E.encode _ x) := rfl

theorem inverse_forward (X : IndDiagram C) (x : Components R X) :
    E.symm.forward X (E.forward X x) = x := by
  obtain ⟨i,t,rfl⟩ := R.exists_component x
  rw [forward_component,forward_component]
  exact congrArg (R.component X i) ((E.encode _).symm_apply_apply _)

def components (X : IndDiagram C) : Components R X ≃ Components S X where
  toFun := E.forward X
  invFun := E.symm.forward X
  left_inv := E.inverse_forward X
  right_inv := E.symm.inverse_forward X

theorem maps_tracks {X Y : IndDiagram C} {f : X.value ⟶ Y.value}
    {p : Components R X} {q : Components R Y} (h : R.Tracks f p q) :
    S.Tracks f (E.forward X p) (E.forward Y q) := by
  obtain ⟨i,j,a,x,y,ha,rfl,rfl,link⟩ := h
  exact ⟨i,j,a,_,_,ha,rfl,rfl,(E.matches_iff _ _ _).mpr link⟩

theorem tracks_iff {X Y : IndDiagram C} (f : X.value ⟶ Y.value)
    (p : Components R X) (q : Components R Y) :
    S.Tracks f (E.components X p) (E.components Y q) ↔ R.Tracks f p q := by
  refine ⟨fun h => ?_,E.maps_tracks⟩
  have r := E.symm.maps_tracks h
  change R.Tracks f (E.symm.forward X (E.forward X p)) (E.symm.forward Y (E.forward Y q)) at r
  rwa [E.inverse_forward,E.inverse_forward] at r

noncomputable section

variable (H : R.Strict) {X Y : IndDiagram C}

def cone (X : IndDiagram C) : Cocone (X.F ⋙ H.sets) where
  pt := (E.strict H).Outcomes X
  ι :=
    { app := fun i => TypeCat.ofHom fun t => (E.strict H).pack X i (E.encode _ '' t)
      naturality := by
        intro i j u
        apply ConcreteCategory.hom_ext
        intro t
        exact (congrArg ((E.strict H).pack X j) (E.direct (X.F.map u) t)).trans
          ((E.strict H).pack_step u _) }

def transfer (X : IndDiagram C) : H.Outcomes X → (E.strict H).Outcomes X :=
  colimit.desc (X.F ⋙ H.sets) (E.cone H X)

theorem transfer_pack (X : IndDiagram C) (i : X.I) (s : Set (R.obj (X.F.obj i))) :
    E.transfer H X (H.pack X i s) = (E.strict H).pack X i (E.encode _ '' s) :=
  ConcreteCategory.congr_hom (colimit.ι_desc (E.cone H X) i) s

theorem recover (X : IndDiagram C) (t : H.Outcomes X) :
    E.symm.transfer (E.strict H) X (E.transfer H X t) = t := by
  obtain ⟨i,s,rfl⟩ := H.exists_pack t
  rw [E.transfer_pack,E.symm.transfer_pack,Set.image_image]
  have eq : (fun x => E.symm.encode (X.F.obj i) (E.encode _ x)) = id :=
    funext fun _ => (E.encode _).symm_apply_apply _
  rw [eq,Set.image_id]

def equivalence (X : IndDiagram C) : H.Outcomes X ≃ (E.strict H).Outcomes X where
  toFun := E.transfer H X
  invFun := E.symm.transfer (E.strict H) X
  left_inv := E.recover H X
  right_inv := E.symm.recover (E.strict H) X

theorem natural (f : X.value ⟶ Y.value) (t : H.Outcomes X) :
    E.equivalence H Y (H.send f t) = (E.strict H).send f (E.equivalence H X t) := by
  change E.transfer _ _ _ = (E.strict H).send f (E.transfer _ _ _)
  obtain ⟨i,s,rfl⟩ := H.exists_pack t
  obtain ⟨j,a,ha⟩ := IndDiagram.exists_rep f i
  rw [H.send_pack ha,E.transfer_pack,E.transfer_pack,(E.strict H).send_pack ha,E.direct]

end
end Correspondence
end Mettapedia.CategoryTheory.LaxRelFunctor
