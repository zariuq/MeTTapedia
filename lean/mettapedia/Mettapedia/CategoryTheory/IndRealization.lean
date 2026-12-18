module

public import Mettapedia.CategoryTheory.IndExtension

/-!
# Natural transformations between realized ind-objects

A comparison of two stage functors acts on their chosen colimits.
The induced map commutes with every ind-morphism, even if the two
diagrams have different indexing categories. The target needs only
the indicated colimits.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.IndDiagram

open _root_.CategoryTheory _root_.CategoryTheory.Limits

noncomputable section

universe u v w z

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]
  {F G H : C ⥤ D}
  (R : Realization F) (S : Realization G) (T : Realization H)
  {X Y : IndDiagram C}

def realize (α : F ⟶ G) (X : IndDiagram C) : (R X).cocone.pt ⟶ (S X).cocone.pt :=
  (R X).isColimit.desc ((Cocone.precompose (Functor.whiskerLeft X.F α)).obj (S X).cocone)

@[reassoc]
theorem ι_realize (α : F ⟶ G) (X : IndDiagram C) (i : X.I) :
    (R X).cocone.ι.app i ≫ realize R S α X =
      α.app (X.F.obj i) ≫ (S X).cocone.ι.app i :=
  (R X).isColimit.fac _ i

theorem realize_id (X : IndDiagram C) :
    realize R R (𝟙 F) X = 𝟙 (R X).cocone.pt := by
  apply (R X).isColimit.hom_ext
  intro i
  rw [ι_realize,NatTrans.id_app,Category.id_comp,Category.comp_id]

theorem realize_comp (α : F ⟶ G) (β : G ⟶ H) (X : IndDiagram C) :
    realize R T (α ≫ β) X = realize R S α X ≫ realize S T β X := by
  apply (R X).isColimit.hom_ext
  intro i
  rw [ι_realize,NatTrans.comp_app,ι_realize_assoc,ι_realize,Category.assoc]

theorem realize_natural (α : F ⟶ G) (f : X.value ⟶ Y.value) :
    descend F (R X) (R Y) f ≫ realize R S α Y =
      realize R S α X ≫ descend G (S X) (S Y) f := by
  apply (R X).isColimit.hom_ext
  intro i
  obtain ⟨j,a,rep⟩ := exists_rep f i
  rw [ι_descend_assoc F (R X) (R Y) rep,ι_realize,ι_realize_assoc,
    ι_descend G (S X) (S Y) rep,α.naturality_assoc]

def realizeIso (e : F ≅ G) (X : IndDiagram C) : (R X).cocone.pt ≅ (S X).cocone.pt where
  hom := realize R S e.hom X
  inv := realize S R e.inv X
  hom_inv_id := by rw [← realize_comp R S R,e.hom_inv_id,realize_id]
  inv_hom_id := by rw [← realize_comp S R S,e.inv_hom_id,realize_id]

def extendNat (α : F ⟶ G) : extend F R ⟶ extend G S where
  app A := realize R S α (ofInd A)
  naturality {A B} f :=
    realize_natural R S α ((presentationIso A).hom ≫ f ≫ (presentationIso B).inv)

def extendNatIso (e : F ≅ G) : extend F R ≅ extend G S :=
  NatIso.ofComponents (fun A => realizeIso R S e (ofInd A))
    (fun f => (extendNat R S e.hom).naturality f)

#print axioms realize_natural
#print axioms extendNatIso

end

end Mettapedia.CategoryTheory.IndDiagram
