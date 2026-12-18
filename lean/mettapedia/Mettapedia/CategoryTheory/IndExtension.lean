module

public import Mettapedia.CategoryTheory.IndMorphisms

/-!
# Extending a functor along the embedding into ind-objects

Given a functor on stages, choose colimits of the translated presentations.
Each ind-morphism then acts on these colimits. The map is characterized on
every representative, independent of choices, and respects composition.
In particular, choosing the Yoneda embedding after translating stages gives
the induced functor between ind-categories.

Explicit colimit cocones let a concrete realization use its own carrier and
inclusions. Only filtered colimits of presentations in the image are needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.IndDiagram

open _root_.CategoryTheory _root_.CategoryTheory.Limits

noncomputable section

universe v u w z

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]
  {X Y Z : IndDiagram C} (F : C ⥤ D)

/-- Eventual equality of stage maps gives equality in any target cocone. -/
lemma EventuallyEqual.map {x : C} {j k : Y.I} {a : x ⟶ Y.F.obj j} {b : x ⟶ Y.F.obj k}
    (h : Y.EventuallyEqual a b) (t : Cocone (Y.F ⋙ F)) :
    F.map a ≫ t.ι.app j = F.map b ≫ t.ι.app k := by
  obtain ⟨l, u, v, huv⟩ := h
  have hu : F.map (Y.F.map u) ≫ t.ι.app l = t.ι.app j := t.w u
  have hv : F.map (Y.F.map v) ≫ t.ι.app l = t.ι.app k := t.w v
  rw [← hu, ← hv, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, huv]

/-- Pull a cocone back along a coherent family of stage maps. -/
def Family.pull (a : Family X Y) (t : Cocone (Y.F ⋙ F)) : Cocone (X.F ⋙ F) where
  pt := t.pt
  ι :=
    { app := fun i => F.map (a.leg i) ≫ t.ι.app (a.stage i)
      naturality := by
        intro i i' u
        have h := (a.commutes u).map F t
        simpa using! h }

variable (A : ColimitCocone (X.F ⋙ F)) (B : ColimitCocone (Y.F ⋙ F))
  (E : ColimitCocone (Z.F ⋙ F))

/-- The descended map between concrete colimits. -/
def descend (f : X.value ⟶ Y.value) : A.cocone.pt ⟶ B.cocone.pt :=
  A.isColimit.desc ((Family.ofHom f).pull F B.cocone)

/-- Any representative can be used to calculate the result. -/
@[reassoc]
lemma ι_descend {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (h : Represents f i j a) :
    A.cocone.ι.app i ≫ descend F A B f = F.map a ≫ B.cocone.ι.app j := by
  exact (A.isColimit.fac ((Family.ofHom f).pull F B.cocone) i).trans
    ((((Family.ofHom_rep f i).iff a).mp h).map F B.cocone).symm

@[simp]
lemma descend_id : descend F A A (𝟙 X.value) = 𝟙 A.cocone.pt := by
  apply A.isColimit.hom_ext
  intro i
  rw [ι_descend F A A (represents_id X i), F.map_id, Category.id_comp, Category.comp_id]

lemma descend_comp (f : X.value ⟶ Y.value) (g : Y.value ⟶ Z.value) :
    descend F A E (f ≫ g) = descend F A B f ≫ descend F B E g := by
  apply A.isColimit.hom_ext
  intro i
  obtain ⟨j, a, ha⟩ := exists_rep f i
  obtain ⟨k, b, hb⟩ := exists_rep g j
  rw [ι_descend F A E (ha.comp hb), ι_descend_assoc F A B ha, ι_descend F B E hb,
    Functor.map_comp_assoc]

def descendIso (e : X.value ≅ Y.value) : A.cocone.pt ≅ B.cocone.pt where
  hom := descend F A B e.hom
  inv := descend F B A e.inv
  hom_inv_id := by rw [← descend_comp, e.hom_inv_id, descend_id]
  inv_hom_id := by rw [← descend_comp, e.inv_hom_id, descend_id]

section Cofinal

variable (X) {J : Type v} [SmallCategory J] [IsFiltered J] (p : J ⥤ X.I)

abbrev reindex : IndDiagram C where
  I := J
  F := p ⋙ X.F

variable [p.Final]

def reindexIso : (X.reindex p).value ≅ X.value :=
  Functor.Final.colimitIso p (X.F ⋙ Ind.yoneda)

lemma reindex_rep (j : J) : Represents (X.reindexIso p).hom j (p.obj j) (𝟙 _) := by
  unfold Represents
  rw [Ind.yoneda.map_id, Category.id_comp]
  exact (Functor.Final.ι_colimitIso_hom p (X.F ⋙ Ind.yoneda) j).symm

/-- After cofinal reindexing the induced isomorphism sends an element
at `j` to that same element presented at `p.obj j`. -/
lemma reindex_ι (T : ColimitCocone ((X.reindex p).F ⋙ F)) (j : J) :
    T.cocone.ι.app j ≫ (descendIso F T A (X.reindexIso p)).hom =
      A.cocone.ι.app (p.obj j) := by
  change _ ≫ descend F T A _ = _
  rw [ι_descend F T A (X.reindex_rep p j), F.map_id, Category.id_comp]

end Cofinal

/-- A choice of the image colimit for every filtered diagram. -/
abbrev Realization := ∀ X : IndDiagram C, ColimitCocone (X.F ⋙ F)

variable (R : Realization F)

/-- Extend the functor on stages to the actual ind-category. -/
def extend : Ind C ⥤ D where
  obj A := (R (ofInd A)).cocone.pt
  map {A B} f := descend F (R (ofInd A)) (R (ofInd B))
    ((presentationIso A).hom ≫ f ≫ (presentationIso B).inv)
  map_id A := by simp
  map_comp {A B E} f g := by
    rw [← descend_comp]
    simp

/-- The extension takes the ind-object of *any* presentation to the
colimit of its translated stages. -/
def extendIso (X : IndDiagram C) : (extend F R).obj X.value ≅ (R X).cocone.pt :=
  descendIso F (R (ofInd X.value)) (R X) (presentationIso X.value)

lemma extendIso_naturality (f : X.value ⟶ Y.value) :
    (extend F R).map f ≫ (extendIso F R Y).hom =
      (extendIso F R X).hom ≫ descend F (R X) (R Y) f := by
  change descend F _ _ _ ≫ descend F _ _ _ = descend F _ _ _ ≫ descend F _ _ _
  rw [← descend_comp, ← descend_comp]
  simp

/-- The usual colimits give a realization whenever the target has filtered colimits. -/
def canonical [HasFilteredColimitsOfSize.{v,v} D] : Realization F :=
  fun X => ⟨colimit.cocone (X.F ⋙ F), colimit.isColimit _⟩

section Action

variable {E : Type w} [Category.{v} E] (G : C ⥤ E)

abbrev mapDiagram (X : IndDiagram C) : IndDiagram E where
  I := X.I
  F := X.F ⋙ G

/-- The action of a functor on the category of ind-objects. -/
def lift : Ind C ⥤ Ind E := extend (G ⋙ Ind.yoneda) (canonical _)

/-- Computing the lifted functor on any chosen presentation. -/
def liftIso (X : IndDiagram C) : (lift G).obj X.value ≅ (mapDiagram G X).value :=
  extendIso (G ⋙ Ind.yoneda) (canonical _) X

/-- The diagrammatic form of the action on maps. -/
def mapHom (f : X.value ⟶ Y.value) : (mapDiagram G X).value ⟶ (mapDiagram G Y).value :=
  descend (G ⋙ Ind.yoneda) (canonical _ X) (canonical _ Y) f

lemma Represents.map {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (h : Represents f i j a) :
    Represents (mapHom G f) i j (G.map a) :=
  (ι_descend (G ⋙ Ind.yoneda) (canonical _ X) (canonical _ Y) h).symm

lemma mapHom_id (X : IndDiagram C) : mapHom G (𝟙 X.value) = 𝟙 _ :=
  descend_id _ (canonical _ X)

lemma mapHom_comp (f : X.value ⟶ Y.value) (g : Y.value ⟶ Z.value) :
    mapHom G (f ≫ g) = mapHom G f ≫ mapHom G g :=
  descend_comp _ (canonical _ X) (canonical _ Y) (canonical _ Z) f g

lemma liftIso_naturality (f : X.value ⟶ Y.value) :
    (lift G).map f ≫ (liftIso G Y).hom =
      (liftIso G X).hom ≫ mapHom G f :=
  extendIso_naturality _ (canonical _) f

/-- Change a presentation by any isomorphism of its ind-object. -/
def mapHomIso (e : X.value ≅ Y.value) : (mapDiagram G X).value ≅ (mapDiagram G Y).value where
  hom := mapHom G e.hom
  inv := mapHom G e.inv
  hom_inv_id := by rw [← mapHom_comp, e.hom_inv_id, mapHom_id]
  inv_hom_id := by rw [← mapHom_comp, e.inv_hom_id, mapHom_id]

end Action

section Naturality

variable {E : Type w} [Category.{v} E] {G H L : C ⥤ E}

/-- Apply a transformation between stage functors to one presentation. -/
def mapNat (α : G ⟶ H) (X : IndDiagram C) :
    (mapDiagram G X).value ⟶ (mapDiagram H X).value :=
  (Ind.lim X.I).map (Functor.whiskerLeft X.F α)

lemma mapNat_rep (α : G ⟶ H) (X : IndDiagram C) (i : X.I) :
    Represents (mapNat α X) i i (α.app (X.F.obj i)) :=
  (colimit.ι_map (Functor.whiskerRight (Functor.whiskerLeft X.F α) Ind.yoneda) i).symm

lemma mapNat_naturality (α : G ⟶ H) (f : X.value ⟶ Y.value) :
    mapHom G f ≫ mapNat α Y = mapNat α X ≫ mapHom H f := by
  apply hom_ext (X := mapDiagram G X)
  intro i
  obtain ⟨j, a, ha⟩ := exists_rep f i
  exact ((ha.map G).comp (mapNat_rep α Y j)).symm.trans
    ((congrArg (fun t => Ind.yoneda.map t ≫ (mapDiagram H Y).ι j)
      (α.naturality a)).trans ((mapNat_rep α X i).comp (ha.map H)))

def liftNat (α : G ⟶ H) : lift G ⟶ lift H where
  app A := mapNat α (ofInd A)
  naturality {A B} f :=
    mapNat_naturality α ((presentationIso A).hom ≫ f ≫ (presentationIso B).inv)

lemma mapNat_id (G : C ⥤ E) (X : IndDiagram C) : mapNat (𝟙 G) X = 𝟙 _ := by
  apply hom_ext (X := mapDiagram G X)
  intro i
  exact (mapNat_rep (𝟙 G) X i).symm.trans (represents_id (mapDiagram G X) i)

lemma mapNat_comp (α : G ⟶ H) (β : H ⟶ L) (X : IndDiagram C) :
    mapNat (α ≫ β) X = mapNat α X ≫ mapNat β X := by
  apply hom_ext (X := mapDiagram G X)
  intro i
  exact (mapNat_rep (α ≫ β) X i).symm.trans ((mapNat_rep α X i).comp (mapNat_rep β X i))

/-- The extension is functorial also in the stage functor. -/
def liftFunctor : (C ⥤ E) ⥤ (Ind C ⥤ Ind E) where
  obj := lift
  map := liftNat
  map_id G := NatTrans.ext (funext fun A => mapNat_id G (ofInd A))
  map_comp α β := NatTrans.ext (funext fun A => mapNat_comp α β (ofInd A))

def mapNatIso (e : G ≅ H) (X : IndDiagram C) :
    (mapDiagram G X).value ≅ (mapDiagram H X).value where
  hom := mapNat e.hom X
  inv := mapNat e.inv X
  hom_inv_id := by rw [← mapNat_comp, e.hom_inv_id, mapNat_id]
  inv_hom_id := by rw [← mapNat_comp, e.inv_hom_id, mapNat_id]

end Naturality

end

end Mettapedia.CategoryTheory.IndDiagram
