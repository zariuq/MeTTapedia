module

public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mettapedia.CategoryTheory.IndExtension

/-!
# The filtered-colimit law for the extension

A stage map into an ind-object classifies a leg of its realization. Any map
out of the realization is determined on these legs. In a filtered diagram
of ind-objects every such stage map already factors through the diagram,
and any two choices agree later. Thus the extension preserves filtered
colimits even when the objects at the intermediate stages are themselves
given by different filtered presentations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.IndDiagram

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite

noncomputable section

universe v u w z

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]
  (F : C ⥤ D) (R : Realization F) {A B : Ind C} {x y : C}

/-- Legs of the presentation of an ind-object. -/
def leg (A : Ind C) (i : (ofInd A).I) : Ind.yoneda.obj ((ofInd A).F.obj i) ⟶ A :=
  (ofInd A).ι i ≫ (presentationIso A).hom

@[reassoc (attr := simp)]
lemma leg_naturality (A : Ind C) {i j : (ofInd A).I} (a : i ⟶ j) :
    Ind.yoneda.map ((ofInd A).F.map a) ≫ leg A j = leg A i :=
  ι_naturality_assoc (ofInd A) a _

lemma factor_leg (t : Ind.yoneda.obj x ⟶ A) :
    ∃ (i : (ofInd A).I) (a : x ⟶ (ofInd A).F.obj i), Ind.yoneda.map a ≫ leg A i = t := by
  obtain ⟨i, a, ha⟩ := (ofInd A).factor (t ≫ (presentationIso A).inv)
  refine ⟨i, a, ?_⟩
  rw [leg, ← Category.assoc, ha, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The extension sends any map from a stage to a leg in the target. -/
def point (t : Ind.yoneda.obj x ⟶ A) : F.obj x ⟶ (extend F R).obj A :=
  F.map (factor_leg t).choose_spec.choose ≫
    (R (ofInd A)).cocone.ι.app (factor_leg t).choose

lemma point_eq {t : Ind.yoneda.obj x ⟶ A} {i : (ofInd A).I} {a : x ⟶ (ofInd A).F.obj i}
    (h : Ind.yoneda.map a ≫ leg A i = t) :
    point F R t = F.map a ≫ (R (ofInd A)).cocone.ι.app i := by
  have he := (factor_leg t).choose_spec.choose_spec.trans h.symm
  have he' := (cancel_mono (presentationIso A).hom).mp
    (show (Ind.yoneda.map (factor_leg t).choose_spec.choose ≫
        (ofInd A).ι (factor_leg t).choose) ≫ (presentationIso A).hom =
      (Ind.yoneda.map a ≫ (ofInd A).ι i) ≫ (presentationIso A).hom from
      by simpa [leg] using he)
  exact ((eq_iff _ _ _).mp he').map F (R (ofInd A)).cocone

@[simp]
lemma point_leg (A : Ind C) (i : (ofInd A).I) :
    point F R (leg A i) = (R (ofInd A)).cocone.ι.app i := by
  have h : Ind.yoneda.map (𝟙 _) ≫ leg A i = leg A i := by simp
  exact (point_eq F R h).trans (by simp; rfl)

@[reassoc (attr := simp)]
lemma map_point (a : y ⟶ x) (t : Ind.yoneda.obj x ⟶ A) :
    F.map a ≫ point F R t = point F R (Ind.yoneda.map a ≫ t) := by
  obtain ⟨i, b, rfl⟩ := factor_leg t
  have h : Ind.yoneda.map (a ≫ b) ≫ leg A i =
      Ind.yoneda.map a ≫ Ind.yoneda.map b ≫ leg A i := by simp
  exact (congrArg (F.map a ≫ ·) (point_eq F R (a := b) (i := i) rfl)).trans
    ((F.map_comp_assoc a b _).symm.trans (point_eq F R h).symm)

@[reassoc (attr := simp)]
lemma point_map (t : Ind.yoneda.obj x ⟶ A) (f : A ⟶ B) :
    point F R t ≫ (extend F R).map f = point F R (t ≫ f) := by
  obtain ⟨i, a, ha⟩ := factor_leg t
  obtain ⟨j, b, hb⟩ := exists_rep ((presentationIso A).hom ≫ f ≫ (presentationIso B).inv) i
  have h : Ind.yoneda.map (a ≫ b) ≫ leg B j = t ≫ f := by
    unfold Represents at hb
    rw [← ha, leg, leg, Functor.map_comp, Category.assoc, ← Category.assoc _ _ (presentationIso B).hom,
      hb]
    simp
  exact (congrArg (· ≫ (extend F R).map f) (point_eq F R ha)).trans
    ((Category.assoc _ _ _).trans ((congrArg (F.map a ≫ ·)
      (ι_descend F (R (ofInd A)) (R (ofInd B)) hb)).trans
        ((F.map_comp_assoc a b _).symm.trans (point_eq F R h).symm)))

lemma point_ext {W : D} {f g : (extend F R).obj A ⟶ W}
    (h : ∀ (x : C) (t : Ind.yoneda.obj x ⟶ A), point F R t ≫ f = point F R t ≫ g) :
    f = g := by
  apply (R (ofInd A)).isColimit.hom_ext
  intro i
  simpa only [point_leg] using! h _ (leg A i)

/-- A cocone assigning a leg to *every* map from a stage. -/
structure StageCocone (A : Ind C) (W : D) where
  app : ∀ {x : C}, (Ind.yoneda.obj x ⟶ A) → (F.obj x ⟶ W)
  naturality : ∀ {x y : C} (a : y ⟶ x) (t : Ind.yoneda.obj x ⟶ A),
    F.map a ≫ app t = app (Ind.yoneda.map a ≫ t)

namespace StageCocone

variable {F} {W : D} (s : StageCocone F A W)

def restrict : Cocone ((ofInd A).F ⋙ F) where
  pt := W
  ι :=
    { app := fun i => s.app (leg A i)
      naturality := by
        intro i j u
        simpa using! s.naturality ((ofInd A).F.map u) (leg A j) }

def desc : (extend F R).obj A ⟶ W := (R (ofInd A)).isColimit.desc s.restrict

@[reassoc]
lemma point_desc (t : Ind.yoneda.obj x ⟶ A) : point F R t ≫ s.desc R = s.app t := by
  obtain ⟨i, a, rfl⟩ := factor_leg t
  have h : (R (ofInd A)).cocone.ι.app i ≫ s.desc R = s.app (leg A i) :=
    (R (ofInd A)).isColimit.fac s.restrict i
  exact (congrArg (· ≫ s.desc R) (point_eq F R (i := i) (a := a) rfl)).trans
    ((Category.assoc _ _ _).trans ((congrArg (F.map a ≫ ·) h).trans (s.naturality a _)))

end StageCocone

def yonedaCocone (x : C) : StageCocone F (Ind.yoneda.obj x) (F.obj x) where
  app t := F.map (Ind.yoneda.preimage t)
  naturality a t := by
    rw [← F.map_comp]
    apply congrArg F.map
    apply Ind.yoneda.map_injective
    simp

/-- On a single stage the extended functor recovers the original functor. -/
def yonedaIso (x : C) : F.obj x ≅ (extend F R).obj (Ind.yoneda.obj x) where
  hom := point F R (𝟙 _)
  inv := (yonedaCocone F x).desc R
  hom_inv_id := by
    rw [StageCocone.point_desc]
    change F.map (Ind.yoneda.preimage (𝟙 _)) = _
    simp
  inv_hom_id := by
    apply point_ext F R
    intro y t
    rw [StageCocone.point_desc_assoc, Category.comp_id]
    change F.map (Ind.yoneda.preimage t) ≫ point F R (𝟙 _) = _
    simp

/-- Naturality on maps between stages. -/
def yonedaExtend : F ≅ Ind.yoneda ⋙ extend F R :=
  NatIso.ofComponents (yonedaIso F R) (by
    intro x y a
    change F.map a ≫ point F R (𝟙 _) = point F R (𝟙 _) ≫ (extend F R).map (Ind.yoneda.map a)
    simp)

section Filtered

variable {J : Type v} [SmallCategory J] [IsFiltered J]
  {K : J ⥤ Ind C} {c : Cocone K} (hc : IsColimit c)
  (s : Cocone (K ⋙ extend F R))

include hc in
lemma factor_ι (t : Ind.yoneda.obj x ⟶ c.pt) :
    ∃ (j : J) (a : Ind.yoneda.obj x ⟶ K.obj j), a ≫ c.ι.app j = t := by
  let := preservesFiltered x J
  exact Types.jointly_surjective _
    (isColimitOfPreserves (coyoneda.obj (op (Ind.yoneda.obj x))) hc) t

include hc in
lemma ι_eq_iff {i j : J} (a : Ind.yoneda.obj x ⟶ K.obj i) (b : Ind.yoneda.obj x ⟶ K.obj j) :
    a ≫ c.ι.app i = b ≫ c.ι.app j ↔
      ∃ (k : J) (u : i ⟶ k) (v : j ⟶ k), a ≫ K.map u = b ≫ K.map v := by
  let := preservesFiltered x J
  exact Types.FilteredColimit.isColimit_eq_iff _
    (isColimitOfPreserves (coyoneda.obj (op (Ind.yoneda.obj x))) hc)
    (i := i) (j := j) (xi := a) (xj := b)

def through (t : Ind.yoneda.obj x ⟶ c.pt) : F.obj x ⟶ s.pt :=
  point F R (factor_ι hc t).choose_spec.choose ≫ s.ι.app (factor_ι hc t).choose

private lemma through_ι {j : J} (b : Ind.yoneda.obj x ⟶ K.obj j) :
    through F R hc s (b ≫ c.ι.app j) = point F R b ≫ s.ι.app j := by
  let t := b ≫ c.ι.app j
  let i := (factor_ι hc t).choose
  let a := (factor_ι hc t).choose_spec.choose
  obtain ⟨k, u, v, huv⟩ := (ι_eq_iff hc a b).mp (factor_ι hc t).choose_spec.choose_spec
  have hu : (extend F R).map (K.map u) ≫ s.ι.app k = s.ι.app i := s.w u
  have hv : (extend F R).map (K.map v) ≫ s.ι.app k = s.ι.app j := s.w v
  change point F R a ≫ s.ι.app i = _
  rw [← hu, ← hv, point_map_assoc, point_map_assoc, huv]

/-- Pull a cocone on the translated diagram back to all stage maps. -/
def factorCocone : StageCocone F c.pt s.pt where
  app t := through F R hc s t
  naturality a t := by
    obtain ⟨i, b, rfl⟩ := factor_ι hc t
    rw [through_ι, map_point_assoc, ← Category.assoc, through_ι]

/-- The extension preserves colimits over arbitrary small filtered shapes. -/
def extensionColimit : IsColimit ((extend F R).mapCocone c) where
  desc s := (factorCocone F R hc s).desc R
  fac s i := by
    apply point_ext F R (A := K.obj i)
    intro x a
    change point F R a ≫ (extend F R).map (c.ι.app i) ≫ _ = _
    rw [point_map_assoc, StageCocone.point_desc]
    exact through_ι F R hc s a
  uniq s m hm := by
    apply point_ext F R (A := c.pt)
    intro x t
    obtain ⟨i, a, rfl⟩ := factor_ι hc t
    have h : (extend F R).map (c.ι.app i) ≫ m = s.ι.app i := hm i
    rw [StageCocone.point_desc, ← point_map, Category.assoc, h]
    exact (through_ι F R hc s a).symm

end Filtered

instance preservesFilteredColimits :
    PreservesFilteredColimitsOfSize.{v,v} (extend F R) where
  preserves_filtered_colimits _ _ _ := ⟨⟨fun hc => ⟨extensionColimit F R hc⟩⟩⟩

instance lift_preservesFilteredColimits {E : Type w} [Category.{v} E] (G : C ⥤ E) :
    PreservesFilteredColimitsOfSize.{v,v} (lift G) :=
  preservesFilteredColimits _ _

section Universal

open _root_.CategoryTheory.Functor

/-- All stage maps into one ind-object index the canonical cocone of a
pointwise left Kan extension. -/
def asStageCocone (A : Ind C) (s : Cocone (CostructuredArrow.proj Ind.yoneda A ⋙ F)) :
    StageCocone F A s.pt where
  app t := s.ι.app (CostructuredArrow.mk t)
  naturality a t :=
    s.w (CostructuredArrow.homMk (f' := CostructuredArrow.mk t)
      (f := CostructuredArrow.mk (Ind.yoneda.map a ≫ t)) a rfl)

/-- The colimit over any chosen presentation also satisfies the universal
property for the whole category of stages over each ind-object. -/
def pointwise :
    (LeftExtension.mk (extend F R) (yonedaExtend F R).hom).IsPointwiseLeftKanExtension :=
  fun A =>
    { desc := fun s => (asStageCocone F A s).desc R
      fac := by
        intro s t
        change (point F R (𝟙 _) ≫ (extend F R).map t.hom) ≫ (asStageCocone F A s).desc R =
          s.ι.app t
        rw [point_map, Category.id_comp, StageCocone.point_desc]
        rfl
      uniq := by
        intro s u h
        apply point_ext F R (A := A)
        intro x t
        have ht := h (CostructuredArrow.mk t)
        change (point F R (𝟙 _) ≫ (extend F R).map t) ≫ u =
          s.ι.app (CostructuredArrow.mk t) at ht
        rw [point_map, Category.id_comp] at ht
        rw [StageCocone.point_desc]
        exact ht }

instance isLeftKanExtension : (extend F R).IsLeftKanExtension (yonedaExtend F R).hom :=
  (pointwise F R).isLeftKanExtension

/-- For functors preserving filtered colimits, components on the
representable objects detect isomorphisms. -/
lemma isIso_of_stages {G H : Ind C ⥤ D}
    [PreservesFilteredColimitsOfSize.{v,v} G] [PreservesFilteredColimitsOfSize.{v,v} H]
    (α : G ⟶ H) [IsIso (whiskerLeft Ind.yoneda α)] : IsIso α := by
  have h (A : Ind C) : IsIso (α.app A) := by
    let K := (ofInd A).F ⋙ Ind.yoneda
    have hK : IsIso (whiskerLeft K α) :=
      inferInstanceAs (IsIso (whiskerLeft (ofInd A).F (whiskerLeft Ind.yoneda α)))
    let e : (colimit.cocone K).pt ≅ A := presentationIso A
    exact isIso_app_coconePt_of_preservesColimit K α _
      (IsColimit.extendIso e.hom (colimit.isColimit K))
  exact NatIso.isIso_of_isIso_app α

/-- Any filtered-colimit-preserving interpretation that agrees on stages
has a unique natural isomorphism extending the given comparison. -/
theorem unique_extension {G : Ind C ⥤ D} [PreservesFilteredColimitsOfSize.{v,v} G]
    (α : F ≅ Ind.yoneda ⋙ G) :
    ∃! β : extend F R ≅ G, (yonedaExtend F R).hom ≫ whiskerLeft Ind.yoneda β.hom = α.hom := by
  let β := (extend F R).descOfIsLeftKanExtension (yonedaExtend F R).hom G α.hom
  have h : (yonedaExtend F R).hom ≫ whiskerLeft Ind.yoneda β = α.hom :=
    (extend F R).descOfIsLeftKanExtension_fac (yonedaExtend F R).hom G α.hom
  have hβ : IsIso (whiskerLeft Ind.yoneda β) := by
    have restriction : whiskerLeft Ind.yoneda β = (yonedaExtend F R).inv ≫ α.hom := by
      rw [← h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [restriction]
    infer_instance
  have := isIso_of_stages β
  refine ⟨asIso β, h, fun γ hγ => Iso.ext ?_⟩
  exact (extend F R).hom_ext_of_isLeftKanExtension (yonedaExtend F R).hom _ _ (hγ.trans h.symm)

end Universal

end

end Mettapedia.CategoryTheory.IndDiagram
