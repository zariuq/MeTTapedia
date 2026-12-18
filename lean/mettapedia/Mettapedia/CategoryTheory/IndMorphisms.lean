module

public import Mathlib.CategoryTheory.Limits.Indization.Category
public import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Morphisms between filtered presentations

For every pair of small filtered diagrams, the maps between their ind-objects
are coherent families of stage maps, up to eventual equality. The source and
target shapes may differ. The compatibility test compares two legs at a common
later object using arrows of the indexing category. It allows parallel arrows
and identifications throughout.

The proof works in Mathlib's category of ind-objects. Evaluation of a presheaf
at an object computes maps out of that object, and preserves filtered colimits.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite

universe v u

/-- A small filtered presentation, with its own indexing category. -/
structure IndDiagram (C : Type u) [Category.{v} C] where
  I : Type v
  [category : SmallCategory I]
  [filtered : IsFiltered I]
  F : I ⥤ C

attribute [instance] IndDiagram.category IndDiagram.filtered

namespace IndDiagram

noncomputable section

variable {C : Type u} [Category.{v} C]

/-- Every ind-object has a small filtered presentation. -/
def ofInd (A : Ind C) : IndDiagram C where
  I := A.presentation.I
  F := A.presentation.F

/-- The ind-object presented by a diagram. -/
def value (X : IndDiagram C) : Ind C := colimit (X.F ⋙ Ind.yoneda)

def presentationIso (A : Ind C) : (ofInd A).value ≅ A :=
  Ind.colimitPresentationCompYoneda A

def ι (X : IndDiagram C) (i : X.I) : Ind.yoneda.obj (X.F.obj i) ⟶ X.value :=
  colimit.ι (X.F ⋙ Ind.yoneda) i

@[reassoc (attr := simp)]
lemma ι_naturality (X : IndDiagram C) {i j : X.I} (a : i ⟶ j) :
    Ind.yoneda.map (X.F.map a) ≫ X.ι j = X.ι i :=
  colimit.w (X.F ⋙ Ind.yoneda) a

lemma hom_ext {X : IndDiagram C} {B : Ind C} {f g : X.value ⟶ B}
    (h : ∀ i, X.ι i ≫ f = X.ι i ≫ g) : f = g :=
  colimit.hom_ext (F := X.F ⋙ Ind.yoneda) h

/-- Mapping out of a stage is evaluation of the underlying presheaf. -/
def evaluationIso (x : C) :
    coyoneda.obj (op (Ind.yoneda.obj x)) ≅
      Ind.inclusion C ⋙ (evaluation Cᵒᵖ (Type v)).obj (op x) :=
  NatIso.ofComponents (fun A =>
    (Ind.inclusion.fullyFaithful.homEquiv.trans
      (((Ind.yonedaCompInclusion.app x).homCongr (Iso.refl ((Ind.inclusion C).obj A))).trans
        yonedaEquiv)).toIso) (by
    intro A B f
    apply ConcreteCategory.hom_ext
    intro g
    change yonedaEquiv ((Ind.yonedaCompInclusion.app x).inv ≫
      (Ind.inclusion C).map (g ≫ f) ≫ 𝟙 _) =
        ((Ind.inclusion C).map f).app (op x) (yonedaEquiv
          ((Ind.yonedaCompInclusion.app x).inv ≫ (Ind.inclusion C).map g ≫ 𝟙 _))
    rw [Functor.map_comp, Category.comp_id, Category.comp_id, ← Category.assoc,
      yonedaEquiv_comp])

lemma preservesFiltered (x : C) (J : Type v) [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (coyoneda.obj (op (Ind.yoneda.obj x))) :=
  preservesColimitsOfShape_of_natIso (evaluationIso x).symm

/-- Every arrow from a stage into a filtered presentation factors at a stage. -/
lemma factor (Y : IndDiagram C) {x : C} (f : Ind.yoneda.obj x ⟶ Y.value) :
    ∃ (j : Y.I) (a : x ⟶ Y.F.obj j), Ind.yoneda.map a ≫ Y.ι j = f := by
  let := preservesFiltered x Y.I
  obtain ⟨j, a, ha⟩ := Types.jointly_surjective _
    (isColimitOfPreserves (coyoneda.obj (op (Ind.yoneda.obj x)))
      (colimit.isColimit (Y.F ⋙ Ind.yoneda))) f
  refine ⟨j, Ind.yoneda.preimage a, ?_⟩
  rw [Functor.map_preimage]
  exact ha

/-- Two stage maps with the same domain agree eventually if arrows to a
common stage make them equal. -/
def EventuallyEqual (Y : IndDiagram C) {x : C} {j k : Y.I}
    (a : x ⟶ Y.F.obj j) (b : x ⟶ Y.F.obj k) : Prop :=
  ∃ (l : Y.I) (u : j ⟶ l) (v : k ⟶ l), a ≫ Y.F.map u = b ≫ Y.F.map v

lemma eq_iff (Y : IndDiagram C) {x : C} {j k : Y.I}
    (a : x ⟶ Y.F.obj j) (b : x ⟶ Y.F.obj k) :
    Ind.yoneda.map a ≫ Y.ι j = Ind.yoneda.map b ≫ Y.ι k ↔ Y.EventuallyEqual a b := by
  let := preservesFiltered x Y.I
  constructor
  · intro h
    obtain ⟨l, u, v, huv⟩ :=
      (Types.FilteredColimit.isColimit_eq_iff _
        (isColimitOfPreserves (coyoneda.obj (op (Ind.yoneda.obj x)))
          (colimit.isColimit (Y.F ⋙ Ind.yoneda)))
        (i := j) (j := k) (xi := Ind.yoneda.map a) (xj := Ind.yoneda.map b)).mp h
    refine ⟨l, u, v, Ind.yoneda.map_injective ?_⟩
    rw [Functor.map_comp, Functor.map_comp]
    exact huv
  · rintro ⟨l, u, v, h⟩
    simpa using congrArg (fun t => Ind.yoneda.map t ≫ Y.ι l) h

variable {X Y Z : IndDiagram C}

/-- A stage representative of the restriction of `f` to `i`. -/
def Represents (f : X.value ⟶ Y.value) (i : X.I) (j : Y.I)
    (a : X.F.obj i ⟶ Y.F.obj j) : Prop :=
  Ind.yoneda.map a ≫ Y.ι j = X.ι i ≫ f

lemma exists_rep (f : X.value ⟶ Y.value) (i : X.I) :
    ∃ (j : Y.I) (a : X.F.obj i ⟶ Y.F.obj j), Represents f i j a :=
  Y.factor (X.ι i ≫ f)

lemma Represents.iff {f : X.value ⟶ Y.value} {i : X.I} {j k : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (ha : Represents f i j a) (b : X.F.obj i ⟶ Y.F.obj k) :
    Represents f i k b ↔ Y.EventuallyEqual b a := by
  rw [← eq_iff, ha]
  exact Iff.rfl

lemma represents_id (X : IndDiagram C) (i : X.I) :
    Represents (𝟙 X.value) i i (𝟙 _) := by
  simp [Represents]

lemma Represents.comp {f : X.value ⟶ Y.value} {g : Y.value ⟶ Z.value}
    {i : X.I} {j : Y.I} {k : Z.I} {a : X.F.obj i ⟶ Y.F.obj j}
    {b : Y.F.obj j ⟶ Z.F.obj k} (ha : Represents f i j a) (hb : Represents g j k b) :
    Represents (f ≫ g) i k (a ≫ b) := by
  unfold Represents at *
  rw [Functor.map_comp, Category.assoc, hb, ← Category.assoc, ha, Category.assoc]

/-- Every source arrow commutes with the chosen legs after transport
to a common target stage. There need be no functor between the shapes. -/
structure Family (X Y : IndDiagram C) where
  stage : X.I → Y.I
  leg : ∀ i, X.F.obj i ⟶ Y.F.obj (stage i)
  commutes : ∀ {i i' : X.I} (a : i ⟶ i'),
    Y.EventuallyEqual (X.F.map a ≫ leg i') (leg i)

namespace Family

def ofLegs (f : X.value ⟶ Y.value) (j : X.I → Y.I)
    (a : ∀ i, X.F.obj i ⟶ Y.F.obj (j i)) (h : ∀ i, Represents f i (j i) (a i)) :
    Family X Y where
  stage := j
  leg := a
  commutes := by
    intro i i' u
    rw [← eq_iff, Functor.map_comp, Category.assoc, h i', h i, ι_naturality_assoc]

def ofHom (f : X.value ⟶ Y.value) : Family X Y :=
  ofLegs f (fun i => (exists_rep f i).choose)
    (fun i => (exists_rep f i).choose_spec.choose)
    (fun i => (exists_rep f i).choose_spec.choose_spec)

lemma ofHom_rep (f : X.value ⟶ Y.value) (i : X.I) :
    Represents f i ((ofHom f).stage i) ((ofHom f).leg i) :=
  (exists_rep f i).choose_spec.choose_spec

def cocone (a : Family X Y) : Cocone (X.F ⋙ Ind.yoneda) where
  pt := Y.value
  ι :=
    { app := fun i => Ind.yoneda.map (a.leg i) ≫ Y.ι (a.stage i)
      naturality := by
        intro i i' u
        have h := (Y.eq_iff _ _).mpr (a.commutes u)
        rw [Functor.map_comp, Category.assoc] at h
        simpa using! h }

def hom (a : Family X Y) : X.value ⟶ Y.value :=
  colimit.desc _ a.cocone

lemma rep (a : Family X Y) (i : X.I) : Represents a.hom i (a.stage i) (a.leg i) :=
  (colimit.ι_desc a.cocone i).symm

lemma hom_eq_iff (a : Family X Y) (f : X.value ⟶ Y.value) :
    a.hom = f ↔ ∀ i, Represents f i (a.stage i) (a.leg i) := by
  constructor
  · rintro rfl
    exact a.rep
  · intro h
    exact hom_ext fun i => (a.rep i).symm.trans (h i)

@[simp]
lemma hom_ofHom (f : X.value ⟶ Y.value) : (ofHom f).hom = f :=
  (hom_eq_iff _ _).mpr (ofHom_rep f)

/-- Equality of ind-morphisms is eventual equality for each source stage.
The later stage may depend on the source stage. -/
lemma hom_eq (a b : Family X Y) :
    a.hom = b.hom ↔ ∀ i, Y.EventuallyEqual (a.leg i) (b.leg i) :=
  (hom_eq_iff _ _).trans (forall_congr' fun i => (b.rep i).iff _)

def id (X : IndDiagram C) : Family X X :=
  ofLegs (𝟙 X.value) (fun i => i) (fun _ => 𝟙 _) (represents_id X)

def comp (a : Family X Y) (b : Family Y Z) : Family X Z :=
  ofLegs (a.hom ≫ b.hom) (fun i => b.stage (a.stage i))
    (fun i => a.leg i ≫ b.leg (a.stage i)) (fun i => (a.rep i).comp (b.rep (a.stage i)))

@[simp]
lemma hom_id (X : IndDiagram C) : (id X).hom = 𝟙 X.value :=
  (hom_eq_iff _ _).mpr (represents_id X)

@[simp]
lemma hom_comp (a : Family X Y) (b : Family Y Z) :
    (a.comp b).hom = a.hom ≫ b.hom :=
  (hom_eq_iff _ _).mpr (fun i => (a.rep i).comp (b.rep (a.stage i)))

def eventual (X Y : IndDiagram C) : Setoid (Family X Y) where
  r a b := ∀ i, Y.EventuallyEqual (a.leg i) (b.leg i)
  iseqv :=
    ⟨fun a => (a.hom_eq a).mp rfl,
     fun {a b} h => (b.hom_eq a).mp ((a.hom_eq b).mpr h).symm,
     fun {a b c} h k => (a.hom_eq c).mp (((a.hom_eq b).mpr h).trans ((b.hom_eq c).mpr k))⟩

/-- The limit-colimit formula for maps, expressed by stage representatives. -/
def homEquiv (X Y : IndDiagram C) :
    Quotient (eventual X Y) ≃ (X.value ⟶ Y.value) :=
  Equiv.ofBijective (Quotient.lift hom (fun a b h => (a.hom_eq b).mpr h))
    ⟨by
      intro a b
      exact Quotient.inductionOn₂ a b fun a b h => Quotient.sound ((a.hom_eq b).mp h),
      fun f => ⟨Quotient.mk _ (ofHom f), hom_ofHom f⟩⟩

end Family

end

end IndDiagram

end Mettapedia.CategoryTheory
