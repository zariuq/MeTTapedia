module

public import Mettapedia.CategoryTheory.ObservationPresheaf

/-!
# Comparing records by the distinctions they preserve

A natural change of the underlying processes descends exactly when
it preserves indistinguishability for the two sets of measurements.
The descended map is unique. This gives composition, faithfulness
and isomorphism tests without choosing representatives for each
record independently.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.ObservationPresheaf

open _root_.CategoryTheory Opposite

universe u v w

variable {C : Type u} [Category.{v} C]
    {X Y Z : Cᵒᵖ ⥤ Type (max u v w)} {A B D : C → Type (max u v w)}
    (p : (forget C).obj X ⟶ A) (q : (forget C).obj Y ⟶ B) (r : (forget C).obj Z ⟶ D)

def Preserves (f : X ⟶ Y) := ∀ c (x y : X.obj c),
  (represent p).app c x = (represent p).app c y →
    (represent q).app c (f.app c x) = (represent q).app c (f.app c y)

variable {p q r} {f : X ⟶ Y} {g : Y ⟶ Z}

theorem Preserves.unique (h : Preserves p q f) :
    ∃! k : (records p).toFunctor ⟶ (records q).toFunctor,
      represent p ≫ k = f ≫ represent q := by
  apply (descent_iff p q f).mpr
  intro c x y same
  rw [← at_identity,← at_identity,h _ x y same]

noncomputable def translate (h : Preserves p q f) :
    (records p).toFunctor ⟶ (records q).toFunctor := h.unique.exists.choose

theorem translate_spec (h : Preserves p q f) :
    represent p ≫ translate h = f ≫ represent q := h.unique.exists.choose_spec

theorem translated (h : Preserves p q f) (c : Cᵒᵖ) (x : X.obj c) :
    (translate h).app c ((represent p).app c x) = (represent q).app c (f.app c x) := by
  change (represent p ≫ translate h).app c x = (f ≫ represent q).app c x
  rw [translate_spec]

theorem Preserves.comp (h : Preserves p q f) (k : Preserves q r g) :
    Preserves p r (f ≫ g) :=
  fun c x y same => k _ _ _ (h c x y same)

theorem translate_comp (h : Preserves p q f) (k : Preserves q r g) :
    translate h ≫ translate k = translate (h.comp k) := by
  have : Epi (represent p) := by unfold represent; infer_instance
  apply (cancel_epi (represent p)).mp
  rw [← Category.assoc,translate_spec,Category.assoc,translate_spec,translate_spec,Category.assoc]

theorem injective_iff (h : Preserves p q f) (c : Cᵒᵖ) :
    Function.Injective ((translate h).app c) ↔
      ∀ x y, (represent q).app c (f.app c x) = (represent q).app c (f.app c y) →
        (represent p).app c x = (represent p).app c y := by
  constructor
  · intro inj x y e
    apply inj
    rwa [translated,translated]
  intro reflect a b eq
  obtain ⟨x,rfl⟩ := onto p c a
  obtain ⟨y,rfl⟩ := onto p c b
  apply reflect
  rwa [← translated h,← translated h]

theorem invert {g : Y ⟶ X} (h : Preserves p q f) (k : Preserves q p g)
    (inv : f ≫ g = 𝟙 X) : translate h ≫ translate k = 𝟙 _ := by
  have : Epi (represent p) := by unfold represent; infer_instance
  apply (cancel_epi (represent p)).mp
  rw [translate_comp,translate_spec,inv,Category.id_comp,Category.comp_id]

noncomputable def presentationIso {q : (forget C).obj X ⟶ B} (h : Preserves p q (𝟙 X))
    (k : Preserves q p (𝟙 X)) : (records p).toFunctor ≅ (records q).toFunctor where
  hom := translate h
  inv := translate k
  hom_inv_id := invert h k (Category.comp_id _)
  inv_hom_id := invert k h (Category.comp_id _)

section FromSame

variable {q : (forget C).obj X ⟶ B} {r : (forget C).obj X ⟶ D}

theorem coherent (h : Preserves p q (𝟙 X)) (k : Preserves q r (𝟙 X))
    (j : Preserves p r (𝟙 X)) : translate h ≫ translate k = translate j := by
  apply j.unique.unique _ (translate_spec j)
  rw [← Category.assoc,translate_spec,Category.assoc,translate_spec,Category.id_comp]

end FromSame

namespace Controls

def labelled : (forget Bool).obj secrets ⟶ (fun _ : Bool => Bool × Bool) :=
  fun i => TypeCat.ofHom fun x => (x.1 != i, x.2)

theorem restricts : Preserves labelled openBelow (𝟙 secrets) := by
  intro c x y same
  obtain ⟨i⟩ := c
  have pair : ((x.1 != i),x.2) = ((y.1 != i),y.2) := (same_iff ..).mp same i (𝟙 _)
  have first : x.1 = y.1 := by cases i <;> simpa using (Prod.mk.inj pair).1
  apply (same_iff ..).mpr
  intro j f
  change (if j then false else x.1) = (if j then false else y.1)
  rw [first]

theorem one_way : ¬ Preserves openBelow labelled (𝟙 secrets) := by
  intro valid
  have bad : (false,true) = (false,false) :=
    (same_iff ..).mp (valid _ _ _ forgets_unrelated.symm) true (𝟙 _)
  cases bad

end Controls

end Mettapedia.CategoryTheory.ObservationPresheaf
