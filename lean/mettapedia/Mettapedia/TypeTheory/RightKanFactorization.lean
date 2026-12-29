module

public import Mettapedia.TypeTheory.RightKanRestriction

/-!
# Detecting exactness by factorization tests

Fix a route from the image of x to the projection of y. A factorization
consists of an intermediate input, a route from x to that input, and a
map from the resulting evidence to y. Right Kan base change for the
power-valued probes below tests both existence and connectedness of the
factorizations. The proof does not assume uniqueness of a lift.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.RightKanExactness

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite

universe u

variable {C₁ C₂ C₃ C₄ : Type u} [SmallCategory C₁] [SmallCategory C₂]
  [SmallCategory C₃] [SmallCategory C₄] {T : C₁ ⥤ C₂} {L : C₁ ⥤ C₃}
  {R : C₂ ⥤ C₄} {B : C₃ ⥤ C₄} (w : TwoSquare T L R B)

variable {x : C₂} {y : C₃} {A : Type u}

/-- The right adjoint to evaluation at y, given explicitly on sets. -/
def probes (y : C₃) (A : Type u) : C₃ ⥤ Type u where
  obj z := (z ⟶ y) → A
  map f := TypeCat.ofHom fun h g => h (f ≫ g)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro h
    funext g
    exact congrArg h (Category.id_comp g)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro h
    funext k
    exact congrArg h (Category.assoc f g k)

def route {i : C₁} (p : x ⟶ T.obj i) (q : L.obj i ⟶ y) :
    R.obj x ⟶ B.obj y :=
  R.map p ≫ w.app i ≫ B.map q

theorem slide {i j : C₁} (k : i ⟶ j) (p : x ⟶ T.obj i) (q : L.obj j ⟶ y) :
    route w (p ≫ T.map k) q = route w p (L.map k ≫ q) := by
  unfold route
  have comm : R.map (T.map k) ≫ w.app j = w.app i ≫ B.map (L.map k) := w.naturality k
  rw [R.map_comp, B.map_comp, Category.assoc, ← Category.assoc (R.map (T.map k)),
    comm, Category.assoc]

def answer (f : (R.obj x ⟶ B.obj y) → A) : routes B (R.obj x) ⟶ probes y A where
  app z := TypeCat.ofHom fun g (h : z ⟶ y) => f (g ≫ B.map h)
  naturality := by
    intro i j k
    apply ConcreteCategory.hom_ext
    intro g
    funext h
    exact congrArg f ((Category.assoc _ _ _).trans
      (congrArg (g ≫ ·) (B.map_comp k h).symm))

theorem project_answer (f : (R.obj x ⟶ B.obj y) → A)
    (i : C₁) (p : x ⟶ T.obj i) (q : L.obj i ⟶ y) :
    (restrict w (answer f)).app i p q = f (route w p q) :=
  congrArg f (Category.assoc _ _ _)

theorem detects (h : Function.Injective (restrict w (x := x) (F := probes y A)))
    (f g : (R.obj x ⟶ B.obj y) → A)
    (same : ∀ i (p : x ⟶ T.obj i) (q : L.obj i ⟶ y),
      f (route w p q) = g (route w p q)) :
    f = g := by
  have agree : answer f = answer g := by
    apply h
    apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    intro p
    funext q
    exact (project_answer w f i p q).trans
      ((same i p q).trans (project_answer w g i p q).symm)
  funext e
  have value := congrArg (fun a : routes B (R.obj x) ⟶ probes y A => a.app y e (𝟙 y)) agree
  change f (e ≫ B.map (𝟙 y)) = g (e ≫ B.map (𝟙 y)) at value
  rwa [B.map_id, Category.comp_id] at value

/-- Missing factorizations would hide the difference between the empty
predicate and a predicate naming the missing route. -/
theorem factors (g : R.obj x ⟶ B.obj y)
    (h : Function.Injective (restrict w (x := x) (F := probes y (ULift.{u} Bool)))) :
    Nonempty (w.StructuredArrowRightwards g) := by
  classical
  by_contra absent
  let f : (R.obj x ⟶ B.obj y) → ULift.{u} Bool := fun a => ⟨decide (a = g)⟩
  have e : f = fun _ => ⟨false⟩ := by
    apply detects w h
    intro i p q
    have ne : route w p q ≠ g := fun eq =>
      absent ⟨TwoSquare.StructuredArrowRightwards.mk w g i p q eq⟩
    simp [f, ne]
  have e' := congrFun e g
  simp [f] at e'

/-- Natural observations of factorizations cannot retain the intermediate
choice once every restricted answer extends. -/
theorem descends (h : Function.Surjective (restrict w (x := x) (F := probes y A)))
    (f : ∀ i, (x ⟶ T.obj i) → (L.obj i ⟶ y) → A)
    (stable : ∀ {i j} (k : i ⟶ j) (p : x ⟶ T.obj i) (q : L.obj j ⟶ y),
      f j (p ≫ T.map k) q = f i p (L.map k ≫ q)) :
    ∃ g : (R.obj x ⟶ B.obj y) → A,
      ∀ i p q, f i p q = g (route w p q) := by
  let a : routes T x ⟶ L ⋙ probes y A := {
    app i := TypeCat.ofHom (f i)
    naturality := by
      intro i j k
      apply ConcreteCategory.hom_ext
      intro p
      funext q
      exact stable k p q }
  obtain ⟨b, hb⟩ := h a
  refine ⟨fun e => b.app y e (𝟙 y), ?_⟩
  intro i p q
  have e : b.app (L.obj i) (R.map p ≫ w.app i) q = f i p q :=
    congrArg (fun α : routes T x ⟶ L ⋙ probes y A => α.app i p q) hb
  have nat := congrArg (fun f : (probes y A).obj y => f (𝟙 y))
    (b.naturality_apply q (show R.obj x ⟶ B.obj (L.obj i) from R.map p ≫ w.app i))
  change b.app y ((R.map p ≫ w.app i) ≫ B.map q) (𝟙 y) =
    b.app (L.obj i) (R.map p ≫ w.app i) (q ≫ 𝟙 y) at nat
  rw [Category.comp_id, Category.assoc, e] at nat
  exact nat.symm

end Mettapedia.TypeTheory.RightKanExactness

