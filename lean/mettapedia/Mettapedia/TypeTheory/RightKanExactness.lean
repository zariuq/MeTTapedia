module

public import Mettapedia.TypeTheory.RightKanFactorization

/-!
# Sharp right Kan base change for small categories

A square is Guitart exact if and only if its right Kan comparison is
invertible for every set-valued body. For necessity, one Boolean-valued
power per dependent endpoint suffices. Missing factorizations destroy
injectivity. Disconnected factorizations obstruct surjectivity.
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

theorem between (g : R.obj x ⟶ B.obj y) {i j : C₁} (k : i ⟶ j)
    (p : x ⟶ T.obj i) (q : L.obj j ⟶ y)
    (a : route w p (L.map k ≫ q) = g) (b : route w (p ≫ T.map k) q = g) :
    Nonempty (TwoSquare.StructuredArrowRightwards.mk w g i p (L.map k ≫ q) a ⟶
      TwoSquare.StructuredArrowRightwards.mk w g j (p ≫ T.map k) q b) := by
  refine ⟨StructuredArrow.homMk (CostructuredArrow.homMk k rfl) ?_⟩
  ext
  rfl

theorem connected (g : R.obj x ⟶ B.obj y)
    (h : Function.Bijective (restrict w (x := x) (F := probes y (ULift.{u} Bool)))) :
    IsConnected (w.StructuredArrowRightwards g) := by
  classical
  have inhabited := factors w g h.1
  apply IsConnected.of_constant_of_preserves_morphisms
  intro α f stable u v
  let color : ∀ i, (x ⟶ T.obj i) → (L.obj i ⟶ y) → ULift.{u} Bool := fun i p q =>
    if h : route w p q = g then
      ⟨decide (f (TwoSquare.StructuredArrowRightwards.mk w g i p q h) = f u)⟩
    else ⟨false⟩
  have natural {i j} (k : i ⟶ j) (p : x ⟶ T.obj i) (q : L.obj j ⟶ y) :
      color j (p ≫ T.map k) q = color i p (L.map k ≫ q) := by
    have e := slide w k p q
    by_cases b : route w (p ≫ T.map k) q = g
    · have a := e.symm.trans b
      obtain ⟨φ⟩ := between w g k p q a b
      simp only [color, b, a, dite_true, stable φ]
    · have a : route w p (L.map k ≫ q) ≠ g := mt e.trans b
      simp only [color, b, a, dite_false]
  obtain ⟨global, read⟩ := descends w h.2 color natural
  have result (j : w.StructuredArrowRightwards g) :
      (⟨decide (f j = f u)⟩ : ULift.{u} Bool) = global g := by
    obtain ⟨i,p,q,a,rfl⟩ := TwoSquare.StructuredArrowRightwards.mk_surjective j
    have eq : route w p q = g := a
    simpa [color, eq] using read i p q
  have same := (result v).trans (result u).symm
  have eq : f v = f u := by simpa using same
  exact eq.symm

/-- A small testing class detects exactness. -/
theorem probes_iff :
    (∀ y : C₃, IsIso (w.ranBaseChange.app (probes y (ULift.{u} Bool)))) ↔
      w.GuitartExact := by
  constructor
  · intro test
    constructor
    intro x y g
    exact connected w g (restrict_bijective w x _ (test y))
  · intro _ y
    infer_instance

/-- In particular, if the square fails, some actual type-valued dependent
body exhibits a noninvertible comparison. -/
theorem exact_iff :
    (∀ F : C₃ ⥤ Type u, IsIso (w.ranBaseChange.app F)) ↔ w.GuitartExact :=
  ⟨fun h => (probes_iff w).mp fun _ => h _, fun _ _ => inferInstance⟩

theorem counterexample (failed : ¬ w.GuitartExact) :
    ∃ y : C₃, ¬ IsIso (w.ranBaseChange.app (probes y (ULift.{u} Bool))) :=
  not_forall.mp (mt (probes_iff w).mp failed)

end Mettapedia.TypeTheory.RightKanExactness

