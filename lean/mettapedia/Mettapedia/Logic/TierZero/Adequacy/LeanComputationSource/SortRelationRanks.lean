module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortRelationLaws

/-!
# Independence of the rank used for a finite observation

Lifting the graph transports every input and output in a row.
The relation is therefore invariant at larger ranks and monotone
for the heterogeneous order on finite shapes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice

namespace SortObservation

variable {n : Nat} {m : Shape n} {x y a b : Expr} {f k : TShape}

theorem Test.bot : Test n Shape.bot x y := by
  cases n <;> simp [Test,Shape.bot]

theorem Test.nat : Test n Shape.nat x y := by
  cases n <;> simp [Test,Shape.nat]

theorem Test.sort {tag : Bool} : Test n (Shape.sort tag) x y ↔ Levels x y := by
  cases n with
  | zero => exact ⟨fun h => h tag rfl,fun h _ _ => h⟩
  | succ =>
    rw [Test]
    refine ⟨fun h => h.1 tag rfl,fun h => ⟨fun _ _ => h,?_,?_,?_,?_⟩⟩
    · intro e; cases e
    · intro s e; cases e
    · intro d g e; cases e
    · intro g e; cases e

theorem Test.zero : Test (n+1) .zero x y ↔ Initial x y := by
  refine ⟨fun h => h.2.1 rfl,fun h => ⟨?_,fun _ => h,?_,?_,?_⟩⟩
  · intro r e; cases e
  · intro s e; cases e
  · intro d g e; cases e
  · intro g e; cases e

theorem Test.succ : Test (n+1) (.succ m) x y ↔ Next (Test n m) x y := by
  refine ⟨fun h => h.2.2.1 m rfl,fun h => ⟨?_,?_,?_,?_,?_⟩⟩
  · intro r e; cases e
  · intro e; cases e
  · intro s e; cases e; exact h
  · intro d g e; cases e
  · intro g e; cases e

theorem Test.product {d : Shape n} {g : ShapeFun n} : Test (n+1) (.forallE d g) x y ↔
    Products (Test n d) (Bodies (Test n) g) x y := by
  refine ⟨fun h => h.2.2.2.1 d g rfl,fun h => ⟨?_,?_,?_,?_,?_⟩⟩
  · intro r e; cases e
  · intro e; cases e
  · intro s e; cases e
  · intro d g e; cases e; exact h
  · intro g e; cases e

theorem Test.lam {g : ShapeFun n} : Test (n+1) (.lam g) x y ↔ Rows (Test n) g x.app y.app := by
  refine ⟨fun h => h.2.2.2.2 g rfl,fun h => ⟨?_,?_,?_,?_,?_⟩⟩
  · intro r e; cases e
  · intro e; cases e
  · intro s e; cases e
  · intro d g e; cases e
  · intro g e; cases e; exact h

theorem Test.lift {j : Nat} (le : n ≤ j) :
    Test j (m.lift j) x y ↔ Test n m x y := by
  induction n generalizing j x y with
  | zero =>
    cases j with
    | zero => rfl
    | succ k =>
      cases m with
      | bot | nat => simp [Shape.lift,Test]
      | sort r =>
        exact (Test.sort (tag := r) (n := k+1)).trans
          (Test.sort (tag := r) (n := 0)).symm
  | succ n ih =>
    cases j with
    | zero => cases le
    | succ j =>
      have smaller := Nat.le_of_succ_le_succ le
      cases m with
      | bot | nat => simp [Shape.lift,Test]
      | sort r =>
        exact (Test.sort (tag := r) (n := j+1)).trans
          (Test.sort (tag := r) (n := n+1)).symm
      | zero => exact (Test.zero (n := j)).trans (Test.zero (n := n)).symm
      | succ k =>
        rw [Shape.lift,Test.succ,Test.succ]
        exact ⟨Next.map (fun _ _ h => (ih smaller).mp h),Next.map (fun _ _ h => (ih smaller).mpr h)⟩
      | forallE d g =>
        rw [Shape.lift,Test.product,Test.product]
        have rows (B D : Expr) :
            Bodies (Test j) (ShapeFun.lift (Shape.lift j) g) B D ↔ Bodies (Test n) g B D :=
          Rows.lift (fun _ _ _ => ih smaller)
        exact ⟨Products.map (fun _ _ h => (ih smaller).mp h) (fun _ _ h => (rows _ _).mp h),
          Products.map (fun _ _ h => (ih smaller).mpr h) (fun _ _ h => (rows _ _).mpr h)⟩
      | lam g =>
        rw [Shape.lift,Test.lam,Test.lam]
        exact Rows.lift (fun _ _ _ => ih smaller)

theorem Related.lower (le : k ≤ f) (seen : Related f x y) : Related k x y :=
  (Test.lift (m := k.2.1) (Nat.le_max_left k.1 f.1)).mp
    (Test.lower le ((Test.lift (m := f.2.1) (Nat.le_max_right k.1 f.1)).mpr seen))

theorem Related.bottom (low : k ≤ TShape.bot) : Related k x y :=
  Related.lower low Test.bot

theorem Related.sort {tag : Bool} : Related (TShape.sort tag) x y ↔ Levels x y :=
  Test.sort

theorem Related.zero : Related TShape.zero x y ↔ Initial x y := Test.zero

theorem Related.succ : Related (TShape.succ k) x y ↔ Next (Related k) x y := Test.succ

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
