module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortProductTests

/-!
# Symmetry, transitivity and weakening of finite tests

When a smaller graph asks for an argument, a covering row
accepts a weaker input and gives a stronger result. This
contravariance makes the relation usable both for an unknown
function and for an observed lambda.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice

namespace SortObservation

variable {n : Nat} {m r : Shape n} {x y z a b : Expr} {f k : TShape}

theorem Same.refl (x : Expr) : Same x x := fun _ _ => Iff.rfl
theorem Same.symm (h : Same x y) : Same y x := fun _ _ => (h _ _).symm

theorem Test.change (h : Test n m x y) (left : Same x a) (right : Same y b) : Test n m a b := by
  induction n generalizing x y a b with
  | zero => exact fun r eq => (h r eq).change left right
  | succ n ih =>
    rw [Test] at h ⊢
    refine ⟨fun r eq => (h.1 r eq).change left right,
      fun eq => (h.2.1 eq).change left right,fun k eq => (h.2.2.1 k eq).change left right,
      fun d g eq => (h.2.2.2.1 d g eq).change left right,?_⟩
    intro g eq i o member p q input
    exact ih (h.2.2.2.2 g eq i o member input) (left.apply p) (right.apply q)

theorem Test.symm (h : Test n m x y) : Test n m y x := by
  induction n generalizing x y with
  | zero => exact fun r eq => (h r eq).symm
  | succ n ih =>
    rw [Test] at h ⊢
    refine ⟨fun r eq => (h.1 r eq).symm,?_,?_,?_,?_⟩
    · intro eq
      exact (h.2.1 eq).imp And.symm And.symm
    · intro k eq
      rcases h.2.2.1 k eq with silent | ⟨_,_,a,b,p⟩
      · exact .inl silent.symm
      exact .inr ⟨_,_,b,a,ih p⟩
    · intro d g eq
      exact Products.symm (fun _ _ h => ih h)
        (fun _ _ h => Rows.symm (fun _ _ _ a => ih a) h) (h.2.2.2.1 d g eq)
    · intro g eq
      exact Rows.symm (fun _ _ _ a => ih a) (h.2.2.2.2 g eq)

theorem Test.trans (h : Test n m x y) (step : Test n m y z) : Test n m x z := by
  induction n generalizing x y z with
  | zero => exact fun r eq => (h r eq).trans (step r eq)
  | succ n ih =>
    rw [Test] at h step ⊢
    refine ⟨fun r eq => (h.1 r eq).trans (step.1 r eq),
      fun eq => (h.2.1 eq).trans (step.2.1 eq),
      fun k eq => Next.trans (fun _ _ _ a b => ih a b) (h.2.2.1 k eq) (step.2.2.1 k eq),?_,?_⟩
    · intro d g eq
      exact Products.trans (fun _ _ _ a b => ih a b)
        (fun _ _ _ a b => Rows.trans (fun _ _ _ _ p q => ih p q) (fun _ _ _ p => p.symm) a b)
        (h.2.2.2.1 d g eq) (step.2.2.2.1 d g eq)
    · intro g eq
      exact Rows.trans (fun _ _ _ _ p q => ih p q) (fun _ _ _ p => p.symm)
        (h.2.2.2.2 g eq) (step.2.2.2.2 g eq)

theorem Test.lower (le : m ≤ r) (high : Test n r x y) : Test n m x y := by
  induction n generalizing x y with
  | zero =>
    intro tag eq
    subst m
    cases r with
    | sort => exact high _ rfl
    | _ => cases le
  | succ n ih =>
    rw [Test] at high ⊢
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro tag eq
      subst m
      cases r with
      | sort => exact high.1 _ rfl
      | _ => cases le
    · intro eq
      subst m
      cases r with
      | zero => exact high.2.1 rfl
      | _ => cases le
    · intro k eq
      subst m
      cases r with
      | succ k' => exact Next.map (fun _ _ h => ih (m := k) (r := k') le h) (high.2.2.1 k' rfl)
      | _ => cases le
    · intro d g eq
      subst m
      cases r with
      | forallE e h =>
        have both : d ≤ e ∧ g ≤ h := Bool.and_eq_true _ _ |>.mp le
        exact Products.map (fun _ _ a => ih both.1 a)
          (fun _ _ a => Rows.lower (fun _ _ _ _ p q => ih p q) both.2 a)
          (high.2.2.2.1 _ _ rfl)
      | _ => cases le
    · intro g eq
      subst m
      cases r with
      | lam g' =>
        exact Rows.lower (fun _ _ _ _ p q => ih p q) (show g ≤ g' from le)
          (high.2.2.2.2 _ rfl)
      | _ => cases le

theorem Related.symm (h : Related f x y) : Related f y x := Test.symm h
theorem Related.trans (h : Related f x y) (step : Related f y z) : Related f x z := Test.trans h step
theorem Related.change (h : Related f x y) (left : Same x a) (right : Same y b) :
    Related f a b := Test.change h left right

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
