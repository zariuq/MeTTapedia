module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DivisionWorker
public import Mettapedia.Languages.Lean.Spec.TelescopeBeta

/-!
# Supplying the local values of a loop

The argument list is in the order of the declaration. Its reverse
is the order of substitution at de Bruijn indices. Applications of
proof families commute with this substitution, including when a
recursive call changes one of the indices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open LoopTerms (openOne openTwo openThree)
open _root_.Lean (Name)

namespace LoopValues

def close (xs : List Expr) (e : Expr) := e.substAll xs.reverse 0

variable {xs : List Expr} {i : Nat} {x y z a : Expr}

theorem successive (xs : List Expr) (e : Expr) : close xs e = Expr.substArgs e xs := by
  rw [close,Expr.substAll_eq_substArgs,Expr.liftN_zero]

theorem localAt (hit : xs.reverse[i]? = some x) : close xs (.bvar i) = x := by
  rw [close,Expr.substAll_bvar,ite_eq_right (Nat.not_lt_zero i),Nat.sub_zero,hit,
    Option.map_some,Option.getD_some,Expr.liftN_zero]

theorem lifted (xs : List Expr) (e : Expr) : close xs (e.liftN xs.length) = e := by
  rw [successive]
  induction xs with
  | nil => rw [Expr.substArgs_nil,List.length_nil,Expr.liftN_zero]
  | cons a xs ih =>
    rw [List.length_cons,Expr.substArgs_cons,
      Expr.inst_liftN_gap e a xs.length 0 xs.length (by omega) (by omega)]
    exact ih

theorem application (xs : List Expr) (f x : Expr) :
    close xs (.app f x) = .app (close xs f) (close xs x) := rfl

theorem constant (xs : List Expr) (c : Name) (ls : List Lean4Lean.VLevel) :
    close xs (.const c ls) = .const c ls := rfl

theorem open_one (xs : List Expr) (Q x : Expr) :
    close xs (openOne xs.length Q x) = openOne 0 Q (close xs x) := by
  rw [successive,successive]
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,Expr.substArgs_cons,LoopTerms.one_inst _ _ _ (Nat.le_refl _),Expr.substArgs_cons]
    exact ih _

theorem open_two (xs : List Expr) (Q x y : Expr) :
    close xs (openTwo xs.length Q x y) = openTwo 0 Q (close xs x) (close xs y) := by
  simp only [successive]
  induction xs generalizing x y with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,Expr.substArgs_cons,LoopTerms.two_inst _ _ _ _ (Nat.le_refl _),
      Expr.substArgs_cons,Expr.substArgs_cons]
    exact ih _ _

theorem open_three (xs : List Expr) (Q x y z : Expr) :
    close xs (openThree xs.length Q x y z) = openThree 0 Q (close xs x) (close xs y) (close xs z) := by
  simp only [successive]
  induction xs generalizing x y z with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,Expr.substArgs_cons,LoopTerms.three_inst _ _ _ _ _ (Nat.le_refl _),
      Expr.substArgs_cons,Expr.substArgs_cons,Expr.substArgs_cons]
    exact ih _ _ _

theorem lower (x y e : Expr) : ValueOperations.lower e x y = close [x,y] e := by
  rw [ValueOperations.lower,Expr.inst_inst_zero,Expr.inst_lift_self,successive]
  rfl

theorem order : ∀ x y, x ≠ y → close [x,y] (.bvar 0) ≠ close [y,x] (.bvar 0) :=
  fun _ _ diff => Ne.symm diff

end LoopValues
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
