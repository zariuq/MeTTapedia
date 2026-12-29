module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LoopValues

/-!
# Discharging all five operands of repeated subtraction

The two numeric operands are local definitions, since the decision
in the inner branch compares the divisor with the dividend. The next
three entries are parameters. Substitution begins with the two
definitions so that each proof can be supplied at its actual type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.LiteralFunctions (Basis)
open NatLitArith (natE succE)
open LoopTerms (openOne openThree)
open LoopValues (close successive)
open _root_.Lean (DefinitionSafety)

namespace DivisionWorker

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x y p n q P Q l r A : Expr}

theorem close_divisor (P y x : Expr) : ((divisor P).inst y 1).inst x = P.inst y := by
  have eq := LoopValues.open_one [y,x] P (.bvar 1)
  rw [successive,LoopTerms.one_closed] at eq
  exact eq

theorem close_bound (Q y x p n : Expr) :
    ((((bound Q).inst y 3).inst x 2).inst p 1).inst n = openThree 0 Q y (succE n) x := by
  have eq := LoopValues.open_three [y,x,p,n] Q (.bvar 3) (succE (.bvar 0)) (.bvar 2)
  rw [successive] at eq
  exact eq

theorem raised (y x p n q a : Expr) : close [y,x,p,n,q] a.lift.lift.lift.lift.lift = a := by
  simp only [Expr.lift,Expr.liftN_liftN_merge _ _ _ _ _ (Nat.le_refl _) (Nat.zero_le _)]
  exact LoopValues.lifted [y,x,p,n,q] a

theorem supply (ok : Basis t U s Γ)
    (div : Revision.Derives t U s Γ y y natE) (arg : Revision.Derives t U s Γ x x natE)
    (positive : Revision.Derives t U s Γ p p (P.inst y))
    (count : Revision.Derives t U s Γ n n natE)
    (proof : Revision.Derives t U s Γ q q (openThree 0 Q y (succE n) x))
    (value : Revision.Derives t U s (body Γ P Q y x) l r A) :
    Revision.Derives t U s Γ (close [y,x,p,n,q] l) (close [y,x,p,n,q] r)
      (close [y,x,p,n,q] A) := by
  have yAt : InstCtx Γ (.ldecl natE y) y 4 (body Γ P Q y x)
      (.cdecl ((bound Q).inst y 3) :: .cdecl natE :: .cdecl ((divisor P).inst y 1) ::
        .ldecl natE (x.lift.inst y) :: Γ) :=
    .succ (.succ (.succ (.succ .zero)))
  have one := value.supply ok.closed (d := .ldecl natE y) div yAt
  rw [Expr.inst_lift_self] at one
  have two := one.supply ok.closed (d := .ldecl natE x) arg (.succ (.succ (.succ .zero)))
  change Revision.Derives _ _ _ (.cdecl (((bound Q).inst y 3).inst x 2) :: .cdecl natE ::
    .cdecl (((divisor P).inst y 1).inst x) :: Γ) _ _ _ at two
  rw [close_divisor] at two
  have three := two.supply ok.closed (d := .cdecl (P.inst y)) positive (.succ (.succ .zero))
  have four := three.supply ok.closed (d := .cdecl natE) count (.succ .zero)
  change Revision.Derives _ _ _
    (.cdecl (((((bound Q).inst y 3).inst x 2).inst p 1).inst n) :: Γ) _ _ _ at four
  rw [close_bound] at four
  rw [successive,successive,successive]
  exact four.inst_cdecl ok.closed proof

end DivisionWorker
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
