module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LoopTerms
public import Mettapedia.Languages.Lean.Spec.Versions.CountingProofs
import all Init.Data.Repr
import all Lean.Level

/-!
# Comparing an open loop equation with a supplied instance

Supplying an operand can be done after the schematic arguments
have been applied, or in each argument before the application.
The same identities recover the bound family from a worker
signature, including its omitted proof argument.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.Lean
open FamilyFormation
open FamilyFormation.WrittenOut (T noSorts)
open Articles (Terms)
open UnseenValues (expr)
open Files (Names)
open ParametricSource (ParameterTerms)
open Spec (Expr)
open Elimination (under)
open QuotientMembers (underN)
open AppliedFamily (appAt)

namespace LoopTerms

noncomputable section

theorem one_inst (Q x v : Expr) {n k : Nat} (le : k ≤ n) :
    (openOne (n+1) Q x).inst v k = openOne n Q (x.inst v k) := by
  rw [openOne,openOne,Expr.inst_inst_zero,Expr.inst_liftN_gap Q v n 1 (k+1) (by omega) (by omega)]

theorem two_inst (Q x y v : Expr) {n k : Nat} (le : k ≤ n) :
    (openTwo (n+1) Q x y).inst v k = openTwo n Q (x.inst v k) (y.inst v k) := by
  rw [openTwo,openTwo,Expr.inst_inst_zero,Expr.inst_inst_zero _ _ v (k+1),
    Expr.inst_liftN_gap Q v n 2 (k+2) (by omega) (by omega),Expr.lift,Expr.lift,
    Expr.liftN_inst_lo y v 1 0 k (Nat.zero_le _)]

theorem three_inst (Q x y z v : Expr) {n k : Nat} (le : k ≤ n) :
    (openThree (n+1) Q x y z).inst v k =
      openThree n Q (x.inst v k) (y.inst v k) (z.inst v k) := by
  rw [openThree,openThree,Expr.inst_inst_zero,Expr.inst_inst_zero _ _ v (k+1),
    Expr.inst_inst_zero _ _ v (k+2),Expr.inst_liftN_gap Q v n 3 (k+3) (by omega) (by omega)]
  simp only [Expr.lift,Expr.liftN_inst_lo _ _ 1 0 _ (Nat.zero_le _)]

theorem one_closed (Q x : Expr) : openOne 0 Q x = Q.inst x := by rw [openOne,Expr.liftN_zero]

theorem two_closed (Q x y : Expr) : openTwo 0 Q x y = Spec.Revision.CountingProofs.guard Q x y := by
  rw [openTwo,Expr.liftN_zero,Expr.inst_inst_zero,Expr.inst_lift_self]
  rfl

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

theorem one_base (P : T B (expr :: Γ) expr) : useOne 1 P (.var .zero) = P :=
  writtenAtVar_eq P

theorem pair_base (Q : T B (expr :: expr :: Γ) expr) :
    useTwo 2 Q (.var (.succ .zero)) (.var .zero) = swapFirst Q :=
  beneathPair_swap Q

theorem under_pair (Q : T B (expr :: expr :: Γ) expr) :
    useTwo 3 Q (.var (.succ (.succ .zero))) (.var (.succ .zero)) = under (swapFirst Q) := by
  unfold useTwo under weaken swapFirst
  rw [rename_comp,← bind_var_eq_rename]
  refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ Q) ?_
  funext s v
  match v with
  | .zero | .succ .zero | .succ (.succ _) => rfl

theorem under_triple (Q : T B (expr :: expr :: expr :: Γ) expr) :
    useThree 4 Q (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)) (.var .zero) =
    rename (liftRen (fun _ x => .succ x) [expr,expr]) (reverseThree Q) := by
  unfold useThree reverseThree
  rw [rename_comp,← bind_var_eq_rename]
  refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ Q) ?_
  funext s v
  match v with
  | .zero | .succ .zero | .succ (.succ .zero) | .succ (.succ (.succ _)) => rfl

theorem successor (n : Nat) (x : T B (scopeAt n Γ) expr) (s : T B Γ expr) :
    useOne n (appAt noSorts (under s) (.var .zero)) x = appAt noSorts (underN n s) x := by
  rw [← constant n x s]
  rfl

/-- An argument hidden by one extra binder is still the older
operand, even when both have expression sort. -/
theorem order_matters :
    let q : T B (expr :: expr :: Γ) expr := .var .zero
    useTwo 2 q (.var (.succ .zero)) (.var .zero) ≠ useTwo 2 q (.var .zero) (.var (.succ .zero)) := by
  nofun

end
end LoopTerms
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
