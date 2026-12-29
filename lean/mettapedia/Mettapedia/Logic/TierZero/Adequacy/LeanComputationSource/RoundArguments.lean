module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RoundMethod
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientReduction

/-!
# Opening a bounded worker at its actual arguments

A proof of the bound can occur in the final position or just
before the last numeric operand. The same telescope substitution
opens both positions. The proof family is determined by the
worker's type and the two operands on which it depends.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.LiteralFunctions (Basis)
open Revision.CountingProofs (loopType guard)
open NatLitArith (natE zeroE succE)
open QuotientReduction (TelArgs)
open LoopTerms (openTwo)
open LoopValues (close)
open _root_.Lean (DefinitionSafety)

namespace RoundArguments

variable {t : Theory} {U k : Nat} {s : DefinitionSafety} {Γ Δ Ξ : List LocalDecl}
    {d : LocalDecl} {args ds : List Expr} {x y n q g Q l r A : Expr}

theorem extend (change : InstCtx Γ d x k Δ Ξ) (ds : List Expr) :
    InstCtx Γ d x (k+ds.length) (ds.reverse.map .cdecl ++ Δ)
      ((Expr.instTel x k ds).reverse.map .cdecl ++ Ξ) := by
  induction ds generalizing k Δ Ξ with
  | nil => exact change
  | cons a ds ih =>
    rw [List.length_cons,show k + (ds.length+1) = k+1+ds.length by omega,Expr.instTel_cons,
      List.reverse_cons,List.reverse_cons,List.map_append,List.map_append,List.append_assoc,List.append_assoc]
    exact ih change.succ

theorem size (values : TelArgs t U s Γ ds args) : ds.length = args.length := by
  induction values with
  | nil => rfl
  | cons _ _ ih => rw [Expr.length_instTel] at ih; exact congrArg Nat.succ ih

theorem supply (closed : EnvClosed t.visible t.equations) (values : TelArgs t U s Γ ds args)
    (value : Revision.Derives t U s (ds.reverse.map .cdecl ++ Γ) l r A) :
    Revision.Derives t U s Γ (close args l) (close args r) (close args A) := by
  simp only [LoopValues.successive]
  induction values generalizing l r A with
  | nil => exact value
  | @cons a ds x xs typed rest ih =>
    rw [List.reverse_cons,List.map_append,List.append_assoc] at value
    have move := extend (InstCtx.zero (Γ₀ := Γ) (d₀ := .cdecl a) (e₀ := x)) ds
    have same := size rest
    rw [Expr.length_instTel] at same
    have step := value.supply closed (d := .cdecl a) typed move
    rw [Nat.zero_add,same] at step
    exact ih step

theorem result (k : Nat) (Q n x : Expr) :
    openTwo k Q n x = guard (Q.liftN k 2) n x := by
  rw [openTwo,Expr.inst_inst_zero,Expr.inst_lift_self]
  rfl

theorem domain (ok : Basis t U s Γ) (fn : Revision.Derives t U s Γ g g (loopType Q))
    (move : LiftCtx k 0 Γ Δ) (count : Revision.Derives t U s Δ n n natE)
    (operand : Revision.Derives t U s Δ x x natE) :
    ∃ h B, Revision.Derives t U s Δ h h (.forallE (openTwo k Q n x) B) := by
  have worker := fn.weakN ok.closed move
  have canon : Revision.Derives t U s Δ (g.liftN k) (g.liftN k) (loopType (Q.liftN k 2)) := by
    change Revision.Derives _ _ _ _ _ _
      (.forallE natE (.forallE natE (.forallE natE (.forallE (Q.lift.liftN k 3) natE)))) at worker
    rw [Expr.lift,Expr.liftN_liftN_comm Q 1 k 0 2 (by decide)] at worker
    exact worker
  rw [result]
  exact ⟨_,_,ConditionalRounds.applied canon count operand (ok.zero.weakN ok.closed move)⟩

abbrev onTwo (Q v : Expr) := openTwo 2 Q (succE (.bvar 0)) v
abbrev onThree (Q : Expr) := openTwo 3 Q (succE (.bvar 1)) (succE (.bvar 0))

theorem closed_two (Q x n v : Expr) :
    ((onTwo Q v).inst x 1).inst n = guard Q (succE n) (close [x,n] v) := by
  have atArgs := LoopValues.open_two [x,n] Q (succE (.bvar 0)) v
  rw [LoopValues.successive,LoopTerms.two_closed] at atArgs
  exact atArgs

theorem closed_three (Q y n x : Expr) :
    (((onThree Q).inst y 2).inst n 1).inst x = guard Q (succE n) (succE x) := by
  have atArgs := LoopValues.open_two [y,n,x] Q (succE (.bvar 1)) (succE (.bvar 0))
  rw [LoopValues.successive,LoopTerms.two_closed] at atArgs
  exact atArgs

theorem two_then_proof (v : Expr) (operand : Revision.Derives t U s Γ x x natE)
    (count : Revision.Derives t U s Γ n n natE)
    (proof : Revision.Derives t U s Γ q q (guard Q (succE n) (close [x,n] v))) :
    TelArgs t U s Γ [natE,natE,onTwo Q v] [x,n,q] := by
  rw [← closed_two] at proof
  exact .cons operand (.cons count (.cons proof .nil))

theorem before_last (operand : Revision.Derives t U s Γ x x natE)
    (count : Revision.Derives t U s Γ n n natE)
    (proof : Revision.Derives t U s Γ q q (guard Q (succE n) (succE x)))
    (right : Revision.Derives t U s Γ y y natE) :
    TelArgs t U s Γ [natE,natE,onTwo Q (succE (.bvar 1)),natE] [x,n,q,y] := by
  have typed : Revision.Derives t U s Γ q q (((onTwo Q (succE (.bvar 1))).inst x 1).inst n) := by
    rw [closed_two]
    exact proof
  exact .cons operand (.cons count (.cons typed (.cons right .nil)))

theorem three_then_proof (right : Revision.Derives t U s Γ y y natE)
    (count : Revision.Derives t U s Γ n n natE) (operand : Revision.Derives t U s Γ x x natE)
    (proof : Revision.Derives t U s Γ q q (guard Q (succE n) (succE x))) :
    TelArgs t U s Γ [natE,natE,natE,onThree Q] [y,n,x,q] := by
  rw [← closed_three Q y n x] at proof
  exact .cons right (.cons count (.cons operand (.cons proof .nil)))

end RoundArguments
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
