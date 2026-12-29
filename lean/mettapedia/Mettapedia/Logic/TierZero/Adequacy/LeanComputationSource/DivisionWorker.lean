module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RepetitionPremises
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.GuardedCalls

/-!
# The two proof domains of a division worker

The worker receives the divisor, its positivity witness, the bound,
the dividend and a bound witness. Only the numeric arguments occur
in the last domain. The two fresh witnesses can be introduced at
domains of actual partial applications of the worker.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.LiteralFunctions (Basis unary)
open NatLitArith (natE succE)
open LoopTerms (openOne openThree)
open ValueOperations (supplied)
open _root_.Lean (DefinitionSafety)

namespace DivisionWorker

def typeOf (P Q : Expr) :=
  Expr.forallE natE (.forallE P (.forallE natE (.forallE natE (.forallE (Q.liftN 1 2) natE))))

def divisor (P : Expr) := openOne 2 P (.bvar 1)

def bound (Q : Expr) := openThree 4 Q (.bvar 3) (succE (.bvar 0)) (.bvar 2)

abbrev before (Γ : List LocalDecl) (P y x : Expr) :=
  LocalDecl.cdecl natE :: .cdecl (divisor P) :: supplied Γ y x

abbrev body (Γ : List LocalDecl) (P Q y x : Expr) := LocalDecl.cdecl (bound Q) :: before Γ P y x

variable {t : Theory} {U k : Nat} {s : DefinitionSafety} {Γ Δ : List LocalDecl}
    {f g x y p n q P Q : Expr}

theorem order (k : Nat) (Q y n x : Expr) :
    openThree k Q y n x = (((Q.liftN k 3).inst y 2).inst n 1).inst x := by
  rw [openThree,Expr.inst_inst_zero _ n.lift y,Expr.inst_inst_zero _ x.lift.lift y 1,
    Expr.inst_lift_self,Revision.BinaryDigits.lift_twice,Expr.inst_inst_zero _ x.lift n,Expr.inst_lift_self]

theorem skip (k : Nat) (Q y p : Expr) :
    (((Q.liftN 1 2).liftN k 4).inst y 3).inst p 2 = (Q.liftN k 3).inst y 2 := by
  rw [Expr.liftN_liftN_comm Q 1 k 2 3 (by decide),
    ← Expr.liftN_inst_lo _ y 1 2 2 (by decide),
    Expr.inst_liftN_gap _ p 0 2 2 (by decide) (by decide),Expr.liftN_zero]

theorem shift (P : Expr) : (divisor P).lift.lift = openOne 4 P (.bvar 3) := by
  rw [divisor,Expr.lift,Expr.lift,Expr.liftN_liftN_merge _ 1 1 0 0 (by decide) (by decide),
    openOne,openOne,Expr.liftN_inst_hi _ _ 2 0 0,Expr.liftN_liftN_merge _ 2 2 1 1 (by decide) (by decide)]
  rfl

theorem partial_call (ok : Basis t U s Γ) (fn : Revision.Derives t U s Γ g g (typeOf P Q))
    (move : LiftCtx k 0 Γ Δ)
    (div : Revision.Derives t U s Δ y y natE)
    (pos : Revision.Derives t U s Δ p p (openOne k P y))
    (count : Revision.Derives t U s Δ n n natE)
    (arg : Revision.Derives t U s Δ x x natE) :
    ∃ h B, Revision.Derives t U s Δ h h (.forallE (openThree k Q y n x) B) := by
  have call := Revision.Derives.appDF (.appDF (.appDF (.appDF (fn.weakN ok.closed move) div) pos) count) arg
  change Revision.Derives _ _ _ _ _ _ (.forallE
    (((((Q.liftN 1 2).liftN k 4).inst y 3).inst p 2).inst n 1 |>.inst x) natE) at call
  rw [skip,← order] at call
  exact ⟨_,_,call⟩

theorem first_domain (ok : Basis t U s Γ) (fn : Revision.Derives t U s Γ g g (typeOf P Q)) (y x : Expr) :
    ∃ h B, Revision.Derives t U s (supplied Γ y x) h h (.forallE (divisor P) B) := by
  have move : LiftCtx 2 0 Γ (supplied Γ y x) := .zero [.ldecl natE x.lift,.ldecl natE y] rfl
  have div : Revision.Derives t U s (supplied Γ y x) (.bvar 1) (.bvar 1) natE :=
    .bvar (.succ .zeroL)
  exact ⟨_,_,.appDF (fn.weakN ok.closed move) div⟩

theorem last_domain (ok : Basis t U s Γ) (fn : Revision.Derives t U s Γ g g (typeOf P Q)) (y x : Expr) :
    ∃ h B, Revision.Derives t U s (before Γ P y x) h h (.forallE (bound Q) B) := by
  have move : LiftCtx 4 0 Γ (before Γ P y x) :=
    .zero [.cdecl natE,.cdecl (divisor P),.ldecl natE x.lift,.ldecl natE y] rfl
  have form : Basis t U s (before Γ P y x) :=
    ⟨ok.closed,ok.nat,ok.zero.weakN ok.closed move,ok.succ.weakN ok.closed move⟩
  refine partial_call (p := .bvar 1) (y := .bvar 3) (n := succE (.bvar 0)) (x := .bvar 2)
    ok fn move (.bvar (.succ (.succ (.succ .zeroL)))) ?_ (unary form.succ (.bvar .zeroC))
      (.bvar (.succ (.succ .zeroL)))
  rw [← shift]
  exact .bvar (.succ .zeroC)

end DivisionWorker
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
