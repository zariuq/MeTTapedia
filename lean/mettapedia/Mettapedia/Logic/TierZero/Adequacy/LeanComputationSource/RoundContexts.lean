module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RoundArguments
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EuclidReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Opening a worker under its proof variable

In a zero branch the proof bounds zero. In a step it bounds a
successor. Both domains come from the same partial worker call.
They can be opened before supplying any of the numeric operands.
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
open Mettapedia.Languages.Lean
open FamilyFormation
open FamilyFormation.WrittenOut (noSorts T)
open Articles (Judged)
open UnseenValues (expr head)
open GuardedPremises (Facts)
open Files (Names)
open FieldIndices (Scope)
open SelectedSpine (TermAt)
open CoreReadback (Book)
open ValueWords (Word Route reading)
open ValueNumbers (Family Display)
open Spec (Expr LocalDecl Revision LiftCtx)
open Spec.NatLitArith (natE zeroE succE)
open Spec.Revision.LiteralFunctions (unary)
open Spec.Revision.CountingProofs (loopType)
open LoopTerms (scopeAt)
open LoopInputs (x₀ x₁)
open Elimination (inside under)
open QuotientMembers (underN pushN)
open ValueOperations (extend_nat previous fresh parameter)
open EuclidReading (operand second third)
open LoopValues (close)

namespace RoundArguments

noncomputable section

abbrev two (Γ : List LocalDecl) := LocalDecl.cdecl natE :: .cdecl natE :: Γ
abbrev three (Γ : List LocalDecl) := LocalDecl.cdecl natE :: two Γ

def value (next : Bool) := if next then succE (.bvar 1) else zeroE

abbrev after_two (Γ : List LocalDecl) (Q : Expr) (next : Bool) :=
  LocalDecl.cdecl (onTwo Q (value next)) :: two Γ

abbrev after_three (Γ : List LocalDecl) (Q : Expr) :=
  LocalDecl.cdecl (onThree Q) :: three Γ

theorem third_lift (a b c u : Expr) : close [a,b,c] u.lift.lift.lift = u := by
  simp only [Expr.lift,Expr.liftN_liftN_merge _ _ _ _ _ (Nat.le_refl _) (Nat.zero_le _)]
  exact LoopValues.lifted [a,b,c] u

theorem fourth_lift (a b c d u : Expr) : close [a,b,c,d] u.lift.lift.lift.lift = u := by
  simp only [Expr.lift,Expr.liftN_liftN_merge _ _ _ _ _ (Nat.le_refl _) (Nat.zero_le _)]
  exact LoopValues.lifted [a,b,c,d] u

variable {N : Type} {U other : Nat} {R : Book N U} {i : N}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω} {env : Scope (Names N) Ω}
    {Γ : List LocalDecl} {t z s : TermAt N Ω} {h : T (Names N) Ω head}
    {q : TermAt N (scopeAt 2 Ω)} {G Q : Expr}
    (ok : Family R i) (path : Route R.places other U R.names R.root env hs Γ)
    (ctx : R.Context env hs Γ (reading R other)) (display : Display R other env h t z s)
    (index : Word R.places other U R.names env.push.push (swapFirst q) Q)
    (fn : Revision.Derives R.theory U R.safety Γ G G (loopType Q))

include ok path ctx display index fn

theorem pair_scope (next : Bool) :
    Route R.places other U R.names R.root (pushN 3 env)
      (second hs next t s z q) (after_two Γ Q next) ∧
    R.Context (pushN 3 env) (second hs next t s z q) (after_two Γ Q next) (reading R other) := by
  have move : LiftCtx 2 0 Γ (two Γ) := .zero [.cdecl natE,.cdecl natE] rfl
  have big : Revision.Derives R.theory U R.safety (two Γ) (value next) (value next) natE := by
    cases next
    · exact ok.installed.basis.zero
    · exact unary ok.installed.basis.succ (.bvar (.succ .zeroC))
  obtain ⟨_,_,known⟩ := domain ok.installed.basis fn move (unary ok.installed.basis.succ (.bvar .zeroC)) big
  have one := extend_nat ok ctx display.natural
  have both := extend_nat ok one display.natural.lift
  have bound := Word.app display.succ.lift.lift (fresh R.places other U R.names env.push)
  have read : Word R.places other U R.names env.push.push
      (operand noSorts next (underN 2 s) (underN 2 z) x₁) (value next) := by
    cases next
    · exact display.zero.lift.lift
    · exact Word.app display.succ.lift.lift (previous R.places other U R.names env)
  have sort := LoopTerms.two_words (n := 2) index bound read
  exact ⟨.next (.next (.next path display.natural) display.natural.lift) sort,parameter both sort known⟩

theorem triple_scope :
    Route R.places other U R.names R.root (pushN 4 env) (third hs t s q) (after_three Γ Q) ∧
    R.Context (pushN 4 env) (third hs t s q) (after_three Γ Q) (reading R other) := by
  have move : LiftCtx 3 0 Γ (three Γ) := .zero [.cdecl natE,.cdecl natE,.cdecl natE] rfl
  obtain ⟨_,_,known⟩ := domain ok.installed.basis fn move
    (unary ok.installed.basis.succ (.bvar (.succ .zeroC))) (unary ok.installed.basis.succ (.bvar .zeroC))
  have one := extend_nat ok ctx display.natural
  have both := extend_nat ok one display.natural.lift
  have all := extend_nat ok both display.natural.lift.lift
  have bound := Word.app display.succ.lift.lift.lift (previous R.places other U R.names env.push)
  have item := Word.app display.succ.lift.lift.lift (fresh R.places other U R.names env.push.push)
  have sort := LoopTerms.two_words (n := 3) index bound item
  exact ⟨.next (.next (.next (.next path display.natural) display.natural.lift)
    display.natural.lift.lift) sort,parameter all sort known⟩

end
end RoundArguments
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
