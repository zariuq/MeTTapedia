module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DivisionData
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Opening the two conditional scopes of repeated subtraction

The outer guard asks about positivity. The inner guard compares the
divisor with the current dividend. Only the two compared variables
are interpreted by local definitions. The intervening proof and
bound are introduced in the order of the worker telescope.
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
open AppliedFamily (appAt)
open Elimination (under)
open QuotientMembers (underN pushN)
open LoopTerms (scopeAt useOne useThree reverseThree)
open LoopInputs (x₄ x₃ x₂ x₁ x₀)
open ValueWords (Word Route reading)
open ValueNumbers (Family Pair Display)
open Spec (Expr LocalDecl Revision)
open Spec.NatLitArith (natE zeroE succE)
open Spec.Revision.RepeatedSubtraction (View)

namespace DivisionWorker

noncomputable section

variable {N : Type} {U other : Nat} {R : Book N U}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω} {env : Scope (Names N) Ω}
    {Γ : List LocalDecl} {h : T (Names N) Ω head} {t z s g : TermAt N Ω}
    {W K p : TermAt N (expr :: Ω)} {q : TermAt N (scopeAt 3 Ω)}
    {A X : Expr} {v : View} {k : Nat} {a : TermAt N (scopeAt k Ω)}

open Spec.Revision.LiteralFunctions (apply₂ unary)
open ValueOperations (Stable previous fresh supplied arguments outer inner assuming parameter extend_nat)

variable {i : N} {e w b : TermAt N Ω} {E B G P Q W' y x : Expr}
    (ok : Family R i) (stable : Stable R) (path : Route R.places other U R.names R.root env hs Γ)
    (ctx : R.Context env hs Γ (reading R other)) (display : Display R other env h t z s)
    (compare : Word R.places other U R.names env e E) (ty : Word R.places other U R.names env b B)
    (answer : Word R.places other U R.names env w W')

include ok stable path ctx display compare ty answer

theorem start (div : Revision.Derives R.theory U R.safety Γ y y natE)
    (arg : Revision.Derives R.theory U R.safety Γ x x natE)
    (test : Revision.Derives R.theory U R.safety Γ (apply₂ E (succE zeroE) y) W' B) :
    Route R.places other U R.names R.root env.push.push
      (RepetitionReading.entry hs t e s z w b) (supplied Γ y x) ∧
    R.Context env.push.push (RepetitionReading.entry hs t e s z w b) (supplied Γ y x) (reading R other) := by
  have above := previous R.places other U R.names env
  have one := Word.app display.succ.lift.lift display.zero.lift.lift
  have context := arguments ok ctx display.natural div arg
  have transported := (test.weak ok.installed.closed (.ldecl natE y)).weak ok.installed.closed (.ldecl natE x.lift)
  have typed : Revision.Derives R.theory U R.safety (supplied Γ y x) (succE zeroE) (succE zeroE) natE :=
    unary ok.installed.basis.succ ok.installed.basis.zero
  have decided := stable.binary ok context E.lift.lift B.lift.lift typed (outer ok.installed.basis y x) transported
  have guard : Pair R other env.push.push (supplied Γ y x)
      (appAt noSorts (appAt noSorts (underN 2 e) (appAt noSorts (underN 2 s) (underN 2 z))) x₁)
      (underN 2 w) (underN 2 b) :=
    ⟨_,_,_,Word.app (Word.app compare.lift.lift one) above,answer.lift.lift,ty.lift.lift,decided⟩
  exact ⟨.guarded (.assign path display.natural) display.natural.lift,assuming ok context guard⟩

theorem repeatAt (worker : Worker R other env Γ g p q G P Q)
    (div : Revision.Derives R.theory U R.safety Γ y y natE)
    (arg : Revision.Derives R.theory U R.safety Γ x x natE)
    (test : Revision.Derives R.theory U R.safety Γ (apply₂ E y x) W' B) :
    Route R.places other U R.names R.root (pushN 5 env)
      (RepetitionReading.cycle hs t e s w b p q) (body Γ P Q y x) ∧
    R.Context (pushN 5 env) (RepetitionReading.cycle hs t e s w b p q) (body Γ P Q y x) (reading R other) := by
  have context := arguments ok ctx display.natural div arg
  have transported := (test.weak ok.installed.closed (.ldecl natE y)).weak ok.installed.closed (.ldecl natE x.lift)
  have decided := stable.binary ok context E.lift.lift B.lift.lift (outer ok.installed.basis y x) (inner y x)
    transported
  have positive := LoopTerms.one_word (n := 2) worker.positive (previous R.places other U R.names env)
  obtain ⟨_,_,domain⟩ := first_domain ok.installed.basis worker.typed y x
  have withProof := parameter context positive domain
  have withBound := extend_nat ok withProof display.natural.lift.lift.lift
  have yAt : Word R.places other U R.names (pushN 4 env) x₃ (.bvar 3) := .slot rfl
  have xAt : Word R.places other U R.names (pushN 4 env) x₂ (.bvar 2) := .slot rfl
  have atNext := Word.app display.succ.lift.lift.lift.lift (fresh R.places other U R.names (pushN 3 env))
  have late := LoopTerms.three_words (n := 4) worker.indexed yAt atNext xAt
  obtain ⟨_,_,final⟩ := last_domain ok.installed.basis worker.typed y x
  have all := parameter withBound late final
  have lifted := ((decided.weak ok.installed.closed (.cdecl (divisor P))).weak ok.installed.closed
    (.cdecl natE)).weak ok.installed.closed (.cdecl (bound Q))
  have first : Word R.places other U R.names (pushN 5 env) x₄ (.bvar 4) := .slot rfl
  have second : Word R.places other U R.names (pushN 5 env) x₃ (.bvar 3) := .slot rfl
  have guard : Pair R other (pushN 5 env) (body Γ P Q y x)
      (appAt noSorts (appAt noSorts (underN 5 e) x₄) x₃) (underN 5 w) (underN 5 b) :=
    ⟨_,_,_,Word.app (Word.app compare.lift.lift.lift.lift.lift first) second,
      answer.lift.lift.lift.lift.lift,ty.lift.lift.lift.lift.lift,lifted⟩
  refine ⟨?_,assuming ok all guard⟩
  exact .guardedBinder (.next (.next (.assign (.assign path display.natural) display.natural.lift)
    positive) display.natural.lift.lift.lift) late

end
end DivisionWorker
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
