module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DivisionGuards
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Stopping and continuing repeated subtraction

Read the typed call at the old bound. In the continuing branch
the new proof has the type indexed by the subtraction itself.
All five local operands are discharged in the same order in the
proof, the recursive call and its result.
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
open UnseenValues (expr head convert)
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

open LoopValues (close)
open LoopTerms (openThree)
open RepetitionReading (cycle currentAt recurseAt diffAt)
open Spec.Revision.RepeatedSubtraction (View)

variable {u : TermAt N Ω} {c : TermAt N (scopeAt 5 Ω)} {D a₁ a₂ n C : Expr}

abbrev insideFive (G : Expr) := G.lift.lift.lift.lift.lift

abbrev current (G : Expr) :=
  Revision.RepeatedSubtraction.run (insideFive G) (.bvar 4) (.bvar 2) (succE (.bvar 1)) (.bvar 3) (.bvar 0)

abbrev diff (D : Expr) := apply₂ (insideFive D) (.bvar 3) (.bvar 4)

abbrev recur (G D c : Expr) :=
  Revision.RepeatedSubtraction.run (insideFive G) (.bvar 4) (.bvar 2) (.bvar 1) (diff D) c

theorem call_word (worker : Worker R other env Γ g p q G P Q)
    (showAt : Display R other env h t z s) :
    Word R.places other U R.names (pushN 5 env) (currentAt noSorts (underN 5 g) (underN 5 s)) (current G) := by
  have yAt : Word R.places other U R.names (pushN 5 env) x₄ (.bvar 4) := .slot rfl
  have xAt : Word R.places other U R.names (pushN 5 env) x₃ (.bvar 3) := .slot rfl
  have pAt : Word R.places other U R.names (pushN 5 env) x₂ (.bvar 2) := .slot rfl
  have nAt : Word R.places other U R.names (pushN 5 env) x₁ (.bvar 1) := .slot rfl
  have qAt : Word R.places other U R.names (pushN 5 env) x₀ (.bvar 0) := .slot rfl
  have step := Word.app showAt.succ.lift.lift.lift.lift.lift nAt
  exact Word.app (Word.app (Word.app (Word.app (Word.app worker.name.lift.lift.lift.lift.lift
    yAt) pAt) step) xAt) qAt

theorem current_out (G y x p n q : Expr) :
    close [y,x,p,n,q] (current G) = Revision.RepeatedSubtraction.run G y p (succE n) x q := by
  change Revision.RepeatedSubtraction.run (close [y,x,p,n,q] (insideFive G)) y p (succE n) x q = _
  rw [insideFive,raised]

theorem diff_out (D y x p n q : Expr) :
    close [y,x,p,n,q] (diff D) = apply₂ D x y := by
  change apply₂ (close [y,x,p,n,q] (insideFive D)) x y = _
  rw [insideFive,raised]

theorem next_bound (Q D y x p n q : Expr) :
    close [y,x,p,n,q] (openThree 5 Q (.bvar 4) (.bvar 1) (diff D)) =
      openThree 0 Q y n (apply₂ D x y) := by
  rw [← diff_out D y x p n q]
  exact LoopValues.open_three [y,x,p,n,q] Q (.bvar 4) (.bvar 1) (diff D)

theorem recur_out (G D c y x p n q : Expr) (v : View) :
    close [y,x,p,n,q] (v.next (recur G D c)) =
      v.next (Revision.RepeatedSubtraction.run G y p n (apply₂ D x y) (close [y,x,p,n,q] c)) := by
  have shift : close [y,x,p,n,q] (v.next (recur G D c)) = v.next (close [y,x,p,n,q] (recur G D c)) := by
    cases v <;> rfl
  rw [shift,← diff_out D y x p n q]
  change v.next (Revision.RepeatedSubtraction.run (close [y,x,p,n,q] (insideFive G)) y p n
    (close [y,x,p,n,q] (diff D)) (close [y,x,p,n,q] c)) = _
  rw [insideFive,raised]

include ok stable path ctx display compare ty answer

theorem finish (worker : Worker R other env Γ g p q G P Q) (choice : Observe R other env v W K)
    (given : R.Strong (reading R other) ⟨scopeAt 5 Ω,cycle hs t e s w b p q,
      convert (currentAt noSorts (underN 5 g) (underN 5 s)) (useOne 5 W x₃) (underN 5 t)⟩)
    (div : Revision.Derives R.theory U R.safety Γ y y natE)
    (arg : Revision.Derives R.theory U R.safety Γ x x natE)
    (positive : Revision.Derives R.theory U R.safety Γ a₁ a₁ (P.inst y))
    (count : Revision.Derives R.theory U R.safety Γ n n natE)
    (proof : Revision.Derives R.theory U R.safety Γ a₂ a₂ (openThree 0 Q y (succE n) x))
    (test : Revision.Derives R.theory U R.safety Γ (apply₂ E y x) W' B) :
    Revision.Derives R.theory U R.safety Γ
      (Revision.RepeatedSubtraction.run G y a₁ (succE n) x a₂) (v.stop x) natE := by
  obtain ⟨place,openAt⟩ := repeatAt ok stable path ctx display compare ty answer worker div arg test
  have xAt : Word R.places other U R.names (pushN 5 env) x₃ (.bvar 3) := .slot rfl
  have read := ReadbackTerms.interpret openAt.toState (R.use given place openAt) (call_word worker display)
    (choice.stop (k := 5) xAt) display.natural.lift.lift.lift.lift.lift
  have result := supply ok.installed.basis div arg positive count proof read
  rw [current_out] at result
  cases v <;> exact result

theorem again (worker : Worker R other env Γ g p q G P Q) (choice : Observe R other env v W K)
    (subtract : Word R.places other U R.names env u D)
    (ready : R.Strong (reading R other) ⟨scopeAt 5 Ω,cycle hs t e s w b p q,
      convert c c (useThree 5 q x₄ x₁ (diffAt noSorts (underN 5 u)))⟩)
    (given : R.Strong (reading R other) ⟨scopeAt 5 Ω,cycle hs t e s w b p q,
      convert (currentAt noSorts (underN 5 g) (underN 5 s))
        (useOne 5 K (recurseAt noSorts (underN 5 g) (underN 5 u) c)) (underN 5 t)⟩)
    (div : Revision.Derives R.theory U R.safety Γ y y natE)
    (arg : Revision.Derives R.theory U R.safety Γ x x natE)
    (positive : Revision.Derives R.theory U R.safety Γ a₁ a₁ (P.inst y))
    (count : Revision.Derives R.theory U R.safety Γ n n natE)
    (proof : Revision.Derives R.theory U R.safety Γ a₂ a₂ (openThree 0 Q y (succE n) x))
    (test : Revision.Derives R.theory U R.safety Γ (apply₂ E y x) W' B) :
    ∃ c', Revision.Derives R.theory U R.safety Γ c' c' (openThree 0 Q y n (apply₂ D x y)) ∧
      Revision.Derives R.theory U R.safety Γ (Revision.RepeatedSubtraction.run G y a₁ (succE n) x a₂)
        (v.next (Revision.RepeatedSubtraction.run G y a₁ n (apply₂ D x y) c')) natE := by
  obtain ⟨place,openAt⟩ := repeatAt ok stable path ctx display compare ty answer worker div arg test
  have yAt : Word R.places other U R.names (pushN 5 env) x₄ (.bvar 4) := .slot rfl
  have xAt : Word R.places other U R.names (pushN 5 env) x₃ (.bvar 3) := .slot rfl
  have pAt : Word R.places other U R.names (pushN 5 env) x₂ (.bvar 2) := .slot rfl
  have nAt : Word R.places other U R.names (pushN 5 env) x₁ (.bvar 1) := .slot rfl
  have δ := Word.app (Word.app subtract.lift.lift.lift.lift.lift xAt) yAt
  obtain ⟨C,_,wc,tc,dc⟩ := ReadbackTerms.diagonal openAt.toState (R.use ready place openAt)
  obtain rfl := Word.unique tc (LoopTerms.three_words (n := 5) worker.indexed yAt nAt δ) openAt.distinct
  have next : Word R.places other U R.names (pushN 5 env) (recurseAt noSorts (underN 5 g) (underN 5 u) c)
      (recur G D C) :=
    Word.app (Word.app (Word.app (Word.app (Word.app worker.name.lift.lift.lift.lift.lift yAt) pAt) nAt) δ) wc
  have read := ReadbackTerms.interpret openAt.toState (R.use given place openAt) (call_word worker display)
    (choice.next (k := 5) next) display.natural.lift.lift.lift.lift.lift
  have allowable := supply ok.installed.basis div arg positive count proof dc
  have result := supply ok.installed.basis div arg positive count proof read
  refine ⟨close [y,x,a₁,n,a₂] C,?_,?_⟩
  · rw [← next_bound Q D y x a₁ n a₂]
    exact allowable
  · rw [current_out,recur_out] at result
    exact result

end
end DivisionWorker
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
