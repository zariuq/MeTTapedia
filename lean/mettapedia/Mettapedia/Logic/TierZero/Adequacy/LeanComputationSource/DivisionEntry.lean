module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DivisionGuards
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The two entry branches of repeated subtraction

Reading the negative branch at divisor zero first recovers the open
function itself. Reading the positive branch at arbitrary arguments
recovers both proof witnesses and the call at the actual bound.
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

include ok stable path ctx display compare ty answer

open RepetitionReading (entry wrapperAt initialAt)
open ValueOperations (binary_receiver lower lower_app lower_lift lower_const lower_outer lower_inner)
open LoopTerms (openOne openThree)
open Spec.Revision.LiteralFunctions (one)

variable {f : TermAt N Ω} {F yes : Expr} {a₁ a₂ : TermAt N (scopeAt 2 Ω)}

theorem wrapper (check : NumericEquations.Comparison R.theory U R.safety Γ E B yes yes W')
    (outside : R.Strong (reading R other) ⟨scopeAt 2 Ω,entry hs t e s z w b,
      convert (wrapperAt noSorts (underN 2 f)) (useOne 2 W x₀) (underN 2 t)⟩) :
    ∃ F, Word R.places other U R.names env f F := by
  obtain ⟨place,openAt⟩ := start ok stable path ctx display compare ty answer
    ok.installed.basis.zero ok.installed.basis.zero
    (ConditionalNumbers.gt ok.installed.basis check (one ok.installed.basis)
      (ok.installed.basis.constructor 0).symm (by decide))
  obtain ⟨_,both⟩ := binary_receiver (R.use outside place openAt)
  obtain ⟨_,first⟩ := ValueOperations.before both
  exact ValueOperations.before first

theorem outside (choice : Observe R other env v W K) (fn : Word R.places other U R.names env f F)
    (given : R.Strong (reading R other) ⟨scopeAt 2 Ω,entry hs t e s z w b,
      convert (wrapperAt noSorts (underN 2 f)) (useOne 2 W x₀) (underN 2 t)⟩)
    (div : Revision.Derives R.theory U R.safety Γ y y natE)
    (arg : Revision.Derives R.theory U R.safety Γ x x natE)
    (test : Revision.Derives R.theory U R.safety Γ (apply₂ E (succE zeroE) y) W' B) :
    Revision.Derives R.theory U R.safety Γ (apply₂ F x y) (v.stop x) natE := by
  obtain ⟨place,openAt⟩ := start ok stable path ctx display compare ty answer div arg test
  have above := previous R.places other U R.names env
  have newest := fresh R.places other U R.names env.push
  have lhs := Word.app (Word.app fn.lift.lift newest) above
  have rhs := choice.stop (k := 2) newest
  have read := ReadbackTerms.interpret openAt.toState (R.use given place openAt) lhs rhs display.natural.lift.lift
  have result := ValueOperations.discharge ok.installed.basis div arg read
  cases v <;> simpa only [apply₂,View.stop,zeroE,lower_app,lower_lift,lower_outer,lower_inner,lower_const] using result

omit ok stable path ctx display compare ty answer in
theorem lower_positive (P y x : Expr) : lower (divisor P) y x = P.inst y := by
  rw [LoopValues.lower,LoopValues.successive]
  exact close_divisor P y x

omit ok stable path ctx display compare ty answer in
theorem lower_bound (Q y x : Expr) :
    lower (openThree 2 Q (.bvar 1) (succE (.bvar 0)) (.bvar 0)) y x = openThree 0 Q y (succE x) x := by
  rw [LoopValues.lower]
  exact LoopValues.open_three [y,x] Q (.bvar 1) (succE (.bvar 0)) (.bvar 0)

theorem enter (worker : Worker R other env Γ g p q G P Q) (fn : Word R.places other U R.names env f F)
    (firstProof : R.Strong (reading R other) ⟨scopeAt 2 Ω,entry hs t e s z w b,
      convert a₁ a₁ (useOne 2 p x₁)⟩)
    (secondProof : R.Strong (reading R other) ⟨scopeAt 2 Ω,entry hs t e s z w b,
      convert a₂ a₂ (useThree 2 q x₁ (appAt noSorts (underN 2 s) x₀) x₀)⟩)
    (beginCall : R.Strong (reading R other) ⟨scopeAt 2 Ω,entry hs t e s z w b,
      convert (wrapperAt noSorts (underN 2 f)) (initialAt noSorts (underN 2 g) a₁ (underN 2 s) a₂) (underN 2 t)⟩)
    (div : Revision.Derives R.theory U R.safety Γ y y natE)
    (arg : Revision.Derives R.theory U R.safety Γ x x natE)
    (test : Revision.Derives R.theory U R.safety Γ (apply₂ E (succE zeroE) y) W' B) :
    ∃ i j, Revision.Derives R.theory U R.safety Γ i i (P.inst y) ∧
      Revision.Derives R.theory U R.safety Γ j j (openThree 0 Q y (succE x) x) ∧
      Revision.Derives R.theory U R.safety Γ (apply₂ F x y)
        (Revision.RepeatedSubtraction.run G y i (succE x) x j) natE := by
  obtain ⟨place,openAt⟩ := start ok stable path ctx display compare ty answer div arg test
  have above := previous R.places other U R.names env
  have newest := fresh R.places other U R.names env.push
  have sx := Word.app display.succ.lift.lift newest
  obtain ⟨i,_,wi,ti,di⟩ := ReadbackTerms.diagonal openAt.toState (R.use firstProof place openAt)
  obtain ⟨j,_,wj,tj,dj⟩ := ReadbackTerms.diagonal openAt.toState (R.use secondProof place openAt)
  obtain rfl := Word.unique ti (LoopTerms.one_word (n := 2) worker.positive above) openAt.distinct
  obtain rfl := Word.unique tj (LoopTerms.three_words (n := 2) worker.indexed above sx newest) openAt.distinct
  have lhs := Word.app (Word.app fn.lift.lift newest) above
  have rhs := Word.app (Word.app (Word.app (Word.app (Word.app worker.name.lift.lift above) wi) sx) newest) wj
  have read := ReadbackTerms.interpret openAt.toState (R.use beginCall place openAt) lhs rhs display.natural.lift.lift
  refine ⟨lower i y x,lower j y x,?_,?_,?_⟩
  · rw [← lower_positive P y x]
    exact ValueOperations.discharge ok.installed.basis div arg di
  · rw [← lower_bound Q y x]
    exact ValueOperations.discharge ok.installed.basis div arg dj
  · have result := ValueOperations.discharge ok.installed.basis div arg read
    simpa only [Revision.RepeatedSubtraction.run,apply₂,succE,Spec.NatLitArith.succC,
      lower_app,lower_lift,lower_outer,lower_inner,lower_const] using result

end
end DivisionWorker
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
