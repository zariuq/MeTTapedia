module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BitTable
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The two zero cases of the bitwise worker

The test on false and true handles a zero first operand. A
nonzero first operand and a zero second operand use the opposite
cell. Each case discharges the proof at its own index.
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
open Files (Names Issued)
open Ordinary (From)
open FieldIndices (Scope)
open SelectedSpine (TermAt)
open CoreReadback (Book)
open ValueWords (Word Route reading)
open ValueNumbers (Family Display Pair)
open Spec (Expr LocalDecl Revision)
open Spec.NatLitArith (natE zeroE succE)
open Spec.Revision.LiteralFunctions (apply₂)
open Spec.Revision.BinaryDigits (encode choose)
open LoopTerms (scopeAt)
open LoopInputs (x₃ x₂ x₁ x₀)
open QuotientMembers (underN pushN)
open AppliedFamily (appAt)
open EuclidReading (pair)
open HalvesReading (binaryAt selectAt)
open Arithmetic (bit bitTerm)
open LoopJudgments (chosen)
open ValueOperations (Coherent binary_receiver previous fresh)
open CodedDerivations

namespace BitTable

noncomputable section

variable {N : Type} {U other : Nat} {R : Book N U} {i : N}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω} {env : Scope (Names N) Ω}
    {Γ : List LocalDecl} {t z s op c yes no b w : TermAt N Ω} {h : T (Names N) Ω head}
    {j k l : T (Names N) Ω bit} {p q r : TermAt N Ω} {Y F B C W x y : Expr}

open Spec.Revision.CountingProofs (guard loopType)
open ConditionalRounds (call)
open EuclidReading (initialAt second)
open HalvesReading (rightAt)
open LoopValues (close)
open RoundArguments (third_lift)

variable {g : TermAt N Ω} {Qraw : TermAt N (scopeAt 2 Ω)} {G Q O n v : Expr}
    (ok : Family R i) (path : Route R.places other U R.names R.root env hs Γ)
    (ctx : R.Context env hs Γ (reading R other)) (display : Display R other env h t z s)
    (worker : Word R.places other U R.names env g G)
    (index : Word R.places other U R.names env.push.push (swapFirst Qraw) Q)
    (fn : Revision.Derives R.theory U R.safety Γ G G (loopType Q))
    (operator : Word R.places other U R.names env op O)
    (selector : Word R.places other U R.names env c C)
    (positive : Word R.places other U R.names env yes Y) (negative : Word R.places other U R.names env no F)
include ok path ctx display worker index fn operator selector positive negative

theorem left (given : R.Strong (reading R other) ⟨scopeAt 3 Ω,second hs false t s z Qraw,
      convert (initialAt noSorts (underN 3 g) (underN 3 s) (underN 3 z))
        (selectAt noSorts (underN 3 c) (binaryAt noSorts (underN 3 op) (underN 3 no) (underN 3 yes)) x₂
          (underN 3 z)) (underN 3 t)⟩)
    (right : Revision.Derives R.theory U R.safety Γ y y natE)
    (count : Revision.Derives R.theory U R.safety Γ n n natE)
    (proof : Revision.Derives R.theory U R.safety Γ v v (guard Q (succE n) zeroE)) :
    Revision.Derives R.theory U R.safety Γ (call G (succE n) zeroE y v) (choose C (apply₂ O F Y) y zeroE) natE := by
  obtain ⟨place,here⟩ := RoundArguments.pair_scope ok path ctx display index fn false
  have yAt : Word R.places other U R.names (pushN 3 env) x₂ (.bvar 2) := .slot rfl
  have nAt : Word R.places other U R.names (pushN 3 env) x₁ (.bvar 1) := .slot rfl
  have qAt : Word R.places other U R.names (pushN 3 env) x₀ (.bvar 0) := .slot rfl
  have step := Word.app display.succ.lift.lift.lift nAt
  have zero := display.zero.lift.lift.lift
  have bit := Word.app (Word.app operator.lift.lift.lift negative.lift.lift.lift) positive.lift.lift.lift
  have lhs := Word.app (Word.app (Word.app (Word.app worker.lift.lift.lift step) zero) yAt) qAt
  have rhs := Word.app (Word.app (Word.app selector.lift.lift.lift bit) yAt) zero
  have read := ReadbackTerms.interpret here.toState (R.use given place here) lhs rhs display.natural.lift.lift.lift
  have args := RoundArguments.two_then_proof (Q := Q) (q := v) zeroE right count proof
  have result := RoundArguments.supply ok.installed.closed args read
  change Revision.Derives _ _ _ _ (call (close [y,n,v] G.lift.lift.lift) (succE n) zeroE y v)
    (choose (close [y,n,v] C.lift.lift.lift) (apply₂ (close [y,n,v] O.lift.lift.lift)
      (close [y,n,v] F.lift.lift.lift) (close [y,n,v] Y.lift.lift.lift)) y zeroE) natE at result
  simpa only [third_lift] using result

theorem right (given : R.Strong (reading R other) ⟨scopeAt 3 Ω,second hs true t s z Qraw,
      convert (rightAt noSorts (underN 3 g) (underN 3 s) (underN 3 z))
        (selectAt noSorts (underN 3 c) (binaryAt noSorts (underN 3 op) (underN 3 yes) (underN 3 no))
          (appAt noSorts (underN 3 s) x₂) (underN 3 z)) (underN 3 t)⟩)
    (first : Revision.Derives R.theory U R.safety Γ x x natE)
    (count : Revision.Derives R.theory U R.safety Γ n n natE)
    (proof : Revision.Derives R.theory U R.safety Γ v v (guard Q (succE n) (succE x))) :
    Revision.Derives R.theory U R.safety Γ (call G (succE n) (succE x) zeroE v)
      (choose C (apply₂ O Y F) (succE x) zeroE) natE := by
  obtain ⟨place,here⟩ := RoundArguments.pair_scope ok path ctx display index fn true
  have xAt : Word R.places other U R.names (pushN 3 env) x₂ (.bvar 2) := .slot rfl
  have nAt : Word R.places other U R.names (pushN 3 env) x₁ (.bvar 1) := .slot rfl
  have qAt : Word R.places other U R.names (pushN 3 env) x₀ (.bvar 0) := .slot rfl
  have step := Word.app display.succ.lift.lift.lift nAt
  have sx := Word.app display.succ.lift.lift.lift xAt
  have zero := display.zero.lift.lift.lift
  have bit := Word.app (Word.app operator.lift.lift.lift positive.lift.lift.lift) negative.lift.lift.lift
  have lhs := Word.app (Word.app (Word.app (Word.app worker.lift.lift.lift step) sx) zero) qAt
  have rhs := Word.app (Word.app (Word.app selector.lift.lift.lift bit) sx) zero
  have read := ReadbackTerms.interpret here.toState (R.use given place here) lhs rhs display.natural.lift.lift.lift
  have args := RoundArguments.two_then_proof (Q := Q) (q := v) (succE (.bvar 1)) first count proof
  have result := RoundArguments.supply ok.installed.closed args read
  change Revision.Derives _ _ _ _ (call (close [x,n,v] G.lift.lift.lift) (succE n) (succE x) zeroE v)
    (choose (close [x,n,v] C.lift.lift.lift) (apply₂ (close [x,n,v] O.lift.lift.lift)
      (close [x,n,v] Y.lift.lift.lift) (close [x,n,v] F.lift.lift.lift)) (succE x) zeroE) natE at result
  simpa only [third_lift] using result

end
end BitTable
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
