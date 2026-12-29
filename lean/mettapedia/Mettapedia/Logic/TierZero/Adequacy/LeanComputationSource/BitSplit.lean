module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BitTable
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The low bit and the remaining number

One fresh operand is shared by the bit test and the quotient.
Instantiating that variable compares the method's own functions
with remainder and division at two, in the caller's context.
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

open Spec.Revision.LiteralFunctions (twice)
open Elimination (inside under)
open HalvesReading (lowAt highAt)
open NumericEquations (Comparison Evaluation)

variable {e d m : TermAt N Ω} {low high : TermAt N (expr :: Ω)} {E D M : Expr}
    (ok : Family R i) (path : Route R.places other U R.names R.root env hs Γ)
    (ctx : R.Context env hs Γ (reading R other)) (display : Display R other env h t z s)
include ok path ctx display

theorem separate (ty : Word R.places other U R.names env b B)
    (eq : Word R.places other U R.names env e E)
    (div : Word R.places other U R.names env d D)
    (mod : Word R.places other U R.names env m M)
    (compare : Comparison R.theory U R.safety Γ E B Y F F)
    (division : Evaluation R.theory U R.safety Γ D Nat.div)
    (residue : Evaluation R.theory U R.safety Γ M Nat.mod)
    (digit : R.Strong (reading R other) ⟨expr::Ω,inside hs t,
      convert low (lowAt noSorts (under e) (under m) (under s) (under z)) (under b)⟩)
    (half : R.Strong (reading R other) ⟨expr::Ω,inside hs t,
      convert high (highAt noSorts (under d) (under s) (under z)) (under t)⟩) :
    ∃ L H, Word R.places other U R.names env.push low L ∧ Word R.places other U R.names env.push high H ∧
      ConditionalRounds.Split R.theory U R.safety Γ B Y F E D M (fun v => L.inst v) (fun v => H.inst v) := by
  have one := ValueOperations.extend_nat ok ctx display.natural
  have place := path.next display.natural
  have atLow := R.use digit place one
  have atHigh := R.use half place one
  obtain ⟨L,_,_,l,_⟩ := id atLow
  obtain ⟨H,_,_,h,_⟩ := id atHigh
  have suc := display.succ.lift
  have start := Word.app suc display.zero.lift
  have two := Word.app suc start
  have sx := Word.app suc (fresh R.places other U R.names env)
  have last := Word.app (Word.app mod.lift sx) two
  have question := Word.app (Word.app eq.lift last) start
  have rest := Word.app (Word.app div.lift sx) two
  have lowEq := ReadbackTerms.interpret one.toState atLow l question ty.lift
  have highEq := ReadbackTerms.interpret one.toState atHigh h rest display.natural.lift
  refine ⟨L,H,l,h,compare,division,residue,?_,?_⟩
  · intro x arg
    have result := lowEq.inst_cdecl ok.installed.closed arg
    change Revision.Derives _ _ _ _ (L.inst x)
      (apply₂ (E.lift.inst x) (apply₂ (M.lift.inst x) (succE (x.liftN 0)) (twice zeroE)) (succE zeroE))
      (B.lift.inst x) at result
    simpa only [Expr.inst_lift_self,Expr.liftN_zero] using result
  · intro x arg
    have result := highEq.inst_cdecl ok.installed.closed arg
    change Revision.Derives _ _ _ _ (H.inst x)
      (apply₂ (D.lift.inst x) (succE (x.liftN 0)) (twice zeroE)) natE at result
    simpa only [Expr.inst_lift_self,Expr.liftN_zero] using result

end
end BitTable
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
