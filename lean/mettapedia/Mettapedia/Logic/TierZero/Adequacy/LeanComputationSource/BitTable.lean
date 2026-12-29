module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HalvesPremises
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RoundContexts
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CommonPremises
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading the four cells and the selector equations

The operator is recovered from the false/false comparison and
the selector from its first branch at fresh operands. Each of the
other three answers is identified by its own choice judgment.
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

theorem cell (ctx : R.Context env hs Γ (reading R other))
    (positive : Word R.places other U R.names env yes Y) (negative : Word R.places other U R.names env no F)
    (pick : From (Issued R.old) ⟨Ω,hs,chosen j yes no w⟩) :
    ∃ d : Bool, j = bitTerm d ∧ Word R.places other U R.names env w (encode Y F d) := by
  obtain ⟨d,rfl,rfl⟩ := (ChosenBit.exact_choice ctx.locals).mp pick
  refine ⟨d,rfl,?_⟩
  cases d
  · exact negative
  · exact positive

theorem selector_word
    (input : Pair R other env.push.push (RoundArguments.two Γ)
      (selectAt noSorts (underN 2 c) (underN 2 w) x₁ x₀) x₁ (underN 2 t)) :
    ∃ C, Word R.places other U R.names env c C := by
  obtain ⟨_,applied⟩ := binary_receiver input
  cases applied with
  | app fn _ =>
    obtain ⟨_,first⟩ := ValueOperations.before fn
    exact ValueOperations.before first

variable (ok : Family R i) (path : Route R.places other U R.names R.root env hs Γ)
    (ctx : R.Context env hs Γ (reading R other)) (display : Display R other env h t z s)
include ok path ctx display

theorem select (a : Bool) (fn : Word R.places other U R.names env c C)
    (which : Word R.places other U R.names env w W)
    (input : R.Strong (reading R other) ⟨scopeAt 2 Ω,pair hs t,convert
      (selectAt noSorts (underN 2 c) (underN 2 w) x₁ x₀) (if a then x₁ else x₀) (underN 2 t)⟩)
    (left : Revision.Derives R.theory U R.safety Γ x x natE)
    (right : Revision.Derives R.theory U R.safety Γ y y natE) :
    Revision.Derives R.theory U R.safety Γ (choose C W x y) (if a then x else y) natE := by
  have context := ValueOperations.arguments ok ctx display.natural left right
  have place : Route R.places other U R.names R.root env.push.push (pair hs t)
      (ValueOperations.supplied Γ x y) := .assign (.assign path display.natural) display.natural.lift
  have older := previous R.places other U R.names env
  have newest := fresh R.places other U R.names env.push
  have lhs := Word.app (Word.app (Word.app fn.lift.lift which.lift.lift) older) newest
  have rhs : Word R.places other U R.names env.push.push (if a then x₁ else x₀)
      (if a then .bvar 1 else .bvar 0) := by cases a; exact newest; exact older
  have given := ReadbackTerms.interpret context.toState (R.use input place context) lhs rhs display.natural.lift.lift
  have result := ValueOperations.discharge ok.installed.basis left right given
  cases a <;> simpa only [choose,apply₂,ValueOperations.lower_app,ValueOperations.lower_lift,
    ValueOperations.lower_outer,ValueOperations.lower_inner,Bool.false_eq_true,ite_true,ite_false] using result

omit ok path in
theorem declared {O : Expr} (ty : Word R.places other U R.names env b B)
    (fn : Word R.places other U R.names env op O) (which : Word R.places other U R.names env c C)
    (operator : Pair R other env Γ op op (CommonCalls.signature [b,b] b))
    (selector : Pair R other env Γ c c (CommonCalls.signature [b,t,t] t)) :
    CommonCalls.Operations R.theory U R.safety Γ B O C :=
  ⟨CommonCalls.worker ctx.toState (.cons ty (.cons ty .nil)) ty fn operator,
    CommonCalls.worker ctx.toState (.cons ty (.cons display.natural (.cons display.natural .nil)))
      display.natural which selector⟩

theorem recover (support : Coherent R ∨
      Pair R other env Γ op op (CommonCalls.signature [b,b] b) ∧
      Pair R other env Γ c c (CommonCalls.signature [b,t,t] t))
    (ty : Word R.places other U R.names env b B)
    (positive : Word R.places other U R.names env yes Y) (negative : Word R.places other U R.names env no F)
    (ff : Pair R other env Γ (binaryAt noSorts op no no) no b)
    (p₁ : From (Issued R.old) ⟨Ω,hs,chosen j yes no p⟩)
    (ft : Pair R other env Γ (binaryAt noSorts op no yes) p b)
    (p₂ : From (Issued R.old) ⟨Ω,hs,chosen k yes no q⟩)
    (tf : Pair R other env Γ (binaryAt noSorts op yes no) q b)
    (p₃ : From (Issued R.old) ⟨Ω,hs,chosen l yes no r⟩)
    (tt : Pair R other env Γ (binaryAt noSorts op yes yes) r b)
    (first : R.Strong (reading R other) ⟨scopeAt 2 Ω,pair hs t,convert
      (selectAt noSorts (underN 2 c) (underN 2 yes) x₁ x₀) x₁ (underN 2 t)⟩)
    (second : R.Strong (reading R other) ⟨scopeAt 2 Ω,pair hs t,convert
      (selectAt noSorts (underN 2 c) (underN 2 no) x₁ x₀) x₀ (underN 2 t)⟩) :
    ∃ f g a b d, Word R.places other U R.names env op f ∧ Word R.places other U R.names env c g ∧
      j = bitTerm a ∧ k = bitTerm b ∧ l = bitTerm d ∧ ConditionalRounds.Table R.theory U R.safety Γ B Y F f g a b d := by
  obtain ⟨a,jEq,pWord⟩ := cell ctx positive negative p₁
  obtain ⟨b,kEq,qWord⟩ := cell ctx positive negative p₂
  obtain ⟨d,lEq,rWord⟩ := cell ctx positive negative p₃
  obtain ⟨f,opWord⟩ := binary_receiver ff
  have one := ValueOperations.extend_nat ok ctx display.natural
  have both := ValueOperations.extend_nat ok one display.natural.lift
  obtain ⟨g,cWord⟩ := selector_word (R.use first ((path.next display.natural).next display.natural.lift) both)
  have f₀ := Word.app opWord negative
  have f₁ := Word.app opWord positive
  have zero := ReadbackTerms.interpret ctx.toState ff (.app f₀ negative) negative ty
  have yesAt := fun {x y : Expr} => select ok path ctx display true (x := x) (y := y) cWord positive first
  have noAt := fun {x y : Expr} => select ok path ctx display false (x := x) (y := y) cWord negative second
  refine ⟨f,g,a,b,d,opWord,cWord,jEq,kEq,lEq,?_,zero,
    ReadbackTerms.interpret ctx.toState ft (.app f₀ positive) pWord ty,
    ReadbackTerms.interpret ctx.toState tf (.app f₁ negative) qWord ty,
    ReadbackTerms.interpret ctx.toState tt (.app f₁ positive) rWord ty,yesAt,noAt⟩
  rcases support with coherent | ⟨operator,selector⟩
  · rcases coherent.current ctx with old | model
    · exact .inl (.inferred coherent.signature (coherent.entered ctx) old)
    · exact model.bit_cases (coherent.entered ctx) ok.installed.family (zero.symm.trans zero) yesAt noAt
  · exact .inl (declared ctx display ty opWord cWord operator selector)

end
end BitTable
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
