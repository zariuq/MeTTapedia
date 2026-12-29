module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueOperations
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The two tests on numerals

The result type and its two branches are part of the operation.
They may depend on the surrounding context. Only the numerical
question itself is decided by comparing the interpreted digits.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open SelectedSpine (Answer Host)
open CoreReadback (Book)
open MixedAnswers (Compared)

open ValueWords (Word Route reading)
open NumeralHeader (Layout named)
open Arithmetic (digits numeral Statement)
open NumericReading (numeralsAt numeralAt)
open Spec.NatLitArith (litE natE zeroE succC)

open Arithmetic (Operation operation)
open Spec.Revision (Theory Derives)
open Spec.Revision.LiteralFunctions
open Spec.Revision.IterationPermission (Halving)
open RelationReading (Relation test)
open NumericReading (computesAt)
open ValueNumbers (Family Display Pair value)
open PredecessorReading (predAt)
open ResidueReading (logOp)

namespace ValueOperations

noncomputable section

open NumericReading (appliedAt)
open Arithmetic (givesJudgment)

variable {N : Type} {U other : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
    {R : Book N U} {op : T (Names N) Ω operation} {h : T (Names N) Ω head} {i : N}
    {a b d m : T (Names N) Ω digits} {B yes no fn : TermAt N Ω} {r : Relation}
    (ok : Family R i)
    (path : Route R.places other U R.names R.root env hs Γ) (ctx : R.Context env hs Γ (reading R other))

include ok path ctx

theorem decision (method : Evidence R other i ⟨Ω,hs,computesAt noSorts h (test r B yes no) fn⟩)
    (a b : T (Names N) Ω digits) :
    Pair R other env Γ (appliedAt noSorts h fn a b)
      (if r.ask (ValueNumbers.value R.places other a) (ValueNumbers.value R.places other b)
        then yes else no) B := by
  obtain ⟨rfl,f,word,law⟩ := resolve path ctx method
  obtain ⟨A,x,y,ty,positive,negative,cases⟩ := law.decision rfl
  have display := ValueNumbers.layout_at ok.layout path
  have lit (d : T (Names N) Ω digits) :
      Word R.places other U R.names env (numeralAt noSorts (named i) d)
        (litE (ValueNumbers.value R.places other d)) := .numeric rfl (display.digits _)
  let m := ValueNumbers.value R.places other a
  let n := ValueNumbers.value R.places other b
  refine ⟨_,if r.ask m n then x else y,_,Word.app (Word.app word (lit a)) (lit b),?_,ty,
    NumericEquations.decision (q := r) ok.installed.basis cases m n⟩
  change Word R.places other U R.names env (if r.ask m n then yes else no) _
  split <;> assumption

theorem same (method : Evidence R other i ⟨Ω,hs,computesAt noSorts h (test .equal B yes no) fn⟩)
    (a : T (Names N) Ω digits) :
    Pair R other env Γ (appliedAt noSorts h fn a a) yes B := by
  have answer := decision ok path ctx method a a
  rw [Relation.ask,Nat.beq_refl,ite_eq_left rfl] at answer
  exact answer

theorem at_most (method : Evidence R other i ⟨Ω,hs,computesAt noSorts h (test .atMost B yes no) fn⟩)
    (sum : From (Issued R.old) ⟨Ω,hs,DecisionReading.sumAt noSorts a d b⟩) :
    Pair R other env Γ (appliedAt noSorts h fn a b) yes B := by
  have eq : ValueNumbers.value R.places other b =
      ValueNumbers.value R.places other a + ValueNumbers.value R.places other d :=
    DigitInterpretation.arithmetic R.places ctx.locals (fun _ => other) (.sum a d b) sum
  have answer := decision ok path ctx method a b
  rw [Relation.ask,eq,Nat.ble_eq.mpr (Nat.le_add_right _ _),ite_eq_left rfl] at answer
  exact answer

open DecisionReading (Apart)

theorem different (u : Apart)
    (method : Evidence R other i ⟨Ω,hs,computesAt noSorts h (test u.question B yes no) fn⟩)
    (less : From (Issued R.old) ⟨Ω,hs,u.smallerAt noSorts a b⟩) :
    Pair R other env Γ (appliedAt noSorts h fn a b) no B := by
  have lower {j k : T (Names N) Ω digits}
      (step : From (Issued R.old) ⟨Ω,hs,DecisionReading.lessAt noSorts j k⟩) :
      ValueNumbers.value R.places other j < ValueNumbers.value R.places other k :=
    DigitInterpretation.arithmetic R.places ctx.locals (fun _ => other) (.less j k) step
  have answer := decision ok path ctx method a b
  have diff : ¬ u.question.ask (ValueNumbers.value R.places other a) (ValueNumbers.value R.places other b) =
      true := by
    intro eq
    cases u with
    | smaller => exact Nat.ne_of_lt (lower less) (Nat.eq_of_beq_eq_true eq)
    | larger => exact Nat.ne_of_gt (lower less) (Nat.eq_of_beq_eq_true eq)
    | above => exact Nat.not_le_of_lt (lower less) (Nat.ble_eq.mp eq)
  rwa [ite_eq_right diff] at answer

omit path ctx
variable (C : GuardedPremises.Interpretation (Names N))

theorem apart (u : Apart) :
    (DecisionReading.apart u).Holds (Names N) C (Evidence R other i) := by
  intro Ω σ θ hs
  refine (DecisionReading.use_apart u hs σ θ).mpr fun ⟨method,less⟩ =>
    keep (DecisionReading.different u method.1.1 less.1.1) ?_
  intro env Γ path ctx
  exact different ok path ctx u method less.1.1

theorem decisions : Steps R other i C DecisionReading.sites := by
  unfold Steps
  rw [Introductions.selected DecisionReading.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  refine ⟨?_,apart ok C .smaller,apart ok C .larger,?_,apart ok C .above⟩
  · intro Ω σ θ hs
    refine (DecisionReading.use_equal hs σ θ).mpr fun method => keep (DecisionReading.same method.1.1 _) ?_
    intro env Γ path ctx
    exact same ok path ctx method _
  · intro Ω σ θ hs
    refine (DecisionReading.use_le hs σ θ).mpr fun ⟨method,diff⟩ =>
      keep (DecisionReading.at_most method.1.1 diff.1.1) ?_
    intro env Γ path ctx
    exact at_most ok path ctx method diff.1.1

end
end ValueOperations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
