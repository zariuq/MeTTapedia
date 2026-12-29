module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueOperations
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Predecessor and addition under open binders

The zero equation permits an answer convertible to the first
argument. For the successor equation the second argument may
refer to the ambient telescope, so it is lifted across the first
binder before discharging the second.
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

open Spec.NatLitArith (succE)

variable {N : Type} {U other : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {t : Theory} {f x y : Expr}

theorem plus_zero (closed : Spec.EnvClosed t.visible t.equations) (law : NumericEquations.Addition t U s Γ f)
    (arg : Revision.Derives t U s Γ x y natE) : Revision.Derives t U s Γ (apply₂ f x zeroE) y natE := by
  have start := law.base.inst_cdecl closed (arg.trans arg.symm)
  change Revision.Derives _ _ _ _ (apply₂ (f.lift.inst x) (x.liftN 0) zeroE) (x.liftN 0) natE at start
  rw [Expr.inst_lift_self,Expr.liftN_zero] at start
  exact start.trans arg

theorem plus_succ (closed : Spec.EnvClosed t.visible t.equations) (law : NumericEquations.Addition t U s Γ f)
    (left : Revision.Derives t U s Γ x x natE) (right : Revision.Derives t U s Γ y y natE) :
    Revision.Derives t U s Γ (apply₂ f x (succE y)) (succE (apply₂ f x y)) natE := by
  have step := (law.step.inst_cdecl closed (right.weak closed (.cdecl natE))).inst_cdecl closed left
  change Revision.Derives _ _ _ _ (apply₂ ((f.lift.lift.inst y.lift).inst x) (x.liftN 0) (succE ((y.lift.liftN 0).inst x)))
    (succE (apply₂ ((f.lift.lift.inst y.lift).inst x) (x.liftN 0) ((y.lift.liftN 0).inst x))) natE at step
  simp only [Expr.liftN_zero,Expr.inst_lift_self] at step
  exact step

variable {R : Book N U} {i : N} (ok : Family R i)
    (C : GuardedPremises.Interpretation (Names N))
include ok

theorem predecessors : Steps R other i C ArithmeticUse.predecessors := by
  have holds := LocalBinding.included ArithmeticUse.read_predecessors (by kernel_reflexivity) R.closed C
  unfold Steps
  rw [Introductions.selected ArithmeticUse.read_predecessors (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  constructor
  · intro Ω σ θ hs
    refine (ArithmeticUse.prior_use hs σ θ).mpr fun ⟨header,law,answer⟩ => keep ?_ ?_
    · exact (ArithmeticUse.prior_use hs σ θ).mp
        (holds ArithmeticUse.prior List.mem_cons_self _ _ _ hs) ⟨header.1.1,law.1.1,answer.1.1⟩
    · intro env Γ path ctx
      have showAt := ok.resolve path ctx.locals header.1.1
      obtain ⟨_,f,word,rule⟩ := resolve path ctx law
      have step {a b : T (Names N) Ω digits}
          (seen : From (Issued R.old) ⟨Ω,hs,NumeralSteps.nextAt noSorts a b⟩) :
          ValueNumbers.value R.places other b = ValueNumbers.value R.places other a + 1 :=
        DigitInterpretation.arithmetic R.places ctx.locals (fun _ => other) (.next a b) seen
      refine ⟨_,_,_,Word.app word (showAt.number _),showAt.number _,showAt.natural,?_⟩
      rw [step answer.1.1]
      exact NumericEquations.Prior.value ok.installed.basis (rule.predecessor rfl) (_ + 1)
  · intro Ω σ θ hs
    refine (ArithmeticUse.initial_use hs σ θ).mpr fun ⟨header,law⟩ => keep ?_ ?_
    · exact (ArithmeticUse.initial_use hs σ θ).mp
        (holds ArithmeticUse.initial (List.mem_cons_of_mem _ List.mem_cons_self) _ _ _ hs) ⟨header.1.1,law.1.1⟩
    · intro env Γ path ctx
      have showAt := ok.resolve path ctx.locals header.1.1
      obtain ⟨_,f,word,rule⟩ := resolve path ctx law
      exact ⟨_,_,_,Word.app word showAt.first,showAt.first,showAt.natural,
        NumericEquations.Prior.value ok.installed.basis (rule.predecessor rfl) 0⟩

theorem additions : Steps R other i C ArithmeticUse.additions := by
  have holds := LocalBinding.included ArithmeticUse.read_additions (by kernel_reflexivity) R.closed C
  unfold Steps
  rw [Introductions.selected ArithmeticUse.read_additions (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  constructor
  · intro Ω σ θ hs
    refine (ArithmeticUse.plusZero_use hs σ θ).mpr fun ⟨header,law,arg⟩ => keep ?_ ?_
    · exact (ArithmeticUse.plusZero_use hs σ θ).mp
        (holds ArithmeticUse.plusZero List.mem_cons_self _ _ _ hs) ⟨header.1.1,law.1.1,arg.1.1⟩
    · intro env Γ path ctx
      have showAt := ok.resolve path ctx.locals header.1.1
      obtain ⟨f,word,plus⟩ := addition path ctx law
      obtain ⟨x,y,A,left,right,ty,d⟩ := R.use arg.1 path ctx
      obtain rfl := Word.unique ty showAt.natural ctx.distinct
      exact ⟨_,_,_,Word.app (Word.app word left) showAt.zero,right,showAt.natural,
        plus_zero ok.installed.closed plus d⟩
  · intro Ω σ θ hs
    refine (ArithmeticUse.plusNext_use hs σ θ).mpr fun ⟨header,law,left,right⟩ => keep ?_ ?_
    · exact (ArithmeticUse.plusNext_use hs σ θ).mp
        (holds ArithmeticUse.plusNext (List.mem_cons_of_mem _ List.mem_cons_self) _ _ _ hs)
          ⟨header.1.1,law.1.1,left.1.1,right.1.1⟩
    · intro env Γ path ctx
      have showAt := ok.resolve path ctx.locals header.1.1
      obtain ⟨f,word,plus⟩ := addition path ctx law
      obtain ⟨x,A,l,ty,d⟩ := ReadbackTerms.diagonal ctx.toState (R.use left.1 path ctx)
      obtain ⟨y,B,r,ty',d'⟩ := ReadbackTerms.diagonal ctx.toState (R.use right.1 path ctx)
      obtain rfl := Word.unique ty showAt.natural ctx.distinct
      obtain rfl := Word.unique ty' showAt.natural ctx.distinct
      exact ⟨_,_,_,Word.app (Word.app word l) (Word.app showAt.succ r),
        Word.app showAt.succ (Word.app (Word.app word l) r),showAt.natural,
        plus_succ ok.installed.closed plus d d'⟩

end
end ValueOperations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
