module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueOperations
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Numeric evaluation, nested residue, and logarithm

The operation used in a digit judgement agrees with the method
licensed by the function equations. For a residue computation the
power is evaluated first. Its value supplies the first argument
of the remainder operation.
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
    {a b d m : T (Names N) Ω digits} {t z u fn gn : TermAt N Ω}
    (ok : Family R i)
    (path : Route R.places other U R.names R.root env hs Γ) (ctx : R.Context env hs Γ (reading R other))

include ok path ctx

theorem computed (family : Display R other env h t z u)
    (method : Evidence R other i ⟨Ω,hs,computesAt noSorts h op fn⟩)
    (result : From (Issued R.old) ⟨Ω,hs,givesJudgment op a b d⟩) :
    Pair R other env Γ (appliedAt noSorts h fn a b) (numeralAt noSorts h d) t := by
  obtain ⟨_,f,word,law⟩ := resolve path ctx method
  obtain ⟨o,rfl,alg⟩ := law.of_binary (BinaryInputs.recognized ctx.locals result)
  have eq : ValueNumbers.value R.places other d =
      o.apply (ValueNumbers.value R.places other a) (ValueNumbers.value R.places other b) :=
    DigitInterpretation.arithmetic R.places ctx.locals (fun _ => other) (.gives o a b d) result
  refine ⟨_,_,_,Word.app (Word.app word (family.number a)) (family.number b),
    family.number d,family.natural,?_⟩
  rw [eq]
  exact (alg.function ok.installed).value _ _

theorem residue (family : Display R other env h t z u)
    (outer : Evidence R other i ⟨Ω,hs,computesAt noSorts h Operation.mod.term fn⟩)
    (inner : Evidence R other i ⟨Ω,hs,computesAt noSorts h Operation.pow.term gn⟩)
    (result : From (Issued R.old) ⟨Ω,hs,(Statement.residue a b m d).judgment⟩) :
    Pair R other env Γ (ResidueReading.nested noSorts h fn gn a b m) (numeralAt noSorts h d) t := by
  obtain ⟨f,wf,mod⟩ := methodAt path ctx .mod outer
  obtain ⟨g,wg,pow⟩ := methodAt path ctx .pow inner
  have eq : ValueNumbers.value R.places other d =
      (ValueNumbers.value R.places other a ^ ValueNumbers.value R.places other b) %
        ValueNumbers.value R.places other m :=
    DigitInterpretation.arithmetic R.places ctx.locals (fun _ => other) (.residue a b m d) result
  refine ⟨_,_,_,Word.app (Word.app wf (Word.app (Word.app wg (family.number a)) (family.number b)))
    (family.number m),family.number d,family.natural,?_⟩
  rw [eq]
  exact (mod.function ok.installed).call_at
    ((pow.function ok.installed).value _ _) (ok.installed.basis.numeral _)

theorem logarithm (family : Display R other env h t z u)
    (method : Evidence R other i ⟨Ω,hs,computesAt noSorts h (logOp noSorts) fn⟩)
    (result : From (Issued R.old) ⟨Ω,hs,(Statement.logarithm a d).judgment⟩) :
    Pair R other env Γ (appAt noSorts fn (numeralAt noSorts h a)) (numeralAt noSorts h d) t := by
  obtain ⟨_,f,word,law⟩ := resolve path ctx method
  obtain ⟨_,_,_,_,_,_,loop⟩ := law.logarithm rfl
  have eq : ValueNumbers.value R.places other d = (ValueNumbers.value R.places other a).log2 :=
    DigitInterpretation.arithmetic R.places ctx.locals (fun _ => other) (.logarithm a d) result
  refine ⟨_,_,_,Word.app word (family.number a),family.number d,family.natural,?_⟩
  rw [eq]
  exact ConditionalNumbers.logarithm ok.installed.basis loop (ok.installed.basis.numeral _)

omit path ctx
variable (C : GuardedPremises.Interpretation (Names N))

theorem compute : Steps R other i C NumericReading.sites := by
  unfold Steps
  rw [Introductions.selected NumericReading.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
  intro Ω σ θ hs
  refine (NumericReading.use hs σ θ).mpr fun ⟨family,method,answer⟩ =>
    keep (NumericReading.conversion family.1.1 method.1.1 answer.1.1) ?_
  intro env Γ path ctx
  exact computed ok path ctx (ok.resolve path ctx.locals family.1.1) method answer.1.1

theorem nested : Steps R other i C ResidueReading.sites := by
  unfold Steps
  rw [Introductions.selected ResidueReading.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  constructor
  · intro Ω σ θ hs
    refine (ResidueReading.use_residue hs σ θ).mpr fun ⟨family,outer,inner,answer⟩ =>
      keep (ResidueReading.reduce family.1.1 outer.1.1 inner.1.1 answer.1.1) ?_
    intro env Γ path ctx
    exact residue ok path ctx (ok.resolve path ctx.locals family.1.1) outer inner answer.1.1
  · intro Ω σ θ hs
    refine (ResidueReading.use_log hs σ θ).mpr fun ⟨family,method,answer⟩ =>
      keep (ResidueReading.log family.1.1 method.1.1 answer.1.1) ?_
    intro env Γ path ctx
    exact logarithm ok path ctx (ok.resolve path ctx.locals family.1.1) method answer.1.1

end
end ValueOperations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
