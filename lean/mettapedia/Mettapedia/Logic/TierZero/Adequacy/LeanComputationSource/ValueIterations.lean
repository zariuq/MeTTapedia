module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueSignatures
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Five iterative methods and two comparisons

Read the open defining equations of subtraction, multiplication,
exponentiation, and the two shifts. The helper is fixed by the method
premise. Equality and order can have any result type, including one
that mentions variables of the surrounding telescope.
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

open Spec.NatLitArith (binTy)
open IterationReading (Shape)

variable {N : Type} {U other : Nat} {R : Book N U} {i : N}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl}
    {op : T (Names N) Ω operation} {h : T (Names N) Ω head}
    {f z s w a b t : TermAt N Ω} {x : Expr} {M : Places N} {P : Name → Prop}

open Spec.NatLitArith (succE)

theorem combine {q : Shape} {F G : Expr}
    (helper : Contract R other env Γ (IterationReading.helperAt noSorts q) G)
    (law : NumericEquations.Iteration R.theory U R.safety Γ F (seed q) (advance q F G)) :
    Algorithm R.theory U R.safety Γ q.operation F := by
  cases q with
  | sub => exact .sub law (helper.predecessor rfl)
  | mul => exact .mul law (Contract.algorithm (o := .add) helper)
  | pow => exact .pow law (Contract.algorithm (o := .mul) helper)
  | left => exact .left law (Contract.algorithm (o := .mul) helper)
  | right => exact .right law (Contract.algorithm (o := .div) helper)

variable (ok : Family R i) (types : Support R other i)
    (C : GuardedPremises.Interpretation (Names N))
include ok types

theorem iterations : Steps R other i C IterationReading.sites := by
  unfold Steps
  rw [Introductions.selected IterationReading.read (by kernel_reflexivity) C]
  intro r mem
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
  intro Ω σ θ hs
  refine (IterationReading.use q hs σ θ).mpr fun ⟨header,helper,base,step⟩ => ?_
  have proof := IterationReading.iteration q header.1.1 helper.1.1 base.1.1 step.1.1
  rw [IterationReading.op_eq]
  refine issued proof ?_
  intro env Γ path ctx
  have display := ok.resolve path ctx.locals header.1.1
  have key := (ok.owner.resolve ctx.locals header.1.1).1
  obtain ⟨_,G,help,extra⟩ := resolve path ctx helper
  have one := extend_nat ok ctx display.natural
  have two := extend_nat ok one display.natural.lift
  have inside := Route.next path display.natural
  have outer := previous R.places other U R.names env
  have inner := fresh R.places other U R.names env.push
  have val := fresh R.places other U R.names env
  have atZero := R.use base.1 inside one
  have atSucc := R.use step.1 (inside.next display.natural.lift) two
  obtain ⟨_,opened⟩ := binary_receiver atZero
  obtain ⟨F,word⟩ := before opened
  have adjust : NumericArguments.Binary R.theory U R.safety Γ F natE := by
    rcases types.at_context ok ctx with signatures | coherent
    · exact .of_type (signatures.binary (o := q.operation) path ctx key (.inr ⟨q,rfl⟩) proof word)
    · exact coherent.2 _ _
  have first := Word.app (Word.app word.lift val) display.zero.lift
  have atStart : Revision.Derives R.theory U R.safety (.cdecl natE :: Γ) (start F) (seed q) natE := by
    cases q with
    | sub | left | right =>
      exact ReadbackTerms.interpret one.toState atZero first val display.natural.lift
    | mul => exact ReadbackTerms.interpret one.toState atZero first display.zero.lift display.natural.lift
    | pow =>
      exact ReadbackTerms.interpret one.toState atZero first
        (Word.app display.succ.lift display.zero.lift) display.natural.lift
  have now := Word.app (Word.app word.lift.lift outer) inner
  have followingWord := Word.app (Word.app word.lift.lift outer) (Word.app display.succ.lift.lift inner)
  have pair := Word.app display.succ.lift.lift (Word.app display.succ.lift.lift display.zero.lift.lift)
  have later : Revision.Derives R.theory U R.safety (.cdecl natE :: .cdecl natE :: Γ)
      (following F) (advance q F G) natE := by
    cases q with
    | sub =>
      exact ReadbackTerms.interpret two.toState atSucc followingWord
        (Word.app help.lift.lift now) display.natural.lift.lift
    | mul | pow =>
      exact ReadbackTerms.interpret two.toState atSucc followingWord
        (Word.app (Word.app help.lift.lift now) outer) display.natural.lift.lift
    | left =>
      exact ReadbackTerms.interpret two.toState atSucc followingWord
        (Word.app (Word.app word.lift.lift (Word.app (Word.app help.lift.lift pair) outer)) inner)
        display.natural.lift.lift
    | right =>
      exact ReadbackTerms.interpret two.toState atSucc followingWord
        (Word.app (Word.app help.lift.lift now) pair) display.natural.lift.lift
  exact ⟨key,F,word,.binary (combine extra ⟨adjust,atStart,later⟩)⟩

theorem relation (r : Relation) :
    (RelationReading.clause r).Holds (Names N) C (Evidence R other i) := by
  intro Ω σ θ hs
  refine (RelationReading.use r hs σ θ).mpr fun ⟨header,zero,right,left,both⟩ => ?_
  have proof := RelationReading.form r header.1.1 zero.1.1 right.1.1 left.1.1 both.1.1
  refine issued proof ?_
  intro env Γ path ctx
  have display := ok.resolve path ctx.locals header.1.1
  have key := (ok.owner.resolve ctx.locals header.1.1).1
  have one := extend_nat ok ctx display.natural
  have two := extend_nat ok one display.natural.lift
  have inside := Route.next path display.natural
  have outer := previous R.places other U R.names env
  have inner := fresh R.places other U R.names env.push
  have val := fresh R.places other U R.names env
  have zz := R.use zero.1 path ctx
  have zs := R.use right.1 inside one
  have sz := R.use left.1 inside one
  have ss := R.use both.1 (inside.next display.natural.lift) two
  obtain ⟨F,word⟩ := binary_receiver zz
  obtain ⟨_,yes,B,_,positive,result,_⟩ := id zz
  obtain ⟨_,_,_,_,underNo,_,_⟩ := id sz
  obtain ⟨no,negative⟩ := before underNo
  have adjust : NumericArguments.Binary R.theory U R.safety Γ F B := by
    rcases types.at_context ok ctx with signatures | coherent
    · exact .of_type (signatures.relation path ctx key proof word result)
    · exact coherent.2 _ _
  change Word R.places other U R.names env _ B at result
  change Word R.places other U R.names env _ yes at positive
  have succ := Word.app display.succ.lift val
  have atBase := ReadbackTerms.interpret ctx.toState zz
    (Word.app (Word.app word display.zero) display.zero) positive result
  have atLeft := ReadbackTerms.interpret one.toState sz
    (Word.app (Word.app word.lift succ) display.zero.lift) negative.lift result.lift
  have atBoth := ReadbackTerms.interpret two.toState ss
    (Word.app (Word.app word.lift.lift (Word.app display.succ.lift.lift outer))
      (Word.app display.succ.lift.lift inner))
    (Word.app (Word.app word.lift.lift outer) inner) result.lift.lift
  refine ⟨key,F,word,.comparison ⟨B,yes,no,result,positive,negative,adjust,atBase,?_,atLeft,atBoth⟩⟩
  have first := Word.app (Word.app word.lift display.zero.lift) succ
  cases r
  · exact ReadbackTerms.interpret one.toState zs first negative.lift result.lift
  · exact ReadbackTerms.interpret one.toState zs first positive.lift result.lift

theorem relations : Steps R other i C RelationReading.sites := by
  unfold Steps
  rw [Introductions.selected RelationReading.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  exact ⟨relation ok types C .equal,relation ok types C .atMost⟩

theorem methodSteps : Steps R other i C methodSites :=
  (((predecessor ok types C).append (plus_method ok types C)).append (iterations ok types C)).append
    (relations ok types C)

theorem Support.directory (regular : R.Steps C ordinarySites (reading R other))
    (loops : Loops R other i) : Directory R other i :=
  ValueOperations.directory C regular (operationSteps ok C) (methodSteps ok types C) loops

omit types in
theorem Signatures.directory (typed : Signatures R other i)
    (regular : R.Steps C ordinarySites (reading R other)) (loops : Loops R other i) : Directory R other i :=
  Support.directory ok (.signatures typed) C regular loops

end
end ValueOperations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
