module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueInduction
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering predecessor and addition from their source equations

The open equations identify the functions, including functions
referring to local binders. Either a signature on the whole domain
or the typing of the actual application spine suffices to change
natural arguments in the recovered equations.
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

/-- Instantiating by a fixed sort recovers a term known to have
come from outside the binder. -/
theorem before (seen : Word M other U P env.push (under f) x) :
    ∃ y, Word M other U P env f y := by
  let v := sortAt noSorts (env.universeAt .zero)
  have anchor : Word M other U P env v (.sort .zero) := .sortLevel trivial rfl
  have original := seen.plug anchor
  have eq : substitute (under f) v = f :=
    inst_weaken (S := ParametricSource.ParameterTerms Terms (Names N)) f v
  rw [eq] at original
  exact ⟨_,original⟩

theorem receiver (pair : Pair R other env Γ (appAt noSorts f a) b w) :
    ∃ y, Word R.places other U R.names env f y := by
  obtain ⟨x,_,_,left,_⟩ := pair
  change Word R.places other U R.names env (appAt noSorts f a) x at left
  cases left with
  | app fn _ => exact ⟨_,fn⟩

theorem binary_receiver (pair : Pair R other env Γ (appAt noSorts (appAt noSorts f a) t) b w) :
    ∃ y, Word R.places other U R.names env f y := by
  obtain ⟨_,apply⟩ := receiver pair
  cases apply with
  | app fn _ => exact ⟨_,fn⟩

theorem issued (proof : From (Issued R.old) ⟨Ω,hs,computesAt noSorts h op f⟩)
    (licensed : Licensed R other i hs h op f) :
    Evidence R other i ⟨Ω,hs,computesAt noSorts h op f⟩ := by
  refine ⟨⟨proof,R.elsewhere _ (by nofun)⟩,?_⟩
  intro k o g eq
  cases eq
  exact licensed

def Iterative (o : Operation) := o = .add ∨ ∃ q : Shape, o = q.operation

/-- Only the types of the functions recognized by these nine
introductions. The operation must belong to the designated family
and must actually occur in a source method judgment. -/
structure Signatures (R : Book N U) (other : Nat) (i : N) : Prop where
  prior : ∀ ⦃Ω⦄ ⦃env : Scope (Names N) Ω⦄ ⦃hs Γ h f x⦄,
    Route R.places other U R.names R.root env hs Γ → R.Context env hs Γ (reading R other) →
    h = named i → From (Issued R.old) ⟨Ω,hs,computesAt noSorts h (predAt noSorts) f⟩ →
    Word R.places other U R.names env f x →
    Revision.Derives R.theory U R.safety Γ x x (.forallE natE natE)
  binary : ∀ ⦃Ω⦄ ⦃env : Scope (Names N) Ω⦄ ⦃hs Γ h f x⦄ ⦃o : Operation⦄,
    Route R.places other U R.names R.root env hs Γ → R.Context env hs Γ (reading R other) →
    h = named i → Iterative o → From (Issued R.old) ⟨Ω,hs,computesAt noSorts h o.term f⟩ →
    Word R.places other U R.names env f x →
    HasBinary R.theory U R.safety Γ x Spec.natName
  relation : ∀ ⦃Ω⦄ ⦃env : Scope (Names N) Ω⦄ ⦃hs Γ h f x r b yes no B⦄,
    Route R.places other U R.names R.root env hs Γ → R.Context env hs Γ (reading R other) →
    h = named i → From (Issued R.old) ⟨Ω,hs,computesAt noSorts h (test r b yes no) f⟩ →
    Word R.places other U R.names env f x → Word R.places other U R.names env b B →
    Revision.Derives R.theory U R.safety Γ x x (relationType B)

/-- The second alternative does not ask for type information on
the functions recognized by the source. It uses only declaration
exposure and coherence of reference typings at natural arguments. -/
inductive Support (R : Book N U) (other : Nat) (i : N) : Prop
  | signatures : Signatures R other i → Support R other i
  | spines : Stable R → Support R other i

theorem Support.at_context (types : Support R other i) (ok : Family R i)
    (ctx : R.Context env hs Γ (reading R other)) :
    Signatures R other i ∨
      (∀ f A, NumericArguments.Unary R.theory U R.safety Γ f A) ∧
      (∀ f A, NumericArguments.Binary R.theory U R.safety Γ f A) := by
  cases types with
  | signatures given => exact .inl given
  | spines stable => exact .inr ⟨stable.unary ok ctx,stable.binary ok ctx⟩

theorem fresh (M : Places N) (other U : Nat) (P : Name → Prop) (env : Scope (Names N) Ω) :
    Word M other U P env.push (.var .zero) (.bvar 0) := .slot rfl

theorem previous (M : Places N) (other U : Nat) (P : Name → Prop) (env : Scope (Names N) Ω) :
    Word M other U P env.push.push (.var (.succ .zero)) (.bvar 1) := .slot rfl

variable (ok : Family R i) (types : Support R other i)
    (C : GuardedPremises.Interpretation (Names N))
include ok types

theorem predecessor : Steps R other i C PredecessorReading.sites := by
  unfold Steps
  rw [Introductions.selected PredecessorReading.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
  intro Ω σ θ hs
  refine (PredecessorReading.use hs σ θ).mpr fun ⟨header,base,step⟩ => ?_
  have proof := PredecessorReading.derive header.1.1 base.1.1 step.1.1
  refine issued proof ?_
  intro env Γ path ctx
  have display := ok.resolve path ctx.locals header.1.1
  have key := (ok.owner.resolve ctx.locals header.1.1).1
  have first := R.use base.1 path ctx
  obtain ⟨f,word⟩ := receiver first
  have adjust : NumericArguments.Unary R.theory U R.safety Γ f natE := by
    rcases types.at_context ok ctx with signatures | coherent
    · exact .of_type (signatures.prior path ctx key proof word)
    · exact coherent.1 _ _
  have val := fresh R.places other U R.names env
  have one := extend_nat ok ctx display.natural
  have next := R.use step.1 (Route.next path display.natural) one
  exact ⟨key,f,word,.prior ⟨adjust,
    ReadbackTerms.interpret ctx.toState first (Word.app word display.zero) display.zero display.natural,
    ReadbackTerms.interpret one.toState next
      (Word.app word.lift (Word.app display.succ.lift val)) val display.natural.lift⟩⟩

theorem plus_method : Steps R other i C AdditionReading.sites := by
  unfold Steps
  rw [Introductions.selected AdditionReading.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
  intro Ω σ θ hs
  refine (AdditionReading.use hs σ θ).mpr fun ⟨header,base,step⟩ => ?_
  have proof := AdditionReading.addition header.1.1 base.1.1 step.1.1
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
  have atZero := R.use base.1 inside one
  have atSucc := R.use step.1 (inside.next display.natural.lift) two
  obtain ⟨_,opened⟩ := binary_receiver atZero
  obtain ⟨f,word⟩ := before opened
  have adjust : NumericArguments.Binary R.theory U R.safety Γ f natE := by
    rcases types.at_context ok ctx with signatures | coherent
    · exact .of_type (signatures.binary (o := .add) path ctx key (.inl rfl) proof word)
    · exact coherent.2 _ _
  have zero := ReadbackTerms.interpret one.toState atZero
    (Word.app (Word.app word.lift val) display.zero.lift) val display.natural.lift
  have hf := Word.app word.lift.lift outer
  have next := ReadbackTerms.interpret two.toState atSucc
    (Word.app hf (Word.app display.succ.lift.lift inner))
    (Word.app display.succ.lift.lift (Word.app hf inner)) display.natural.lift.lift
  exact ⟨key,f,word,.binary (.add ⟨adjust,zero,next⟩)⟩

end
end ValueOperations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
