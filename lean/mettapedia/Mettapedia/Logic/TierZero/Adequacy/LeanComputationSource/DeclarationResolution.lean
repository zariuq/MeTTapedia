module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DeclarationOrigins
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Issued and generated head signatures

The origin of a signature is also sufficient to derive it. A member,
constructor or recursor can only receive the primitive value. Thus
the generated signatures cannot expose a definition by unfolding.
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

open Mettapedia.GSLT.LanguageDef
open CoreReadback (Book)
open GuardedPremises (unit empty)

open Articles (scheme issued)
open UnseenValues (headSays saying sameHead declared atLevel forLevels operationOf secondOf
  saysOperation levelsOperation saysJudgment)
open HeadInstantiation (inContext openAt)
open ParametricSource (ParameterTerms)
open GuardedPremises (Local)

open ReadbackOrigins (Path tag reached)
open UnseenValues (const primitive defined)
open EquationPermission (elimination)
open Elimination (block)
open InductiveAdmission (declaration typeOfAt recursorAt)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos)
open ConstructorMember (ctorName)
open RecursorConclusions (demand)
open QuotientMembers (member quotientSchemeRaw classSortAt quotHead classHead liftHead indHead
  quotType classType liftType indType)

namespace DeclarationOrigins

noncomputable section

variable {N : Type} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : Library N} {h : T (Names N) Ω head} {S : T (Names N) Ω scheme}
    {v : T (Names N) Ω UnseenValues.value} {w b : TermAt N Ω}

theorem Origin.source (origin : Origin old hs h S) :
    From (Issued old) ⟨Ω,hs,headSays h S⟩ := by
  obtain ⟨I⟩ := exists_interpretation (Names N)
  have closed : (pageOf logicText).Closed (Names N) (From (Issued old)) :=
    (pageOf logicText).derivesBy_closed
  cases origin with
  | direct path => exact path.generated
  | @former h l e r k B t path lookup =>
    let θ : Given FamilyMember.published noSorts (Names N) Ω := fun (i : Fin 7) => match i with
      | 0 => kernel! h
      | 1 => kernel! k
      | 2 => kernel! l
      | 3 => kernel! e
      | 4 => kernel! r
      | 5 => kernel! B
      | 6 => kernel! t
    have rule := LocalBinding.included FamilyMember.read (by kernel_reflexivity) closed I
      FamilyMember.published List.mem_cons_self
    exact (FamilyMember.published_use hs noSorts θ).mp (rule _ _ _ hs) ⟨path.generated,lookup⟩
  | @constructorAt h l e r k i B t path lookup =>
    let θ : Given ConstructorMember.statement noSorts (Names N) Ω := fun (j : Fin 8) => match j with
      | 0 => kernel! h
      | 1 => kernel! k
      | 2 => kernel! i
      | 3 => kernel! l
      | 4 => kernel! e
      | 5 => kernel! r
      | 6 => kernel! B
      | 7 => kernel! t
    have rule := LocalBinding.included ConstructorMember.read (by kernel_reflexivity) closed I
      ConstructorMember.statement List.mem_cons_self
    exact (ConstructorMember.publish hs noSorts θ).mp (rule _ _ _ hs) ⟨path.generated,lookup⟩
  | eliminator path mode demand => exact RecursorUse.recursor closed path.generated mode demand
  | classes path sort => exact QuotientMembers.quotientMember_step hs path.generated sort
  | classOf path => exact QuotientMembers.classMember_from hs path.generated
  | lift path wf => exact QuotientMembers.liftMember_from hs path.generated wf
  | induct path => exact QuotientMembers.inductionMember_from hs path.generated

theorem origin_iff (locals : Locals hs) :
    From (Issued old) ⟨Ω,hs,headSays h S⟩ ↔ Origin old hs h S :=
  ⟨classified locals,Origin.source⟩

theorem issued_head (path : Path old hs h S) :
    (∃ c, h = UnseenValues.declared c) ∨ ∃ k l, h = atLevel k l := by
  cases path with
  | start => exact .inl ⟨_,rfl⟩
  | step => exact .inr ⟨_,_,rfl⟩

theorem generated_primitive (locals : Locals hs)
    (seen : From (Issued old) ⟨Ω,hs,headSays h (saying w v)⟩)
    (notIssued : (∀ c, h ≠ UnseenValues.declared c) ∧ (∀ k l, h ≠ atLevel k l)) :
    v = primitive := by
  cases classified locals seen with
  | direct path =>
    rcases issued_head path with ⟨_,eq⟩ | ⟨_,_,eq⟩
    · exact (notIssued.1 _ eq).elim
    · exact (notIssued.2 _ _ eq).elim
  | former | constructorAt | eliminator | classes | classOf | lift | induct => rfl

theorem no_member_delta {k : T (Names N) Ω pos} (locals : Locals hs) :
    ¬ From (Issued old) ⟨Ω,hs,headSays (member h k) (saying w (defined b))⟩ := by
  intro seen
  cases generated_primitive locals seen ⟨by nofun,by nofun⟩

end
end DeclarationOrigins
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
