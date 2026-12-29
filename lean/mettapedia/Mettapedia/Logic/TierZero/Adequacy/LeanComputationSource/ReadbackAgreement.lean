module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CoreReadback
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Comparing arbitrary open queries

For a well-scoped telescope the source and the selected program can be
asked about three raw terms. If an answer exists, it recovers a reference
comparison, including the type. The converse starts with the independent
reference derivation and uses the public entries of the library.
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

namespace ReadbackAgreement

noncomputable section

variable {N : Type} {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} {M : Places N} {P : Name → Prop}
    {root : Scope (Names N) (params U)} {x y A : Expr} {a b w : TermAt N Ω}

theorem telescope (levels : root.universeAt = LevelFacts.read M U)
    (separate : Separates U P P root root) (path : Extension root env hs Γ)
    (scope : ∀ d ∈ Γ, LocalDecl.LevelWF U d) (names : Spec.ContextNamesIn P Γ) :
    ReadbackScope.State M U P env hs Γ := by
  induction path with
  | start => exact .start levels separate
  | next _ ty ih =>
    exact (ih (fun d h => scope d (.tail _ h)) names.1).bind ⟨scope _ List.mem_cons_self,names.2,ty⟩
  | letE _ ty val ih =>
    have here := scope _ List.mem_cons_self
    exact (ih (fun d h => scope d (.tail _ h)) names.1).letE
      ⟨here.1,names.2.1,ty⟩ ⟨here.2,names.2.2,val⟩

theorem at_words {old : Library N} (proof : Compared old env hs x y A)
    (left : env.write x = some a) (right : env.write y = some b) (ty : env.write A = some w) :
    From (Issued old) ⟨Ω,hs,convert a b w⟩ := by
  obtain ⟨_,_,_,l,r,t,p⟩ := proof
  rw [Option.some.inj (left.symm.trans l),Option.some.inj (right.symm.trans r),
    Option.some.inj (ty.symm.trans t)]
  exact p

variable (R : Book N U) (C : GuardedPremises.Interpretation (Names N))
    (entries : ConversionLibrary.Entries R.places R.old R.theory U R.safety R.root)
    (records : ProjectionLibrary.Covers R.places R.old R.theory U R.safety R.root)
    (registered : R.Steps C CoreReadback.primitives)
    (path : Extension R.root env hs Γ) (ctx : R.Context env hs Γ)

include entries records path in
theorem issue (pair : ReadbackTerms.Pair U R.names R.theory R.safety env Γ a b w) :
    From (Issued R.old) ⟨Ω,hs,convert a b w⟩ := by
  obtain ⟨_,_,_,left,right,ty,d⟩ := pair
  exact at_words (ReferenceConversion.compared entries records d path) left.word right.word ty.word

include entries records registered path ctx

theorem raw :
    From (Issued R.old) ⟨Ω,hs,convert a b w⟩ ↔
      ReadbackTerms.Pair U R.names R.theory R.safety env Γ a b w :=
  ⟨R.recover C registered path ctx,issue R entries records path⟩

theorem named (left : Reads U R.names env a x) (right : Reads U R.names env b y)
    (ty : Reads U R.names env w A) :
    From (Issued R.old) ⟨Ω,hs,convert a b w⟩ ↔ Revision.Derives R.theory U R.safety Γ x y A :=
  ⟨fun h => ReadbackTerms.interpret ctx.toState (R.recover C registered path ctx h) left right ty,
   fun d => issue R entries records path ⟨_,_,_,left,right,ty,d⟩⟩

theorem expressions (wx : x.LevelWF U) (wy : y.LevelWF U) (wa : A.LevelWF U)
    (nx : x.NamesIn R.names) (ny : y.NamesIn R.names) (na : A.NamesIn R.names) :
    Compared R.old env hs x y A ↔ Revision.Derives R.theory U R.safety Γ x y A := by
  refine ⟨?_,fun d => ReferenceConversion.compared entries records d path⟩
  rintro ⟨_,_,_,l,r,t,p⟩
  exact (named R C entries records registered path ctx ⟨wx,nx,l⟩ ⟨wy,ny,r⟩ ⟨wa,na,t⟩).mp p

variable (ordered : (R.old.map Prod.fst).Nodup)
include ordered

theorem selected (F : Host N) :
    ContextualAnswer.Selected F (Issued R.old) ⟨Ω,hs,convert a b w⟩ ↔
      ReadbackTerms.Pair U R.names R.theory R.safety env Γ a b w :=
  (ContextualAssumptions.comparison R.places _ _ _ (Files.declaresOnce R.places ordered) ctx.locals F).trans
    (raw R C entries records registered path ctx)

theorem sublibrary :
    Answer R.old hs a b w ↔ ReadbackTerms.Pair U R.names R.theory R.safety env Γ a b w :=
  (Answer.iff_derived R.places ctx.locals ordered).trans (raw R C entries records registered path ctx)

end
end ReadbackAgreement
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
