module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicSubmission

/-!
# Opening a group after ordinary publications

The old ordinary directory supplies both directions of conversion.
The public header and constructor syntax already bounds every term
outside the group. The marker must be that of the proposed flags.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Layout (Request)
open _root_.Lean (Name)
open ThreeFamilies (Symbol)
open DeclarationOrder (Library)
open Articles (Policy)
open Files (Names)
open Ordinary (params)
open FormationSpine (Header)
open InductiveFiles (Family)
open FamilyDomains (InhabitedSort)
open FamilyReading (Display Format Indexing line)
open RowPermissions (marker)
open OrdinaryPrefix (active book Prefix)
open FamilyControls (Directory environment)
open OrdinaryAgreement (Distinct)

namespace PublicArticle

noncomputable section

variable {N : Type} {M : Places N} {d : Directory N} {refer : N → Name} {r : Request}
    {old : Library N} {t : Theory} {Δ : List (Ty H Empty)} {h : Header (Names N) (params r.d.uvars) Δ}
    {ms : List (Family (Names N) Δ)} {a : Features} {flags : List Features}

variable (input : ConstructorArticle.Input (environment M d) d.names refer r.d h ms)
    (level : r.d.resultLevel.WF r.d.uvars)
    (rows : MemberRendering.rows (HeaderScope.push h (environment M d r.d.uvars))
      (HeaderScope.owners h) (marker r) r.d = some ms)
include input level rows

theorem displayed :
    Display (book M d refer old t r.d.uvars) r.d (marker r) h ms := by
  refine ⟨input.publicOnly,input.names.parameters,?_,⟨?_,input.indices⟩,level,input.names.written,rows⟩
  · have all := input.names.indices
    rw [PublicFormation.publicTypes,input.publicOnly,InductDecl.ntypes,List.take_length] at all
    exact all
  · intro p present f mem
    have proposed := input.fields p present f mem
    unfold ConstructorArticle.External at proposed
    unfold FamilyReading.Outside
    cases how : f.kind <;> rw [how] at proposed <;> exact proposed

theorem after_ordinary (before : Prefix M d refer old t) (labels : Distinct d (active d refer))
    (fmt : Format r a flags) (index : Indexing t r.d)
    (seed : 1 < r.d.norig → InhabitedSort t .safe r.d.uvars r.d.params.reverse r.d.resultLevel)
    (α : AxiomPolicy) (p : Policy) (f : Symbol → N) :
    Submission M f α old t p (r.d.typeName 0)
      (line r (book M d refer old t r.d.uvars) a h ms) (.family r) (family r a) :=
  .group (MixedReadback.Correspondence.ordinary (before.exactBook labels _))
    (displayed input level rows) fmt index seed

end
end PublicArticle
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
