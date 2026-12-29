module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicTests
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CollectedFamilies

/-!
# Reading a single entry of a mixed article

A displayed group contributes one question per type former and
constructor in addition to its telescope and flags. The checks
precede publication. A successful answer identifies a reference
event which can differ only in its reconstructed field levels.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.LanguageDef.Parametric
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event)
open Revision.Layout (Request)
open _root_.Lean (Name)
open ThreeFamilies (Symbol)
open StandardDirectory (Directory)
open DeclarationOrder (Library Allows)
open Articles (Policy)
open Files (Names)
open Ordinary (params)
open FieldIndices (Scope)
open FormationSpine (Header)
open InductiveFiles (Family)
open MixedReadback (Correspondence)
open MixedArticleAgreement (Question)
open FamilyDomains (InhabitedSort)
open FamilyReading (Display Format Indexing Prefix line)
open RowPermissions (marker)
open CollectedFamilies (Restores)
open LeanDeclarations.Revised (Admits)
open RawPublications (MayAsk)
open PublicationOrder (Vacant)

namespace PublicArticle

noncomputable section

inductive Submission {N : Type} (M : Places N) (f : Symbol → N) (α : AxiomPolicy)
    (old : Library N) (t : Theory) (p : Policy) :
    Name → Files.Says N → Event → List Test → Prop where
  | standard {n S e} :
      RawArticle.Submission M f α old t p n S e →
      Submission M f α old t p n S e (ordinary α e)
  | group {r : Request} {P : Name → Prop} {root : Scope (Names N) (params r.d.uvars)}
      {rule : ReadbackTerms.LocalRule} {D : ReadbackScope.Reader N r.d.uvars P}
      {Δ : List (Ty H Empty)} {h : Header (Names N) (params r.d.uvars) Δ}
      {ms : List (Family (Names N) Δ)} {a : Features} {flags : List Features} :
      Correspondence (U := r.d.uvars) ⟨M,P,t,.safe,root,old,rule⟩ D →
      Display (U := r.d.uvars) ⟨M,P,t,.safe,root,old,rule⟩ r.d (marker r) h ms →
      Format r a flags → Indexing t r.d →
      (1 < r.d.norig → InhabitedSort t .safe r.d.uvars r.d.params.reverse r.d.resultLevel) →
      Submission M f α old t p (r.d.typeName 0)
        (line r ⟨M,P,t,.safe,root,old,rule⟩ a h ms) (.family r) (family r a)

def Answer (α : AxiomPolicy) (t : Theory) (e : Event) :=
  ∃ e', Restores e e' ∧ Question α t e'

variable {N : Type} {M : Places N} {f : Symbol → N} {α : AxiomPolicy} {old : Library N}
    {t : Theory} {p : Policy} {n : Name} {S : Files.Says N} {e : Event} {qs : List Test}

theorem Answer.publish (answer : Answer α t e) (openSlot : Vacant t e) :
    ∃ e', Restores e e' ∧ Admits α t e' := by
  obtain ⟨e',same,yes⟩ := answer
  exact ⟨e',same,(MixedArticleAgreement.admitted ((same.free t).mp openSlot)).mp yes⟩

theorem Submission.read [DecidableEq N] (input : Submission M f α old t p n S e qs)
    (C : GuardedPremises.Interpretation (Names N)) (refer : N → Name)
    (addresses : Directory f old t) (edition : t.earlierGuard = .semEqZero)
    (prior : Prefix t) (ordered : (old.map Prod.fst).Nodup)
    (scope : LibraryRenaming.Scoped p (old.map Prod.fst) S) (free : MayAsk t e) :
    (Allows C p old S ↔ ∀ q ∈ qs, q.holds t) ∧ ((∀ q ∈ qs, q.holds t) → Answer α t e) := by
  cases input with
  | standard raw =>
    have item := raw.material (refer := refer) addresses edition free
    have test := (raw.obligations_iff addresses edition prior.valid ordered scope free).trans
      (at_ordinary α e t).symm
    exact ⟨(item.one C prior.valid ordered scope).trans test,fun h => ⟨e,.same e,test.mpr h⟩⟩
  | @group r P root rule D Δ h ms a flags book display fmt index seed =>
    have vacant := free.other (by nofun)
    have test := at_family (r := r) (R := ⟨M,P,t,.safe,root,old,rule⟩) rfl a
    refine ⟨(FamilyReading.admission display book rfl prior.valid prior.names fmt vacant C).trans test.symm,?_⟩
    intro checks
    obtain ⟨pick,basis⟩ := FamilyReading.recover display book rfl fmt vacant prior seed index (test.mp checks) α
    exact ⟨_,.fields pick r,(FamilyAdmission.admissible prior.valid).mpr basis⟩

end
end PublicArticle
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
