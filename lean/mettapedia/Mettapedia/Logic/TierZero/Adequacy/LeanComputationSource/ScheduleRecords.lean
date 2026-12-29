module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleViews
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IffInterpretation

/-!
# Receiving projection and eta questions from the actual schedule

When the schedule contains the equivalence record, the only extra
requirements concern domains along the two declared telescopes.
Each field is a proof, so even computation needs only the supplied
prefix up to that field. In the absence of the publication, source
inversion excludes every record header.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision
open CanonicalFamilies (Group)

namespace BranchSchedule

noncomputable section

open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Facts)
open Articles (Judged)
open Files (Names)
open FieldIndices (Scope)
open NameCoverage (Active)
open FamilyFormation.WrittenOut (T)
open UnseenValues (head)
open ValueWords (reading)
open IssuedVocabulary (Preserves)

variable {N : Type} {xs : List Command} {large : Bool} {f : Key → N} {M : Places N}
    {D : Index N} {U other : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl}

open CodedDerivations
open Mettapedia.GSLT.LanguageDef

variable {S : Files.Says N}

open Elimination (block)

variable {k : T (Names N) Ω head} {b : T (Names N) Ω block}

open ConstructorLookup (eta)

variable {c : T (Names N) Ω Articles.name} {guard : Option (T (Names N) Ω UnseenValues.level)}

open ReadbackTerms (Entered)
open TypedSpine (DeclaredDomains)
open EquivalenceRecord (descriptor)

theorem grants (large : Bool) (good : ordered [] xs = true)
    (used : Entry.standard .equivalence ∈ published xs) :
    (finalTheory large xs).allow Features.projections iffName = true ∧
    (finalTheory large xs).allow Features.eta iffName = true := by
  have more := growth Theory.init (Group.iff.reference .standard)
    ((reference large).mpr good).1 (posted large used)
  exact ⟨more.keep rfl,more.keep rfl⟩

variable [DecidableEq N]
variable {old : DeclarationOrder.Library N} {current : Theory}
    (prior : Continued M D f large xs old current) (U other : Nat)
    (agreement : Entry.standard .equivalence ∈ published xs →
      ∀ ⦃Γ⦄, Entered .introduced U (Active current) current .safe Γ →
        DeclaredDomains current U .safe Γ (.const iffName []) canonicalIffType ∧
        DeclaredDomains current U .safe Γ (.const iffIntroName []) canonicalIffIntroType)
include prior agreement

theorem records_at :
    TypedSpine.Records (snapshot M (directory f large xs D) old current U) (reading (snapshot M (directory f large xs D) old current U) other) := by
  intro Ω env hs Γ w c k b v guard S path ctx header subject typed
  let R := snapshot M (directory f large xs D) old current U
  have layers := Preserves.layers (D := reading R other) path
  obtain ⟨used,rfl,rfl,rfl,w₁,w₂,rfl,rfl,rfl⟩ := record_view
    (other := other) prior ctx.toState header
  have location := EquivalenceRecord.located (M := M) (U := U)
    (listed large D [] prior.assigned.distinct prior.order used).found layers
  have installed := prior.iff_header used
  have owner : R.names iffName := ⟨_,installed.1,by decide⟩
  have maker : R.names iffIntroName := ⟨_,installed.2,by decide⟩
  obtain ⟨p,q,rfl,left,right⟩ := EquivalenceRecord.parts (M := M) (U := U) (other := other)
    (w := w₁) (z := w₂) location owner ctx.distinct subject
  obtain ⟨typeWord,ctorWord,telescope⟩ := EquivalenceRecord.words location owner maker left right
  obtain ⟨domain,construct⟩ := agreement used ctx.entered
  obtain ⟨projection,eta⟩ := grants large prior.order used
  obtain ⟨x,proof⟩ := typed
  have history := prior.history
  have support := prior.stable
  obtain ⟨pTyped,qTyped⟩ := EquivalenceRecord.propositions installed history.valid.hidden
    (TypedSpine.projected history support) (TypeFormation.safe_projected history support rfl)
    (P := R.names) ctx.entered domain proof
  have row := EquivalenceRecord.typed installed pTyped qTyped
  have fieldsTyped := EquivalenceRecord.field_types history.valid.revision history.valid.hidden pTyped qTyped
  exact ⟨iffName,descriptor,[],[p,q],[],EquivalenceRecord.fields p q,location.field,
    ⟨owner,row,typeWord,ctorWord,telescope,EquivalenceRecord.parameters p q⟩,
    ⟨prior.grows.keep projection,⟨[],[.bvar 3,.bvar 2],rfl⟩,fieldsTyped,.inr ⟨EquivalenceRecord.proof_result _,construct⟩⟩,
    fun _ => ⟨rfl,prior.grows.keep eta,rfl,EquivalenceRecord.shared installed domain,EquivalenceRecord.result p q⟩⟩

theorem record_directory :
    ReadbackRecords.Directory (snapshot M (directory f large xs D) old current U) (reading (snapshot M (directory f large xs D) old current U) other) :=
  (records_at prior U other agreement).directory prior.history.valid.hidden
    (TypedSpine.projected prior.history prior.stable) rfl

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
