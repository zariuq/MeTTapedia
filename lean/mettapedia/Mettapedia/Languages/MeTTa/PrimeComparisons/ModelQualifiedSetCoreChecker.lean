module

public import Mettapedia.GSLT.LanguageDef.ModelQualifiedChecker
public import Mettapedia.Languages.Megalodon.SetCoreSemanticAuthority

public meta import Mettapedia.GSLT.LanguageDef.ModelQualifiedChecker
import all Mettapedia.GSLT.LanguageDef.ModelQualifiedChecker
public meta import Mettapedia.Languages.Megalodon.SetCoreSemanticAuthority
import all Mettapedia.Languages.Megalodon.SetCoreSemanticAuthority
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Lemmas
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.String.PosRaw
import all Init.Data.String.Bootstrap
import all Init.Data.String.Termination
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# The base checker extended with a partial set-core lane

The existing base checker combines a complete atomless model decision with a
finite native-refinement checker.  This module extends its statement and
certificate languages with the independently meaningful Megalodon set-core
authority via `ModelSoundLaneExtension`.

The earlier base checker enters exactly through a tagged prior lane.  Set-core formulas
enter `modelSound` with ordinary Mathdata proof certificates.  Their native
scope is the structurally covered reflexive-implication fragment, while their
meaning is validity in every selected extensional membership model.  Hence
the combined layer is sound but intentionally not semantically complete.

This is a proper set-core fragment, not the full HOTG preamble.  Evidence and
contract tags remain disjoint, and unsupported contract kinds fail closed.

Formerly `Mettapedia.Languages.MeTTa.PrimeComparisons.PluralNIKBaseCheckerSetCore`, part of the native inference kernel (NIK) development of 2026-08-11 to 2026-10-08; renamed to its subject name on 2026-10-08.
The namespace was `Mettapedia.Languages.MeTTa.PrimeComparisons.PluralNIKBaseCheckerSetCore`; it is now `Mettapedia.Languages.MeTTa.PrimeComparisons.ModelQualifiedSetCoreChecker`.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ModelQualifiedSetCoreChecker

open Mettapedia.GSLT.LanguageDef.KernelAuthority
open Mettapedia.GSLT.LanguageDef.DerivabilitySemanticQualification
open Mettapedia.GSLT.LanguageDef.HeterogeneousTheory
open Mettapedia.GSLT.LanguageDef.SemanticEvidence
open Mettapedia.GSLT.LanguageDef

abbrev priorStatement :=
  Mettapedia.GSLT.LanguageDef.ModelQualifiedChecker.Statement

abbrev priorCertificate :=
  Mettapedia.GSLT.LanguageDef.ModelQualifiedChecker.Certificate

abbrev priorLayer :=
  Mettapedia.GSLT.LanguageDef.ModelQualifiedChecker.layer

abbrev setCoreTheory :=
  Mettapedia.Languages.Megalodon.SetCoreSemanticAuthority.theory

abbrev setCoreContract :=
  Mettapedia.Languages.Megalodon.SetCoreSemanticAuthority.contract

/-! ## Extended statements, meanings, and evidence -/

/-- Retain every old lower statement and add an external set-core formula. -/
abbrev Statement : Nat → Type :=
  ModelSoundLaneExtension.Statement priorStatement setCoreTheory

/-- Evidence provenance remains visible at the plural boundary. -/
abbrev Certificate : Type :=
  ModelSoundLaneExtension.Certificate priorLayer setCoreContract

/-- Native scope is inherited on old claims.  The set-core lane exposes only
the fragment covered by its qualified native checker. -/
abbrev Scope : LowerContract Statement 1 → Prop :=
  ModelSoundLaneExtension.Scope priorLayer

/-- Meaning is inherited on old claims.  Set-core `modelSound` means external
validity, which is strictly broader than the selected native scope. -/
abbrev Meaning : LowerContract Statement 1 → Prop :=
  ModelSoundLaneExtension.Meaning priorLayer

abbrev checker : Checker (LowerContract Statement 1) Certificate :=
  ModelSoundLaneExtension.checker priorLayer setCoreContract

theorem checker_sound : checker.Sound Scope :=
  ModelSoundLaneExtension.checker_sound priorLayer setCoreContract

theorem checker_complete : checker.CertificateComplete Scope :=
  ModelSoundLaneExtension.checker_complete priorLayer setCoreContract

theorem scope_sound : ∀ claim, Scope claim → Meaning claim :=
  ModelSoundLaneExtension.scope_sound priorLayer

theorem checker_authority : checker.Authority Scope :=
  ModelSoundLaneExtension.checker_authority priorLayer setCoreContract

abbrev «layer» : BootstrapLayer Statement 1 :=
  ModelSoundLaneExtension.layer priorLayer setCoreContract

/-! ## Exact inclusions -/

abbrev liftPriorClaim (claim : LowerContract priorStatement 1) :
    LowerContract Statement 1 :=
  ModelSoundLaneExtension.liftPriorClaim (extTheory := setCoreTheory) claim

abbrev priorInclusion : CertifiedTranslation
    priorLayer.toAuthorityContract layer.toAuthorityContract :=
  ModelSoundLaneExtension.priorInclusion priorLayer setCoreContract

theorem priorInclusion_conservative :
    priorInclusion.toTheoryTranslation.Conservative :=
  ModelSoundLaneExtension.priorInclusion_conservative priorLayer setCoreContract

abbrev setCoreModelClaim
    (formula : Mettapedia.Languages.Megalodon.SetCoreSemanticAuthority.ClosedFormula) :
    LowerContract Statement 1 :=
  ModelSoundLaneExtension.extModelClaim (priorStatement := priorStatement)
    (extTheory := setCoreTheory) formula

abbrev setCoreSourceSoundClaim
    (formula : Mettapedia.Languages.Megalodon.SetCoreSemanticAuthority.ClosedFormula) :
    LowerContract Statement 1 :=
  ModelSoundLaneExtension.extSourceSoundClaim (priorStatement := priorStatement)
    (extTheory := setCoreTheory) formula

/-- The external set-core authority enters the base checker at exactly the
`modelSound` contract kind. -/
abbrev setCoreToBaseChecker : CertifiedTranslation
    setCoreContract layer.toAuthorityContract :=
  ModelSoundLaneExtension.extInclusion priorLayer setCoreContract

theorem setCoreToBaseChecker_conservative :
    setCoreToBaseChecker.toTheoryTranslation.Conservative :=
  ModelSoundLaneExtension.extInclusion_conservative priorLayer setCoreContract

/-! ## Semantic incompleteness is retained honestly -/

/-- A valid quantified identity which is not a top-level reflexive
implication and therefore lies outside the current set-core proof scope. -/
def quantifiedIdentity :
    Mettapedia.Languages.Megalodon.SetCoreSemanticAuthority.ClosedFormula :=
  .all (.imp (.predicate (.var 0)) (.predicate (.var 0)))

theorem quantifiedIdentity_valid :
    Mettapedia.Languages.Megalodon.SetCoreSemanticAuthority.Valid
      quantifiedIdentity :=
  fun _model _value predicateHolds => predicateHolds

theorem quantifiedIdentity_not_covered :
    Not (Mettapedia.Languages.Megalodon.SetCoreSemanticAuthority.Covered
      quantifiedIdentity) := by
  rintro ⟨_, equality⟩
  cases equality

theorem quantifiedIdentity_meaning :
    Meaning (setCoreModelClaim quantifiedIdentity) :=
  quantifiedIdentity_valid

theorem quantifiedIdentity_not_scope :
    Not (Scope (setCoreModelClaim quantifiedIdentity)) :=
  quantifiedIdentity_not_covered

/-- One sound partial lane makes global derivability-to-semantics
qualification nonconservative.  The exact set-core inclusion itself remains
conservative. -/
theorem layer_qualification_not_conservative :
    Not ((qualification layer.toAuthorityContract).toTheoryTranslation.Conservative) :=
  qualification_not_conservative_of_semantic_gap
    layer.toAuthorityContract () (setCoreModelClaim quantifiedIdentity)
    quantifiedIdentity_meaning quantifiedIdentity_not_scope

/-! ## Positive and negative controls -/

namespace Canary

theorem setCore_identity_replays :
    checker.check
        (setCoreModelClaim
          Mettapedia.Languages.Megalodon.SetCoreSemanticAuthority.identityFormula)
        (.inr
          (Mettapedia.Languages.Megalodon.SetCoreSemanticAuthority.reflexiveProof
            Mettapedia.Languages.Megalodon.SetCoreSemanticAuthority.predicateFormula)) =
      true :=
  Mettapedia.Languages.Megalodon.SetCoreSemanticAuthority.identity_replays

theorem setCore_claim_rejects_prior_certificate (certificate : priorCertificate) :
    checker.check
        (setCoreModelClaim
          Mettapedia.Languages.Megalodon.SetCoreSemanticAuthority.identityFormula)
        (.inl certificate) = false :=
  ModelSoundLaneExtension.ext_claim_rejects_prior_certificate priorLayer setCoreContract _ certificate

theorem prior_claim_rejects_setCore_certificate
    (proof : Mettapedia.Languages.Megalodon.MathdataKernel.Pf) :
    checker.check
        (liftPriorClaim
          (Mettapedia.GSLT.LanguageDef.ModelQualifiedChecker.modelClaim
            Mettapedia.GSLT.LanguageDef.AtomlessBooleanFirstOrderDecision.Canary.properPartSentence))
        (.inr proof) = false :=
  ModelSoundLaneExtension.prior_claim_rejects_ext_certificate priorLayer setCoreContract _ proof

theorem setCore_sourceSound_rejected
    (proof : Mettapedia.Languages.Megalodon.MathdataKernel.Pf) :
    checker.check
        (setCoreSourceSoundClaim
          Mettapedia.Languages.Megalodon.SetCoreSemanticAuthority.identityFormula)
        (.inr proof) = false :=
  ModelSoundLaneExtension.ext_sourceSound_rejected priorLayer setCoreContract _ proof

end Canary

#print axioms checker_sound
#print axioms checker_complete
#print axioms scope_sound
#print axioms «layer»
#print axioms priorInclusion
#print axioms priorInclusion_conservative
#print axioms setCoreToBaseChecker
#print axioms setCoreToBaseChecker_conservative
#print axioms quantifiedIdentity_valid
#print axioms quantifiedIdentity_not_covered
#print axioms layer_qualification_not_conservative
#print axioms Canary.setCore_identity_replays
#print axioms Canary.setCore_claim_rejects_prior_certificate
#print axioms Canary.prior_claim_rejects_setCore_certificate
#print axioms Canary.setCore_sourceSound_rejected

end Mettapedia.Languages.MeTTa.PrimeComparisons.ModelQualifiedSetCoreChecker

end
