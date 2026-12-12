module

public import Mettapedia.GSLT.LanguageDef.DerivabilitySemanticQualification
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ModelQualifiedSetCoreChecker
public import Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority

public meta import Mettapedia.GSLT.LanguageDef.DerivabilitySemanticQualification
import all Mettapedia.GSLT.LanguageDef.DerivabilitySemanticQualification
public meta import Mettapedia.Languages.MeTTa.PrimeComparisons.ModelQualifiedSetCoreChecker
import all Mettapedia.Languages.MeTTa.PrimeComparisons.ModelQualifiedSetCoreChecker
public meta import Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority
import all Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority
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
# The base checker extended with a selected set-operation lane

This module conservatively extends the set-core base checker with a
separate external authority for empty set, big union, and powerset via
`ModelSoundLaneExtension`.  Earlier atomless, native-refinement, and set-core
statements retain their exact tagged representations.  Operation formulas enter
only the `modelSound` contract kind, with ordinary Mathdata proof certificates
and independent extensional model validity.

The selected operation scope is sound but intentionally incomplete.  A valid
formula outside the five authored rules remains meaningful without acquiring
a native certificate, and unsupported contract kinds fail closed.

Formerly `Mettapedia.Languages.MeTTa.PrimeComparisons.PluralNIKBaseCheckerSetOperation`, part of the native inference kernel (NIK) development of 2026-08-11 to 2026-10-08; renamed to its subject name on 2026-10-08.
The namespace was `Mettapedia.Languages.MeTTa.PrimeComparisons.PluralNIKBaseCheckerSetOperation`; it is now `Mettapedia.Languages.MeTTa.PrimeComparisons.ModelQualifiedSetOperationChecker`.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ModelQualifiedSetOperationChecker

open Mettapedia.GSLT.LanguageDef.KernelAuthority
open Mettapedia.GSLT.LanguageDef.DerivabilitySemanticQualification
open Mettapedia.GSLT.LanguageDef.HeterogeneousTheory
open Mettapedia.GSLT.LanguageDef.SemanticEvidence
open Mettapedia.GSLT.LanguageDef

abbrev priorStatement :=
  Mettapedia.Languages.MeTTa.PrimeComparisons.ModelQualifiedSetCoreChecker.Statement

abbrev priorCertificate :=
  Mettapedia.Languages.MeTTa.PrimeComparisons.ModelQualifiedSetCoreChecker.Certificate

abbrev priorLayer :=
  Mettapedia.Languages.MeTTa.PrimeComparisons.ModelQualifiedSetCoreChecker.layer

abbrev operationTheory :=
  Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.theory

abbrev operationContract :=
  Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.contract

/-! ## Extended statements, meanings, and evidence -/

abbrev Statement : Nat → Type :=
  ModelSoundLaneExtension.Statement priorStatement operationTheory

abbrev Certificate : Type :=
  ModelSoundLaneExtension.Certificate priorLayer operationContract

abbrev Scope : LowerContract Statement 1 → Prop :=
  ModelSoundLaneExtension.Scope priorLayer

abbrev Meaning : LowerContract Statement 1 → Prop :=
  ModelSoundLaneExtension.Meaning priorLayer

abbrev checker : Checker (LowerContract Statement 1) Certificate :=
  ModelSoundLaneExtension.checker priorLayer operationContract

theorem checker_sound : checker.Sound Scope :=
  ModelSoundLaneExtension.checker_sound priorLayer operationContract

theorem checker_complete : checker.CertificateComplete Scope :=
  ModelSoundLaneExtension.checker_complete priorLayer operationContract

theorem scope_sound : ∀ claim, Scope claim → Meaning claim :=
  ModelSoundLaneExtension.scope_sound priorLayer

theorem checker_authority : checker.Authority Scope :=
  ModelSoundLaneExtension.checker_authority priorLayer operationContract

abbrev «layer» : BootstrapLayer Statement 1 :=
  ModelSoundLaneExtension.layer priorLayer operationContract

/-! ## Exact inclusions -/

abbrev liftPriorClaim (claim : LowerContract priorStatement 1) :
    LowerContract Statement 1 :=
  ModelSoundLaneExtension.liftPriorClaim (extTheory := operationTheory) claim

abbrev priorInclusion : CertifiedTranslation
    priorLayer.toAuthorityContract layer.toAuthorityContract :=
  ModelSoundLaneExtension.priorInclusion priorLayer operationContract

theorem priorInclusion_conservative :
    priorInclusion.toTheoryTranslation.Conservative :=
  ModelSoundLaneExtension.priorInclusion_conservative priorLayer operationContract

abbrev operationModelClaim (formula : operationTheory.Claim ()) :
    LowerContract Statement 1 :=
  ModelSoundLaneExtension.extModelClaim (priorStatement := priorStatement)
    (extTheory := operationTheory) formula

abbrev operationSourceSoundClaim (formula : operationTheory.Claim ()) :
    LowerContract Statement 1 :=
  ModelSoundLaneExtension.extSourceSoundClaim (priorStatement := priorStatement)
    (extTheory := operationTheory) formula

abbrev operationToBaseChecker : CertifiedTranslation
    operationContract layer.toAuthorityContract :=
  ModelSoundLaneExtension.extInclusion priorLayer operationContract

theorem operationToBaseChecker_conservative :
    operationToBaseChecker.toTheoryTranslation.Conservative :=
  ModelSoundLaneExtension.extInclusion_conservative priorLayer operationContract

/-! ## The selected semantic gap remains visible -/

theorem identity_meaning :
    Meaning (operationModelClaim
      Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.identityFormula) :=
  Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.identity_valid

theorem identity_not_scope :
    Not (Scope (operationModelClaim
      Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.identityFormula)) :=
  Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.identity_not_covered

theorem layer_qualification_not_conservative :
    Not ((qualification layer.toAuthorityContract).toTheoryTranslation.Conservative) :=
  qualification_not_conservative_of_semantic_gap
    layer.toAuthorityContract ()
    (operationModelClaim
      Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.identityFormula)
    identity_meaning identity_not_scope

/-! ## Positive and negative controls -/

namespace Canary

theorem unionIntroduction_replays :
    checker.check
      (operationModelClaim
        Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.unionIntroFormula)
      (.inr
        Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.AxiomTag.unionIntro.proof) =
      true :=
  Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.Canary.unionIntro_replays

theorem operation_claim_rejects_prior_certificate (certificate : priorCertificate) :
    checker.check
      (operationModelClaim
        Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.unionIntroFormula)
      (.inl certificate) = false :=
  ModelSoundLaneExtension.ext_claim_rejects_prior_certificate priorLayer operationContract _ certificate

theorem prior_claim_rejects_operation_certificate
    (proof : Mettapedia.Languages.Megalodon.MathdataKernel.Pf) :
    checker.check
      (liftPriorClaim
        (Mettapedia.Languages.MeTTa.PrimeComparisons.ModelQualifiedSetCoreChecker.setCoreModelClaim
          Mettapedia.Languages.Megalodon.SetCoreSemanticAuthority.identityFormula))
      (.inr proof) = false :=
  ModelSoundLaneExtension.prior_claim_rejects_ext_certificate priorLayer operationContract _ proof

theorem operation_sourceSound_rejected
    (proof : Mettapedia.Languages.Megalodon.MathdataKernel.Pf) :
    checker.check
      (operationSourceSoundClaim
        Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.unionIntroFormula)
      (.inr proof) = false :=
  ModelSoundLaneExtension.ext_sourceSound_rejected priorLayer operationContract _ proof

theorem universalMembership_not_meaning :
    Not (Meaning (operationModelClaim
      Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.universalMembership)) :=
  Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.universalMembership_not_valid

end Canary

#print axioms checker_sound
#print axioms checker_complete
#print axioms scope_sound
#print axioms «layer»
#print axioms priorInclusion
#print axioms priorInclusion_conservative
#print axioms operationToBaseChecker
#print axioms operationToBaseChecker_conservative
#print axioms identity_meaning
#print axioms identity_not_scope
#print axioms layer_qualification_not_conservative
#print axioms Canary.unionIntroduction_replays
#print axioms Canary.operation_claim_rejects_prior_certificate
#print axioms Canary.prior_claim_rejects_operation_certificate
#print axioms Canary.operation_sourceSound_rejected
#print axioms Canary.universalMembership_not_meaning

end Mettapedia.Languages.MeTTa.PrimeComparisons.ModelQualifiedSetOperationChecker

end
