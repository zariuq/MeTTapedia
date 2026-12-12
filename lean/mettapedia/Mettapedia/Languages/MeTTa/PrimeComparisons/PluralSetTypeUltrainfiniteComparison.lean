module

public import Mettapedia.GSLT.LanguageDef.CertificateGSLTStoneQualificationBoundary
public import Mettapedia.GSLT.LanguageDef.CertifiedTheoryCategory
public import Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationGrounding

/-!
# Extensional set, intensional type, and ultrainfinite grounds in one candidate waist

The established candidate authority already retains finite-stage atomless
semantics, externally interpreted set fragments, structural DTT, and one
independently meaningful dependent-Pi computation.  This module adds two
Stone presentations of one unchanged CertificateGSLT checker:

* ordinary Cantor-clopen meaning; and
* a free-ultrafilter perspective with one additional cofinite meaning.

Every public role returns a bundled conservative authority route into the
resulting host.  A role is therefore not a capability label: it carries the
source theory, source checker, exact certificate translation, and reflection
theorem.  The free perspective is deliberately not identified with the
ordinary Stone ground merely because their checkers agree.

This remains a selected base checker.  The set nodes cover the proved set core and
empty/union/powerset fragment, while the computational type node covers the
proved dependent-Pi beta cell.  No full HOTG or full DTT authority is claimed.

Formerly `Mettapedia.Languages.MeTTa.PrimeComparisons.PluralNIKSetTypeUltrainfiniteWaist`, part of the native inference kernel (NIK) development of 2026-08-11 to 2026-10-08; renamed to its subject name on 2026-10-08.
The namespace was `Mettapedia.Languages.MeTTa.PrimeComparisons.PluralNIKSetTypeUltrainfiniteWaist`; it is now `Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison`.
-/

@[expose] public section

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel

set_option autoImplicit false

open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison

open Mettapedia.GSLT.LanguageDef.CertifiedTheoryCategory
open Mettapedia.GSLT.LanguageDef.HeterogeneousTheory
open Mettapedia.GSLT.LanguageDef.CertificateGSLTHeterogeneousAuthority
open Mettapedia.GSLT.LanguageDef.CertificateGSLTStoneGunkSemanticAuthority
open Mettapedia.GSLT.LanguageDef.CertificateGSLTStoneUltraBasisBridge

universe u v

noncomputable section

protected abbrev priorTheory :=
  Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationComparison.theory.{u, v}
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (priorTheory)

protected abbrev priorContract :=
  Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationComparison.contract.{u, v}
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (priorContract)

protected abbrev ordinaryTheory :=
  Mettapedia.GSLT.LanguageDef.CertificateGSLTHeterogeneousAuthority.theory
    presentation
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (ordinaryTheory)

protected abbrev ordinaryContract :=
  Mettapedia.GSLT.LanguageDef.CertificateGSLTHeterogeneousAuthority.contract
    presentation
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (ordinaryContract)

protected abbrev freeTheory :=
  Mettapedia.GSLT.LanguageDef.CertificateGSLTHeterogeneousAuthority.theory
    freePresentation
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (freeTheory)

protected abbrev freeContract :=
  Mettapedia.GSLT.LanguageDef.CertificateGSLTHeterogeneousAuthority.contract
    freePresentation
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (freeContract)

/-! ## Conservative plural host -/

protected def stoneTheory := Coproduct.theory ordinaryTheory freeTheory
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (stoneTheory)

protected def stoneContract :=
  Coproduct.contract ordinaryTheory freeTheory ordinaryContract freeContract
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (stoneContract)

/-- The established candidate waist, ordinary Stone semantics, or the selected
free-ultrafilter perspective. -/
abbrev Kind := Sum
  Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationComparison.Kind
  (Sum Unit Unit)

def theory := Coproduct.theory priorTheory.{u, v} stoneTheory

def contract :=
  Coproduct.contract priorTheory.{u, v} stoneTheory priorContract.{u, v}
    stoneContract

def priorInclusion :=
  Coproduct.leftInclusion priorTheory.{u, v} stoneTheory priorContract.{u, v}
    stoneContract

protected def stoneInclusion :=
  Coproduct.rightInclusion priorTheory.{u, v} stoneTheory priorContract.{u, v}
    stoneContract
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (stoneInclusion)

def ordinaryStoneInclusion : CertifiedTranslation ordinaryContract contract :=
  CertifiedTranslation.comp
    (Coproduct.leftInclusion ordinaryTheory freeTheory ordinaryContract
      freeContract)
    stoneInclusion.{u, v}

def freePerspectiveInclusion : CertifiedTranslation freeContract contract :=
  CertifiedTranslation.comp
    (Coproduct.rightInclusion ordinaryTheory freeTheory ordinaryContract
      freeContract)
    stoneInclusion.{u, v}

theorem priorInclusion_conservative :
    priorInclusion.{u, v}.toTheoryTranslation.Conservative :=
  Coproduct.leftInclusion_conservative priorTheory.{u, v} stoneTheory
    priorContract.{u, v} stoneContract

theorem ordinaryStoneInclusion_conservative :
    ordinaryStoneInclusion.{u, v}.toTheoryTranslation.Conservative := by
  exact TheoryTranslation.Conservative.comp
    (Coproduct.leftInclusion ordinaryTheory freeTheory ordinaryContract
      freeContract).toTheoryTranslation
    stoneInclusion.{u, v}.toTheoryTranslation
    (Coproduct.leftInclusion_conservative ordinaryTheory freeTheory
      ordinaryContract freeContract)
    (Coproduct.rightInclusion_conservative priorTheory.{u, v} stoneTheory
      priorContract.{u, v} stoneContract)

theorem freePerspectiveInclusion_conservative :
    freePerspectiveInclusion.{u, v}.toTheoryTranslation.Conservative := by
  exact TheoryTranslation.Conservative.comp
    (Coproduct.rightInclusion ordinaryTheory freeTheory ordinaryContract
      freeContract).toTheoryTranslation
    stoneInclusion.{u, v}.toTheoryTranslation
    (Coproduct.rightInclusion_conservative ordinaryTheory freeTheory
      ordinaryContract freeContract)
    (Coproduct.rightInclusion_conservative priorTheory.{u, v} stoneTheory
      priorContract.{u, v} stoneContract)

/-! ## Exact routes for the already earned candidate faces -/

protected abbrev stagedTheory :=
  Mettapedia.GSLT.LanguageDef.GenerativeCantorSemanticGrounding.stagedTheory
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (stagedTheory)

protected abbrev stagedContract :=
  Mettapedia.GSLT.LanguageDef.GenerativeCantorSemanticGrounding.stagedContract
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (stagedContract)

protected abbrev setCoreTheory :=
  Mettapedia.Languages.Megalodon.SetCoreSemanticAuthority.theory
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (setCoreTheory)

protected abbrev setCoreContract :=
  Mettapedia.Languages.Megalodon.SetCoreSemanticAuthority.contract
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (setCoreContract)

protected abbrev setOperationTheory :=
  Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.theory
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (setOperationTheory)

protected abbrev setOperationContract :=
  Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.contract
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (setOperationContract)

protected abbrev structuralTheory :=
  Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.DeclarationAwareAuthority.theory
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (structuralTheory)

protected abbrev structuralContract :=
  Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.DeclarationAwareAuthority.contract
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (structuralContract)

protected abbrev dependentPiTheory :=
  Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.FourFaceDependentPiExperiment.CheckerProfile.theory.{u, v}
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (dependentPiTheory)

protected abbrev dependentPiContract :=
  Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.FourFaceDependentPiExperiment.CheckerProfile.contract.{u, v}
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (dependentPiContract)

def stagedToWaist : CertifiedTranslation stagedContract contract :=
  CertifiedTranslation.comp
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationGrounding.stagedToCandidate.{u, v}
    priorInclusion.{u, v}

theorem stagedToWaist_conservative :
    stagedToWaist.{u, v}.toTheoryTranslation.Conservative :=
  TheoryTranslation.Conservative.comp
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationGrounding.stagedToCandidate.{u, v}.toTheoryTranslation
    priorInclusion.{u, v}.toTheoryTranslation
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationGrounding.stagedToCandidate_conservative.{u, v}
    priorInclusion_conservative.{u, v}

def setCoreToWaist : CertifiedTranslation setCoreContract contract :=
  CertifiedTranslation.comp
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationGrounding.setCoreToCandidate.{u, v}
    priorInclusion.{u, v}

theorem setCoreToWaist_conservative :
    setCoreToWaist.{u, v}.toTheoryTranslation.Conservative :=
  TheoryTranslation.Conservative.comp
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationGrounding.setCoreToCandidate.{u, v}.toTheoryTranslation
    priorInclusion.{u, v}.toTheoryTranslation
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationGrounding.setCoreToCandidate_conservative.{u, v}
    priorInclusion_conservative.{u, v}

def setOperationToWaist : CertifiedTranslation setOperationContract contract :=
  CertifiedTranslation.comp
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationGrounding.operationToCandidate.{u, v}
    priorInclusion.{u, v}

theorem setOperationToWaist_conservative :
    setOperationToWaist.{u, v}.toTheoryTranslation.Conservative :=
  TheoryTranslation.Conservative.comp
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationGrounding.operationToCandidate.{u, v}.toTheoryTranslation
    priorInclusion.{u, v}.toTheoryTranslation
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationGrounding.operationToCandidate_conservative.{u, v}
    priorInclusion_conservative.{u, v}

protected def dependentPiToBoolean : CertifiedTranslation dependentPiContract
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison.contract :=
  CertifiedTranslation.comp
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralDependentPiComparison.dependentPiInclusion.{u, v}
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison.primeInclusion.{u, v}
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (dependentPiToBoolean)

private theorem dependentPiToBoolean_conservative :
    dependentPiToBoolean.{u, v}.toTheoryTranslation.Conservative :=
  TheoryTranslation.Conservative.comp
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralDependentPiComparison.dependentPiInclusion.{u, v}.toTheoryTranslation
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison.primeInclusion.{u, v}.toTheoryTranslation
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralDependentPiComparison.dependentPiInclusion_conservative.{u, v}
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison.primeInclusion_conservative.{u, v}

protected def dependentPiToAtomless : CertifiedTranslation dependentPiContract
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralAtomlessBooleanComparison.contract :=
  CertifiedTranslation.comp dependentPiToBoolean.{u, v}
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralAtomlessBooleanComparison.priorInclusion.{u, v}
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (dependentPiToAtomless)

private theorem dependentPiToAtomless_conservative :
    dependentPiToAtomless.{u, v}.toTheoryTranslation.Conservative :=
  TheoryTranslation.Conservative.comp
    dependentPiToBoolean.{u, v}.toTheoryTranslation
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralAtomlessBooleanComparison.priorInclusion.{u, v}.toTheoryTranslation
    dependentPiToBoolean_conservative.{u, v}
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralAtomlessBooleanComparison.priorInclusion_conservative.{u, v}

protected def dependentPiToPrior : CertifiedTranslation dependentPiContract
    priorContract :=
  CertifiedTranslation.comp dependentPiToAtomless.{u, v}
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationComparison.priorInclusion.{u, v}
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (dependentPiToPrior)

private theorem dependentPiToPrior_conservative :
    dependentPiToPrior.{u, v}.toTheoryTranslation.Conservative :=
  TheoryTranslation.Conservative.comp
    dependentPiToAtomless.{u, v}.toTheoryTranslation
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationComparison.priorInclusion.{u, v}.toTheoryTranslation
    dependentPiToAtomless_conservative.{u, v}
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationComparison.priorInclusion_conservative.{u, v}

def dependentPiToWaist : CertifiedTranslation dependentPiContract contract :=
  CertifiedTranslation.comp dependentPiToPrior.{u, v} priorInclusion.{u, v}

theorem dependentPiToWaist_conservative :
    dependentPiToWaist.{u, v}.toTheoryTranslation.Conservative :=
  TheoryTranslation.Conservative.comp
    dependentPiToPrior.{u, v}.toTheoryTranslation
    priorInclusion.{u, v}.toTheoryTranslation
    dependentPiToPrior_conservative.{u, v}
    priorInclusion_conservative.{u, v}

protected def structuralToBase : CertifiedTranslation structuralContract
    Mettapedia.Languages.MeTTa.PrimeComparisons.GuestAuthorityComparison.contract :=
  Mettapedia.Languages.MeTTa.PrimeComparisons.GuestAuthorityComparison.dttInclusion
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (structuralToBase)

private theorem structuralToBase_conservative :
    structuralToBase.toTheoryTranslation.Conservative :=
  Mettapedia.Languages.MeTTa.PrimeComparisons.GuestAuthorityComparison.dttInclusion_conservative

protected def structuralToSetCore : CertifiedTranslation structuralContract
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetCoreComparison.contract :=
  CertifiedTranslation.comp structuralToBase
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetCoreComparison.primeInclusion
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (structuralToSetCore)

private theorem structuralToSetCore_conservative :
    structuralToSetCore.toTheoryTranslation.Conservative :=
  TheoryTranslation.Conservative.comp structuralToBase.toTheoryTranslation
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetCoreComparison.primeInclusion.toTheoryTranslation
    structuralToBase_conservative
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetCoreComparison.primeInclusion_conservative

protected def structuralToDependentPi : CertifiedTranslation structuralContract
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralDependentPiComparison.contract :=
  CertifiedTranslation.comp structuralToSetCore
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralDependentPiComparison.primeInclusion.{u, v}
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (structuralToDependentPi)

private theorem structuralToDependentPi_conservative :
    structuralToDependentPi.{u, v}.toTheoryTranslation.Conservative :=
  TheoryTranslation.Conservative.comp structuralToSetCore.toTheoryTranslation
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralDependentPiComparison.primeInclusion.{u, v}.toTheoryTranslation
    structuralToSetCore_conservative
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralDependentPiComparison.primeInclusion_conservative.{u, v}

protected def structuralToBoolean : CertifiedTranslation structuralContract
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison.contract :=
  CertifiedTranslation.comp structuralToDependentPi.{u, v}
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison.primeInclusion.{u, v}
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (structuralToBoolean)

private theorem structuralToBoolean_conservative :
    structuralToBoolean.{u, v}.toTheoryTranslation.Conservative :=
  TheoryTranslation.Conservative.comp
    structuralToDependentPi.{u, v}.toTheoryTranslation
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison.primeInclusion.{u, v}.toTheoryTranslation
    structuralToDependentPi_conservative.{u, v}
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison.primeInclusion_conservative.{u, v}

protected def structuralToAtomless : CertifiedTranslation structuralContract
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralAtomlessBooleanComparison.contract :=
  CertifiedTranslation.comp structuralToBoolean.{u, v}
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralAtomlessBooleanComparison.priorInclusion.{u, v}
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (structuralToAtomless)

private theorem structuralToAtomless_conservative :
    structuralToAtomless.{u, v}.toTheoryTranslation.Conservative :=
  TheoryTranslation.Conservative.comp
    structuralToBoolean.{u, v}.toTheoryTranslation
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralAtomlessBooleanComparison.priorInclusion.{u, v}.toTheoryTranslation
    structuralToBoolean_conservative.{u, v}
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralAtomlessBooleanComparison.priorInclusion_conservative.{u, v}

protected def structuralToPrior : CertifiedTranslation structuralContract
    priorContract :=
  CertifiedTranslation.comp structuralToAtomless.{u, v}
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationComparison.priorInclusion.{u, v}
open Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison (structuralToPrior)

private theorem structuralToPrior_conservative :
    structuralToPrior.{u, v}.toTheoryTranslation.Conservative :=
  TheoryTranslation.Conservative.comp
    structuralToAtomless.{u, v}.toTheoryTranslation
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationComparison.priorInclusion.{u, v}.toTheoryTranslation
    structuralToAtomless_conservative.{u, v}
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationComparison.priorInclusion_conservative.{u, v}

def structuralToWaist : CertifiedTranslation structuralContract contract :=
  CertifiedTranslation.comp structuralToPrior.{u, v} priorInclusion.{u, v}

theorem structuralToWaist_conservative :
    structuralToWaist.{u, v}.toTheoryTranslation.Conservative :=
  TheoryTranslation.Conservative.comp
    structuralToPrior.{u, v}.toTheoryTranslation
    priorInclusion.{u, v}.toTheoryTranslation
    structuralToPrior_conservative.{u, v}
    priorInclusion_conservative.{u, v}

/-! ## Role-indexed routes with mathematical payload -/

inductive Role where
  | finiteStageAtomless
  | extensionalSetCore
  | extensionalSetOperations
  | intensionalStructuralType
  | intensionalDependentPi
  | ordinaryStone
  | freeStonePerspective
  deriving DecidableEq, Repr

inductive Face where
  | generativeGround
  | extensionalSet
  | intensionalType
  | ordinaryStoneGround
  | perspectivalStoneGround
  deriving DecidableEq, Repr

def Role.face : Role -> Face
  | .finiteStageAtomless => .generativeGround
  | .extensionalSetCore => .extensionalSet
  | .extensionalSetOperations => .extensionalSet
  | .intensionalStructuralType => .intensionalType
  | .intensionalDependentPi => .intensionalType
  | .ordinaryStone => .ordinaryStoneGround
  | .freeStonePerspective => .perspectivalStoneGround

def hostObject : CertifiedTheory where
  Kind := Kind
  family := theory.{u, v}
  contract := contract.{u, v}

def selectedRoute : (role : Role) ->
    ConservativeAuthorityRoute hostObject.{u, v}
  | .finiteStageAtomless =>
      { source :=
          { Kind := Unit
            family := stagedTheory
            contract := stagedContract }
        translation := stagedToWaist.{u, v}
        conservative := stagedToWaist_conservative.{u, v} }
  | .extensionalSetCore =>
      { source :=
          { Kind := Unit
            family := setCoreTheory
            contract := setCoreContract }
        translation := setCoreToWaist.{u, v}
        conservative := setCoreToWaist_conservative.{u, v} }
  | .extensionalSetOperations =>
      { source :=
          { Kind := Unit
            family := setOperationTheory
            contract := setOperationContract }
        translation := setOperationToWaist.{u, v}
        conservative := setOperationToWaist_conservative.{u, v} }
  | .intensionalStructuralType =>
      { source :=
          { Kind := Unit
            family := structuralTheory
            contract := structuralContract }
        translation := structuralToWaist.{u, v}
        conservative := structuralToWaist_conservative.{u, v} }
  | .intensionalDependentPi =>
      { source :=
          { Kind := Unit
            family := dependentPiTheory.{u, v}
            contract := dependentPiContract.{u, v} }
        translation := dependentPiToWaist.{u, v}
        conservative := dependentPiToWaist_conservative.{u, v} }
  | .ordinaryStone =>
      { source :=
          { Kind := Unit
            family := ordinaryTheory
            contract := ordinaryContract }
        translation := ordinaryStoneInclusion.{u, v}
        conservative := ordinaryStoneInclusion_conservative.{u, v} }
  | .freeStonePerspective =>
      { source :=
          { Kind := Unit
            family := freeTheory
            contract := freeContract }
        translation := freePerspectiveInclusion.{u, v}
        conservative := freePerspectiveInclusion_conservative.{u, v} }

theorem selected_check_eq_source (role : Role)
    (kind : (selectedRoute.{u, v} role).source.Kind)
    (claim : (selectedRoute.{u, v} role).source.family.Claim kind)
    (certificate :
      (selectedRoute.{u, v} role).source.contract.Certificate kind) :
    (contract.{u, v}.checker
      ((selectedRoute.{u, v} role).translation.mapKind kind)).check
        ((selectedRoute.{u, v} role).translation.mapClaim kind claim)
        ((selectedRoute.{u, v} role).translation.mapCertificate
          kind certificate) =
      ((selectedRoute.{u, v} role).source.contract.checker kind).check
        claim certificate :=
  ConservativeAuthorityRoute.check_eq_source
    (selectedRoute.{u, v} role) kind claim certificate

theorem selected_scope_iff_source (role : Role)
    (kind : (selectedRoute.{u, v} role).source.Kind)
    (claim : (selectedRoute.{u, v} role).source.family.Claim kind) :
    theory.{u, v}.Scope
        ((selectedRoute.{u, v} role).translation.mapKind kind)
        ((selectedRoute.{u, v} role).translation.mapClaim kind claim) <->
      (selectedRoute.{u, v} role).source.family.Scope kind claim :=
  ConservativeAuthorityRoute.scope_iff_source
    (selectedRoute.{u, v} role) kind claim

theorem selected_meaning_iff_source (role : Role)
    (kind : (selectedRoute.{u, v} role).source.Kind)
    (claim : (selectedRoute.{u, v} role).source.family.Claim kind) :
    theory.{u, v}.Meaning
        ((selectedRoute.{u, v} role).translation.mapKind kind)
        ((selectedRoute.{u, v} role).translation.mapClaim kind claim) <->
      (selectedRoute.{u, v} role).source.family.Meaning kind claim :=
  ConservativeAuthorityRoute.meaning_iff_source
    (selectedRoute.{u, v} role) kind claim

/-! ## Discriminating controls -/

namespace Canary

theorem finiteStage_replays :
    (contract.{u, v}.checker (stagedToWaist.{u, v}.mapKind ())).check
      (stagedToWaist.{u, v}.mapClaim ()
        Mettapedia.GSLT.LanguageDef.AtomlessBooleanFirstOrderDecision.Canary.properPartSentence)
      (stagedToWaist.{u, v}.mapCertificate () ()) = true := by
  refine (stagedToWaist.{u, v}.check_commutes ()
    Mettapedia.GSLT.LanguageDef.AtomlessBooleanFirstOrderDecision.Canary.properPartSentence
    ()).trans ?_
  exact
    Mettapedia.GSLT.LanguageDef.GenerativeCantorSemanticGrounding.Canary.properPart_replays

theorem setOperation_replays :
    (contract.{u, v}.checker
      (setOperationToWaist.{u, v}.mapKind ())).check
      (setOperationToWaist.{u, v}.mapClaim ()
        Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.unionIntroFormula)
      (setOperationToWaist.{u, v}.mapCertificate ()
        Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.AxiomTag.unionIntro.proof) =
      true := by
  refine (setOperationToWaist.{u, v}.check_commutes ()
    Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.unionIntroFormula
    Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.AxiomTag.unionIntro.proof).trans ?_
  exact
    Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.Canary.unionIntro_replays

theorem structuralType_replays :
    (contract.{u, v}.checker
      (structuralToWaist.{u, v}.mapKind ())).check
      (structuralToWaist.{u, v}.mapClaim ()
        Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.DeclarationAwareFormedTyping.Examples.simplePiQuery)
      (structuralToWaist.{u, v}.mapCertificate ()
        Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.DeclarationAwareFormedTyping.Examples.simplePiIntrinsic.raw) =
      true := by
  refine (structuralToWaist.{u, v}.check_commutes ()
    Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.DeclarationAwareFormedTyping.Examples.simplePiQuery
    Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.DeclarationAwareFormedTyping.Examples.simplePiIntrinsic.raw).trans ?_
  exact
    Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.DeclarationAwareAuthority.simplePi_replays

theorem dependentPi_replays :
    (contract.{u, v}.checker
      (dependentPiToWaist.{u, v}.mapKind ())).check
      (dependentPiToWaist.{u, v}.mapClaim ()
        Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.FourFaceDependentPiExperiment.CheckerProfile.canonicalCandidate)
      (dependentPiToWaist.{u, v}.mapCertificate ()
        Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.FourFaceDependentPiExperiment.CheckerProfile.canonicalCertificate) =
      true := by
  refine (dependentPiToWaist.{u, v}.check_commutes ()
    Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.FourFaceDependentPiExperiment.CheckerProfile.canonicalCandidate
    Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.FourFaceDependentPiExperiment.CheckerProfile.canonicalCertificate).trans ?_
  exact
    Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.FourFaceDependentPiExperiment.CheckerProfile.canonical_certificate_replays

theorem ordinaryStone_replays :
    (contract.{u, v}.checker
      (ordinaryStoneInclusion.{u, v}.mapKind ())).check
      (ordinaryStoneInclusion.{u, v}.mapClaim () perfectStoneClaim)
      (ordinaryStoneInclusion.{u, v}.mapCertificate ()
        perfectStoneCertificate) = true := by
  refine (ordinaryStoneInclusion.{u, v}.check_commutes ()
    perfectStoneClaim
    perfectStoneCertificate).trans ?_
  exact perfectStone_certificate_accepted

theorem freePerspective_replays_same_certificate :
    (contract.{u, v}.checker
      (freePerspectiveInclusion.{u, v}.mapKind ())).check
      (freePerspectiveInclusion.{u, v}.mapClaim () perfectStoneClaim)
      (freePerspectiveInclusion.{u, v}.mapCertificate ()
        perfectStoneCertificate) = true := by
  refine (freePerspectiveInclusion.{u, v}.check_commutes ()
    perfectStoneClaim
    perfectStoneCertificate).trans ?_
  exact free_checker_accepts_perfectStone

theorem freePerspective_has_extra_meaning :
    theory.{u, v}.Meaning
      (freePerspectiveInclusion.{u, v}.mapKind ())
      (freePerspectiveInclusion.{u, v}.mapClaim ()
        cofinitePerspectiveClaim) :=
  freePerspectiveInclusion.{u, v}.meaning_preserved () _
    cofinitePerspective_free_meaning

theorem ordinaryStone_lacks_extra_meaning :
    Not (theory.{u, v}.Meaning
      (ordinaryStoneInclusion.{u, v}.mapKind ())
      (ordinaryStoneInclusion.{u, v}.mapClaim ()
        cofinitePerspectiveClaim)) := by
  intro meaningful
  exact cofinitePerspective_not_ordinary
    (ordinaryStoneInclusion_conservative.{u, v}.meaning_reflecting () _
      meaningful)

theorem freePerspective_extra_meaning_not_scope :
    Not (theory.{u, v}.Scope
      (freePerspectiveInclusion.{u, v}.mapKind ())
      (freePerspectiveInclusion.{u, v}.mapClaim ()
        cofinitePerspectiveClaim)) := by
  intro inScope
  exact
    Mettapedia.GSLT.LanguageDef.CertificateGSLTStoneQualificationBoundary.free_cofinite_semantic_gap.2
    (freePerspectiveInclusion_conservative.{u, v}.scope_reflecting () _
      inScope)

theorem set_and_dependent_type_kinds_are_distinct :
    setOperationToWaist.{u, v}.mapKind () ≠
      dependentPiToWaist.{u, v}.mapKind () := by
  intro equality
  cases equality

theorem ordinary_and_free_stone_kinds_are_distinct :
    ordinaryStoneInclusion.{u, v}.mapKind () ≠
      freePerspectiveInclusion.{u, v}.mapKind () := by
  intro equality
  cases equality

end Canary

#print axioms ConservativeAuthorityRoute.postcompose
#print axioms selected_check_eq_source
#print axioms selected_scope_iff_source
#print axioms selected_meaning_iff_source
#print axioms stagedToWaist_conservative
#print axioms setCoreToWaist_conservative
#print axioms setOperationToWaist_conservative
#print axioms structuralToWaist_conservative
#print axioms dependentPiToWaist_conservative
#print axioms ordinaryStoneInclusion_conservative
#print axioms freePerspectiveInclusion_conservative
#print axioms Canary.finiteStage_replays
#print axioms Canary.setOperation_replays
#print axioms Canary.structuralType_replays
#print axioms Canary.dependentPi_replays
#print axioms Canary.ordinaryStone_replays
#print axioms Canary.freePerspective_replays_same_certificate
#print axioms Canary.freePerspective_has_extra_meaning
#print axioms Canary.ordinaryStone_lacks_extra_meaning
#print axioms Canary.freePerspective_extra_meaning_not_scope
#print axioms Canary.set_and_dependent_type_kinds_are_distinct
#print axioms Canary.ordinary_and_free_stone_kinds_are_distinct

end

end Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetTypeUltrainfiniteComparison
