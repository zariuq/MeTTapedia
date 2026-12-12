module

public import Mettapedia.GSLT.LanguageDef.BooleanAlgebraIdentityAuthority
import all Mettapedia.GSLT.LanguageDef.BooleanAlgebraIdentityAuthority
public import Mettapedia.GSLT.LanguageDef.CertifiedTheoryCategory
import all Mettapedia.GSLT.LanguageDef.CertifiedTheoryCategory
public import Mettapedia.Languages.MeTTa.PrimeComparisons.PluralDependentPiComparison
import all Mettapedia.Languages.MeTTa.PrimeComparisons.PluralDependentPiComparison
@[expose] public section

/-!
# An infinite-primary Boolean peer in the candidate comparison

The established candidate waist already keeps structural DTT, semantic
implication, selected Megalodon/HOTG fragments, and one dependent-Pi
computation as distinct native authorities.  This module conservatively adds
the arity-indexed Boolean-identity authority:

* its executable scope is finite truth-table validity;
* its independent meaning is validity in the infinite atomless algebra of
  Cantor clopens;
* Stone representation proves the adequacy edge between them.

The new node is a semantic peer and a decidable equational ground.  It is not
identified with the candidate host, the executable shield, or the full
first-order theory of atomless Boolean algebras.

Formerly `Mettapedia.Languages.MeTTa.PrimeComparisons.PluralNIKBooleanIdentityWaist`, part of the native inference kernel (NIK) development of 2026-08-11 to 2026-10-08; renamed to its subject name on 2026-10-08.
The namespace was `Mettapedia.Languages.MeTTa.PrimeComparisons.PluralNIKBooleanIdentityWaist`; it is now `Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison`.
-/

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel

set_option autoImplicit false

open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison

open Mettapedia.GSLT.LanguageDef.BooleanAlgebraIdentityDecision
open Mettapedia.GSLT.LanguageDef.BooleanAlgebraIdentityAuthority
open Mettapedia.GSLT.LanguageDef.BooleanAlgebraIdentityDecision.Canary
open Mettapedia.GSLT.LanguageDef.BooleanAlgebraIdentityAuthority.Canary
open Mettapedia.GSLT.LanguageDef.CertifiedTheoryCategory
open Mettapedia.GSLT.LanguageDef.HeterogeneousTheory
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.FourFaceDependentPiExperiment

universe u v

abbrev primeTheory :=
  Mettapedia.Languages.MeTTa.PrimeComparisons.PluralDependentPiComparison.theory.{u, v}

abbrev primeContract :=
  Mettapedia.Languages.MeTTa.PrimeComparisons.PluralDependentPiComparison.contract.{u, v}

abbrev booleanTheory :=
  Mettapedia.GSLT.LanguageDef.BooleanAlgebraIdentityAuthority.theory

abbrev booleanContract :=
  Mettapedia.GSLT.LanguageDef.BooleanAlgebraIdentityAuthority.contract

/-- The established candidate waist or an arity-indexed Boolean identity. -/
abbrev Kind := Sum
  Mettapedia.Languages.MeTTa.PrimeComparisons.PluralDependentPiComparison.Kind Nat

/-- The retained structural DTT authority tag. -/
def structuralDTTKind : Kind :=
  .inl
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralDependentPiComparison.structuralDTTKind

/-- The retained selected dependent-Pi computation tag. -/
def selectedDependentPiKind : Kind :=
  .inl
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralDependentPiComparison.selectedDependentPiKind

/-- The Boolean identity authority at a fixed finite variable arity. -/
def booleanIdentityKind (arity : Nat) : Kind := .inr arity

/-- Conservative coexistence of the prior candidate waist and the Boolean
identity authority. -/
def theory :=
  Coproduct.theory primeTheory.{u, v} booleanTheory

/-- The outer tag selects the prior candidate authority or finite truth-table
replay. -/
def contract :=
  Coproduct.contract primeTheory.{u, v} booleanTheory primeContract.{u, v}
    booleanContract

/-- The established candidate waist enters without reinterpretation. -/
def primeInclusion :=
  Coproduct.leftInclusion primeTheory.{u, v} booleanTheory primeContract.{u, v}
    booleanContract

/-- The infinite-primary Boolean authority enters without changing its
finite scope or external meaning. -/
def booleanInclusion :=
  Coproduct.rightInclusion primeTheory.{u, v} booleanTheory primeContract.{u, v}
    booleanContract

theorem primeInclusion_conservative :
    primeInclusion.{u, v}.toTheoryTranslation.Conservative :=
  Coproduct.leftInclusion_conservative primeTheory.{u, v} booleanTheory
    primeContract.{u, v} booleanContract

theorem booleanInclusion_conservative :
    booleanInclusion.{u, v}.toTheoryTranslation.Conservative :=
  Coproduct.rightInclusion_conservative primeTheory.{u, v} booleanTheory
    primeContract.{u, v} booleanContract

private theorem booleanIdentity_conservative :
    (TheoryTranslation.identity booleanTheory).Conservative where
  scope_reflecting := by
    intro kind candidate inScope
    exact inScope
  meaning_reflecting := by
    intro kind candidate meaningful
    exact meaningful

/-! ## Exact semantic host irrelevance -/

/-- Entering the larger candidate host changes no Boolean proof scope. -/
theorem boolean_scope_is_host_irrelevant (arity : Nat)
    (equation : booleanTheory.Claim arity) :
    booleanTheory.Scope arity equation <->
      theory.{u, v}.Scope (booleanIdentityKind arity) equation :=
  HostIrrelevance.scope_iff
    (TheoryTranslation.identity booleanTheory)
    booleanInclusion.{u, v}.toTheoryTranslation
    booleanIdentity_conservative
    booleanInclusion_conservative.{u, v}
    arity equation

/-- Entering the larger candidate host changes no validity statement about the
infinite atomless Cantor algebra. -/
theorem boolean_meaning_is_host_irrelevant (arity : Nat)
    (equation : booleanTheory.Claim arity) :
    booleanTheory.Meaning arity equation <->
      theory.{u, v}.Meaning (booleanIdentityKind arity) equation :=
  HostIrrelevance.meaning_iff
    (TheoryTranslation.identity booleanTheory)
    booleanInclusion.{u, v}.toTheoryTranslation
    booleanIdentity_conservative
    booleanInclusion_conservative.{u, v}
    arity equation

/-! ## Retention and discriminating controls -/

/-- The selected dependent computation still replays at its retained tag. -/
theorem dependentPi_beta_replays :
    (contract.{u, v}.checker selectedDependentPiKind).check
      CheckerProfile.canonicalCandidate CheckerProfile.canonicalCertificate = true :=
  Mettapedia.Languages.MeTTa.PrimeComparisons.PluralDependentPiComparison.dependentPi_beta_replays.{u, v}

/-- A valid Boolean identity replays through the new candidate tag. -/
theorem boolean_distributive_replays :
    (contract.{u, v}.checker (booleanIdentityKind 2)).check
      distributiveIdentity (fullTruthTable (Var := TwoVar)) = true :=
  distributive_replays

/-- Accepted finite replay has infinite-primary meaning inside candidate. -/
theorem boolean_distributive_has_infinitePrimaryMeaning :
    theory.{u, v}.Meaning (booleanIdentityKind 2)
      distributiveIdentity :=
  (boolean_meaning_is_host_irrelevant.{u, v} 2
    distributiveIdentity).mp distributive_has_infinitePrimaryMeaning

/-- The external semantic carrier remains genuinely gunky and infinite. -/
theorem boolean_semanticCarrier_is_gunky_and_infinite :
    Mettapedia.Foundations.Gunk.IsGunky CantorAlgebra /\
      Infinite CantorAlgebra :=
  semanticCarrier_is_gunky_and_infinite

/-- A false identity remains semantically false after entering candidate. -/
theorem falseIdentity_not_meaning :
    ¬ theory.{u, v}.Meaning (booleanIdentityKind 2)
      falseIdentity := by
  intro meaningful
  exact falseIdentity_not_infinitePrimaryMeaning
      ((boolean_meaning_is_host_irrelevant.{u, v} 2
        falseIdentity).mpr meaningful)

/-- No replacement certificate makes the false identity pass inside candidate. -/
theorem boolean_falseIdentity_rejected
    (certificate : booleanContract.Certificate 2) :
    (contract.{u, v}.checker (booleanIdentityKind 2)).check
      falseIdentity certificate = false :=
  falseIdentity_rejected certificate

/-- An incomplete certificate remains rejected after entering candidate. -/
theorem boolean_incomplete_distributive_certificate_rejected :
    (contract.{u, v}.checker (booleanIdentityKind 2)).check
      distributiveIdentity [separatingAssignment] = false :=
  incomplete_distributive_certificate_rejected

#print axioms primeInclusion_conservative
#print axioms booleanInclusion_conservative
#print axioms boolean_scope_is_host_irrelevant
#print axioms boolean_meaning_is_host_irrelevant
#print axioms dependentPi_beta_replays
#print axioms boolean_distributive_replays
#print axioms boolean_distributive_has_infinitePrimaryMeaning
#print axioms boolean_semanticCarrier_is_gunky_and_infinite
#print axioms falseIdentity_not_meaning
#print axioms boolean_falseIdentity_rejected
#print axioms boolean_incomplete_distributive_certificate_rejected

end Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison

end
