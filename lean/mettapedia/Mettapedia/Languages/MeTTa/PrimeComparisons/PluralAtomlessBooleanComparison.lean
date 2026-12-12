module

public import Mettapedia.GSLT.LanguageDef.AtomlessBooleanEquationalEmbedding
public import Mettapedia.GSLT.LanguageDef.CertifiedTheoryCategory
public import Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison

public meta import Mettapedia.GSLT.LanguageDef.AtomlessBooleanEquationalEmbedding
import all Mettapedia.GSLT.LanguageDef.AtomlessBooleanEquationalEmbedding
public meta import Mettapedia.GSLT.LanguageDef.CertifiedTheoryCategory
import all Mettapedia.GSLT.LanguageDef.CertifiedTheoryCategory
public meta import Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison
import all Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison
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
# Atomless first-order semantics in the candidate comparison

The plural candidate waist retains the equational Boolean authority and adds the
strictly richer closed first-order atomless authority as a separate node.
Their meanings are related by a conservative universal-closure translation,
but their certificate disciplines are not collapsed: explicit truth-table
replay is certificate-sensitive, while the decidable first-order kernel erases
boundary evidence after qualification.

Formerly `Mettapedia.Languages.MeTTa.PrimeComparisons.PluralNIKAtomlessBooleanWaist`, part of the native inference kernel (NIK) development of 2026-08-11 to 2026-10-08; renamed to its subject name on 2026-10-08.
The namespace was `Mettapedia.Languages.MeTTa.PrimeComparisons.PluralNIKAtomlessBooleanWaist`; it is now `Mettapedia.Languages.MeTTa.PrimeComparisons.PluralAtomlessBooleanComparison`.
-/

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel

set_option autoImplicit false

open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.PluralAtomlessBooleanComparison

open Mettapedia.GSLT.LanguageDef.AtomlessBooleanFirstOrderDecision
open Mettapedia.GSLT.LanguageDef.AtomlessBooleanFirstOrderAuthority
open Mettapedia.GSLT.LanguageDef.AtomlessBooleanEquationalEmbedding
open Mettapedia.GSLT.LanguageDef.BooleanAlgebraIdentityDecision
open Mettapedia.GSLT.LanguageDef.BooleanAlgebraIdentityDecision.Canary
open Mettapedia.GSLT.LanguageDef.CertifiedTheoryCategory
open Mettapedia.GSLT.LanguageDef.HeterogeneousTheory
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.FourFaceDependentPiExperiment

universe u v

abbrev priorTheory :=
  Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison.theory.{u, v}

abbrev priorContract :=
  Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison.contract.{u, v}

abbrev atomlessTheory :=
  Mettapedia.GSLT.LanguageDef.AtomlessBooleanFirstOrderAuthority.theory

abbrev atomlessContract :=
  Mettapedia.GSLT.LanguageDef.AtomlessBooleanFirstOrderAuthority.contract

/-- The established candidate/Boolean waist or the richer atomless first-order
authority. -/
abbrev Kind := Sum
  Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison.Kind Unit

@[expose] def structuralDTTKind : Kind :=
  .inl
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison.structuralDTTKind

@[expose] def selectedDependentPiKind : Kind :=
  .inl
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison.selectedDependentPiKind

@[expose] def booleanIdentityKind (arity : Nat) : Kind :=
  .inl
    (Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison.booleanIdentityKind
      arity)

@[expose] def atomlessBooleanKind : Kind := .inr ()

@[expose] def theory := Coproduct.theory priorTheory.{u, v} atomlessTheory

@[expose] def contract :=
  Coproduct.contract priorTheory.{u, v} atomlessTheory priorContract.{u, v}
    atomlessContract

def priorInclusion :=
  Coproduct.leftInclusion priorTheory.{u, v} atomlessTheory priorContract.{u, v}
    atomlessContract

@[expose] def atomlessInclusion :=
  Coproduct.rightInclusion priorTheory.{u, v} atomlessTheory priorContract.{u, v}
    atomlessContract

theorem priorInclusion_conservative :
    priorInclusion.{u, v}.toTheoryTranslation.Conservative :=
  Coproduct.leftInclusion_conservative priorTheory.{u, v} atomlessTheory
    priorContract.{u, v} atomlessContract

theorem atomlessInclusion_conservative :
    atomlessInclusion.{u, v}.toTheoryTranslation.Conservative :=
  Coproduct.rightInclusion_conservative priorTheory.{u, v} atomlessTheory
    priorContract.{u, v} atomlessContract

private theorem atomlessIdentity_conservative :
    (TheoryTranslation.identity atomlessTheory).Conservative where
  scope_reflecting := by
    intro kind formula inScope
    exact inScope
  meaning_reflecting := by
    intro kind formula meaningful
    exact meaningful

/-! ## Exact host irrelevance -/

theorem atomless_scope_is_host_irrelevant (formula : atomlessTheory.Claim ()) :
    atomlessTheory.Scope () formula <->
      theory.{u, v}.Scope atomlessBooleanKind formula :=
  HostIrrelevance.scope_iff
    (TheoryTranslation.identity atomlessTheory)
    atomlessInclusion.{u, v}.toTheoryTranslation
    atomlessIdentity_conservative atomlessInclusion_conservative.{u, v}
    () formula

theorem atomless_meaning_is_host_irrelevant
    (formula : atomlessTheory.Claim ()) :
    atomlessTheory.Meaning () formula <->
      theory.{u, v}.Meaning atomlessBooleanKind formula :=
  HostIrrelevance.meaning_iff
    (TheoryTranslation.identity atomlessTheory)
    atomlessInclusion.{u, v}.toTheoryTranslation
    atomlessIdentity_conservative atomlessInclusion_conservative.{u, v}
    () formula

/-! ## Retention and non-collapse controls -/

namespace Canary

open Mettapedia.GSLT.LanguageDef.AtomlessBooleanFirstOrderDecision.Canary

theorem dependentPi_beta_replays :
    (contract.{u, v}.checker selectedDependentPiKind).check
      CheckerProfile.canonicalCandidate CheckerProfile.canonicalCertificate = true :=
  Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison.dependentPi_beta_replays.{u, v}

theorem boolean_distributive_replays :
    (contract.{u, v}.checker (booleanIdentityKind 2)).check
      distributiveIdentity (fullTruthTable (Var := Fin 2)) = true :=
  Mettapedia.Languages.MeTTa.PrimeComparisons.PluralBooleanIdentityComparison.boolean_distributive_replays.{u, v}

theorem properPart_replays :
    (contract.{u, v}.checker atomlessBooleanKind).check
      properPartSentence () = true :=
  Mettapedia.GSLT.LanguageDef.AtomlessBooleanFirstOrderAuthority.Canary.properPart_replays

theorem properPart_has_infinitePrimaryMeaning :
    theory.{u, v}.Meaning atomlessBooleanKind properPartSentence :=
  (atomless_meaning_is_host_irrelevant.{u, v} properPartSentence).mp
    Mettapedia.GSLT.LanguageDef.AtomlessBooleanFirstOrderAuthority.Canary.properPart_has_coldMeaning

theorem noProperPart_rejected :
    (contract.{u, v}.checker atomlessBooleanKind).check
      Mettapedia.GSLT.LanguageDef.AtomlessBooleanFirstOrderAuthority.Canary.noProperPartSentence
      () = false :=
  Mettapedia.GSLT.LanguageDef.AtomlessBooleanFirstOrderAuthority.Canary.noProperPart_rejected

/-- The richer node observes atomlessness even though the retained equational
node cannot. -/
theorem finiteBasis_disagrees_with_atomless_node :
    theory.{u, v}.Meaning atomlessBooleanKind properPartSentence /\
      ¬ Satisfies properPartSentence (emptyValuation (B := Bool)) :=
  ⟨properPart_has_infinitePrimaryMeaning.{u, v},
    properPartSentence_fails_in_bool⟩

/-- The semantic embedding exists and is conservative. -/
theorem equational_semantic_embedding_is_conservative :
    theoryTranslation.Conservative :=
  theoryTranslation_conservative

/-- The two proof disciplines remain observably different and therefore allow
no exact evidence-erasing authority translation. -/
theorem equational_authority_does_not_collapse_into_direct_decision :
    ¬ Nonempty (CertifiedTranslation
      Mettapedia.GSLT.LanguageDef.BooleanAlgebraIdentityAuthority.contract
      atomlessContract) :=
  no_exact_authorityTranslation

end Canary

#print axioms priorInclusion_conservative
#print axioms atomlessInclusion_conservative
#print axioms atomless_scope_is_host_irrelevant
#print axioms atomless_meaning_is_host_irrelevant
#print axioms Canary.dependentPi_beta_replays
#print axioms Canary.boolean_distributive_replays
#print axioms Canary.properPart_replays
#print axioms Canary.properPart_has_infinitePrimaryMeaning
#print axioms Canary.noProperPart_rejected
#print axioms Canary.finiteBasis_disagrees_with_atomless_node
#print axioms Canary.equational_semantic_embedding_is_conservative
#print axioms Canary.equational_authority_does_not_collapse_into_direct_decision

end Mettapedia.Languages.MeTTa.PrimeComparisons.PluralAtomlessBooleanComparison

end
