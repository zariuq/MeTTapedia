module

public import Mettapedia.GSLT.LanguageDef.CertifiedTheoryCategory
public import Mettapedia.Languages.MeTTa.PrimeComparisons.PluralAtomlessBooleanComparison
public import Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority

public meta import Mettapedia.GSLT.LanguageDef.CertifiedTheoryCategory
import all Mettapedia.GSLT.LanguageDef.CertifiedTheoryCategory
public meta import Mettapedia.Languages.MeTTa.PrimeComparisons.PluralAtomlessBooleanComparison
import all Mettapedia.Languages.MeTTa.PrimeComparisons.PluralAtomlessBooleanComparison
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
# Selected set operations in the candidate comparison

The current plural candidate waist and the externally interpreted Megalodon
empty/union/powerset authority coexist as a conservative coproduct.  The new
node is deliberately a selected operation fragment rather than an alias for
the retained set core or a claim to the full HOTG preamble.

Its native scope consists of five ordinary Mathdata proofs.  Its meaning is
validity in every extensional membership model satisfying the exact selected
operation laws.  Coproduct tags retain the different claim and certificate
fibres, while exact inclusion preserves both checker replay and external
meaning.

Formerly `Mettapedia.Languages.MeTTa.PrimeComparisons.PluralNIKSetOperationWaist`, part of the native inference kernel (NIK) development of 2026-08-11 to 2026-10-08; renamed to its subject name on 2026-10-08.
The namespace was `Mettapedia.Languages.MeTTa.PrimeComparisons.PluralNIKSetOperationWaist`; it is now `Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationComparison`.
-/

set_option autoImplicit false

open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationComparison

open Mettapedia.GSLT.LanguageDef.CheckerAuthorityFamily
open Mettapedia.GSLT.LanguageDef.CertifiedTheoryCategory
open Mettapedia.GSLT.LanguageDef.HeterogeneousTheory

universe u v

abbrev priorTheory :=
  Mettapedia.Languages.MeTTa.PrimeComparisons.PluralAtomlessBooleanComparison.theory.{u, v}

abbrev priorContract :=
  Mettapedia.Languages.MeTTa.PrimeComparisons.PluralAtomlessBooleanComparison.contract.{u, v}

abbrev operationTheory :=
  Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.theory

abbrev operationContract :=
  Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.contract

/-- The established candidate authority graph or the selected set-operation
authority. -/
abbrev Kind := Sum
  Mettapedia.Languages.MeTTa.PrimeComparisons.PluralAtomlessBooleanComparison.Kind Unit

@[expose] def atomlessBooleanKind : Kind :=
  .inl
    Mettapedia.Languages.MeTTa.PrimeComparisons.PluralAtomlessBooleanComparison.atomlessBooleanKind

@[expose] def setOperationKind : Kind := .inr ()

@[expose] def theory := Coproduct.theory priorTheory.{u, v} operationTheory

@[expose] def contract :=
  Coproduct.contract priorTheory.{u, v} operationTheory priorContract.{u, v}
    operationContract

def priorInclusion :=
  Coproduct.leftInclusion priorTheory.{u, v} operationTheory
    priorContract.{u, v} operationContract

def operationInclusion :=
  Coproduct.rightInclusion priorTheory.{u, v} operationTheory
    priorContract.{u, v} operationContract

theorem priorInclusion_conservative :
    priorInclusion.{u, v}.toTheoryTranslation.Conservative :=
  Coproduct.leftInclusion_conservative priorTheory.{u, v} operationTheory
    priorContract.{u, v} operationContract

theorem operationInclusion_conservative :
    operationInclusion.{u, v}.toTheoryTranslation.Conservative :=
  Coproduct.rightInclusion_conservative priorTheory.{u, v} operationTheory
    priorContract.{u, v} operationContract

private theorem operationIdentity_conservative :
    (TheoryTranslation.identity operationTheory).Conservative where
  scope_reflecting := by
    intro kind formula inScope
    exact inScope
  meaning_reflecting := by
    intro kind formula meaningful
    exact meaningful

/-! ## Exact host irrelevance -/

theorem operation_scope_is_host_irrelevant
    (formula : operationTheory.Claim ()) :
    operationTheory.Scope () formula <->
      theory.{u, v}.Scope setOperationKind formula :=
  HostIrrelevance.scope_iff
    (TheoryTranslation.identity operationTheory)
    operationInclusion.{u, v}.toTheoryTranslation
    operationIdentity_conservative operationInclusion_conservative.{u, v}
    () formula

theorem operation_meaning_is_host_irrelevant
    (formula : operationTheory.Claim ()) :
    operationTheory.Meaning () formula <->
      theory.{u, v}.Meaning setOperationKind formula :=
  HostIrrelevance.meaning_iff
    (TheoryTranslation.identity operationTheory)
    operationInclusion.{u, v}.toTheoryTranslation
    operationIdentity_conservative operationInclusion_conservative.{u, v}
    () formula

/-! ## Positive and negative controls -/

namespace Canary

open Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority

noncomputable section

local instance : DecidableEq Kind := Classical.decEq Kind

theorem unionIntroduction_replays :
    (contract.{u, v}.checker setOperationKind).check
      unionIntroFormula AxiomTag.unionIntro.proof = true :=
  Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.Canary.unionIntro_replays

theorem powerElimination_replays :
    (contract.{u, v}.checker setOperationKind).check
      powerElimFormula AxiomTag.powerElim.proof = true :=
  Mettapedia.Languages.Megalodon.SetOperationSemanticAuthority.Canary.powerElim_replays

theorem powerIntroduction_has_external_meaning :
    theory.{u, v}.Meaning setOperationKind powerIntroFormula :=
  powerIntro_valid

theorem universalMembership_not_meaning :
    Not (theory.{u, v}.Meaning setOperationKind
      universalMembership) :=
  universalMembership_not_valid

/-- External validity remains broader than the five selected native rules. -/
theorem valid_identity_not_in_native_scope :
    theory.{u, v}.Meaning setOperationKind identityFormula /\
      Not (theory.{u, v}.Scope setOperationKind identityFormula) :=
  ⟨identity_valid, identity_not_covered⟩

/-- An operation certificate cannot cross the outer authority tag into the
retained atomless node. -/
theorem operation_certificate_rejected_at_atomless_kind :
    contract.{u, v}.toAuthorityFamily.packedChecker.check
      ⟨atomlessBooleanKind,
        Mettapedia.GSLT.LanguageDef.AtomlessBooleanFirstOrderDecision.Canary.properPartSentence⟩
      ⟨setOperationKind, AxiomTag.unionIntro.proof⟩ = false := by
  exact AuthorityFamily.packedChecker_rejects_wrongKind
    (family := contract.{u, v}.toAuthorityFamily)
    (claimKind := atomlessBooleanKind)
    (certificateKind := setOperationKind)
    (by simp [atomlessBooleanKind, setOperationKind])
    Mettapedia.GSLT.LanguageDef.AtomlessBooleanFirstOrderDecision.Canary.properPartSentence
    AxiomTag.unionIntro.proof

end

end Canary

#print axioms priorInclusion_conservative
#print axioms operationInclusion_conservative
#print axioms operation_scope_is_host_irrelevant
#print axioms operation_meaning_is_host_irrelevant
#print axioms Canary.unionIntroduction_replays
#print axioms Canary.powerElimination_replays
#print axioms Canary.powerIntroduction_has_external_meaning
#print axioms Canary.universalMembership_not_meaning
#print axioms Canary.valid_identity_not_in_native_scope
#print axioms Canary.operation_certificate_rejected_at_atomless_kind

end Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSetOperationComparison

end
