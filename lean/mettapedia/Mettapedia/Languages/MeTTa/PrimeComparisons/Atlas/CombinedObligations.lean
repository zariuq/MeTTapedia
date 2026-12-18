module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.RetainedCallTimeChoice
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.RetainedOccurrences

/-!
# The obligations on the retained record, combined

The obligation ledger (`JointObligations`) states twelve of the 23 Atlas obligations on one record; it
is kept as the baseline for this index.  This module conjoins two further predicates on the same
retained-input record (`Specification.conjoin`), and records what the twelve exclude.

* **Fourteen obligations stated** (`combinedSpecification`): the twelve, call-time choice
  (`RetainedCallTimeChoice.Retained`) and occurrences counted (the declared producer view counts a
  repeated world).  `common` meets all fourteen on its retained record (`common_combined`).
* **On this index the two follow from the twelve** (`combined_of_retained`).  Call-time choice holds for
  every definition, since all share one code semantics; occurrences counted follows from qualified
  observation.  So they add no constraint here; they are recorded because the requirement is met, not
  because the twelve were insufficient.
* **The twelve exclude unordered results at the open top**, read at the declared producer view
  (`retained_excludes_unordered`): qualified observation requires the ordered answer consumer.
* **Every obligation is accounted for once** (`combined_accounted`).  Of the nine still unfilled
  (`stillUnfilled`), unordered results is excluded on this index, revisable worlds holds only for
  independent occurrences in the declared view (`RetainedOccurrences.append_exact`,
  `RetainedOccurrences.union_not_exact`), and the record fixes the execution state to one bit, so it
  has no world store to revise.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.CombinedObligations

open Mettapedia.GSLT.Core.ContextualLadder
open Mettapedia.Languages.MeTTa.PrimeCandidates
open Mettapedia.Languages.MeTTa.PrimeCandidates.Requirements
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open SharedJudgmentFragment
open Mettapedia.GSLT.LanguageDef
open KernelAuthority SemanticEvidence
open JointObligations (Obligation Stated allStated allObligations)
open ExactIdentityElimination (RetainedJoint retainedAtlasSpecification common_retained_obligations)
open RequiredProperties (CountsOccurrences IgnoresOrder)

universe u v w w' uIndex uArtifact uEvidence

/-- The further obligations stated on the retained record. -/
inductive Further where
  | callTimeChoice
  | occurrencesCounted
  deriving DecidableEq, Repr

def Further.obligation : Further → Obligation
  | .callTimeChoice => .callTimeChoice
  | .occurrencesCounted => .occurrencesCounted

section Specification

variable {C : Cwf.{u, v, w, w'}} {Index : Type uIndex} {targets : Index → AdmissionObject.{uArtifact}}

/-- **The further obligations, read from the retained record.** -/
def furtherHolds : Further → RetainedJoint.{u, v, w, w', uIndex, uArtifact, uEvidence} C targets → Prop
  | .callTimeChoice, joint => RetainedCallTimeChoice.Retained joint
  | .occurrencesCounted, joint => CountsOccurrences (joint.1.observe .producer)

def furtherSpecification :
    Specification (RetainedJoint.{u, v, w, w', uIndex, uArtifact, uEvidence} C targets) Further where
  holds := furtherHolds
  required := [.callTimeChoice, .occurrencesCounted]

/-- **Fourteen obligations on the retained record.** -/
def combinedSpecification :
    Specification (RetainedJoint.{u, v, w, w', uIndex, uArtifact, uEvidence} C targets) (Stated ⊕ Further) :=
  retainedAtlasSpecification.conjoin furtherSpecification

theorem observationStated : Stated.qualifiedObservation ∈ (allStated : List Stated) := by decide

/-- **On this index the two further obligations follow from the twelve.** -/
theorem combined_of_retained (joint : RetainedJoint.{u, v, w, w', uIndex, uArtifact, uEvidence} C targets)
    (retained : retainedAtlasSpecification.Satisfies joint) : combinedSpecification.Satisfies joint := by
  refine (Specification.satisfies_conjoin_iff _ _ _).mpr ⟨retained, ?_⟩
  intro further _
  cases further with
  | callTimeChoice => exact RetainedCallTimeChoice.callTimeChoice joint.1
  | occurrencesCounted =>
      exact RetainedOccurrences.retained_counts joint (retained .qualifiedObservation observationStated)

/-- **The twelve exclude unordered results at the open top**, read at the declared producer view. -/
theorem retained_excludes_unordered
    (joint : RetainedJoint.{u, v, w, w', uIndex, uArtifact, uEvidence} C targets)
    (retained : retainedAtlasSpecification.Satisfies joint) : ¬ IgnoresOrder (joint.1.observe .producer) :=
  RetainedOccurrences.retained_not_unordered joint (retained .qualifiedObservation observationStated)

end Specification

section Common

open SharedJudgmentServiceRegistry.Controls (targets contract)
open SharedJudgmentQuotientRetainedSemantics.Controls

/-- **`common` meets the fourteen on its retained record.** -/
theorem common_combined :
    combinedSpecification.Satisfies (⟨common, commonCandidate⟩ : RetainedJoint _ targets) :=
  combined_of_retained _ common_retained_obligations

end Common

/-- The obligations with no predicate on this record yet. -/
def stillUnfilled : List Obligation :=
  [.residualNeverFalse, .oneSyntax, .typedModalities, .hyperintensionalCode, .revisableWorlds,
    .unorderedResults, .erasableTypes, .stratifiedReflection, .weakestCommitments]

/-- **Every obligation is accounted for exactly once.** -/
theorem combined_accounted :
    (allStated.map Stated.obligation ++ [Further.callTimeChoice, .occurrencesCounted].map Further.obligation ++
      stillUnfilled).Perm allObligations := by
  decide

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.CombinedObligations
