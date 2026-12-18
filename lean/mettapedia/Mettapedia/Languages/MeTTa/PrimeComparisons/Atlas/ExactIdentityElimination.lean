module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.JointObligations
public import Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.SharedJudgmentQuotientRetainedSemantics
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeEliminatorSpines

/-!
# Exact identity elimination needs the submitted motive, not only its family

The declaration-based candidate interprets its native presentation in the quotient of terms by
its conversion, which has β and ι but no η (`FireTrianglePlacement.eta_not_convertible`). Its
original semantic record hands the identity eliminator J a **family-only** input: the applied
motive family and the reflexivity method, not the motive function the program submitted.

* **Exact J does not descend to the family-only input** (`familyOnly_not_congruence`). Two
  admitted submissions have the same family input and different exact J outputs. The second
  motive is the double η-expansion `λ y p. P y p` of the first, `P`
  (`collision_is_eta_expansion`), and the two motive functions are not convertible. The kernel of
  "motive ↦ family" is not a congruence for exact elimination, exactly because η is missing.
* **So the family-only obligation fails on the named quotient interpretation.** With that
  interpretation and its canonical identity frames, the scoped-identity obligation of
  `JointObligations` cannot hold, and neither can the whole Atlas specification on that record
  (`familyOnly_scopedIdentity_fails`, `familyOnly_atlas_fails`).
* **The constructive alternative: retain the submitted motive.** The retained-input profile keeps
  the same interpretation, universes, products, sums and identity geometry, and lets elimination
  consume the submitted typed motive function on an independently qualified scope. On it all
  twelve stated obligations hold, re-based on the retained clauses (`retainedAtlasSpecification`):
  for every language definition whose fragment qualifies (`retained_discharges`), and outright for
  the named definition `common` (`common_retained_obligations`). Its scope is nonempty
  (`common_retained_scope_nonempty`).
* **Retaining the motive is not just one fix: it is the least interface that works.** In the native
  conversion, an interface supports exact elimination if and only if it identifies only
  submissions that agree up to conversion, motive included
  (`NativeEliminatorSpines.supportsExact_iff`). This holds because the eliminator at a variable path
  is injective up to conversion in its other arguments, by confluence
  (`NativeEliminatorSpines.spine_injective`). The family interface identifies a motive with its
  η-expansion and fails (`NativeEliminatorSpines.family_not_supportsExact`).
* **Which clients need the motive.** The 28 clauses shared by the two records hold on the quotient
  interpretation for every language definition (`shared_clauses_hold`). Formation, reflexivity,
  motive coverage and the boundary of based elimination are therefore served by the family alone.
  Only exact elimination (constructor meaning, β and substitution) needs the submitted motive, and
  only at a non-reflexive path: at a reflexivity path the eliminator computes to its method and
  forgets the motive (`NativeEliminatorSpines.refl_forgets_motive`).

The other constructive route makes the conversion identify η-variants of motives. Then the family
determines the motive and the family interface supports exact elimination
(`NativeEliminatorSpines.family_supportsExact_eta`); the complete comparison of the two conversions
and the two interfaces is `NativeEliminatorSpines.exactness_table`. The tree's typed equality with η
(`TypedEquality.Judgment`, `etaPi`) is such a conversion; interpreting the candidate in a quotient
by it is not done here.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ExactIdentityElimination

open Mettapedia.GSLT.Core.ContextualLadder
open Mettapedia.Languages.MeTTa.PrimeCandidates
open Mettapedia.Languages.MeTTa.PrimeCandidates.Requirements
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Presentation Presentation.FormationSensitive SharedJudgmentFragment FormationSensitiveContextual
open Mettapedia.GSLT.LanguageDef
open KernelAuthority SemanticEvidence
open JointObligations
open SharedJudgmentRetainedSemanticRequirements (sharedHolds retainedHolds)

universe u v w w' uIndex uArtifact uEvidence

/-! ## The family-only input forgets what exact elimination needs -/

section Collision

open FormationSensitiveContextual.QuotientIdentityInputCoherence
open FormationSensitiveContextual.QuotientIdentityInputCoherence.Controls

/-- **The second submission is the double η-expansion of the first**: its motive abstracts the
applied body `P y p` of the first motive `P`. -/
theorem collision_is_eta_expansion :
    (abstractedInput variableInput).motive =
      .lam (.lam (FormationSensitiveBasedIdentity.motiveBody variableInput.motive)) := rfl

/-- **Exact J does not descend to the family-only input.** The two submissions have the same
family input, and their exact J outputs differ. (Their motive functions are not convertible either:
`QuotientIdentityInputCoherence.Controls.eta_collision_function`.) -/
theorem familyOnly_not_congruence :
    semanticInput (abstractedInput variableInput) = semanticInput variableInput ∧
      ¬ HEq variableInput.chosenJ (abstractedInput variableInput).chosenJ :=
  ⟨eta_collision_semantic_input, eta_collision_chosen_j_heq⟩

end Collision

section FamilyOnly

open SharedJudgmentServiceRegistry.Controls (targets contract)
open SharedJudgmentQuotientRetainedSemantics.Controls

/-- **The family-only scoped-identity obligation fails** on the named quotient interpretation with
its canonical identity frames, for every choice of the remaining semantic record. -/
theorem familyOnly_scopedIdentity_fails
    (data : SharedJudgmentSemanticRequirements.Data common (QuotientCwf.cwf common.rules) targets)
    (interpretation : data.interpretation = commonCandidate.interpretation)
    (frames : data.constructors.frames = commonCandidate.frames) :
    ¬ statedHolds .scopedIdentity ⟨common, data⟩ := by
  intro holds
  have exact : SharedJudgmentTypeInterpretation.BasedJMeaning data.interpretation data.constructors :=
    holds.2.2.1
  rw [interpretation] at exact
  exact original_family_only_conflict data.constructors frames exact

/-- **Hence the family-only Atlas specification is unsatisfiable on that record.** -/
theorem familyOnly_atlas_fails
    (data : SharedJudgmentSemanticRequirements.Data common (QuotientCwf.cwf common.rules) targets)
    (interpretation : data.interpretation = commonCandidate.interpretation)
    (frames : data.constructors.frames = commonCandidate.frames) :
    ¬ atlasSpecification.Satisfies ⟨common, data⟩ := fun satisfies =>
  familyOnly_scopedIdentity_fails data interpretation frames (satisfies .scopedIdentity (by decide))

end FamilyOnly

/-! ## The retained motive: the same obligations, re-based -/

/-- **The common domain of the re-based obligations**: a language definition with a retained-input
semantic record. -/
abbrev RetainedJoint (C : Cwf.{u, v, w, w'}) {Index : Type uIndex}
    (targets : Index → AdmissionObject.{uArtifact}) :=
  Σ language : Assembly,
    SharedJudgmentRetainedSemanticRequirements.Data.{u, v, w, w', uIndex, uArtifact, uEvidence}
      language C targets

section Specification

variable {C : Cwf.{u, v, w, w'}} {Index : Type uIndex} {targets : Index → AdmissionObject.{uArtifact}}

/-- **The twelve stated obligations, read from the retained-input record.** The definition-level
obligations are unchanged; the semantic ones read the shared clauses, and scoped identity reads
formation, reflexivity, scope coverage, and the exact meaning and β of the retained eliminator. -/
def retainedStatedHolds : Stated → RetainedJoint.{u, v, w, w', uIndex, uArtifact, uEvidence} C targets → Prop
  | .fragmentwiseAdequacy, joint => ∀ r, SharedJudgmentRetainedSemanticRequirements.holds r joint.2
  | .exactChecking, joint => ConversionQualified joint.1
  | .nativeBinding, joint =>
      ∀ {n m : Nat} (σ : Sub Tower.Head n m) {left right : Tower.Tm n},
        Conv joint.1.rules.headEq left right joint.1.rules.computation →
          Conv joint.1.rules.headEq (subst σ left) (subst σ right) joint.1.rules.computation
  | .dependentFamilies, joint =>
      sharedHolds .families joint.2 ∧ sharedHolds .piFormation joint.2 ∧
        sharedHolds .piIntroduction joint.2 ∧ sharedHolds .piElimination joint.2 ∧
        sharedHolds .piBeta joint.2
  | .pureNotCeiling, joint => StrategyTyping.EffectfulTyped joint.1
  | .scopedIdentity, joint =>
      sharedHolds .identityFormation joint.2 ∧ sharedHolds .reflexivity joint.2 ∧
        retainedHolds .scopeCoverage joint.2 ∧ retainedHolds .constructorMeaning joint.2 ∧
        retainedHolds .admittedBeta joint.2
  | .eta, joint =>
      ∀ {n : Nat} {Γ : Tower.Ctx n} {f A : Tower.Tm n} {B : Tower.Tm (n + 1)} {u : Tower.Head},
        TypedEquality.Typed joint.1.rules Γ (.pi A B) (.head u) → joint.1.rules.isUniverse u →
        TypedEquality.Typed joint.1.rules Γ f (.pi A B) →
        TypedEquality.Equal joint.1.rules Γ f (.lam (.app (rename wk f) (.var 0))) (.pi A B)
  | .qualifiedObservation, joint => ContextualViewsQualified joint.1
  | .cognitiveCenter, joint => MatchAdmission joint.1 ∧ MatchCoverage joint.1
  | .programmableStrategies, joint => StrategyTyping.StrategyTyped joint.1
  | .cleanHosting, joint => HOLReplayQualified joint.1
  | .openEnlargement, joint =>
      sharedHolds .sortMeaning joint.2 ∧ sharedHolds .codeTotal joint.2 ∧
        sharedHolds .codesDecode joint.2 ∧ sharedHolds .cumulativeMeaning joint.2 ∧
        sharedHolds .universeSubstitution joint.2

/-- The re-based obligations as a specification. -/
def retainedAtlasSpecification :
    Specification (RetainedJoint.{u, v, w, w', uIndex, uArtifact, uEvidence} C targets) Stated :=
  ⟨retainedStatedHolds, allStated⟩

end Specification

section Discharge

variable {Index : Type uIndex} {targets : Index → AdmissionObject.{uArtifact}}

/-- **The 28 shared clauses hold on the quotient interpretation** of every language definition,
with any service registry: their clients need only the family. -/
theorem shared_clauses_hold (language : Assembly)
    (registry : SharedJudgmentServiceRegistry.Data.{uIndex, uArtifact, uEvidence} targets
      (SharedJudgmentQuotientInterpretation.data language)) :
    ∀ r, sharedHolds r (SharedJudgmentQuotientRetainedSemantics.candidate language registry) :=
  SharedJudgmentQuotientRetainedSemantics.shared_qualified registry

/-- **Every language definition whose fragment qualifies meets all twelve re-based obligations** on
its retained-input record, with any service registry. -/
theorem retained_discharges (language : Assembly) (fragment : SharedJudgmentFragment.specification.Satisfies language)
    (registry : SharedJudgmentServiceRegistry.Data.{uIndex, uArtifact, uEvidence} targets
      (SharedJudgmentQuotientInterpretation.data language)) :
    retainedAtlasSpecification.Satisfies
      (⟨language, SharedJudgmentQuotientRetainedSemantics.candidate language registry⟩ :
        RetainedJoint _ targets) := by
  have part : ∀ r ∈ SharedJudgmentFragment.specification.required,
      SharedJudgmentFragment.specification.holds r language := fragment
  have shared := SharedJudgmentQuotientRetainedSemantics.shared_qualified registry
  have retained := SharedJudgmentQuotientRetainedSemantics.retained_qualified registry
  intro obligation _
  cases obligation with
  | fragmentwiseAdequacy =>
      intro r
      cases r with
      | shared r => exact shared r
      | retained r => exact retained r
  | exactChecking => exact part .conversion (by decide)
  | nativeBinding =>
      intro n m σ left right conversion
      exact Conv.substitute σ conversion
  | dependentFamilies => exact ⟨shared _, shared _, shared _, shared _, shared _⟩
  | pureNotCeiling => exact StrategyTyping.effectfulTyped language (part .declarations (by decide))
  | scopedIdentity => exact ⟨shared _, shared _, retained _, retained _, retained _⟩
  | eta => exact fun formed isUniverse typed => TypedEquality.eta_expansion formed isUniverse typed
  | qualifiedObservation => exact part .contextualViews (by decide)
  | cognitiveCenter => exact ⟨part .matchAdmission (by decide), part .matchCoverage (by decide)⟩
  | programmableStrategies =>
      exact StrategyTyping.strategyTyped language (part .declarations (by decide))
  | cleanHosting => exact part .holReplay (by decide)
  | openEnlargement => exact ⟨shared _, shared _, shared _, shared _, shared _⟩

end Discharge

section Common

open SharedJudgmentServiceRegistry.Controls (targets contract)
open SharedJudgmentQuotientRetainedSemantics.Controls

/-- **All twelve obligations hold for the named definition `common`**, on its retained-input record,
with no hypothesis. -/
theorem common_retained_obligations :
    retainedAtlasSpecification.Satisfies (⟨common, commonCandidate⟩ : RetainedJoint _ targets) :=
  retained_discharges common SharedJudgmentFragment.common_qualified _

/-- The retained eliminator's scope is not empty for `common`: the obligations are not met
vacuously. -/
theorem common_retained_scope_nonempty : ∃ input, commonCandidate.scope input :=
  retained_scope_nonempty

/-- The same record meets the full retained contract: fragment, all 33 semantic clauses, the
service contract, and the two required declarations. -/
theorem common_retained_contract :
    (SharedJudgmentRetainedSemanticRequirements.specification contract requiredDeclarations).Satisfies
      commonCandidate :=
  common_qualified

end Common

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ExactIdentityElimination
