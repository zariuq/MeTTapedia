module

public import Mettapedia.GSLT.LanguageDef.InferenceVocabularyExtension
public import Mettapedia.GSLT.LanguageDef.InferenceInterpretation
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderReview

/-!
# Transporting a reviewed derivation across a live change

The issuer, the second request and the reviewer can use different
services. In the exact-request interface an older acceptance tag is
not an endorsement by the new service. We separate keeping the old
request from submitting the same proof at a new scope.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.InferenceChecker
open Mettapedia.GSLT.LanguageDef.InferenceCettaWire
open Mettapedia.GSLT.LanguageDef.InferenceLanguageWire
open Mettapedia.OSLF.MeTTaIL.Syntax

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewTransport

open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Presentation NeedReference
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open ProviderStrategies ProviderReview
open InferenceVocabularyExtension

variable (b : Tower.Tm 1) (t : Service) (old now : Scope)
  (d : ValidatedCalculusLanguageDef) (e : ValidatedCalculusLanguageExtension d)
  (goal : Pattern) (p : RawProof)

/-- An observation of an actual completed branch, not derivability
of the goal by some other proof. -/
def acceptedRun (b : Tower.Tm 1) (t : Service) (old now : Scope)
    (issuer reviewer : ValidatedCalculusLanguageDef) (goal : Pattern) (p : RawProof) : Prop :=
  let c := RawInferenceService.canonicalCandidate old goal p
  ∃ m ∈ runReview c.request b t issuer reviewer old now c, accepted (nativeResult m)

theorem run_iff (other : ValidatedCalculusLanguageDef) :
    acceptedRun b t old now d other goal p ↔
      old = now ∧ (runtime d).checkRaw goal p = true ∧ (runtime other).checkRaw goal p = true := by
  simp only [acceptedRun, runtime, RuntimeInferenceLanguage.checkRaw_iff]
  exact authorised_canonical ..

theorem keep_iff (admitted : (runtime d).checkRaw goal p = true) :
    acceptedRun b t old now d e.target goal p ↔
      old = now ∧ recheck e (refs p) = true := by
  rw [run_iff, admitted, eq_self, true_and, recheck_exact e admitted]

theorem resubmit_iff (admitted : (runtime d).checkRaw goal p = true) :
    acceptedRun b t now now e.target e.target goal p ↔ recheck e (refs p) = true := by
  rw [run_iff, eq_self, true_and, and_self, recheck_exact e admitted]

/-- Keeping an old request commits to its scope. Reissuing the same
mathematical proof tests vocabulary separately. -/
theorem reuse_iff (admitted : (runtime d).checkRaw goal p = true) :
    acceptedRun b t old now d e.target goal p ↔
      old = now ∧ acceptedRun b t now now e.target e.target goal p := by
  rw [keep_iff _ _ _ _ _ _ _ _ admitted, resubmit_iff _ _ _ d e _ _ admitted]

section Examples

open InferenceVocabularyExtension.Controls

abbrev goalA := judgmentFact theoryData aData

theorem unrelated_edit :
    acceptedRun b t old old corpus (unary "U" (by decide)).target goalA factProof := by
  rw [keep_iff b t old old corpus (unary "U" (by decide)) _ _ fact_initial]
  simp [factProof, refs, childrenRefs, theoryData, aData, Pattern.constructorRefs,
    Pattern.constructorRefsList, recheck, unary, addUnary]

theorem new_authority (diff : old ≠ now) :
    ¬ acceptedRun b t old now corpus (unary "U" (by decide)).target goalA factProof ∧
      acceptedRun b t now now (unary "U" (by decide)).target (unary "U" (by decide)).target
        goalA factProof := by
  let change := unary "U" (by decide)
  refine ⟨fun h => diff ((run_iff ..).mp h).1, ?_⟩
  exact ((reuse_iff b t now now corpus change _ _ fact_initial).mp
    (unrelated_edit b t now)).2

/-- The selected calculus is conservative at old judgments. Yet an
accepted article no longer passes the revised vocabulary, even if the
caller is willing to request a fresh check at the new scope. -/
theorem name_claimed :
    (∃ derivation : Derivation (unary "A" (by decide)).target goalA,
        derivation.erase = factProof) ∧
    ¬ acceptedRun b t old old corpus (unary "A" (by decide)).target goalA factProof ∧
    ¬ acceptedRun b t now now (unary "A" (by decide)).target (unary "A" (by decide)).target
      goalA factProof := by
  obtain ⟨generic, refused⟩ := old_fact_now_structural
  refine ⟨G2_checkRaw_iff_exists_derivation_erases_to.mp generic, ?_, ?_⟩
  · intro h
    exact Bool.false_ne_true (refused.symm.trans ((run_iff ..).mp h).2.2)
  · intro h
    exact Bool.false_ne_true (refused.symm.trans ((run_iff ..).mp h).2.2)

end Examples

section Learning

open MILCheckedNativePrograms

/-- A successful review of a learned relation recovers the submitted
article at the existing, independently formed five-slot quotation. -/
theorem learned_judgment (x y : Pattern) (raw : RawProof)
    (ok : acceptedRun b t old now d MILCheckedChain.learned.target
      (MILCheckedChain.relates x y) raw) :
    ∃ program : CheckedRawNativeProgram FormedQuotationCanary.quotation x y raw,
      FormationSensitive.Judgment IntrinsicMILHypothesis.rules FormedQuotationCanary.contextSPSMF
        program.toChecked.nativeTerm.code (FormedQuotationCanary.quotation.hypothesisType () ()).code ∧
      Nonempty (MILLearnedProofRelevantAdmission.Reach x y) ∧
      Nonempty (program.toChecked.intrinsicProgram.denotation.evidence x y) := by
  obtain ⟨rfl, _, checked⟩ := (run_iff ..).mp ok
  let c := RawInferenceService.canonicalCandidate old (MILCheckedChain.relates x y) raw
  have good : RawInferenceService.check MILCheckedChain.learned.target old c = .checked true := by
    rw [RawInferenceService.check_canonical, checked]
  have admitted := (RawInferenceService.validate_evaluated ..).mpr good
  obtain ⟨article, read, program, judgment, evidence⟩ :=
    RawInferenceMILWorkload.validated_refined_program FormedQuotationCanary.quotation
      RawInferenceMILWorkload.quotation_typed RawInferenceMILWorkload.quotation_context_formed
      old x y _ admitted
  have equal : raw = article := by
    simpa [RawInferenceService.evaluate, c, RawInferenceService.canonicalCandidate] using read
  subst article
  exact ⟨program, judgment, evidence⟩

open MILCheckedChain

theorem chain_accepted :
    acceptedRun b t old old learned.target learned.target (relates alice carol) grandparentProof := by
  rw [run_iff, eq_self, true_and, and_self]
  exact RuntimeInferenceLanguage.checkRaw_complete _ _ _
    grandparentProof_checked RawInferenceMILWorkload.grandparent_payloads_valid

theorem valid_goal_wrong_article :
    acceptedRun b t old old learned.target learned.target (relates alice bob) motherProof ∧
    ¬ acceptedRun b t old old learned.target learned.target (relates alice bob) wrongMiddleProof := by
  rw [run_iff, run_iff]
  have yes := RawInferenceMILWorkload.mother_packet_accepted
  have no := RawInferenceMILWorkload.wrong_middle_packet_rejected
  rw [InferenceCettaWire.encodeDefinition, checkPacket_encode, Option.some.injEq] at yes no
  exact ⟨⟨rfl, yes, yes⟩, fun h => Bool.false_ne_true (no.symm.trans h.2.1)⟩

end Learning

section Evidence

open InferenceProofRelevantSemanticExtension

/-- Rechecking an article and transporting its proof produce identical evidence. -/
theorem reviewed_meaning {M : Pattern → Type*} (sem : SemanticExtension d e M)
    (ok : acceptedRun b t old now d e.target goal p) :
    ∃ source : Derivation d goal, source.erase = p ∧
      ∃ target : Derivation e.target goal, target.erase = p ∧
        sem.targetSemantics.interpret target = sem.baseSemantics.interpret source := by
  obtain ⟨_, issued, accepted⟩ := (run_iff ..).mp ok
  obtain ⟨_, source, h⟩ := (RuntimeInferenceLanguage.checkRaw_iff ..).mp issued
  obtain ⟨_, target, k⟩ := (RuntimeInferenceLanguage.checkRaw_iff ..).mp accepted
  exact ⟨source, h, target, k, sem.same_article source target (k.trans h.symm)⟩

end Evidence

end Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewTransport
