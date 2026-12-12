module

public import Mettapedia.Computability.PNP.CruxKpolySubrepairClassCoreAliases
public import Mettapedia.Computability.PNP.CruxKpolySubrepairClassActualLocalAliases
public import Mettapedia.Computability.PNP.CruxKpolySubrepairClassBitFallbackAliases
public import Mettapedia.Computability.PNP.CruxKpolySubrepairClassRecoveryAliases
public import Mettapedia.Computability.PNP.CruxKpolySubrepairClassFiniteImageAliases
public import Mettapedia.Computability.PNP.CruxKpolySubrepairClassObservedSupportAliases

/-!
# PNP `Kpoly` actual-local recovery subrepair coverage

Recovery-threshold, payload, pairwise-agreement, and region-mass boundaries
covered by the current stack.
-/

@[expose] public section

namespace Mettapedia.Computability.PNP

/-- Actual-local recovery `Kpoly` subrepairs covered by the current stack. -/
def currentPNPKpolyRecoveryCoveredSubrepairs : List PNPKpolySubrepairClass :=
  [.surjectiveActualLocalJointRecoveryBoundary,
    .surjectiveActualLocalRecoveryVisibleWidthBoundary,
    .surjectiveActualLocalRecoveryLightestPointBoundary,
    .surjectiveActualLocalRecoveryUniformCardinalityThresholdBoundary,
    .actualLocalInjectiveRecoveryUniformCardinalityThresholdBoundary,
    .surjectiveActualLocalRecoveryPayloadPredictorCardObstruction,
    .surjectiveActualLocalNoExtractorRecoveryPayloadPredictorCardObstruction,
    .actualLocalRecoveryPayloadInjectiveProbeCardObstruction,
    .actualLocalNoExtractorRecoveryPayloadInjectiveProbeCardObstruction,
    .fullRuleActualLocalRecoveryBitVecCardinalityThresholdBoundary,
    .actualLocalInjectiveRecoveryBitVecCardinalityThresholdBoundary,
    .fullRuleActualLocalNoExtractorRecoveryBitVecCardinalityThresholdObstruction,
    .actualLocalNoInjectiveExtractorRecoveryBitVecCardinalityThresholdObstruction,
    .fullRuleActualLocalRecoveryThresholdWidthBoundary,
    .fullRuleActualLocalNoExtractorRecoveryThresholdWidthObstruction,
    .boundedSamplePluginMajorityActualLocalRecoveryThresholdWidthBoundary,
    .boundedSamplePluginMajorityActualLocalNoExtractorRecoveryThresholdWidthObstruction,
    .fullRuleActualLocalRecoveryThresholdVisibleBudgetBoundary,
    .fullRuleActualLocalNoExtractorRecoveryThresholdVisibleBudgetObstruction,
    .boundedSamplePluginMajorityActualLocalRecoveryThresholdVisibleBudgetBoundary,
    .boundedSamplePluginMajorityActualLocalNoExtractorRecoveryThresholdVisibleBudgetObstruction,
    .actualLocalRecoveryPairwiseAgreementBoundary,
    .actualLocalNoExtractorRecoveryPairwiseAgreementObstruction,
    .surjectiveActualLocalRecoveryProperRegionMassBoundary,
    .surjectiveActualLocalNoExtractorProperRegionMassBoundary,
    .actualLocalRecoveryHeavyRegionTraceCardBoundary,
    .actualLocalNoExtractorRecoveryHeavyRegionTraceCardObstruction,
    .surjectiveActualLocalNoExtractorLightestPointBoundary,
    .surjectiveActualLocalNoExtractorVisibleWidthBoundary]

end Mettapedia.Computability.PNP
