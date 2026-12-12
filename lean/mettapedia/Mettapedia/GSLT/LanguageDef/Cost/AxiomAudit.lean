module

public import Mettapedia.Tools.AuditStandardAxioms
public import Mettapedia.GSLT.LanguageDef.Continued.ContinuationDecorationBinding
public import Mettapedia.GSLT.LanguageDef.Cost.AccountBindingAlgebra
public import Mettapedia.GSLT.LanguageDef.Cost.AccountBindingCongruence
public import Mettapedia.GSLT.LanguageDef.Cost.AccountBindingQuotientModel
public import Mettapedia.GSLT.LanguageDef.Cost.AccountBindingQuotientSubstitution
public import Mettapedia.GSLT.LanguageDef.Cost.AtomicSignatureInterpretation
public import Mettapedia.GSLT.LanguageDef.Cost.BoundaryOccurrenceValues
public import Mettapedia.GSLT.LanguageDef.Cost.CodeAuthority
public import Mettapedia.GSLT.LanguageDef.Cost.Elaboration.FibreReplayKey
public import Mettapedia.GSLT.LanguageDef.Cost.Elaboration.ReplayKey
public import Mettapedia.GSLT.LanguageDef.Cost.FiniteActivePair
public import Mettapedia.GSLT.LanguageDef.Cost.FiniteInteractionControls
public import Mettapedia.GSLT.LanguageDef.Cost.FiniteInteractionInstantiation
public import Mettapedia.GSLT.LanguageDef.Cost.FiniteLambdaActivation
public import Mettapedia.GSLT.LanguageDef.Cost.FreeAccountBindingAdjunction
public import Mettapedia.GSLT.LanguageDef.Cost.FreeAccountBindingControls
public import Mettapedia.GSLT.LanguageDef.Cost.FreeAccountBindingExtension
public import Mettapedia.GSLT.LanguageDef.Cost.FreeAccountBindingModel
public import Mettapedia.GSLT.LanguageDef.Cost.FundedWriter
public import Mettapedia.GSLT.LanguageDef.Cost.InteractionCoverage
public import Mettapedia.GSLT.LanguageDef.Cost.Layer.Operational
public import Mettapedia.GSLT.LanguageDef.Cost.LiteralLambdaTranslationBoundary
public import Mettapedia.GSLT.LanguageDef.Cost.OperationalValuation
public import Mettapedia.GSLT.LanguageDef.Cost.RawAccountBindingExtension
public import Mettapedia.GSLT.LanguageDef.Cost.RawAccountBindingLaws
public import Mettapedia.GSLT.LanguageDef.Cost.RetainedBoundaryOriginTransport
public import Mettapedia.GSLT.LanguageDef.Cost.RetainedSourceObservation
public import Mettapedia.GSLT.LanguageDef.Cost.SchedulePaidRuns
public import Mettapedia.GSLT.LanguageDef.HistoryKeyObstruction
public import Mettapedia.GSLT.LanguageDef.Cost.ScheduleWriter
public import Mettapedia.GSLT.LanguageDef.Cost.SourceAccountSubstitution
public import Mettapedia.GSLT.LanguageDef.Cost.SourceIndexedSemanticImage
public import Mettapedia.GSLT.LanguageDef.Cost.StaticArgumentBoundaryRefinement
public import Mettapedia.GSLT.LanguageDef.Cost.StaticArgumentPrefixRefinement
public import Mettapedia.GSLT.LanguageDef.Cost.StaticLeafBoundaryRefinement
public import Mettapedia.GSLT.LanguageDef.Cost.StaticSpineEnclosingRefinement
public import Mettapedia.GSLT.LanguageDef.Cost.StaticSpineHeadRefinement
public import Mettapedia.GSLT.LanguageDef.CostScheduleObservation
/-!
# Axioms of the generic Cost construction

Every statement listed here depends only on `propext`, `Classical.choice` and
`Quot.sound`.  The sources carry the statements; this file checks the owned declarations.
-/


@[expose] public section

#audit_standard_axioms [
  Mettapedia.GSLT.Causality.HistoryMonad,
  Mettapedia.GSLT.Causality.ResourceRuns,
  Mettapedia.GSLT.LanguageDef.Continued.ContinuationDecorationBinding,
  Mettapedia.GSLT.LanguageDef.Cost.AccountBindingAlgebra,
  Mettapedia.GSLT.LanguageDef.Cost.AccountBindingCongruence,
  Mettapedia.GSLT.LanguageDef.Cost.AccountBindingQuotientModel,
  Mettapedia.GSLT.LanguageDef.Cost.AccountBindingQuotientSubstitution,
  Mettapedia.GSLT.LanguageDef.Cost.AtomicSignatureInterpretation,
  Mettapedia.GSLT.LanguageDef.Cost.BoundaryOccurrenceValues,
  Mettapedia.GSLT.LanguageDef.Cost.CodeAuthority,
  Mettapedia.GSLT.LanguageDef.Cost.Elaboration.FibreReplayKey,
  Mettapedia.GSLT.LanguageDef.Cost.Elaboration.ReplayKey,
  Mettapedia.GSLT.LanguageDef.Cost.FiniteActivePair,
  Mettapedia.GSLT.LanguageDef.Cost.FiniteInteractionControls,
  Mettapedia.GSLT.LanguageDef.Cost.FiniteInteractionInstantiation,
  Mettapedia.GSLT.LanguageDef.Cost.FiniteLambdaActivation,
  Mettapedia.GSLT.LanguageDef.Cost.FreeAccountBindingAdjunction,
  Mettapedia.GSLT.LanguageDef.Cost.FreeAccountBindingControls,
  Mettapedia.GSLT.LanguageDef.Cost.FreeAccountBindingExtension,
  Mettapedia.GSLT.LanguageDef.Cost.FreeAccountBindingModel,
  Mettapedia.GSLT.LanguageDef.Cost.FundedWriter,
  Mettapedia.GSLT.LanguageDef.Cost.InteractionCoverage,
  Mettapedia.GSLT.LanguageDef.Cost.Layer.Operational,
  Mettapedia.GSLT.LanguageDef.Cost.LiteralLambdaTranslationBoundary,
  Mettapedia.GSLT.LanguageDef.Cost.OperationalValuation,
  Mettapedia.GSLT.LanguageDef.Cost.RawAccountBindingExtension,
  Mettapedia.GSLT.LanguageDef.Cost.RawAccountBindingLaws,
  Mettapedia.GSLT.LanguageDef.Cost.RetainedBoundaryOriginTransport,
  Mettapedia.GSLT.LanguageDef.Cost.RetainedSourceObservation,
  Mettapedia.GSLT.LanguageDef.Cost.SchedulePaidRuns,
  Mettapedia.GSLT.LanguageDef.Cost.ScheduleWriter,
  Mettapedia.GSLT.LanguageDef.Cost.SourceAccountSubstitution,
  Mettapedia.GSLT.LanguageDef.Cost.SourceIndexedSemanticImage,
  Mettapedia.GSLT.LanguageDef.Cost.StaticArgumentBoundaryRefinement,
  Mettapedia.GSLT.LanguageDef.Cost.StaticArgumentPrefixRefinement,
  Mettapedia.GSLT.LanguageDef.Cost.StaticLeafBoundaryRefinement,
  Mettapedia.GSLT.LanguageDef.Cost.StaticSpineEnclosingRefinement,
  Mettapedia.GSLT.LanguageDef.Cost.StaticSpineHeadRefinement,
  Mettapedia.GSLT.LanguageDef.CostScheduleObservation,
  Mettapedia.GSLT.LanguageDef.HistoryKeyObstruction]
