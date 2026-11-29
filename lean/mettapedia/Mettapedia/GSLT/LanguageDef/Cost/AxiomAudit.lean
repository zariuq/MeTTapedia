import Mettapedia.Tools.AuditStandardAxioms
import Mettapedia.GSLT.LanguageDef.Continued.ContinuationDecorationBinding
import Mettapedia.GSLT.LanguageDef.Cost.AccountBindingAlgebra
import Mettapedia.GSLT.LanguageDef.Cost.AccountBindingCongruence
import Mettapedia.GSLT.LanguageDef.Cost.AccountBindingQuotientModel
import Mettapedia.GSLT.LanguageDef.Cost.AccountBindingQuotientSubstitution
import Mettapedia.GSLT.LanguageDef.Cost.AtomicSignatureInterpretation
import Mettapedia.GSLT.LanguageDef.Cost.BoundaryOccurrenceValues
import Mettapedia.GSLT.LanguageDef.Cost.CodeAuthority
import Mettapedia.GSLT.LanguageDef.Cost.Elaboration.FibreReplayKey
import Mettapedia.GSLT.LanguageDef.Cost.Elaboration.ReplayKey
import Mettapedia.GSLT.LanguageDef.Cost.FiniteActivePair
import Mettapedia.GSLT.LanguageDef.Cost.FiniteInteractionControls
import Mettapedia.GSLT.LanguageDef.Cost.FiniteInteractionInstantiation
import Mettapedia.GSLT.LanguageDef.Cost.FiniteLambdaActivation
import Mettapedia.GSLT.LanguageDef.Cost.FreeAccountBindingAdjunction
import Mettapedia.GSLT.LanguageDef.Cost.FreeAccountBindingControls
import Mettapedia.GSLT.LanguageDef.Cost.FreeAccountBindingExtension
import Mettapedia.GSLT.LanguageDef.Cost.FreeAccountBindingModel
import Mettapedia.GSLT.LanguageDef.Cost.FundedWriter
import Mettapedia.GSLT.LanguageDef.Cost.InteractionCoverage
import Mettapedia.GSLT.LanguageDef.Cost.Layer.Operational
import Mettapedia.GSLT.LanguageDef.Cost.LiteralLambdaTranslationBoundary
import Mettapedia.GSLT.LanguageDef.Cost.OperationalValuation
import Mettapedia.GSLT.LanguageDef.Cost.RawAccountBindingExtension
import Mettapedia.GSLT.LanguageDef.Cost.RawAccountBindingLaws
import Mettapedia.GSLT.LanguageDef.Cost.RetainedBoundaryOriginTransport
import Mettapedia.GSLT.LanguageDef.Cost.RetainedSourceObservation
import Mettapedia.GSLT.LanguageDef.Cost.SchedulePaidRuns
import Mettapedia.GSLT.LanguageDef.HistoryKeyObstruction
import Mettapedia.GSLT.LanguageDef.Cost.ScheduleWriter
import Mettapedia.GSLT.LanguageDef.Cost.SourceAccountSubstitution
import Mettapedia.GSLT.LanguageDef.Cost.SourceIndexedSemanticImage
import Mettapedia.GSLT.LanguageDef.Cost.StaticArgumentBoundaryRefinement
import Mettapedia.GSLT.LanguageDef.Cost.StaticArgumentPrefixRefinement
import Mettapedia.GSLT.LanguageDef.Cost.StaticLeafBoundaryRefinement
import Mettapedia.GSLT.LanguageDef.Cost.StaticSpineEnclosingRefinement
import Mettapedia.GSLT.LanguageDef.Cost.StaticSpineHeadRefinement
import Mettapedia.GSLT.LanguageDef.CostScheduleObservation
/-!
# Axioms of the generic Cost construction

Every statement listed here depends only on `propext`, `Classical.choice` and
`Quot.sound`.  The sources carry the statements; this file checks the owned declarations.
-/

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
