import Mettapedia.Tools.AuditStandardAxioms
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.BudgetedCoverBridge
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.BudgetedDifferential
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.BudgetedPrefixPathRefinement
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.BudgetedPrefixDeclarativeRefinement
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.RuntimePathRefinement
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.RuntimeWave
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.NormalizerContract
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ParallelExamples
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ParallelBudgetExamples
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.AtomicResourceJoinExamples
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.AtomicResourceJoinRuntimeBridge
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.AtomicResourceLockOrderExamples
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.AtomicResourceTryClaimExamples
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.BinaryCoordinationBoundary
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.CoordinationDegree
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.Naturality
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.UnitClosure
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.StaticDeploymentAnalysisExamples
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ReceiptReplayExamples
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ReceiptReplayDifferential
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.AuthorityObservation
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.AuthorityObservationExamples
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ResourceTransitionExamples
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.Erasure
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ErasureGSLTBridge
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ScopedRefinement
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefDSL
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefGSLTBridge
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.DerivedContextualStep
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.PureCanonicalSection
import Mettapedia.GSLT.LanguageDef.Cost.FlatteningObstruction
import Mettapedia.GSLT.Meredith.InteractiveGSLT
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.AccountedGeneratedReadout
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivationPathConservation
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivationPathControls
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivePair
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivePairContext
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivePairContextualReflection
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivePairFraming
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivePairMatchCoverage
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivePairReflectionScope
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivePairReflectionTyping
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivePairReflectiveFraming
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivePairScoped
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ClosedOriginAccountInterpretation
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.FiniteContinuationControls
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.FiniteReflectionBoundary
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.FiniteRestBoundary
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.FiniteWhole
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.OriginAccountedCodeControls
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.OriginAccountedCodeImage
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.OriginSignatureRefinement
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.PreSigningProcessReadout
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.QuotedFlattening
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.RepeatedBoundaryValueControls
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.RetainedBoundaryGraftControls
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.RuntimeSourceReification
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.SignatureAlgebraBoundary
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.SourceAssociatedCommitmentExecution
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.SourceIndexedImageControls

/-!
# Cost-rho theorem dependency audit

This module is a rerunnable audit of the principal runtime correspondence,
conservation, and budgeted-enumeration results.
-/

#audit_standard_axioms [
  Mettapedia.CategoryTheory.RunAccount,
  Mettapedia.CategoryTheory.WriterActionAdjunction,
  Mettapedia.GSLT.LanguageDef.Cost.FlatteningObstruction,
  Mettapedia.GSLT.Meredith.InteractiveGSLT,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.AccountedGeneratedReadout,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivationPathConservation,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivationPathControls,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivePair,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivePairContext,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivePairContextualReflection,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivePairFraming,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivePairMatchCoverage,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivePairReflectionScope,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivePairReflectionTyping,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivePairReflectiveFraming,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ActivePairScoped,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.AtomicResourceJoin,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.AtomicResourceJoinExamples,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.AtomicResourceJoinRuntimeBridge,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.AtomicResourceLockOrder,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.AtomicResourceLockOrderExamples,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.AtomicResourceTryClaim,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.AtomicResourceTryClaimExamples,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.AuthorityObservation,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.AuthorityObservationExamples,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.BinaryCoordinationBoundary,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.Bridge,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.BudgetedCover,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.BudgetedCoverBridge,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.BudgetedPreconditions,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.BudgetedPrefixDeclarativeRefinement,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.BudgetedPrefixPathRefinement,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.BudgetedRuntime,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ClosedOriginAccountInterpretation,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.Conservation,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.CoordinationDegree,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.DeploymentAcceptance,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.Erasure,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ErasureGSLTBridge,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.FiniteContinuationControls,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.FiniteReflectionBoundary,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.FiniteRestBoundary,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.FiniteWhole,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.Located,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.Naturality,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.Normalization,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.NormalizerContract,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.OriginAccountedCodeControls,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.OriginAccountedCodeImage,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.OriginSignatureRefinement,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.Parallel,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ParallelBudget,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ParallelBudgetExamples,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ParallelExamples,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.Path,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.PreSigningProcessReadout,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.QuotedFlattening,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.RawScope,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.RawWrapping,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.Receipt,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ReceiptReplay,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ReceiptReplayDifferential,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ReceiptReplayExamples,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.RepeatedBoundaryValueControls,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ResourceTransition,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ResourceTransitionExamples,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ResourceWave,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.RetainedBoundaryGraftControls,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.RuntimePathRefinement,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.RuntimeSourceReification,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.RuntimeWave,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ScopedErasure,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ScopedRefinement,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.ScopedSyntax,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.SignatureAlgebraBoundary,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.SourceAssociatedCommitmentExecution,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.SourceIndexedImageControls,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.StaticDeploymentAnalysis,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.StaticDeploymentAnalysisExamples,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.UnitClosure,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.DerivedContextualStep,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefAdequacy,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefDSL,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefGSLTBridge,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.PureCanonicalSection,
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.SemanticSubstitution
]
