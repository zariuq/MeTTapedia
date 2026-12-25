module

public import Mettapedia.Languages.MeTTa.SpaceTheory.Presentation
public import Mettapedia.Languages.MeTTa.SpaceTheory.NativeVocabulary
public import Mettapedia.Languages.MeTTa.SpaceTheory.NativeValidation
public import Mettapedia.Languages.MeTTa.SpaceTheory.EquationalPresentation
public import Mettapedia.Languages.MeTTa.SpaceTheory.NativeEquality
public import Mettapedia.Languages.MeTTa.SpaceTheory.BagMatching
public import Mettapedia.Languages.MeTTa.SpaceTheory.DialectBase
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEExecution
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaExecution
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaProfiledRuleReads
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaLiveOnTheStep
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationEntry
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationalExecution
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEControlOnTransform
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedLiveReplay
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedTicketBook
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedExecutionExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECoherentEquationReplayExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELookupBatchExamples
public import Mettapedia.Languages.MeTTa.HE.KindArgumentCodeExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEArgumentPaths
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotPaths
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEquationEntry
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEquationalOnTheStep
public import Mettapedia.Languages.MeTTa.SpaceTheory.Modules
public import Mettapedia.Languages.MeTTa.SpaceTheory.ModuleTheories
public import Mettapedia.Languages.MeTTa.SpaceTheory.ModuleOccurrences
public import Mettapedia.Languages.MeTTa.SpaceTheory.ModuleNoninterference
public import Mettapedia.Languages.MeTTa.SpaceTheory.EffectfulModules
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEModuleModes
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaModuleModes
public import Mettapedia.Languages.MeTTa.SpaceTheory.HeadWriteProtocol
public import Mettapedia.Languages.MeTTa.SpaceTheory.Renaming
public import Mettapedia.Languages.MeTTa.SpaceTheory.NativeRenaming
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaImportProtection
public import Mettapedia.Languages.MeTTa.SpaceTheory.EvaluationObservations
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaObservationReplacement
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEnteredTheory
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEnteredSpecialization
public import Mettapedia.Languages.MeTTa.SpaceTheory.PrimeOnTransform
public import Mettapedia.Languages.MeTTa.SpaceTheory.PrimeOnTransformExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.PrimeOnMachine
public import Mettapedia.Languages.MeTTa.SpaceTheory.PrimeOnMachineExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.PublicationAuthorityExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEObservationReplacement
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationalReplacement
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECompiledEquationalFrontier
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEquationalReplacement
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEquationalExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaLiveExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationalExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.LiteralExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.GroundEquationBoundary
public import Mettapedia.Languages.MeTTa.SpaceTheory.RhoDirectComparison
public import Mettapedia.Languages.MeTTa.SpaceTheory.RhoEncoded
public import Mettapedia.Languages.MeTTa.SpaceTheory.Extension
public import Mettapedia.GSLT.Contracts.OccurrenceSupports
public import Mettapedia.GSLT.LanguageDef.EquationComposition
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.StepWeb.SupportSimulation

/-!
# A MeTTa space as a theory

Atoms can be inspected as written, interpreted as function definitions and
type assignments, or read modulo the declared equations. These observations
need not identify the same atoms. The presented space supplies declarations
to the dialect's own evaluation rules; there is no common default evaluation
strategy. The imports below keep the distinct logical, operational, and
module judgments over that common source.
-/

@[expose] public section
