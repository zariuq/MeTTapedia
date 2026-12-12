module

public import Mettapedia.GSLT.LanguageDef.ResourcePreorder
public import Mettapedia.GSLT.LanguageDef.ResourceMachineBounds
public import Mettapedia.GSLT.LanguageDef.ResourceSelection
public import Mettapedia.GSLT.LanguageDef.ResourceExecutionControls
public import Mettapedia.Logic.ProofSearch.CertificateBounds
public import Mettapedia.Logic.ProofSearch.SearchBounds
public import Mettapedia.Logic.ProofSearch.SearchTransportControls
public import Mettapedia.Logic.ProofSearch.ExecutedBudgetsControls
public import Mettapedia.Logic.ProofSearch.FiniteCertificateExecutionControls
public import Mettapedia.Logic.ProofSearch.FirstCertificateExecutionControls
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.ExecutedSoundness
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.ProofRunExecution
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.TheoremExecution
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.TheoremCommandExecution
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.SlotExecution
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.AssertionMatchExecution
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.RecursiveMatchExecution
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.AllocationExecution
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.TheoremSignatureExecution
public import Mettapedia.Languages.HOLLight.MM0Meaning
public import Mettapedia.Languages.HOLLight.ModelInstanceCoherence
public import Mettapedia.Languages.HOLLight.ConstantHistoryInstanceCoherence
public import Mettapedia.Languages.HOLLight.UniformTypeDefinitionFamily
public import Mettapedia.Languages.HOLLight.UniformTypeDefinitionModels
public import Mettapedia.Languages.HOLLight.UniformTypeDefinitionSupport
public import Mettapedia.Languages.HOLLight.ConstantHistoryExpandedTypes
public import Mettapedia.Languages.HOLLight.UniformTypeDefinitionInstances
public import Mettapedia.Languages.HOLLight.UniformTypeDefinitionExtensions
public import Mettapedia.Languages.HOLLight.MixedDefinitionHistory
public import Mettapedia.Languages.HOLLight.InferenceCompilerSize
public import Mettapedia.Languages.HOLLight.QuantifierEmission
public import Mettapedia.Languages.HOLLight.ArgumentVectorProgram
public import Mettapedia.Languages.HOLLight.ArgumentListProgram
public import Mettapedia.Languages.HOLLight.RuleArgumentRendering
public import Mettapedia.Languages.HOLLight.RuleArgumentProgram
public import Mettapedia.Languages.HOLLight.RuleArgumentRetentionProgram
public import Mettapedia.Computability.FramedWordMappingControls
public import Mettapedia.Computability.StackMachineCompositionSpaceControls
public import Mettapedia.Languages.Megalodon.NormalizationGrowth
public import Mettapedia.Languages.Megalodon.NormalizationSharing
public import Mettapedia.Languages.Lean.Lean4LeanRungTwoTypedBoundary

public import Mettapedia.Languages.HOLLight.ArgumentNamingMachine
public import Mettapedia.Languages.HOLLight.QuantifierArgumentEmission
public import Mettapedia.Languages.HOLLight.QuantifierArgumentProgram
public import Mettapedia.Languages.HOLLight.MixedDefinitionModelFamily
public import Mettapedia.Languages.HOLLight.MixedTypeDefinitionModels
public import Mettapedia.Languages.HOLLight.MixedTypeDefinitionExtensions
public import Mettapedia.Languages.HOLLight.MixedDefinitionModels
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.MatchAuthority
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.AllocationResolution
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.AllocationRunExecution
public import Mettapedia.Languages.HOLLight.DefinitionSchemaClosure
public import Mettapedia.Languages.HOLLight.DefinitionSchemaInstances
public import Mettapedia.Languages.HOLLight.SourceQuantifierEmission
public import Mettapedia.Logic.ProofSearch.ShortCircuitCertificateExecution
public import Mettapedia.Logic.ProofSearch.ShortCircuitBoundedSearch
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.ConstructorExecution
public import Mettapedia.Languages.HOLLight.DefinitionSchemaSubstitution
public import Mettapedia.Languages.HOLLight.DefinitionHistorySchemas
public import Mettapedia.Languages.HOLLight.ClaimCheckingMachine
public import Mettapedia.Languages.HOLLight.DefinitionHistoryMeaning
public import Mettapedia.Languages.HOLLight.UniversalDefinitionHistory
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.RecordedWitnessAuthority
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.TheoremMatchExecution
public import Mettapedia.Languages.HOLLight.UniversalDefinitionMeaning
public import Mettapedia.Computability.FramedFieldSelection
public import Mettapedia.Languages.HOLLight.CachedClaimChecking
public import Mettapedia.Languages.HOLLight.CachedClaimCheckingProgram
public import Mettapedia.Languages.HOLLight.SharedPremiseProgram
public import Mettapedia.Languages.HOLLight.SchemaAxiomEmission
public import Mettapedia.Languages.HOLLight.SourceRuleSpecializationProgram
public import Mettapedia.Languages.HOLLight.DynamicModusPonensTreeProgram
public import Mettapedia.Languages.HOLLight.OriginalChildJobsProgram
public import Mettapedia.Languages.HOLLight.AuthoredNodeDispatchProgram
public import Mettapedia.Languages.HOLLight.GraphAddressAdditionProgram
public import Mettapedia.Languages.HOLLight.GraphAddressSequenceProgram
public import Mettapedia.Languages.HOLLight.GraphRelocationEmission
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.TheoremApplicationExecution
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.TheoremDriverExecution
/-!
# Resource-aware proof checking

This entry point joins the executed resource theory and its checked system
fragments. Original configured authority, certificate translation, discovery,
checking, output storage and peak live storage remain separate objects.
Polynomial translations form a preorder under physical composition; general
executed clocks need not be polynomial. Exact replay of a compiler's output
does not imply reflection or efficient extraction from arbitrary host proofs.

The MM0 modules qualify original acceptance and actual quoted command
fragments. Their whole-file theorem retains declaration-correspondence
premises. The HOL modules connect configured acceptance to source derivation
and model truth, construct full-domain models of arbitrary admitted mixed
constant/type histories, and execute argument-vector rendering and joined
source admission, rendering, argument naming/SPEC emission and independent
saved-claim comparison. The original definition chronology admits existence
proofs from the preceding universal background. Its constructed model supplies
truth for actual configured acceptance and preserves validated original
type-and-term substitutions. The complete translator driver remains a further join.
These imports do not assert that either whole source kernel has been
qualified end to end.

The Mathdata profile exhibits exponential full-tree emission alongside
polynomial shared storage. It does not identify that modeled normalizer with
the original Megalodon conversion algorithm. The Lean boundary distinguishes
raw beta/delta execution from typed kernel authority. Neither profile claims
a single universal numeric tier or verification of the whole Lean kernel.
-/

@[expose] public section
