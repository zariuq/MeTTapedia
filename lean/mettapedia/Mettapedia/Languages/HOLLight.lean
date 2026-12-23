module

public import Mettapedia.Languages.HOLLight.SealedInference
public import Mettapedia.Languages.HOLLight.ArgumentNamingMachine
public import Mettapedia.Languages.HOLLight.QuantifierArgumentEmission
public import Mettapedia.Languages.HOLLight.QuantifierArgumentProgram
public import Mettapedia.Languages.HOLLight.MixedDefinitionModelFamily
public import Mettapedia.Languages.HOLLight.MixedTypeDefinitionModels
public import Mettapedia.Languages.HOLLight.MixedTypeDefinitionExtensions
public import Mettapedia.Languages.HOLLight.MixedDefinitionModels
public import Mettapedia.Languages.HOLLight.QuantifierEmission
public import Mettapedia.Languages.HOLLight.SourceProfile
public import Mettapedia.Languages.HOLLight.DefinitionSchemaClosure
public import Mettapedia.Languages.HOLLight.DefinitionSchemaInstances
public import Mettapedia.Languages.HOLLight.SourceQuantifierEmission
public import Mettapedia.Languages.HOLLight.Rules
public import Mettapedia.Languages.HOLLight.DefinitionAdapters
public import Mettapedia.Languages.HOLLight.ExportReplay
public import Mettapedia.Languages.HOLLight.HOLRDeliveries
public import Mettapedia.Languages.HOLLight.RuleModulePrimitives
public import Mettapedia.Languages.HOLLight.RuleModuleComparisonLaws
public import Mettapedia.Languages.HOLLight.RuleModuleInterning
public import Mettapedia.Languages.HOLLight.RuleModuleComponents
public import Mettapedia.Languages.HOLLight.RuleModuleReader
public import Mettapedia.Languages.HOLLight.RuleModuleHandles
public import Mettapedia.Languages.HOLLight.RuleModuleFeed
public import Mettapedia.Languages.HOLLight.RuleModuleCaches
public import Mettapedia.Languages.HOLLight.IncrementalExecution
public import Mettapedia.Languages.HOLLight.ModelInterpretation
public import Mettapedia.Languages.HOLLight.StandardTheoryInterpretation
public import Mettapedia.Languages.HOLLight.ProofSystem
public import Mettapedia.Languages.HOLLight.FirstOrder.GraphSimulation
public import Mettapedia.Languages.HOLLight.FirstOrder.Validation
public import Mettapedia.Languages.HOLLight.FirstOrder.Multifunctor
public import Mettapedia.Languages.HOLLight.FirstOrder.PortableKernel
public import Mettapedia.Languages.HOLLight.InferenceCompiler
public import Mettapedia.Languages.HOLLight.ChronologicalDriver
public import Mettapedia.Languages.HOLLight.ChronologicalDriverCorrectness
public import Mettapedia.Languages.HOLLight.ChronologicalTaskEncoding
public import Mettapedia.Languages.HOLLight.ChronologicalInsertion
public import Mettapedia.Languages.HOLLight.EmittedCertificateInsertion
public import Mettapedia.Languages.HOLLight.RelocatedCertificateInsertion
public import Mettapedia.Languages.HOLLight.SavedRootInsertion
public import Mettapedia.Languages.HOLLight.EncodedTableInsertion
public import Mettapedia.Languages.HOLLight.ChronologicalBlockCorrespondence
public import Mettapedia.Languages.HOLLight.EffectiveEvidenceHosting
public import Mettapedia.Languages.HOLLight.EffectiveEvidenceCompilation
public import Mettapedia.Languages.HOLLight.EffectiveKernelSearchBridge
public import Mettapedia.Languages.HOLLight.CheckingDiscipline
public import Mettapedia.Languages.HOLLight.KernelAtlas
public import Mettapedia.Languages.HOLLight.ChronologicalTaskExecution
public import Mettapedia.Languages.HOLLight.ReturnedRootPrefixExtraction
public import Mettapedia.Languages.HOLLight.DynamicModusPonensRelocation
public import Mettapedia.Languages.HOLLight.ChronologicalInsertionProgram
public import Mettapedia.Languages.HOLLight.EmittedCertificateInsertionProgram
public import Mettapedia.Languages.HOLLight.SavedRootInsertionProgram
public import Mettapedia.Languages.HOLLight.EncodedTableInsertionProgram
public import Mettapedia.Languages.HOLLight.RelocatedCertificateInsertionProgram
public import Mettapedia.Languages.HOLLight.InferenceCompilerControls
public import Mettapedia.Languages.HOLLight.InferenceCompilerSize
public import Mettapedia.Languages.HOLLight.TemplateInstantiationMachine
public import Mettapedia.Languages.HOLLight.ArgumentRenderingMachine
public import Mettapedia.Languages.HOLLight.AdmittedArgumentRendering
public import Mettapedia.Languages.HOLLight.AdmittedArgumentProgram
public import Mettapedia.Languages.HOLLight.ArgumentVectorRendering
public import Mettapedia.Languages.HOLLight.ArgumentVectorProgram
public import Mettapedia.Languages.HOLLight.ArgumentListRendering
public import Mettapedia.Languages.HOLLight.ArgumentListProgram
public import Mettapedia.Languages.HOLLight.RuleArgumentRendering
public import Mettapedia.Languages.HOLLight.RuleArgumentProgram
public import Mettapedia.Languages.HOLLight.RuleArgumentRetentionProgram
public import Mettapedia.Languages.HOLLight.MM0Meaning
public import Mettapedia.Languages.HOLLight.DefinitionHistoryModels
public import Mettapedia.Languages.HOLLight.SourceTypeDefinitionTransport
public import Mettapedia.Languages.HOLLight.ModelAssignmentSupport
public import Mettapedia.Languages.HOLLight.ModelInstanceCoherence
public import Mettapedia.Languages.HOLLight.ConstantHistoryInstanceCoherence
public import Mettapedia.Languages.HOLLight.UniformTypeDefinitionFamily
public import Mettapedia.Languages.HOLLight.UniformTypeDefinitionModels
public import Mettapedia.Languages.HOLLight.UniformTypeDefinitionSupport
public import Mettapedia.Languages.HOLLight.ConstantHistoryExpandedTypes
public import Mettapedia.Languages.HOLLight.UniformTypeDefinitionInstances
public import Mettapedia.Languages.HOLLight.UniformTypeDefinitionExtensions
public import Mettapedia.Languages.HOLLight.MixedDefinitionHistory
public import Mettapedia.Languages.HOLLight.DefinitionSchemaSubstitution
public import Mettapedia.Languages.HOLLight.DefinitionHistorySchemas
public import Mettapedia.Languages.HOLLight.DeclarationHistory
public import Mettapedia.Languages.HOLLight.SubstitutionProcedure
/-!
# HOL Light: kernel, theories, replay and inference-presentation hosting

The pinned source kernel retains its ten inference operations and actual
substitution and beta-admission conventions. Axiom policies describe separate
object theories; the kernel's existing graph checker retains chronological
sharing and rejects forward references.

`FirstOrder.Validation` admits the kernel's first-order rendering for arbitrary
finite axiom lists. `PrimitiveTransport` connects the primitive checker to the
shared equational kernel without adding eta. `InferenceCompiler` generates a
finite schematic HOL theory from an admitted constructor-and-metavariable rule
presentation. Its concrete shared-certificate compiler emits actual AXIOM,
SPEC and MP expansions, retaining chronological lemma roots and proving the
generated graph is accepted by the original primitive checker. Physical node
growth is linear for each fixed finite source calculus. `InferenceCompilerSize`
proves a polynomial bound on the complete typed payload, copied theorem data,
UTF-8 names, binary parent references, origins and selected root, measured
against the actual finite-alphabet source encoding. The original independent
target checker accepts encoded claims exactly when the source derives them.
The serialized interface retains the complete original graph through the
lossless `ProofDataEncoding` codec, with polynomial physical output length.
Its `Serialization` stage executes receipt-list assembly and final binary-root
packing in the original format. `SharedReferenceExecution` executes full binary
root lookup and chronological table append; `InferenceCompilerSize` joins their
clocks to the checked builder's stored-root bounds. `InferenceRuleExpansion.Emission` also executes full original AXIOM
receipt generation with variable-size provenance and independently proves
original kernel replay. Whole-translator operational time remains a separate
proof obligation.

`TemplateInstantiationMachine` realizes original multivariable scoped
substitution for each fixed authored term by finite control and actual
encoded-argument copying. `ArgumentRenderingMachine` realizes opaque argument
rendering, nullary constructors, binary arity metadata and complete constructor
types, charging physical child occurrences for type growth. Recursive
constructor rendering and the whole chronological driver remain separate
operational joins.

`Logic.HOL.Embedding.InferenceRules` and `InferenceRuleInstances` supply the
independent finite-theory preservation and reflection laws. The source's
canonical argument values may contain binders; this is distinct from allowing
binders in the source rule schemas.

`FirstOrder.GraphSimulation` gives the reverse translation to MM0 with retained
saved proofs and polynomial certificate-size bounds. Its declared translation
clock is distinct from the execution-backed realizations formalized in
`GSLT.LanguageDef.ProofSystemExecution`.
-/

@[expose] public section
