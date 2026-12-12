module

public import Mettapedia.Languages.MeTTa.HE.Types
public import Mettapedia.Languages.MeTTa.HE.BindingResolutionReadCache
public import Mettapedia.Languages.MeTTa.HE.Space
public import Mettapedia.Languages.MeTTa.HE.ModuleSpace
public import Mettapedia.Languages.MeTTa.HE.ModuleInvalidation
public import Mettapedia.Languages.MeTTa.HE.Matching
public import Mettapedia.Languages.MeTTa.HE.TypeCheck
public import Mettapedia.Languages.MeTTa.HE.KindArgumentCodeExamples
public import Mettapedia.Languages.MeTTa.HE.EvalSpec
public import Mettapedia.Languages.MeTTa.HE.MinimalMeTTa
public import Mettapedia.Languages.MeTTa.HE.Spec.Eval
public import Mettapedia.Languages.MeTTa.HE.Spec.Eval.Minimal
public import Mettapedia.Languages.MeTTa.HE.Spec.Eval.Outcome
public import Mettapedia.Languages.MeTTa.HE.SyntaxSpec
public import Mettapedia.Languages.MeTTa.HE.Properties
public import Mettapedia.Languages.MeTTa.HE.DeclarativeSpec
public import Mettapedia.Languages.MeTTa.HE.LookupPlan
public import Mettapedia.Languages.MeTTa.HE.ExecutionContract
public import Mettapedia.Languages.MeTTa.HE.TransitionSpec
public import Mettapedia.Languages.MeTTa.HE.RewriteIR
public import Mettapedia.Languages.MeTTa.HE.RewriteIRV2
public import Mettapedia.Languages.MeTTa.HE.Eval
public import Mettapedia.Languages.MeTTa.HE.ArgumentResultCorrectness
public import Mettapedia.Languages.MeTTa.HE.ArgumentResultControls
public import Mettapedia.Languages.MeTTa.HE.RetainedArgumentSpecification
public import Mettapedia.Languages.MeTTa.HE.NativeSelectedTypeScan
public import Mettapedia.Languages.MeTTa.HE.NativeArgumentProjectionControls
public import Mettapedia.Languages.MeTTa.HE.NativeArgumentControlControls
public import Mettapedia.Languages.MeTTa.HE.FirstSuccessLeafService
public import Mettapedia.Languages.MeTTa.HE.FirstSuccessSourceExecution
public import Mettapedia.Languages.MeTTa.HE.ExecutableBoundary
public import Mettapedia.Languages.MeTTa.HE.Certification
public import Mettapedia.Languages.MeTTa.HE.SemanticForms
public import Mettapedia.Languages.MeTTa.HE.CoreFragment
public import Mettapedia.Languages.MeTTa.HE.LetChainResumption
public import Mettapedia.Languages.MeTTa.HE.CollapseCollector
public import Mettapedia.Languages.MeTTa.HE.ArgTraversal
public import Mettapedia.Languages.MeTTa.HE.ArgTraversalControls
public import Mettapedia.Languages.MeTTa.HE.TypedApplyDataExecution
public import Mettapedia.Languages.MeTTa.HE.TypedApplyDataExecutionControls
public import Mettapedia.Languages.MeTTa.HE.RecursiveDataExecution
public import Mettapedia.Languages.MeTTa.HE.RecursiveSemanticSoundness
public import Mettapedia.Languages.MeTTa.HE.RecursiveControls
public import Mettapedia.Languages.MeTTa.HE.RecursiveService
public import Mettapedia.Languages.MeTTa.HE.BulkTransferSoundness
public import Mettapedia.Languages.MeTTa.HE.SmallStep
public import Mettapedia.Languages.MeTTa.HE.SmallStepSound
public import Mettapedia.Languages.MeTTa.HE.SmallStepQuiescence
public import Mettapedia.Languages.MeTTa.HE.SmallStepContext
public import Mettapedia.Languages.MeTTa.HE.SmallStepMaster
public import Mettapedia.Languages.MeTTa.HE.MatcherBridge
public import Mettapedia.Languages.MeTTa.HE.OutcomeListContracts
public import Mettapedia.Languages.MeTTa.HE.LanguageDefRuleInventory
public import Mettapedia.Languages.MeTTa.HE.NativeGroundFastPath
public import Mettapedia.Languages.MeTTa.HE.HOLContract
public import Mettapedia.Languages.MeTTa.HE.CompletedDelivery
public import Mettapedia.Languages.MeTTa.HE.EvaluatedValues

/-!
# Independent HE semantics and abstract-machine mathematics

The source judgments specify the admitted HE profiles independently of any
runtime. The contextual abstract machine retains pending evaluation and is
parameterized by explicit semantic policies. Component models and executable
realizations must justify their connection to those judgments.

The main boundaries are:

* `Spec.Eval`, `Spec.Eval.Minimal`, and `Spec.Eval.Outcome`: fuel-free source
  judgments, abstract host services, and semantic versus resource outcomes;
* `Spec.Type` and `TypeGrounding`: declared typing profiles and their
  independently stated mathematical interpretations;
* `RecursiveMachine`, `RecursiveExecution`, and `RecursiveService`: retained
  control, source correspondence, and validated service interaction;
* argument, binding, and traversal components: local mathematical laws for
  explicit representations, rather than the definition of HE meaning.

HE answer observation preserves multiplicity while forgetting enumeration
order. An ordered component history describes that component's chosen
realization; it does not impose a language-wide answer-order guarantee.

Implementation comparisons require explicit downstream imports. In
particular, LeaTTa studies are neither part of this umbrella nor a reference
implementation for the HE judgments. PeTTa remains a distinct dialect with
separately stated search and observation policies.
-/

@[expose] public section
