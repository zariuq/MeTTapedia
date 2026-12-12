module

public import Mettapedia.Logic.HOL.Syntax.Type
public import Mettapedia.Logic.HOL.Syntax.Term
public import Mettapedia.Logic.HOL.GuardedRetraction
public import Mettapedia.Logic.HOL.Embedding.SimpleSliceOfDependent
public import Mettapedia.Logic.HOL.Embedding.WeakTypeComprehension
public import Mettapedia.Logic.HOL.Embedding.ConversionPrice
public import Mettapedia.Logic.HOL.Embedding.ConversionEvidenceBridge
public import Mettapedia.Logic.HOL.Embedding.ContextualStructure
public import Mettapedia.Logic.HOL.Embedding.ContextualHenkinSemantics
public import Mettapedia.Logic.HOL.Syntax.Subst
public import Mettapedia.Logic.HOL.Syntax.Closed
public import Mettapedia.Logic.HOL.Syntax.ConstMap
public import Mettapedia.Logic.HOL.DefinitionExtensionSemantics
public import Mettapedia.Logic.HOL.Syntax.TypeSubstitution
public import Mettapedia.Logic.HOL.TypeSubstitutionDerivation
public import Mettapedia.Logic.HOL.TypeSubstitutionSemantics
public import Mettapedia.Logic.HOL.Syntax.TypeSubstitutionComposition
public import Mettapedia.Logic.HOL.TypeSubstitutionCompositionSemantics
public import Mettapedia.Logic.HOL.TypeSubstitutionModelCoherence
public import Mettapedia.Logic.HOL.FullDomainInstitution
public import Mettapedia.Logic.HOL.Semantics.LogicalRelationModel
public import Mettapedia.Logic.HOL.TypeDerivedSignature
public import Mettapedia.Logic.HOL.TypeDerivedSignatureExamples
public import Mettapedia.Logic.HOL.Derivation
public import Mettapedia.Logic.HOL.TransitionInvariant
public import Mettapedia.Logic.HOL.DerivationExtensionality
public import Mettapedia.Logic.HOL.ProofSyntax
public import Mettapedia.Logic.HOL.ProofSyntaxStructural
public import Mettapedia.Logic.HOL.ContextualTrinity
public import Mettapedia.Logic.HOL.BetaNormalization
public import Mettapedia.Logic.HOL.ConversionTiers
public import Mettapedia.Logic.HOL.CheckableFragment
public import Mettapedia.Logic.HOL.Semantics.StandardTransport
public import Mettapedia.Logic.HOL.TwoMembershipModels
public import Mettapedia.Logic.HOL.StandardSemanticsBubbles
public import Mettapedia.Logic.HOL.InstitutionTrinity
public import Mettapedia.Logic.HOL.ProofSyntaxModulo
public import Mettapedia.Logic.HOL.ProofSyntaxModuloStructural
public import Mettapedia.Logic.HOL.ProofSyntaxModuloKripke
public import Mettapedia.Logic.HOL.ProofSyntaxModuloConservativity
public import Mettapedia.Logic.HOL.ImpredicativeProofModulo
public import Mettapedia.Logic.HOL.ImpredicativeKripke
public import Mettapedia.Logic.HOL.PublishedFacts
public import Mettapedia.Logic.HOL.HornConsequence
public import Mettapedia.Logic.HOL.Embedding.InferenceRuleInstances
public import Mettapedia.Logic.HOL.ProofCarryingPipeline
public import Mettapedia.Logic.HOL.UniformListMapFusion
public import Mettapedia.Logic.HOL.Embedding.GroundUnaryEquationalProofSyntax
public import Mettapedia.Logic.HOL.Lindenbaum
public import Mettapedia.Logic.HOL.CanonicalTheory
public import Mettapedia.Logic.HOL.LindenbaumSet
public import Mettapedia.Logic.HOL.PrimeHenkinExtension
public import Mettapedia.Logic.HOL.Syntax.FreshConst
public import Mettapedia.Logic.HOL.CanonicalQuantifierBridges
public import Mettapedia.Logic.HOL.WitnessedExtension
public import Mettapedia.Logic.HOL.WitnessedSaturation
public import Mettapedia.Logic.HOL.MaximalConsistent
public import Mettapedia.Logic.HOL.WitnessedWorld
public import Mettapedia.Logic.HOL.IntuitionisticWorld
public import Mettapedia.Logic.HOL.WorldEquality
public import Mettapedia.Logic.HOL.ClassicalExcludedMiddle
public import Mettapedia.Logic.HOL.ClassicalWorld
public import Mettapedia.Logic.HOL.Semantics.Satisfaction
public import Mettapedia.Logic.HOL.Semantics.ModelProperties
public import Mettapedia.Logic.HOL.Semantics.ModelPropertySoundness
public import Mettapedia.Logic.HOL.StandardAxiomProperties
public import Mettapedia.Logic.HOL.HenkinInstitution
public import Mettapedia.Logic.HOL.HenkinInstitutionDerivation
public import Mettapedia.Logic.HOL.HenkinInstitutionCanary
public import Mettapedia.Logic.HOL.Semantics.KripkeHenkin
public import Mettapedia.Logic.HOL.Semantics.KripkeHenkinGeneral
public import Mettapedia.Logic.HOL.Semantics.KripkeHenkinCanonical
public import Mettapedia.Logic.HOL.Semantics.KripkeHenkinCountermodel
public import Mettapedia.Logic.HOL.Semantics.ForkedFrameCountermodel
public import Mettapedia.Logic.HOL.Semantics.KripkeHenkinCanonicalGeneral
public import Mettapedia.Logic.HOL.Semantics.HeytingGeneral
public import Mettapedia.Logic.HOL.Semantics.HeytingCompleteness
public import Mettapedia.Logic.HOL.Semantics.GoedelDummett
public import Mettapedia.Logic.HOL.Semantics.GoedelDummettCountermodel
public import Mettapedia.Logic.HOL.Semantics.KripkeHenkinBridge
public import Mettapedia.Logic.HOL.TermModel.Domain
public import Mettapedia.Logic.HOL.TermModel.Truth
public import Mettapedia.Logic.HOL.TermModel.Realize
public import Mettapedia.Logic.HOL.TermModel.Denote
public import Mettapedia.Logic.HOL.TermModel.PreModelWrapper
public import Mettapedia.Logic.HOL.TermModel.Fundamental
public import Mettapedia.Logic.HOL.TermModel.HenkinCompleteness
public import Mettapedia.Logic.HOL.Semantics.KripkeFrameModel
public import Mettapedia.Logic.HOL.Semantics.ProofSyntaxModuloKripkeHenkin
public import Mettapedia.Logic.HOL.Semantics.ImpredicativeKripkeHenkin
public import Mettapedia.Logic.HOL.PropositionalSlice

/-!
# Higher-Order Logic Core

Public interface for HOL: the trusted substrate plus the completed **classical Henkin
completeness** development.

Substrate:
- typed syntax and substitutions, const-map transport,
- extensional natural deduction, closed-theory provability,
- Lindenbaum machinery, prime-extension infrastructure.

Completeness (Henkin 1950 for the theory of types — sorry-free, axiom-clean):
- the fresh-constant generalization `provable_all_intro_fresh` and the Henkin
  witnessing/saturation chain (`witnessLimit_consistent`, `exists_witnessAxiom`),
- the Lindenbaum maximal extension and the classical canonical world
  (`exists_classical_world`, including the `all_counterexample` field),
- the canonical Henkin **general** term model (`TermModel/`), the fundamental lemma,
  and `models_iff_mem`,
- the headline `ClosedTheorySet.henkin_satisfiable` (`TermModel/HenkinCompleteness`): a
  consistent *witnessed + excluded-middle* theory has a Henkin general model satisfying it.
- the corollary `ClosedTheorySet.henkin_model_exists_of_consistent_classical` and its
  extensional form: a consistent theory over `WithParams` in which no parameter occurs
  and which proves every excluded-middle instance has a Henkin general model of the
  theory itself (instances in `TermModel/HenkinCompletenessControls`).
- over the original signature, `SevenVirtues.provable_iff_valid` and
  `SevenVirtues.consistent_iff_satisfiable` (`SevenVirtues/Completeness`): with excluded
  middle as one axiom, the calculus is sound and complete for extensional Henkin models
  over countable signatures with a closed term at each base type.

Kripke models and the propositional slice:
- `Semantics.KripkeFrameModel.model`: every preordered set of worlds, with carriers and
  admissible constants, gives a Kripke-Henkin general model, with impredicative
  quantification over all admissible values. Equality of base elements may grow along the
  worlds, and admissible functions respect it.
- `Semantics.ProofSyntaxModuloKripkeHenkin`, `Semantics.ImpredicativeKripkeHenkin`: proofs
  modulo conversion are sound for Kripke-Henkin general models, and the impredicative
  connectives mean conjunction, disjunction, falsity and existence there.
- `PropositionalSlice`: on propositional formulas, the EM-free calculus proves exactly the
  intuitionistic tautologies and is complete for Kripke-Henkin general models
  (`provable_iff_int`, `provable_iff_kripkeHenkin`); with the excluded-middle schema it proves
  exactly the classical tautologies and is complete for extensional Henkin models
  (`provable_em_iff_cl`, `provable_em_iff_henkin`).
- `ProofSyntaxModuloKripke`, `ImpredicativeKripke`: proofs modulo conversion are sound for
  Kripke models whose propositions are all upward-closed sets, and the impredicative
  connectives mean conjunction, disjunction, falsity and existence there.

Legacy `WorldModelCompleteness.lean` (hypothesis-parameterised) is retained but is not
the active completeness interface.
-/

@[expose] public section
