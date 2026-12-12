module

public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.Core
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.PrecisionBiasedRead
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.CausalInnovationLedger
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.EvidenceMemoryDynamics
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.CausalEvidenceTransport
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.ConditionalInformationNovelty
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.EvidentialOpinion
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.PriorNetworkUncertainty
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.FastWeightMemory
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.InContextGradientDescent
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.RankOneAssociativeExperts
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.ModernHopfieldRetrieval
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.DecayingFastWeightMemory
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.RecurrentFastWeightProgrammer
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.RecurrentIndependentMechanisms
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.CompetitiveIndependentMechanisms
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.SoftMixtureOfExperts
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.DynamicHypernetwork
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.ContinualFeatureReplacement
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.TaskVectorArithmetic
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.LocalizedTaskArithmetic
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.DifferentiablePlasticity
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.NeuromodulatedPlasticity
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.SparseNeuromodulatedMemory
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.NeuralTuringMemory
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.ExpertChoiceRouting
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.ExpertLoadBalance
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.LossFreeExpertBalancing
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.RouterPerturbation
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.RetentionEconomics
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.BayesPCNDiffusion
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.RoutedTensorTransition
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.RoutedTensorTransitionExample
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.ActiveSlotRestriction
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.MixedRadixAddressTransition
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.StateCarrier
public import Mettapedia.MachineLearning.NeuralNetworks.UnifiedCarrier.EvidenceTransitionClosure

/-!
# Unified carrier

Umbrella import for the exact-real carrier algebra, provenance-aware
exactly-once innovation, conditional-information novelty, its nontrivial
continuous evidential-opinion and predictive-uncertainty decompositions,
`StateCarrier` instance, retention
economics, BayesPCN diffusion semigroup, active-slot boundary, and source-bound
binary32 transition fixtures.  It also exposes the exact equivalence between
streamed outer-product fast weights and unnormalized linear attention, together
with the delta-rule editability boundary for repeated keys.  The in-context
gradient-descent bridge identifies a residual outer-product memory with the
negative prediction change of one finite-batch linear-regression update.  Its
query-token theorem recovers the updated prediction exactly, while a
contamination fixture exposes why a zero-target query cannot generally join
the key/value set at nonzero initial weight.  Routed rank-one
associative experts add exact atomic matrix/read decomposition, sparse-support
budgets, and the zero-activation, dense-crosstalk, and post-threshold
normalization boundaries.  Modern Hopfield retrieval adds an exponential
score-margin bound on off-target mass and coordinate error, together with
equal-score collision and zero-temperature boundaries.  Recurrent
fast-weight programmers add a second delta-programmed recurrent matrix and a
previous-output-dependent controller projection, with exact feedforward
collapse and nontrivial recurrence fixtures.  Recurrent independent mechanisms
separate sparse activation, local transitions, and sparse communication:
inactive state is preserved exactly, while active mechanisms may still read
dormant memory.  Competitive independent mechanisms specialize this boundary
to winner-only expert learning: distinct winners commute exactly, while
overlapping noncommuting updates remain order-sensitive.  Soft mixtures of
experts provide the complementary continuous router: one shared logit matrix
has distinct token-normalized dispatch and slot-normalized combine semantics,
both with full positive support.  Dynamic hypernetworks generate time-varying
row scales for fixed recurrent matrices, with exact fixed-network endpoints
and an explicit within-row expressivity boundary.  Continual feature
replacement isolates the zero-outgoing-weight reset boundary, the exact raw
and mean-transferred readout disturbance, and the strict maturity gate, while
showing why centered utility alone cannot certify an untransferred reset.
Task-vector arithmetic then makes checkpoint editing's shared-anchor algebra
explicit, including the residual offsets and failure of mixed-anchor
analogies.  Differentiable plasticity
then separates fixed weights,
episode-local Hebbian traces, and learned connection-wise plasticity
coefficients, including exact fixed-network and decay boundaries.
Neuromodulated plasticity adds simple and delayed eligibility-gated writes,
with the old-versus-new eligibility timing boundary pinned explicitly.  Sparse
neuromodulated memory composes that plastic state with an active-set write
boundary, so dormant state is provably untouched.  The decaying
variant recovers the finite weighted-attention expansion and makes chronological
order sensitivity explicit.  Neural Turing
memory adds normalized convex reads, one-hot recovery, commutative batched
erase/add heads, and the exact order defect of incorrectly sequencing complete
write heads.  Loss-free expert balancing adds a causal historical-load
controller, its exact two-expert correction law, and the future-token boundary
of batch-wide expert choice.  Expert-load balance adds the quantitative
coefficient-of-variation certificate and separates importance balance from
token-count balance.  Conditional-information novelty separates geometric
direction from evidence accounting: the Schur complement is positive
semidefinite exactly when the corresponding joint covariance is, exact
duplicates contribute zero, and zero cross-covariance retains full information.
-/

@[expose] public section
