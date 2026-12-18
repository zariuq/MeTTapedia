module

public import Mettapedia.Languages.MeTTa.PrimeOptions.Graph
-- The registry validations below run at elaboration; the cited results
-- themselves are theorems in the comparison modules.
meta import Mettapedia.Languages.MeTTa.PrimeOptions.Graph
meta import Mettapedia.GSLT.Distinction.OptionGraph
public import Mettapedia.Languages.MeTTa.PrimeComparisons.PlanScheduling
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ResumingServices
public import Mettapedia.Languages.MeTTa.PrimeComparisons.LiveDeclarations
public import Mettapedia.Languages.MeTTa.PrimeComparisons.AdaptiveRemoval
public import Mettapedia.Languages.MeTTa.PrimeComparisons.TransformJudgments
public import Mettapedia.Languages.MeTTa.PrimeComparisons.TransformQuotation
public import Mettapedia.Languages.MeTTa.PrimeComparisons.TransformSpaces
public import Mettapedia.Languages.MeTTa.PrimeComparisons.TransformLive
public import Mettapedia.Languages.MeTTa.PrimeComparisons.TransformPlural
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderMaterial
public import Mettapedia.Languages.MeTTa.PrimeComparisons.StrategyAsProducer
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderSurface
public import Mettapedia.Languages.MeTTa.PrimeComparisons.SurfaceDemand
public import Mettapedia.Languages.MeTTa.PrimeComparisons.CertifiedReview
public import Mettapedia.Languages.MeTTa.PrimeComparisons.IndexedDemand
public import Mettapedia.Languages.MeTTa.PrimeComparisons.LiveArity
public import Mettapedia.Languages.MeTTa.PrimeComparisons.NativeTransformIteration
public import Mettapedia.Languages.MeTTa.PrimeComparisons.DemandMemory
public import Mettapedia.Languages.MeTTa.PrimeComparisons.IterationPerspectives
public import Mettapedia.Languages.MeTTa.PrimeComparisons.MotiveReviewObservers
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewPolicyCheck
public import Mettapedia.Languages.MeTTa.PrimeComparisons.MaterialReviewDefinability
public import Mettapedia.TypeTheory.Models.MaterialPathTransport
public import Mettapedia.Languages.MeTTa.PrimeComparisons.LiveSelectorComparison
public import Mettapedia.Languages.MeTTa.PrimeComparisons.OpenPathMemory
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.SelectorWriteHistory
public import Mettapedia.Languages.MeTTa.PrimeComparisons.OpenPathWithdrawal
public import Mettapedia.Languages.MeTTa.PrimeComparisons.MenuIdentification
public import Mettapedia.GSLT.Dynamics.PolicyMixtureDecoding
public import Mettapedia.Languages.MeTTa.PrimeComparisons.OpenPathRefinement
public import Mettapedia.Languages.MeTTa.PrimeComparisons.LiveFunctionHandoff
public import Mettapedia.Languages.MeTTa.PrimeComparisons.LiveMotiveObservers
public import Mettapedia.Languages.MeTTa.PrimeComparisons.LiveMotiveMerge
public import Mettapedia.Languages.MeTTa.PrimeComparisons.LiveMotiveRestoration
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.BranchPermissionFrontier
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.AddressTransport
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.InventoryDecoration
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerGrowth
public import Mettapedia.Logic.WorldModel.TwoHypotheses
public import Mettapedia.TypeTheory.BubbleCatalogueMarginals
public import Mettapedia.CognitiveArchitecture.CollectiveAgency.ReplyCapacity
public import Mettapedia.CognitiveArchitecture.CollectiveAgency.AuthorizedPriceSearch
public import Mettapedia.Languages.MeTTa.PrimeComparisons.SharedWorldObservers
public import Mettapedia.TypeTheory.ContextualMultiplicity
public import Mettapedia.Languages.MeTTa.AuthoredSearchFairness
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.FairEnumeration
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverUpdates
public import Mettapedia.Languages.MeTTa.PrimeComparisons.WitnessChoice
public import Mettapedia.Languages.MeTTa.PrimeComparisons.NativeDemandExecution
public import Mettapedia.Languages.MeTTa.PrimeComparisons.NativeDataRepresentatives
public import Mettapedia.Computability.FiniteIterationExperiments
public import Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.MaterialIteration
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategyNecessity
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderInformation
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderSpecialization
public import Mettapedia.Languages.MeTTa.PrimeComparisons.StreamExperiments
public import Mettapedia.Languages.MeTTa.PrimeComparisons.FocusedExperiments
public import Mettapedia.Languages.MeTTa.PrimeComparisons.FutureExperiments
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverRealizability
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverSpaces
public import Mettapedia.GSLT.Dynamics.FirstSignalService
public import Mettapedia.Logic.Metaphysics.PersistentObservations
public import Mettapedia.Combinatorics.DistinctDraws
public import Mettapedia.GSLT.Dynamics.PredictiveTests
public import Mettapedia.Logic.Metaphysics.ShadowPrices

/-!
# Higher-order Transform questions on the option graph

This downstream extension makes no node a default. In each comparison
the two observations may be useful for different contracts. In particular
the allocation-site experiment stays within one Need strategy, while
the delivery experiment varies how often a provider is selected.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.TransformOptions

open Mettapedia.GSLT.Distinction.OptionGraph
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open PrimeOptions
open Mettapedia.Logic.HOL.Embedding Mettapedia.GSLT.Scope
open Mettapedia.Logic.Metaphysics Mettapedia.GSLT.Dynamics
open Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.IntrinsicSTT.Observer
open Mettapedia.TypeTheory.Calculi.SingleBaseSTLC

/-- Two readings of the same experiment. The evidence cites actual
declarations, with the same names checked by the graph manifest. -/
def comparison (id title program first a second b : String) (proofs : List Lean.Name) :
    Question × Node × Node × Witness :=
  let evidence := [cites proofs]
  let left : Node := { id := id ++ "-a", question := id, title := first, summary := a }
  let right : Node := { id := id ++ "-b", question := id, title := second, summary := b }
  ( { id, title, summary := program }, left, right,
    { id := id ++ "-control", observer := "transform-observation",
      left := left.id, right := right.id, case := program,
      leftVerdict := { reading := a, evidence },
      rightVerdict := { reading := b, evidence } })

def comparisons := [
  comparison "resident-activation" "Does a resident redex fire?"
    "One resident choice and one reduction carrier."
    "Inert" "The choice remains resident."
    "Triggered" "A nonempty rewrite supplies the exact successor word."
    [``TransformSpaces.triggered_iff, ``TransformSpaces.no_activation_from_structure],
  comparison "priced-matching" "What must a space read preserve?"
    "Insert 1, 2, 3 and remove 1 under two bag implementations."
    "Additive match prices" "Every price agrees at every prefix."
    "First answer" "The log starts with 2; swap-removal starts with 3."
    [``TransformSpaces.prices_forget_first, ``TransformSpaces.map_prices_iff,
      ``TransformSpaces.set_prices_iff, ``TransformSpaces.name_map_is_not_an_overload_index],
  comparison "quoted-demand" "Does quotation settle demand?"
    "Both strategies quote every operand without running it, then discard a tick."
    "Eager" "The result is 7 after one tick."
    "By name" "The result is 7 without the tick."
    [``TransformQuotation.quote_and_value_forget_demand, ``TransformQuotation.admits_quotation,
      ``TransformSpaces.type_extension_withdraws_hold],
  comparison "binder-spelling" "Does inspection see the binder name?"
    "Rename the argument and bound occurrence of a unary function together."
    "Slots" "The lowered binding structure agrees, distinguishing inner and outer uses."
    "Named inspection" "The observed binder tokens differ."
    [``TransformQuotation.names_not_recoverable, ``TransformQuotation.shadowing_distinguishes_outer],
  comparison "provider-allocation" "Which calls share a provider?"
    "Apply a native function to accepted and rejected inference requests."
    "Outside the binder" "The cell is captured: two histories and no mixed pair."
    "At each opening" "Four histories; the fair mixed-pair weight is one half."
    [``TransformSharing.same_judgment, ``TransformSharing.allocation_separates,
      ``TransformSharing.all_rewards_iff, ``TransformSharing.fair_coin_separates,
      ``Mettapedia.GSLT.Scope.WeightedReadout.reuse_iff_point,
      ``Mettapedia.GSLT.Scope.WeightedReadout.coordinate_reuse,
      ``TransformSharing.typed_frontier, ``TransformSharing.resource_paths_do_not_schedule,
      ``NeedCell.publishes_iff, ``NeedCell.force_word, ``NeedCell.two_allocations_are_not_one],
  comparison "judgment-direction" "Is a conversion an executable step?"
    "Reverse a first projection in a calculus without extra root equations."
    "Conversion" "Symmetry gives the reverse conversion."
    "Firing" "The variable cannot fire backwards."
    [``TransformJudgments.pi_sigma, ``TransformJudgments.Identity.j_fires,
      ``TransformJudgments.conversion_not_scheduling, ``TransformJudgments.live_run_preserves,
      ``TransformJudgments.single_conversion_does_not_determine_region,
      ``TransformJudgments.descends_iff, ``TransformJudgments.spatial_forgets_occurrence],
  comparison "named-reference" "Which context supplies a service call?"
    "Publish a new substitution under the same name."
    "Pinned reference" "The existing binding survives publication at a new version."
    "Live reference" "Moving the selector invalidates the retained read, even at equal contents."
    [``TransformLive.pinned_survives, ``TransformLive.live_rebinding_refuses,
      ``TransformLive.equal_content_new_owner, ``TransformLive.inspection_does_not_determine_run],
  comparison "choice-coherence" "Can local observations recover a coherent choice?"
    "Compare the trivial and swapping actions on two ordered alternatives."
    "Ordered labels and sentences" "The same enumeration and all equality sentences agree."
    "Fixed witness" "Only the trivial action admits a global element."
    [``TransformPlural.ordered_answers_forget_global_choice,
      ``TransformPlural.symmetric_prices_detect_allocation,
      ``TransformPlural.sectionwise_scores_miss_epi, ``TransformPlural.truth_forgets_jurisdiction],
  comparison "material-polymorphism" "How large is a collection of type codes?"
    "Apply identity at a carrier and its self-map space."
    "Indexed codes" "Both applications return the given input."
    "All self-maps coded inside the carrier" "Diagonal evaluation escapes any nontrivial decoder."
    [``ZFSetGraphReadout.two_instances, ``ZFSetGraphReadout.no_self_coding],
  comparison "material-transport" "Which paths does a functional graph realize?"
    "Exchange two providers with the same source and destination object."
    "Endpoints" "Identity and exchange have the same endpoints."
    "Graph action" "Transport distinguishes them; the constant graph is not a path."
    [``ZFSetIdentityTransport.graph_J, ``ZFSetIdentityTransport.image,
      ``ProviderMaterial.provider_paths],
  comparison "stream-realization" "Does a member have a program?"
    "Query the zero stream in the language of cons and counting."
    "Membership" "Its graph belongs to the stream set."
    "Realization" "Only streams with an eventual counting tail have programs."
    [``StreamExperiments.member_exact, ``StreamExperiments.member_without_program,
      ``StreamExperiments.two_failures],
  comparison "provider-delivery" "Does the provider correlation table suffice?"
    "Compare eager selection with branch-local sharing at the same revision."
    "Adaptive reply clients" "No permitted experiment distinguishes them."
    "Inspection or metering" "Code differs and the transition words differ."
    [``ProviderMaterial.full_abstraction, ``ProviderMaterial.work_obstruction,
      ``ProviderExperiments.inspection_iff, ``ProviderExperiments.position_vs_value],
  comparison "provider-revision" "What does rejection say about the goal?"
    "Replace the submitted article without changing the question."
    "Pinned" "The first derivation still validates."
    "Live" "The pause is stale and the new submission fails validation."
    [``ProviderReplay.bounded_decisions, ``ProviderReplay.same_question, ``ProviderReplay.sound],
  comparison "residual-selection" "Can a fresh valuation summarize a continuation?"
    "Count successes alone and then under an earlier provider selection."
    "Alone" "The two counts agree."
    "In context" "Only one test succeeds after selecting the first provider."
    [``AdaptiveReuse.Controls.equal_alone, ``AdaptiveReuse.least,
      ``AdaptiveReuse.scalar_iff, ``ProviderMaterial.scalar_test],
  comparison "hidden-commitment" "When was the bit chosen?"
    "Arm a source silently, then observe one bit before it stops."
    "Adaptive single run" "Every linear experiment agrees."
    "Copy the armed state" "Two heads have probability one half versus one quarter."
    [``HiddenCommitment.adaptive, ``HiddenCommitment.duplicate,
      ``ForkExperiments.least, ``ExperimentalTransport.fork_iff],
  comparison "paired-shadows" "How far do two futures share their past?"
    "Observe two fair tapes after a shared prefix."
    "At a fixed cut" "Longer commitments have identical likelihoods."
    "Across cuts" "Agreement probabilities determine the tail mass of commitment depth."
    [``PairedShadows.orbit_iff, ``CommitmentDepth.likelihood_iff, ``CommitmentDepth.ceiling,
      ``CommitmentDepth.reconstruction, ``CommitmentDepth.no_uniform_cut,
      ``CommitmentDepth.Tail.identifiable, ``ShadowPrices.packed_price],
  comparison "persistent-prefix" "Does a free perspective see a single changed bit?"
    "Compare two tapes differing at position zero."
    "Coordinates" "Agreement away from position zero suffices."
    "Successive prefixes" "The difference persists at every positive depth."
    [``PersistentObservations.prefix_exact, ``PersistentObservations.bit_blind],
  comparison "history-witness" "What survives the shortest-agreement statistic?"
    "Compare two constant, matching transcript pairs of different colours."
    "Agreement through a depth" "The proof transfers through the orbit key."
    "A named bit" "Not even its value is determined by the entire likelihood."
    [``FutureExperiments.through_iff, ``PairedShadows.exact_key, ``FutureExperiments.cannot_transport_name,
      ``FutureExperiments.update, ``FutureExperiments.anonymous_iff],
  comparison "reusable-siblings" "What does replacing one branch require?"
    "Change the answer to an action used by an unselected sibling."
    "Selected path" "Retains the focused computation only."
    "Whole experiment" "Sibling predictions must still be valid in the new world."
    [``FocusedExperiments.live_edit, ``FocusedExperiments.stale_sibling,
      ``ResumptionFocus.child_not_whole, ``PredictiveTests.exact],
  comparison "programmable-observer" "How much survives a change of observer?"
    "Install a read operation below binders and normalize on a singleton space."
    "Beta scheduling" "Every completed schedule gives the same residual tree."
    "Numerical answers" "Even the graph on every input can forget the derivation."
    [``ObserverPrograms.Carries.final, ``ObserverPrograms.installation,
      ``ObserverPrograms.residual_preserved, ``ObserverRealizability.answers_forget_records],
  comparison "observer-carriers" "What can finite static questions represent?"
    "Interpret numbered questions as generators of a Boolean algebra."
    "Generated events" "All and only their Boolean combinations are realized."
    "Arbitrary predicates" "Even the full power set of the naturals is too large."
    [``Ultrainfinite.ReportAlgebra.free, ``Ultrainfinite.ReportAlgebra.representation_iff,
      ``Ultrainfinite.ReportAlgebra.no_powerset, ``ObserverRealizability.BooleanReading.generated,
      ``ObserverRealizability.BooleanReading.translate_iff, ``ObserverRealizability.BooleanReading.check_iff],
  comparison "history-completion" "Does a complete suite of finite tests imply all worlds exist?"
    "Compare finite histories padded with zeros with arbitrary streams."
    "Finite distinctions" "Every finite disagreement is witnessed on such histories."
    "Whole streams" "All ones is missing; compactness would close the gap."
    [``Ultrainfinite.ReportAlgebra.faithful_iff, ``Ultrainfinite.ReportAlgebra.finite_histories_suffice,
      ``Ultrainfinite.ReportAlgebra.finite_histories_omit, ``Ultrainfinite.ReportAlgebra.compact_faithful],
  comparison "report-horizon" "What counts as a settled observation?"
    "Look for a light that may never turn on."
    "Persistent approximations" "Open answer fibres admit finite confirmation."
    "Total answers" "Compactness forces a common cutoff; eventual light has none."
    [``Ultrainfinite.Reports.approximates_iff, ``Ultrainfinite.Reports.Approximates.uniform,
      ``Ultrainfinite.Reports.one_light, ``Ultrainfinite.Reports.no_total_eventual_light],
  comparison "observer-uniformity" "Can one program read every second bit?"
    "Address bit 2n with zero, successor, bit reading and a zero test."
    "One program for each n" "Every fixed question is expressible."
    "One program given n" "Only a finite fixed and moving window; a supplied map suffices."
    [``Uniform.per_question, ``Uniform.uniform_iff, ``Uniform.no_double, ``Uniform.supplied_index],
  comparison "pooled-observers" "Does open-ended refinement survive communication?"
    "Two reporters forward one tail unless a flag makes them broadcast opposite constants."
    "Separately" "Every finite report can be refined."
    "Together" "One disagreement isolates an entire pair of reports."
    [``Ultrainfinite.Reports.events_pool, ``Ultrainfinite.Reports.models_iff,
      ``Ultrainfinite.Reports.refinable_pool_iff, ``ObserverRealizability.expressible_iff,
      ``ObserverRealizability.separation_by_pooling],
  comparison "witness-demand" "Does one choice preserve the dependent family?"
    "Expose a public bit but keep an additional witness private."
    "Select" "One locally valid witness per report class suffices."
    "Replay all names" "The whole set of valid names must agree."
    [``ObserverRealizability.witness_iff, ``ObserverRealizability.synth_complete,
      ``ObserverRealizability.retains_iff, ``ObserverRealizability.selectable_not_retained,
      ``ObserverRealizability.inhabited_not_selectable],
  comparison "equivariant-witness" "When does a deterministic choice respect renaming?"
    "Select an orientation of a pair, or transport both legal alternatives."
    "One name" "A finite observation must fix a valid choice under invisible renamings."
    "Whole family" "Even the infinite flip action allows a one-read family response."
    [``ObserverRealizability.symmetric_client_iff, ``Ultrainfinite.EquivariantReports.finite_scale_iff,
      ``Ultrainfinite.EquivariantReports.NamedPair.anonymous,
      ``Ultrainfinite.EquivariantReports.NamedPair.seeded,
      ``Ultrainfinite.EquivariantReports.Flips.obstructed,
      ``Ultrainfinite.EquivariantReports.Flips.family_transports],
  comparison "evidence-ports" "What must another agent communicate?"
    "Establish parity from a direct report or two component reports."
    "Number of reports" "Buy the one direct report."
    "Prices three, one, one" "Buy the two components; either alone is insufficient."
    [``ObserverRealizability.service_iff, ``ObserverRealizability.cheapest_client,
      ``Ultrainfinite.Synthesis.arbitrary_arity, ``Ultrainfinite.Synthesis.Costs.choice_depends_on_price],
  comparison "observer-fusion" "May installation be delayed until after compilation?"
    "Read at a computed address through an observer that ignores its argument."
    "Fixed-world answer" "The two implementations agree on every input."
    "Actual demands" "One read becomes two; the address law is necessary and sufficient."
    [``Uniform.same_answers, ``Uniform.fusion_iff, ``Uniform.shift_demand,
      ``Uniform.one_read_or_two, ``Uniform.ignored_index_changes_demand],
  comparison "intervention" "Does a probe only observe?"
    "Read A, probe B, then read A again. B may disturb A."
    "Fixed inputs" "The higher-order client returns zero everywhere."
    "Live intervention" "Only A-B-A separates at length three. Two B probes cancel."
    [``InteractiveReports.passive_iff, ``InterventionParity.distinguish_iff,
      ``InterventionParity.first_pattern, ``InterventionParity.cancellation,
      ``ObserverPrograms.scientist_steps, ``ObserverPrograms.identifies_after_firings,
      ``ObserverRealizability.no_graph_interpreter],
  comparison "replay-power" "Which representations handle future experiments?"
    "Check the demanded address and script a new reply on every read."
    "All fixed-state answers" "Repeated replies at the same address must agree."
    "All state-passing instruments" "Every different finite tree admits a separating script."
    [``InteractiveReports.script_checks, ``InteractiveReports.shortest,
      ``InteractiveReports.discovery, ``ObserverRealizability.live_record_iff,
      ``ObserverPrograms.live_installation_iff, ``ObserverPrograms.two_different_answers],
  comparison "single-use-language" "Can compatible questions share one Boolean language?"
    "An archive is persistent; reading one specimen coordinate clears the specimen."
    "Reusable" "Exactly the intersection of the coordinate-policy languages."
    "Single run" "Their union; the conjunction of two consumable bits is absent."
    [``ObserverAccess.implementation_iff, ``ObserverAccess.Archive.no_pair,
      ``ObserverPolicies.classification, ``ObserverPolicies.some_language,
      ``ObserverPolicies.every_language, ``ObserverPolicies.no_greatest,
      ``ObserverPolicies.every_policy_models],
  comparison "joint-replies" "Do all the single tests determine what can be returned together?"
    "Recover a three-state input given a complete bank of yes/no questions."
    "One reply" "Every individual predicate is available but the identity is not."
    "Two replies" "The identity is available; in general there is no fixed sufficient arity."
    [``ObserverBundles.finite_bundle_iff, ``ObserverBundles.Budget.exact,
      ``ObserverBundles.Budget.hierarchy, ``ObserverBundles.Budget.three_states,
      ``ObserverBundles.Archive.pairs_iff_joint, ``ObserverRealizability.archive_packet],
  comparison "future-memory" "How much past must a continuing observer remember?"
    "Keep the same history update and vary what future clients may ask."
    "Has a signal occurred?" "One retained bit is both necessary and sufficient."
    "Is the length exactly i?" "No finite memory works for all i without another source."
    [``ObserverBundles.Memory.bits, ``ObserverBundles.Memory.inexhaustible,
      ``ObserverBundles.Memory.one_bit, ``ObserverBundles.Memory.one_necessary,
      ``ObserverBundles.Memory.time_forces_unbounded, ``ObserverRealizability.tests_memory],
  comparison "first-signal" "Is a global selector essential?"
    "Only the specimen coordinate of the first archive signal is exposed."
    "Choose a total address" "No finite selector covers the whole maximal language."
    "Respond on demand" "Each event has a finite stage. One relevant read suffices."
    [``ObserverPolicies.signal_maximal, ``ObserverPolicies.irrelevant_default,
      ``ObserverPolicies.no_total_selector, ``ObserverPolicies.finite_stage,
      ``FirstSignalService.drive_correct, ``FirstSignalService.one_read,
      ``ObserverRealizability.first_signal_exact, ``ObserverRealizability.first_signal_world,
      ``ObserverPrograms.Signal.confirmed, ``ObserverPrograms.Signal.pending,
      ``ObserverPrograms.Signal.lost_without_sharing],
  comparison "feedback-strategy" "Do consistent observer equations prescribe a scheduler?"
    "Swap unequal proposals; otherwise accept the external signal."
    "Equation" "One solution for every signal, and a finite reader for the answer."
    "Synchronous iteration" "Opposite proposals can keep swapping forever."
    [``Ultrainfinite.Feedback.Swap.unique, ``Ultrainfinite.Feedback.Swap.finite_answer,
      ``Ultrainfinite.Feedback.Swap.never_settles, ``ObserverRealizability.universal_iff],
  comparison "observer-community" "Must a client reconstruct the entire hidden valuation?"
    "Two observers hold opposite bits. Which fact can a third observer publish?"
    "Relation" "Disagreement follows at a finite stage."
    "One observer's bit" "No amount of information from this interface fixes it."
    [``ObserverRealizability.public_question_iff, ``Ultrainfinite.Feedback.Contrast.both,
      ``Ultrainfinite.Feedback.Contrast.public_relation, ``Ultrainfinite.Feedback.Contrast.private_bit,
      ``Ultrainfinite.Presentations.Silence.vacuity],
  comparison "public-access" "Is a determined relation necessarily publishable?"
    "Two private bits differ by a predicate of an archive and a consumable specimen."
    "Full information" "The equations determine disagreement, not the private orientation."
    "First signal" "The predicate must lie in the service language, even with unlimited search."
    [``ObserverRealizability.Publication.channel_correct, ``ObserverRealizability.Publication.publish_iff,
      ``ObserverRealizability.Publication.checked, ``ObserverRealizability.Publication.private_choices,
      ``ObserverRealizability.Publication.relation, ``ObserverRealizability.Publication.no_orientation,
      ``ObserverRealizability.Publication.duo_iff, ``ObserverRealizability.Publication.gated_ready,
      ``ObserverRealizability.Publication.ungated_ready, ``ObserverRealizability.Publication.ungated_denied],
  comparison "representative-observer" "Must a reader reconstruct the original world?"
    "Fill in a representative, then ask the submitted question there."
    "Faithful to reports" "Exact for every finite question; failure supplies two witnesses."
    "Arbitrary fill" "Can reject even a question that the reader already answers."
    [``Ultrainfinite.Synthesis.Reconstruction.complete_iff, ``Ultrainfinite.Synthesis.Reconstruction.collision,
      ``Ultrainfinite.Synthesis.Reconstruction.wrong_fill, ``ObserverRealizability.Publication.projection_section,
      ``ObserverRealizability.Publication.reuse, ``ObserverRealizability.Publication.decide_public,
      ``ObserverRealizability.Publication.blocked_pair, ``ObserverRealizability.Publication.table_iff],
  comparison "persistent-distinction" "Can finite windows replace a one-bit memory?"
    "Ask whether any past archive bit was true."
    "A guarded latch" "One retained bit suffices at every tick."
    "One uniform window program" "A signal outside both windows is invisible."
    [``Ultrainfinite.Feedback.Latch.unique, ``Ultrainfinite.Feedback.Latch.persists,
      ``Ultrainfinite.Feedback.Latch.one_bit_needed, ``ObserverRealizability.latch_not_uniform],
  comparison "live-observers" "Which answer survives a change of respondent?"
    "Replace opposition by agreement under the same name."
    "Retained" "The old community still entails disagreement."
    "Fresh" "A new model refutes the old answer at the same external input."
    [``ObserverSpaces.record_iff, ``ObserverSpaces.Example.new_after_miss,
      ``ObserverSpaces.Example.same_value, ``ObserverSpaces.Community.equations,
      ``ObserverSpaces.Community.reuse_live, ``ObserverSpaces.Community.Two.invalidation],
  comparison "expansion-depth" "Can repeated motive expansions be fused?"
    "Pass one term through adapters abstracting different numbers of fresh arguments."
    "Native conversion" "Only the greatest expansion depth is needed."
    "Syntax" "Raw expansion adds three nodes per argument at every stage."
    [``Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeEliminatorSpines.chain_fuses,
      ``Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeEliminatorSpines.expandAt_substitute,
      ``Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeEliminatorSpines.strict_arity,
      ``Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeEliminatorSpines.eight_double_expansions],
  comparison "plan-scheduling" "When can a prepared plan be shared across edits?"
    "Flip a language switch twice, with or without a use in between."
    "One script" "Compare the recorded reads at each actual use."
    "All scripts" "Every permitted edit must preserve the preparation reads."
    [``PlanScheduling.clients_at_uses, ``PlanScheduling.all_scripts,
      ``PlanScheduling.Controls.restored, ``PlanScheduling.Controls.flip_observable,
      ``PlanScheduling.Incremental.serve_exact, ``PlanScheduling.Incremental.attainable,
      ``PlanScheduling.Incremental.optimal, ``PlanScheduling.Controls.break_even],
  comparison "share-plan-not-run" "Can sharing a plan justify sharing its answer?"
    "Keep the language fixed while changing a live input to an effectful client."
    "Reuse a plan" "Both calls can use the same static prefix."
    "Reuse a result" "The second call loses an event and sees the wrong value."
    [``PlanScheduling.Controls.plan_not_invocation, ``Atlas.StrategyRevision.traces_agree_iff,
      ``Mettapedia.Machines.Specialization.PlanCapture.Controls.input_and_later_edit_are_live],
  comparison "when-may-j-forget" "When may an eliminator forget the submitted motive?"
    "Replace a motive variable by the abstraction of its applied family."
    "Open path" "Both submissions typecheck. Exact reconstruction can still fail."
    "Reflexivity" "Both Transform firings produce the same method."
    [``TransformJudgments.Identity.submitted_and_expanded,
      ``TransformJudgments.Identity.after_reflexivity,
      ``TransformJudgments.Identity.specialization_gain,
      ``TransformJudgments.Identity.no_substitution_closed_shortcut,
      ``Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeEliminatorSpines.family_exact_iff,
      ``Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeEliminatorSpines.no_largest_family_fragment],
  comparison "prepared-and-entered" "When is continuing equivalent to starting fresh?"
    "Change a service between matching and proof replay."
    "Still pending" "A new reply may be used for a request that was not reached."
    "Already answered" "A stale refusal remains in the history and forbids fresh reuse."
    [``ServiceResumption.Frontier.finish_reached_iff, ``ServiceResumption.Frontier.earlier,
      ``Mettapedia.Machines.Specialization.PlanCapture.client_iff,
      ``Mettapedia.Machines.Specialization.PlanCapture.Controls.same_answer_stale_history,
      ``ResumingServices.installation_cutoff, ``ResumingServices.resumed_value,
      ``ResumingServices.observation_iff],
  comparison "adaptive-removal" "Can literal edits remove exactly one matching declaration?"
    "Count identities modulo renaming. Remove a spelling and inspect the new count."
    "Fixed script" "Exact for all stores only for singleton spelling classes."
    "Feedback" "One search terminates on every identity store, but no uniform deadline suffices."
    [``AdaptiveRemoval.fixed_iff, ``AdaptiveRemoval.adaptive_iff, ``AdaptiveRemoval.survives,
      ``AdaptiveRemoval.no_uniform_bound, ``AdaptiveRemoval.first_hit,
      ``AdaptiveRemoval.pointwise, ``AdaptiveRemoval.one_more],
  comparison "one-explaining-store" "Can one fixed theory explain a resumed observation?"
    "Count a declaration modulo renaming, remove a spelling, then quote the store."
    "Unrestricted service" "Different questions can be answered independently."
    "Declaration store" "Counts and quotations must describe a common bag of declarations."
    [``ServiceResumption.Frontier.some_service_iff, ``LiveDeclarations.explained_by_store_iff,
      ``LiveDeclarations.single_store, ``LiveDeclarations.literal_cut,
      ``LiveDeclarations.restrict_least, ``LiveDeclarations.bounded_iff,
      ``LiveDeclarations.Capacity.obstruction],
  comparison "choice-boundary" "Does a strict binding settle the provider choice?"
    "Pass a suspended selection, or select a provider and suspend that one."
    "Suspend first" "Two uses can still select different providers."
    "Select first" "Strict binding shares the choice, even with no later demand."
    [``Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeed.Strategies.byValue_typed_iff,
      ``ProviderBoxing.strict_raw_fault, ``ProviderBoxing.classify, ``ProviderBoxing.timed_iff],
  comparison "strategy-iteration" "Can a demand policy be applied to another policy?"
    "Run two sessions using a strategy that itself chooses between sharing and resampling."
    "Share strategy" "Twenty histories, with independent choices of provider across sessions."
    "Renew strategy" "Thirty-six histories, including one shared and one resampled session."
    [``StrategyAsProducer.programs_typed, ``StrategyAsProducer.kept, ``StrategyAsProducer.renewed,
      ``StrategyAsProducer.different_providers, ``StrategyAsProducer.mixed, ``StrategyAsProducer.sizes],
  comparison "selector-pairs" "What connects a surface dispatcher and a first-class policy?"
    "Observe pairs under one sharing call, one fresh call and a choice between them."
    "Pair bag" "The two presentations agree, counting each diagonal twice in the combined case."
    "Provider replies" "The same choices can instead appear only in calls while all returned data agree."
    [``ProviderSurface.shared_surface, ``ProviderSurface.fresh_surface, ``ProviderSurface.six_surface,
      ``ProviderSurface.live_surface, ``ProviderSurface.restart_iff, ``ProviderSurface.provider_projection],
  comparison "authority-history" "Can two local approvals be issued by one snapshot?"
    "Request the same proof at two distinct scopes."
    "Each at its own scope" "Both calls can succeed."
    "Single scope" "At most one matches. Repeated fixed requests need only one scope bit."
    [``ProviderJurisdiction.one_snapshot_iff, ``ProviderJurisdiction.separate_success,
      ``ProviderInformation.program_iff, ``ProviderInformation.two_snapshot,
      ``ProviderInformation.two_live, ``ProviderInformation.repeated_budget],
  comparison "hidden-reply" "Can an unprinted reply be forgotten?"
    "Discard the first result and display only the reply to a later open request."
    "Arbitrary reader" "A free occurrence can expose the whole first result."
    "Fixed checker" "All reply packets submitted as candidates fail the same format check."
    [``ProviderMemory.future_iff, ``ProviderMemory.closed_forgets, ``ProviderMemory.under_binder,
      ``ProviderJurisdiction.checker_forgets, ``ProviderJurisdiction.another_service_separates],
  comparison "read-epochs" "How far can an implementation move a read?"
    "Run the same adaptive request program under two clocks."
    "Arbitrary addressing" "An earlier comparison can justify a different source."
    "Chronological sampling" "Each reachable read must see the same allowed edit boundaries."
    [``Mettapedia.Machines.ReadOnlyQuery.Retiming.preserves_iff,
      ``Mettapedia.Machines.ReadOnlyQuery.Retiming.Controls.comparison_licenses_reuse,
      ``Mettapedia.Machines.ReadOnlyQuery.Retiming.Controls.no_comparison,
      ``Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedMachine.Queries.move_iff,
      ``StrategyReadTimes.alignment_iff, ``StrategyReadTimes.clock_visible],
  comparison "service-probes" "Do ten calls require ten external lookups?"
    "Prepare the two-request provider program and resume under a different service."
    "Logical calls" "Four earlier and six later reads survive with their original multiplicity."
    "Versioned table" "Two probes suffice and are optimal without further information."
    [``ProviderSpecialization.prefix_exact, ``ProviderSpecialization.residual_exact,
      ``ProviderSpecialization.prepared_iff, ``ProviderSpecialization.fresh_iff,
      ``ProviderSpecialization.shared_correct, ``ProviderSpecialization.two_probes,
      ``ProviderSpecialization.probes_lower_bound, ``ProviderSpecialization.one_probe_unsound],
  comparison "article-review" "Does a returned path authorize an article?"
    "Choose sharing or resampling, suspend with a receipt, then check it under the current authority."
    "Identity" "The dependent path can survive even when the current decision is negative."
    "Approval" "Both checkers must admit this article in matching scopes."
    [``ProviderReview.typed_in_extension, ``ProviderReview.review_exact, ``ProviderReview.inhabited,
      ``ProviderReview.any_accepted_iff, ``ProviderReview.authorised_iff,
      ``ProviderReview.scope_necessary, ``ReviewTransport.learned_judgment],
  comparison "conservative-vocabulary" "Will an old proof replay after adding a constructor?"
    "Use a bare name in a fact, then declare it to be a unary constructor."
    "Derivability" "The original proof still derives the old goal."
    "Executable article" "The payload can fail the new structural check; exposed names determine future acceptance in the example calculus."
    [``ReviewTransport.keep_iff, ``ReviewTransport.unrelated_edit, ``ReviewTransport.name_claimed,
      ``CertifiedReview.future_truth_iff, ``CertifiedReview.two_edits],
  comparison "scoped-primitive" "Can state alone add an authority-sensitive proof check?"
    "Keep term code and environment fixed, change the scope and inspect only returned terms."
    "Original primitives" "No encoding of the authority solely in state can change this observation."
    "Extended operations" "An independent check on another component of the state preserves old typing and old runs."
    [``ReviewImplementation.no_state_only, ``ReviewImplementation.joined_qualified,
      ``ReviewImplementation.old_typing, ``ReviewImplementation.old_runs,
      ``ReviewImplementation.six_reviews, ``ReviewImplementation.choose_typed,
      ``ReviewImplementation.one_approved],
  comparison "substitution-record" "Is the present result enough to interpret an open program?"
    "Pass a variable and a malformed reply to the same proof checker, then substitute a valid receipt."
    "At present" "Both fail to decode, so no function of the current readings distinguishes them."
    "After substitution" "The reachable family of future readings is the least sufficient natural representation."
    [``ReviewPresheaf.now_equal, ``ReviewPresheaf.records_differ, ``ReviewPresheaf.no_present_recovery,
      ``Mettapedia.CategoryTheory.ObservationPresheaf.least,
      ``Mettapedia.CategoryTheory.ObservationPresheaf.descent_iff],
  comparison "conversion-action" "May a change of language quotient substitutions by conversion?"
    "Supply a receipt literally or by projecting it from a well-typed dependent pair."
    "Full raw observation" "Returning a variable forces a faithful action on substitutions; raw decoding even distinguishes these two closed forms."
    "Certified review" "A finite conversion witness recovers a unique literal and the completed branch decision."
    [``Mettapedia.CategoryTheory.ObservationPresheaf.coarsest,
      ``Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedComputation.Admitted.faithful,
      ``ReviewPresheaf.quotient_identifies, ``ReviewPresheaf.no_quotient_semantics,
      ``CertifiedReview.put_iff, ``CertifiedReview.projecting_certificate, ``CertifiedReview.branch_iff],
  comparison "backed-approval" "Do all the literal tests determine acceptance of open code?"
    "Offer the internal argument-list terminator as a complete reply."
    "Every readable completion passes" "This condition holds vacuously for a typed term with no readable completion."
    "A reply is required" "Only the least extension agrees on literals and requires a representative behind each approval."
    [``Mettapedia.GSLT.Topos.PredicateExtension.interval, ``CertifiedReview.ambiguous,
      ``CertifiedReview.vacuity, ``CertifiedReview.unique_with_reply, ``CertifiedReview.open_question,
      ``CertifiedReview.wrong_scope],
  comparison "interpretation-transport" "Which rule squares must commute for article interpretation?"
    "Map derivations to meanings recursively, retaining the ordered evidence for every premise."
    "All inputs" "Agreement on impossible premise tuples is not necessary."
    "Realized inputs" "Commutation on reachable tuples is necessary and sufficient for all derivations."
    [``Mettapedia.GSLT.LanguageDef.InferenceProofRelevantSemanticExtension.interpretation_unique,
      ``Mettapedia.GSLT.LanguageDef.InferenceProofRelevantSemanticExtension.preserves_iff,
      ``Mettapedia.GSLT.LanguageDef.InferenceProofRelevantSemanticExtension.Controls.path_inhabited,
      ``Mettapedia.GSLT.LanguageDef.InferenceProofRelevantSemanticExtension.Controls.unrealised_separates],
  comparison "support-versus-bag" "Can equal support license dropping a demand policy?"
    "Use the same value several times in a finite bag and ask twice."
    "Support" "At most one distinct value hides the difference."
    "Multiplicity" "Even two equal occurrences separate the diagonal and the square."
    [``SurfaceDemand.shared, ``SurfaceDemand.fresh, ``SurfaceDemand.same_support,
      ``SurfaceDemand.exact_bag, ``SurfaceDemand.duplicate, ``SurfaceDemand.empty],
  comparison "forked-effects" "How many writes did a branching search perform?"
    "Write once, enter two identical alternatives, then write once in each."
    "Sum of leaf histories" "Four entries for three events. Copying an active identifier instead can hide a write."
    "Receipt identity" "Three events. Resumption counts each once if forks split future identifiers."
    [``Mettapedia.GSLT.Distinction.FrontierOccurrences.Ledger.no_replay,
      ``Mettapedia.Machines.BranchLocalNeed.EffectOccurrences.resumed,
      ``Mettapedia.Machines.BranchLocalNeed.EffectOccurrences.Controls.fork_counts,
      ``Mettapedia.Machines.BranchLocalNeed.EffectOccurrences.Controls.copied],
  comparison "two-demands" "When does renewing a producer agree with sharing it?"
    "Pass one policy to the same two-demand client on a private producer with n returns and c emissions."
    "Renew" "The square of the ordered answers and c + n*c events."
    "Share" "The diagonal and c events. At this observation the two coincide exactly for n=1 and c=0."
    [``Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedMachine.Settlement.Produces.by_name,
      ``Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedMachine.Settlement.Produces.by_need,
      ``Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedMachine.Settlement.Produces.by_value,
      ``Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedMachine.Settlement.Produces.coincide_iff,
      ``SurfaceMachineDemand.writes, ``IndexedDemand.covers],
  comparison "empty-choice" "Can a typed return account for an empty answer after an effect?"
    "Write one row and choose from an empty bag."
    "One row per returned term" "No finite private producer can give the empty result by that readout."
    "Collect valid pairs" "A typed end marker leaves one terminal state but no answers. The write survives."
    [``IndexedDemand.empty, ``IndexedDemand.cannot_drop, ``IndexedDemand.compile_typed,
      ``IndexedDemand.all_bags, ``IndexedDemand.raw_empty],
  comparison "choice-or-binding" "Do diagonal and product answers force an evaluator switch?"
    "Bind the submitted bag once or twice and pair the results."
    "Fixed two-use shape" "No one fixed mode of the three provides both observations."
    "Two strict programs" "Both are available by changing where the binding is made."
    [``Atlas.StrategyNecessity.shape_needs_two_strategies,
      ``Atlas.StrategyNecessity.offDiagonal_not_product, ``Atlas.StrategyNecessity.drawsProduct_iff,
      ``Atlas.StrategyNecessity.fixed_strict_meets_both, ``SurfaceMachineDemand.nested],
  comparison "receipt-alphabet" "Can the machine reconstruct an effect from the returned value alone?"
    "Keep native replies independent of state; replay each operation by its optional label."
    "Answer only" "Erasing or merging any of the three native actions loses state or intent."
    "Labelled replay" "Distinct non-silent labels suffice, for every open term and every initial state."
    [``NativeActionExecution.minimal_labels, ``NativeActionExecution.handler_exact],
  comparison "authority-mount" "Can labels repair a reply frozen before a review?"
    "Submit the same accepted review at two different revisions."
    "Frozen answer service" "No expansion of the action alphabet repairs the change of reply."
    "Install the authority" "For each fixed revision the installed service realizes every scoped computation."
    [``NativeActionExecution.by_authority, ``NativeActionExecution.no_fixed_service],
  comparison "typed-policy" "Does having the same dependent type settle sharing?"
    "Pass one open computation producing an element with its reflexivity proof to a two-demand client."
    "Type and meaning" "All policies preserve admission and each output has a unique quotient interpretation."
    "Receipt and occurrence" "Four actions for sharing; twelve for renewal, not sixteen as copied histories suggest."
    [``NativeDemandExecution.target_admitted, ``NativeDemandExecution.full,
      ``NativeDemandExecution.meaning, ``NativeDemandExecution.equal_input,
      ``NativeDemandExecution.charged, ``NativeDemandExecution.inherited_operations],
  comparison "result-graphs" "When does an occurrence graph determine a program?"
    "Observe the common type and each ordered answer at every substitution."
    "Canonical returning choices" "Exactly one such program for every legal graph."
    "All scoped programs" "Two calls can have the same graph but opposite state changes."
    [``NativeResultTrinity.representable_iff, ``NativeResultTrinity.canonical_iff, ``NativeResultTrinity.lost],
  comparison "select-program" "Does pointwise representability give a substitution-respecting decoder?"
    "Identify the typed replies and their annotations up to conversion."
    "One context" "Every attained graph still has a canonical program representing it."
    "All substitutions" "No choice of raw lists or programs representing these graphs is natural."
    [``NativeResultConversion.pointwise, ``NativeResultConversion.no_section,
      ``NativeResultConversion.no_program_selection, ``NativeResultConversion.no_raw_naturality],
  comparison "repair-port" "Which substitutions can a variable-or-literal interface accept?"
    "Substitute a projection that reduces to a literal into a wire-data port."
    "Raw substitution" "No longer in the interface."
    "Semantic repair" "A finite reduction witness realizes the unique representative. A wrong witness fails."
    [``NativeDataRepresentatives.strict_iff, ``NativeDataRepresentatives.allowed_iff,
      ``NativeDataRepresentatives.projection_not_strict, ``NativeDataRepresentatives.projection_repaired,
      ``NativeDataRepresentatives.execute_iff, ``NativeDataRepresentatives.wrong_certificate],
  comparison "iteration-resolution" "How much of a repetition count can a program use?"
    "Observe only the last state after iterating an arbitrary finite endomap."
    "At most four states" "Fifteen keys suffice and are necessary. One million iterations can be shortened to four."
    "One more state" "Three and fifteen first separate on a five-state counter. No positive bound is final."
    [``Mettapedia.Computability.FiniteIteration.capacity, ``Mettapedia.Computability.FiniteIteration.tight, ``Mettapedia.Computability.FiniteIteration.four_states, ``Mettapedia.Computability.FiniteIteration.split_at_next,
      ``Mettapedia.Computability.FiniteIteration.minimal_experiment, ``Mettapedia.Computability.FiniteIteration.hidden_then_distinct],
  comparison "finite-completion" "Does agreement with a program on every finite panel give a single program?"
    "Every counter saturates; every clock reads zero."
    "Finite tests" "All finite panels are jointly realizable and transport along pointed machine maps."
    "One closed term" "No such term: a finite length leaves some counter unsaturated."
    [``Mettapedia.Computability.FiniteIteration.uniform_iff, ``Mettapedia.Computability.FiniteIteration.finite_panels_without_length, ``Iteration.definable_iff,
      ``Iteration.coherent_not_definable, ``Iteration.finite_relations_insufficient],
  comparison "material-iterator" "Which families of set-theoretic graphs are higher-order iterators?"
    "Give a graph from endomorphisms to endomorphisms for each material carrier."
    "Membership" "A well-typed graph at a two-element carrier may have no program."
    "Transport" "Preservation of all intertwining maps characterizes closed iterators. Finite tests alone fall short."
    [``MaterialIteration.graph_member, ``MaterialIteration.admitted_not_programmed,
      ``MaterialIteration.transportable_iff, ``MaterialIteration.extend_iff, ``MaterialIteration.finite_only],
  comparison "recover-operand" "Can two demands reconstruct an unknown producer?"
    "Observe all pairs of a scoped operand, with multiplicity but without order."
    "Known mode" "A successful surface–machine comparison requires the exact input bag."
    "Hidden mode" "Four identical occurrences shared agree with two renewed. A single size bit suffices."
    [``ScopedDemand.comparison, ``ScopedDemand.table_iff, ``ScopedDemand.hidden_policy,
      ``DemandIdentification.overlap, ``ScopedDemand.cross_bit],
  comparison "price-of-a-bit" "Does sending one bit require only finite-state access?"
    "A unary monitor sees one token per source occurrence before an unknown policy is chosen."
    "Length supplied" "Repeated integer square roots and parity distinguish n from n² above one."
    "One-pass monitor" "No fixed number of states suffices unboundedly. At size cap 784 exactly 30 suffice."
    [``DemandIdentification.flip, ``DemandIdentification.one_bit,
      ``ScopedDemand.unbounded, ``ScopedDemand.cross_cost,
      ``Mettapedia.Computability.SquareExperiments.odd_orbit, ``DemandIdentification.finite_example],
  comparison "schedule-history" "When may distinct parts of a frontier advance independently?"
    "Advance two disjoint stable selections for a finite block of turns."
    "Frontier and receipt bag" "Swapping the blocks preserves both."
    "Chronology" "Two jobs finish with opposite orders of receipt issuance."
    [``Mettapedia.GSLT.Distinction.FrontierOccurrences.Ledger.independent,
      ``Mettapedia.GSLT.Distinction.FrontierOccurrences.Ledger.TwoJobs.ordered_history],
  comparison "mixed-commitment" "When does an empty answer stream justify forgetting the past?"
    "One cell has committed; its sibling is suspended. Neither client has returned."
    "Finished answers only" "All cuts look the same and may resume differently."
    "Live frontier" "Old and new pairs both survive. Restarting or freezing all agrees only if replies coincide."
    [``RevisedDemand.reached, ``RevisedDemand.cannot_save_answers, ``RevisedDemand.live,
      ``RevisedDemand.sufficient_iff, ``RevisedDemand.charged_twice, ``RevisedDemand.all_or_none],
  comparison "live-arity" "Can an edit change how many answers an unfinished computation produces?"
    "The second call now binds two variables. Duplicate an occurrence in the first input."
    "Total native answer" "With one observation per machine occurrence no fixed frontier can cover both edits."
    "Resolve to code" "Nested choices run at the exposed call, keeping the previous reply and the two selection receipts."
    [``Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedOpaqueAnswers.insensitive, ``Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedOpaqueAnswers.fault_changes_shape,
      ``LiveArity.no_answer_only, ``LiveArity.Nested.width, ``LiveArity.Nested.direct,
      ``LiveArity.Nested.revised],
  comparison "lambda-detours" "May extra native eliminators identify two pure terms?"
    "Compare open arrow terms inside the native list, identity, indexed relator and opaque declaration theory."
    "A conversion path" "It may pass through a term with a foreign constant."
    "Conversion of endpoints" "Exactly beta-conversion on the embedded simple fragment, by forward projection."
    [``Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeLambdaConservativity.extension_iff,
      ``Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeLambdaConservativity.path_can_leave,
      ``NativeSimpleFragment.classes_iff, ``NativeSimpleFragment.natural],
  comparison "iterator-fibre" "What must supplement a family of material function graphs?"
    "Recover a native reading at the closed simple iterator type."
    "All carriers" "The short identity and the long numeral one agree; no other distinct readings agree."
    "An extra observation" "Exactly the reports separating those two recover every native reading."
    [``IterationNormalForms.canonical, ``NativeIteration.fibre, ``NativeIteration.sufficient_iff,
      ``NativeIteration.one_bit],
  comparison "higher-order-tests" "Can a higher-order consumer make a finer distinction?"
    "Fix a bound on the base carrier only. Permit arbitrary simple function spaces, parameters and reuse."
    "A transition and a seed" "The final state distinguishes exactly the bounded iteration keys."
    "All pure contexts" "No finer discrimination at this bound. A five-state base can separate a million from four."
    [``NativeIteration.ground_iff, ``NativeIteration.lower_bound, ``NativeIteration.four_states_suffice,
      ``NativeTransformIteration.contextual_iff],
  comparison "iteration-execution" "Is publication of an iterator already its execution?"
    "Apply a closed iterator to a free step and seed and follow the resident occurrence."
    "Before reduction" "The spine reader refuses the unreduced application."
    "Every finished schedule" "The residual spine realizes the material family and each pause preserves meaning."
    [``NativeTransformIteration.not_a_probe, ``NativeTransformIteration.terminates,
      ``NativeTransformIteration.prefix_result, ``NativeTransformIteration.realized_iff,
      ``NativeTransformIteration.operational_four],
  comparison "iteration-perspectives" "Do finite tests reconstruct the underlying perspective?"
    "Probe repetition counts through their action on finite pointed machines."
    "An unsaturated counter" "It identifies the exact ordinary count and the principal perspective."
    "Saturation on all counters" "Every coherent phase is compatible with both values of the hidden-producer bit."
    [``Mettapedia.Computability.FiniteIteration.Perspectives.ordinary_iff, ``Mettapedia.Computability.FiniteIteration.Perspectives.image,
      ``IterationPerspectives.joint_iff, ``IterationPerspectives.programs, ``IterationPerspectives.distinct],
  comparison "updating-resolution" "When does an operation act on the completion?"
    "Reduce a count by one before testing its effect on a machine."
    "Same budget" "Some pair collides before the edit but separates afterwards at every nontrivial resolution."
    "Reserve one more state" "This always suffices. Recodings descend exactly by uniform finite refinability."
    [``Mettapedia.Computability.FiniteIteration.Perspectives.recode_iff, ``Mettapedia.Computability.FiniteIteration.Perspectives.pred_sharp,
      ``Mettapedia.Computability.FiniteIteration.Perspectives.predecessor, ``Mettapedia.Computability.FiniteIteration.Perspectives.finite_machine_iff],
  comparison "report-maintenance" "Does a one-bit report imply a one-bit store?"
    "Disambiguate a producer under a hidden policy, now or after any permitted updates."
    "Single call" "One size bit suffices."
    "Insert and select by name" "Exact updating forces the entire multiset, but not insertion order."
    [``ScopedDemand.cross_bit, ``DemandIdentification.dynamic_card,
      ``DemandIdentification.count_forced, ``DemandMemory.named],
  comparison "insertion-memories" "Which binary side memories are minimal?"
    "Keep the ability to reconstruct a two-value input after insertions."
    "Report fixed" "The square-root bit and future insertions determine exactly total size."
    "Task fixed" "Uniform-only, priority or nonzero signed weights. Infinitely many incomparable kernels occur."
    [``DemandIdentification.dynamic_least, ``DemandIdentification.no_common_coarsening,
      ``DemandIdentification.Binary.minimal_iff, ``DemandIdentification.Binary.Symmetry.ratio_iff,
      ``DemandIdentification.Binary.Symmetry.infinitely_many],
  comparison "symmetry-minima" "What work does renaming force the store to do?"
    "Require all permutations of the observable answer values to act on an updatable memory."
    "Transport" "Uniform-only and total size are minimal; finite alphabets also admit all count differences."
    "Strict invariance" "Even two singletons must agree: only the size kernel works."
    [``DemandIdentification.Exchangeable.finite_iff, ``DemandIdentification.Exchangeable.infinite_iff,
      ``DemandIdentification.Exchangeable.three_labels, ``DemandIdentification.Binary.Symmetry.anonymous_iff,
      ``DemandMemory.minimal],
  comparison "recursive-demand" "Does hiding the mode always require a side report?"
    "Run the countdown operand, using the result twice, and compare complete pair bags."
    "Arbitrary sources" "Two or four identical inputs can collide across modes."
    "Countdown family" "The bag determines the argument, and above one separates renewal from sharing."
    [``ScopedDemand.hidden_policy, ``DemandMemory.typed, ``DemandMemory.identification,
      ``DemandMemory.control],
  comparison "specializing-identity" "When does the motive of a submitted J stop mattering?"
    "Compare a submitted motive with its double expansion, after a typed substitution."
    "Native classes" "They coincide precisely for a recoverable motive or the reflexivity case."
    "Quotation and bags" "The syntax always differs; copying gives two occurrences and renewal four."
    [``Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeIdentitySpecialization.exact_iff,
      ``DependentMotiveDemand.the_two_cases, ``DependentMotiveDemand.loop_specializes,
      ``DependentMotiveDemand.quote_distinct, ``DependentMotiveDemand.separates_bag],
  comparison "joint-review" "Where should a resumed review share?"
    "One open J, two articles, pause at round 34 and revise the reviewing authority."
    "Same decision" "Reusing the entire result is exact for support iff neither verdict changed."
    "Same selection" "Reread the selection or renew it: at reflexivity the safe pair reverses after revocation."
    [``ScopedMotiveReview.typed, ``ScopedMotiveReview.exact_replay, ``ScopedMotiveReview.meaning,
      ``ScopedMotiveReview.no_replay, ``MotiveReviewObservers.revalidation,
      ``MotiveReviewObservers.policies, ``MotiveReviewObservers.reversed,
      ``MotiveReviewObservers.three_distinct],
  comparison "choice-key" "What must be remembered before selecting an intervention?"
    "Resample inside a recorded class of alternatives, observing support only."
    "One edit" "Three occupied corners of a square need not admit a coarsest memory."
    "Several edits" "One key must cover each occurrence in every table. Restoration can force a bit."
    [``CorrelationMemory.cover_iff, ``CorrelationMemory.corners_iff,
      ``CorrelationMemory.Controls.no_coarsest, ``MotiveReviewObservers.sufficient_iff,
      ``MotiveReviewObservers.must_retain, ``MotiveReviewObservers.loss_on_restore],
  comparison "late-review" "Must a demand strategy be fixed before the first review?"
    "Open the reached second binder after 19 rounds and install one of three different continuations."
    "Early" "A higher-order policy on the whole expression determines the ordered results and action words."
    "Late" "The one stopped prefix supports all three with those same observations and charges."
    [``LateMotiveStrategy.found, ``LateMotiveStrategy.captured, ``LateMotiveStrategy.installed_typed,
      ``LateMotiveStrategy.same_worlds, ``LateMotiveStrategy.distinct, ``LateMotiveStrategy.late],
  comparison "review-certificate" "Is permission to change strategies stable?"
    "Check the actual proposed replacement against revisit on the class-and-verdict support."
    "Substitution" "A transported success remains a success; an open failure can be repaired."
    "Scope edit" "Restoring the original authority can invalidate a previously authorized change."
    [``ReviewPolicyCheck.exact_iff, ``ReviewPolicyCheck.preserves, ``ReviewPolicyCheck.reindex,
      ``ReviewPolicyCheck.repair, ``ReviewPolicyCheck.invalidated, ``ReviewPolicyCheck.no_shortcut],
  comparison "material-path-range" "What does a judgement of J require from its motive codes?"
    "Vary the path fibre and the values permitted as motives on one material frame."
    "Raw" "A second based point precludes a full operator if codes distinguish empty from inhabited."
    "Restricted" "The largest domain for existence and the smaller domain for uniqueness are explicit."
    [``Mettapedia.TypeTheory.Models.MaterialPathInduction.Frame.full_iff,
      ``Mettapedia.TypeTheory.Models.MaterialPathInduction.Frame.full_unique_iff,
      ``Mettapedia.TypeTheory.Models.MaterialPathInduction.Frame.greatest,
      ``Mettapedia.TypeTheory.Models.MaterialPathInduction.Frame.greatest_unique,
      ``Mettapedia.TypeTheory.Models.MaterialPathInduction.Controls.changes],
  comparison "local-j" "Is a whole enclosing universe needed for this particular J declaration?"
    "Evaluate two checked open motive presentations on the actual local telescope."
    "Local graphs" "Two sets of codes suffice to type the unique beta operation and to replay the results."
    "Larger tower" "Where the enclosing tower is available, the declared eliminators literally agree."
    [``Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.ZFSetLocalIdentity.characterization,
      ``Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.ZFSetLocalIdentity.tower,
      ``Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.ZFSetOpenMotiveReplay.interpreted,
      ``Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.ZFSetOpenMotiveReplay.not_interchangeable],
  comparison "material-reachability" "Which members can the actual open review program return?"
    "Check the output itself, replay its material interpretation and compare all members."
    "Membership" "Every completed branch has both a native judgment and a member in its displayed set."
    "Reachability" "With separated decisions, coverage needs a unique method, exact data and all four verdict pairs."
    [``MaterialMotiveReview.replay, ``MaterialReviewReplay.every_output,
      ``MaterialReviewDefinability.exact_iff, ``MaterialReviewDefinability.Controls.complete,
      ``MaterialReviewDefinability.Controls.misses_methods, ``MaterialReviewDefinability.Controls.misses_after_edit],
  comparison "reversible-identity" "When does an eliminator recover every change of fibre?"
    "Compare material induction with the groupoid action on one fixed family of based points."
    "Operation fixed" "Each map out of reflexivity must be bijective; the comparison then exists uniquely."
    "Types alone" "Equal sizes permit transport but a second route can carry a nontrivial exchange."
    [``Mettapedia.TypeTheory.Models.MaterialPathInduction.Frame.explains_iff, ``Mettapedia.TypeTheory.Models.MaterialPathInduction.Frame.correspondence, ``Mettapedia.TypeTheory.Models.MaterialPathInduction.Frame.reversible_full_iff,
      ``Mettapedia.TypeTheory.Models.MaterialPathInduction.Frame.unique_reversible_iff, ``Mettapedia.TypeTheory.Models.MaterialPathInduction.Frame.reversible_full_unique_iff,
      ``Mettapedia.TypeTheory.Models.MaterialPathInduction.Frame.Controls.only_one, ``Mettapedia.TypeTheory.Models.MaterialPathInduction.Frame.Controls.no_inverse, ``Mettapedia.TypeTheory.Models.MaterialPathInduction.Frame.Controls.distinct_reversible],
  comparison "cut-restart" "May an investigation start over after a change of space?"
    "Read once, pause before a second query and change the visible rows."
    "Continue" "The old rows pair with the new ones, with multiplicity."
    "Restart" "The new rows pair with themselves; equivalent iff they agree as bags or are empty."
    [``LiveReadHandoff.continued, ``LiveReadHandoff.restart_iff, ``LiveReadHandoff.support_eq,
      ``LiveReadHandoff.same_size, ``LiveReadHandoff.duplicate, ``LiveSelectorComparison.resumed_vs_fresh],
  comparison "live-selector" "Does a second invocation sample the initial population?"
    "Through the selector, read the current space or first add an occurrence of A."
    "Read only" "Share and Value give the diagonal and Fresh the product at the read-only world."
    "Write then read" "Invoking again encounters the first write. One initial result need not mean one pair."
    [``LiveSelectorComparison.compared, ``LiveSelectorComparison.reuse_iff,
      ``LiveSelectorComparison.agrees_with_expansion, ``LiveSelectorComparison.dynamic,
      ``LiveSelectorComparison.count_exact, ``Atlas.SelectorWriteHistory.selector_write_strategies,
      ``Atlas.SelectorWriteHistory.name_write_not_marginals],
  comparison "live-proof-bit" "Does every material valuation determine which policies agree?"
    "Replay the submitted terms after substituting the expanded motive for a variable."
    "Material" "All local valuations agree, including at the supplied two-lambda substitution."
    "Native" "One semantic bit decides all policy comparisons and is not recoverable from those valuations."
    [``MaterialReviewSubstitution.reached, ``MaterialReviewSubstitution.Controls.pull_expansion,
      ``ReviewPolicySieve.bit_exact, ``ReviewPolicySieve.not_from_material, ``ReviewPolicySieve.different_bits],
  comparison "pending-paths" "Can one decision bit survive every future substitution?"
    "Pool the supports of a subset of n open identity-loop requests. Do not output the task labels."
    "Now" "Every nonempty subset forbids independently renewing the choice."
    "Later" "The exact lower bound is two to the n states; the subset itself suffices."
    [``ReviewPolicySieve.contextual, ``ReviewPolicySieve.coarsest,
      ``OpenPathMemory.exact_pool, ``OpenPathMemory.minimum, ``OpenPathMemory.sharp,
      ``OpenPathMemory.initially, ``OpenPathMemory.two_hidden],
  comparison "grouped-paths" "Can grouped resolution compress a batch of open decisions?"
    "Edit a named subset, then resolve each group together and compare pooled answer supports."
    "Permanent request" "A group with a permanent request masks its removable siblings."
    "Only removable" "Every subset matters; one extra state accounts for a possible permanent member."
    [``OpenPathWithdrawal.summary_iff, ``OpenPathWithdrawal.compression_eq,
      ``OpenPathWithdrawal.lower_bound, ``OpenPathWithdrawal.attained, ``OpenPathWithdrawal.full_cost],
  comparison "late-privilege" "When does an old theory summary survive new withdrawal rights?"
    "Grant cancellation of a previously permanent sentence, or split an observed group."
    "Transferable" "All previously masked distinctions remain masked."
    "Reconstruct" "Either a newly reachable name or a split can reveal a hidden request."
    [``Mettapedia.Logic.TheoryModel.Withdrawal.grant_iff,
      ``Mettapedia.Logic.TheoryModel.Withdrawal.Controls.grant_fails, ``OpenPathWithdrawal.changes_iff,
      ``OpenPathWithdrawal.no_late_release, ``OpenPathWithdrawal.no_late_split],
  comparison "function-menu" "Does a data-selected mode agree with choosing a strategy function?"
    "Query a live menu before using the same fixed operand twice, allowing repeated modes."
    "Source" "Each returned mode produces a selector call that no longer reads its mode row."
    "Target" "The selected function captures its environment and consumes the caller's two thunks."
    [``Atlas.SelectorLiveMode.modeRead_reaches_control, ``Atlas.SelectorLiveMode.modeRead_edit,
      ``ProgrammedDemand.typed, ``ProgrammedDemand.same_program, ``ProgrammedDemand.repeated],
  comparison "learn-menu" "What can a single bag of answer pairs identify?"
    "Hide both the producer and multiplicities of Share and Fresh; give the total menu size."
    "Diverse" "Two different labels suffice to recover the operand and both mode counts."
    "Ambiguity" "Uniform data or missing menu size can prevent identification."
    [``PolicyMixture.reconstruction, ``PolicyMixture.equal_menu, ``MenuIdentification.crossing,
      ``MenuIdentification.blind_size, ``MenuIdentification.scaled,
      ``PolicyMixture.Decoding.certify_iff, ``PolicyMixture.Decoding.recovers],
  comparison "collaborative-withdrawal" "Do separate tests predict every collaborative edit?"
    "Pool the observations of a common batch, then let different readers edit that batch."
    "Separate" "A request can be redundant for each reader for different reasons."
    "Together" "One reader can withdraw what prevented another reader from distinguishing the inputs."
    [``OpenPathCommunity.memory, ``OpenPathCommunity.supports_iff, ``OpenPathCommunity.cooperation_iff,
      ``OpenPathCommunity.Examples.apart, ``OpenPathCommunity.Examples.cooperate],
  comparison "pooled-rights" "May a finite collaboration use the entire union of withdrawal rights?"
    "Observers have their own models of a common theory. A finite history names finitely many readers."
    "Finite cover" "Joint tests are exactly tests with the combined rights."
    "No finite cover" "Even two possible model values can refute the shortcut."
    [``Mettapedia.Logic.TheoryModel.JointWithdrawal.histories,
      ``Mettapedia.Logic.TheoryModel.JointWithdrawal.finite_cover,
      ``Mettapedia.Logic.TheoryModel.JointWithdrawal.cover_iff,
      ``Mettapedia.Logic.TheoryModel.JointWithdrawal.Controls.all_finite_histories,
      ``Mettapedia.Logic.TheoryModel.JointWithdrawal.Controls.pooled_separates],
  comparison "one-reader" "Can one grouping express all the observers' tests and no more?"
    "For each name consider the other requests which make that name redundant."
    "Locally finest" "A finest view per name suffices, even if neither reader is globally best."
    "Crossing" "On a two-by-two grid no single grouping and cancellation policy fits both views."
    [``OpenPathCommunity.necessary, ``OpenPathCommunity.tuple_iff,
      ``OpenPathCommunity.Examples.complementary, ``OpenPathCommunity.Examples.neither,
      ``OpenPathCommunity.Examples.no_grouping],
  comparison "late-cell-question" "What must we retain for one later question about an open batch?"
    "Keep occupied rows and columns; the observer asks about equality of two pooled supports."
    "Ask early" "At most one extra bit; none precisely for a rectangular acceptance set."
    "Ask later" "For all substitutions, a square of side at least four needs every extra cell bit."
    [``OpenPathGrid.minimum, ``OpenPathGrid.attained, ``OpenPathRefinement.no_extra_iff,
      ``OpenPathRefinement.before_compression, ``OpenPathRefinement.after_compression,
      ``OpenPathRefinement.row_free, ``OpenPathRefinement.diagonal_cost],
  comparison "function-pause" "Can a program read a mode and later read the operand too?"
    "Stop after matching the modes, then edit both spaces before the selector runs."
    "Held" "The closures come from the old rows. A pending computation is not a function value."
    "Live" "The operand is supplied later; the source and staged machine give the same answer bag."
    [``SourceLanguage.ReadOnlyDerivations.Derives.outcomes, ``LivePolicyOperand.reaches,
      ``LivePolicyOperand.after_selection, ``LivePolicyOperand.edit,
      ``Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedMachine.Settlement.not_ready,
      ``LiveFunctionHandoff.live],
  comparison "menu-reuse" "May a paused client just start again after a mode edit?"
    "Compare the actual source query with a restart, or a separately stopped machine with another query."
    "Diverse" "A single diverse operand tests whether the mode bags agree."
    "Single row" "Different mode bags can accidentally agree."
    [``LiveFunctionHandoff.reuse_iff, ``LiveFunctionHandoff.all_later,
      ``LiveFunctionHandoff.identifies, ``LiveFunctionHandoff.homogeneous],
  comparison "late-dependent-argument" "Does a first-class method have to see a proof-bearing argument in advance?"
    "First stop with a menu of functions; later supply two reviews and a possibly changed authority."
    "Held" "Actual method closures preserve their world and work; all outputs retain native evidence."
    "Live" "The later authority supplies the verdict. Two source labels are read from the submitted terms."
    [``LiveMotiveHandoff.typed, ``LiveMotiveHandoff.staged, ``LiveMotiveHandoff.reached,
      ``LiveMotiveComparison.projection, ``LiveMotiveComparison.joined, ``LiveMotiveComparison.every_output],
  comparison "material-menu" "Does the interpreted result identify the strategy that produced it?"
    "Compare two sharing choices with one renewing choice, before and after revocation."
    "Separate" "Two distinct interpreted entries identify the strategy multiset."
    "Coincide" "Only total output size remains. Receipt count restores identification."
    [``LiveMotiveObservers.separates, ``LiveMotiveObservers.merged, ``LiveMotiveObservers.accounts,
      ``LiveMotiveObservers.reconstruct, ``LiveMotiveObservers.witness, ``LiveMotiveHandoff.equal_sizes],
  comparison "overlap-authority" "Which parts of a ledger survive later imports and review?"
    "Identify contributions by name before selecting a policy. Later choose an allowed review authority."
    "Fixed imports" "Keep sums per import pattern, using both counts iff some authority separates the entries."
    "Independent merge" "Merging arbitrary hidden operands forces every identifier even for answer count alone."
    [``NamedMergeObservation.exact_iff, ``NamedMergeObservation.Controls.once,
      ``NamedMergeObservation.Controls.twice, ``LiveMotiveMerge.resolution, ``LiveMotiveMerge.state_bound,
      ``LiveMotiveMerge.observer, ``LiveMotiveMerge.tags_cannot_merge],
  comparison "restore-policy" "When can stronger review be restored without reopening a ledger?"
    "First observe every permitted import with verdicts merged. Later the authority distinguishes them."
    "Exact recovery" "No import class contains two Share names and a Fresh name."
    "Loss" "The three names supply a collision. A singleton import can resolve it."
    [``LiveMotiveRestoration.restoration_iff, ``LiveMotiveRestoration.transfer_iff,
      ``LiveMotiveRestoration.decoded, ``LiveMotiveRestoration.obstruction,
      ``LiveMotiveRestoration.interval, ``LiveMotiveRestoration.recovered_iff,
      ``LiveMotiveRestoration.ambiguity, ``LiveMotiveRestoration.saturated,
      ``LiveMotiveRestoration.malformed, ``LiveMotiveRestoration.diagnoses,
      ``LiveMotiveRestoration.impossible_iff, ``LiveMotiveRestoration.different_failures,
      ``LiveMotiveRestoration.hidden_import, ``LiveMotiveRestoration.single_name],
  comparison "reader-frontier" "When do mandatory questions select a greatest reader?"
    "Consume one specimen, after reading an archive. Compare required first-signal tests with finite subsets."
    "Greatest" "Compatibility plus density of active tests selects one language."
    "Finite subsets" "No finite family inside the first-signal language selects a greatest reader."
    [``RequiredObservers.determined, ``Atlas.CommitmentChoice.Readers.signal_selected,
      ``Atlas.CommitmentChoice.Readers.no_finite_substitute, ``Atlas.CommitmentChoice.minimal_iff],
  comparison "public-link" "Does a bag of answers plus a bag of effects preserve their association?"
    "Reverse the two marks in one open dependent computation; continue from its returned worlds."
    "Separate" "Every permitted question agrees, and reported resumed answers retain their type."
    "Linked" "One paired question separates the two admitted programs."
    [``Atlas.PublicObservations.least, ``Atlas.PublicObservations.separate_collision,
      ``Atlas.PublicObservations.linked_separates, ``Atlas.PublicObservations.same_judgment,
      ``Atlas.PublicObservations.resumed_typed, ``Atlas.CombinedObligations.retained_excludes_unordered],
  comparison "withdrawal-depth" "Can short withdrawal experiments predict every longer one?"
    "Arbitrary finite batches, unrestricted names, contributions in a commutative monoid."
    "Cancellative" "The current total and all single withdrawals suffice."
    "Not cancellative" "One can postpone a distinction beyond every proposed uniform finite depth."
    [``WithdrawalAggregates.equivalent_iff, ``WithdrawalAggregates.Depth.exact,
      ``WithdrawalAggregates.Depth.delay, ``WithdrawalAggregates.Controls.presence],
  comparison "hidden-branches" "Can an order-free report reveal execution order?"
    "Complete native runs from one root with withdrawals at a fixed set of addresses."
    "Single hidden spine" "The separate reports determine even the canonical answer-state order."
    "Incomparable hidden addresses" "Typed exchanges can hide linkage, or order even if linkage is exposed."
    [``Atlas.BranchDisclosure.unordered, ``Atlas.BranchDisclosure.cannot_identify,
      ``Atlas.BranchDisclosure.compatible_iff, ``Atlas.BranchIdentification.linkage_iff,
      ``Atlas.BranchIdentification.order_iff, ``Atlas.BranchIdentification.witnesses],
  comparison "permission-frontier" "How much withdrawal access preserves at least one unresolved association?"
    "Require certain names to be addressable and compare all admitted native sources."
    "One possible hidden pair" "There is a greatest policy."
    "Many pairs" "Each incomparable pair outside mandatory access gives a different maximal policy."
    [``Atlas.BranchPermissionFrontier.classification, ``Atlas.BranchPermissionFrontier.maximal_iff,
      ``Atlas.BranchPermissionFrontier.greatest_iff, ``Atlas.BranchPermissionFrontier.impossible,
      ``Atlas.BranchPermissionFrontier.plural],
  comparison "finite-question" "Which reports are safe to combine on the same input?"
    "Compact worlds with continuous binary reports, observed by every countable prefix-complete search."
    "Partners already programmable" "A discontinuous question can still pass every such combination."
    "Every individually reliable Boolean partner" "Exactly the numerical questions of the typed observer language qualify."
    [``SharedWorldObservers.operational, ``SharedWorldObservers.judgment,
      ``SharedWorldObservers.finite_partners, ``SharedWorldObservers.no_client,
      ``SharedWorldObservers.noncompact, ``Ultrainfinite.JointObservation.include_silence],
  comparison "pending-copies" "Does seeing every state label preserve an open search?"
    "A silent or productive loop sits between two requests with one label."
    "Service by label" "A repeated request can be missed; an infinite answer count can hide that."
    "Service by multiplicity" "Every finite bag test on expansions agrees with depth exploration."
    [``Mettapedia.GSLT.Core.SearchMultiplicity.exact_visits,
      ``Mettapedia.GSLT.Core.SearchMultiplicity.Controls.loses_copy,
      ``Mettapedia.GSLT.Core.SearchMultiplicity.Controls.hidden,
      ``Mettapedia.Languages.MeTTa.AuthoredSearchFairness.together, ``Mettapedia.Languages.MeTTa.AuthoredSearchFairness.Recursion.cannot_recover],
  comparison "dependent-caller" "What must survive for a dependent callback?"
    "The first answer selects the visible state and the type of the second answer."
    "Counts" "Even the final cardinality across callbacks determines the joint bag of answers and visible states."
    "Membership" "A singleton result type with mandatory return hides state; allowing the callback to suppress an answer reveals it."
    [``Mettapedia.TypeTheory.ContextualMultiplicity.counts_iff,
      ``Mettapedia.TypeTheory.ContextualMultiplicity.support_iff,
      ``Mettapedia.TypeTheory.ContextualMultiplicity.filtered_iff,
      ``Mettapedia.TypeTheory.ContextualMultiplicity.reset_iff,
      ``Mettapedia.TypeTheory.ContextualMultiplicity.Examples.one_value],
  comparison "addresses-after-fill" "May one reuse a negative conversion decision after filling an open pair?"
    "Compare application to p with application to the pair of projections of p, without pair eta."
    "Before substitution" "The applications are distinct even modulo conversion."
    "After substitution" "Raw injectivity survives, but the two applications convert."
    [``Atlas.PairKeyTransport.different, ``Atlas.PairKeyTransport.collide,
      ``Atlas.AddressTransport.syntax_injective, ``Atlas.AddressTransport.classes_collide],
  comparison "alignment" "Can two local computations safely answer one comparison?"
    "Different observers can use different dictionaries for the same three objects."
    "Local exactness" "A reversal of names can reverse either verdict; even pairwise connected evidence can fail."
    "Aligned reports" "Pool checked results. In the six-agent test one additional encounter suffices."
    [``Mettapedia.GSLT.ObserverAlignment.Controls.incompatible, ``Mettapedia.GSLT.ObserverAlignment.alignment_iff,
      ``Mettapedia.Logic.WorldModel.ThreeNames.Grid.connected,
      ``Mettapedia.Logic.WorldModel.ThreeNames.Grid.ambiguous,
      ``Mettapedia.Logic.WorldModel.ThreeNames.Grid.one_more_decides],
  comparison "one-equality" "Can two individually silent contributors recover a ledger?"
    "Compare one anchor equation after authorized extensions and withdrawals."
    "One contributor" "No private equation is observable, even under arbitrarily long local scripts."
    "Both contributors" "The number of permitted withdrawals fixes the exact observable multiplicities."
    [``Mettapedia.TypeTheory.BubbleQuestionLedger.one_equation,
      ``Mettapedia.TypeTheory.BubbleQuestionLedger.coalition,
      ``Mettapedia.TypeTheory.BubbleQuestionLedger.sharp_cap,
      ``Atlas.TwoLedgerReadings.interpreted, ``Atlas.TwoLedgerReadings.Controls.public_separation],
  comparison "schedule-settlement" "Do the possible completed executions predict whether we will finish?"
    "Two workers compete for one job. A third option passes it into a cycle."
    "Possible outcomes" "Strong fairness excludes no terminal outcome. Both programs have the same completed executions."
    "Guaranteed settlement" "The cycle can be strongly fair. One terminal execution suffices under conflict freedom and progress."
    [``Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.Settlement.possible, ``Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.Settlement.one_run, ``Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.Settlement.Examples.same_endings,
      ``Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.Settlement.Examples.settlement_differs, ``Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.FairExecutions.must_of_may,
      ``Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.FairExecutions.Examples.not_simultaneous, ``Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.FairEnumeration.inhabited],
  comparison "ledger-trinity" "In the optional bag lookup example, do all the approximations have one finite source?"
    "A syntactic projection service and one logical question on a stock, both under bounded withdrawals."
    "Fixed budget" "Realized observations translate exactly, without promising recovery at larger budgets."
    "All budgets" "An inexhaustible key has a finite witness at every budget, not one stock witnessing all of them."
    [``Atlas.LedgerTrinity.direct_readback, ``Atlas.LedgerTrinity.logical_readback,
      ``Atlas.LedgerGrowth.unrestricted, ``Atlas.LedgerCompletion.always_present,
      ``Atlas.InventoryRealization.criterion, ``Atlas.InventoryDecoration.material_iff],
  comparison "hidden-models" "Can agreement on every vote count predict what an agent can learn?"
    "Compare hidden strict congruences by permitted equality tests."
    "At most two hypotheses" "All marginal counts determine solvable budgets but need not specify a decoder."
    "Three hypotheses" "Identical marginal counts admit a one-probe solution or no permitted solution."
    [``Mettapedia.Logic.WorldModel.TwoHypotheses.invariant,
      ``Mettapedia.Logic.WorldModel.TwoHypotheses.Controls.no_common_decoder,
      ``Mettapedia.TypeTheory.BubbleCatalogueMarginals.same_counts,
      ``Mettapedia.TypeTheory.BubbleCatalogueMarginals.predictive,
      ``Mettapedia.TypeTheory.BubbleCatalogueMarginals.impossible],
  comparison "future-naming" "Does a single permitted query require storing a whole roster?"
    "For binary replies the tally is public, but individual identities start hidden."
    "Predetermined slot" "One additional bit suffices."
    "One of six slots chosen later" "The largest tally class requires twenty distinguishable records."
    [``Mettapedia.CognitiveArchitecture.CollectiveAgency.ReplyCapacity.future_capacity,
      ``Mettapedia.CognitiveArchitecture.CollectiveAgency.ReplyCapacity.Controls.six],
  comparison "authorized-contrast" "Can authorized observations separate reciprocity from concern?"
    "Simulated prices with fixed rewards for each setting and each private return."
    "Uninformative menu" "Without a benefit contrast an agent with no concern can exactly imitate one with concern."
    "Crossed menu" "A finite positive certificate may exist. Withheld access and no certificate are distinct."
    [``Mettapedia.UniversalAI.MultiAgent.ContextualHelping.loop_iff,
      ``Mettapedia.CognitiveArchitecture.CollectiveAgency.CooperativeExperiments.TwoSettings.single_failure,
      ``Mettapedia.UniversalAI.MultiAgent.PartialCooperationTests.no_zero_certificate,
      ``Mettapedia.CognitiveArchitecture.CollectiveAgency.AuthorizedPriceSearch.withheld,
      ``Mettapedia.CognitiveArchitecture.CollectiveAgency.AuthorizedPriceSearch.positive_iff],
  comparison "publication-order" "Can two schedules settle differently from one start?"
    "Keep the same typed agents, the same initial proposals and the same external input."
    "Internal reductions" "Any admitted residual gives the same history at fixed publication and read times."
    "Publication order" "For two copy programs the winner can change; agreement is still computable from the equations."
    [``ObserverUpdates.runs_iff, ``ObserverUpdates.outcome_iff, ``ObserverUpdates.TwoCopies.question_iff,
      ``ObserverUpdates.TwoCopies.agrees, ``ObserverUpdates.TwoCopies.winner,
      ``Ultrainfinite.Feedback.Schedule.Attractors.same_start_iff,
      ``Ultrainfinite.Feedback.Schedule.Attractors.Triangle.one_insufficient,
      ``Ultrainfinite.Feedback.Schedule.Copy.wrong_limit],
  comparison "erase-start" "Is agreement from one start the same as erasing the start?"
    "Finite Boolean rules can inspect earlier versions of peer answers."
    "One start" "An isolated cell that copies itself cannot change its value."
    "All starts" "Every finite question eventually loses the start exactly when paths to it die out on each locally finite restriction."
    [``Ultrainfinite.Feedback.Schedule.Attractors.self_only,
      ``Ultrainfinite.Feedback.Schedule.influence_iff, ``Ultrainfinite.Feedback.Schedule.forgets_iff,
      ``Ultrainfinite.Feedback.Schedule.Forgets.query, ``Ultrainfinite.Feedback.Schedule.Once.no_uniform_stage],
  comparison "retained-prefix-counts" "Can a caller detect a change of search order?"
    "Two schedules pass the same finite multiplicity tests on every finite report prefix."
    "A typed observer" "Finite questions cannot distinguish the schedules by these tests on their answers."
    "An unrestricted question" "One extra silent world can be invisible in every prefix count but change a discontinuous answer."
    [``SharedWorldObservers.scheduler_iff, ``SharedWorldObservers.not_interchangeable,
      ``SharedWorldObservers.search_without_term, ``SearchStrategySubstitution.criterion],
  comparison "reply-types" "Which links can carry a difference of answers?"
    "A fixed start, a reply type at each cell and total rules reading locally finite snapshots."
    "Agreement conditional on settling" "Ignore singleton endpoints. Self-reading cells may retain isolated memory."
    "Universal settlement" "The remaining dependency relation must be well-founded, including self-edges."
    [``Ultrainfinite.Feedback.Schedule.Attractors.Families.criterion,
      ``Ultrainfinite.Feedback.Schedule.Attractors.Families.always_iff,
      ``Ultrainfinite.Feedback.Schedule.Attractors.Families.pair_iff,
      ``Ultrainfinite.Feedback.Schedule.Attractors.Families.memory],
  comparison "one-proof-or-two" "May each listed answer be used separately?"
    "The same existential question, with two distinct constants or terms. A caller maps the answer to an outcome."
    "Two separate proofs" "Both terms can be used, yet the proof-search policy can change which one is returned."
    "One disjunctive proof" "Neither term is entailed individually. A pure outcome is entailed exactly if both give that outcome."
    [``Mettapedia.Logic.TheoryModel.AnswerContinuation.Unary.exact_witnesses,
      ``Mettapedia.Logic.TheoryModel.AnswerContinuation.Unary.no_ground_answer,
      ``Mettapedia.Logic.TheoryModel.AnswerContinuation.Unary.consequence_iff,
      ``WitnessChoice.Instances.no_report, ``WitnessChoice.Instances.one_read],
  comparison "choice-after-revelation" "Can more information expose an unselectable request?"
    "Every covered finite request needs a program to choose a valid witness; observations can justify new requests."
    "Fixed view" "On compact worlds with open validity tests, each public fibre needs a world realizing exactly its common answers."
    "Every continuous refinement" "For clopen tests the profiles in each fibre must be nested. One extra bit exposes any crossing."
    [``WitnessChoice.programs, ``Ultrainfinite.DisjunctiveReports.materialization,
      ``Ultrainfinite.DisjunctiveReports.robust_iff, ``Ultrainfinite.DisjunctiveReports.one_bit,
      ``Ultrainfinite.DisjunctiveReports.Three.before, ``Ultrainfinite.DisjunctiveReports.Three.after,
      ``Ultrainfinite.DisjunctiveReports.Three.restored],
  comparison "deadline-message" "Can one message support every future choice?"
    "Select from disjunctions of first-signal claims, each with a parity and finite deadline."
    "One finite request vocabulary" "One bit suffices. More generally the fixed-width cost is controlled by incomparable answer profiles."
    "All deadlines" "No finite continuous message suffices, but a progressively updated bit does."
    [``WitnessChoice.cost, ``Ultrainfinite.DisjunctiveReports.Messages.Late.finite_stage,
      ``Ultrainfinite.DisjunctiveReports.Messages.Late.no_uniform_message,
      ``WitnessChoice.Signal.implementation, ``WitnessChoice.Signal.callers],
  comparison "weighted-renaming" "Does anonymous mass support a named edit?"
    "Exchange two providers with unequal weights."
    "Anonymous" "Every power sum agrees."
    "Named edit" "Changing the first weight can give different totals."
    [``Mettapedia.Combinatorics.DistinctDraws.cannot_forget_old,
      ``Mettapedia.Combinatorics.DistinctDraws.moments]
]

def graph : Graph := { primeOptions with
  questions := primeOptions.questions ++ comparisons.map (·.1)
  nodes := primeOptions.nodes ++ comparisons.flatMap (fun x => [x.2.1, x.2.2.1])
  observers := primeOptions.observers ++
    [{ id := "transform-observation", title := "Observation of a contextual operation",
       reads := "The judgment, firing or observation named in the control.", kind := .«theorem» }]
  witnesses := primeOptions.witnesses ++ comparisons.map (·.2.2.2) }

#guard comparisons.all (fun c => c.2.2.2.kernelChecked)
#guard graph.wellFormed

end Mettapedia.Languages.MeTTa.PrimeComparisons.TransformOptions
