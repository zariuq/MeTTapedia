module

public import Mettapedia.GSLT.Compilation.AnswerSearch.LiveFileControls
public import Mettapedia.GSLT.Compilation.AnswerSearch.PacketScopeControls
public import Mettapedia.GSLT.Compilation.AnswerSearch.StratifiedBasis
public import Mettapedia.GSLT.Compilation.AnswerSearch.StratifiedLimits
public import Mettapedia.GSLT.Compilation.BottomUp.ColumnControls
public import Mettapedia.GSLT.Compilation.BottomUp.ControlSelection
public import Mettapedia.GSLT.Compilation.BottomUp.CursorControls
public import Mettapedia.GSLT.Compilation.BottomUp.DispatchControls
public import Mettapedia.GSLT.Compilation.BottomUp.ImportChecks
public import Mettapedia.GSLT.Compilation.BottomUp.CompilerSpaceControls
public import Mettapedia.GSLT.Compilation.BottomUp.Growing
public import Mettapedia.GSLT.Compilation.BottomUp.NegativeCalls
public import Mettapedia.GSLT.Compilation.BottomUp.NullaryTransport
public import Mettapedia.GSLT.Compilation.BottomUp.OpenBranch
public import Mettapedia.GSLT.Compilation.BottomUp.PartialControls
public import Mettapedia.GSLT.Compilation.BottomUp.ReferenceLimitsControls
public import Mettapedia.GSLT.Compilation.BottomUp.ReferenceSearchControls
public import Mettapedia.GSLT.Compilation.BottomUp.RenderingCost
public import Mettapedia.GSLT.Compilation.BottomUp.ResidualClosure
public import Mettapedia.GSLT.Compilation.BottomUp.ResidualOperands
public import Mettapedia.GSLT.Compilation.BottomUp.ResidualVisitPeTTa
public import Mettapedia.GSLT.Compilation.BottomUp.ResultShapeControls
public import Mettapedia.GSLT.Compilation.BottomUp.ScopedGuardControls
public import Mettapedia.GSLT.Compilation.BottomUp.ScopedSelection
public import Mettapedia.GSLT.Compilation.BottomUp.StagingExamples
public import Mettapedia.GSLT.Compilation.BottomUp.ThreeQuestions
public import Mettapedia.GSLT.Compilation.BottomUp.TriePortsControls
public import Mettapedia.GSLT.Compilation.BottomUp.UniformStagingControls
public import Mettapedia.GSLT.Compilation.BottomUp.VariadicEmbedding
public import Mettapedia.Languages.MeTTa.HE.BasisFitControls
public import Mettapedia.Languages.MeTTa.HE.BasisFitExecution
public import Mettapedia.Languages.MeTTa.HE.BasisFitLiveControls
public import Mettapedia.Languages.MeTTa.HE.LiteralListControls
public import Mettapedia.Languages.MeTTa.HE.TrialPruningControls
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.LocalBranches
public import Mettapedia.Languages.MeTTa.PeTTa.DestinationSchedulingControls
public import Mettapedia.Languages.MeTTa.PeTTa.QuietCollection
public import Mettapedia.Languages.MeTTa.Relay.PostingSummariesKeys
public import Mettapedia.Languages.MeTTa.SpacePlanBasisControls
public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableControls
public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableProducerControls
public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableReplacementControls
public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableWeightsControls
public import Mettapedia.Languages.MeTTa.TypedSpacePlanControls
public import Mettapedia.Languages.ProcessCalculi.MORK.BridgePollingControls
public import Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductLanguage
public import Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductMeasureControls
public import Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductPrice
public import Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductSelectionControls
public import Mettapedia.Machines.Cursor.FirstDemand
public import Mettapedia.Machines.Cursor.PollingFailureViews
public import Mettapedia.Machines.Cursor.PollingFusedRanks
public import Mettapedia.Machines.Cursor.PollingFusedSelection
public import Mettapedia.Machines.Places.ResolutionControls
public import Mettapedia.Machines.Places.ResolutionWalk
public import Mettapedia.Machines.RegisterCode.TailRegionControls
public import Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPollingControls

/-!
# Realizing small semantic modules on shared machines

The starting point is a scoped, moded inference system, with syntax
and binding already elaborated. The targets are PeTTa execution and
incremental observations of particular algebraic machines. A basis
operation is replaceable at a given use. Its name alone says nothing
about which observations that use requires.

## A reference run from the successor relation

* `ReferenceSearch.Search.Valid.form` justifies a reachable normal form
  during an unfinished pass. `form_iff` gives all of them after coverage.
  `run_classes` applies this result to a GSLT modulo its equations, using
  the existing projection and local step lifting. A usable driver needs a
  correct successor reader and a way to distinguish the classes it visits.
  This observation ignores proof counts and says nothing about whether
  reaching a normal form counts as success in the guest language.
* `Valid.retry_iff` identifies exactly which completed rows can be kept
  under a step extension. `Valid.ready_iff` counts the necessary and
  sufficient additional visits when each new row can be read in full.
* `Search.reports_exact` needs no finite bound on the state space.
  It interleaves passes of different reader allowances. Each edge must
  eventually appear and each genuine terminal must eventually have a
  complete row. `Moving.diagonal_misses` shows why a single fresh pass
  with both limits set to the same growing number can miss an answer
  forever.

## Selection and specialization

* `NullaryTransport.transport` detects capture when renaming a bare
  constructor. `Polarity` and `ThreeQuestions` characterize a family of
  changed branch rules. Three observations distinguish their behaviors.
  `NegativeCalls` separates finite negative verdicts from stable models.
* `Dispatch.Selection.certificate` derives a recursive syntax comparison
  from ordered clause occurrences, a change of vocabulary, and isolation
  of reached questions from overlapping rows and local conversions.
  The checked conversions must include uses under context.
  `Dispatch.Selection.indexed_iff` starts from the entire rule list.
  `Dispatch.Row.exact_iff` characterizes when a key index can omit rows.
  `Slice` has both directions. `ControlSelection.ordinary_iff` and
  `ControlSelection.counts` specialize the result to SmallPeTTa.
  Guard sharing may preserve a completed bag and change its first answer.
  `OpenBranch.compare_iff` characterizes when equality may replace
  unification without changing the branch or the caller bindings.
  `ScopedGuard.check` tests higher-order schemes against a fixed target.
  It delays decisions outside the matching mode or when two refinements
  of the known values can still produce opposite answers.
* `scoped_iff` and `scoped_count` transport the staged program through
  the scoped PeTTa realization with its local layout and operand checks.
  `Plan.machine_first` concerns a finite observation, however long the
  unobserved remainder would run.
* `Staging` separates expansion visits, emitted syntax and dynamic
  execution. A finite bank and coverage of calls under formal operands
  permit retaining public and multiply referenced bodies. Even an
  acyclic family can expand exponentially without sharing. A single
  formal opening prices only that opening. `Staging.installed_uniform`
  checks slot multiplicity at every binder to bound all openings.
  `Rendering.staged` relates the bound to byte assembly. Formatting a
  new contiguous string at each suffix can still be quadratic.
* `Ranked.Tree.ordered` and `Variadic.questions` prove termination
  criteria for static call shapes of fixed or unbounded arity.
  `Fields.greedy` compares ordered fields in one pass. Exact sharing
  still requires the complete key. `Discovery.Paths.terminates` tests
  only the ancestors of a fresh expansion. `Walk.share` recovers the
  global closure and the exact queue count in `Run.visits`.
  `Application.questions` allows unbounded widths inside arguments
  while keeping the head of each coupled application in its own slot.
* `Shapes.prune` excludes a continuation when a closed result
  summary rules out every match. `Shapes.completed` explains when
  it is safe to replace the entire search by a completed failure.
  All calls sharing a summary key must contribute to that summary.
* `Residual.Request.recover` reassembles a question from a static form
  and a vector of held values. `Residual.Ready.reports` preserves
  finite prefixes and completions through arbitrary finite unfolding
  passes, fresh residual names and a closed family of calls.
  `Residual.close` combines discovery, fresh allocation and execution.
  A refusal exhibits a path of actual calls to the blocked request.
  `Residual.Visit.answers` realizes two recursive equation families
  on the PeTTa machine, including the variant with a repeated rule.
* `Columns.ordered` selects all occurrences through any rigid column.
  `Columns.linear` bounds structural size across all groups together.
  `Columns.PeTTa.clause_selection` recovers the exact list of PeTTa
  continuations. `Columns.PeTTa.all_answers` also permits reordering
  binding tests and decomposing a nonempty expression into two fields
  when observing the resulting bindings by lookup.
* `LiveFile` tracks the equations, read footprints and reflective rows
  on which reuse depends. Hidden program edits can still be visible to
  queries about the program as data. `ImportViews.reuse` treats
  resolution and reading a file as separate dependencies. Under
  independent edits, `ImportViews.optimal` gives the minimum number
  of probes for validating all previously observed import replies.
* `CompilerSpace.shared_iff` characterizes guest additions invisible
  to the compiler's complete read log. `private_run` removes the
  internal lookups from the dynamic requests. `client` connects
  validation in that space to the recursive caller of the equations.
* `Growing` compiles the clauses of a function independently. It
  separates the completed bag, earlier captured calls, the summary
  of a function and whether its name is callable.

## Open terms, joins and effects

* `Stratified` uses natural ranks of instantiated queries, decreasing
  strictly across negative edges. The supported programs have a unique
  stable model with leastness at each stratum. Completed answer
  multiplicities require a separate operational argument. Range,
  closure and exclusion of incoming rule heads control composition.
* `HE.BasisFit` connects the three root comparisons to the finite
  solutions of HE argument checking at sufficient matching depth.
  The permutation laws specify which checks can exchange places.
  Inspecting a variable too early or introducing a nested wildcard
  can change the solutions. Candidate inference and evaluation order
  across calls have separate obligations. `HE.BasisFit.Live` resolves
  siblings in sequence and characterizes repeated parameters when
  resolving the first sibling changes the meaning of the next.
* `HE.LiteralList.own` gives a condition on equation heads and
  scalar fields that survives constructing new operator positions.
  `append_exact` and `reverse_exact` account for the repeated visits
  avoided by retaining that evidence across list operations.
* `HE.Returns.Trial.first` preserves the first admissible recursive
  result using the reads of each branch. The controls show how a
  wider argument can lose a list guarantee.
* `ResolvedValues.Runs.walk` permits recognizing a resolved subtree
  through lexical bindings, forks and rollback. `Growing.prices` counts
  the visits saved by remembering a shared open tail.
* `PacketScope`, `FirstDemand` and `DestinationScheduling` isolate
  caller bindings, fresh packets, evaluation order, and the circumstances
  under which a receiver may be moved. The `Quiet` and PeTTa results
  account for fault delimiters, writes, interruption, first success and
  higher-order list operations. `QuietQuantifiers.collect_iff` tests
  whether collecting a bag before a fold can change the callback
  effects, the choice of update or the observable order.
  `Quiet.Fold.canDefer_iff` and `QuietQuantifiers.live_collect_iff`
  also test stability of the chosen update across each intervening write.

## Using a live space and retaining a call

* `SpaceTheory.Reachable.unchanged` gives the completed answer bag,
  every finite residual, transition count and indexed cost under
  additions outside the questions reached by the original execution.
  This includes misses and dependencies of computed heads.
  `Calls.call_exact` recovers the equational module semantics.
  `Calls.of_names` suffices when operations cannot introduce new
  names. `Addressing.indexed` realizes covered reads on a finite vector.
  The prices exclude preparing the index or rebuilding a theory.
* `Reachable.Replacement.resume` permits replacing or retracting an
  entire module at a fixed position. Ordered postings only require
  comparing the changed contribution. Equation classes require
  boundary protection in both directions. `text_insufficient` shows
  why a flat list of identical declarations cannot identify the
  contribution to withdraw.
* `Reachable.Latent.execute` accounts for reads hidden in a quoted
  query when a helper runs it. `Controls.necessary` and
  `missed_if_dormant` show why an unrestricted computed call can
  reach a name absent from the source.
  `Reachable.HeadFilter.reuse_iff` characterizes when a previous
  negative scan covers a new selection. `Clear.delta` also requires
  that the interpretation of selected old rows stays safe.
* `Reachable.Producers.filtered` includes the functions supplied
  by data and declarations. `Created.ranged` also protects the
  results of primitives when an equation changes their equality.
* `Relay.RequestFrontier.Postings.exact_summary` characterizes
  observable interruption on insertion. `can_index` and `by_keys`
  distinguish successful reads, misses and converted requests.
* `ReachableTyping` uses assignment-generated types and their subtype
  closure. `ReachableWeights` treats a grade and its admission reads
  separately. A zero grade can still cost an additional row visit.
* `PeTTa.Bridges.LocalBranches.Listed.lower` connects named selection
  to register execution on literal and variable arms. A dedicated slot
  holds the key. `RegisterCode.TailRegion` allows direct delivery into
  a fresh local and charges reachable instructions. `answers` uses the
  source node semantics, `Space.maintained` bounds addresses and arities,
  and `current` gives resumption at the current call across revisions.
  These laws assume a deterministic pure region with scoped inputs.
  A caller requiring a continuation must retain it.
* `PartialSearch.compiled` connects completed bags to ordinary
  register blocks with a second return for absence. A handler
  protects just the scrutinee. `RegisterCode.Partial.unwind` discards
  any number of ordinary returns by the nearest link, and
  `Live.preserves` retains the required registers of both exits.
  `Controls.original_local` recovers the original local across
  arbitrary depth. A cycle that keeps asking itself has no end.
  The result excludes multiple answers and replay of effects.

## Bottom-up realizations

* `Polling` separates an item, progress, exhaustion, and three failures.
  The adequacy results identify the residual and exact poll charge
  through pauses and first-success cuts. Projection, filtering, counted
  buckets and products preserve the stated observations under their
  respective hypotheses about captured state. `Polling.Fused` relates
  ascending occurrence numbers to remaining counts, saving one poll
  per positive bucket. `Fused.Ranks.indexed` and `prices` compare a
  forward table of local ordinals with rescanning earlier equal entries.
  `Reads.first_selected_iff` accounts for a rejected
  first candidate. `FailureViews.one_code_iff` separates clients that
  need a failure reason from those that forget it.
* `TypedSpacePlan` treats the type of stored rows separately from the
  live rules interpreted in those rows. The index, collision, profile,
  revision and graded-query laws specify when a change is transparent.
* `ZipperPolling` implements depth-first iteration using the remaining
  siblings of a Huet context. `OrderedBridgePolling` relates the three
  frozen MORK views to ordered observations. `ProductPorts` compares
  direct occurrence pairs with support and counted traversals.
  `BridgeProductAdmission.Many` selects complete tuples using the factor
  of a value. `BridgeProductMeasure` counts all visible positions by
  affine composition, including the intermediate values. The support
  map relates guarded traversal to polynomial word cursors. The price
  comparison separates structural savings from per-scan costs.
* The Zippy results concern the finite-language operations on paths.
  Set equality, bag equality, first observations and the order of
  occurrences have different necessary and sufficient conditions.

The results concern mathematical operations and observation boundaries.
They do not certify a text reader, a particular instruction selector,
a storage engine, or the execution time of an implementation.

## Background

* T. C. Przymusinski, *On the Declarative Semantics of Deductive
  Databases and Logic Programs* (1988), local stratification.
* N. D. Jones, C. K. Gomard and P. Sestoft, *Partial Evaluation and
  Automatic Program Generation* (1993), specialization and unfolding.
* C. St. J. A. Nash-Williams, *On Well-Quasi-Ordering Finite Trees*
  (1963), the minimal bad sequence argument.
* M. Leuschel, *On the Power of Homeomorphic Embedding for Online
  Termination* (1998), control of specialization.
* L. Maranget, *Compiling Pattern Matching to Good Decision Trees*
  (2008), column selection and constructor specialization.
* E. Meijer, M. Fokkinga and R. Paterson, *Functional Programming
  with Bananas, Lenses, Envelopes and Barbed Wire* (1991), folds.
* G. Huet, *The Zipper*, JFP 7(5), 549–554 (1997), one-hole contexts.
* O. Kiselyov, C. Shan, D. Friedman and A. Sabry, *Backtracking,
  Interleaving, and Terminating Monad Transformers* (2005), splitting
  a search into an answer and its unexamined remainder.
* U. A. Acar, M. Blume and J. Donham, *A Consistent Semantics of
  Self-Adjusting Computation* (2011), dynamic read dependencies.
* CompCert, `backend/Tailcall` and `backend/Tailcallproof`, on the
  conditions for eliminating a caller. The register model here has
  no addressable stack block or arguments borrowing its storage.
* T. Green, G. Karvounarakis and V. Tannen, *Provenance Semirings*
  (2007), multiplicities versus support.
-/
