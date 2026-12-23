import Mettapedia.GSLT.Compilation.Correctness.CertifiedAuthoredStages
import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceProviders
import Mettapedia.GSLT.Compilation.Correctness.OrderedCertifiedImages
import Mettapedia.GSLT.Compilation.Correctness.OrderedFlatImages
import Mettapedia.GSLT.Compilation.Correctness.OrderedTransport
import Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignments
import Mettapedia.GSLT.Compilation.Correctness.RankedProofControls
import Mettapedia.GSLT.Compilation.Correctness.LiveProgramOrigins
import Mettapedia.GSLT.Compilation.Correctness.LiveProgramSearch
import Mettapedia.GSLT.Compilation.Correctness.DerivedRetryPositions
import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixControls
import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixGrowth
import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixWidths
import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineInventory
import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineIntermediate
import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineLag
import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineRepresentatives
import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineRecoveryTest
import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentContinuity
import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentObservation
import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameLicensed
import Mettapedia.GSLT.Compilation.Correctness.OrderedConversionThreshold
import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameChanged
import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementRegroup
import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementController
import Mettapedia.GSLT.Compilation.Correctness.DependentVariadicTransport

/-!
# Transport of proof occurrences between authored programs

Start with `CertifiedStages.verify`. It keeps the full parse and selected
inferences. The collection applications have concrete witnesses from
that file in `ReceivingOrigins.EntryFirings.text_to_firings`. See also
`Body.from_text`, `Twice.nested_iff` and `FlatRuleImage.from_text`.
The actual interpretations of judgment queries are explicit in
`FlatRuleImage.Provider` and `ClaimsProvider`.

For general arguments, `AuthoredStages.Derived.Open` checks the open
claims. `BindingField.Schema` specializes the binder case. An action
returns a nonempty sequence for each occurrence that it translates.
`Growth.of_occurrences` supplies the sufficient condition for functional
growth. `Growth.factor` and `Growth.one_leg_per_stage` describe the
filtered relation and its observations. The term map alone does not
specify the relation, and one firing can expand into several.

For native trees made of rule nodes and ordered ordinary or scoped
step premises, `Ordered.identity_iff` characterizes the identity plan.
`ReceivingOrigins.EntryFirings.Images.from_text` and
`repeated_from_text` specialize the construction on the actual source.
This plan emits one receiving event per accepted root.

`CertifiedStages.Inference.Primitive` keeps the supplied proof and
its selected position. `TypedRows.publish` separates typed providers
by their instantiated signatures. `Crossing.Order` shows why, after
a change identifying two keys, counts alone can miss a change of order.

In `Ordered.Native.Copying.Converting`, `live_iff` characterizes
acceptance of a path by a structural pass, two kinds of connecting
equalities and one live run with its selected reads. `Ordered.LiveTrials`
exercises a source and three commitments at the receiving language.
The exact comparison of submitted conversion trees is stricter than
the list of comparisons made by the live program.

`AuthoredStages.Live.issued_iff` recovers the submitted event word.
`Live.square` commutes on supported sets of alternatives for arbitrary
ind-morphisms in `Derived.Language`. This construction needs no choice
of a preferred history. For individual components `Live.class_composition`
uses absorption in the middle and totality at the target. An exchange
of two valid binder reductions illustrates the difference between
stopped and continuing growth in `Derived.Exchange.Box`.

`Live.uniform` enumerates schematic root words with public witnesses
and explicit changes of representative under the stated effective
hypotheses. It does not enumerate arbitrary contextual policies.

`Derived.Controller` carries a private state through a proof word.
Its composition tracks all intermediate events emitted by each phase.
`Derived.Retry.interpreted` exhibits a controller on the installed
RetryProcess example which no fixed substitution on events can realize.
In `Ordered.Split.OpenJob.Verified`, `carried_iff` distinguishes a typed
visit from a merely scoped interpretation.

For a proposed relation on checked histories, `Derived.Prefixes`
characterizes realization by a family of such controllers. See
`realizable_iff`, `local_iff`, `greatest` and `compact`. For a finite
table `Cost.decision` takes at most m(m+1) predecessor tests.
`compile` enumerates the controllers and `uncovered` identifies the
rejected pairs. `live` gives the exact result for a pair of scripts.
The number of possible segmentations can be exponential even when
the whole table admits a short decision. See `Count.max_plans`,
`Count.maximum`, `Count.plans_distinct` and `Growth.at_limit`.

The table supplies a policy on proof pairs. Generating the intended
policy from an arbitrary interpretation of source declarations is
a separate question. An allowed image contains at least one firing
for every source firing.

An online selector must choose at each input before seeing the
next one. In `Derived.Prefixes.Online`, `closed_iff`
characterizes a single such selector, `exact_past_future` retaining
all alternatives and `single_iff` the case of a functional policy.
`Backward.prepare` decides and constructs a selector with the table
probe bound in `Backward.decision`. `implementations` and `all_choices`
recover nondeterminism, and `honors` preserves the requested cuts.
See `TwoBoxes.three_cases` and `Transfer.rejected` for executable
distinctions. `Directed.transport` retains a recurring segmentation
at a directed union with finite replies. See `Wait.failure_at_union`
and `Wait.Lag.strict` for two limits of that conclusion.

An interpretation of a filtered system has many representatives.
`Online` gives conditions for serving all inputs from a later
representative, and a counterexample to optimization at an arbitrary
one. See `recovery_iff` for the common stage needed to compare proofs.

For independent local choices, `Independent.recognized` gives a test
in terms of cutting and concatenating paths. The executable form
`Independent.Menu` assigns a list of attempted images to each checked
input event. `issue` retains their original positions. `receipt`
recovers the exact choices after composition with a partial action.
`Frames` extends the action through selected argument, collection and
binder positions. `Converting.Proof.within_iff` characterizes finite
conversion levels, including equations with conditional premises.

`Independent.Reader` checks explicit key streams. See `serial_iff`
for uniqueness of their grouping, `associator`, `pentagon` and
`triangle` for composition, and `continued` for saved claims. The
filtered test in `Independent.Plans.exact` requires growth preserving
all cuts and pastings. `RetryTrial.false_positive` shows why.
`RetryTrial.live_distinct` exhibits infinitely many distinct actions
on supported sets of scripts that cannot be separated by components.

`Frames.Origin` computes all descendants of a selected source position
and replays a proposed order through the actual intermediate states.
`Editorial.identical` checks the declared panel contexts against the
compatible reading. `Shop.moved` and `Shop.disappeared` compare the
selected derivation with its image after catalogue edits. The script
`CheckProofSchedules.lean` exports the two-binder paths for native replay.

For empty and conversion-only images use `Derived.Movement`.
`Reader.result` distinguishes a missing reply from a reply with no
commands. `Columns.replays` reconstructs the requested equality tree
from its grouping and leaves. `Columns.executes` checks the same
linear input against the mixed Transform queue. `Translation.square`
commutes on the supported sets of this extended path category.

For executions with recorded cuts see `Map.progress_iff`,
`Cycle.test`, `Reserve.product` and `Flow.square` in the same namespace.
`Audit.finite` and `Audit.apart` separate eventual agreement of all
finite observations from eventual agreement of the stream. See
`Revision.uniform` for a closed finite alphabet and `Generator.correct`
for the executable comparison of finite controllers.

For applications combining indexed judgments and simultaneous
binders, see `DependentJudgments.Motion.Variadic.issue`. The selection
retains the original rule sites. The checker specializes a judgment
field to each requested shape, then checks the supplied operands.
See `positions`, `same_position`, `unaltered` and `replay_iff`.
As the client list grows, `sites` and `no_merging` reindex the old
requests and `composition` compares the two routes through an extension.
-/
