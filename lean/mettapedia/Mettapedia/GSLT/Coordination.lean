module

public import Mettapedia.GSLT.Coordination.ExactlyOnceTake
public import Mettapedia.GSLT.Coordination.CoordinatedAttack
public import Mettapedia.GSLT.Coordination.CrashConsensusImpossibility
public import Mettapedia.GSLT.Coordination.ReplicaMerge
public import Mettapedia.GSLT.Coordination.InvariantConfluence
public import Mettapedia.GSLT.Coordination.HomeLocation
public import Mettapedia.GSLT.Coordination.FencedLeases
public import Mettapedia.GSLT.Coordination.Escrow
public import Mettapedia.GSLT.Coordination.DelegatedBudgets
public import Mettapedia.GSLT.Coordination.Deduplication
public import Mettapedia.GSLT.Coordination.MajorityEpochs
public import Mettapedia.GSLT.Coordination.BallotControls
public import Mettapedia.GSLT.Coordination.ReplyViews
public import Mettapedia.GSLT.Coordination.CarriedRevision
public import Mettapedia.GSLT.Coordination.PeerSupportReview
public import Mettapedia.GSLT.Coordination.PublicationWave
public import Mettapedia.GSLT.Coordination.AtomicCommitBlocking
public import Mettapedia.GSLT.Coordination.AuthorityRoles
public import Mettapedia.GSLT.Coordination.Declarations
public import Mettapedia.GSLT.Coordination.AtomicCommitClass
public import Mettapedia.GSLT.Coordination.Colocation
public import Mettapedia.GSLT.Coordination.DeterministicOrdering
public import Mettapedia.GSLT.Coordination.DispatchEquivalence
public import Mettapedia.GSLT.Coordination.DispatchTiming
public import Mettapedia.GSLT.Coordination.ExactClassifier
public import Mettapedia.GSLT.Coordination.LeaseHandover
public import Mettapedia.GSLT.Coordination.LocatedIdentities
public import Mettapedia.GSLT.Coordination.OwnerFailover
public import Mettapedia.GSLT.Coordination.OwnerFailoverFairness
public import Mettapedia.GSLT.Coordination.OwnerFailoverLiveness
public import Mettapedia.GSLT.Coordination.Sagas
public import Mettapedia.GSLT.Coordination.Liveness.EscrowProgress
public import Mettapedia.GSLT.Coordination.Liveness.FairLeaseService
public import Mettapedia.GSLT.Coordination.ConsensusNumbers
public import Mettapedia.GSLT.Coordination.CrashAmbiguity
public import Mettapedia.GSLT.Coordination.Notification
public import Mettapedia.GSLT.Coordination.InteractionLaws
public import Mettapedia.GSLT.Coordination.JointTakes
public import Mettapedia.GSLT.Coordination.NamedTakes
public import Mettapedia.GSLT.Coordination.StandingAnswers

/-!
# Coordination across locations

Occurrences live at locations; commits are the atomic commits of
`Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits`. These modules say when coordination
cannot be avoided, exactly when it is needed, which mechanisms provide it and what each refines,
and how a region declares the coordination it needs.

## Before any of it: one place, many who wait

* `InteractionLaws`: what holds wherever messages meet those who wait for them: one message goes to one
  receiver, a join has all its messages or takes none, a read is in nobody's way, a message that isn't
  wanted keeps its place, two that exclude each other never both go, a new name is private until it is
  told. Each law from the conditions it needs, for `await` and `transform`, Rholang, the rho calculus,
  Constraint Handling Rules and Erlang's receive.
* `StandingAnswers`: a rule whose condition asks a question, a program that reads and changes the store. When its
  answers still stand at the firing, how that is judged in steps, and when it is as if the question had been
  asked at one moment.

## What cannot be avoided

* `ExactlyOnceTake`: exactly-once take is not monotone, so replicas that only merge cannot compute
  it (from the converse of CALM); under a partition no system is both available and exactly once.
* `CoordinatedAttack`: no deterministic protocol over lossy links reaches agreement on attack, and
  attack is never common knowledge.
* `CrashConsensusImpossibility`: no deterministic protocol solves consensus in an asynchronous
  system in which one process may crash (Fischer, Lynch and Paterson).
* `MajorityEpochs`: owners replaced by majorities are unique per epoch; winner rules need a delay
  bound.
* `AtomicCommitBlocking`: an uncertain participant of two-phase commit cannot decide.

## Exactly when

* `ReplicaMerge`: two commits made concurrently at replicas merge to a legal serial run exactly
  when they do not clash and at most one spoils the other; monotone commits always do.
* `InvariantConfluence`: coordination-free execution keeps an invariant exactly when the
  transactions are invariant confluent; owned scopes need no coordination.
* `Declarations`: the verdict needs the invariant, not only the footprint; count bounds have an
  exact decidable table.

## Mechanisms, each a refinement

* `HomeLocation`: with one home per occurrence and closed predicate queries, every network run is an
  atomic run.
* `FencedLeases`: claim, lease expiry and fenced effect at the owner refine the atomic take; each
  owner step is a commit; no stuck claims; a timely worker completes.
* `Escrow`: shares spent locally refine the central budget; rebalancing by deduplicated transfers.
* `DelegatedBudgets`: a budget handed down a tree of holders that is made during the run: what all
  below a holder can spend, also after the holder has been cut off.
* `Deduplication`: at-least-once delivery with identifiers is exactly once; unknown activities are
  never rerun; content identity is not occurrence identity.
* `AuthorityRoles`: escrow shares are counting permissions, the owner holds the consume right, a
  fencing epoch is a versioned capability (`current_iff_valid`).

## Across owners, and owners that fail

* `BallotDelivery` gives exact conflict thresholds with retries and
  equivocators, including witnesses with a minimum number of deliveries.
* `ReplySlot` separates the right to publish from the freshness of the
  job. `ReplySlot.Views` gives the least number of labels for detecting
  stale work under a bound on intervening edits.
* `ValidationTickets` characterizes when a shared ticket can authorize
  an old reply. `CarriedRevision` gives a simulation and a case where
  returning the revision with the work also prevents a blocked reply.
* `PeerSupport` characterizes when a locally endorsed claim can be
  traced to direct evidence and what survives on circular citations.
* `PublicationWave` uses atomic occurrence commits to isolate an
  absence race. A reusable right suffices for serial submitters.
  At a shared snapshot any number of them can publish together.

* `JointTakes` considers deterministic processes with separate initial inputs. With unbounded
  delays and one possible crash, agreement and a possible joint take prevent guaranteed
  termination at every surviving participant.
* `NamedTakes` supplies an agreed initial store to a replicated log. Its chosen commands
  realize the joint and local takes. Any two of three acceptors can choose a joint take.
  Two independent logs can both take the same input even when their quorums overlap.
* `AtomicCommitClass`: every atomic commit protocol blocks, over the whole class of protocols.
* `ExactClassifier`: the coordination classifier is exact, and every verdict it gives is
  sufficient.
* `Colocation`: how much must move together for commits across owners to be local; runs with moves
  are atomic runs.
* `DeterministicOrdering`: commits across owners by a deterministic order refine the atomic run.
* `Sagas`: what compensation restores (labels) and what it does not (isolation, identities).
* `LocatedIdentities`: identities qualified by the location that allocates them are fresh without
  coordination.
* `OwnerFailover`, `OwnerFailoverLiveness`, `OwnerFailoverFairness`: majority epochs, state
  transfer and fencing; the chosen log is an executable run; liveness with a stable candidate, and
  from weak fairness.
* `LeaseHandover`: what a new owner does with the leases it inherits.
* `Liveness.FairLeaseService`, `Liveness.EscrowProgress`: every task is eventually done; escrow
  rebalancing makes progress.

## Telling those who wait

* `Notification`: the least that must be told, and the least that must be known of a waiter for it.

## Acting on the world outside

* `CrashAmbiguity`: what must be on record before something is done outside: a mark before the call,
  an outcome with three values, a token of one's own; and what a world that knows the token changes.

The refinements here end in an `Executable` sequence of `OccurrenceCommits.Waves`, or for leases
in an atomic take; `OccurrenceCommits.CommitProtocol` lists the runtime models that do.
-/

@[expose] public section
