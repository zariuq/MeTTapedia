module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Triangle
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.QueensOrder
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.QueensFrontier
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.QueensObservations
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.QueensPartial
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.QueensRows
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.QueensWake
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.NamedSearchEvidence
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.FiniteInterpretations
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.ExtractedMethod
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.MapQuestions
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.FilterMap
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.FirstWitness
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Retune
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.FilterWitness
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.SharedFilter
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.QueensFirstWitness
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.VectorPositions
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.TileLayouts
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.NamedTemplates
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.TileCounts
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.PartialSelections
public import Mettapedia.Languages.MeTTa.Relay.SelectedMethods
public import Mettapedia.Languages.MeTTa.Relay.GroundedCases
public import Mettapedia.Languages.MeTTa.Relay.ComputedMotive
public import Mettapedia.Languages.MeTTa.Relay.PaidSnapshots
public import Mettapedia.Languages.MeTTa.Relay.Reproof
public import Mettapedia.Languages.MeTTa.Relay.SelectiveReproof
public import Mettapedia.Languages.MeTTa.Relay.ReproofCost
public import Mettapedia.Languages.MeTTa.Relay.PrivateSearch
public import Mettapedia.Languages.MeTTa.Relay.JointReview
public import Mettapedia.Languages.MeTTa.Relay.DependentGuard
public import Mettapedia.Languages.MeTTa.Relay.LocatedChoices
public import Mettapedia.Languages.MeTTa.Relay.FirstReply
public import Mettapedia.Languages.MeTTa.Relay.PricedQueries
public import Mettapedia.Languages.MeTTa.Relay.LocalDemand
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualLocalSpecialization
public import Mettapedia.Machines.AdaptiveTurns
public import Mettapedia.Languages.MeTTa.Relay.SequenceActions
public import Mettapedia.Languages.MeTTa.Relay.ModelEdits
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Append.Source
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Append.Operational
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Append.Intensional
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Append.Extensional
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Append.Joined
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Log2.AdmittedBySetSolution
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Arith.Binary
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Arith.NaturalPrograms
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Arith.Oracle
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Stream.AdmittedBySetSolution
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Stream.Joined
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Stream.Hyperset
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.GradedIdentity.Typed
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Reverse.Program
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Reverse.Joined
public import Mettapedia.GSLT.Dynamics.DemandAgreement
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Demand.NeedInstance

/-!
# The three faces of a candidate, on a curriculum of small programs

A candidate has three faces: what runs, what is typed, and what a thing is as a set. The
modules collected here treat small programs on all three and prove the links between them.

* `Triangle`: a triangle of three faces from three maps built separately, with their
  agreement as a hypothesis to prove.
* `Queens`: for a fixed call, answer positions correspond to placement derivations.
  Their boards give the geometric solutions exactly once for each standard size.
  Duplicate successful choices witness the loss when only a set of boards is kept.
  At a partial table the set also includes unanswered proposals. Their
  histories recover the multiplicities of repeated offers. A staged
  record recovers the ordered tree after a change of replies. Among
  pending questions, the ones on feasible completions suffice to
  wake a search for any board. An ordered client can need more.
* `NamedSearchEvidence` starts with named, sorted clauses. The ordered
  answers correspond to nested run evidence, down to the rank of a
  duplicate. A prefix test governs ordered delivery after reordering.
  The same source semantics compares checking each bid with checking
  the final balance of an allocation.
* `FiniteInterpretations` compares requests for partial tables, proofs
  at every assignment and sets of finite models. Interruption preserves
  a partition into accepted, excluded and unresolved regions. A singleton
  domain and a repeated literal separate the three readings.
  `ModelEdits` tracks literal positions and counterexamples through
  partial matchings of clause occurrences.
* `FilterMap` characterizes when a pure filter can move across finite
  branching map. On dropped inputs, output sets require some callback
  result, ordered answers require exactly one, and preserving traces
  additionally requires that sole callback to be silent. Moving a bound
  past an additive callback determines its new value uniquely.
* `Relay.GroundedCases` characterizes sound and complete dependent cases
  on a literal carrier. It relates retained methods at a suspended guard
  to programs after revision and derives comparisons by natural recursion.
  `Relay.ComputedMotive` proves when moving an open subject into a
  motive preserves a written goal. Identifying variables can change a
  branch while it preserves the question at the original subject.
  `Relay.SequenceActions` relates a fold's two binder orders, derives
  the condition for preserving all postconditions and separates
  agreement on answers from agreement on suspended code.
  `Relay.PaidSnapshots` connects compiled visits to source equations.
  Two continuations can share a pause without sharing subsequent charges.
  A model family permits reuse exactly when it remains inhabited and
  each revised equation can reproduce the visible continuation.
  `Relay.Reproof` gives the exact users of a saved declaration.
  Under positive dependencies the rebuilt group is independent of
  the order requested. An absence can require a final joint check.
  `AdaptiveTurns` compares a prepared slice with the stores visible at
  its granted turns. The same charge and keys can hide an intervening
  edit. Repair resumes from the first changed read.
  `FirstWitness` relates short-circuit search to evidence at the first
  successful position. Prefix keys are the least sufficient observations
  for independent replies. Laws can determine an unread reply.
  `FilterWitness` characterizes when a presence query on an eager filter
  can stop at the first positive reply. Possible answers, multiplicities
  and ordered answers with traces give three different criteria.
  `SharedFilter` threads a world through consumers and later alternatives.
  A one-item test with arbitrary outgoing state characterizes when a
  suffix can be discarded after a hit. For pure calls the skipped
  suffix also determines the exact savings at any per-item prices.
  `QueensFirstWitness` stages the scoped guard one occupied row at a time,
  preserving ordered placement answers at every unfolding depth. The first
  attack determines both the sharp depth bound and the observations needed
  to reuse the guard.
* `VectorPositions` classifies natural operations on indexed vectors by
  the unique positions they read. A prefix can survive an input or program
  change exactly when the selected entries agree there. Sets can lose
  multiplicities even when observed after each delivery.
  `Relay.SelectedMethods` relates conditional induction hypotheses to
  ordinary indexed elimination and characterizes answer-preserving edits.
* `TileLayouts` proves that comparison of every pair forces a permutation.
  Inserting a blank gives a bijection. The multiplicity of a board is
  exactly the multiplicity of the template for its blank. A total count
  cannot establish this property.
* `NamedTemplates` resolves open rows, proves that acceptance characterizes
  head generality and action under substitution, and derives exact coverage
  from the named comparison query. A fixed assignment also determines the
  ordered offers, proofs at those positions and survival of duplicate ranks.
* `PartialSelections` asks when unfinished inputs permit reuse. Connected
  components determine feasibility. A problematic unknown has completions
  with opposite outcomes that differ only there. The gradual study retains
  settled regions and completes to precisely the agreeing inputs.
* `Append`: the append of two lists of numbers, run by its two equations, typed in the
  judgment, and defined on sets by recursion; `Append.Joined` proves that the three agree and
  that the triangle is not exact.
* `Log2`: a function whose recursion is not structural, admitted with its written equations on
  the evidence of its solution in sets; closed expressions run to numerals, and the three faces
  are joined in a triangle that is not exact (two inputs, one value).
* `Arith.NaturalPrograms` connects the guarded arithmetic clauses to
  primitive recursion, including multiplication in either order and
  calls with a changing pair of arguments.
* `Arith.Binary`: positive and natural numbers in binary as declared datatypes over the object
  package, with the successor, the sum digit by digit with its carry, the product and the
  value maps into the unary numbers, each by written equations; the list is admissible with a
  set model, the equations are typed computation rules, and in the model the value of a sum
  or a product is the sum or the product of the values.
* `Arith.Oracle`: the sum and the product computed natively, as an admitted oracle library
  whose meaning is the declared semantics read through the value maps; Lean's natural numbers
  as the model of the backend meet it, a derivation of the judgment and the backend give the
  same numeral, and the agreement of the compiled backend with the model is an explicit
  hypothesis. A backend off by one at a large value meets neither.
* `Stream`: an endless stream as a function from positions, admitted with its written equation
  on the same kind of evidence; among the finite lists the equation has no model.
  `Stream.Joined` reads a stream through its observations, which stop although the stream does
  not, and joins the three faces under its stated model hypotheses. `Stream.Hyperset` records what the hyperset keeps of a
  running program, the branching (`Stream.branching_kept`), and what it forgets, a duplicated
  edge (`Stream.multiplicity_forgotten`) and the length of a cycle (`Stream.shape_forgotten`).
* `GradedIdentity.Typed`: the weight carriers of the shared graded identity declared in a
  package (numbers under a product, evidence counts under a product of packets), their monoid
  laws derived there, with a set model, and the graded program typed as a scoped computation
  whose charges are computed by typed value-to-weight maps.
* `GradedIdentity.Joined`: a graded program whose stored choice is charged once and used
  twice, run by the native weighted machine to a bag of values with coefficients, read as
  annotated occurrences of the stored rows, and meaning the weighted bag; the annotated
  occurrences are the occurrences of the typed programs of `GradedIdentity.Typed`. Value
  erasure, the set of values and the linear total each forget something the bag keeps.
* `Reverse`: two reversals of a list, plain and onto an accumulator. `Reverse.Program` runs
  them, with a quadratic and a linear number of steps, and types them, with the proof that
  they agree; `Reverse.Joined` defines both on sets, where they are one function, joins the
  three faces, and proves that the cost is not a function of the set.
* `Demand`: when eager, lazy, and resampling evaluation agree on answers. The general laws
  live in `GSLT.Dynamics.DemandAgreement`, since they hold of any evaluator. Discarding agrees
  over bags exactly when there is one answer, and over supports exactly when there is at
  least one. Copying agrees over bags exactly when there is at most one answer, and over
  supports exactly when the support has at most one element. Several uses of one binding
  follow those two lines. `Demand.NeedInstance` runs the reference machine: a literal demanded
  twice agrees with a resampled demand, a choice of `1` and `2` does not, and an effect leaves
  the value bag unchanged while the event trace differs.
-/

@[expose] public section
