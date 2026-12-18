# Sharing knowledge without losing the source

Two research groups make local observations, consult different interpreters and
occasionally work on the same experiment. The programs ask what else has to be
true before they may combine, publish or reuse an answer.

## Run

From the parent `observable-realization` directory, using a CeTTa build
that provides tMeTTa and tcalc:

```sh
cetta --lang tmetta --profile native shared-instrument.metta
cetta --lang tmetta --profile native discover-trials.metta
cetta --lang tmetta --profile native perspectives.metta
cetta --lang tmetta --profile eager perspectives.metta
cetta --lang tcalc ../metagraph-transform/reviewed-correspondence.tcalc
python3 -B check_perspectives.py --cetta "$(command -v cetta)"
```

With no executable, `python3 -B check_perspectives.py` runs the independent
finite enumeration only. With it, the checker compares every top-level result,
including multiplicities and edits, then changes one field at a time through
all 4,096 availability patterns in each evaluation profile. It also checks
private and joint decisions, resumptions at different budgets, and both
terminal stores of a race. A result line left as unevaluated syntax does not
pass for the answer it was supposed to compute.

## A two-minute experiment

Run [shared-instrument.metta](../shared-instrument.metta) in either tMeTTa
profile. The input has two kinds of records: a graph with repeated labelled
ports and a back edge, and a table of paired instrument readings. West sees
the first channel. East sees the second. Look at sample `r01`:

| Visible readers | Shares an address with node 0? | Can we still read the original? |
| --- | --- | --- |
| West and East | No: East saw 1 | Yes, `(0,1)` |
| West alone | Yes | Yes, `(0,1)` |
| West and East again | No | Yes, `(0,1)` |

The rows describe interpretations. The program never replaces the source
with either channel. Try swapping the projection in a `Reader` fact.
The final experiment replaces the two observers with one which replies
twice and another which never replies. Two replies are not one from each.
The conservative contract requires at least one active reader and one
value for each input at each reader. A definite disagreement suffices for
`Distinct`; without either kind of evidence the result is `Unknown`.
The harness checks all ordered pairs of six records and one missing key
under all four subsets of the original readers, in addition to the script.

[reviewed-readings.metta](../reviewed-readings.metta) uses only facts,
matching, equations and live edits. The same program also runs under HE,
HE-DTT and extended PeTTa. A matching color can return before authorization
does. A historical grant stays readable after the source goes offline.
The optional portability check accounts for different renderings of an
empty answer bag and of successful edits. It compares each query's
multiset, not the order in which different engines enumerate it.

```sh
python3 -B check_perspectives.py --cetta "$(command -v cetta)" --portable
```

## Five experiments in one changing collection

1. **The archive.** Three people report one payload. Two share a location.
   Two named programs interpret it differently. Ask for the payload, the
   attribution, or the reading and notice that these are different keys.
   The equation under `Script` is readable before it is installed. The
   references attached to a mathematical statement describe its claimed
   grounds; their presence does not prove the statement. Opening the scoped
   program with an argument succeeds; omitting its dependency fails.
2. **The scientist.** Six fields have two providers. The columns in
   `Combinations` are unrestricted choices, same-provider choices by
   enumeration, and the same count computed by grouping before combining.
   The latter two agree: 2, then 1, then 0. Each matching fair-bit pair
   favours early commitment 2:1, assuming equal prior mass, a fair retained
   bit and fair independent resampling in the alternative model. A
   separately reviewed alignment supplies a mixed pair that refutes early
   commitment in this model. An out-of-alphabet observation is an anomaly.
3. **The community.** A method is selected only when it is correct for every
   possible two-bit state agreeing with the observer. Each observer alone
   has an objection to each choice. Together they choose one method.
   This does not grant permission to use it. The dawn/noon/night example
   separately distinguishes agreeing in pairs from sharing one time.
4. **The reflective reasoner.** A held program, an already forced computation
   and a not-yet-forced one see different things across an equation edit.
   The current method for the other perspective stays usable. The approval
   applies to a particular mapping installation, not merely its endpoints.
   Revalidation checks the recorded proof of a historical publication; it
   does not send anything again. This example uses local data, not a network
   protocol or an authentication mechanism.
5. **The open population.** At stage n, translators with indices below n
   have retired. A finite search can return a residual search carrying its
   next candidate. There is a first live translator in every stage, but no
   finite list works for all stages.

A reviewer may restore permission for the *same* mapping in this program;
a different installation has a fresh identity. The test deliberately
separates that policy from continuous occurrence survival.

## Discovering a pairing rather than declaring it

[discover-trials.metta](../discover-trials.metta) starts with two complete
logs of four trials each. It assumes one local name per trial, an unknown
bijection of the names, and reliable calibration on the selected fields.
Each heading `(Use b p s)` selects batch, phase and stamp by its three bits.
These fields are deliberately separate from the outcomes.

```metta
!(infer partner w00 (Use 1 0 0))       ; Open
!(infer posterior w00 (Use 1 0 0))     ; (Certain (Early 2 3) e10), also via e11
!(infer partner w00 (Use 0 1 1))       ; (Certain (Partner e10) e10)
```

Try these calls after the definitions and before the corrupted calibration
test at the end of the example. `Certain` means agreement across all compatible
pairings about the **conditional answer**, not certainty about the hypothesis.
Both possible partners predict an equal pair; two routes to 2/3 are not
two independent pieces of evidence. No prior over pairings is implicit.

1. For each visible calibration signature, count the trials in both logs.
   Different sizes mean `Anomaly`, even if the trial of interest has a match.
2. With balanced groups, every partner in the same group occurs in some
   complete bijection. Invoke the chosen observer on those partners.
   A missing measurement gives `Unknown`, a non-bit `Anomaly`, and
   disagreement between possible answers `Open`.
3. Enumerate the eight field sets. Among sets that settle the question,
   try removing one field at a time. On consistent data this finds all
   inclusion-minimal explanations. Batch or phase plus stamp settles the
   posterior for `w00`; any two fields identify the partner.

The checker enumerates **all 24 bijections** independently, including
the inconsistent log. It tests all four target trials, all eight field
sets and both observers. This is a noiseless, complete-table experiment.
Incomplete logs, noisy calibration and partial many-to-many alignments
need a different feasibility test.

### Why two independent invocations?

The saved collection in `saved-pairs` carries constraints. On the tested
build, reflecting it twice compares each of `e10` and `e11` only with
itself. Two independent executions of `reply` expose the disagreement.
For a fixed, nonempty block of n candidates, any connected comparison
graph suffices to decide unanimity for all observers. The `star` query
compares one eligible starting point with the other n−1. `(Spread 3 2)`
means three comparisons of which two disagree. A nonmember cannot anchor
the test. This bound counts comparisons only, not the database work.
The script uses two independent calls for `dissent`; it does not treat an
unverified starting point or empty block as a certificate of agreement.

## What the proof preserves

* [The joint-program check](../JointPrograms.lean) computes the least forced
  pairs on a finite interface. A faulty action and a missing authorization
  fail separate tests. The proof covers *all* finite sequences of the
  declared partial actions, not just the printed examples.
* [The scoped transfer check](../../metagraph-transform/ReviewTransferCheck.lean)
  runs the higher-order publication semantics. The match, demand and
  original writer are retained. The added questions read the current review.
  A saved body is not permission. An adaptive review can compile to
  minimal supports precisely for a monotone verdict. The script compares
  the compiled and direct answers on 202 binary decision trees in four
  stocks, including inconsistent repeated tests. A rejected optimization
  keeps the original query. The [textual race](../../metagraph-transform/reviewed-correspondence.tcalc)
  exercises the same distinction on the executable; it is not the definition
  of the Lean semantics.
* [The lab program](../perspectives.metta) uses ordinary equations, spaces,
  higher-order matching and delayed evaluation. Interpreters are open
  to revision. The input is a model of knowledge, not a way of authenticating
  participants or executing arbitrary third-party code.

## Withdrawing evidence from a prepared join tree

[JoinObservations.lean](../JoinObservations.lean) runs the existing
ordered semijoin reduction. The example uses eight providers, six fields
and one to four copies of each reading. The query requires the same
provider throughout. First compare the entire ordered enumeration
before and after preparation. Then ask eight withdrawal questions, using
the same prepared buckets with new row weights. The test compares each
answer with direct filtering and an independent formula from the input.

At four copies there are 200 input rows including provider records and
32,768 proofs. Removing one reading leaves 31,744 proofs; withdrawing
a provider leaves 28,672. The reported preparation work is the existing
abstract table cost, not a hardware measurement. Only the reference
checks enumerate the proofs. Inserting a new row may require index repair.

## Counting reports with overlapping justifications

[route-counts.metta](../route-counts.metta) constructs two populations with
the same answers to every one- and two-reader query. Both give three
answers for any pair. All three readers together cover three reports in
the first population and four in the second. Deleting one of three
admissions for a report may leave every answer intact. Deleting the only
one does not.

[route_counts.cpp](../route_counts.cpp) compares eight reference plans. The source is an array of report occurrences, each with three
different reader IDs. A query asks how many occurrences are covered by
at least one requested reader. The baseline scans the array; the indexed
plan probes occurrence buckets; the packed plan performs a semijoin on
report IDs by OR-ing reader bit vectors and counting the surviving IDs.
The memoized plan keeps up to 4,096 query answers over the packed index
and checks per-reader revisions. The fixed pair plan uses singleton and
pair counts and scans the array for wider requests. The adaptive variant
builds the packed side index only when the first wider query arrives.
The pair methods use the same mathematics on narrow queries.

The dense triple plan adds a counter for every distinct triple. The slice
plan keeps one additional pair table for reports served by a recurring
reader. It scans for the first triple request, looks for a common member
of the first two, and builds its table from the **current** source. On
the first miss it switches to the full packed fallback. The guess controls
cost, never the validity of an answer. The recurring workload alternates
arbitrary pairs and triples sharing one reader; the plans do not get the
identity of that reader from the generator.

The proof in `AlternativeCoverage` is uniform in question width: if every
subquestion is allowed, union counts and nonempty intersection counts
determine each other. The measured kernel specializes to widths two and
three. The original rows are kept by every plan. This is not a benchmark
of a language engine or a claim that the C++ implementation is verified.

```sh
g++ -std=c++20 -Wall -Wextra -Werror -O3 -march=native -DNDEBUG route_counts.cpp -o route-counts
python3 -B measure_routes.py ./route-counts --trials 256 --samples 5
```

Omit `--samples` to run correctness tests without Linux hardware counters.
Each measurement follows full output comparison against the scan. Timed
runs are fresh processes; [route-counts.txt](../route-counts.txt) records
the processor, build settings and the measurement boundary.

| 131,072 reports, varied pair requests | Replacements | Packed (M instructions) | Adaptive (M instructions) |
| ---: | ---: | ---: | ---: |
| Build and one probe | 0 | 11.68 | 15.70 |
| 16,384 | 963 | 37.88 | 18.54 |
| 65,536 | 3,855 | 116.49 | 27.05 |
| 131,072 | 7,710 | 221.30 | 38.39 |

On the longest pair workload the adaptive plan used 524,800 peak requested
buffer bytes versus 4,587,520 for the packed plan. The scan used only
393,216. Counting precomputation is worthwhile here, not universally:
the memoized plan used fewer instructions on the hot-key case, the packed
one won when every third request was wider, and for brief workloads even
a small triangular table can dwarf the source.

| 131,072 mixed requests, one recurring reader | M instructions | Peak buffer bytes |
| --- | ---: | ---: |
| Packed index | 239.98 | 4,587,520 |
| Adaptive pairs, general fallback | 153.90 | 4,719,104 |
| All triples | 48.23 | 11,578,880 |
| Inferred slice | 47.26 | 655,360 |

These totals include 7,710 replacements. The slice takes 5.08 times fewer
instructions than the packed index with one seventh of its buffers, but
uses nearly as many instructions as dense triple counts. Its advantage
over that method is memory (17.67-fold). There is no fourfold gain in both
metrics against the strongest comparator. On unrestricted triple requests
in the wider workload the packed plan still wins. The theorem
`extra_iff` characterizes the additional information for one recurring
member given all pair answers; `ThreeLabels.fixed_width` refutes using
the same slice for all triples, even with exactly three labels per row.

## Where the ideas come from

The schema construction uses [functorial data migration](https://arxiv.org/abs/1009.1166)
and [attributed C-sets](https://arxiv.org/abs/2106.04703). Keeping a claim
about a relationship distinct from the relationship it discusses has
precedents in [RDF reification](https://www.w3.org/TR/rdf12-concepts/)
and [PROV](https://www.w3.org/TR/prov-dm/). Distributive evaluation uses
[provenance semirings](https://www.cs.ucdavis.edu/~green/papers/pods07.pdf).
The [metatheory](../../../papers/metatheory.tex) distinguishes these sources,
existing formalizations, new comparisons and their limits.

The one-way boundary separating the sources and the common interpretation
uses the [collage of a profunctor](https://arxiv.org/abs/1602.03501).
The decision-tree check specializes the [extremal-leaf test](https://www.kdd.org/exploration_files/potharst.pdf).
For consistency across views, compare [compatible local distributions](https://arxiv.org/abs/1102.0264)
and [positive-semiring relations](https://arxiv.org/abs/2009.09488).
The calibration calculation uses the [discernibility idea from information tables](https://cdn.aaai.org/KDD/1995/KDD95-034.pdf)
and the [likelihood principle](https://warwick.ac.uk/fac/sci/statistics/apts/students/resources-2122/statinfer_lecturenotes.pdf).
The experiments do not claim a new general database or sheaf theorem.

### Evidence and failure cases

The references above supply mathematical methods. The left column names
the project structures reused here; the middle gives the result of combining
them in this development. The last column identifies the control against
a stronger reading. Names are relative to the modules imported by
[SharedInterpretations](../../../lean/mettapedia/Mettapedia/Languages/MeTTa/PrimeComparisons/SharedInterpretations.lean).

| Starting point | Checked comparison | Why the limit matters |
| --- | --- | --- |
| Metagraph slots, schema paths | `SourceCollage.universal`, `JointInterpretation.coarsest` | Identifying two slots can merge their owners. A split needs finer data. |
| Binding clones and equation models | `ScopedAmalgamation.interpret_operator` | Substituting for an outer name cannot capture a received one. |
| Transport, holonomy and partial actions | `SharedActions.exists_iff`, `accepts_iff` | An enabled operation can identify two local witnesses. |
| Proof carriers and indexed families | `Permit.sequential`, `Review.forgets_iff` | The same reported value can require distinct grants. |
| Trial dictionaries and two-probe clients | `TrialCorrespondence.partner_iff`, `TrialPrediction.batch_suffices` | One partner can be uncertain even when all conditional posteriors agree. |
| Comparison graphs | `PartnerComparisons.cuts`, `all_predictions` | A diagonal pairing misses two distinct partners. |
| Rational conditioning | `FiniteBayes.reuse_iff` | Reintroducing a hypothesis can separate previously identical updates. |
| Contextual identity and erasure | `SharedIdentity.revision_iff`, `SharedTransport.encoding_iff` | Even all individual calibrations being injective need not allow a stable code. |
| Ordered join trees | `OrderedJoinTree.survivors_exact`, `indistinguishable` | One grant can disable several branches at once. |
| Positive provenance and indexed views | `counts_exact`, `ProofProfiles.completion` | Counts need whole dependency sets; locally finite realizations need not have a finite common history. |
| Adaptive reads and scoped transfers | `PositiveReads.check_exact`, `Programs.retained` | Adding a preferred reader can invalidate the claim that a substitute served. |
| Projection of histories | `ReportedIdentity.withdrawals_iff`, `NativeRun.old_witnesses` | Seeing a name again need not certify continuous survival. |
| Streams and unlabelled membership | `IncidenceBehaviour.traces_of_shadows`, `serial` | Forgetting the labels loses distinctions between streams and need not validate a circular proof. |

## Rebuild and audit

From `lean/mettapedia` in the repository:

```sh
lake build +Mettapedia.Languages.MeTTa.PrimeComparisons.SharedInterpretations
lake env lean -DwarningAsError=true scripts/audit_shared_interpretations.lean
lake env lean --run ../../examples/observable-realization/JointPrograms.lean
lake env lean --run ../../examples/observable-realization/JoinObservations.lean
lake env lean --run ../../examples/metagraph-transform/ReviewTransferCheck.lean
```

The audit traverses the proof dependencies of the study's declarations.
It is separate from the runnable examples and the native reference code.
