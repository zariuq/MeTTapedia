For the firing relation, the scope of each licence, and the module map,
see CALCULUS.md before choosing a host or an optimization.

A reviewed transfer
===================

A two-argument continuation may publish before withdrawal of a review,
but not after it. Neither order deletes the original readings.

  cetta --lang tcalc reviewed-correspondence.tcalc

For the independent check of both terminal stores and 32 variants, see
../observable-realization/perspectives/README.md. The Lean program
ReviewTransferCheck.lean tests scoped publication and adaptive review
programs in the formal model; it does not parse the textual example.

Metagraph Transform conformance vectors
======================================

From the MeTTapedia Lean project directory, after building the imported
modules with Lake:

  lake env lean --run ../../examples/metagraph-transform/Check.lean ../../examples/metagraph-transform/vectors.json

The JSON contains observations, not a proposed tcalc grammar. The Lean reader
parses the term strings, constructs intrinsically scoped terms and calls the
actual matcher. A native or reference adapter can consume the same file.
No such adapter or native speed result is assumed here.

Moves. Both selected occurrences are paths in the supplied root. A pair has
two ports numbered 0 and 1; a lambda has one port, 0, and binds one variable.
(v 0) is the nearest binder. The two depth fields are checked, not inferred
from the length of the path. Capture arguments must be distinct variables;
use arguments need only be well scoped. The expected term is the entire root
after the occurrence-local edit. JSON null means refusal, not an empty term.
Malformed input is an error in the vector, not a passing refusal.

Swaps. The starting roots are (pair seed seed) and marker. Action 0 takes
the left seed, reads marker, tests that marker occurs once, collects its
address, tells blue=blue, and makes blue at its take. Action 1 does the same
at the right port with red. The finite checker verifies joint consistency,
write separation, and surviving selections/guards in both orders. The two
different actions yield (pair blue red) with the marker unchanged. Their
accumulated equations have the same models, not the same insertion history.
Supplying an action twice is not a swap licence.

Collections and firings. Run the independent inputs with:

  lake env lean --run ../../examples/metagraph-transform/CollectionCheck.lean ../../examples/metagraph-transform/collections.json

selections compares a bag of residual bags, not a set: consuming two equal
copies in opposite orders gives two witnesses. lookups goes inside a host
atom and asks either for a member of a closed bag/set or for an operand of
a sequence. setEdits asks how many raw positions can safely stand for one
logical set member and separately checks the replacement's extensional
result. The raw members a,a cannot be replaced correctly by editing just
one of them. comms compares residual processes of exact-channel communication.
programs distinguishes failure of the supplied termination ranking from a
nonconfluent ground program. Ranks are natural numbers per atom, defaulting
to one; a bud of rank three may be rewritten to two leaves of rank one.
schedules checks both one
specified order (null means refusal) and whether all its permutations can
run and agree at every subset of events. Here events 0 and 1 consume their
own occurrences, and event 2 needs a remaining witness to publish an alarm.

Trace classes. Run from the same directory:

  lake env lean --run ../../examples/metagraph-transform/TraceCheck.lean ../../examples/metagraph-transform/traces.json

The fixed policy allows only the two different takes to exchange. The live
policy also allows an alarm to cross a take when a different witness remains
in the state at that particular prefix. pairs compares both equivalences
and both outcomes (null means failure to complete that word). layers checks
one real witness per fixed class at the requested depth, not a particular
enumeration order. counts compares full and reduced frontier sizes for
independently consumable occurrence IDs. weights supplies per-event prices
and checks the full total and the weight of each surviving class. rightBefore
is used while the left token exists, rightAfter once it is gone. A class
with weight zero still has a witness. No speed threshold is implied.

Stored rules. Run from the same directory:

  lake env lean --run ../../examples/metagraph-transform/ReflectionCheck.lean ../../examples/metagraph-transform/reflection.json

programs supplies literal atom inputs, code addresses, read and write grants,
and a finite supply of fresh root IDs. Expected firings include their code
origin, ordered input and output slots, each collected set, and the complete
resulting data contents. Equal successor values do not erase witnesses.
captures selects a member below an atom, tests a count, and captures one
Unicode scalar in each permitted span; offsets count scalars, not bytes.
Both scan and indexed routes must match the supplied observations. wires
checks successful and malformed rule data at the given nesting depth.
edits verifies a sequence of live and pinned calls, with read and write
permission checked separately. After a denied edit the driver deliberately
queries the retained original store.
These fixtures describe observations, not a new Transform surface syntax.

Open collections. Run from the same directory:

  lake env lean --run ../../examples/metagraph-transform/OpenRestCheck.lean ../../examples/metagraph-transform/open-rests.json

moves compares scoped capture and use in separate binder contexts. null
means the particular transfer refuses; it does not mean all future
fillings must refuse. edits compares editing an extensional set before
and after substitution and supplying a suffix, including refusal versus
success. queries compares the complete collection, count and existence
with the observations on the known prefix. sites enumerates typed reads
and replacements between two lambda bodies under the supplied permission.
It checks the resulting list without dropping repeated occurrences.

A contained-world move can be lowered to one replacement of the
enclosing bag. Run the separate native fixture:

  python3 check_contained_world_move.py CETTA_BINARY

The fixture checks the inward/outward round trip and whole-world drop,
observes the untouched equal neighbors, and refuses the pair of overlapping puts
without changing the original. It uses a specialized bag rule; it does
not execute the general Lean set or sequence procedure.

For closed rho with nested parallel compositions and real binders:

  python3 check_rho_nested_native.py CETTA_BINARY

The portable records in rho-nested-native.jsonl include three physical
layouts per process, the direct participant count, and residual classes
at one and two COMM steps. The gate checks the complete native LTS and
bounded canonical and rotating runs. Two equal sends can supply two
witnesses for one LTS successor. Waiting bodies and quoted redexes
cannot fire. The continuation under a second binder must retain its
original reference. A reduction-limit warning is not quiescence.

To regenerate the data from the Lean project:

  lake env lean --run ../../examples/metagraph-transform/RhoNestedNativeCheck.lean

The generator checks the direct bag reaction against the executable rho
engine, including multiplicities. It uses the established mrho printer
and the proved lexicographic canonical form. The native checker needs
only the generated data; it does not run Lean or claim to expose native
participant IDs.

To compare direct selection with the compiled soup's actual firings:

  lake env lean --run ../../examples/metagraph-transform/RhoCompiledTraceCheck.lean

This Lean gate replays two heating orders in six closed processes. Every
silent prefix leaves the source readback unchanged. After heating, the
compiled rule and direct selection give the same bag of answers. The
gate checks the exact participant and fresh result coordinates, refuses
already consumed participants, and checks both orders of a disjoint
pairing with the unselected occurrence unchanged. A different pairing
can give a different result. An eligible pair can also communicate before
an unrelated nested bag finishes heating. The spine weight counts
structural firings exactly; it does not count matching work or compare
runtime speeds.
This is not a native execution of the emitted contextual rule text.

A separate native fixture applies an equation before and after a nested
bag edit. From this directory:

  python3 check_nested_bag_equation_application.py CETTA_BINARY

It checks both Extended dialects and both native match backends. The
published edit changes the first operand from left to right. The reached
equation space then has two matching right declarations, so both results
and both effects survive. The old literal arrangement refuses; editing
the old slot leaves the moved member at its new path. Equal copies still
produce two distinct paths. These observations do not authenticate a
historical occurrence map.

A configured private checked-equation build can additionally compare
the actual visitors/openings without changing the guest output:

  python3 check_nested_bag_equation_application.py CETTA_BINARY --checked CHECKED_BINARY --scratch SCRATCH

Both binaries need their library assets available. The gate requires
positive coverage of the two calls in the separate rule space and
reports uncovered events from the surrounding program separately.

For a retained call whose first equation body performs the nested edit:

  python3 check_nested_bag_equation_retry.py CETTA_BINARY

The pending alternative keeps the selected right argument but reads
the current left operand in its body. A new call instead selects the
left equation. The first-demand case checks effects as well as answers:
`once` must not run the unused second body. The separate HE error-prefix
fixture allows the work needed to find a later success, then requires
that demand stop at that success. An extra effect fails this gate even
when the returned answer matches and the source observer agrees.

The HE error fixture also checks the all-error case: both attempted
error effects are needed to establish exhaustion, then the earliest
error is returned. The proof-side `PreferredFirstAnswer` adapter
retains that provisional error in the existing cursor across a
budget pause. An interruption is not exhaustion and cannot publish
the saved error as a finished answer.

The private prototype in `he-first-equation-demand.patch` builds with
`CETTA_HE_FIRST_DEMAND_PROBE` defined. Setting the same environment
variable to 1 enables the probe only on Extended HE's otherwise
materializing native first-demand path for a stored equation call.
It uses the original owned driver and closes after an accepted return.
The plain build and other dialects have no new route.

  python3 check_he_first_equation_demand.py PROBE_BINARY --control CONTROL_BINARY

The controls include complete demand inside a cut body, an open caller
binding, an answerless effect, a shared state write, and two fuel limits.
The latter distinguish a cutoff after a provisional error from a never
entered suffix after success. The active instruction measurements are
in `he-first-equation-demand-active.tsv`; the dormant 227-case screen is
in `he-first-equation-demand-ordinary.tsv`. An atomic provider advance can
still perform work before delivering its return; the probe does not
retract that work. It is not a request to change the default.

`he-first-equation-prepared.patch` follows the first-demand patch.
Building also with `CETTA_HE_FIRST_DEMAND_PREPARED` lets an unmetered
first-demand call try the existing single-result compiler. A cheap
leaf-body hint only decides whether to try. The compiler must still
admit the live call; declining it executes the same pull path. Setting
`CETTA_HE_FIRST_DEMAND_PREPARED=0` retains the pull-only control.

  python3 check_he_prepared_first.py PROBE_BINARY

The replacement fixture changes the same call from scalar to branching
and back within one surrounding evaluation. The full route establishes
the reached order; both first routes must use the live body and skip
its later effect. The prepared instruction ledgers contain the measured
leaf hint and the rejected head-only attempt, plus the dormant screen.

`native-borrowed-child-words.patch` follows
`native-planned-window-loans.patch`. It reuses the source expression's
child word during projection into the native universe. Matching and
ordered publication are unchanged. The cost ledger compares initial
uniform and mixed terms, a wide write round, and a one-atom chain.
The discarded bulk-interner trial is retained in the pilot ledger.

  python3 check_native_child_projection.py REFERENCE_BINARY NATIVE_BINARY

The optional fault image verifies that native term-admission failure
preserves the already published suffix. The C accessor control checks
empty, shared, and wide child words, reacquiring the loan after source
growth. The ordinary-cost replay uses the combined HE and native
storage patch stack with its opt-in paths disabled.

`native-ground-ownership-probe.patch` follows the borrowed-child patch.
It is a private build experiment, not a recommended runtime option.
Build the relevant units together with `CETTA_TCALC_HOSTED_TERMS_PROBE`.
In that build the environment value `1` starts with a native ground
interner; `late` uses it only for new ground terms once parsing is done.
Locals and unknowns still have their ordinary scoped representation.
A local handle owns planner metadata; the native id chooses ground
identity. The late route first preserves any older parsed handle for the
same key. Lazy projection of older syntax uses that same handle.

The observer linked around `tc_terms_new_hosted`,
`tc_program_attach_ground_owner`, and `tc_terms_free` checks the actual
private table and can turn off the late route's old-alias check:

  python3 check_native_ground_ownership.py REFERENCE_BINARY OBSERVED_PROBE

The linked wrappers are in `native-owned-ground-observer.c`. The cost
ledger `native-ground-ownership-cost.tsv` covers both address layouts and
adds fresh names and unused ground rule literals. In this experiment,
eager ownership pays for the unused literals, late ownership adds work
throughout, and even the dormant probe has a native execution cost.
No probe variant passes a blanket performance gate.

`native-equation-numeric-index-guard.patch` fixes a separate
stored-equation counterexample. An indexed HE comparison of a compound
with a nested float can accept a different native representation. The
exact key cannot certify a miss. The affected compiled query declines
to the interpreter, which supplies the dialect's ordered observation.
PeTTa's stored numeric kinds are not conflated.

`native-resident-equation-facts.patch` follows that guard, using
native head snapshots in the compiled equation client. Building with
`CETTA_TCALC_RESIDENT_FACT_PROBE` enables an isolated comparison.
The environment value `1` retains native occurrence IDs, prepares
existing posting keys, and reads only candidate fields at matching.
`eager` uses the same native intake but transfers whole facts upfront.
Omitting the setting keeps the original preparation. Source kinds or
observations the resident route does not certify keep that preparation.
Cached IDs are checked against the live owner's storage and collection
generation; neither a fresh operation nor the ordinary evaluator needs
to read through this path.

  python3 check_resident_equation_facts.py GUARDED OBSERVED --scratch SCRATCH --unguarded OLD
  python3 bench_resident_equation_facts.py GUARDED PROBE --scratch SCRATCH --cpu CPU --output LEDGER

The observed image builds the module with
`CETTA_TCALC_RESIDENT_FACT_OBSERVER` as well, and links
`native-resident-fact-observer.c`. The control checks the complete
ordered word, edit refresh, unsupported input and an actually recycled
term slot. `native-resident-equation-cost.tsv` prices loading, cold
and warm preparation, repeated edits, and a dense control separately.
Selected bindings can still enter the planner's value representation.

`native-resident-equation-adaptive.patch` adds the experiment's
`adaptive` setting. It first checks for open facts before walking the
captured payloads deeply. If a query actually needs the whole captured
relation, it materializes it once using the existing planner values,
keeps the occurrence order and posting positions, and uses those values
on subsequent reads. A selective query keeps the resident route. Add
`--adaptive` to the checker and benchmark to exercise this setting;
`--adversarial` prices repeated dense reads and a late open fact.
The adaptive cost ledger includes both controls and the field-only
variant. All settings are experimental.

With the same native fact scope, `native-equation-binding-loans.patch`
allows local bindings to keep a native value. It is isolated behind
`CETTA_TCALC_BINDING_LOAN_PROBE`. Set `CETTA_TCALC_LOAN_BINDINGS=1` to
carry the loan through local moves, field selection and suspension
with normal terminal readback, or set it to `return` to try also
sending plain root-only answer words from the native universe. Before a
value becomes a table key it must have its ordinary representation.
An answer outside the current loan scope is owned by the answer arena.

`native-equation-binding-force-cache.patch` adds a bounded value memo
behind `CETTA_TCALC_BINDING_MEMO_PROBE`. Select `memo` for direct
conversion with reuse, or `hybrid` to borrow first and cache only when
ordinary values are required. The subsequent
`native-equation-binding-readback-certificate.patch` keeps a
representation refusal tied to a native generation. It changes only
the choice of readback, never which answers are returned.

  python3 check_loaned_equation_bindings.py ADAPTIVE OBSERVED --scratch SCRATCH --memo-modes
  python3 bench_loaned_equation_bindings.py ADAPTIVE BORROW --memo-candidate HYBRID --hybrid --scratch SCRATCH --cpu CPU --output LEDGER

The checker includes an ordinary match that suspends the local before
another demand materializes the relation, and a caller that removes
the source occurrence after receiving its answer. The benchmark also
compares repeated selection, forwarding and construction, with separate
late-representation controls under `--adversarial`.

The five `native-equation-assembly-*.patch` files add a separate
construction experiment after the binding readback certificate. Apply
`traversal`, `shape-certificates`, `wide`, `separate-gates`, then
`compact`. With `CETTA_TCALC_NATIVE_ASSEMBLY_PROBE` enabled alongside
the preceding resident, loan and memo probes, the environment setting
`CETTA_TCALC_NATIVE_ASSEMBLY=values` constructs only the enclosing
nodes of a borrowed value. Equal child handles can occupy distinct
ports. An interned parent is not an inserted space occurrence.

`CETTA_TCALC_NATIVE_KEYS_PROBE` separately enables a native variant
of the same demand table. The `calls` setting qualifies plain exact
values; `wide` also asks that at least one immediate argument be wide
enough to warrant native use. Both suppliers of an exact value make
the same decision, and the same call is dispatched once. Values whose
representations cannot be keyed this way stay on the ordinary planner
route. The height summary and constructor memo are tied to the source
generation. They certify a shape or remember an interned value; they
never memoize a yield.

  python3 check_native_equation_assembly.py LOAN KEYS_OBSERVED --scratch SCRATCH --wide
  python3 check_native_equation_assembly.py LOAN VALUES_OBSERVED --scratch SCRATCH --values-only
  python3 bench_native_equation_assembly.py LOAN KEYS --values-candidate VALUES --wide --scratch SCRATCH --cpu CPU --output LEDGER

The split-key negative control induces an extra dispatch even when
the printed answer is unchanged. The live edit test installs a rule
for what was previously a constructor. Add `--uncertified` to the
benchmark with the traversal build to measure repeated shape checks,
or `--adversarial` to exercise distinct wide interiors. These are
experimental alternatives, not evaluator defaults.

`ScopedContainedMovementControls` checks a separate proof-side case:
send one of two equal open parcels through a lambda into the sequence
inside one receiver, then transport it back. A raw copy in the same-sort
case would silently change the reference; using a binder of the wrong
sort is refused. Both actual firings typecheck and restore the original
parent. The native bag fixture does not test this scoped construction.

The same Lean controls run an already selected move after an enclosing
sibling edit, after a redeclaration that changes the local binding
context but preserves the focused input, and after independent
revocations of descent, contraction readiness, and writing.

The proof-side ambient mobility controls select one of two equal
capabilities and one of two equal compartments. Both directions
publish one Transform firing two world boundaries down. The controls
also refuse the wrong boundary name, wrong capability, or denied
movement grant. This is separate from the native bag fixture.

The ambient opening controls publish two opens and an entry as three
firings of one Transform program. The second release is consumed in
its actual physical order. The controls also show why discarding the
boundary instead loses the next opener, and why equal unselected
occurrences must stay.

Run the independent placement and publication check:

  python3 check_ambient_native.py CETTA_BINARY

The oracle is emitted by AmbientNativeCheck.lean. Run it from
lean/mettapedia when the imported Lean modules are built:

  lake env lean --run ../../examples/metagraph-transform/AmbientNativeCheck.lean

The native cases lower selected ground slots to ordinary Transform clauses,
with no ambient runtime primitive. They compare the answer, both paths to
the initial shared value, the whole enclosing atom after each attempt, and
the live grant in a separate space. The controls include opening and release,
entry and departure, equal unselected compartments, a wrong or revoked
grant, an irrelevant edit, and refusal to write a sealed enclosure. This
does not test arbitrary ambient search or open terms.

For the scoped entry of an authored language, run:

  python3 check_authored_scoped_dock.py CETTA_BINARY --work-dir WORK_DIRECTORY

The PeTTa compiler elaborates ScopedDock.module and emits a set/every tcalc
program. The parcel keeps its reference to the outer parameter as it crosses
the receiver's binder. In the reached receiver the reference is #2, not #1.
The wrong #1 is also well typed, and the test checks that it is not reached.

The checker compares the completed fact set with CeTTa's bounded positive
saturation. It gives the compiler's data symbols an injective inert encoding.
Only ground disequality requests can introduce evidence; the separate witness
fixture asks a true and a false question. The projection forgets evidence and
requests, not any original conclusions. It does not assert equality of round
counts, cuts, or work. The installed tcalc CLI does not run the
set/every interpretation on a CeTTa space directly.

The test needs a compiler with the private capture context distinguished from
the public capture operation. gslt-capture-context.patch is the isolated
correction; --library can select an already prepared copy of its entry point.
The checker does not patch its compiler.

The authored round trip and the rejected departure use:

  python3 check_authored_scoped_departure.py CETTA_BINARY --work-dir WORK_DIRECTORY

ScopedDockDeparture.module extends the same entry rule. Its companion MeTTa
file supplies the departure's existing typed binding declaration on the
elaborated language. The moved member captures the outer binder, not the
receiver's binder. The compiler's ordinary lowering checks that omission.
The positive trace preserves both the parcel's own binder and the outer
reference. The negative trace reaches the lowering request with a free
reference to the receiver and cannot derive either a lowering answer or
an authored step. Both traces compare the complete public fact set.

For this check, gslt-reach-language.patch separates elaboration from the
existing reachability writer so the checked language value can use that
writer. It leaves the path-based entry point behind the same compiler.
Use --library to select a copy with both compiler patches.

Writing authored artifacts in HE and PeTTa
-----------------------------------------

Apply gslt-capture-context.patch and gslt-reach-language.patch to an
isolated library copy, in that order. Keep that copy as the PeTTa
baseline. Apply gslt-he-writer.patch to a second copy of it.

  python3 -B check_authored_he_writer.py CETTA_BINARY \
    --library CORRECTED_LIB/tcalc_gslt.metta \
    --legacy-library BASELINE_LIB/tcalc_gslt.metta \
    --clock CETTA/tests/tcalc/modules/gslt/Clock.module \
    --work-dir WORK_DIRECTORY

The checker compares complete artifact bytes before running them, and
tests both the good outer reference and the refused binder capture.
It also tests the difference between a guard head and quoted data,
write refusal, and a query cut off before it can answer. The observer
tests select raw search explicitly. They do not qualify the HE path
that calls tcalc to decide whether search by representatives is safe.
With --native-candidate, the three scoped artifacts also run on both
native backends at work cuts before and around completion.

Checking and observing the emitted tcalc source
----------------------------------------------

The separate gslt-tcalc-source.patch follows the writer patch. It passes
the compiler's already-rendered text directly to the existing tcalc
reader. Neither MeTTa evaluator interprets program text or query patterns.
Programs already held as atoms keep the public tcalc interfaces. A
completed search is still required to certify the absence of a witness.
The compiler computes its binder labels, fresh rest names, and closedness
test before handing their values to the literal operations.

  python3 -B check_authored_source_observer.py SOURCE_BINARY ORIGINAL_BINARY \
    --library SOURCE_LIB/tcalc_gslt_observe.metta \
    --legacy-library WRITER_ONLY_LIB/tcalc_gslt_observe.metta \
    --fixtures CETTA/tests/tcalc/modules/gslt --work-dir WORK_DIRECTORY

The source binary needs the native part of the patch. The checker uses
the tcalc CLI for readback, compares unchanged public atom calls,
exercises authored unjoined and uncovered examples in ObserverChecks.module,
and checks the original scoped critical-pair and default-observer fixtures
in both hosts. The optional
--all-observers checks every existing .checks and .observe fixture.
gslt-tcalc-source-cost.tsv records retired user instructions for equal
PeTTa observations, including the cold compiler and a larger readback.

Checking finished CEK graphs
----------------------------

gslt-cek-must-witness.patch follows the source patch. The private
tcalc_gslt_cek_witness module reads a prepared, exhaustive raw graph
without importing the live strategy controller. An unfinished run gives
pending; a completed graph can support an eventual-value verdict or an
avoiding terminal or cycle. The checker verifies the graph reader in both
hosts, including a binder-bearing certificate, and checks the existing
public PeTTa CEK transcript. It does not install a live HE CEK controller.

  python3 -B check_cek_must_source.py SOURCE_BINARY \
    --library-root WITNESS_LIB --cetta-root CETTA

Reusing a representative check within an observation
---------------------------------------------------

gslt-observation-admission.patch passes the resolved policies from an
admitted default representative search directly to the compiler for the
same language value. An explicit search still uses the normal check.
There is no cache across calls.

  python3 -B check_observation_admission.py SOURCE_BINARY \
    --library REUSE_LIB/tcalc_gslt_observe.metta \
    --baseline-library WITNESS_LIB/tcalc_gslt_observe.metta \
    --fixtures CETTA/tests/tcalc/modules/gslt --work-dir WORK_DIRECTORY

The checker compares emitted Clock artifacts, checks raw fallback, and
requires explicit canonical requests to refuse both an unjoined pair
and an uncovered overlap. The two cost ledgers record equal CEK or
observer answers with the older and revised paths.

Read only the evidence an observation consumes
----------------------------------------------

gslt-observation-evidence.patch follows the admission patch. Path,
normal-form and temporal requests retain their needed graph, move,
and monitor records. An ordinary verdict need not build those
projections. The private source reader selects outcome atoms by
literal head after exploration, retaining every selected copy in
order. Interpretation, paid cutoff, and other records are unchanged.
The existing full result remains available.

  python3 -B check_observation_evidence.py EVIDENCE_BINARY \
    --library EVIDENCE_LIB/tcalc_gslt_observe.metta \
    --baseline-library ADMITTED_LIB/tcalc_gslt_observe.metta \
    --fixtures CETTA/tests/tcalc/modules/gslt --work-dir WORK_DIRECTORY

The binary needs the native part of the evidence patch. The checker
compares full and projected paths, cutoffs, normal forms, cycles and
counts, tests repeated open facts, and replays the prepared CCS class
program in both hosts. Add --full-ccs to compile and observe that
fixture end to end in HE.

Direct native propagation and work cuts
--------------------------------------

The separate native-delta-rounds.patch candidate serves the existing
tcalc delta runner from one native set. The host appends in ordinal order
and answers each planned probe in its requested window. The core retains
its candidate unification, semi-naive partition, guards, halt, and work
observer. Takes, tells, whole-store guards, and open initial states remain
outside this candidate. This is not a change to the installed default.

  python3 check_native_delta_rounds.py ORIGINAL CANDIDATE

Use --authored FILE to test a generated set/every program at its cutoffs.
Use --fault FAULTED for the candidate linked with native-delta-rounds-fault.c
and linker wraps for space_match_scan_open and space_add_alpha_keys_batch.
The tests distinguish a paid terminal state from an unpaid reached state.
The corresponding Lean results are Observer.paidTrace_at and
Observer.reached_eq_paid in EvaluationLocalWordMeteredStore.

native-delta-round-cost.tsv records retired user instructions, five trials
per layout and workload. The index-only and tuned variants differ in the
short-window read and reuse of ground selector atoms. The candidate's
private route is also shown. Completed facts and paid observations agree;
the tuned native route does not yet meet the private store's costs.

The opening search controls interleave two identical openers with two
identical compartments. There are four pairs producing one value, and
the result bag contains four copies. The same interleaving can refuse
all four under a grant that requires the old physical order.

The mobility search controls count eight ways to choose a capability,
mover and boundary for entry, and eight ways to choose a capability,
child and holder for departure. They check the different address
transports and a negative case where the outward grant observes the
parent order.

The nested controls keep the outer slots fixed while moving the
capability slot for entry, and move both the child and capability
slots for exit. Reusing the old slot can even fire with the wrong
continuation. Raw name comparison on untyped input and grants that
inspect a mover's order are separate counterexamples.

The typed test derives the transport from a source containing a bound
name and then publishes the relocated choice under the reached writer.
It contrasts the literal name with a typed pending substitution.

The live typed controls reject the old literal item after reordering
and accept the reselected item with current authority. Revoking the
crossing permission invalidates the saved readiness read; revoking
only the writer permission does not invalidate it, but still stops
the write. An unrelated edit permits replay.

Addressed critical overlaps. Run from the same directory:

  lake env lean --run ../../examples/metagraph-transform/PeakCheck.lean ../../examples/metagraph-transform/peaks.json

Each pair is a literal term rule. A blocked constructor port forbids
descent there; it does not forbid contracting the constructor itself.
The checker compares all nonjoinable overlaps, including the two literal
rules and the path, without requiring a particular first diagnostic.
All atom and constructor ranks default to one. An insufficient ranking
returns unranked, not conflict. A passing result says nothing about
equality of firing order, costs, or a program with additional effects.

Guarded bag rules. Run from the same directory:

  lake env lean --run ../../examples/metagraph-transform/GuardCheck.lean ../../examples/metagraph-transform/guarded-bags.json

Each read chooses a surviving occurrence; repeated reads may choose the
same one. floor gives a minimum multiset on entry, before the takes. The
Boolean guards test counts (eq, ge, none, not, and, or); these spellings
are fixture data, not a proposal for a dialect surface. Positive and
negative guards are evaluated for each step. A global conflict names a
real initial bag and its two nonjoinable successors. A global refusal
because a guard changes or a rank does not decrease is not a conflict.
The fixed-input verdict independently compares reachable normal bags.
next contains one successor per enabled declaration, whereas selections
retains each concrete ordered take/read choice, with IDs and weights.
edits tests threshold keys, rule admissions and answers separately.
modeCount counts symbolic boundary assignments; admissionCount counts
distinct ordered admission vectors. reference opts into comparison with
the dense cutoff implementation on small thresholds.

Fresh-name interchange and restriction transport. Run from the same directory:

  lake env lean --run ../../examples/metagraph-transform/FreshExchangeCheck.lean ../../examples/metagraph-transform/fresh-exchange.json

For prefix-checked fresh schedules, submitted authority paths and independent
suffix openings:

  lake env lean --run ../../examples/metagraph-transform/NominalScheduleCheck.lean ../../examples/metagraph-transform/nominal-schedules.json
  python3 ../../examples/metagraph-transform/check_nominal_schedules.py CETTA

The Lean vectors keep physical choices, claims about fresh names and swap
indices explicit. The hosted fixture tests a different observer: the final
bag of atoms including their shared unknowns. It does not expose a swap
certificate, inspect the native search history, or time the explorer.

alignments tests NameAlignment.align on finite name words with protected
interfaces, alias consistency, injectivity and outside-name fixation.
variants tests ProtectedTermVariants.align on multi-term first-order batches
using ?v for variables and (f a b) for applications. exchanges runs
FreshExchangeAdmission.fresh, apart, check and FiniteOpeningObservation.compare
on concrete guarded first-order firings, including unused locals, shared read
witnesses, compound/captured/aliased opening refusals, joint-solution guard
interference, conflicting takes, and caller-protected comparison refusal.
restrictions tests restriction-issuance alignment on concrete pi-calculus
processes, separating capture-free literal substitution commutation from
capture-avoiding substitution (where literal commutation fails when an issued
name collides with an inner binder while piToPattern, free names and heat
still agree) and rejecting moves of public names.

Guarded addressed edits with live permissions and tells. Run from the same directory:

  lake env lean --run ../../examples/metagraph-transform/GuardedAddressedCheck.lean ../../examples/metagraph-transform/guarded-addressed.json

knowledge tests GuardedAddressedEdits.entails and equivBool on first-order
constraint stores (reordering, transitive closure, asymmetric refinement,
compound unifiers, and inconsistent stores). runs executes
GuardedAddressedEdits.diagnose and diagnoseData on concrete multi-root tree
stores with live state-dependent write permissions (all, denyWrite,
denyWriteWhenRoot, lockRoot), exposed-part Boolean count guards (yes, none,
any, eq, ge, not, and, or), and constraint tells, comparing raw global
confluence, data-only confluence and full data+knowledge confluence. repairs
tests GuardedAddressedRepair.deltaCount, guardAffected, recheckedCount and
patchGuardMask (including absent-key births, blocked-port exposure hiding and
length-mismatch rejection). weights tests semiring-weighted choice totals,
monotone tell pruning and per-root incremental weight deltas (including
negative controls where a guard flip or lock revocation invalidates naive
single-root updates).

Native provider, packed-word, projection-move, and canonical-order contracts. Run from the same directory:

  lake env lean --run ../../examples/metagraph-transform/ProviderContractCheck.lean ../../examples/metagraph-transform/provider-contracts.json

packedWords checks biased AtomId + 1 encoding against both emptySlot (0) and
tcPlanOpen (0xFFFFFFFF), explicit 32/64-bit unsigned pack/unpack round trips,
and high-word retention under naive widened casts. projectionMoves contrasts
unchecked void-add movers (whose running ledger hash still matches after an
injected refusal while dropping rows) against status-checked movers with
refusal invalidation and authoritative fallback. canonicalOrders exercises the
edge(a,b) / edge(b,b) intern-order counterexample alongside order-preserving
providers and intrinsic structural tie-breaking. orderIsos verifies exact
transport of budgeted BFS frontiers and metered ticks across order-isomorphic
key embeddings.

Round prefix observations. Run from the same directory:

  lake env lean --run ../../examples/metagraph-transform/PrefixCheck.lean ../../examples/metagraph-transform/round-prefix.json

The reference removes selected entry occurrences from a list. The indexed
provider keeps entry postings plus pending removals and makes. A new copy
does not validate an old take. Both providers resolve queries on the current
prefix. Replay fuel counts selected attempts, not explorer expansion work.
The samples distinguish matching witnesses, predicate-call counts, staged
state and externally published state. Constants, ?variables, and unary
constructors (f:t) in these vectors describe test data, not language syntax.
The retention cases separately check witness IDs and counts across erasures,
makes and changes of solution. Losing one witness and gaining another can
preserve a count without preserving the answer to collect.

The same file includes three ground CeTTa whole-program controls:

  python3 ../../examples/metagraph-transform/check_prefix_host.py /path/to/cetta --inventory --trace

The inventory reports native route refusal separately from a golden match.
Without --inventory any refusal fails qualification. --trace requires gdb
and the private and native explorer symbols; it checks which explorer was
entered. Without tracing the comparison is of output and exit status only.

Counted projection and path-update costs:

  lake env lean --run ../../examples/metagraph-transform/MoveCostCheck.lean ../../examples/metagraph-transform/projection-cost.json
  python3 ../../examples/metagraph-transform/measure_projection_host.py /path/to/cetta --size 16

The logical suite checks exact grouped writes, weighted costs versus a
competing legal script, refusal/invalidation, fanouts on a heap path, and
the batch scan-versus-index threshold. It does not expand the trillion-copy
control. The measurement requires Callgrind, gdb, and the named C symbols.
It verifies both routes against each other and independent terminal bag,
cycle and state-count controls before measuring. Seed preparation runs from
entry to sp_explore through its first sp_intern return, before projecting
the seed into the native space. Cursor intervals are classified by actual
sp_open and sp_read_note entries; add/remove intervals include the native
store's own work. Regions may nest: their instruction totals are not additive.
projection-cost-ir.csv retains both runs at each fixture size, with counts
beside instruction totals and missing measurements left blank.

Open first-order atoms: nested reads, shared unknowns and ask timing:

  lake env lean --run ../../examples/metagraph-transform/OpenPortCheck.lean ../../examples/metagraph-transform/open-ports.json
  python3 ../../examples/metagraph-transform/check_open_ports_host.py /path/to/cetta --inventory --trace

The source rules have one gate to take. For each of the two ask points the
Lean checker compares the original firing with addressed capture admission
when its profile applies. It checks the complete terminal bag up to one
consistent renaming, not a separate renaming per atom. An incorrect capture
address must decline the lowering without disabling the original source
rule. Direct batches exercise blocked, missing and invalid addresses,
conflicting tells, and solver reuse. Shape vectors distinguish a blocked
address from a port no constructor can expose. Joint-wait vectors include
two individually possible asks whose conjunction can never hold.
The host driver runs the source rules
(not the direct batches) through both requested routes, checks the terminal
bag and bounded exploration totals, and labels explicit native refusals.
Omit --inventory to require every native run to succeed; --trace verifies
explorer entry and requires the named debugger symbols.

Stored comparison, variable presentations and physical versus logical paths:

  lake env lean --run ../../examples/metagraph-transform/StoredComparisonCheck.lean ../../examples/metagraph-transform/stored-comparison.json
  python3 ../../examples/metagraph-transform/check_stored_comparison.py --source /path/to/configured/cetta

The host checker builds a standalone client with the configured equality
test's source and flags plus the production part counter. It does not
install a binary. The strict gate fails when IDs disagree with materialized
atom comparison, when a two-sided identity certificate rejects a match,
or when logical path counts disagree. --inventory prints disagreements
without treating them as successful observations. Missing IDs are reported
separately. --probe accepts an already-built client; --binary can add the
extended HE and PeTTa language observations. Cells in these inputs hold
integers. The finite graph product and rooted comparison, including cyclic
presentations, are compared by the Lean driver, not the native client.
Path fixtures compare a pair of aliased leaves at its base and at successive
doubled ports, retaining exact occurrence counts without enumerating paths.
The space client checks ordered root occurrences before and after adding
different presentations, repeated roots, and one atom with the variable
only as its head. Both maintained and rebuilt containment indexes run.
For a separate candidate-filter experiment, run the compiled space client
with --buckets WIDTH. Both filters use the same literal variable comparator;
stored-variable-bucket-work.tsv records calls, not elapsed times. Neither
filter is installed by this test. stored-variable-candidate-instructions.tsv
records every ordinary workload for the isolated comparator candidate
(control e668fd6e, candidate efde784d), not a change to the runtime default.

Acknowledged writes in a private projection, including capacity failure:

  lake env lean --run ../../examples/metagraph-transform/ProjectionRefusalCheck.lean ../../examples/metagraph-transform/projection-refusal.json
  python3 ../../examples/metagraph-transform/check_projection_refusal.py --source /path/to/configured/cetta

The host checker links a temporary complete CLI from its configured objects.
Its test wrapper refuses a numbered occurrence-buffer growth only while
hosted tcalc is adding atoms. --probe accepts such a binary directly.
Checks compare stop reason, exit status, discovered states, attempted
expansions, ordered outcomes and atom multiplicities, and require evidence
that the requested refusal actually happened. A halted state need not build
a private view; a failed expansion cannot add a terminal. Positive CLI
budgets test the ground step-one multiset profile. The mathematical
zero-budget check has a different native control: the CLI rejects that
profile argument before running. No test injects a machine-wide OOM.
Three additional Lean checks rebuild a fresh view at the refused branch:
zero, one and two further attempts distinguish waiting, discovering a
successor and settling it. The CLI has no recovery operation in this suite.

projection-explorer-instructions.tsv compares the same 26 successful
hosted workloads twice, counting instructions inside the explorer only.
Columns distinguish the unchecked host, a checked single-occurrence API
experiment, the batch call alone (incorrect on declaration refusal), and
the batch call with its storage replay fixed. The last was qualified on
configured CeTTa objects without installing it. projection-storage-instructions.tsv
records a separate comparison of all 227 ordinary workloads on a CeTTa store build: the
unchanged store, the refusal and cursor fixes, and those same fixes with
a redundant type-index lookup removed. Binary SHA-256 prefixes in column
order are a6edda7b, 6cd5a960 and 7995c687. The timing showcase varies only
in 18 elapsed times; the comparison retains every other printed value.
projection-view-phases.tsv records elapsed nanoseconds for a separate
20-edge maintained view. Fresh hosts alternated control/final order across
41 pairs on the same core, using CeTTa's tests/support/measure_transform_views.py. These times
are observations, not instruction counts or a hard latency guarantee.

The two prior-terminal programs have identical visible prefixes on late
refusal but different answers without the refusal. --headroom adds two
64-to-64 moves in opposite directions and reports actual growth attempts.
If the next growth is refused, the checker accepts either a correctly
reported refusal or success without that growth, not false completion.
The option measures a private storage decision; it does not prescribe it.

Joint possibility across blocked paths (the query itself publishes no tells):

  lake env lean --run ../../examples/metagraph-transform/OpenPortCheck.lean --joint ../../examples/metagraph-transform/joint-ports.json
  python3 ../../examples/metagraph-transform/check_joint_ports_host.py /path/to/cetta --inventory --trace
  python3 ../../examples/metagraph-transform/generate_joint_port_cases.py --seed 41 --cases 512 > joint-cases.json
  lake env lean --run ../../examples/metagraph-transform/OpenPortCheck.lean --joint joint-cases.json

The fixture separates existence using the supplied head list (raw), the
principal-state observation with that list, and the unrestricted answer on
the fixture's name/arity signature. The full choice product and the staged
unifier must agree on each specified list. fanout counts complete choice
vectors; probes counts attempted constructor equations, not unifier steps.
The generator is an independent oracle for literal leaves of aliased open
roots: it checks incompatible values, strict-prefix conflicts and arity.

The host checker emits isolated ordinary tcalc probe rules. Each rule
matches *whole term contexts* and constrains shared variables in one
firing. It tries both supplied constructor names and the finite
input-derived vocabulary. The locals-only arrangement uses a ground gate;
the resident arrangement stores actual source terms and a shared caller
frame. These are separate observations. The latter is not implemented
by an engine simply because it passes the former. Strict mode is the
default; --inventory records explicit native route refusals without
calling them matches. --trace checks which explorer actually ran. This
is a conformance probe, not new surface syntax or a production lowering.

Open bags, shared caller results and branch readback (free first-order terms):

  lake env lean --run ../../examples/metagraph-transform/OpenPortCheck.lean --bags ../../examples/metagraph-transform/open-bags.json
  python3 ../../examples/metagraph-transform/check_open_bags_host.py --space-source /path/to/configured/cetta --provider-source /path/to/configured/hosted-tcalc --binary /path/to/cetta --trace --inventory
  python3 ../../examples/metagraph-transform/generate_open_bag_cases.py --cases 320 --forks 160 --seed 19 > bag-cases.json

The same generated file is accepted by the Lean --bags driver and the
native --fixture gate. The space client opens a single parser frame for
each case and stores roots in real CeTTa spaces in one term universe. Its
independent matcher backtracks over root occurrences while retaining the
same partial name bijection across all of them and the caller returns.
Fork cases clone an existing binding environment, retain the source, and
check both successors after both branches have run.

The public tcalc decision check records the actual taken and made IDs
of two firings. They are identical although their surviving atoms require
different substitutions. A separate public check tests whether importing
different resident names across a search undo recycles a fresh solver
coordinate. It declines before conflating them. The scoped qualification
builds the same decision code in a temporary directory, with test-only
access to the current solver, and one optional reservation hook before
the first backtracking mark. It tests both selected decisions and the
all-firings search, including one shared incoming unknown, one repeated
fresh output local, the unselected mirror and the caller return. These
are experiments for an adapter contract, not production ABI or CLI features.

The explorer inventory distinguishes explicit hosted refusals, incorrect
answers, and different numbers of representations for the same open-bag
class. Strict mode is nonzero if any case needs a more complete provider
or does not obey exact-quotient work accounting. The reference's documented
permission to count equivalent states twice is not a change to the goal
for this strict observer, nor is the observer a change to the reference.

Communication in a parallel bag
-------------------------------
In the Lean project, build these modules:

  lake build Mettapedia.GSLT.Compilation.Hosting.Soup.RhoRoundHosting Mettapedia.GSLT.Compilation.Hosting.Soup.RhoRoundControls

The compiled closed ρ program and the direct bag step agree on participant
pairs, not just reachable processes. The controls include identical sends
competing for one receiver and two different full matchings of four agents:
forwarding one payload and discarding the other can leave different results.
Permuting a fixed set of disjoint communications is a different operation.

For the ground delivery fragment against a CeTTa CLI, from this directory:

  python3 check_channel_rounds_host.py /path/to/cetta --samples 320 --trace --offers

The independent reference chooses occurrence positions before grouping equal
states. It checks all completed terminals, the exact discovered state counts
at breadth-first layer boundaries, and work at every tested budget. For cuts
inside a layer the two CLI routes must agree byte-for-byte; the reference
does not prescribe their sibling order there. With --trace, GDB checks the
private and hosted entry points on all six named cases. The optional --offers
probe counts calls to the native provider's sp_commit on the first expansion:
this is an implementation diagnostic, not a required callback count. This
ground fixture does not exercise the closed ρ language's binder substitution in C.

Ignoring partner assignment (balanced closed channels only)
----------------------------------------------------------
RhoPairingCriterion.accept checks whether all full pairings yield exactly
the same final bag. It compares each pair contribution with the exchanges
using one fixed receiver and sender. The proof uses multiset addition and
cancellation; a third, always-present signal can hide a failed exchange
if the observer only asks about presence. The test is for one snapshot
round, not a certificate of arbitrary program confluence.

From the Lean project build Mettapedia.GSLT.Compilation.Hosting.Soup.RhoPairingControls,
then run:

  lake env lean --run ../../examples/metagraph-transform/RhoPairingCheck.lean > pairing-verdicts.txt
  python3 ../../examples/metagraph-transform/check_rho_pairings.py /path/to/cetta pairing-verdicts.txt --trace

The checker compares all 341 layouts of at most four forwarding/discarding
receivers and live/empty messages with exhaustive partner assignment and
the actual terminal bags from both tcalc stores. Native runs use a ground
delivery program for this family; the Lean side uses ρ substitution.

Open tcalc states in a real CeTTa space (review candidates)
-----------------------------------------------------------
Build from an already configured CeTTa source with the inputs named in
build_scoped_provider.py. The output directory must be new and outside that
tree. Nothing is installed. From this examples directory:

  python3 build_scoped_provider.py CETTA_SOURCE NEW_OUTPUT --checked-batch
  python3 check_store_admission.py NEW_OUTPUT
  python3 check_scoped_corpus.py NEW_OUTPUT/cetta-original NEW_OUTPUT/cetta-bulk CETTA_SOURCE/tests/tcalc
  python3 check_scoped_successors.py NEW_OUTPUT/cetta-original NEW_OUTPUT/cetta-bulk --scan NEW_OUTPUT/cetta-scan --trace
  python3 check_projection_refusal.py --probe NEW_OUTPUT/fault --headroom
  python3 measure_scoped_provider.py NEW_OUTPUT

These candidates keep the old open-input and open-output refusals by
default. Pass --profile 'step=one;store-atoms=open' to grant this hosted
run the ability to store open atoms. The private explorer does not accept
the setting. Omission and explicit ground leave the two refusal cases intact.
No environment switch grants permission. Only a run that actually held an
open atom adds (store-atoms open) to its interpretation header. A grant
unused at the budget cut leaves the old report byte-for-byte unchanged.
Both native and native-candidate-exact are exercised.

The guarded vector cases compare equal-shape completions, no completion,
an incompatible length, live demand replacement, and an explicitly
unifying rule. Exact reached-state counts distinguish a guarded wake from
a branch that guessed or bound the value too soon.

The split provider and the full-scan reference both use the real finder,
native space, term universe, and breadth-first CLI. Only the private
explorer is the control. At an open source, reserve the resident names
before the first search mark, and request a surviving term's image during
the commit. No solver address survives that callback. A closed source needs
no such callback, even when a firing makes its first open output. The CLI
observes bags, not an external caller's live variable handles.

Closed roots use normal probes. An open root may meet a ground query.
The split provider therefore also offers potentially matching open roots;
its bounded shape check may return a candidate but never admits one. Only
open survivors need solver readback. The reference reifies the whole bag;
both use the legacy canonical naming policy so that budget-cut frontiers
can be compared without silently adopting a stronger state quotient.
CeTTa's tests/tcalc/shared_terms.tcalc exercises two ports to the same subterm over thirty
firings. Counting the resulting tree's paths is not how to compute its
image. State-name validation, width calculation and readback use the
shared term graph.

scoped-provider-v1.patch is the optional decision API and hosted provider.
The size- and version-checked callback table is copied per decision. Its
binding view borrows the solver and term table during commit, not the
explorer's output buffer. Only the existing selection function returns its
own buffer; tc_decide_with_bindings returns a decision, not handles
whose solver no longer exists.
The main patch alone validates open roots by shared term node, starting
one traversal on the first non-ground root of a key. check_shared_key_cli.py
tests both hosted routes on the main patch with a cut at depth 40. Closed
roots do not start a walk. scoped-dag-key-check.patch is the separately
priced eager alternative, using the main patch's state_width_walk;
scoped-counted-changes.patch replaces its sp_adjust and prices a change of multiplicity as one delta;
scoped-acknowledge-write.patch checks that the void add actually grew the
space before recording the new occurrence. These are separate changes.
Build with --price-stages and run measure_store_stages.py NEW_OUTPUT to
compare each with its immediate predecessor on the same program and report.
scoped-full-scan.patch selects the independent projection/read reference.
checked-private-projection.patch checks the substrate's existing singular
batch fallbacks and uses checked batches when a private projection enters
a closed bag from empty. Its installation does not require changing
general stored-ID membership or adopting a new space kind.

The build applies scoped-core-ownership.patch and runs the Cesta ownership
exporter. Equality of its small ABI wrappers does not check the included C.
The build also preprocesses the exported and compiled units with their own
inputs: they must match one another and differ from the original unit.
Unchecked functions are refused. Native export and fresh whole-module
Lean admission are separate gates. With a matching independently issued
coverage record, --coverage FILE also runs the original check-tcalc-generated
recipe. The old coverage record is not a certificate for this patch.

This is a provider qualification option, not a new calculus axis. Retire
it with the ground-only refusal once the broader route qualifies. Promotion
still requires fresh whole-module ownership evidence for the actual plan.
EffectiveStoreAdmission.published_prefix characterizes the bounded run's
effective use from the seen states of the ordinary exploration.
erase_grant preserves the graph, terminals, cut, work and publications.

The per-run candidate uses this paired instruction ledger:
store-atoms-instructions.tsv keeps both 227-workload screens, not just
their averages. First-screen control b477d88563013cc4942284ae05775867b9287200e45e9d5c80160f6e72808db5
and candidate 04b2951e5e851cb82689be8db469da5c5113a5ce7b4413a09da8c3ab64426b3c;
production-link-order control 18334f744d589b2e984668df0ee23d5b6785e468f57019d349ed7c7c05713548
and candidate 922d9c02360d2d71936cc0814d06f4d7e1a1dceb4f3998a7baac15beae5d7186.
The host inputs changed between these two screens. The latter checked-batch
binary is outside the agreed band on HE presence_table_churn (+0.789%).
Neither screen authorizes a default change. Each candidate replaces an
object in its configured link position in the current builder.
store-atoms-layout.csv includes shuffled repeats through a common executable
path. For the appended-same-inputs control, the input fingerprint and baseline
binary match the production-order build; link order alone does not explain
the change between screens. recheck_ordinary_layout.py reproduces the repeats.
In the HE screen, presence_table_churn pads the space, then returns an
arity error for (new-space set); it does not exercise set deletion there.
The fixture's own gate uses PeTTa extended and checks its golden answers.
Do not substitute that gate for the ordinary HE cost observation.
store-atoms-stage-cost.csv prices each neighboring patch separately on that
third-revision production-order build (whole-process Callgrind instructions).
The later deeper-loan revision has a separate ledger, provider-rev4-instructions.tsv,
and stage prices in provider-rev4-cost.csv. Its canonical-key-region figures cover
100 calls directly; do not read them as whole CLI instruction counts.

HE equation conformance:

  lake env lean --run ../../examples/metagraph-transform/HEEquationBranchCheck.lean
  lake env lean --run ../../examples/metagraph-transform/LiveEquationCommitCheck.lean
  cetta --lang he stored-equation-branches.metta

Run the Lean command from the Lean project root, and the CeTTa command
from this examples directory. Compare stdout with stored-equation-branches.he.expected.
The reference checks the complete work word (source occurrence in the captured
space, target position, raw clause, fresh clause and bindings) before scheduling
the body. Exact private strings require the same allocator; an implementation
using different fresh names needs a caller-fixing transport. This is not a
runtime checked-evaluation switch.

Retired original equation (Lean alone, or with an isolated native observation):

  lake env lean --run ../../examples/metagraph-transform/EquationRetryCursorCheck.lean
  make -f Makefile -f EXAMPLES/equation-retained-origin.mk OUTPUT=OUTPUT equation-retained-origin
  OUTPUT/equation-retained-origin --json | lake env lean --run ../../examples/metagraph-transform/EquationRetryCursorCheck.lean --native-stdin

Run make in a configured CeTTa source tree, with EXAMPLES pointing here and
OUTPUT an existing separate directory. Run the Lean commands in the Lean
project. The native control uses the local bag's retained positional cursor
and opens structural HE equations once on the selected declaration-order
route. It passes actual result-variable identities, occurrence ranks and
the projected caller observation. It is not a trace of arbitrary native
dispatch, imported spaces, or the execution of the bodies. Enable shell
pipeline failure checking when using the pipe in automation.

Positional equation provenance through real store publications:

  make -f Makefile -f EXAMPLES/equation-retained-origin.mk OUTPUT=OUTPUT equation-positional-receipts
  OUTPUT/equation-positional-receipts | lake env lean --run ../../examples/metagraph-transform/EquationPositionalReceiptsCheck.lean

The probe exercises two word widths and two native match backends. In
each configuration it opens a selected equation, then removes either
it or its equal neighbor before appending the same equation. The actual
mask receipts tell those histories apart even though their fresh words
are identical. An unpositioned removal and an unrecorded edit both
decline transport. The old pinned reader remains readable independently
of public retention; a new opening still makes new rule-local variables.
This checks one ordinary bag and one owning writer. It does not give
authority for a reached evaluation or install a cross-edit cache.

LiveEquationCommitCheck compares publication of the selected original
against a fresh decision in the reached store and an independent physical
path edit, including removal and reuse of the same declaration number.
For effects of sibling bodies on the real engines, run from this directory:

  python3 compare_equation_body_history.py CETTA METTA_REPL

The default comparison fails if the observed histories or returned
answers differ. --classify-only prints the differences without requiring
agreement; it is a diagnostic, not a passed compatibility gate.

equation-emission-vectors.json is a standalone data contract. It embeds
the guest programs, expected original lookup words, scoped closure evidence,
reader actions and mutated records. The engine-specific stdout controls
do not treat unresolved differences as agreements. The data and its
Python checker need neither Lean nor CeTTa to load:

  python3 check_equation_emission_vectors.py equation-emission-vectors.json

For native comparisons, build the two isolated probes against a configured
CeTTa tree (OUTPUT is an existing separate directory), then run the
Python command from this examples directory with the optional arguments:

  make -s -f Makefile -f EXAMPLES/equation-index-visits.mk -f EXAMPLES/equation-retained-origin.mk OUTPUT=OUTPUT equation-index-visits equation-retained-origin
  python3 check_equation_emission_vectors.py equation-emission-vectors.json --cetta CETTA --rust-he METTA_REPL --index-probe OUTPUT/equation-index-visits --retained-probe OUTPUT/equation-retained-origin

The original native result visitor does not supply a source occurrence
ID. The local index probe correlates original candidate and emission ports
only in fixtures with distinctive literal result labels. The equal-occurrence
and member controls use separately identified declaration cursors; they
do not recover identity from equal values. To use the bounded HE matcher
and the proof-side oracle, run from the Lean project:

  lake env lean --run ../../examples/metagraph-transform/EquationEmissionVectorsCheck.lean ../../examples/metagraph-transform/equation-emission-vectors.json

For stopped HE visitors, run with no arguments for the bounded matcher
and finite-oracle tests. To include real candidate/emission callback words
from the isolated index-visits probe above, run from the Lean project:

  python3 ../../examples/metagraph-transform/native_he_stopped_prefix.py OUTPUT/equation-index-visits | lake env lean --run ../../examples/metagraph-transform/HEStoppedPrefixCheck.lean --native-stdin

The gate compares a stopped traversal with declaration order only through
its last emitted rank. It cannot certify exhaustion. The reference keeps
sparse source slots and raw work, compares both equal and unequal orders,
and exercises a suffix whose matcher fuel is insufficient. The comparison
also shows why a checked-rank bitmap must belong to this particular lookup.
The native sample identifies ranks by distinctive literal RHSs in this
fixture only; it is not the general production observer.

For stable equation postings across edits, run from the Lean project:

  lake build Mettapedia.Languages.MeTTa.SpaceTheory.HEStampedEquationPostingControls

These controls remove a non-equation ahead of two equal declarations, append
another match, and compare the old and new rank/slot words. A lagging index,
an old rank map, and an omitted new visit lack completion evidence. The test
does not use native event provenance or measure an implementation's rank
lookup costs.

For transfers beneath binders, run from the Lean project:

  lake env lean --run ../../examples/metagraph-transform/ScopedExchangeCheck.lean ../../examples/metagraph-transform/scoped-transfer-exchange.json

From this examples directory, compare with the independent scoped
substitution oracle, optionally the reference engines and CeTTa:

  python3 check_scoped_transfer_exchange.py scoped-transfer-exchange.json --tcalc-reference TCALC_REFERENCE --cetta CETTA

The tcalc reference check uses higher-order patterns on whole-root
take/make and an independent read of the reached root, not native
part edits. The CeTTa part module checks its actual structural reads
and path copies given the replacement value. A pass at either boundary
does not identify the two schedulers, root occurrence lifetimes or
instruction costs; demand and writer controls run in the Lean check.

Independently chosen private activations and escaping unknowns:

  lake env lean --run ../../examples/metagraph-transform/ScopedActivationCheck.lean ../../examples/metagraph-transform/scoped-activation.json

From this examples directory (all runtime options are optional):

  python3 check_scoped_activation.py scoped-activation.json --tcalc-reference TCALC_REFERENCE --cetta CETTA --rust-he METTA_REPL --swi-petta PETTA_RUN

The guest fixture exercises two calls to an original stored equation and later
unification, not a native binder rewrite. Plain PeTTa imports lib_he for
this operation. Scope numbers in the export vectors prescribe sharing or
separation; the reference allocator need not emit those numbers. The named
specimen fixes the source body, programs and caller. The reference checks
issue real binder firings. Two reads
with distinct variables followed by equality tests observe existing
sharing without introducing it. On a strict verified-core decline the
semantic word stops; the test does not count later events as certified.
From an already configured tcalc reference directory, with EXAMPLES and
an existing OUTPUT directory specified:

  make -f Makefile -f EXAMPLES/scoped-export-decline.mk EXAMPLES=EXAMPLES OUTPUT=OUTPUT scoped-export-decline

This last test compares the actual store against its entry clone and the
checked retry against a direct application from that clone. No proof-image
regeneration or change to a production evaluator is required.

Mixed producers and consumers beneath binders:

  lake env lean --run ../../examples/metagraph-transform/MixedScopedCheck.lean ../../examples/metagraph-transform/mixed-scoped-runs.json

From the examples directory:

  python3 check_mixed_scoped_runs.py mixed-scoped-runs.json --tcalc-reference TCALC_REFERENCE --cetta CETTA --rust-he METTA_REPL --swi-petta PETTA_RUN

The Lean checker compares every reached root, original capture, and
permission read word in the certified examples. The independent Python
schedule oracle knows the three participants' dependencies, not the
proof's path comparison. On the reference engines, producers create
separate labelled occurrences; the consumer reads the actual A occurrence.
Future probes independently read the unknowns and ask for equality without
forcing aliases by pattern repetition. The adjacent nonlinear guards,
stored schemas and delayed disequalities are reference-only controls.
The MeTTa fixture tests original guest calls and later bindings; it is
not a test of native addressed publication or a new scheduling default.

Live contextual knowledge, edit replay, and original publication (from the Lean project):

  lake env lean --run ../../examples/metagraph-transform/LiveKnowledgeCheck.lean ../../examples/metagraph-transform/live-scoped-knowledge.json

From the examples directory, compare an independent finite model and,
optionally, the original tcalc reference backends and refusal reasons:

  python3 check_live_scoped_knowledge.py live-scoped-knowledge.json --tcalc-reference TCALC_REFERENCE

The outer-binder residual and undo-binder-capture fixtures keep their
semantic result (different) separately from the reference engine's
NO_VERDICT. TCalcSpec/Theory section 15e requires a justified refutation;
these two probes need a pattern-aware refutation. Each decline must leave
the subsequent sentinel firing and resolved variable as if it were skipped.

From an already configured tcalc reference directory, with EXAMPLES and
an existing OUTPUT directory specified:

  make -f Makefile -f EXAMPLES/scoped-export-decline.mk EXAMPLES=EXAMPLES OUTPUT=OUTPUT live-guard-rollback

The model enumerates interpretations for these test terms, not arbitrary
higher-order unification problems. Positive solver residuals may change
declaration family; a negative constraint is checked in that returned
frame, not discarded. An edit names one assertion occurrence, most
recent first. Repair restores its prior solver cut and replays the
surviving suffix with the original per-batch budgets. It does not undo
earlier guest effects. Native edit controls start a new script from the
remaining assertions; the reference has no history deletion operation.
The native plain-unknown binder controls and the intrinsically scoped
parameter tests are separate cases. Native tcalc rejects a literal self-APART
at its shape check; in a raw assumption history it simply has no model.
The before/after conflict controls use well-shaped, incompatible tells.
Guest fuel is not solver fuel.

Independent openings, live knowledge and ordered equation visitors:

  lake env lean --run ../../examples/metagraph-transform/CombinedScopedCheck.lean ../../examples/metagraph-transform/combined-scoped-runs.json

From the examples directory, run the original tcalc firings; optionally
pass the guest evaluators to check the stored equations themselves:

  python3 check_combined_scoped_runs.py --tcalc-reference TCALC_REFERENCE --cetta CETTA --rust-he METTA_REPL --swi-petta PETTA_RUN

A and B capture the same source but impose opposite constraints on their
own outputs. C follows A under a binder. Changing a label is observable
even when the two addresses print alike. The Lean suite checks every
reached receipt, root observation, order window and stopped continuation.
The reference probes allocate actual rigid names, including a zero-make
firing with no use of its allocated name. Genuine declines are not guest
refusals. The stored-equation fixture equation-live-export.metta edits a
declaration between two lookups, then consumes the first answer. These
are guest observations, not a production source-occurrence hook.

Stored PeTTa clause order, candidate postings, and open cells:

  lake env lean --run ../../examples/metagraph-transform/PeTTaClauseOrderCheck.lean ../../examples/metagraph-transform/petta-clause-order.json
  lake env lean --run ../../examples/metagraph-transform/PeTTaOpenClauseCheck.lean
  python3 ../../examples/metagraph-transform/check_petta_clause_order.py ../../examples/metagraph-transform/petta-clause-order.json --cetta CETTA --swi-petta PETTA_RUN --modes default off linear index conjunctive verify

The last command checks both CeTTa PeTTa profiles, the selected candidate
modes, and the SWI reference. The Python matcher independently checks
the portable inputs and the authored separating calls. The comparison
runs against original guest programs, one in each declaration order.
It is intentionally a failing gate on a binary that prunes a valid
list-view clause below an opaque parent. The small reproducer is
petta-clause-order-tail.metta. The correct answer words are (first),
(first), (second). A readback of arbitrary equal results alone cannot
authenticate their origins.

For proper values the checker uses the original binding-threaded
matcher. For general cells it uses the existing ListView interpretation
and tellArguments. A held output declaration, native opaque value, guest
primitive equality or source containing unexpanded anonymous variables
cannot silently inherit the structural profile.

Equation applications and redex search (run the Lean commands from the Lean project root):

  lake env lean --run ../../examples/metagraph-transform/EquationAlignmentCheck.lean
  lake env lean --run ../../examples/metagraph-transform/EquationApplicationPortCheck.lean
  lake env lean --run ../../examples/metagraph-transform/EquationPostingCheck.lean
  lake env lean --run ../../examples/metagraph-transform/EquationFrameAlignmentCheck.lean
  lake env lean --run ../../examples/metagraph-transform/EquationRefocusCheck.lean

The HE alignment test includes an exhaustive three-name oracle and an open
second call made with two different fresh supplies. PeTTa's application
test checks the actual wire, including a bad tag and a missing port. The
refocus test compares edits against complete freshly enumerated path words.
The posting check compares ordered declaration IDs, bindings, and branch
outcomes with the full scans, including collisions, wildcard arguments,
active PeTTa heads and HE matcher-depth exhaustion. Its candidate counts
are not instruction counts. The portable guest programs separately test
public language behavior:

  python3 check_equation_head_profiles.py CETTA --rust-he METTA_REPL --swi-petta PETTA_RUN_SH

For the original callable-head events, from the Lean project root:

  lake env lean --run ../../examples/metagraph-transform/EquationHeadEvidenceCheck.lean
  python3 ../../examples/metagraph-transform/check_equation_head_ports.py PETTA_SRC/metta.pl

Each SWI process executes one original call. A read-only trace hook checks
the actual compiled clause references at each head solution; these clause
ordinals are not used as space occurrence numbers. The shared comparison
checks logical bindings, answers, retries, and guest writes, for open and
ground input, through exhaustion or the first answer only. The body-entry
marker is a Lean observation; SWI's concrete clause reference is a separate
native observation. The proof-side and SWI-side commands run independently.
This is not a trace or timing test of CeTTa internals.

SWI-PeTTa and HE do not have the same head matching semantics. The PeTTa
passivity check consumes the recorded use of a callable head per declaration
occurrence; absent information is not a negative match. There is no new
guest operation. The stored application implementation still uses the
existing compiler port and does not replace the ordinary native evaluator.

The frame-alignment test checks two independent opening supplies, all
splits of the observed nested search, and a finite permutation oracle.
The guest fixture equation-frame-sharing.metta checks aliasing inside
each original answer, without relying on the printer's fresh-name spelling.
An optional native lifetime control uses an already configured CeTTa build.
Use absolute paths to this examples directory (EXAMPLES) and to an existing
test output directory (OUTPUT); run from the CeTTa build's source root:

  make -f Makefile -f EXAMPLES/equation-term-lifetime.mk OUTPUT=OUTPUT equation-term-lifetime

The control checks actual frame-handle reuse and term-ID reuse in compact
and wide stores. A term-universe root token validates its original universe
and epochs; the token is not a root. Copy needed contents, pin where
appropriate, or decline when a retained observation cannot be resolved.

Weighted positive edits:

  python3 check_weighted_edits.py weighted-edits.json --binary NEW_OUTPUT/cetta-bulk
  python3 check_weighted_stages.py ../../lean/mettapedia

The first checker gives each selected occurrence an explicit test identity,
runs the old, new and shared inventories, verifies the residue, and weighs
the reported witnesses externally. To export this independent input for
WeightedEditCheck.lean, use --emit-cases instead of --binary and save its
JSON output. Neither test launches the other. The tcalc executable is not a native
weighted evaluator. The second compares every bounded stage with three
fresh natural-number computations and rejects an equal-total replacement
misclassified as survival. The weighted repair proofs apply to arbitrary
commutative semirings with decidable equality for the cache test; natural
subtraction is used only by the independent counting oracle.

scoped-provider-instructions.tsv records the entire 227-workload screen,
including small movements, for control 11094ff82bbeec9e26b01e0514f9b6244a4bdb7cb1760967fd487c077704cbf4
and checked-batch candidate 4961bb9c325952a415112b4d713420128c7777615e7e5610e3fc02aea76f2138.
scoped-provider-cost.csv separates whole processes, probes, and commit
callbacks on that build. The full-scan comparator has SHA-256
09cab76b08e0b7d54ad3629f53391857c7a9bab26141e36acc2e4c5e72d8d6d1.
literal-membership-reads.csv and literal-membership-edits.csv price the
independent posting experiment, not the checked-batch artifact.

There are two *separate* proposals about stored-ID membership. The direct
fallback (exact-open-membership.patch) repairs an incorrect negative but
can substantially slow down warmed ground queries. The optional
--postings experiment instead keeps literal occurrence positions for open
bag atoms without treating them as exact pattern matches; set insertion
still uses its own variant policy. It costs additional postings and open
writes. Neither is needed to run the scoped provider. Use the independent
check_exact_open_membership.c test to distinguish missing raw IDs from
alpha-variant set membership. measure_exact_membership.c separates warmed
hit/miss work from insert/remove work. The patch set is not a request to
change the default profile, the standalone reference, or the compiled ABI.

Equation applications, explicit closure and weighted rounds
-----------------------------------------------------------

From the Lean package after building the imported modules (EXAMPLES is this
examples directory, CETTA a configured provider source tree, BIN its binary):

  python3 EXAMPLES/check_equation_to_closure.py --cetta BIN --provider CETTA --swi-petta PETTA/run.sh
  python3 EXAMPLES/check_weighted_deltas.py --lean-root .

The first compares HE and PeTTa with the authors' full rounds and the
default saturation route, including a failed joint binding and a subsequent
successful edit. It also compares live strict/raw demand and a constructor
becoming callable with SWI-PeTTa. The second runs an independent finite
reference over integers and labelled proof trees against both posting
layouts and the dense and automatically selected evaluations. The positive
set observer counts neither proof trees nor duplicate seeds as new facts.

For selected native-origin fixtures, build into NEW, a new directory outside
the configured provider. The builder freezes and hashes the link inputs and
checks the uninstrumented machine units against them. It refuses changed
sources or a different build configuration; review the port before rebasing.
Use absolute paths for EXAMPLES, CETTA, NEW and HEOUT below; HEOUT is a
second new directory outside CETTA.

  python3 EXAMPLES/build_petta_application_observer.py CETTA NEW
  lake env lean --run EXAMPLES/PeTTaApplicationOriginCheck.lean EXAMPLES/petta-application-origin.metta
  python3 EXAMPLES/check_petta_application_origins.py NEW --provider CETTA
  python3 EXAMPLES/check_petta_origin_permutations.py --provider CETTA --build NEW
  python3 EXAMPLES/build_he_application_observer.py CETTA NEW HEOUT
  python3 EXAMPLES/check_he_application_origins.py --provider CETTA --control NEW/control --observer HEOUT/observer

The private binaries have no role in the ordinary build. The PeTTa observer
follows only a named nonrecursive, single-valued quote-producing head in
the ordinary and compiled search machines. A cursor that merely tried a
clause cannot publish its evidence for the cursor that won. The HE fixture
uses local equation-bucket traversal over original print bodies. Its raw
space probe records actual backing slots independently of the result sink;
it covers neither every dispatch route nor all imported worlds. These
checks do not supply a release-wide coverage figure.

For the diagnostic cost on the closed PeTTa specimen:

  python3 EXAMPLES/measure_equation_origin.py --provider CETTA --build NEW

equation-origin-cost.csv records four paired instruction screens: unmodified
control e0e04e43458ed5c93784a1da8351b67f403e19cf546563436e53a302ec435331
and observer 11aafb5fba5ddb416b2b72fd62b20f722f6aa418e12f59a32352a8bf3ba5dcdc.
Setup includes loading the process and two authored equations. The remaining
columns are differences between whole guest runs with the same setup; warm
is twelve additional successful calls. Printing the original events is
charged to the observer; the separate proof comparison is not included.
Small differences on the edit-only row are not an optimization claim.

To distinguish a retained declaration from the body interpretation of a
pending alternative, run the diagnostic and the strict reference gate:

  python3 EXAMPLES/check_petta_equation_retry.py --provider CETTA --build NEW --swi-petta PETTA/run.sh --require-swi
  swipl -q -s EXAMPLES/check_petta_retry_clauses.pl -- PETTA/src/metta.pl --silent

With the recorded control the original-identity history passes on both
routes, including a nested call *after* removing a pending outer declaration.
CeTTa follows P-DEF-4 (documented SWI difference 22): a pending body
occurrence uses the definitions reached when it runs. The reference keeps
the old translated clause. Both see a new ordinary fact and both see the
new function on a fresh outer call. Without --require-swi the driver tests
both specified results and passes; with --require-swi it additionally
demands identical answers, which intentionally fails for this specimen.

For a stop and resumption with both live callable-head and live Atom
demand, run the independent guest fixture:

  python3 EXAMPLES/check_petta_retained_live_demand.py --cetta CETTA_BINARY --swi-petta PETTA/run.sh

The caller cuts after the first alternative has installed declarations.
A separate call exercises both retained copies. A later type assignment
holds a write-shaped argument in CeTTa; the reference's pending clause
still evaluates it. Both hosts hold it
on the fresh call. The fixed expectations check emitted effects as well
as returned values. The open fixture checks independent caller bindings,
nested unification through a newly installed dynamic callee, and absence
of the removed predicate alternative on a fresh call. The command does
not invoke Lean or an instrumented binary. The separate proof-side
instances are PeTTaRetainedEquationControls and PeTTaOpenEquationResumeControls.
The vector fixture reopens equal one-slot inputs with different bindings
and checks both pending copies after each edit. It also checks a cut
and an empty fresh lookup. On a provider with stale generated clauses,
the ordinary-reference lane produces the previous binding twice before
the current editor. The private repair is petta-specialization-retirement.patch;
it uses the existing stored spelling on retirement after a refusal.
The argument-demand fixture edits a declaration during the first
operand. For both PeTTa implementations in this check the pending
sibling keeps its chosen demand, and the next call sees the edit.
CeTTa also gives a nested call its own live entry; SWI's already
translated nested occurrence takes its earlier mode. The expected
effects distinguish all three boundaries.
PeTTaOpenEquationPublicationControls separately checks the addressed
write boundary: a retained pin, a live nested continuation, and a writer
whose grant can change without altering either of them.

To check what the existing native traces do not distinguish:

  python3 EXAMPLES/check_petta_trace_origins.py --cetta CETTA_BINARY --work-dir SCRATCH --pads 4

This moves a fixed number of inert facts across the original declarations.
Separate untraced inventory queries establish the original slots and the
replacement's later use of one of those slots. The complete choice and
machine traces can agree across these layouts, as can all guest answers.
This is a negative control for origin evidence, not an origin observer.

For original PeTTa open-retry choices, build a separate test pair, OPEN:

  python3 EXAMPLES/build_petta_open_origin_observer.py CETTA OPEN
  python3 EXAMPLES/check_petta_open_origin_observer.py OPEN --work-dir SCRATCH

This probe observes ordinary search only. It follows selected
declaration positions, their original and current revisions, the
logical binding image, and the actual stop. The caller variable
keeps one identity while the two retained branches get separate
frames. The checked empty case is a prefilter result checked against
the fixture's original structural match, not a reported exhausted
unifier. With `--configured` the checker compares guest outputs and
reports whether the ordinary port covered each run; a bypass is not
evidence for the compiled route. The pinned builder compiles only
the explicitly listed updated or missing support inputs outside the
provider, and requires the ordinary control search unit to match its
frozen object byte for byte.

To check the configured compiled path on the same fixtures, build COMPILED
from the frozen link in OPEN:

  python3 EXAMPLES/build_petta_compiled_origin_observer.py CETTA OPEN COMPILED
  python3 EXAMPLES/check_petta_compiled_origin_observer.py OPEN COMPILED --work-dir SCRATCH

The branch receipt follows the cursor's actual alternative mark and
is sampled before answer settling restores another mark. The checker
distinguishes a completed cursor loan, a terminal host transfer, and a
stop. The two retained branches must still cite their original slots
after the edit, while each nested application cites the new revision
and uses the same caller cell. The fixture's closed host quotation
or simple conditional is checked separately from the cursor return.
This does not qualify every compiled route, a native provider release,
or any performance claim.

The private compiled PeTTa checker can use typed C selectors and link
its alias reference directly. With existing frozen inputs in OPEN:

  python3 EXAMPLES/build_petta_ordinary_checked.py CETTA OPEN ORDINARY --retain-sources --alias-provider linked
  python3 EXAMPLES/build_petta_compact_checked.py CETTA OPEN COMBINED --with-ordinary ORDINARY --selector typed
  python3 EXAMPLES/petta_selector_abi_probe.py CETTA COMBINED/plain-open.o ABI --exercise COMBINED

The ABI probe compares the record layouts declared in the actual
provider headers and exercises the linked selector object with typed
replacement entry points. Add `--qemu-aarch64 qemu-system-aarch64` to
exercise the same selector source on AArch64 with Clang and LLD; it is
not a hosted CeTTa run. The build's selector is fixed before evaluation
starts. A retained invocation does not change implementation on resume.

For stored PeTTa equations carrying partial-application type evidence:

  python3 EXAMPLES/check_petta_equation_carried_types.py CETTA_BINARY --work-dir SCRATCH

The check distinguishes copies of a written equation by resuming their
partially applied values. It includes a nested body beneath an open head,
copied and linked modules, and replacing a type declaration at unchanged
arity. An optional `--unrepaired` binary exercises both original failures.
The C control `check_petta_carried_occurrence_copy.c` separately exercises
copy and batch publication of occurrences with a shared normalized key.
Build it with the existing private-link inputs and
`petta-carried-occurrence-copy-control`; pass its source as
`PETTA_CARRIED_COPY_SOURCE`, and the tested space object as
`PETTA_CARRIED_SPACE_OBJECT` if it differs from the frozen one.

The alias-cache repair in `petta-alias-selection-footprint.patch` stacks
on `petta-carried-occurrence-evidence.patch`. The native gate
`check_petta_alias_candidate_reuse.c` checks reuse of the same candidate
list, not merely equal answers. Related and wildcard writes take a new
list; a pending choice keeps its original list. The mask control
`petta_alias_mask_cache_control.c --layers` checks both directions of
positional change for each alias form through direct, nested and
module-own views and linked imports. Use `--through-alias` on the carried
evidence gate to test the two corrections together.

To check HE's original offer, caller image, and visitor ending, build
HECHECK from that same private frozen link:

  python3 EXAMPLES/build_he_equation_check_pair.py CETTA OPEN HECHECK
  python3 EXAMPLES/check_he_equation_check_pair.py HECHECK OPEN

The C controls read the original module inventories independently of
the result sink. They exercise equal declarations in distinct members,
marked ranks after a deletion, an append, a genuine last-offer stop,
and an intentionally invalid planner veto. The guest controls qualify
the recorded lookup ranks relative to the imported prefix before
comparing the own-atom listing. They check a held operand and the exact
body effects before and after the edit. The observer doesn't evaluate
any body and neither checker starts Lean.

For an in-process verdict on the original HE visitor, use a new private
directory, HEVISIT, next to OPEN. The builder checks the configured frozen
inputs and uses the existing Cesta tool to append a route to a copy of the
checked-execution registry. No provider file is changed.

  python3 EXAMPLES/build_he_checked_visit.py CETTA OPEN HEVISIT
  python3 EXAMPLES/check_he_checked_visit.py HEVISIT OPEN
  python3 EXAMPLES/measure_he_checked_visit.py HEVISIT

The private binary accepts `--check evaluator.he-equation-visit=checked`
or `sampled:N` for that route. It never uses the reference to serve an
answer. The checker scans raw native occurrences at each reached member,
works on term headers without decoding the store, and compares original
offers before returning control to the visitor. It checks which
occurrences were offered, visibility-phase order, freshly opened syntax,
and caller bindings. This does not impose declaration order within one
visibility phase. A stop checks reached offers and does not claim that
the rest of the lookup has finished. The bounded region uses symbolic
syntax with one side ground. A planned offer is checked against the
stored head and body with one source-to-slot renaming. The native
activation then has to produce that opening in its own fresh frame.
Independently renaming the head and body, or assigning two different
source variables the same slot, does not certify the plan. A filter
that vetoes an independently known match disagrees with the declared
filter contract. An unsupported plan, a changing view, or an unsupported
or over-budget read is uncovered. Other evaluator paths are not observed
by this route.

The generated nested symbolic programs have an independent unifier oracle.
The pure workload takes a path with no visits to this hook on the pinned
build. Its effectful counterpart checks reached visits, and independently
requires every authored effect exactly once per matching occurrence.
The effectful workload also runs through the actual Extended conjunctive
and linear planners. The report's `planned-offer` point counts reached,
qualified prepared offers rather than inferring them from final answers.

The comparison build with `--layout per-event` adds guards to the ordinary
visitor. The default private build selects a diagnostic specialization at
entry, retaining the ordinary visitor body for unconfigured and unsampled
reads. Both are generated from the same pinned source. A compiled-out
object is tested against the stock space instructions, and mutation
controls are compiled only into their separate fixture executable. The
timing driver records setup, first and repeated reads, a larger input and
an edit schedule with the check off, sampled, fully checked and compiled
out. These are diagnostic builds and not a release qualification.

To qualify the original HE visitor and the ordinary and compiled PeTTa
checks in one executable, use a hashed typed COMPACT build and a dynamic
ORDINARY build made against the same frozen inputs in OPEN:

  python3 EXAMPLES/build_checked_equation_application.py CETTA OPEN COMPACT ORDINARY JOINT
  python3 EXAMPLES/check_he_checked_visit.py JOINT OPEN --space-object space-landings.o
  python3 EXAMPLES/check_petta_combined_openings.py OPEN JOINT --work-dir SCRATCH --cursor-refusal
  python3 EXAMPLES/check_petta_alias_origins.py OPEN JOINT --work-dir SCRATCH --repaired
  python3 EXAMPLES/check_equation_route_isolation.py OPEN JOINT --work-dir SCRATCH --packaged

The builder applies both occurrence/alias corrections without fuzz to
private copies. Cesta appends the HE schema and points without renumbering
existing named checker entries. Each observer checks its own original
events. The route matrix tests every opt-in subset in full and sampled
modes, with equal guest answers/effects and with identical positive
counters to those of the selected checks in isolation. An absent alias
provider may leave parts of the PeTTa alias admission or source evidence
uncovered, but does not change served answers or certify those parts.
It is not a missing HE check or a missing PeTTa opening.

Use the paired `JOINT/image/reference/cetta` and
`JOINT/image/candidate/cetta` for installed-layout tests. They have the same
library and language assets, separate from the registry build data.
The checked host loads the optional sidecar only for its diagnostic.
These images are for private qualification, not an installed provider.

For the mixed `=` and `=%` path in HE, add `--admitted` to that builder
and run:

  python3 EXAMPLES/check_he_admitted_rules.py JOINT

The checker makes one independent ordered word at lease entry. It keeps
source coordinates, caller images, fresh rule locals, and the original
visitor exit. A literal `=%` head cannot bind a caller variable; an
ordinary head can. Equal copies in different imported members still
have different coordinates. If a body edits a declaration, an already
held offer is checked against its entry source, not a rescan of the live
space. Stopping on the final available offer is still recorded as a stop.

The supported region is symbolic and native, without overlay or type
evidence. The `=%` caller may be open, including a term at operator
position. An ordinary offer still needs at least one side ground. Alias
cases and unsupported syntax remain uncovered; a budget decline does
not affect the original caller. In `ProtectedTargetMatching`, the
ground-target oracle and the existing protected open matcher agree for
fresh rule frames and agree on every head-bound body instance.

The gate uses the portable data in
`he-admitted-vectors.json`. To regenerate it, export from the Lean
package with `lake env lean --run EXAMPLES/HEAdmittedOracle.lean` and
pass the saved JSON as `--vectors VECTORS`. The two Lean matchers compare
their expected caller images during export. The native test checks
the actual published results and original receipt counts without Lean.

For the directional PeTTa opening in the same private build, add
`--rigid-petta` alongside `--admitted` and run:

  python3 EXAMPLES/check_petta_rigid_rules.py JOINT
  python3 EXAMPLES/check_petta_combined_openings.py OPEN JOINT --work-dir SCRATCH --cursor-refusal --rigid
  python3 EXAMPLES/check_petta_linked_inventory.py OPEN JOINT --work-dir SCRATCH --rigid

The original native rule visit supplies its own frame to both observers.
PeTTa's rigid check compares an empty exported binding delta, the exact
caller identities, and the fresh rule-local image in that frame. It
reports reached directional heads and their images separately from
two-sided unification. The corpus compares caller and result together,
so PeTTa's printed variable renaming cannot mask an exchanged caller
identity. A nonmatching call has the dialect's no-answer observation,
not HE's stuck value. Linked directional copies retain distinct entry
coordinates across the edit; a stopped choice does not spend the
unvisited occurrences. A separate guest checks an original empty head
delta followed by a body that binds the caller, and an effect that
prints exactly once.

`DirectionalClausePolicy.ground_policy_selects_same_occurrences`
describes the ground boundary: the accepted word is independent of head
policy on ground callers. That is not true on open callers, and this
diagnostic does not use it to switch evaluator routes. Alias matching,
binder-sensitive bodies and unsupported leaves keep their own coverage
status.

For genuine two-sided open HE calls, add `--both-open` to that combined
build and run `python3 EXAMPLES/check_he_both_open.py JOINT`. The finite
portable data can be regenerated with
`lake env lean --run EXAMPLES/HEBothOpenOracle.lean`. The fixture test
does not start Lean. It checks the original stored and planned visits,
the ordinary leg of the mixed-rule lease, moved caller evidence, and
native completion versus stops on the first or the actual last offer.

The reference reuses the bounded symbolic solver. The observed word
consists of every projected caller image and the entered body together.
One injective map compares the entire word, with caller names allowed
only in their own classes and other names owned by the original frame.
It is not a comparison of the incidental representative the solver
chose. `ProjectedUnifierWords.principal_image_checked` states the
first-order principal-answer law, and the separate-field counterexample
shows why comparing returned terms independently is too weak. Cyclic
constraints, exhausted reference work, or unsupported values are not
claimed as verified misses.

The paired instruction counts are in he-both-open-ordinary-instructions.tsv
(all 227 dormant workloads) and he-both-open-active-instructions.tsv
(separate setup, first call, repeated reads, and reads between edits).

For the prepared-pure HE bypass, build a separate original-return probe:

  python3 EXAMPLES/build_he_prepared_origin_observer.py CETTA OPEN PURE
  python3 EXAMPLES/check_he_prepared_origin_observer.py CETTA OPEN PURE

The probe records the original member, version and raw rank at compilation,
and observes the direct value return before handing it to the caller. It
uses the local equation that yielded that value, not the next untried
equation. The fixture has two imports with equal definitions and equal raw
ranks, repeats the call, then appends to only one import. The independent
inventory is the members' own-atom listing, so the check projects the raw
rank through the captured imported prefix. The gate rejects changing the
member, substituting an old compile position or an own-list rank, and
removing a genuine ending. This is coverage for the direct value branch.
It does not observe every prepared return, qualify a stop or a transferred
continuation, or add this route to the checked-execution registry.

For tail, continuation and native-handoff receipts, use the same builder
with its trail fixture:

  python3 EXAMPLES/build_he_prepared_origin_observer.py CETTA OPEN TRAILS --trails --trail-fault
  python3 EXAMPLES/check_he_prepared_trails.py CETTA OPEN TRAILS

A selection links to the history saved on that frame's entry. A tail call
passes the new link to the callee even when the caller's frame retires; a
sibling starts at its saved entry. The checker interprets the small
symbolic source independently and requires the actual loan to cite its
whole history. On a cut it checks the pending alternative, not the last
answer. The owned-return fixture also distinguishes a ready invocation,
an already-entered suspension, and an entered packet left inspectable
after invalidation. The mock native adapter supplies those packets through
the existing intrinsic boundary; it is not a test of the JSON parser.
All cuts are recorded at the outward cursor handoff. Repeated inspection
or borrowing must not execute a second invocation.

The compiled PeTTa origin checker shares the append-only branch-link
validator with this probe, not the prepared cursor's return policy.
The PeTTa runs of the trail guest are explicit no-loan controls for this
particular hook. They are not certified by their equal answers.

The trail fixture sets CETTA_PRIVATE_PREPARED_TRAIL to the head prefix it
needs to inspect. No trail is emitted when it is unset. The observer retains
numeric keys separately by cursor and live frame depth; it never stores a
pointer to a borrowed term, frame or continuation. A frame's retired mark is
hidden by the native depth and overwritten before that depth is reused.

An independent raw scan checks the completed compiler input by member and
raw occurrence rank, retaining duplicate equations. The optional fault
build advances a reported rank without modifying the guest rule or result.
For registered observations from the combined image, add --prepared-source
to the --admitted --rigid-petta --both-open build, then run:

  python3 EXAMPLES/check_he_prepared_source.py COMBINED

The private entry evaluator.he-prepared-source reports the comparison at
source-word (compiled inventory) and selected-source (origin of a reached
selection). It does not interpret body syntax, count a future alternative,
or grant authority to resume a packet. Unsupported or exhausted scans
cannot yield agreement. The dormant cursor does not run the observed loop;
the combined build links the original prepared object unchanged. The
observer is compiled from that same source into separate symbols, selected
at the evaluator's prepared-call interface. The builder compares the
compiled-out prepared and evaluator source tokens independently.
he-prepared-source-dispatch.tsv gives the paired instruction deltas for
four placements on the five workloads that rejected the first placement.

For the original head and scalar-guard attempts, add --prepared-attempts
to that same build, then run:

  python3 EXAMPLES/check_he_prepared_attempts.py COMBINED

The private entry evaluator.he-prepared-attempts checks the source
variable images, reached misses, and index refusals where the independent
head inspection can decide. For an actually lifted ordered integer guard
it compares the two original source operands and the branch polarity,
in addition to the result. A deferred attempt has its own observation,
and is never a miss. A written guard that stayed inside the body earns no
lifted-guard verdict.

The host fixture admits the primitive empty form in a bare space; the
guest fixture also checks the standard HE space, where the authored empty
definition can keep a conditional in the body. The signed guard matrix
is portable data; regenerate it with:

  lake env lean --run EXAMPLES/HEPreparedGuardOracle.lean

Native tests read the matrix without running Lean. Fault controls change
the reported evidence, including aliasing two names with equal values.
They never change a slot used by the evaluator or replay a guard body.

The per-workload disabled comparison is in
he-prepared-attempt-dormant-instructions.tsv. The enabled native host
measurements, including the cost of preparing the independent reference,
are separate in he-prepared-attempt-active-instructions.tsv.

For the entered prepared producer's delivery, add --prepared-delivery
to the --prepared-attempts build and run:

  python3 EXAMPLES/check_he_prepared_delivery.py COMBINED

The private entry evaluator.he-prepared-delivery checks the original
typed return at installation as a pending loan, distinguishes a refused
consumer from acceptance, and checks whether acceptance was authorized to
close the stream. It does not derive control roles from the atom's spelling
or count the same loan twice. An invalidating edit or an exhausted budget
is a separate stop, not an accepted return. The check neither invokes a body nor resumes
any stale continuation. The ordinary owner and prepared objects remain
unchanged; only the checked caller selects the separately named observer.

The 64 demand histories combine reborrows, declines and acceptances on a
source with two equal occurrences and a third distinct one. The native
checks read portable data. To regenerate it, build NativeCallAcceptance
and run lake env lean --run EXAMPLES/HEPreparedDeliveryOracle.lean.

The delivery ledgers separate the ordinary dormant workloads
(he-prepared-delivery-dormant-instructions.tsv), enabled checker costs
(he-prepared-delivery-active-instructions.tsv), and per-workload enabled
coverage and output comparisons (he-prepared-delivery-active-corpus.tsv).

The checked source build also supports a live rank-edit control:

  python3 EXAMPLES/check_he_prepared_rank_edit.py COMBINED

It deletes an unselected atom before two equal equation occurrences in
one live member. Fresh preparations observe the changed member revision
and raw ranks, but evaluation keeps both answers. EquationCursorRankTransport
proves the coordinate map when the deletion and member itinerary are known.
The native control still reads both snapshots afresh; it does not install
a new cross-edit cache.

For reuse of that independent source read, add --prepared-census to the
--prepared-delivery build and run:

  python3 EXAMPLES/check_he_prepared_census.py COMBINED

The private entry evaluator.he-prepared-census indexes a raw read by
head, keeping ordered occurrence coordinates. It reuses the index only
under the exact live member itinerary and term-store generation. For an
unselected deletion it checks the actual raw splice before moving ranks.
For append-only growth it checks the intact prefixes and import boundaries,
then classifies only the new suffixes. A new equation, even a duplicate,
requires a fresh census. Member-local posting coordinates stay the same
when a different member grows. Equal bodies, equal output, or a size change
alone do not suffice. Missing evidence falls back to the existing bounded
scan. This caches neither compiler verdicts nor answers.

The he-prepared-census-active-instructions.tsv ledger separates cold
setup, repeated preparations, witnessed repair, and rebuilding after a
selected edit for the deletion-only version. The
he-prepared-census-suffix-instructions.tsv ledger measures suffix checking
against the direct check and, on the wide guest, against that rebuild.
The active corpus and dormant instruction ledgers give per-workload
outcomes for the deletion-only version. The ordinary runtime does not
select this index.

The same check exercises a test-side store owner that supplies completed
positional removal receipts. The census shifts or drops only its ordered
equation postings; it neither rereads the unaffected atoms nor keeps an
obsolete raw snapshot eligible for later repair. An intact data append
can still extend this posting-only view. A selected append or an
unaccounted write rebuilds it. A linked removal also changes the
importer's observation stamp, so the module receipt alone does not
authorize the fast path.

A separately relinked probe can run just these cases:

  python3 EXAMPLES/check_he_prepared_census.py RELINK --receipt-only

The he-prepared-census-receipt-relink target takes the same provider,
frozen inputs, options, and OUTPUT as the existing prepared census build.
In a new RELINK/src, copy that build's src/prepared.c and the current
he-prepared-census.inc. No installed binary is replaced. The positional
instruction ledger compares rescan with and without receipt acquisition,
and checks one cold preparation against the previous observer.

The optional --prepared-census-swaps build also observes actual ordinary
bag removals. The slot the writer selected is retired; if the writer fills
it with its tail, the surviving tail posting moves there before the next
fresh lookup. A stale starting view does not qualify. Check this route:

  python3 EXAMPLES/check_he_prepared_census.py COMBINED --swap-only

For a separate relink on the same prepared census build, use
he-prepared-census-swap-relink with a new RELINK/src as above. Also
generate its space-landings.c by applying instrument_census_swap from
build_checked_equation_application.py to the existing space-landings.c.
Keep the same lib and langdef resources for both relinked executables.
The native swap instruction ledger compares those executables, with
and without the actual write observer. Neither changes removal policy.

A linked bag swap can also qualify when the publisher supplies the
actual notifications of that same write. The observer first validates
the whole old itinerary. It then accounts for each changed read stamp
by the physical swap or a notice to that member; notices do not change
the recipient's own atoms. A renamed-module callback can write more
than this, so that path still scans again. With SWAP_NOTICE_FAULT=1 the
relink also makes the negative-control executable:

  python3 EXAMPLES/check_he_prepared_census.py RELINK --linked-swap-only

This compares a leaf read through a middle module with the independent
scan, dropping a root or a peer notice in separate negative controls.
It also runs the opaque renamed publisher and a wide linked guest. The
linked swap instruction ledger compares both native evaluator builds.

The producer regression can be built with the extra make target
`he-prepared-trail-regression` using the same `FROZEN=OPEN` and
`OUTPUT=TRAILS` settings. Pass `--standard-producer` to the checker
to compare its outputs exactly, including both native metadata columns.
The branch-log and detached-frame laws are in NativeCallAncestry.lean
and NativeCallRetainedMarks.lean, including that re-entry at a retired
depth cannot change an already issued loan's ancestry. No native test here
runs Lean.

For a local importer with two live HE module dependencies, build the
member-entry observer into a third new directory, MEMBERS:

  python3 EXAMPLES/build_he_application_observer.py CETTA NEW MEMBERS --members
  python3 EXAMPLES/check_he_imported_origins.py --provider CETTA --control NEW/control --observer MEMBERS/observer

The he-origin-imports fixture deliberately collides on the revision,
physical slot and emitted body across its two modules. The checker uses
the original member lifetime and independently read local atoms; it
rejects replacing the right emission with another from the left. It
also checks the effect of a repeated import and an append through the
left handle. For cuts at the actual visitor callback, from the configured
provider root (OUT is a private build directory; NEW and MEMBERS are the
two builds above):

  make -f Makefile -f EXAMPLES/he-application-origin.mk FROZEN=NEW MEMBERS=MEMBERS OUTPUT=OUT he-origin-member-cuts
  python3 EXAMPLES/check_he_member_cuts.py OUT

The independent native control and member-entry observer test every
offer boundary with two matching imports, two store widths, two matching
backends, and ordinary/planned visits. A stop on the final offer is still
a visitor stop, even though its count and word equal those of exhaustion.
The expected result is drawn from the fixture, not a Lean executable
(see EquationMemberVisits.assess for the prefix law). This does not
claim coverage of scheduler cancellation, alias resolution or resumption.

Confluence after a catalogue edit (proof-side check only):

  lake env lean --run ../../examples/metagraph-transform/BagConfluenceEditsCheck.lean

The independent finite explorer moves each token or changes the catalogue;
it does not enumerate critical pairs. Its 512 three-phase catalogues explore
all bags of up to two tokens over three labels from each phase. The general
proofs additionally quantify over arbitrary finite bag contents. The edit
changes code only and remains possible independently of the data. A real
edit with guards, visible effects, or movement of atoms does not automatically
inherit the phase result. There is no native test or backend dependency here.

For data-dependent catalogue changes, run the separate proof-side check:

  lake env lean --run ../../examples/metagraph-transform/CatalogueBagAuthorityCheck.lean

The independent list explorer checks all 64 catalogues of its positive
family and the 1,280 initial worlds of its changing-count family. It runs
each actual guard at the state where the firing is attempted. The negative
controls include an edit prevented by spending its only authorization,
a join blocked by a surplus inhibitor, and two mutually exclusive
catalogues that must not be put into the same critical pair.
