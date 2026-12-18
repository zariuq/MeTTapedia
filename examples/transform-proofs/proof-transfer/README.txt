Proof transfer from the original curriculum
===========================================

Start with a proof of substitution. From this directory run

    python3 replay.py Lean/04 --name subst_pred --save returned --out equality.tsv

The importer reads the telescope and body from Lean's environment. In this
example Lean chose Eq.rec. The native proof program checks the family,
the two endpoints, the equality witness and the transported value. Rocq
and Agda then check the terms printed from the accepted nameless body.
The two receiver directories contain source-derived.tcalc, the executable
replay.tcalc and the file for the receiving prover.

    python3 controls.py
    python3 summary.py --check-expansions --top-expansions

The controls keep the statement fixed while changing a proof operand, a
quotient motive witness, or an induction hypothesis. They also compare two
source matchers with the same dependent type. Lean checks the constructor
equations of the reducing matcher. The opaque matcher has the same type
and fails that test.

Reading results.tsv
-------------------

Each record gives a source location, declaration, verdict, receiver and
source-body identifier. Accepted means at least one receiver checked the
translation under its ordinary kernel rules and the listed interpretation.
Relative means all successful routes needed recorded grants or reported
receiver axioms. The Megalodon ledger identifies each grant by its
stock statement hash. It records Rocq's abstract signature, Lean's material
set interpretation, and the safe Cubical Agda membership fragment separately.
The HOL ledger records the actual imported sequents and the assumptions that
remain with either the Dedukti or the stock OpenTheory receiver. For Rocq
and Lean proof terms it includes the receiving kernel's axiom report.
Specialized denotes a checked concrete instance of a polymorphic source.
Open records the unsupported dependency or failed check. Declaration covers
source items for which there is no standalone proof or definition body.

For a successful record target lists each receiver that accepted. If only
one of two receivers succeeds, detail describes the other result. Every
indexed item is attempted even when an earlier source definition is open.
A record can name that dependency and the capability that prevented its transfer.

Measurements
------------

measurements.tsv pairs every original source declaration with its current
result. Ratios divide the printed source-derived proof or program by the
proof or program in the hand-written lesson. The old and new measurements
use the same natural reference. Where multiple receivers succeed, the body
size uses the first accepted receiver in the fixed run order. The status
is accepted if any listed receiver checks it without additional audited
assumptions. Ten source declarations have no standalone proof body.

alternative-times.tsv gives every measured alternative's original ceiling, its
previous time and the individual qualification runs. chapter-trials.tsv includes
the complete chapter setup and the sum over all chapters. Each run starts new
checker processes. Within a run, HOL4 records the theory once, stock Holide and
the two Dedukti checkers validate shared prefixes, and each alternative checks
its own suffix. The digit conversions and datatype recursors in those prefixes
carry their original proofs. An independently admitted definition starts before
its source declaration. Lean reuses immutable checked command states. Rocq
rolls each candidate back to its saved proof state, including refusals.

grant-audit.tsv follows the originally relative declarations. Each line is a
complete receiver route. The status column gives the declaration-level result. Use receiver_verdict
and required to inspect the individual route. The supplied, avoided and
required columns refer to
grant-facts.tsv. An avoided extensionality law means the source operation was
interpreted constructively at its use site. Read the required column for the
chosen receiver. The stock OpenTheory route reads the proposed article under
the interpretation in compression/standard-library.int and obtains its actual
theorem and transitive assumptions from the stock Boolean, natural and list
libraries. The HOL import lookup records a successful supply only when the
library proof itself drops the requested sequent from its assumptions.
The unmatched_HOL_import_for column in grant-facts.tsv identifies each
remaining exact HOL import and the roots at which it was requested.

For HOL, exact_body_chars counts the compact encodings of the reachable
original proof bodies, all shared subterm definitions and their citations.
supply_chars counts the instructions for proving source imports in the
receiving library and is included in after_chars. Shared signatures and the
claim are outside both spelling measurements. stored_body_bytes includes
the complete serialized HOL receipt with labels and newlines; interface_bytes
includes the terms, types, and externally declared sequents needed by that
receipt. The portable lambda receipts use the checked declaration telescope.
Reported arithmetic proof sizes also charge the emitted source-certificate
blocks. Each block can be replayed with python3 side_evidence.py FILE.

The alternative columns describe a separately checked proof of the same
source judgment, or an independently admitted definition with its uniqueness
proof. The Boolean instruction is lesson 16's decide. Its finish-table rule publishes
the actual complete valuation tree. Rocq checks that tree against the source
ICL15 semantics and applies decide_valid_correct to its computed verdict.
The HOL readback consumes the same tree with a source classical principle, or
uses a checked constructive derivation when one is available. The shared
derived rules are in compression/BoolProof.dk; alternative_justification_chars measures
the expanded HOL evidence separately from the six-character instruction. For recursive evaluation, Transform obtains the redex
sequence from the source definition's clauses, and HOL4 replays the resulting
sequence at its recorded positions. For arithmetic goals the source doubling clause is matched against its
checked equation, and the curriculum nat-sums rules verify every coefficient.
For induction and Horn clauses the host
can propose steps; Transform checks their ordered premises or actual
rewrites. HOL4, native Dedukti on Transform, and stock Dedukti check those
readbacks. A new conservative definition is admitted in a fresh source theory;
the definition, its existence witness, and its uniqueness proof are checked.

after_item_ms measures each declaration within its source chapter, including
all attempted receivers. Source export and shared setup are outside this
per-declaration time. Individual historical times were captured for the HOL
proofs; chapter-times.tsv retains the historical times for all 60 chapters.

before_ms measures the native and stock receiver checks on the old HOL
representation. after_replay_ms includes receipt decoding, native expansion
and those two checks. after_encoding_ms and after_grant_ms are additional
costs for producing the compact receipt and checking the interpretation of
its imports. alternative_ms includes producing and validating the alternative;
it includes the independent receiver checks for the alternative. The timings are wall clock.
chapter-times.tsv gives the elapsed full pipeline per source chapter, including
source export and all attempted receiver routes. It excludes shared setup
before the first chapter. Measurements across concurrent workstation runs can
vary. The ranked comparison and rule inventory are in ../curriculum/coverage.tsv.

Save and replay a HOL receipt with these commands.

    python3 replay.py HOL/HOL05 --name peirce --save returned --out hol.tsv
    python3 replay_receipt.py returned/HOL_HOL05_classicalScript.sml/peirce

The standalone replay reads Interface.json, Receipt.tcalc, and hol.dk. The
interface marks which proof bodies must be supplied and which sequents are
grants. A receiving library can pin its SHA-256 with --expect-interface.
Section.dk abstracts the checked original derivation over its imported
symbols and sequents. Image.dk applies that derivation to the actual library
proofs; Received.dk is the native readback. The labeled alternate files
carry the independently checked proof when available.

Source and receiver routes
--------------------------

Lean uses the actual expression DAG, with universe instances, projections,
let bindings and compiler-generated helper bodies. Rocq uses an OCaml
reader with opaque-proof access to the already checked .vo and exports
constructor telescopes, case branches and decreasing arguments. Agda uses
reflection on checked PLFA clauses and follows generated rewrite helpers.
The equality transports in those helpers are checked against the forced
endpoint of the pattern. Anonymous source examples receive stable names
in private copies so the original body can be requested.

A scoped local definition keeps its checked value and type available below
the binder. Indexed induction preserves the source order of its constructor
fields and recursive hypotheses. Source matcher equations for vectors are
checked in Lean at arbitrary vector elements before the view is used.
The symbolic universe route carries a parameter through the original body.
Rocq use_large uses the separate agda-cumulative receiver. It exports the
actual level telescope and the strict Set < u1 constraint; Transform checks
the level inequalities and Agda checks the original applied polymorphic
identity. This receiver explicitly uses --without-K --cumulativity. Agda
forbids combining that option with --safe. Its module imports only Agda's
primitive levels and naturals.

The additional safe agda-cubical receiver proves function extensionality
by constructing a path. agda-hprop interprets explicitly bound source
propositions as types paired with proofs of subsingletonness. It checks
proof irrelevance and propositional extensionality in that interpretation.
The agda-cubical receiver also interprets Lean's set-quotient examples
using the Cubical library. Recursion requires proof that the target is a set
and that the function respects the relation. Dependent elimination into
propositions requires a proposition witness in every fiber. Its saved Agda
files can be checked with the cubical library registered and the options
--safe --cubical --guardedness -l cubical. The ordinary Agda receiver uses
--safe --without-K.

Megalodon uses its original elaborator and kernel. The output observer adds
one call to its proof-term printer at QED. The runner compares all of the
other events against the unmodified stock executable. Definitions and
known proofs have separate content-addressed environments. An external
theory grant can enter through a source declaration or its pinned preamble.

The material set receiver uses Mathlib's ZFSet and checks each supplied law at
the type recovered from the source. It audits Lean's own foundational axioms.
The least-universe results are functions of an explicit cofinal-inaccessibles
hypothesis. A second receiver checks singleton, union, ordinal successor and
replacement membership derivations in Cubical Agda's cumulative hierarchy.

HOL4 runs the original theory script with proof recording active before
the first definition. Each named result gets its own article. Holide turns
the article into a typed derivation in Dedukti syntax. The native Dedukti
guest on Transform checks it. An observer prints the body and type from
its accepted typing occurrences. Stock Dedukti checks those emitted
declarations. The receiver can use the proof-recorded HOL signature and
the external sequents listed in the article. Set HOL_LOGGING_DIR to a
proof-recording HOL4 build. To prepare one in a fresh build directory:

    python3 prepare_hol_logging.py BUILD
    HOL_LOGGING_DIR=BUILD/hol-logging python3 replay.py --out results.tsv --timings elapsed.json

The setup uses the workspace HOL4 sources and Poly/ML installation.
HOL4 standard-library distribution articles are optional for this course
build. The named curriculum articles are produced during replay.

An independent readback can use the retained OpenTheory article as a hint:

    python3 replay_receipt.py SAVED --article SAVED/proof.art

The checker compares the proposed article's interface and each reachable proof
operand against the reconstructed receipt before querying the stock library.
The report includes the exported theorem and every outstanding assumption.
These commands regenerate the two audits from saved full runs.

    python3 qualification_times.py --prior-measurements alternative-times.tsv --prior-chapters chapter-trials.tsv --out OUTPUT run1.json run2.json run3.json
    python3 grant_ledger.py --prior grant-audit.tsv --results results.tsv --timings run1.json --out OUTPUT

The MM0 route recompiles the original MMU and requires byte equality with
the published MMB. A stock checker validates the MMB against the original
MM0 specification. The source proof's references, including the repeated
premise, drive the Transform and Rocq derivations. The Dedukti and
Micromath routes read the original proof bodies. They first check them
against their source rewrite theory, then check the interpreted terms in
Transform and Rocq. Micromath equality here is its Leibniz interpretation.

The importer reuses the curriculum’s general proof rules. It consults the
handwritten proof bodies only for their spelling lengths. Formal soundness
of the source-to-guest interpretations and executable kernels remains a
separate project.

Compiled computation evidence
-----------------------------

Use the binder-capable rulec to compile the original HOL4 defining clauses.

    python3 replay.py HOL/HOL03 --rulec RULEC --out OUTPUT/hol03.tsv --timings OUTPUT/hol03.json

The same theorem can be checked with interpreted Transform. Each compiled
call returns the normal form and the ordered rewrite evidence. The runner
matches both against interpreted Transform, checks the explicit rewrite
sequence and reads the witness back through HOL4 and Dedukti. Within a run,
queries against the same generated program can reuse its compiled image.

For source-native natural-number computations, the named definitions in
Lean are read from the checked environment. Rocq uses checked equation
lemmas supplied beside its source. These examples use the original theorems
from the curriculum.

    python3 rulec_naturals.py SOURCE/Lean/01_basics.lean ICL01.double_two ICL01.double Nat.add --rulec RULEC --out OUTPUT/lean-double
    python3 rulec_naturals.py SOURCE/Lean/04_equality.lean ICL04.eq_compute Nat.add --rulec RULEC --to-rocq --out OUTPUT/lean-add
    python3 rulec_naturals.py SOURCE/Coq/ICL04_induction_recursion.v double_compute double_zero_equation double_succ_equation --rocq-equations compression/RocqDoubleEquations.v --rulec RULEC --out OUTPUT/rocq-double

The runner constructs and checks a source proof that cites each recorded
equation at its selected occurrence. It also checks refusal of a changed
result. The trace uses closed, first-order terms and a stated normal result.
The addition example also reads the same trace into Rocq with stock lemmas.
