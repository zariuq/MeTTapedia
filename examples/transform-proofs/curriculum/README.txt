Learning proofs in Transform

Start with 01-equality.tcalc. Read its last line aloud: prove that x equals
itself, by reflexivity. Change the right-hand x to y. The same proof now
fails. In 02-induction.tcalc try replacing the right-hand n by zero: the
base case still passes. The arbitrary successor case explains the refusal.

    python3 run.py 01
    python3 run.py 02 03
    python3 run.py

The paper rules use private premise calls on the higher-order step. These
runners read the numbered lesson files and take a rulec executable and a
build directory.

    sh native/run-equality.sh RULEC BUILD
    sh native/run-computation.sh RULEC BUILD
    sh native/run-propositions.sh RULEC BUILD
    sh native/run-induction.sh RULEC BUILD
    sh native/run-decision.sh RULEC BUILD
    sh native/run-structural-induction.sh RULEC BUILD
    sh native/run-sharing.sh RULEC BUILD
    sh native/run-program-evaluation.sh RULEC BUILD
    sh native/run-typed-transformations.sh RULEC BUILD
    sh native/run-set-theory.sh RULEC BUILD

The runners compile each paper module to C and run its reference plan.
Equality checks lesson 01 and the symmetry grant. Computation checks 03,
05, 07, 08 and 32, including the reduction that justifies each dependent
witness. Propositions checks 04, 06, 11 and 20, including which sum can
eliminate to data. Induction checks 14 by reading the inference signature
and proving every generated case. Sharing checks 35, with both citations
pointing to the same checked parent. The returned sharing proof checks
in stock MM0 and reproduces the original MMB bytes.

Decision runs lessons 12, 13 and 16. The tableau rules identify both
contradictory literals and retain their positions. The Gentzen rules
record the left and right steps with ordered antecedents. For Peirce,
the rules find the occurring atoms, build the truth-table certificate
and refuse a non-tautology or an undeclared atom. Rocq checks each
returned witness in its original chapter.
Lesson 34 checks a separate declaration for classical excluded middle.
Lean and HOL4 recheck the returned citation.

Structural induction checks 09, the substitution proof in 10, 17, 19, 21
and 37 on both the generated C and reference plans. The constructor
signature supplies the cases for lists, terms and options. A case receives
the theorem at each smaller field. In the binary term case, read the two
induction hypotheses at their separate field positions.
The same runner admits append-nil and cites its instance at nil to
rewrite the argument of len. Try zero at that position to see the
argument sort check refuse the rewrite.

Program evaluation checks 38. The first call of a sequence returns the
store passed to the second call. The conditional runs the branch selected
by its guard. The two source statements and a reversed guard replay in
Rocq from the returned constructors.

Typed transformations checks weakening under an open binder and the
three reduction cases of lesson 42 on concrete derivations. The
preservation receipt includes the original typing, the step and the
result typing. Rocq rechecks all three in the source STLC. The general
indexed induction exercise retains its authored cases in lesson 42.

Set theory runs 27 through 31 and 33. The author names the proof operation
and the premises. The rules fill in the sets, membership witnesses and map
arguments in their source order. The extensionality proof cites the same
subset proof twice. Try withholding a named licence to see the claim
refused. Stock Megalodon rechecks the fully applied proofs.

Each numbered file is a lesson. Short forms request a proof; the Transform
firings construct its children and produce an inspectable root. run.py tries
both the intended claim and a changed goal or witness. Readback uses that
root in the original prover. The ledger reports characters in the proof
(and its longer spelling when applicable) and actual single-firing state
changes when measured. Source checks of entire foundation files are separate:

    python3 sources.py

Read the original appendix and Coq, Lean, HOL, Megalodon, MM0, Micromath
and Dedukti source files in MettaKernel/Curriculum. See the coverage index
for anchors, different meanings of similarly named constructs, and open work.

To experiment without changing the course, copy an introductory file and try it:

    cp 02-induction.tcalc my-proof.tcalc
    python3 run.py 02 --try my-proof.tcalc

This prints the constructed witnesses. If an induction stalls it also prints
the base and successor obligations. This editing mode runs the native rules;
the unmodified numbered run performs the separate source comparisons.

Reading order:
    01–02  equality and induction, including addition commutativity and HOTG
    03–10  functions, logic, computation, dependent pairs, lists and unification
    11–16  deduction, tableaux, Gentzen sequents, soundness and completeness
    17–26  recursors, classes, notation, conversion laws, quotients and binders
    27–36  HOTG, HOL, shared MM0 certificates and binary Micromath equations
    37–42  program verification, ending with preservation for lambda application

coverage.tsv points from each rung to specific original declarations. It also
names what is still source-only. Several higher proofs reuse earlier lemmas,
just as their textbook proofs do. To see the cost, start with 02 (short vs
written induction branches), 10 (two separate hypotheses of a tree induction),
14 (ten generated rule cases), 28 (one subset witness cited twice), and 35
(the original binary certificate, reproduced with a shared reference).

ledger.txt is a saved learner run. source-verdicts.tsv is the separate
native-tool audit (python3 sources.py). Its rows include the original PLFA
induction chapter and the program-verification source files. A checked source
file with several theorems does not mark every theorem in it as a native
Transform exercise. Read the source scope and rule-form columns in coverage.tsv for that boundary.

Extended oracle infrastructure (notation mutations, guest ABI tests, DTTBench,
and CakeML code generation) has its own gates in the original appendix.
Completing a mathematical lesson never counts as a successful compiler run.
The original DTTBench gate separately replayed 31 generated terms in Lean.

For the Lean teaching sources, run:

    python3 run.py --chapter Lean/

The first six cover Booleans and naturals, induction, propositions,
equality, user-defined inductives, and dependent pairs and vectors. All 24
named theorems have native proofs and stock Lean statement checks. The
existential uses the binder lessons' scoped witness and open operations.
The indexed-data lessons use the pinned constructor and function signatures.
The original Lean Vec.head declaration and its returned theorem both depend
on propext, as checked by printing the axioms in both runs.

Rung 01 also replays all five proofs of Lean's original equality chapter.
The short file chapters/lean-equality.tcalc includes an example of transporting
a proof of p a along a = b. Each returned theorem is assigned the statement
copied from the source chapter; changing an endpoint fails in Transform.

To study proofs about a language, run the five Rocq program-verification
chapters together:

    python3 run.py 38 39 40 41 42
    python3 run.py --chapter ProgramVerification/CoqPLF
    python3 inventory.py --claims ProgramVerification/CoqPLF

These lessons replay every named lemma, theorem and example in those five
files. The gates compare the statement inventory with the original on disk.
The six inline source refusals have native formation or typing controls.
The substitution lesson also checks a captured open replacement against Rocq.
Each stock Rocq readback starts from the original declarations and checks
the returned proofs against the original statements.

In 42-preservation.tcalc the application-left branch reads

    (ST_App1 (left) (invert h (fn arg) (T_App (ih left fn) arg)))

The learner supplies the proof of the case. Inverting the typing of an
application reveals two premises. The function stepped, so its typing goes
to the induction hypothesis. The other premise is still the argument's
typing. Change (ih left fn) to (ih s h) and try the file with
python3 run.py 42 --try your-file.tcalc. The latter cites the original
step; it has no smaller-premise witness. Invert is the short spelling for
a single reachable constructor. Explicit cases give the same result.

judgments/ contains the reusable constructor signatures, the supporting
proofs and the Transform replay rules. The Python elaborator proposes
index refinements and lookup cases. Transform checks constructor coverage,
scope-local equality evidence, ordered premises, and decrease on the
selected recursive derivation. An opaque operation can be used under
congruence; discarding a case needs evidence such as two distinct free
constructors. The course driver, signature interpretation, and lowering
of author expressions are part of the implementation trusted here.
For the earlier, goal-specific experiments, run

    python3 run.py 39 40 41 42 --first-version

coverage.tsv classifies every numbered lesson. A mixed lesson receives
“rules written for this theorem” whenever a proof rule builds in a particular
argument. “General rules only” is relative to the stated fragment and
declared laws. An imported law or lemma is identified separately.
inventory.py lists teaching-source declarations, including proof-valued
definitions and anonymous Lean examples. “Exact replay gate” means a
statement-by-statement source check has been registered. A “lesson
reference” may be an analogue or an import. The original appendix also
contains separate notation, implementation, and source-oracle exercises.

The ordered source chapters
---------------------------

    python3 run.py --chapter Coq/ICL0
    python3 run.py --chapter HOL/
    python3 run.py --chapter Megalodon/
    python3 run.py --chapter PLFA/
    python3 inventory.py

These four commands cover ICL01–08, HOL01–06, Megalodon 01–07, and PLFA's
induction chapter. All 210 indexed declarations in those files have an
exact gate. Use --chapter all to include the previously registered chapters.
A source file can contribute definitions, proofs and anonymous examples.
inventory.py reports translation coverage. The length and form of the
learner's proof are a separate question.

For example, the PLFA rearrangement is written (using +-assoc). Native
replay checks two applications: one reversed at the root and one under the
left addition. Agda checks the resulting sym, cong and trans proof. The
first two finite successor examples simply use refl. ICL06's conjunction
decision returns a refutation immediately when its first input is negative;
Rocq checks this with the second input still abstract. In ICL04 the learner
can instead use induction over an entire derivation to obtain strong
induction; the smaller-prefix lemma is visible in chapters/icl04.tcalc.

Read the short .tcalc files in chapters/ for the learner's input. The
driver elaborates that input for CeTTa. Rocq rechecks original statement
types and assumption reports. HOL4 checks the original conclusions and
the complete defining clause lists. Megalodon rechecks imported schemas in
the original theory and compares the returned definitions' nameless bodies
and content identities. Agda checks the independent readback at each literate
source signature. Named binder lessons go through the binder library’s declaration check before
CeTTa execution. Set TRANSFORM_LESSON_CHECKER to use a prebuilt checker;
the default builds the existing binder target when needed.
The chapter checks also exercise missing constructors,
ill-sorted terms, a missing grant, and a changed higher-order argument.

For the equational chapters the constructor cases, instantiation, smaller-child
checks, sorted lemma citations and positioned congruence are Transform rules.
Python proposes field names, type instances and rewrite paths. The original
checker independently verifies the readback. The wider indexed-judgment course
still has some schema-to-rule lowering in Python; the exact count describes
translations at the source statements.

Working through the rest of the source chapters
-----------------------------------------------

Read chapters/remaining/dk-shared.tcalc for the implication proofs. For K
the learner assumes h, assumes g, and returns h. Both Dedukti profiles
check the resulting term. In chapters/remaining/micromath.tcalc, read a
walk from left to right. Under gives the expression with one named hole;
back reverses the cited equality.

    python3 run.py --chapter Coq/ICL14
    python3 run.py --chapter Lean/07
    python3 run.py --chapter DeduktiLambdapi/
    python3 run.py --chapter Micromath/
    python3 spellings.py
    python3 run.py --controls

Use python3 run.py --chapter all for all 60 chapter sources. The inventory
indexes 508 declarations across 61 teaching files (503 with an exact replay
gate), including definitions, instances and explicit axioms. Anonymous examples
and instances have ordinals within their source file. The spelling comparison counts the proof expression alone, with one
space between tokens. It also checks that the two spellings return the
same proof term and type.

The files in chapters/remaining/theories supply pinned library signatures,
conversion equations and receiver spellings. Source readback checks each
translated result with its original prover. Recursive programs expressed
with a different recursor use a proof of equality for every input. Some
Rocq branches and supporting library lemmas are discharged by the stock
prover. For the two Dedukti chapters and the Dedukti interpretation of
Micromath, the gate also compares the entire rewrite-rule inventory and
asks stock Dedukti to compare returned definition bodies by conversion.

coverage.tsv records the kernel questions about admitting arbitrary
families, quotients and universe declarations. The indexed lessons use
the actual source signatures on which their proofs depend.
