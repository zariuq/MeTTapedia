Playing source proof objects through Transform

    python3 run.py --export evidence
    python3 run.py --scale

The direction is source environment → proof object → Transform firings →
protected judgment. The tests use the shared workspace's CeTTa, native
tcalc, Lean project, Rocq and Agda installations. CETTA, TCALC_ROOT, LEAN,
ROCQ and AGDA select alternatives; AGDA_STDLIB selects the Agda library's
src directory. The checked examples use Lean 4.36, Rocq 9.1.1 and Agda
2.8.0.2 with standard library 2.4.

Theory declarations

    (allows lean-prop (proof-irrelevance prop))
    (allows agda-default delete-reflexive-index)

The receiver installs these ground declarations in the protected theory
space. profile-rules.tcalc is the same file for every profile, including four
combinations on an anonymous world. The proof term supplies no licence.
The first rule checks that two inhabitants have the same type and that this
type is a proposition in this context. It then uses the conversion licence.
The second concerns a pattern split: solving an independent index is shared;
deleting an already fixed x = x constraint during the split requires the
second licence. The branch must still check at reflexivity. Disabling either
law means constructing a new receiver snapshot. Existing handles stay scoped
to their original snapshot.

The inbound readers inspect proof bodies and their declared types. They use
Lean's environment, Agda reflection on clauses and Ltac2 on Rocq terms.
The library probes read proof_irrel, Relation.Binary.PropositionalEquality.
Properties.J, and Corelib.Classes.RelationClasses.eq_Reflexive. The Agda
library J has its branch after its scrutinee; source/KBase.agda recovers both
positions from the actual clause. The scope adapter covers a fixed telescope
per example. The network of source typing judgments in this probe is pinned
to those telescopes. It is not a general importer for an arbitrary package.

A failed source definition has no proof object. In a negative comparison
the source checker is run on the attempted definition, and the same proof
shape exported from the accepting side is tested in the other Transform
world. A separate control provides a local proof of the desired proposition:
it can be cited, but it does not license a new conversion or case-split rule.

A proof by computation

    (prove odd (= (flipN 5 false) true) refl)

flipN toggles a Boolean while counting down. Its two successor cases and its
zero case are ordinary read/make rules in recursion.tcalc. The query pins
the literal and proof; the runner obtains the actual equality and operand of
refl from the three provers. The positive rule applications are proposed by
CeTTa. A small input adapter installs the same read/make schemas in standalone
tcalc. tc_fire checks every proposal against the actual premise handles.
Only the admitted producers can publish evidence and checked results after
the seal. The result carries the candidate term, both equality endpoints,
their common value, and the actual instruction tags. The two references to
the same reduction run can share a term in the native store. The JSON tree
writes those two fields separately.

ReplayFlip.lean replays all three source runs (left, right and witness)
from the emitted receipt, checks the independently submitted target, expands
the calculation into a Tier-0 proof and checks its root. A second invocation
re-reads the serialized elementary instructions and their ordered children
without consulting the compact run. Altered runs, a different requested
name, an invalid root and a changed firing are refused. The semantic value
invariant proves no run from flipN 5 false and no run from false can end in
the same state, for any lengths. A missing result from an incomplete search
would be a different observation; the native test requires a finite fixed
point. The generic common-reduct theorem supplies a derivation for witnessed
runs. The small explicit witness used here saves administrative reflexivity
steps when the right side is already a literal.

--export writes the source readouts, the profile verdicts, a separate request,
the protected receipt and the explicit proof for each source. --scale adds
literals 0 and 16 and extracts them afresh from every source environment.
The sample/ files are the actual outputs for the default literal; their paths
are relative to this directory. The character ledger counts the authored
expression or clause as printed. Firings, distinct proof nodes and JSON bytes
are reported separately; they measure different costs.
