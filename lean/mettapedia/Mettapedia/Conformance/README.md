# Conformance

These modules compare language descriptions, evaluators and translations
written in Lean. Read a theorem's hypotheses when using a result. For
example, a theorem ending in `_of_check` explains what follows if a Boolean
test succeeds. A `#guard` runs the test during elaboration. The native
CeTTa and PeTTa programs have their own tests.

## Which grammar is being compared?

[MeTTailCore](../../../batteries/mettail-core/README.md) runs a
`RuntimeGrammar` containing sort names. The OSLF side reads
[`LanguageDef.Source`](../OSLF/MeTTaIL/Syntax.lean) with typed declarations
and binder spellings. [`CoreSyntaxBridge.toRuntimeGrammar`](../OSLF/MeTTaIL/CoreSyntaxBridge.lean)
exports the fragment the smaller format can represent. It can refuse
a quantified premise even when the source has been validated.

For the checked clauses of the source presentation, use
[`source.toCore`](../OSLF/MeTTaIL/CoreLanguageDef.lean).
A [`LanguageDef L`](../GSLT/README.md#writing-a-language-and-checking-its-core)
attaches declarations to a base. The layer specifies the type of the base.

## Modules

### [SimpleHE.lean](SimpleHE.lean)

The HE examples cover nested rewriting, multiple answers, irreducible
expressions, variable substitution and duplicate rules. The two premise
examples also distinguish running a program from evaluating its bounded
model. Both start with the same source facts.

| Query | Program with rows | Program without rows | Bounded model with rows |
|---|---|---|---|
| `(fromRel seed)` | `alpha`, `beta` | `(fromRel seed)` | `(fromRel seed)` |
| `(fromBuiltin seed)` | `warm`, `cool` | `(fromBuiltin seed)` | `(fromBuiltin seed)` |

`Session.execute` runs the program. `Session.evalWithState` uses the
fuel-indexed model studied by the refinement lemmas. The checks record
the different answers so a claim about a restricted model cannot silently
be applied to program execution.

### [SimplePeTTa.lean](SimplePeTTa.lean)

The examples compare the Simple evaluator with the MeTTaIL evaluator and
explicit expected results. They exercise relation and builtin facts,
shared variables, named spaces, conjunction, updates and nested arithmetic.
A separate group checks translation of patterns, rules, grammars and tuples
and compares profile checksums.

### `HEParserConformance.lean` (108 lines, 9 Bool checks)

Parser conformance for HE syntax profiles (compatibility vs canonical).
Tests that `!name` parses as symbol in compatibility mode but as
`!(eval (name))` in canonical mode; that `(= (f a) b)` → `defineEq`;
that `(: foo Bar)` → `defineType`; that bare `!` is rejected; etc.

### `PeTTaArtifactBridge.lean` (retired 2026-10-05)

Moved to `_archive/petta-retirement-2026-10-05` with the March PeTTa export
route. Its round trips of frozen configurations through `PeTTaSpace` are
instances of the conversions in `Languages/MeTTa/PeTTa/ProfileBridge.lean`.

### `PeTTaBackendSpaceCompat.lean` (542 lines, 20+ theorems)

Proves `&mork` space references normalize to `&self` (the only currently
proved default atomspace). Covers normalization of match, get-atoms,
add-atom, remove-atom, collapse, let, chain, let\*, progn, prog1.
Proves normalized queries still satisfy `PeTTaEval`,
`PeTTaSpaceCoreQuery`, and `SpaceEffectFragment` predicates.

### `PeTTaCompatHeadBoundary.lean` (574 lines, 18+ theorems)

Two-phase compat-head lowering architecture:

1. **External witness phase**: grounded oracle evaluation (e.g.
   `is-member` tuple membership check) produces witnesses
2. **Residual MORK phase**: actual MORK source rules fire on the
   workspace using those witnesses

Proves binding-flow soundness: witness bindings instantiate the residual
body the same way MORK's substitution does.
`TupleMembershipOracleContract` grounds the external witness phase.

### `HECoreFiles.lean` (91 lines)

Runs a curated subset of the *actual* CeTTa HE core `.metta` files through
the real `FileRunner` (`Languages.MeTTa.HE.FileRunner`), recording the
current supported lane against real-file pressure rather than overclaiming.
It tracks three lanes explicitly: `supportedCoreFiles` (e.g.
`he_a1_symbols.metta`, `he_b0_chaining_prelim.metta`, `he_b1_equal_chain.metta`,
`he_b3_direct.metta`) run end-to-end with zero errors; a near-frontier file
(`he_a3_twoside.metta`) is one failing assertion away; and a negative-example
file (`he_b2_backchain.metta`) still exposes a missing reasoning capability.

### `MapleCourtConformance.lean` (101 lines)

Bridges the **algebraic** Maple Court model to the **typed rewrite calculus**.
It proves that each Maple Court algebraic operation (revision, extraction) from
`Examples.PLN.MapleCourtDemo` corresponds to a WM-calculus rewrite step in
`wmCoreLanguageDef`, a `LanguageDef.Source` grammar. The evidence-add law fires as the `RewriteRule`
`ruleEvidenceAdd` via `langReduces`, and batch-vs-sequential sleep
consolidation is witnessed at the rewrite level. The payoff: the same
world-model operations proved algebraically in the `WorldModel` typeclass are
also derivable as typed rewrite steps, so the algebra and the operational
semantics agree.

### `MapleCourtEvidenceConformance.lean` (212 lines)

Kernel-checked verification of the Maple Court *full-day* evidence profile
across three layers: a reflected Nat-arithmetic model (`BinEvN`/`KEv3N` with
`hplus`/`krev`/`dirToBin`/`strength`, checked by `decide`); a bridge proving the
reflected values agree with `mapleCourtEvidence` from `MapleCourtDemo.lean`;
and correspondence to the PeTTa runtime fixture
`artifacts/conformance/maple_court_full_profile.metta`. It also includes
negative-example discrimination tests proving that wrong values are rejected,
so a trivial always-`true` checker would fail.

### `MapleCourtWMConformance.lean` (116 lines)

Proves the WM-calculus core rules correctly rewrite Maple Court terms using the
Ramsey36 reflection pattern: a specialized checker `wmCoreCheck` that the kernel
can reduce directly (one pattern match, no recursion or substitution engine), a
soundness theorem linking the checker to the real engine, and conformance
theorems composing the two. All proofs are kernel-checked.

### Maple Court PeTTa Conformance (`artifacts/conformance/maple_court_simple.metta`)

End-to-end conformance between the PeTTa runtime and the Lean algebraic
world model for the book's running example.  6 tests covering:

- Evidence revision (`evidence-hplus`) = Lean `BinaryEvidence.hplus`
- Strength view = Lean `BinaryEvidence.toStrength`
- Commutativity, zero identity
- Three-way sleep consolidation (batch = sequential)

Run: `cd hyperon/PeTTa && ./run.sh <path>/maple_court_simple.metta --silent`

Lean side: `Examples/PLN/MapleCourtDemo.lean` (sorry-free) proves the
same operations algebraically.  The two sides agree by construction —
PeTTa's `pln_evidence.metta` implements the same formulas as Lean's
`BinaryEvidence`.

## Running the checks

From the Lean package directory, build both modules with

```sh
lake build Mettapedia.Conformance.SimpleHE Mettapedia.Conformance.SimplePeTTa
```

The files print the observed values before the final guards. In
`SimpleHE`, inspect both `allChecksPass` and `frontierChecksObserved`.
