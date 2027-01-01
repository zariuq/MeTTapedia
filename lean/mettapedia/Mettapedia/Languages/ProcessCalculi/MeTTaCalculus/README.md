# MeTTa-Calculus (Lean 4)

## What this is about

In ordinary process calculi, channel *names* and the *processes* that run on them
are two different kinds of thing. The **reflective** idea of Meredith's calculi is
to collapse that distinction: a name is just a *quoted process*, `@(P)`. You can
quote a process to get a name, send that name around, and later *unquote* (drop) it
to run the process again. So a program can build, pass, and execute references to
its own code — concurrency and meta-programming from one set of rules.

The **MeTTa-calculus** (Meredith 2024) is a symmetric reflective higher-order
concurrent calculus in this family, tuned to MeTTa's pattern-rewriting flavor. This
directory formalizes it in Lean and proves it lines up, equation by equation and rule by rule, with the
paper — and that, on the shared quote/drop/parallel fragment, it is bisimilar to
the rho-calculus formalized next door.

Two reduction rules drive it:

- **COMM**: two guarded inputs on the same channel unify their payload patterns by
  first-order unification; each body continues under dot-substitution: every
  pattern variable is quoted, a bound one as its value and an unbound one as
  itself (the uniform dot). The two inputs are opened apart, so neither body can
  capture the other's names; the semantics is `Corrected.Step Corrected.uniform`
  (`CorrectedReduction.lean`). The naive reading, which can capture, is kept only
  for the separating theorems.
- **REFL**: a process inspects its own future, emitting the successor state as a
  guarded listener. Modulo the bag laws it quotes the canonical representative
  of the successor (`CorrectedReflection.lean`).

Names *are* quoted processes (`@(P)`), which is what makes the calculus reflective.

Part of `../../../../../../papers/process-calculi.tex` (Section 5).

## Syntax

```
P, Q ::= 0 | P | Q | for(t <- x) P | x?P | *x
x    ::= @(P)
t    ::= (P) | true | false | n | s | sym
```

`for(t <- x) P` — guarded input; `x?P` — reflection; `@(P)` — quote;
`*x` — drop (unquote). Two language definitions: `mettaCalc` (COMM + REFL)
and `mettaCalcCommOnly` (COMM only, used inside the REFL premise to
avoid self-reference).

## Modules

| File | Contents |
|------|----------|
| `Syntax.lean` | Grammar as `Pattern` abbreviations; `commSymRule`, `reflRule`; `mettaCalc` / `mettaCalcCommOnly` `LanguageDef.Source` |
| `StructuralCongruence.lean` | `SC` relation (11 constructors: refl, symm, trans, alpha as syntactic identity, par_singleton, par_nil_left/right, par_comm, par_assoc, par_perm, par_cong); paper-mapped equivalence theorems. Quote/drop is the `QuoteDrop` equation of the `mettaCalc` language definition, not an `SC` constructor |
| `Reduction.lean` | Dot-substitution (`dotBindings`, `applyDot`); fuel-bounded MGU (256 steps, occurs check); the naive `step`, which can capture, kept only for the separating theorems |
| `CorrectedUnification.lean` | First-order heads for MeTTa-IL patterns; principal idempotent occurs-checked unifier |
| `CorrectedReduction.lean` | The semantics: capture-avoiding COMM and REFL (`Corrected.Step`, admissions `conventional`, `uniform` and `closing`), locally nameless closed forms, `AlphaEq`; executable `cstep` with `cstep_sound_uniform` and `cstep_complete` |
| `CorrectedAlpha.lean` | On tame processes the manuscript's alpha-equivalence is equality of closed forms (`alpha_iff_alphaEq`), with the separating control for codes |
| `CorrectedResidual.lean` | Completeness with residual variables up to renaming (`cstep_complete_residual`); principal unifiers agree up to renaming (`principal_renaming`); the manuscript's dot is not determined up to renaming |
| `CorrectedCongruence.lean` | The corrected step modulo the bag laws (`Corrected.BagStep`) |
| `CorrectedReflection.lean` | REFL quoting the canonical representative of its reduct (`CanonicalBagStep`, `cstepCanon`): sound, complete on the closing fragment including REFL, and the listener depends only on the class of the reduct |
| `CorrectedNominal.lean` | Patterns that quote guards: closing commutes with capture-free substitution of closed values (`closeIn_psubst_closed`), so alpha-unification is first-order unification of closed forms (`alphaEq_psubst_iff`); principality and escaping codes |
| `CorrectedAdequacy.lean` | Corrected COMM as one firing of the transform candidate step (`comm_adequacy_corrected`) |
| `CorrectedControls.lean` | Separating examples: the literal rule admits capture (`literal_rule_admits_capture`); the corrected step does not (`capture_not_conventional_step`); nested reflection |
| `Premises.lean` | `PremiseProgram` IR: two relations, two builtins; machine-checked stratification and well-formedness |
| `Adequacy.lean` | Premise-runtime adequacy for the corrected COMM: witness adapter supplied with the process's free names, `comm_witness_sound` at root redexes on any channel, `stepViaPremiseContract_sound` (every reduct is a step modulo the bag laws), `stepViaPremiseContract_complete_comm` (COMM between two elements of one bag), controls where it stops |
| `Interoperability.lean` | `toRhoSharedProc?` translation; shared-core forward/backward simulation and star-closure bisimulation w.r.t. rho-calculus |
| `PaperMap.lean` | Theorem index mapping the paper's equations and rules to Lean proofs; `paper_shared_to_rho_*` family |
| `Regression.lean` | Positive/negative canaries for COMM and REFL (`paper_comm_positive`, `paper_refl_negative`, ...) |
| `RelationNames.lean` | Single source of truth for relation and builtin string identifiers |

## Parallel spaces and guarded transactions

A common space/channel carrier does not impose a common access policy.
`SpaceInteraction.lean` distinguishes persistent observation from linear
consumption, and its guarded transactions select atoms with a shared binding
environment before consuming claims and publishing continuations. Its
`DirectCommBridge` expresses symmetric MeTTa-calculus contact as a transaction
that consumes both guarded parties. Ordinary queries can instead observe
reusable facts.

| File | Role |
|------|------|
| `SpaceChannelBoundary.lean` | Read, consume and republish laws, with controls separating their concurrency |
| `FootprintedSpaceTransactions.lean` | Frame laws and diamonds under certified read/write footprints |
| `TransactionResources.lean` | Two-sided correspondence between guarded network firings and located resource occurrences |
| `TransactionWaves.lean` | Selection of finite compatible waves, exact chosen-trace correspondence and certificates through the existing observation-control interface |

The wave selector is defined once for resource systems in
[`ResourceWaves.lean`](../../../GSLT/Causality/ResourceWaves.lean).
It checks the total consumption of the proposed wave plus its shared read
requirements against one snapshot. Selected and deferred occurrences exactly
partition the catalogue, including duplicates. The selected wave is
inclusion-maximal at that snapshot, and every worker order executes through
the guarded network rules to the same final network. Two work directives at
one location can therefore run together while reading one persistent fact.
The fork/join control defers a join until both worker results exist, then
selects it at the next snapshot and executes the complete workflow through
the native guarded transaction rules.

The relational controls reuse MeTTaIL's `matchArgs` and `mergeBindings` for
`Edge(a, middle), Edge(middle, end)`. All pairs of four stored rows are
searched: two valid bindings produce `TwoHop(a, c)` and `TwoHop(a, d)`, an
inconsistent middle node is rejected, and the full input relation survives.
Both answers execute in one wave despite sharing a premise. Separate
symmetric-contact controls unify two incomplete assignment terms and
substitute the resulting bindings into both continuations through actual
direct COMM and its guarded-transaction interpretation.

This guarantee applies to the supplied finite catalogue. It does not assert
maximum task count, fairness, discovery of every match, or exploration of
conflicting alternatives. Deferred work is revalidated against subsequent
snapshots. Equality of final networks also does not equate chronological
traces or provenance-sensitive observations. Complete-bag demand authorizes
the supplied batch; first-witness demand remains controlled.

[`ResourceSelection.lean`](../../../GSLT/Causality/ResourceSelection.lean)
separates availability validation from complete-match validation. Its
`commitAll` checks that a captured predicate result is still the entire current
match bag before consumption. New matches invalidate the capture, including
an earlier empty result; insertions outside the predicate preserve it.
This is a pure snapshot operation, whose atomic runtime realization requires
an implementation refinement.

## What an answer rests on

The condition of a rule can be a program that searches, writes and asks for
other rules. The files below, in [`OccurrenceCommits`](OccurrenceCommits),
treat its steps as commits on a store in which every atom is an occurrence of
its own. The steps on the path to an answer compose to one commit. The path
runs at another store, with the same answer, exactly if this commit is enabled
there and no identity is found that the path made and took again. If others act
between the steps, the firing has to check what the path borrowed. What the
path took it owns.

| File | Contents |
|------|----------|
| [`PathComposition.lean`](OccurrenceCommits/PathComposition.lean) | The composite of a path: where it is enabled, what it does, and what it forgets |
| [`InterleavedPaths.lean`](OccurrenceCommits/InterleavedPaths.lean) | Paths whose steps ran among the steps of others, and when path and firing are one step |
| [`RuleImages.lean`](OccurrenceCommits/RuleImages.lean) | Loans by label instead of identity, and the link to the [rule algebra](../../../Algebra/RuleAlgebra/DerivedRule.lean) |
| [`ProgramPaths.lean`](OccurrenceCommits/ProgramPaths.lean) | Replay of an answer, commit after other steps, and asking again |
| [`NestedRules.lean`](OccurrenceCommits/NestedRules.lean) | Conditions that ask for the firing of other rules, to any depth |
| [`SearchAnswers.lean`](OccurrenceCommits/SearchAnswers.lean) | All answers, some answer and the first answer of a search that only reads; cuts, defaults and caught errors |
| [`NamedValues.lean`](OccurrenceCommits/NamedValues.lean) | Named values and the revisions of a memory as occurrences |
| [`SnapshotReads.lean`](OccurrenceCommits/SnapshotReads.lean) | Programs that look at one snapshot, as steps that only read |

## Key Results

- **COMM/REFL canaries** (`paper_comm_positive` / `paper_comm_negative`,
  `paper_refl_positive` / `paper_refl_negative`): validate the corrected step (`cstep`), its unifier and
  dot-substitution at the kernel level.
- **Corrected COMM** (`CorrectedReduction.lean`): `cstep_sound_uniform` (every
  executable reduct of a calculus term is a `Corrected.Step uniform`) and
  `cstep_complete` (closing fragment, up to `AlphaEq`); `capture_not_conventional_step`
  separates it from the naive reading.
- **Residual variables** (`CorrectedResidual.lean`): `cstep_complete_residual`, on
  guard-free patterns every uniform step is an executable reduct up to renaming
  its residual names, by a renaming that fixes the free names of the source.
- **Alpha** (`CorrectedAlpha.lean`): `alpha_iff_alphaEq` on tame processes.
- **REFL modulo the bag laws** (`CorrectedReflection.lean`): `cstepCanon_complete`,
  `reflect_respects_bagEq`.
- **Premise contract** (`Adequacy.lean`): `comm_witness_sound`, every corrected
  witness at a root redex is a corrected step; `stepViaPremiseContract_sound`;
  `stepViaPremiseContract_complete_comm`; `premise_contract_no_capture`.
- **`sharedCore_stepStar_bisimulation`** (declared in `Interoperability.lean`):
  combined star-level forward + backward shared-core bisimulation between
  MeTTa-calculus and rho-calculus on the quote/drop/parallel fragment.
- **SC paper map**: the four par/nil structural-congruence equations are verified
  in `PaperMap.lean` — `paper_equiv_par_nil_left`, `paper_equiv_par_nil_right`,
  `paper_equiv_par_comm`, `paper_equiv_par_assoc`. (Quote/drop is the `QuoteDrop`
  equation of the `mettaCalc` language definition in `Syntax.lean`, not an `SC` constructor.)

## Historical formalization inventory

The June 22 inventory recorded 9 `.lean` files, 1,174 lines, with **0 `sorry`** (comment-stripped). No source-level
`axiom` declarations appear in these files — this is a source grep, *not* a
per-theorem `#print axioms` audit, so a theorem can still inherit a Mathlib axiom
transitively.

**Trusted base — `native_decide`.** That inventory recorded 30 `native_decide` invocations across 6
of the 9 files — these are the paper-map / regression / adequacy fixtures, which
compile-evaluate rather than kernel-check, so they enlarge the trusted base (they
trust the Lean compiler) and are flagged for migration to kernel `decide`:

- `Regression.lean` — 10
- `Reduction.lean` — 6
- `Adequacy.lean` — 5
- `PaperMap.lean` — 4
- `Interoperability.lean` — 3
- `Premises.lean` — 2

These counts are historical, rather than a current directory audit.
The finite-wave extension above uses kernel-checked controls, without
`native_decide`. Reproduce the source scans from this directory — note the `sorry` regex is a *raw* scan that also
matches prose in comments/strings, so the figure of 0 above is the authoritative
comment-stripped count:

```bash
# sorry occurrences (raw — also matches comment/string mentions):
rg -n --glob '*.lean' '\bsorry\b' .
# axiom declarations (prints nothing):
rg -n --glob '*.lean' '^\s*(@\[[^]]*\]\s*)*axiom\s' .
# native_decide occurrences (the 30 disclosed above):
rg -n --glob '*.lean' 'native_decide' .
```

## References

- Lucius Gregory Meredith (2024). [*The MeTTa Calculus*](https://github.com/leithaus/rho4u/tree/master/metta-calculus).
  The manuscript's `metta-calculus.core.tex` gives the symmetric COMM and
  reflective REFL rules formalized here.
- Lucius Gregory Meredith, Ben Goertzel, Jonathan Warrell, Adam Vandervorst (2023).
  [*Meta-MeTTa: an operational semantics for MeTTa*](https://arxiv.org/abs/2305.17218)
  — the published operational-semantics companion for MeTTa.
- L.G. Meredith & M. Radestock (2005). *A Reflective Higher-Order Calculus*,
  Electronic Notes in Theoretical Computer Science 141(5), 49-67 —
  [DOI:10.1016/j.entcs.2005.05.016](https://doi.org/10.1016/j.entcs.2005.05.016)
  — the origin of the "names are quoted processes" reflective design.

---
*Status (drafted 2026-06-22 by Claude Code, Opus 4.8): 9 .lean files, 0 with sorries.*
