# Mettapedia formalized mathematics encyclopedia

Mettapedia hosts formalizations across probability theory, information theory, logic, set theory, and related areas.

## High-level structure

The library's top-level areas are the directories of `Mettapedia/`:

```
Algebra/  Algorithms/  Analysis/  AutoBooks/  Bridge/  CategoricalLogic/  CategoryTheory/
Coalgebra/  CognitiveArchitecture/  Combinatorics/  Computability/  Conformance/  Cybernetics/
Data/  DecisionTheory/  DocText/  Documentation/  Enactive/  Ethics/  Evidence/  Examples/
Exploratory/  FluidDynamics/  FoundationalMeaning/  GSLT/  GraphTheory/  GroupTheory/  Hyperseed/
Implementation/  InformationTheory/  KR/  Languages/  LearningTheory/  Linguistics/  Lists/
Logic/  MachineLearning/  Machines/  MeasureTheory/  MettaKernel/  NARS/  OSLF/  Order/
Ownership/  PLN/  ProbabilityTheory/  Problems/  Protocols/  QuantumTheory/  Sequences/
SetTheory/  Tools/  Topology/  TypeTheory/  UniversalAI/  UniversalAlgebra/  Util/  Validation/
external/
```

## Toolchain

- The toolchain uses Lean 4.36.0 (see `lean-toolchain`).
- The Mathlib revision is recorded in `lake-manifest.json`.
- The default local developer configuration is `lakefile.lean`. It uses local
  repos in `../externals/` (TauCeti, ordered_semigroups, Foundation, cslib, PolyFun,
  exchangeability, provenance, Metatheory, certifyingDatalog and
  spectral-books), in `../standalone/` (`mm-lean4` and the Knuth-Skilling
  foundations), and the sibling packages [lean4lean-model](../lean4lean-model/README.md), `../algorithms`,
  `../batteries/mettail-core` and `../batteries/gf-core`.
- `../bootstrap_local_repos.sh` records published dependency revisions;
  `../upgrades/4.36.0/externals.json` records migration source fingerprints
  and the migration patches applied to fresh checkouts.
  Existing editable dependency checkouts can differ from those revisions and
  must be checked when reproducing a build.
- The Lean model reads the upstream commit in `../lean4lean-model/REVISION`.
  After a pin change or on a machine that already has the other dependencies,
  run `python3 ../lean4lean-model/prepare.py --fetch` from this directory.

## Build

```bash
./lean/bootstrap_local_repos.sh
cd lean/mettapedia
lake exe cache get
scripts/check_library_sanity.sh
```

- `bootstrap_local_repos.sh` clones the local editable repos into
  `lean/externals/` and `lean/standalone/` if they are missing, then leaves
  existing working trees alone.
- The build runs from `lean/mettapedia`.
- The first build should run `lake exe cache get` to fetch mathlib oleans.
- Prefer targeted `lake update <pkg>` over bare `lake update`; the bare form
  can bump transitive dependencies beyond the pinned toolchain.

### Qualification and source coverage

`scripts/check_library_sanity.sh` builds the library aggregates and comparison
entrypoints, checks their freshness with `lake --no-build build`, and checks
tracked internal imports, source coverage and the required local dependencies'
effective source fingerprints. `--no-build` skips compilation;
`--coverage` checks sources only; `--list` prints the target list. A nonzero
status means qualification is incomplete.

The coverage check reads Lean import headers, including `public` and `meta`
imports and nested comments. It reports modules outside the named roots'
transitive import closure, separately from missing imports and build failures.
Such modules need review: absence from an aggregate does not make a theorem
obsolete or justify its removal. Coverage is not an axiom audit or a proof of
build success. Separate Lake packages, such as `../krenn`, need their own builds.

The complete inventory, coverage lists and current source hashes are written to
`.lake/library-sanity-coverage.json`; set `SANITY_COVERAGE_REPORT` to choose a
different output file. Run the tooling's regression tests with
`python3 scripts/test_library_sanity.py`.

## Lean modules

Every file under `Mettapedia/` is a module of Lean's module system. An edit
rebuilds only the files whose imports see a changed interface, rather than
everything above the edited file.

- A file starts with `module`, imports with `public import`, and puts its
  declarations in `@[expose] public section`, so that importers can unfold its
  definitions in `rfl` and `decide`.
- Public statements and exposed bodies can name only public declarations. A
  helper they use is public, or `protected` with qualified uses when its short
  name would collide; helpers used only in proofs stay `private`. When a private
  helper becomes public, check that no reference to its short name now resolves
  to a same-named public declaration of an opened namespace instead.
- A `@[simp] private` lemma is not a simp lemma in importing files.
- Commands that run imported code (`#eval`, `#guard`, kernel replays) need
  `public meta import M` beside `public import M`.
- Kernel evaluation of core functions whose bodies Lean does not expose (for
  example `Nat.repr` or the string prefix tests) needs an `import all` of exactly
  those core modules, with a comment, in the file that evaluates them. Do not
  `import all` Mettapedia modules.
- A `def main` must be `public` for a `lean_exe` to link.

### Optional integrations

Three integrations build only on request: LeaTTa (`-Kleatta`), the transform
engine's Lean specification (`-Ktcalc`) and the con-leche set model
(`-Kconleche`). The comments in `lakefile.lean` give the exact commands.

The [Lean core guide](Mettapedia/Languages/Lean/README.md) maps lean4lean's
thirteen rules to the authored GSLT and shows how to interpret a Transform
answer in the con-leche set model.

## Notable subprojects

- `Examples/PLN/`
  - Examples/PLN hosts worked PLN and WM-PLN curriculum examples, including
    raven induction, disease abduction, multi-source evidence, estimator
    envelopes, WM-4 introspection, and the LC/BinaryEvidence logic tower.

- `../standalone/ks-foundations-of-inference/`
  - Standalone package hosting the Knuth-Skilling Foundations of Inference proofs

- `ProbabilityTheory/Cox/`
  - ProbabilityTheory/Cox hosts Cox-style probability calculus formalization

- `InformationTheory/ShannonEntropy/`
  - InformationTheory/ShannonEntropy hosts Shannon entropy formalization

- `Logic/`
  - Logic hosts PLN, evidence quantales, Solomonoff induction, exchangeability, and world model calculus

- `SetTheory/BorelDeterminacy/`
  - SetTheory/BorelDeterminacy hosts Borel determinacy formalization

- `OSLF/`
  - OSLF hosts core OSLF and GSLT formalizations

- `GSLT/`
  - GSLT hosts the categorical specification layer for OSLF

- `GSLT/Compilation/`
  - GSLT/Compilation hosts the compiler from GSLT language definitions to the
    transform calculus and its correctness proofs: for every language
    definition, reachability under the compiled rules coincides with the
    language's multi-step reduction followed by its equivalence

- `Languages/GF/`
  - Languages/GF hosts GF abstract syntax, Czech morphology, English clause construction, and an NTT semantic bridge

- `Languages/ProcessCalculi/`
  - Languages/ProcessCalculi hosts pi-calculus, rho-calculus, spice calculus, and pi-to-rho encoding

- `CategoryTheory/`
  - CategoryTheory hosts NativeTypeTheory, a PLN categorical instance, and de Finetti categorical development

- `CognitiveArchitecture/`
  - CognitiveArchitecture hosts MetaMo, OpenPsi, MicroPsi, and value-system models

- `../externals/ordered_semigroups/`
  - External package hosting the ordered semigroup formalization

- `UniversalAI/`
  - UniversalAI hosts Hutter (2005) Chapters 4–7: AIXI agents, value functions, intelligence measure, time-bounded AIXI, problem classes, multi-agent extensions, self-modification, Gödel machines (~68K lines, 164 files)

- `Logic/HOL/`
  - Logic/HOL hosts Church-style higher-order logic: Henkin semantics, classical + intuitionistic soundness, Lindenbaum quotients, Henkinization, logical induction, probabilistic semantics (604 files)

- `UniversalAI/UniversalPrediction/`
  - UniversalAI/UniversalPrediction hosts Solomonoff–Hutter universal prediction theory (Chapters 2–3): prefix measures, enumeration, convergence, loss/error bounds, optimality (47 files, ~13.9K lines)

- `TypeTheory/Calculi/TwoSortPiSigmaId/`
  - TypeTheory/Calculi/TwoSortPiSigmaId hosts the two-sort Pi/Sigma/Id kernel and general declaration mechanism (with a MeTTa fragment bridge in `Languages/MeTTa/Experimental/TwoSortPiSigmaId/`)

- `Ethics/`
  - Ethics hosts Gewirth PGC formalization (port of Fuenmayor & Benzmüller AFP Isabelle/HOL work into Lean 4; drops 5 of 8 axioms as unnecessary)

- `Conformance/`
  - Conformance hosts runtime/spec boundary testing: kernel-checked I→O derivation proofs matching unit test expectations (9 files, ~4.5K lines)

- `CategoricalLogic/`
  - CategoricalLogic hosts categorical logic formalization

## Lean to mettail-rust example

The roundtrip and benchmark scripts live in the companion `mettail-rust`
repository, outside this repository.

```bash
# in a mettail-rust checkout:
./scripts/roundtrip_mettaminimal.sh
./scripts/bench_mettaminimal_roundtrip.sh
```

- the exporter is `scripts/lean/ExportMeTTaMinimalRoundTrip.lean` in that repository.

## Status review

- Proof completeness varies by subproject.
- Use `rg -n "s[o]rry" Mettapedia/` to find proof gaps.
- `../standalone/ks-foundations-of-inference/README.md` contains the
  Knuth-Skilling structure and build targets.

```bash
rg -n "s[o]rry" Mettapedia/
```

## Contribution

- Contributions require explicit proofs.
- Contributions require documented theorem sources.
- Contributions require frequent `lake build` checks.

## External repo policy

- Canonical public repository: [zariuq/MeTTapedia](https://github.com/zariuq/MeTTapedia).
- Keep `origin` appropriate to the checkout and give collaboration forks
  explicit remote names.
- See `EXTERNAL_REPOS.md` for exact commands.
