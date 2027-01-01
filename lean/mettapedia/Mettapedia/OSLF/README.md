# Operational Semantics in Logical Form (OSLF)

A rewrite rule describes one possible move.
OSLF derives behavioral types from the operational rules of a language.
[CeTTa](https://github.com/zariuq/CeTTa/blob/2db69bfab3320ca5dfa77a7e2c5062777a4f76eb/docs/oslf.txt) answers questions about programs with replayable evidence.
MeTTapedia formalizes the construction and the soundness theorems in Lean 4.
The [paper](../../../../papers/OSLF.pdf) explains the connection between proof and execution ([TeX](../../../../papers/OSLF.tex)).

## A coin with two outcomes

The [coin example](../../artifacts/oslf-languages/Coins.module) allows two outcomes for `Toss`.
`(Show s)` leads to `s`.

```text
Show(H) ──Reveal──▶ H ◀──TossH── Toss ──TossT──▶ T ◀──Reveal── Show(T)
```

`(dia (is H))` requires at least one step to `H`.
`(box (is H))` requires `H` after every step.

## Questions in CeTTa

Install the [toolchain for CeTTa](https://github.com/zariuq/CeTTa/blob/2db69bfab3320ca5dfa77a7e2c5062777a4f76eb/README.md#requirements).
These commands use [CeTTa revision `2db69bfab`](https://github.com/zariuq/CeTTa/tree/2db69bfab3320ca5dfa77a7e2c5062777a4f76eb).
The module path precedes the formula, the subject and the round limit.

```bash
rev=2db69bfab3320ca5dfa77a7e2c5062777a4f76eb
curl -fL "https://github.com/zariuq/CeTTa/archive/$rev.tar.gz" -o CeTTa.tar.gz
tar -xzf CeTTa.tar.gz
cd "CeTTa-$rev"
make BUILD=core oslf

p=tests/tcalc/modules/oslf/Coins.module
runtime/oslf "$p" '(dia (is H))' Toss 1
q='(box (is H))'
runtime/oslf "$p" "$q" Toss 1 > runtime/toss.json
runtime/oslf --replay "$p" "$q" Toss runtime/toss.json
```

Read the `answer` field in each JSON record.
The first query returns `established` via `TossH`.
`TossT` supplies a counterexample to the second query, so the answer is `refuted`.
`--replay` returns `{"checked":"refuted"}`.

Remove `TossT` from a copy of the language.
The universal claim becomes `established`.
`observations[0].complete` is `true` in the new answer.
`H` is the only successor.
`--replay` rejects the old counterexample with exit status 2.

```bash
sed '/TossT :/d' "$p" > runtime/Heads.module
runtime/oslf runtime/Heads.module "$q" Toss 1
runtime/oslf --replay runtime/Heads.module "$q" Toss runtime/toss.json
```

The [replay procedure](https://github.com/zariuq/CeTTa/blob/2db69bfab3320ca5dfa77a7e2c5062777a4f76eb/docs/oslf-replay.txt) shares the language reader, the equality test and the transition engine with the original search.

### Successors and predecessors

`before` requires at least one matching predecessor.
`alwaysBefore` checks every predecessor.
`Toss` and `(Show H)` lead to `H`.

```bash
runtime/oslf "$p" '(before (is Toss))' H 1
runtime/oslf "$p" '(alwaysBefore (is Toss))' H 1
```

`(Show H)` refutes the claim about all predecessors.
The [Lean adjunction](Framework/TypeSynthesis.lean) pairs `dia` with `alwaysBefore`.

No term satisfies `bot`.
`(box bot)` holds at `H` because no rule starts at `H`.
`(and (dia top) (box P))` requires progress and agreement on `P`.

### Reachability with a search budget

Each trailing number sets a round limit.
`Low` leads to `High` through `Mid`.

```bash
runtime/oslf tests/tcalc/modules/oslf/Levels.module '(reach High)' Low 0 1 2
```

The first two queries return `suspended`.
The third query returns `established`.
A suspension leaves the question open.

The reader rejects `(Show Z)` before search.
`Show` expects a side, and `Z` is a number.

The [parcel tutorial](https://github.com/zariuq/CeTTa/blob/2db69bfab3320ca5dfa77a7e2c5062777a4f76eb/docs/oslf-start.txt) starts with a complete `.module` file.
The [syntax reference](https://github.com/zariuq/CeTTa/blob/2db69bfab3320ca5dfa77a7e2c5062777a4f76eb/native/gslt/INTERFACE.txt) describes the supported declarations.

## Proof in Lean

Use `git clone https://github.com/zariuq/MeTTapedia.git ../MeTTapedia` for a fresh checkout.
Follow the [Lean setup](../../README.md#build) in the MeTTapedia repository.
Save the following example as `lean/mettapedia/Toss.lean`.
It imports the [definition of `coins`](NativeTypes/GeneratedLogic/JudgmentControls.lean).

```lean
import Mettapedia.OSLF.Framework.TypeSynthesis
import Mettapedia.OSLF.NativeTypes.GeneratedLogic.JudgmentControls

open Mettapedia.OSLF.Framework.TypeSynthesis
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.OSLF.NativeTypes.GeneratedLogic.JudgmentControls

#check langGalois coins
#eval judge [] (.possibly .any (.is heads)) toss
#eval judge [] (.necessarily .any (.is heads)) toss

example : OpenHolds Coins [] (.possibly .any (.is heads)) toss :=
  askOpen_proved (show judge [] (.possibly .any (.is heads)) toss =
    .proved (.instances 1) by decide +kernel)

example : ¬ OpenHolds Coins [] (.necessarily .any (.is heads)) toss :=
  askOpen_refuted (show judge [] (.necessarily .any (.is heads)) toss =
    .refuted (.atInstance toss (.closedRegion 4)) by decide +kernel)
```

Run these commands in `lean/mettapedia`.

```bash
lake build Mettapedia.OSLF.Framework.TypeSynthesis \
  Mettapedia.OSLF.NativeTypes.GeneratedLogic.JudgmentControls
lake env lean Toss.lean
```

`judge` returns `.proved` for the first question and `.refuted` for the second question.
`.necessarily` corresponds to `box`.
[`askOpen_proved`](NativeTypes/GeneratedLogic/Judgments.lean) and [`askOpen_refuted`](NativeTypes/GeneratedLogic/Judgments.lean) justify these conclusions.

These proofs concern the Lean definitions.
Native tests check the C implementation separately.

## Worked examples

Run these commands from the CeTTa directory.

### Evaluation orders

The [lambda example](https://github.com/zariuq/CeTTa/blob/2db69bfab3320ca5dfa77a7e2c5062777a4f76eb/tests/tcalc/modules/cek/LocalStrategies.module) defines `ByName` and `ByValue`.
The body of the function is `Ok`.

```bash
p=tests/tcalc/modules/cek/LocalStrategies.module
t='(RunTerm (App (Lam (lam x Ok)) (App Ok Ok)))'
q='(reach (ResultTerm Ok))'
runtime/oslf "$p" "$q" "$t" 8 strategy=ByName
runtime/oslf "$p" "$q" "$t" 8 strategy=ByValue
```

CeTTa reports `established` for `ByName` and `refuted` for `ByValue`.
`ByName` skips the argument.
`ByValue` requires a value for `(App Ok Ok)`.
No rule reduces this application.

### Quorum intersection

[`Pair`](https://github.com/zariuq/CeTTa/blob/2db69bfab3320ca5dfa77a7e2c5062777a4f76eb/examples/oslf/Consensus.module) reaches the common members of two groups.
`atLeast` counts distinct successors.
Every pair of groups shares at least two voters.
`East` and `North` share `Ben` and `Cid` only.

```bash
p=examples/oslf/Consensus.module
runtime/oslf --ask "$p" '(everyOf PairSort (atLeast 2 top))' 4
runtime/oslf --ask "$p" '(everyOf PairSort (atLeast 3 top))' 4
```

### Communication with a purse

[`PaidRho`](https://github.com/zariuq/CeTTa/blob/2db69bfab3320ca5dfa77a7e2c5062777a4f76eb/examples/Purses.module) consumes one coin per communication.
The empty purse blocks `Comm`.
Both answers assume `QuoteDrop`.
Each answer record lists the equation under `assuming`.

```bash
p=examples/Purses.module#PaidRho
r='(Par (bag (Receive (fvar a) (lam x (Drop x))) (Send (fvar a) Nil)))'
runtime/oslf "$p" '(dia (rule Comm) top)' "(Paid $r (Coin None))" 4
runtime/oslf "$p" '(dia (rule Comm) top)' "(Paid $r None)" 4
```

### Conflicting reports

[`Forecast`](../../artifacts/oslf-languages/world/WorldModel.module) combines two weather reports in the [world model](NativeTypes/Product/WorldQuestions.lean).
The reports disagree about rain.
`Dusk` contributes zero evidence about the wind.
An explicit rule supplies this zero.
An open relation supplies no such default.

Place the MeTTapedia checkout beside the CeTTa directory.

```bash
wm=../MeTTapedia/lean/mettapedia/artifacts/oslf-languages/world/WorldModel.module
runtime/oslf "$wm" '(reach (Combine Support Oppose))' '(Extract (Revise Dawn Dusk) Rain)' 6
runtime/oslf "$wm" '(reach Oppose)' '(Extract (Revise Dawn Dusk) Wind)' 6
```

## Compiler outputs

- `--ntt` lists the available operations.
- `--ntt-module` generates a grammar for typed predicates.
- `--transform` emits the step program.

The observer handles equations and search coverage separately.
`./cetta --oslf` and `runtime/oslf` use the same library.

```bash
p=tests/tcalc/modules/oslf/Coins.module
runtime/oslf --ntt "$p"
runtime/oslf --ntt-module "$p" > runtime/CoinPredicates.module
runtime/oslf --ntt runtime/CoinPredicates.module
runtime/oslf --transform "$p" > runtime/Coins.tcalc
make BUILD=core cetta
./cetta --oslf "$p" '(dia (is H))' Toss 1
```

The [C interface](https://github.com/zariuq/CeTTa/blob/2db69bfab3320ca5dfa77a7e2c5062777a4f76eb/native/oslf/oslf.h) reuses an installed [graph-structured lambda theory](../GSLT/README.md) through `cetta_oslf_from_gslt`.
The [comparison suite](https://github.com/zariuq/CeTTa/blob/2db69bfab3320ca5dfa77a7e2c5062777a4f76eb/tests/oslf/matrix.metta) checks answers and evidence replay on the [published question tables](../../artifacts/oslf-languages/).

## Results in Lean

[`CoreMain`](CoreMain.lean) collects the core results.
[`GeneratedLogic`](NativeTypes/GeneratedLogic.lean) collects the executable constructions.

- [`LanguageDef.Source`](MeTTaIL/Syntax.lean) describes sorts, constructors, equations and rewrite rules.
- [`LanguageDef.Source.toCore`](MeTTaIL/CoreLanguageDef.lean) returns [`CoreLanguageDef`](MeTTaIL/CoreLanguageDef.lean) after successful validation.
- [`LanguageDef L`](../GSLT/LanguageDef/Authoring.lean) combines a base with a [layer of declarations](../GSLT/LanguageDef/CheckedLayers.lean).
- [`StrategyExamples`](../GSLT/Control/StrategyExamples.lean) compares two strategy catalogues on one checked core.
- [`ContextualStep`](MeTTaIL/ContextualStep.lean) derives contextual steps from declared premises.
- [`langOSLFUsing`](Framework/TypeSynthesis.lean) uses equation-invariant predicates.
- [`TinyML`](Framework/TinyMLInstance.lean) illustrates modal typing rules for thunks and injection.
- [`FiniteStructure.check_iff`](NativeTypes/GeneratedLogic/Finite.lean) relates evaluation to satisfaction on finite structures.
- [`ask_decides`](NativeTypes/GeneratedLogic/Completeness.lean) and [`ask_decides_modulo`](NativeTypes/GeneratedLogic/CompletenessModulo.lean) give sufficient conditions for a definite answer.
- The [halting reduction](SatisfactionUndecidable.lean) excludes a general decision procedure.

[`canForce`](NativeTypes/GeneratedLogic/ReachabilityPolicy.lean) expresses strategic reachability in turn-based games.
[`uniform_reachability_policy`](NativeTypes/GeneratedLogic/ReachabilityPolicy.lean) gives one positional policy for all winning states.
The policy preserves every reply of the environment.

## Further reading

Meredith and Stay derive spatial-behavioral types in [Operational Semantics in Logical Form](https://github.com/leithaus/rho4u/blob/main/oslf/oslf.pdf).
Williams and Stay develop the categorical construction in [Native Type Theory](https://doi.org/10.4204/EPTCS.372.9).
The [CeTTa paper](../../../../papers/CeTTa.pdf) describes the MeTTa dialects, the C runtime and the embedding interface.
The [OSLF inventory](Framework/FULLStatus.lean) and the [NTT inventory](Framework/NTTClaimTracker.lean) record proved results and open questions.
