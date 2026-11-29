import Mettapedia.Logic.Prolog.Syntax
import Mettapedia.Logic.Prolog.SourceSignature
import Mettapedia.Logic.Prolog.SourceSignatureRegression
import Mettapedia.Logic.Prolog.ReaderLexer
import Mettapedia.Logic.Prolog.ReaderLexerRegression
import Mettapedia.Logic.Prolog.ReaderNumber
import Mettapedia.Logic.Prolog.ReaderNumberRegression
import Mettapedia.Logic.Prolog.ReaderOperator
import Mettapedia.Logic.Prolog.ReaderOperatorRegression
import Mettapedia.Logic.Prolog.ReaderTerm
import Mettapedia.Logic.Prolog.ReaderTermRegression
import Mettapedia.Logic.Prolog.ReaderSource
import Mettapedia.Logic.Prolog.ReaderSourceRegression
import Mettapedia.Logic.Prolog.ReaderDCG
import Mettapedia.Logic.Prolog.ReaderDCGRegression
import Mettapedia.Logic.Prolog.ReaderDCGAudit
import Mettapedia.Logic.Prolog.ClauseReflection
import Mettapedia.Logic.Prolog.ClauseReflectionRegression
import Mettapedia.Logic.Prolog.ClauseReflectionAudit
import Mettapedia.Logic.Prolog.ReaderLoader
import Mettapedia.Logic.Prolog.ReaderDirective
import Mettapedia.Logic.Prolog.ReaderConditional
import Mettapedia.Logic.Prolog.ReaderConditionalRegression
import Mettapedia.Logic.Prolog.ReaderSWIProfile
import Mettapedia.Logic.Prolog.ReaderLoaderRegression
import Mettapedia.Logic.Prolog.ReaderProgram
import Mettapedia.Logic.Prolog.ReaderProgramRegression
import Mettapedia.Logic.Prolog.ReaderProgramAudit
import Mettapedia.Logic.Prolog.ReaderUnit
import Mettapedia.Logic.Prolog.ReaderUnitRegression
import Mettapedia.Logic.Prolog.ReaderUnitClosure
import Mettapedia.Logic.Prolog.ReaderUnitClosureRegression
import Mettapedia.Logic.Prolog.ReaderModuleLink
import Mettapedia.Logic.Prolog.ReaderModuleLinkRegression
import Mettapedia.Logic.Prolog.ReaderModuleLinkAudit
import Mettapedia.Logic.Prolog.ReaderLoadRuntime
import Mettapedia.Logic.Prolog.ReaderLoadRuntimeRegression
import Mettapedia.Logic.Prolog.ReaderLoadRuntimeAudit
import Mettapedia.Logic.Prolog.ReaderUnitAudit
import Mettapedia.Logic.Prolog.RuntimeControl
import Mettapedia.Logic.LP.RuntimeScopedCommit
import Mettapedia.Logic.Prolog.RuntimeControlRegression
import Mettapedia.Logic.Prolog.RuntimeControlMaterializeSoundness
import Mettapedia.Logic.Prolog.RuntimeControlBranchInvariant
import Mettapedia.Logic.Prolog.RuntimeControlSoundness
import Mettapedia.Logic.Prolog.RuntimeControlSoundnessRegression
import Mettapedia.Logic.Prolog.SourceRuntime
import Mettapedia.Logic.Prolog.SourceRuntimeRegression
import Mettapedia.Logic.Prolog.OwnedLists
import Mettapedia.Logic.Prolog.SingleSidedRuleRegression
import Mettapedia.Logic.Prolog.SourceTermOrderRegression
import Mettapedia.Logic.Prolog.RuntimeClauseDecode
import Mettapedia.Logic.Prolog.RuntimeClauseDecodeRegression
import Mettapedia.Logic.Prolog.RuntimeClauseDecodeAudit
import Mettapedia.Logic.Prolog.PureRuntimeSoundness
import Mettapedia.Logic.Prolog.PureRuntimeRegression
import Mettapedia.Logic.Prolog.Core
import Mettapedia.Logic.Prolog.Eval
import Mettapedia.Logic.Prolog.RuntimeErrorSpec
import Mettapedia.Logic.Prolog.FixtureCorpus

/-!
# Prolog Syntax and Characterization Barrel

Barrel import for the canonical LP-based Prolog syntax and the older
pattern-level ISO characterization corpus.

`Syntax.lean` formalizes **Prolog = LP + control** without changing the LP
representation: `Goal.call` contains `Logic.LP.Atom`, all data arguments are
`Logic.LP.Term`, and definite LP programs embed and project back exactly.

`Core.lean`, `Eval.lean`, and `FixtureCorpus.lean` contain a separate
`MeTTaIL.Pattern`-level characterization used to record ISO/Logtalk examples.
That relation is evidence and a requirements source; it is not the executable
resolver and is not the semantic foundation of `Logic.LP.RuntimeQuery`.

## Architecture

```
Mettapedia.Logic.LP                    pure syntax, SLD, runtime, least model
  ↑ reused definitionally by
Mettapedia.Logic.Prolog.Goal/Clause    Prolog control syntax

Mettapedia.Logic.Prolog.PrologGoal     pattern-level ISO characterization
  (separate evidence; not an executable-engine dependency)
```

## File Index

| File | Contents |
|------|----------|
| `Syntax` | canonical `Goal` and neck-typed `Clause` over `Logic.LP`, exact pure-Horn embedding, optional source-clause provenance |
| `SourceSignature` | name/arity-indexed concrete source symbols and exact atomic payloads |
| `ReaderLexer` | SWI-shaped located tokens for the concrete source reader |
| `ReaderNumber` | exact integer, character-code, and IEEE float token interpretation |
| `ReaderOperator` | checked ISO/SWI operator declarations and dynamic updates |
| `ReaderTerm` | operator-aware parsing directly into canonical `Logic.LP.Term` |
| `ReaderSource` | direct clause/directive/DCG classification and normalized clause provenance on canonical terms |
| `ReaderDCG` | SWI-shaped DCG expansion into ordinary canonical clauses |
| `ReaderDCGAudit` | trusted-base gate for expanded-clause provenance |
| `ClauseReflection` | fail-closed source-clause reclassification and complete executable-code agreement |
| `ReaderLoader` | sequential term loading with explicit between-term effects |
| `ReaderDirective` | local and imported read-time operator effects |
| `ReaderConditional` | fail-closed `if`/`elif`/`else`/`endif` source selection before ordinary read-time effects |
| `ReaderSWIProfile` | fail-closed pinned PeTTa/SWI import-operator profile |
| `ReaderProgram` | strict clause/DCG admission into the canonical executable program |
| `ReaderProgramAudit` | trusted-base gate for exact clause-only admission |
| `ReaderUnit` | source-ordered module/import/declaration/initializer obligations over canonical clauses and goals |
| `ReaderUnitClosure` | finite import discovery and collision-safe flat linking with unresolved obligations retained |
| `ReaderModuleLink` | static module/export/import qualification over the same canonical clauses and direct retained goals, with execution separate |
| `ReaderModuleLinkAudit` | trusted-base gate for exact import-forwarding endpoints and absent synthetic provenance |
| `ReaderLoadRuntime` | first-solution source-goal policy over the same persistent canonical runtime, with failure/open/raise/error kept distinct |
| `ReaderUnitAudit` | trusted-base gate for exact canonical clause admission into source units |
| `RuntimeControl` | typed control materialization into the canonical LP heap and variable map |
| `RuntimeControlRegression` | sharing and typed-control executable materialization gates |
| `RuntimeControlMaterializeSoundness` | allocation-only materialization of every typed goal and clause into the canonical heap |
| `RuntimeControlBranchInvariant` | transport of the shared structured-branch checkpoint through typed clause materialization |
| `RuntimeControlSoundness` | shared-step conservation and direct typed-runtime grounding for the pure fragment |
| `SourceRuntime` | concrete read-only `call/N` decoding invoked by the shared runtime |
| `SourceRuntimeRegression` | heap-built callable, argument-extension, DFS, and cut-boundary gates |
| `OwnedLists` | newly authored finite `lists` source, parsed and executed on the shared runtime |
| `SingleSidedRuleRegression` | source-shaped SSU caller-protection, fresh-head binding, and guard-commit gates |
| `SourceTermOrder` | finite SWI-compatible standard order over the canonical heap graph |
| `SourceTermOrderRegression` | executable mixed-number, key-order, stability, and duplicate gates |
| `RuntimeClauseDecode` | finite heap readback and capture-free dynamic clause decoding through `ReaderSource` |
| `RuntimeClauseDecodeRegression` | sharing, separation, control reuse, and rejection canaries for asserted terms |
| `RuntimeClauseDecodeAudit` | trusted-base gate for capture-free rebasing and materialized-heap decoding |
| `PureRuntime` | demand-driven pure-Prolog entrypoint delegating to the canonical LP runtime |
| `PureRuntimeSoundness` | transport of runtime answers to standardized-apart SLD and the least Herbrand model |
| `PureRuntimeRegression` | ordered-answer and control-rejection executable gates |
| `Core` | pattern-level `PrologGoal`, `PEnv`, and fixture helpers |
| `Eval` | `EvalOracle`, `PrologSpace`, `PrologEvalResult` (normal/cutThrown), `PrologEval` (inductive), `PrologConjAll` (derived Prop) |
| `RuntimeErrorSpec` | theorem-level ISO runtime-error boundary map (`instantiation_error`, `type_error(callable, ...)`) |
| `FixtureCorpus` | ISO/Logtalk-sourced fixture theorems (positive + negative constructor-level regressions) |

## Key Design Decisions

- **Canonical calls**: executable predicate calls contain `Logic.LP.Atom`
  directly; the Prolog layer does not own another term or clause language.
- **Pairs-witness pattern** for the characterization relation's conjunction/spaceMatch: avoids `mutual inductive` while
  still expressing "run g on each element of a list" inside the `PrologEval` inductive.
- **`EvalOracle`** abstracts `reduceCall` inside the pattern-level
  characterization. It is not an authority used by the canonical runtime.
- **Cut semantics**: the typed runtime captures the caller's choice depth on
  predicate and meta-call entry. Disjunction is transparent to that depth.
  `Logic.LP.RuntimeScopedCommit` relates these transitions to delimited
  commitment. The pattern-level `Eval` judgment keeps its historical
  left-disjunct cut signal for the PeTTa translation and fixtures.
- **`PrologConjAll`** is a derived `Prop` (not an inductive type), using the pairs witness.

## References

- Lloyd, *Foundations of Logic Programming*, 2nd ed. (1987)
- Sterling & Shapiro, *The Art of Prolog*, 2nd ed. (1994)
- PeTTa `translator.pl`: `translate_expr/3`, `call_goals/1`, `reduce/2`
-/
