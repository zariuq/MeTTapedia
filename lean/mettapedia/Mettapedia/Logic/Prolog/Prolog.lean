module

public import Mettapedia.Logic.Prolog.Syntax
public import Mettapedia.Logic.Prolog.SourceSignature
public import Mettapedia.Logic.Prolog.SourceSignatureRegression
public import Mettapedia.Logic.Prolog.ReaderLexer
public import Mettapedia.Logic.Prolog.ReaderLexerRegression
public import Mettapedia.Logic.Prolog.ReaderNumber
public import Mettapedia.Logic.Prolog.ReaderNumberRegression
public import Mettapedia.Logic.Prolog.ReaderOperator
public import Mettapedia.Logic.Prolog.ReaderOperatorRegression
public import Mettapedia.Logic.Prolog.ReaderTerm
public import Mettapedia.Logic.Prolog.ReaderTermRegression
public import Mettapedia.Logic.Prolog.ReaderSource
public import Mettapedia.Logic.Prolog.ReaderSourceRegression
public import Mettapedia.Logic.Prolog.ReaderDCG
public import Mettapedia.Logic.Prolog.ReaderDCGRegression
public import Mettapedia.Logic.Prolog.ReaderDCGAudit
public import Mettapedia.Logic.Prolog.ClauseReflection
public import Mettapedia.Logic.Prolog.ClauseReflectionRegression
public import Mettapedia.Logic.Prolog.ClauseReflectionAudit
public import Mettapedia.Logic.Prolog.ReaderLoader
public import Mettapedia.Logic.Prolog.ReaderDirective
public import Mettapedia.Logic.Prolog.ReaderConditional
public import Mettapedia.Logic.Prolog.ReaderConditionalRegression
public import Mettapedia.Logic.Prolog.ReaderSWIProfile
public import Mettapedia.Logic.Prolog.ReaderLoaderRegression
public import Mettapedia.Logic.Prolog.ReaderProgram
public import Mettapedia.Logic.Prolog.ReaderProgramRegression
public import Mettapedia.Logic.Prolog.ReaderProgramAudit
public import Mettapedia.Logic.Prolog.ReaderUnit
public import Mettapedia.Logic.Prolog.ReaderUnitRegression
public import Mettapedia.Logic.Prolog.ReaderUnitClosure
public import Mettapedia.Logic.Prolog.ReaderUnitClosureRegression
public import Mettapedia.Logic.Prolog.ReaderModuleLink
public import Mettapedia.Logic.Prolog.ReaderModuleLinkRegression
public import Mettapedia.Logic.Prolog.ReaderModuleLinkAudit
public import Mettapedia.Logic.Prolog.ReaderLoadRuntime
public import Mettapedia.Logic.Prolog.ReaderLoadRuntimeRegression
public import Mettapedia.Logic.Prolog.ReaderLoadRuntimeAudit
public import Mettapedia.Logic.Prolog.ReaderUnitAudit
public import Mettapedia.Logic.Prolog.RuntimeControl
public import Mettapedia.Logic.LP.RuntimeScopedCommit
public import Mettapedia.Logic.Prolog.RuntimeControlRegression
public import Mettapedia.Logic.Prolog.RuntimeControlMaterializeSoundness
public import Mettapedia.Logic.Prolog.RuntimeControlBranchInvariant
public import Mettapedia.Logic.Prolog.RuntimeControlSoundness
public import Mettapedia.Logic.Prolog.RuntimeControlSoundnessRegression
public import Mettapedia.Logic.Prolog.SourceRuntime
public import Mettapedia.Logic.Prolog.SourceRuntimeRegression
public import Mettapedia.Logic.Prolog.OwnedLists
public import Mettapedia.Logic.Prolog.SingleSidedRuleRegression
public import Mettapedia.Logic.Prolog.SourceTermOrderRegression
public import Mettapedia.Logic.Prolog.RuntimeClauseDecode
public import Mettapedia.Logic.Prolog.RuntimeClauseDecodeRegression
public import Mettapedia.Logic.Prolog.RuntimeClauseDecodeAudit
public import Mettapedia.Logic.Prolog.PureRuntimeSoundness
public import Mettapedia.Logic.Prolog.PureRuntimeRegression
public import Mettapedia.Logic.Prolog.Core
public import Mettapedia.Logic.Prolog.Eval
public import Mettapedia.Logic.Prolog.RuntimeErrorSpec
public import Mettapedia.Logic.Prolog.FixtureCorpus

public meta import Mettapedia.Logic.Prolog.Syntax
import all Mettapedia.Logic.Prolog.Syntax
public meta import Mettapedia.Logic.Prolog.SourceSignature
import all Mettapedia.Logic.Prolog.SourceSignature
public meta import Mettapedia.Logic.Prolog.SourceSignatureRegression
import all Mettapedia.Logic.Prolog.SourceSignatureRegression
public meta import Mettapedia.Logic.Prolog.ReaderLexer
import all Mettapedia.Logic.Prolog.ReaderLexer
public meta import Mettapedia.Logic.Prolog.ReaderLexerRegression
import all Mettapedia.Logic.Prolog.ReaderLexerRegression
public meta import Mettapedia.Logic.Prolog.ReaderNumber
import all Mettapedia.Logic.Prolog.ReaderNumber
public meta import Mettapedia.Logic.Prolog.ReaderNumberRegression
import all Mettapedia.Logic.Prolog.ReaderNumberRegression
public meta import Mettapedia.Logic.Prolog.ReaderOperator
import all Mettapedia.Logic.Prolog.ReaderOperator
public meta import Mettapedia.Logic.Prolog.ReaderOperatorRegression
import all Mettapedia.Logic.Prolog.ReaderOperatorRegression
public meta import Mettapedia.Logic.Prolog.ReaderTerm
import all Mettapedia.Logic.Prolog.ReaderTerm
public meta import Mettapedia.Logic.Prolog.ReaderTermRegression
import all Mettapedia.Logic.Prolog.ReaderTermRegression
public meta import Mettapedia.Logic.Prolog.ReaderSource
import all Mettapedia.Logic.Prolog.ReaderSource
public meta import Mettapedia.Logic.Prolog.ReaderSourceRegression
import all Mettapedia.Logic.Prolog.ReaderSourceRegression
public meta import Mettapedia.Logic.Prolog.ReaderDCG
import all Mettapedia.Logic.Prolog.ReaderDCG
public meta import Mettapedia.Logic.Prolog.ReaderDCGRegression
import all Mettapedia.Logic.Prolog.ReaderDCGRegression
public meta import Mettapedia.Logic.Prolog.ReaderDCGAudit
import all Mettapedia.Logic.Prolog.ReaderDCGAudit
public meta import Mettapedia.Logic.Prolog.ClauseReflection
import all Mettapedia.Logic.Prolog.ClauseReflection
public meta import Mettapedia.Logic.Prolog.ClauseReflectionRegression
import all Mettapedia.Logic.Prolog.ClauseReflectionRegression
public meta import Mettapedia.Logic.Prolog.ClauseReflectionAudit
import all Mettapedia.Logic.Prolog.ClauseReflectionAudit
public meta import Mettapedia.Logic.Prolog.ReaderLoader
import all Mettapedia.Logic.Prolog.ReaderLoader
public meta import Mettapedia.Logic.Prolog.ReaderDirective
import all Mettapedia.Logic.Prolog.ReaderDirective
public meta import Mettapedia.Logic.Prolog.ReaderConditional
import all Mettapedia.Logic.Prolog.ReaderConditional
public meta import Mettapedia.Logic.Prolog.ReaderConditionalRegression
import all Mettapedia.Logic.Prolog.ReaderConditionalRegression
public meta import Mettapedia.Logic.Prolog.ReaderSWIProfile
import all Mettapedia.Logic.Prolog.ReaderSWIProfile
public meta import Mettapedia.Logic.Prolog.ReaderLoaderRegression
import all Mettapedia.Logic.Prolog.ReaderLoaderRegression
public meta import Mettapedia.Logic.Prolog.ReaderProgram
import all Mettapedia.Logic.Prolog.ReaderProgram
public meta import Mettapedia.Logic.Prolog.ReaderProgramRegression
import all Mettapedia.Logic.Prolog.ReaderProgramRegression
public meta import Mettapedia.Logic.Prolog.ReaderProgramAudit
import all Mettapedia.Logic.Prolog.ReaderProgramAudit
public meta import Mettapedia.Logic.Prolog.ReaderUnit
import all Mettapedia.Logic.Prolog.ReaderUnit
public meta import Mettapedia.Logic.Prolog.ReaderUnitRegression
import all Mettapedia.Logic.Prolog.ReaderUnitRegression
public meta import Mettapedia.Logic.Prolog.ReaderUnitClosure
import all Mettapedia.Logic.Prolog.ReaderUnitClosure
public meta import Mettapedia.Logic.Prolog.ReaderUnitClosureRegression
import all Mettapedia.Logic.Prolog.ReaderUnitClosureRegression
public meta import Mettapedia.Logic.Prolog.ReaderModuleLink
import all Mettapedia.Logic.Prolog.ReaderModuleLink
public meta import Mettapedia.Logic.Prolog.ReaderModuleLinkRegression
import all Mettapedia.Logic.Prolog.ReaderModuleLinkRegression
public meta import Mettapedia.Logic.Prolog.ReaderModuleLinkAudit
import all Mettapedia.Logic.Prolog.ReaderModuleLinkAudit
public meta import Mettapedia.Logic.Prolog.ReaderLoadRuntime
import all Mettapedia.Logic.Prolog.ReaderLoadRuntime
public meta import Mettapedia.Logic.Prolog.ReaderLoadRuntimeRegression
import all Mettapedia.Logic.Prolog.ReaderLoadRuntimeRegression
public meta import Mettapedia.Logic.Prolog.ReaderLoadRuntimeAudit
import all Mettapedia.Logic.Prolog.ReaderLoadRuntimeAudit
public meta import Mettapedia.Logic.Prolog.ReaderUnitAudit
import all Mettapedia.Logic.Prolog.ReaderUnitAudit
public meta import Mettapedia.Logic.Prolog.RuntimeControl
import all Mettapedia.Logic.Prolog.RuntimeControl
public meta import Mettapedia.Logic.LP.RuntimeScopedCommit
import all Mettapedia.Logic.LP.RuntimeScopedCommit
public meta import Mettapedia.Logic.Prolog.RuntimeControlRegression
import all Mettapedia.Logic.Prolog.RuntimeControlRegression
public meta import Mettapedia.Logic.Prolog.RuntimeControlMaterializeSoundness
import all Mettapedia.Logic.Prolog.RuntimeControlMaterializeSoundness
public meta import Mettapedia.Logic.Prolog.RuntimeControlBranchInvariant
import all Mettapedia.Logic.Prolog.RuntimeControlBranchInvariant
public meta import Mettapedia.Logic.Prolog.RuntimeControlSoundness
import all Mettapedia.Logic.Prolog.RuntimeControlSoundness
public meta import Mettapedia.Logic.Prolog.RuntimeControlSoundnessRegression
import all Mettapedia.Logic.Prolog.RuntimeControlSoundnessRegression
public meta import Mettapedia.Logic.Prolog.SourceRuntime
import all Mettapedia.Logic.Prolog.SourceRuntime
public meta import Mettapedia.Logic.Prolog.SourceRuntimeRegression
import all Mettapedia.Logic.Prolog.SourceRuntimeRegression
public meta import Mettapedia.Logic.Prolog.OwnedLists
import all Mettapedia.Logic.Prolog.OwnedLists
public meta import Mettapedia.Logic.Prolog.SingleSidedRuleRegression
import all Mettapedia.Logic.Prolog.SingleSidedRuleRegression
public meta import Mettapedia.Logic.Prolog.SourceTermOrderRegression
import all Mettapedia.Logic.Prolog.SourceTermOrderRegression
public meta import Mettapedia.Logic.Prolog.RuntimeClauseDecode
import all Mettapedia.Logic.Prolog.RuntimeClauseDecode
public meta import Mettapedia.Logic.Prolog.RuntimeClauseDecodeRegression
import all Mettapedia.Logic.Prolog.RuntimeClauseDecodeRegression
public meta import Mettapedia.Logic.Prolog.RuntimeClauseDecodeAudit
import all Mettapedia.Logic.Prolog.RuntimeClauseDecodeAudit
public meta import Mettapedia.Logic.Prolog.PureRuntimeSoundness
import all Mettapedia.Logic.Prolog.PureRuntimeSoundness
public meta import Mettapedia.Logic.Prolog.PureRuntimeRegression
import all Mettapedia.Logic.Prolog.PureRuntimeRegression
public meta import Mettapedia.Logic.Prolog.Core
import all Mettapedia.Logic.Prolog.Core
public meta import Mettapedia.Logic.Prolog.Eval
import all Mettapedia.Logic.Prolog.Eval
public meta import Mettapedia.Logic.Prolog.RuntimeErrorSpec
import all Mettapedia.Logic.Prolog.RuntimeErrorSpec
public meta import Mettapedia.Logic.Prolog.FixtureCorpus
import all Mettapedia.Logic.Prolog.FixtureCorpus
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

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

end
