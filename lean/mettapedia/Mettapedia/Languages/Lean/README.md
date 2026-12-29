# Lean as a GSLT, a checker and a model

For the Lean core, **one judgment carries both typing and equality**. Write
`Γ ⊢ a ≡ b : A` for typed definitional equality. Typing is the diagonal
`Γ ⊢ a ≡ a : A`. This is the judgment shared by [lean4lean](https://github.com/digama0/lean4lean/blob/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436/Lean4Lean/Theory/Typing/Basic.lean)
and the core theory in [LeanLogic.module](../../../../../metta/gslt/module/LeanLogic.module).
The [Lean model package](../../../../lean4lean-model/README.md) separates
the upstream typing judgment from MeTTapedia's inductive extension.

## Where the thirteen rules went

The source has eleven fixed inference rules. Two further schemas depend on the
particular environment. The correspondence is by induction in both directions
in [LeanHypotheticalAdequacy](../../Logic/TierZero/Adequacy/LeanHypotheticalAdequacy.lean).
The table follows the constructor order of `Lean4Lean.VEnv.IsDefEq`.

| lean4lean | GSLT interpretation | What the rule uses |
|---|---|---|
| `bvar` | `Var` | A local `lookup` hypothesis |
| `symm` | `Symm` | The same type in the reverse direction |
| `trans` | `Trans` | Two comparisons at a shared type |
| `sortDF` | `SortEq` | Equivalent, well-formed universe levels |
| `constDF` | Environment `EnvOp.const` | A declared constant, its type and corresponding level arguments |
| `appDF` | `App` | A function and argument, with the result type instantiated at that argument |
| `lamDF` | `Lam` | Related domains and bodies under a fresh hypothesis |
| `forallEDF` | `Pi` | A dependent codomain and the resulting `imax` universe |
| `defeqDF` | `Conv` | An equality of types permitting a change of type |
| `beta` | `Beta` | A body typed under a binder and an argument of the domain type |
| `eta` | `Eta` | A term of function type |
| `proofIrrel` | `ProofIrrel` | Two proofs of the same proposition |
| `extra` | Environment `EnvOp.defeq` | A declared equation instantiated at valid levels |

[The environment](../../Logic/TierZero/Adequacy/LeanHypothetical.lean) also supplies
`EnvOp.level`. This implements the universe side conditions of the table.
It does not add another constructor to `IsDefEq`.

For example, the body of `λ (x : Prop), x` uses the hypothesis introduced
by `Lam`. The proof tree has a `SortEq` branch and a `Var` branch. Removing
the hypothesis leaves the variable unprovable. The [explicit-context Tier-0 presentation](../../Logic/TierZero/Adequacy/LeanPres.lean) instead writes
`lookup.here` and `lookup.there` as rules. Its thirteen fixed rules count eleven shared rules and two lookup rules. `derives_iff_leanPres` proves agreement on derivability.

## What follows from a successful run

| Evidence | Conclusion and conditions |
|---|---|
| [Core source and ordered Transform calls](../../Logic/TierZero/Adequacy/LeanLogicSource.lean) | `source_read` checks the elaborated file against five sorts, thirteen syntax constructors, three judgments, formation and ordered inferences. `transform_iff` equates existence of a call tree with `IsDefEq` when constant types and equation terms are closed. |
| [Executable logical search](../../Logic/TierZero/Adequacy/LeanLogicSearch.lean) | With decidable equation membership, `found_iff` and `eventually_iff` characterize exactly the same judgment. A finite miss leaves it open. Eventual discovery gives no practical time bound. |
| [Computed checker](../../../../../metta/gslt/module/LeanComputation.module) | [File soundness](../../Logic/TierZero/Adequacy/LeanComputationSource/Files.lean) connects acceptance to derivability in the authored file logic under the stated interpretation and naming conditions. Agreement with the versioned specification for entire exports remains open. |
| [Positive core comparison](../../Logic/TierZero/Adequacy/LeanSourceAgreement.lean) | `checker_to_logic` and `checker_to_search` use reference checks, valid equations and arithmetic, extensions disabled and an exact ordered erasure. The search result additionally requires decidable equation membership. The checking program and logical search may use different budgets. |
| [Tier-0 replay](../../Logic/TierZero/Adequacy/LeanSearchCertificate.lean) | `certificate_iff_search` relates existence of a replayable certificate to a finite search hit under closure, erasure and decidability. `tryReplay` checks the translated tree. `certifyHit` can fall back to exhaustive certificate search. |
| [Declaration certificates](../../Logic/TierZero/Adequacy/LeanDeclarationCertificate.lean) | The reference checker emits replayable proof lists. [Finality](Spec/DeclarationFinality.lean) separates exhaustion from permanent refusal. [Block parameters](Spec/BlockParameterControls.lean) shows why the type must expose the parameters. |
| [Publication](Spec/Publication.lean) | Checked values from different contexts can be published together when the receiving environment preserves the dependencies and all names are distinct and fresh. |
| [Name alignment](Spec/NameAlignment.lean) | One permutation aligns a finite set of available names while preserving the anonymous name. |

[Formation](FibredTypedConversion.lean) matters throughout. The context and type
index the comparison. A chain of successful comparisons must join at those same
indices. [Comparison reuse](Spec/ComparisonReuse.lean) also requires the same
setting and task when reusing a settled answer at a larger budget.

## What con-leche contributes

[Con-leche's own theorem](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/MainTheorem.lean)
takes a successful verified run and obtains a model of its parsed declarations.
MeTTapedia uses [its set-model interface](ConLecheModel/CoreSoundness.lean)
to interpret lean4lean's judgment. For an ordered environment with a model,
a well-typed context and a satisfying valuation, both sides denote the same
element of the denoted type. This gives a semantic consequence of an authored
Transform answer without any assumption that two checking algorithms agree.

The optional [con-leche profile](../../../lakefile.lean) checks three
separate results.

- [SourceSoundness](ConLecheModel/SourceSoundness.lean) interprets successful
  Transform calls and reconstructed core proofs in an existing model.
  `translation_sound` covers the image of the checked MM0 translation via
  its source judgment. `no_false_hit` and `no_false_translation` exclude a
  falsehood at every finite search budget in a modeled ordered environment.
  The two counterexamples use an unrestricted false axiom and a cyclic
  unsafe definition.
- [CheckedHistory](ConLecheModel/CheckedHistory.lean) constructs such a model
  from an actual successful run of `checkDecls false pg .standard`, starting
  empty. Inductive inputs are restricted by the complete stripped declaration
  of [Eq](ConLecheModel/EqualityBlock.lean), [Iff](ConLecheModel/IffBlock.lean)
  or [Nonempty](ConLecheModel/NonemptyBlock.lean). The latter eliminates only
  into propositions. The checked seven-declaration history includes
  `propext`, `Classical.choice`, the quotient and `Quot.sound`.
- [TraceProducts](ConLecheModel/TraceProducts.lean) compares the tagged set
  interpretation with Aczel traces. Given equivalent domains and equivalent
  corresponding fibres, it constructs an equivalence on dependent function
  spaces preserving application, abstraction and equality. It also relates
  the two truth-value universes and their different proof representatives.
  `SourceSoundness` proves that a source equality at a dependent function
  type determines a unique trace over related inputs and outputs
  (`answer_trace`). The formalization uses the set-theory interface for both sides. A full
  correspondence with the [Egal source](Egal/LeanInEgal.mg) would also have
  to relate the universe chains and the inductive interpretations.

## Independent MM0 proofs

[The Lean MM0 theory](../../../../../metta/mm0/lean/README.md) includes the
thirteen rule schemata, explicit structural evidence, public statements
and checked MM1 proofs. The proof producer accepts hypothetical derivations,
search results from the source and [implicit proof graphs](../../Logic/TierZero/README.md).
The guarantee for a successful translation concerns that particular
derivation. Totality of the compiler and reflection of arbitrary target
proofs are open.

## Boundaries that matter for extensions

- **Model existence.** [TypedSpecSoundness](ConLecheModel/TypedSpecSoundness.lean)
  transports the core specification into a model. [ZFSetInstance](ConLecheModel/ZFSetInstance.lean)
  constructs the set-theory instance assuming a countable increasing sequence of
  strongly inaccessible cardinals. Arbitrary inductive blocks still need a
  model-extension argument for their actual constructors, recursors and equations.
- **Independent validation.** The thirteen equality rules match upstream at
  `23fd034`. [The inductive block correspondence](Spec/Inductive.lean)
  compares two representations of MeTTapedia's own extension. It cannot
  independently validate which blocks the official kernel accepts. Beside the
  typing of its parts a block has to be laid out as that kernel asks
  (`Block.LaidOut` in the same file): the parameters are written in the type of
  the first type, and types that were declared together are copied together.
  [Examples](Spec/Versions/BlockLayoutControls.lean) have a refused declaration
  for each of the two. What is computed from a nested declaration is always laid
  out in this way ([laidOut](Spec/NestedPreservation.lean)).
- **Execution.** Theorems about elaborated source data and mathematical calls
  leave the text reader, generated code, native runtime and export binding
  to be validated. [The proof audit](../../../scripts/CheckLeanSourceAgreement.lean)
  checks named proof coverage and dependencies. [The execution comparison](../../../scripts/CheckJudgmentExecution.lean)
  compares ordered trees for a concrete example.
- **Scope.** [Core correspondence](Spec/Correspondence.lean) uses the shared
  syntax with extensions disabled. The extended hypothetical rules and
  full Prelude require further results. [GSLT translation proofs](GSLTTranslationSoundness.lean)
  concern individual translation passes and have separate hypotheses.
