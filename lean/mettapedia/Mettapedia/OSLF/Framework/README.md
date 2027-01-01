# OSLF Framework

This directory develops the mathematical foundations of **Operational
Semantics in Logical Form (OSLF)**. The [walkthrough](../README.md) runs
the same example in CeTTa and Lean. The accompanying paper is
[From rewrite rules to behavioral types](../../../../../papers/OSLF.pdf).

## What OSLF Does

OSLF is an algorithm that takes an operational rewrite system and
mechanically produces a modal type system:

```
Input:  LanguageDef.Source  (terms T, equations E, rewrites R, premise queries)
          │
          ├── RelationEnv  (explicit premise interpretation)
          ▼
        GSLT          (E-setoid and E ; R ; E operational relation)
          ▼
Output: langOSLF     (predicates on T/E, ◇, □, ◇ ⊣ □,
                       formula semantics, sound executable checker)
```

[Language definitions](../../GSLT/README.md#writing-a-language-and-checking-its-core)
explains how to check a source with `toCore` and attach a layer of
declarations as `LanguageDef L`. The construction below works directly
with the source relation.

1. `langGSLTUsing` generates the sole semantic operational theory. Its
   one-step relation is an authored rewrite with arbitrary changes of
   equation representative at either endpoint.
2. `langDiamondUsing` / `langBoxUsing` act only on predicates invariant
   under the generated equation setoid:
   - **◇** (diamond) = "there exists a rewrite step reaching a state
     satisfying φ"
   - **□** (box) = "every rewrite step leads to a state satisfying φ"
3. `langGaloisUsing` proves **◇ ⊣ □** (adjunction) on that semantic
   predicate frame.
4. `checkLangUsing` provides an executable formula checker with a
   proven soundness theorem (`checkLangUsing_sat_sound`).

There is no separate equation-blind OSLF. A presentation with `E = ∅`
recovers ordinary syntactic equality by theorem, as the identity-equivalence
special case of the same construction. Raw observation generators enter the
OSLF only through equation saturation or an explicit invariance proof.

The modal operators are **definitional** — grounded in operational
reduction via definitional equality, not ad-hoc axioms.

## Instantiated Languages

OSLF is instantiated for **seven concrete languages**, each with a
fully proven Galois connection:

| Instance | File | Notes |
|----------|------|-------|
| ρ-calculus | `RhoInstance.lean` | Full reduction semantics + SC |
| Lambda calculus | `LambdaInstance.lean` | β-reduction, Galois proof |
| Petri nets | `PetriNetInstance.lean` | Token-firing semantics |
| TinyML | `TinyMLInstance.lean` | Small ML with OSLF type system |
| MeTTa (minimal) | `MeTTaMinimalInstance.lean` | Core MeTTa fragment |
| MeTTa (full) | `MeTTaFullInstance.lean` | Full MeTTa with spec-atoms endpoint |
| PLN selector | `PLNSelectorLanguageDef.lean` | Premise selection language |

## Core Synthesis

| File | Contents |
|------|----------|
| `GSLTTypeSynthesis.lean` | The sole abstract GSLT → equation-respecting OSLF construction |
| `TypeSynthesis.lean` | LanguageDef.Source → equation-saturated GSLT → `langOSLF` |
| `GSLTQuotientCoherence.lean` | Equivalence with the presentation on explicit equation classes |
| `RewriteSystem.lean` | Core rewrite system abstraction |
| `DerivedModalities.lean` | Derived diamond/box operators via Galois connections |
| `DerivedTyping.lean` | Derived typing rules and fiber semantics |
| `GeneratedTyping.lean` | Generated typing context and dependent modal operators |
| `ModalEquivalence.lean` | Modal equivalence and interdefinability |

## NTT (Native Type Theory)

Categorical uplifting of OSLF into presheaf topoi with explicit
name/path semantics. The pipeline is OSLF → NTT → WM (world model).

| File | Contents |
|------|----------|
| `CategoryBridge.lean` | `SortPresheafCategory`, `predFibration`, `oslf_fibration` — presheaf-primary consumer path (1,609 lines) |
| `BeckChevalleyOSLF.lean` | Substitution square in lifted base; Beck-Chevalley + reduction graph; includes proven counterexample showing strong condition fails (1,708 lines) |
| `OSLFNTTWMBridge.lean` | Atom-level OSLF → NTT → WM triangle bridge |
| `OSLFNTTWMCanonicalClosure.lean` | Formula-to-WM evidence transport via presheaf/subobject modal semantics |
| `OSLFNTTTheoryClosure.lean` | Theory closure for the OSLF → NTT pipeline |
| `ToposTOGLBridge.lean` | Internal logic package (NTT Proposition 19: cosmic fibration) |
| `ToposReduction.lean` | Internal reduction graph with premises in presheaf topos |
| `ConstructorCategory.lean` | Constructor category with SubobjectFibration and ChangeOfBase |
| `ConstructorFibration.lean` | Constructor fibration structure |
| `MeTTaToNTT.lean` | MeTTaFullLegacy → NTT bridge |
| `ModalSubobjectBridge.lean` | Modal operators via subobject classifier |

## Governance

DDLPlus deontic logic instantiated over PyashCore operational semantics,
showing OSLF's composability for normative reasoning:

| File | Contents |
|------|----------|
| `GovernanceInstance.lean` | `GovFrame`, `ClosedGovAccessibility`, `govDDLFrameClosed`; CJ3, axiomD, CJ4, Kant theorems |
| `GovernanceGSLTVertex.lean` | GSLT vertex rewrite rules for governance |
| `GovNormCycle.lean` | Governance norm cycle |

## Pyash Instance

Sentence-first operational dispatch semantics with mood system
(MDo, MPrah, MYa, MDef) and Grammatical Framework integration:

| File | Contents |
|------|----------|
| `PyashCoreModel.lean` | Focused core OSLF/GSLT instance (2,601 lines) |
| `PyashCoreProofs.lean` | Core proof theorems and validations |
| `PyashGF.lean` | GF integration (1,969 lines) |
| `PyashGFEnglishFragment.lean` | English linguistic fragment |
| `PyashGFModel.lean` | GF semantic model |
| `PyashGFInventory.lean` | Coverage tracking |
| `PyashGFComparative.lean` | Comparative linguistics |

## PLN / World-Model Bridges

| File | Contents |
|------|----------|
| `WMProbabilityEmbedding.lean` | World model probability embedding |
| `PLNWMHypercubeBasis.lean` | PLN world model hypercube basis |
| `OSLFNTTWMCanonicalClosure.lean` | Formula → WM evidence synthesis |
| `HypercubeGSLTFunctor.lean` | Hypercube GSLT functor (PLN categoricals) |
| `HypercubeTemporalGSLTFunctor.lean` | Temporal extension |
| `LanguageMorphism.lean` | Language morphism / semantic transfer |
| `SimulationPreservation.lean` | Simulation preservation theorems |
| `PiRhoCanonicalBridge.lean` | π→ρ canonical bridge (2,285 lines) |

## Instruments and Observer Bisimilarity

An observer holds a kit of probes, one family per admitted constructor:
`ask` opens a term into an argument bundle, `get` projects a component,
`build` reconstructs. Bisimilarity is then indexed by the kit. With nothing
admitted it is the authored theory's own; with everything admitted it is the
equation theory.

The general theory is stated once, for every congruence on the closed terms
of a many-sorted first-order signature and every authored labelled system
that respects it:

| File | Contents |
|------|----------|
| `../Syntax/SortedConstructorCongruences.lean` | Congruences, generated theories, interpretations and their kernels, supported terms |
| `SortedInstrumentCongruenceSystem.lean` | The kit's labelled steps beside the authored ones: calibration, reconstruction, monotonicity, the empty kit, the gap |
| `SortedInstrumentCongruenceLogic.lean` | The structural-modal logic: satisfaction respects the equations, characteristic formulas, structural separation, adequacy for every kit |
| `SortedInstrumentCongruenceControls.lean` | Replication with its unfolding law: openings across a root-changing equation, partial kits, the authored diamond |
| `SortedInstrumentCongruenceBranchingControls.lean` | Finite conjunctions are not adequate without finite branching |

The reconstruction recurses on the supplied term, so it places no condition
on the equation theory. These modules take the kit's labelled steps as
given. Deriving them as least context labels of a reactive system needs
relative pushouts modulo the equations; that derivation is carried out for
particular equation languages in the modules below.

| Files | Equation language | Labels |
|-------|-------------------|--------|
| `InstrumentObservations.lean`, `InstrumentMonotonicity.lean`, `PartialStructuralObservers.lean` | none (free trees) | direct |
| `InstrumentEquation*.lean` | any generated congruence, one sort | direct, with least-count descent |
| `InstrumentCut*.lean`, `InstrumentSource*.lean` | unary unit | least context labels from relative pushouts |
| `SortedTyped*.lean`, `SortedCommutative*.lean` | designated associative, commutative cut with unit | least context labels from relative pushouts |

Binding constructors are outside all of these carriers.

## Executable world-model queries

Start with [the two weather reports](../README.md#conflicting-reports)
to run CeTTa on [a small world model](../../../artifacts/oslf-languages/world/WorldModel.module).
The [Lean example](../NativeTypes/Product/WorldQuestions.lean) asks
which evidence the revised world supplies.

`WMCalculusNativeExecutable.lean` compiles the six-axis authored WM calculus,
typed handles and explicit relation rows into the current native explorer.
`WMCalculusFullNativeExecutable.lean` supplies the missing extension grammar
and provider modes for the full maximal rule inventory, preserving its rules
and premises. Both expose `ask`, with proved/refuted future modal mu-calculus
verdicts, explicit unfinished-search outcomes, and separate admission/source
typing failures. Verdict soundness concerns the supplied operational snapshot;
provider rows need separate certification in a concrete world model.

The corresponding `*Controls.lean` modules exercise revision cycles, contextual
forgetting, overlap, output-producing guards, negative Kripke evidence, and
resource/refusal boundaries. Probabilistic likelihood revision is developed
separately in `../../PLN/WorldModel/FiniteProbabilisticPrograms.lean`; it does
not satisfy the additive extraction law of the existing WM core calculus.

## Results and limitations

The [finite search theorems](../NativeTypes/GeneratedLogic/Completeness.lean)
give hypotheses under which a behavioral question has a definite answer.
External premises may themselves be undecidable. Even for a fixed formula,
[a reduction from halting](../SatisfactionUndecidable.lean) rules out a
general decision procedure.

| File | What to look for |
|------|------------------|
| [AssumptionNecessity](AssumptionNecessity.lean) | A single target with infinitely many syntactically distinct predecessors |
| [FULLStatus](FULLStatus.lean) | Proved results and open questions across the framework |
| [NTTClaimTracker](NTTClaimTracker.lean) | Which parts of Native Type Theory have Lean counterparts |
| [PaperClaimTracker](PaperClaimTracker.lean) | Correspondence between paper statements and Lean declarations |
| [MATTProvableNow](MATTProvableNow.lean) | Results on MeTTa type theory |

## References

- L. Gregory Meredith and Mike Stay, [Operational Semantics in Logical Form](https://github.com/leithaus/rho4u/blob/main/oslf/oslf.pdf).
- Christian Williams and Michael Stay, [Native Type Theory](https://doi.org/10.4204/EPTCS.372.9).
