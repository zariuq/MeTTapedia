module

public import Mettapedia.Documentation.SourceLedgers.FindingMind

/-!
# Finding Mind Chapters 12, 13, 16, and 17 source-obligation ledger (Machinery)

Companion ledger to `FindingMind.lean` covering four Draft-34 Machinery chapters
(27 numbered environments across Draft-34 PDF pp. 151-160 and 197-206):
- Chapter 12 (`FindingMind/draft34/src/TheTurn/turn_gslt_ch06.tex`):
  *The Cost Monad* (12 numbered environments: 1 definition, 1 lemma, 1 corollary,
  1 construction, 3 propositions, 5 remarks; 1 source proof).
- Chapter 13 (`FindingMind/draft34/src/TheTurn/turn_gslt_ch07.tex`):
  *The History Monad* (5 numbered environments: 1 definition, 2 propositions,
  2 remarks; 0 source proofs).
- Chapter 16 (`FindingMind/draft34/src/TheTurn/turn_gslt_ch08.tex`):
  *Cost-Accounted Rho* (3 numbered environments: 3 remarks; 0 source proofs).
- Chapter 17 (`FindingMind/draft34/src/TheTurn/turn_gslt_ch09.tex`):
  *Conversion, Enzymes, and the Virtual Token* (7 numbered environments:
  4 definitions, 1 theorem, 2 remarks; 1 source proof).

Formalizations span `Mettapedia/GSLT/LanguageDef/Cost/`,
`Mettapedia/GSLT/Causality/`, `Mettapedia/GSLT/Scope/`, `Mettapedia/GSLT/Core/`,
`Mettapedia/GSLT/Meredith/`, `Mettapedia/CategoryTheory/`,
`Mettapedia/OSLF/Framework/ReversibilityEnvelope.lean`,
`Mettapedia/Languages/ProcessCalculi/RhoCalculus/Cost/`,
`Mettapedia/Languages/ProcessCalculi/RhoCombinators/CostNotSaturated.lean`, and
`Mettapedia/MachineLearning/NeuralNetworks/LocalLearning/WeightedGSLTRhoInternalization.lean`.

Four unrestricted source claims are recorded as `refutedHere` with counterexamples
and their corrected hypotheses:
- **Proposition 12.1** (*Stack consumption is the modulus*): the unqualified
  equality "the number of cells consumed equals the number of forced redexes"
  fails inside §12.2's own split-funding setting `(R2)/(R3)`
  (`Languages/ProcessCalculi/RhoCalculus/Cost/UnitReturn.lean`:
  `split_execution_nonempty` exhibits 1 forced COMM consuming 2 purse cells);
  the corrected characterization is `CostPath.consumedPurseCells_eq_depth_iff`
  (equality holds iff every step uses single-head funding), with general bound
  `CostPath.depth_le_consumedPurseCells` and `CostPath.spent_depth_eq_steps`
  (`Languages/ProcessCalculi/RhoCalculus/Cost/Path.lean`).
- **Proposition 12.3** (`ob:prop:cost-adjunction`): claims `Install ⊣ Forget`
  where `Forget` "strips" the apparatus ("erases them on the nose") induces the
  non-idempotent (Remark 12.3) monad `Cost`. Refuted in every category under
  literal stripping `Install ⋙ Forget ≅ 𝟭` by
  `CategoryTheory/MonadResolutionObstruction.lean`:
  `no_identity_round_trip_of_noninvertible_multiplication` and
  `induced_unit_and_multiplication_isIso` (concrete writer witness:
  `CategoryTheory/WriterActionAdjunction.lean`: `freeForget_not_identity`). The
  corrected right adjoint is algebraic forgetting retaining the enlarged carrier
  (`WriterActionAdjunction.freeForgetAdjunction`,
  `GSLT/LanguageDef/Cost/FreeAccountBindingAdjunction.adjunction`), while literal
  stripping is a separate section-retraction (`eraseAccount`, `erase_after_unit`).
- **Proposition 13.1** (`ob:prop:hist-adjunction`): same literal-stripping
  obstruction for `Hist` (`MonadResolutionObstruction`, `WriterActionAdjunction`,
  `GSLT/LanguageDef/Cost/FlatteningObstruction.lean`:
  `list_append_forgets_nonempty_boundary`), together with behavioral obstructions
  `GSLT/Core/WriterGSLT.lean`: `embed_not_step_hom`, `embed_not_cover`, and
  `embed_comp_erase_ne_id`.
- **Theorem 17.1** (`thm:vtok-ftap`): the base equivalence `(i) <-> (ii) <-> (iii)`
  and global constant-scale uniqueness are proved in full generality
  (`GSLT/Scope/ConversionRates.lean`: `Graph.noArbitrage_iff_valuation`;
  `GSLT/Scope/ConversionPotentials.lean`: `Graph.noArbitrage_iff_potential`,
  `Graph.Valuation.unique_scale`), whereas the monoidal refinement splits into:
  (1) **existence REFUTED**: numeric monoidal compatibility (Def 17.2) does not
  guarantee a monoid-homomorphism valuation (`GSLT/Scope/MonoidalConversionControls.lean`:
  `common_measure_does_not_imply_monoidal_price`,
  `no_multiplication_admission_for_size_rates`); the corrected hypothesis requires
  explicit rate-preserving edge-multiplication closure
  (`GSLT/Scope/MonoidalConversionRates.lean`: `Graph.LeftCompatible`,
  `Graph.normalizedHom`); and
  (2) **uniqueness SHARPENED (not refuted)**: "unique up to a character of Σ" is
  logically true (trivial character) but loose, sharpening to strict uniqueness
  once `ν(1) = 1` on a connected graph containing `1`
  (`MonoidalConversionRates.lean`: `Graph.normalized_unique`;
  `ConversionPotentials.lean`: `Graph.Valuation.unique_at_root`).

`Construction 12.1` and `Proposition 12.2` remain `constructedHere` (rather than
`refutedHere`) because Draft 34 (`ob:def:morphism`, `turn_gslt_ch05.tex`) defines
GSLT morphisms as pseudofunctors of context multicategories, so the formal
flattening and zero-spend barriers (`QuotedFlattening`, `FlatteningObstruction`,
`UnitClosure`) obstruct structural/quote-faithful `CIGSLT.Morphism` maps and
strictly positive `CostStep` rather than refuting all pseudofunctors.
-/

@[expose] public section

namespace Mettapedia.Documentation.SourceLedgers.FindingMindMachinery

open Mettapedia.Documentation.SourceLedgers.FindingMind

set_option autoImplicit false

/-- Publication revision supplying Draft-34 Chapters 12, 13, 16, and 17. -/
def sourceRevision : String := "816ff1b0c21ed3fa97b4ed88d80865715ff3b6e7"

/-- SHA-256 of the pinned Draft-34 compiled PDF. -/
def sourcePdfSha256 : String :=
  "db60c4968b32be844d43afeef2de9a8b09769a7002add16cbcc7c3eff49ab755"

/-- Source files inventoried by this module. -/
def sourceDocuments : List (Nat × String) :=
  [ (12, "FindingMind/draft34/src/TheTurn/turn_gslt_ch06.tex")
  , (13, "FindingMind/draft34/src/TheTurn/turn_gslt_ch07.tex")
  , (16, "FindingMind/draft34/src/TheTurn/turn_gslt_ch08.tex")
  , (17, "FindingMind/draft34/src/TheTurn/turn_gslt_ch09.tex") ]

/-- Recorded numbered-obligation counts across Chapters 12, 13, 16, and 17. -/
def chapterObligationCount : List (Nat × Nat) :=
  [(12, 12), (13, 5), (16, 3), (17, 7)]

/-! ## Chapter 12: The Cost Monad (`turn_gslt_ch06.tex`, 12 envs) -/

/-- Chapter 12's 12 numbered obligations. -/
def chapter12 : List Obligation :=
  [ { chapter := 12, citation := "Definition 12.1"
      statement := "Well-wrapped: a configuration of Cost(G) is well-wrapped "
        ++ "when it is well-sorted in the grammar of Cost(G) — every "
        ++ "continuation occupies a slot of sort T_w, so every redex "
        ++ "occurrence lies inside a wrapper. (§12.2, p.152, L51-L55)"
      sourceProves := false
      construction := "Retyped wrapped grammar on WrappableIGSLT/CIGSLT and "
        ++ "concrete wellFormed/RuntimeSupported predicates on cost-accounted "
        ++ "rho (gap: sort membership alone does not separate signed code from "
        ++ "funding, and no single configuration-level WellWrapped predicate "
        ++ "exists over arbitrary Cost(G) with (R1)-(R3)): "
        ++ "GSLT/LanguageDef/Cost/Construction.lean: cost / costCIGSLTWith / "
        ++ "costClosureTyping; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/Basic.lean: CostTerm / "
        ++ "CostProc / CostTerm.RuntimeSupported; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/RawWrapping.lean: "
        ++ "RawCostTerm.wellFormed_normalize"
      provedTheorem := "GSLT/LanguageDef/Cost/Construction.lean: "
        ++ "costContextualOpenSectionWith_preservesWrappedConstructorTyping; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/Wrapping.lean: "
        ++ "CostTerm.runtimeSupported_lift / CostTerm.runtimeSupported_commSubst"
      instanceWitness := "Languages/ProcessCalculi/RhoCalculus/Cost/StaticDeploymentAnalysisExamples.lean: "
        ++ "oneComm_wellFormed"
      negativeControl := "GSLT/LanguageDef/Cost/CodeAuthority.lean: "
        ++ "wrapped_typing_does_not_imply_code; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/StaticDeploymentAnalysisExamples.lean: "
        ++ "malformed_rejected"
      audited := true
      standing := .constructedHere }
  , { chapter := 12, citation := "Lemma 12.1"
      statement := "Subject reduction for wrapping: well-wrapping is preserved "
        ++ "by (R1)-(R3). (§12.2, p.152, L57-L59, proof L61-L66)"
      sourceProves := true
      construction := "Proved for concrete cost-accounted rho whole-redex and "
        ++ "split-redex candidates and traced step execution (gap: not yet "
        ++ "proved generically for arbitrary continued interactive GSLT G under "
        ++ "abstract (R1)-(R3)): "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/Wrapping.lean: "
        ++ "CostTerm.runtimeSupported_commSubst; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/RawWrapping.lean: "
        ++ "wellWrapped_preserved / runtimeCostFrontier_wellWrapped / "
        ++ "runtimeCostCandidatesFromConfig_wellWrapped; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/Path.lean: "
        ++ "applyTracedStep_wellFormed"
      provedTheorem := "Languages/ProcessCalculi/RhoCalculus/Cost/RawWrapping.lean: "
        ++ "wellWrapped_preserved / runtimeCostFrontier_wellWrapped / "
        ++ "RawCostTerm.wellFormed_commSubst; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/Path.lean: "
        ++ "applyTracedStep_wellFormed"
      instanceWitness := "Languages/ProcessCalculi/RhoCalculus/Cost/StaticDeploymentAnalysisExamples.lean: "
        ++ "oneComm_wellFormed / oneComm_analyzed"
      negativeControl := "Languages/ProcessCalculi/RhoCalculus/Cost/StaticDeploymentAnalysisExamples.lean: "
        ++ "malformed_rejected; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/RawWrapping.lean: "
        ++ "no_free_redex"
      audited := true
      standing := .constructedHere }
  , { chapter := 12, citation := "Corollary 12.1"
      statement := "No leak, by construction: in a well-wrapped configuration "
        ++ "no redex can fire without being unwrapped (i.e. consuming a "
        ++ "token); there is no dynamic wrapping operation, and "
        ++ "cost-accounting steps only ever unwrap. (§12.2, p.152, L68-L72)"
      sourceProves := false
      construction := "Proved for concrete cost-accounted rho (every firing "
        ++ "consumes >= 1 valid nonzero purse head, standalone drops never "
        ++ "fire, and zero-spend transitions are impossible; gap: not yet "
        ++ "proved generically for arbitrary Cost(G)): "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/RawWrapping.lean: "
        ++ "no_free_redex / runtimeCostFrontier_no_ambient_funding; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/Located.lean: "
        ++ "LocatedTokenCover.no_ambient_funding; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/UnitClosure.lean: "
        ++ "no_unit_spend"
      provedTheorem := "Languages/ProcessCalculi/RhoCalculus/Cost/RawWrapping.lean: "
        ++ "no_free_redex / runtimeCostFrontier_no_ambient_funding; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/Located.lean: "
        ++ "LocatedTokenCover.no_ambient_funding; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/UnitClosure.lean: "
        ++ "no_unit_spend / spend_runtimeValid / rawSpend_ne_zero; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/Path.lean: "
        ++ "CostPath.depth_le_consumedPurseCells"
      instanceWitness := "Languages/ProcessCalculi/RhoCalculus/Cost/ActivationAmbientBorrow.lean: "
        ++ "actual_ambient_borrow"
      negativeControl := "Languages/ProcessCalculi/RhoCalculus/Cost/RawWrapping.lean: "
        ++ "no_free_redex; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/ExecutableBudgetControls.lean: "
        ++ "zero_price_wrong_key_still_blocked"
      audited := true
      standing := .constructedHere }
  , { chapter := 12, citation := "Remark 12.1"
      statement := "Eager versus lazy metering: wrapping by construction "
        ++ "charges lazily (only when a redex is forced, never charging "
        ++ "redexes beneath a discarded binder) rather than eagerly "
        ++ "re-wrapping contracta; the token stack drains in step with "
        ++ "reductions performed. (§12.2, p.152, L74-L81)"
      sourceProves := false
      construction := "Design rationale respected by the concrete "
        ++ "lazy-unwrapping cost-rho reducer: "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/RawWrapping.lean: "
        ++ "no_free_redex; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/StaticDeploymentAnalysisExamples.lean: "
        ++ "hiddenComm"
      provedTheorem := "Languages/ProcessCalculi/RhoCalculus/Cost/StaticDeploymentAnalysisExamples.lean: "
        ++ "hiddenComm_frontier_empty / hiddenComm_zero_demand_analyzed; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/Path.lean: "
        ++ "CostPath.spent_depth_eq_steps / CostPath.emission_length_eq_depth"
      instanceWitness := "Languages/ProcessCalculi/RhoCalculus/Cost/StaticDeploymentAnalysisExamples.lean: "
        ++ "hiddenComm_zero_demand_analyzed"
      negativeControl := "Languages/ProcessCalculi/RhoCalculus/Cost/StaticDeploymentAnalysisExamples.lean: "
        ++ "hiddenComm_frontier_empty"
      audited := true
      standing := .respectedHere }
  , { chapter := 12, citation := "Remark 12.2"
      statement := "Duplication needs no fresh signatures: multiplicity is "
        ++ "carried by the stack rather than key distinctness, so copying "
        ++ "{Q}_s copies its key without copying tokens (n copies require n "
        ++ "cells keyed to s), and created redexes from substituted wrapped "
        ++ "terms carry their own wrappers. (§12.2, p.153, L83-L90)"
      sourceProves := false
      construction := "Design property respected by multiset purses, wrapped "
        ++ "COMM substitution, and occurrence-preserving receipts: "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/Wrapping.lean: "
        ++ "CostTerm.runtimeSupported_commSubst; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/DeploymentAcceptance.lean: "
        ++ "AnalyzedDeployment.conservativeDemand; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/ParallelExamples.lean: "
        ++ "contestedSource"
      provedTheorem := "Languages/ProcessCalculi/RhoCalculus/Cost/Wrapping.lean: "
        ++ "CostTerm.runtimeSupported_commSubst; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/RawWrapping.lean: "
        ++ "RawCostTerm.wellFormed_commSubst; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/ParallelExamples.lean: "
        ++ "duplicate_event_receipts_are_not_deduplicated / "
        ++ "contested_branches_are_not_compatible; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/Examples.lean: "
        ++ "repeatedEmission_valid"
      instanceWitness := "Languages/ProcessCalculi/RhoCalculus/Cost/Examples.lean: "
        ++ "repeatedEmission_valid"
      negativeControl := "Languages/ProcessCalculi/RhoCalculus/Cost/ParallelExamples.lean: "
        ++ "contested_branches_are_not_compatible"
      audited := true
      standing := .respectedHere }
  , { chapter := 12, citation := "Proposition 12.1"
      statement := "Stack consumption is the modulus: for a terminating "
        ++ "reduction in Cost(G), the number of cells consumed equals the "
        ++ "number of forced redexes (cuts eliminated), giving an exact "
        ++ "operational modulus for cut elimination. (§12.3, p.153, L105-L111)"
      sourceProves := false
      construction := "REFUTED inside §12.2's own split-funding setting "
        ++ "(R2)/(R3): split_execution_nonempty proves 1 forced COMM consumes "
        ++ "2 purse cells. Corrected iff: consumedPurseCells = depth iff every "
        ++ "step uses single-head funding (CostPath.consumedPurseCells_eq_depth_iff), "
        ++ "with general bound depth <= consumedPurseCells and "
        ++ "spends.length = depth: "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/Path.lean: "
        ++ "CostPath.depth / CostPath.consumedPurseCells / CostPath.spends; "
        ++ "GSLT/Meredith/InteractiveCostBridge.lean: "
        ++ "continuedTwoStepDirectSpent"
      provedTheorem := "Languages/ProcessCalculi/RhoCalculus/Cost/Path.lean: "
        ++ "CostPath.depth_le_consumedPurseCells / "
        ++ "CostPath.consumedPurseCells_eq_depth_iff / "
        ++ "CostPath.spent_depth_eq_steps / "
        ++ "CostPath.fundingContributionCount_eq_consumedPurseCells; "
        ++ "GSLT/Meredith/InteractiveCostBridge.lean: "
        ++ "continuedTwoStepTotalAction_publicSpentSyntax_modulus / "
        ++ "continuedTwoStepTotalAction_temporalLength_eq_length"
      instanceWitness := "Languages/ProcessCalculi/RhoCalculus/Cost/UnitReturn.lean: "
        ++ "combined_execution_nonempty"
      negativeControl := "Languages/ProcessCalculi/RhoCalculus/Cost/UnitReturn.lean: "
        ++ "split_execution_nonempty"
      audited := true
      standing := .refutedHere }
  , { chapter := 12, citation := "Construction 12.1"
      statement := "Unit and multiplication: define eta_G(P) = {P}_() "
        ++ "embedding G as the cost-free fragment of Cost(G), and "
        ++ "mu_G : Cost^2(G) -> Cost(G) multiplying nested signatures "
        ++ "{{P}_{s_2}}_{s_1} |-> {P}_{s_1 * s_2} and concatenating "
        ++ "stacks-of-stacks. (§12.4, p.153, L115-L122)"
      sourceProves := false
      construction := "Algebraic writer/binding-clone eta, mu and concrete "
        ++ "authored unit syntax exist (gaps/obstructions: concrete CostStep "
        ++ "excludes zero-signature transitions via no_unit_spend / "
        ++ "authored_unit_no_step, and structural/quote-faithful CIGSLT.Morphism "
        ++ "maps cannot realize literal nested-wrapper flattening; kept "
        ++ "constructedHere because Draft 34 defines GSLT morphisms as "
        ++ "context-multicategory pseudofunctors): "
        ++ "CategoryTheory/WriterActionAdjunction.lean: writerMonad; "
        ++ "GSLT/LanguageDef/Cost/FreeAccountBindingAdjunction.lean: "
        ++ "accountMonad; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/UnitReturn.lean: "
        ++ "authoredUnitPattern / authoredUnitValue; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/QuotedFlattening.lean: "
        ++ "nestedUnitTerm / flattenFundingReadout"
      provedTheorem := "CategoryTheory/WriterActionAdjunction.lean: "
        ++ "writer_unit_apply / writer_multiplication_apply; "
        ++ "GSLT/LanguageDef/Cost/FreeAccountBindingAdjunction.lean: "
        ++ "monad_unit / monad_multiplication / multiplication_account; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/UnitReturn.lean: "
        ++ "signature_unit_typed / signed_unit_typed / authored_unit_no_step"
      instanceWitness := "Languages/ProcessCalculi/RhoCalculus/Cost/UnitReturn.lean: "
        ++ "pure_authored_unit_controls / pure_and_firing_share_actual_source"
      negativeControl := "Languages/ProcessCalculi/RhoCalculus/Cost/UnitClosure.lean: "
        ++ "zero_not_runtimeValid / no_unit_spend; "
        ++ "GSLT/LanguageDef/Cost/QuotedFlattening.lean: "
        ++ "mapPattern_nestedWrapper_ne_singleWrapper / "
        ++ "canonicalKeyMap_nestedWrapper_ne_singleWrapper; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/QuotedFlattening.lean: "
        ++ "nestedUnit_no_structural_flattening / "
        ++ "flattenFundingReadout_not_injective"
      audited := true
      standing := .constructedHere }
  , { chapter := 12, citation := "Proposition 12.2"
      statement := "The cost monad: (Cost, eta, mu) is a monad on ciGSLT, with "
        ++ "laws descending from the two constituent monoids (signature "
        ++ "multiplication and stack concatenation). (§12.4, p.154, L124-L129)"
      sourceProves := false
      construction := "Auxiliary monads (writerMonad, accountMonad) and "
        ++ "iterated WrappableIGSLT.cost are formalized (gap: no "
        ++ "CategoryTheory.Monad on ciGSLT with Draft 34's context-multicategory "
        ++ "pseudofunctor morphisms is constructed, and structural/quote-faithful "
        ++ "CIGSLT.Morphism maps hit QuotedFlattening and FlatteningObstruction "
        ++ "barriers): "
        ++ "CategoryTheory/WriterActionAdjunction.lean: writerMonad; "
        ++ "GSLT/LanguageDef/Cost/FreeAccountBindingAdjunction.lean: "
        ++ "accountMonad; "
        ++ "GSLT/LanguageDef/Cost/Construction.lean: cost / costIterate; "
        ++ "GSLT/Core/CostedOperational.lean: spendLiftFunctor / eraseCost"
      provedTheorem := "GSLT/LanguageDef/Cost/Construction.lean: "
        ++ "cost_theory / costIterate_succ; "
        ++ "GSLT/Core/CostedOperational.lean: erase_naturality; "
        ++ "GSLT/LanguageDef/Cost/FreeAccountBindingAdjunction.lean: "
        ++ "monad_unit / monad_multiplication / multiplication_substitute"
      instanceWitness := "GSLT/Core/CostedOperational.lean: "
        ++ "costedUnit / one_step_erases"
      negativeControl := "GSLT/LanguageDef/Cost/QuotedFlattening.lean: "
        ++ "canonicalKeyMap_nestedWrapper_ne_singleWrapper; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/QuotedFlattening.lean: "
        ++ "nestedUnit_no_structural_flattening; "
        ++ "GSLT/LanguageDef/Cost/FlatteningObstruction.lean: "
        ++ "mul_not_injective2; "
        ++ "GSLT/Core/CostedOperational.lean: "
        ++ "bare_theory_does_not_determine_grade; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/UnitClosure.lean: "
        ++ "no_unit_spend"
      audited := true
      standing := .constructedHere }
  , { chapter := 12, citation := "Remark 12.3"
      statement := "A non-idempotent resource monad: Cost is not idempotent — "
        ++ "mu_G is no isomorphism, because concatenating two stacks forgets "
        ++ "the boundary between them and multiplying two grades forgets the "
        ++ "factorization. (§12.4, p.154, L131-L137)"
      sourceProves := false
      construction := "Every algebraic, list, multiset, writer-monad, "
        ++ "binding-clone, and admitted Cost2 non-idempotence / "
        ++ "boundary-forgetting claim is proved verbatim (gap: Cost itself is "
        ++ "not yet packaged as a CategoryTheory.Monad on ciGSLT): "
        ++ "GSLT/LanguageDef/Cost/FlatteningObstruction.lean: "
        ++ "mul_not_injective2 / list_append_forgets_nonempty_boundary / "
        ++ "multiset_add_forgets_nonempty_boundary; "
        ++ "CategoryTheory/WriterActionAdjunction.lean: "
        ++ "multiplication_not_isIso_natural; "
        ++ "GSLT/LanguageDef/Cost/FreeAccountBindingAdjunction.lean: "
        ++ "multiplication_not_injective; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/QuotedFlattening.lean: "
        ++ "admitted_nonempty_boundary_collision"
      provedTheorem := "GSLT/LanguageDef/Cost/FlatteningObstruction.lean: "
        ++ "mul_not_injective2 / nat_add_not_injective2 / "
        ++ "list_append_not_injective / "
        ++ "list_append_forgets_nonempty_boundary / "
        ++ "multiset_add_forgets_nonempty_boundary; "
        ++ "CategoryTheory/WriterActionAdjunction.lean: "
        ++ "multiplication_not_injective / multiplication_not_isIso / "
        ++ "multiplication_not_isIso_natural; "
        ++ "GSLT/LanguageDef/Cost/FreeAccountBindingAdjunction.lean: "
        ++ "multiplication_not_injective; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/QuotedFlattening.lean: "
        ++ "admitted_nonempty_boundary_collision / "
        ++ "flattenFundingReadout_not_injective / "
        ++ "admitted_boundary_has_word_control; "
        ++ "CategoryTheory/MonadResolutionObstruction.lean: "
        ++ "multiplication_isIso_of_mono / multiplication_isIso_of_unit"
      instanceWitness := "Languages/ProcessCalculi/RhoCalculus/Cost/QuotedFlattening.lean: "
        ++ "admitted_nonempty_boundary_collision"
      negativeControl := "GSLT/LanguageDef/Cost/FlatteningObstruction.lean: "
        ++ "fixedLeftMul_injective / nat_fixedLeftAdd_injective"
      audited := true
      standing := .constructedHere }
  , { chapter := 12, citation := "Proposition 12.3"
      statement := "Free--forgetful resolution: let Cost-ciGSLT be the "
        ++ "category of cost-accounted continued interactive GSLTs; the "
        ++ "functor Install adjoining the apparatus is left adjoint to the "
        ++ "functor Forget that strips it ('Forget erases them on the nose'), "
        ++ "and the induced monad on ciGSLT is Cost. "
        ++ "(§12.4, p.154, L139-L145, ob:prop:cost-adjunction)"
      sourceProves := false
      construction := "REFUTED in every category: if Forget strips the "
        ++ "apparatus on the nose (Install ⋙ Forget ≅ 𝟭), then the induced "
        ++ "monad is trivial (eta and mu are isomorphisms via "
        ++ "no_identity_round_trip_of_noninvertible_multiplication), "
        ++ "contradicting Remark 12.3's non-idempotent Cost. Corrected right "
        ++ "adjoint is algebraic forgetting retaining the enlarged carrier "
        ++ "(freeForgetAdjunction, FreeAccountBindingAdjunction.adjunction), "
        ++ "while literal stripping is a separate section-retraction "
        ++ "(eraseAccount, erase_after_unit): "
        ++ "CategoryTheory/MonadResolutionObstruction.lean: "
        ++ "multiplicationSection; "
        ++ "CategoryTheory/WriterActionAdjunction.lean: freeFunctor / "
        ++ "freeForgetAdjunction / eraseAccount; "
        ++ "GSLT/LanguageDef/Cost/FreeAccountBindingAdjunction.lean: "
        ++ "free / adjunction"
      provedTheorem := "CategoryTheory/MonadResolutionObstruction.lean: "
        ++ "induced_unit_and_multiplication_isIso / "
        ++ "no_identity_round_trip_of_noninvertible_multiplication; "
        ++ "CategoryTheory/WriterActionAdjunction.lean: "
        ++ "freeForgetAdjunction / erase_after_unit / freeForget_not_identity; "
        ++ "GSLT/LanguageDef/Cost/FreeAccountBindingAdjunction.lean: "
        ++ "adjunction / accountMonad"
      instanceWitness := "CategoryTheory/WriterActionAdjunction.lean: "
        ++ "freeForgetAdjunction; "
        ++ "GSLT/LanguageDef/Cost/FreeAccountBindingAdjunction.lean: adjunction"
      negativeControl := "CategoryTheory/MonadResolutionObstruction.lean: "
        ++ "no_identity_round_trip_of_noninvertible_multiplication; "
        ++ "CategoryTheory/WriterActionAdjunction.lean: freeForget_not_identity"
      audited := true
      standing := .refutedHere }
  , { chapter := 12, citation := "Remark 12.4"
      statement := "Internalisation: when the base theory is sufficiently "
        ++ "expressive (binding or reflection), metering can be encoded inside "
        ++ "the base (tokens as encoded data, gated rules as an interpreter "
        ++ "loop), a distinct erasure from forgetting; recorded as available "
        ++ "and not developed here. "
        ++ "(§12.4, p.154, L154-L163, ob:rem:internalise-cost)"
      sourceProves := false
      construction := "Availability remark explicitly left undeveloped by the "
        ++ "source, respected and concretely witnessed for rho metabolic "
        ++ "stacks and credit-control protocols: "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/MetabolicStackInternalization.lean: "
        ++ "stack / signatureEncoding / payload / message; "
        ++ "MachineLearning/NeuralNetworks/LocalLearning/WeightedGSLTRhoInternalization.lean: "
        ++ "causalControlDeployment / stateResourceImage"
      provedTheorem := "Languages/ProcessCalculi/RhoCalculus/Cost/MetabolicStackInternalization.lean: "
        ++ "payload_readout / canonical_payload_readout / "
        ++ "semantic_stack_injective / exact_cells / exact_signatures; "
        ++ "MachineLearning/NeuralNetworks/LocalLearning/WeightedGSLTRhoInternalization.lean: "
        ++ "causalAction_internalizes / causalRun_internalizes_fused_control / "
        ++ "causalRun_success_iff_fused_control_execution"
      instanceWitness := "Languages/ProcessCalculi/RhoCalculus/Cost/MetabolicStackInternalization.lean: "
        ++ "Controls.ordered_stacks_remain_distinct"
      negativeControl := "Languages/ProcessCalculi/RhoCalculus/Cost/MetabolicStackInternalization.lean: "
        ++ "Controls.equal_price_does_not_identify_signatures; "
        ++ "MachineLearning/NeuralNetworks/LocalLearning/WeightedGSLTRhoInternalization.lean: "
        ++ "qualitativeSupport_not_injective"
      audited := true
      standing := .respectedHere }
  , { chapter := 12, citation := "Remark 12.5"
      statement := "Nearness bounds but does not eliminate competition: "
        ++ "near(I, J) does not make access exclusive (two receivers may both "
        ++ "be near the same surface); it restricts competition to holders of "
        ++ "a matching surface, while exclusivity belongs to the type "
        ++ "discipline. (§12.5, p.155, L200-L206)"
      sourceProves := false
      construction := "Scope caveat respected verbatim (wrong-location purses "
        ++ "excluded, same-location contenders still compete): "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/Located.lean: near; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/Step.lean: "
        ++ "LocatedTokenCover; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/ParallelExamples.lean: "
        ++ "contestedSource / aliceBranch / competitorBranch; "
        ++ "GSLT/Amplitude/Contention.lean: conflict"
      provedTheorem := "Languages/ProcessCalculi/RhoCalculus/Cost/Located.lean: "
        ++ "near_eq_some_iff / near_eq_none_of_ne / "
        ++ "LocatedTokenCover.wrong_location_not_selected; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/ParallelExamples.lean: "
        ++ "contested_alice_branch_preserved / "
        ++ "contested_competitor_branch_preserved / "
        ++ "contested_branch_targets_differ / "
        ++ "contested_branches_are_not_compatible"
      instanceWitness := "Languages/ProcessCalculi/RhoCalculus/Cost/ParallelExamples.lean: "
        ++ "same_channel_disjoint_events_compatible / "
        ++ "same_channel_disjoint_events_diamond"
      negativeControl := "Languages/ProcessCalculi/RhoCalculus/Cost/ParallelExamples.lean: "
        ++ "contested_branches_are_not_compatible; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/Located.lean: "
        ++ "LocatedTokenCover.wrong_location_not_selected; "
        ++ "GSLT/Amplitude/Contention.lean: boundary_breaks_determinacy"
      audited := true
      standing := .respectedHere }
  ]

/-! ## Chapter 13: The History Monad (`turn_gslt_ch07.tex`, 5 envs) -/

/-- Chapter 13's 5 numbered obligations. -/
def chapter13 : List Obligation :=
  [ { chapter := 13, citation := "Definition 13.1"
      statement := "The history endofunctor: Hist sends a continued "
        ++ "interactive GSLT G to the theory whose configurations are pairs of "
        ++ "a configuration of G and a word in the free monoid of rewrite "
        ++ "events, with each rewrite additionally appending its own event to "
        ++ "the word. (§13.1, p.157, L10-L14)"
      sourceProves := false
      construction := "Exact (S.Term x FreeMonoid E) object construction on "
        ++ "any GSLT (gap: does not equip the output with continued-interactive "
        ++ "CIGSLT cut/section structure nor construct an endofunctor on "
        ++ "ciGSLT; spendLiftFunctor acts on CostedTheory => OperationalTheory): "
        ++ "GSLT/Causality/HistoryMonad.lean: EventLabels / "
        ++ "EventLabels.grading / history / classLabels; "
        ++ "GSLT/Causality/HistoryCover.lean: historyGSLT; "
        ++ "GSLT/Core/GSLTConstructions.lean: spendLift; "
        ++ "GSLT/Core/SpendLiftInterchange.lean: StepSpend.over / StepSpend.prod"
      provedTheorem := "GSLT/Causality/HistoryMonad.lean: history_step_iff / "
        ++ "classLabels_total / history_unique_parent / "
        ++ "classHistory_unique_parent; "
        ++ "GSLT/Core/GSLTConstructions.lean: spendLift_step_iff / "
        ++ "spendLift_erase_step / spendLift_lift_step; "
        ++ "GSLT/Core/SpendLiftInterchange.lean: spendLift_interchange_step_iff; "
        ++ "GSLT/Core/WriterGSLT.lean: history_not_observational"
      instanceWitness := "GSLT/Causality/HistoryCover.lean: "
        ++ "grid_extend_is_history_step; "
        ++ "GSLT/Core/SpendLiftInterchange.lean: cost_then_history_step / "
        ++ "history_then_cost_step"
      negativeControl := "GSLT/Causality/HistoryMonad.lean: "
        ++ "MergeControl.base_two_parents / "
        ++ "MergeControl.history_separates_parents; "
        ++ "GSLT/Core/SpendLiftInterchange.lean: accumulatorReading_not_over; "
        ++ "GSLT/Core/CostedOperational.lean: "
        ++ "bare_theory_does_not_determine_grade"
      audited := true
      standing := .constructedHere }
  , { chapter := 13, citation := "Proposition 13.1"
      statement := "(Hist, eta, mu) is a monad on ciGSLT, and the evident "
        ++ "functor installing the log is left adjoint to the functor "
        ++ "stripping it, with induced monad Hist. "
        ++ "(§13.1, p.157, L19-L23, ob:prop:hist-adjunction)"
      sourceProves := false
      construction := "REFUTED in every category: literal log stripping "
        ++ "(Install ⋙ Forget ≅ 𝟭) cannot be right adjoint to the "
        ++ "non-idempotent free-monoid writer monad "
        ++ "(no_identity_round_trip_of_noninvertible_multiplication, "
        ++ "freeForget_not_identity, list_append_forgets_nonempty_boundary); "
        ++ "additionally, embedMorphism is not a step homomorphism "
        ++ "(embed_not_step_hom). Corrected right adjoint is algebraic "
        ++ "forgetting retaining FreeMonoid E x X (freeForgetAdjunction), "
        ++ "with literal stripping as a separate section-retraction "
        ++ "(historyStrip_comp_unit): "
        ++ "CategoryTheory/WriterActionAdjunction.lean: freeFunctor / "
        ++ "freeForgetAdjunction / writerMonad / eraseAccount; "
        ++ "GSLT/Causality/HistoryMonad.lean: historyUnit / historyStrip; "
        ++ "GSLT/Causality/LocatedPermittedHistoryFunctor.lean: "
        ++ "locatedHistoryProjection; "
        ++ "GSLT/Core/CostedOperational.lean: spendLiftFunctor / eraseCost"
      provedTheorem := "CategoryTheory/MonadResolutionObstruction.lean: "
        ++ "induced_unit_and_multiplication_isIso / "
        ++ "no_identity_round_trip_of_noninvertible_multiplication; "
        ++ "CategoryTheory/WriterActionAdjunction.lean: "
        ++ "freeForgetAdjunction / erase_after_unit / freeForget_not_identity; "
        ++ "GSLT/Causality/HistoryMonad.lean: historyStrip_comp_unit; "
        ++ "GSLT/Causality/HistoryCover.lean: history_erase_comp_embed"
      instanceWitness := "GSLT/Causality/HistoryCover.lean: "
        ++ "grid_erase_comp_embed; "
        ++ "CategoryTheory/WriterActionAdjunction.lean: freeForgetAdjunction"
      negativeControl := "CategoryTheory/MonadResolutionObstruction.lean: "
        ++ "no_identity_round_trip_of_noninvertible_multiplication; "
        ++ "CategoryTheory/WriterActionAdjunction.lean: "
        ++ "freeForget_not_identity / multiplication_not_isIso_natural; "
        ++ "GSLT/LanguageDef/Cost/FlatteningObstruction.lean: "
        ++ "list_append_forgets_nonempty_boundary; "
        ++ "GSLT/Core/WriterGSLT.lean: embed_not_step_hom / embed_not_cover / "
        ++ "embed_comp_erase_ne_id"
      audited := true
      standing := .refutedHere }
  , { chapter := 13, citation := "Proposition 13.2"
      statement := "Universal cover: the free history makes the graph of "
        ++ "computation paths out of a term into a tree — it is the universal "
        ++ "cover of the reduction graph, and reversibility is its "
        ++ "unique-parent property. (§13.2, p.157, L27-L32, ob:prop:univcover)"
      sourceProves := false
      construction := "Exact specialization to any GSLT and any "
        ++ "InteractionPresentation, plus complete lattice of erasures and "
        ++ "state-recoverability characterization: "
        ++ "GSLT/Causality/HistoryMonad.lean: RootedCover / historyCover / "
        ++ "Erasure / Erasure.trace / Erasure.kernel / StateRecoverable"
      provedTheorem := "GSLT/Causality/HistoryMonad.lean: "
        ++ "history_unique_parent / classHistory_unique_parent / "
        ++ "element_eq_of_events / toWriter_injective / extend_injective / "
        ++ "eq_origin_or_extend / RootedCover.ofElement_unique / "
        ++ "historyCover_ofElement / forget_injective_iff / "
        ++ "Erasure.cover_eq_bot / Erasure.base_eq_top / "
        ++ "Erasure.folds_iff_ne_bot / Erasure.survives_iff_le_kernel / "
        ++ "Erasure.descends_iff_trace_le_kernel / stateRecoverable_iff"
      instanceWitness := "GSLT/Causality/HistoryCover.lean: grid_complete / "
        ++ "grid_extend_is_history_step; "
        ++ "GSLT/Causality/HistoryMonad.lean: ErasureControls.grid_trace_folds"
      negativeControl := "GSLT/Causality/HistoryMonad.lean: "
        ++ "MergeControl.base_two_parents / "
        ++ "MergeControl.history_separates_parents / "
        ++ "ErasureControls.trace_ne_base"
      audited := true
      standing := .provedHere }
  , { chapter := 13, citation := "Remark 13.1"
      statement := "Where this is used: Chapter 35's reversible envelope "
        ++ "GSLT^dagger is Hist GSLT with backward rules added (costing "
        ++ "nothing because on a tree the inverse is determined by "
        ++ "Proposition 13.2), and the lattice of erasures gives "
        ++ "coarse-grainings / intermediate covers. "
        ++ "(§13.2, p.158, L42-L52, ob:rem:hist-forward)"
      sourceProves := false
      construction := "Cross-chapter architectural remark directly respected "
        ++ "across trace, reversibility-envelope, and erasure-lattice modules: "
        ++ "GSLT/Causality/Trace.lean: ExtendedTerm / ReversibleStep; "
        ++ "OSLF/Framework/ReversibilityEnvelope.lean: EnvelopeReduces / "
        ++ "section_; "
        ++ "GSLT/Causality/HistoryMonad.lean: Erasure / Erasure.trace"
      provedTheorem := "OSLF/Framework/ReversibilityEnvelope.lean: "
        ++ "forward_backward_cancel / backward_forward_cancel / "
        ++ "projection_section_id; "
        ++ "GSLT/Causality/HistoryMonad.lean: Erasure.survives_iff_le_kernel / "
        ++ "Erasure.descends_iff_trace_le_kernel"
      instanceWitness := "GSLT/Causality/HistoryMonad.lean: "
        ++ "ErasureControls.grid_trace_folds"
      negativeControl := "GSLT/Causality/HistoryMonad.lean: "
        ++ "ErasureControls.trace_ne_base; "
        ++ "GSLT/Core/WriterGSLT.lean: embed_not_cover"
      audited := true
      standing := .respectedHere }
  , { chapter := 13, citation := "Remark 13.2"
      statement := "Internalization, again: as in Remark 12.4, a sufficiently "
        ++ "expressive base theory can encode the logging apparatus into "
        ++ "itself (a distinct erasure from forgetting), noted rather than "
        ++ "developed here. (§13.4, p.159, L104-L109)"
      sourceProves := false
      construction := "Availability remark explicitly left undeveloped by the "
        ++ "source, respected and supported by concrete logged rho "
        ++ "internalization controls: "
        ++ "MachineLearning/NeuralNetworks/LocalLearning/WeightedGSLTRhoInternalization.lean: "
        ++ "replacementRecord / redemptionReceiptRecord / "
        ++ "causalControlDeployment; "
        ++ "GSLT/Causality/HistoryMonad.lean: StateRecoverable"
      provedTheorem := "MachineLearning/NeuralNetworks/LocalLearning/WeightedGSLTRhoInternalization.lean: "
        ++ "replacement_internalizes / redemption_logged_reflection / "
        ++ "causalRun_internalizes_fused_control; "
        ++ "GSLT/Causality/HistoryMonad.lean: stateRecoverable_iff / "
        ++ "stateRecoverable_iff_base_le"
      instanceWitness := "MachineLearning/NeuralNetworks/LocalLearning/WeightedGSLTRhoInternalization.lean: "
        ++ "causalTargetCreditEpisode_internalizes_fused_control"
      negativeControl := "MachineLearning/NeuralNetworks/LocalLearning/WeightedGSLTRhoInternalization.lean: "
        ++ "qualitativeSupport_not_injective"
      audited := true
      standing := .respectedHere }
  ]

/-! ## Chapter 16: Cost-Accounted Rho (`turn_gslt_ch08.tex`, 3 envs) -/

/-- Chapter 16's 3 numbered obligations. -/
def chapter16 : List Obligation :=
  [ { chapter := 16, citation := "Remark 16.1"
      statement := "Why this is the right shape for the rest of the book: "
        ++ "acceptance by linear proof decides before execution whether a "
        ++ "deployment is within its means (as required by the learner's "
        ++ "confinement results), making pre-execution affordability a fact "
        ++ "about the calculus rather than a modeling convenience. "
        ++ "(§16.1, p.198, L48-L57, rmk:acceptance-shape)"
      sourceProves := false
      construction := "Architectural design remark realized by pre-execution "
        ++ "deployment analysis, conservative overcharge-and-refund "
        ++ "settlement, and executable prefix acceptance: "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/DeploymentAcceptance.lean: "
        ++ "AnalyzedDeployment / DeploymentReservation / DeploymentDecision / "
        ++ "FundingValidatorState; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/Conservation.lean: "
        ++ "CostPath.PrefixAccepted"
      provedTheorem := "Languages/ProcessCalculi/RhoCalculus/Cost/DeploymentAcceptance.lean: "
        ++ "AnalyzedDeployment.branch_le_conservative / "
        ++ "DeploymentReservation.branch_le_supply / "
        ++ "DeploymentReservation.branch_add_refund / "
        ++ "DeploymentReservation.supply_eq_branch_add_refund_add_remaining / "
        ++ "FundingValidatorState.admit_eq_self_of_insufficient / "
        ++ "FundingValidatorState.admit_available_of_funded; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/ExecutableBudgetAcceptance.lean: "
        ++ "executable_prefixAccepted_initial_inventory"
      instanceWitness := "Languages/ProcessCalculi/RhoCalculus/Cost/StaticDeploymentAnalysisExamples.lean: "
        ++ "oneComm_has_accepted_envelope; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/ExecutableBudgetControls.lean: "
        ++ "actual_nonnegative_prefixes"
      negativeControl := "Languages/ProcessCalculi/RhoCalculus/Cost/Conservation.lean: "
        ++ "overshootThenRefund_prefix_rejected; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/StaticDeploymentAnalysisExamples.lean: "
        ++ "oneComm_zero_bound_incomplete / zero_bound_analysis_incomplete; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/ExecutableBudgetControls.lean: "
        ++ "negative_price_prefix_rejected / zero_price_wrong_key_still_blocked"
      audited := true
      standing := .respectedHere }
  , { chapter := 16, citation := "Remark 16.2"
      statement := "Checkability, not adequacy: a where-clause must be decided "
        ++ "in bounded time on a particular payload — a different demand from "
        ++ "full logical adequacy (distinguishing exactly what the theory "
        ++ "distinguishes), which is why guards are restricted to the "
        ++ "spatial/modal checkable fragment. "
        ++ "(§16.3, p.200, L167-L177, rmk:carho-checkable)"
      sourceProves := false
      construction := "Scope/design remark separating bounded guard "
        ++ "checkability from behavioral adequacy, sharpened by "
        ++ "CostNotSaturated.no_cost_classifier (cost is congruence-invariant "
        ++ "yet not bisimilarity-saturated): "
        ++ "Languages/ProcessCalculi/RhoCombinators/CostNotSaturated.lean: "
        ++ "combGSLT / subjectObservation; "
        ++ "GSLT/Weighting/FormulaKeys.lean: modalDepth / Structural / "
        ++ "AdmissibleFormula"
      provedTheorem := "Languages/ProcessCalculi/RhoCombinators/CostNotSaturated.lean: "
        ++ "discarders_bisimilar / cost_not_saturated / no_cost_classifier / "
        ++ "atomCount_congruence_invariant; "
        ++ "GSLT/Weighting/FormulaKeys.lean: "
        ++ "structural_iff_modalDepth_eq_zero / admissible_of_structural"
      instanceWitness := "Languages/ProcessCalculi/RhoCombinators/CostNotSaturated.lean: "
        ++ "atomCount_congruence_invariant"
      negativeControl := "Languages/ProcessCalculi/RhoCombinators/CostNotSaturated.lean: "
        ++ "cost_not_saturated / no_cost_classifier; "
        ++ "GSLT/Weighting/FormulaKeys.lean: dia_not_admissible"
      audited := true
      standing := .respectedHere }
  , { chapter := 16, citation := "Remark 16.3"
      statement := "The correction from located stacks: drawing on any stack "
        ++ "in scope is ambient authority and re-admits unauthorized spending; "
        ++ "locating each purse at a name (requiring holding that name) closes "
        ++ "the leak and makes consumption local. "
        ++ "(§16.4, p.200, L199-L212, rmk:located-correction)"
      sourceProves := false
      construction := "Architectural correction directly built into located "
        ++ "cost-rho purses, ambient-borrow controls, and located funding "
        ++ "completeness: "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/Located.lean: "
        ++ "CostLocation; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/Step.lean: "
        ++ "LocatedTokenCover; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/ActivationAmbientBorrow.lean: "
        ++ "source / isolated / wrongLocation; "
        ++ "GSLT/Causality/LocatedFundingCompleteness.lean: locatedPurseEntry"
      provedTheorem := "Languages/ProcessCalculi/RhoCalculus/Cost/Located.lean: "
        ++ "LocatedTokenCover.selected_before_location / "
        ++ "LocatedTokenCover.wrong_location_not_selected / "
        ++ "LocatedTokenCover.funding_contribution_location / "
        ++ "LocatedTokenCover.no_ambient_funding; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/RawWrapping.lean: "
        ++ "runtimeCostFrontier_no_ambient_funding; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/ActivationAmbientBorrow.lean: "
        ++ "locatedContact_outer_head_funds_inner / "
        ++ "locatedContact_isolation_does_not_reflect_ambient_funding / "
        ++ "actual_ambient_borrow; "
        ++ "GSLT/Causality/LocatedFundingCompleteness.lean: "
        ++ "located_history_iff / specified_history_has_located_funding_iff"
      instanceWitness := "Languages/ProcessCalculi/RhoCalculus/Cost/ActivationAmbientBorrow.lean: "
        ++ "actual_ambient_borrow; "
        ++ "GSLT/Causality/LocatedFundingCompletenessControls.lean: "
        ++ "specified_order_is_actually_funded"
      negativeControl := "Languages/ProcessCalculi/RhoCalculus/Cost/Located.lean: "
        ++ "LocatedTokenCover.wrong_location_not_selected; "
        ++ "Languages/ProcessCalculi/RhoCalculus/Cost/ActivationAmbientBorrow.lean: "
        ++ "locatedContact_isolation_does_not_reflect_ambient_funding; "
        ++ "GSLT/Causality/LocatedFundingCompletenessControls.lean: "
        ++ "reverse_order_has_no_paid_history / "
        ++ "same_aggregates_different_funding"
      audited := true
      standing := .respectedHere }
  ]

/-! ## Chapter 17: Conversion, Enzymes, and the Virtual Token (`turn_gslt_ch09.tex`, 7 envs) -/

/-- Chapter 17's 7 numbered obligations. -/
def chapter17 : List Obligation :=
  [ { chapter := 17, citation := "Definition 17.1"
      statement := "Conversion system: K = (Tok, E, r) over Sigma with finite "
        ++ "Tok subset Sigma, symmetric enzymes E subset Tok x Tok, and "
        ++ "r : E -> R_{>0} satisfying r(a -> b) * r(b -> a) = 1, consuming "
        ++ "1 unit of a and releasing r(a -> b) units of b. "
        ++ "(§17.1, p.203, L27-L41, def:conv-system)"
      sourceProves := false
      construction := "ConversionRates.Graph generalizes finite symmetric "
        ++ "(Tok, E, r) directly (backward walks invert rate automatically, "
        ++ "realizing r(a->b)*r(b->a) = 1 with no stronger hypotheses; integer "
        ++ "lot firing is separately formalized in ResourceCurrencyConversion): "
        ++ "GSLT/Scope/ConversionRates.lean: Graph / Graph.exchangeEquiv / "
        ++ "Graph.views / Graph.Walk / Graph.yield; "
        ++ "GSLT/Causality/ResourceCurrencyConversion.lean: Enzyme / Batches / "
        ++ "resources"
      provedTheorem := "GSLT/Scope/ConversionRates.lean: Graph.yield_positive / "
        ++ "Graph.transport_yield; "
        ++ "GSLT/Causality/ResourceCurrencyConversion.lean: batch_value / "
        ++ "instance_value / history_value_conserved"
      instanceWitness := "GSLT/Scope/ConversionRateControls.lean: balanced / "
        ++ "cycle_yield_one; "
        ++ "GSLT/Causality/ResourceCurrencyControls.lean: "
        ++ "actual_input_enabled / actual_exchange_result / "
        ++ "actual_history_conserves_value"
      negativeControl := "GSLT/Scope/ConversionRateControls.lean: bad / "
        ++ "actual_cycle_yields_eight / "
        ++ "reverse_transport_is_not_an_extra_positive_rate; "
        ++ "GSLT/Causality/ResourceCurrencyControls.lean: "
        ++ "equal_value_does_not_supply_the_forward_input / "
        ++ "reverse_rate_does_not_grant_the_reverse_permission"
      audited := true
      standing := .provedHere }
  , { chapter := 17, citation := "Definition 17.2"
      statement := "Monoidal compatibility: K is monoidal when whenever "
        ++ "a * a' and b * b' are tokens and the component enzymes exist, "
        ++ "r(a * a' -> b * b') = r(a -> b) * r(a' -> b'). "
        ++ "(§17.1, p.204, L51-L59, def:monoidal-conv)"
      sourceProves := false
      construction := "Stronger hypothesis: Graph.LeftCompatible requires an "
        ++ "explicit rate-preserving edge-multiplication action "
        ++ "multiply : Edge s t -> Edge (l * s) (l * t), strictly stronger "
        ++ "than Def 17.2's conditional numeric equation on existing edges "
        ++ "(and proved necessary for normalizedHom): "
        ++ "GSLT/Scope/MonoidalConversionRates.lean: Graph.LeftCompatible / "
        ++ "Graph.LeftCompatible.walk"
      provedTheorem := "GSLT/Scope/MonoidalConversionRates.lean: "
        ++ "Graph.LeftCompatible.walk_yield / Graph.normalized_mul / "
        ++ "Graph.normalizedHom"
      instanceWitness := "GSLT/Scope/MonoidalConversionControls.lean: "
        ++ "growth / growthAdmission / constructed_hom_has_price_eight / "
        ++ "constructed_hom_multiplies_actual_signatures"
      negativeControl := "GSLT/Scope/MonoidalConversionControls.lean: "
        ++ "sizeGraph / common_measure_does_not_imply_monoidal_price / "
        ++ "no_multiplication_admission_for_size_rates"
      audited := true
      standing := .constructedHere }
  , { chapter := 17, citation := "Definition 17.3"
      statement := "Arbitrage: a cycle is a closed edge path "
        ++ "a_0 -> ... -> a_k = a_0 whose yield is the product of rates along "
        ++ "it; the system exhibits arbitrage if some cycle has yield != 1, "
        ++ "and is arbitrage-free if every cycle has yield 1. "
        ++ "(§17.2, p.204, L71-L78, def:arbitrage)"
      sourceProves := false
      construction := "Exact specialization (Graph.NoArbitrage quantifies over "
        ++ "all closed reversible walks loop : G.Walk token token, "
        ++ "specializing directly to symmetric cycles with no stronger "
        ++ "hypotheses): "
        ++ "GSLT/Scope/ConversionRates.lean: Graph.Walk / Graph.yield / "
        ++ "Graph.NoArbitrage"
      provedTheorem := "GSLT/Scope/ConversionRates.lean: "
        ++ "Graph.noArbitrage_iff_holonomy / Graph.Valuation.noArbitrage / "
        ++ "Graph.noArbitrage_iff_valuation"
      instanceWitness := "GSLT/Scope/ConversionRateControls.lean: cycle / "
        ++ "cycle_yield_one / all_cycles_are_balanced"
      negativeControl := "GSLT/Scope/ConversionRateControls.lean: badCycle / "
        ++ "actual_cycle_yields_eight / cycle_prevents_a_common_measure"
      audited := true
      standing := .provedHere }
  , { chapter := 17, citation := "Definition 17.4"
      statement := "Virtual token: a valuation (virtual token) for K is "
        ++ "nu : Tok -> R_{>0} with r(a -> b) = nu(a)/nu(b) for every enzyme "
        ++ "a -> b; writing p = log nu, the condition is l = -delta p. "
        ++ "(§17.2, p.204, L80-L89, def:virtual-token)"
      sourceProves := false
      construction := "Exact match (Graph.Valuation, Graph.Potential, and "
        ++ "Real.log/Real.exp equivalence valuationPotentialEquiv): "
        ++ "GSLT/Scope/ConversionRates.lean: Graph.Valuation; "
        ++ "GSLT/Scope/ConversionPotentials.lean: Graph.Potential / "
        ++ "Graph.valuationPotentialEquiv"
      provedTheorem := "GSLT/Scope/ConversionRates.lean: "
        ++ "Graph.Valuation.yield_ratio; "
        ++ "GSLT/Scope/ConversionPotentials.lean: Graph.valuation_log_exp / "
        ++ "Graph.potential_exp_log"
      instanceWitness := "GSLT/Scope/ConversionRateControls.lean: commonValue; "
        ++ "GSLT/Scope/MonoidalConversionControls.lean: growthValue"
      negativeControl := "GSLT/Scope/ConversionRateControls.lean: "
        ++ "cycle_prevents_a_common_measure / cycle_prevents_a_log_potential; "
        ++ "GSLT/Causality/ResourceCurrencyControls.lean: "
        ++ "equal_value_does_not_supply_the_forward_input"
      audited := true
      standing := .provedHere }
  , { chapter := 17, citation := "Theorem 17.1"
      statement := "The fundamental equivalence: for connected K, "
        ++ "(i) arbitrage-free <-> (ii) l = -delta p <-> (iii) valuation "
        ++ "nu = exp p exists, unique up to an additive/multiplicative "
        ++ "constant; if K is monoidal, nu may be taken to be a monoid "
        ++ "homomorphism, and is then unique up to a character of Sigma. "
        ++ "(§17.2, p.204, L91-L103, proof L105-L117, thm:vtok-ftap)"
      sourceProves := true
      construction := "Base (i)<->(ii)<->(iii) + constant-scale uniqueness "
        ++ "PROVED; monoidal refinement splits into: (1) EXISTENCE REFUTED — "
        ++ "numeric monoidal compatibility (Def 17.2) does not yield a "
        ++ "monoid-homomorphism valuation "
        ++ "(common_measure_does_not_imply_monoidal_price, "
        ++ "no_multiplication_admission_for_size_rates); corrected hypothesis "
        ++ "requires explicit rate-preserving edge-multiplication closure "
        ++ "(Graph.LeftCompatible, Graph.normalizedHom); (2) UNIQUENESS "
        ++ "SHARPENED (not refuted) — 'unique up to a character of Sigma' is "
        ++ "logically true (trivial character) but loose, sharpening to strict "
        ++ "uniqueness once nu(1) = 1 on a connected graph containing 1 "
        ++ "(Graph.normalized_unique, Graph.Valuation.unique_at_root): "
        ++ "GSLT/Scope/ConversionRates.lean: Graph.valuationOfNoArbitrage; "
        ++ "GSLT/Scope/ConversionPotentials.lean: Graph.valuationPotentialEquiv; "
        ++ "GSLT/Scope/MonoidalConversionRates.lean: Graph.normalized / "
        ++ "Graph.normalizedHom"
      provedTheorem := "GSLT/Scope/ConversionRates.lean: "
        ++ "Graph.noArbitrage_iff_valuation; "
        ++ "GSLT/Scope/ConversionPotentials.lean: "
        ++ "Graph.noArbitrage_iff_potential / Graph.Valuation.unique_scale / "
        ++ "Graph.Valuation.unique_at_root / Graph.reconstructed_root_is_one; "
        ++ "GSLT/Scope/MonoidalConversionRates.lean: Graph.normalized_unit / "
        ++ "Graph.normalized_mul / Graph.normalizedHom / Graph.normalized_unique"
      instanceWitness := "GSLT/Scope/ConversionRateControls.lean: "
        ++ "all_cycles_are_balanced / canonical_unit_prices; "
        ++ "GSLT/Scope/MonoidalConversionControls.lean: "
        ++ "constructed_hom_multiplies_actual_signatures"
      negativeControl := "GSLT/Scope/MonoidalConversionControls.lean: "
        ++ "common_measure_does_not_imply_monoidal_price / "
        ++ "no_multiplication_admission_for_size_rates; "
        ++ "GSLT/Scope/ConversionRateControls.lean: "
        ++ "cycle_prevents_a_common_measure / cycle_prevents_a_log_potential"
      audited := true
      standing := .refutedHere }
  , { chapter := 17, citation := "Remark 17.1"
      statement := "The direction of explanation: Theorem 17.1 is the "
        ++ "combinatorial core of FTAP; the virtual token does not have to be "
        ++ "built once arbitrage is removed — its existence is the removal of "
        ++ "arbitrage. (§17.2, p.205, L119-L130, rmk:vtok-direction)"
      sourceProves := false
      construction := "Interpretive remark directly respected by "
        ++ "noArbitrage_iff_valuation and sharpened by "
        ++ "ResourceCurrencyControls (virtual-token pricing does not grant "
        ++ "permissions or physical input lots): "
        ++ "GSLT/Scope/ConversionRates.lean: Graph.valuationOfNoArbitrage; "
        ++ "GSLT/Causality/ResourceCurrencyConversion.lean: wealth"
      provedTheorem := "GSLT/Scope/ConversionRates.lean: "
        ++ "Graph.noArbitrage_iff_valuation; "
        ++ "GSLT/Scope/ConversionPotentials.lean: "
        ++ "Graph.noArbitrage_iff_potential; "
        ++ "GSLT/Causality/ResourceCurrencyConversion.lean: "
        ++ "history_value_conserved"
      instanceWitness := "GSLT/Causality/ResourceCurrencyControls.lean: "
        ++ "actual_history_conserves_value / both_purses_have_value_two"
      negativeControl := "GSLT/Causality/ResourceCurrencyControls.lean: "
        ++ "equal_value_does_not_supply_the_forward_input / "
        ++ "reverse_rate_does_not_grant_the_reverse_permission"
      audited := true
      standing := .respectedHere }
  , { chapter := 17, citation := "Remark 17.2"
      statement := "Gauge: freedom in p up to an additive constant is the "
        ++ "choice of where zero sits; naming a reference token vertex fixes "
        ++ "the gauge at that vertex, while the virtual token refuses to "
        ++ "privilege any vertex. (§17.2, p.205, L132-L139, rmk:vtok-gauge)"
      sourceProves := false
      construction := "Exact specialization proving multiplicative-scale / "
        ++ "additive-shift gauge freedom and unique gauge fixing at any chosen "
        ++ "root vertex: "
        ++ "GSLT/Scope/ConversionPotentials.lean: Graph.Valuation.rescale; "
        ++ "GSLT/Scope/ConversionRates.lean: Graph.valuationOfNoArbitrage"
      provedTheorem := "GSLT/Scope/ConversionPotentials.lean: "
        ++ "Graph.Valuation.unique_scale / Graph.Valuation.unique_at_root / "
        ++ "Graph.reconstructed_root_is_one"
      instanceWitness := "GSLT/Scope/ConversionRateControls.lean: "
        ++ "canonical_unit_prices"
      negativeControl := "GSLT/Scope/ConversionRateControls.lean: "
        ++ "cycle_prevents_a_common_measure / cycle_prevents_a_log_potential"
      audited := true
      standing := .provedHere }
  ]

/-- Combined Machinery ledger (Chapters 12, 13, 16, and 17; 27 rows). -/
def ledger : List Obligation :=
  chapter12 ++ chapter13 ++ chapter16 ++ chapter17

theorem ledger_integrity : ledger.all rowIntegrity = true := by decide +kernel

def entered : Nat := ledger.length

theorem entered_eq : entered = 27 := by decide +kernel

theorem chapter_counts_match :
    chapter12.length = 12 ∧ chapter13.length = 5
      ∧ chapter16.length = 3 ∧ chapter17.length = 7 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def countBy (st : Standing) : Nat :=
  (ledger.filter (fun row => row.standing == st)).length

theorem standing_tally :
    countBy .provedHere = 5 ∧ countBy .constructedHere = 8
      ∧ countBy .refutedHere = 4 ∧ countBy .respectedHere = 10
      ∧ countBy .openHere = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem tally_is_total :
    countBy .provedHere + countBy .constructedHere + countBy .refutedHere
      + countBy .observedHere + countBy .respectedHere + countBy .openHere
      = entered := by decide +kernel

theorem source_proved_count :
    (ledger.filter (fun row => row.sourceProves)).length = 2 := by decide +kernel

end Mettapedia.Documentation.SourceLedgers.FindingMindMachinery
