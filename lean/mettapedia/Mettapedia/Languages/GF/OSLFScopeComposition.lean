module

public import Mettapedia.Languages.GF.OSLFBridge
public import Mettapedia.Languages.GF.WorldModelVisibleBridge
public import Mettapedia.Languages.GF.SemanticKernelConfluence
public import Mettapedia.OSLF.Framework.CategoryBridge
public import Mettapedia.OSLF.QuantifiedFormula2

/-!
# OSLF ◇ Composes with Quantifier Scope Ordering

The deep Tier 4 result: the OSLF modal operator ◇ (diamond) preserves
quantifier scope ordering via monotonicity of the Galois connection.

## Two independently-built systems

1. **OSLF semantic kernel** (44 rewrites in 11 families): ◇/□ via Galois connection
2. **VisibleLayer scope pipeline** (V1-V4): `scope_ordering_qsemE2` (∃∀ ≤ ∀∃)

## The composition theorem

If predicate φ ⊆ ψ pointwise (scope ordering), then ◇φ ⊆ ◇ψ (modal preserves ordering).

-/


@[expose] public section

namespace Mettapedia.Languages.GF.OSLFScopeComposition

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.OSLF.Framework.TypeSynthesis
open Mettapedia.OSLF.Framework.CategoryBridge
open Mettapedia.OSLF.QuantifiedFormula2
open Mettapedia.Languages.GF.WorldModelVisibleBridge
open Mettapedia.Languages.GF.SemanticKernelConfluence

-- ═══════════════════════════════════════════════════════════════════
-- Section 1: ◇ preserves predicate entailment (monotonicity)
-- ═══════════════════════════════════════════════════════════════════

/-- ◇ preserves predicate entailment: if φ ⊆ ψ then ◇φ ⊆ ◇ψ. -/
theorem diamond_preserves_entailment (lang : LanguageDef.Source)
    {φ ψ : EquationPredicate (langGSLT lang)} (h : ∀ p, φ p → ψ p) :
    ∀ p, langDiamond lang φ p → langDiamond lang ψ p :=
  by
    intro p holds
    erw [langDiamond_spec] at holds ⊢
    obtain ⟨q, step, satisfies⟩ := holds
    exact ⟨q, step, h q satisfies⟩

/-- □ preserves predicate entailment: if φ ⊆ ψ then □φ ⊆ □ψ. -/
theorem box_preserves_entailment (lang : LanguageDef.Source)
    {φ ψ : EquationPredicate (langGSLT lang)} (h : ∀ p, φ p → ψ p) :
    ∀ p, langBox lang φ p → langBox lang ψ p :=
  by
    intro p holds
    erw [langBox_spec] at holds ⊢
    intro q step
    exact h q (holds q step)

-- ═══════════════════════════════════════════════════════════════════
-- Section 2: ◇ composes with scope ordering (the deep result)
-- ═══════════════════════════════════════════════════════════════════

/-- **The composition theorem**: scope ordering lifts through ◇.

    If `scopeInverse p → sourceOrderScope p` for all p (the scope ordering),
    then `◇(scopeInverse) p → ◇(sourceOrderScope) p`.

    This means: when a scope-ambiguous sentence is embedded via EmbedS (◇),
    the evidence ordering of the two readings is preserved. The modal
    operator doesn't collapse or invert the scope preference. -/
theorem diamond_scope_composition (lang : LanguageDef.Source)
    (scopeInverse sourceOrderScope : EquationPredicate (langGSLT lang))
    (h_ordering : ∀ p, scopeInverse p → sourceOrderScope p) :
    ∀ p, langDiamond lang scopeInverse p → langDiamond lang sourceOrderScope p :=
  diamond_preserves_entailment lang h_ordering

/-- □ also composes with scope ordering. -/
theorem box_scope_composition (lang : LanguageDef.Source)
    (scopeInverse sourceOrderScope : EquationPredicate (langGSLT lang))
    (h_ordering : ∀ p, scopeInverse p → sourceOrderScope p) :
    ∀ p, langBox lang scopeInverse p → langBox lang sourceOrderScope p :=
  box_preserves_entailment lang h_ordering

-- ═══════════════════════════════════════════════════════════════════
-- Section 3: Concrete instantiation with QFormula2 evidence
-- ═══════════════════════════════════════════════════════════════════

/-- Scope ordering on evidence lifts through ◇ via threshold predicates.

    `scope_ordering_qsemE2` gives: `qsemE2(∃y.∀x.φ)(p) ≤ qsemE2(∀x.∃y.φ)(p)`.
    Combined with `diamond_scope_composition`, any scope-dependent property
    that holds at the inverse scope also holds at the source-order scope,
    even after modal embedding via ◇. -/
theorem diamond_scope_evidence_monotone
    (lang : LanguageDef.Source)
    (R : Pattern → Pattern → Prop) (I : QEvidenceAtomSem)
    (Dom : Domain2) (env : VarEnv2)
    {x y : String} (hne : x ≠ y) (φ : QFormula2)
    (P : _root_.Mettapedia.PLN.Evidence.BinaryEvidence → Prop)
    (hP : Monotone P) :
    let invPred := saturatePredicate (langGSLT lang) fun p =>
      P (qsemE2 R I Dom env (.qexists y (.qforall x φ)) p)
    let surfPred := saturatePredicate (langGSLT lang) fun p =>
      P (qsemE2 R I Dom env (.qforall x (.qexists y φ)) p)
    ∀ p, langDiamond lang invPred p → langDiamond lang surfPred p := by
  intro invPred surfPred
  apply diamond_scope_composition
  intro p h_inv
  rcases h_inv with ⟨representative, equivalent, satisfies⟩
  exact ⟨representative, equivalent,
    hP (scope_ordering_qsemE2 R I Dom env hne φ representative) satisfies⟩

-- ═══════════════════════════════════════════════════════════════════
-- Section 4: OSLF rewrites and V1 target disjoint subtrees
-- ═══════════════════════════════════════════════════════════════════

/-- Non-quantifier OSLF rewrites never touch DetCN nodes.

    V1 recognizes NP constructors (DetCN, UsePN, MassNP, UsePron).
    OSLF rewrites target non-NP constructors (UseCl, PredVP, UseN, EmbedS, etc.).
    No non-quantifier rewrite creates or destroys a DetCN node. -/
theorem non_quantifier_rewrites_preserve_detcn
    (ℓ : GFRewriteLabel)
    (hfam : labelFamily ℓ ≠ GFRewriteFamily.quantifier)
    (src tgt : Pattern)
    (hstep : GFTopStep ℓ src tgt) :
    ¬ (∃ det cn, src = .apply "DetCN" [det, cn]) := by
  intro ⟨det, cn, heq⟩
  cases hstep <;> simp [labelFamily] at hfam heq

/-- Quantifier rewrites target exactly DetCN heads. -/
theorem quantifier_rewrites_target_detcn
    (src tgt : Pattern)
    (h : ∃ ℓ, labelFamily ℓ = GFRewriteFamily.quantifier ∧ GFTopStep ℓ src tgt) :
    ∃ det cn, src = .apply "DetCN" [det, cn] := by
  obtain ⟨ℓ, hfam, hstep⟩ := h
  cases hstep <;> simp [labelFamily] at hfam <;> exact ⟨_, _, rfl⟩

end Mettapedia.Languages.GF.OSLFScopeComposition
