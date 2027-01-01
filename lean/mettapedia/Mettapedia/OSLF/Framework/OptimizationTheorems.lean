module

public import Mettapedia.OSLF.Framework.TypeSynthesis
public import Mettapedia.OSLF.Framework.HypercubeGSLTFunctor
public import Mettapedia.OSLF.Framework.BeckChevalleyOSLF

/-!
# OSLF Optimization Theorems

Formally verified theorems that justify engine optimization decisions for
mettail-rust.  Each theorem certifies that a specific optimization preserves
the semantics of the OSLF type system.

## Theorems

| Theorem | Optimization |
|---------|-------------|
| `diamond_false_early_termination` | Skip successor exploration when ¬◇φ |
| `box_memoization_safe` | Memoize □-typed predecessors |
| `deterministic_diamond_collapse` | Direct-dispatch when reduction is unique |
| `specialization_preserves_reduction` | Specialize rules to stronger fragments (all languages, incl. premise-driven) |
| `substitution_reduction_fusion` | Fuse substitution + reduction passes (Beck-Chevalley) |

## References

- Meredith & Stay, "Operational Semantics in Logical Form" §4, §6
- Williams & Stay, "Native Type Theory" (ACT 2021) §3
-/


@[expose] public section

namespace Mettapedia.OSLF.Framework.OptimizationTheorems

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.Framework.TypeSynthesis
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.OSLF.Framework.HypercubeGSLTFunctor

/-! ## §1: Early Termination via Diamond Falsity

If `¬ ◇φ p` (no successor of `p` satisfies `φ`), the engine can prune the
entire search subtree rooted at `p` without exploring any successors. -/

/-- If no reduction of `p` satisfies `φ`, every individual successor fails `φ`.
    The engine can skip exploring `p`'s successors for `φ`. -/
theorem diamond_false_early_termination (relEnv : RelationEnv) (lang : LanguageDef.Source)
    (φ : EquationPredicate (langGSLTUsing relEnv lang)) (p : Pattern)
    (h : ¬ langDiamondUsing relEnv lang φ p) :
    ∀ q, langSemanticReducesUsing relEnv lang p q → ¬ φ.1 q := by
  intro q hred hφ
  exact h ((langDiamondUsing_spec relEnv lang φ p).mpr ⟨q, hred, hφ⟩)

/-! ## §2: Box Memoization Safety

If `□φ p` holds (all predecessors of `p` satisfy `φ`), the engine can
memoize this fact: any term reducing TO `p` is guaranteed to satisfy `φ`.
No re-checking needed. -/

/-- If all predecessors of `p` satisfy `φ`, any specific predecessor satisfies `φ`.
    The engine can safely memoize `□φ` results. -/
theorem box_memoization_safe (relEnv : RelationEnv) (lang : LanguageDef.Source)
    (φ : EquationPredicate (langGSLTUsing relEnv lang)) (p : Pattern)
    (h : langBoxUsing relEnv lang φ p) :
    ∀ q, langSemanticReducesUsing relEnv lang q p → φ.1 q :=
  (langBoxUsing_spec relEnv lang φ p).mp h

/-! ## §3: Deterministic Reduction Collapse

When reduction at `p` is deterministic (unique successor `q`), the modal
diamond collapses: `◇φ p ↔ φ q`. The engine can use direct-dispatch
instead of search. -/

/-- If reduction at `p` is deterministic (unique successor `q`), then
    `◇φ p ↔ φ q`. The engine can skip search and direct-dispatch to `q`. -/
theorem deterministic_diamond_collapse (relEnv : RelationEnv) (lang : LanguageDef.Source)
    (φ : EquationPredicate (langGSLTUsing relEnv lang)) (p q : Pattern)
    (hred : langSemanticReducesUsing relEnv lang p q)
    (hdet : ∀ q', langSemanticReducesUsing relEnv lang p q' → q' = q) :
    langDiamondUsing relEnv lang φ p ↔ φ.1 q := by
  rw [langDiamondUsing_spec]
  constructor
  · rintro ⟨q', hred', hφ⟩
    exact hdet q' hred' ▸ hφ
  · intro hφ
    exact ⟨q, hred, hφ⟩

/-- Corollary: deterministic reduction also collapses □.
    `□φ p ↔ (∀ q, langReducesUsing relEnv lang q p → φ q)` is already the
    spec, but in the deterministic-predecessor case we get a simpler form. -/
theorem deterministic_box_collapse (relEnv : RelationEnv) (lang : LanguageDef.Source)
    (φ : EquationPredicate (langGSLTUsing relEnv lang)) (p q : Pattern)
    (hred : langSemanticReducesUsing relEnv lang q p)
    (hdet : ∀ q', langSemanticReducesUsing relEnv lang q' p → q' = q) :
    langBoxUsing relEnv lang φ p ↔ φ.1 q := by
  rw [langBoxUsing_spec]
  constructor
  · intro h; exact h q hred
  · intro hφ q' hred'
    exact hdet q' hred' ▸ hφ

/-! ## §4: Specialization Preserves Reduction (Monotonicity)

If a term reduces in a weaker language (fewer rules), it reduces in any
stronger language (more rules). The engine can specialize rules to stronger
fragments without re-checking reductions established in weaker fragments. -/

/-- Semantic reduction is monotone in the core rule set for equation-free
    presentations. If `lang₁`'s rules are a subset of `lang₂`'s rules, then
    any semantic reduction in `lang₁` is also a semantic reduction in
    `lang₂`.

    The engine can safely specialize rules to stronger fragments.
    This holds for ALL languages, including those with premise-driven rules
    (eqnLookup, typeOf, cast, groundedCall), and for ANY `RelationEnv`
    (including trie-backed stores). -/
theorem specialization_preserves_reduction
    {lang₁ lang₂ : LanguageDef.Source}
    (hrules : ∀ r, r ∈ lang₁.rewrites → r ∈ lang₂.rewrites)
    (equationFree₁ : lang₁.isEquationFree = true)
    {relEnv : RelationEnv} {p q : Pattern}
    (hred : langSemanticReducesUsing relEnv lang₁ p q) :
    langSemanticReducesUsing relEnv lang₂ p q := by
  apply langReducesUsing_to_semantic relEnv lang₂
  apply contextualStep_mono_rules hrules
  exact (langSemanticReducesUsing_iff_langReducesUsing_of_equation_free
    relEnv equationFree₁ p q).mp hred

/-! Rule inclusion is only one way to prove semantic step preservation.
Equation-bearing languages use the following contracts directly, supplying
the preservation map justified by their equation-aware language morphism. -/

/-- A semantic one-step simulation transports diamond observations when the
source and target predicates agree on authored representatives. -/
theorem diamond_mono_semantic
    {lang₁ lang₂ : LanguageDef.Source} {relEnv : RelationEnv}
    (preservesStep : ∀ {p q},
      langSemanticReducesUsing relEnv lang₁ p q →
        langSemanticReducesUsing relEnv lang₂ p q)
    (φ₁ : EquationPredicate (langGSLTUsing relEnv lang₁))
    (φ₂ : EquationPredicate (langGSLTUsing relEnv lang₂))
    (sameObservation : ∀ term, φ₁.1 term ↔ φ₂.1 term)
    (p : Pattern)
    (h : langDiamondUsing relEnv lang₁ φ₁ p) :
    langDiamondUsing relEnv lang₂ φ₂ p := by
  rw [langDiamondUsing_spec] at h ⊢
  obtain ⟨q, hred, hφ⟩ := h
  exact ⟨q, preservesStep hred, (sameObservation q).mp hφ⟩

/-- A semantic one-step simulation transports box observations
contravariantly when the predicates agree on authored representatives. -/
theorem box_contra_semantic
    {lang₁ lang₂ : LanguageDef.Source} {relEnv : RelationEnv}
    (preservesStep : ∀ {p q},
      langSemanticReducesUsing relEnv lang₁ p q →
        langSemanticReducesUsing relEnv lang₂ p q)
    (φ₁ : EquationPredicate (langGSLTUsing relEnv lang₁))
    (φ₂ : EquationPredicate (langGSLTUsing relEnv lang₂))
    (sameObservation : ∀ term, φ₁.1 term ↔ φ₂.1 term)
    (p : Pattern)
    (h : langBoxUsing relEnv lang₂ φ₂ p) :
    langBoxUsing relEnv lang₁ φ₁ p := by
  rw [langBoxUsing_spec] at h ⊢
  intro q hred
  exact (sameObservation q).mpr (h q (preservesStep hred))

/-- Diamond is monotone in the rule set: if `lang₁ ⊆ lang₂`, then
    `◇₁φ ≤ ◇₂φ`.

    The engine can lift diamond-witnesses from weaker fragments.
    Works for any `RelationEnv` (including trie-backed stores). -/
theorem diamond_mono_rules
    {lang₁ lang₂ : LanguageDef.Source}
    (hrules : ∀ r, r ∈ lang₁.rewrites → r ∈ lang₂.rewrites)
    (equationFree₁ : lang₁.isEquationFree = true)
    (equationFree₂ : lang₂.isEquationFree = true)
    {relEnv : RelationEnv}
    (φ : Pattern → Prop) (p : Pattern)
    (h : langDiamondUsing relEnv lang₁
      (equationPredicateUsingOfEquationFree relEnv equationFree₁ φ) p) :
    langDiamondUsing relEnv lang₂
      (equationPredicateUsingOfEquationFree relEnv equationFree₂ φ) p :=
  diamond_mono_semantic
    (fun {_ _} step =>
      specialization_preserves_reduction hrules equationFree₁ step)
    (equationPredicateUsingOfEquationFree relEnv equationFree₁ φ)
    (equationPredicateUsingOfEquationFree relEnv equationFree₂ φ)
    (fun _ => Iff.rfl) p h

/-- Box is contravariant in the rule set: `◇₁ ≤ ◇₂` implies `□₂ ≤ □₁`.

    This follows from the Galois connection: if the left adjoint grows,
    the right adjoint shrinks.  The engine can weaken box-guarantees when
    moving to a stronger language.
    Works for any `RelationEnv` (including trie-backed stores). -/
theorem box_contra_rules
    {lang₁ lang₂ : LanguageDef.Source}
    (hrules : ∀ r, r ∈ lang₁.rewrites → r ∈ lang₂.rewrites)
    (equationFree₁ : lang₁.isEquationFree = true)
    (equationFree₂ : lang₂.isEquationFree = true)
    {relEnv : RelationEnv}
    (φ : Pattern → Prop) (p : Pattern)
    (h : langBoxUsing relEnv lang₂
      (equationPredicateUsingOfEquationFree relEnv equationFree₂ φ) p) :
    langBoxUsing relEnv lang₁
      (equationPredicateUsingOfEquationFree relEnv equationFree₁ φ) p :=
  box_contra_semantic
    (fun {_ _} step =>
      specialization_preserves_reduction hrules equationFree₁ step)
    (equationPredicateUsingOfEquationFree relEnv equationFree₁ φ)
    (equationPredicateUsingOfEquationFree relEnv equationFree₂ φ)
    (fun _ => Iff.rfl) p h

/-! ## §5: Substitution-Reduction Fusion (Beck-Chevalley)

The COMM substitution and reduction compose via Beck-Chevalley:
`∃_σ ∘ ◇ ⊣ □ ∘ σ*`. This means the engine can fuse substitution and
reduction passes into a single traversal. -/

/-- Substitution-reduction fusion: the Galois connection `∃_σ ∘ ◇ ⊣ □ ∘ σ*`
    is formally established for the COMM substitution.

    This justifies fusing substitution + reduction passes in the engine:
    instead of (1) substitute then (2) search for diamond, the engine can
    process both in a single traversal.

    Re-exported from BeckChevalleyOSLF for the optimization-theorem API. -/
theorem substitution_reduction_fusion (lang : LanguageDef.Source) (q : Pattern)
    (substitutionRespectsEquations : ∀ {left right : Pattern},
      (langGSLT lang).Equiv left right →
        (langGSLT lang).Equiv
          (Mettapedia.OSLF.MeTTaIL.Substitution.commSubst left q)
          (Mettapedia.OSLF.MeTTaIL.Substitution.commSubst right q)) :
    let map := BeckChevalleyOSLF.commEquationMap lang q
      substitutionRespectsEquations
    GaloisConnection (map.directImage ∘ langDiamond lang)
      (langBox lang ∘ map.pullback) :=
  BeckChevalleyOSLF.commDi_diamond_galois
    lang q substitutionRespectsEquations

/-! ## §6: Galois Connection Composition

The general theorem: composing two Galois connections yields a Galois
connection. This is the workhorse behind substitution-reduction fusion
and any future adjoint-based optimizations.

Re-exported from BeckChevalleyOSLF for the optimization-theorem API. -/

/-- Composing Galois connections: if `l₁ ⊣ u₁` and `l₂ ⊣ u₂`, then
    `l₂ ∘ l₁ ⊣ u₁ ∘ u₂`.  The engine can chain any sequence of
    adjoint-based passes without breaking the overall Galois connection. -/
theorem galois_composition [Preorder α] [Preorder β] [Preorder γ]
    {l₁ : α → β} {u₁ : β → α} {l₂ : β → γ} {u₂ : γ → β}
    (gc₁ : GaloisConnection l₁ u₁) (gc₂ : GaloisConnection l₂ u₂) :
    GaloisConnection (l₂ ∘ l₁) (u₁ ∘ u₂) :=
  BeckChevalleyOSLF.galoisConnection_comp gc₁ gc₂

/-! ## Summary

**0 sorries. 0 axioms.**

All theorems follow from existing proven infrastructure:
- `langDiamondUsing_spec` / `langBoxUsing_spec` (TypeSynthesis.lean)
- `contextualStep_mono_rules` (HypercubeGSLTFunctor.lean)
- `commDi_diamond_galois` / `galoisConnection_comp` (BeckChevalleyOSLF.lean)

**Engine optimization contracts:**
1. Early termination: skip search when ¬◇φ
2. Memoization: cache □-typed results
3. Direct-dispatch: skip search for deterministic reductions
4. Rule specialization: lift reductions across sub-languages
5. Pass fusion: fuse substitution + reduction via Beck-Chevalley
-/

end Mettapedia.OSLF.Framework.OptimizationTheorems
