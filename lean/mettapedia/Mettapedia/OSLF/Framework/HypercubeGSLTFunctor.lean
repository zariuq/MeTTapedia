module

public import Mettapedia.OSLF.Framework.VertexRewriteRules
public import Mettapedia.OSLF.Framework.LanguageMorphism
public import Mettapedia.ProbabilityTheory.Hypercube.WeaknessOrder

/-!
# GSLT Hypercube Functor: ProbabilityVertex → LanguageDef.Source → OSLF

This module connects the 13-axis probability hypercube to the OSLF pipeline:

1. Each `ProbabilityVertex` determines a `LanguageDef.Source` (via `vertexLanguageDef`)
2. Weakness morphisms (v ≤ w, i.e. w is weaker) induce **forward simulation**:
   reductions in the weaker language lift to reductions in the stronger language
3. Each vertex gets a full OSLF type system (`vertexOSLF`) with Galois connection

## Forward Transport Theorem

The core result: if a term reduces in a weaker (more general) theory, it also
reduces in any stronger (more specific) theory.  This is the **monotonicity of
computational power** along the hypercube weakness order.

## References

- Stay & Wells, "Generating Hypercubes of Type Systems"
- Meredith & Stay, "Operational Semantics in Logical Form"
- Gorla (2010), "Towards a Unified Approach to Encodability and Separation Results"
-/


@[expose] public section

namespace Mettapedia.OSLF.Framework.HypercubeGSLTFunctor

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.Framework.TypeSynthesis
open Mettapedia.OSLF.Framework.LangMorphism
open Mettapedia.OSLF.Framework.VertexRewriteRules
open Mettapedia.ProbabilityTheory.Hypercube

/-! ## §1: Reduction Monotonicity

The key structural lemma: if a term reduces in a weaker vertex's language,
it also reduces in a stronger vertex's language.  This follows from rule
monotonicity (`activeRules_subset_of_le`). -/

/-- Core declarative one-step reduction is monotone in the rule set.  This is
the general version for any `RelationEnv`, with no restriction on premises. -/
theorem contextualStep_mono_rules
    {lang₁ lang₂ : LanguageDef.Source}
    (hrules : ∀ r, r ∈ lang₁.rewrites → r ∈ lang₂.rewrites)
    {relEnv : RelationEnv} {p q : Pattern}
    (hred : Step (engineBasePremises relEnv) lang₁ p q) :
    Step (engineBasePremises relEnv) lang₂ p q :=
  hred.mono_rules hrules

/-- Reduction is monotone along the hypercube weakness order. -/
theorem langReduces_mono_vertex {v w : ProbabilityVertex} (h : v ≤ w)
    {p q : Pattern}
    (hred : langReduces (vertexLanguageDef w) p q) :
    langReduces (vertexLanguageDef v) p q := by
  unfold langReduces langReducesUsing at hred ⊢
  exact contextualStep_mono_rules
    (lang₁ := vertexLanguageDef w)
    (lang₂ := vertexLanguageDef v)
    (activeRules_subset_of_le h)
    hred

/-- Modulo-equations one-step reduction is monotone along the hypercube
weakness order.  Hypercube vertex presentations have no equation generators,
so this is the identity-equivalence specialization of the semantic relation. -/
theorem langSemanticReduces_mono_vertex {v w : ProbabilityVertex} (h : v ≤ w)
    {p q : Pattern}
    (hred : langSemanticReduces (vertexLanguageDef w) p q) :
    langSemanticReduces (vertexLanguageDef v) p q := by
  apply langReduces_to_semantic
  apply langReduces_mono_vertex h
  have raw :=
    (langSemanticReducesUsing_iff_langReducesUsing_of_equation_free
      RelationEnv.empty (lang := vertexLanguageDef w) (by rfl) p q).mp
      (by simpa [langSemanticReduces] using hred)
  simpa [langReduces] using raw

/-! ## §2: Multi-Step Reduction Transport

Lift the single-step monotonicity to multi-step (reflexive-transitive closure). -/

/-- Multi-step reduction is monotone along the weakness order. -/
theorem langReducesStar_mono_vertex {v w : ProbabilityVertex} (h : v ≤ w)
    {p q : Pattern}
    (hred : LangReducesStar (vertexLanguageDef w) p q) :
    LangReducesStar (vertexLanguageDef v) p q := by
  induction hred with
  | refl _ => exact .refl _
  | step h_pq _ ih =>
    exact .step (langSemanticReduces_mono_vertex h h_pq) ih

/-! ## §3: Forward Morphism

A `ForwardMorphism` captures forward simulation without requiring backward
simulation.  This is the correct notion for sub-language embeddings where
the target language has strictly more rewrite rules. -/

/-- A forward simulation morphism between two languages.
    Weaker notion than `LanguageMorphism` — only forward simulation required. -/
structure ForwardMorphism (L₁ L₂ : LanguageDef.Source) where
  /-- Maps L₁ terms to L₂ terms -/
  mapTerm : Pattern → Pattern
  /-- The term map descends to the semantic equation classes. -/
  map_equiv : ∀ {left right}, (langGSLT L₁).Equiv left right →
    (langGSLT L₂).Equiv (mapTerm left) (mapTerm right)
  /-- Every L₁ single-step reduction is matched by L₂ multi-step reduction -/
  forward_sim : ∀ p q, langSemanticReduces L₁ p q →
    ∃ T, LangReducesStar L₂ (mapTerm p) T ∧ T = mapTerm q

/-- Multi-step forward simulation -/
theorem ForwardMorphism.forward_multi
    (m : ForwardMorphism L₁ L₂)
    {p q : Pattern} (h : LangReducesStar L₁ p q) :
    ∃ T, LangReducesStar L₂ (m.mapTerm p) T ∧ T = m.mapTerm q := by
  induction h with
  | refl p => exact ⟨m.mapTerm p, .refl _, rfl⟩
  | step h_pq _ ih =>
    obtain ⟨_, h_star1, rfl⟩ := m.forward_sim _ _ h_pq
    obtain ⟨T₂, h_star2, h_eq2⟩ := ih
    exact ⟨T₂, h_star1.trans h_star2, h_eq2⟩

/-- The identity forward morphism from a weaker to a stronger language. -/
def weaknessForwardMorphism {v w : ProbabilityVertex} (h : v ≤ w) :
    ForwardMorphism (vertexLanguageDef w) (vertexLanguageDef v) where
  mapTerm := id
  map_equiv := by
    intro left right equivalent
    have equal : left = right :=
      (langGSLT_equiv_iff_eq_of_equation_free
        (lang := vertexLanguageDef w) (by rfl) left right).mp equivalent
    subst right
    exact (langGSLT (vertexLanguageDef v)).equations.refl _
  forward_sim _ q hred :=
    ⟨q, .single (langSemanticReduces_mono_vertex h hred), rfl⟩

/-! ## §4: Forward Fiber over the Hypercube

A `ForwardFiber` assigns a LanguageDef.Source to each vertex and provides forward
morphisms along weakness edges.  Unlike `LanguageFiber`, it does not
require backward simulation. -/

/-- A family of LanguageDefs indexed by a preorder with forward morphisms. -/
structure ForwardFiber (V : Type*) [Preorder V] where
  /-- Language at each vertex -/
  lang : V → LanguageDef.Source
  /-- Forward morphism along each weakness step -/
  morph : ∀ {v w : V}, v ≤ w → ForwardMorphism (lang w) (lang v)

/-- Map a term along a weakness relation (identity for our instantiation). -/
def ForwardFiber.mapTerm {V : Type*} [Preorder V]
    (F : ForwardFiber V) {v w : V} (h : v ≤ w) (p : Pattern) : Pattern :=
  (F.morph h).mapTerm p

/-- Forward transport: multi-step reductions transport along weakness relations. -/
theorem ForwardFiber.transport_forward {V : Type*} [Preorder V]
    (F : ForwardFiber V) {v w : V} (h : v ≤ w)
    {p q : Pattern}
    (hred : LangReducesStar (F.lang w) p q) :
    ∃ q', LangReducesStar (F.lang v) (F.mapTerm h p) q' ∧
      q' = F.mapTerm h q :=
  (F.morph h).forward_multi hred

/-! ## §5: The GSLT Hypercube Forward Fiber -/

/-- The GSLT forward fiber over the 13-axis probability hypercube. -/
def gsltForwardFiber : ForwardFiber ProbabilityVertex where
  lang := vertexLanguageDef
  morph h := weaknessForwardMorphism h

/-- Forward transport along the hypercube weakness order:
    if a term multi-step reduces in a weaker theory, it multi-step reduces
    in any stronger theory (since `mapTerm = id`, terms are unchanged). -/
theorem gslt_forward_transport {v w : ProbabilityVertex} (h : v ≤ w)
    {p q : Pattern}
    (hred : LangReducesStar (vertexLanguageDef w) p q) :
    LangReducesStar (vertexLanguageDef v) p q := by
  -- Directly from langReducesStar_mono_vertex (no need for ForwardFiber detour)
  exact langReducesStar_mono_vertex h hred

/-! ## §6: OSLF Pipeline Per Vertex

Each vertex gets the full OSLF type system with proven Galois connection. -/

/-- The OSLF-generated type system at a hypercube vertex. -/
noncomputable def vertexOSLF (v : ProbabilityVertex) :
    OSLFTypeSystem (langRewriteSystem (vertexLanguageDef v)) :=
  langOSLF (vertexLanguageDef v)

/-- The Galois connection at a hypercube vertex. -/
theorem vertexGalois (v : ProbabilityVertex) :
    GaloisConnection (langDiamond (vertexLanguageDef v)) (langBox (vertexLanguageDef v)) :=
  langGalois (vertexLanguageDef v)

/-! ## §7: Diamond Modality Transport

If a formula involving ◇ (step-future) is satisfied at a weaker vertex,
it is also satisfied at any stronger vertex. -/

/-- Diamond modality is monotone along the weakness order:
    if there exists a reduct satisfying φ in the weaker theory,
    there exists a reduct satisfying φ in the stronger theory. -/
theorem diamond_mono_vertex {v w : ProbabilityVertex} (h : v ≤ w)
    {φ : Pattern → Prop} {p : Pattern}
    (hdiam : langDiamond (vertexLanguageDef w)
      (equationPredicateOfEquationFree (by rfl) φ) p) :
    langDiamond (vertexLanguageDef v)
      (equationPredicateOfEquationFree (by rfl) φ) p := by
  rw [langDiamond_spec] at hdiam ⊢
  obtain ⟨q, hred, hphi⟩ := hdiam
  exact ⟨q, langSemanticReduces_mono_vertex h hred, hphi⟩

/-! ## §8: Concrete Examples -/

/-- Kolmogorov is stronger than quantum (quantum is weaker/more general). -/
example : kolmogorov ≤ quantum := by decide

/-- Classical logic is the strongest (most specific) vertex. -/
example : classicalLogic ≤ kolmogorov := by decide

/-- Most general vertex is the weakest. -/
example : kolmogorov ≤ mostGeneralVertex := by decide

/-- Forward transport instantiation: any reduction at `mostGeneralVertex`
    (only ExtBayes2) also works at `kolmogorov` (all 3 rules). -/
theorem example_transport_mostGeneral_to_kolmogorov
    {p q : Pattern}
    (hred : LangReducesStar (vertexLanguageDef mostGeneralVertex) p q) :
    LangReducesStar (vertexLanguageDef kolmogorov) p q :=
  gslt_forward_transport (by decide : kolmogorov ≤ mostGeneralVertex) hred

/-- Forward transport: any reduction at `quantum` also works at `kolmogorov`. -/
theorem example_transport_quantum_to_kolmogorov
    {p q : Pattern}
    (hred : LangReducesStar (vertexLanguageDef quantum) p q) :
    LangReducesStar (vertexLanguageDef kolmogorov) p q :=
  gslt_forward_transport (by decide : kolmogorov ≤ quantum) hred

/-- The vertexLanguageDef at classicalLogic has the same rules as plnSelectorLanguageDef
    (both commutative + precise → all 3 rules). -/
theorem classicalLogic_rules_eq :
    (vertexLanguageDef classicalLogic).rewrites =
      [PLNSelectorLanguageDef.ruleExtBayes2,
       PLNSelectorLanguageDef.ruleExtBayesFamily,
       PLNSelectorLanguageDef.ruleNormalizeStrength] := by rfl

end Mettapedia.OSLF.Framework.HypercubeGSLTFunctor
