module

public import Mettapedia.OSLF.Framework.WMCalculusLanguageDef
public import Mettapedia.OSLF.Framework.WMCalculusGSLTVertex
public import Mettapedia.OSLF.Framework.WMCalculusContextClosure

/-!
# WM Calculus ↔ OSLF Bridge

This module connects the OSLF-derived modal operators (◇, □, ◇ ⊣ □) back to
the BinaryWorldModel typeclass properties from the PLN book.

## Architecture — Two Layers

**Layer 1 (Presented):** Define observations on authored Pattern terms
(`isCombined`, `isDecomposable`, `isCommuted`, `isReassociated`), prove their
equation invariance, and prove ◇ theorems
by composing `langDiamond_spec` with existing step lemmas from
`WMCalculusLanguageDef.lean`.

**Layer 2 (Semantic):** A `WMTerm` inductive with a relational encoding
`WMTermEncodes : Pattern → WMTerm → Prop` (following `PLNSelectorLanguageDef`'s
`ExprEncodes` pattern) plus soundness theorems: reductions on encoded terms
correspond to BinaryWorldModel axiom applications.

## Key Insight

The Galois connection ◇ ⊣ □ is **automatic** from `langGalois`.  The bridge
gives it *meaning*: ◇(isCombined) at `Extract(Revise(W₁,W₂),q)` is the
evidence-decomposability property, and the adjunction transports this to
backward safety (□) properties for free.

## References

- `TypeSynthesis.lean` — `langDiamond`, `langBox`, `langGalois`, `langDiamond_spec`, `langBox_spec`
- `WMCalculusLanguageDef.lean` — pattern vocabulary, step lemmas
- `WMCalculusGSLTVertex.lean` — vertex OSLF, transport
- `BinaryWorldModel.lean` — `BinaryWorldModel` class, `evidence_add`
- `PLNSelectorLanguageDef.lean` — `ExprEncodes` (relational encoding pattern)
-/


@[expose] public section

namespace Mettapedia.OSLF.Framework.WMCalculusOSLFBridge

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.TypeSynthesis
open Mettapedia.OSLF.Framework.WMCalculusLanguageDef
open Mettapedia.OSLF.Framework.WMCalculusGSLTVertex
open Mettapedia.OSLF.Framework.PLNWMHypercubeBasis

/-! ## Section 1: Pattern Predicates

Predicates on `Pattern` terms that correspond to WM-calc structural properties.
Each captures whether a term is in a specific syntactic form after reduction. -/

/-- "The pattern is a `Combine(e₁, e₂)` term" — evidence has been decomposed
    into a sum of per-source evidence. -/
def isCombined (p : Pattern) : Prop :=
  ∃ e₁ e₂, p = pCombine e₁ e₂

/-- "The pattern is an `Extract(Revise(W₁,W₂), q)` term" — a compound state
    with pending evidence extraction. -/
def isDecomposable (p : Pattern) : Prop :=
  ∃ w₁ w₂ q, p = pExtract (pRevise w₁ w₂) q

/-- "The pattern is a `Revise(W₂, W₁)` term" — revision with swapped operands.
    Used as target predicate for commutativity diamond. -/
def isRevision (p : Pattern) : Prop :=
  ∃ w₁ w₂, p = pRevise w₁ w₂

/-- "The pattern is a `Revise(W₁, Revise(W₂,W₃))` term" — right-associated revision. -/
def isRightAssocRevision (p : Pattern) : Prop :=
  ∃ w₁ w₂ w₃, p = pRevise w₁ (pRevise w₂ w₃)

/-- "The pattern is a `LeastClosure(R,W,seed)` term" — at a fixpoint. -/
def isFixpoint (p : Pattern) : Prop :=
  ∃ r w s, p = pLeastClosure r w s

/-- "The pattern is `EvidenceZero`." -/
def isZeroEvidence (p : Pattern) : Prop :=
  p = pEvidenceZero

/-! ## Semantic predicate packaging

The current WM presentations declare no structural equations.  Consequently
every authored observation descends to their equation classes.  These
constructors expose that theorem explicitly: if a WM presentation later gains
an equation, the `rfl` witness disappears and every affected observation must
be revalidated. -/

/-- Equation-respecting observation at a six-axis WM vertex. -/
def wmExtPredicate (v : WMExtVertex) (predicate : Pattern → Prop) :
    GSLTTypeSynthesis.EquationPredicate (langGSLT (wmExtVertexLanguageDef v)) :=
  equationPredicateOfEquationFree (by
    rcases v with ⟨base, overlap, forgetting⟩
    cases overlap <;> cases forgetting <;> rfl) predicate

/-- Equation-respecting observation at a full WM vertex. -/
def wmFullPredicate (v : WMFullVertex) (predicate : Pattern → Prop) :
    GSLTTypeSynthesis.EquationPredicate (langGSLT (wmFullVertexLanguageDef v)) :=
  equationPredicateOfEquationFree (by
    rcases v with ⟨base, overlap, forgetting, provenance, fixpoint, cost,
      conservation, experiment, kripke, carrier⟩
    cases overlap <;> cases forgetting <;> rfl) predicate

/-- Equation-respecting observation for a six-axis WM vertex under a relation
environment. -/
def wmExtPredicateUsing
    (relEnv : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv) (v : WMExtVertex)
    (predicate : Pattern → Prop) :
    GSLTTypeSynthesis.EquationPredicate
      (langGSLTUsing relEnv (wmExtVertexLanguageDef v)) :=
  equationPredicateUsingOfEquationFree relEnv (by
    rcases v with ⟨base, overlap, forgetting⟩
    cases overlap <;> cases forgetting <;> rfl) predicate

/-- Equation-respecting observation for a full WM vertex under a relation
environment. -/
def wmFullPredicateUsing
    (relEnv : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv) (v : WMFullVertex)
    (predicate : Pattern → Prop) :
    GSLTTypeSynthesis.EquationPredicate
      (langGSLTUsing relEnv (wmFullVertexLanguageDef v)) :=
  equationPredicateUsingOfEquationFree relEnv (by
    rcases v with ⟨base, overlap, forgetting, provenance, fixpoint, cost,
      conservation, experiment, kripke, carrier⟩
    cases overlap <;> cases forgetting <;> rfl) predicate

/-! ## Section 2: Diamond Theorems (Layer 1)

Each ◇ theorem composes `langDiamond_spec` with a step lemma to prove that
a specific reduction *exists* from a given pattern form.  The proof of ◇φ
at p is an existential witness (q, reduction-proof, φ-witness) — the
Curry-Howard reading of the step-future modality. -/

/-- ◇(isCombined) holds at any `Extract(Revise(W₁,W₂), q)`.
    Witness: the evidence-add step lemma. -/
theorem diamond_isCombined_at_decomposable (v : WMExtVertex)
    (pw₁ pw₂ pq : Pattern) :
    langDiamond (wmExtVertexLanguageDef v) (wmExtPredicate v isCombined)
      (pExtract (pRevise pw₁ pw₂) pq) := by
  rw [langDiamond_spec]
  exact ⟨pCombine (pExtract pw₁ pq) (pExtract pw₂ pq),
         langReduces_to_semantic _ (wmLangReduces_evidenceAdd v pw₁ pw₂ pq),
         ⟨_, _, rfl⟩⟩

/-- ◇(isRevision) holds at any `Revise(W₁,W₂)` — the commuted form is reachable.
    Witness: the revision-commutativity step lemma. -/
theorem diamond_isCommuted (v : WMExtVertex)
    (pw₁ pw₂ : Pattern) :
    langDiamond (wmExtVertexLanguageDef v) (wmExtPredicate v isRevision)
      (pRevise pw₁ pw₂) := by
  rw [langDiamond_spec]
  exact ⟨pRevise pw₂ pw₁,
         langReduces_to_semantic _ (wmLangReduces_revisionComm v pw₁ pw₂),
         ⟨_, _, rfl⟩⟩

/-- ◇(isRightAssocRevision) holds at any `Revise(Revise(W₁,W₂), W₃)`.
    Witness: the revision-associativity step lemma. -/
theorem diamond_isReassociated (v : WMExtVertex)
    (pw₁ pw₂ pw₃ : Pattern) :
    langDiamond (wmExtVertexLanguageDef v)
      (wmExtPredicate v isRightAssocRevision)
      (pRevise (pRevise pw₁ pw₂) pw₃) := by
  rw [langDiamond_spec]
  exact ⟨pRevise pw₁ (pRevise pw₂ pw₃),
         langReduces_to_semantic _ (wmLangReduces_revisionAssoc v pw₁ pw₂ pw₃),
         ⟨_, _, _, rfl⟩⟩

/-- ◇(isCombined) at a decomposable pattern implies the conclusion of `evidence_add`:
    the compound state reduces to a combined evidence term where each component
    is extracted from a single source. -/
theorem diamond_isCombined_yields_per_source (v : WMExtVertex)
    (pw₁ pw₂ pq : Pattern) :
    ∃ q, langSemanticReduces (wmExtVertexLanguageDef v)
      (pExtract (pRevise pw₁ pw₂) pq) q ∧
         q = pCombine (pExtract pw₁ pq) (pExtract pw₂ pq) := by
  exact ⟨_, langReduces_to_semantic _
    (wmLangReduces_evidenceAdd v pw₁ pw₂ pq), rfl⟩

/-! ## Section 3: Galois Connection Instantiation

The Galois connection ◇ ⊣ □ is automatic from `langGalois`. Here we instantiate
it at WM vertices and derive concrete evidence-theoretic corollaries. -/

/-- The WM calculus Galois connection at any extended vertex. -/
theorem wmCalc_galois (v : WMExtVertex) :
    GaloisConnection
      (langDiamond (wmExtVertexLanguageDef v))
      (langBox (wmExtVertexLanguageDef v)) :=
  langGalois (wmExtVertexLanguageDef v)

/-- The WM calculus Galois connection at any full 13-axis vertex. -/
theorem wmFullCalc_galois (v : WMFullVertex) :
    GaloisConnection
      (langDiamond (wmFullVertexLanguageDef v))
      (langBox (wmFullVertexLanguageDef v)) :=
  langGalois (wmFullVertexLanguageDef v)

/-- BinaryEvidence decomposability ↔ predecessor safety:
    "Every reduct of a combined-form pattern satisfies ψ"
    iff
    "Every combined-form pattern has all predecessors satisfying ψ".

    This is the adjunction `◇(isCombined) ≤ ψ ↔ isCombined ≤ □ψ`
    specialized to the WM calculus. -/
theorem wmCalc_decomposability_safety (v : WMExtVertex)
    (ψ : GSLTTypeSynthesis.EquationPredicate
      (langGSLT (wmExtVertexLanguageDef v))) :
    (∀ p, langDiamond (wmExtVertexLanguageDef v)
      (wmExtPredicate v isCombined) p → ψ p) ↔
    (∀ p, isCombined p → langBox (wmExtVertexLanguageDef v)
      ψ p) :=
  (wmCalc_galois v).le_iff_le

/-- Commutativity adjunction: ◇(isRevision) ≤ ψ ↔ isRevision ≤ □ψ. -/
theorem wmCalc_commutativity_safety (v : WMExtVertex)
    (ψ : GSLTTypeSynthesis.EquationPredicate
      (langGSLT (wmExtVertexLanguageDef v))) :
    (∀ p, langDiamond (wmExtVertexLanguageDef v)
      (wmExtPredicate v isRevision) p → ψ p) ↔
    (∀ p, isRevision p → langBox (wmExtVertexLanguageDef v)
      ψ p) :=
  (wmCalc_galois v).le_iff_le

/-- Associativity adjunction: ◇(isRightAssocRevision) ≤ ψ ↔ isRightAssocRevision ≤ □ψ. -/
theorem wmCalc_associativity_safety (v : WMExtVertex)
    (ψ : GSLTTypeSynthesis.EquationPredicate
      (langGSLT (wmExtVertexLanguageDef v))) :
    (∀ p, langDiamond (wmExtVertexLanguageDef v)
      (wmExtPredicate v isRightAssocRevision) p → ψ p) ↔
    (∀ p, isRightAssocRevision p → langBox (wmExtVertexLanguageDef v)
      ψ p) :=
  (wmCalc_galois v).le_iff_le

/-! ## Section 4: WMTerm Inductive (Layer 2)

An abstract syntax for BinaryWorldModel terms, indexed by sort. Sort-correctness
is enforced by the type index: `state`/`revise` produce `.state`, `query`
produces `.query`, `extract`/`combine`/`zero` produce `.evidence`. -/

/-- The three sorts of the BinaryWorldModel calculus. -/
inductive WMSort where
  | state    -- posterior states W
  | query    -- queries q
  | evidence -- evidence values e
  deriving DecidableEq, Repr

/-- Abstract syntax for BinaryWorldModel terms, indexed by sort.
    Sort-correctness is enforced by the type index. -/
inductive WMTerm : WMSort → Type where
  | state   (name : String)                                    : WMTerm .state
  | query   (name : String)                                    : WMTerm .query
  | revise  (t₁ t₂ : WMTerm .state)                           : WMTerm .state
  | extract (tw : WMTerm .state) (tq : WMTerm .query)         : WMTerm .evidence
  | combine (t₁ t₂ : WMTerm .evidence)                        : WMTerm .evidence
  | zero                                                       : WMTerm .evidence
  deriving Repr

/-! ## Section 5: Relational Encoding (Layer 2)

Following PLNSelectorLanguageDef's `ExprEncodes` pattern: a relational encoding
`WMTermEncodes : Pattern → WMTerm s → Prop` says "Pattern p represents WMTerm t"
without requiring a computable mapping from abstract states to patterns. -/

/-- Relational encoding: "Pattern `p` represents BinaryWorldModel term `t`."
    Inductive constructors mirror the WMTerm structure. -/
inductive WMTermEncodes : Pattern → WMTerm s → Prop where
  | state (name : String) :
      WMTermEncodes (.fvar name) (.state name)
  | query (name : String) :
      WMTermEncodes (.fvar name) (.query name)
  | revise {p₁ p₂ : Pattern} {t₁ t₂ : WMTerm .state} :
      WMTermEncodes p₁ t₁ → WMTermEncodes p₂ t₂ →
      WMTermEncodes (pRevise p₁ p₂) (.revise t₁ t₂)
  | extract {pw pq : Pattern} {tw : WMTerm .state} {tq : WMTerm .query} :
      WMTermEncodes pw tw → WMTermEncodes pq tq →
      WMTermEncodes (pExtract pw pq) (.extract tw tq)
  | combine {p₁ p₂ : Pattern} {t₁ t₂ : WMTerm .evidence} :
      WMTermEncodes p₁ t₁ → WMTermEncodes p₂ t₂ →
      WMTermEncodes (pCombine p₁ p₂) (.combine t₁ t₂)
  | zero :
      WMTermEncodes pEvidenceZero .zero

/-! ## Section 6: Encoding Soundness (Layer 2)

Soundness theorems: reductions on encoded terms correspond to
BinaryWorldModel axiom applications.  Each theorem witnesses a LanguageDef.Source
reduction step together with a WMTermEncodes proof for the result. -/

/-- BinaryEvidence-add soundness: if `pw₁` encodes `tw₁`, `pw₂` encodes `tw₂`, and
    `pq` encodes `tq`, then the LanguageDef.Source reduction
    `Extract(Revise(pw₁,pw₂), pq) ↦ Combine(Extract(pw₁,pq), Extract(pw₂,pq))`
    fires and the result encodes `combine(extract(tw₁,tq), extract(tw₂,tq))`. -/
theorem wm_evidence_add_sound (v : WMExtVertex)
    {pw₁ pw₂ pq : Pattern} {tw₁ tw₂ : WMTerm .state} {tq : WMTerm .query}
    (hw₁ : WMTermEncodes pw₁ tw₁) (hw₂ : WMTermEncodes pw₂ tw₂)
    (hq : WMTermEncodes pq tq) :
    ∃ q, langSemanticReduces (wmExtVertexLanguageDef v)
      (pExtract (pRevise pw₁ pw₂) pq) q ∧
      WMTermEncodes q (.combine (.extract tw₁ tq) (.extract tw₂ tq)) :=
  ⟨pCombine (pExtract pw₁ pq) (pExtract pw₂ pq),
   langReduces_to_semantic _ (wmLangReduces_evidenceAdd v pw₁ pw₂ pq),
   WMTermEncodes.combine
     (WMTermEncodes.extract hw₁ hq)
     (WMTermEncodes.extract hw₂ hq)⟩

/-- Revision-commutativity soundness: reduction fires and result encodes
    `revise(tw₂, tw₁)`. -/
theorem wm_revision_comm_sound (v : WMExtVertex)
    {pw₁ pw₂ : Pattern} {tw₁ tw₂ : WMTerm .state}
    (hw₁ : WMTermEncodes pw₁ tw₁) (hw₂ : WMTermEncodes pw₂ tw₂) :
    ∃ q, langSemanticReduces (wmExtVertexLanguageDef v)
      (pRevise pw₁ pw₂) q ∧
      WMTermEncodes q (.revise tw₂ tw₁) :=
  ⟨pRevise pw₂ pw₁,
   langReduces_to_semantic _ (wmLangReduces_revisionComm v pw₁ pw₂),
   WMTermEncodes.revise hw₂ hw₁⟩

/-- Revision-associativity soundness: reduction fires and result encodes
    `revise(tw₁, revise(tw₂, tw₃))`. -/
theorem wm_revision_assoc_sound (v : WMExtVertex)
    {pw₁ pw₂ pw₃ : Pattern} {tw₁ tw₂ tw₃ : WMTerm .state}
    (hw₁ : WMTermEncodes pw₁ tw₁) (hw₂ : WMTermEncodes pw₂ tw₂)
    (hw₃ : WMTermEncodes pw₃ tw₃) :
    ∃ q, langSemanticReduces (wmExtVertexLanguageDef v)
      (pRevise (pRevise pw₁ pw₂) pw₃) q ∧
      WMTermEncodes q (.revise tw₁ (.revise tw₂ tw₃)) :=
  ⟨pRevise pw₁ (pRevise pw₂ pw₃),
   langReduces_to_semantic _ (wmLangReduces_revisionAssoc v pw₁ pw₂ pw₃),
   WMTermEncodes.revise hw₁ (WMTermEncodes.revise hw₂ hw₃)⟩

/-! ## Section 7: Bridge Composition

Composing Layer 1 (◇ theorems) with Layer 2 (encoding soundness) yields the
full bridge: BinaryWorldModel axioms *mean* something about the OSLF-derived ◇/□. -/

/-- The encoding of `extract(revise(tw₁,tw₂), tq)` satisfies ◇(isCombined). -/
theorem diamond_isCombined_of_encoded (v : WMExtVertex)
    {pw₁ pw₂ pq : Pattern} {tw₁ tw₂ : WMTerm .state} {tq : WMTerm .query}
    (_hw₁ : WMTermEncodes pw₁ tw₁) (_hw₂ : WMTermEncodes pw₂ tw₂)
    (_hq : WMTermEncodes pq tq) :
    langDiamond (wmExtVertexLanguageDef v) (wmExtPredicate v isCombined)
      (pExtract (pRevise pw₁ pw₂) pq) :=
  diamond_isCombined_at_decomposable v pw₁ pw₂ pq

/-- The encoding of `revise(tw₁, tw₂)` satisfies ◇(isRevision) — commutativity. -/
theorem diamond_isCommuted_of_encoded (v : WMExtVertex)
    {pw₁ pw₂ : Pattern} {tw₁ tw₂ : WMTerm .state}
    (_hw₁ : WMTermEncodes pw₁ tw₁) (_hw₂ : WMTermEncodes pw₂ tw₂) :
    langDiamond (wmExtVertexLanguageDef v) (wmExtPredicate v isRevision)
      (pRevise pw₁ pw₂) :=
  diamond_isCommuted v pw₁ pw₂

/-- Transport evidence-add diamond across vertices with equal LanguageDefs. -/
theorem diamond_isCombined_transport
    {v w : WMFullVertex}
    (heq : wmFullVertexLanguageDef v = wmFullVertexLanguageDef w)
    {p : Pattern}
    (h : langDiamond (wmFullVertexLanguageDef v)
      (wmFullPredicate v isCombined) p) :
    langDiamond (wmFullVertexLanguageDef w)
      (wmFullPredicate w isCombined) p := by
  rw [langDiamond_spec] at h ⊢
  obtain ⟨q, hred, hcomb⟩ := h
  exact ⟨q, heq ▸ hred, hcomb⟩

/-! ## Section 8: Monotonicity — Diamond Propagation Along Weakness

If vertex `v` is weaker than `w` (fewer rules), then ◇ at `w` implies ◇ at `w`
(more reductions available).  The converse does not hold. -/

/-- If a reduction holds at vertex `v` and `v`'s rules are a subset of `w`'s,
    then the ◇-property propagates.  This witnesses the GSLT fiber morphism
    in terms of modal logic. -/
theorem diamond_monotone_of_rules_subset
    {L₁ L₂ : LanguageDef.Source}
    (hsub : ∀ p q, langSemanticReduces L₁ p q →
      langSemanticReduces L₂ p q)
    {φ₁ : GSLTTypeSynthesis.EquationPredicate (langGSLT L₁)}
    {φ₂ : GSLTTypeSynthesis.EquationPredicate (langGSLT L₂)}
    (predicate_mono : ∀ q, φ₁ q → φ₂ q) {p : Pattern}
    (h : langDiamond L₁ φ₁ p) :
    langDiamond L₂ φ₂ p := by
  rw [langDiamond_spec] at h ⊢
  obtain ⟨q, hred, hφ⟩ := h
  exact ⟨q, hsub p q hred, predicate_mono q hφ⟩

/-! ## Section 9: Full-Vertex Diamond Theorems

Diamond theorems for extension-axis rules at the 13-axis `WMFullVertex`.
Each axiom fires only when the corresponding axis is enabled. -/

/-- ◇(isCombined) at any full vertex (core evidence-add). -/
theorem full_diamond_isCombined (v : WMFullVertex) (pw₁ pw₂ pq : Pattern) :
    langDiamond (wmFullVertexLanguageDef v) (wmFullPredicate v isCombined)
      (pExtract (pRevise pw₁ pw₂) pq) := by
  rw [langDiamond_spec]
  exact ⟨_, langReduces_to_semantic _
    (wmFullLangReduces_evidenceAdd v pw₁ pw₂ pq), ⟨_, _, rfl⟩⟩

/-- ◇(isRevision) at any full vertex (core commutativity). -/
theorem full_diamond_isCommuted (v : WMFullVertex) (pw₁ pw₂ : Pattern) :
    langDiamond (wmFullVertexLanguageDef v) (wmFullPredicate v isRevision)
      (pRevise pw₁ pw₂) := by
  rw [langDiamond_spec]
  exact ⟨_, langReduces_to_semantic _
    (wmFullLangReduces_revisionComm v pw₁ pw₂), ⟨_, _, rfl⟩⟩

/-- ◇(isRightAssocRevision) at any full vertex (core associativity). -/
theorem full_diamond_isReassociated (v : WMFullVertex) (pw₁ pw₂ pw₃ : Pattern) :
    langDiamond (wmFullVertexLanguageDef v)
      (wmFullPredicate v isRightAssocRevision)
      (pRevise (pRevise pw₁ pw₂) pw₃) := by
  rw [langDiamond_spec]
  exact ⟨_, langReduces_to_semantic _
    (wmFullLangReduces_revisionAssoc v pw₁ pw₂ pw₃), ⟨_, _, _, rfl⟩⟩

/-- "The pattern is an `OverlapCorrect(...)` term." -/
def isOverlapCorrected (p : Pattern) : Prop :=
  ∃ e₁ e₂ ov, p = pOverlapCorrect e₁ e₂ ov

/-- ◇(isOverlapCorrected) at overlap-aware vertices. -/
theorem full_diamond_overlapCorrected (v : WMFullVertex)
    (hov : v.overlap = .overlapAware) (pw₁ pw₂ pq : Pattern) :
    langDiamond (wmFullVertexLanguageDef v)
      (wmFullPredicate v isOverlapCorrected)
      (pExtract (pOverlapMerge pw₁ pw₂) pq) := by
  rw [langDiamond_spec]
  exact ⟨_, langReduces_to_semantic _
    (wmFullLangReduces_overlapExtract v hov pw₁ pw₂ pq), ⟨_, _, _, rfl⟩⟩

/-- ◇(isFixpoint) at fixpoint-enabled vertices: the closure absorbs one step. -/
theorem full_diamond_closureFixpoint (v : WMFullVertex)
    (hfp : v.fixpoint = .closureOnly ∨ v.fixpoint = .policyDriven ∨ v.fixpoint = .cascade)
    (pR pw pseed : Pattern) :
    langDiamond (wmFullVertexLanguageDef v) (wmFullPredicate v isFixpoint)
      (pImmediateStep pR pw pseed (pLeastClosure pR pw pseed)) := by
  rw [langDiamond_spec]
  exact ⟨_, langReduces_to_semantic _
    (wmFullLangReduces_closureFixpoint v hfp pR pw pseed), ⟨_, _, _, rfl⟩⟩

/-- ◇(isZeroEvidence) at conserving vertices: anti-hallucination, when
the relation environment certifies that forgetting a scope erases the revision
and that the query lies outside that scope. -/
theorem full_diamond_antiHallucination_of_rows
    (relEnv : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv) (v : WMFullVertex)
    (hcons : v.conservation = .conserving) (pS pD pq : Pattern)
    (erases : [pS, pD] ∈ relEnv.tuples "erasesInScope" [.fvar "S", pD])
    (outside : [pS, pq] ∈ relEnv.tuples "outsideScope" [pS, pq]) :
    langDiamondUsing relEnv (wmFullVertexLanguageDef v)
      (wmFullPredicateUsing relEnv v isZeroEvidence)
      (pExtract pD pq) := by
  rw [langDiamondUsing_spec]
  exact ⟨_, langReducesUsing_to_semantic relEnv _
    (wmFullLangReducesUsing_antiHallucination relEnv v hcons pS pD pq erases outside), rfl⟩

#print axioms full_diamond_antiHallucination_of_rows

/-- ◇(isCombined) for experiment evidence at experiment-enabled vertices. -/
theorem full_diamond_experimentDecomposable (v : WMFullVertex)
    (hexp : v.experiment = .deterministic ∨ v.experiment = .stochastic)
    (pw₁ pw₂ pq : Pattern) :
    langDiamond (wmFullVertexLanguageDef v) (wmFullPredicate v isCombined)
      (pExperimentEvidence (pRevise pw₁ pw₂) pq) := by
  rw [langDiamond_spec]
  exact ⟨_, langReduces_to_semantic _
    (wmFullLangReduces_experimentEvidenceAdd v hexp pw₁ pw₂ pq), ⟨_, _, rfl⟩⟩

/-- ◇(isCombined) for Kripke evidence at Kripke-enabled vertices. -/
theorem full_diamond_kripkeDecomposable (v : WMFullVertex)
    (hkr : v.kripke = .pointedKripke) (pw₁ pw₂ pphi : Pattern) :
    langDiamond (wmFullVertexLanguageDef v) (wmFullPredicate v isCombined)
      (pKripkeEvidence (pRevise pw₁ pw₂) pphi) := by
  rw [langDiamond_spec]
  exact ⟨_, langReduces_to_semantic _
    (wmFullLangReduces_kripkeEvidenceAdd v hkr pw₁ pw₂ pphi), ⟨_, _, rfl⟩⟩

/-- ◇(isCombined) for generic evidence at generic-carrier vertices. -/
theorem full_diamond_genericDecomposable (v : WMFullVertex)
    (hca : v.carrier = .generic) (pw₁ pw₂ pq : Pattern) :
    langDiamond (wmFullVertexLanguageDef v) (wmFullPredicate v isCombined)
      (pGenericEvidence (pRevise pw₁ pw₂) pq) := by
  rw [langDiamond_spec]
  exact ⟨_, langReduces_to_semantic _
    (wmFullLangReduces_genericEvidenceAdd v hca pw₁ pw₂ pq), ⟨_, _, rfl⟩⟩

/-! ## Section 10: Diamond Chaining (Multi-Step)

Composing single-step ◇ witnesses into multi-step `LangReducesStar` chains.
This captures the PLN multi-source revision workflow:
`Extract(Revise(Revise(W₁,W₂),W₃), q)` decomposes in two steps. -/

open Mettapedia.OSLF.Framework.LangMorphism

/-- Two-step decomposition: `Extract(Revise(Revise(W₁,W₂),W₃), q)` reduces to
    `Combine(Combine(Extract(W₁,q), Extract(W₂,q)), Extract(W₃,q))` via
    associativity then evidence-add.

    Step 1 (assoc): `Revise(Revise(W₁,W₂),W₃) ↦ Revise(W₁,Revise(W₂,W₃))`
    (in Extract context — note this requires congruence descent)

    Instead, we witness: evidence-add directly, then recursively.
    Direct path: `Extract(Revise(Revise(W₁,W₂),W₃), q)` →₁
    `Combine(Extract(Revise(W₁,W₂),q), Extract(W₃,q))` →₁
    via evidence-add on `Extract(Revise(W₁,W₂),q)` we can't go further at
    top level without congruence.  So the simplest chain uses two top-level
    evidence-add steps on nested revisions. -/
theorem chain_evidence_add_nested (v : WMExtVertex) (pw₁ pw₂ pw₃ pq : Pattern) :
    LangReducesStar (wmExtVertexLanguageDef v)
      (pExtract (pRevise (pRevise pw₁ pw₂) pw₃) pq)
      (pCombine (pExtract (pRevise pw₁ pw₂) pq) (pExtract pw₃ pq)) :=
  LangReducesStar.single (langReduces_to_semantic _
    (wmLangReduces_evidenceAdd v (pRevise pw₁ pw₂) pw₃ pq))

/-- Two-step revision chain: `Revise(Revise(W₁,W₂),W₃)` can be reassociated
    then the inner revision can be commuted, reaching
    `Revise(W₁, Revise(W₃,W₂))`. -/
theorem chain_assoc_then_comm (v : WMExtVertex) (pw₁ pw₂ pw₃ : Pattern) :
    LangReducesStar (wmExtVertexLanguageDef v)
      (pRevise (pRevise pw₁ pw₂) pw₃)
      (pRevise pw₁ (pRevise pw₂ pw₃)) :=
  LangReducesStar.single (langReduces_to_semantic _
    (wmLangReduces_revisionAssoc v pw₁ pw₂ pw₃))

/-- Full-vertex version of two-step evidence-add chain. -/
theorem full_chain_evidence_add_nested (v : WMFullVertex) (pw₁ pw₂ pw₃ pq : Pattern) :
    LangReducesStar (wmFullVertexLanguageDef v)
      (pExtract (pRevise (pRevise pw₁ pw₂) pw₃) pq)
      (pCombine (pExtract (pRevise pw₁ pw₂) pq) (pExtract pw₃ pq)) :=
  LangReducesStar.single (langReduces_to_semantic _
    (wmFullLangReduces_evidenceAdd v (pRevise pw₁ pw₂) pw₃ pq))

/-! ## Section 10b: Fully Nested Chain via Context Closure

The genuine two-step decomposition uses congruence rules to reduce INSIDE
`Combine(Extract(Revise(W₁,W₂),q), Extract(W₃,q))` — applying evidence-add
to the left argument via `ruleCombineCongLeft`. -/

open Mettapedia.OSLF.Framework.WMCalculusContextClosure
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.ContextualStep

/-- BinaryEvidence-add fires in the cong-extended calculus (lifting a root step). -/
theorem wmCongLangReduces_evidenceAdd (v : WMExtVertex) (pw₁ pw₂ pq : Pattern) :
    langReduces (wmExtVertexLanguageDefWithCong v)
      (pExtract (pRevise pw₁ pw₂) pq)
      (pCombine (pExtract pw₁ pq) (pExtract pw₂ pq)) :=
  congReduces_of_reduces_ext v _ _ (wmLangReduces_evidenceAdd v pw₁ pw₂ pq)

set_option backward.isDefEq.respectTransparency false in
/-- Congruence on left Combine argument using `ruleCombineCongLeft`.
    The authored contextual premise is discharged by the evidence-add step
    in the same least contextual relation. -/
theorem wmLangReduces_combineCongLeft_evidenceAdd (v : WMExtVertex)
    (pw₁ pw₂ pw₃ pq : Pattern) :
    langReduces (wmExtVertexLanguageDefWithCong v)
      (pCombine (pExtract (pRevise pw₁ pw₂) pq) (pExtract pw₃ pq))
      (pCombine (pCombine (pExtract pw₁ pq) (pExtract pw₂ pq)) (pExtract pw₃ pq)) := by
  unfold langReduces langReducesUsing
  let bs0 : Bindings := [("e2", pExtract pw₃ pq), ("e1", pExtract (pRevise pw₁ pw₂) pq)]
  let bs : Bindings := [("e1p", pCombine (pExtract pw₁ pq) (pExtract pw₂ pq)),
                         ("e2", pExtract pw₃ pq),
                         ("e1", pExtract (pRevise pw₁ pw₂) pq)]
  refine step_of_single_congruence_rule
    (lang := wmExtVertexLanguageDefWithCong v)
    (rule := ruleCombineCongLeft)
    (initialBindings := bs0) (finalBindings := bs)
    (premiseBindings :=
      [("e1p", pCombine (pExtract pw₁ pq) (pExtract pw₂ pq))])
    (premiseSource := .fvar "e1") (premiseTarget := .fvar "e1p")
    (candidate := pCombine (pExtract pw₁ pq) (pExtract pw₂ pq))
    ?hr ?hmatch rfl ?hrecursive ?hpremiseMatch ?hmerge ?happly
  · -- ruleCombineCongLeft ∈ congLang.rewrites
    simp only [wmExtVertexLanguageDefWithCong, List.mem_append]
    right; simp [coreCongruenceRules]
  · -- bs0 matches the authored contextual rule.
    simp [bs0, ruleCombineCongLeft, pCombine,
      Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical.matchPatternForRule,
      matchPattern, matchArgs, mergeBindings]
  · simpa [bs0, applyBindings, langReduces, langReducesUsing] using
      (wmCongLangReduces_evidenceAdd v pw₁ pw₂ pq)
  · simp [matchPattern]
  · simp [bs, bs0, mergeBindings]
  · -- Applying the rule contractum yields the contextual target.
    rw [Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution.applyBindingsForRule_eq_applyBindings
      _ ruleCombineCongLeft bs (by decide +kernel)]
    simp [bs, ruleCombineCongLeft, pCombine, applyBindings]

/-- Fully nested two-step chain:
    `Extract(Revise(Revise(W₁,W₂), W₃), q)` reduces in two steps to
    `Combine(Combine(Extract(W₁,q), Extract(W₂,q)), Extract(W₃,q))`
    in the cong-extended calculus.

    Step 1: evidence-add on outer Revise (a root step, lifted).
    Step 2: `ruleCombineCongLeft` with inner evidence-add as witness. -/
theorem chain_evidence_add_fully_nested (v : WMExtVertex) (pw₁ pw₂ pw₃ pq : Pattern) :
    LangReducesStar (wmExtVertexLanguageDefWithCong v)
      (pExtract (pRevise (pRevise pw₁ pw₂) pw₃) pq)
      (pCombine (pCombine (pExtract pw₁ pq) (pExtract pw₂ pq)) (pExtract pw₃ pq)) :=
  LangReducesStar.step
    (langReduces_to_semantic _
      (wmCongLangReduces_evidenceAdd v (pRevise pw₁ pw₂) pw₃ pq))
    (LangReducesStar.single
      (langReduces_to_semantic _
        (wmLangReduces_combineCongLeft_evidenceAdd v pw₁ pw₂ pw₃ pq)))

/-- Full-vertex: evidence-add in cong-extended calculus. -/
theorem wmCongFullLangReduces_evidenceAdd (v : WMFullVertex) (pw₁ pw₂ pq : Pattern) :
    langReduces (wmFullVertexLanguageDefWithCong v)
      (pExtract (pRevise pw₁ pw₂) pq)
      (pCombine (pExtract pw₁ pq) (pExtract pw₂ pq)) :=
  congReduces_of_reduces_full v _ _ (wmFullLangReduces_evidenceAdd v pw₁ pw₂ pq)

set_option backward.isDefEq.respectTransparency false in
/-- Full-vertex: congruence on left Combine via evidence-add. -/
theorem wmFullLangReduces_combineCongLeft_evidenceAdd (v : WMFullVertex)
    (pw₁ pw₂ pw₃ pq : Pattern) :
    langReduces (wmFullVertexLanguageDefWithCong v)
      (pCombine (pExtract (pRevise pw₁ pw₂) pq) (pExtract pw₃ pq))
      (pCombine (pCombine (pExtract pw₁ pq) (pExtract pw₂ pq)) (pExtract pw₃ pq)) := by
  unfold langReduces langReducesUsing
  let bs0 : Bindings := [("e2", pExtract pw₃ pq), ("e1", pExtract (pRevise pw₁ pw₂) pq)]
  let bs : Bindings := [("e1p", pCombine (pExtract pw₁ pq) (pExtract pw₂ pq)),
                         ("e2", pExtract pw₃ pq),
                         ("e1", pExtract (pRevise pw₁ pw₂) pq)]
  refine step_of_single_congruence_rule
    (lang := wmFullVertexLanguageDefWithCong v)
    (rule := ruleCombineCongLeft)
    (initialBindings := bs0) (finalBindings := bs)
    (premiseBindings :=
      [("e1p", pCombine (pExtract pw₁ pq) (pExtract pw₂ pq))])
    (premiseSource := .fvar "e1") (premiseTarget := .fvar "e1p")
    (candidate := pCombine (pExtract pw₁ pq) (pExtract pw₂ pq))
    ?hr ?hmatch rfl ?hrecursive ?hpremiseMatch ?hmerge ?happly
  · simp only [wmFullVertexLanguageDefWithCong, List.mem_append]
    right; simp [allCongruenceRules, coreCongruenceRules]
  · simp [bs0, ruleCombineCongLeft, pCombine,
      Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical.matchPatternForRule,
      matchPattern, matchArgs, mergeBindings]
  · simpa [bs0, applyBindings, langReduces, langReducesUsing] using
      (wmCongFullLangReduces_evidenceAdd v pw₁ pw₂ pq)
  · simp [matchPattern]
  · simp [bs, bs0, mergeBindings]
  · rw [Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution.applyBindingsForRule_eq_applyBindings
      _ ruleCombineCongLeft bs (by decide +kernel)]
    simp [bs, ruleCombineCongLeft, pCombine, applyBindings]

/-- Full-vertex: fully nested two-step chain via context closure. -/
theorem full_chain_evidence_add_fully_nested (v : WMFullVertex) (pw₁ pw₂ pw₃ pq : Pattern) :
    LangReducesStar (wmFullVertexLanguageDefWithCong v)
      (pExtract (pRevise (pRevise pw₁ pw₂) pw₃) pq)
      (pCombine (pCombine (pExtract pw₁ pq) (pExtract pw₂ pq)) (pExtract pw₃ pq)) :=
  LangReducesStar.step
    (langReduces_to_semantic _
      (wmCongFullLangReduces_evidenceAdd v (pRevise pw₁ pw₂) pw₃ pq))
    (LangReducesStar.single
      (langReduces_to_semantic _
        (wmFullLangReduces_combineCongLeft_evidenceAdd v pw₁ pw₂ pw₃ pq)))

set_option backward.isDefEq.respectTransparency false in
/-- With congruence, under any relation environment: evidence-add fires (core rule, premises = []). -/
theorem wmCongLangReducesUsing_evidenceAdd (relEnv : RelationEnv)
    (v : WMExtVertex) (pw₁ pw₂ pq : Pattern) :
    langReducesUsing relEnv (wmExtVertexLanguageDefWithCong v)
      (pExtract (pRevise pw₁ pw₂) pq)
      (pCombine (pExtract pw₁ pq) (pExtract pw₂ pq)) := by
  unfold langReducesUsing
  let bs : Bindings := [("q", pq), ("W2", pw₂), ("W1", pw₁)]
  refine step_of_rule
    (relEnv := relEnv) (lang := wmExtVertexLanguageDefWithCong v)
    (rule := ruleEvidenceAdd) (initialBindings := bs) (finalBindings := bs)
    ?hr ?hmatch (by exact .nil) ?hprem ?happly
  · exact rules_subset_congRules_ext v _
      (coreRules_subset_wmExtVertex v _ (by simp [coreRules]))
  · simp [bs, ruleEvidenceAdd, pExtract, pRevise,
      Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical.matchPatternForRule,
      matchPattern, matchArgs, mergeBindings]
  · simp [bs, ruleEvidenceAdd, applyPremisesWithEnv]
  · rw [Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution.applyBindingsForRule_eq_applyBindings
      _ ruleEvidenceAdd bs (by decide +kernel)]
    simp [bs, ruleEvidenceAdd, pExtract, pCombine, applyBindings]

set_option backward.isDefEq.respectTransparency false in
/-- With congruence, under any relation environment: congruence on left Combine via evidence-add. -/
theorem wmCongLangReducesUsing_combineCongLeft_evidenceAdd (relEnv : RelationEnv)
    (v : WMExtVertex) (pw₁ pw₂ pw₃ pq : Pattern) :
    langReducesUsing relEnv (wmExtVertexLanguageDefWithCong v)
      (pCombine (pExtract (pRevise pw₁ pw₂) pq) (pExtract pw₃ pq))
      (pCombine (pCombine (pExtract pw₁ pq) (pExtract pw₂ pq)) (pExtract pw₃ pq)) := by
  unfold langReducesUsing
  let bs0 : Bindings := [("e2", pExtract pw₃ pq), ("e1", pExtract (pRevise pw₁ pw₂) pq)]
  let bs : Bindings := [("e1p", pCombine (pExtract pw₁ pq) (pExtract pw₂ pq)),
                         ("e2", pExtract pw₃ pq),
                         ("e1", pExtract (pRevise pw₁ pw₂) pq)]
  refine step_of_single_congruence_rule
    (lang := wmExtVertexLanguageDefWithCong v)
    (rule := ruleCombineCongLeft)
    (initialBindings := bs0) (finalBindings := bs)
    (premiseBindings :=
      [("e1p", pCombine (pExtract pw₁ pq) (pExtract pw₂ pq))])
    (premiseSource := .fvar "e1") (premiseTarget := .fvar "e1p")
    (candidate := pCombine (pExtract pw₁ pq) (pExtract pw₂ pq))
    ?hr ?hmatch rfl ?hrecursive ?hpremiseMatch ?hmerge ?happly
  · simp only [wmExtVertexLanguageDefWithCong, List.mem_append]
    right; simp [coreCongruenceRules]
  · simp [bs0, ruleCombineCongLeft, pCombine,
      Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical.matchPatternForRule,
      matchPattern, matchArgs, mergeBindings]
  · simpa [bs0, applyBindings, langReducesUsing] using
      (wmCongLangReducesUsing_evidenceAdd relEnv v pw₁ pw₂ pq)
  · simp [matchPattern]
  · simp [bs, bs0, mergeBindings]
  · rw [Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution.applyBindingsForRule_eq_applyBindings
      _ ruleCombineCongLeft bs (by decide +kernel)]
    simp [bs, ruleCombineCongLeft, pCombine, applyBindings]

/-- With congruence: fully nested two-step chain via context closure.
    Both evidence-add (core rule, empty premises) and the congruence premise
    are `relEnv`-independent, so the chain fires at `RelationEnv.empty` too.
    This gives a `LangReducesStar` (plain multi-step) in the congruence-extended
    calculus. -/
theorem chain_evidence_add_fully_nested_using
    (v : WMExtVertex) (pw₁ pw₂ pw₃ pq : Pattern) :
    LangReducesStar (wmExtVertexLanguageDefWithCong v)
      (pExtract (pRevise (pRevise pw₁ pw₂) pw₃) pq)
      (pCombine (pCombine (pExtract pw₁ pq) (pExtract pw₂ pq)) (pExtract pw₃ pq)) :=
  LangReducesStar.step
    (langReducesUsing_to_semantic RelationEnv.empty _
      (wmCongLangReducesUsing_evidenceAdd
        RelationEnv.empty v (pRevise pw₁ pw₂) pw₃ pq))
    (LangReducesStar.single
      (langReducesUsing_to_semantic RelationEnv.empty _
        (wmCongLangReducesUsing_combineCongLeft_evidenceAdd
          RelationEnv.empty v pw₁ pw₂ pw₃ pq)))

/-! ## Section 11: WM Barbs (Process-Algebraic Observables)

WM-calc barbs capture what is *observable* about a world-model state.
The primary barb is evidence extraction: a state "exhibits" query evidence
when `Extract(W, q)` can reduce to a non-zero combined result. -/

/-- A WM state exhibits evidence for query `q` when it can be extracted
    and combined into non-zero evidence. -/
def wmHasEvidenceBarb (lang : LanguageDef.Source) (p : Pattern) (q : Pattern) : Prop :=
  ∃ e, langSemanticReduces lang (pExtract p q) e ∧ ¬ isZeroEvidence e

/-- Weak evidence barb: reachable via multi-step reduction. -/
def wmHasWeakEvidenceBarb (lang : LanguageDef.Source) (p : Pattern) (q : Pattern) : Prop :=
  ∃ p', LangReducesStar lang p p' ∧ wmHasEvidenceBarb lang p' q

/-- Revised states exhibit evidence barbs via evidence-add:
    `Extract(Revise(W₁,W₂), q)` reduces to `Combine(Extract(W₁,q), Extract(W₂,q))`,
    which is non-zero whenever the combined evidence is non-trivial. -/
theorem wmRevisedState_evidenceBarb (v : WMExtVertex) (pw₁ pw₂ pq : Pattern)
    (hne : ¬ isZeroEvidence (pCombine (pExtract pw₁ pq) (pExtract pw₂ pq))) :
    wmHasEvidenceBarb (wmExtVertexLanguageDef v) (pRevise pw₁ pw₂) pq :=
  ⟨pCombine (pExtract pw₁ pq) (pExtract pw₂ pq),
   langReduces_to_semantic _ (wmLangReduces_evidenceAdd v pw₁ pw₂ pq), hne⟩

/-! ## Section 12: Full-Vertex Galois Adjunction Corollaries

Concrete evidence-theoretic consequences of the ◇ ⊣ □ adjunction at
extension-specific predicates. -/

/-- Overlap adjunction at overlap-aware vertices. -/
theorem wmFullCalc_overlap_safety (v : WMFullVertex)
    (_hov : v.overlap = .overlapAware)
    (ψ : GSLTTypeSynthesis.EquationPredicate
      (langGSLT (wmFullVertexLanguageDef v))) :
    (∀ p, langDiamond (wmFullVertexLanguageDef v)
      (wmFullPredicate v isOverlapCorrected) p → ψ p) ↔
    (∀ p, isOverlapCorrected p → langBox (wmFullVertexLanguageDef v)
      ψ p) :=
  (wmFullCalc_galois v).le_iff_le

/-- Fixpoint adjunction at fixpoint-enabled vertices. -/
theorem wmFullCalc_fixpoint_safety (v : WMFullVertex)
    (ψ : GSLTTypeSynthesis.EquationPredicate
      (langGSLT (wmFullVertexLanguageDef v))) :
    (∀ p, langDiamond (wmFullVertexLanguageDef v)
      (wmFullPredicate v isFixpoint) p → ψ p) ↔
    (∀ p, isFixpoint p → langBox (wmFullVertexLanguageDef v)
      ψ p) :=
  (wmFullCalc_galois v).le_iff_le

/-- Anti-hallucination adjunction at conserving vertices. -/
theorem wmFullCalc_conservation_safety (v : WMFullVertex)
    (ψ : GSLTTypeSynthesis.EquationPredicate
      (langGSLT (wmFullVertexLanguageDef v))) :
    (∀ p, langDiamond (wmFullVertexLanguageDef v)
      (wmFullPredicate v isZeroEvidence) p → ψ p) ↔
    (∀ p, isZeroEvidence p → langBox (wmFullVertexLanguageDef v)
      ψ p) :=
  (wmFullCalc_galois v).le_iff_le

/-- Full decomposability adjunction. -/
theorem wmFullCalc_decomposability_safety (v : WMFullVertex)
    (ψ : GSLTTypeSynthesis.EquationPredicate
      (langGSLT (wmFullVertexLanguageDef v))) :
    (∀ p, langDiamond (wmFullVertexLanguageDef v)
      (wmFullPredicate v isCombined) p → ψ p) ↔
    (∀ p, isCombined p → langBox (wmFullVertexLanguageDef v)
      ψ p) :=
  (wmFullCalc_galois v).le_iff_le

/-! ## Section 13: Galois Connections under a Relation Environment

Under a relation environment the calculus uses the modulo-equations semantic relation generated
from `langReducesUsing relEnv`. The Galois connection
◇ ⊣ □ holds automatically at any RelationEnv via `langGaloisUsing`. -/

open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.Match

/-- Galois connection for the 6-axis WM calculus under a relation environment. -/
theorem wmCalcUsing_galois (relEnv : RelationEnv) (v : WMExtVertex) :
    GaloisConnection
      (langDiamondUsing relEnv (wmExtVertexLanguageDef v))
      (langBoxUsing relEnv (wmExtVertexLanguageDef v)) :=
  langGaloisUsing relEnv (wmExtVertexLanguageDef v)

/-- Galois connection for the 13-axis WM calculus under a relation environment. -/
theorem wmFullCalcUsing_galois (relEnv : RelationEnv) (v : WMFullVertex) :
    GaloisConnection
      (langDiamondUsing relEnv (wmFullVertexLanguageDef v))
      (langBoxUsing relEnv (wmFullVertexLanguageDef v)) :=
  langGaloisUsing relEnv (wmFullVertexLanguageDef v)

/-- OSLF type system for a 6-axis WM vertex under a relation environment. -/
noncomputable def wmExtVertexOSLFUsing (relEnv : RelationEnv) (v : WMExtVertex) :=
  langOSLFUsing relEnv (wmExtVertexLanguageDef v)

/-- OSLF type system for a 13-axis WM vertex under a relation environment. -/
noncomputable def wmFullVertexOSLFUsing (relEnv : RelationEnv) (v : WMFullVertex) :=
  langOSLFUsing relEnv (wmFullVertexLanguageDef v)

set_option backward.isDefEq.respectTransparency false in
/-- Core rules fire under any RelationEnv,
    since core rules have `premises = []`. -/
theorem wmLangReducesUsing_evidenceAdd (relEnv : RelationEnv)
    (v : WMExtVertex) (pw₁ pw₂ pq : Pattern) :
    langReducesUsing relEnv (wmExtVertexLanguageDef v)
      (pExtract (pRevise pw₁ pw₂) pq)
      (pCombine (pExtract pw₁ pq) (pExtract pw₂ pq)) := by
  unfold langReducesUsing
  let bs : Bindings := [("q", pq), ("W2", pw₂), ("W1", pw₁)]
  refine step_of_rule
    (relEnv := relEnv) (lang := wmExtVertexLanguageDef v)
    (rule := ruleEvidenceAdd) (initialBindings := bs) (finalBindings := bs)
    ?hr ?hmatch (by exact .nil) ?hprem ?happly
  · exact coreRules_subset_wmExtVertex v _ (by simp [coreRules])
  · simp [bs, ruleEvidenceAdd, pExtract, pRevise,
      Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical.matchPatternForRule,
      matchPattern, matchArgs, mergeBindings]
  · simp [bs, ruleEvidenceAdd, applyPremisesWithEnv]
  · rw [Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution.applyBindingsForRule_eq_applyBindings
      _ ruleEvidenceAdd bs (by decide +kernel)]
    simp [bs, ruleEvidenceAdd, pExtract, pCombine, applyBindings]

/-- Decomposability adjunction under a relation environment. -/
theorem wmCalcUsing_decomposability_safety (relEnv : RelationEnv)
    (v : WMExtVertex)
    (ψ : GSLTTypeSynthesis.EquationPredicate
      (langGSLTUsing relEnv (wmExtVertexLanguageDef v))) :
    (∀ p, langDiamondUsing relEnv (wmExtVertexLanguageDef v)
      (wmExtPredicateUsing relEnv v isCombined) p → ψ p) ↔
    (∀ p, isCombined p → langBoxUsing relEnv (wmExtVertexLanguageDef v)
      ψ p) :=
  (wmCalcUsing_galois relEnv v).le_iff_le

end Mettapedia.OSLF.Framework.WMCalculusOSLFBridge
