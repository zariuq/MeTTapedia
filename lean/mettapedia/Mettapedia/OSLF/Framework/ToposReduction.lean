module

public import Mettapedia.OSLF.Framework.TypeSynthesis
public import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Internal Presheaf Reduction Relation for OSLF

This module packages the modulo-equations operational relation as a
subobject in a presheaf category.

For any base category `C`, we use the constant presheaf on reduction pairs
`Pattern × Pattern`, and define a `Subfunctor` selecting exactly those pairs
that satisfy the OSLF one-step relation `langSemanticReducesUsing`.

This gives a concrete internal relation object in `Psh(C)`.  Primitive
executable steps embed into it; a general semantic edge decomposes into an
equation change, one executable primitive step, and another equation change.
-/


@[expose] public section

namespace Mettapedia.OSLF.Framework.ToposReduction

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.Framework.TypeSynthesis
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.GSLT.LanguageDef.EquationSemantics

universe u v

/-- A small bundled internal graph object in `Psh(C)`: vertices, edges,
source and target. -/
structure InternalReductionGraph (C : Type u) [CategoryTheory.Category.{v} C] where
  Vertex : CategoryTheory.Functor (Opposite C) (Type (max u v))
  Edge : CategoryTheory.Functor (Opposite C) (Type (max u v))
  source : Edge ⟶ Vertex
  target : Edge ⟶ Vertex

/-- Constant presheaf of patterns (vertex object). -/
def patternConstPresheaf (C : Type u) [CategoryTheory.Category.{v} C] :
    CategoryTheory.Functor (Opposite C) (Type (max u v)) where
  obj _ := ULift Pattern
  map _ := CategoryTheory.CategoryStruct.id _
  map_id := by intro _; rfl
  map_comp := by intro _ _ _ _ _; rfl

/-- Constant presheaf of reduction pairs `(p, q)` over a base category. -/
def pairConstPresheaf (C : Type u) [CategoryTheory.Category.{v} C] :
    CategoryTheory.Functor (Opposite C) (Type (max u v)) where
  obj _ := ULift (Prod Pattern Pattern)
  map _ := CategoryTheory.CategoryStruct.id _
  map_id := by intro _; rfl
  map_comp := by intro _ _ _ _ _; rfl

/-- Internal OSLF reduction relation: the subfunctor of the constant
pair-presheaf selecting exactly modulo-equations one-step reductions. -/
def reductionSubfunctorUsing (C : Type u) [CategoryTheory.Category.{v} C]
    (relEnv : RelationEnv) (lang : LanguageDef.Source) :
    CategoryTheory.Subfunctor (pairConstPresheaf (C := C)) where
  obj X := { pq : (pairConstPresheaf (C := C)).obj X |
    langSemanticReducesUsing relEnv lang pq.down.1 pq.down.2 }
  map := by
    intro X Y f pq hpq
    exact hpq

/-- Default internal reduction relation (`RelationEnv.empty`). -/
def reductionSubfunctor (C : Type u) [CategoryTheory.Category.{v} C] (lang : LanguageDef.Source) :
    CategoryTheory.Subfunctor (pairConstPresheaf (C := C)) :=
  reductionSubfunctorUsing (C := C) RelationEnv.empty lang

/-- Source map `E ⟶ V` for the internal reduction graph:
edge `(p, q)` maps to source vertex `p`. -/
def reductionSourceUsing (C : Type u) [CategoryTheory.Category.{v} C]
    (relEnv : RelationEnv) (lang : LanguageDef.Source) :
    (reductionSubfunctorUsing (C := C) relEnv lang).toFunctor ⟶
      patternConstPresheaf (C := C) where
  app X := TypeCat.ofHom
    (fun (e : (reductionSubfunctorUsing (C := C) relEnv lang).toFunctor.obj X) =>
      ULift.up e.1.down.1)
  naturality := by
    intro X Y f
    rfl

/-- Target map `E ⟶ V` for the internal reduction graph:
edge `(p, q)` maps to target vertex `q`. -/
def reductionTargetUsing (C : Type u) [CategoryTheory.Category.{v} C]
    (relEnv : RelationEnv) (lang : LanguageDef.Source) :
    (reductionSubfunctorUsing (C := C) relEnv lang).toFunctor ⟶
      patternConstPresheaf (C := C) where
  app X := TypeCat.ofHom
    (fun (e : (reductionSubfunctorUsing (C := C) relEnv lang).toFunctor.obj X) =>
      ULift.up e.1.down.2)
  naturality := by
    intro X Y f
    rfl

/-- Internal reduction graph object over `Psh(C)`:
vertices are authored patterns and edges are modulo-equations reductions. -/
def reductionGraphUsing (C : Type u) [CategoryTheory.Category.{v} C]
    (relEnv : RelationEnv) (lang : LanguageDef.Source) :
    InternalReductionGraph C where
  Vertex := patternConstPresheaf (C := C)
  Edge := (reductionSubfunctorUsing (C := C) relEnv lang).toFunctor
  source := reductionSourceUsing (C := C) relEnv lang
  target := reductionTargetUsing (C := C) relEnv lang

/-- Default-env internal reduction graph object. -/
def reductionGraph (C : Type u) [CategoryTheory.Category.{v} C]
    (lang : LanguageDef.Source) :
    InternalReductionGraph C :=
  reductionGraphUsing (C := C) RelationEnv.empty lang

/-- Reusable OSLF reduction-graph abstraction with endpoint law packaged. -/
structure ReductionGraphObj (C : Type u) [CategoryTheory.Category.{v} C]
    (relEnv : RelationEnv) (lang : LanguageDef.Source) where
  Edge : CategoryTheory.Functor (Opposite C) (Type (max u v))
  source : Edge ⟶ patternConstPresheaf (C := C)
  target : Edge ⟶ patternConstPresheaf (C := C)
  edge_endpoints_iff :
    ∀ {X : Opposite C} {p q : Pattern},
      (∃ e : Edge.obj X, (source.app X e).down = p ∧ (target.app X e).down = q) ↔
        langSemanticReducesUsing relEnv lang p q

/-- Membership in the internal reduction subfunctor is exactly the semantic
one-step relation consumed by OSLF. -/
theorem mem_reductionSubfunctorUsing_iff
    (C : Type u) [CategoryTheory.Category.{v} C]
    (relEnv : RelationEnv) (lang : LanguageDef.Source)
    {X : Opposite C} {p q : Pattern} :
    ((ULift.up (p, q)) : (pairConstPresheaf (C := C)).obj X) ∈
      (reductionSubfunctorUsing (C := C) relEnv lang).obj X ↔
      langSemanticReducesUsing relEnv lang p q := by
  rfl

/-- Endpoint characterization of the internal graph edges:
there is an edge from `p` to `q` iff the modulo-equations relation holds. -/
theorem reductionGraphUsing_edge_endpoints_iff
    (C : Type u) [CategoryTheory.Category.{v} C]
    (relEnv : RelationEnv) (lang : LanguageDef.Source)
    {X : Opposite C} {p q : Pattern} :
    (∃ e : (reductionGraphUsing (C := C) relEnv lang).Edge.obj X,
      ((reductionGraphUsing (C := C) relEnv lang).source.app X e).down = p ∧
      ((reductionGraphUsing (C := C) relEnv lang).target.app X e).down = q) ↔
      langSemanticReducesUsing relEnv lang p q := by
  constructor
  · rintro ⟨e, hs, ht⟩
    have hs' : e.1.down.1 = p := by
      simp only [reductionGraphUsing, reductionSourceUsing] at hs; exact hs
    have ht' : e.1.down.2 = q := by
      simp only [reductionGraphUsing, reductionTargetUsing] at ht; exact ht
    have hred : langSemanticReducesUsing relEnv lang e.1.down.1 e.1.down.2 := e.2
    simpa [hs', ht'] using hred
  · intro hred
    refine ⟨⟨ULift.up (p, q), hred⟩, ?_, ?_⟩
    · rfl
    · rfl

/-- Canonical packaged reduction graph object for a language/env pair. -/
def reductionGraphObjUsing (C : Type u) [CategoryTheory.Category.{v} C]
    (relEnv : RelationEnv) (lang : LanguageDef.Source) :
    ReductionGraphObj C relEnv lang where
  Edge := (reductionGraphUsing (C := C) relEnv lang).Edge
  source := (reductionGraphUsing (C := C) relEnv lang).source
  target := (reductionGraphUsing (C := C) relEnv lang).target
  edge_endpoints_iff := by
    intro X p q
    exact
      (reductionGraphUsing_edge_endpoints_iff
        (C := C) (relEnv := relEnv) (lang := lang) (X := X) (p := p) (q := q))

/-- Default-env packaged reduction graph object. -/
def reductionGraphObj (C : Type u) [CategoryTheory.Category.{v} C]
    (lang : LanguageDef.Source) :
    ReductionGraphObj C RelationEnv.empty lang :=
  reductionGraphObjUsing (C := C) RelationEnv.empty lang

/-- Graph-form `◇` characterization via source/target maps. -/
theorem langDiamondUsing_iff_exists_graphStep
    (C : Type u) [CategoryTheory.Category.{v} C]
    (relEnv : RelationEnv) (lang : LanguageDef.Source)
    {X : Opposite C}
    (φ : EquationPredicate (langGSLTUsing relEnv lang)) (p : Pattern) :
    langDiamondUsing relEnv lang φ p ↔
      ∃ e : (reductionGraphUsing (C := C) relEnv lang).Edge.obj X,
        ((reductionGraphUsing (C := C) relEnv lang).source.app X e).down = p ∧
        φ.1 (((reductionGraphUsing (C := C) relEnv lang).target.app X e).down) := by
  constructor
  · intro h
    rcases (langDiamondUsing_spec relEnv lang φ p).1 h with ⟨q, hred, hφ⟩
    refine ⟨⟨ULift.up (p, q), hred⟩, ?_, ?_⟩
    · rfl
    · exact hφ
  · rintro ⟨e, hs, hφ⟩
    refine (langDiamondUsing_spec relEnv lang φ p).2 ?_
    refine ⟨((reductionGraphUsing (C := C) relEnv lang).target.app X e).down, ?_, hφ⟩
    have hred : langSemanticReducesUsing relEnv lang
        (((reductionGraphUsing (C := C) relEnv lang).source.app X e).down)
        (((reductionGraphUsing (C := C) relEnv lang).target.app X e).down) := e.2
    simpa [hs] using hred

/-- Graph-form `□` characterization via incoming edges into `p`. -/
theorem langBoxUsing_iff_forall_graphIncoming
    (C : Type u) [CategoryTheory.Category.{v} C]
    (relEnv : RelationEnv) (lang : LanguageDef.Source)
    {X : Opposite C}
    (φ : EquationPredicate (langGSLTUsing relEnv lang)) (p : Pattern) :
    langBoxUsing relEnv lang φ p ↔
      ∀ e : (reductionGraphUsing (C := C) relEnv lang).Edge.obj X,
        ((reductionGraphUsing (C := C) relEnv lang).target.app X e).down = p →
        φ.1 (((reductionGraphUsing (C := C) relEnv lang).source.app X e).down) := by
  constructor
  · intro h e ht
    have hred : langSemanticReducesUsing relEnv lang
      (((reductionGraphUsing (C := C) relEnv lang).source.app X e).down)
      (((reductionGraphUsing (C := C) relEnv lang).target.app X e).down) := e.2
    exact (langBoxUsing_spec relEnv lang φ p).1 h
      (((reductionGraphUsing (C := C) relEnv lang).source.app X e).down)
      (by simpa [ht] using hred)
  · intro h
    refine (langBoxUsing_spec relEnv lang φ p).2 ?_
    intro q hqp
    let e : (reductionGraphUsing (C := C) relEnv lang).Edge.obj X :=
      ⟨ULift.up (q, p), hqp⟩
    have ht : ((reductionGraphUsing (C := C) relEnv lang).target.app X e).down = p := by
      rfl
    have hs : ((reductionGraphUsing (C := C) relEnv lang).source.app X e).down = q := by
      rfl
    have hq' := h e ht
    simpa [hs] using hq'

/-- `◇` is equivalent to existence of an internal semantic one-step edge in
the presheaf reduction subfunctor. -/
theorem langDiamondUsing_iff_exists_internalStep
    (C : Type u) [CategoryTheory.Category.{v} C]
    (relEnv : RelationEnv) (lang : LanguageDef.Source)
    {X : Opposite C}
    (φ : EquationPredicate (langGSLTUsing relEnv lang)) (p : Pattern) :
    langDiamondUsing relEnv lang φ p ↔
      ∃ q,
        (((ULift.up (p, q)) : (pairConstPresheaf (C := C)).obj X) ∈
          (reductionSubfunctorUsing (C := C) relEnv lang).obj X) ∧
        φ.1 q := by
  constructor
  · intro h
    rcases (langDiamondUsing_spec relEnv lang φ p).1 h with ⟨q, hpq, hφq⟩
    exact ⟨q, (mem_reductionSubfunctorUsing_iff
      (C := C) (relEnv := relEnv) (lang := lang) (X := X) (p := p) (q := q)).2 hpq, hφq⟩
  · rintro ⟨q, hmem, hφq⟩
    exact (langDiamondUsing_spec relEnv lang φ p).2
      ⟨q, (mem_reductionSubfunctorUsing_iff
        (C := C) (relEnv := relEnv) (lang := lang) (X := X) (p := p) (q := q)).1 hmem, hφq⟩

/-- `□` is equivalent to universal quantification over incoming semantic
edges in the presheaf reduction subfunctor. -/
theorem langBoxUsing_iff_forall_internalStep
    (C : Type u) [CategoryTheory.Category.{v} C]
    (relEnv : RelationEnv) (lang : LanguageDef.Source)
    {X : Opposite C}
    (φ : EquationPredicate (langGSLTUsing relEnv lang)) (p : Pattern) :
    langBoxUsing relEnv lang φ p ↔
      ∀ q,
        (((ULift.up (q, p)) : (pairConstPresheaf (C := C)).obj X) ∈
          (reductionSubfunctorUsing (C := C) relEnv lang).obj X) →
        φ.1 q := by
  constructor
  · intro h q hmem
    exact (langBoxUsing_spec relEnv lang φ p).1 h q
      ((mem_reductionSubfunctorUsing_iff
        (C := C) (relEnv := relEnv) (lang := lang) (X := X) (p := q) (q := p)).1 hmem)
  · intro h
    refine (langBoxUsing_spec relEnv lang φ p).2 ?_
    intro q hqp
    exact h q ((mem_reductionSubfunctorUsing_iff
      (C := C) (relEnv := relEnv) (lang := lang) (X := X) (p := q) (q := p)).2 hqp)

/-- Default-env corollary of `langDiamondUsing_iff_exists_internalStep`. -/
theorem langDiamond_iff_exists_internalStep
    (C : Type u) [CategoryTheory.Category.{v} C]
    (lang : LanguageDef.Source)
    {X : Opposite C} (φ : EquationPredicate (langGSLT lang)) (p : Pattern) :
    langDiamond lang φ p ↔
      ∃ q,
        (((ULift.up (p, q)) : (pairConstPresheaf (C := C)).obj X) ∈
          (reductionSubfunctor (C := C) lang).obj X) ∧
        φ.1 q := by
  simpa [langDiamond, reductionSubfunctor] using
    (langDiamondUsing_iff_exists_internalStep
      (C := C) (relEnv := RelationEnv.empty) (lang := lang) (X := X) (φ := φ) (p := p))

/-- Default-env corollary of `langBoxUsing_iff_forall_internalStep`. -/
theorem langBox_iff_forall_internalStep
    (C : Type u) [CategoryTheory.Category.{v} C]
    (lang : LanguageDef.Source)
    {X : Opposite C} (φ : EquationPredicate (langGSLT lang)) (p : Pattern) :
    langBox lang φ p ↔
      ∀ q,
        (((ULift.up (q, p)) : (pairConstPresheaf (C := C)).obj X) ∈
          (reductionSubfunctor (C := C) lang).obj X) →
        φ.1 q := by
  simpa [langBox, reductionSubfunctor] using
    (langBoxUsing_iff_forall_internalStep
      (C := C) (relEnv := RelationEnv.empty) (lang := lang) (X := X) (φ := φ) (p := p))

/-- Default-env graph-form `◇` characterization. -/
theorem langDiamond_iff_exists_graphStep
    (C : Type u) [CategoryTheory.Category.{v} C]
    (lang : LanguageDef.Source)
    {X : Opposite C} (φ : EquationPredicate (langGSLT lang)) (p : Pattern) :
    langDiamond lang φ p ↔
      ∃ e : (reductionGraph (C := C) lang).Edge.obj X,
        ((reductionGraph (C := C) lang).source.app X e).down = p ∧
        φ.1 (((reductionGraph (C := C) lang).target.app X e).down) := by
  exact
    (langDiamondUsing_iff_exists_graphStep
      (C := C) (relEnv := RelationEnv.empty) (lang := lang) (X := X) (φ := φ) (p := p))

/-- Default-env graph-form `□` characterization. -/
theorem langBox_iff_forall_graphIncoming
    (C : Type u) [CategoryTheory.Category.{v} C]
    (lang : LanguageDef.Source)
    {X : Opposite C} (φ : EquationPredicate (langGSLT lang)) (p : Pattern) :
    langBox lang φ p ↔
      ∀ e : (reductionGraph (C := C) lang).Edge.obj X,
        ((reductionGraph (C := C) lang).target.app X e).down = p →
        φ.1 (((reductionGraph (C := C) lang).source.app X e).down) := by
  exact
    (langBoxUsing_iff_forall_graphIncoming
      (C := C) (relEnv := RelationEnv.empty) (lang := lang) (X := X) (φ := φ) (p := p))

/-- Graph-object form of `◇` characterization.

This is the reusable form over an abstract `ReductionGraphObj`, not tied to the
concrete `reductionGraphUsing` construction. -/
theorem langDiamondUsing_iff_exists_graphObjStep
    (C : Type u) [CategoryTheory.Category.{v} C]
    (relEnv : RelationEnv) (lang : LanguageDef.Source)
    (G : ReductionGraphObj C relEnv lang)
    {X : Opposite C}
    (φ : EquationPredicate (langGSLTUsing relEnv lang)) (p : Pattern) :
    langDiamondUsing relEnv lang φ p ↔
      ∃ e : G.Edge.obj X,
        (G.source.app X e).down = p ∧
        φ.1 ((G.target.app X e).down) := by
  constructor
  · intro h
    rcases (langDiamondUsing_spec relEnv lang φ p).1 h with ⟨q, hred, hφ⟩
    rcases (G.edge_endpoints_iff (X := X) (p := p) (q := q)).2 hred with ⟨e, hs, ht⟩
    exact ⟨e, hs, by simpa [ht] using hφ⟩
  · rintro ⟨e, hs, hφ⟩
    let q : Pattern := (G.target.app X e).down
    have hred : langSemanticReducesUsing relEnv lang p q :=
      (G.edge_endpoints_iff (X := X) (p := p) (q := q)).1 ⟨e, hs, rfl⟩
    refine (langDiamondUsing_spec relEnv lang φ p).2 ?_
    exact ⟨q, hred, by simpa [q] using hφ⟩

/-- Graph-object form of `□` characterization.

This is the reusable incoming-edge formulation over an abstract
`ReductionGraphObj`. -/
theorem langBoxUsing_iff_forall_graphObjIncoming
    (C : Type u) [CategoryTheory.Category.{v} C]
    (relEnv : RelationEnv) (lang : LanguageDef.Source)
    (G : ReductionGraphObj C relEnv lang)
    {X : Opposite C}
    (φ : EquationPredicate (langGSLTUsing relEnv lang)) (p : Pattern) :
    langBoxUsing relEnv lang φ p ↔
      ∀ e : G.Edge.obj X,
        (G.target.app X e).down = p →
        φ.1 ((G.source.app X e).down) := by
  constructor
  · intro h e ht
    have hred : langSemanticReducesUsing relEnv lang
        ((G.source.app X e).down) ((G.target.app X e).down) :=
      (G.edge_endpoints_iff
        (X := X) (p := (G.source.app X e).down) (q := (G.target.app X e).down)).1
        ⟨e, rfl, rfl⟩
    exact (langBoxUsing_spec relEnv lang φ p).1 h
      ((G.source.app X e).down)
      (by simpa [ht] using hred)
  · intro h
    refine (langBoxUsing_spec relEnv lang φ p).2 ?_
    intro q hqp
    rcases (G.edge_endpoints_iff (X := X) (p := q) (q := p)).2 hqp with ⟨e, hs, ht⟩
    have hq := h e ht
    simpa [hs] using hq

/-- Every executable primitive step embeds in the semantic presheaf relation. -/
theorem exec_mem_reductionSubfunctorUsing
    (C : Type u) [CategoryTheory.Category.{v} C]
    (relEnv : RelationEnv) (lang : LanguageDef.Source)
    {X : Opposite C} {p q : Pattern}
    (hq : langReducesExecUsing relEnv lang p q) :
    ((ULift.up (p, q)) : (pairConstPresheaf (C := C)).obj X) ∈
      (reductionSubfunctorUsing (C := C) relEnv lang).obj X := by
  change langSemanticReducesUsing relEnv lang p q
  exact langReducesUsing_to_semantic relEnv lang
    (exec_to_langReducesUsing relEnv lang hq)

/-- Every semantic presheaf edge exposes its exact implementation boundary:
an equation change, one executable primitive step, and an equation change.
There is deliberately no false conversion of the whole semantic edge into a
primitive engine step. -/
theorem reductionSubfunctorUsing_mem_decomposes
    (C : Type u) [CategoryTheory.Category.{v} C]
    (relEnv : RelationEnv) (lang : LanguageDef.Source)
    {X : Opposite C} {p q : Pattern}
    (hmem : ((ULift.up (p, q)) : (pairConstPresheaf (C := C)).obj X) ∈
      (reductionSubfunctorUsing (C := C) relEnv lang).obj X) :
    ∃ redex contractum : Pattern,
      EquationEquiv (engineBasePremises relEnv) lang p redex ∧
      langReducesExecUsing relEnv lang redex contractum ∧
      EquationEquiv (engineBasePremises relEnv) lang contractum q := by
  change langSemanticReducesUsing relEnv lang p q at hmem
  rcases hmem with ⟨redex, contractum, sourceEquivalent, primitive,
    targetEquivalent⟩
  exact ⟨redex, contractum, sourceEquivalent,
    langReducesUsing_to_exec relEnv lang primitive, targetEquivalent⟩

end Mettapedia.OSLF.Framework.ToposReduction
