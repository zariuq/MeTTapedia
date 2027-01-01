module

public import Mettapedia.OSLF.Framework.CategoryBridge
public import Mettapedia.OSLF.Framework.ToposReduction
public import Mettapedia.OSLF.Framework.BeckChevalleyOSLF
public import Mettapedia.OSLF.PresheafNativeType.PresheafSemantics

/-!
# Topos/Internal-Language and TOGL Graph Bridge Endpoints

Canonical packaged bridges that expose:

1. Presheaf-topos representable-fiber semantics together with conjunction/
   disjunction internalization.
2. Graph-theoretic reduction views (TOGL-style edge semantics) as equivalent
   presentations of OSLF `◇`/`□` semantics.
-/


@[expose] public section

namespace Mettapedia.OSLF.Framework.ToposTOGLBridge

open Mettapedia.CategoryTheory
open Opposite
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.OSLF.Framework.TypeSynthesis

universe u v

/-- Canonical package for the topos/internal-language route:
fiber-membership/satisfies equivalence, conjunction/disjunction internalization,
and graph-object characterizations of `◇` and `□` over the default relation
environment. -/
theorem topos_internal_language_bridge_package
    (lang : LanguageDef.Source) (procSort : String := "Proc")
    (s : Mettapedia.OSLF.Framework.ConstructorCategory.LangSort lang)
    (seed : Pattern) (φ ψ : Pattern → Prop)
    (hφ : Mettapedia.OSLF.Framework.CategoryBridge.languageSortPredNaturality lang s seed φ)
    (hψ : Mettapedia.OSLF.Framework.CategoryBridge.languageSortPredNaturality lang s seed ψ)
    (hφInvariant : EquationInvariant (langGSLT lang) φ)
    {X : Opposite (Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)}
    (h : (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang s).obj X)
    (χ : EquationPredicate (langGSLT lang)) (p : Pattern) :
    (h ∈ (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
        lang s seed φ hφ).obj X
      ↔
      (Mettapedia.OSLF.Framework.TypeSynthesis.langOSLF lang procSort).satisfies
        (S := s.val) (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang h seed)
        (invariantPredicate (langGSLT lang) φ hφInvariant))
    ∧
    (∃ hAnd hOr,
      (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_characteristicEquiv
          (lang := lang) (s := s))
          (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred_characteristicMap
            lang s seed (fun t => φ t ∧ ψ t) hAnd)
        =
      Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
        lang s seed (fun t => φ t ∧ ψ t) hAnd
      ∧
      (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_characteristicEquiv
          (lang := lang) (s := s))
          (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred_characteristicMap
            lang s seed (fun t => φ t ∨ ψ t) hOr)
        =
      Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
        lang s seed (fun t => φ t ∨ ψ t) hOr
      ∧
      (∀ {Y : Opposite (Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)}
          (k : (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang s).obj Y),
          k ∈ (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
            lang s seed (fun t => φ t ∧ ψ t) hAnd).obj Y
            ↔
            (φ (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang k seed)
              ∧ ψ (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang k seed)))
      ∧
      (∀ {Y : Opposite (Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)}
          (k : (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang s).obj Y),
          k ∈ (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
            lang s seed (fun t => φ t ∨ ψ t) hOr).obj Y
            ↔
            (φ (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang k seed)
              ∨ ψ (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang k seed))))
    ∧
    (Mettapedia.OSLF.Framework.TypeSynthesis.langDiamondUsing
        Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty lang χ p
      ↔
      ∃ e :
        (Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)
          Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty lang).Edge.obj X,
        ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
            (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)
            Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty lang).source.app X e).down = p
          ∧
        χ.1 (((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)
          Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty lang).target.app X e).down))
    ∧
    (Mettapedia.OSLF.Framework.TypeSynthesis.langBoxUsing
        Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty lang χ p
      ↔
      ∀ e :
        (Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)
          Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty lang).Edge.obj X,
        ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
            (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)
            Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty lang).target.app X e).down = p →
        χ.1 (((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)
          Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty lang).source.app X e).down)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change h ∈ (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
        lang s seed φ hφ).obj X ↔
      φ (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang h seed)
    exact Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred_mem_iff
      lang s seed φ hφ h
  · exact Mettapedia.OSLF.Framework.CategoryBridge.languageSort_conj_disj_topos_package
      lang s seed φ ψ hφ hψ
  · simpa using
      (Mettapedia.OSLF.Framework.ToposReduction.langDiamondUsing_iff_exists_graphObjStep
        (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)
        (relEnv := Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty)
        (lang := lang)
        (G := Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)
          Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty lang)
        (X := X) (φ := χ) (p := p))
  · simpa using
      (Mettapedia.OSLF.Framework.ToposReduction.langBoxUsing_iff_forall_graphObjIncoming
        (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)
        (relEnv := Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty)
        (lang := lang)
        (G := Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)
          Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty lang)
        (X := X) (φ := χ) (p := p))

/-- Stronger topos/internal-language bridge theorem family:
packages the full presheaf-native restriction/equivalence assumptions/results
explicitly (via the scoped full-route package), together with the canonical
fiber/graph bridge facts. -/
theorem topos_internal_language_full_route_family
    (lang : LanguageDef.Source) (procSort : String := "Proc")
    (A : Mettapedia.OSLF.PresheafNativeType.ScopedConstructorPred lang)
    (hAInvariant : EquationInvariant (langGSLT lang) A.pred)
    {B C : Mettapedia.OSLF.PresheafNativeType.ScopedConstructorPred lang}
    (f : Mettapedia.OSLF.PresheafNativeType.ScopedConstructorPredHom lang A B)
    (g : Mettapedia.OSLF.PresheafNativeType.ScopedConstructorPredHom lang B C)
    (ψ : Pattern → Prop)
    (hψ : Mettapedia.OSLF.Framework.CategoryBridge.languageSortPredNaturality
      lang A.sort A.seed ψ)
    {X : Opposite (Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)}
    (h : (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang A.sort).obj X)
    (χ : EquationPredicate (langGSLT lang)) (p : Pattern) :
    Mettapedia.OSLF.PresheafNativeType.FullRouteRestrictionEquivalence lang A
    ∧
    (Mettapedia.OSLF.PresheafNativeType.ScopedConstructorPredHom.comp f g).toFullGrothHom =
      Mettapedia.OSLF.PresheafNativeType.FullPresheafGrothendieckHom.comp
        f.toFullGrothHom g.toFullGrothHom
    ∧
    (h ∈ (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
      lang A.sort A.seed A.pred A.naturality).obj X
      ↔
      (Mettapedia.OSLF.Framework.TypeSynthesis.langOSLF lang procSort).satisfies
        (S := A.sort.val) (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang h A.seed)
        (invariantPredicate (langGSLT lang) A.pred hAInvariant))
    ∧
    (∃ hAnd hOr,
      (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_characteristicEquiv
          (lang := lang) (s := A.sort))
          (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred_characteristicMap
            lang A.sort A.seed (fun t => A.pred t ∧ ψ t) hAnd)
        =
      Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
        lang A.sort A.seed (fun t => A.pred t ∧ ψ t) hAnd
      ∧
      (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_characteristicEquiv
          (lang := lang) (s := A.sort))
          (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred_characteristicMap
            lang A.sort A.seed (fun t => A.pred t ∨ ψ t) hOr)
        =
      Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
        lang A.sort A.seed (fun t => A.pred t ∨ ψ t) hOr
      ∧
      (∀ {Y : Opposite (Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)}
          (k : (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang A.sort).obj Y),
          k ∈ (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
            lang A.sort A.seed (fun t => A.pred t ∧ ψ t) hAnd).obj Y
            ↔
            (A.pred (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang k A.seed)
              ∧ ψ (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang k A.seed)))
      ∧
      (∀ {Y : Opposite (Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)}
          (k : (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang A.sort).obj Y),
          k ∈ (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
            lang A.sort A.seed (fun t => A.pred t ∨ ψ t) hOr).obj Y
            ↔
            (A.pred (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang k A.seed)
              ∨ ψ (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang k A.seed))))
    ∧
    (Mettapedia.OSLF.Framework.TypeSynthesis.langDiamondUsing
        Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty lang χ p
      ↔
      ∃ e :
        (Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)
          Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty lang).Edge.obj X,
        ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
            (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)
            Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty lang).source.app X e).down = p
          ∧
        χ.1 (((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)
          Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty lang).target.app X e).down))
    ∧
    (Mettapedia.OSLF.Framework.TypeSynthesis.langBoxUsing
        Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty lang χ p
      ↔
      ∀ e :
        (Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)
          Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty lang).Edge.obj X,
        ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
            (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)
            Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty lang).target.app X e).down = p →
        χ.1 (((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)
          Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty lang).source.app X e).down)) := by
  rcases Mettapedia.OSLF.PresheafNativeType.full_route_restriction_equivalence_package
      (A := A) f g with ⟨hRestr, hComp⟩
  rcases topos_internal_language_bridge_package
      (lang := lang) (procSort := procSort)
      (s := A.sort) (seed := A.seed)
      (φ := A.pred) (ψ := ψ)
      (hφ := A.naturality) (hψ := hψ)
      (hφInvariant := hAInvariant)
      (X := X) h χ p with
    ⟨hMem, hConjDisj, hDia, hBox⟩
  exact ⟨hRestr, hComp, hMem, hConjDisj, hDia, hBox⟩

/-- Explicit TOGL-style graph bridge package:
operational `∃/∀` reduction characterizations are equivalent to edge-based
graph-object characterizations of `◇` and `□`. -/
theorem togl_graph_modal_bridge_package
    (lang : LanguageDef.Source)
    (relEnv : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv)
    (C : Type u) [CategoryTheory.Category.{v} C]
    {X : Opposite C}
    (χ : EquationPredicate (langGSLTUsing relEnv lang)) (p : Pattern) :
    ((∃ q, Mettapedia.OSLF.Framework.TypeSynthesis.langSemanticReducesUsing relEnv lang p q ∧ χ q)
      ↔
      ∃ e :
        (Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := C) relEnv lang).Edge.obj X,
        ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
            (C := C) relEnv lang).source.app X e).down = p
          ∧
        χ (((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := C) relEnv lang).target.app X e).down))
    ∧
    ((∀ q, Mettapedia.OSLF.Framework.TypeSynthesis.langSemanticReducesUsing relEnv lang q p → χ q)
      ↔
      ∀ e :
        (Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := C) relEnv lang).Edge.obj X,
        ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
            (C := C) relEnv lang).target.app X e).down = p →
        χ (((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := C) relEnv lang).source.app X e).down)) := by
  refine ⟨?_, ?_⟩
  · exact
      (Mettapedia.OSLF.Framework.TypeSynthesis.langDiamondUsing_spec relEnv lang χ p).symm.trans
        (Mettapedia.OSLF.Framework.ToposReduction.langDiamondUsing_iff_exists_graphObjStep
          (C := C) (relEnv := relEnv) (lang := lang)
          (G := Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
            (C := C) relEnv lang)
          (X := X) (φ := χ) (p := p))
  · exact
      (Mettapedia.OSLF.Framework.TypeSynthesis.langBoxUsing_spec relEnv lang χ p).symm.trans
        (Mettapedia.OSLF.Framework.ToposReduction.langBoxUsing_iff_forall_graphObjIncoming
          (C := C) (relEnv := relEnv) (lang := lang)
          (G := Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
            (C := C) relEnv lang)
          (X := X) (φ := χ) (p := p))

/-- TOGL correspondence layer above graph-modal equivalence:
internal-subfunctor edge characterizations are equivalent to graph-object edge
characterizations for both `◇`-style and `□`-style views. -/
theorem togl_internal_graph_correspondence_layer
    (lang : LanguageDef.Source)
    (relEnv : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv)
    (C : Type u) [CategoryTheory.Category.{v} C]
    {X : Opposite C}
    (χ : EquationPredicate (langGSLTUsing relEnv lang)) (p : Pattern) :
    ((∃ q,
        (((ULift.up (p, q)) :
            (Mettapedia.OSLF.Framework.ToposReduction.pairConstPresheaf (C := C)).obj X) ∈
          (Mettapedia.OSLF.Framework.ToposReduction.reductionSubfunctorUsing
            (C := C) relEnv lang).obj X)
        ∧ χ q)
      ↔
      ∃ e :
        (Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := C) relEnv lang).Edge.obj X,
        ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
            (C := C) relEnv lang).source.app X e).down = p
          ∧
        χ (((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := C) relEnv lang).target.app X e).down))
    ∧
    ((∀ q,
        (((ULift.up (q, p)) :
            (Mettapedia.OSLF.Framework.ToposReduction.pairConstPresheaf (C := C)).obj X) ∈
          (Mettapedia.OSLF.Framework.ToposReduction.reductionSubfunctorUsing
            (C := C) relEnv lang).obj X) →
        χ q)
      ↔
      ∀ e :
        (Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := C) relEnv lang).Edge.obj X,
        ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
            (C := C) relEnv lang).target.app X e).down = p →
        χ (((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := C) relEnv lang).source.app X e).down)) := by
  have hGraph := togl_graph_modal_bridge_package (lang := lang) (relEnv := relEnv)
    (C := C) (X := X) χ p
  have hInternalToOperationalDia :
      (∃ q,
          (((ULift.up (p, q)) :
              (Mettapedia.OSLF.Framework.ToposReduction.pairConstPresheaf (C := C)).obj X) ∈
            (Mettapedia.OSLF.Framework.ToposReduction.reductionSubfunctorUsing
              (C := C) relEnv lang).obj X) ∧ χ q)
        ↔
      (∃ q, Mettapedia.OSLF.Framework.TypeSynthesis.langSemanticReducesUsing relEnv lang p q ∧ χ q) := by
    exact
      (Mettapedia.OSLF.Framework.ToposReduction.langDiamondUsing_iff_exists_internalStep
        (C := C) (relEnv := relEnv) (lang := lang) (X := X) (φ := χ) (p := p)).symm.trans
        (Mettapedia.OSLF.Framework.TypeSynthesis.langDiamondUsing_spec relEnv lang χ p)
  have hInternalToOperationalBox :
      (∀ q,
          (((ULift.up (q, p)) :
              (Mettapedia.OSLF.Framework.ToposReduction.pairConstPresheaf (C := C)).obj X) ∈
            (Mettapedia.OSLF.Framework.ToposReduction.reductionSubfunctorUsing
              (C := C) relEnv lang).obj X) →
          χ q)
        ↔
      (∀ q, Mettapedia.OSLF.Framework.TypeSynthesis.langSemanticReducesUsing relEnv lang q p → χ q) := by
    exact
      (Mettapedia.OSLF.Framework.ToposReduction.langBoxUsing_iff_forall_internalStep
        (C := C) (relEnv := relEnv) (lang := lang) (X := X) (φ := χ) (p := p)).symm.trans
        (Mettapedia.OSLF.Framework.TypeSynthesis.langBoxUsing_spec relEnv lang χ p)
  exact ⟨hInternalToOperationalDia.trans hGraph.1, hInternalToOperationalBox.trans hGraph.2⟩

/-- TOGL graph-algebra theorem family tied directly to
`reductionGraphObjUsing` endpoints:
- edge endpoint relation as one-step reduction,
- `◇` as existence of an outgoing edge from `p`,
- `□` as a condition over incoming edges into `p`. -/
theorem togl_graph_algebra_reductionGraphObj_family
    (lang : LanguageDef.Source)
    (relEnv : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv)
    (C : Type u) [CategoryTheory.Category.{v} C]
    {X : Opposite C}
    (χ : EquationPredicate (langGSLTUsing relEnv lang)) (p q : Pattern) :
    ((∃ e :
        (Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := C) relEnv lang).Edge.obj X,
        ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
            (C := C) relEnv lang).source.app X e).down = p
          ∧
        ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
            (C := C) relEnv lang).target.app X e).down = q)
      ↔
      Mettapedia.OSLF.Framework.TypeSynthesis.langSemanticReducesUsing relEnv lang p q)
    ∧
    (Mettapedia.OSLF.Framework.TypeSynthesis.langDiamondUsing relEnv lang χ p
      ↔
      ∃ e :
        (Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := C) relEnv lang).Edge.obj X,
        ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
            (C := C) relEnv lang).source.app X e).down = p
          ∧
        χ (((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
            (C := C) relEnv lang).target.app X e).down))
    ∧
    (Mettapedia.OSLF.Framework.TypeSynthesis.langBoxUsing relEnv lang χ p
      ↔
      ∀ e :
        (Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := C) relEnv lang).Edge.obj X,
        ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
            (C := C) relEnv lang).target.app X e).down = p →
        χ (((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
            (C := C) relEnv lang).source.app X e).down)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact
      (Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
        (C := C) relEnv lang).edge_endpoints_iff (X := X) (p := p) (q := q)
  · simpa using
      (Mettapedia.OSLF.Framework.ToposReduction.langDiamondUsing_iff_exists_graphObjStep
        (C := C) (relEnv := relEnv) (lang := lang)
        (G := Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := C) relEnv lang)
        (X := X) (φ := χ) (p := p))
  · simpa using
      (Mettapedia.OSLF.Framework.ToposReduction.langBoxUsing_iff_forall_graphObjIncoming
        (C := C) (relEnv := relEnv) (lang := lang)
        (G := Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := C) relEnv lang)
        (X := X) (φ := χ) (p := p))

/-- TOGL-style two-edge composition shape in `reductionGraphObjUsing`. -/
def graphChain2
    (lang : LanguageDef.Source)
    (relEnv : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv)
    (C : Type u) [CategoryTheory.Category.{v} C]
    {X : Opposite C}
    (p r : Pattern) : Prop :=
  ∃ e₁ e₂ :
      (Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
        (C := C) relEnv lang).Edge.obj X,
    ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
      (C := C) relEnv lang).source.app X e₁).down = p
    ∧
    ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
      (C := C) relEnv lang).target.app X e₁).down =
      ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
        (C := C) relEnv lang).source.app X e₂).down
    ∧
    ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
      (C := C) relEnv lang).target.app X e₂).down = r

/-- TOGL family theorem connecting graph composition laws to
`reductionGraphObjUsing` endpoints:
two-edge graph composition is equivalent to relational composition of one-step
reductions. -/
theorem togl_graph_composition_reductionGraphObj_family
    (lang : LanguageDef.Source)
    (relEnv : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv)
    (C : Type u) [CategoryTheory.Category.{v} C]
    {X : Opposite C}
    (p r : Pattern) :
    graphChain2 (lang := lang) (relEnv := relEnv) (C := C) (X := X) p r
      ↔
    ∃ q,
      Mettapedia.OSLF.Framework.TypeSynthesis.langSemanticReducesUsing relEnv lang p q
      ∧
      Mettapedia.OSLF.Framework.TypeSynthesis.langSemanticReducesUsing relEnv lang q r := by
  constructor
  · rintro ⟨e₁, e₂, hs₁, hlink, ht₂⟩
    let q : Pattern :=
      ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
        (C := C) relEnv lang).target.app X e₁).down
    have hpq :
        Mettapedia.OSLF.Framework.TypeSynthesis.langSemanticReducesUsing relEnv lang p q := by
      exact
        ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := C) relEnv lang).edge_endpoints_iff
            (X := X) (p := p) (q := q)).1 ⟨e₁, hs₁, rfl⟩
    have hqr :
        Mettapedia.OSLF.Framework.TypeSynthesis.langSemanticReducesUsing relEnv lang q r := by
      exact
        ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := C) relEnv lang).edge_endpoints_iff
            (X := X) (p := q) (q := r)).1
          ⟨e₂, by simpa [q] using hlink.symm, ht₂⟩
    exact ⟨q, hpq, hqr⟩
  · rintro ⟨q, hpq, hqr⟩
    rcases ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
      (C := C) relEnv lang).edge_endpoints_iff
        (X := X) (p := p) (q := q)).2 hpq with ⟨e₁, hs₁, ht₁⟩
    rcases ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
      (C := C) relEnv lang).edge_endpoints_iff
        (X := X) (p := q) (q := r)).2 hqr with ⟨e₂, hs₂, ht₂⟩
    exact ⟨e₁, e₂, hs₁, ht₁.trans hs₂.symm, ht₂⟩

/-- Modal two-step version of graph composition:
`◇◇χ` coincides with existence of a two-edge graph chain whose endpoint
satisfies `χ`. -/
theorem togl_graph_composition_diamond_family
    (lang : LanguageDef.Source)
    (relEnv : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv)
    (C : Type u) [CategoryTheory.Category.{v} C]
    {X : Opposite C}
    (χ : EquationPredicate (langGSLTUsing relEnv lang)) (p : Pattern) :
    Mettapedia.OSLF.Framework.TypeSynthesis.langDiamondUsing
      relEnv lang
      (Mettapedia.OSLF.Framework.TypeSynthesis.langDiamondUsing relEnv lang χ) p
      ↔
    ∃ r, graphChain2 (lang := lang) (relEnv := relEnv) (C := C) (X := X) p r ∧ χ r := by
  constructor
  · intro h
    rcases (Mettapedia.OSLF.Framework.TypeSynthesis.langDiamondUsing_spec
      relEnv lang
      (Mettapedia.OSLF.Framework.TypeSynthesis.langDiamondUsing relEnv lang χ)
      p).1 h with ⟨q, hpq, hDiaQ⟩
    rcases (Mettapedia.OSLF.Framework.TypeSynthesis.langDiamondUsing_spec
      relEnv lang χ q).1 hDiaQ with ⟨r, hqr, hχ⟩
    have hChain :
        graphChain2 (lang := lang) (relEnv := relEnv) (C := C) (X := X) p r := by
      exact (togl_graph_composition_reductionGraphObj_family
        (lang := lang) (relEnv := relEnv) (C := C) (X := X) (p := p) (r := r)).2
        ⟨q, hpq, hqr⟩
    exact ⟨r, hChain, hχ⟩
  · rintro ⟨r, hChain, hχ⟩
    rcases (togl_graph_composition_reductionGraphObj_family
      (lang := lang) (relEnv := relEnv) (C := C) (X := X) (p := p) (r := r)).1 hChain with
      ⟨q, hpq, hqr⟩
    have hDiaQ :
        Mettapedia.OSLF.Framework.TypeSynthesis.langDiamondUsing relEnv lang χ q := by
      exact (Mettapedia.OSLF.Framework.TypeSynthesis.langDiamondUsing_spec
        relEnv lang χ q).2 ⟨r, hqr, hχ⟩
    exact (Mettapedia.OSLF.Framework.TypeSynthesis.langDiamondUsing_spec
      relEnv lang
      (Mettapedia.OSLF.Framework.TypeSynthesis.langDiamondUsing relEnv lang χ)
      p).2 ⟨q, hpq, hDiaQ⟩

/-! ## Full Internal Logic Package (NTT Proposition 19)

The fiber over each presheaf sort has complete Heyting algebra structure via
the `Frame` instance on `NativeTypeFiber`. This section packages the full internal
logic (⊤/⊥/∧/∨/→/¬) together with the topos bridge and Π/Σ type formation
rules from NativeType, closing the paper-parity gap for M3.
-/

/-- Full internal logic package for the topos bridge:
bundles fiber ⊤/⊥/∧/∨ membership, the NativeTypeFiber Frame structure
(providing → and ¬), and generic Π/Σ type-formation bounds via NativeType
operations (at the abstract fiber level, under a `types.Nonempty` guard),
together with the existing graph-object characterizations.

The explicit intro/elim-style Π/Σ endpoint with concrete representable
transport is `topos_full_internal_logic_piSigma_rule_package` (below).

This closes the gap between the ∧/∨-only bridge and the paper claim
that fibers form a "cosmic fibration" with full internal logic (NTT Prop 19). -/
theorem topos_full_internal_logic_bridge_package
    (lang : LanguageDef.Source) (procSort : String := "Proc")
    (s : Mettapedia.OSLF.Framework.ConstructorCategory.LangSort lang)
    (seed : Pattern) (φ ψ : Pattern → Prop)
    (hφ : Mettapedia.OSLF.Framework.CategoryBridge.languageSortPredNaturality lang s seed φ)
    (hψ : Mettapedia.OSLF.Framework.CategoryBridge.languageSortPredNaturality lang s seed ψ)
    {X : Opposite (Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)}
    (h : (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang s).obj X) :
    -- ⊤ (top predicate always satisfies)
    ((Mettapedia.OSLF.Framework.TypeSynthesis.langOSLF lang procSort).satisfies
        (S := s.val) (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang h seed)
        (⊤ : EquationPredicate (langGSLT lang)))
    ∧
    -- ⊥ (bot predicate never satisfies)
    (¬ (Mettapedia.OSLF.Framework.TypeSynthesis.langOSLF lang procSort).satisfies
        (S := s.val) (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang h seed)
        (⊥ : EquationPredicate (langGSLT lang)))
    ∧
    -- ∧/∨ internalization (from existing conj/disj package)
    (∃ hAnd hOr,
      (∀ {Y : Opposite (Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)}
          (k : (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang s).obj Y),
          k ∈ (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
            lang s seed (fun t => φ t ∧ ψ t) hAnd).obj Y
            ↔
            (φ (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang k seed)
              ∧ ψ (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang k seed)))
      ∧
      (∀ {Y : Opposite (Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)}
          (k : (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang s).obj Y),
          k ∈ (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
            lang s seed (fun t => φ t ∨ ψ t) hOr).obj Y
            ↔
            (φ (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang k seed)
              ∨ ψ (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang k seed))))
    ∧
    -- Frame structure on NativeTypeFiber: →/¬ are available from Heyting algebra
    (∀ (L : Mettapedia.CategoryTheory.LambdaTheories.LambdaTheory)
        (S : L.Obj) (a b : Mettapedia.OSLF.PresheafNativeType.NativeTypeFiber L S),
        a ⊓ (a ⇨ b) ≤ b)
    ∧
    -- Π/Σ type formation rules are available from NativeType Frame fibers
    (∀ (L : Mettapedia.CategoryTheory.LambdaTheories.LambdaTheory)
        (S : L.Obj) (types : Set (L.fibration.Sub S)) (_ : types.Nonempty),
        Mettapedia.OSLF.PresheafNativeType.piType L S types ≤ sSup types
        ∧ sInf types ≤ Mettapedia.OSLF.PresheafNativeType.sigmaType L S types) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- ⊤: top predicate trivially satisfies (satisfies = function application)
    trivial
  · -- ⊥: bot predicate never satisfies
    exact not_false
  · -- ∧/∨: delegate to existing package
    rcases Mettapedia.OSLF.Framework.CategoryBridge.languageSort_conj_disj_topos_package
      lang s seed φ ψ hφ hψ with ⟨hAnd, hOr, hAndMem, hOrMem, hAndIff, hOrIff⟩
    exact ⟨_, _, hAndIff, hOrIff⟩
  · -- Frame implication (modus ponens): a ⊓ (a ⇨ b) ≤ b
    intro L S a b
    exact inf_himp_le
  · -- Π/Σ: sInf ≤ sSup (requires nonemptiness)
    intro L S types hne
    refine ⟨?_, ?_⟩
    · -- piType = sInf ≤ sSup
      exact sInf_le_sSup hne
    · -- sInf ≤ sigmaType = sSup
      exact sInf_le_sSup hne

/-!
Stronger Π/Σ endpoint: explicit introduction/elimination rules (no nonempty guard)
for the NativeType `piType/sigmaType` operators, alongside the existing
top/bot/conj/disj/Heyting clauses.
-/
theorem topos_full_internal_logic_piSigma_rule_package
    (lang : LanguageDef.Source) (procSort : String := "Proc")
    (s : Mettapedia.OSLF.Framework.ConstructorCategory.LangSort lang)
    (seed : Pattern) (φ ψ : Pattern → Prop)
    (hφ : Mettapedia.OSLF.Framework.CategoryBridge.languageSortPredNaturality lang s seed φ)
    (hψ : Mettapedia.OSLF.Framework.CategoryBridge.languageSortPredNaturality lang s seed ψ)
    {X : Opposite (Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)}
    (h : (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang s).obj X) :
    ((Mettapedia.OSLF.Framework.TypeSynthesis.langOSLF lang procSort).satisfies
        (S := s.val) (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang h seed)
        (⊤ : EquationPredicate (langGSLT lang)))
    ∧
    (¬ (Mettapedia.OSLF.Framework.TypeSynthesis.langOSLF lang procSort).satisfies
        (S := s.val) (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang h seed)
        (⊥ : EquationPredicate (langGSLT lang)))
    ∧
    (∃ hAnd hOr,
      (∀ {Y : Opposite (Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)}
          (k : (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang s).obj Y),
          k ∈ (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
            lang s seed (fun t => φ t ∧ ψ t) hAnd).obj Y
            ↔
            (φ (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang k seed)
              ∧ ψ (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang k seed)))
      ∧
      (∀ {Y : Opposite (Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)}
          (k : (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang s).obj Y),
          k ∈ (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
            lang s seed (fun t => φ t ∨ ψ t) hOr).obj Y
            ↔
            (φ (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang k seed)
              ∨ ψ (Mettapedia.OSLF.Framework.ConstructorCategory.pathSem lang k seed))))
    ∧
    (∀ (L : Mettapedia.CategoryTheory.LambdaTheories.LambdaTheory)
        (S : L.Obj) (a b : Mettapedia.OSLF.PresheafNativeType.NativeTypeFiber L S),
        a ⊓ (a ⇨ b) ≤ b)
    ∧
    (∀ (L : Mettapedia.CategoryTheory.LambdaTheories.LambdaTheory)
        (S : L.Obj) (types : Set (L.fibration.Sub S)),
        (∀ {τ : L.fibration.Sub S}, τ ∈ types →
          Mettapedia.OSLF.PresheafNativeType.piType L S types ≤ τ)
        ∧
        (∀ {χ : L.fibration.Sub S},
          (∀ τ ∈ types, χ ≤ τ) →
            χ ≤ Mettapedia.OSLF.PresheafNativeType.piType L S types)
        ∧
        (∀ {τ : L.fibration.Sub S}, τ ∈ types →
          τ ≤ Mettapedia.OSLF.PresheafNativeType.sigmaType L S types)
        ∧
        (∀ {χ : L.fibration.Sub S},
          (∀ τ ∈ types, τ ≤ χ) →
            Mettapedia.OSLF.PresheafNativeType.sigmaType L S types ≤ χ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · trivial
  · exact not_false
  · rcases Mettapedia.OSLF.Framework.CategoryBridge.languageSort_conj_disj_topos_package
      lang s seed φ ψ hφ hψ with ⟨hAnd, hOr, hAndMem, hOrMem, hAndIff, hOrIff⟩
    exact ⟨_, _, hAndIff, hOrIff⟩
  · intro L S a b
    exact inf_himp_le
  · intro L S types
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro τ hτ
      exact Mettapedia.OSLF.PresheafNativeType.pi_beta (L := L) S types hτ
    · intro χ hχ
      exact Mettapedia.OSLF.PresheafNativeType.pi_eta (L := L) S types hχ
    · intro τ hτ
      exact Mettapedia.OSLF.PresheafNativeType.sigma_beta (L := L) S types hτ
    · intro χ hχ
      exact Mettapedia.OSLF.PresheafNativeType.sigma_eta (L := L) S types hχ

/-- OSLF-facing Topos endpoint exposing the canonical representable Π/Σ
transport pack routed through Prop-12 predicate-fibration rules. -/
theorem topos_representable_patternPred_piSigma_transport_pack_via_rulePack
    (lang : LanguageDef.Source) (s : Mettapedia.OSLF.Framework.ConstructorCategory.LangSort lang)
    (seed : Pattern) (φ : Pattern → Prop)
    (hNat : Mettapedia.OSLF.Framework.CategoryBridge.languageSortPredNaturality
      lang s seed φ)
    (hPiSigmaPack :
      Mettapedia.OSLF.PresheafNativeType.PiSigmaPredicateRulePack.{0, 0, 0}
        (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang))
    {D : CategoryTheory.Functor
      (Opposite (Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)) Type}
    (f : (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang s) ⟶ D) :
    Mettapedia.OSLF.Framework.BeckChevalleyOSLF.RepresentablePiSigmaTransportPack
      (lang := lang) (s := s) (seed := seed) (φ := φ) (hNat := hNat) (f := f) := by
  exact
    Mettapedia.OSLF.Framework.BeckChevalleyOSLF.representable_patternPred_piSigma_transport_pack_via_rulePack
      (lang := lang) (s := s) (seed := seed) (φ := φ) (hNat := hNat)
      (hPiSigmaPack := hPiSigmaPack) (f := f)

/-- OSLF-facing Topos endpoint exposing the canonical representable Π/Σ
transport pack routed through Prop-12 predicate-fibration rules. -/
theorem topos_representable_patternPred_piSigma_transport_pack_via_prop12
    (lang : LanguageDef.Source) (s : Mettapedia.OSLF.Framework.ConstructorCategory.LangSort lang)
    (seed : Pattern) (φ : Pattern → Prop)
    (hNat : Mettapedia.OSLF.Framework.CategoryBridge.languageSortPredNaturality
      lang s seed φ)
    {D : CategoryTheory.Functor
      (Opposite (Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)) Type}
    (f : (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang s) ⟶ D) :
    Mettapedia.OSLF.Framework.BeckChevalleyOSLF.RepresentablePiSigmaTransportPack
      (lang := lang) (s := s) (seed := seed) (φ := φ) (hNat := hNat) (f := f) := by
  exact topos_representable_patternPred_piSigma_transport_pack_via_rulePack
    (lang := lang) (s := s) (seed := seed) (φ := φ) (hNat := hNat)
    (hPiSigmaPack := Mettapedia.OSLF.PresheafNativeType.prop12_piSigmaPredicateRulePack.{0, 0, 0}
      (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang))
    (f := f)

set_option backward.isDefEq.respectTransparency false in
/-- OSLF-facing Topos endpoint consuming the canonical representable Π/Σ
transport pack and returning the paired Σ/Π transport equivalences. -/
theorem topos_representable_patternPred_piSigma_transport_via_rulePack
    (lang : LanguageDef.Source) (s : Mettapedia.OSLF.Framework.ConstructorCategory.LangSort lang)
    (seed : Pattern) (φ : Pattern → Prop)
    (hNat : Mettapedia.OSLF.Framework.CategoryBridge.languageSortPredNaturality
      lang s seed φ)
    (hPiSigmaPack :
      Mettapedia.OSLF.PresheafNativeType.PiSigmaPredicateRulePack.{0, 0, 0}
        (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang))
    {D : CategoryTheory.Functor
      (Opposite (Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)) Type}
    (f : (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang s) ⟶ D)
    (χ ψ : CategoryTheory.Subfunctor D) :
    ((((Mettapedia.GSLT.Topos.presheafChangeOfBase
        (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)).directImage f)
        ((Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
          lang s seed φ hNat :
          CategoryTheory.Subfunctor
            (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang s)))
      ≤ ψ)
      ↔
      ((show CategoryTheory.Subfunctor
          (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang s)
          from Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
            lang s seed φ hNat)
      ≤ ((Mettapedia.GSLT.Topos.presheafChangeOfBase
        (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)).pullback f) ψ))
    ∧
    ((((Mettapedia.GSLT.Topos.presheafChangeOfBase
        (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)).pullback f) χ
      ≤
      Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
        lang s seed φ hNat)
      ↔
      (χ ≤
        ((Mettapedia.GSLT.Topos.presheafChangeOfBase
          (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)).universalImage f)
          (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
            lang s seed φ hNat))) := by
  exact
    Mettapedia.OSLF.Framework.BeckChevalleyOSLF.representable_patternPred_piSigma_transport_via_rulePack
      (lang := lang) (s := s) (seed := seed) (φ := φ) (hNat := hNat)
      (hPiSigmaPack := hPiSigmaPack) (f := f) (χ := χ) (ψ := ψ)

set_option backward.isDefEq.respectTransparency false in
/-- OSLF-facing Topos endpoint consuming the canonical representable Π/Σ
transport pack and returning the paired Σ/Π transport equivalences. -/
theorem topos_representable_patternPred_piSigma_transport_via_prop12_pack
    (lang : LanguageDef.Source) (s : Mettapedia.OSLF.Framework.ConstructorCategory.LangSort lang)
    (seed : Pattern) (φ : Pattern → Prop)
    (hNat : Mettapedia.OSLF.Framework.CategoryBridge.languageSortPredNaturality
      lang s seed φ)
    {D : CategoryTheory.Functor
      (Opposite (Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)) Type}
    (f : (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang s) ⟶ D)
    (χ ψ : CategoryTheory.Subfunctor D) :
    ((((Mettapedia.GSLT.Topos.presheafChangeOfBase
        (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)).directImage f)
        ((Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
          lang s seed φ hNat :
          CategoryTheory.Subfunctor
            (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang s)))
      ≤ ψ)
      ↔
      ((show CategoryTheory.Subfunctor
          (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang s)
          from Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
            lang s seed φ hNat)
      ≤ ((Mettapedia.GSLT.Topos.presheafChangeOfBase
        (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)).pullback f) ψ))
    ∧
    ((((Mettapedia.GSLT.Topos.presheafChangeOfBase
        (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)).pullback f) χ
      ≤
      Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
        lang s seed φ hNat)
      ↔
      (χ ≤
        ((Mettapedia.GSLT.Topos.presheafChangeOfBase
          (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)).universalImage f)
          (Mettapedia.OSLF.Framework.CategoryBridge.languageSortFiber_ofPatternPred
            lang s seed φ hNat))) := by
  exact topos_representable_patternPred_piSigma_transport_via_rulePack
    (lang := lang) (s := s) (seed := seed) (φ := φ) (hNat := hNat)
    (hPiSigmaPack := Mettapedia.OSLF.PresheafNativeType.prop12_piSigmaPredicateRulePack.{0, 0, 0}
      (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang))
    (f := f) (χ := χ) (ψ := ψ)

/-- The Prop-12 transport pack is definitionally the rule-pack transport
instantiated with `prop12_piSigmaPredicateRulePack`. -/
theorem topos_transport_pack_via_prop12_eq_via_rulePack
    (lang : LanguageDef.Source) (s : Mettapedia.OSLF.Framework.ConstructorCategory.LangSort lang)
    (seed : Pattern) (φ : Pattern → Prop)
    (hNat : Mettapedia.OSLF.Framework.CategoryBridge.languageSortPredNaturality
      lang s seed φ)
    {D : CategoryTheory.Functor
      (Opposite (Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)) Type}
    (f : (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang s) ⟶ D) :
    topos_representable_patternPred_piSigma_transport_pack_via_prop12
      lang s seed φ hNat f =
    topos_representable_patternPred_piSigma_transport_pack_via_rulePack
      lang s seed φ hNat
      (hPiSigmaPack := Mettapedia.OSLF.PresheafNativeType.prop12_piSigmaPredicateRulePack.{0, 0, 0}
        (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang))
      f := rfl

/-- The Prop-12 unpacked transport is definitionally the rule-pack transport
instantiated with `prop12_piSigmaPredicateRulePack`. -/
theorem topos_transport_via_prop12_pack_eq_via_rulePack
    (lang : LanguageDef.Source) (s : Mettapedia.OSLF.Framework.ConstructorCategory.LangSort lang)
    (seed : Pattern) (φ : Pattern → Prop)
    (hNat : Mettapedia.OSLF.Framework.CategoryBridge.languageSortPredNaturality
      lang s seed φ)
    {D : CategoryTheory.Functor
      (Opposite (Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang)) Type}
    (f : (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj lang s) ⟶ D)
    (χ ψ : CategoryTheory.Subfunctor D) :
    topos_representable_patternPred_piSigma_transport_via_prop12_pack
      lang s seed φ hNat f χ ψ =
    topos_representable_patternPred_piSigma_transport_via_rulePack
      lang s seed φ hNat
      (hPiSigmaPack := Mettapedia.OSLF.PresheafNativeType.prop12_piSigmaPredicateRulePack
        (C := Mettapedia.OSLF.Framework.ConstructorCategory.ConstructorObj lang))
      f χ ψ := rfl

/-! ## N-Step Graph Chains (TOGL Paper Alignment — M4)

Generalization of `graphChain2` to arbitrary n-step graph paths, with
correspondence to n-fold relational composition and n-fold modal iteration.
This closes the paper-parity gap for the TOGL graph bridge milestone.
-/

/-- N-step graph chain in `reductionGraphObjUsing`:
a sequence of n edges connecting `p` to `r` through intermediate vertices. -/
def graphChainN
    (lang : LanguageDef.Source)
    (relEnv : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv)
    (C : Type u) [CategoryTheory.Category.{v} C]
    {X : Opposite C}
    (n : Nat) (p r : Pattern) : Prop :=
  Nat.rec
    (motive := fun _ => Pattern → Pattern → Prop)
    (fun p r => p = r)
    (fun _ ih p r =>
      ∃ q,
        (∃ e :
          (Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
            (C := C) relEnv lang).Edge.obj X,
          ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
              (C := C) relEnv lang).source.app X e).down = p
            ∧
          ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
              (C := C) relEnv lang).target.app X e).down = q)
        ∧
        ih q r)
    n p r

/-- N-fold relational composition of one-step reductions. -/
def relCompN
    (lang : LanguageDef.Source)
    (relEnv : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv)
    (n : Nat) (p r : Pattern) : Prop :=
  Nat.rec
    (motive := fun _ => Pattern → Pattern → Prop)
    (fun p r => p = r)
    (fun _ ih p r =>
      ∃ q,
        Mettapedia.OSLF.Framework.TypeSynthesis.langSemanticReducesUsing relEnv lang p q
        ∧ ih q r)
    n p r


/-- N-step graph chain corresponds to n-fold relational composition. -/
theorem graphChainN_iff_relCompN
    (lang : LanguageDef.Source)
    (relEnv : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv)
    (C : Type u) [CategoryTheory.Category.{v} C]
    {X : Opposite C}
    (n : Nat) (p r : Pattern) :
    graphChainN (lang := lang) (relEnv := relEnv) (C := C) (X := X) n p r
      ↔
    relCompN lang relEnv n p r := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [graphChainN, relCompN]
    constructor
    · rintro ⟨q, ⟨e, hs, ht⟩, hRest⟩
      exact ⟨q,
        ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
          (C := C) relEnv lang).edge_endpoints_iff
            (X := X) (p := p) (q := q)).1 ⟨e, hs, ht⟩,
        (ih q).1 hRest⟩
    · rintro ⟨q, hpq, hRest⟩
      rcases ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
        (C := C) relEnv lang).edge_endpoints_iff
          (X := X) (p := p) (q := q)).2 hpq with ⟨e, hs, ht⟩
      exact ⟨q, ⟨e, hs, ht⟩, (ih q).2 hRest⟩

/-- `graphChain2` is the special case of `graphChainN` at n=2. -/
theorem graphChain2_eq_graphChainN_2
    (lang : LanguageDef.Source)
    (relEnv : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv)
    (C : Type u) [CategoryTheory.Category.{v} C]
    {X : Opposite C}
    (p r : Pattern) :
    graphChain2 (lang := lang) (relEnv := relEnv) (C := C) (X := X) p r
      ↔
    graphChainN (lang := lang) (relEnv := relEnv) (C := C) (X := X) 2 p r := by
  simp only [graphChainN]
  constructor
  · rintro ⟨e₁, e₂, hs₁, hlink, ht₂⟩
    exact ⟨_, ⟨e₁, hs₁, rfl⟩, _, ⟨e₂, hlink.symm, ht₂⟩, rfl⟩
  · intro ⟨_, ⟨e₁, hs₁, ht₁⟩, _, ⟨e₂, hs₂, ht₂⟩, heq⟩
    exact ⟨e₁, e₂, hs₁, ht₁.trans hs₂.symm, heq ▸ ht₂⟩

/-- N-fold diamond iteration. -/
def diamondIterN
    (lang : LanguageDef.Source)
    (relEnv : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv)
    (n : Nat) (χ : EquationPredicate (langGSLTUsing relEnv lang)) :
      EquationPredicate (langGSLTUsing relEnv lang) :=
  Nat.rec
    (motive := fun _ => EquationPredicate (langGSLTUsing relEnv lang))
    χ
    (fun _ ih =>
      Mettapedia.OSLF.Framework.TypeSynthesis.langDiamondUsing relEnv lang ih)
    n


/-- N-fold diamond iteration corresponds to n-step graph chains. -/
theorem diamondIterN_iff_graphChainN
    (lang : LanguageDef.Source)
    (relEnv : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv)
    (C : Type u) [CategoryTheory.Category.{v} C]
    {X : Opposite C}
    (n : Nat) (χ : EquationPredicate (langGSLTUsing relEnv lang)) (p : Pattern) :
    (diamondIterN lang relEnv n χ).1 p
      ↔
    ∃ r, graphChainN (lang := lang) (relEnv := relEnv) (C := C) (X := X) n p r ∧ χ.1 r := by
  induction n generalizing p with
  | zero =>
    simp only [diamondIterN, graphChainN]
    constructor
    · intro hχ; exact ⟨p, rfl, hχ⟩
    · rintro ⟨_, rfl, hχ⟩; exact hχ
  | succ n ih =>
    simp only [diamondIterN, graphChainN]
    constructor
    · intro hDia
      rcases (Mettapedia.OSLF.Framework.TypeSynthesis.langDiamondUsing_spec
        relEnv lang (diamondIterN lang relEnv n χ) p).1 hDia with ⟨q, hpq, hIterQ⟩
      rcases (ih q).1 hIterQ with ⟨r, hChainQR, hχ⟩
      rcases ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
        (C := C) relEnv lang).edge_endpoints_iff
          (X := X) (p := p) (q := q)).2 hpq with ⟨e, hs, ht⟩
      exact ⟨r, ⟨q, ⟨e, hs, ht⟩, hChainQR⟩, hχ⟩
    · intro ⟨r, ⟨q, hEdge, hChainQR⟩, hχ⟩
      exact (Mettapedia.OSLF.Framework.TypeSynthesis.langDiamondUsing_spec
        relEnv lang (diamondIterN lang relEnv n χ) p).2
        ⟨q,
          ((Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
            (C := C) relEnv lang).edge_endpoints_iff
              (X := X) (p := p) (q := q)).1 hEdge,
          (ih q).2 ⟨r, hChainQR, hχ⟩⟩

/-- TOGL-complete graph bridge package:
bundles 1-step, 2-step, and n-step graph-chain correspondence, plus n-fold
modal iteration, into one theorem-level endpoint.

This closes the paper-parity gap for the TOGL graph bridge milestone:
the paper discusses n-step paths, and we now have the full correspondence. -/
theorem togl_complete_graph_bridge_package
    (lang : LanguageDef.Source)
    (relEnv : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv)
    (C : Type u) [CategoryTheory.Category.{v} C]
    {X : Opposite C}
    (χ : EquationPredicate (langGSLTUsing relEnv lang)) (p : Pattern) :
    -- 2-step: graphChain2 ↔ relational (existing)
    (∀ r, graphChain2 (lang := lang) (relEnv := relEnv) (C := C) (X := X) p r
      ↔
      ∃ q,
        Mettapedia.OSLF.Framework.TypeSynthesis.langSemanticReducesUsing relEnv lang p q
        ∧
        Mettapedia.OSLF.Framework.TypeSynthesis.langSemanticReducesUsing relEnv lang q r)
    ∧
    -- n-step: graphChainN ↔ relCompN (new)
    (∀ n r, graphChainN (lang := lang) (relEnv := relEnv) (C := C) (X := X) n p r
      ↔ relCompN lang relEnv n p r)
    ∧
    -- Modal iteration: ◇ⁿ ↔ graphChainN (new)
    (∀ n, (diamondIterN lang relEnv n χ).1 p
      ↔ ∃ r, graphChainN (lang := lang) (relEnv := relEnv) (C := C) (X := X) n p r ∧ χ.1 r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    exact togl_graph_composition_reductionGraphObj_family
      (lang := lang) (relEnv := relEnv) (C := C) (X := X) p r
  · intro n r
    exact graphChainN_iff_relCompN lang relEnv C (X := X) n p r
  · intro n
    exact diamondIterN_iff_graphChainN lang relEnv C (X := X) n χ p

end Mettapedia.OSLF.Framework.ToposTOGLBridge
