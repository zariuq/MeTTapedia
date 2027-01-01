module

public import Mettapedia.GSLT.LanguageDef.EquationSemantics
public import Mettapedia.GSLT.LanguageDef.StructuralCategory

/-!
# Structural laws under an image of the term declarations

The syntax reader can supply an open language, independently of
whether unrelated declarations satisfy a global validator. Constructor
membership suffices to carry the formation proofs licensing its
collection equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchematicTransport

open Mettapedia.OSLF.MeTTaIL.Syntax
open WellSorted EquationSemantics
open StructuralMorphism (mapCollectionAlgebra)

def Terms (s : LanguageDefSymbolMap) (l k : LanguageDef.Source) :=
  ∀ r ∈ l.terms, mapGrammarRule s r ∈ k.terms

namespace Terms

variable {s : LanguageDefSymbolMap} {l k : LanguageDef.Source}
  {F : FreeTypeContext}

mutual
theorem typed (m : Terms s l k) {Γ p t} (h : HasType l F Γ p t) :
    HasType k (F.map s) (Γ.map (mapTypeExpr s)) (mapPattern s p) (mapTypeExpr s t) := by
  cases h with
  | bvar atVar => exact .bvar (by rw [List.getElem?_map,atVar]; rfl)
  | fvar atVar => exact .fvar (by rw [FreeTypeContext.map,atVar]; rfl)
  | constructor present regular args =>
    rw [mapPattern,mapPatternList_eq_map]
    exact .constructor (m _ present)
      (fun bare => regular ((usesBareCollection_mapGrammarRule_iff s _).mp bare))
      (typedArgs m args)
  | lambda body => exact .lambda (typed m body)
  | multiLambda body =>
    apply HasType.multiLambda
    simpa only [List.map_append,List.map_replicate] using typed m body
  | subst body arg => exact .subst (typed m body) (typed m arg)
  | collection elems =>
    rw [mapPattern,mapPatternList_eq_map]
    exact .collection (typedElems m elems)
  | collectionConstructor present profile elems =>
    rw [mapPattern,mapPatternList_eq_map]
    exact .collectionConstructor (m _ present) (by rw [bareParams_mapGrammarRule,profile]; rfl)
      (typedElems m elems)

theorem typedArgs (m : Terms s l k) {Γ xs ps} (h : ArgumentsHaveTypes l F Γ xs ps) :
    ArgumentsHaveTypes k (F.map s) (Γ.map (mapTypeExpr s))
      (xs.map (mapPattern s)) (ps.map (mapTermParam s)) := by
  cases h with
  | nil => exact .nil
  | cons shape sort x rest =>
    exact .cons ((matchesParameterRepresentation_map_iff s _ _).mpr shape)
      (by rw [parameterType?_mapTermParam,sort]; rfl) (typed m x) (typedArgs m rest)

theorem typedElems (m : Terms s l k) {Γ xs t} (h : ElementsHaveType l F Γ xs t) :
    ElementsHaveType k (F.map s) (Γ.map (mapTypeExpr s)) (xs.map (mapPattern s)) (mapTypeExpr s t) := by
  cases h with
  | nil => exact .nil _ _
  | cons x rest => exact .cons (typed m x) (typedElems m rest)
end

theorem sorted (m : Terms s l k) {x c} (h : SortedAt l x c) :
    SortedAt k (mapPattern s x) (s.sort c) := by
  obtain ⟨_,_,typ⟩ := h
  exact ⟨_,_,m.typed typ⟩

theorem carrier (m : Terms s l k) {r kind xs} (h : CollectionTypedAt l r kind xs) :
    CollectionTypedAt k (mapGrammarRule s r) kind (xs.map (mapPattern s)) := by
  obtain ⟨param,inside,t,seen,A,B,typ⟩ := h
  have mapped : CollectionTypeOccurs kind (mapTypeExpr s t) (mapTypeExpr s param.typeExpr) := by
    generalize param.typeExpr = arg at seen ⊢
    induction seen with
    | here => exact .here
    | domain _ ih => exact .domain ih
    | codomain _ ih => exact .codomain ih
    | binder _ ih => exact .binder ih
    | element _ ih => exact .element ih
  refine ⟨_,List.mem_map_of_mem (f := mapTermParam s) inside,mapTypeExpr s t,?_,A.map s,B.map (mapTypeExpr s),?_⟩
  · cases param <;> exact mapped
  · simpa only [mapPattern,mapPatternList_eq_map,mapTypeExpr] using m.typed typ

theorem algebra (m : Terms s l k) {r kind a} (h : AlgebraRule l r kind a) :
    AlgebraRule k (mapGrammarRule s r) kind (mapCollectionAlgebra s.constructor a) where
  authored := m _ h.authored
  declared := by simp only [mapGrammarRule,h.declared,Option.map_some]
  selfSorted := by
    obtain ⟨name,params⟩ := h.selfSorted
    exact ⟨name,by rw [mapGrammarRule,params]; rfl⟩
  unitAuthored c atUnit := by
    obtain ⟨name,seen,rfl⟩ := Option.map_eq_some_iff.mp atUnit
    obtain ⟨r',p,label,cat,params⟩ := h.unitAuthored name seen
    exact ⟨_,m r' p,congrArg s.constructor label,congrArg s.sort cat,by rw [mapGrammarRule,params];rfl⟩

/-- A structural map carries the operation and its contents together.
It may identify two different operation names. -/
theorem collectionValue_map (s : LanguageDefSymbolMap) (r : GrammarRule) (k : CollType)
    (xs : List Pattern) :
    mapPattern s (collectionValue r k xs) =
      collectionValue (mapGrammarRule s r) k (xs.map (mapPattern s)) := by
  cases h : r.collectionRepresentation <;>
    simp [collectionValue,mapGrammarRule,h,mapPattern,mapPatternList_eq_map]

theorem structural (m : Terms s l k) {x y} (h : DerivedInstance l x y) :
    DerivedInstance k (mapPattern s x) (mapPattern s y) := by
  refine h.map (mapPattern s) (by intros; simp only [mapPattern,mapPatternList_eq_map])
    (fun {_ _ _} p _ t => ⟨_,m _ p,m.carrier t⟩) ?_
  intro r k a law
  refine ⟨_,_,m.algebra law,id,?_,collectionValue_map s r k,fun _ t => m.sorted t⟩
  intro u present
  exact ⟨s.constructor u,congrArg (Option.map s.constructor) present,rfl⟩

#print axioms typed
#print axioms structural

end Terms
end Mettapedia.GSLT.LanguageDef.SchematicTransport
