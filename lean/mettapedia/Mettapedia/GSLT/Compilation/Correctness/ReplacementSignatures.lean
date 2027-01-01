module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementPrograms

/-!
# Collection types in a permuted signature

Kind laws apply at the actual element type of a parameter. The type
may occur beneath several arrows. The binder shorthand for an arrow
on a base sort does not create an occurrence of any collection type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Image

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open LanguageDef.ModuleSource LanguageDef.WellSorted LanguageDef.EquationSemantics
open LanguageDef.ModuleSource.ReplacementTransport (Signature)
open LanguageDef.StructuralMorphism (mapCollectionAlgebra)
open Control.OperatorTemplates (term args)

variable {old new : GrammarRule} (r : Image old new) (named : namedArguments? old new)
  {l k : Syntax.LanguageDef.Source} (signature : Signature l k old new)

private theorem occurrence {p : TermParam} {t a : TypeExpr} {kind : CollType}
    (read : parameterType? p = some t) :
    CollectionTypeOccurs kind a p.typeExpr ↔ CollectionTypeOccurs kind a t := by
  cases p with
  | simple => cases read;rfl
  | abstractionNamed _ _ b =>
    cases b <;> try contradiction
    · cases read
      constructor
      · intro h;cases h
      · intro h; cases h with
        | domain h | codomain h => cases h
    · cases read;rfl
  | multiAbstractionNamed _ _ b =>
    cases b <;> try contradiction
    · cases read
      constructor
      · intro h;cases h
      · intro h;cases h with
        | domain h => cases h with | binder h => cases h
        | codomain h => cases h
    · rename_i d _
      cases d <;> cases read
      rfl

theorem parameter (p : TermParam) (inside : p ∈ old.params)
    (typed : checkReplacementTyping old new) (named : namedArguments? old new) :
    ∃ q ∈ new.params, compatibleParameter? p q := by
  have perm := namedArguments_parameter_occurrences named
  have well := named
  simp only [namedArguments?,Bool.and_eq_true,decide_eq_true_eq] at well
  have distinct := perm.nodup well.2
  obtain ⟨q,hq,label⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_map_of_mem inside))
  obtain ⟨a,found,compatible⟩ := (checkReplacementTyping_named typed named).2 q hq
  rw [label] at found
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp inside
  have pos : (old.params.map paramName).idxOf (paramName old.params[i.val]) = i.val := by
    have valid : i.val < (old.params.map paramName).length := by simp
    rw [← List.getElem_map (f := paramName) (l := old.params) (h := valid)]
    exact distinct.idxOf_getElem _ valid
  rw [List.get_eq_getElem,pos,List.getElem?_eq_getElem i.isLt] at found
  cases found
  exact ⟨q,hq,compatible⟩

def replaceHead (old new g : GrammarRule) :=
  renameUnitReferences old.label new.label (if g.label = old.label then new else g)

include signature in
theorem headIn {g : GrammarRule} (inside : g ∈ l.terms) :
    replaceHead old new g ∈ k.terms := by
  unfold replaceHead
  split
  · exact signature.replaced
  · exact signature.retained g inside (by assumption)

include r signature

theorem resultSort {g : GrammarRule} (inside : g ∈ l.terms) :
    (replaceHead old new g).category = g.category := by
  unfold replaceHead
  split
  · rename_i h
    rw [signature.unique g inside h]
    exact (checkReplacementTyping_category r.typed).symm
  · rfl

include named

theorem carriesType {Γ x t} {F : FreeTypeContext} (ok : HasType l F Γ x t) :
    HasType k F Γ (term r.action x) t := by
  rw [r.agrees signature ok]
  exact ReplacementTransport.typed signature r named _ ok

theorem sorted {x c} (ok : SortedAt l x c) : SortedAt k (term r.action x) c := by
  obtain ⟨_,_,typ⟩ := ok
  exact ⟨_,_,r.carriesType named signature typ⟩

theorem carrier {g kind xs} (inside : g ∈ l.terms) (ok : CollectionTypedAt l g kind xs) :
    CollectionTypedAt k (replaceHead old new g) kind (xs.map (term r.action)) := by
  obtain ⟨p,hp,t,seen,A,B,typ⟩ := ok
  obtain ⟨q,hq,found⟩ : ∃ q ∈ (replaceHead old new g).params, CollectionTypeOccurs kind t q.typeExpr := by
    unfold replaceHead
    split
    · rename_i h
      obtain rfl := signature.unique g inside h
      obtain ⟨q,hq,compatible⟩ := parameter _ hp r.typed named
      have types := compatibleParameter_type compatible
      have someType : (parameterType? p).isSome :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp compatible).1).2
      obtain ⟨ty,existsType⟩ := Option.isSome_iff_exists.mp someType
      exact ⟨q,hq,(occurrence (types.symm.trans existsType)).mpr ((occurrence existsType).mp seen)⟩
    · exact ⟨p,hp,seen⟩
  refine ⟨q,hq,t,found,A,B,?_⟩
  simpa only [term,args] using r.carriesType named signature typ

#print axioms carrier

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Image
