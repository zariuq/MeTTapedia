module

public import Mettapedia.GSLT.Compilation.EvaluationSymbolicReading
import all Mettapedia.GSLT.Compilation.EvaluationMachineLowering

/-! # Formation and validation of the generated grammar -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.AuthoredEvaluation (Spec)
open LanguageDef.ModuleSource
open DeclarationKeys (allTypes allTerms)
open LanguageDef.Source (validateSyntaxPattern)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (sortCtors)

theorem category_declared {l : LanguageDef.Source} {s : Spec} {g : GrammarRule} (source : g ∈ (rowPresentation l s).terms) :
    g.category ∈ (rowPresentation l s).typeNames :=
  (SortVocabulary.close_iff (writtenPresentation l s) _).mpr
    (.inr (.inl (List.mem_map_of_mem source)))

/-- The compiler introduces only well-sorted frame fields. The original
fields get their sorts from validation of the guest signature. -/
theorem parameter_declared {l : LanguageDef.Source} {s : Spec} (valid : l.validate = [])
    {g : GrammarRule} (source : g ∈ (rowPresentation l s).terms)
    {p : TermParam} (field : p ∈ g.params) : p.typeExpr.baseNames ⊆ (rowPresentation l s).typeNames := by
  intro t mem
  apply (SortVocabulary.close_iff (writtenPresentation l s) _).mpr
  left
  have inherited : l.typeNames ⊆ (writtenPresentation l s).typeNames := by
    exact fun _ h => List.mem_map.mpr (by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact ⟨x,List.mem_append_left _ hx,rfl⟩)
  have continuation {x : String} (hx : x ∈ l.typeNames) :
      (layout l).kont x ∈ (writtenPresentation l s).typeNames := by
    refine List.mem_map.mpr ⟨TypeDecl.plain ((layout l).kont x),?_,rfl⟩
    exact List.mem_append_right _ (List.mem_map_of_mem
      (List.mem_cons_of_mem _ (List.mem_map_of_mem hx)))
  rcases List.mem_append.mp source with original | frames
  · rcases List.mem_append.mp original with old | fixed
    · exact inherited (LanguageDef.Source.termParam_baseName_mem_of_validate_eq_nil l valid g old p field t mem)
    · obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp fixed
      have ty := inherited hx
      have k := continuation hx
      simp only [sortCtors,List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with rfl | rfl | rfl | rfl | rfl <;>
        simp only [constructorRow,List.mem_cons,List.not_mem_nil,or_false] at field <;>
        first | subst p; exact List.mem_singleton.mp mem ▸ ty |
          rcases field with rfl | rfl <;> simp [baseParam,TermParam.typeExpr,TypeExpr.baseNames] at mem <;>
            subst t <;> assumption
  · obtain ⟨r,old,inside⟩ := List.mem_flatMap.mp frames
    obtain ⟨⟨slot,i⟩,_,rfl⟩ := List.mem_map.mp inside
    rcases List.mem_append.mp field with kept | last
    · exact inherited (LanguageDef.Source.termParam_baseName_mem_of_validate_eq_nil l valid r old p
        (List.mem_of_mem_eraseIdx kept) t mem)
    · obtain rfl := List.mem_singleton.mp last
      obtain rfl := List.mem_singleton.mp mem
      exact continuation (LanguageDef.Source.termCategory_mem_of_validate_eq_nil l valid r old)

private theorem old_syntax {l : LanguageDef.Source} (valid : l.validate = []) {g : GrammarRule} (inside : g ∈ l.terms) :
    validateSyntaxPattern ("term " ++ g.label) (g.params.flatMap (fun p => p.bodyName :: p.binderNames)) g.syntaxPattern = [] := by
  have result := LanguageDef.Source.validateTerm_eq_nil_of_validate_eq_nil l valid g inside
  simp only [LanguageDef.Source.validateTerm,List.append_eq_nil_iff] at result
  exact result.2

private theorem preserved_syntax {l : LanguageDef.Source} {s : Spec} (valid : l.validate = []) {g : GrammarRule}
    (inside : g ∈ (rowPresentation l s).terms) :
    validateSyntaxPattern ("term " ++ g.label) (g.params.flatMap (fun p => p.bodyName :: p.binderNames)) g.syntaxPattern = [] := by
  rcases List.mem_append.mp inside with before | frames
  · rcases List.mem_append.mp before with old | fixed
    · exact old_syntax valid old
    · obtain ⟨t,_,add⟩ := List.mem_flatMap.mp fixed
      simp only [sortCtors,List.mem_cons,List.not_mem_nil,or_false] at add
      rcases add with rfl | rfl | rfl | rfl | rfl <;> rfl
  · obtain ⟨g,_,ins⟩ := List.mem_flatMap.mp frames
    obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp ins
    rfl

theorem valid_constructor {l : LanguageDef.Source} {s : Spec} (valid : l.validate = [])
    {g : GrammarRule} (inside : g ∈ (rowPresentation l s).terms) :
    LanguageDef.Source.validateTerm (rowPresentation l s) g = [] := by
  simp only [LanguageDef.Source.validateTerm,category_declared inside,↓reduceIte,List.nil_append,List.append_eq_nil_iff]
  exact ⟨List.flatMap_eq_nil_iff.mpr (fun p mem => (LanguageDef.Source.validateTypeExpr_eq_nil_iff ..).mpr (parameter_declared valid inside mem)),preserved_syntax valid inside⟩

theorem valid_of_rule_formation (l : LanguageDef.Source) (s : Spec) (valid : l.validate = [])
    (rules : ∀ r ∈ rows l s false, LanguageDef.Source.validateRewrite (rowPresentation l s) r = []) :
    (rowPresentation l s).validate = [] := by
  exact LanguageDef.Source.validate_eq_nil_of_rows _ (SortVocabulary.close_distinct (writtenPresentation l s) (DeclarationKeys.distinct_type_headers l valid))
    (DeclarationKeys.distinct_term_headers l s valid) (by exact List.nodup_nil) (DeclarationKeys.distinct_rewrite_headers l s valid)
    (fun _ mem => valid_constructor valid mem) (fun _ mem => nomatch mem) rules

#print axioms valid_of_rule_formation
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
