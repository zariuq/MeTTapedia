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
open LanguageDef (validateSyntaxPattern)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (sortCtors)

private def referenced (l : LanguageDef) := l.terms.flatMap (fun g => g.category :: g.params.flatMap (baseSorts ·.typeExpr))
private def complete (l : LanguageDef) := {l with «types» := l.types ++ implicitSorts l}

private theorem names (l : LanguageDef) : (complete l).typeNames =
    l.typeNames ++ (referenced l).eraseDups.filter (fun t => !l.types.any (·.name == t)) := by
  simp [complete,LanguageDef.typeNames,implicitSorts,referenced,List.map_map,Function.comp_def]

private theorem complete_names (l : LanguageDef) (fresh : l.typeNames.Nodup) : (complete l).typeNames.Nodup := by
  rw [names]
  refine List.nodup_append.mpr ⟨fresh,(LanguageDef.LanguageSortInference.nodup_eraseDups _).filter _,?_⟩
  rintro a orig b additional rfl
  have unseen := (List.mem_filter.mp additional).2
  obtain ⟨d,mem,eq⟩ := List.mem_map.mp orig
  have seen : l.types.any (·.name == d.name) = true := List.any_eq_true.mpr ⟨d,mem,by simp⟩
  rw [←eq,seen] at unseen; cases unseen

private theorem covers (l : LanguageDef) {t : String} (used : t ∈ referenced l) : t ∈ (complete l).typeNames := by
  rw [names]
  by_cases old : t ∈ l.typeNames
  · exact List.mem_append_left _ old
  · apply List.mem_append_right
    apply List.mem_filter.mpr
    refine ⟨List.mem_eraseDups.mpr used,?_⟩
    simp [LanguageDef.typeNames] at old
    simpa using old

private theorem baseNames_eq (type : TypeExpr) : baseSorts type = type.baseNames := by
  induction type <;> simp_all [baseSorts,TypeExpr.baseNames]

theorem category_declared {l : LanguageDef} {s : Spec} {g : GrammarRule} (source : g ∈ (rowPresentation l s).terms) :
    g.category ∈ (rowPresentation l s).typeNames :=
  covers (writtenPresentation l s) (List.mem_flatMap.mpr ⟨g,source,List.mem_cons_self⟩)

theorem parameter_declared {l : LanguageDef} {s : Spec} {g : GrammarRule} (source : g ∈ (rowPresentation l s).terms)
    {p : TermParam} (field : p ∈ g.params) : p.typeExpr.baseNames ⊆ (rowPresentation l s).typeNames := by
  intro t mem
  apply covers (writtenPresentation l s)
  apply List.mem_flatMap.mpr
  exact ⟨g,source,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,field,baseNames_eq p.typeExpr ▸ mem⟩)⟩

private theorem old_syntax {l : LanguageDef} (valid : l.validate = []) {g : GrammarRule} (inside : g ∈ l.terms) :
    validateSyntaxPattern ("term " ++ g.label) (g.params.flatMap (fun p => p.bodyName :: p.binderNames)) g.syntaxPattern = [] := by
  have result := LanguageDef.validateTerm_eq_nil_of_validate_eq_nil l valid g inside
  simp only [LanguageDef.validateTerm,List.append_eq_nil_iff] at result
  exact result.2

private theorem preserved_syntax {l : LanguageDef} {s : Spec} (valid : l.validate = []) {g : GrammarRule}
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

theorem valid_constructor {l : LanguageDef} {s : Spec} (valid : l.validate = [])
    {g : GrammarRule} (inside : g ∈ (rowPresentation l s).terms) :
    LanguageDef.validateTerm (rowPresentation l s) g = [] := by
  simp only [LanguageDef.validateTerm,category_declared inside,↓reduceIte,List.nil_append,List.append_eq_nil_iff]
  exact ⟨List.flatMap_eq_nil_iff.mpr (fun p mem => (LanguageDef.validateTypeExpr_eq_nil_iff ..).mpr (parameter_declared inside mem)),preserved_syntax valid inside⟩

theorem valid_of_rule_formation (l : LanguageDef) (s : Spec) (valid : l.validate = [])
    (rules : ∀ r ∈ rows l s false, LanguageDef.validateRewrite (rowPresentation l s) r = []) :
    (rowPresentation l s).validate = [] := by
  exact LanguageDef.validate_eq_nil_of_rows _ (complete_names (writtenPresentation l s) (DeclarationKeys.distinct_type_headers l valid))
    (DeclarationKeys.distinct_term_headers l s valid) (by exact List.nodup_nil) (DeclarationKeys.distinct_rewrite_headers l s valid)
    (fun _ mem => valid_constructor valid mem) (fun _ mem => nomatch mem) rules

#print axioms valid_of_rule_formation
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
