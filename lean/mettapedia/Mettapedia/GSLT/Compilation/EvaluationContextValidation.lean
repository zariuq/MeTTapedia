module

public import Mettapedia.GSLT.Compilation.EvaluationVariableContexts
public import Mettapedia.GSLT.Compilation.EvaluationLocalInference
import all Mettapedia.GSLT.Compilation.EvaluationInsertionHygiene

/-! # Structural validation after inserting principal variable contexts -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax
open GeneralFirstOrderProjection (FirstOrder)
open LanguageDef.WellSorted
open LanguageDef.SortedRewriting
open LanguageDef.SchemaSortInference
open LanguageDef.EquationSortInference
open LanguageDef.Source (validateTypeExpr)

private theorem argument_sorts (l : LanguageDef.Source) (bs : List TypeExpr) (xs : List Pattern)
    (children : ∀ x ∈ xs, ∀ t : TypeExpr, t.baseNames ⊆ l.typeNames →
      ∀ o ∈ occurrences l bs t x, o.sort.baseNames ⊆ l.typeNames) :
    ∀ ps, (∀ p ∈ ps, ∃ n ty, p = TermParam.simple n (.base ty) ∧ ty ∈ l.typeNames) →
      ∀ o ∈ argumentOccurrences l bs xs ps, o.sort.baseNames ⊆ l.typeNames := by
  induction xs with
  | nil => intro ps; cases ps <;> simp [argumentOccurrences]
  | cons x xs ih =>
    intro ps psKnown o mem
    cases ps with
    | nil => cases mem
    | cons p tail =>
      obtain ⟨nm,ty,rfl,h⟩ := psKnown p List.mem_cons_self
      rw [argumentOccurrences] at mem
      rcases List.mem_append.mp mem with first | later
      · exact children x List.mem_cons_self (.base ty) (by simpa [TypeExpr.baseNames] using h) o first
      · exact ih (fun y mem => children y (List.mem_cons_of_mem _ mem)) tail (fun p mem => psKnown p (List.mem_cons_of_mem _ mem)) o later

private theorem occurrence_sorts (l : LanguageDef.Source) (valid : l.validate = []) (base : BaseGrammar l)
    (bs : List TypeExpr) {p : Pattern} (ordinary : FirstOrder p) :
    ∀ t : TypeExpr, t.baseNames ⊆ l.typeNames → ∀ o ∈ occurrences l bs t p, o.sort.baseNames ⊆ l.typeNames := by
  induction ordinary with
  | metavariable x =>
    intro t decl o mem; obtain rfl := List.mem_singleton.mp mem; exact decl
  | constructor h xs _ ih =>
    intro t decl o mem
    rw [occurrences] at mem
    split at mem
    · rename_i g found
      have inside := List.mem_of_find?_eq_some (show l.terms.find? _ = some g from found)
      apply argument_sorts l bs xs ih g.params _ o mem
      intro p inPs
      obtain ⟨n,ty,rfl⟩ := base g inside p inPs
      exact ⟨n,ty,rfl,LanguageDef.Source.termParam_baseName_mem_of_validate_eq_nil l valid g inside _ inPs ty (by simp [TermParam.typeExpr,TypeExpr.baseNames])⟩
    · cases mem

private theorem inferred_declared {l : LanguageDef.Source} (valid : l.validate = []) (base : BaseGrammar l) {r : RewriteRule}
    (mem : r ∈ l.rewrites) (a : FirstOrder r.left) (b : FirstOrder r.right) (t : TypeExpr) (names : t.baseNames ⊆ l.typeNames) :
    ∀ e ∈ positionContext l t r, e.2.baseNames ⊆ l.typeNames := by
  have old := LanguageDef.Source.validateRewrite_eq_nil_of_validate_eq_nil l valid r mem
  simp only [LanguageDef.Source.validateRewrite,List.append_eq_nil_iff] at old
  intro e member
  rcases List.mem_append.mp member with initial | added
  · have good := List.flatMap_eq_nil_iff.mp old.1.1.1.1.1 e initial
    exact (LanguageDef.Source.validateTypeExpr_eq_nil_iff ..).mp good
  · obtain ⟨n,ty⟩ := e
    have lookup := ((FreeTypeContext.entriesOn_mem_iff _ _ n ty).mp added).2
    split at lookup
    · contradiction
    · obtain ⟨o,found,rfl⟩ := Option.map_eq_some_iff.mp lookup
      rcases List.mem_append.mp (List.mem_of_find?_eq_some found) with left | right
      · exact occurrence_sorts l valid base [] a t names o left
      · exact occurrence_sorts l valid base [] b t names o right

private theorem changed_context {l : LanguageDef.Source} (valid : l.validate = []) {r : RewriteRule}
    (mem : r ∈ l.rewrites) {ctx : List (String × TypeExpr)} (types : ∀ e ∈ ctx, e.2.baseNames ⊆ l.typeNames)
    (extendsNames : r.typeContext ⊆ ctx)
    (used : ∀ e ∈ ctx, e.1 ∈ r.left.freeFvarNames) :
    LanguageDef.Source.validateRewrite l {r with typeContext := ctx} = [] := by
  have original := LanguageDef.Source.validateRewrite_eq_nil_of_validate_eq_nil l valid r mem
  simp only [LanguageDef.Source.validateRewrite,List.append_eq_nil_iff] at original ⊢
  refine ⟨⟨⟨⟨⟨?_,original.1.1.1.1.2⟩,original.1.1.1.2⟩,original.1.1.2⟩,original.1.2⟩,?_⟩
  · exact List.flatMap_eq_nil_iff.mpr (fun e inside => (LanguageDef.Source.validateTypeExpr_eq_nil_iff ..).mpr (types e inside))
  · have wild := original.2
    simp only [LanguageDef.Source.validateRulePatterns,List.append_eq_nil_iff] at wild ⊢
    refine ⟨⟨⟨⟨wild.1.1.1.1,?_⟩,wild.1.1.2⟩,?_⟩,wild.2⟩
    · apply List.flatMap_eq_nil_iff.mpr
      intro x inside
      have prior := List.flatMap_eq_nil_iff.mp wild.1.1.1.2 x inside
      by_cases localName : x ∈ r.typeContext.map Prod.fst
      · have kept := List.map_subset (f := Prod.fst) extendsNames localName
        simp [kept]
      · rw [Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp localName)] at prior
        by_cases hit : x ∈ l.terms.map GrammarRule.label
        · rw [List.contains_iff_mem.mpr hit] at prior
          contradiction
        · rw [Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hit)]
          rfl
    · apply List.filterMap_eq_nil_iff.mpr
      intro e inside
      simp [LanguageDef.Source.patternFvarNames,used e inside]

/-- Every variable sort added from the actual typed positions is already a
declared sort. Completed variable declarations preserve validation. -/
theorem valid_positions (l : LanguageDef.Source) (valid : l.validate = []) (base : BaseGrammar l)
    (fo : FirstOrderRows l) (t : TypeExpr) (declared : t.baseNames ⊆ l.typeNames)
    (bound : ∀ r ∈ l.rewrites, (r.typeContext.map Prod.fst).Nodup ∧ r.typeContext.map Prod.fst ⊆ r.left.freeFvarNames ∧
      r.right.freeFvarNames ⊆ r.left.freeFvarNames) : (typeRows l (positionContext l t)).validate = [] := by
  let result := typeRows l (positionContext l t)
  have names : (result.rewrites.map RewriteRule.name) = l.rewrites.map RewriteRule.name := by simp [result,typeRows,List.map_map,Function.comp_def]
  apply LanguageDef.Source.validate_eq_nil_of_rows result (LanguageDef.Source.typeNames_nodup_of_validate_eq_nil l valid)
    (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil l valid) (LanguageDef.Source.equationNames_nodup_of_validate_eq_nil l valid)
    (names ▸ LanguageDef.Source.rewriteNames_nodup_of_validate_eq_nil l valid)
  · exact LanguageDef.Source.validateTerm_eq_nil_of_validate_eq_nil l valid
  · exact LanguageDef.Source.validateEquation_eq_nil_of_validate_eq_nil l valid
  · intro new_ added
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp added
    obtain ⟨d,a,b⟩ := fo r mem
    obtain ⟨distinct,ins,used⟩ := bound r mem
    have checked := position_bound l t d distinct ins used
    apply changed_context valid mem (inferred_declared valid base mem a b t declared)
    · exact fun _ h => List.mem_append_left _ h
    intro e h
    apply checked.supplied e
    simpa [instanceContext,premiseContext,bodyLocalNames,d] using h

#print axioms valid_positions
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
