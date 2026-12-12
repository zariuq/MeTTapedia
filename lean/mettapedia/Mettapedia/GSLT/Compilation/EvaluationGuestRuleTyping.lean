module

public import Mettapedia.GSLT.Compilation.EvaluationPublicRowTyping
import all Mettapedia.GSLT.Compilation.EvaluationInsertionHygiene

/-! # Guest admission supplies the types of its contraction wrappers -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax
open GeneralFirstOrderProjection (FirstOrder)
open Control.AuthoredEvaluation (Machine)
open LanguageDef.WellSorted
open LanguageDef.SortedRewriting
open LanguageDef.EquationSortInference (rootSorts)
open Uniform.WellFormedCheck (ruleSorts)
open private variables_disjoint from Mettapedia.GSLT.Compilation.EvaluationInsertionHygiene

theorem rhs_bound {l : LanguageDef} (valid : l.validate = []) {r : RewriteRule} (source : r ∈ l.rewrites)
    (quiet : r.premises = []) : r.right.freeFvarNames ⊆ r.left.freeFvarNames := by
  intro x mem
  have good := LanguageDef.validateRewrite_eq_nil_of_validate_eq_nil l valid r source
  simp only [LanguageDef.validateRewrite,List.append_eq_nil_iff] at good
  have body := good.2
  simp only [LanguageDef.validateRulePatterns,List.append_eq_nil_iff] at body
  have final := List.flatMap_eq_nil_iff.mp body.2 x (by simpa [LanguageDef.patternFvarNames] using mem)
  have no := variables_disjoint valid source (.inr mem)
  by_contra missing
  simp [LanguageDef.patternFvarNames,quiet,no,missing] at final

private theorem candidates_agree {l : LanguageDef} (valid : l.validate = []) {ctx : List (String × TypeExpr)} {p : Pattern}
    {t : TypeExpr} (fo : FirstOrder p) (typed : HasType l (FreeTypeContext.ofList ctx) [] p t) :
    ∀ u ∈ (rootSorts l ctx p).getD [], u = t := by
  cases fo with
  | metavariable x =>
    cases typed with
    | fvar lookup => simp [rootSorts,lookup]
  | constructor h xs _ =>
    cases typed with
    | @constructor _ g _ inside _ _ =>
      intro u mem
      obtain ⟨k,other,eq⟩ := List.mem_filterMap.mp mem
      split at eq
      · rename_i same
        have identical : k = g := List.inj_on_of_nodup_map (LanguageDef.constructorLabels_nodup_of_validate_eq_nil l valid) other inside same
        subst k; exact (Option.some.inj eq).symm
      · cases eq

/-- At each sort the emitter considers for a source occurrence the guest's
certified typing gives both sides that same sort in its authored context. -/
theorem guest_rule_typed {m : Machine} {guest : ModuleProgram.Entry} {supply : List String}
    (admission : SortedExecution.guestChecks m guest supply = true) (canonical : guest.language.eraseBinderMetadata = m.language)
    (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language) {r : RewriteRule} (mem : r ∈ m.language.rewrites)
    {ty : String} (atSort : .base ty ∈ ruleSorts m.language r) :
    (r.typeContext.map Prod.fst).Nodup ∧ r.typeContext.map Prod.fst ⊆ r.left.freeFvarNames ∧
      HasType m.language (FreeTypeContext.ofList r.typeContext) [] r.left (.base ty) ∧
      HasType m.language (FreeTypeContext.ofList r.typeContext) [] r.right (.base ty) ∧ ty ∈ m.language.typeNames := by
  obtain ⟨ctor,inTerms,args,head⟩ := ordinary.headed r mem
  have accepted := List.all_eq_true.mp admission ctor.category (List.mem_eraseDups.mpr (List.mem_map_of_mem (f := GrammarRule.category) inTerms))
  rw [canonical] at accepted
  simp only [Uniform.CompiledGSLT.checks,Uniform.CompiledGSLT.presentationChecks,Bool.and_eq_true] at accepted
  have wf := Uniform.WellFormedCheck.wellFormed_of_check accepted.1.1.1.1.1.1
  obtain ⟨scope,t,match_⟩ := (wf.rules r mem).sorted
  obtain ⟨quiet,a,b⟩ := fo r mem
  have context : instanceContext r = r.typeContext := by simp [instanceContext,premiseContext,bodyLocalNames,quiet]
  have left := (match_.typed.left.forget captureContext_sound).forget
  have right := (match_.typed.right.forget ruleUseContext_sound).forget
  rw [context] at left right
  have same : TypeExpr.base ty = t := by
    rcases List.mem_append.mp (List.mem_eraseDups.mp atSort) with one | two
    · exact candidates_agree m.admitted.valid a left _ (context ▸ one)
    · exact candidates_agree m.admitted.valid b right _ (context ▸ two)
  have outer := candidates_agree m.admitted.valid a left (.base ctor.category)
    (by rw [head]; exact List.mem_filterMap.mpr ⟨ctor,inTerms,by simp⟩)
  have sort := TypeExpr.base.inj (same.trans outer.symm)
  refine ⟨context ▸ match_.distinct,?_,same ▸ left,same ▸ right,sort ▸ LanguageDef.termCategory_mem_of_validate_eq_nil _ m.admitted.valid _ inTerms⟩
  intro x inside
  obtain ⟨e,ins,rfl⟩ := List.mem_map.mp inside
  simpa [quiet] using match_.declaredBound e (context ▸ ins)

#print axioms guest_rule_typed
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
