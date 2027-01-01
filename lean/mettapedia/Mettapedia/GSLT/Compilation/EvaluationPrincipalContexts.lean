module

public import Mettapedia.GSLT.Compilation.EvaluationOrdinaryAdmission
import all Mettapedia.GSLT.Compilation.EvaluationOrdinaryAdmission

/-! # Principal variable contexts for constructor-headed first-order rules

A typed rule over a grammar with unique constructor labels has one candidate
at its root. With no premises, its sole reading is the context supplied by
the declared variables and the sorted positions of its two sides.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax
open GeneralFirstOrderProjection (FirstOrder)
open LanguageDef.WellSorted
open LanguageDef.SortedRewriting
open LanguageDef.SchemaSortInference
open LanguageDef.EquationSortInference (rootSorts)
open private ordinary_syntax no_collectors from Mettapedia.GSLT.Compilation.EvaluationOrdinaryAdmission

def positionContext (l : LanguageDef.Source) (t : TypeExpr) (r : RewriteRule) :=
  readingContext (.ofRule r) (pairOccurrences l r.left r.right t)

private theorem one_candidate {l : LanguageDef.Source} (valid : l.validate = []) {r : RewriteRule} {t : TypeExpr} {ctx scope}
    (head : ∃ h args, r.left = .apply h args) (typed : RuleTyping l {r with typeContext := ctx} scope t) :
    ruleCandidates l r = [t] := by
  obtain ⟨h,args,left⟩ := head
  have asHead : ∀ {p : Pattern} {ty : TypeExpr} {mc : MetaContext} {xs : List Pattern} {n : String},
      ScopedHasType l mc [] p ty → p = .apply n xs → ∃ g ∈ l.terms, g.label = n ∧ ty = .base g.category := by
    intro p ty mc xs n evidence matches_
    cases evidence <;> cases matches_
    exact ⟨_,‹_ ∈ _›,rfl,rfl⟩
  obtain ⟨g,member,label,sort⟩ := asHead typed.left left
  have inSet : ∀ ty, ty ∈ ruleCandidates l r ↔ ty = t := by
    intro ty
    simp only [ruleCandidates,left,rootSorts,Option.getD_some,List.mem_eraseDups,List.mem_filterMap]
    constructor
    · rintro ⟨k,inside,prod⟩
      split at prod
      · rename_i same
        have key : k = g := List.inj_on_of_nodup_map (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil l valid) inside member (same.trans label.symm)
        subst k; exact (Option.some.inj prod).symm.trans sort.symm
      · cases prod
    · rintro rfl; exact ⟨g,member,by simp [label,sort]⟩
  have distinct := LanguageDef.LanguageSortInference.nodup_eraseDups ((rootSorts l r.typeContext r.left).getD [])
  change (ruleCandidates l r).Nodup at distinct
  cases result : ruleCandidates l r with
  | nil => exact False.elim (by have z := (inSet t).mpr rfl; rw [result] at z; cases z)
  | cons a xs =>
    rw [result] at inSet distinct
    have eq := (inSet a).mp List.mem_cons_self
    subst a
    cases xs with
    | nil => rfl
    | cons b ys =>
      have same := (inSet b).mp (List.mem_cons_of_mem _ List.mem_cons_self)
      subst b; exact False.elim ((List.nodup_cons.mp distinct).1 List.mem_cons_self)

theorem covered_first_order {r : RewriteRule} (quiet : r.premises = []) (a : FirstOrder r.left) (b : FirstOrder r.right)
    (sigs : List LogicRelationDecl) : ∀ x ∈ (Schema.ofRule r).variables, x ∈ (Schema.ofRule r).anchored (signatureSorts sigs) := by
  intro x mem
  simp [Schema.variables,Schema.ofRule,quiet] at mem
  simp [Schema.anchored,Schema.ofRule,quiet,premisesAnchors,plainVariables,
    (ordinary_syntax r.left a).1,(ordinary_syntax r.left b).1]
  tauto

/-- Under ordinary first-order typing, the full public relational inference
returns the independently computed context of source positions. It does so
for every number of constructors and sorted variables. -/
theorem infer_positions_of_choice {l : LanguageDef.Source} (choice : CollectionChoiceDeterministic l) (valid : l.validate = []) {r : RewriteRule}
    {t : TypeExpr} {ctx : List (String × TypeExpr)} {scope : LanguageDef.EquationSemantics.BinderScope}
    (quiet : r.premises = []) (lhs : FirstOrder r.left) (rhs : FirstOrder r.right)
    (head : ∃ h args, r.left = .apply h args) (typed : RuleTyping l {r with typeContext := ctx} scope t)
    (keeps : ∀ n ty, FreeTypeContext.ofList r.typeContext n = some ty → FreeTypeContext.ofList ctx n = some ty) :
    inferRuleTypeContext l [] r = .ok (positionContext l t r) := by
  have schema := schemaTyping_of_ruleTyping (signatures := []) typed (fun p mem => by rw [quiet] at mem; cases mem)
  have contextEq : premiseContext {r with typeContext := ctx} = ctx := by simp [premiseContext,quiet]
  rw [contextEq] at schema
  obtain ⟨found,ins,_⟩ := readingsAt_typed valid choice (relationSorts := signatureSorts []) (fun _ _ h => h)
    (covered_first_order quiet lhs rhs []) (fun n _ ty ok => keeps n ty ok) schema
  let positions := pairOccurrences l r.left r.right t
  change .ok found ∈ readingsAt l (signatureSorts []) (.ofRule r) t at ins
  have exactList : readingsAt l (signatureSorts []) (.ofRule r) t = [checkReading (.ofRule r) positions] := by
    simp [readingsAt,Schema.ofRule,quiet,premisesReadings,Except.bind,positions]
  have ok := (List.mem_singleton.mp (exactList ▸ ins)).symm
  have returned : found = positionContext l t r := by
    unfold checkReading at ok
    split at ok
    · split at ok <;> contradiction
    · split at ok
      · contradiction
      · exact (Except.ok.inj ok).symm
  rw [inferRuleTypeContext,one_candidate valid head typed]
  simp [inferTypeContext,readings,attempts,exactList,ok,returned,Except.toOption]

theorem infer_positions {l : LanguageDef.Source} (base : BaseGrammar l) (valid : l.validate = []) {r : RewriteRule}
    {t : TypeExpr} {ctx : List (String × TypeExpr)} {scope : LanguageDef.EquationSemantics.BinderScope}
    (quiet : r.premises = []) (lhs : FirstOrder r.left) (rhs : FirstOrder r.right)
    (head : ∃ h args, r.left = .apply h args) (typed : RuleTyping l {r with typeContext := ctx} scope t)
    (keeps : ∀ n ty, FreeTypeContext.ofList r.typeContext n = some ty → FreeTypeContext.ofList ctx n = some ty) :
    inferRuleTypeContext l [] r = .ok (positionContext l t r) :=
  infer_positions_of_choice (collectionChoiceDeterministic_of_check (language := l) (no_collectors l base "").1)
    valid quiet lhs rhs head typed keeps

#print axioms infer_positions
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
