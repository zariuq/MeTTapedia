module

public import Mettapedia.GSLT.Compilation.EvaluationPrincipalContexts

/-! # Scopes and distinct variables of ordinary rule contexts -/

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
open LanguageDef.EquationSemantics (BinderScope)

private theorem ordinary_locations (l : LanguageDef.Source) (bs : List TypeExpr) {p : Pattern} (ordinary : FirstOrder p) :
    ∀ t, ∀ o ∈ occurrences l bs t p, o.binders = bs := by
  induction ordinary with
  | metavariable x =>
    intro t o mem
    have := List.mem_singleton.mp mem
    subst o; rfl
  | constructor h xs forms children =>
    have inner : ∀ (ps : List TermParam), ∀ o ∈ argumentOccurrences l bs xs ps, o.binders = bs := by
      induction xs with
      | nil => intro ps; cases ps <;> simp [argumentOccurrences]
      | cons x xs ih =>
        intro ps o mem
        cases ps with
        | nil => cases mem
        | cons p ps =>
          rw [argumentOccurrences] at mem
          rcases List.mem_append.mp mem with first | later
          · cases t : parameterType? p with
            | none => rw [t] at first; cases first
            | some ty => rw [t] at first; exact children x List.mem_cons_self ty o first
          · apply ih (fun y mem => forms y (List.mem_cons_of_mem _ mem)) (fun y mem => children y (List.mem_cons_of_mem _ mem)) ps o later
    intro t o mem
    rw [occurrences] at mem
    split at mem
    · exact inner _ _ mem
    · cases mem

/-- On ordinary syntax the occurrence-derived capture scope is empty,
regardless of the variable names or the number of sorted positions. -/
theorem scope_empty (l : LanguageDef.Source) {r : RewriteRule} (t : TypeExpr) (left : FirstOrder r.left)
    (right : FirstOrder r.right) : Uniform.WellFormedCheck.ruleScope l r t = BinderScope.empty := by
  funext x
  unfold Uniform.WellFormedCheck.ruleScope scopeOf
  split
  · rename_i o found
    rcases List.mem_append.mp (List.mem_of_find?_eq_some found) with one | two
    · exact ordinary_locations l [] left t o one
    · exact ordinary_locations l [] right t o two
  · rfl

private theorem names_sublist (assign : FreeTypeContext) (xs : List String) : ((assign.entriesOn xs).map Prod.fst).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    cases h : assign x with
    | none => simpa [FreeTypeContext.entriesOn,h] using ih.cons x
    | some t => simpa [FreeTypeContext.entriesOn,h] using ih.cons_cons x

/-- Completing declarations from typed occurrences preserves unique names.
When both sides and the declarations use only redex variables, the reader
introduces no variable requiring a new supply. -/
theorem position_bound (l : LanguageDef.Source) (t : TypeExpr) {r : RewriteRule} (quiet : r.premises = [])
    (original : (r.typeContext.map Prod.fst).Nodup) (inputs : r.typeContext.map Prod.fst ⊆ r.left.freeFvarNames)
    (outputs : r.right.freeFvarNames ⊆ r.left.freeFvarNames) : BoundContext {r with typeContext := positionContext l t r} := by
  let sch := Schema.ofRule r
  let positions := pairOccurrences l r.left r.right t
  let supply : FreeTypeContext := fun n => if (FreeTypeContext.ofList r.typeContext n).isSome then none else firstSort positions n
  let additional := supply.entriesOn sch.variables
  have ctx : instanceContext {r with typeContext := positionContext l t r} = r.typeContext ++ additional := by
    simp [instanceContext,premiseContext,bodyLocalNames,quiet,positionContext,readingContext,sch,supply,additional,positions,Schema.ofRule]
  have sub := names_sublist supply sch.variables
  have origVars : sch.variables.Nodup := LanguageDef.LanguageSortInference.nodup_eraseDups _
  constructor
  · rw [ctx,List.map_append]
    refine List.nodup_append.mpr ⟨original,sub.nodup origVars,?_⟩
    rintro a orig b fresh rfl
    obtain ⟨⟨k,ty⟩,added,eq⟩ := List.mem_map.mp fresh
    change k = _ at eq
    subst k
    have found := ((FreeTypeContext.entriesOn_mem_iff supply sch.variables _ _).mp added).2
    simp [supply,ofList_isSome_of_mem orig] at found
  · intro e mem
    rw [ctx] at mem
    rcases List.mem_append.mp mem with old | new_
    · exact inputs (List.mem_map_of_mem (f := Prod.fst) old)
    · have key := sub.subset (List.mem_map_of_mem (f := Prod.fst) new_)
      simp [sch,Schema.variables,Schema.ofRule,quiet] at key
      exact key.elim id (fun h => outputs h)

#print axioms scope_empty
#print axioms position_bound
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
