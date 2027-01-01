module

public import Mettapedia.GSLT.Compilation.EvaluationBindingOrdinaryValidation

/-! # Formation of the emitted unary binder and empty-continuation rows

The body register is declared at the abstraction's codomain; the outer
continuation has its generated sort. The anonymous binder introduces no
display name and both output registers occur on the matched side.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Spec Machine)
open LanguageDef.WellSorted
open LanguageDef.RewriteValidationCertificate
open SourceInventory
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource (outer_refs)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource (parameter_names valid_ordered_row)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (ref_head)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueSorts (control_member)

theorem unary_row_valid (exit : ValueSorts.Exit) {m : Machine} {c : Code} (em : emit m = .ok c)
    {g : GrammarRule} (source : g ∈ m.language.terms) {p : TermParam} (field : g.params = [p])
    {dom cod : TypeExpr} (arrow : parameterType? p = some (.arrow dom cod)) :
    let n := layout m.language
    (rowPresentation m.language m.spec).validateRewrite (ValueSorts.sortedFor exit n g.category g.label cod) = [] := by
  let l := m.language
  let n := layout l
  let sig := rowPresentation l m.spec
  let x := register n.forbidden 1 (argName 0)
  let k := register n.forbidden 1 "continuation"
  have home := LanguageDef.Source.termCategory_mem_of_validate_eq_nil l m.admitted.valid g source
  have knownK := continuation_sort_declared m.spec home
  have inParams : p ∈ g.params := field ▸ List.mem_cons_self
  have declared : cod.baseNames ⊆ sig.typeNames := fun v mem =>
    parameter_declared (s := m.spec) m.admitted.valid (original_member source) inParams (parameter_names arrow (List.mem_append_right _ mem))
  have codHead : (g.label,1) ∈ constructorSignatures sig :=
    List.mem_map.mpr ⟨g,original_member source,by simp [field]⟩
  have control (h) (inside : h ∈ [n.eval g.category,exit.target n g.category]) : (h,2) ∈ constructorSignatures sig :=
    List.mem_map.mpr ⟨_,control_member exit m.spec home inside,rfl⟩
  have inner : (Pattern.apply g.label [.lambda none (.fvar x)]).constructorRefs ⊆ constructorSignatures sig := by
    intro ref mem
    rcases List.mem_cons.mp (ref_head _ _ mem) with same | none
    · exact same ▸ codHead
    · cases none
  have terms : constructors c = sig.terms := actual_constructors em
  have freshX : x ∉ constructorLabels sig := by
    have positive : 0 < g.params.length := by simp [field]
    have f := emitted_operand_fresh (show emitFor m.language m.spec false = .ok c from em) source (⟨0,positive⟩ : Fin g.params.length)
    simpa [terms,constructorLabels,field,x,n,l] using f
  have freshK : k ∉ constructorLabels sig := by
    have f := emitted_continuation_fresh (show emitFor m.language m.spec false = .ok c from em) 1
    simpa only [k,constructorLabels,terms] using f
  let r := ValueSorts.sortedFor exit n g.category g.label cod
  change sig.validateRewrite r = []
  apply validateRewrite_eq_nil (DeclarationKeys.distinct_term_headers _ _ m.admitted.valid)
  constructor
  · intro e mem a used
    change e ∈ [(k,TypeExpr.base (n.kont g.category)),(x,cod)] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · obtain rfl := List.mem_singleton.mp used; exact knownK
    · exact declared used
  · intro _ empty; cases empty
  · exact outer_refs (control _ List.mem_cons_self) inner
  · exact outer_refs (control _ (List.mem_cons_of_mem _ List.mem_cons_self)) inner
  · intro _ empty; cases empty
  · rfl
  · intro a mem _
    change a ∈ ((LanguageDef.Source.patternFvarNames [] (ValueDeclaration.side (n.eval g.category) g.label x k) ++
      LanguageDef.Source.patternFvarNames [] (ValueDeclaration.side (exit.target n g.category) g.label x k)) ++ []).eraseDups at mem
    simp [ValueDeclaration.side,LanguageDef.Source.patternFvarNames,Pattern.freeFvarNames] at mem
    rcases mem with h | h | h | h <;> subst a <;> assumption
  · intro a mem; cases mem
  · intro e mem _
    change e ∈ [(k,TypeExpr.base (n.kont g.category)),(x,cod)] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact freshK
    · exact freshX
  · intro a mem
    change a ∈ (LanguageDef.Source.patternFvarNames [] (ValueDeclaration.side (n.eval g.category) g.label x k)) ++ []
    change a ∈ (LanguageDef.Source.patternFvarNames [] (ValueDeclaration.side (exit.target n g.category) g.label x k)).eraseDups at mem
    simpa [ValueDeclaration.side,LanguageDef.Source.patternFvarNames,Pattern.freeFvarNames] using mem

theorem halt_valid {m : Machine} {c : Code} (em : emit m = .ok c) {t : String}
    (home : t ∈ m.language.typeNames) :
    (rowPresentation m.language m.spec).validateRewrite (haltRule (layout m.language) t) = [] := by
  let sig := rowPresentation m.language m.spec
  let n := layout m.language
  let r := haltRule n t
  have w : RowWitness sig (.base n.state) r := halt_witness home
  have terms : constructors c = sig.terms := actual_constructors em
  have fresh : n.haltVariable ∉ constructorLabels sig := by
    have f := emitted_halt_fresh (show emitFor m.language m.spec false = .ok c from em)
    simpa only [constructorLabels,terms] using f
  have names : ∀ a ∈ r.left.freeFvarNames, a ∉ constructorLabels sig := by
    intro x h
    obtain rfl : x = n.haltVariable := by simpa [r,haltRule,controlRule,Pattern.freeFvarNames] using h
    exact fresh
  have first : GeneralFirstOrderProjection.FirstOrder r.left := by
    apply GeneralFirstOrderProjection.FirstOrder.constructor
    simp [GeneralFirstOrderProjection.FirstOrder.metavariable,GeneralFirstOrderProjection.FirstOrder.constructor]
  have last : GeneralFirstOrderProjection.FirstOrder r.right := by
    apply GeneralFirstOrderProjection.FirstOrder.constructor
    simp [GeneralFirstOrderProjection.FirstOrder.metavariable]
  have types (e) (mem : e ∈ r.typeContext) : e.2.baseNames ⊆ sig.typeNames := by
    obtain rfl := List.mem_singleton.mp mem
    intro x inside
    obtain e : x = t := List.mem_singleton.mp inside
    subst x
    change t ∈ ((DeclarationKeys.allTypes m.language ++ _).map TypeDecl.name)
    simp only [DeclarationKeys.allTypes,List.map_append,List.mem_append]
    exact .inl (.inl home)
  exact valid_ordered_row (DeclarationKeys.distinct_term_headers _ _ m.admitted.valid) w rfl first last names types
    (fun e mem => w.declared (List.mem_map_of_mem (f := Prod.fst) mem))

#print axioms unary_row_valid
#print axioms halt_valid
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
