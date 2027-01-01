module

public import Mettapedia.GSLT.Compilation.EvaluationBindingValueInventory
public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceReturns
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadSorts
import all Mettapedia.GSLT.Compilation.EvaluationBindingValueSorts
import all Mettapedia.GSLT.Compilation.EvaluationMachineLowering

/-! # The row sorter for top-level returns in a binding-aware evaluator -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open Control.AuthoredEvaluation (Spec)
open LanguageDef.ModuleSource
open LanguageDef.WellSorted
open LanguageDef.SchemaSortInference
open LanguageDef.EquationSortInference
open SourceInventory
open private unique_read from Mettapedia.GSLT.Compilation.EvaluationBindingValueSorts
open private find_decl complete_reading from Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadSorts
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (sortCtors)

theorem infer_halt_context {l target : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (terms : target.terms = (rowPresentation l s).terms) {ty : String} (decl : ty ∈ l.typeNames)
    (sigs : List LogicRelationDecl) :
    let r := haltRule (layout l) ty
    inferRuleTypeContext target sigs r = .ok r.typeContext := by
  let n := layout l
  let r := haltRule n ty
  let name := n.haltVariable
  let item : Occurrence := ⟨name,[],.base ty⟩
  let closed := constructorRow (n.halt ty) (n.kont ty) []
  let done_ := constructorRow (n.done_ ty) n.state [baseParam "term" ty]
  have get {g : GrammarRule} (inside : g ∈ sortCtors n ty) : constructorRule? target g.label = some g :=
    find_decl (terms ▸ DeclarationKeys.distinct_term_headers l s valid) (terms ▸ fixed_member decl inside)
  have readClosed : constructorRule? target (n.halt ty) = some closed := get (g := closed) (by simp [closed,sortCtors])
  have readDone : constructorRule? target (n.done_ ty) = some done_ := get (g := done_) (by simp [done_,sortCtors])
  have reps : (n.ret ty) ∈ [n.eval ty,n.ret ty] := by simp
  have readRet := ValueSorts.control_lookup s valid terms decl reps
  have root := ValueSorts.control_root_sorts s valid terms decl reps r.typeContext [.fvar name,.apply (n.halt ty) []]
  have one : ruleCandidates target r = [.base n.state] := by
    change ((rootSorts target r.typeContext (.apply (n.ret ty) [.fvar name,.apply (n.halt ty) []])).getD []).eraseDups = _
    rw [root]; rfl
  have occurrences_ : pairOccurrences target r.left r.right (.base n.state) = [item,item] := by
    change (occurrences target [] (.base n.state) (.apply (n.ret ty) [.fvar name,.apply (n.halt ty) []])) ++
      (occurrences target [] (.base n.state) (.apply (n.done_ ty) [.fvar name])) = _
    simp [occurrences,readRet,readDone,readClosed,n,done_,closed,constructorRow,ValueSorts.controlCtor,
      argumentOccurrences,baseParam,parameterType?,item]
  apply unique_read (sigs := sigs) one rfl
  apply complete_reading
  · intro x mem
    have vars : (Schema.ofRule r).variables = [name] := by
      simp [Schema.variables,Schema.ofRule,r,name,haltRule,controlRule,value,Pattern.freeFvarNames,
        List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]
    obtain rfl := List.mem_singleton.mp (vars ▸ mem)
    simp [r,name,haltRule,controlRule,FreeTypeContext.ofList]
  · intro e mem
    rw [occurrences_] at mem
    obtain rfl : e = item := by simpa using mem
    simp [r,name,item,haltRule,controlRule,FreeTypeContext.ofList]

/-- Every top-level return, at every source sort, passes sort inference after
representation. No restriction on unrelated guest rewrites is needed. -/
theorem infer_represented_halt {l target : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (terms : target.terms = (rowPresentation l s).terms) {ty : String} (decl : ty ∈ l.typeNames)
    (sigs : List LogicRelationDecl) :
    inferRuleSort target sigs (representRow (rowPresentation l s) (haltRule (layout l) ty)) =
      .ok (haltRule (layout l) ty) := by
  rw [represent_halt s valid decl,inferRuleSort,infer_halt_context s valid terms decl sigs]

#print axioms infer_represented_halt
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
