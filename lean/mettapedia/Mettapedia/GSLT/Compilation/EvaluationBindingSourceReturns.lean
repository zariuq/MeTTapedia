module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceReader
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceFrames
import all Mettapedia.GSLT.Compilation.EvaluationMachineLowering

/-! # The return instruction in the represented binding evaluator -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource

open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open Control.AuthoredEvaluation (Spec)
open LanguageDef.ModuleSource
open SourceInventory
open private params_found from Mettapedia.GSLT.Compilation.EvaluationBindingSourceFrames
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (var_)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (app)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (sortCtors)

theorem represent_halt {l : LanguageDef.Source} (s : Spec) {sort : String} (valid : l.validate = [])
    (decl : sort ∈ l.typeNames) :
    representRow (rowPresentation l s) (haltRule (layout l) sort) = haltRule (layout l) sort := by
  let n := layout l
  let sig := rowPresentation l s
  have unique := DeclarationKeys.distinct_term_headers l s valid
  have found {r : GrammarRule} (mem : r ∈ sortCtors n sort) : paramsOf sig r.label = r.params :=
    params_found unique (fixed_member decl mem)
  have readRet : paramsOf sig (n.ret sort) = [baseParam "term" sort,baseParam "kont" (n.kont sort)] :=
    found (r := constructorRow (n.ret sort) n.state _) (by simp [sortCtors])
  have readDone : paramsOf sig (n.done_ sort) = [baseParam "term" sort] :=
    found (r := constructorRow (n.done_ sort) n.state _) (by simp [sortCtors])
  have retHead : n.ret sort ≠ Pattern.evalHead := by
    intro eq
    have inside : '_' ∈ (n.ret sort).toList := by simp [Layout.ret,String.toList_append]
    rw [eq] at inside
    cases (by decide : '_' ∉ Pattern.evalHead.toList) inside
  have doneHead : n.done_ sort ≠ Pattern.evalHead := by
    intro eq
    have inside : '_' ∈ (n.done_ sort).toList := by simp [Layout.done_,String.toList_append]
    rw [eq] at inside
    cases (by decide : '_' ∉ Pattern.evalHead.toList) inside
  have haltHead : n.halt sort ≠ Pattern.evalHead := by
    intro eq
    have inside : '_' ∈ (n.halt sort).toList := by simp [Layout.halt,String.toList_append]
    rw [eq] at inside
    cases (by decide : '_' ∉ Pattern.evalHead.toList) inside
  change representRow sig (haltRule n sort) = haltRule n sort
  simp [representRow,haltRule,controlRule,app,var_,value,etaLongRule,etaLong,etaArguments,
    retHead,doneHead,haltHead,readRet,readDone,baseParam,slotDepth,wrapBinders,
    bindNamesRule,bindNames,explicitSubstRule,explicitSubst,applicationOf,CollectionLiteralKinds.rekindRule,
    CollectionLiteralKinds.rekind,CollectionLiteralKinds.rekindArguments]

/-- At every declared root the original return instruction occurs unchanged
in the applied reader's table. Its only output at an empty continuation
is the same guest term with the final tag. -/
theorem represented_return_fires {l : LanguageDef.Source} {s : Spec} {sort : String}
    (valid : l.validate = []) (empty : l.equations = []) (quiet : ∀ r ∈ l.rewrites, r.premises = [])
    (arity : BinderArity.first? l = none) (params : ∀ o ∈ l.terms, ∀ q ∈ o.params, BindingParameter q)
    (base : BaseSlotsFor l s) (located : LocatedRootsFor l) (decl : sort ∈ l.typeNames) :
    let n := layout l
    ∃ c repr, emitFor l s false = .ok c ∧ withEntry [] c.module_ CheckedViews.rows = .ok repr ∧
      haltRule n sort ∈ repr.rewrites ∧ ∀ t out,
      Administration.Fires (haltRule n sort) (.apply (n.ret sort) [t,.apply (n.halt sort) []]) out ↔
        out = value n sort t := by
  obtain ⟨c,repr,em,read,_,_,inv⟩ := binding_representation valid empty quiet arity params base located
  refine ⟨c,repr,em,read,?_,Administration.halt_fires_iff (layout l) sort⟩
  rw [inv,emitted_rows em]
  apply List.mem_map.mpr
  refine ⟨haltRule (layout l) sort,?_,represent_halt s valid decl⟩
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem decl)))

#print axioms represented_return_fires
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
