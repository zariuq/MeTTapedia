import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.KernelPrimitiveSyntax

/-! # Checking relation and variable sort inference for the primitive kernel interface -/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 32768
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls.LeanExportToMegalodonView.Primitive
open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.CoreReduction

private theorem fixed {l : LanguageDef} {sigs : List LogicRelationDecl}
    (empty : l.equations = []) (relations : LanguageSortInference.inferLanguageSignatures l [] = .ok sigs)
    (sorted : l.rewrites.mapM (inferRuleSort l sigs) = .ok l.rewrites)
    (admitted : LogicExtension.LogicProgram.AdmissibleFor (sigs.map .relation) l = true)
    (binders : l.rewrites.mapM (CheckedBindingRead.rewrite sigs (canonicalGrammar l)) = .ok l.rewrites) :
    CheckedViews.inferOutput l = some (l,sigs) := by
  have eqs : inferEquationSorts l sigs = .ok l := by
    rcases l with ⟨nm,ds,ts,es,rs⟩
    change es = [] at empty
    subst es
    rfl
  have rules : inferRuleSorts l sigs = .ok l := by
    simp [inferRuleSorts,sorted,bind,Except.bind,pure,Except.pure]
  have decls : LogicExtension.LogicProgram.relationDeclarations (sigs.map .relation) = sigs := by
    simp [LogicExtension.LogicProgram.relationDeclarations,List.filterMap_map]
  have binding : CheckedBindingRead.install sigs l = .ok l := by
    simp only [CheckedBindingRead.install,binders,bind,Except.bind,empty,List.mapM_nil,pure,Except.pure]
    rw [← empty]
  simp [CheckedViews.inferOutput,inferSorts,relations,eqs,rules,admitted,decls,binding,Except.toOption]

theorem prim_inferred : CheckedViews.inferOutput primLanguage = some (primLanguage,[]) := by rfl

theorem kernel_inferred : CheckedViews.inferOutput kernelLanguage = some (kernelLanguage,kernelRelations) := by
  apply fixed (by rfl)
  · rfl
  · rfl
  · rfl
  · rfl
end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls.LeanExportToMegalodonView.Primitive
