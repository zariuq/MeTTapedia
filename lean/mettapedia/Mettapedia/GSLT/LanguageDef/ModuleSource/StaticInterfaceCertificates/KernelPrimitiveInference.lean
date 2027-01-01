module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.KernelPrimitiveSyntax

import all Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.KernelPrimitiveSyntax
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Lemmas
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.String.PosRaw
import all Init.Data.String.Bootstrap
import all Init.Data.String.Termination
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # Checking relation and variable sort inference for the primitive kernel interface -/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 32768
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls.LeanExportToMegalodonView.Primitive
open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.CoreReduction

private theorem fixed {l : LanguageDef.Source} {sigs : List LogicRelationDecl}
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

end
