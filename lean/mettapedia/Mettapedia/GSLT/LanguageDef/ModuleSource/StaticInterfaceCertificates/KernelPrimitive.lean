module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.KernelPrimitiveInference
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticApplication

import all Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.KernelPrimitiveInference
import all Mettapedia.GSLT.LanguageDef.ModuleSource.StaticApplication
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

/-! # The nested positive interface in the authored LeanExport to Megalodon bridge

`ReadingOver` passes the instantiated Megalodon kernel to `LeanExport.AST`,
whose parameter is declared as `KernelPrim.Prim`. The two elaborated programs
contain the same primitive declarations in the same relative order. Extra
Megalodon reductions and the external identity relation remain available
in the larger program.
-/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 32768
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls.LeanExportToMegalodonView.Primitive
open Mettapedia.OSLF.MeTTaIL.Syntax

private theorem program_of_view {name : String} {v : Value} {l : LanguageDef.Source} {sigs : List LogicRelationDecl}
    (h : (elaborateValue name v).toOption.map (fun x => (x.1,x.2.1.relationDeclarations)) = some (l,sigs)) :
    ∃ x, elaborateValue name v = .ok x ∧ x.1 = l ∧ x.2.1.relationDeclarations = sigs := by
  cases e : elaborateValue name v with
  | error err => simp [e,Except.toOption] at h
  | ok x => exact ⟨x,rfl,by simpa [e,Except.toOption] using congrArg (fun p => p.map Prod.fst) h,
        by simpa [e,Except.toOption] using congrArg (fun p => p.map Prod.snd) h⟩

theorem primitive_program : ∃ x, elaborateValue primName required = .ok x ∧ x.1 = primLanguage ∧
    x.2.1.relationDeclarations = [] := by
  apply program_of_view
  rw [CheckedViews.projectedValue _ _ required_arity,prim_represented,
    CheckedViews.ordinary (l := primLanguage) (by rfl),prim_inferred]

theorem kernel_program (n : Nat) : ∃ x, elaborateValue kernelName (supplied n) = .ok x ∧
    x.1 = kernelLanguage ∧ x.2.1.relationDeclarations = kernelRelations := by
  apply program_of_view
  rw [CheckedViews.projectedValue _ _ (supplied_arity n),kernel_represented,
    CheckedViews.ordinary (l := kernelLanguage) (by rfl),kernel_inferred]

theorem includes_primitive : DeclarationInclusion primLanguage kernelLanguage := by
  obtain ⟨sorts,terms,rules⟩ := ordered_declarations
  exact ⟨sorts.subset,terms.subset,List.Subset.refl _,rules.subset⟩

theorem checked (n : Nat) : StaticApplication.PreservesRules primName required (supplied n) := by
  obtain ⟨a,ha,la,sa⟩ := primitive_program
  obtain ⟨b,hb,lb,_⟩ := kernel_program n
  refine ⟨(StaticApplication.metadata_iff ..).mp (by rfl),a,b,ha,hb,?_,?_,?_⟩
  · rw [sa]
    exact List.nil_subset _
  · rw [la]
    rfl
  · rw [la,lb]
    exact includes_primitive

/-- At every fresh instance origin, the actual AST parameter accepts the
kernel through its positive program inclusion. -/
theorem admits_kernel (n : Nat) :
    admitArgument .positiveInclusion "LeanExport.AST" "p" expected (supplied n) = .ok () := by
  apply (StaticApplication.admit_iff ..).mpr
  refine Or.inr ⟨required,?_,checked n⟩
  rw [StaticApplication.generic_nullary formal.2.2.2]
  simp [StateT.run',formal_value,Functor.map,Except.map]

theorem nominal_refuses (n : Nat) :
    admitArgument .nominal "LeanExport.AST" "p" expected (supplied n) =
      .error (.notInstance "LeanExport.AST" "p" primName) := by rfl

theorem static_refuses (n : Nat) :
    admitArgument .staticInclusion "LeanExport.AST" "p" expected (supplied n) =
      .error (.notInstance "LeanExport.AST" "p" primName) := by
  have provenance : (supplied n).instanceOf.contains expected.name = false := rfl
  have runs : (expected.run []).run' 0 = .ok required := by
    simp [StateT.run',formal_value,Functor.map,Except.map]
  have structural : ApplicationPolicy.realizes .staticInclusion expected.name required (supplied n) =
      .ok false := rfl
  simp only [admitArgument,provenance,Bool.false_eq_true,ite_false,
    StaticApplication.generic_nullary formal.2.2.2,runs,bind,Except.bind,structural]
  rfl

theorem reference_step {env s t} (step : Mettapedia.OSLF.MeTTaIL.ReferenceStep.Step env primLanguage s t) :
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.Step env kernelLanguage s t :=
  Mettapedia.OSLF.MeTTaIL.ReferenceStep.step_of_rewrite_inclusion includes_primitive.rewrites step

theorem sorted_step {env free fuel scope ty s t} (step : SortedRewriting.SortedStepAt
    (Mettapedia.OSLF.MeTTaIL.ContextualStep.engineBasePremises env) primLanguage free fuel scope ty s t) :
    SortedRewriting.SortedStepAt (Mettapedia.OSLF.MeTTaIL.ContextualStep.engineBasePremises env)
      kernelLanguage free fuel scope ty s t :=
  SortedRewriting.sortedAt_of_inclusion includes_primitive.terms includes_primitive.rewrites step

end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls.LeanExportToMegalodonView.Primitive

end
