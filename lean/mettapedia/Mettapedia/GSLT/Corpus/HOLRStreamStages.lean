module

public import Mettapedia.GSLT.Corpus.HOLRStreamComponents
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.Blocks

/-! # The assembled stages of the HOL reader -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 8000000
namespace Mettapedia.GSLT.Corpus.HOLRStream
open Mettapedia.GSLT.LanguageDef.ModuleSource
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.EntryViews
open EntryStages

private def formatRow : Theory := module.theories[0]'(by decide)
private theorem body_read : formatRow.body = pipeline "r" bindings finalCalls := by rfl

private theorem answer :
    (evalExpr ⟨importsOnly,[("r",inputState.1)]⟩ inputState.2 formatRow.body).run (inputState.2+1) =
      .ok finalValue := by
  rw [body_read]
  exact pipeline_runs ⟨importsOnly,[]⟩ inputState.2 "r" start _ _ _ completed


private def fallback : Closure := ⟨"",[],fun _ _ => .error .noEntry⟩
private def formatClosure : Closure := (lookupTheory ⟨allTheories,[]⟩ ["Format"]).toOption.getD fallback
private theorem formatFound : lookupTheory ⟨allTheories,[]⟩ ["Format"] = .ok formatClosure := by rfl

def finalTag (value : Value) := {value with instanceOf := ("HOLRStream.Format" :: value.instanceOf).eraseDups}
def result : Value := finalTag finalValue.1

private def rParam : Param := ⟨"r",["records","Data"]⟩
private def formal : Closure := (lookupTheory ⟨importsOnly,[]⟩ rParam.theory).toOption.getD fallback
private theorem declared : lookupTheory ⟨importsOnly,[]⟩ rParam.theory = .ok formal := by rfl
private theorem made : closure importsOnly "HOLRStream.Format" formatRow = .ok formatClosure := by rfl
private theorem member : inputState.1.instanceOf.contains formal.name = true := by decide +kernel

private theorem callDone : unary allTheories ["Format"] inputState = .ok (result,finalValue.2) := by
  exact StaticInterface.Blocks.unary_found allTheories ["Format"] formatClosure inputState result finalValue.2
    formatFound (created_call importsOnly "HOLRStream.Format" formatRow rParam formal formatClosure
      inputState.1 finalValue.1 inputState.2 finalValue.2 rfl declared made member answer)

private theorem reduced :
    (evalExpr ⟨allTheories,[]⟩ 0 (.apply ["Format"] [inputExpr])).run 0 = .ok (result,finalValue.2) :=
  (unary_eval _ _ _ _ _ _ input_checked).trans callDone

theorem entry_checked : applyTheory library module ["Format"] [inputExpr] = .ok ("HOLRStream.Format",result) := by
  exact applied_theory library module ["Format"] [inputExpr] allTheories formatClosure result finalValue.2
    allTheories_loaded formatFound reduced

private theorem observeCheckedEntry {A : Type} (modules : List (String × «Module»))
    (program : «Module») {path : Path} {args : List Expr} {label : String} {value : Value}
    (selected : program.entry = some (path, args))
    (checked : applyTheory modules program path args = .ok (label, value))
    (read : String → Value → Except Error A) :
    withEntry modules program read = read label value := by
  simp only [withEntry, selected, bind, Except.bind, checked]

/-- Each public projection applies its reader to this same selected instance. -/
theorem with_selected {A : Type} (read : String → Value → Except Error A) :
    withEntry library module read = read "HOLRStream.Format" result := by
  have entry : module.entry = some (["Format"],[inputExpr]) := rfl
  exact observeCheckedEntry library module entry entry_checked read

end Mettapedia.GSLT.Corpus.HOLRStream

