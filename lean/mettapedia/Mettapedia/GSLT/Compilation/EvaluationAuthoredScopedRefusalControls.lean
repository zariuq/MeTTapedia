module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRefusals
public import Mettapedia.GSLT.Compilation.EvaluationTextualScopedUse
public meta import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRefusals
public meta import Mettapedia.GSLT.Compilation.EvaluationTextualScopedUse

/-! # Several source coverage gaps in one ordered inventory -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule.RefusalControls
open Mettapedia.OSLF.MeTTaIL
open Syntax

private def scan : Option (List AdmissionIssue × Bool) := do
  let e ← (ModuleProgram.read [] TextControls.ConstructedUse.module).toOption
  let l := effective e.language
  let r ← l.rewrites.head?
  let condition := {r with name := "RequiresPermit",premises := [.relationQuery "permit" []]}
  let orphan := {r with name := "UndeclaredHeads",left := .apply "Ghost" [],right := .apply "Ghost" []}
  let badOutput := {r with name := "UndeclaredResult",right := match r.right with | .apply _ args => .apply "Ghost" args | t => t}
  let all := {l with «rewrites» := [condition,r,orphan,badOutput]}
  return (admissionIssues all,(buildRows all).toOption.isNone)

#guard scan == some ([.refused 0 (.base "Proc") .premises,.noSort 2,.refused 3 (.base "Proc") .outputSchema],true)
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule.RefusalControls
