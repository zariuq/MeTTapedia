module

public import Mettapedia.GSLT.Compilation.EvaluationNamedBlocks
public meta import Mettapedia.GSLT.Compilation.EvaluationNamedBlocks
public import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public meta import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public import Mettapedia.GSLT.Control.NamedEvaluationStrategy
public meta import Mettapedia.GSLT.Control.NamedEvaluationStrategy

/-! # The same named strategy follows fields through a signature reorder -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses.NamedControls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.AuthoredEvaluation.Named (Block)
open Control.AuthoredEvaluation.Examples (CallByValue.module)
open scoped LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/examples/evaluation/ReorderedApplication.module"

private def block (fields : List String) : Block :=
  ⟨"ByName","Lambda",[("Lam",1),("Ok",0)],[("App",fields)]⟩
private def atom (s : String) := Pattern.apply s []
private def ok := atom "Ok"
private def lam := Pattern.apply "Lam" [.lambda none ok]
private def app (f x : Pattern) := Pattern.apply "App" [f,x]

private def run (src : LanguageDef.ModuleSource.Module) (fields : List String) (start : Pattern) := do
  let p ← (compileNamed [] src (block fields)).toOption
  let w ← p.load? [(.base "Term",start)]
  return (p.machine.spec.order "App", (w.ask 0 (fun _ => true) .all 2).answers)

#guard run CallByValue.module ["function"] (app lam (app ok ok)) == some ([0],[ok])
#guard run ReorderedApplication.module ["function"] (app (app ok ok) lam) == some ([1],[ok])
#guard run ReorderedApplication.module ["function","argument"] (app (app ok ok) lam) == some ([1,0],[])
#guard run ReorderedApplication.module ["callee"] (app ok lam) == none
#guard run CallByValue.module ["function","function"] (app lam ok) == none

private def ordinary := TermParam.simple "x" (.base "Term")
private def bound := TermParam.abstraction "body" (.base "Term")
#guard (Control.AuthoredEvaluation.Named.field "C" [ordinary,bound,ordinary] "x").toOption.isNone
#guard (Control.AuthoredEvaluation.Named.field "C" [ordinary,bound] "body").toOption.isNone
#guard ((Control.AuthoredEvaluation.Named.field "C" [bound,ordinary] "x").toOption.map Fin.val) == some 1
end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses.NamedControls
