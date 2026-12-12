module

public import Mettapedia.GSLT.Compilation.EvaluationLocalControlRepresentation
public meta import Mettapedia.GSLT.Compilation.EvaluationLocalControlRepresentation
public import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public meta import Mettapedia.GSLT.Control.AuthoredEvaluationExamples

/-! # Right-to-left evaluation of an application beside its binding constructor -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.LocalControlExamples
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation
open LanguageDef.ModuleSource
open SourceInventory

/-- Look up all three application instructions in the public reader and
check the selected operand and frame at each stage. The lambda value row
in that very grammar exposes the boundary of the fixed-point theorem. -/
def rightFirst : Option (List String × Bool × Bool × Bool) := do
  let spec := "(evaluation (values \"Lam\" \"Ok\") (strict \"App\" 1 0))"
  let m ← (deriveModule [] Examples.CallByValue.module spec).toOption
  let c ← (emit m).toOption
  let reading ← (withEntry [] c.module_ CheckedViews.rows).toOption
  let n := layout m.language
  let sig := rowPresentation m.language m.spec
  let g ← m.language.terms.find? fun row => row.label == "App"
  let rules := controlRules n m.spec g (slots m.spec g)
  let [enter,next,done_] := rules | none
  let originals ← rules.mapM fun row => reading.rewrites.find? fun candidate => candidate.name == row.name
  let f := Pattern.fvar "operand0"
  let x := Pattern.fvar "operand1"
  let k := Pattern.fvar "continuation"
  let focus₁ := packFrame n "App" 0 [f] k
  let focus₀ := packFrame n "App" 1 [x] k
  let action (tag : String) (term frame : Pattern) := Pattern.apply tag [term,frame]
  let term := Pattern.apply "App" [f,x]
  let route := enter.left == action (n.eval "Term") term k && enter.right == action (n.eval "Term") x focus₁ &&
    next.left == action (n.ret "Term") x focus₁ && next.right == action (n.eval "Term") f focus₀ &&
    done_.left == action (n.ret "Term") f focus₀ && done_.right == action (n.reduce "Term") term k
  let lambda ← m.language.terms.find? fun row => row.label == "Lam"
  let [raw] := controlRules n m.spec lambda (slots m.spec lambda) | none
  let represented ← reading.rewrites.find? fun row => row.name == raw.name
  let wraps := represented == representRow sig raw &&
    represented.left == action (n.eval "Term") (.apply "Lam" [.lambda none (.fvar "operand0")]) k &&
    raw.left == action (n.eval "Term") (.apply "Lam" [.fvar "operand0"]) k
  return (rules.map RewriteRule.name,originals == rules,route,wraps)

#guard rightFirst == some (["CekFocus_App","CekResume_App_0","CekResume_App_1"],true,true,true)

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.LocalControlExamples
