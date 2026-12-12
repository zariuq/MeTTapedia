module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadTable
public meta import Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadTable
public import Mettapedia.GSLT.Compilation.DeclaredRewriteRuleControls
public meta import Mettapedia.GSLT.Compilation.DeclaredRewriteRuleControls

/-! # Competing explicit declarations and an eta-address counterexample -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.Controls
open Mettapedia.OSLF.MeTTaIL
open Syntax
open LanguageDef.ModuleSource
open DeclaredRewriteRuleControls (body)

private def exchangeMachine := Control.AuthoredEvaluation.deriveModule []
  DeclaredRewriteRuleControls.PermutingRule.module "(evaluation (values \"Result\" \"Nu\"))"

private def readerCompetition (swapFirst : Bool) : Option (List Bool) := do
  let m ← exchangeMachine.toOption
  let guest := m.language.eraseBinderMetadata
  let r ← guest.rewrites.head?
  let d ← r.bindings
  let sameOrder := CaptureBindingSpec.captureBindingSpec r (fun x => (RuleBinding.dependencies? d x).getD [])
  let ordinary := {r with name := "Unpermuted", bindings := some sameOrder}
  let roots := if swapFirst then [r,ordinary] else [ordinary,r]
  let l := {guest with «rewrites» := roots}
  let c ← (emitFor l m.spec false).toOption
  let e ← (ModuleProgram.read [] c.module_).toOption
  let target := e.language.eraseBinderMetadata
  let n := c.layout
  let k := Pattern.bvar 5
  let focus := fun term => Pattern.apply (n.reduce "Proc") [term,k]
  let next := fun term => Pattern.apply (n.eval "Proc") [term,k]
  let start := Pattern.apply "Start" [body 0 2]
  let swapped := Pattern.apply "Result" [body 1 2]
  let captured := Pattern.apply "Result" [body 0 2]
  let wanted := if swapFirst then [swapped,captured] else [captured,swapped]
  let answers := fun term => (ReferenceStep.stepsAt Engine.RelationEnv.empty target 1 (focus term)).map Prod.snd
  let query := Administration.ControlShape.first (n.reduce "Proc") "Start"
  let expected := roots.zipIdx.map fun (rule,i) => contractionRule n rule i "Proc" (n.wrapperName rule)
  let actual := target.rewrites.filter (fun row => query.admits row.left)
  return [roots.all CheckedBindingRead.alreadySpecified,roots.all contractionClass,actual == expected,
    answers start == wanted.map next,answers swapped == [],answers captured == []]

#guard readerCompetition true == some (List.replicate 6 true)
#guard readerCompetition false == some (List.replicate 6 true)

/-- In the short spelling the occurrence lives at [0,0]. Eta expansion puts
it below a fresh lambda, so the authored declaration points at the lambda
itself and the public binding reader refuses the program. -/
private def movedAddress : Option (List Bool) := do
  let m ← exchangeMachine.toOption
  let p := Pattern.fvar "p"
  let short := Pattern.apply "Nu" [p]
  let declared : RuleBindingSpec := ⟨[("p",[])],[⟨"p",.left,[0,0],[]⟩,⟨"p",.right,[0,0],[]⟩]⟩
  let r : RewriteRule := ⟨"Short",[("p",.base "Proc")],[],.apply "Start" [short],.apply "Result" [short],some declared⟩
  let l := {m.language.eraseBinderMetadata with «rewrites» := [r]}
  let c ← (emitFor l m.spec false).toOption
  let n := c.layout
  let w := contractionRule n r 0 "Proc" (n.wrapperName r)
  let d ← w.bindings
  let represented ← (withEntry [] c.module_ CheckedViews.rows).toOption
  let shifted ← represented.rewrites.find? (·.name == w.name)
  return [l.validate.isEmpty,RuleBinding.admittedFor r declared,RuleBinding.admittedFor w d,
    RuleBinding.occurrenceAt? w.left [0,0,0] == some "p",RuleBinding.occurrenceAt? shifted.left [0,0,0] == none,
    RuleBinding.occurrenceAt? shifted.left [0,0,0,0] == some "p",!RuleBinding.admittedFor shifted d,
    (ModuleProgram.read [] c.module_).toOption.isNone]

#guard movedAddress == some (List.replicate 8 true)

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.Controls
