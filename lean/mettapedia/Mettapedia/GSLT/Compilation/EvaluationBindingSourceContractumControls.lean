module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceTable
public meta import Mettapedia.GSLT.Compilation.EvaluationBindingSourceTable
public import Mettapedia.GSLT.Compilation.DeclaredRewriteRuleControls
public meta import Mettapedia.GSLT.Compilation.DeclaredRewriteRuleControls

/-! # Forward exchange with an open continuation

The generated contraction is retrieved by its actual emitted name. A loose
outer index tests extending the ambient context while swapping the two nearer
binders. Removing the guest declaration exhibits the mistaken capture result.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.Controls
open Mettapedia.OSLF.MeTTaIL
open Syntax
open DeclaredRewriteRuleControls (body start swapped captured)

private def namedResult (a b : Nat) : Pattern :=
  .apply "Result" [.apply "Nu" [.lambda (some "y") (.apply "Nu" [.lambda (some "x") (.apply "Out" [.bvar a,.bvar b])])]]

private def exchangeFires : Option (List Bool) := do
  let src := DeclaredRewriteRuleControls.PermutingRule.module
  let m ← (Control.AuthoredEvaluation.deriveModule [] src "(evaluation (values \"Result\" \"Nu\"))").toOption
  let program ← (emit m).toOption
  let r ← m.language.rewrites.head?
  let d ← r.bindings
  let n := program.layout
  let ty := "Proc"
  let expected := contractionRule n r 0 ty (n.wrapperName r)
  let w ← (Administration.rawRows program).find? (·.name == expected.name)
  let publicEntry ← (ModuleProgram.read [] program.module_).toOption
  let actual ← publicEntry.language.eraseBinderMetadata.rewrites.find? (·.name == expected.name)
  let k := Pattern.bvar 5
  let red := fun row term => (ReferenceStep.matchRule row term).filterMap (ReferenceStep.ruleReduct? row)
  let step := fun row term => red row (.apply (n.reduce ty) [term,k])
  let pack := fun term => Pattern.apply (n.eval ty) [term,k]
  let srcOpen := Pattern.apply "Start" [body 0 2]
  let dstOpen := Pattern.apply "Result" [body 1 2]
  return [RuleBinding.admittedFor r d,Uniform.DirectLeftMatching.admits r,!ReferenceStep.readsByCapture r,
    w == expected,red r start == [namedResult 1 0],red {r with bindings := none} start == [namedResult 0 1],
    step w start == [pack (namedResult 1 0)],step w srcOpen == [pack (namedResult 1 2)],step w swapped == [],
    step actual start == [pack swapped],step actual srcOpen == [pack dstOpen],step actual swapped == []]

#guard exchangeFires == some (List.replicate 12 true)

/-- The extra capture outcome becomes a real competitor when a second
source clause at the same head authorizes it. Its position follows the
source order, including when both contracts share a continuation. -/
private def competing (exchangeFirst : Bool) : Option (List Bool) := do
  let m ← (Control.AuthoredEvaluation.deriveModule [] DeclaredRewriteRuleControls.PermutingRule.module
    "(evaluation (values \"Result\" \"Nu\"))").toOption
  let e ← m.language.rewrites.head?
  let capture := {e with name := "AlsoCapture", bindings := none}
  let rules := if exchangeFirst then [e,capture] else [capture,e]
  let l := {m.language with «rewrites» := rules}
  let c ← (emitFor l m.spec false).toOption
  let n := c.layout
  let k := Pattern.bvar 5
  let wire := {l with «rewrites» := Administration.rawRows c}
  let computed := (ReferenceStep.stepsAt Engine.RelationEnv.empty wire 1 (.apply (n.reduce "Proc") [start,k])).map Prod.snd
  let results := if exchangeFirst then [namedResult 1 0,namedResult 0 1] else [namedResult 0 1,namedResult 1 0]
  return [rules.all contractionClass,computed == results.map (fun x => Pattern.apply (n.eval "Proc") [x,k])]

#guard competing true == some [true,true]
#guard competing false == some [true,true]

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.Controls
