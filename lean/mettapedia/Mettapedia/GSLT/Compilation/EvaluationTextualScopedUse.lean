module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public meta import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedControls

/-! # A constructed application of the captured source body in ordinary module text -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule.TextControls
open Mettapedia.OSLF.MeTTaIL
open Syntax
open LanguageDef.ModuleSource
open scoped LanguageDef.ModuleSource.Commands
open DeclaredRewriteRuleControls (start captured body)
#module_file "../../../../../metta/gslt/examples/evaluation/ConstructedUse.module"

private def checks : Option (List Bool) := do
  let e ← (ModuleProgram.read [] ConstructedUse.module).toOption
  let l := e.language.eraseBinderMetadata
  let j : Fin l.rewrites.length ← if h : 0 < l.rewrites.length then some ⟨0,h⟩ else none
  let r := l.rewrites.get j
  let left := LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration.elaborateAuthoredSchema? l j .left (.base "Proc")
  let right := LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration.elaborateAuthoredOutput? l j .right (.base "Proc")
  let run := Controls.run ConstructedUse.module start
  let outputs := (ReferenceStep.stepsAt Engine.RelationEnv.empty l 1 start).map Prod.snd
  let opposite := Pattern.apply "Start" [body 1 0]
  let other := Pattern.apply "Result" [.apply "Nu" [.lambda none (.apply "Nu" [.lambda none
    (.apply "Out" [.bvar 0,.apply "Join" [.bvar 0,.bvar 1]])])]]
  let ask := fun s => (Controls.run ConstructedUse.module s).bind fun result => result.2.2.2
  return [r.bindings.isSome,left.isSome,right.isSome,(derive? l j (.base "Proc")).isSome,
    outputs == [Controls.compoundValue],run == some ([0,0,0],[.base "Name",.base "Name"],[.base "Name",.base "Name"],some Controls.compoundValue),
    (ReferenceStep.stepsAt Engine.RelationEnv.empty l 1 opposite).map Prod.snd == [other], ask opposite == some other,
    ask captured == none, ask Controls.compoundValue == none, other != Controls.compoundValue]

#guard checks == some (List.replicate 11 true)
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule.TextControls
