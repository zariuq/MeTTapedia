import Mettapedia.GSLT.Compilation.EvaluationMixedPorts
import Mettapedia.GSLT.Compilation.DeclaredRewriteRuleControls

/-! # Open payloads and terminal output in the read exchange evaluator -/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.PortControls
open Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.WellSorted
open Control.AuthoredEvaluation (derive deriveModule)

private def checks : Option (List Bool) := do
  let named ← (deriveModule [] DeclaredRewriteRuleControls.PermutingRule.module
    "(evaluation (values \"Result\" \"Nu\"))").toOption
  let m ← (derive named.language.eraseBinderMetadata named.spec).toOption
  let c ← (emit m).toOption
  let e ← (ModuleProgram.read [] c.module_).toOption
  let l := e.language.eraseBinderMetadata
  let n := c.layout
  let γ := [TypeExpr.base "Name"]
  let free : FreeTypeContext := fun x => if x = "channel" then some (.base "Name") else none
  let payload := Pattern.apply "Result" [.apply "Out" [.bvar 0,.fvar "channel"]]
  let source := checkOpenPatternWellSorted m.language free γ (.base "Proc")
  let target := fun (freeCtx : FreeTypeContext) (bound : List TypeExpr) =>
    checkOpenPatternWellSorted l freeCtx bound (.base c.sort)
  let start := load n "Proc" payload
  let final := value n "Proc" payload
  let escape : RewriteRule := ⟨"ResumeDone",[],[],value n "Proc" (.fvar "x"),load n "Proc" (.fvar "x"),none⟩
  let mutated := {l with «rewrites» := escape :: l.rewrites}
  let successors := fun (lang : LanguageDef) t => (ReferenceStep.stepsAt Engine.RelationEnv.empty lang 1 t).map Prod.snd
  return [mixedSourceCheck m.language m.spec,source payload,target free γ start,target free γ final,
    !(target free [] start),!(target FreeTypeContext.empty γ final),!(target free γ (value n "Name" payload)),
    RootExecution.finishedChecked n l "Proc",(successors l final).isEmpty,!(successors l start).isEmpty,
    !(RootExecution.finishedChecked n mutated "Proc"),successors mutated final == [start]]

#guard checks == some (List.replicate 12 true)
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.PortControls
