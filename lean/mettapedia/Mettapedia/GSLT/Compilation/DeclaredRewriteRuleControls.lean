module

public import Mettapedia.GSLT.Compilation.Uniform.DeclaredRewriteReachability
public meta import Mettapedia.GSLT.Compilation.Uniform.DeclaredRewriteReachability
public import Mettapedia.GSLT.Compilation.EvaluationMachineLowering
public meta import Mettapedia.GSLT.Compilation.EvaluationMachineLowering
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.GSLT.Core.PrefixVerdicts
public meta import Mettapedia.GSLT.Core.PrefixVerdicts

/-! # A declared directional swap from an authored rewrite

The target `Result` distinguishes the swapped reduct from a capture-only
reading. A start at `Result` tests the missing converse independently.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DeclaredRewriteRuleControls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control.AuthoredEvaluation
open Uniform.DeclaredRewriteRules
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

#module_file "../../../../../metta/gslt/examples/evaluation/PermutingRule.module"

def body (left right : Nat) : Pattern :=
  .apply "Nu" [.lambda none (.apply "Nu" [.lambda none (.apply "Out" [.bvar left,.bvar right])])]

def start : Pattern := .apply "Start" [body 0 1]
def swapped : Pattern := .apply "Result" [body 1 0]
def captured : Pattern := .apply "Result" [body 0 1]

private def verdicts (withFrames : Bool) : Option (List PrefixVerdicts.Verdict) := do
  let machine ← (deriveModule [] PermutingRule.module "(evaluation (values \"Result\"))").toOption
  let code ← (EvaluationMachineLowering.emit machine).toOption
  let sort := if withFrames then code.sort else "Proc"
  let module_ := if withFrames then code.module_ else PermutingRule.module
  let entry ← (ModuleProgram.read [] module_).toOption
  let out ← compileAt? entry (.base sort)
  let init := if withFrames then EvaluationMachineLowering.load code.layout "Proc" start else start
  let target := if withFrames then EvaluationMachineLowering.value code.layout "Proc" swapped else swapped
  let wrong := if withFrames then EvaluationMachineLowering.value code.layout "Proc" captured else captured
  let typed := LanguageDef.WellSorted.checkOpenPatternWellSorted entry.language.eraseBinderMetadata
    LanguageDef.WellSorted.FreeTypeContext.empty [] (.base sort)
  guard ([init,target,wrong].all typed)
  let ask := fun a b => if withFrames then out.reach RelationEnv.empty [] a b 80 7 else out.askMove RelationEnv.empty [] a b 80
  return [ask init target, ask init wrong, ask target init]

#guard verdicts false == some [.yes,.no,.no]
#guard verdicts true == some [.yes,.no,.no]

private def referenceOutputs : Option (List Pattern × List Pattern) := do
  let entry ← (ModuleProgram.read [] PermutingRule.module).toOption
  let step := Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepsAt RelationEnv.empty entry.language.eraseBinderMetadata 1
  return ((step start).map Prod.snd, (step swapped).map Prod.snd)

-- The reference executor lists just the swapped result and no step out of it.
#guard referenceOutputs == some ([swapped],[])
#print axioms Uniform.DeclaredRewriteRules.reach_exact
#print axioms Uniform.DeclaredRewriteRules.typed_step_iff
#print axioms Uniform.DeclaredRewriteRules.eventual_move_iff
#print axioms Uniform.DeclaredRewriteRules.transformCorrespondence

end Mettapedia.GSLT.Compilation.DeclaredRewriteRuleControls
