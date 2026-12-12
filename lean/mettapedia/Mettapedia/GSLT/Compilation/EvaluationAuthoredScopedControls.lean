module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
public import Mettapedia.GSLT.Compilation.EvaluationScopedSourceControls
public meta import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
public meta import Mettapedia.GSLT.Compilation.EvaluationScopedSourceControls

/-! # Public module selection, scope discovery and actual scoped evaluation -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule.Controls
open Mettapedia.OSLF.MeTTaIL
open Syntax
open DeclaredRewriteRuleControls (start captured swapped)
open EvaluationScopedSource.Controls (compound)

def compoundValue : Pattern := .apply "Result" [.apply "Nu" [.lambda none (.apply "Nu" [.lambda none
  (.apply "Out" [.apply "Join" [.bvar 0,.bvar 1],.bvar 0])])]]

def run (mod_ : LanguageDef.ModuleSource.Module) (input : Pattern) : Option (List Nat × List TypeExpr × List TypeExpr × Option Pattern) := do
  let ⟨_,selected⟩ ← (fromModule [] mod_ 0 (.base "Proc")).toOption
  let ⟨_,c⟩ ← selected
  return (c.generated.rule.site,c.generated.inputScope,c.generated.outputScope,c.run? input)

private def names : List TypeExpr := [.base "Name",.base "Name"]
#guard run DeclaredRewriteRuleControls.PermutingRule.module start == some ([0,0,0],names,names,some swapped)
#guard run compound start == some ([0,0,0],names,names,some compoundValue)
#guard run compound compoundValue == some ([0,0,0],names,names,none)
#guard run compound captured == some ([0,0,0],names,names,none)

end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule.Controls
