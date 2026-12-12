module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceContextual
public meta import Mettapedia.GSLT.Compilation.EvaluationBindingSourceContextual
public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceControls
public meta import Mettapedia.GSLT.Compilation.EvaluationBindingSourceControls

/-! # The subject-reduction check at the guest and evaluator places -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.Controls
open Mettapedia.OSLF.MeTTaIL
open Syntax
open DeclaredRewriteRuleControls (start swapped captured)

private def exchangeTypes : Option (List Bool × List PrefixVerdicts.Verdict) := do
  let src := DeclaredRewriteRuleControls.PermutingRule.module
  let guest ← (ModuleProgram.read [] src).toOption
  let l := guest.language.eraseBinderMetadata
  let r ← l.rewrites.head?
  let sort := TypeExpr.base "Proc"
  let unbound := {r with right := Pattern.bvar 0}
  let strictStart : Control.AuthoredEvaluation.Spec := ⟨["Result","Nu"],[⟨"Start",[0]⟩]⟩
  let strictBinder : Control.AuthoredEvaluation.Spec := ⟨["Result"],[⟨"Nu",[0]⟩]⟩
  let output ← (DerivedEvaluator.compile [] src "(evaluation (values \"Result\" \"Nu\"))" []).toOption
  let actual := output.entry.language.eraseBinderMetadata
  let isObject := LanguageDef.WellSorted.checkOpenPatternWellSorted l LanguageDef.WellSorted.FreeTypeContext.empty [] sort
  let n := output.code.layout
  let k := Pattern.apply (n.halt "Proc") []
  let contract := fun s t => output.target.askMove Engine.RelationEnv.empty []
    (.apply (n.reduce "Proc") [s,k]) (.apply (n.eval "Proc") [t,k]) 80
  return ([subjectReductionCheck l sort,subjectReductionCheck actual (.base output.code.sort),rulePreservesAt l sort unbound,
    strictSortsCheck l strictStart,strictSortsCheck l strictBinder,isObject start,isObject swapped,isObject captured], [contract start swapped,contract start captured,contract swapped start])

-- Both well-sorted candidates are distinguished by the use of the bound
-- variables. A source rewrite that returns a loose root index fails typing.
#guard exchangeTypes == some ([true,true,false,true,false,true,true,true],[.yes,.no,.no])

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.Controls
