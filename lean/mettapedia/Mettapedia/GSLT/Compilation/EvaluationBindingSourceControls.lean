module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceDirections
public meta import Mettapedia.GSLT.Compilation.EvaluationBindingSourceDirections
public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceFrames
public meta import Mettapedia.GSLT.Compilation.EvaluationBindingSourceFrames
public import Mettapedia.GSLT.Compilation.DeclaredRewriteRuleControls
public meta import Mettapedia.GSLT.Compilation.DeclaredRewriteRuleControls

/-! # Forward admission and preservation of a captured body -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.Controls
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (deriveModule)
open DeclaredRewriteRuleControls (start swapped captured)
open Administration (arrowValueRule Fires)
open Uniform.StepPremises (captureCompatible)

private def exchange := DeclaredRewriteRuleControls.PermutingRule.module
private def strategy := "(evaluation (values \"Result\" \"Nu\"))"

/-- Both declarations pass the source-occurrence test. The changed order has
one forward step, preserves neither the captured order nor the converse, and
the real public evaluator installs the directional backend on its frames. -/
private def exchangeObservations : Option (List Bool × List PrefixVerdicts.Verdict) := do
  let guest ← (ModuleProgram.read [] exchange).toOption
  let r ← guest.language.eraseBinderMetadata.rewrites.head?
  let output ← (DerivedEvaluator.compile [] exchange strategy []).toOption
  let generated := output.entry.language.eraseBinderMetadata
  let forward := match output.installed.backend with | .forwardDeclarations => true | .uniform => false
  let check := LanguageDef.WellSorted.checkOpenPatternWellSorted generated LanguageDef.WellSorted.FreeTypeContext.empty
    [] (.base output.code.sort)
  let n := output.code.layout
  let s := load n "Proc" start
  let t := value n "Proc" swapped
  let u := value n "Proc" captured
  let ask := fun a b => output.target.reach Engine.RelationEnv.empty [] a b 80 7
  let k := Pattern.apply (n.halt "Proc") []
  let one := fun a b => output.target.askMove Engine.RelationEnv.empty []
    (.apply (n.reduce "Proc") [a,k]) (.apply (n.eval "Proc") [b,k]) 80
  return ([directionalRowCheck r,captureCompatible r,generated.rewrites.all directionalRowCheck,forward,
    [s,t,u].all check], [ask s t,ask s u,one start swapped,one start captured,one swapped start])

#guard exchangeObservations == some ([true,false,true,true,true],[.yes,.no,.yes,.no,.no])

/-- An outer reference and the reference bound by the inner lambda remain
distinguishable at every continuation. -/
theorem keeps_nested_indices (n : Layout) (k : Pattern) :
    let v := fun i => Pattern.apply "Lam" [.lambda none (.lambda none (.bvar i))]
    let s := Pattern.apply (n.eval "Term") [v 1,k]
    Fires (arrowValueRule n "Term" "Lam") s (.apply (n.ret "Term") [v 1,k]) ∧
      ¬ Fires (arrowValueRule n "Term" "Lam") s (.apply (n.ret "Term") [v 0,k]) := by
  dsimp only
  constructor
  · exact (Administration.arrow_value_fires_iff ..).mpr rfl
  · intro step
    have eq := (Administration.arrow_value_fires_iff ..).mp step
    cases eq

#print axioms keeps_nested_indices
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.Controls
