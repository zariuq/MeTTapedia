module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedControls
public import Mettapedia.GSLT.Compilation.EvaluationCaptureCutIndices
public meta import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedControls

/-! # The subject chooses whether a restrictive declared capture can fire

The same stored rule is submitted to the public scoped evaluator with
zero or one declared local dependency. A retained binder may be used
twice. An omitted binder may not be used, even once.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule.Restrictions
open Mettapedia.OSLF.MeTTaIL
open Syntax
open LanguageDef.ModuleSource
open DeclaredRewriteRuleControls (body)
open Mettapedia.GSLT.Compilation.EvaluationScopedSource.Controls (program)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundUse (language)

private def restricted (kept supplied : List Pattern) : Module :=
  program language (fun r => {r with bindings := r.bindings.map fun d =>
    {dependencies := [("p",List.replicate kept.length (.base "Name"))],
     occurrences := d.occurrences.map fun use => {use with arguments := if use.site == .left then kept else supplied}}})

private def checks : Option (List Bool) := do
  let start := fun a b => Pattern.apply "Start" [body a b]
  let answer := fun a b => Pattern.apply "Result" [body a b]
  let left := restricted [.bvar 0] [.bvar 1]
  let right := restricted [.bvar 1] [.bvar 0]
  let neither := restricted [] []
  let run := fun (src : Module) s => ((Controls.run src s).map fun x => x.2.2.2)
  let a ← run left (start 0 0)
  let b ← run left (start 0 1)
  let c ← run right (start 1 1)
  let d ← run right (start 0 1)
  let e ← run neither (start 0 0)
  return [a == some (answer 1 1),b.isNone,c == some (answer 0 0),d.isNone,e.isNone]

#guard checks == some (List.replicate 5 true)
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule.Restrictions
