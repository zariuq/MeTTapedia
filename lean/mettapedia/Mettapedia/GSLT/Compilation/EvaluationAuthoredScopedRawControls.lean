module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedSingleRaw
public import Mettapedia.GSLT.Compilation.EvaluationTextualScopedUse
public meta import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedSingleRaw
public meta import Mettapedia.GSLT.Compilation.EvaluationTextualScopedUse

/-! # The raw matcher's ambient bound and the closed authored runner -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule.RawControls
open Mettapedia.OSLF.MeTTaIL
open Syntax ScopedRuleMatching
open DeclaredRewriteRuleControls (body)
open LanguageDef.ModuleSource

private def opened := Pattern.apply "Start" [body 0 2]
private def joined := Pattern.apply "Result" [.apply "Nu" [.lambda none (.apply "Nu" [.lambda none
  (.apply "Out" [.apply "Join" [.bvar 0,.bvar 1],.bvar 2])])]]

private def trial (m : Module) (want : Pattern) : Option (List Bool) := do
  let ⟨entry,selected⟩ ← (fromModule [] m 0 (.base "Proc")).toOption
  let ⟨i,c⟩ ← selected
  let r ← entry.language.eraseBinderMetadata.rewrites[i.val]?
  let spec := c.input.spec
  let raw := fun ambient s => (matchRuleAt r spec ambient s).filterMap (reduct? r spec ambient)
  return [c.coveredOutputs,(c.run? opened).isNone,(raw 0 opened).isEmpty,
    raw 1 opened == [want], (raw 1 want).isEmpty,
    raw 1 opened != [.apply "Result" [body 0 2]]]

#guard trial DeclaredRewriteRuleControls.PermutingRule.module (.apply "Result" [body 1 2]) == some (List.replicate 6 true)
#guard trial TextControls.ConstructedUse.module joined == some (List.replicate 6 true)

private def closedComparison (m : Module) : Option (List Bool) := do
  let ⟨entry,selected⟩ ← (fromModule [] m 0 (.base "Proc")).toOption
  let ⟨i,c⟩ ← selected
  let l := entry.language.eraseBinderMetadata
  let row ← l.rewrites[i.val]?
  let read := (EvaluationScopedSource.extract? l row).isSome
  let rawWord := fun s => (matchRuleAt row c.input.spec 0 s).filterMap (reduct? row c.input.spec 0)
  let start := DeclaredRewriteRuleControls.start
  let final ← c.run? start
  return [read,(rawWord start).length == 1,rawWord start == (c.run? start).toList,
    rawWord final == (c.run? final).toList,(rawWord final).isEmpty]

#guard closedComparison DeclaredRewriteRuleControls.PermutingRule.module == some (List.replicate 5 true)
#guard closedComparison EvaluationScopedSource.Controls.compound == some (List.replicate 5 true)
#guard closedComparison TextControls.ConstructedUse.module == some (List.replicate 5 true)

/-- The output substituter must read its replacement even when the bound
variable is unused. This source row uses an uncaptured q at that position.
Its effective typed term drops q, whereas the raw rule still asks for q. -/
private def uncapturedReplacement : Option (List Bool) := do
  let ⟨e,_⟩ ← (fromModule [] DeclaredRewriteRuleControls.PermutingRule.module 0 (.base "Proc")).toOption
  let l := e.language.eraseBinderMetadata
  let proc := TypeExpr.base "Proc"
  let p := Pattern.fvar "p"
  let row : RewriteRule := ⟨"Missing", [("p",proc),("q",proc)],[],.apply "Start" [p],.apply "Result" [.subst p (.fvar "q")],
    some ⟨[("p",[]),("q",[])],[]⟩⟩
  let mod_ := EvaluationMachineLowering.BlockProvenance.program "MissingReplacement" "Scope" l.types l.terms [row]
  let ⟨entry,selected⟩ ← (fromModule [] mod_ 0 proc).toOption
  let ⟨i,c⟩ ← selected
  let r ← entry.language.eraseBinderMetadata.rewrites[i.val]?
  let spec := c.input.spec
  let captures := matchRuleAt r spec 0 DeclaredRewriteRuleControls.start
  return [c.coveredOutputs,entry.language.eraseBinderMetadata.validate.isEmpty,captures.isEmpty,
    (captures.filterMap (reduct? r spec 0)).isEmpty,
    c.run? DeclaredRewriteRuleControls.start == some DeclaredRewriteRuleControls.captured]

#guard uncapturedReplacement == some [false,false,false,true,true]

private def nameContractum : Pattern → Pattern
  | .apply "Result" [.apply "Nu" [.lambda _ inner]] =>
      .apply "Result" [.apply "Nu" [.lambda (some "display") inner]]
  | pattern => pattern

private def namedContractumComparison : Option (List Pattern × List Pattern × Pattern) := do
  let entry ← (ModuleProgram.read [] TextControls.ConstructedUse.module).toOption
  let original ← entry.language.rewrites[0]?
  let rule := {original with right := nameContractum original.right.eraseBinderMetadata}
  let language := {entry.language with rewrites := [rule]}
  let ⟨_, program⟩ ← row? language 0 (.base "Proc")
  let start := DeclaredRewriteRuleControls.start
  let raw := (matchRuleAt rule program.input.spec 0 start).filterMap (reduct? rule program.input.spec 0)
  let answer ← program.run? start
  return (raw, raw.map Pattern.eraseBinderMetadata, answer)

-- The raw answer retains the display label, and erasing it agrees with the runner.
#guard namedContractumComparison ==
  some ([nameContractum Controls.compoundValue], [Controls.compoundValue], Controls.compoundValue)
#guard nameContractum Controls.compoundValue != Controls.compoundValue

end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule.RawControls
