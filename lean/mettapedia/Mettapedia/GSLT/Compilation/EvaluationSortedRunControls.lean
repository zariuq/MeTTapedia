module

public import Mettapedia.GSLT.Compilation.EvaluationSortedQueries
public meta import Mettapedia.GSLT.Compilation.EvaluationSortedQueries
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.GSLT.Core.PrefixVerdicts
public meta import Mettapedia.GSLT.Core.PrefixVerdicts

/-! # A Boolean hole in a term continuation

The first strict field of Guard has sort Bool and the next has sort Term.
The enclosing If returns the selected branch. A swapped sort, a spurious
return value, and a continuation remembering the wrong Boolean distinguish
the respective observations.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

section
#module_file "../../../../../metta/gslt/examples/evaluation/SortedConditionals.module"
#module_file "../../../../../metta/gslt/examples/evaluation/UnreturningOperand.module"
end

private def strategy := "(evaluation (values \"Yes\" \"No\" \"Red\" \"Blue\") (strict \"Neg\" 0) (strict \"If\" 0) (strict \"Guard\" 0 1))"

private def run : Option (List PrefixVerdicts.Verdict) := do
  let p ← prepare? [] SortedConditionals.module strategy "Term" []
  let n := p.out.code.layout
  let yes := Pattern.apply "Yes" []
  let no := Pattern.apply "No" []
  let red := Pattern.apply "Red" []
  let blue := Pattern.apply "Blue" []
  let first := Pattern.apply "Neg" [no]
  let cond := Pattern.apply "Neg" [yes]
  let branch := Pattern.apply "If" [cond,red,blue]
  let input := Pattern.apply "Guard" [first,branch]
  let halt := Pattern.apply (n.halt "Term") []
  let waiting := packFrame n "Guard" 0 [branch] halt
  let continued := packFrame n "Guard" 1 [yes] halt
  let forged := packFrame n "Guard" 1 [no] halt
  let atTest := Pattern.apply (n.eval "Bool") [first,waiting]
  let atBranch := Pattern.apply (n.eval "Term") [branch,continued]
  let wrongBranch := Pattern.apply (n.eval "Term") [branch,forged]
  let wrongSort := Pattern.apply (n.eval "Term") [first,waiting]
  let wrongSource := Pattern.apply "If" [red,red,blue]
  guard (p.accepts input blue && p.accepts input red && !p.accepts input yes &&
    !p.accepts wrongSource blue && [atTest,atBranch,wrongBranch].all (p.acceptsEndpoint input) && !p.acceptsEndpoint input wrongSort)
  let dead := Pattern.apply "Guard" [no,red]
  let other := Pattern.apply "If" [yes,red,dead]
  guard (p.accepts other red && p.accepts other blue)
  let ask := fun w => p.out.target.reach RelationEnv.empty [] (load n "Term" input) w 64 32
  let branchValue := fun v => p.out.target.reach RelationEnv.empty [] (load n "Term" other) (value n "Term" v) 64 16
  return [ask atTest,ask atBranch,ask wrongBranch,ask (value n "Term" blue),ask (value n "Term" red),
    branchValue red,branchValue blue]

#guard run == some [.yes,.yes,.no,.yes,.no,.yes,.no]

/-- Observe the actual emitted Transform state after a demanded child contracts,
and the final answer. The source module is the same one used by the CeTTa suite. -/
private def pairRun (text : String) (observations : Layout → List Pattern) :
    Option (List PrefixVerdicts.Verdict) := do
  let p ← prepare? [] UnreturningOperand.module text "Result" []
  let input := Pattern.apply "Pair" [.apply "Tick" [], .apply "Work" []]
  let n := p.out.code.layout
  let targets := observations n ++ [value n "Result" (.apply "Ok" [])]
  guard (targets.all (p.acceptsEndpoint input))
  return targets.map fun target => p.out.target.reach RelationEnv.empty [] (load n "Result" input) target 40 20

private def evaluatingChild (n : Layout) (stage : Nat) (sort child sibling : String) : Pattern :=
  let frame := packFrame n "Pair" stage [.apply sibling []] (.apply (n.halt "Result") [])
  .apply (n.eval sort) [.apply child [], frame]

#guard pairRun "(evaluation (values \"Done\" \"Ok\") (strict \"Pair\" 0 1))"
  (fun n => [evaluatingChild n 0 "Left" "Still" "Work", evaluatingChild n 1 "Right" "Done" "Still"]) ==
  some [.yes, .no, .no]
#guard pairRun "(evaluation (values \"Done\" \"Ok\") (strict \"Pair\" 1 0))"
  (fun n => [evaluatingChild n 0 "Right" "Done" "Tick"]) == some [.yes, .no]
#guard pairRun "(evaluation (values \"Still\" \"Done\" \"Ok\") (strict \"Pair\" 0 1))" (fun _ => []) == some [.yes]
#guard pairRun "(evaluation (values \"Ok\") (strict \"Pair\"))" (fun _ => []) == some [.yes]

#print axioms split_at
#print axioms typed_readback
#print axioms search_exact
#print axioms realization
#print axioms Prepared.recurring_contractions
#print axioms Prepared.closed_endpoint_iff
#print axioms Prepared.reaches_iff
#print axioms Prepared.reflected_endpoint
#print axioms Prepared.closed_value_iff
#print axioms Prepared.closed_answers_iff
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution.Controls
