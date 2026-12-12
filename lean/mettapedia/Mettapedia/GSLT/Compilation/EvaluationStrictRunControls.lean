module

public import Mettapedia.GSLT.Compilation.EvaluationStrictQueries
public meta import Mettapedia.GSLT.Compilation.EvaluationStrictQueries
public import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public meta import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public import Mettapedia.GSLT.Core.PrefixVerdicts
public meta import Mettapedia.GSLT.Core.PrefixVerdicts

/-! # Nested strict contexts through the public compiler

Both declarations first descend into the left operand twice. They reach
different, well-sorted outer contraction states. Eager evaluation changes
Loop to Boom before contracting the outer And; short-circuit evaluation
contracts that And while the suspended Loop is still present.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StrictExecution.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control.AuthoredEvaluation
open Examples

private def nested (strategy : String) : Option (Bool × List PrefixVerdicts.Verdict) := do
  let m ← (deriveModule [] ShortCircuit.module strategy).toOption
  let out ← (DerivedEvaluator.compile [] ShortCircuit.module strategy []).toOption
  let n := out.code.layout
  let sort := "Exp"
  let target := out.entry.language.eraseBinderMetadata
  let and_ := fun x y => Pattern.apply "And" [x,y]
  let yes := node "True"
  let no := node "False"
  let looping := node "Loop"
  let effect := node "Boom"
  let term := and_ (and_ yes no) looping
  let halt := node (n.halt sort)
  let outer := packFrame n "And" 0 [looping] halt
  let inner := packFrame n "And" 0 [no] outer
  let loaded := load n sort term
  let deep := Pattern.apply (n.eval sort) [yes,inner]
  let before := Pattern.apply (n.reduce sort) [and_ no looping,halt]
  let after_ := Pattern.apply (n.reduce sort) [and_ no effect,halt]
  let final_ := value n sort no
  let wrong := value n sort effect
  let typed := LanguageDef.WellSorted.checkOpenPatternWellSorted target LanguageDef.WellSorted.FreeTypeContext.empty
    [] (.base out.code.sort)
  guard ([loaded,deep,before,after_,final_,wrong].all typed && target.isEquationFree &&
    RootExecution.ranked (RootExecution.alphabet m.language sort) false term)
  guard (closedQuery out m sort term no && closedQuery out m sort term effect)
  let ask := fun endpoint => out.target.reach RelationEnv.empty [] loaded endpoint 48 24
  return (check m n target sort,[ask deep,ask before,ask after_,ask final_,ask wrong])

#guard nested short == some (true,[.yes,.yes,.no,.yes,.no])
#guard nested eager == some (true,[.yes,.no,.yes,.yes,.no])

#print axioms closed_answers_iff
#print axioms closed_value_iff
#print axioms infinite_run_contracts
#print axioms local_machine_path
#print axioms search_exact
#print axioms local_iff
#print axioms local_preserves
#print axioms reflected_endpoint
#print axioms reaches_iff
#print axioms value_iff
#print axioms public_value_iff

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StrictExecution.Controls
