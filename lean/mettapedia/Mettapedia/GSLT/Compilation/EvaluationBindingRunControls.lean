module

public import Mettapedia.GSLT.Compilation.EvaluationBindingQueries
public meta import Mettapedia.GSLT.Compilation.EvaluationBindingQueries
public import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public meta import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public import Mettapedia.GSLT.Core.PrefixVerdicts
public meta import Mettapedia.GSLT.Core.PrefixVerdicts

/-! # The authored lambda module at two evaluation strategies

Closed beta reduction retains a real outer reference while protecting the
inserted identity's own bound variable. Its over-shifted competitor is a
well-typed, distinct value. A second closed input has a stuck unused operand.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingExecution.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control.AuthoredEvaluation
open Examples

private def lam (p : Pattern) := Pattern.apply "Lam" [.lambda none p]
private def app (f x : Pattern) := Pattern.apply "App" [f,x]

private def closedBeta (strategy : String) : Option (List PrefixVerdicts.Verdict) := do
  let p ← prepare? [] CallByValue.module strategy "Term" []
  let identity := lam (.bvar 0)
  let term := app (lam (lam (.bvar 1))) identity
  let correct := lam identity
  let wrong := lam (lam (.bvar 1))
  let shadow := app (lam (lam (.bvar 0))) identity
  guard (p.accepts term correct && p.accepts term wrong && p.accepts shadow identity &&
    p.accepts shadow correct && p.accepts ignored ok && !p.accepts (lam (.bvar 1)) ok)
  let ask := fun s v => p.out.target.reach RelationEnv.empty []
    (load p.out.code.layout "Term" s) (value p.out.code.layout "Term" v) 64 24
  return [ask term correct,ask term wrong,ask shadow identity,ask shadow correct,ask ignored ok]

#guard closedBeta cbv == some [.yes,.no,.yes,.no,.no]
#guard closedBeta cbn == some [.yes,.no,.yes,.no,.yes]

#print axioms preserves_of_guest
#print axioms search_exact
#print axioms realization
#print axioms Prepared.reflected_endpoint
#print axioms Prepared.closed_value_iff
#print axioms Prepared.closed_answers_iff

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingExecution.Controls
