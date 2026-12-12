module

public import Mettapedia.Languages.MeTTa.LeaTTa.EvaluatorCorrectness.RuntimeCorrectness

@[expose] public section

namespace Mettapedia.Languages.MeTTa.LeaTTa.EvaluatorCorrectness.TerminalReadout

open Metta Metta.Minimal
open RuntimeCorrectness

/-- A singleton completed scheduler result publishes its instantiated atom and
its original bindings, at the exact state reached by the scheduler. -/
theorem interpretFuel_single_evalResult_exact
    (env : MinEnv) (fuel : Nat) (start next : St) (item : Item)
    (result : Atom) (bindings : Bindings)
    (step : interpretStack1 env fuel start item = ([evalResult [] result bindings], next))
    (finished : evalResult [] result bindings = finItem [] result bindings) :
    interpretFuel env (fuel + 1) start [item] [] =
      ([(instantiate bindings result, bindings)].filter (fun pair => pair.1 != emptyA), next) := by
  rw [interpretFuel_single_all_final_eq env fuel start next item _ step]
  · rw [finished]
    rfl
  · intro out member
    rcases List.mem_singleton.mp member with rfl
    simp [finished, finItem, isFinal]

/-- A nonempty readout is harvested as one pair without changing its bindings. -/
theorem interpretFuel_single_evalResult_readout
    (env : MinEnv) (fuel : Nat) (start next : St) (item : Item)
    (result : Atom) (bindings : Bindings) (readout : Atom)
    (step : interpretStack1 env fuel start item = ([evalResult [] result bindings], next))
    (finished : evalResult [] result bindings = finItem [] result bindings)
    (observed : instantiate bindings result = readout)
    (nonempty : (readout != emptyA) = true) :
    interpretFuel env (fuel + 1) start [item] [] = ([(readout, bindings)], next) := by
  rw [interpretFuel_single_evalResult_exact env fuel start next item result bindings step finished]
  simp [observed, nonempty]

/-- When the `(eval target)` frame dispatches to a singleton query result, the
query and harvesting boundaries compose at the same reached state. -/
theorem interpretFuel_eval_query_single_readout
    (env : MinEnv) (fuel : Nat) (start next : St) (target : Atom) (incoming : Bindings)
    (operator : String) (arguments : List Atom) (result : Atom) (outgoing : Bindings) (readout : Atom)
    (instantiated : instantiate incoming target = .expr (.sym operator :: arguments))
    (noDispatch : callGrounded env.gt operator
      (arguments.map fun arg => resolveStates start.world (subTokens start.world arg)) = .noReduce)
    (external : isEmbeddedOp (.expr (.sym operator :: arguments)) = false)
    (query : queryOp env start [] (.expr (.sym operator :: arguments)) incoming =
      ([evalResult [] result outgoing], next))
    (finished : evalResult [] result outgoing = finItem [] result outgoing)
    (observed : instantiate outgoing result = readout)
    (nonempty : (readout != emptyA) = true) :
    interpretFuel env (fuel + 1) start
        [{ stack := [{ atom := .expr [.sym "eval", target] }], bnd := incoming }] [] =
      ([(readout, outgoing)], next) := by
  refine interpretFuel_single_evalResult_readout env fuel start next _ result outgoing readout
    ?_ finished observed nonempty
  rw [interpretStack1_eval_queryOp_of_instantiated_noReduce env fuel start [] target incoming
    operator arguments instantiated noDispatch external]
  exact query

example : finalPair (finItem [] (.var "x") [.val "x" (.sym "answer")]) =
    (.sym "answer", [.val "x" (.sym "answer")]) := by
  have resolved : instantiate [.val "x" (.sym "answer")] (.var "x") = .sym "answer" := by
    rw [Metta.instantiate, Metta.Bindings.resolveAtom]
    rfl
  change (instantiate [.val "x" (.sym "answer")] (.var "x"), _) = _
  rw [resolved]

example : finalPair (finItem [] (.sym "answer") [.val "x" (.sym "answer")]) ≠
    finalPair (finItem [] (.sym "answer") []) := by
  intro same
  have terms := congrArg Prod.snd same
  change [BindingRel.val "x" (.sym "answer")] = [] at terms
  cases terms

#print axioms interpretFuel_single_evalResult_exact
#print axioms interpretFuel_single_evalResult_readout
#print axioms interpretFuel_eval_query_single_readout

end Mettapedia.Languages.MeTTa.LeaTTa.EvaluatorCorrectness.TerminalReadout
