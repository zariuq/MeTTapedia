module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.LanguageOnTheStep
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.ConcurrencySeparation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.TakesAreFirings
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.MM2ExecStep
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.PrologOnTheStep
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.ClausesAsEquations
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.ClausesAsEquationsControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.ClausesWithControl
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.DecidedConditions
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.ClausesWithoutControl
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.ClausesWithControlControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.ClausesWithControlSimulation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.LastCalls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.ClausesByReference
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.CallsAsFunctions
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.InspectedArguments
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.UnfinishedEvaluations
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.MeaningOfStores
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.AlternativesOfCalls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.AlternativesOfCallsControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.CallsAmongAnyGoals
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.EntriesOfCalls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.EvaluationsOnCredit
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.EvaluatorOfCalls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.EvaluationsOfTerms
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.EvaluationsByReference
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.EvaluationsAmongAnyGoals
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.CallsAsFunctionsControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.FunctionsOfListsInPrologControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.EvaluationsInPiecesControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.PeTTaAndHE

/-!
# Dialects as strategies on the step

A language is a core step, a strategy over its runs, and an observation.

* `LanguageOnTheStep`: the framework; every strategy sound; schedulers are strategies; handler
  independence for terminating search policies that keep every answer, for what stays reachable
  under schedulers on the monotone fragment, and for orders of independent effects.
* `ConcurrencySeparation`: match then remove is not a take under interleaving (the race); a global
  lock around each deterministic body, with removal of one copy, restores exactly the serial atomic
  runs; in a sequential evaluator the encoding of a take of distinct atoms is exact; atomic firings
  with non-interfering footprints commute.
* `TakesAreFirings`: a ground firing of the step that reads distinct occurrences is, read through
  its labels, an admitted take of its rule with the take's result.
* `MM2ExecStep`: the effect of an MM2 exec step is an admitted ground firing of the step, whose
  admission checks neither the exec's patterns nor that every match was used; byte-least is a
  deterministic scheduler refining the free exec relation; MM2.1 staging is productive.
* `PrologOnTheStep`: depth-first search over leftmost resolution, sound and incomplete; the tree's
  Prolog evaluator is the depth-first handler over its atomic goals on the control-free fragment;
  `Logic.LP`'s SLD refutations are the answers of the leftmost SLD space on ground programs; cut as
  a scoped commit; `\+` operationally without stratification, and stratification as the adequacy
  profile under which an absence below saturated strata stays true; the logical update view of one
  invocation is its pre-state.
* `ClausesAsEquations`, with `ClausesAsEquationsControls`: definite clauses run as equations of
  value `true` on the compiled equation machine give their caller what Prolog's depth-first search
  gives, the same answers in the same order and the same end, for infinite and for silent runs too;
  if the machine's unifier may decline a cyclic binding, or an unknown procedure is an error, this
  holds of the queries that meet neither, and of every query once the machine checks each call and
  leaves the first that fails the check to Prolog's search. A clause with a cut is outside.
* `ClausesWithControl`, with `ClausesWithControlControls`: the same for clause bodies with cut,
  disjunction, the conditions `->` and `*->`, negation, `once`, tests and primitives that may raise
  errors. After any number of steps the machine can stop and give its state to Prolog's search, and
  it keeps exactly the alternatives that the search keeps.
* `DecidedConditions`: when a condition needs no alternative for its `else`, and when the store need
  not be put back, each with the exact condition on one input.
* `ClausesWithoutControl`: definite clauses are the part without control, step for step, so what is
  proved of them follows.
* `ClausesWithControlSimulation`: the machine for clauses with control as a simulation that counts
  steps, so that it composes with other ways to run a search and may take over in the middle.
* `LastCalls`: clauses tried one after the other in frames that are shared; the last call of a
  clause that nothing waits for goes on in the frame of its caller, a loop in constant room.
* `ClausesByReference`: any part of a program may be compiled. Compiled goals are text with a frame;
  a goal that is not compiled is read in its frame and left to the general search, and what comes
  after it stays as it was. The choice may be made anew before every step, in both directions.
* `CallsAsFunctions`, with `CallsAsFunctionsControls`: when a call is a function of what is known of
  its arguments. A big-step evaluation that finds its only answer, or its first, or that there is
  none, and otherwise declines; at any moment of a search the call may be replaced by what was
  found. What was not looked at may be anything. Later clauses may be refuted by calls in them that
  are only inspected, if nobody can change what is called.
* `InspectedArguments`: what to write down of the arguments of such a call: known, unbound, or fixed
  without being known. Only an argument that may become anything is an unbound variable.
* `UnfinishedEvaluations`: how far an evaluation has got that declines, is interrupted or never
  ends. It costs at most a constant for each step that the search has to make as well.
* `MeaningOfStores`: the rest of the search cannot tell the store that the call leaves from the
  store before the call with the results bound to the outputs.
* `AlternativesOfCalls`, with `AlternativesOfCallsControls`: who can tell. A call that is evaluated
  leaves nothing waiting; the search may leave alternatives all of which fail. After a commitment to
  a scope that holds the call nobody sees a difference. If one alternative that fails waits where the
  search has left some, nobody can tell by asking whether anything waits.
* `CallsAmongAnyGoals`: the same for Prolog with any other goals, which may write, change the program,
  catch errors, and ask whether anything waits.
* `EntriesOfCalls`: which arguments of a call are outputs, and that the results can always be bound.
* `EvaluationsOnCredit`: evaluations beside a search, with one account for all that is copied and
  for all that is lost. Everything together is at most a constant factor and a constant above the
  search alone.
* `EvaluatorOfCalls`, `EvaluationsOfTerms`: a program that evaluates calls, all of whose reports are
  right, and the search that uses it, for every program over terms of first order.
* `EvaluationsByReference`: the same beside the machine for compiled clauses with shared frames.
* `EvaluationsAmongAnyGoals`: the same for programs with any other goals, in the query and in the
  clauses, run on a stack whose height the other goals may ask for.
* `CollectionsInProlog`, `JoinsOfFacts`, `FunctionsOfListsInProlog`: when an ordered fold may consume
  successive answers directly, including the empty and exceptional cases.
* `LastCallsInPlace`, `EvaluationsInPieces`, `WhatPiecesHold`: when a final call can fill the open
  places of a result, and how to resume at a permitted jump while preserving the alternatives that
  other goals observe.
* `PeTTaAndHE`: PeTTa's and HE's strategy and observation; the narrowing from the step is open in
  the sequential evaluator and under a lock around each branch, and not open under the interleaving
  model of hyperpose; PeTTa's `with_mutex` and `transaction` commit to the first answer, so around a
  nondeterministic producer they lose answers; host effects and snapshot granularity as
  boundaries.
-/

@[expose] public section
