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
* `PeTTaAndHE`: PeTTa's and HE's strategy and observation; the narrowing from the step is open in
  the sequential evaluator and under a lock around each branch, and not open under the interleaving
  model of hyperpose; PeTTa's `with_mutex` and `transaction` commit to the first answer, so around a
  nondeterministic producer they lose answers; host effects and snapshot granularity as
  boundaries.
-/

@[expose] public section
