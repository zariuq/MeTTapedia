module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.TransitionMaps
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.HeatingBisimulation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.RhoChannelFragment
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.RhoPeekOutside
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.NarrowingToRho
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.RhoRedexAmbiguity
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.GroundFirings
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReadOnlyQuery
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.MonotoneInference
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.LinearTake
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.RefinedScheduler
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ChrApplication

/-!
# Fragments of the step

A fragment is a property of rule sets; no rule of the language is forbidden. Each named fragment
carries its theorem and controls just inside and just outside it.

* **Maps of transition systems** (`TransitionMaps`): functional bisimulations, open maps and their
  path lifting, observations with the identity as the whole view, OSLF's possibility and necessity
  types pulled back along them, and bisimilarity read through them in GSLT.
* **Take and make** (`HeatingBisimulation`): every rule set without reads and checks is, through
  heating, strongly bisimilar to reduction modulo associativity, unit and symmetry of composition, on
  the configurations whose knowledge the chosen solution models. The structural congruence enters
  only through heating. On those configurations the absence-guarded `spawn` has no such
  bisimulation, while `make T`, the same rule without its guard, has one.
* **Channel communication** (`RhoChannelFragment`): the rules that take one message and one receiver
  on the same name and make the continuation, one rule instance per redex, are strongly bisimilar to
  rho's communication with ordinary substitution (the semantic-substitution profile is not
  covered); the reflection rule lies just outside, and so does a receive that keeps its message
  (`RhoPeekOutside`).
* **The narrowing** (`NarrowingToRho`): reading a heated store as one process is an open map onto
  that reduction of rho, whose fibres are heating classes; that reduction is the step observed
  through the narrowing.
  Lifts are unique up to heating, not on firings, already on rho's own communication
  (`RhoRedexAmbiguity`). On the ground step, among firings without queries whose checks are none or
  one absence guard, exactly those without a check stay admitted beside every store; no theorem links
  this to the narrowing. Absence is seen by the whole-store view.
* **Read-only queries** (`ReadOnlyQuery`): the store is unchanged and a query is never a cause; both
  orders agree whenever the query's survival of the other firing is entailed, which is discharged
  on ground terms.
* **Monotone inference** (`MonotoneInference`): over ground terms, the facts that stay reachable from
  any run are Datalog's least model, the least fixed point of the immediate-consequence operator,
  whatever the order.
* **Linear take** (`LinearTake`): on the ground step, monotone under union, and independent firings
  without checks interchange.
* **Schedulers** (`RefinedScheduler`): a scheduler fires only firings the step admits, so it is a
  refinement of the step and sound by construction; it need not be complete.
* **Constraint Handling Rules** (`ChrApplication`): the transition Apply is one firing of a rule that
  the store holds. Conversely such a firing is an Apply exactly when the constraints that it keeps are
  distinct: two reads of the step may share an occurrence, two heads of a CHR rule may not. So each
  rule application of CHR's refined semantics is a firing of the step. That the whole of that
  semantics is a scheduler in the sense above is not stated.
-/

@[expose] public section
