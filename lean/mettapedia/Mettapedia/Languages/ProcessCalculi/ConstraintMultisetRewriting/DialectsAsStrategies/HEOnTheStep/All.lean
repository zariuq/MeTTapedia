module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.FramedMachines
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.FramedPreparation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.HEMachine
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ScheduledAlternatives.Completed
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ExpressionCollection.Completed
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ExpressionCollection.ReachedWordControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.NamedDifferences
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.RowWorlds
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.Triangle

/-!
# HE on the step

* `FramedMachines`: a machine with a world, a control, first-order continuation frames and published
  answers, placed on the step's store with one occurrence per component. For a local machine
  (every transition pops and pushes frames and is the same move over any base of the stack), one
  transition is one firing: a strong bisimulation, with the answer bag and the world as readouts,
  no administrative firings and the same divergence. Without locality the step misses transitions.
  `FramedPreparation` adds preparatory control with a local footprint.
* `RowWorlds`: a framed machine whose world is a list of rows, one occurrence per row; each move
  reads the rows of its declared region and makes the complete observation of the region. For a
  world-local machine this is a strong bisimulation, and a firing reads exactly its region.
* `HEMachine`: the model of HE's retained-control machine, read-only and with a shared world, is
  local (all its transition rules), so it is strongly bisimilar to the step restricted to one ground
  rule instance per transition, with matching a premise of the transition.
* `ScheduledAlternatives`, `ExpressionCollection`: HE's agenda of pending alternatives and
  immediate answers, and the collection of a completed expression before its results are issued,
  each with its compositional completion.
* `Triangle`: HE's read-only machine on the step and HE → PeTTa → PeTTa's store projection, compared
  on two observations. Both reach the loaded store on a program whose PeTTa run only reads; in this
  one-cell encoding the read words differ, and removal separates the stores
  (`NamedDifferences.removal`).
* `NamedDifferences`: removal, re-evaluation by return type, held arguments under `%Undefined%`,
  quotation, captured match, syntax size and effectful `let`, each a program with HE's and PeTTa's
  outcomes.
-/

@[expose] public section
