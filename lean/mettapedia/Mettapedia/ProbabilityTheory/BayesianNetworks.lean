module

public import Mettapedia.ProbabilityTheory.BayesianNetworks.ComposedFunctionalExtension
public import Mettapedia.ProbabilityTheory.BayesianNetworks.ConditionedKernel
public import Mettapedia.ProbabilityTheory.BayesianNetworks.FunctionalExtension
public import Mettapedia.ProbabilityTheory.BayesianNetworks.DirectedGraph
public import Mettapedia.ProbabilityTheory.BayesianNetworks.BayesianNetwork
public import Mettapedia.ProbabilityTheory.BayesianNetworks.DSeparation
public import Mettapedia.ProbabilityTheory.BayesianNetworks.DSeparationSoundness
public import Mettapedia.ProbabilityTheory.BayesianNetworks.DiscreteLocalMarkov
public import Mettapedia.ProbabilityTheory.BayesianNetworks.FactorGraph
public import Mettapedia.ProbabilityTheory.BayesianNetworks.VariableElimination
public import Mettapedia.ProbabilityTheory.BayesianNetworks.ValuationBridge
public import Mettapedia.ProbabilityTheory.BayesianNetworks.MessagePassing
public import Mettapedia.ProbabilityTheory.BayesianNetworks.MessagePassingSchedule
public import Mettapedia.ProbabilityTheory.BayesianNetworks.MessagePassingLiterature
public import Mettapedia.ProbabilityTheory.BayesianNetworks.MessagePassingBridge
public import Mettapedia.ProbabilityTheory.BayesianNetworks.MessagePassingExactness
public import Mettapedia.ProbabilityTheory.BayesianNetworks.MessagePassingTreeSupport
public import Mettapedia.ProbabilityTheory.BayesianNetworks.MessagePassingBeliefExactness
public import Mettapedia.ProbabilityTheory.BayesianNetworks.MessagePassingTreeExactness
public import Mettapedia.ProbabilityTheory.BayesianNetworks.MessagePassingSemiringExamples

/-!
# Bayesian Networks (Entry Point)

This module collects the stable public entry points for the Bayesian-network /
factor-graph / variable-elimination / belief-propagation stack.

The intended public story is:

* graph and BN structure,
* discrete local-Markov and d-separation soundness for CPT joint measures,
* exact factor-graph inference (`VariableElimination`, `ValuationBridge`),
* semiring-generic belief propagation, with the incident-edge schedule interface
  as the preferred exactness API,
* local bridge lemmas and the attached-tree exactness support layer,
* first belief-exactness theorems on small tree fragments and reusable
  attached incoming subtrees,
* a small named tree-exactness family collecting the current fragment
  theorems, rather than a full general loopy-BP exactness claim,
* tiny executable semiring examples that show the same graph yielding
  different messages under different carriers.

Cross-domain bridges from empirical inheritance objects into this stack remain
opt-in from the logic side (`Logic.IntensionalInheritanceAll`), rather than
being re-exported here by default.

Heavier experimental files and large example collections remain opt-in imports.
-/
