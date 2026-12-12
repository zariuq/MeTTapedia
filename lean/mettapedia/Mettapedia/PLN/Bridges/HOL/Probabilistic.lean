module

public import Mettapedia.PLN.Bridges.HOL.Probabilistic.EmpiricalSpecialCase
public import Mettapedia.PLN.Bridges.HOL.Probabilistic.Regression
public import Mettapedia.PLN.Bridges.HOL.Probabilistic.BenchmarkBridge
public import Mettapedia.PLN.Bridges.HOL.Probabilistic.HierarchicalStrengthBridge
public import Mettapedia.PLN.Bridges.HOL.Probabilistic.HierarchicalRegression
public import Mettapedia.PLN.Bridges.HOL.Probabilistic.BeliefBridge
public import Mettapedia.PLN.Bridges.HOL.Probabilistic.BenchmarkBeliefBridge
public import Mettapedia.PLN.Bridges.HOL.Probabilistic.BeliefRegression

/-!
# PLN-facing Probabilistic HOL bridges

Empirical, benchmark, belief, and regression interfaces connecting the core
semantic `ProbHOL` layer to PLN world-model and rule-family consumers.
-/

@[expose] public section
