module

public import Mettapedia.GSLT.Core.CostBoundedReachability
public import Mettapedia.GSLT.Dynamics.MultiScaleExpenditure
public import Mettapedia.GSLT.Causality.TraceCostValuation
public import Mettapedia.Algebra.LevelSchedule
public import Mettapedia.GSLT.Dynamics.CostChannelSeparation
public import Mettapedia.GSLT.Dynamics.NeedCostAccounting
public import Mettapedia.GSLT.Core.ResourceAwareControl
public import Mettapedia.GSLT.Dynamics.ParallelExecutionAuthority
public import Mettapedia.GSLT.Dynamics.ParallelFuelContractionRefund
public import Mettapedia.Machines.BranchLocalNeed.CacheLaws

/-!
# The cost-and-parallelism contract, as one build target

The new laws and the existing developments they connect, imported together so
one target checks that they compose.

* ordered expenditure and budgets — `CostBoundedReachability`, with the
  multiscale expenditure grading as an instance (`MultiScaleExpenditure`);
* trace-invariant costs — `TraceCostValuation`;
* work, span and rounds — `LevelSchedule`, related to `WorkSpan` and kept apart
  from reservations, signed potential and search effort by
  `CostChannelSeparation`;
* demand and sharing — `NeedCostAccounting` over `ProofRelevantNeed`, beside
  the reference machine's cache laws;
* resource separation, observer-relative serialization, parallel admission and
  fuel leases — the existing `ResourceAwareControl`,
  `ParallelExecutionAuthority` and `ParallelFuelContractionRefund`.
-/

@[expose] public section
