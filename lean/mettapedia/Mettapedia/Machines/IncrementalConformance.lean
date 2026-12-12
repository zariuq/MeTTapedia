module

public import Mettapedia.Machines.IncrementalConformance.ForeignState
public import Mettapedia.Machines.IncrementalConformance.ForeignStateHandles
public import Mettapedia.Machines.IncrementalConformance.ForeignStateTrace
public import Mettapedia.Machines.IncrementalConformance.ForeignStateRenaming
public import Mettapedia.Machines.IncrementalConformance.ForeignQueryLifecycle
public import Mettapedia.Machines.IncrementalConformance.ForeignRegionSlots
public import Mettapedia.Machines.IncrementalConformance.ForeignRegionCheckpoints
public import Mettapedia.Machines.IncrementalConformance.DependencyInvalidation
public import Mettapedia.Machines.IncrementalConformance.LiveResources
public import Mettapedia.Machines.IncrementalConformance.TransferAccounting
public import Mettapedia.Machines.IncrementalConformance.BindingPublication
public import Mettapedia.Machines.IncrementalConformance.BatchedTransfer
public import Mettapedia.Machines.IncrementalConformance.NominalCallables
public import Mettapedia.Machines.IncrementalConformance.CallableObservationBoundary
public import Mettapedia.Machines.IncrementalConformance.CallableMatchingBoundary
public import Mettapedia.Machines.IncrementalConformance.CallableForeignBoundary
public import Mettapedia.Machines.IncrementalConformance.CallableNameSeparation

/-!
# Incremental execution: state, dependencies, resources and transport

These component contracts address four distinct obligations of an incremental
runtime. Foreign-state retention must preserve branch observations; candidate
reuse must respect dependency changes; cancelled ownership must cease retaining
unreachable resources; reduced transport must have explicit cost accounting.

Each component states its admitted fragment and its native integration boundary.
The collection is not a whole-language conformance theorem, a proof of a C
allocator or Prolog FFI, or a wall-clock performance theorem.
-/

@[expose] public section
