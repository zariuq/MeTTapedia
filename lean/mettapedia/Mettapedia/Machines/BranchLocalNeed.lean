module

public import Mettapedia.Machines.BranchLocalNeed.AllocationBound
public import Mettapedia.Machines.BranchLocalNeed.CacheLaws
public import Mettapedia.Machines.BranchLocalNeed.CallTimeChoiceAgreement
public import Mettapedia.Machines.BranchLocalNeed.CallTimeChoiceBackward
public import Mettapedia.Machines.BranchLocalNeed.CallTimeChoiceControls
public import Mettapedia.Machines.BranchLocalNeed.CallTimeChoiceLicence
public import Mettapedia.Machines.BranchLocalNeed.CallTimeChoiceOrdered
public import Mettapedia.Machines.BranchLocalNeed.CallTimeChoiceScheduled
public import Mettapedia.Machines.BranchLocalNeed.CallTimeChoiceStrict
public import Mettapedia.Machines.BranchLocalNeed.CallTimeChoiceTransport
public import Mettapedia.Machines.BranchLocalNeed.DependentService
public import Mettapedia.Machines.BranchLocalNeed.ExecutionMachine
public import Mettapedia.Machines.BranchLocalNeed.HeapIndex
public import Mettapedia.Machines.BranchLocalNeed.InferenceControl
public import Mettapedia.Machines.BranchLocalNeed.InteractionAuthority
public import Mettapedia.Machines.BranchLocalNeed.InteractionValuation
public import Mettapedia.Machines.BranchLocalNeed.LocalStepPaths
public import Mettapedia.Machines.BranchLocalNeed.LocalSteps
public import Mettapedia.Machines.BranchLocalNeed.ProtocolBridge
public import Mettapedia.Machines.BranchLocalNeed.ReferenceSemantics
public import Mettapedia.Machines.BranchLocalNeed.Representation
public import Mettapedia.Machines.BranchLocalNeed.RepresentationNativeTypes
public import Mettapedia.Machines.BranchLocalNeed.SharedContinuationInstance
public import Mettapedia.Machines.BranchLocalNeed.Worlds

/-!
# Branch-local call-by-need machines

Subject-level import inventory, including explicit instances and boundary
controls. Individual foundational modules do not import this inventory.
Language-specific adapters are intentionally excluded.
-/

@[expose] public section
