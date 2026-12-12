module

public import Mettapedia.Machines.Kernel.SingleAddressSpace
public import Mettapedia.Machines.Kernel.SingleAddressSpaceAsWritten
public import Mettapedia.Machines.Kernel.Delegation
public import Mettapedia.Machines.Kernel.SexOSGenesis
public import Mettapedia.Machines.Kernel.TraceReplay
public import Mettapedia.Machines.Kernel.AgentCoordination
public import Mettapedia.Machines.Kernel.CorrelatedReplies
public import Mettapedia.Machines.Kernel.BootAuthority
public import Mettapedia.Machines.Kernel.DelegationPolicy
public import Mettapedia.Machines.Kernel.AuthorityCustody
public import Mettapedia.Machines.Kernel.InvocationContext
public import Mettapedia.Machines.Kernel.IpcTaskWait
public import Mettapedia.Machines.Kernel.NetworkStartup
public import Mettapedia.Machines.Kernel.ProgramNetworkGrant
public import Mettapedia.Machines.Kernel.FilesRetirement
public import Mettapedia.Machines.Kernel.DisplayBands
public import Mettapedia.Machines.Kernel.DurablePublication
public import Mettapedia.Machines.Kernel.TerminalRelay
public import Mettapedia.Machines.Kernel.SessionInput
public import Mettapedia.Machines.Kernel.SharedCalls
public import Mettapedia.Machines.Kernel.EpochTransition
public import Mettapedia.Machines.Kernel.EpochLedger
public import Mettapedia.Machines.Kernel.EpochMemory
public import Mettapedia.Machines.Kernel.FrameLease
public import Mettapedia.Machines.Kernel.EpochHandover
public import Mettapedia.Machines.Kernel.EpochActivation
public import Mettapedia.Machines.Kernel.EpochDevice
public import Mettapedia.Machines.Kernel.EpochWriterLease
public import Mettapedia.Machines.Kernel.DmaLease
public import Mettapedia.Machines.Kernel.EpochDeviceReset
public import Mettapedia.Machines.Kernel.PartitionedFrameAllocation
public import Mettapedia.Machines.Kernel.ParkedCoreReplay
public import Mettapedia.Machines.Kernel.Arm64Phase3
public import Mettapedia.Machines.Kernel.Arm64Phase4
public import Mettapedia.Machines.Kernel.Arm64Phase5
public import Mettapedia.Machines.Kernel.NvmeMsix
public import Mettapedia.Machines.Kernel.BlockReadRun
public import Mettapedia.Machines.Kernel.FpuContext
public import Mettapedia.Machines.Kernel.ProtectionViews
public import Mettapedia.Machines.Kernel.FilesRestartSettlement
public import Mettapedia.Machines.Kernel.DevicePower

/-!
# Kernels of authority

Abstract cores of capability operating systems, and the instances that check concrete systems:

- `Delegation`: authority passed between subjects and revoked along its derivation; confinement within the
  closure of the genesis, and that closure realized by runs.
- `AgentCoordination`: the delegation core read as a coordination layer for agents sharing a mailbox;
  delegation and cascading revocation down a chain, and confinement of an outside agent.
- `AuthorityCustody`: a small product theory connecting the static authority envelope, current
  derivation state and retained exactly-once call custody; revocation blocks progress without
  erasing already accepted obligations.
- `InvocationContext`: authority derived from the authenticated current run, continuation strategy
  derived from the executing main or worker task, and custody conserved until settlement.
- `IpcTaskWait`: task-local IPC waiting, retained results across spurious wakes, and once-only delivery.
- `ProgramNetworkGrant`: per-run Network enrollment and correlated provider replies before activation.
- `SingleAddressSpace`: protection domains sharing one address space under protection keys; integrity of
  memory, rings, tables and reply slots, a fixed communication graph, authenticated replies, and memory
  reachable only along lent frames.
- `SingleAddressSpaceAsWritten`: the same kernel as SexOS writes it, the properties it loses, and the
  simulation showing both agree on every request the first accepts.
- `SexOSGenesis`: the SexOS boot genesis, generated from the table the Cesta kernel compiles.
- `EpochTransition`: the sealed snapshot-transform-swap-commit transition used by the first
  current-kernel ring integration; abort preserves the published bank and commit advances exactly once.
- `EpochLedger`: a bounded committed causal prefix with deterministic replay and the first
  adjacent-event erasure law for independently commuting inputs.
-/

@[expose] public section
