module

public import Mettapedia.Machines.SourceSnapshot
public import Mettapedia.Machines.LevinSearch
public import Mettapedia.Machines.ReadCertifiedQueryReuse
public import Mettapedia.Machines.ReadOnlyQuery.RecursiveQuestions
public import Mettapedia.Machines.ValidatedCommit
public import Mettapedia.Machines.Cursor.ReadOnlyQuery
public import Mettapedia.Machines.Cursor.ProducerOccurrenceLog
public import Mettapedia.Machines.Cursor.SharedFactorCost
public import Mettapedia.Machines.Cursor.SharedFactorMachine
public import Mettapedia.Machines.Cursor.SuffixForwarding
public import Mettapedia.Machines.Cursor.ForwardedTableStore
public import Mettapedia.Machines.Cursor.TermPathPostingRefinement
public import Mettapedia.Machines.Cursor.KeyedPostingChains
public import Mettapedia.Machines.Cursor.SharedFactor
public import Mettapedia.Machines.ConeDuality
public import Mettapedia.Machines.BranchLocalNeed
public import Mettapedia.Machines.DepthFirstStack
public import Mettapedia.Machines.OrderedAliasPartition
public import Mettapedia.Machines.ObservedUndoLog
public import Mettapedia.Machines.MarkedCycles
public import Mettapedia.Machines.AssignableArguments
public import Mettapedia.Machines.AssignableArgumentsControls
public import Mettapedia.Machines.MarkedCyclesControls
public import Mettapedia.Machines.RevisionedOccurrenceStore
public import Mettapedia.Machines.RevisionDependencySet
public import Mettapedia.Machines.NestedQuerySchedule
public import Mettapedia.Machines.NestedQueryObservation
public import Mettapedia.Machines.FunctionalCorrespondence
public import Mettapedia.Machines.MachineSubstrate
public import Mettapedia.Machines.MachineRefinement
public import Mettapedia.Machines.ProductiveCoreAdapters
public import Mettapedia.Machines.SourceProducerCardinality
public import Mettapedia.Machines.ExecutionHints
public import Mettapedia.Machines.ProductiveFunctionalMachines
public import Mettapedia.Machines.ProductiveCoreOrdered
public import Mettapedia.Machines.Refocusing
public import Mettapedia.Machines.RefocusingSchedules
public import Mettapedia.Machines.RefocusingQueries
public import Mettapedia.Machines.RefocusingAuthored
public import Mettapedia.Machines.CategoricalAbstractMachine
public import Mettapedia.Machines.CategoricalAbstractMachineGraph
public import Mettapedia.Machines.OccurrenceMachine
public import Mettapedia.Machines.OccurrenceCone
public import Mettapedia.Machines.ReceiptReachability
public import Mettapedia.Machines.RunObservation
public import Mettapedia.Machines.IdentityPressureSchedule
public import Mettapedia.Machines.RefusalObservation
public import Mettapedia.Machines.RepeatedCalls
public import Mettapedia.Machines.SelfReadingTable
public import Mettapedia.Machines.TraceObservationBoundary
public import Mettapedia.Machines.OSLFConeBridge
public import Mettapedia.Machines.SpaceServiceChecks
public import Mettapedia.Machines.NativeStoreTransactions
public import Mettapedia.Machines.NativeStoreScopes
public import Mettapedia.Machines.NativeStoreResources
public import Mettapedia.Machines.NativeDiskIndex
public import Mettapedia.Machines.NativeProviderIndex
public import Mettapedia.Machines.NativeStoreMaximum
public import Mettapedia.Machines.NativeScalarText
public import Mettapedia.Machines.NativeProviderConstraints
public import Mettapedia.Machines.NativeProviderDomain
public import Mettapedia.Machines.NativeProviderAdmission
public import Mettapedia.Machines.NativeProviderPolicy
public import Mettapedia.Machines.NativeProviderClaims
public import Mettapedia.Machines.Kernel
public import Mettapedia.Machines.VersionedValidation
public import Mettapedia.Machines.MixedExecution
public import Mettapedia.Machines.VariableCells
public import Mettapedia.Machines.NameSupplies.Shares
public import Mettapedia.Machines.NameSupplies.Pools
public import Mettapedia.Machines.NameSupplies.SharedSupplies
public import Mettapedia.Machines.NameSupplies.PositionBounds
public import Mettapedia.Machines.NameSupplies.PortableNames
public import Mettapedia.Machines.NameSupplies.HashCollision
public import Mettapedia.Machines.NameSupplies.CeTTaNames
public import Mettapedia.Machines.NameSupplies.Pedigree
public import Mettapedia.Machines.NameSupplies.BalancedPieces
public import Mettapedia.Machines.NameSupplies.SiblingPushes
public import Mettapedia.Machines.NameSupplies.ContentNames

/-!
# Abstract-machine foundations

Shared term substrates, distinct evaluation controls, reachability cones,
refinement contracts for deterministic abstract machines, and
occurrence-preserving finite branching with explicit completion and
interruption observations for nondeterministic answer streams, together with
constructive boundaries on what flattened traces can reconstruct and exact
guards for causal-receipt reachability.

Finite source-resolved collection producers use shared body and call cursors.
Their direct, optional and producer workers preserve ordered occurrences,
captured append contexts, invocation-local commitment and retained stop phases.
The total supported cursor and every bounded prefix agree with the independent
source interpreter; native lowering has its own correspondence boundary.

Adaptive reads use the shared cursor protocol. Their retained read certificates
support validated resumption and certified reuse without introducing another
binding store or identifying a logical observation with mutable native memory.
The common resumable trajectory applies to retained adaptive reads, scheduled
premise states, PeTTa program jobs and owned effect sessions. Snapshot runners
keep their selected world; changing a pure query's world requires validating
its performed reads. Effect sessions interpret only fresh events, and
cancellation keeps the committed world and history. Writes computed from reads
of a shared store commit only after their read certificate is validated against
the current store; accepted commitments are serializable, refused ones change
nothing, and the owned host publishes each accepted write list once.

A question that asks further questions, such as the type of an expression, may keep
the answers it gets. From a right store the answers and the reads are those of a run
without a store, and with everything kept the number of questions run is the number
of different questions asked. An answer stays right as far as its reads go, those of
the further questions included.

A nested query whose bodies may write the store it reads has a source schedule:
each level is read once when its branch is reached, and branches run in the
order of that read.  Fusing levels into one join over the initial store is that
schedule exactly where no body changes the store, and differs where one does.

Deterministic control cores instantiate the common event-machine interface
through ordered operational occurrences. Bare missing transitions remain
stuck; answer cores use their checked answer observer. Exact finite traces,
residuals and work accounts connect those instances to the existing CEK and
Krivine machines without assuming source termination.

Kinded refocusing uses paths of licensed frames and an explicit focus. Its
source-step observer preserves residuals and instruction costs; local search
credits exclude endless administration while allowing computational divergence.
Authored MeTTaIL frames connect its stacks to the existing context representation.

The historical categorical abstract machine supplies a compiled-code instance
with independent source evaluation, instruction transitions and executable
readback. Its strict and neutral profiles retain their distinct instruction
rules; compiled answers require both an empty code sequence and an empty stack.
Its value-graph form keeps values in a heap of cells: recursion closes a cyclic
environment by updating one couple in place, delayed bodies are forced on demand
and re-run on each use, and finite observations of the graph agree with the
source values that compiled code computes.
-/

@[expose] public section
