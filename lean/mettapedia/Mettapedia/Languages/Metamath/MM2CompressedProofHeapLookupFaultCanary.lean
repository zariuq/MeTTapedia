module

public import Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultTerminalCanary
import all Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultTerminalCanary
public import Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultProbeCanary
import all Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultProbeCanary
public import Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultAdvanceCanary
import all Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultAdvanceCanary
public import Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultProofProbeCanary
import all Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultProofProbeCanary
public import Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultSelectCanary
import all Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultSelectCanary
public import Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultResultCanary
import all Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultResultCanary
@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultCanary

open Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupCanary
open Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultTerminalCanary
open Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultProbeCanary
open Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultAdvanceCanary
open Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultProofProbeCanary
open Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultSelectCanary
open Mettapedia.Languages.ProcessCalculi.MORK

/-- When compact index one is the first-free heap frontier, the same decoded
`B` reaches an explicit fault along one state-threaded path. -/
theorem lookup_one_at_frontier_faults_continuously :
    CReflectiveReachable .leaveInert 7 lookupFaultProgram
      lookupFaultAfterFault :=
  .step lookup_fault_terminal_selected
    (.step lookup_fault_initial_proof_probe_selected
      (.step lookup_fault_probe_selected
        (.step lookup_fault_assertion_probe_selected
          (.step lookup_fault_advance_selected
            (.step lookup_fault_proof_probe_selected
              (.step lookup_frontier_fault_selected .refl))))))

/-- Five transitions reach the first-free cursor only after consuming the
three inert cursor-zero handlers; the frontier fault is still queued. -/
theorem lookup_one_five_steps_not_faulted :
    missingOneFault ∉
      (ReflectiveComputable.cReflectiveSourceWorkQueueRunN .leaveInert 5
        lookupFaultProgram).1 := by
  simp only [ReflectiveComputable.cReflectiveSourceWorkQueueRunN,
    lookup_fault_terminal_selected, lookup_fault_initial_proof_probe_selected,
    lookup_fault_probe_selected, lookup_fault_assertion_probe_selected,
    lookup_fault_advance_selected]
  decide +kernel

#print axioms lookup_one_at_frontier_faults_continuously
#print axioms lookup_one_five_steps_not_faulted

end Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultCanary
