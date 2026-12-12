module

public import Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupCanary
import all Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupCanary
@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultTerminalCanary

open Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupCanary
open Mettapedia.Languages.ProcessCalculi.MORK
open Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveComputable

theorem lookup_fault_terminal_selected :
    cReflectiveSourceWorkQueueStep .leaveInert lookupFaultProgram =
      some lookupFaultAfterTerminal := by
  decide +kernel

#print axioms lookup_fault_terminal_selected

end Mettapedia.Languages.Metamath.MM2CompressedProofHeapLookupFaultTerminalCanary
