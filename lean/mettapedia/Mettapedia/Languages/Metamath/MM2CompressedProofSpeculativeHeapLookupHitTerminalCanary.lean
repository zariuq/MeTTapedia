module

public import Mettapedia.Languages.Metamath.MM2CompressedProofSpeculativeHeapLookupCanary
import Mettapedia.Tools.KernelReflexivity
meta import Mettapedia.Tools.KernelReflexivity
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Repr
import all Mettapedia.Languages.Metamath.MM2CompressedProofSpeculativeHeapLookupCanary


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Mettapedia.Languages.Metamath.MM2CompressedProofSpeculativeHeapLookupHitTerminalCanary

open Mettapedia.Languages.Metamath.MM2CompressedProofExecution
open Mettapedia.Languages.Metamath.MM2CompressedProofSpeculativeHeapLookupCanary
open Mettapedia.Languages.ProcessCalculi.MORK
open Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveComputable
open Mettapedia.Languages.ProcessCalculi.MORK.WQComputable

theorem speculative_hit_terminal_selected :
    cReflectiveSourceWorkQueueStep .leaveInert speculativeHitProgram =
      some speculativeHitAfterTerminal := by
  kernel_reflexivity

/-- The first transition exposes exactly the six verifier rules needed by the
lookup phase.  This small interface receipt prevents later proofs from
normalizing the terminal transition again. -/
theorem speculative_hit_after_terminal_supported_exact :
    cSupportedSourceExecFacts speculativeHitAfterTerminal =
      [compressedProofStepDirective, compressedAssertionLaunchDirective,
       compressedHeapLookupFaultDirective, compressedHeapLookupAdvanceDirective,
       speculativeDirectProofDirective, speculativeDirectAssertionDirective] := by
  rfl

#print axioms speculative_hit_terminal_selected
#print axioms speculative_hit_after_terminal_supported_exact

end Mettapedia.Languages.Metamath.MM2CompressedProofSpeculativeHeapLookupHitTerminalCanary
