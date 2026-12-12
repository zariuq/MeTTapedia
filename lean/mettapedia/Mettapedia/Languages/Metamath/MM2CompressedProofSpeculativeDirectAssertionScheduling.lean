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

namespace Mettapedia.Languages.Metamath.MM2CompressedProofSpeculativeDirectAssertionScheduling

open Mettapedia.Languages.Metamath.MM2CompressedProofExecution
open Mettapedia.Languages.Metamath.MM2CompressedProofSpeculativeHeapLookupCanary
open Mettapedia.Languages.ProcessCalculi.MORK

/-- Once the generated proof-valued direct probe is consumed, the generated
assertion-valued probe is the next physical scheduler candidate. -/
theorem select_direct_assertion_after_direct_proof :
    selectNextScheduled
        [compressedProofStepDirective, compressedAssertionLaunchDirective,
         compressedHeapLookupFaultDirective,
         compressedHeapLookupAdvanceDirective,
         speculativeDirectAssertionDirective] =
      some speculativeDirectAssertionDirective := by
  kernel_reflexivity

#print axioms select_direct_assertion_after_direct_proof

end Mettapedia.Languages.Metamath.MM2CompressedProofSpeculativeDirectAssertionScheduling
