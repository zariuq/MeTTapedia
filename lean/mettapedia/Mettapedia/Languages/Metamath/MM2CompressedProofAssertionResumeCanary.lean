module

public import Mettapedia.Languages.Metamath.MM2CompressedProofAssertionBridgeCanary
import all Mettapedia.Languages.Metamath.MM2CompressedProofAssertionBridgeCanary
import all Mettapedia.Languages.Metamath.MM2CompressedProofExecution
import all Mettapedia.Languages.Metamath.MM2DataEncoding
import all Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveExecution
import all Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveSinkBatchRemoval
import all Mettapedia.Languages.Metamath.SourceStateGSLT
import all Mettapedia.Languages.ProcessCalculi.MORK.GSLTSemantics
import all Mettapedia.Languages.ProcessCalculi.MORK.MM2Surface
import all Mettapedia.Languages.ProcessCalculi.MORK.ProofRelevantGSLT
import all Mettapedia.GSLT.Core.ProofRelevantGSLT
import all Mettapedia.GSLT.LanguageDef.InferenceLanguageWireFormat
@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Mettapedia.Languages.Metamath.MM2CompressedProofAssertionResumeCanary

open Mettapedia.Languages.Metamath.MM2CompressedProofAssertionBridgeCanary
open Mettapedia.Languages.Metamath.MM2CompressedProofExecution

/-- Returning from the shared normal assertion kernel restores both the
compact scanner state and its exact verifier-owned continuation rules. -/
theorem assertion_return_restores_compact_scanner :
    resumedScan ∈ resumeFinal ∧
      compressedPrefixRule ∈ resumeFinal ∧
      compressedAssertionLaunchRule ∈ resumeFinal ∧
      compressedAcceptRule ∈ resumeFinal := by
  decide +kernel

#print axioms assertion_return_restores_compact_scanner

end Mettapedia.Languages.Metamath.MM2CompressedProofAssertionResumeCanary
