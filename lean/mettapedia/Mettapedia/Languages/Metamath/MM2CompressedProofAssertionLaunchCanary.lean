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

namespace Mettapedia.Languages.Metamath.MM2CompressedProofAssertionLaunchCanary

open Mettapedia.Languages.Metamath.MM2CompressedProofAssertionBridgeCanary
open Mettapedia.Languages.Metamath.MM2CompressedProofExecution
open Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveComputable

/-- A compact assertion reference launches exactly one normal assertion
invocation through the shared assertion-control vocabulary. -/
theorem assertion_reference_launches_shared_normal_kernel :
    normalControl ∈ launchFinal := by
  decide +kernel

#print axioms assertion_reference_launches_shared_normal_kernel

end Mettapedia.Languages.Metamath.MM2CompressedProofAssertionLaunchCanary
