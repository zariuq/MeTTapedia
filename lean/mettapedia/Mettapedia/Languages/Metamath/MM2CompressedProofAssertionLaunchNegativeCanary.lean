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

namespace Mettapedia.Languages.Metamath.MM2CompressedProofAssertionLaunchNegativeCanary

open Mettapedia.Languages.Metamath.MM2CompressedProofAssertionBridgeCanary
open Mettapedia.Languages.Metamath.MM2CompressedProofExecution
open Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveComputable

/-- A heap assertion row without its admitted assertion header cannot launch
the shared assertion kernel. -/
theorem assertion_without_header_cannot_launch :
    normalControl ∉
      cFireReflectiveSourceExecFact (launchProgram.erase assertionHeader)
        compressedAssertionLaunchDirective := by
  decide +kernel

#print axioms assertion_without_header_cannot_launch

end Mettapedia.Languages.Metamath.MM2CompressedProofAssertionLaunchNegativeCanary
