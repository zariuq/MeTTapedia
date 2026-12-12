module

public import Mettapedia.Languages.Metamath.MM2CompressedProofHeaderCanary
import all Mettapedia.Languages.Metamath.MM2CompressedProofHeaderCanary
import all Mettapedia.Languages.Metamath.MM2CompressedProofHeaderExecution
import all Mettapedia.Languages.Metamath.MM2CompressedProofData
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

namespace Mettapedia.Languages.Metamath.MM2CompressedProofHeaderFinishCanary

open Mettapedia.Languages.Metamath.MM2CompressedProofHeaderCanary
open Mettapedia.Languages.Metamath.MM2CompressedProofHeaderExecution
open Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveComputable

/-- The exact header-end witness releases compact body scanning. -/
theorem exact_header_end_releases_body_scanner :
    bodyControl ∈
      (cFireReflectiveSourceExecFact (finishProgram 0)
        compressedHeaderFinishDirective) := by
  decide +kernel

/-- A mismatched header end cannot release the body scanner. -/
theorem wrong_header_end_cannot_release_body_scanner :
    bodyControl ∉
      (cFireReflectiveSourceExecFact (finishProgram 1)
        compressedHeaderFinishDirective) := by
  decide +kernel

#print axioms exact_header_end_releases_body_scanner
#print axioms wrong_header_end_cannot_release_body_scanner

end Mettapedia.Languages.Metamath.MM2CompressedProofHeaderFinishCanary
