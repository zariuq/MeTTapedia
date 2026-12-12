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

namespace Mettapedia.Languages.Metamath.MM2CompressedProofAssertionRejoinNegativeCanary

open Mettapedia.Languages.Metamath.MM2CompressedProofAssertionBridgeCanary
open Mettapedia.Languages.Metamath.MM2CompressedProofExecution
open Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveComputable

/-- A formula with the wrong assertion occurrence cannot satisfy the
continuation, even when its formula and stack position are unchanged. -/
theorem wrong_assertion_occurrence_cannot_rejoin :
    resultNode ∉
      cFireReflectiveSourceExecFact wrongOccurrenceRejoinProgram
        compressedAssertionRejoinDirective := by
  decide +kernel

#print axioms wrong_assertion_occurrence_cannot_rejoin

end Mettapedia.Languages.Metamath.MM2CompressedProofAssertionRejoinNegativeCanary
