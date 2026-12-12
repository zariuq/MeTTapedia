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

namespace Mettapedia.Languages.Metamath.MM2CompressedProofAssertionResumeNegativeCanary

open Mettapedia.Languages.Metamath.MM2CompressedProofAssertionBridgeCanary
open Mettapedia.Languages.Metamath.MM2CompressedProofExecution
open Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveComputable

/-- A source row cannot stand in for a missing verifier-owned continuation:
without the captured accept rule the assertion return does not fire. -/
theorem missing_owned_continuation_blocks_assertion_resume :
    resumedScan ∉
      cFireReflectiveSourceExecFact (resumeProgram.erase acceptRuleCapture)
        compressedAssertionResumeDirective := by
  decide +kernel

#print axioms missing_owned_continuation_blocks_assertion_resume

end Mettapedia.Languages.Metamath.MM2CompressedProofAssertionResumeNegativeCanary
