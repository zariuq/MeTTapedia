module

public import Mettapedia.Languages.Metamath.MM2CompressedProofExecutionCanary
import all Mettapedia.Languages.Metamath.MM2CompressedProofExecutionCanary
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

namespace Mettapedia.Languages.Metamath.MM2CompressedProofCrossWordPrefixProbeCanary

open Mettapedia.Languages.Metamath.MM2CompressedProofExecutionCanary
open Mettapedia.Languages.ProcessCalculi.MORK
open Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveComputable

/-- `A` is terminal, so the reloaded prefix handler is tried and remains
inert before terminal decoding. -/
theorem cross_word_prefix_probe_selected :
    cReflectiveSourceWorkQueueStep .leaveInert
        compressedCrossWordAfterAdvance =
      some compressedCrossWordAfterPrefixProbe := by
  decide +kernel

#print axioms cross_word_prefix_probe_selected

end Mettapedia.Languages.Metamath.MM2CompressedProofCrossWordPrefixProbeCanary
