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

namespace Mettapedia.Languages.Metamath.MM2CompressedProofHeaderDuplicateCanary

open Mettapedia.Languages.Metamath.MM2CompressedProofHeaderCanary
open Mettapedia.Languages.ProcessCalculi.MORK
open Mettapedia.Languages.ProcessCalculi.MORK.ReflectiveComputable

/-- Duplicate detection has strictly earlier scheduler priority than the
ordinary explicit-hypothesis loader and therefore cannot allocate a second
copy of a mandatory hypothesis. -/
theorem duplicate_mandatory_label_faults_before_explicit_load :
    let final :=
      (cReflectiveSourceWorkQueueRunN .leaveInert 1 duplicateProgram).1
    duplicateFault ∈ final ∧ mandatoryHeap ∉ final := by
  decide +kernel

#print axioms duplicate_mandatory_label_faults_before_explicit_load

end Mettapedia.Languages.Metamath.MM2CompressedProofHeaderDuplicateCanary
