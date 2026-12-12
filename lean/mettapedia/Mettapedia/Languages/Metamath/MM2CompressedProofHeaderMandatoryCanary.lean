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

namespace Mettapedia.Languages.Metamath.MM2CompressedProofHeaderMandatoryCanary

open Mettapedia.Languages.Metamath.MM2CompressedProofHeaderCanary

/-- Loading a mandatory hypothesis uses the same fresh node identity for the
node record and the corresponding heap entry, then advances both counters. -/
theorem mandatory_load_allocates_same_node_and_heap_identity :
    mandatoryNode ∈ mandatoryFinal ∧
      mandatoryHeap ∈ mandatoryFinal ∧
      mandatoryMarker ∈ mandatoryFinal ∧
      machine 1 1 0 ∈ mandatoryFinal ∧
      headerControl 1 ∈ mandatoryFinal := by
  decide +kernel

#print axioms mandatory_load_allocates_same_node_and_heap_identity

end Mettapedia.Languages.Metamath.MM2CompressedProofHeaderMandatoryCanary
