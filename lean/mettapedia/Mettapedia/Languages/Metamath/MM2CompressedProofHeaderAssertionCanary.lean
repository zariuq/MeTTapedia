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

namespace Mettapedia.Languages.Metamath.MM2CompressedProofHeaderAssertionCanary

open Mettapedia.Languages.Metamath.MM2CompressedProofHeaderCanary

/-- An explicit assertion is a suspended operation: loading it allocates a
heap entry but no proof node and does not advance the node counter. -/
theorem assertion_load_advances_heap_without_allocating_node :
    assertionHeap ∈ assertionFinal ∧
      machine 1 0 0 ∈ assertionFinal ∧
      mandatoryNode ∉ assertionFinal := by
  decide +kernel

#print axioms assertion_load_advances_heap_without_allocating_node

end Mettapedia.Languages.Metamath.MM2CompressedProofHeaderAssertionCanary
