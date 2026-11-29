import Mettapedia.Tools.AuditStandardAxioms
import Mettapedia.ProbabilityTheory.MarkovChain.Audit
import Mettapedia.Algorithms.Retrieval.Audit
import Mettapedia.CognitiveArchitecture.Attention
import Mettapedia.CognitiveArchitecture.Memory
import Mettapedia.Algorithms.Retrieval
import Mettapedia.ProbabilityTheory.MarkovChain
import Mettapedia.PLN.Bridges.CognitiveArchitecture

/-! Kernel dependencies of the attention, memory and evidence bridge. -/

#audit_standard_axioms [
  Mettapedia.CognitiveArchitecture.Attention,
  Mettapedia.CognitiveArchitecture.Memory,
  Mettapedia.PLN.Bridges.CognitiveArchitecture,
  Mettapedia.ProbabilityTheory.MarkovChain.FiniteMassTransport]
