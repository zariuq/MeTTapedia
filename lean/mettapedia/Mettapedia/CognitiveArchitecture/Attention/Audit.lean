module

public import Mettapedia.Tools.AuditStandardAxioms
public import Mettapedia.ProbabilityTheory.MarkovChain.Audit
public import Mettapedia.Algorithms.Retrieval.Audit
public import Mettapedia.CognitiveArchitecture.Attention
public import Mettapedia.CognitiveArchitecture.Memory
public import Mettapedia.Algorithms.Retrieval
public import Mettapedia.ProbabilityTheory.MarkovChain
public import Mettapedia.PLN.Bridges.CognitiveArchitecture

/-! Kernel dependencies of the attention, memory and evidence bridge. -/

@[expose] public section

#audit_standard_axioms [
  Mettapedia.CognitiveArchitecture.Attention,
  Mettapedia.CognitiveArchitecture.Memory,
  Mettapedia.PLN.Bridges.CognitiveArchitecture,
  Mettapedia.ProbabilityTheory.MarkovChain.FiniteMassTransport]
