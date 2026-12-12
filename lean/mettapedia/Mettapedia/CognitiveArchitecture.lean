module

public import Mettapedia.CognitiveArchitecture.Main
public import Mettapedia.CognitiveArchitecture.Attention
public import Mettapedia.CognitiveArchitecture.Memory
public import Mettapedia.CognitiveArchitecture.ActiveInferenceActuation
public import Mettapedia.CognitiveArchitecture.ReciprocalInteraction
public import Mettapedia.CognitiveArchitecture.CalibrationTransport
public import Mettapedia.CognitiveArchitecture.CharterRevision
public import Mettapedia.CognitiveArchitecture.RevisionAfterSurprise
public import Mettapedia.CognitiveArchitecture.SampledObservation
public import Mettapedia.CognitiveArchitecture.Agent.ContextCuration

/-!
# Cognitive architecture

Shared motivational, attentional, memory and agent-state mechanisms. Generic
machine contracts, retrieval algorithms and Markov transport retain their own
subject libraries; evidence connections are explicit PLN bridges.
-/

@[expose] public section
