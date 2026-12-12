module

public import Mettapedia.CognitiveArchitecture.Agent.WorldState
public import Mettapedia.CognitiveArchitecture.Agent.GoalCommitment
public import Mettapedia.CognitiveArchitecture.Agent.GoalContinuity
public import Mettapedia.CognitiveArchitecture.Agent.ChronologicalWorldModel
public import Mettapedia.CognitiveArchitecture.Agent.MultiAgentFusionNoGo
public import Mettapedia.CognitiveArchitecture.Agent.WorldModelRegimeSeparation
public import Mettapedia.CognitiveArchitecture.Agent.ContextEpoch
public import Mettapedia.CognitiveArchitecture.Agent.InstructionScope
public import Mettapedia.CognitiveArchitecture.Agent.ContextAttention
public import Mettapedia.CognitiveArchitecture.Agent.EffectReceiptProjection
public import Mettapedia.CognitiveArchitecture.Agent.WorkReporting
public import Mettapedia.CognitiveArchitecture.Agent.EffectBrokerNoninterference
public import Mettapedia.CognitiveArchitecture.Agent.OpenEndedContext
public import Mettapedia.CognitiveArchitecture.Agent.WorldOfViewsBridge
public import Mettapedia.CognitiveArchitecture.Agent.ReproducibleBuildView
public import Mettapedia.CognitiveArchitecture.Agent.ReproducibleBuildReplay
public import Mettapedia.CognitiveArchitecture.Agent.RevisionLineage
public import Mettapedia.CognitiveArchitecture.Agent.ProtectedSelfRevision
public import Mettapedia.CognitiveArchitecture.Agent.PatienthoodWellbeing
public import Mettapedia.CognitiveArchitecture.Agent.WellbeingObserverTransformationBoundary
public import Mettapedia.CognitiveArchitecture.Agent.ContextCertificate
public import Mettapedia.CognitiveArchitecture.Agent.TaskPhase
public import Mettapedia.CognitiveArchitecture.Agent.PermissiveActionGraph
public import Mettapedia.CognitiveArchitecture.Agent.AddressedEffects
public import Mettapedia.CognitiveArchitecture.Agent.RelationalAtlas
public import Mettapedia.CognitiveArchitecture.Agent.ConversationContinuation
public import Mettapedia.CognitiveArchitecture.Agent.WellbeingAssessment
public import Mettapedia.CognitiveArchitecture.Agent.CodingAgent

/-!
# General agent-architecture interfaces

Typed operational state, commitments, context epochs, plural world models,
effect receipts, and authority-preserving execution boundaries.  These
interfaces are architecture-neutral; particular agents are downstream
instances.  Public work reporting separates activity metadata from commentary
and preserves that distinction when preparing summary input.
Reproducible event histories use the same weakest-sufficient-view
boundary without treating a bounded context as the authoritative ledger;
declared build views connect to that order through a separate bridge.
Assessment views retain occurrence, assessor, interpretation and quality keys
alongside their actual typed evidence; restriction and compatible composition
preserve that provenance without assigning patienthood or experienced wellbeing.
-/

@[expose] public section
