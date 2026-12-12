/-
# Cognitive Architecture Formalization

This module provides formal mathematical frameworks for AGI cognitive architectures,
specifically MetaMo (Motivational Meta-Model), OpenPsi, and MicroPsi.

## Modules

### MetaMo
A general mathematical framework for motivational dynamics based on Q-modules
over commutative quantales. Key results include:
- Commutativity of appraisal and decision functors
- Stability via Banach fixed-point theorem

### OpenPsi (Corrected)
A concrete instantiation of MetaMo based on Dörner's Psi theory with:
- **6 Demands** (Energy, Water, Integrity, Affiliation, Certainty, Competence)
- **4 Modulators** (Activation, Resolution, SecuringThreshold, SelectionThreshold)
- Fuzzy satisfaction computation
- Lowest-satisfaction action selection
- **QModule instance over ℝ≥0∞**

### MicroPsi
Joscha Bach's cognitive architecture with:
- **7 Demands** (Food, Water, Intactness, Affiliation, Certainty, Competence, Exploration)
- **PAD Emotional Model** (Pleasure, Arousal, Dominance)
- Utility-based action selection with emotional modulation
- **QModule instance over ℝ≥0∞**

### Bridges
Connections between modules:
- **PLN-MetaMo Bridge**: PLN truth values parameterize MetaMo dynamics
- **OpenPsi-MicroPsi Bridge**: Formal comparison of the two architectures
- **Model Expressiveness**: What each model can express that the other cannot
- **Missing Value Systems**: Value systems neither model can express

### Consciousness criteria and phenomenal descriptions
Context-sensitive realization contracts, rooted relational content presentations,
partial reports and open physical/phenomenal/indexical information bases.
Independent appraisal coordinates are preserved. Experiential interpretation and
subject identity require additional premises beyond these mathematical models.
Evidence-bearing assessment views retain exact provenance and distinguish
possible outcomes, interpretation-family coverage and complete temporal profiles.

### Values (NEW)
Unified value system extending OpenPsi/MicroPsi to handle full scope of human values:
- **Schwartz's 10 Basic Values** with circular structure
- **Haidt's 6 Moral Foundations** with profile variations
- **Deontological Constraints** (forbidden/required actions)
- **Relational Values** (trust, loyalty, love for specific individuals)
- **Temporal Values** (legacy, future generations, sustainability)
- **Meta-Values** (value learning, moral uncertainty, corrigibility)

## Key Difference: OpenPsi vs MicroPsi

| Aspect | OpenPsi | MicroPsi |
|--------|---------|----------|
| Emotional Model | 4 Modulators | PAD (3 dimensions) |
| Demands | 6 | 7 (adds Exploration) |
| Action Selection | Lowest satisfaction | Utility-based |

## References

- Goertzel & Lian, "Weakness and Its Quantale: Plausibility Theory from First Principles"
- Cai, Goertzel et al., "OpenPsi: Realizing Dörner's 'Psi' Cognitive Model" (AGI 2011)
- Bach, "MicroPsi 2: Modeling Motivation" (AGI 2015)
- Goertzel et al., "Probabilistic Logic Networks"
-/

module

public import Mettapedia.CognitiveArchitecture.MetaMo.Main
public import Mettapedia.CognitiveArchitecture.Consciousness
public import Mettapedia.CognitiveArchitecture.Agent
public import Mettapedia.CognitiveArchitecture.CollectiveAgency
public import Mettapedia.CognitiveArchitecture.Agent.Bridges.PLN
public import Mettapedia.CognitiveArchitecture.AttentionEconomy
public import Mettapedia.CognitiveArchitecture.Memory
public import Mettapedia.CognitiveArchitecture.Attention
public import Mettapedia.CognitiveArchitecture.AttentionEconomyResourceControl
public import Mettapedia.CognitiveArchitecture.CognitiveSchematic
public import Mettapedia.CognitiveArchitecture.CognitiveSchematicAttentionEconomy
public import Mettapedia.CognitiveArchitecture.CognitiveSynergy
public import Mettapedia.CognitiveArchitecture.AttentionGuidedMindAgentWave
public import Mettapedia.CognitiveArchitecture.CognitiveSynergyWave
public import Mettapedia.CognitiveArchitecture.MindAgentServiceScheduling
public import Mettapedia.CognitiveArchitecture.TriggeredMindAgentSpace
public import Mettapedia.CognitiveArchitecture.TriggeredSpaceActivationPolicy
public import Mettapedia.CognitiveArchitecture.MindAgentStoreAdmission
public import Mettapedia.CognitiveArchitecture.ForegroundChainingPremiseService
public import Mettapedia.CognitiveArchitecture.FundedScheduledPremiseService
public import Mettapedia.CognitiveArchitecture.ValuedCostedPremiseService
public import Mettapedia.CognitiveArchitecture.ForegroundChainingActivationPolicy
public import Mettapedia.CognitiveArchitecture.ForegroundChainingClosureBoundary
public import Mettapedia.CognitiveArchitecture.ForegroundBackgroundParallelWave
public import Mettapedia.CognitiveArchitecture.AtomicForegroundBackgroundWave
public import Mettapedia.CognitiveArchitecture.ProtectedMindAgentWave
public import Mettapedia.CognitiveArchitecture.ApproximateProtectedTransitionAdvice
public import Mettapedia.CognitiveArchitecture.ProtectedForegroundBackgroundCheckedArticle
public import Mettapedia.CognitiveArchitecture.ForegroundBackgroundSemanticRouteBinding
public import Mettapedia.CognitiveArchitecture.ForegroundBackgroundGSLTILRouteBridge
public import Mettapedia.GSLT.Dynamics.RecurrentOccurrenceRoute
public import Mettapedia.CognitiveArchitecture.TriggeredOccurrenceRouteRealization
public import Mettapedia.CognitiveArchitecture.RecurrentMindAgentPortfolio
public import Mettapedia.CognitiveArchitecture.RecurrentParallelMindAgentWave
public import Mettapedia.CognitiveArchitecture.AtomicRecurrentMindAgentWave
public import Mettapedia.CognitiveArchitecture.RecurringValuedCostedPremiseService
public import Mettapedia.CognitiveArchitecture.RecurrentMindAgentBackpressure
public import Mettapedia.CognitiveArchitecture.FairRecurrentMindAgentBackpressure
public import Mettapedia.CognitiveArchitecture.FiniteRecurrentPremiseCost
public import Mettapedia.CognitiveArchitecture.RecurrentMindAgentGSLTILRouteBridge
public import Mettapedia.CognitiveArchitecture.RecurrentMindAgentStreamProductivity
public import Mettapedia.CognitiveArchitecture.NestedMindAgentExecutionBoundary
public import Mettapedia.CognitiveArchitecture.MindWorldRepresentationRealization
public import Mettapedia.CognitiveArchitecture.Agent.RevisionLineage
public import Mettapedia.CognitiveArchitecture.Agent.ProtectedSelfRevision
public import Mettapedia.CognitiveArchitecture.Agent.PatienthoodWellbeing
public import Mettapedia.CognitiveArchitecture.EGIClaimTracker
public import Mettapedia.CognitiveArchitecture.ProblemSolvingMethods
public import Mettapedia.CognitiveArchitecture.OpenPsi.Main
public import Mettapedia.CognitiveArchitecture.MicroPsi.Main
public import Mettapedia.CognitiveArchitecture.Bridges.Main
public import Mettapedia.CognitiveArchitecture.Values.Main
public import Mettapedia.NARS.Bridges.CognitiveArchitecture

@[expose] public section
