module

public import Mettapedia.CognitiveArchitecture.Agent.CodingAgent.TurnLoop
public import Mettapedia.CognitiveArchitecture.Agent.CodingAgent.PatchApply
public import Mettapedia.CognitiveArchitecture.Agent.CodingAgent.Compaction
public import Mettapedia.CognitiveArchitecture.Agent.CodingAgent.Truncation
public import Mettapedia.CognitiveArchitecture.Agent.CodingAgent.CachePrefix
public import Mettapedia.CognitiveArchitecture.Agent.CodingAgent.StoredPrefixes
public import Mettapedia.CognitiveArchitecture.Agent.CodingAgent.StandingFacts
public import Mettapedia.CognitiveArchitecture.Agent.CodingAgent.SummaryRequest
public import Mettapedia.CognitiveArchitecture.Agent.CodingAgent.CacheEconomics
public import Mettapedia.CognitiveArchitecture.Agent.CodingAgent.Retry
public import Mettapedia.CognitiveArchitecture.Agent.CodingAgent.WaitLimit
public import Mettapedia.CognitiveArchitecture.Agent.CodingAgent.ProjectGuidance

/-!
# Tool-using coding agents

Mechanisms that independently built coding agents share, each stated for any
implementation, with the properties that give it a reason to exist:

* `TurnLoop`: a turn ends exactly when the reply calls no tool and no input is
  pending, and steering input is never lost under either delivery policy;
* `PatchApply`: when verification predicts application, when a multi-file
  patch is all or nothing, and which matching rules never misplace an edit;
* `Compaction`: which recovery from an oversized request is live, and what a
  rejection must record for compaction to happen at all;
* `Truncation`: what a middle cut keeps and loses, and why an output is cut
  once;
* `CachePrefix`: what a prefix cache serves, and how request layout decides
  the cost of a step;
* `StoredPrefixes`: what a cache serves that keeps whole sequences, and why a
  tail that the next request drops costs the last answer again;
* `StandingFacts`: when a fact that can change has to be said again, and
  whether it is cheaper to keep the statement or to repeat it;
* `SummaryRequest`: what asking for a summary as the next message saves, and
  how much room has to be left for it;
* `CacheEconomics`: how to preserve refresh budgets across restarts, when
  summarizing pays, and how unknown rest lengths affect the comparison;
* `Retry`: holding rejections, never replaying uncertain effects, and
  surviving outages without an attempt limit;
* `WaitLimit`: why a limit on the work trades completion for control, and how
  much unfinished work a limit on the waiting lets pile up;
* `ProjectGuidance`: which project instruction files apply, in what order,
  and how guidance survives resumption and compaction.
-/
