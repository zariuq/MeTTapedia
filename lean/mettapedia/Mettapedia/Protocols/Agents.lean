module

public import Mettapedia.Protocols.Agents.ActivityQueuedInput
public import Mettapedia.Protocols.Agents.ActivitySourceAck
public import Mettapedia.Protocols.Agents.AttachmentRecovery
public import Mettapedia.Protocols.Agents.BareGroupCommand
public import Mettapedia.Protocols.Agents.ByteFragments
public import Mettapedia.Protocols.Agents.CallBoundaryGate
public import Mettapedia.Protocols.Agents.CallFailureFacts
public import Mettapedia.Protocols.Agents.CallResults
public import Mettapedia.Protocols.Agents.CapturedInputScope
public import Mettapedia.Protocols.Agents.ChannelAccess
public import Mettapedia.Protocols.Agents.ChatSpoolDelivery
public import Mettapedia.Protocols.Agents.CodingScopeLeftovers
public import Mettapedia.Protocols.Agents.CodingStopSettlement
public import Mettapedia.Protocols.Agents.CommentaryObserver
public import Mettapedia.Protocols.Agents.CompletionPublication
public import Mettapedia.Protocols.Agents.ConversationEncoding
public import Mettapedia.Protocols.Agents.CrossModeMemory
public import Mettapedia.Protocols.Agents.DisplayRecords
public import Mettapedia.Protocols.Agents.EvidenceHandoff
public import Mettapedia.Protocols.Agents.FailureNoticeOnce
public import Mettapedia.Protocols.Agents.GatewayQuietPolling
public import Mettapedia.Protocols.Agents.GatewayRequestedStop
public import Mettapedia.Protocols.Agents.GatewayStreamCompletion
public import Mettapedia.Protocols.Agents.GrowthEngineNeeds
public import Mettapedia.Protocols.Agents.InputSettlement
public import Mettapedia.Protocols.Agents.JournalRetention
public import Mettapedia.Protocols.Agents.LoopRetryWait
public import Mettapedia.Protocols.Agents.MemoryJournalLayouts
public import Mettapedia.Protocols.Agents.ModelObservations
public import Mettapedia.Protocols.Agents.NativeCallAnswers
public import Mettapedia.Protocols.Agents.NativeCallOwner
public import Mettapedia.Protocols.Agents.ObservedEvidenceHandoff
public import Mettapedia.Protocols.Agents.OmegaEpisodes
public import Mettapedia.Protocols.Agents.OmegaLoop
public import Mettapedia.Protocols.Agents.OmegaProviders
public import Mettapedia.Protocols.Agents.OutboxSequenceKeys
public import Mettapedia.Protocols.Agents.ProgressReceipts
public import Mettapedia.Protocols.Agents.PublicationBarrier
public import Mettapedia.Protocols.Agents.ReceiptNoticePacing
public import Mettapedia.Protocols.Agents.RejectionGateFastPath
public import Mettapedia.Protocols.Agents.ReplayPhase
public import Mettapedia.Protocols.Agents.RequestEncodingRoutes
public import Mettapedia.Protocols.Agents.ResponderCycle
public import Mettapedia.Protocols.Agents.ResumableModeCheckpoint
public import Mettapedia.Protocols.Agents.RollbackLifecycleAuthority
public import Mettapedia.Protocols.Agents.RuntimeEventSpool
public import Mettapedia.Protocols.Agents.RuntimeMaintenance
public import Mettapedia.Protocols.Agents.SingleReplyObservation
public import Mettapedia.Protocols.Agents.StrategyAttempts
public import Mettapedia.Protocols.Agents.TransportObservation
public import Mettapedia.Protocols.Agents.TurnHealth
public import Mettapedia.Protocols.Agents.ValueRouteOnly
public import Mettapedia.Protocols.Agents.WaitDiscipline

/-!
# Protocols of running agents

Models of the mechanisms that keep an agent running between its turns and
across restarts, failures and hand-overs. Each module takes one mechanism,
states its transitions, and proves what it must never lose, repeat or claim
too early.

* **Input and its settlement** (what wakes an agent, what it was shown, and
  what counts as dealt with): `InputSettlement`, `CapturedInputScope`,
  `ActivityQueuedInput`, `ActivitySourceAck`, `AttachmentRecovery`,
  `ChatSpoolDelivery`, `ResponderCycle`, `RuntimeEventSpool`;
* **Notices to people** (what is said once, when, and under which key):
  `FailureNoticeOnce`, `ReceiptNoticePacing`, `OutboxSequenceKeys`;
* **Who is heard** (one policy for every chat channel, and commands given to a
  whole group): `ChannelAccess`, `BareGroupCommand`;
* **A call to a model, from its claim to its answer** (who may submit it, how
  often, what it answers with, which result belongs to which of its requests,
  and what is kept of a failure):
  `CallBoundaryGate`, `NativeCallOwner`, `NativeCallAnswers`,
  `CallFailureFacts`, `CompletionPublication`, `CommentaryObserver`,
  `DisplayRecords`, `ModelObservations`, `SingleReplyObservation`,
  `TransportObservation`, `CallResults`;
* **After a failed turn** (who decides that a turn failed, and how long to
  wait): `TurnHealth`, `LoopRetryWait`, `RejectionGateFastPath`;
* **Writing a request** (the encoding of a conversation, its bytes, and the
  one route it takes): `ByteFragments`, `ConversationEncoding`, `ReplayPhase`,
  `RequestEncodingRoutes`, `ValueRouteOnly`, `GrowthEngineNeeds`;
* **History and its publication** (one ordered record under several layouts
  and modes, and moving it without loss): `CrossModeMemory`,
  `MemoryJournalLayouts`, `JournalRetention`, `PublicationBarrier`,
  `ResumableModeCheckpoint`, `RuntimeMaintenance`;
* **Handing over and waiting** (when a handoff can be resumed from, and when
  to look again): `EvidenceHandoff`, `ObservedEvidenceHandoff`,
  `WaitDiscipline`, `ProgressReceipts`;
* **Running commands and stopping them** (the queue, the end of a process,
  what a run leaves behind, and who may stop it): `GatewayQuietPolling`,
  `GatewayStreamCompletion`, `GatewayRequestedStop`, `CodingScopeLeftovers`,
  `CodingStopSettlement`, `StrategyAttempts`, `RollbackLifecycleAuthority`;
* **A published agent loop, modelled** (its main loop, its recall by time, and
  its reading of answers): `OmegaLoop`, `OmegaEpisodes`, `OmegaProviders`.
-/
