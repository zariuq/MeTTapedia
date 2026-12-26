module

public import Mathlib.Tactic

/-!
# `/activity` with input waiting: never "idle"

An agent answers `/activity` from what its files say: whether the operator
latch is on, a retained provider rejection, a turn in flight, its loop and
banked step counts, a scheduled continuation, whether it rests, and how many
inputs its channel client holds for it. The state rule picks the first case
that applies: stopped, blocked, working (or recording a result), working on
loops, scheduled or resting, and otherwise idle.

The rule never consults the queued inputs. When a message wakes a resting
agent, the rest ends at once, but the turn starts only after the loop picks the
input up. In that interval the rule falls through to its last case and answers
`idle · wake=human-or-heartbeat` with 0 steps, while the human's message is
already queued. On 2026-12-03 an operator's `/activity` arrived in the same poll
batch as two messages and got exactly that answer (`input=pending:1`): the agent
looked dead though it answered 15 seconds later.

Proved here:
* the defect, with the observed facts as the witness, and in general: input
  queued, idle reported;
* the corrected rule reports `waking` (wake now, the steps the agent wakes with)
  whenever input is queued and nothing else holds the agent;
* it never reports idle with input queued;
* it is idle exactly when nothing is queued and nothing else holds the agent;
* with nothing queued it answers exactly as the old rule did.

This is an abstract contract, not a refinement proof of `rh:held` in
`src/runtime_health_cetta.metta`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Protocols.Agents.ActivityQueuedInput

/-- What the rule reads. `turnInFlight` is a pending turn stamp; `queued` is the
pending plus prepared input count the channel client publishes. -/
structure Facts where
  enabled : Bool
  rejected : Bool
  turnInFlight : Bool
  recording : Bool
  loops : ℕ
  banked : ℕ
  budgetAtStart : ℕ
  continuation : Bool
  resting : Bool
  queued : ℕ
  deriving DecidableEq, Repr

inductive State
  | stopped | blocked | working | recordingResult | scheduled | resting | waking | idle
  deriving DecidableEq, Repr

inductive Wake
  | operatorStart | inputOrConfiguration | now | localStorage | timerOrHuman | humanOrHeartbeat
  deriving DecidableEq, Repr

inductive Source
  | operatorLatch | checkpoint | turnStart | banked
  deriving DecidableEq, Repr

structure Activity where
  state : State
  wake : Wake
  steps : ℕ
  source : Source
  deriving DecidableEq, Repr

/-- The steps an agent owes while it rests or wakes: what it banked, if more. -/
def owed (f : Facts) : ℕ × Source :=
  if f.banked > f.loops then (f.banked, .banked) else (f.loops, .checkpoint)

/-- The deployed rule (`rh:held`). -/
def held (f : Facts) : Activity :=
  if !f.enabled then ⟨.stopped, .operatorStart, 0, .operatorLatch⟩
  else if f.rejected then ⟨.blocked, .inputOrConfiguration, f.loops, .checkpoint⟩
  else if f.turnInFlight then
    ⟨if f.recording then .recordingResult else .working,
     if f.recording then .localStorage else .now, f.budgetAtStart, .turnStart⟩
  else if f.loops > 0 then ⟨.working, .now, f.loops, .checkpoint⟩
  else if f.continuation || f.resting then
    ⟨if f.continuation then .scheduled else .resting, .timerOrHuman, (owed f).1, (owed f).2⟩
  else ⟨.idle, .humanOrHeartbeat, f.loops, .checkpoint⟩

/-- The corrected rule: queued input wakes the agent before the idle case. -/
def heldFixed (f : Facts) : Activity :=
  if !f.enabled then ⟨.stopped, .operatorStart, 0, .operatorLatch⟩
  else if f.rejected then ⟨.blocked, .inputOrConfiguration, f.loops, .checkpoint⟩
  else if f.turnInFlight then
    ⟨if f.recording then .recordingResult else .working,
     if f.recording then .localStorage else .now, f.budgetAtStart, .turnStart⟩
  else if f.loops > 0 then ⟨.working, .now, f.loops, .checkpoint⟩
  else if f.continuation || f.resting then
    ⟨if f.continuation then .scheduled else .resting, .timerOrHuman, (owed f).1, (owed f).2⟩
  else if f.queued > 0 then ⟨.waking, .now, (owed f).1, (owed f).2⟩
  else ⟨.idle, .humanOrHeartbeat, f.loops, .checkpoint⟩

/-- The facts behind the 2026-12-03 answer: woken from rest by the operator's
message, the turn not yet started, 178 steps banked, one input queued. -/
def observed : Facts :=
  { enabled := true, rejected := false, turnInFlight := false, recording := false,
    loops := 0, banked := 178, budgetAtStart := 0, continuation := false, resting := false,
    queued := 1 }

/-- **The defect, as observed**: input queued, and the answer is
`idle · wake=human-or-heartbeat · steps=0@checkpoint`. -/
theorem observed_answer :
    held observed = ⟨.idle, .humanOrHeartbeat, 0, .checkpoint⟩ ∧ 0 < observed.queued := by
  decide

/-- **The defect in general**: the deployed rule reports idle with input queued. -/
theorem idle_with_queued_input :
    ∃ f : Facts, 0 < f.queued ∧ (held f).state = .idle :=
  ⟨observed, by decide, by decide⟩

/-- The corrected rule's answer to the observed facts: waking now, owing the
178 banked steps. -/
theorem observed_answer_fixed :
    heldFixed observed = ⟨.waking, .now, 178, .banked⟩ := by
  decide

/-- **Never idle with input queued.** -/
theorem fixed_not_idle_of_queued (f : Facts) (h : 0 < f.queued) :
    (heldFixed f).state ≠ .idle := by
  unfold heldFixed
  split_ifs <;> simp_all

/-- **Idle means nothing to do**: the corrected rule is idle exactly when the
agent is enabled, unblocked, with no turn, loops, continuation, rest or input. -/
theorem fixed_idle_iff (f : Facts) :
    (heldFixed f).state = .idle ↔
      (f.enabled = true ∧ f.rejected = false ∧ f.turnInFlight = false ∧ f.loops = 0 ∧
        f.continuation = false ∧ f.resting = false ∧ f.queued = 0) := by
  unfold heldFixed
  split_ifs <;> simp_all <;> omega

/-- **Waking owes what the agent banked**: with input queued and nothing else
holding the agent, the answer is waking now with the larger of loops and banked. -/
theorem fixed_waking (f : Facts) (he : f.enabled = true) (hr : f.rejected = false)
    (ht : f.turnInFlight = false) (hl : f.loops = 0) (hc : f.continuation = false)
    (hs : f.resting = false) (hq : 0 < f.queued) :
    heldFixed f = ⟨.waking, .now, max f.loops f.banked, (owed f).2⟩ := by
  have hmax : (owed f).1 = max f.loops f.banked := by
    unfold owed
    split_ifs with hb
    · exact (max_eq_right hb.le).symm
    · exact (max_eq_left (not_lt.mp hb)).symm
  unfold heldFixed
  rw [← hmax]
  simp [he, hr, ht, hl, hc, hs, hq]

/-- **Nothing else changes**: with nothing queued the corrected rule answers
exactly as the deployed one. -/
theorem fixed_conservative (f : Facts) (h : f.queued = 0) : heldFixed f = held f := by
  unfold heldFixed held
  simp [h]

end Mettapedia.Protocols.Agents.ActivityQueuedInput
