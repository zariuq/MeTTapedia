module

public import Mathlib.Tactic

/-!
# Replaying a model's messages: the phase must travel with them

An agent harness sends each follow-up request with the model's earlier
assistant messages. Newer models give each such message a phase: `commentary`
for an update written while working, `finalAnswer` for the answer that ends
the turn. The provider's guidance is to send the phase back on every assistant
message; without it the model's work can degrade.

A *replay* is a map `r : α → β` from what the model wrote to what the next
request carries. What the model can still tell from the request is what can be
computed from `r`: a decision `d : α → γ` is *recoverable* from `r` when
`d = g ∘ r` for some reader `g` (`Recoverable`).

Results:
* Recoverability is kernel inclusion: `d` is recoverable from `r` iff `r`
  identifies only what `d` identifies (`recoverable_iff`). A replay recovers
  every decision iff it is injective (`recovers_all_iff_injective`), and a
  replay recovers a pair iff it recovers both parts (`recoverable_pair`).
* The problem exists: a replay that keeps a message's body but not its phase
  (`chatReplay`) cannot tell whether the message ended the turn
  (`chatReplay_loses_endsTurn`). Every reader of it misjudges one of two
  messages with the same body: it takes the update for a final answer, ending
  the turn early, or the final answer for an update (`every_reader_misjudges`).
* The fix keeps the body and adds the phase (`phasedReplay`). It recovers the
  end of the turn and everything the old replay kept
  (`phasedReplay_recovers_endsTurn`, `phasedReplay_recovers_chatReplay`), and
  it is injective, so it recovers every decision about a message
  (`phasedReplay_recovers_all`).
* The fix is optimal. Every correct replay, one that keeps what the old replay
  keeps and lets a reader tell final answers from updates, is injective
  (`correct_replay_injective`). The fix is recoverable from every correct
  replay (`phasedReplay_least`): in the order of replays by what can be read
  from them it is the least correct replay. It adds exactly one field to the
  old replay (`chatReplay_eq_fst`), and no replay with less is correct.
-/

@[expose] public section

namespace Mettapedia.Protocols.Agents.ReplayPhase

section Recoverability

variable {α β γ δ : Type}

/-- A decision `d` is recoverable from a replay `r` when some reader of the
replayed value computes it. -/
def Recoverable (r : α → β) (d : α → γ) : Prop :=
  ∃ g : β → γ, ∀ x, g (r x) = d x

/-- Recoverability is kernel inclusion: `d` is recoverable from `r` iff any two
values that `r` identifies are identified by `d`. -/
theorem recoverable_iff [Nonempty γ] {r : α → β} {d : α → γ} :
    Recoverable r d ↔ ∀ x y, r x = r y → d x = d y := by
  classical
  constructor
  · rintro ⟨g, hg⟩ x y h
    rw [← hg x, ← hg y, h]
  · intro h
    refine ⟨fun b => if hb : ∃ x, r x = b then d hb.choose else Classical.arbitrary γ,
      fun x => ?_⟩
    dsimp only
    split
    · next hb => exact h _ _ hb.choose_spec
    · next hb => exact absurd ⟨x, rfl⟩ hb

/-- What a coarser replay recovers, a finer one recovers too. -/
theorem Recoverable.of_comp {r : α → β} {s : β → δ} {d : α → γ}
    (h : Recoverable (s ∘ r) d) : Recoverable r d := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g ∘ s, hg⟩

/-- A replay recovers every decision iff it is injective. -/
theorem recovers_all_iff_injective {r : α → β} :
    (∀ (γ : Type) [Nonempty γ] (d : α → γ), Recoverable r d) ↔ Function.Injective r := by
  constructor
  · intro h x y hxy
    have : Nonempty α := ⟨x⟩
    obtain ⟨g, hg⟩ := h α id
    have := congrArg g hxy
    rwa [hg, hg] at this
  · intro hinj γ _ d
    exact recoverable_iff.2 fun x y h => by rw [hinj h]

/-- Pairing is the join of what can be read: a replay recovers a pair of
decisions iff it recovers each. -/
theorem recoverable_pair {r : α → β} {p : α → γ} {d : α → δ} :
    Recoverable r (fun x => (p x, d x)) ↔ Recoverable r p ∧ Recoverable r d := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨⟨fun b => (g b).1, fun x => by simp [hg]⟩, ⟨fun b => (g b).2, fun x => by simp [hg]⟩⟩
  · rintro ⟨⟨g₁, h₁⟩, ⟨g₂, h₂⟩⟩
    exact ⟨fun b => (g₁ b, g₂ b), fun x => by simp [h₁, h₂]⟩

end Recoverability

section Messages

/-- The phase a model gives an assistant message. -/
inductive Phase
  | commentary
  | finalAnswer
  deriving DecidableEq, Inhabited

/-- An assistant message as the model wrote it: what the old replay keeps of it
(its body: text, tool calls) and its phase. -/
structure Message (Body : Type) where
  body : Body
  phase : Phase

variable {Body : Type}

/-- The old replay: the chat projection keeps the body and drops the phase. -/
def chatReplay (m : Message Body) : Body := m.body

/-- Whether a message ended the turn: what the model reads to know whether it
is still working. -/
def endsTurn (m : Message Body) : Bool := decide (m.phase = Phase.finalAnswer)

/-- The fix: the old replay with the phase added. -/
def phasedReplay (m : Message Body) : Body × Phase := (m.body, m.phase)

/-- The problem exists: no reader of the old replay can tell whether a message
ended the turn. -/
theorem chatReplay_loses_endsTurn [Nonempty Body] :
    ¬ Recoverable (chatReplay (Body := Body)) endsTurn := by
  rintro ⟨g, hg⟩
  obtain ⟨b⟩ := ‹Nonempty Body›
  have h₁ := hg ⟨b, .commentary⟩
  have h₂ := hg ⟨b, .finalAnswer⟩
  simp only [chatReplay, endsTurn] at h₁ h₂
  simp at h₁ h₂
  rw [h₁] at h₂
  exact Bool.false_ne_true h₂

/-- Every reader of the old replay misjudges one of two messages with the same
body: it takes the update for a final answer, which ends the turn early, or the
final answer for an update. -/
theorem every_reader_misjudges (g : Body → Bool) (b : Body) :
    (g (chatReplay (⟨b, .commentary⟩ : Message Body)) = true ∧
        endsTurn (⟨b, .commentary⟩ : Message Body) = false) ∨
      (g (chatReplay (⟨b, .finalAnswer⟩ : Message Body)) = false ∧
        endsTurn (⟨b, .finalAnswer⟩ : Message Body) = true) := by
  simp only [chatReplay, endsTurn]
  cases g b <;> simp

/-- The fix lets a reader tell whether a message ended the turn. -/
theorem phasedReplay_recovers_endsTurn : Recoverable (phasedReplay (Body := Body)) endsTurn :=
  ⟨fun p => decide (p.2 = Phase.finalAnswer), fun _ => rfl⟩

/-- The fix keeps everything the old replay kept. -/
theorem phasedReplay_recovers_chatReplay :
    Recoverable (phasedReplay (Body := Body)) chatReplay :=
  ⟨Prod.fst, fun _ => rfl⟩

/-- The old replay is the fix with the phase forgotten: the fix adds exactly one
field. -/
theorem chatReplay_eq_fst : (chatReplay (Body := Body)) = Prod.fst ∘ phasedReplay := rfl

/-- The fix is injective. -/
theorem phasedReplay_injective : Function.Injective (phasedReplay (Body := Body)) := by
  rintro ⟨b₁, p₁⟩ ⟨b₂, p₂⟩ h
  simp only [phasedReplay, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- So the fix recovers every decision about a message. -/
theorem phasedReplay_recovers_all (γ : Type) [Nonempty γ] (d : Message Body → γ) :
    Recoverable phasedReplay d :=
  recovers_all_iff_injective.2 phasedReplay_injective γ d

/-- Every correct replay, one that keeps what the old replay keeps and lets a
reader tell final answers from updates, is injective. -/
theorem correct_replay_injective {β : Type} (r : Message Body → β)
    (hbody : Recoverable r chatReplay) (hturn : Recoverable r endsTurn) :
    Function.Injective r := by
  obtain ⟨g₁, h₁⟩ := hbody
  obtain ⟨g₂, h₂⟩ := hturn
  rintro ⟨b₁, p₁⟩ ⟨b₂, p₂⟩ h
  have hb : b₁ = b₂ := by
    have := congrArg g₁ h
    rwa [h₁, h₁] at this
  have he := congrArg g₂ h
  rw [h₂, h₂] at he
  subst hb
  cases p₁ <;> cases p₂ <;> simp_all [endsTurn]

/-- The fix is the least correct replay: it is recoverable from every correct
replay. With `phasedReplay_recovers_chatReplay` and
`phasedReplay_recovers_endsTurn` it is the minimum of the correct replays in the
order of replays by what can be read from them. -/
theorem phasedReplay_least [Nonempty Body] {β : Type} (r : Message Body → β)
    (hbody : Recoverable r chatReplay) (hturn : Recoverable r endsTurn) :
    Recoverable r phasedReplay :=
  recovers_all_iff_injective.2 (correct_replay_injective r hbody hturn) _ _

end Messages

end Mettapedia.Protocols.Agents.ReplayPhase
