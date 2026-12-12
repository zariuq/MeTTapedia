module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredPaper
public import Mettapedia.GSLT.Compilation.Hosting.Premises.HostCallClosure

/-!
# Host reads at an authored paper snapshot

The reference read selects the facts for one declared relation and its
bound input. A native index can supply the same reply set at that source
revision. The family context stays on the calling request.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredPaper

open TCalcSpec (Term)
open AuthoredGrounding (rules)
open ScopedCalls (Request)
open Mettapedia.GSLT.Compilation.Hosting.Premises.HostCallClosure (Cut Readings checkRead checkRead_complete)

local instance : DecidableEq Term := fun a b =>
  if h : a.beq b = true then isTrue ((TCalcSpec.HigherOrder.termBeq_iff a b).mp h)
  else isFalse (fun e => h ((TCalcSpec.HigherOrder.termBeq_iff a b).mpr e))

def reply? (paper : Paper) (relation : Nat) (input fact : Term) : Option Term := do
  let (port, key, value) ← paper.signature.decode fact
  if port = relation ∧ key = input then some value else none

def Capture.replies {paper : Paper} (capture : Capture paper) (relation : Nat) (input : Term) :
    List Term := capture.facts.filterMap (reply? paper relation input)

theorem Capture.mem_replies {paper : Paper} (capture : Capture paper) (relation : Nat)
    (input value : Term) : value ∈ capture.replies relation input ↔
      ∃ fact ∈ capture.facts, paper.signature.decode fact = some (relation, input, value) := by
  rw [Capture.replies, List.mem_filterMap]
  constructor
  · rintro ⟨fact, present, picked⟩
    cases decoded : paper.signature.decode fact with
    | none => simp [reply?, decoded] at picked
    | some judgment =>
        obtain ⟨port, key, result⟩ := judgment
        by_cases matched : port = relation ∧ key = input
        · obtain ⟨rfl, rfl⟩ := matched
          have same : result = value := by simpa [reply?, decoded] using picked
          exact ⟨fact, present, same ▸ decoded⟩
        · simp [reply?, decoded, matched] at picked
  · rintro ⟨fact, present, decoded⟩
    exact ⟨fact, present, by simp [reply?, decoded]⟩

/-- A reported reply checked against this slice has a source fact as its
    zero-premise occurrence in the paper. -/
theorem Capture.reply_rule {paper : Paper} (capture : Capture paper) {relation : Nat}
    {input value : Term} (present : value ∈ capture.replies relation input) :
    rules paper.signature paper.clauses capture.facts ⟨[], (relation, input, value)⟩ := by
  obtain ⟨fact, owned, decoded⟩ := (capture.mem_replies relation input value).mp present
  exact ⟨⟨[], fact⟩, .storeFact owned, ⟨decoded, .nil⟩⟩

/-- Declared host ports require a stamped read, including ports whose slice
    is empty. The selector keeps the paper's relation ordinals. -/
def Capture.cut {paper : Paper} {Stamp : Type} (capture : Capture paper)
    (stamp : Nat → Option Stamp) : Cut Request Term Nat Stamp where
  source q := if paper.modeCount ≤ q.2.1 ∧ q.2.1 < paper.signature.ports.size then some q.2.1 else none
  stamped := stamp
  read _ q := capture.replies q.2.1 q.2.2

/-- Source coordinates come from the captured occurrence word. Each
    occurrence contributes separately, including equal facts at two positions. -/
def Paper.occurrenceReplies (paper : Paper) (relation : Nat) (input : Term)
    (occurrences : List (Nat × Term)) : List (Nat × Term) :=
  occurrences.filterMap fun (position, fact) => (reply? paper relation input fact).map (position, ·)

theorem Paper.occurrenceReplies_values (paper : Paper) (relation : Nat) (input : Term)
    (occurrences : List (Nat × Term)) :
    (paper.occurrenceReplies relation input occurrences).map Prod.snd =
      (occurrences.map Prod.snd).filterMap (reply? paper relation input) := by
  induction occurrences with
  | nil => rfl
  | cons row later ih =>
      obtain ⟨position, fact⟩ := row
      cases decoded : reply? paper relation input fact <;>
        simp [Paper.occurrenceReplies, decoded] at ih ⊢
      all_goals exact ih

/-- A completed occurrence projection supplies exactly the replies for a
    declared host port, after checking that its source stamp is still current. -/
theorem Capture.checkOccurrenceRead {paper : Paper} {Stamp : Type} [DecidableEq Stamp]
    (capture : Capture paper) (stamped live : Nat → Option Stamp) (seen : Readings Request Term)
    (q : Request) (occurrences witness : List (Nat × Term)) {stamp : Stamp}
    (declared : paper.modeCount ≤ q.2.1 ∧ q.2.1 < paper.signature.ports.size)
    (inventory : occurrences.map Prod.snd = capture.facts)
    (complete : witness = paper.occurrenceReplies q.2.1 q.2.2 occurrences)
    (saved : stamped q.2.1 = some stamp) (current : live q.2.1 = some stamp)
    (finished : seen q = some (witness.map Prod.snd)) :
    checkRead (capture.cut stamped) live seen q = .ok () := by
  have values : witness.map Prod.snd = capture.replies q.2.1 q.2.2 := by
    rw [complete, paper.occurrenceReplies_values, inventory, Capture.replies]
  apply checkRead_complete (source := q.2.1) (stamp := stamp)
  · simp [Capture.cut, declared]
  · exact saved
  · exact current
  · exact finished
  · intro v
    change v ∈ capture.replies q.2.1 q.2.2 ↔ v ∈ witness.map Prod.snd
    rw [values]

#print axioms Capture.reply_rule
#print axioms Capture.checkOccurrenceRead

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredPaper
