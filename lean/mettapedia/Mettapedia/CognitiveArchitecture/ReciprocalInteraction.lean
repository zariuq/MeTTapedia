module

public import Mettapedia.CognitiveArchitecture.ChoiceInteraction
public import Mettapedia.CognitiveArchitecture.EmbodiedChoice

/-! # Coupling a choice protocol to another participant

The second participant has private state. It may decline a commitment,
decline an inquiry, or choose among its possible replies and evolve its
own state. Projecting the combined system to the first model always maps
actual replies to modeled replies. The stronger coverage needed to transfer
an all-replies policy has an additional, exact participation condition.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.CognitiveArchitecture.ReciprocalInteraction
open Mettapedia.Ethics.ContingentChoice EmbodiedChoice
variable {W M A Q B : Type*}

structure Participant (W M A Q B : Type*) where
  sign : M → W → A → Bool
  hear : M → W → Q → Bool
  react : M → W → Q → B → W → List M

def couple (p : Problem W A Q B) (peer : Participant W M A Q B) : Problem (W × M) A Q B where
  actions := p.actions
  inquiries := p.inquiries
  acceptable x a := p.acceptable x.1 a && peer.sign x.2 x.1 a
  mayAsk x q := p.mayAsk x.1 q && peer.hear x.2 x.1 q
  respond x q := (p.respond x.1 q).flatMap fun pair =>
    (peer.react x.2 x.1 q pair.1 pair.2).map fun next => (pair.1,pair.2,next)

variable (p : Problem W A Q B) (peer : Participant W M A Q B)

theorem reply_iff {w next : W} {m nextMemory : M} {q : Q} {b : B} :
    (b,next,nextMemory) ∈ (couple p peer).respond (w,m) q ↔
      (b,next) ∈ p.respond w q ∧ nextMemory ∈ peer.react m w q b next := by
  change _ ∈ List.flatMap .. ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨obs,v⟩,taken,mem⟩
    obtain ⟨m',allowed,equal⟩ := List.mem_map.mp mem
    cases equal
    exact ⟨taken,allowed⟩
  · rintro ⟨taken,allowed⟩
    exact ⟨(b,next),taken,List.mem_map.mpr ⟨nextMemory,allowed,rfl⟩⟩

theorem interaction_coverage_iff :
    Covers (couple p peer) p (fun x w => x.1 = w) ↔
    (∀ m w a, a ∈ p.actions → p.acceptable w a = true → peer.sign m w a = true) ∧
    (∀ m w q, q ∈ p.inquiries → p.usable w q = true →
      peer.hear m w q = true ∧ ∃ b v m', (b,v) ∈ p.respond w q ∧ m' ∈ peer.react m w q b v) := by
  constructor
  · intro cover
    refine ⟨?_,?_⟩
    · intro m w a listed ready
      have permit := (cover.commit (x := (w,m)) rfl a listed ready).2
      exact (Bool.and_eq_true_iff.mp permit).2
    · intro m w q listed ready
      have usable := (cover.inquire (x := (w,m)) rfl q listed ready).2
      obtain ⟨eligible,nonempty⟩ := Bool.and_eq_true_iff.mp usable
      refine ⟨(Bool.and_eq_true_iff.mp eligible).2,?_⟩
      have existsReply : (couple p peer).respond (w,m) q ≠ [] := fun h => by simp [h] at nonempty
      obtain ⟨⟨b,v,m'⟩,step⟩ := List.exists_mem_of_ne_nil _ existsReply
      exact ⟨b,v,m',(reply_iff ..).mp step⟩
  · rintro ⟨sign,listen⟩
    constructor
    · rintro ⟨w,m⟩ _ rfl a listed ok
      exact ⟨listed,Bool.and_eq_true_iff.mpr ⟨ok,sign m w a listed ok⟩⟩
    · rintro ⟨w,m⟩ _ rfl q listed ok
      obtain ⟨hear,b,v,m',taken,react⟩ := listen m w q listed ok
      have mem := (reply_iff p peer).mpr ⟨taken,react⟩
      refine ⟨listed,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨(Bool.and_eq_true_iff.mp ok).1,hear⟩,?_⟩⟩
      cases eqn : (couple p peer).respond (w,m) q with
      | nil => simp [eqn] at mem
      | cons => rfl
    · rintro ⟨w,m⟩ _ rfl q _ _ ⟨b,v,m'⟩ step
      exact ⟨v,((reply_iff p peer).mp step).1,rfl⟩

/-- This open-world agent can be interpreted as the existing indexed
command/response polynomial. Replies carry the partner's private update
in the real successor, while its projected observation still has type B. -/
def jointProtocol {W M A Q B : Type} [DecidableEq B] (plant : Problem W A Q B)
    (partner : Participant W M A Q B) :=
  ChoiceInteraction.protocol (couple plant partner)

end Mettapedia.CognitiveArchitecture.ReciprocalInteraction
