module

public import Mettapedia.Ethics.ContingentChoicePolicy
public import Mettapedia.CognitiveArchitecture.GodelClaw.Ethics.FoundationalMeaningAgencyWMBridge
public import Mettapedia.Ethics.RecipientCenteredCare

/-! # Reading a foundational-meaning profile as a residual choice point

The existing four-role profile names queries about a situation, predictions,
a goal and a plan. The reading here interprets these queries as a set of
situations, conditional outcomes of interventions, a success condition and
proposed actions. Feasibility and actual authority are independent checks.
A positive prediction about a recipient has no operation that creates a
decision from that recipient.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Ethics.FoundationalMeaningChoicePoint
open Mettapedia.CognitiveArchitecture.GodelClaw.Ethics (FoundationalMeaningProfile)
variable {Query W A Y : Type*}

structure Reading (Query W A Y : Type*) where
  situations : Query → Set W
  predicts : Query → W → A → Set Y
  pursues : Query → W → A → Y → Prop
  proposes : Query → W → Set A

def Reading.interpret (r : Reading Query W A Y) (profile : FoundationalMeaningProfile Query)
    (can authorize : W → A → Prop) : Interpretation W A Y where
  feasible w a := can w a ∧ a ∈ r.proposes profile.plan w
  authority := authorize
  outcomes := r.predicts profile.prediction
  purpose := r.pursues profile.activeGoal

/-- An empty evidence cell cannot issue a commitment, even though a
universal statement over its elements would be vacuously satisfied. -/
def Reading.menu (r : Reading Query W A Y) (profile : FoundationalMeaningProfile Query)
    (can authorize : W → A → Prop) (evidence : Set W) : Set A :=
  let c := evidence ∩ r.situations profile.situation
  {a | c.Nonempty ∧ a ∈ common (warranted (r.interpret profile can authorize)) c}

/-- Refinement of a consistent observation retains old commitments when
the same physical and authorization rules apply. New replies that change
the world are handled by transitions in the inquiry model instead. -/
theorem Reading.refine_menu (r : Reading Query W A Y) (profile : FoundationalMeaningProfile Query)
    (can authorize : W → A → Prop) {small large : Set W} (refines : small ⊆ large)
    (real : (small ∩ r.situations profile.situation).Nonempty) :
    r.menu profile can authorize large ⊆ r.menu profile can authorize small :=
  fun _ chosen => ⟨real,fun _ hw => chosen.2 _ ⟨refines hw.1,hw.2⟩⟩

/-- Reading a menu through observable ethical action formulas preserves the
provenance of each qualifying formula at the actual situation. -/
theorem Reading.actual_action {World : Type*} (r : Reading Query W A Y)
    (profile : FoundationalMeaningProfile Query) (can authorize : W → A → Prop)
    (showAction : A → Formula World) {evidence : Set W} {w : W}
    (actual : w ∈ evidence ∩ r.situations profile.situation) {φ : Formula World}
    (observed : φ ∈ asChoicePoint showAction (r.menu profile can authorize evidence)) :
    ∃ a, showAction a = φ ∧ can w a ∧ a ∈ r.proposes profile.plan w ∧ authorize w a ∧
      (r.predicts profile.prediction w a).Nonempty ∧
      ∀ y ∈ r.predicts profile.prediction w a, r.pursues profile.activeGoal w a y := by
  obtain ⟨a,choice,rfl⟩ := observed
  obtain ⟨⟨available,planned⟩,consented,prediction,goal⟩ := choice.2 w actual
  exact ⟨a,rfl,available,planned,consented,prediction,goal⟩

/-- To use the finite solver with a meaning profile, qualify its
single-action test. Every genuine transcript of the synthesized plan
then certifies the original causal and authorization contract throughout
the residual posterior, including worlds the replies did not distinguish. -/
theorem Reading.synthesized_receipt {Q B : Type*} [DecidableEq B]
    (r : Reading Query W A Y) (profile : FoundationalMeaningProfile Query)
    (can authorize : W → A → Prop) (p : ContingentChoice.Problem W A Q B)
    (check : ∀ w a, p.acceptable w a = true ↔ warranted (r.interpret profile can authorize) w a)
    (pick : ContingentChoice.Pick (ContingentChoice.Move A Q))
    {n : ℕ} {cell : List W} (solves : p.solvable n cell = true)
    {log : List (Q × B)} {a : A} (route : ContingentChoice.Problem.Follows (p.realize pick n cell) log a)
    {last : W} (actual : last ∈ p.replay cell log) :
    can last a ∧ a ∈ r.proposes profile.plan last ∧ authorize last a ∧
      (r.predicts profile.prediction last a).Nonempty ∧
        ∀ y ∈ r.predicts profile.prediction last a, r.pursues profile.activeGoal last a y := by
  have real := Exists.intro last actual
  have qualified := p.receipt_warranted route (p.realize_works pick n cell solves) real
  have accept := ((p.mem_commitments real).mp qualified).2 last actual
  obtain ⟨⟨phys,proposed⟩,authorized,outcomes,goal⟩ := (check last a).mp accept
  exact ⟨phys,proposed,authorized,outcomes,goal⟩

namespace Consent
open RecipientCenteredCare RecipientCenteredCare.Controls

/-- The approved and unilateral revisions have literally identical source
and target. No classifier reading only those endpoints agrees with the
existing recipient-centered judgment on all their event witnesses. -/
theorem approval_does_not_factor_through_endpoints :
    ¬ ∃ classify : World → World → Prop,
      ∀ {s t : World} (e : Event problem Person Decision s t),
        classify s t ↔ interface.RecipientCentered {.ally} e := by
  rintro ⟨classify,exactAt⟩
  have confirmed := (exactAt (approvedEvent initial .ally .explore)).mpr
    (approved_recipientCentered initial .ally .explore rfl rfl)
  exact same_endpoint_without_participation_fails.2
    ((exactAt (unilateralEvent initial .ally .explore)).mp confirmed)

end Consent
end Mettapedia.Ethics.FoundationalMeaningChoicePoint
