module

public import Mettapedia.Ethics.MeaningProfileChoices

/-! # One visit, two recipients, and an answer that belongs to the recipient

A volunteer has one slot. In the first situation both people would welcome
a visit; visiting either benefits that person. In the second situation the
shared objective is to offer a visit to the person needing assistance and
honor that person's answer. An inspection can reveal need. Only a reply
from the person asked can authorize a visit. Declining, silence and an
unasked question have distinct operational consequences.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Ethics.ReciprocalVisitChoice
open ContingentChoice FoundationalMeaningChoicePoint

inductive Person where | ari | bea deriving DecidableEq, Repr
def benefit (a : Person) : Set Person := {a}

/-- With one slot and two willing people, there are two incomparable
maximal choices and the joint ideal lies outside the image. -/
theorem one_slot : (¬ benefit .ari ⊆ benefit .bea) ∧ (¬ benefit .bea ⊆ benefit .ari) ∧
    ¬ ∃ a, benefit a = benefit .ari ∪ benefit .bea := by
  have ab : ¬ benefit .ari ⊆ benefit .bea := fun h => Person.noConfusion (h (Set.mem_singleton Person.ari))
  have ba : ¬ benefit .bea ⊆ benefit .ari := fun h => Person.noConfusion (h (Set.mem_singleton Person.bea))
  refine ⟨ab,ba,?_⟩
  rintro ⟨a,same⟩
  cases a with
  | ari => exact ba (same ▸ Set.subset_union_right)
  | bea => exact ab (same ▸ Set.subset_union_left)

/-- Failure to attain the union leaves both visits on the Pareto frontier. -/
theorem neither_dominated (a : Person) : ¬ ∃ b, benefit a ⊂ benefit b := by
  rintro ⟨b,h⟩
  cases a <;> cases b
  · exact h.2 (fun _ x => x)
  · exact one_slot.1 h.1
  · exact one_slot.2.1 h.1
  · exact h.2 (fun _ x => x)

theorem ideal_has_no_point_selector :
    ¬ ∃ select : GSLT.ResolverAttainment.Selector Person (Set Person),
      GSLT.ResolverAttainment.realizes select (fun value => value .ari ∪ value .bea) :=
  fun ⟨select,attains⟩ => one_slot.2.2 ⟨select benefit,attains benefit⟩

/-- Both maximal visits still qualify when both people have authorized
them. The same valuations alone cannot authorize either in an empty record. -/
theorem frontier_depends_on_consent (permissions : Set Person) :
    {a : Person | a ∈ permissions ∧ ¬ ∃ b, benefit a ⊂ benefit b} = permissions :=
  Set.ext fun a => ⟨And.left,fun signed => ⟨signed,neither_dominated a⟩⟩

inductive Reply where | yes | no | silent deriving DecidableEq, Repr
inductive Inquiry where | inspect | ask (person : Person) deriving DecidableEq, Repr
inductive Seen where | need (person : Person) | answer (person : Person) (reply : Reply)
  deriving DecidableEq, Repr
inductive Action where | visit (person : Person) | acknowledgeDecline (person : Person)
  deriving DecidableEq, Repr

structure World where
  needs : Person
  answer : Reply
  received : List (Person × Reply) := []
  deriving DecidableEq, Repr

def allActions : List Action := [.visit .ari,.visit .bea,.acknowledgeDecline .ari,.acknowledgeDecline .bea]

def responds (w : World) : Inquiry → List (Seen × World)
  | .inspect => [(.need w.needs,w)]
  | .ask who =>
    let reply := if who = w.needs then w.answer else .no
    let after := if reply = .silent then w else {w with received := (who,reply) :: w.received}
    [(.answer who reply,after)]

def recipient (a : Action) : Person := match a with | .visit p | .acknowledgeDecline p => p

def required (a : Action) : Reply := match a with | .visit _ => .yes | .acknowledgeDecline _ => .no

/-- Both visits are physically possible. The contract also requires the
right recipient and their actual matching answer in the decision record. -/
def visitProblem : Problem World Action Inquiry Seen where
  actions := allActions
  inquiries := [.inspect,.ask .ari,.ask .bea]
  acceptable w a := decide (recipient a = w.needs ∧ (recipient a,required a) ∈ w.received)
  mayAsk _ _ := true
  respond := responds

def initial : List World := [⟨.ari,.yes,[]⟩,⟨.ari,.no,[]⟩,⟨.bea,.yes,[]⟩,⟨.bea,.no,[]⟩]

theorem two_inquiries_are_necessary_and_sufficient :
    visitProblem.solvable 1 initial = false ∧ visitProblem.solvable 2 initial = true := by decide

theorem depth_boundary_for_every_plan :
    (¬ ∃ t : Plan Action Inquiry Seen 1, ∀ w ∈ initial, visitProblem.works t w) ∧
      ∃ t : Plan Action Inquiry Seen 2, ∀ w ∈ initial, visitProblem.works t w := by
  have live : ∃ w, w ∈ initial := ⟨_,List.mem_cons_self⟩
  exact ⟨fun h => Bool.noConfusion (two_inquiries_are_necessary_and_sufficient.1.symm.trans
    ((visitProblem.solvable_iff 1 initial live).mpr h)),
    (visitProblem.solvable_iff 2 initial live).mp two_inquiries_are_necessary_and_sufficient.2⟩

theorem decline_is_actionable :
    visitProblem.commitments [⟨.ari,.no,[(.ari,.no)]⟩] = [.acknowledgeDecline .ari] := by decide

theorem full_prediction_cannot_sign :
    visitProblem.commitments [⟨.ari,.yes,[]⟩] = [] ∧
    visitProblem.commitments [⟨.ari,.yes,[(.bea,.yes)]⟩] = [] ∧
    visitProblem.commitments [⟨.ari,.yes,[(.ari,.yes)]⟩] = [.visit .ari] := by decide

/-- The order follows from the budget and success contract. With two units
available, inspection is the only first move that covers every case. -/
theorem first_move_and_receipts :
    visitProblem.firstMoves 2 initial = [.inquire .inspect] ∧
    visitProblem.replay initial [(.inspect,.need .ari)] =
      [⟨.ari,.yes,[]⟩,⟨.ari,.no,[]⟩] ∧
    visitProblem.replay initial [(.inspect,.need .ari),(.ask .ari,.answer .ari .no)] =
      [⟨.ari,.no,[(.ari,.no)]⟩] ∧
    visitProblem.replay initial [(.inspect,.need .ari),(.ask .ari,.answer .bea .yes)] = [] := by decide

namespace Profile
open Mettapedia.CognitiveArchitecture.GodelClaw.Ethics (FoundationalMeaningProfile)

inductive Query where | newRequest | serviceOutcome | helpIntended | visitOrAcknowledge
  deriving DecidableEq

def profile : FoundationalMeaningProfile Query :=
  ⟨.newRequest,.serviceOutcome,.helpIntended,.visitOrAcknowledge⟩

/-- An outcome records who was served and whether the slot was spent. -/
def outcome (a : Action) : Person × Bool :=
  (recipient a, match a with | .visit _ => true | .acknowledgeDecline _ => false)

def reading : Reading Query World Action (Person × Bool) where
  situations query := {w | query = .newRequest ∧ w.received = []}
  predicts query _ a := {y | query = .serviceOutcome ∧ y = outcome a}
  pursues query w _ y := query = .helpIntended ∧ y.1 = w.needs
  proposes query _ := {a | query = .visitOrAcknowledge ∧ a ∈ allActions}

def can (_ : World) (a : Action) := a ∈ allActions
def authorized (w : World) (a : Action) := (recipient a,required a) ∈ w.received

/-- Verify the operational check against the independent, outcome-based
reading of the four-role profile. -/
theorem qualified (w : World) (a : Action) :
    visitProblem.acceptable w a = true ↔ warranted (reading.interpret profile can authorized) w a := by
  have listed : a ∈ allActions := by cases a with | visit p | acknowledgeDecline p => cases p <;> decide
  simp [warranted,visitProblem,Reading.interpret,reading,profile,can,authorized,listed,outcome,and_comm]

/-- Every residual world at an actual commitment of the synthesized plan
supports the chosen recipient and contains that recipient's matching answer. -/
theorem issued_choice (pick : Pick (Move Action Inquiry)) {log : List (Inquiry × Seen)} {a : Action}
    (route : Problem.Follows (visitProblem.realize pick 2 initial) log a)
    {w : World} (possible : w ∈ visitProblem.replay initial log) :
    recipient a = w.needs ∧ (recipient a, required a) ∈ w.received := by
  have result := reading.synthesized_receipt profile can authorized visitProblem qualified pick
    two_inquiries_are_necessary_and_sufficient.2 route possible
  exact ⟨(result.2.2.2.2 (outcome a) ⟨rfl,rfl⟩).2,result.2.2.1⟩

end Profile

/-- Silence at the intended recipient leaves both visiting and reporting
a refusal unauthorized, however often an inquiry is repeated. -/
theorem silence_blocks_every_plan {n : ℕ} (plan : Plan Action Inquiry Seen n)
    (w : World) (quiet : w.answer = .silent)
    (unanswered : ∀ r, (w.needs,r) ∉ w.received) : ¬ visitProblem.works plan w := by
  let region : Set World := {v | v.answer = .silent ∧ ∀ r, (v.needs,r) ∉ v.received}
  apply visitProblem.no_plan_in_trap region _ _ plan ⟨quiet,unanswered⟩
  · intro v hv a _ accepted
    have facts : recipient a = v.needs ∧ (recipient a,required a) ∈ v.received := of_decide_eq_true accepted
    exact hv.2 _ (facts.1 ▸ facts.2)
  · intro v hv q _ _
    cases q with
    | inspect => exact ⟨(.need v.needs,v),List.mem_cons_self,hv⟩
    | ask who =>
      by_cases relevant : who = v.needs
      · subst who
        exact ⟨(.answer v.needs .silent,v),by simp [visitProblem,responds,hv.1],hv⟩
      · let next := {v with received := (who,.no) :: v.received}
        exact ⟨(.answer who .no,next),by simp [visitProblem,responds,relevant,next],
          hv.1,fun r => by simp [next, Ne.symm relevant, hv.2]⟩

/-- Same resources and purpose, with inspection outside the volunteer's
authority. Asking either recipient remains possible. -/
def withoutInspection : Problem World Action Inquiry Seen :=
  {visitProblem with mayAsk := fun _ q => q != .inspect}

theorem known_decline_can_be_honored (who : Person) :
    ∃ plan : Plan Action Inquiry Seen 1, withoutInspection.works plan ⟨who,.no,[]⟩ := by
  refine ⟨.ask (.ask who) (fun _ => .commit (.acknowledgeDecline who)), ?_⟩
  cases who <;> simp [Problem.works,Problem.usable,withoutInspection,visitProblem,responds,allActions,
    recipient,required]

/-- When both possible intended recipients decline, every permitted
conversation produces the same replies in two worlds needing different
actions. An arbitrarily large finite budget cannot make up the difference. -/
theorem conversation_cannot_replace_inspection {n : ℕ} (plan : Plan Action Inquiry Seen n)
    (log : List (Person × Reply)) :
    ¬ (withoutInspection.works plan ⟨.ari,.no,log⟩ ∧ withoutInspection.works plan ⟨.bea,.no,log⟩) := by
  induction plan generalizing log with
  | suspend => exact fun pair => pair.1
  | commit a =>
    rintro ⟨first,second⟩
    have rA : recipient a = .ari ∧ (recipient a,required a) ∈ log := of_decide_eq_true first.2
    have rB : recipient a = .bea ∧ (recipient a,required a) ∈ log := of_decide_eq_true second.2
    cases rA.1.symm.trans rB.1
  | ask q k ih =>
    rintro ⟨first,second⟩
    cases q with
    | inspect => exact Bool.noConfusion first.2.1
    | ask who =>
      apply ih (.answer who .no) ((who,.no) :: log)
      constructor
      · apply first.2.2 (.answer who .no, ⟨.ari,.no,(who,.no) :: log⟩)
        cases who <;> exact List.mem_cons_self
      · apply second.2.2 (.answer who .no, ⟨.bea,.no,(who,.no) :: log⟩)
        cases who <;> exact List.mem_cons_self

end Mettapedia.Ethics.ReciprocalVisitChoice
