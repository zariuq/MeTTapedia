module

public import Mettapedia.CognitiveArchitecture.ActiveInferenceChoice
public import Mettapedia.CognitiveArchitecture.TransformActuation

/-! # A sense, propose, fire and observe turn

Planning reads a snapshot. Other processes may act before the proposed
command is fired. The actuator checks the bound occurrences in the live
world. A committed effect supplies a new observation to the predictive
model; a zero-evidence observation retains the world result and returns
no posterior. All names, sensors, effectors and preferences belong to the
embodiment supplied by the caller.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.CognitiveArchitecture.ActiveInferenceChoice
open Mettapedia.InformationTheory Mettapedia.ProbabilityTheory.BayesianInference
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open TransformActuation
variable {S Y I A T Id Sub : Type*} [Fintype S] [Fintype Y] [DecidableEq Id]

structure Body (S Y I A T Id : Type*) [Fintype S] [Fintype Y] where
  read : Configuration T Id → I
  menu : Prob S → I → List A
  forecast : Prob S → I → A → Forecast S Y
  prepare : I → A → Proposal T Id
  observeResult : Configuration T Id → Y

namespace Body
variable (body : Body S Y I A T Id)

noncomputable def choose (belief : Prob S) (reading : I) : Option A :=
  match body.menu belief reading with
  | [] => none
  | head :: tail => some ((minimize (body.forecast belief reading) head tail).val)

omit [DecidableEq Id] in
theorem chosen_minimum {b : Prob S} {obs : I} {a : A} (chosen : body.choose b obs = some a) :
    a ∈ body.menu b obs ∧ ∀ x ∈ body.menu b obs,
      (body.forecast b obs a).score ≤ (body.forecast b obs x).score := by
  unfold choose at chosen
  cases h : body.menu b obs with
  | nil => simp [h] at chosen
  | cons head tail =>
    simp only [h,Option.some.injEq] at chosen
    subst a
    exact ⟨(minimize _ head tail).property, minimizes _ head tail⟩

omit [DecidableEq Id] in
theorem choice_exists {belief : Prob S} {obs : I} (nonempty : body.menu belief obs ≠ []) :
    ∃ a, body.choose belief obs = some a := by
  unfold choose
  cases menu : body.menu belief obs with
  | nil => exact (nonempty menu).elim
  | cons _ _ => exact ⟨_,rfl⟩

def Turn (alg : SubstitutionAction T Sub) (label : Id → T) (installed : Set (RuleInstance T))
    (belief : Prob S) (snapshot : Configuration T Id) (a : A) (live result : Configuration T Id)
    (nextBelief : Option (Prob S)) : Prop :=
  let obs := body.read snapshot
  let prediction := body.forecast belief obs a
  Enacts alg label installed (fun b command => body.choose b obs = some a ∧ command = body.prepare obs a)
    belief (body.prepare obs a) live result ∧
    observe prediction.prior prediction.sensor (body.observeResult result) = nextBelief

theorem turn_sound {alg : SubstitutionAction T Sub} {label installed} {b : Prob S} {snap a live result post}
    (turn : body.Turn alg label installed b snap a live result post) :
    let obs := body.read snap
    a ∈ body.menu b obs ∧ (∀ x ∈ body.menu b obs, (body.forecast b obs a).score ≤ (body.forecast b obs x).score) ∧
    (body.prepare obs a).rule ∈ installed ∧ Step alg label (body.prepare obs a).rule live result :=
  ⟨(body.chosen_minimum turn.1.1.1).1,(body.chosen_minimum turn.1.1.1).2,actual_step turn.1⟩

theorem missing_read_blocks_turn {alg : SubstitutionAction T Sub} {label installed} {b : Prob S} {snap a live}
    {token : Id} (relies : token ∈ (body.prepare (body.read snap) a).selection.read)
    (withdrawn : token ∉ live.present) :
    ¬ ∃ result post, body.Turn alg label installed b snap a live result post :=
  fun ⟨_,_,turn⟩ => withdrawn (needs_live_read turn.1 relies)

theorem committed_surprise_iff {alg : SubstitutionAction T Sub} {label installed} {b : Prob S} {snap a live result post}
    (turn : body.Turn alg label installed b snap a live result post) :
    let forecast := body.forecast b (body.read snap) a
    post = none ↔ evidence forecast.prior (fun s => (forecast.sensor s).1 (body.observeResult result)) = 0 := by
  rw [← turn.2]
  exact observe_none_iff ..

end Body
end Mettapedia.CognitiveArchitecture.ActiveInferenceChoice
