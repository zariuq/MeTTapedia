module

public import Mettapedia.CognitiveArchitecture.NoisySensorRevision
public import Mettapedia.CognitiveArchitecture.ContinuingRevision

/-! # A sensor surprise and two bilateral revisions on the same store

A controller books under the live grant. Its prediction assigns zero mass
to the result sensor's reading. The parties subsequently restore their
original purpose in two revisions. Both the booking receipt and a separately
outstanding obligation survive. Two old endorsements of a different change
still exist, but their issuing epoch no longer matches the current purpose.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.CognitiveArchitecture.RevisionAfterSurprise

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep NamesOnTheStep.IssuingControls
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (labels)
open FragmentsOfTheStep.GroundFirings (ground_valid)
open Mettapedia.InformationTheory Mettapedia.ProbabilityTheory.BayesianInference
open Mettapedia.ProbabilityTheory.BayesianInference.Controls
open PurposeRevisionOnTransform (endorsement purpose transitionLabel)
open ContinuingRevision ActiveInferenceVisit TransformActuation
noncomputable section

def leave : Edit := ⟨0,0,1⟩
def restore : Edit := ⟨1,1,0⟩
def obsolete : Edit := ⟨0,0,2⟩
def sign (p : Bool) (e : Edit) : Occ := (endorsement p e.source e.target,0)
def obligation : Occ := (promise 1 4,7)
def seats : List Occ := [(seat false,0),(seat true,0)]

def initial : Conf := ⟨[],([(Expr.sym 0,0),(Expr.sym 1,1),(purpose leave.source,0),obligation,
  sign false leave,sign true leave,sign false restore,sign true restore,sign false obsolete,sign true obsolete]
  ++ seats).toFinset⟩
def booked := (Visit.book 1).selection.result Prod.fst Visit.visit initial
def pick (e : Edit) : Selection Occ :=
  ⟨[(purpose e.source,0),sign false e,sign true e],seats,[(purpose e.target,0),(transitionLabel 13 e.source e.target,0)]⟩
def away := (pick leave).result Prod.fst (rule leave) booked
def homeAgain := (pick restore).result Prod.fst (rule restore) away

theorem booking_surprises : crossedSensor.Turn ground Prod.fst installed concentratedZero initial
    (.book 1) initial booked none := by
  have observed : Visit.grantIssues initial = {1} := by decide
  have chose : body.choose concentratedZero (Visit.grantIssues initial) = some (.book 1) := by
    rw [observed]; exact selects_advertised 1
  have valid : (Visit.book 1).selection.Valid ground Prod.fst Visit.visit initial := by
    apply ground_valid <;> first | decide | simp [initial,Visit.visit]
  refine ⟨⟨⟨chose,rfl⟩,(show Visit.visit ∈ installed by simp [installed]),valid,rfl⟩,?_⟩
  apply (ActiveInferenceChoice.observe_none_iff ..).mpr
  change evidence concentratedZero (fun _ => (Prob.dirac (0 : Fin 2)).1 (if Visit.readReceipt booked = 0 then 1 else 0)) = 0
  simp [show Visit.readReceipt booked = 0 by decide,evidence]

theorem revisions : Run booked [leave,restore] homeAgain := by
  have first : (pick leave).Valid ground Prod.fst (rule leave) booked := by
    apply ground_valid <;> first | decide | simp [ContinuingRevision.rule,PurposeRevisionOnTransform.revise]
  have second : (pick restore).Valid ground Prod.fst (rule restore) away := by
    apply ground_valid <;> first | decide | simp [ContinuingRevision.rule,PurposeRevisionOnTransform.revise]
  exact .cons ⟨_,first,rfl⟩ (.cons ⟨_,second,rfl⟩ (.nil _))

private theorem current_booked : Current booked (Nat.pair 0 0) := current_of_labels (by decide)

/-- Endorsements and both seats actually remain, ruling out consumption of a
competing endorsement as the explanation for rejection. -/
theorem obsolete_refused :
    sign false obsolete ∈ homeAgain.present ∧ sign true obsolete ∈ homeAgain.present ∧
    (seat false,0) ∈ homeAgain.present ∧ (seat true,0) ∈ homeAgain.present ∧
    ¬ ∃ last, Fires homeAgain obsolete last := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  obtain ⟨last,h,version⟩ := certified_history revisions 0 0 current_booked
  have back : last = 0 := (Option.some.inj (show some 0 = some last from h)).symm
  subst last
  rintro ⟨_,fired⟩
  have time := (advances version fired).1
  exact (by decide : obsolete.epoch ≠ 0 + [leave,restore].length) time

theorem obligation_survives : obligation ∈ homeAgain.present :=
  (frame_history revisions (Or.inr ⟨1,4,rfl⟩)).mpr (by decide : obligation ∈ booked.present)

/-- A zero-evidence turn, two actual purpose changes and calibration from
the still readable receipt are witnessed in the same execution. -/
theorem round_trip :
    crossedSensor.Turn ground Prod.fst installed concentratedZero initial (.book 1) initial booked none ∧
    Run booked [leave,restore] homeAgain ∧ obligation ∈ homeAgain.present ∧
    Visit.readReceipt homeAgain = Visit.readReceipt booked ∧
    ∃ post, SensorModelRepair.replay NoisySensorRevision.models fair
      [(Visit.readReceipt homeAgain,crossedSensor.observeResult booked)] = some post ∧ post.1 1 / post.1 0 = 3 := by
  have saved : Visit.readReceipt homeAgain = 0 := by decide
  have sensor : crossedSensor.observeResult booked = 1 := by
    change (if Visit.readReceipt booked = 0 then (1 : Fin 2) else 0) = 1
    decide
  obtain ⟨post,updated⟩ := NoisySensorRevision.always_repairs [(Visit.readReceipt homeAgain,crossedSensor.observeResult booked)]
  refine ⟨booking_surprises,revisions,obligation_survives,by decide,post,updated,?_⟩
  rw [NoisySensorRevision.crossed_odds updated,saved,sensor]
  norm_num [NoisySensorRevision.vote]

end
end Mettapedia.CognitiveArchitecture.RevisionAfterSurprise
