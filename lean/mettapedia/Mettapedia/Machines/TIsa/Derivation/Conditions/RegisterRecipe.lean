module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.ConditionRegion
public import Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterCode
public import Mettapedia.GSLT.Dynamics.RegionRecipes

/-!
# A register recipe for one entered segment

The syntax check uses the existing register compiler. A realized zero or
singleton is a valid local report; an open choice, even two equal replies,
is a decline. The original machine state accompanies every result.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterRecipe

open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand observe)
open Mettapedia.GSLT.Dynamics.ObservationQualified (Candidate)
open Mettapedia.GSLT.Dynamics.ObservationQualified.RegionRecipes (Recipe Report boundary summarize)
open Mettapedia.GSLT.Dynamics.PartialRegionPlan (Attempt)
open Mettapedia.Logic.LP
open ConditionRegion (Search Site ordinary Method)
open TableRecipeGuard (State)
open FirstOrderTerms (Bindings)
open Mettapedia.Machines.AnswerCardinality (Grade Allows)

variable {σ : LPSignature} {F V Scope : Type} [DecidableEq σ.vars] [DecidableEq V]
  {search : Search σ F V Scope}
  (service : Answers F (Term σ) V (Bindings σ))

structure Return (site : Site search) where
  value : Option (PointedMatch V (Bindings σ))
  exact : value.toList = site.localPending service

def Return.grade {site : Site search} (reply : Return service site) : Grade :=
  if reply.value.isSome then .one else .zero

theorem Return.grade_sound {site : Site search} (reply : Return service site) :
    Allows (reply.grade service) (site.localPending service).length := by
  rw [← reply.exact]
  cases value : reply.value <;> simp [Return.grade, value, Allows]

private theorem pending (site : Site search) (code : RegisterCode F (Term σ))
    (compiled : RegisterCode.compile site.goals = some code) :
    ((RegisterCode.execute search.matcher service site.store code site.matchState).enter
      site.allowance site.store .fire .quiescent).pending search.matcher service search.rules =
        site.localPending service := by
  rw [RegisterCode.pending_execute, RegisterCode.compile_goals _ _ compiled]
  rfl

def checked (site : Site search) : Option (Return service site) :=
  match h : RegisterCode.compile site.goals with
  | none => none
  | some code =>
    match outcome : RegisterCode.execute search.matcher service site.store code site.matchState with
    | .choice .. => none
    | .none => some ⟨none, by
        have same := pending service site code h
        rw [outcome] at same
        exact same⟩
    | .one value => some ⟨some value, by
        have same := pending service site code h
        rw [outcome] at same
        exact same⟩

def attempt (demand : Demand) (site : Site search) :
    Attempt (Site search) (Report (PointedMatch V (Bindings σ)) (State σ F V) demand) :=
  match checked service site with
  | none => .declined site
  | some reply => .committed (summarize demand ([reply.value.toList], site.cursor.state))

theorem committed_grade (demand : Demand) (site : Site search)
    (result : Report (PointedMatch V (Bindings σ)) (State σ F V) demand)
    (ran : attempt service demand site = .committed result) :
    ∃ grade : Grade, (grade = .zero ∨ grade = .one) ∧ Allows grade (site.localPending service).length := by
  unfold attempt at ran
  split at ran
  · cases ran
  · rename_i reply _
    have proved := reply.grade_sound service
    refine ⟨reply.grade service, ?_, proved⟩
    unfold Return.grade
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

def candidate (demand : Demand) :
    Candidate (boundary (ordinary (search := search) service) demand) Method where
  region :=
    { regime := .register
      Artifact := Report (PointedMatch V (Bindings σ)) (State σ F V) demand
      attempt := attempt service demand
      decode := id
      restores := by
        intro site restored ran
        unfold attempt at ran
        split at ran
        · cases ran; rfl
        · cases ran
      exact := by
        intro site artifact ran
        unfold attempt at ran
        split at ran
        · cases ran
        · rename_i reply _
          cases ran
          change summarize demand ([reply.value.toList], site.cursor.state) = _
          rw [reply.exact]
          rfl }
  estimate site := ⟨site.goals.length, 0⟩
  ordinal := 1

def recipe : Recipe (ordinary (search := search) service) Method where
  licence := .timed
  shape := fun site => (RegisterCode.compile site.goals).isSome
  side := fun _ => true
  grade := none
  candidate := fun demand _ => candidate service demand

end Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterRecipe
