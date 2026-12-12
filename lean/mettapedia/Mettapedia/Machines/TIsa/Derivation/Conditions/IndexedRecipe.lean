module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.ConditionRegion
public import Mettapedia.Machines.TIsa.Derivation.ColumnKeys
public import Mettapedia.GSLT.Dynamics.RegionRecipes

/-!
# Column-selected premises in the condition segment

At a premise the access path sees bindings from the preceding goals,
including the computed conditions. Its successful matches are the same
list at that premise, not merely a set. Every other operation is the
existing condition-segment operation.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.IndexedRecipe

open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand)
open Mettapedia.GSLT.Dynamics.ObservationQualified (Candidate)
open Mettapedia.GSLT.Dynamics.ObservationQualified.RegionRecipes (Recipe boundary summarize candidateOfChecked)
open Mettapedia.Logic.LP
open FirstOrderTerms (Bindings)
open ConditionRegion (Search Site ordinary Method)

section Goals

variable {F T V B : Type} [DecidableEq V] {M : Matcher T V B}
  (access : CandidateAccess M) (service : Answers F T V B) (store : Store V)

def solveUsing : List (Goal F T) → PointedMatch V B → List (PointedMatch V B)
  | [], next => [next]
  | .premise role pattern :: rest, current =>
    ((access.read store current.base.bindings pattern).filterMap (Derivation.attempt M role pattern current.base)).flatMap
      fun base => solveUsing rest ⟨base, current.points⟩
  | .condition condition :: rest, current =>
    (service.list condition current.base.bindings).flatMap fun point =>
      match answer M service condition current point with
      | some next => solveUsing rest next
      | none => []
  | .determinate test :: rest, current =>
    match test.apply M store current.base with
    | some base => solveUsing rest ⟨base, current.points⟩
    | none => []

theorem solveUsing_exact (goals : List (Goal F T)) (start : PointedMatch V B) :
    solveUsing access service store goals start = solve M service store goals start := by
  induction goals generalizing start with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | premise role pattern =>
      rw [solveUsing, solve, access.exact store role pattern start.base]
      generalize available : store.occurrences = occurrences
      clear available
      induction occurrences with
      | nil => rfl
      | cons occurrence tail later =>
        cases found : Derivation.attempt M role pattern start.base occurrence with
        | none => simpa only [List.filterMap_cons_none found, List.flatMap_cons, found, List.nil_append] using later
        | some next =>
          simp only [List.filterMap_cons_some found, List.flatMap_cons, found]
          rw [later, ih]
    | condition condition =>
      rw [solveUsing, solve]
      apply List.flatMap_congr
      intro point _
      cases answer M service condition start point with
      | none => rfl
      | some next => exact ih next
    | determinate test =>
      rw [solveUsing, solve]
      cases test.apply M store start.base with
      | none => rfl
      | some next => exact ih ⟨next, start.points⟩

end Goals

variable {σ : LPSignature} {F V Scope Position Key : Type} [DecidableEq σ.vars] [DecidableEq V]
  {search : Search σ F V Scope} (service : Answers F (Term σ) V (Bindings σ))

def hasPremise (site : Site search) : Bool :=
  site.goals.any fun goal => match goal with
    | .premise _ _ => true
    | _ => false

def candidate (access : CandidateAccess search.matcher) (demand : Demand) :
    Candidate (boundary (ordinary (search := search) service) demand) Method :=
  candidateOfChecked demand .indexed
    (fun site => if hasPremise site then
      some ⟨summarize demand ([solveUsing access service site.store site.goals site.matchState], site.cursor.state), by
        rw [solveUsing_exact]
        change summarize demand ([solve search.matcher service site.store site.goals site.matchState], site.cursor.state) = _
        rw [← site.localPending_eq service]
        rfl⟩
      else none)
    (fun site => ⟨site.goals.length, 0⟩) 3

def recipe (access : CandidateAccess search.matcher) :
    Recipe (ordinary (search := search) service) Method where
  licence := .timed
  shape := hasPremise
  side := fun _ => true
  grade := none
  candidate := fun demand _ => candidate service access demand

def columns [DecidableEq Key] (keys : ColumnKeys.Keys search.matcher Position Key)
    (choose : Store V → Bindings σ → Term σ → Option Position) :
    Recipe (ordinary (search := search) service) Method :=
  recipe service (keys.access choose)

end Mettapedia.Machines.TIsa.Derivation.Conditions.IndexedRecipe
