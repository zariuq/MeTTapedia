module

public import Mettapedia.GSLT.Control.EvaluationMust
public import Mettapedia.GSLT.Control.EvaluationObservationControls
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Liveness.FairRuns

/-! # Universal eventual reports on the authored search fork

The source has three ordered outcomes at Start, two of which return Answer.
The remaining branch goes to Spin, whose sole rule steps back to Spin.
Publishing Answer on the other branches leaves this maximal path possible.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Must.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control.AuthoredEvaluation.Examples
open Mettapedia.GSLT.Control.AuthoredEvaluation (scan spin scanSelected spinSelected)

def value : Report → Bool
  | .value _ => true
  | _ => false

def answer : Report → Bool
  | .value t => t == node "Answer"
  | _ => false

protected def trial (text : String) (hit : Report → Bool) (rounds : Nat) :=
  (deriveModule [] FairAlternatives.module text).toOption.map
    fun m => query m RelationEnv.empty hit rounds (node "Start")

protected def live : String := "(evaluation (values \"Answer\"))"
protected def doneStrategy : String := "(evaluation (values \"Spin\" \"Answer\"))"

open Mettapedia.GSLT.Control.AuthoredEvaluation.Must.Controls (trial live doneStrategy)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- At one round the reached non-goal spin has an actual self-loop. The
fair enumeration independently publishes Answer twice. -/
theorem looping_or_success :
    trial live value 0 = some .pending ∧
    trial live value 1 = some (.no ∅ {node "Spin"}) ∧
    (deriveModule [] FairAlternatives.module live).toOption.map (fun m =>
      (m.query RelationEnv.empty 2 (node "Start")).reports) =
      some [.value (node "Answer"),.value (node "Answer")] := by
  simp only [trial,live,spinSelected,Option.map_some,query,funext (successors_eq spin RelationEnv.empty),
    funext (observes_eq spin RelationEnv.empty value),independent_query]
  decide +kernel

/-- Declaring Spin a value makes every branch terminate successfully for a
value observer. Asking specifically for Answer exposes a failing terminal
and no cycle. -/
theorem terminating_fork :
    trial doneStrategy value 1 = some .yes ∧
    trial doneStrategy answer 1 = some (.no {node "Spin"} ∅) := by
  simp only [trial,doneStrategy,scanSelected,Option.map_some,query,funext (successors_eq scan RelationEnv.empty),
    funext (observes_eq scan RelationEnv.empty value),funext (observes_eq scan RelationEnv.empty answer)]
  decide +kernel

/-- The state at time zero is a genuine observation, including when it has
no outgoing transition and no expansion budget was supplied. -/
theorem first_observation :
    (deriveModule [] FairAlternatives.module live).toOption.map (fun m =>
      query m RelationEnv.empty answer 0 (node "Answer")) = some .yes := by
  simp only [live,spinSelected,Option.map_some,query,funext (successors_eq spin RelationEnv.empty),
    funext (observes_eq spin RelationEnv.empty answer)]
  decide +kernel

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Liveness (LTS Run)

protected def service : LTS Bool Bool where
  Allowed _ _ := True
  next s move := s || move

protected def edges (s : Bool) : Finset Bool := {s,true}

open Mettapedia.GSLT.Control.AuthoredEvaluation.Must.Controls (service edges)

/-- The same finite system fails unrestricted must, while every path weakly
fair for the perpetually enabled service action visits the goal. -/
theorem fairness_changes_the_query :
    (∀ x y, y ∈ edges x ↔ ∃ move, service.Allowed x move ∧ service.next x move = y) ∧
    explore edges id 1 false = .no ∅ {false} ∧
    ∀ r : Run service, r.WeaklyFair (fun move => move = true) → ∃ n, r.state n = true := by
  refine ⟨?_,by decide +kernel,?_⟩
  · intro x y
    cases x <;> cases y <;> simp [edges,service]
  · intro r fair
    obtain ⟨n,_,taken⟩ := fair.fires 0 (fun _ _ _ => ⟨true,rfl,True.intro⟩)
    exact ⟨n+1,by rw [r.step]; simp [service,taken]⟩

end Mettapedia.GSLT.Control.AuthoredEvaluation.Must.Controls
