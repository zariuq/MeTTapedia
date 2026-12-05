import Mettapedia.GSLT.Control.DispatchView

/-! # Phase, rollback and hidden audit events

The full store contains a flag and a growing history of attempted or
published writes. The flag-only resolver executes the corresponding arms
without retaining this history. A second pair of arms illustrates the
weaker condition for a discarded write.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.GuardedResolution.DispatchMachine.StoreView.Controls
open Mettapedia.GSLT.Core.NonFactorization (Factors NonTrivialFiber)

private abbrev World := Bool × List Nat

private def arm (id : Bool) : Arm Bool World Bool where
  name := id
  guard _ := .yes
  attempt _ w := if id then (some w.1,(true,1 :: w.2)) else (none,(true,0 :: w.2))

private def visibleArm (id : Bool) : Arm Bool Bool Bool where
  name := id
  guard _ := .yes
  attempt _ b := if id then (some b,true) else (none,true)

private def translate (a : Arm Bool World Bool) := visibleArm a.name

private theorem certificate (mode : Mode) (id : Bool) : Agrees mode Prod.fst translate (arm id) := by
  apply of_agrees
  refine ⟨rfl,fun _ => rfl,?_⟩
  rintro ⟨b,h⟩
  cases id <;> rfl

private def initial (b : Bool) (history : List Nat) : State Bool World Bool :=
  .scan [arm false,arm true] (b,history)

private theorem checked (mode : Mode) (b : Bool) (log : List Nat) :
    Checked mode Prod.fst translate (initial b log) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | rest
  · exact certificate mode _
  · obtain rfl := List.mem_singleton.mp rest
    exact certificate mode _

/-- Two arbitrary hidden prefixes can be forgotten at any reachable budget.
The exact answer, observed world and report time remain the same. -/
theorem hidden_history (mode : Mode) (b : Bool) (h k : List Nat) (spent future : Nat) :
    (result (run mode future (run mode spent (initial b h)))).map (Prod.map id Prod.fst) =
      (result (run mode future (run mode spent (initial b k)))).map (Prod.map id Prod.fst) := by
  have restore (log : List Nat) : result (run mode (spent+future) (project Prod.fst translate (initial b log))) =
      (result (run mode (spent+future) (initial b log))).map (Prod.map id Prod.fst) := by
    simpa only [Nat.zero_add,run] using ongoing mode Prod.fst translate (checked mode b log) 0 (spent+future)
  rw [← run_add,← run_add,← restore h,← restore k]
  rfl

/-- The stores that agree after projection really can differ. The live
world includes the failed draft's write; speculation rolls it back. -/
theorem recorded_histories :
    result (run .immediate 4 (initial false [9])) = some (.commit true true,(true,[1,0,9])) ∧
    result (run .speculative 4 (initial false [9])) = some (.commit true false,(true,[1,9])) ∧
    result (run .preview 4 (initial false [9])) = some (.commit true false,(false,[9])) := by decide

private def failed : Arm Unit Bool Unit := ⟨(),fun _ => .yes,fun _ w => (none,!w)⟩
private def silent : Arm Unit Bool Unit := ⟨(),fun _ => .yes,fun _ w => (none,w)⟩

/-- The store of a failed private trial may differ even at its visible bit.
The stronger individual-store contract would reject this rollback. -/
theorem discarded_write :
    Agrees .speculative id (fun _ => silent) failed ∧
    ¬ GuardedResolution.Agrees id .speculative failed silent ∧
    ¬ Agrees .immediate id (fun _ => silent) failed := by
  refine ⟨⟨rfl,fun _ => rfl,fun _ => rfl⟩,?_,?_⟩
  · intro h
    have := h.attempt false
    contradiction
  · intro h
    have := h.trial false
    contradiction

private def onlyArmAndWorld : State Bool Bool Bool → List Bool × Bool
  | .scan arms w => (arms.map (·.name),w)
  | .trial a arms w => (a.name :: arms.map (·.name),w)
  | .done_ _ w => ([],w)

private def seed : State Bool Bool Bool := .scan [visibleArm true] false
private abbrev Reachable := {q : State Bool Bool Bool // ∃ n, run .preview n seed = q}

/-- Even on one execution, omitting the phase makes a deadline query
ambiguous: the guard and trial see the same arm, cursor and store. -/
theorem phase_is_observable :
    ¬ Factors (fun q : Reachable => onlyArmAndWorld q.val)
      (fun q => result (run .preview 1 q.val)) := by
  let first : Reachable := ⟨seed,0,rfl⟩
  let later : Reachable := ⟨.trial (visibleArm true) [] false,1,rfl⟩
  exact (show NonTrivialFiber (fun q : Reachable => onlyArmAndWorld q.val)
      (fun q => result (run .preview 1 q.val)) from ⟨first,later,rfl,by decide⟩).not_factors

end Mettapedia.GSLT.GuardedResolution.DispatchMachine.StoreView.Controls
