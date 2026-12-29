module

public import Mettapedia.Languages.MeTTa.Relay.DynamicNeed
public import Mettapedia.Machines.BranchLocalNeed.DemandCompactness
public import Mettapedia.Machines.BranchLocalNeed.CallTimeChoiceBackward

/-!
# Call-time choice: source observations versus one policy at a time

The source big-step semantics requests a complete tree of finite
observations. Its existence is equivalent to termination separately
under every fixed policy. The step at which a policy finishes may be
chosen after that policy is known. Compactness supplies the common
deadline, and machine adequacy recovers the source derivation.

When recording outcomes the request table, unlike the union over
worlds, also preserves positions and each leaf's sequence of emissions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.NeedSourceWorlds

open Mettapedia.Machines.BranchLocalNeed
open NeedReference DemandOffers DemandCompactness CallTimeChoice

variable (P : Program) (code : Comp)

def system := NeedLocalSteps.ofReference (machineSpec (observed P))
def initial := initialMachine (observe code)

theorem halt_iff (fuel : ℕ) :
    Halted P code fuel ↔ ∀ w : Policy, isHalted (walk (system P) w (initial code) fuel) = true := by
  have reached (m : MMachine) :
      m ∈ runFrontier (machineSpec (observed P)) fuel [initial code] ↔
        ∃ w, walk (system P) w (initial code) fuel = m := by
    simpa only [system, NeedLocalSteps.runFrontier_ofReference] using
      DynamicNeed.frontier_iff (system P) fuel (initial code) m
  constructor
  · intro done w
    exact done _ ((reached _).mpr ⟨w,rfl⟩)
  · intro done m mem
    obtain ⟨w,rfl⟩ := (reached m).mp mem
    exact done w

theorem observes_iff_every_policy :
    (∃ results, Observes P code results) ↔
      ∀ w : Policy, ∃ fuel, isHalted (walk (system P) w (initial code) fuel) = true := by
  rw [observes_iff_halts]
  simpa only [halt_iff, closure_univ, Set.mem_univ, forall_const] using
    (uniform_halt_iff (system P) (initial code) Set.univ)

def articles (fuel : ℕ) :=
  RequestPaths.table menu (DynamicNeed.requests (system P) fuel (initial code))

def outcomes (fuel : ℕ) :=
  (articles P code fuel).filterMap fun row => haltedObservation row.2

theorem observations_exact (fuel : ℕ) :
    outcomes P code fuel = machineObservations P fuel code := by
  have rows := DynamicNeed.ordered (system P) fuel (initial code)
  rw [system, initial, NeedLocalSteps.runFrontier_ofReference] at rows
  rw [machineObservations, ← rows, List.filterMap_map]
  rfl

theorem forward {results : List Result} (derived : Observes P code results) :
    ∃ bound, ∀ n ≥ bound,
      (∀ w, isHalted (walk (system P) w (initial code) n) = true) ∧
      List.Forall₂ ObservationRel results (outcomes P code n) := by
  obtain ⟨a, ha⟩ := (adequacy P code).1 results derived
  obtain ⟨b, hb⟩ := observations_forward derived
  refine ⟨max a b, fun n hn => ⟨(halt_iff P code n).mp (ha n (le_of_max_le_left hn)).1, ?_⟩⟩
  rw [observations_exact]
  exact hb _ (le_of_max_le_right hn)

theorem backward (fuel : ℕ)
    (done : ∀ w, isHalted (walk (system P) w (initial code) fuel) = true) :
    ∃ results, Observes P code results ∧ List.Forall₂ ObservationRel results (outcomes P code fuel) := by
  rw [observations_exact]
  exact observations_backward ((halt_iff P code fuel).mpr done)

end Mettapedia.Languages.MeTTa.Relay.NeedSourceWorlds
