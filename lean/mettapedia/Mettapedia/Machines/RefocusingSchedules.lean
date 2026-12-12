module

public import Mettapedia.Machines.Refocusing
public import Mettapedia.Machines.ProductiveCoreOrdered

/-!
# Scheduled source paths of refocusing machines

The refocusing machine's residual under a budget is the ordered core's bounded walk
(`walk_of_exhausted`). With search credits, a deterministic source and source-normal terminal
states, sufficient service reaches the exact source-path boundary in each reserved slot
(`SearchCredits.scheduled_source_paths`), and every family of finite source paths is realized by a
schedule (`SearchCredits.scheduled_source_realization`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Refocusing

open Mettapedia.GSLT.Distinction.ProductiveBlocks

/-- The actual event-machine residual is the ordered core's bounded walk.
Answer polling is not confused with a transition or with budget exhaustion. -/
theorem walk_of_exhausted {g : Signature} (strategy : Strategy g) (root : g.Kind)
    {fuel : Nat} {state final : State g root} {events : List (g.Term × g.Term)}
    (paused : (machine strategy root).run fuel state = (events, .exhausted final)) :
    ProductiveCoreOrdered.walk (core strategy root) fuel state = final := by
  induction fuel generalizing state events with
  | zero =>
      simp only [Machine.run, Prod.mk.injEq, Outcome.exhausted.injEq] at paused
      exact paused.2
  | succ fuel ih =>
      cases advanced : transition strategy state with
      | none =>
          cases observed : answer state <;>
            simp [Machine.run, machine, advanced, observed] at paused
      | some result =>
          rcases result with ⟨computational, next⟩
          have nextPaused : (machine strategy root).run fuel next =
              (((machine strategy root).run fuel next).1, .exhausted final) := by
            apply Prod.ext
            · rfl
            have outcome := congrArg Prod.snd paused
            cases computational <;>
              simpa [Machine.run, machine, advanced] using outcome
          simpa only [ProductiveCoreOrdered.walk, core, advanced, Option.map_some] using ih nextPaused

/-- Sufficient service reaches the exact source-path boundary in each reserved
slot. Equal-looking initial states remain separate occurrences. No service
clock or machine path is assumed: both are constructed from the source paths. -/
theorem SearchCredits.scheduled_source_paths {g : Signature} {strategy : Strategy g}
    (credits : SearchCredits strategy.toTraversal) (root : g.Kind)
    (determinate : ∀ first second third, SourceStep strategy root first second →
      SourceStep strategy root first third → second = third)
    (normal : ∀ state : State g root, transition strategy state = none →
      ∀ target, ¬ SourceStep strategy root state.readback target)
    {n : Nat} (states : Fin n → State g root) (targets : Fin n → List g.Term)
    (paths : ∀ id, List.IsChain (SourceStep strategy root) ((states id).readback :: targets id)) :
    ∃ clocks : Fin n → Nat, ∀ schedule : List
        (Mettapedia.GSLT.Distinction.ScheduledFrontier.Command n),
      (∀ id, clocks id ≤ Mettapedia.Machines.Cursor.Scheduling.allocation id schedule) →
      (Mettapedia.GSLT.Distinction.ScheduledFrontier.view
        (Mettapedia.GSLT.Distinction.ScheduledFrontier.execute
          (ProductiveCoreOrdered.orderedCore (core strategy root)) schedule
          (Mettapedia.GSLT.Distinction.ScheduledFrontier.reserve clocks
            (fun id => [states id])))).map State.readback =
        List.ofFn (fun id => (targets id).getLastD (states id).readback) := by
  have traced := fun id => credits.trace_source_path root determinate normal
    (states id) (targets id) (paths id)
  choose clocks finals runs readbacks using traced
  refine ⟨clocks, ?_⟩
  intro schedule enough
  rw [Mettapedia.GSLT.Distinction.ScheduledFrontier.view_enough _ schedule clocks
    (fun id => [states id]) enough]
  have frontiers : (fun id => (ProductiveCoreOrdered.orderedCore (core strategy root)).runFrontier
      (clocks id) [states id]) = (fun id => [finals id]) := by
    funext id
    exact (ProductiveCoreOrdered.ordered_frontier_walk (core strategy root) (clocks id)
      [states id]).trans (by
        change [ProductiveCoreOrdered.walk (core strategy root) (clocks id) (states id)] = [finals id]
        exact congrArg (fun state => [state]) (walk_of_exhausted strategy root (runs id)))
  rw [frontiers]
  have singletonLists : List.ofFn (fun id => [finals id]) =
      (List.ofFn finals).map (fun state => [state]) := by rw [List.map_ofFn]; rfl
  rw [singletonLists, ← List.flatMap_def, List.flatMap_singleton', List.map_ofFn]
  apply congrArg List.ofFn
  funext id
  exact readbacks id

/-- A finite schedule realizes every finite family of independent source paths.
The clocks and the schedule are derived, including for paths inside a diverging
computation; an answer or source-termination assumption is unnecessary. -/
theorem SearchCredits.scheduled_source_realization {g : Signature} {strategy : Strategy g}
    (credits : SearchCredits strategy.toTraversal) (root : g.Kind)
    (determinate : ∀ first second third, SourceStep strategy root first second →
      SourceStep strategy root first third → second = third)
    (normal : ∀ state : State g root, transition strategy state = none →
      ∀ target, ¬ SourceStep strategy root state.readback target)
    {n : Nat} (states : Fin n → State g root) (targets : Fin n → List g.Term)
    (paths : ∀ id, List.IsChain (SourceStep strategy root) ((states id).readback :: targets id)) :
    ∃ clocks : Fin n → Nat, ∃ schedule : List
        (Mettapedia.GSLT.Distinction.ScheduledFrontier.Command n),
      (Mettapedia.GSLT.Distinction.ScheduledFrontier.view
        (Mettapedia.GSLT.Distinction.ScheduledFrontier.execute
          (ProductiveCoreOrdered.orderedCore (core strategy root)) schedule
          (Mettapedia.GSLT.Distinction.ScheduledFrontier.reserve clocks
            (fun id => [states id])))).map State.readback =
        List.ofFn (fun id => (targets id).getLastD (states id).readback) := by
  obtain ⟨clocks, realized⟩ := credits.scheduled_source_paths root determinate normal states targets paths
  obtain ⟨count, bound⟩ := Finite.exists_le clocks
  refine ⟨clocks, Mettapedia.GSLT.Distinction.ScheduledFrontier.rounds 1 count, realized _ ?_⟩
  intro id
  simpa only [Mettapedia.GSLT.Distinction.ScheduledFrontier.rounds_allocation, Nat.mul_one] using bound id

end Mettapedia.Machines.Refocusing
