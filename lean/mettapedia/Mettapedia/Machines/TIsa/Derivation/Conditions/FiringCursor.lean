module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringFrontier
public import Mettapedia.Machines.TIsa.Derivation.Conditions.Specialize
public import Mettapedia.Machines.Specialization.InterleavedDriving

/-!
# Resumable enumeration on the conditions machine

A poll advances the same machine to its next firing boundary or to its search allowance. An
enumerator passes at a found firing and retains the reached failure continuation. An occurrence
quota and a per-poll allowance are independent: stopping for either limit is not proof of absence.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.FiringCursor

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (RuleWithCondition)
open Specialization.Driving (Interleaved)
open FiringFrontier (AtStore)

variable {F T V B : Type}

abbrev Poll (F T V B : Type) := Nat → Config F T V B → Config F T V B × Nat

inductive Stop where
  | quota
  | unsettled
  | drained
  deriving DecidableEq, Repr

structure Packet (F T V B : Type) where
  found : List (PointedMatch V B)
  rest : Config F T V B
  used : Nat
  stop : Stop

/-- Pull a bounded batch from the search. The extra unit charged for a result is the original
pass to the next choice point. Finding a candidate does not spend a firing allowance. -/
def collect (poll : Poll F T V B) (seekFuel : Nat) : Nat → Config F T V B → Packet F T V B
  | 0, state => ⟨[], state, 0, .quota⟩
  | n + 1, state =>
    let reached := poll seekFuel state
    match reached.1 with
    | .succeed a s .fire m fk =>
      let rest := collect poll seekFuel n (.fail a s fk)
      ⟨m :: rest.found, rest.rest, reached.2 + 1 + rest.used, rest.stop⟩
    | .halt (.quiescent _) => ⟨[], reached.1, reached.2, .drained⟩
    | _ => ⟨[], reached.1, reached.2, .unsettled⟩

variable [DecidableEq V] (M : Matcher T V B) (A : Answers F T V B)
  (P : List (RuleWithCondition F T))

def ordinary : Poll F T V B := (core M A P true).runSlice

def compiled [DecidableEq F] [DecidableEq T] [DecidableEq B] (plan : SpecializedAsks M A) : Poll F T V B :=
  fun fuel state =>
    let reached := Interleaved.run (core M A P true) (plan.prepare P true) fuel state
    (reached.target, reached.used)

/-- An exact equality of resumable responses, including the physical configuration and source
debit. It gives the caller the same choices even at an insufficient allowance. -/
theorem compiled_eq [DecidableEq F] [DecidableEq T] [DecidableEq B] (plan : SpecializedAsks M A) :
    compiled M A P plan = ordinary M A P := by
  funext fuel state
  exact (Interleaved.run (core M A P true) (plan.prepare P true) fuel state).exactSlice.symm

omit [DecidableEq V] in
theorem resumed_live {a a' : Nat} {s s' : Store V} {m : PointedMatch V B} {fk : Failure F T V B}
    (live : AtStore a s (.succeed a' s' .fire m fk)) : AtStore a s (.fail a' s' fk) := by
  rcases live with searching | impossible
  · exact Or.inl searching
  · cases impossible

/-- For every budget, the reported prefix followed by the still-owned frontier is exactly the
starting frontier. Completion proves the original store and that no retry was lost. -/
theorem collect_invariant {a : Nat} {s : Store V} (fuel quota : Nat) (state : Config F T V B)
    (live : AtStore a s state) :
    let result := collect (ordinary M A P) fuel quota state
    AtStore a s result.rest ∧ state.pending M A P = result.found ++ result.rest.pending M A P ∧
      (result.stop = .drained → result.rest = .halt (.quiescent s)) := by
  induction quota generalizing state with
  | zero => exact ⟨live, rfl, fun h => by cases h⟩
  | succ quota ih =>
    have invariant : AtStore a s (ordinary M A P fuel state).1 ∧
        (ordinary M A P fuel state).1.pending M A P = state.pending M A P :=
      FiringFrontier.slice_sound M A P fuel state live
    dsimp only
    cases polled : (ordinary M A P fuel state).1 with
    | succeed a' s' sk m fk =>
      rw [polled] at invariant
      cases sk with
      | goals =>
        simp only [collect, polled]
        exact ⟨invariant.1, invariant.2.symm, fun h => by cases h⟩
      | fire =>
        simp only [collect, polled]
        obtain ⟨stays, exactTail, finish⟩ := ih (.fail a' s' fk) (resumed_live invariant.1)
        refine ⟨stays, ?_, finish⟩
        rw [← invariant.2, FiringFrontier.passes_head, exactTail]
        rfl
    | halt outcome =>
      rw [polled] at invariant
      cases outcome with
      | exhausted =>
        simp only [collect, polled]
        exact ⟨invariant.1, invariant.2.symm, fun h => by cases h⟩
      | quiescent =>
        simp only [collect, polled]
        refine ⟨invariant.1, invariant.2.symm, fun _ => ?_⟩
        rcases invariant.1 with impossible | same
        · cases impossible
        · exact same
    | run | rules | solve | scan | ask | fail | taking | making =>
      rw [polled] at invariant
      simp only [collect, polled]
      exact ⟨invariant.1, invariant.2.symm, fun h => by cases h⟩

theorem complete_collect {a : Nat} {s : Store V} (fuel quota : Nat) (state : Config F T V B)
    (live : AtStore a s state) (drained : (collect (ordinary M A P) fuel quota state).stop = .drained) :
    (collect (ordinary M A P) fuel quota state).found = state.pending M A P := by
  have ⟨_, exactList, halted⟩ := collect_invariant M A P fuel quota state live
  rw [halted drained] at exactList
  simpa [Config.pending] using exactList.symm

theorem poll_plateau (state : Config F T V B) {small large : Nat} (more : small ≤ large)
    (atBoundary : (core M A P true).step (ordinary M A P small state).1 = none) :
    ordinary M A P large state = ordinary M A P small state := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le more
  let front := core M A P true
  have split := front.runSlice_add small extra state
  have held := front.runSlice_of_final (front.runSlice small state).1 atBoundary extra
  change front.runSlice (small + extra) state = front.runSlice small state
  simpa only [held, Nat.add_zero, Prod.eta] using split

omit [DecidableEq V] in
theorem boundary_cases {a : Nat} {s : Store V} {state : Config F T V B}
    (paused : FiringFrontier.Boundary a s state) :
    state = .halt (.quiescent s) ∨ ∃ m fk, state = .succeed a s .fire m fk := by
  cases paused with
  | drained => exact Or.inl rfl
  | found m fk => exact Or.inr ⟨m, fk, rfl⟩

omit [DecidableEq V] in
private theorem collect_found (poll : Poll F T V B) (fuel quota : Nat) (start : Config F T V B)
    (a : Nat) (s : Store V) (m : PointedMatch V B) (fk : Failure F T V B)
    (found : (poll fuel start).1 = .succeed a s .fire m fk) :
    (collect poll fuel (quota + 1) start).stop = (collect poll fuel quota (.fail a s fk)).stop := by
  rw [collect]
  simp only [found]

/-- Exhausting the ordered frontier really is attainable. The occurrence quota pays for all
answers plus one final check. One finite per-poll allowance works throughout the run. -/
theorem exists_complete {a : Nat} {s : Store V} (state : Config F T V B)
    (live : AtStore a s state) :
    ∃ threshold, ∀ fuel, threshold ≤ fuel →
      (collect (ordinary M A P) fuel ((state.pending M A P).length + 1) state).stop = .drained := by
  suffices aux : ∀ n (start : Config F T V B), (start.pending M A P).length = n → AtStore a s start →
      ∃ threshold, ∀ fuel, threshold ≤ fuel →
        (collect (ordinary M A P) fuel (n + 1) start).stop = .drained by
    exact aux _ state rfl live
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro start size stays
    obtain ⟨threshold, stops⟩ := FiringFrontier.seeks_pause M A P start
    have ⟨atPoll, pending⟩ := FiringFrontier.slice_sound M A P threshold start stays
    have atBoundary : (core M A P true).step (ordinary M A P threshold start).1 = none := stops
    have shape := boundary_cases (FiringFrontier.pause_boundary M A P atPoll atBoundary)
    change (ordinary M A P threshold start).1.pending M A P = start.pending M A P at pending
    rcases shape with drained | ⟨m, fk, found⟩
    · refine ⟨threshold, ?_⟩
      intro fuel enough
      change (ordinary M A P threshold start).1 = .halt (.quiescent s) at drained
      simp only [collect, poll_plateau M A P start enough atBoundary, drained]
    · let next : Config F T V B := .fail a s fk
      change (ordinary M A P threshold start).1 = .succeed a s .fire m fk at found
      have split : start.pending M A P = m :: next.pending M A P := by
        rw [← pending, found]
        rfl
      have length : n = (next.pending M A P).length + 1 := by
        rw [← size, split, List.length_cons]
      have smaller : (next.pending M A P).length < n := by omega
      obtain ⟨tailBound, tailDone⟩ := ih (next.pending M A P).length smaller next rfl (.inl rfl)
      refine ⟨max threshold tailBound, ?_⟩
      intro fuel enough
      have here := (Nat.le_max_left threshold tailBound).trans enough
      rw [length]
      have atHead := (congrArg Prod.fst (poll_plateau M A P start here atBoundary)).trans found
      exact (collect_found _ _ _ _ a s m fk atHead).trans
        (tailDone fuel ((Nat.le_max_right threshold tailBound).trans enough))

theorem stops_with_all [DecidableEq F] [DecidableEq T] [DecidableEq B] (plan : SpecializedAsks M A)
    (a : Nat) (s : Store V) :
    ∃ fuel,
      let starts : Config F T V B := .run a s
      let taken := collect (compiled M A P plan) fuel ((firings M A P s).length + 1) starts
      taken.stop = .drained ∧ taken.found = (firings M A P s).map Prod.snd := by
  have live : AtStore a s (Config.run a s : Config F T V B) := .inl rfl
  obtain ⟨fuel, done⟩ := exists_complete M A P (.run a s) live
  refine ⟨fuel, ?_⟩
  rw [compiled_eq]
  have drained : (collect (ordinary M A P) fuel ((firings M A P s).length + 1) (.run a s)).stop = .drained := by
    simpa only [Config.pending, List.length_map] using done fuel le_rfl
  exact ⟨drained, complete_collect M A P fuel _ _ live drained⟩

end Mettapedia.Machines.TIsa.Derivation.Conditions.FiringCursor
