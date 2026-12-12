module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule

/-!
# Reaching any permitted firing through the compiled cursor

Agreement on a given command sequence does not by itself show that the compiled driver can
reach every source firing. The ordered frontier supplies that converse: pass its earlier
occurrences, then publish the selected occurrence once. A finite per-poll allowance suffices.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSelection

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (RuleWithCondition)
open FiringFrontier (AtStore)
open FiringSchedule (Select Publication event Packet follow)

variable {F T V B : Type}

def commands (skip : Nat) : List Select := List.replicate skip .pass ++ [.publish]

def Commits (packet : Packet F T V B) (a : Nat) (store : Store V) (selected : PointedMatch V B) : Prop :=
  packet.effects = [event store selected] ∧ packet.rest = .run a (event store selected).after ∧ packet.todo = []

variable [DecidableEq V] (M : Matcher T V B) (A : Answers F T V B)
  (P : List (RuleWithCondition F T))

theorem selectable (a : Nat) (store : Store V) (state : Config F T V B) (selected : PointedMatch V B)
    (canPublish : Publication V → Bool) (grant : canPublish (event store selected) = true)
    (live : AtStore (a + 1) store state) (member : selected ∈ state.pending M A P) :
    ∃ skips lower, ∀ fuel, lower ≤ fuel →
      Commits (follow (FiringCursor.ordinary M A P) fuel canPublish (commands skips) state) a store selected := by
  suffices aux : ∀ n (start : Config F T V B), (start.pending M A P).length = n →
      AtStore (a + 1) store start → selected ∈ start.pending M A P →
      ∃ skips lower, ∀ fuel, lower ≤ fuel →
        Commits (follow (FiringCursor.ordinary M A P) fuel canPublish (commands skips) start) a store selected by
    exact aux _ state rfl live member
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro start size stays hasSelected
    obtain ⟨cap, halted⟩ := FiringFrontier.seeks_pause M A P start
    let source := FiringCursor.ordinary M A P
    have stopped : (core M A P true).step (source cap start).1 = none := halted
    have ⟨bounded, pending⟩ := FiringFrontier.slice_sound M A P cap start stays
    have same : (source cap start).1.pending M A P = start.pending M A P := pending
    have shape := FiringCursor.boundary_cases (FiringFrontier.pause_boundary M A P bounded stopped)
    change (source cap start).1 = .halt (.quiescent store) ∨
      ∃ found fk, (source cap start).1 = .succeed (a + 1) store .fire found fk at shape
    rcases shape with drained | ⟨first, fk, hit⟩
    · rw [← same, drained] at hasSelected
      cases hasSelected
    · let next : Config F T V B := .fail (a + 1) store fk
      have split : start.pending M A P = first :: next.pending M A P := by
        rw [← same, hit]
        rfl
      rw [split] at hasSelected
      rcases List.mem_cons.mp hasSelected with rfl | inTail
      · refine ⟨0, cap, ?_⟩
        intro fuel enough
        have current : (source fuel start).1 = .succeed (a + 1) store .fire selected fk :=
          (congrArg Prod.fst (FiringCursor.poll_plateau M A P start enough stopped)).trans hit
        change Commits (follow source fuel canPublish [.publish] start) a store selected
        simp [follow, current, grant, Commits]
      · have shorter : (next.pending M A P).length < n := by
          have sizes := congrArg List.length split
          simp only [size, List.length_cons] at sizes
          omega
        obtain ⟨skips, lower, works⟩ := ih _ shorter next rfl (.inl rfl) inTail
        refine ⟨skips + 1, max cap lower, ?_⟩
        intro fuel enough
        have current : (source fuel start).1 = .succeed (a + 1) store .fire first fk :=
          (congrArg Prod.fst (FiringCursor.poll_plateau M A P start ((Nat.le_max_left _ _).trans enough) stopped)).trans hit
        change Commits (follow source fuel canPublish (.pass :: commands skips) start) a store selected
        simpa only [Commits, follow, current] using works fuel ((Nat.le_max_right _ _).trans enough)

/-- Every source step has a compiled execution with the same published store, not just a
simulation in the direction from compiled executions to source steps. -/
theorem realizes_firing [DecidableEq F] [DecidableEq T] [DecidableEq B]
    (plan : SpecializedAsks M A) (a : Nat) {store next : Store V} (source : Fires M A P store next) :
    ∃ skips fuel selected,
      let result := follow (FiringCursor.compiled M A P plan) fuel (fun _ => true)
        (commands skips) (.run (a + 1) store)
      Commits result a store selected ∧ result.rest = .run a next := by
  obtain ⟨firing, belongs, reaches⟩ := (fires_iff M A P _ _).mp source
  have pending : firing.2 ∈ (Config.run (a + 1) store : Config F T V B).pending M A P :=
    List.mem_map.mpr ⟨firing, belongs, rfl⟩
  obtain ⟨skip, budget, works⟩ := selectable M A P a store (.run (a + 1) store) firing.2
    (fun _ => true) rfl (.inl rfl) pending
  refine ⟨skip, budget, firing.2, ?_⟩
  dsimp only
  rw [FiringCursor.compiled_eq]
  have actual := works budget le_rfl
  exact ⟨actual, actual.2.1.trans (congrArg (Config.run a) reaches.symm)⟩

end Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSelection
