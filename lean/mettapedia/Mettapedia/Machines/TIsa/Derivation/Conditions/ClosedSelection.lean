module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.PublicationSelector

/-!
# A closed singleton publication selection

Preparing the selected rule can resolve all its conditions and prove
that its continuation holds no alternative firing. The residual data
then contains one match and the source debit, with no ask program or
choice stack. Funding and publication permission are checked at use.
Other selections and smaller budgets take the ordinary route.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSequence

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (RuleWithCondition)
open FiringSchedule (Publication event)

variable {F T V B : Type} [DecidableEq V]
  (M : Matcher T V B) (A : Answers F T V B) (P : List (RuleWithCondition F T))

structure ClosedSelection (store : Store V) where
  matchState : PointedMatch V B
  debit : Nat
  hit : ∃ fk, (FiringCursor.ordinary M A P debit (.run 1 store)).1 =
    .succeed 1 store .fire matchState fk
  singleton : (Config.run 1 store : Config F T V B).pending M A P = [matchState]

namespace ClosedSelection

variable {M A P}

def prepare [DecidableEq F] [DecidableEq T] [DecidableEq B] (plan : SpecializedAsks M A)
    (probe : Nat) (store : Store V) : Option (ClosedSelection M A P store) := by
  let start : Config F T V B := .run 1 store
  let r := FiringCursor.compiled M A P plan probe start
  let original := FiringCursor.ordinary M A P probe start
  have same : r = original :=
    congrFun (congrFun (FiringCursor.compiled_eq M A P plan) probe) start
  cases reached : r.1 with
  | succeed allowance atStore success m fk =>
    cases success with
    | goals _ _ => exact none
    | fire =>
      have shown : original.1 = .succeed allowance atStore .fire m fk :=
        (congrArg Prod.fst same).symm.trans reached
      have live := FiringFrontier.slice_sound M A P probe start (Or.inl rfl : FiringFrontier.AtStore 1 store start)
      change FiringFrontier.AtStore 1 store original.1 ∧ original.1.pending M A P = start.pending M A P at live
      rw [shown] at live
      have sameStore : allowance = 1 ∧ atStore = store := by
        rcases live.1 with state | impossible
        · exact Prod.mk.inj (Option.some.inj state)
        · cases impossible
      by_cases noChoices : ((Config.fail allowance atStore fk).pending M A P).isEmpty = true
      · have eliminated := List.isEmpty_iff.mp noChoices
        have one := live.2
        rw [FiringFrontier.passes_head, eliminated] at one
        have replay := MachineCore.runSlice_replay_used (core M A P true) probe start
        have debit := congrArg Prod.snd same
        refine some ⟨m, r.2, ⟨fk, ?_⟩, one.symm⟩
        rw [debit]
        rw [sameStore.1, sameStore.2] at shown
        exact (congrArg Prod.fst replay).trans shown
      · exact none
  | run | rules | solve | scan | ask | fail | taking | making | halt => exact none

def select {store : Store V} (residual : ClosedSelection M A P store)
    (fuel : Nat) (grant : Publication V → Bool) (skip : Nat) : Option (Publication V) :=
  if residual.debit ≤ fuel ∧ skip = 0 then
    let written := event store residual.matchState
    if grant written then some written else none
  else selectPublication M A P fuel grant skip store

theorem select_exact {store : Store V} (residual : ClosedSelection M A P store)
    (fuel : Nat) (grant : Publication V → Bool) (skip : Nat) :
    residual.select fuel grant skip = selectPublication M A P fuel grant skip store := by
  unfold select
  split
  · rename_i ready
    obtain ⟨debit, rfl⟩ := ready
    obtain ⟨fk, found⟩ := residual.hit
    let start : Config F T V B := .run 1 store
    let halted : Config F T V B := .succeed 1 store .fire residual.matchState fk
    have stop : (core M A P true).step halted = none := rfl
    have earlier : ((core M A P true).runSlice residual.debit start).1 = halted := found
    have stable : (FiringCursor.ordinary M A P fuel start).1 = halted := by
      have sum : fuel = residual.debit + (fuel - residual.debit) := by omega
      change ((core M A P true).runSlice fuel start).1 = halted
      rw [sum, MachineCore.runSlice_add (core M A P true) residual.debit (fuel - residual.debit) start]
      dsimp only
      rw [earlier, MachineCore.runSlice_of_final (core M A P true) halted stop]
    unfold selectPublication selectPublicationBy
    change _ = (FiringSchedule.follow (FiringCursor.ordinary M A P) fuel grant [.publish] start).effects.head?
    rw [FiringSchedule.follow, stable]
    cases granted : grant (event store residual.matchState) <;>
      simp [halted, granted, FiringSchedule.follow]
  · rfl

end ClosedSelection

namespace PublicationSelector

/-- Select with the one-value residual when it is available. A failed
preparation cannot affect the ordinary or compiled fallback. -/
def closing [DecidableEq F] [DecidableEq T] [DecidableEq B]
    (known : AskKey F T B → Bool) (probe : Nat) : PublicationSelector M P where
  select A fuel grant skip store :=
    let plan := EnteredAsks.compile M A known P store
    match ClosedSelection.prepare (P := P) plan probe store with
    | some closed => closed.select fuel grant skip
    | none => (specialized M P known).select A fuel grant skip store
  exact A fuel grant skip store := by
    dsimp only
    split
    · exact ClosedSelection.select_exact _ _ _ _
    · exact (specialized M P known).exact A fuel grant skip store

end PublicationSelector

end Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSequence
