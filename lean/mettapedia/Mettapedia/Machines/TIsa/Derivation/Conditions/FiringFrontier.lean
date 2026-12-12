module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.StaticAsk

/-!
# The ordered firing frontier of a paused search

The search step of the shared machine stops before any firing decision. While it is searching,
the store is unchanged and the pending matches are an invariant as an ordered list, not merely
as a set. Passing a firing consumes exactly its head. This lets an enumerator and a publisher
use the very same continuation without treating a failed probe as a completed search.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (RuleWithCondition)

variable {F T V B : Type} [DecidableEq V] (M : Matcher T V B) (A : Answers F T V B)
  (P : List (RuleWithCondition F T))

namespace FiringFrontier

/-- Search, including quiescence, on one untouched store. -/
def AtStore (allowance : Nat) (store : Store V) (c : Config F T V B) : Prop :=
  c.searching = some (allowance, store) ∨ c = .halt (.quiescent store)

/-- A stopped search has either found a firing or established that there are none left. -/
inductive Boundary (allowance : Nat) (store : Store V) : Config F T V B → Prop
  | found (m : PointedMatch V B) (fk : Failure F T V B) : Boundary allowance store (.succeed allowance store .fire m fk)
  | drained : Boundary allowance store (.halt (.quiescent store))

theorem step_sound {a : Nat} {s : Store V} {before after : Config F T V B}
    (atStore : AtStore a s before) (moves : stepToFiring M A P before = some after) :
    AtStore a s after ∧ after.pending M A P = before.pending M A P := by
  rcases atStore with searching | rfl
  · cases before with
    | run a' s' =>
      cases searching
      cases moves
      exact ⟨Or.inl rfl, by simp [Config.pending, Failure.all]⟩
    | rules a' s' rs fk =>
      cases searching
      cases rs with
      | nil =>
        cases moves
        exact ⟨Or.inl rfl, by simp [Config.pending, firings]⟩
      | cons rule rest =>
        cases moves
        exact ⟨Or.inl rfl, (pending_rules_cons M A P a s rule rest fk).symm⟩
    | solve a' s' gs m sk fk =>
      cases searching
      cases gs with
      | nil =>
        cases moves
        exact ⟨Or.inl rfl, by simp [Config.pending, solve]⟩
      | cons g gs =>
        cases g with
        | premise role pattern =>
          cases moves
          exact ⟨Or.inl rfl, (pending_premise M A P a s role pattern gs m sk fk).symm⟩
        | condition c =>
          cases moves
          exact ⟨Or.inl rfl, (pending_condition M A P a s c gs m sk fk).symm⟩
        | determinate d =>
          cases applied : d.apply M s m.base <;>
            simp only [stepToFiring, step, applied, Option.some.injEq] at moves <;>
            subst after <;> exact ⟨Or.inl rfl, by simp [Config.pending, solve, applied]⟩
    | scan a' s' role pattern next cands m fk =>
      cases searching
      cases cands with
      | nil =>
        cases moves
        exact ⟨Or.inl rfl, by simp [Config.pending]⟩
      | cons x xs =>
        cases hit : attempt M role pattern m.base x <;>
          simp only [stepToFiring, step, hit, Option.some.injEq] at moves <;>
          subst after <;>
          exact ⟨Or.inl rfl, by simp [Config.pending, Failure.all, hit, List.append_assoc]⟩
    | ask a' s' c next cands m fk =>
      cases searching
      cases cands with
      | nil =>
        cases moves
        exact ⟨Or.inl rfl, by simp [Config.pending]⟩
      | cons point rest =>
        cases hit : answer M A c m point <;>
          simp only [stepToFiring, step, hit, Option.some.injEq] at moves <;>
          subst after <;>
          exact ⟨Or.inl rfl, by simp [Config.pending, Failure.all, hit, List.append_assoc]⟩
    | succeed a' s' sk m fk =>
      cases searching
      cases sk with
      | goals gs next =>
        cases moves
        exact ⟨Or.inl rfl, by simp [Config.pending, Success.all]⟩
      | fire => cases moves
    | fail a' s' fk =>
      cases searching
      cases fk with
      | quiescent =>
        cases moves
        exact ⟨Or.inr rfl, rfl⟩
      | scan | ask | rules =>
        cases moves
        exact ⟨Or.inl rfl, by simp [Config.pending, Failure.all]⟩
    | taking | making | halt => cases searching
  · cases moves

theorem slice_sound {a : Nat} {s : Store V} (steps : Nat) (before : Config F T V B)
    (live : AtStore a s before) :
    let reached := ((core M A P true).runSlice steps before).1
    AtStore a s reached ∧ reached.pending M A P = before.pending M A P := by
  induction steps generalizing before with
  | zero => exact ⟨live, rfl⟩
  | succ steps ih =>
    cases advanced : (core M A P true).step before with
    | none =>
      simpa only [MachineCore.runSlice, advanced] using
        (show AtStore a s before ∧ before.pending M A P = before.pending M A P from ⟨live, rfl⟩)
    | some next =>
      have ⟨stays, same⟩ := step_sound M A P live advanced
      have ⟨kept, more⟩ := ih next stays
      simpa only [MachineCore.runSlice, advanced] using And.intro kept (more.trans same)

theorem passes_head (a : Nat) (s : Store V) (m : PointedMatch V B) (fk : Failure F T V B) :
    (Config.succeed a s .fire m fk).pending M A P = m :: (Config.fail a s fk).pending M A P := rfl

theorem source_of_step {before after : Config F T V B}
    (advanced : stepToFiring M A P before = some after) : step M A P before = some after := by
  cases before with
  | succeed a s sk m fk => cases sk <;> first | exact advanced | cases advanced
  | _ => exact advanced

theorem pause_boundary {a : Nat} {s : Store V} {c : Config F T V B}
    (live : AtStore a s c) (stopped : stepToFiring M A P c = none) : Boundary a s c := by
  rcases live with searching | rfl
  · cases c with
    | succeed a' s' sk m fk =>
      cases searching
      cases sk with
      | fire => exact .found m fk
      | goals => cases stopped
    | run => cases stopped
    | rules _ _ rs _ => cases rs <;> cases stopped
    | solve _ s gs m _ _ =>
      cases gs with
      | nil => cases stopped
      | cons g gs =>
        cases g with
        | premise | condition => cases stopped
        | determinate d => cases h : d.apply M s m.base <;> simp [stepToFiring, step, h] at stopped
    | scan _ _ role pattern _ cands m _ =>
      cases cands with
      | nil => cases stopped
      | cons x _ => cases h : attempt M role pattern m.base x <;> simp [stepToFiring, step, h] at stopped
    | ask _ _ c _ cands m _ =>
      cases cands with
      | nil => cases stopped
      | cons point _ => cases h : answer M A c m point <;> simp [stepToFiring, step, h] at stopped
    | fail _ _ fk => cases fk <;> cases stopped
    | taking | making | halt => cases searching
  · exact .drained

/-- The bounded search has a stopping point, obtained from the complete primitive run. A found
firing may stop this run earlier; the proof does not rely on an unverified fuel bound. -/
theorem seeks_pause (c : Config F T V B) :
    ∃ fuel, (core M A P true).step (((core M A P true).runSlice fuel c).1) = none := by
  let front := core M A P true
  have fromPath : ∀ {c endAt : Config F T V B}, Steps M A P c endAt → front.step endAt = none →
      ∃ fuel, front.step (front.runSlice fuel c).1 = none := by
    intro start endAt path
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun done => ⟨0, done⟩
    | @head first next advanced _ ih =>
      intro done
      cases nextProbe : front.step first with
      | none => exact ⟨0, nextProbe⟩
      | some reached =>
        have same := Option.some.inj ((source_of_step M A P nextProbe).symm.trans advanced)
        subst reached
        obtain ⟨n, stops⟩ := ih done
        exact ⟨n+1, by simpa only [MachineCore.runSlice, nextProbe] using stops⟩
  exact fromPath (complete_run M A P c) rfl

end FiringFrontier

end Mettapedia.Machines.TIsa.Derivation.Conditions
