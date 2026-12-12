module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringCursor
public import Mettapedia.GSLT.Contracts.OccurrenceObservers

/-!
# The same sequence of publications after specialization

Finding a firing is a read-only operation. Only the scheduler can pass it or publish its
prepared changes. This driver accepts a sequence of those decisions and records one event
per publication, never one per administrative transition. It retains unanswered and unauthorized
decisions at their boundaries, and reports exhaustion for an unfunded publication.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (RuleWithCondition)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand Result observe)

variable {F T V B : Type}

inductive Select where
  | pass
  | publish
  deriving DecidableEq, Repr

/-- The effect at a successful firing, with the ordered takes and makes intact. -/
structure Publication (V : Type) where
  before : Store V
  taken : List Nat
  made : List V
  after : Store V
  deriving DecidableEq

def event (store : Store V) (m : PointedMatch V B) : Publication V :=
  ⟨store, m.base.taken, m.base.made, publish store m.base⟩

def publicationDebit (m : PointedMatch V B) : Nat := m.base.taken.length + m.base.made.length + 3

structure Packet (F T V B : Type) where
  effects : List (Publication V)
  rest : Config F T V B
  todo : List Select
  used : Nat

/-- A terminal demand can be answered only after an actual quiescence check. Neither an
exhausted firing allowance nor a paused search is a completed absence observation. -/
def Packet.report? (result : Packet F T V B) {Answer : Type} (view : Publication V → List Answer)
    (demand : Demand) : Option (Result Answer demand) :=
  match result.rest.outcome? with
  | some (.quiescent _) => some (observe demand (result.effects.map view))
  | _ => none

/-- Commands are consumed at found firings, not at internal transitions. A short poll leaves
the command pending. After an authorized, funded publication, search restarts at its result.
A publication request with zero firing allowance halts exhausted without publishing. -/
def follow (seek : FiringCursor.Poll F T V B) (seekFuel : Nat) (canPublish : Publication V → Bool) :
    List Select → Config F T V B → Packet F T V B
  | [], state => ⟨[], state, [], 0⟩
  | command :: remaining, state =>
    let atPoll := seek seekFuel state
    match atPoll.1 with
    | .succeed a s .fire m fk =>
      match command, a with
      | .pass, a =>
        let next := follow seek seekFuel canPublish remaining (.fail a s fk)
        { next with used := atPoll.2 + 1 + next.used }
      | .publish, 0 => ⟨[], .halt (.exhausted s), remaining, atPoll.2 + 1⟩
      | .publish, a + 1 =>
        let published := event s m
        if canPublish published then
          let next := follow seek seekFuel canPublish remaining (.run a published.after)
          { next with effects := published :: next.effects, used := atPoll.2 + publicationDebit m + next.used }
        else ⟨[], atPoll.1, command :: remaining, atPoll.2⟩
    | _ => ⟨[], atPoll.1, command :: remaining, atPoll.2⟩

variable [DecidableEq V] (M : Matcher T V B) (A : Answers F T V B)
  (P : List (RuleWithCondition F T))

theorem publication_exact (a : Nat) (s : Store V) (m : PointedMatch V B) (fk : Failure F T V B) :
    (core M A P).runSlice (publicationDebit m) (.succeed (a + 1) s .fire m fk) =
      (.run a (event s m).after, publicationDebit m) := by
  let source := core M A P
  have making : ∀ (ws : List V) (s : Store V), source.runSlice (ws.length + 1) (.making a s ws) =
      (.run a (s.makeAll ws), ws.length + 1) := by
    intro ws
    induction ws with
    | nil => intro s; rfl
    | cons w ws ih =>
      intro s
      exact congrArg (fun result : Config F T V B × Nat => (result.1, result.2 + 1)) (ih (s.add w))
  have taking : ∀ (ts : List Nat) (ws : List V) (s : Store V),
      source.runSlice (ts.length + ws.length + 2) (.taking a s ts ws) =
        (.run a ((s.takeAll ts).makeAll ws), ts.length + ws.length + 2) := by
    intro ts
    induction ts with
    | nil =>
      intro ws s
      simp only [List.length_nil, Nat.zero_add]
      exact congrArg (fun result : Config F T V B × Nat => (result.1, result.2 + 1)) (making ws s)
    | cons i is ih =>
      intro ws s
      simp only [List.length_cons, Nat.succ_add]
      exact congrArg (fun result : Config F T V B × Nat => (result.1, result.2 + 1)) (ih ws (s.remove i))
  exact congrArg (fun result : Config F T V B × Nat => (result.1, result.2 + 1)) (taking _ _ s)

theorem poll_reaches (fuel : Nat) (state : Config F T V B) :
    Relation.ReflTransGen (Move M A P) state (FiringCursor.ordinary M A P fuel state).1 :=
  Relation.ReflTransGen.mono
    (fun _ _ edge => Move.step (FiringFrontier.source_of_step M A P edge)) _ _
    ((core M A P true).runSlice_steps fuel state)

theorem publication_reaches (a : Nat) (s : Store V) (m : PointedMatch V B) (fk : Failure F T V B) :
    Relation.ReflTransGen (Move M A P) (.succeed (a + 1) s .fire m fk) (.run a (event s m).after) := by
  have reached := (core M A P).runSlice_steps (publicationDebit m) (.succeed (a + 1) s .fire m fk)
  rw [publication_exact M A P a s m fk] at reached
  exact Relation.ReflTransGen.mono (fun _ _ edge => Move.step edge) _ _ reached

theorem follow_reaches (fuel : Nat) (canPublish : Publication V → Bool) (choices : List Select)
    (state : Config F T V B) :
    Relation.ReflTransGen (Move M A P) state (follow (FiringCursor.ordinary M A P) fuel canPublish choices state).rest := by
  induction choices generalizing state with
  | nil => exact .refl
  | cons command remaining ih =>
    have reachable := poll_reaches M A P fuel state
    cases polled : (FiringCursor.ordinary M A P fuel state).1 with
    | succeed a s sk m fk =>
      rw [polled] at reachable
      cases sk with
      | goals => simpa only [follow, polled] using reachable
      | fire =>
        cases command with
        | pass =>
          simpa only [follow, polled] using (reachable.tail Move.pass).trans (ih (.fail a s fk))
        | publish =>
          cases a with
          | zero =>
            simpa only [follow, polled] using reachable.tail (Move.step (c' := .halt (.exhausted s)) rfl)
          | succ a =>
            by_cases auth : canPublish (event s m) = true
            · simpa only [follow, polled, auth, if_true] using
                (reachable.trans (publication_reaches M A P a s m fk)).trans (ih (.run a (event s m).after))
            · simpa only [follow, polled, auth, Bool.false_eq_true, if_false] using reachable
    | run | rules | solve | scan | ask | fail | taking | making | halt =>
      rw [polled] at reachable
      simpa only [follow, polled] using reachable

theorem follows_exact [DecidableEq F] [DecidableEq T] [DecidableEq B] (plan : SpecializedAsks M A)
    (fuel : Nat) (canPublish : Publication V → Bool) (choices : List Select) (state : Config F T V B) :
    follow (FiringCursor.compiled M A P plan) fuel canPublish choices state =
      follow (FiringCursor.ordinary M A P) fuel canPublish choices state := by
  rw [FiringCursor.compiled_eq]

omit [DecidableEq V] in
/-- No amount of information from the poll can create a publication absent permission. -/
theorem published_authorized (seek : FiringCursor.Poll F T V B) (fuel : Nat)
    (canPublish : Publication V → Bool) (choices : List Select) (state : Config F T V B)
    (written : Publication V) (member : written ∈ (follow seek fuel canPublish choices state).effects) :
    canPublish written = true := by
  induction choices generalizing state with
  | nil => cases member
  | cons cmd tail ih =>
    cases probe : (seek fuel state).1 with
    | succeed a s sk m fk =>
      cases sk with
      | goals => simp [follow, probe] at member
      | fire =>
        cases cmd with
        | pass => exact ih (.fail a s fk) (by simpa only [follow, probe] using member)
        | publish =>
          cases a with
          | zero => simp [follow, probe] at member
          | succ a =>
            cases permitted : canPublish (event s m) with
            | false => simp [follow, probe, permitted] at member
            | true =>
              simp only [follow, probe, permitted, if_true, List.mem_cons] at member
              rcases member with rfl | later
              · exact permitted
              · exact ih (.run a (event s m).after) later
    | run | rules | solve | scan | ask | fail | taking | making | halt => simp [follow, probe] at member

/-- The trace uses one batch per actual publication, including silent batches for a view
that hides a publication. In particular it preserves order, duplicate occurrences and time
at every semantic publication budget, not merely the set of final answers. -/
theorem reports_exact [DecidableEq F] [DecidableEq T] [DecidableEq B] (plan : SpecializedAsks M A)
    {Answer : Type} (view : Publication V → List Answer) (demand : Demand)
    (fuel : Nat) (canPublish : Publication V → Bool) (choices : List Select) (state : Config F T V B) :
    (follow (FiringCursor.compiled M A P plan) fuel canPublish choices state).report? view demand =
      (follow (FiringCursor.ordinary M A P) fuel canPublish choices state).report? view demand := by
  rw [follows_exact M A P plan]

omit [DecidableEq V] in
/-- A successful lookup is not permission to fire. The exact pending command and firing are
retained when a separate publication guard refuses. -/
theorem denied_retains_pending (seek : FiringCursor.Poll F T V B) (fuel : Nat)
    (canPublish : Publication V → Bool) (choices : List Select) (state : Config F T V B)
    (a : Nat) (s : Store V) (m : PointedMatch V B) (fk : Failure F T V B)
    (polled : (seek fuel state).1 = .succeed (a + 1) s .fire m fk) (denied : canPublish (event s m) = false) :
    follow seek fuel canPublish (.publish :: choices) state =
      ⟨[], .succeed (a + 1) s .fire m fk, .publish :: choices, (seek fuel state).2⟩ := by
  simp only [follow, polled, denied, Bool.false_eq_true, if_false]

end Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule
