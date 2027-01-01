module

public import Mettapedia.GSLT.Core.DemandExecution

/-!
# Trying another order on a read-only proof question

A proof question asks whether a derivation exists. A comparison that
returns a term, a count of derivations and a request for the first
substitution have different observations.

The search here has arbitrary controller memory. Only complete
derivations emit. The first run may use the order of the rules, even
if that order is unfair. On a cutoff the second run starts at the
original frontier. Both runs must use the same premises. Exhaustion
means closure of the complete frontier, including saved alternatives.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ProofSearchRetry

open Mettapedia.GSLT.Core
open BranchingTemporal
open InferenceControl (Controller)
open DemandExecution (atLeast satisfied closed)

variable {Node Evidence A B : Type*}

def HasProof (s : BranchingSystem Node Evidence) (roots : List Node) :=
  ∃ e, EventValid s roots e

def attempt (s : BranchingSystem Node Evidence) (c : Controller Node Evidence A)
    (roots : List Node) (fuel : Nat) :=
  DemandExecution.run s c (atLeast 1) fuel (InferenceControl.Snapshot.initial c roots)

def observe (w : InferenceControl.Snapshot Node Evidence A) : Option Bool :=
  if satisfied (atLeast 1) w then some true else if closed w then some false else none

variable {s : BranchingSystem Node Evidence} {roots : List Node}
    {c : Controller Node Evidence A} {d : Controller Node Evidence B} {i j : Nat}

theorem seen (answer : satisfied (atLeast 1) (attempt s c roots i) = true) :
    HasProof s roots := by
  have sound := DemandExecution.run_sound s c (atLeast 1) i
    (state := InferenceControl.Snapshot.initial c roots) (initial_sound s roots)
  change (attempt s c roots i).search.Sound s roots at sound
  have one : 1 ≤ (attempt s c roots i).search.events.length := by
    simpa [satisfied, DemandExecution.answers] using answer
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos one)
  exact ⟨e, sound.2 e he⟩

private theorem not_generated {n : Node} (h : Generated s roots n) (empty : roots = []) :
    False := by
  induction h with
  | root mem => simp [empty] at mem
  | successor _ _ ih => exact ih

/-- A completed run which had a proof to find must have emitted one.
This needs neither a finite search tree nor fairness of the controller. -/
theorem exhausted (done : closed (attempt s c roots i) = true) (h : HasProof s roots) :
    satisfied (atLeast 1) (attempt s c roots i) = true := by
  obtain ⟨⟨n, a⟩, gen, emit⟩ := h
  obtain ⟨k, _, eq⟩ := DemandExecution.run_prefix s c (atLeast 1) i
    (InferenceControl.Snapshot.initial c roots)
  change attempt s c roots i = _ at eq
  have split := InferenceControl.Snapshot.generated_emitted_or_reachable s c
    (InferenceControl.Snapshot.initial c roots) k (node := n) (answer := a) gen emit
  rw [← eq] at split
  rcases split with mem | later
  · have one := List.length_pos_of_mem mem
    simp only [satisfied, DemandExecution.atLeast_iff, DemandExecution.answers, List.length_map]
    exact one
  · exact (not_generated later (List.isEmpty_iff.mp done)).elim

theorem decision {b : Bool} (got : observe (attempt s c roots i) = some b) :
    HasProof s roots ↔ b = true := by
  unfold observe at got
  split at got
  · next h => cases got; exact iff_of_true (seen h) rfl
  · next silent =>
      split at got
      · next done => cases got; exact iff_of_false (fun h => silent (exhausted done h)) (by decide)
      · contradiction

/-- The order and amount of work may change which questions get an
answer. They cannot change one conclusive answer into the other. -/
theorem agreement {a b : Bool} (first : observe (attempt s c roots i) = some a)
    (second : observe (attempt s d roots j) = some b) : a = b :=
  Bool.eq_iff_iff.mpr ((decision first).symm.trans (decision second))

def retry (s : BranchingSystem Node Evidence) (c : Controller Node Evidence A)
    (d : Controller Node Evidence B) (roots : List Node) (i j : Nat) :=
  (observe (attempt s c roots i)).orElse fun _ => observe (attempt s d roots j)

theorem preserves_right {b : Bool} (right : observe (attempt s d roots j) = some b) :
    retry s c d roots i j = some b := by
  unfold retry
  cases left : observe (attempt s c roots i) with
  | none => exact right
  | some a => rw [agreement left right]; rfl

theorem retry_iff {b : Bool} :
    retry s c d roots i j = some b ↔
      observe (attempt s c roots i) = some b ∨ observe (attempt s d roots j) = some b := by
  constructor
  · unfold retry
    cases observe (attempt s c roots i) with
    | none => exact Or.inr
    | some a => exact Or.inl
  · rintro (left | right)
    · rw [retry, left]; rfl
    · exact preserves_right right

theorem fair_recovers (fair : InferenceControl.Snapshot.FairFrom s d roots) :
    HasProof s roots ↔ ∃ j, ∀ i, retry s c d roots i j = some true := by
  constructor
  · rintro ⟨e, valid⟩
    obtain ⟨fuel, enough⟩ :=
      DemandExecution.fair_atLeast_liveness s d roots fair 1 [e] (by simp) (by simp)
        (by simpa using valid)
    refine ⟨fuel, fun _ => preserves_right ?_⟩
    rw [observe, attempt, ite_eq_left enough]
  · rintro ⟨_, h⟩
    rcases retry_iff.mp (h 0) with a | b
    · exact (decision a).mpr rfl
    · exact (decision b).mpr rfl

namespace Examples

open InferenceControl

/-- An immediate subgoal and n other possible goals. The first
subgoal takes one expansion to expose an answer. -/
inductive Goal where
  | start | useful | witness | distraction
  deriving DecidableEq

def family (n : Nat) : BranchingSystem Goal Nat where
  emit
    | .witness => some 1
    | _ => none
  successors
    | .start => .useful :: List.replicate n .distraction
    | .useful => [.witness]
    | _ => []

abbrev direct : Controller Goal Nat Unit := .fixed Scheduler.depthFirst
abbrev rotate : Controller Goal Nat Unit := .fixed Scheduler.breadthFirst

theorem direct_three (n : Nat) :
    observe (attempt (family n) direct [.start] 3) = some true := by
  rfl

private def pending (n : Nat) :=
  InferenceControl.Snapshot.initial rotate
    (List.replicate n .distraction ++ [.witness])

private theorem consume (n k t : Nat) :
    DemandExecution.run (family n) rotate (atLeast 1) k (pending (k+t)) = pending t := by
  induction k with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.succ_add]
    change DemandExecution.run (family n) rotate (atLeast 1) k
      (InferenceControl.Snapshot.initial rotate
        ((List.replicate (k+t) .distraction ++ [.witness]) ++ [])) = _
    rw [List.append_nil]
    exact ih

theorem rotated_pending (n k : Nat) (le : k ≤ n) :
    observe (attempt (family n) rotate [.start] (k+2)) = none := by
  have splitting : attempt (family n) rotate [.start] (k+2) =
      DemandExecution.run (family n) rotate (atLeast 1) k (pending n) := by rfl
  rw [splitting]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [consume]
  cases t <;> rfl

theorem rotated_answer (n : Nat) :
    observe (attempt (family n) rotate [.start] (n+3)) = some true := by
  change observe (DemandExecution.run (family n) rotate (atLeast 1) (n+1) (pending n)) = _
  rw [DemandExecution.run_add, show
    DemandExecution.run (family n) rotate (atLeast 1) n (pending n) = pending 0 from
    consume n n 0]
  rfl

theorem closed_negative :
    observe (attempt (family 0) rotate [.distraction] 1) = some false := by rfl

/-- Even an arbitrary increase in the first allowance need not
replace a second strategy. -/
theorem first_never_answers (i : Nat) :
    observe (attempt Starvation.system (Controller.fixed Scheduler.depthFirst)
      Starvation.roots i) = none := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem alternate_answers (i : Nat) :
    retry Starvation.system (Controller.fixed Scheduler.depthFirst)
      (Controller.fixed Scheduler.breadthFirst) Starvation.roots i 2 = some true := by
  apply preserves_right
  rfl

/-- Agreement about existence does not survive changing the question
to ask for a particular first value. -/
def values : BranchingSystem Nat Nat where
  emit n := some (n+1)
  successors _ := []

theorem first_value_changes :
    DemandExecution.answers
      (attempt values (Controller.fixed Scheduler.depthFirst) [1,2] 1) = [2] ∧
    DemandExecution.answers
      (attempt values (Controller.fixed Scheduler.reverseBreadthFirst) [1,2] 1) = [3] := by
  decide

end Examples

end Mettapedia.Machines.ProofSearchRetry
