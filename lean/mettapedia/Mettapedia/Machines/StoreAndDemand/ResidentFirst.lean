module

public import Mettapedia.Machines.RevisionedQueryFacts
public import Mettapedia.Machines.StoreAndDemand.FirstContinuation
import all Batteries.Data.Except

/-!
# A resident program plan does not retain its answers

Retain an ordered selection of rule recipes, not the result of running them.
A separate program observation may install a plan. The first-answer observer
can borrow an exact live plan, binding the present facts only at execution.
An absent entry and a program that completes without answers are different.

The stamp and key name the source program and admission class (including
owner, root and relevant syntax). This model does not infer a native stamp
from an address, prove a native capture atomic, or erase work already paid by
a strict or metered caller.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.StoreAndDemand.ResidentFirst

open RevisionedQueryFacts
open FirstContinuation (Signal Visit visitWord)

variable {Stamp Key Facts Answer Event Reason : Type}

abbrev Recipe (Facts Answer Event Reason : Type) := Facts → List (Signal Answer Event Reason)

abbrev Source (Stamp Key Facts Answer Event Reason : Type) :=
  Stamp → List (Key × Recipe Facts Answer Event Reason)

variable [DecidableEq Stamp] [DecidableEq Key]

def select (program : Source Stamp Key Facts Answer Event Reason) (stamp : Stamp) (key : Key) :
    List (Recipe Facts Answer Event Reason) :=
  (program stamp).filterMap fun entry => if entry.1 = key then some entry.2 else none

/-- Reference scan at the reached facts, in the source declaration order. -/
def scan (program : Source Stamp Key Facts Answer Event Reason) (stamp : Stamp) (key : Key)
    (facts : Facts) : List (Signal Answer Event Reason) :=
  (program stamp).flatMap fun entry => if entry.1 = key then entry.2 facts else []

omit [DecidableEq Stamp] in
theorem selected_scan (program : Source Stamp Key Facts Answer Event Reason) (stamp : Stamp)
    (key : Key) (facts : Facts) : (select program stamp key).flatMap (· facts) =
      scan program stamp key facts := by
  unfold select scan
  induction program stamp with
  | nil => rfl
  | cons entry rest ih =>
    by_cases same : entry.1 = key <;> simp [same, ih]

abbrev Plans (Stamp Key Facts Answer Event Reason : Type) :=
  Cache Stamp Key (Recipe Facts Answer Event Reason)

def borrow (plans : Plans Stamp Key Facts Answer Event Reason) (stamp : Stamp) (key : Key)
    (facts : Facts) : Option (Visit Answer Event Reason) :=
  (lookup stamp key plans).map fun plan => visitWord (plan.flatMap (· facts))

theorem borrow_exact (program : Source Stamp Key Facts Answer Event Reason)
    (plans : Plans Stamp Key Facts Answer Event Reason) (valid : Valid (select program) plans)
    (stamp : Stamp) (key : Key) (facts : Facts) {seen : Visit Answer Event Reason}
    (borrowed : borrow plans stamp key facts = some seen) :
    seen = visitWord (scan program stamp key facts) := by
  cases found : lookup stamp key plans with
  | none => simp [borrow, found] at borrowed
  | some plan =>
    have same := lookup_sound (select program) plans valid stamp key found
    rw [borrow, found, Option.map_some, Option.some.injEq, same, selected_scan] at borrowed
    exact borrowed.symm

inductive Action (Stamp Key Facts : Type) where
  | prepare (stamp : Stamp) (key : Key)
  | retire (stamp : Stamp) (key : Key)
  | first (stamp : Stamp) (key : Key) (facts : Facts)

def Action.changesPlans : Action Stamp Key Facts → Bool
  | .prepare .. | .retire .. => true
  | .first .. => false

def dropPlan (plans : Plans Stamp Key Facts Answer Event Reason) (stamp : Stamp) (key : Key) :
    Plans Stamp Key Facts Answer Event Reason :=
  plans.filter fun entry => !(decide (entry.stamp = stamp ∧ entry.key = key))

theorem drop_plan_valid (program : Source Stamp Key Facts Answer Event Reason)
    (plans : Plans Stamp Key Facts Answer Event Reason) (valid : Valid (select program) plans)
    (stamp : Stamp) (key : Key) : Valid (select program) (dropPlan plans stamp key) := by
  intro entry member
  exact valid entry (List.mem_of_mem_filter member)

structure Reached (Stamp Key Facts Answer Event Reason : Type) where
  stamp : Stamp
  key : Key
  facts : Facts
  observed : Option (Visit Answer Event Reason)

structure Run (Stamp Key Facts Answer Event Reason : Type) where
  plans : Plans Stamp Key Facts Answer Event Reason
  builds : Nat
  reads : List (Reached Stamp Key Facts Answer Event Reason)

def run (program : Source Stamp Key Facts Answer Event Reason) (capacity : Nat) :
    List (Action Stamp Key Facts) → Plans Stamp Key Facts Answer Event Reason →
    Run Stamp Key Facts Answer Event Reason
  | [], plans => ⟨plans, 0, []⟩
  | .prepare stamp key :: later, plans =>
    let built := boundedRequest capacity (select program) ⟨stamp, key⟩ plans
    let tail := run program capacity later built.cache
    {tail with builds := built.computations + tail.builds}
  | .retire stamp key :: later, plans =>
    run program capacity later (dropPlan plans stamp key)
  | .first stamp key facts :: later, plans =>
    let seen := borrow plans stamp key facts
    let tail := run program capacity later plans
    {tail with reads := ⟨stamp, key, facts, seen⟩ :: tail.reads}

/-- Inserting resident-only requests anywhere cannot build, evict, or repair
a program slot, even when the bank is full. Explicit retirements stay in the
history, including any requested by physical capacity accounting. Hit counters
and refreshed fact projections are outside this publication observation. -/
theorem erase_first_preserves_publication
    (program : Source Stamp Key Facts Answer Event Reason) (capacity : Nat)
    (actions : List (Action Stamp Key Facts)) (plans : Plans Stamp Key Facts Answer Event Reason) :
    ((run program capacity actions plans).plans, (run program capacity actions plans).builds) =
      ((run program capacity (actions.filter Action.changesPlans) plans).plans,
       (run program capacity (actions.filter Action.changesPlans) plans).builds) := by
  induction actions generalizing plans with
  | nil => rfl
  | cons action rest ih =>
    cases action with
    | first stamp key facts => simpa [run, Action.changesPlans] using ih plans
    | retire stamp key =>
      have filtered : (Action.retire stamp key :: rest).filter Action.changesPlans =
          Action.retire stamp key :: rest.filter Action.changesPlans := by
        simp [List.filter_cons, Action.changesPlans]
      rw [filtered]
      exact ih (dropPlan plans stamp key)
    | prepare stamp key =>
      have filtered : (Action.prepare stamp key :: rest).filter Action.changesPlans =
          Action.prepare stamp key :: rest.filter Action.changesPlans := by
        simp [List.filter_cons, Action.changesPlans]
      rw [filtered]
      let prepared := boundedRequest capacity (select program) ⟨stamp, key⟩ plans
      have tail := ih prepared.cache
      have h := congrArg (fun (result : Plans Stamp Key Facts Answer Event Reason × Nat) =>
        (result.1, prepared.computations + result.2)) tail
      simpa [run, Action.changesPlans, prepared] using h

theorem run_reads_exact
    (program : Source Stamp Key Facts Answer Event Reason) (capacity : Nat)
    (actions : List (Action Stamp Key Facts)) (plans : Plans Stamp Key Facts Answer Event Reason)
    (valid : Valid (select program) plans)
    {reached : Reached Stamp Key Facts Answer Event Reason}
    (member : reached ∈ (run program capacity actions plans).reads)
    {seen : Visit Answer Event Reason} (borrowed : reached.observed = some seen) :
    seen = visitWord (scan program reached.stamp reached.key reached.facts) := by
  induction actions generalizing plans with
  | nil => simp [run] at member
  | cons action rest ih =>
    cases action with
    | prepare stamp key =>
      have exact := bounded_request_exact capacity (select program) ⟨stamp, key⟩ plans valid
      exact ih _ exact.2.1 (by simpa [run] using member)
    | retire stamp key =>
      exact ih _ (drop_plan_valid program plans valid stamp key) (by simpa [run] using member)
    | first stamp key facts =>
      simp only [run, List.mem_cons] at member
      rcases member with rfl | other
      · exact borrow_exact program plans valid stamp key facts borrowed
      · exact ih plans valid other

namespace Controls

def source : Source Nat Nat Nat Nat Unit Unit
  | 0 => [(7, fun n => [.offer (n + 1)]), (7, fun _ => [.offer 90])]
  | _ => [(7, fun n => [.offer (n + 10)])]

def decisions (result : Run Nat Nat Nat Nat Unit Unit) : List (Option (Except Unit Nat)) :=
  result.reads.map fun reached => reached.observed.bind (·.decision)

theorem two_observers_share_code_but_not_answers :
    let test := run source 1 [.first 0 7 11, .prepare 0 7, .first 0 7 11,
      .first 0 7 20, .first 1 7 20, .prepare 1 7, .first 1 7 20] []
    test.builds = 2 ∧ decisions test = [none, some (.ok 12), some (.ok 21), none, some (.ok 30)] := by
  decide

theorem retained_answer_is_not_a_live_recipe :
    (visitWord (scan source 0 7 11)).decision ≠
      (visitWord (scan source 0 7 20)).decision := by decide

theorem no_first_repairs_a_retired_plan :
    let test := run source 1 [.prepare 0 7, .retire 0 7, .first 0 7 20,
      .first 0 7 30, .prepare 0 7, .first 0 7 30] []
    test.builds = 2 ∧ decisions test = [none, none, some (.ok 31)] := by decide

def silent : Source Nat Nat Unit Nat Unit Unit := fun _ => [(7, fun _ => [])]

theorem miss_differs_from_an_empty_admitted_program :
    let test := run silent 1 [.first 0 7 (), .prepare 0 7, .first 0 7 ()] []
    test.reads.map (·.observed.isSome) = [false, true] := by decide

end Controls
end Mettapedia.Machines.StoreAndDemand.ResidentFirst
