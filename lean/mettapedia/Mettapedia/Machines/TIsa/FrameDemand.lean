module

public import Mettapedia.Machines.TIsa.ResidentExecution
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exact demand on immutable words

Consider the successful frame reads in any chosen set of slots.
Their count in ordinary execution is precisely the sum of the
corresponding counters in an execution with a register bank.
Consequently the benefit of retaining an individual slot can
be obtained on the ordinary program, independently of placement.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FrameRegisters

open SourceSyntax WordExecution MemoryCost Finset

variable {P : Type} {L : Layout P} {bank : P → Word}

def accesses (keys : Finset Slot) : CostModel := fun _ op =>
  match op with
  | .loadFrame _ _ k => if k ∈ keys then 1 else 0
  | _ => 0

def summary (keys : Finset Slot) (x : Resident L bank) : Counted :=
  (x.core, ∑ k ∈ keys, x.calls k)

theorem tally_sum (keys : Finset Slot) (x : Resident L bank) (i : Instr) :
    (∑ k ∈ keys, tally x.calls i k) = (∑ k ∈ keys, x.calls k) + accesses keys x.core i := by
  cases i
  case loadFrame ty dst k =>
    have inc : tally x.calls (.loadFrame ty dst k) =
        fun j => x.calls j + if j = k then 1 else 0 := by
      funext j
      by_cases eq : j = k <;> simp [eq, tally, Function.update]
    rw [inc, sum_add_distrib]
    simp [accesses]
  all_goals simp only [tally, accesses, Nat.add_zero]

theorem counted_eq (keys : Finset Slot) (x : Resident L bank) (stmt : Stmt) :
    (executeFrom x stmt).map (summary keys) = counted (accesses keys) (summary keys x) stmt := by
  have morph : Structured.Morphism (view L bank) countedView (summary keys) :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  refine (Structured.execute_map morph step (countedStep (accesses keys)) id rfl ?_
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) stmt x).symm
  intro i
  refine ⟨i, rfl, fun y => ?_⟩
  unfold step countedStep
  simp only [summary, ← issue_eq y i]
  split <;> rename_i result <;> simp only [result, Except.map, summary, tally_sum]

def demand (keys : Finset Slot) (s : State) (code : Stmt) :=
  (counted (accesses keys) (s, 0) code).after.2

theorem actual (keys : Finset Slot) (s : State) (code : Stmt) (hit : Holds L s bank) :
    let x : Resident L bank := ⟨s, fun _ => 0, hit⟩
    (∑ k ∈ keys, (executeFrom x code).after.calls k) = demand keys s code := by
  let x : Resident L bank := ⟨s, fun _ => 0, hit⟩
  have same : summary keys x = (s, 0) := by simp [summary, x]
  have result := counted_eq keys x code
  rw [same] at result
  change (∑ k ∈ keys, (executeFrom x code).after.calls k) = _
  rw [demand, ← result]
  cases executeFrom x code <;> rfl

def calls (s : State) (code : Stmt) (k : Slot) := demand {k} s code

theorem by_slot (keys : Finset Slot) (s : State) (code : Stmt) :
    (∑ k ∈ keys, calls s code k) = demand keys s code := by
  let noneKept : Layout Slot := ⟨fun _ => none, rfl⟩
  have initial : Holds noneKept s (fun _ => 0) := by intro i p h; cases h
  rw [← actual keys s code initial]
  apply sum_congr rfl
  intro k _
  rw [calls, ← actual {k} s code initial, sum_singleton]

end Mettapedia.Machines.TIsa.FrameRegisters
