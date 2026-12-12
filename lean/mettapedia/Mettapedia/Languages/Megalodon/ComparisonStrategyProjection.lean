module

public import Mettapedia.Languages.Megalodon.ComparisonPositionedReceipt

/-!
# Positioned instructions from a selected receipt

A receipt carries relative paths. Its caller supplies the side of a head
trace and the field or spine position at each reuse. The native projection
traverses a stack, charging for each task and each delivered instruction.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.PositionedReceipt.Projection

inductive Tape where
  | empty
  | sequence (first rest : Tape)
  | side (right : Bool) (inner : Tape)
  | head (firing : Head)
  | field (slot : Nat) (binder : Binder) (inner : Tape)
  | eta (right : Bool) (binder : Binder) (inner : Tape)
  | argument (functions : Nat) (inner : Tape)

def Tape.instructions (right : Bool) : Tape → List Instruction
  | .empty => []
  | .sequence first rest => first.instructions right ++ rest.instructions right
  | .side chosen inner => inner.instructions chosen
  | .head firing => [.head right firing]
  | .field slot binder inner => [.field slot binder] ++ inner.instructions false ++ [.leave 1]
  | .eta chosen binder inner => [.eta chosen binder] ++ inner.instructions false ++ [.leave 1]
  | .argument functions inner =>
    List.replicate functions .function ++ [.field 1 .absent] ++ inner.instructions false ++ [.leave (functions + 1)]

def Tape.cost : Tape → Nat
  | .empty => 1
  | .sequence first rest => first.cost + rest.cost + 1
  | .side _ inner => inner.cost + 1
  | .head _ => 2
  | .field _ _ inner | .eta _ _ inner => inner.cost + 4
  | .argument functions inner => functions + inner.cost + 4

inductive Task where
  | visit (proof : Tape) (right : Bool := false)
  | pop (levels : Nat)

def Task.instructions : Task → List Instruction
  | .visit proof right => proof.instructions right
  | .pop levels => [.leave levels]

def Task.cost : Task → Nat
  | .visit proof _ => proof.cost
  | .pop _ => 2

def tasksInstructions (tasks : List Task) : List Instruction := tasks.flatMap Task.instructions
def tasksCost (tasks : List Task) : Nat := (tasks.map Task.cost).sum

def advance : Task → List Instruction × List Task
  | .visit .empty _ => ([], [])
  | .visit (.sequence first rest) right => ([], [.visit first right, .visit rest right])
  | .visit (.side right inner) _ => ([], [.visit inner right])
  | .visit (.head firing) right => ([.head right firing], [])
  | .visit (.field slot binder inner) _ => ([.field slot binder], [.visit inner, .pop 1])
  | .visit (.eta right binder inner) _ => ([.eta right binder], [.visit inner, .pop 1])
  | .visit (.argument functions inner) _ =>
    (List.replicate functions .function ++ [.field 1 .absent], [.visit inner, .pop (functions + 1)])
  | .pop levels => ([.leave levels], [])

theorem advance_instructions (task : Task) :
    (advance task).1 ++ tasksInstructions (advance task).2 = task.instructions := by
  cases task with
  | pop => simp [advance, tasksInstructions, Task.instructions]
  | visit proof right => cases proof <;> simp [advance, tasksInstructions, Task.instructions, Tape.instructions]

theorem advance_cost (task : Task) :
    1 + (advance task).1.length + tasksCost (advance task).2 = task.cost := by
  cases task with
  | pop => rfl
  | visit proof right =>
    cases proof <;> simp [advance, tasksCost, Task.cost, Tape.cost] <;> omega

def run (allowance : Nat) : List Task → Option (List Instruction)
  | [] => some []
  | task :: rest =>
    let result := advance task
    let cost := 1 + result.1.length
    if _h : cost ≤ allowance then
      (run (allowance - cost) (result.2 ++ rest)).map (result.1 ++ ·)
    else none
termination_by allowance
decreasing_by omega

/-- Completion has an exact work threshold, including repeated use of a
shared child. At a smaller allowance the observer has no complete receipt. -/
theorem run_exact (allowance : Nat) (tasks : List Task) :
    run allowance tasks = if tasksCost tasks ≤ allowance then some (tasksInstructions tasks) else none := by
  induction allowance using Nat.strong_induction_on generalizing tasks with
  | ind allowance ih =>
    cases tasks with
    | nil => simp [run, tasksCost, tasksInstructions]
    | cons task rest =>
      let out := advance task
      let need := 1 + out.1.length
      have cost : need + tasksCost (out.2 ++ rest) = tasksCost (task :: rest) := by
        simp only [out, need, tasksCost, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        have localCost := advance_cost task
        unfold tasksCost at localCost
        omega
      have obs : out.1 ++ tasksInstructions (out.2 ++ rest) = tasksInstructions (task :: rest) := by
        simp only [out, tasksInstructions, List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
        have localObs := advance_instructions task
        unfold tasksInstructions at localObs
        rw [localObs]
      rw [run]
      change (if h : need ≤ allowance then
        (run (allowance - need) (out.2 ++ rest)).map (out.1 ++ ·) else none) = _
      by_cases admitted : need ≤ allowance
      · rw [dite_eq_left admitted, ih _ (by dsimp [need]; omega)]
        by_cases enough : tasksCost (task :: rest) ≤ allowance
        · have suffix : tasksCost (out.2 ++ rest) ≤ allowance - need := by omega
          simp only [ite_eq_left suffix, ite_eq_left enough, Option.map_some, obs]
        · have suffix : ¬ tasksCost (out.2 ++ rest) ≤ allowance - need := by omega
          simp only [ite_eq_right suffix, ite_eq_right enough, Option.map_none]
      · rw [dite_eq_right admitted, ite_eq_right (by omega)]

def Tape.rootTasks : Tape → List Task
  | .empty => []
  | proof => [.visit proof]

def project (allowance : Nat) (proof : Tape) : Option (List Instruction) :=
  run allowance proof.rootTasks

theorem project_exact (allowance : Nat) (proof : Tape) :
    project allowance proof =
      if tasksCost proof.rootTasks ≤ allowance then some (proof.instructions false) else none := by
  rw [project, run_exact]
  cases proof <;> simp [Tape.rootTasks, tasksInstructions, Task.instructions, Tape.instructions] <;> rfl

/-- Each additional layer can store both uses of its child through one shared
reference. Emitting instructions still visits both uses. -/
def repeatHead (head : Head) : Nat → Tape
  | 0 => .head head
  | levels + 1 =>
    let child := repeatHead head levels
    .sequence child child

theorem repeatHead_cost (head : Head) (levels : Nat) :
    (repeatHead head levels).cost + 1 = 3 * 2 ^ levels := by
  induction levels with
  | zero => rfl
  | succ levels ih =>
    simp only [repeatHead, Tape.cost, Nat.pow_succ]
    omega

theorem repeatHead_instructions (head : Head) (right : Bool) (levels : Nat) :
    ((repeatHead head levels).instructions right).length = 2 ^ levels := by
  induction levels with
  | zero => rfl
  | succ levels ih => simp [repeatHead, Tape.instructions, ih, Nat.pow_succ, Nat.mul_two]

private def fixture : Tape := .field 1 .term (.side true (.head (.beta 0)))

example : run 7 [.visit fixture] = some [.field 1 .term, .head true (.beta 0), .leave 1] := by
  rw [run_exact]
  rfl

example : run 6 [.visit fixture] = none := by
  rw [run_exact]
  rfl

example : project 0 .empty = some [] := by rw [project, Tape.rootTasks, run]

example : project 4096 (repeatHead (.beta 0) 63) = none := by
  rw [project_exact, ite_eq_right]
  change ¬ (repeatHead (.beta 0) 63).cost ≤ 4096
  have charged := repeatHead_cost (.beta 0) 63
  have lowerBound : 4096 + 1 < 3 * 2 ^ 63 := by decide
  omega

#print axioms advance_instructions
#print axioms run_exact
#print axioms project_exact
#print axioms repeatHead_cost
#print axioms repeatHead_instructions

end Mettapedia.Languages.Megalodon.PositionedReceipt.Projection
