module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn
public import Mettapedia.Machines.SharedContinuation

/-! # Effective private calls in the shared continuation arena

An effective rule menu supplies the ordered entries of a call. Each
alternative retains its own event and shares the same return stack.
The correspondence concerns one frozen menu and one frontier expansion.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Hosting.Premises.SharedCalls
open CallReturn
open Mettapedia.Machines

variable {Request Value Test RuleId : Type}

structure Effective (P : Program Request Value Test RuleId) where
  entries : Request → List (RuleId × Body Request Value Test)
  entry_iff : ∀ {q r b}, (r,b) ∈ entries q ↔ P.entry q r b
  test : Test → Bool
  test_iff : ∀ {t}, test t = true ↔ P.holds t
  opensNames : P.opensNames = false := by rfl

abbrev Trace (Request Value Test RuleId : Type) := List (Event Request Value Test RuleId)
abbrev Task (Request Value Test RuleId : Type) :=
  SharedContinuation.Task (Trace Request Value Test RuleId) (Control Request Value Test) (Frame Request Value Test)

/-! Push and entry are separate `CallReturn` events. The arena first
retains the continuation, then the new head expands the call's menu. -/
inductive SharedAction (Request Value Test : Type) where
  | expand (focus : Control Request Value Test)
  | push (request : Request)

def sharedInstruction : Control Request Value Test →
    SharedContinuation.Instruction (SharedAction Request Value Test) (Frame Request Value Test) Value
  | .run .refuse => .fail
  | .run (.invoke request resume) => .call (.push request) resume
  | .returned value => .ret value
  | focus => .tail (.expand focus)

def program {P : Program Request Value Test RuleId} (effective : Effective P) :
    SharedContinuation.Program (Trace Request Value Test RuleId) (Control Request Value Test)
      (SharedAction Request Value Test) (Frame Request Value Test) Value where
  inspect := sharedInstruction
  branches history action := match action with
  | .push request => [(.push request :: history,.call request)]
  | .expand (.call request) => (effective.entries request).map fun (id,body) => (.enter id :: history,.run body)
  | .expand (.run (.check condition rest)) =>
    if effective.test condition then [(.checked condition :: history,.run rest)] else []
  | .expand (.run (.yield value)) => [(.yield value :: history,.returned value)]
  | .expand _ => []
  resume history frame value := (.pop value :: history,.run (frame value))

def task (state : State Request Value Test) (history : Trace Request Value Test RuleId) :
    Task Request Value Test RuleId := ⟨history,state.control,state.stack⟩

theorem entered_in_order {P : Program Request Value Test RuleId} (effective : Effective P)
    (request : Request) (stack : List (Frame Request Value Test)) (history : Trace Request Value Test RuleId) :
    (SharedContinuation.step (program effective) ⟨[task ⟨.call request,stack⟩ history],[]⟩).frontier =
      (effective.entries request).map (fun (id,b) => task ⟨.run b,stack⟩ (.enter id :: history)) := by
  simp [SharedContinuation.step,program,sharedInstruction,task,Function.comp_def]

/-- The new frontier has exactly the private successors, with the
corresponding event consed onto each alternative's own history. -/
theorem frontier_iff {P : Program Request Value Test RuleId} (effective : Effective P)
    (state : State Request Value Test) (history : Trace Request Value Test RuleId)
    (next : Task Request Value Test RuleId) :
    next ∈ (SharedContinuation.step (program effective) ⟨[task state history],[]⟩).frontier ↔
      ∃ event successor, Step P state event successor ∧ next = task successor (event :: history) := by
  constructor
  · intro found
    rcases state with ⟨focus,stack⟩
    cases focus with
    | call request =>
      rw [entered_in_order] at found
      obtain ⟨⟨id,b⟩,member,equal⟩ := List.mem_map.mp found
      exact ⟨_,_,.enter (effective.entry_iff.mp member),equal.symm⟩
    | run body =>
      cases body with
      | refuse => simp [SharedContinuation.step,program,sharedInstruction,task] at found
      | fresh _ _ => simp [SharedContinuation.step,program,sharedInstruction,task] at found
      | yield value =>
        obtain rfl : next = task ⟨.returned value,stack⟩ (.yield value :: history) := by
          simpa only [SharedContinuation.step,program,sharedInstruction,task,List.map_cons,List.map_nil,
            List.append_nil,List.mem_singleton] using found
        exact ⟨_,_,.yield,rfl⟩
      | invoke request resume =>
        obtain rfl : next = task ⟨.call request,resume :: stack⟩ (.push request :: history) := by
          simpa only [SharedContinuation.step,program,sharedInstruction,task,List.map_cons,List.map_nil,
            List.append_nil,List.mem_singleton] using found
        exact ⟨_,_,.push,rfl⟩
      | check condition rest =>
        by_cases enabled : effective.test condition = true
        · obtain rfl : next = task ⟨.run rest,stack⟩ (.checked condition :: history) := by
            simpa [SharedContinuation.step,program,sharedInstruction,task,enabled] using found
          exact ⟨_,_,.check (effective.test_iff.mp enabled),rfl⟩
        · simp [SharedContinuation.step,program,sharedInstruction,task,enabled] at found
    | returned v =>
      cases stack with
      | nil => simp [SharedContinuation.step,program,sharedInstruction,task] at found
      | cons frame tail =>
        obtain rfl : next = task ⟨.run (frame v),tail⟩ (.pop v :: history) := by
          simpa [SharedContinuation.step,program,sharedInstruction,task] using found
        exact ⟨_,_,.pop,rfl⟩
  · rintro ⟨event,after,edge,rfl⟩
    cases edge with
    | enter entered => rw [entered_in_order]; exact List.mem_map_of_mem (effective.entry_iff.mpr entered)
    | check holds => simp [SharedContinuation.step,program,sharedInstruction,task,effective.test_iff.mpr holds]
    | fresh enabled _ _ => simp [effective.opensNames] at enabled
    | yield | push | pop => simp [SharedContinuation.step,program,sharedInstruction,task]

theorem checked_frontier_iff {P : Program Request Value Test RuleId} (effective : Effective P)
    (state : State Request Value Test) (history : Trace Request Value Test RuleId)
    (next : Task Request Value Test RuleId) :
    next ∈ (SharedContinuation.checkedStep (program effective)
      (SharedContinuation.encode ⟨[task state history],[]⟩)).1.decode.frontier ↔
      ∃ event successor, Step P state event successor ∧ next = task successor (event :: history) := by
  rw [SharedContinuation.decode_checkedStep,SharedContinuation.decode_encode]
  exact frontier_iff effective state history next

theorem publish_empty_stack {P : Program Request Value Test RuleId} (effective : Effective P)
    (value : Value) (history : Trace Request Value Test RuleId) :
    SharedContinuation.step (program effective) ⟨[task ⟨.returned value,[]⟩ history],[]⟩ =
      ⟨[],[(history,value)]⟩ := rfl

end Mettapedia.GSLT.Compilation.Hosting.Premises.SharedCalls
