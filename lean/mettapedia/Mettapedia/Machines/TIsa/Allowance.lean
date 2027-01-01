module

public import Mettapedia.Machines.TIsa.FundedBackEdge

/-!
# Changing the allowance without changing a body

A body may observe the receipt, do checked arithmetic or access memory.
Its allowance is private to the back edge if it neither reads frame
slot 20 nor attempts its own debit. The structural test below is sufficient.
It includes nested bounded loops and checks both arms of a conditional.
The simulation transports the entire exit, including faults and writes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop

open SourceSyntax WordExecution

abbrev regrant (b : Word) (s : State) : State := { s with budget := b }

def independentOp : Instr → Bool
  | .loadFrame _ _ slot => slot != 20
  | _ => true

def independent : Stmt → Bool
  | .instruction i => independentOp i
  | .fund _ => false
  | .seq x y | .branch _ x y => independent x && independent y
  | .counted _ _ _ a | .early _ _ _ _ a => independent a
  | .skip | .ret .. => true

variable (b : Word)

theorem regrant_instruction (s : State) (i : Instr) (free : independentOp i) :
    execute (regrant b s) (.instruction i) =
      (execute s (.instruction i)).map (regrant b) := by
  have commute : instruction (regrant b s) i =
      (instruction s i).map (regrant b) := by
    cases i <;> simp only [independentOp, bne_iff_ne] at free <;>
      simp only [instruction, scalarInstruction, regrant, State.read, State.frameWord] <;>
      (try simp only [ite_eq_right free]) <;> (repeat' split) <;> rfl
  rw [execute_instruction, execute_instruction, commute]
  cases instruction s i <;> rfl

theorem regrant_guard (s : State) (guard : Option Reg) (next : State → Flow)
    (commute : ∀ t, next (regrant b t) = (next t).map (regrant b)) :
    continueLoop (regrant b s) guard next =
      (continueLoop s guard next).map (regrant b) := by
  cases guard with
  | none => exact commute s
  | some r =>
    simp only [continueLoop_some, regrant]
    split <;> first | exact commute _ | split <;> rfl

theorem regrant_loop (body : State → Flow)
    (step : ∀ t, body (regrant b t) = (body t).map (regrant b))
    (index : Reg) (guard : Option Reg) (n : ℕ) (s : State) :
    loop body index guard n (regrant b s) =
      (loop body index guard n s).map (regrant b) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [loop_succ, loop_succ]
    apply regrant_guard
    intro start
    rw [step]
    apply Structured.Flow.map_thenContinue
    intro following
    apply regrant_guard
    intro u
    exact ih (u.write index (u.registers index + 1))

theorem regrant_execute (code : Stmt) (free : independent code) (s : State) :
    execute (regrant b s) code = (execute s code).map (regrant b) := by
  induction code generalizing s with
  | skip | ret => rfl
  | fund => contradiction
  | instruction i => exact regrant_instruction b s i free
  | seq a c ia ic =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp free
    rw [execute_seq, execute_seq, ia x]
    exact Structured.Flow.map_thenContinue _ _ _ (ic y)
  | branch r a c ia ic =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp free
    simp only [execute_branch, regrant]
    split
    · exact ia x s
    · split
      · exact ic y s
      · rfl
  | counted i r cap body ih =>
    simp only [execute_counted, regrant]
    split
    · rfl
    · exact regrant_loop b (execute · body) (ih free) i none _ (s.write i 0)
  | early i r c cap body ih =>
    simp only [execute_early, regrant]
    split
    · rfl
    · exact regrant_loop b (execute · body) (ih free) i (some c) _ (s.write i 0)

end Mettapedia.Machines.TIsa.FundedLoop
