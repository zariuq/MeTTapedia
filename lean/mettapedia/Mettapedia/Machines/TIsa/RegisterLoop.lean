module

public import Mettapedia.Machines.TIsa.FundedGrants

/-!
# Byte memory is private to the pause of a register loop

A register loop may use checked operations, frame inputs, arithmetic,
conditionals and nested control. When the body has no data loads or
stores, changing the backing bytes at a pause commutes with the rest of
the loop. This is the frame condition needed for the sparse spill and
reload law. An arbitrary loop with memory accesses still has the grant
law, but may be able to read a spill.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop

open SourceSyntax WordExecution WordLiveness

def registerOp : Instr → Bool
  | .load .. | .store .. => false
  | _ => true

def registersOnly : Stmt → Bool
  | .instruction i => registerOp i
  | .seq x y | .branch _ x y => registersOnly x && registersOnly y
  | .counted _ _ _ a | .early _ _ _ _ a => registersOnly a
  | _ => true

variable (m : ByteMemory)

abbrev withMemory (s : State) : State := { s with memory := m }

theorem replace_bytes : Structured.Morphism machineView machineView (withMemory m) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem register_instruction (s : State) (i : Instr) (free : registerOp i) :
    execute (withMemory m s) (.instruction i) =
      (execute s (.instruction i)).map (withMemory m) := by
  have commute : instruction (withMemory m s) i =
      (instruction s i).map (withMemory m) := by
    cases i <;> first | contradiction |
      (simp only [instruction, scalarInstruction, withMemory, State.frameWord];
       (repeat' split) <;> rfl)
  rw [execute_instruction, execute_instruction, commute]
  cases instruction s i <;> rfl

theorem register_execute (code : Stmt) (free : registersOnly code) (s : State) :
    execute (withMemory m s) code = (execute s code).map (withMemory m) := by
  induction code generalizing s with
  | skip | ret => rfl
  | fund d => exact Structured.fund_map (replace_bytes m) s d
  | instruction i => exact register_instruction m s i free
  | seq a c ia ic =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp free
    rw [execute_seq, execute_seq, ia x]
    exact Structured.Flow.map_thenContinue _ _ _ (ic y)
  | branch r a c ia ic =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp free
    simp only [execute_branch, withMemory]
    split
    · exact ia x s
    · split
      · exact ic y s
      · rfl
  | counted i r cap body ih =>
    simp only [execute_counted, withMemory]
    split
    · rfl
    · exact Structured.loop_map (replace_bytes m) (execute · body) (execute · body)
        (ih free) i none _ (s.write i 0)
  | early i r c cap body ih =>
    simp only [execute_early, withMemory]
    split
    · rfl
    · exact Structured.loop_map (replace_bytes m) (execute · body) (execute · body)
        (ih free) i (some c) _ (s.write i 0)

variable (d : Funding.Grade) (code : Stmt)

theorem register_visit (free : registersOnly code) (n : ℕ) (s : State) :
    visit d code n (withMemory m s) = (visit d code n s).map (withMemory m) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [visit,visit,show credit (withMemory m s) = credit s from rfl]
    split
    · rw [register_execute m _ (show registersOnly (.seq (.fund d.units) code) by
        simpa [registersOnly] using free)]
      exact Structured.Flow.map_thenContinue _ _ _ ih
    · rfl

theorem register_run (free : registersOnly code) (s : State) (h : Valid s) :
    run d code (withMemory m s) h = (run d code s h).map (withMemory m) := by
  let n := credit s / d.units.toNat
  have ok : Valid (withMemory m s) := h
  rw [← enough d code n (withMemory m s) ok le_rfl, ← enough d code n s h le_rfl]
  exact register_visit m d code free n s

theorem bytes_fixed (free : registersOnly code) (s : State) (h : Valid s) :
    (run d code s h).after.memory = s.memory := by
  have eq := register_run s.memory d code free s h
  change run d code s h = (run d code s h).map _ at eq
  rw [eq]
  cases run d code s h <;> rfl

/-- Only the carried inputs have to survive re-entry. -/
theorem visit_agrees {e : SelfTailBackEdge.Equation} (keep : Carried e) (n : ℕ)
    {s t : State} (same : Agree e.staged.toFinset s t) :
    Observes e.staged.toFinset (visit d e.body n s) (visit d e.body n t) := by
  induction n generalizing s t with
  | zero => exact .continuing same
  | succ n ih =>
    have equal : credit s = credit t := by rw [credit, credit, same.budget, same.spent]
    rw [visit, visit, equal]
    split
    · rw [execute_seq, execute_seq, SelfTailBackEdge.thenContinue_assoc,
          SelfTailBackEdge.thenContinue_assoc]
      apply SelfTailBackEdge.then_observes (statement_observes (.fund d.units) _ s t same)
      intro u v agree
      have inside := keep.live
      rw [← keep.placed] at inside
      apply SelfTailBackEdge.then_observes (statement_observes e.body _ u v (agree.mono inside))
      exact fun _ _ a => ih a
    · exact .continuing same

theorem run_agrees {e : SelfTailBackEdge.Equation} (keep : Carried e)
    {s t : State} (same : Agree e.staged.toFinset s t) (h : Valid s) (k : Valid t) :
    Observes e.staged.toFinset (run d e.body s h) (run d e.body t k) := by
  have equal : credit s = credit t := by rw [credit, credit, same.budget, same.spent]
  rw [← enough d e.body _ s h le_rfl, ← enough d e.body _ t k le_rfl, equal]
  exact visit_agrees d keep _ same

end Mettapedia.Machines.TIsa.FundedLoop
