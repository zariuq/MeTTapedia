module

public import Mettapedia.Machines.TIsa.StoreInstructions.RegisterDispatch

/-! The same resident operand bank and decision tree in SourceSyntax. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.RegisterDispatch.TIsa

open RegisterInstruction (Fields)
open SourceSyntax (Reg Stmt Instr Region)
open WordDecisionProgram (WordState)
open WordFrameTransfer (address)

def operandRegion : Region := 3
def target (slot : Fin 4) : Reg :=
  match slot.val with | 0 => 7 | 1 => 8 | 2 => 10 | _ => 2

def load (slot : Fin 4) : Instr :=
  .load .u64 .word64 operandRegion (target slot) 3 (BitVec.ofNat 32 (WordRegion.offset slot))

def operands : Stmt :=
  .seq (.instruction (load 0)) (.seq (.instruction (load 1))
    (.seq (.instruction (load 2)) (.instruction (load 3))))

def program : Stmt := .seq operands (WordDecisionProgram.tisa tree)

structure Ready (bank : Bank) (fields : Fields) (state : WordState) : Prop where
  readable : (state.regions operandRegion).mode ≠ .absent
  base : state.registers 3 = bank.pointer
  access : ∀ slot, WordExecution.Access (state.regions operandRegion) bank.pointer
    (BitVec.ofNat 32 (WordRegion.offset slot)) 8 (address bank slot)
  data : ∀ slot, state.word (address bank slot) = some (words fields slot)

private theorem Ready.after_load {bank : Bank} {fields : Fields} {state : WordState}
    (ready : Ready bank fields state) (slot : Fin 4) :
    Ready bank fields (state.write (target slot) (words fields slot)) := by
  have apart : (3 : Reg) ≠ target slot := by revert slot; decide +kernel
  refine ⟨ready.readable, ?_, ready.access, ready.data⟩
  simpa [WordExecution.State.write, apart] using ready.base

private theorem load_exact {bank : Bank} {fields : Fields} {state : WordState}
    (ready : Ready bank fields state) (slot : Fin 4) :
    WordExecution.instruction state (load slot) = .ok (state.write (target slot) (words fields slot)) := by
  exact WordExecution.load_qword state operandRegion (target slot) 3 _ _ _ ready.readable
    (ready.base.symm ▸ ready.access slot) (ready.data slot)

def loaded (before : WordState) (fields : Fields) : WordState :=
  (((before.write 7 fields.terminal).write 8 fields.count).write 10 fields.update).write 2 fields.expected

theorem loads_exact {bank : Bank} {fields : Fields} {before : WordState} (ready : Ready bank fields before) :
    WordExecution.execute before operands = .continuing (loaded before fields) := by
  let s₁ := before.write 7 fields.terminal
  let s₂ := s₁.write 8 fields.count
  let s₃ := s₂.write 10 fields.update
  have one : WordExecution.instruction before (load 0) = .ok s₁ := load_exact ready 0
  have held₁ : Ready bank fields s₁ := ready.after_load 0
  have two : WordExecution.instruction s₁ (load 1) = .ok s₂ := load_exact held₁ 1
  have held₂ : Ready bank fields s₂ := held₁.after_load 1
  have three : WordExecution.instruction s₂ (load 2) = .ok s₃ := load_exact held₂ 2
  have held₃ : Ready bank fields s₃ := held₂.after_load 2
  have four := load_exact held₃ 3
  simp only [operands, WordExecution.execute, one, two, three, four, Structured.Flow.thenContinue]
  rfl

structure Reached (fields : Fields) (current : Word) (before after : WordState) : Prop where
  tag : after.registers 11 = (fields.route current).word.zeroExtend 64
  update : after.registers 10 = fields.update
  supplied : after.registers 9 = current
  registers : ∀ r : Reg, r ∉ ([2, 5, 7, 8, 10, 11] : List Reg) → after.registers r = before.registers r
  memory : after.memory = before.memory
  regions : after.regions = before.regions
  frame : after.frame = before.frame
  budget : after.budget = before.budget
  spent : after.spent = before.spent

theorem executes {bank : Bank} {fields : Fields} {before : WordState}
    (ready : Ready bank fields before) (current : Word)
    (zero : before.registers 4 = 0) (one : before.registers 1 = 1) (supplied : before.registers 9 = current) :
    ∃ after, WordExecution.execute before program = .continuing after ∧ Reached fields current before after := by
  let input := loaded before fields
  have arguments : ∀ r ∈ tree.reads, input.registers (WordDecisionProgram.wire r) = registers fields current r := by
    intro r recorded
    rcases reads r recorded with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show WordDecisionProgram.wire 0 = 4 by decide]; exact zero
    · rw [show WordDecisionProgram.wire 1 = 1 by decide]; exact one
    · rw [show WordDecisionProgram.wire 2 = 2 by decide]; rfl
    · rw [show WordDecisionProgram.wire 7 = 7 by decide]; rfl
    · rw [show WordDecisionProgram.wire 8 = 8 by decide]; rfl
    · rw [show WordDecisionProgram.wire 9 = 9 by decide]; exact supplied
    · rw [show WordDecisionProgram.wire 10 = 10 by decide]; rfl
  obtain ⟨after, ran, state⟩ := WordDecisionProgram.executes tree (registers fields current) input readable arguments
  have tag := state.result
  rw [chooses] at tag
  refine ⟨after, ?_, ⟨tag, state.registers 10 (by decide) (by decide),
    (state.registers 9 (by decide) (by decide)).trans supplied, ?_,
    state.memory, state.regions, state.frame, state.budget, state.spent⟩⟩
  · simp only [program, WordExecution.execute, loads_exact ready, Structured.Flow.thenContinue]
    exact ran
  · intro r unrelated
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at unrelated
    rw [state.registers r unrelated.2.1 unrelated.2.2.2.2.2]
    simp only [input, loaded, WordExecution.State.write, Function.update_of_ne unrelated.1,
      Function.update_of_ne unrelated.2.2.1, Function.update_of_ne unrelated.2.2.2.1,
      Function.update_of_ne unrelated.2.2.2.2.1]

end Mettapedia.Machines.TIsa.StoreInstructions.RegisterDispatch.TIsa
