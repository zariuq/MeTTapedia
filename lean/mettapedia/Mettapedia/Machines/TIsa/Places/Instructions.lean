module

public import Mettapedia.Machines.TIsa.Places.Homes

/-!
# A physical implementation for the word instructions

Arithmetic uses the scalar algebra of the language. Operand reads
and writes take place in the assigned registers. The memory cases use
the actual byte store, and a fault returns the state before that
instruction. This supplies one total choice of local steps against
which less expensive selections can be compared.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution FundedLoop


namespace Homes

variable {P F : Type} [DecidableEq P] (p : Reg ↪ P)

def give (m : Frame P F) (dst : Reg) : Option Word → Option (Structured.Flow (Frame P F))
  | some v => pass (write p m dst v)
  | none => abortAt .invalidInput m

/-- Dispatch to a physical write, failure, or a store. Neither a
continuation nor a virtual register file is reconstituted. -/
def issueWord (m : Frame P F) : Instr → Option (Structured.Flow (Frame P F))
  | .loadFrame ty dst k =>
    let value := if k = 20 then m.budget else if k = 21 then m.spent else m.frame k
    give p m dst (MemoryInstructions.checkedWord ty value)
  | .address region dst base idx scale disp =>
    let cap := m.regions region
    if cap.mode = .absent then abortAt .invalidInput m else
    let atBase := (m.cpu.reg (p base)).toNat
    let off := (idx.map (fun i => (m.cpu.reg (p i)).toNat)).getD 0
    give p m dst ((MemoryInstructions.address? ⟨cap.base.toNat,cap.length.toNat⟩ atBase off
      scale.val disp.toInt).map (BitVec.ofNat 64))
  | .load ty width region dst ptr disp =>
    let cap := m.regions region
    if cap.mode = .absent then abortAt .invalidInput m else
    let loc := cap.access? (m.cpu.reg (p ptr)) disp width.bytes
    let raw := loc.bind (fun a => readNumber m.cpu.memory a width.bytes)
    give p m dst (raw.bind (MemoryInstructions.checkedWord ty))
  | .store width region ptr disp src =>
    let cap := m.regions region
    if cap.mode ≠ .readWrite then abortAt .invalidInput m else
    match cap.access? (m.cpu.reg (p ptr)) disp width.bytes with
    | none => abortAt .invalidInput m
    | some a =>
      let bs := unpackBytes width.bytes (m.cpu.reg (p src))
      pass {m with cpu := m.cpu.putBytes a bs}
  | .checked op dst l r =>
    let a := m.cpu.reg (p l)
    let b := m.cpu.reg (p r)
    if op.overflows a b then abortAt .overflow m
    else pass (write p m dst (op.evaluate a b))
  | op =>
    match op.destination? with
    | none => abortAt .invalidInput m
    | some dst =>
      give p m dst (ScalarInstructions.evaluate op (op.reads.map (fun i => m.cpu.reg (p i))))

theorem word (i : Instr) : Runs (bank p) (bank p) (bank p) (.ofStmt (.instruction i))
    (fun m : Frame P F => issueWord p m i) := by
  intro s m h
  change Matches _ _ (execute s (.instruction i)) (issueWord p m i)
  rw [execute_instruction]
  cases i with
  | loadFrame ty dst k =>
    simp only [instruction, State.frameWord, issueWord, h.budget, h.spent, h.frame]
    cases MemoryInstructions.checkedWord _ _ with
    | none => exact .ret h
    | some value => exact .next (assigned h dst value)
  | address region dst base idx scale disp =>
    simp only [instruction, issueWord, h.regions, reads h]
    split_ifs
    · exact .ret h
    · cases MemoryInstructions.address? _ _ _ _ _ with
      | none => exact .ret h
      | some a => exact .next (assigned h dst (BitVec.ofNat 64 a))
  | load ty width region dst ptr disp =>
    simp only [instruction, issueWord, State.read, h.regions, reads h, h.memory]
    split_ifs
    · exact .ret h
    · cases ((s.regions region).access? (s.registers ptr) disp width.bytes).bind
        (fun a => readNumber s.memory a width.bytes) with
      | none => exact .ret h
      | some w =>
        simp only [Option.bind_some]
        cases MemoryInstructions.checkedWord ty w with
        | none => exact .ret h
        | some value => exact .next (assigned h dst value)
  | store width region ptr disp src =>
    simp only [instruction, issueWord, h.regions, reads h]
    split_ifs
    · exact .ret h
    · cases (s.regions region).access? (s.registers ptr) disp width.bytes with
      | none => exact .ret h
      | some addr =>
        rw [← h.regions]
        exact .next (stored h addr _)
  | checked op dst l r =>
    simp only [instruction, issueWord, reads h]
    split_ifs
    · exact .ret h
    · exact .next (assigned h dst _)
  | _ =>
    simp only [instruction, scalarInstruction, issueWord, Instruction.destination?, all h]
    cases ScalarInstructions.evaluate _ _ with
    | none => exact .ret h
    | some value => exact .next (assigned h _ value)

end Homes

end Mettapedia.Machines.TIsa.Places
