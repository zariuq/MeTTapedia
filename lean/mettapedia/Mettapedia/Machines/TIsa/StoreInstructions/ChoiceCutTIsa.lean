module

public import Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory

/-! The scoped-cut instruction as ordinary SourceSyntax loads, select and stores. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory.TIsa

open SourceSyntax (Reg Stmt Instr Region)
open WordExecution (Access)
open WordFrameTransfer (address)
open ChoiceSegment (Segment cut)
open PackedOccurrences (Codes)

abbrev WordState := WordExecution.State
variable {stackSlots recordSlots : Nat}

def read (state : WordState) : Reader :=
  fun bank slot value => state.word (address bank slot) = some value

def operandRegion : Region := 2
def headerRegion : Region := 0

def load (i : Fin 3) (dst : Reg) : Stmt := .instruction
  (.load .u64 .word64 operandRegion dst 3 (BitVec.ofNat 32 (WordRegion.offset i)))

def select : Stmt := .seq
  (.instruction (.compare .lessUnsigned .u64 5 8 (.register 9)))
  (.instruction (.select .u64 10 5 9 8))

def program : Stmt :=
  .seq (load 0 7) (.seq (load 1 8) (.seq (load 2 9) (.seq select
    (.seq (.instruction (.store .word64 headerRegion 6 0 7))
      (.instruction (.store .word64 headerRegion 6 8 10))))))

structure Ready (layout : Layout stackSlots recordSlots) (args : Fin 3 → Word) (before : WordState) : Prop where
  readable : (before.regions operandRegion).mode ≠ .absent
  writable : (before.regions headerRegion).mode = .readWrite
  input : before.registers 3 = layout.operands.pointer
  output : before.registers 6 = layout.header.pointer
  words : ∀ i, read before layout.operands i (args i)
  loads : ∀ i, Access (before.regions operandRegion) layout.operands.pointer
    (BitVec.ofNat 32 (WordRegion.offset i)) 8 (address layout.operands i)
  stores : ∀ i, Access (before.regions headerRegion) layout.header.pointer
    (BitVec.ofNat 32 (WordRegion.offset i)) 8 (address layout.header i)

structure Reached (layout : Layout stackSlots recordSlots) (args : Fin 3 → Word)
    (before after : WordState) : Prop where
  depth : read after layout.header 0 (args 0)
  endWord : read after layout.header 1 (wordMax (args 1) (args 2))
  outside : ∀ loc, (loc + 8 ≤ address layout.header 0 ∨ address layout.header 0 + 8 ≤ loc) →
    (loc + 8 ≤ address layout.header 1 ∨ address layout.header 1 + 8 ≤ loc) →
    after.word loc = before.word loc
  regions : after.regions = before.regions
  frame : after.frame = before.frame
  budget : after.budget = before.budget
  spent : after.spent = before.spent

private theorem load_ok {state following : WordState} {i : Instr}
    (step : WordExecution.instruction state i = .ok following) :
    WordExecution.execute state (.instruction i) = .continuing following := by
  simp only [WordExecution.execute, step]

private theorem seq_ok {state following : WordState} {first : Stmt} (tail : Stmt)
    (step : WordExecution.execute state first = .continuing following) :
    WordExecution.execute state (.seq first tail) = WordExecution.execute following tail := by
  simp only [WordExecution.execute, step, Structured.Flow.thenContinue]

theorem executes {layout : Layout stackSlots recordSlots} {args : Fin 3 → Word} {before : WordState}
    (ready : Ready layout args before) :
    ∃ after, WordExecution.execute before program = .continuing after ∧ Reached layout args before after := by
  let a := before.write 7 (args 0)
  let b := a.write 8 (args 1)
  let c := b.write 9 (args 2)
  let status := booleanWord (decide (args 1 < args 2))
  let compared := c.write 5 status
  let choice := wordMax (args 1) (args 2)
  let selected := compared.write 10 choice
  let d := selected.store (address layout.header 0) (args 0)
  let e := d.store (address layout.header 1) choice
  have readBase (i : Fin 3) : Access (before.regions operandRegion) (before.registers 3)
      (BitVec.ofNat 32 (WordRegion.offset i)) 8 (address layout.operands i) :=
    ready.input.symm ▸ ready.loads i
  have one : WordExecution.execute before (load 0 7) = .continuing a :=
    load_ok (WordExecution.load_qword before _ _ _ _ _ _ ready.readable (readBase 0) (ready.words 0))
  have two : WordExecution.execute a (load 1 8) = .continuing b :=
    load_ok (WordExecution.load_qword a _ _ _ _ _ _ ready.readable (readBase 1) (ready.words 1))
  have three : WordExecution.execute b (load 2 9) = .continuing c :=
    load_ok (WordExecution.load_qword b _ _ _ _ _ _ ready.readable (readBase 2) (ready.words 2))
  have choose : WordExecution.execute c select = .continuing selected := by
    have comp : WordExecution.execute c
        (.instruction (.compare .lessUnsigned .u64 5 8 (.register 9))) = .continuing compared := rfl
    rw [select, seq_ok _ comp]
    by_cases right : args 1 < args 2
    · simp only [compared, status, decide_eq_true right, wordMax, ite_eq_left right, selected, choice]
      rfl
    · simp only [compared, status, decide_eq_false right, wordMax, ite_eq_right right, selected, choice]
      rfl
  have out (i : Fin 2) : Access (selected.regions headerRegion) (selected.registers 6)
      (BitVec.ofNat 32 (WordRegion.offset i)) 8 (address layout.header i) :=
    ready.output.symm ▸ ready.stores i
  have first : WordExecution.execute selected (.instruction (.store .word64 headerRegion 6 0 7)) =
      .continuing d := load_ok (WordExecution.store_qword selected _ _ _ _ _ ready.writable (out 0))
  have second : WordExecution.execute d (.instruction (.store .word64 headerRegion 6 8 10)) =
      .continuing e := load_ok (WordExecution.store_qword d _ _ _ _ _ ready.writable (out 1))
  have different : address layout.header 0 + 8 ≤ address layout.header 1 := by
    unfold address WordRegion.offset
    change layout.header.pointer.toNat + 0 + 8 ≤ layout.header.pointer.toNat + 8
    omega
  refine ⟨e, ?_, ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl⟩⟩
  · rw [program, seq_ok _ one, seq_ok _ two, seq_ok _ three, seq_ok _ choose, seq_ok _ first]
    exact second
  · simp only [read, e, d]
    rw [WordExecution.State.word_store_apart _ _ _ _ (.inl different), WordExecution.State.word_store_same]
  · simp only [read, e, choice]
    exact WordExecution.State.word_store_same _ _ _
  · intro loc h₀ h₁
    simp only [e, d]
    rw [WordExecution.State.word_store_apart _ _ _ _ h₁, WordExecution.State.word_store_apart _ _ _ _ h₀]
    rfl

theorem cut_exact {Frame : Type} {codec : Codes Frame} (layout : Layout stackSlots recordSlots)
    (seg : Segment Frame) (valid : seg.Valid) (depth : Nat) (before : WordState)
    (memory : Represents (read before) layout codec seg) (ready : Ready layout (operands seg depth) before) :
    ∃ after, WordExecution.execute before program = .continuing after ∧
      Reached layout (operands seg depth) before after ∧ Represents (read after) layout codec (cut seg depth) := by
  obtain ⟨after, ran, result⟩ := executes ready
  refine ⟨after, ran, result, memory.after_cut valid depth result.depth result.endWord ?_ ?_⟩
  · intro i v old
    change after.word (address layout.handles i) = some v
    rw [result.outside _ (layout.separateHandles.apart 0 i) (layout.separateHandles.apart 1 i)]
    exact old
  · intro i v old
    change after.word (address layout.arena i) = some v
    rw [result.outside _ (layout.separateArena.apart 0 i) (layout.separateArena.apart 1 i)]
    exact old

end Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory.TIsa
