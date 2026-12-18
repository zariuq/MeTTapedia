module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeWords
public import Mettapedia.Machines.TIsa.StoreInstructions.WordRegion
public import Mettapedia.Machines.TIsa.WordExecution

/-!
# Transfer of an immutable frame into an active word frame

The source and destination are disjoint bounded regions. Only destination
cells may change. A resident source is reusable when a saved continuation
is restored more than once. The bytes copy from memory rather than
specializing to the expected contents of the descriptor.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.WordFrameTransfer

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedMemory (Reads footprint CodeApart Controls)
open X86PlacedInstruction (At)
open X86PlacedScalar (Code)

structure Layout (slots : Nat) where
  source : WordRegion.Region slots
  target : WordRegion.Region slots
  apart : source.pointer.toNat + 8 * slots ≤ target.pointer.toNat ∨
    target.pointer.toNat + 8 * slots ≤ source.pointer.toNat

abbrev Words (slots : Nat) := Fin slots → Word

variable {slots : Nat}

def address (bank : WordRegion.Region slots) (slot : Fin slots) : Nat :=
  bank.pointer.toNat + WordRegion.offset slot

theorem Layout.distinct (layout : Layout slots) (src dst : Fin slots) :
    address layout.source src ≠ address layout.target dst := by
  have left := src.isLt
  have right := dst.isLt
  unfold address WordRegion.offset
  rcases layout.apart with earlier | later
  · omega
  · omega

/-- A source word and a destination word share no byte. -/
theorem Layout.wordsApart (layout : Layout slots) (src dst : Fin slots) :
    address layout.source src + 8 ≤ address layout.target dst ∨
      address layout.target dst + 8 ≤ address layout.source src := by
  have left := src.isLt
  have right := dst.isLt
  unfold address WordRegion.offset
  rcases layout.apart with earlier | later
  · omega
  · omega

theorem Layout.separated (layout : Layout slots) (src dst : Fin slots) :
    Disjoint (footprint (layout.source.cell src).address) (footprint (layout.target.cell dst).address) := by
  rcases layout.apart with earlier | later
  · exact layout.source.separate_banks layout.target earlier src dst
  · exact (layout.target.separate_banks layout.source later dst src).symm

theorem Layout.pointer_ne (layout : Layout slots) (positive : 0 < slots) :
    layout.source.pointer ≠ layout.target.pointer := by
  intro equal
  have same := congrArg BitVec.toNat equal
  rcases layout.apart with left | right <;> omega

theorem offset_fits (bank : WordRegion.Region slots) (slot : Fin slots) :
    (BitVec.ofNat 32 (WordRegion.offset slot)).toInt = (WordRegion.offset slot : Int) := by
  have room := bank.shortOffset
  have bound := slot.isLt
  have size : WordRegion.offset slot < 2 ^ 31 := by unfold WordRegion.offset; omega
  rw [← BitVec.ofInt_natCast]
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

namespace X86

def wiring : NativeWords.Wiring :=
  ⟨2, by decide, by decide, .direct 6 (by decide) (by decide), 0, by decide, by decide⟩

def move (layout : Layout slots) (contents : Words slots) (slot : Fin slots) :
    NativeWords.Move layout.source.pointer layout.target.pointer :=
  let displacement := BitVec.ofNat 32 (WordRegion.offset slot)
  ⟨.copy displacement (layout.source.cell slot), contents slot, displacement, layout.target.cell slot⟩

def moves (layout : Layout slots) (contents : Words slots) :=
  (List.finRange slots).map (move layout contents)

def Ready (bank : WordRegion.Region slots) (contents : Words slots) (state : State) : Prop :=
  ∀ slot, Reads state (bank.cell slot).address (contents slot)

/-- A represented word is determined by the eight actual memory bytes. -/
theorem determined {state : State} {atAddress : BitVec 48} {a b : Word}
    (first : Reads state atAddress a) (second : Reads state atAddress b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i inside
  let byte := i / 8
  let bit := i % 8
  have byteWithin : byte < 8 := by dsimp [byte]; omega
  have bitWithin : bit < 8 := by dsimp [bit]; omega
  have coordinate : 8 * byte + bit = i := by dsimp [byte, bit]; omega
  have sameByte := Option.some.inj ((first byte byteWithin).symm.trans (second byte byteWithin))
  have sameBit := congrArg (fun w : BitVec 8 => w.getLsbD bit) sameByte
  simpa only [BitVec.getLsbD_extractLsb', bitWithin, decide_true, Bool.true_and, coordinate] using sameBit

def emit (layout : Layout slots) (contents : Words slots) : List Nat :=
  NativeWords.emitted wiring (moves layout contents)

/-- The announced descriptor values are proof data. Changing them
does not change even one byte of the frame transfer. -/
theorem emit_independent (layout : Layout slots) (first second : Words slots) :
    emit layout first = emit layout second := by
  unfold emit NativeWords.emitted moves
  simp only [List.flatMap_map]
  apply List.flatMap_congr
  intro slot _
  rfl

theorem apart_written (layout : Layout slots) (contents : Words slots) (slot : Fin slots) :
    Disjoint (footprint (layout.source.cell slot).address) (NativeWords.written (moves layout contents)) := by
  apply NativeWords.apart_written
  intro m member
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  exact layout.separated slot i

theorem separate_moves (layout : Layout slots) (contents : Words slots) :
    NativeWords.Separate (moves layout contents) := by
  rw [NativeWords.Separate, moves, List.pairwise_map]
  apply (List.nodup_finRange slots).imp
  intro i j notSame
  exact layout.target.separate_words notSame

local instance : MemoryPrimitives := X86Memory.ordinary

theorem fetched (layout : Layout slots) (contents : Words slots)
    (other : OtherOpcodeHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {before : State} {start : Nat}
    (point : At image before base start) (controls : Controls before)
    (room : start + (emit layout contents).length ≤ image.size)
    (placed : Code image start (emit layout contents))
    (source : lookup before 2 = some layout.source.pointer)
    (target : lookup before 6 = some layout.target.pointer)
    (ready : Ready layout.source contents before)
    (codeApart : CodeApart image base (NativeWords.written (moves layout contents))) :
    letI : OtherOpcodeHandlers := NativeWords.handlers other
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches (2 * slots)).run before = .ok () after ∧
      X86StateFrame.Frame (NativeWords.touched wiring) (NativeWords.written (moves layout contents)) before after ∧
      Ready layout.source contents after ∧ Ready layout.target contents after ∧
      Nonempty (At image after base (start + (emit layout contents).length)) := by
  let : OtherOpcodeHandlers := NativeWords.handlers other
  let : VectorOpcodeHandlers := vector
  have readyMoves : ∀ m ∈ moves layout contents, m.source.Ready before m.value := by
    intro m member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    exact ready i
  have readApart : ∀ m ∈ moves layout contents, Disjoint m.source.uses (NativeWords.written (moves layout contents)) := by
    intro m member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    exact apart_written layout contents i
  obtain ⟨after, ran, frame, result, endpoint⟩ := NativeWords.fetch_all other vector wiring (moves layout contents)
    point controls (NativeWords.checked_of_emitted wiring image start _ room placed)
    source target readyMoves readApart (separate_moves layout contents) codeApart
  refine ⟨after, by simpa [moves] using ran, frame,
    fun i => (ready i).preserved frame (apart_written layout contents i), ?_, ?_⟩
  · intro i
    exact result (move layout contents i) (List.mem_map_of_mem (List.mem_finRange i))
  · simpa only [emit, NativeWords.emitted_size] using endpoint

end X86

namespace TIsa

open SourceSyntax (Stmt Reg Region)
open WordExecution (Usable instruction)
abbrev WordState := WordExecution.State

/-! The source pointer is in `v9`, the destination pointer in `v11` and the copied word in
`v10`. `v0` is the frame and holds no pointer. -/

def sourceRegion : Region := 2
def targetRegion : Region := 0
def sourceReg : Reg := 9
def targetReg : Reg := 11
def scratch : Reg := 10

def slotCode (slot : Fin slots) : Stmt :=
  let displacement := BitVec.ofNat 32 (WordRegion.offset slot)
  .seq (.instruction (.load .u64 .word64 sourceRegion scratch sourceReg displacement))
    (.instruction (.store .word64 targetRegion targetReg displacement scratch))

def code : List (Fin slots) → Stmt
  | [] => .skip
  | slot :: rest => .seq (slotCode slot) (code rest)

def program (slots : Nat) : Stmt := code (List.finRange slots)

structure Ready (layout : Layout slots) (words : Words slots) (s : WordState) : Prop where
  sourceRoom : Usable (s.regions sourceRegion) (8 * slots)
  targetRoom : Usable (s.regions targetRegion) (8 * slots)
  sourceBase : (s.regions sourceRegion).base = layout.source.pointer
  targetBase : (s.regions targetRegion).base = layout.target.pointer
  source : s.registers sourceReg = layout.source.pointer
  target : s.registers targetReg = layout.target.pointer
  resident : ∀ slot, s.word (address layout.source slot) = some (words slot)

structure Reached (layout : Layout slots) (words : Words slots) (written : List (Fin slots))
    (before after : WordState) : Prop where
  registers : ∀ r, r ≠ scratch → after.registers r = before.registers r
  regions : after.regions = before.regions
  frame : after.frame = before.frame
  budget : after.budget = before.budget
  spent : after.spent = before.spent
  outside : ∀ a, (∀ i ∈ written, a + 8 ≤ address layout.target i ∨ address layout.target i + 8 ≤ a) →
    after.word a = before.word a
  outputs : ∀ i ∈ written, after.word (address layout.target i) = some (words i)

def copied (layout : Layout slots) (words : Words slots) (s : WordState) (i : Fin slots) : WordState :=
  (s.write scratch (words i)).store (address layout.target i) (words i)

private theorem apart_at_other_slot (bank : WordRegion.Region slots) (i j : Fin slots) (neq : i ≠ j) :
    address bank i + 8 ≤ address bank j ∨ address bank j + 8 ≤ address bank i := by
  have different : i.val ≠ j.val := fun same => neq (Fin.ext same)
  unfold address WordRegion.offset
  omega

theorem slot_run {layout : Layout slots} {words : Words slots} {state : WordState}
    (ready : Ready layout words state) (i : Fin slots) :
    WordExecution.execute state (slotCode i) = .continuing (copied layout words state i) := by
  let disp := BitVec.ofNat 32 (WordRegion.offset i)
  let loaded := state.write scratch (words i)
  have span : WordRegion.offset i + 8 ≤ 8 * slots := by
    have inFrame := i.isLt
    unfold WordRegion.offset
    omega
  have loadedOk : instruction state (.load .u64 .word64 sourceRegion scratch sourceReg disp) = .ok loaded := by
    apply WordExecution.load_base state sourceRegion (8 * slots) _ ready.sourceRoom span
      scratch sourceReg disp (offset_fits layout.source i) (ready.source.trans ready.sourceBase.symm)
    rw [ready.sourceBase]
    exact ready.resident i
  have targetRead : loaded.registers targetReg = (loaded.regions targetRegion).base := by
    simpa [loaded, WordExecution.State.write, targetReg, scratch] using ready.target.trans ready.targetBase.symm
  have wrote : instruction loaded (.store .word64 targetRegion targetReg disp scratch) =
      .ok (copied layout words state i) := by
    have ran := WordExecution.store_base loaded targetRegion (8 * slots) _ ready.targetRoom
      span targetReg scratch disp (offset_fits layout.target i) targetRead
    have baseRead : (loaded.regions targetRegion).base = layout.target.pointer := ready.targetBase
    have word : loaded.registers scratch = words i := by simp [loaded, WordExecution.State.write]
    simpa only [baseRead, word, copied, address] using ran
  change WordExecution.execute state
    (.seq (.instruction (.load .u64 .word64 sourceRegion scratch sourceReg disp))
      (.instruction (.store .word64 targetRegion targetReg disp scratch))) = _
  simp only [WordExecution.execute, loadedOk, Structured.Flow.thenContinue, wrote]

theorem after_slot {layout : Layout slots} {words : Words slots} {state : WordState}
    (ready : Ready layout words state) (i : Fin slots) :
    Ready layout words (copied layout words state i) := by
  refine ⟨ready.sourceRoom, ready.targetRoom, ready.sourceBase, ready.targetBase, ?_, ?_, ?_⟩
  · simpa [copied, WordExecution.State.store, WordExecution.State.storeBytes, WordExecution.State.write,
      sourceReg, scratch] using ready.source
  · simpa [copied, WordExecution.State.store, WordExecution.State.storeBytes, WordExecution.State.write,
      targetReg, scratch] using ready.target
  · intro j
    rw [copied, WordExecution.State.word_store_apart _ _ _ _ (layout.wordsApart j i)]
    exact ready.resident j

theorem run_fields {layout : Layout slots} {words : Words slots} {before : WordState}
    (ready : Ready layout words before) (fields : List (Fin slots)) :
    ∃ after, WordExecution.execute before (code fields) = .continuing after ∧
      Ready layout words after ∧ Reached layout words fields before after := by
  induction fields generalizing before with
  | nil => exact ⟨before, rfl, ready, ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl,
      fun _ _ => rfl, fun _ h => (List.not_mem_nil h).elim⟩⟩
  | cons first rest ih =>
    let middle := copied layout words before first
    obtain ⟨after, ran, reusable, writes⟩ := ih (after_slot ready first)
    have firstRan : WordExecution.execute before (slotCode first) = .continuing middle := slot_run ready first
    refine ⟨after, ?_, reusable, ?_⟩
    · simp only [code, WordExecution.execute, firstRan, Structured.Flow.thenContinue]
      exact ran
    refine ⟨?_, writes.regions, writes.frame, writes.budget, writes.spent, ?_, ?_⟩
    · intro r independent
      exact (writes.registers r independent).trans
        (by simp [copied, WordExecution.State.store, WordExecution.State.storeBytes, WordExecution.State.write,
          independent])
    · intro a outside
      rw [writes.outside a (fun i member => outside i (List.mem_cons_of_mem _ member)), copied,
        WordExecution.State.word_store_apart _ _ _ _ (outside first List.mem_cons_self)]
      rfl
    · intro i wrote
      rcases List.mem_cons.mp wrote with rfl | later
      · by_cases again : i ∈ rest
        · exact writes.outputs i again
        · rw [writes.outside (address layout.target i) (fun j used =>
            apart_at_other_slot _ _ _ (fun eq => again (eq.symm ▸ used))), copied,
            WordExecution.State.word_store_same]
      · exact writes.outputs i later

theorem executes {layout : Layout slots} {words : Words slots} {before : WordState}
    (ready : Ready layout words before) :
    ∃ after, WordExecution.execute before (program slots) = .continuing after ∧
      Ready layout words after ∧ Reached layout words (List.finRange slots) before after :=
  run_fields ready (List.finRange slots)

end TIsa

end Mettapedia.Machines.TIsa.StoreInstructions.WordFrameTransfer
