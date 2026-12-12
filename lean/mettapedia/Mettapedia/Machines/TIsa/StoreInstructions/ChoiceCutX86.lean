module

public import Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutTIsa
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeLoads
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeDecisions
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeStores

/-! Fetched x86 lowering of a scoped cut, with its exact byte footprint. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory.X86

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedScalar (Code CompareBranch registerCode)
open X86PlacedMemory (Reads Controls CodeApart footprint)
open NativeLoads (Load)
open NativeStores (Write)
open NativeStores (Native)
open ChoiceSegment (Segment cut)
open PackedOccurrences (Codes)

local instance : MemoryPrimitives := X86Memory.ordinary
noncomputable abbrev handlers := NativeLoads.handlers

variable {stackSlots recordSlots : Nat}

def read (state : Native) : Reader :=
  fun bank slot value => Reads state (bank.cell slot).address value

def operandPtr : NativeLoads.Base := ⟨3, by decide, by decide⟩
def storeEncoding : X86PlacedMemory.Encoding := .direct 6 (by decide) (by decide)

def load (layout : Layout stackSlots recordSlots) (args : Fin 3 → Word)
    (slot : Fin 3) (reg : Fin 16) (different : reg ≠ 3) :
    Load operandPtr layout.operands.pointer :=
  ⟨reg, different.symm, BitVec.ofNat 32 (WordRegion.offset slot), layout.operands.cell slot, args slot⟩

def loads (layout : Layout stackSlots recordSlots) (args : Fin 3 → Word) :=
  [load layout args 0 7 (by decide), load layout args 1 8 (by decide), load layout args 2 9 (by decide)]

def stores (layout : Layout stackSlots recordSlots) (args : Fin 3 → Word) :
    List (Write layout.header.pointer) :=
  [⟨7, 0, layout.header.cell 0, args 0⟩, ⟨10, 8, layout.header.cell 1, wordMax (args 1) (args 2)⟩]

def written (layout : Layout stackSlots recordSlots) (args : Fin 3 → Word) : Finset Nat :=
  NativeStores.written (stores layout args)

def left : List Nat := registerCode 0x89 8 10
def right : List Nat := registerCode 0x89 9 10

def emit (layout : Layout stackSlots recordSlots) (args : Fin 3 → Word) (start : Nat) : List Nat :=
  NativeLoads.emitted (loads layout args) ++ (left ++
    (NativeDecisions.compareBytes .lessUnsigned 8 9 (start + 24) (start + 36) ++
      (right ++ NativeStores.emitted storeEncoding (stores layout args))))

theorem size (layout : Layout stackSlots recordSlots) (args : Fin 3 → Word) (start : Nat) :
    (emit layout args start).length = 50 := rfl

structure Placed (image : NativeImage.View) (layout : Layout stackSlots recordSlots)
    (args : Fin 3 → Word) (start : Nat) : Prop where
  extent : start + 50 ≤ image.size
  operands : Code image start (NativeLoads.emitted (loads layout args))
  candidate : Code image (start + 21) left
  choice : CompareBranch image (start + 24) (start + 36) .lessUnsigned 8 9
  replacement : Code image (start + 33) right
  updates : NativeStores.Checked storeEncoding image (start + 36) (stores layout args)

theorem placed_of_emitted (image : NativeImage.View) (layout : Layout stackSlots recordSlots)
    (args : Fin 3 → Word) (start : Nat) (space : start + 50 ≤ image.size) (short : image.size < 2^31)
    (resident : Code image start (emit layout args start)) : Placed image layout args start := by
  obtain ⟨op, rest⟩ := NativeWords.code_append
    (show Code image start (NativeLoads.emitted (loads layout args) ++ _) from resident)
  rw [show (NativeLoads.emitted (loads layout args)).length = 21 from rfl] at rest
  obtain ⟨seed, rest⟩ := NativeWords.code_append rest
  rw [show left.length = 3 from rfl] at rest
  obtain ⟨test, rest⟩ := NativeWords.code_append rest
  rw [NativeDecisions.compare_size] at rest
  obtain ⟨replace, placedStores⟩ := NativeWords.code_append rest
  rw [show right.length = 3 from rfl] at placedStores
  exact ⟨space, op, seed, NativeDecisions.compare_placed image .lessUnsigned 8 9
    (start + 24) (start + 36) (by omega) (by omega) short test, replace,
    NativeStores.checked_of_emitted storeEncoding image _ _ (by
      change start + 36 + 14 ≤ image.size
      omega) placedStores⟩

abbrev clobbers : Finset Register := {.rdi, .r8, .r9, .r10, .rflags, .rip}
theorem clobbers_data : clobbers ⊆ dataRegisters := by decide

def chooseCost (args : Fin 3 → Word) : Nat := 6 + if args 1 < args 2 then 1 else 0

private theorem load_clobbers (layout : Layout stackSlots recordSlots) (args : Fin 3 → Word) :
    NativeLoads.clobbers (loads layout args) ⊆ clobbers := by
  simp [loads, load, NativeLoads.clobbers, NativeLoads.Load.wiring, NativeWords.touched]
  decide

theorem fetched (layout : Layout stackSlots recordSlots) (args : Fin 3 → Word)
    (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start : Nat} {before : Native}
    (point : At image before base start) (controls : Controls before) (code : Placed image layout args start)
    (input : lookup before 3 = some layout.operands.pointer)
    (output : lookup before 6 = some layout.header.pointer)
    (data : ∀ slot, read before layout.operands slot (args slot))
    (apart : CodeApart image base (written layout args)) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches (chooseCost args + 2)).run before = .ok () after ∧
      X86StateFrame.Frame clobbers (written layout args) before after ∧
      read after layout.header 0 (args 0) ∧ read after layout.header 1 (wordMax (args 1) (args 2)) ∧
      Nonempty (At image after base (start + 50)) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  have extent := code.extent
  obtain ⟨loaded, loadRun, loadFrame, words, ⟨atLeft⟩⟩ :=
    NativeLoads.fetched other extra vector point controls (loads layout args)
      (show start + 21 ≤ image.size by omega) code.operands input
      (by
        intro item found
        simp only [loads, List.mem_cons, List.not_mem_nil, or_false] at found
        rcases found with rfl | rfl | rfl
        exacts [data 0, data 1, data 2])
      (by simp [loads, load, List.pairwise_cons])
  change At image loaded base (start + 21) at atLeft
  have first : lookup loaded 7 = some (args 0) := words (load layout args 0 7 (by decide)) (by simp [loads])
  have second : lookup loaded 8 = some (args 1) := words (load layout args 1 8 (by decide)) (by simp [loads])
  have third : lookup loaded 9 = some (args 2) := words (load layout args 2 9 (by decide)) (by simp [loads])
  obtain ⟨candidate, leftRun, leftRegs, temporary, ⟨atTest⟩⟩ :=
    X86PlacedRegisterMove.executes (handlers other extra) vector atLeft (by omega) 8 10 (args 1) second code.candidate
  change At image candidate base (start + 24) at atTest
  obtain ⟨compared, compareRun, comparedRegs, atBranch⟩ :=
    X86PlacedScalar.compare_branch (X86PlacedFrameAddress.nativeBase other) extra vector atTest
      .lessUnsigned 8 9 code.choice (args 1) (args 2)
      ((leftRegs.lookup 8 (by decide)).trans second) ((leftRegs.lookup 9 (by decide)).trans third)
  have ranToCompare := X86FuelPrefix.fetches_then 4 2 before candidate compared
    (X86FuelPrefix.fetches_then 3 1 before loaded candidate loadRun leftRun) compareRun
  have throughCompare : X86StateFrame.Frame clobbers ∅ before compared :=
    (((loadFrame.mono (load_clobbers _ _) (Finset.Subset.refl _)).trans
      (X86StateFrame.registerOnly leftRegs)).trans (X86StateFrame.registerOnly comparedRegs)).mono (by decide) (by simp)
  have firstAtCompare : lookup compared 7 = some (args 0) :=
    (comparedRegs.lookup 7 (by decide)).trans ((leftRegs.lookup 7 (by decide)).trans first)
  have selected : ∃ chosen, (X86FuelPrefix.fetches (chooseCost args)).run before = .ok () chosen ∧
      X86StateFrame.Frame clobbers ∅ before chosen ∧ lookup chosen 7 = some (args 0) ∧
      lookup chosen 10 = some (wordMax (args 1) (args 2)) ∧ Nonempty (At image chosen base (start + 36)) := by
    by_cases bigger : args 1 < args 2
    · have yes : Nonempty (At image compared base (start + 33)) := by
        simpa only [Comparison.evaluate, decide_eq_true_eq, if_pos bigger] using atBranch
      obtain ⟨yes⟩ := yes
      obtain ⟨after, ran, effect, maxWord, place⟩ :=
        X86PlacedRegisterMove.executes (handlers other extra) vector yes (by omega) 9 10 (args 2)
          ((comparedRegs.lookup 9 (by decide)).trans ((leftRegs.lookup 9 (by decide)).trans third)) code.replacement
      exact ⟨after, by simpa only [chooseCost, if_pos bigger] using
          X86FuelPrefix.fetches_then 6 1 before compared after ranToCompare ran,
        (throughCompare.trans (X86StateFrame.registerOnly effect)).mono (by decide) (by simp),
        (effect.lookup 7 (by decide)).trans firstAtCompare,
        by simpa only [wordMax, if_pos bigger] using maxWord, place⟩
    · exact ⟨compared, by simpa only [chooseCost, if_neg bigger, Nat.add_zero] using ranToCompare,
        throughCompare, firstAtCompare,
        by simpa only [wordMax, if_neg bigger] using (comparedRegs.lookup 10 (by decide)).trans temporary,
        by simpa only [Comparison.evaluate, decide_eq_true_eq, if_neg bigger] using atBranch⟩
  obtain ⟨chosen, selectionRun, frame, keptDepth, keptFloor, ⟨atStores⟩⟩ := selected
  have separate : NativeStores.Separate (stores layout args) := by
    refine .cons ?_ (.cons (by simp) .nil)
    intro a member
    obtain rfl := List.mem_singleton.mp member
    exact layout.header.separate_words (by decide)
  obtain ⟨after, storeRun, storeFrame, reads, endpoint⟩ :=
    NativeStores.fetched (handlers other extra) vector storeEncoding (stores layout args) atStores
      (controls.transport frame clobbers_data) code.updates ((frame.lookup 6 (by decide)).trans output)
      (by intro item member
          simp only [stores, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          exacts [keptDepth, keptFloor]) separate apart
  refine ⟨after, X86FuelPrefix.fetches_then _ 2 before chosen after selectionRun storeRun,
    (frame.trans storeFrame).mono (by decide) (by simp [written]), ?_, ?_, endpoint⟩
  · exact reads ⟨7, 0, layout.header.cell 0, args 0⟩ List.mem_cons_self
  · exact reads ⟨10, 8, layout.header.cell 1, wordMax (args 1) (args 2)⟩
      (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem apart_writes {n : Nat} {layout : Layout stackSlots recordSlots}
    {bank : WordRegion.Region n} (separate : Aside layout.header bank) (args : Fin 3 → Word) (i : Fin n) :
    Disjoint (footprint (bank.cell i).address) (written layout args) := by
  apply NativeStores.apart_written
  intro write member
  simp only [stores, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact (separate.bytes 0 i).symm
  · exact (separate.bytes 1 i).symm

theorem cut_exact {Frame : Type} {codec : Codes Frame} (layout : Layout stackSlots recordSlots)
    (seg : Segment Frame) (valid : seg.Valid) (depth : Nat)
    (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start : Nat} {before : Native}
    (memory : Represents (read before) layout codec seg) (point : At image before base start)
    (controls : Controls before) (code : Placed image layout (operands seg depth) start)
    (input : lookup before 3 = some layout.operands.pointer) (output : lookup before 6 = some layout.header.pointer)
    (data : ∀ slot, read before layout.operands slot (operands seg depth slot))
    (apart : CodeApart image base (written layout (operands seg depth))) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches (chooseCost (operands seg depth) + 2)).run before = .ok () after ∧
      X86StateFrame.Frame clobbers (written layout (operands seg depth)) before after ∧
      Represents (read after) layout codec (cut seg depth) ∧ Nonempty (At image after base (start + 50)) := by
  obtain ⟨after, ran, effect, height, high, finish⟩ :=
    fetched layout _ other extra vector point controls code input output data apart
  refine ⟨after, ran, effect, memory.after_cut valid depth height high ?_ ?_, finish⟩
  · intro i v old
    exact Reads.preserved old effect (apart_writes layout.separateHandles _ i)
  · intro i v old
    exact Reads.preserved old effect (apart_writes layout.separateArena _ i)

end Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory.X86
