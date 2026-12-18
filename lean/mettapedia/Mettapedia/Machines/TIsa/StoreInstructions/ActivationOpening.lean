module

public import Mettapedia.Machines.TIsa.StoreInstructions.FiringLoop
public import Mettapedia.Machines.TIsa.ContextualActivations
public import Mettapedia.Machines.TIsa.FrameWords

/-!
# Opening a firing's activation at its commit

A firing's activation (`ContextualActivations`) has private slots, which hold their own addresses,
and captured slots, which hold the addresses of the cells of the occurrences the firing reads. This
module gives the t-ISA code that opens the activation at the firing's commit, inside the compiled
firing loop, and proves that it writes exactly the frame `openFrame` writes.

**The cell table.** The cell of the identity `o` is the word at `base + 8 · o` of a cell region
(`cellAt`). The store allocates identities from a counter and never reuses one, so an
identity-indexed table gives every identity its own cell for the whole run. A captured slot's word is
formed by `ADDR` over the cell region's capability, with the identity as the index at scale `8`; the
region has room for the identity when `8 · o + 8 ≤ len` (`Celled`). Positions in the store are not
identities: a take moves the occurrences after it, so a table indexed by store position would give
one occurrence different cells at different times (`Controls.positions_are_not_identities`).

**The code** (`opening`), run with the committed match at its level:

* the prelude forms the frame pointer of the fresh activation, the frame region's base from its
  descriptor displaced by the invocation's argument word, and the cell table's base from its
  descriptor (`prelude`); every pointer comes from a capability;
* a private slot: `ADDR` from the frame pointer forms its own address, and a `STORE` writes it
  (`privateCode`);
* a captured slot: `read` gives the identity of the occurrence the match reads there, `ADDR` over the
  cell table forms its cell, and a `STORE` writes it (`capturedCode`).

The code uses three registers (`frameReg`, `cellReg`, `wordReg`), which the search does not read
again after a commit.

* `opening_opens`: run from a state whose match at the level is committed, with coherent
  descriptors, the fresh frame's offset as the argument, room for the frame and cells for the
  identities it reads, the code writes exactly the memory `openFrame` writes, with the cell table as
  the captured cells, and keeps the store, the matches, the regions, the frame, the allowance, the
  receipt and every register but its three.
* `opening_closes`: followed by `endSearch`, the code closes the commit (`FiringLoop.Closing`), with
  the frame `openFrame` writes from the invocation's entry.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ActivationOpening

open SourceSyntax Derivation ContextualActivations PreparedFrameAccess
open Mettapedia.Logic.LP (ScopedVar)

universe u v w

/-! ## The cell table -/

/-- **The cell of an identity**: the word at `base + 8 · o` of the cell table. -/
def cellAt (base o : ℕ) : ℕ := base + 8 * o

/-- The identities the cell table of a region has room for. -/
def Celled (cells : Region) (state : WordExecution.State) (o : ℕ) : Prop :=
  8 * o + 8 ≤ (state.regions cells).length.toNat

instance (cells : Region) (state : WordExecution.State) (o : ℕ) : Decidable (Celled cells state o) :=
  inferInstanceAs (Decidable (_ ≤ _))

theorem cellAt_injective (base : ℕ) : Function.Injective (cellAt base) := fun o o' same => by
  unfold cellAt at same
  omega

/-! ## The code -/

/-- The frame word holding the invocation's first argument. -/
def argumentSlot : Fin 24 := 22

/-- The register holding the frame pointer of the activation being opened. -/
def frameReg : Reg := 9

/-- The register holding the base of the cell table. -/
def cellReg : Reg := 10

/-- The register holding the word written into a slot. -/
def wordReg : Reg := 11

/-- **The prelude**: the frame pointer of the fresh activation, the frame region's base displaced by
the invocation's argument, and the base of the cell table. -/
def prelude (frames : Frames) (cells : Region) : Stmt :=
  .seq (.instruction (.loadFrame .pointer frameReg (FrameWords.pointerSlot frames.region)))
    (.seq (.instruction (.loadFrame .u64 wordReg argumentSlot))
      (.seq (.instruction (.address frames.region frameReg frameReg (some wordReg) 0 0))
        (.instruction (.loadFrame .pointer cellReg (FrameWords.pointerSlot cells)))))

/-- The displacement of a slot from the frame pointer. -/
def slotOffset (frames : Frames) (slot : ℕ) : BitVec 32 :=
  .ofNat 32 (slotByte (frames.convention frameReg) slot)

/-- Store the word register into a slot of the frame. -/
def storeWord (frames : Frames) (slot : ℕ) : Stmt :=
  .instruction (.store .word64 frames.region frameReg (slotOffset frames slot) wordReg)

/-- **A private slot**: its own address, formed from the frame pointer, into the slot. -/
def privateCode (frames : Frames) (slot : ℕ) : Stmt :=
  .seq (.instruction (.address frames.region wordReg frameReg none 0 (slotOffset frames slot)))
    (storeWord frames slot)

/-- **A captured slot**, the identity in the word register: its cell in the cell table, into the
slot. -/
def capturedCode (frames : Frames) (cells : Region) (slot : ℕ) : Stmt :=
  .seq (.instruction (.address cells wordReg cellReg (some wordReg) 3 0)) (storeWord frames slot)

variable {T : Type u} {V : Type v} {B : Type w}

/-- The code of one slot of an activation with `names` private slots, the committed match at
`level`: a private slot, or the cell of the identity of the occurrence the match reads there. -/
def slotCode (frames : Frames) (cells : Region) (level names slot : ℕ) : Source T :=
  if slot < names then (privateCode frames slot).toStore
  else .seq (.instruction (.transform (.read level (slot - names) wordReg)))
    (capturedCode frames cells slot).toStore

/-- The code of listed slots, in order. -/
def slotsCode (frames : Frames) (cells : Region) (level names : ℕ) : List ℕ → Source T
  | [] => .skip
  | slot :: rest => .seq (slotCode frames cells level names slot) (slotsCode frames cells level names rest)

/-- **The opening of a firing's activation** with `names` private slots and `reads` captured slots,
the committed match at `level`. -/
def opening (frames : Frames) (cells : Region) (level names reads : ℕ) : Source T :=
  .seq (prelude frames cells).toStore (slotsCode frames cells level names (List.range (names + reads)))

/-! ## Word-level steps -/

open WordExecution in
/-- `ADDR` with an index register, without displacement, inside its region, forms the indexed
address. -/
theorem address_indexed (state : WordExecution.State) (region : Region) (destination pointer index : Reg)
    (scale : Fin 4) (live : (state.regions region).mode ≠ .absent)
    (valid : (state.regions region).base.toNat + (state.regions region).length.toNat < 2 ^ 64)
    (lower : (state.regions region).base.toNat ≤ (state.registers pointer).toNat)
    (upper : (state.registers pointer).toNat + (state.registers index).toNat * 2 ^ scale.val ≤
      (state.regions region).base.toNat + (state.regions region).length.toNat) :
    WordExecution.execute state (.instruction (.address region destination pointer (some index) scale 0)) =
      .continuing (state.write destination
        (.ofNat 64 ((state.registers pointer).toNat + (state.registers index).toNat * 2 ^ scale.val))) := by
  apply AddressWindow.address_step_some live
  have rangeValid : (AddressWindow.granted (state.regions region)).valid64 = true := by
    change decide (_ ∧ _) = true
    exact decide_eq_true ⟨(state.regions region).base.isLt, by
      simp only [AddressWindow.granted, ByteRange.stop]
      omega⟩
  have zero : (0 : BitVec 32).toInt = 0 := by decide
  generalize hk : (state.registers index).toNat * 2 ^ scale.val = k at upper ⊢
  have scaled : (state.registers index).toNat * 2 ^ scale.val < 2 ^ 64 := by omega
  have scaleSmall := scale.isLt
  apply (MemoryInstructions.address?_iff _ _ _ _ _ _).mpr
  refine ⟨(state.registers pointer).toNat + k, ?_, ?_⟩
  · apply (checkedAddress?_iff _ _ _ _ _ _).mpr
    refine ⟨?_, ?_⟩
    · simp only [AddressAdmitted, rangeValid, true_and]
      simp only [AddressWindow.granted, ByteRange.stop, addressTarget, addressSum, Option.map_some,
        Option.getD_some]
      rw [hk]
      omega
    · simp only [addressTarget, addressSum, Option.map_some, Option.getD_some]
      rw [hk]
      omega
  · apply (checkedAddress?_iff _ _ _ _ _ _).mpr
    refine ⟨?_, ?_⟩
    · simp only [AddressAdmitted, rangeValid, true_and]
      simp only [AddressWindow.granted, ByteRange.stop, addressTarget, addressSum, pow_zero, mul_one, zero]
      omega
    · simp only [addressTarget, addressSum, zero_mul, zero]
      omega

/-- A frame word loads as a pointer or a word unchanged. -/
theorem loadFrame_word (state : WordExecution.State) (ty : TypeTag) (notBoolean : ty ≠ .boolean)
    (destination : Reg) (slot : Fin 24) (normal : ScalarInstructions.normalize ty (state.frameWord slot) =
      state.frameWord slot) :
    WordExecution.execute state (.instruction (.loadFrame ty destination slot)) =
      .continuing (state.write destination (state.frameWord slot)) := by
  rw [WordExecution.execute_instruction]
  have checked : MemoryInstructions.checkedWord ty (state.frameWord slot) = some (state.frameWord slot) := by
    simp only [MemoryInstructions.checkedWord, ScalarInstructions.boolInputs, normal]
    cases ty <;> simp_all
  simp only [WordExecution.instruction, checked]

/-- **The prelude** points the frame register at the frame at `offset` and the cell register at the
cell table, and changes nothing but its three registers. -/
theorem prelude_executes {frames : Frames} {cells : Region} {state : WordExecution.State} {offset : ℕ}
    (coherent : FrameWords.Coherent state) (argument : state.frame argumentSlot = BitVec.ofNat 64 offset)
    (room : WordExecution.Usable (state.regions frames.region) offset) :
    ∃ after, WordExecution.execute state (prelude frames cells) = .continuing after ∧
      after.memory = state.memory ∧ after.regions = state.regions ∧ after.frame = state.frame ∧
      after.budget = state.budget ∧ after.spent = state.spent ∧
      (after.registers frameReg).toNat = (state.regions frames.region).base.toNat + offset ∧
      after.registers cellReg = (state.regions cells).base ∧
      ∀ r, r ≠ frameReg → r ≠ cellReg → r ≠ wordReg → after.registers r = state.registers r := by
  have enough := room.enough
  have fits := room.fits
  have small : offset < 2 ^ 64 := by omega
  obtain ⟨framePointer, _⟩ := FrameWords.descriptor_words state coherent frames.region
  obtain ⟨cellPointer, _⟩ := FrameWords.descriptor_words state coherent cells
  have argumentWord : state.frameWord argumentSlot = BitVec.ofNat 64 offset := by
    simp only [WordExecution.State.frameWord, argumentSlot]
    exact argument
  -- the frame region's base
  let first := state.write frameReg (state.regions frames.region).base
  have loadFirst : WordExecution.execute state
      (.instruction (.loadFrame .pointer frameReg (FrameWords.pointerSlot frames.region))) = .continuing first := by
    rw [loadFrame_word state .pointer (by decide) frameReg _ rfl, framePointer]
  -- the argument
  let second := first.write wordReg (BitVec.ofNat 64 offset)
  have loadSecond : WordExecution.execute first (.instruction (.loadFrame .u64 wordReg argumentSlot)) =
      .continuing second := by
    rw [loadFrame_word first .u64 (by decide) wordReg _ rfl]
    change Structured.Flow.continuing (first.write wordReg (state.frameWord argumentSlot)) = _
    rw [argumentWord]
  -- the frame pointer
  have formed : WordExecution.execute second
      (.instruction (.address frames.region frameReg frameReg (some wordReg) 0 0)) =
      .continuing (second.write frameReg
        (.ofNat 64 ((state.regions frames.region).base.toNat + offset))) := by
    have pointerValue : (second.registers frameReg).toNat = (state.regions frames.region).base.toNat := by
      simp [second, first, WordExecution.State.write, frameReg, wordReg]
    have small' : offset < 18446744073709551616 := small
    have indexValue : (second.registers wordReg).toNat = offset := by
      simp [second, WordExecution.State.write, Nat.mod_eq_of_lt small']
    have address := address_indexed second frames.region frameReg frameReg wordReg 0
      (by change (state.regions frames.region).mode ≠ .absent; rw [room.writable]; decide)
      (by change (state.regions frames.region).base.toNat + (state.regions frames.region).length.toNat < 2 ^ 64
          exact fits)
      (by rw [pointerValue]; rfl)
      (by
        rw [pointerValue, indexValue]
        change _ ≤ (state.regions frames.region).base.toNat + (state.regions frames.region).length.toNat
        simp only [Fin.val_zero, pow_zero, mul_one]
        omega)
    rw [address, pointerValue, indexValue]
    simp only [Fin.val_zero, pow_zero, mul_one]
  let third := second.write frameReg (.ofNat 64 ((state.regions frames.region).base.toNat + offset))
  -- the cell table's base
  let fourth := third.write cellReg (state.regions cells).base
  have loadFourth : WordExecution.execute third
      (.instruction (.loadFrame .pointer cellReg (FrameWords.pointerSlot cells))) = .continuing fourth := by
    rw [loadFrame_word third .pointer (by decide) cellReg _ rfl]
    have same : third.frameWord (FrameWords.pointerSlot cells) = state.frameWord (FrameWords.pointerSlot cells) := rfl
    rw [same, cellPointer]
  refine ⟨fourth, ?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [prelude, WordExecution.execute_seq, loadFirst]
    change WordExecution.execute first _ = _
    rw [WordExecution.execute_seq, loadSecond]
    change WordExecution.execute second _ = _
    rw [WordExecution.execute_seq, formed]
    exact loadFourth
  · have different : frameReg ≠ cellReg := by decide
    change (Function.update third.registers cellReg (state.regions cells).base frameReg).toNat = _
    rw [Function.update_of_ne different]
    change (Function.update second.registers frameReg
      (BitVec.ofNat 64 ((state.regions frames.region).base.toNat + offset)) frameReg).toNat = _
    rw [Function.update_self, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · simp [fourth, WordExecution.State.write]
  · intro r one two three
    simp [fourth, third, second, first, WordExecution.State.write, one, two, three]

/-- **A private slot's code** writes the slot's own address into it. -/
theorem privateCode_executes {frames : Frames} {state : WordExecution.State} {offset width slot : ℕ}
    (layout : FrameLayout (frames.convention frameReg) state offset width) (inside : slot < width) :
    WordExecution.execute state (privateCode frames slot) = .continuing
      ((state.write wordReg (.ofNat 64 (frameAddress (frames.convention frameReg) state offset
          (slotByte (frames.convention frameReg) slot)))).store
        (frameAddress (frames.convention frameReg) state offset (slotByte (frames.convention frameReg) slot))
        (.ofNat 64 (frameAddress (frames.convention frameReg) state offset
          (slotByte (frames.convention frameReg) slot)))) := by
  have enough : offset + 8 * (frames.metadata + width) ≤ (state.regions frames.region).length.toNat :=
    layout.frames.enough
  have fits : (state.regions frames.region).base.toNat + (state.regions frames.region).length.toNat < 2 ^ 64 :=
    layout.frames.fits
  have writable : (state.regions frames.region).mode = .readWrite := layout.frames.writable
  have pointer : (state.registers frameReg).toNat = (state.regions frames.region).base.toNat + offset :=
    layout.pointer
  have short : 8 * (frames.metadata + width) < 2 ^ 31 := layout.displacementFits
  have within := PreparedFrames.registerByte_inside frames.metadata (⟨slot, inside⟩ : Fin width)
  let word : Word := .ofNat 64 (frameAddress (frames.convention frameReg) state offset
    (slotByte (frames.convention frameReg) slot))
  have address : WordExecution.execute state
      (.instruction (.address frames.region wordReg frameReg none 0 (slotOffset frames slot))) =
      .continuing (state.write wordReg word) := by
    have formed := address_displaced state frames.region wordReg frameReg
      (slotByte (frames.convention frameReg) slot) (by rw [writable]; decide) fits
      (by rw [pointer]; omega)
      (by
        rw [pointer]
        simp only [slotByte, Frames.convention] at within ⊢
        omega)
      (by
        simp only [slotByte, Frames.convention] at within ⊢
        omega)
    rw [show slotOffset frames slot = .ofNat 32 (slotByte (frames.convention frameReg) slot) from rfl, formed,
      pointer]
    rfl
  have layout' : FrameLayout (frames.convention frameReg) (state.write wordReg word) offset width :=
    ⟨layout.frames, by
      change (Function.update state.registers wordReg word frameReg).toNat = _
      rw [Function.update_of_ne (by decide)]
      exact layout.pointer, layout.alignedOffset, layout.displacementFits⟩
  have stored := WordExecution.store_qword (state.write wordReg word) frames.region frameReg wordReg
    (slotOffset frames slot) _ layout'.frames.writable
    (layout'.access (slotByte (frames.convention frameReg) slot) within)
  have written : (state.write wordReg word).registers wordReg = word := by
    simp [WordExecution.State.write]
  rw [privateCode, WordExecution.execute_seq, address]
  simp only [Structured.Flow.thenContinue, storeWord, WordExecution.execute_instruction, stored, written]
  rfl

/-- **A captured slot's code**, the identity `o` in the word register, writes the address of its cell
into the slot. -/
theorem capturedCode_executes {frames : Frames} {cells : Region} {state : WordExecution.State}
    {offset width slot o : ℕ} (layout : FrameLayout (frames.convention frameReg) state offset width)
    (inside : slot < width) (live : (state.regions cells).mode ≠ .absent)
    (valid : (state.regions cells).base.toNat + (state.regions cells).length.toNat < 2 ^ 64)
    (base : state.registers cellReg = (state.regions cells).base)
    (identity : state.registers wordReg = BitVec.ofNat 64 o) (celled : Celled cells state o) :
    WordExecution.execute state (capturedCode frames cells slot) = .continuing
      ((state.write wordReg (.ofNat 64 (cellAt (state.regions cells).base.toNat o))).store
        (frameAddress (frames.convention frameReg) state offset (slotByte (frames.convention frameReg) slot))
        (.ofNat 64 (cellAt (state.regions cells).base.toNat o))) := by
  unfold Celled at celled
  have small : o < 2 ^ 64 := by omega
  have within := PreparedFrames.registerByte_inside (frames.convention frameReg).metadata (⟨slot, inside⟩ : Fin width)
  have three : (3 : Fin 4).val = 3 := rfl
  have address := address_indexed state cells wordReg cellReg wordReg 3 live valid
    (by rw [base])
    (by
      rw [base, identity, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, three]
      omega)
  let word : Word := .ofNat 64 (cellAt (state.regions cells).base.toNat o)
  have formedWord : (BitVec.ofNat 64 ((state.registers cellReg).toNat + (state.registers wordReg).toNat * 2 ^ (3 : Fin 4).val) :
      Word) = word := by
    rw [base, identity, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, three]
    simp only [word, cellAt]
    congr 1
    omega
  have layout' : FrameLayout (frames.convention frameReg) (state.write wordReg word) offset width :=
    ⟨layout.frames, by
      change (Function.update state.registers wordReg word frameReg).toNat = _
      rw [Function.update_of_ne (by decide)]
      exact layout.pointer, layout.alignedOffset, layout.displacementFits⟩
  have stored := WordExecution.store_qword (state.write wordReg word) frames.region frameReg wordReg
    (slotOffset frames slot) _ layout'.frames.writable
    (layout'.access (slotByte (frames.convention frameReg) slot) within)
  have written : (state.write wordReg word).registers wordReg = word := by
    simp [WordExecution.State.write]
  rw [capturedCode, WordExecution.execute_seq, address, formedWord]
  simp only [Structured.Flow.thenContinue, storeWord, WordExecution.execute_instruction]
  rw [stored, written]
  rfl

/-! ## The opening in the store profile -/

theorem write_write (state : WordExecution.State) (r : Reg) (a b : Word) :
    (state.write r a).write r b = state.write r b := by
  simp [WordExecution.State.write]

/-- The layout of an activation with private slots `names` capturing the occurrences a match reads:
its private slots, then one captured slot per read occurrence. -/
theorem activation_length {Local : Type} (names : List Local) (m : Match V B) :
    (names.map Sum.inl ++ m.read.map Sum.inr).length = names.length + m.read.length := by
  simp

/-- A frame layout carries over to a state with the same regions and frame pointer. -/
theorem frameLayout_congr {frames : Frames} {state state' : WordExecution.State} {offset width : ℕ}
    (layout : FrameLayout (frames.convention frameReg) state offset width)
    (regions : state'.regions = state.regions)
    (pointer : state'.registers frameReg = state.registers frameReg) :
    FrameLayout (frames.convention frameReg) state' offset width :=
  ⟨by rw [show (frames.convention frameReg).region = frames.region from rfl, regions]; exact layout.frames,
    by
      change (state'.registers frameReg).toNat = (state'.regions frames.region).base.toNat + offset
      rw [pointer, regions]
      exact layout.pointer,
    layout.alignedOffset, layout.displacementFits⟩

section Store

variable [DecidableEq V] (M : Matcher T V B)

/-- **One slot's code** writes the word of the slot's opened identity into its cell: a private slot
its own address, a captured slot the cell of the identity the match reads there. Only the word
register and the slot's cell change. -/
theorem slotCode_executes {Local : Type} {frames : Frames} {cells : Region} {level scope cellBase : ℕ}
    {names : List Local} {m : Match V B} {st : State V B}
    (current : st.levels level = m)
    (layout : FrameLayout (frames.convention frameReg) st.machine (frames.offsets scope)
      (names.map Sum.inl ++ m.read.map Sum.inr).length)
    (live : (st.machine.regions cells).mode ≠ .absent)
    (valid : (st.machine.regions cells).base.toNat + (st.machine.regions cells).length.toNat < 2 ^ 64)
    (atBase : (st.machine.regions cells).base.toNat = cellBase)
    (base : st.machine.registers cellReg = (st.machine.regions cells).base)
    (celled : ∀ o ∈ m.read, Celled cells st.machine o)
    (slot : Fin (names.map Sum.inl ++ m.read.map Sum.inr).length) :
    execute M st (slotCode frames cells level names.length slot.val) = .continuing
      { st with
        machine := (st.machine.write wordReg
            (wordOf frames (cellAt cellBase) st.machine
              (identityAt (names.map Sum.inl ++ m.read.map Sum.inr) scope slot))).store
          (cellOf frames (cellAt cellBase) st.machine (.inl (ScopedVar.at scope slot)))
          (wordOf frames (cellAt cellBase) st.machine
            (identityAt (names.map Sum.inl ++ m.read.map Sum.inr) scope slot)) } := by
  have whole : slot.val < names.length + m.read.length :=
    lt_of_lt_of_eq slot.isLt (activation_length names m)
  by_cases privateSlot : slot.val < names.length
  · have located : (names.map Sum.inl ++ m.read.map Sum.inr)[slot] = .inl names[slot.val] := by
      simp [Fin.getElem_fin, privateSlot]
    have identity : identityAt (names.map Sum.inl ++ m.read.map Sum.inr) scope slot =
        .inl (ScopedVar.at scope slot) := by
      simp only [identityAt, openedAt, located]
    simp only [slotCode, privateSlot, ↓reduceIte]
    have run := execute_ofTIsa M st (privateCode frames slot) st.machine
    rw [show ({st with machine := st.machine} : State V B) = st from rfl] at run
    rw [run, privateCode_executes layout slot.isLt, Flow.lift_continuing, identity]
    rfl
  · have capturedSlot : slot.val - names.length < m.read.length := by omega
    have located : (names.map Sum.inl ++ m.read.map Sum.inr)[slot] =
        .inr m.read[slot.val - names.length] := by
      simp [Fin.getElem_fin, List.getElem_append, privateSlot]
    have identity : identityAt (names.map Sum.inl ++ m.read.map Sum.inr) scope slot =
        .inr m.read[slot.val - names.length] := by
      simp only [identityAt, openedAt, located]
    let o := m.read[slot.val - names.length]
    have found : (st.levels level).read[slot.val - names.length]? = some o := by
      rw [current]
      exact List.getElem?_eq_getElem capturedSlot
    have isCelled : Celled cells st.machine o := celled o (List.getElem_mem capturedSlot)
    simp only [slotCode, privateSlot, ↓reduceIte, execute_seq]
    have readRun : execute M st (.instruction (.transform (.read level (slot.val - names.length) wordReg))) =
        .continuing (st.write wordReg (BitVec.ofNat 64 o)) :=
      read_execute (StoreProfile.ground M) st level (slot.val - names.length) wordReg found
    rw [readRun]
    simp only [Structured.Flow.thenContinue]
    have run := execute_ofTIsa M st (capturedCode frames cells slot) (st.machine.write wordReg (BitVec.ofNat 64 o))
    change execute M {st with machine := st.machine.write wordReg (BitVec.ofNat 64 o)} _ = _
    rw [run]
    have keepsFrame : (st.machine.write wordReg (BitVec.ofNat 64 o)).registers frameReg =
        st.machine.registers frameReg :=
      Function.update_of_ne (show frameReg ≠ wordReg by decide) (BitVec.ofNat 64 o) st.machine.registers
    have keepsCell : (st.machine.write wordReg (BitVec.ofNat 64 o)).registers cellReg =
        st.machine.registers cellReg :=
      Function.update_of_ne (show cellReg ≠ wordReg by decide) (BitVec.ofNat 64 o) st.machine.registers
    have layout' := frameLayout_congr (state' := st.machine.write wordReg (BitVec.ofNat 64 o)) layout rfl
      keepsFrame
    rw [capturedCode_executes layout' slot.isLt live valid (keepsCell.trans base)
      (by simp [WordExecution.State.write]) isCelled,
      Flow.lift_continuing, identity, write_write]
    simp only [wordOf, cellOf]
    change _ = Structured.Flow.continuing
      { st with
        machine := (st.machine.write wordReg (BitVec.ofNat 64 (cellAt cellBase o))).store _ _ }
    rw [← atBase]
    rfl

/-- **The slots' code** writes exactly what `writeSlots` writes, and changes no register but the word
register. -/
theorem slotsCode_executes {Local : Type} {frames : Frames} {cells : Region} {level scope cellBase : ℕ}
    {names : List Local} {m : Match V B} (st : State V B)
    (current : st.levels level = m)
    (layout : FrameLayout (frames.convention frameReg) st.machine (frames.offsets scope)
      (names.map Sum.inl ++ m.read.map Sum.inr).length)
    (live : (st.machine.regions cells).mode ≠ .absent)
    (valid : (st.machine.regions cells).base.toNat + (st.machine.regions cells).length.toNat < 2 ^ 64)
    (atBase : (st.machine.regions cells).base.toNat = cellBase)
    (base : st.machine.registers cellReg = (st.machine.regions cells).base)
    (celled : ∀ o ∈ m.read, Celled cells st.machine o) :
    ∀ (slots : List (Fin (names.map Sum.inl ++ m.read.map Sum.inr).length)) (cur : State V B),
      cur.levels = st.levels → cur.machine.regions = st.machine.regions →
      cur.machine.registers frameReg = st.machine.registers frameReg →
      cur.machine.registers cellReg = st.machine.registers cellReg →
      ∃ after, execute M cur (slotsCode frames cells level names.length (slots.map Fin.val)) =
          .continuing after ∧
        after.machine.memory = (writeSlots frames (cellAt cellBase) (names.map Sum.inl ++ m.read.map Sum.inr)
          scope slots cur.machine).memory ∧
        after.store = cur.store ∧ after.levels = cur.levels ∧ after.machine.regions = cur.machine.regions ∧
        after.machine.frame = cur.machine.frame ∧ after.machine.budget = cur.machine.budget ∧
        after.machine.spent = cur.machine.spent ∧
        ∀ r, r ≠ wordReg → after.machine.registers r = cur.machine.registers r
  | [], cur, _, _, _, _ =>
      ⟨cur, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | slot :: rest, cur, levels, regions, framePointer, cellPointer => by
      have curLayout := frameLayout_congr layout regions framePointer
      have step := slotCode_executes M (cells := cells) (cellBase := cellBase) (scope := scope)
        (by rw [levels]; exact current) curLayout
        (by rw [regions]; exact live) (by rw [regions]; exact valid) (by rw [regions]; exact atBase)
        (by rw [cellPointer, base, regions]) (by
          intro o member
          unfold Celled
          rw [regions]
          exact celled o member) slot
      let word := wordOf frames (cellAt cellBase) cur.machine
        (identityAt (names.map Sum.inl ++ m.read.map Sum.inr) scope slot)
      let next : State V B :=
        { cur with
          machine := (cur.machine.write wordReg word).store
            (cellOf frames (cellAt cellBase) cur.machine (.inl (ScopedVar.at scope slot))) word }
      obtain ⟨after, ran, memory, store, levels', regions', frame, budget, spent, registers⟩ :=
        slotsCode_executes st current layout live valid atBase base celled rest next levels regions
          (by
            change Function.update cur.machine.registers wordReg word frameReg = _
            rw [Function.update_of_ne (by decide), framePointer])
          (by
            change Function.update cur.machine.registers wordReg word cellReg = _
            rw [Function.update_of_ne (by decide), cellPointer])
      refine ⟨after, ?_, ?_, store, levels', regions', frame, budget, spent, fun r other => ?_⟩
      · simp only [List.map_cons, slotsCode, execute_seq]
        rw [step]
        exact ran
      · rw [memory]
        exact writeSlots_congr rest rfl rfl
      · rw [registers r other]
        exact Function.update_of_ne other _ _

/-- **t-ISA opens a firing's activation at its commit**: with the committed match at its level, run
from a state with coherent descriptors, the fresh frame's offset as the argument, room for the frame
and cells for the identities the match reads, the opening writes exactly the memory `openFrame`
writes, with the cell table as the captured cells, and keeps the store, the matches, the regions, the
frame, the allowance, the receipt and every register but its three. -/
theorem opening_opens {Local : Type} {frames : Frames} {cells : Region} {level scope : ℕ}
    {names : List Local} {m : Match V B} (st : State V B) (reads : ℕ)
    (current : st.levels level = m) (readLength : m.read.length = reads)
    (coherent : FrameWords.Coherent st.machine)
    (argument : st.machine.frame argumentSlot = BitVec.ofNat 64 (frames.offsets scope))
    (room : WordExecution.Usable (st.machine.regions frames.region)
      (frames.offsets scope + frameBytes frames (names.map Sum.inl ++ m.read.map Sum.inr)))
    (aligned : frames.offsets scope % 8 = 0)
    (short : frameBytes frames (names.map Sum.inl ++ m.read.map Sum.inr) < 2 ^ 31)
    (live : (st.machine.regions cells).mode ≠ .absent)
    (valid : (st.machine.regions cells).base.toNat + (st.machine.regions cells).length.toNat < 2 ^ 64)
    (celled : ∀ o ∈ m.read, Celled cells st.machine o) :
    ∃ after, execute M st (opening frames cells level names.length reads) = .continuing after ∧
      after.machine.memory = (openFrame frames (cellAt (st.machine.regions cells).base.toNat)
        (names.map Sum.inl ++ m.read.map Sum.inr) scope st.machine).memory ∧
      after.store = st.store ∧ after.levels = st.levels ∧ after.machine.regions = st.machine.regions ∧
      after.machine.frame = st.machine.frame ∧ after.machine.budget = st.machine.budget ∧
      after.machine.spent = st.machine.spent ∧
      ∀ r, r ≠ frameReg → r ≠ cellReg → r ≠ wordReg → after.machine.registers r = st.machine.registers r := by
  have enough := room.enough
  have room' : WordExecution.Usable (st.machine.regions frames.region) (frames.offsets scope) :=
    ⟨room.writable, room.aligned, by omega, room.fits⟩
  obtain ⟨pre, prelude_ran, memory, regions, frame, budget, spent, framePointer, cellPointer, others⟩ :=
    prelude_executes (cells := cells) coherent argument room'
  let st₁ : State V B := {st with machine := pre}
  have layout : FrameLayout (frames.convention frameReg) pre (frames.offsets scope)
      (names.map Sum.inl ++ m.read.map Sum.inr).length :=
    ⟨by rw [show (frames.convention frameReg).region = frames.region from rfl, regions]; exact room,
      by
        change (pre.registers frameReg).toNat = (pre.regions frames.region).base.toNat + frames.offsets scope
        rw [regions]
        exact framePointer,
      aligned, short⟩
  obtain ⟨after, ran, written, store, levels, regions', frame', budget', spent', registers⟩ :=
    slotsCode_executes M (cells := cells) (cellBase := (st.machine.regions cells).base.toNat) st₁ current layout
      (by change (pre.regions cells).mode ≠ .absent; rw [regions]; exact live)
      (by change (pre.regions cells).base.toNat + (pre.regions cells).length.toNat < 2 ^ 64
          rw [regions]; exact valid)
      (by change (pre.regions cells).base.toNat = _; rw [regions])
      (by change pre.registers cellReg = (pre.regions cells).base; rw [cellPointer, regions])
      (by
        intro o member
        unfold Celled
        change _ ≤ (pre.regions cells).length.toNat
        rw [regions]
        exact celled o member)
      (List.finRange (names.map Sum.inl ++ m.read.map Sum.inr).length) st₁ rfl rfl rfl rfl
  have codeList : List.range (names.length + reads) =
      (List.finRange (names.map Sum.inl ++ m.read.map Sum.inr).length).map Fin.val := by
    rw [List.map_coe_finRange_eq_range, activation_length, readLength]
  refine ⟨after, ?_, ?_, store, levels, regions'.trans regions, frame'.trans frame, budget'.trans budget,
    spent'.trans spent, fun r one two three => ?_⟩
  · rw [opening, execute_seq]
    have run := execute_ofTIsa M st (prelude frames cells) st.machine
    rw [show ({st with machine := st.machine} : State V B) = st from rfl] at run
    rw [run, prelude_ran, Flow.lift_continuing]
    simp only [Structured.Flow.thenContinue]
    rw [codeList]
    exact ran
  · rw [written]
    exact writeSlots_congr _ regions memory
  · rw [registers r three]
    exact others r one two three

/-- **The opening at the commit, followed by `endSearch`, closes the commit**: from the
invocation's entry it leaves the frame `openFrame` writes there, with the cell table as the captured
cells. -/
theorem opening_closes {Local : Type} (frames : Frames) (cells : Region) (level scope : ℕ)
    (names : List Local) (m : Match V B) (reads : ℕ) (entry : WordExecution.State)
    (readLength : m.read.length = reads) (coherent : FrameWords.Coherent entry)
    (argument : entry.frame argumentSlot = BitVec.ofNat 64 (frames.offsets scope))
    (room : WordExecution.Usable (entry.regions frames.region)
      (frames.offsets scope + frameBytes frames (names.map Sum.inl ++ m.read.map Sum.inr)))
    (aligned : frames.offsets scope % 8 = 0)
    (short : frameBytes frames (names.map Sum.inl ++ m.read.map Sum.inr) < 2 ^ 31)
    (live : (entry.regions cells).mode ≠ .absent)
    (valid : (entry.regions cells).base.toNat + (entry.regions cells).length.toNat < 2 ^ 64)
    (celled : ∀ o ∈ m.read, Celled cells entry o) :
    Closing M entry (.seq (opening frames cells level names.length reads) endSearch) level m
      (openFrame frames (cellAt (entry.regions cells).base.toNat) (names.map Sum.inl ++ m.read.map Sum.inr)
        scope entry).memory := by
  intro st current parts
  have coherent' : FrameWords.Coherent st.machine := by
    intro region
    rw [parts.frame, parts.regions]
    exact coherent region
  obtain ⟨opened, ran, memory, store, _, regions, frame, budget, spent, _⟩ :=
    opening_opens M (frames := frames) (cells := cells) (names := names) st reads current readLength coherent'
      (by rw [parts.frame]; exact argument) (by rw [parts.regions]; exact room) aligned short
      (by rw [parts.regions]; exact live) (by rw [parts.regions]; exact valid)
      (by
        intro o member
        unfold Celled
        rw [parts.regions]
        exact celled o member)
  refine ⟨opened.write flagReg 0, ?_, store, ?_, budget, spent, regions, frame, ?_⟩
  · rw [execute_seq, ran]
    rfl
  · simp [State.write, WordExecution.State.write]
  · change opened.machine.memory = _
    rw [memory, parts.regions]
    exact writeSlots_congr _ parts.regions parts.memory

end Store

namespace Controls

/-- The position of the occurrence with an identity, in the store's order. -/
def positionOf (s : Store ℕ) (o : ℕ) : Option ℕ := s.occurrences.findIdx? (·.1 = o)

/-- Two occurrences, with identities 0 and 1. -/
def twoOccurrences : Store ℕ := ⟨[(0, 7), (1, 7)], 2⟩

/-- **Positions are not identities**: taking occurrence 0 moves occurrence 1 from position 1 to
position 0, the position occurrence 0 had. A cell table indexed by position would give occurrence 1
two cells over time, so two activations capturing it would not share its cell, and would give
occurrences 0 and 1 the same cell. The identity-indexed table gives each identity one cell, and
distinct identities distinct cells. -/
theorem positions_are_not_identities :
    positionOf twoOccurrences 1 = some 1 ∧ positionOf (twoOccurrences.remove 0) 1 = some 0 ∧
      positionOf twoOccurrences 0 = some 0 ∧ cellAt 0 0 ≠ cellAt 0 1 := by
  decide

end Controls

end Mettapedia.Machines.TIsa.StoreInstructions.ActivationOpening
