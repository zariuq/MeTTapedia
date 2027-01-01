module

public import Mettapedia.Machines.TIsa.Cursors.PostingIntersection

/-!
# A column of values beside a window of keys

A relation that is sorted by one of its columns stands in memory as two arrays of the same
length: the keys, which a window holds, and beside them the values. `Column` says where the
values are. The header of the window gets a fourth word for them, the address of the word in
front of the first value. A header whose position is just behind entry `i` then finds the
value of entry `i` with this position as the index, and no subtraction is needed.

Three blocks of code are proved here, for any header register:

* `step_fetched`: 57 bytes choose a header and make one step of its cursor. The entry comes in
  `r10`, or control goes to the place for no entry.
* `equal_fetched`, `different_fetched`: 9 bytes compare the entry in `r10` with a key in `rbp`
  and go one of two ways.
* `value_fetched`: 25 bytes fetch the value of the entry that the header has just passed.

None of them asks for an order of the keys.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Cursors

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls CodeApart Reads Cell footprint)
open X86PlacedScalar (Code CompareBranch registerCode)
open X86StateFrame (Frame)
open X86FuelPrefix (fetches fetches_then)
open StoreInstructions
open NativeArenaGeometry (Region)
open NativePostingCursor (Placed postingBase positionReg)
open MemoryBinding (Native)
attribute [local instance] X86Memory.ordinary

/-! ## The column -/

/-- Where the values of a window's entries are: the value of entry `i` is word `front + i + 1`
of `region`, and the header's fourth word is for the address of word `front`. -/
structure Column (p : Place) where
  {length : ℕ}
  region : Region length
  front : ℕ
  room : front + p.window.count < length
  slot : Cell p.header.pointer 24
  values : ℕ → Word

namespace Column

variable {p : Place}

theorem inside (c : Column p) {i : ℕ} (within : i < p.window.count) : c.front + (i + 1) < c.length := by
  have := c.room
  omega

/-- The address and the values are in memory. -/
structure Holds (c : Column p) (state : Native) : Prop where
  address : Reads state c.slot.address (c.region.atWord c.front)
  value : ∀ i, ∀ within : i < p.window.count,
    Reads state ((c.region.wordCell ⟨c.front + (i + 1), c.inside within⟩).cell 0).address (c.values i)

/-- These bytes are neither the column's nor those of its address. -/
structure Spared (c : Column p) (bytes : Finset ℕ) : Prop where
  slot : Disjoint (footprint c.slot.address) bytes
  values : ∀ i : Fin c.length, Disjoint (footprint ((c.region.wordCell i).cell 0).address) bytes

theorem Holds.kept {c : Column p} {before after : Native} {registers : Finset Register} {bytes : Finset ℕ}
    (held : c.Holds before) (frame : Frame registers bytes before after) (spared : c.Spared bytes) : c.Holds after :=
  ⟨held.address.preserved frame spared.slot, fun i within => (held.value i within).preserved frame (spared.values _)⟩

theorem Spared.empty (c : Column p) : c.Spared ∅ := ⟨by simp, by intro; simp⟩

theorem Spared.union {c : Column p} {a b : Finset ℕ} (first : c.Spared a) (second : c.Spared b) : c.Spared (a ∪ b) :=
  ⟨Finset.disjoint_union_right.mpr ⟨first.slot, second.slot⟩,
    fun i => Finset.disjoint_union_right.mpr ⟨first.values i, second.values i⟩⟩

end Column

/-! ## One step of a chosen header -/

abbrev stepClobbers : Finset Register := {.rsi, .rcx, .r8, .rdx, .rax, .r10, .rflags, .rip}
theorem stepClobbers_data : stepClobbers ⊆ dataRegisters := by decide

/-- The instructions of a step: 11 if there is an entry and 6 if there is none. -/
def stepCost (p : Place) (pos : ℕ) : ℕ := if pos < p.window.count then 11 else 6

/-- **Choose a header, then one step of its cursor.** -/
theorem step_fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} (p : Place) {h : Fin 16} {start finished : ℕ}
    (select : Code image start (registerCode 0x89 h 6)) (step : Placed image (start + 3) finished) {before : Native}
    (point : At image before base start) (controls : Controls before) (source : lookup before h = some p.header.pointer)
    (one : lookup before 13 = some 1) {pos : ℕ} (reader : p.Reader pos before) (safe : CodeApart image base p.position)
    (own : ∀ i : Fin p.capacity, Disjoint (footprint ((p.region.wordCell i).cell 0).address) p.position) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches (stepCost p pos)).run before = .ok () after ∧ Frame stepClobbers p.position before after ∧
      match (ordinals p.window)[pos]? with
      | some v => Holds after 10 v ∧ p.Reader (pos + 1) after ∧ Nonempty (At image after base (start + 57))
      | none => p.Reader pos after ∧ Nonempty (At image after base finished) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  have extent := step.extent
  obtain ⟨chosen, selectRun, selectFrame, rsi, ⟨atStep⟩⟩ :=
    X86PlacedRegisterMove.executes (searchHandlers other extra) vector point (by omega) h 6 _ source select
  have through := X86StateFrame.registerOnly selectFrame
  obtain ⟨after, stepRun, stepFrame, reached⟩ := NativePostingCursor.fetched (X86Shift.linkedHandlers other) extra vector
    p.header p.region p.window atStep (controls.transport through (by decide)) step rsi
    ((through.lookup 13 (by decide)).trans one) (reader.kept through (Place.Spared.empty p)) safe own
  have wrote : NativePostingCursor.writes p.header p.window pos ⊆ p.position := by
    unfold NativePostingCursor.writes
    split
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
  have sofar := fetches_then 1 _ before chosen after selectRun stepRun
  refine ⟨after, ?_, (through.trans (stepFrame.mono (Finset.Subset.refl _) wrote)).mono (by decide) (by simp), ?_⟩
  · have total : stepCost p pos = 1 + NativePostingCursor.cost p.window pos := by
      unfold stepCost NativePostingCursor.cost
      split <;> rfl
    rw [total]
    exact sofar
  · unfold NativePostingCursor.Reached at reached
    by_cases inside : pos < p.window.count
    · rw [dite_eq_left inside] at reached
      rw [List.getElem?_eq_getElem ((ordinals_length p.window).symm ▸ inside)]
      exact ⟨⟨_, reached.1, (ordinals_getElem p.window inside).symm⟩, reached.2.1, reached.2.2⟩
    · rw [dite_eq_right inside] at reached
      rw [List.getElem?_eq_none (by rw [ordinals_length]; omega)]
      exact reached.2

/-! ## The entry against the current key -/

section Compare

variable {image : NativeImage.View} {base : BitVec 48} {here elsewhere : ℕ} {before : Native} {v k : ℕ}

private theorem same_word {state : Native} (answer : Holds state 10 v) (key : Holds state 5 k) :
    ∃ a b : Word, lookup state 10 = some a ∧ lookup state 5 = some b ∧ (a = b ↔ v = k) := by
  obtain ⟨a, one, rfl⟩ := answer
  obtain ⟨b, two, rfl⟩ := key
  exact ⟨a, b, one, two, congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩

/-- Go on if the entry is the key, and leave for `elsewhere` if not. -/
theorem equal_fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (branch : CompareBranch image here elsewhere .equal 10 5) (point : At image before base here)
    (answer : Holds before 10 v) (key : Holds before 5 k) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches 2).run before = .ok () after ∧ Frame {.rflags, .rip} ∅ before after ∧
      Nonempty (At image after base (if v = k then here + 9 else elsewhere)) := by
  obtain ⟨a, b, one, two, same⟩ := same_word answer key
  obtain ⟨after, ran, frame, there⟩ := X86PlacedScalar.compare_branch
    (X86PlacedFrameAddress.nativeBase (X86Shift.linkedHandlers other)) extra vector point .equal 10 5 branch a b one two
  refine ⟨after, ran, X86StateFrame.registerOnly frame, ?_⟩
  by_cases hit : v = k
  · simpa [Comparison.evaluate, hit, same.mpr hit] using there
  · have differ : a ≠ b := fun equal => hit (same.mp equal)
    simpa [Comparison.evaluate, hit, differ] using there

/-- Leave for `elsewhere` if the entry is the key, and go on if not. -/
theorem different_fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (branch : CompareBranch image here elsewhere .notEqual 10 5) (point : At image before base here)
    (answer : Holds before 10 v) (key : Holds before 5 k) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches 2).run before = .ok () after ∧ Frame {.rflags, .rip} ∅ before after ∧
      Nonempty (At image after base (if v = k then elsewhere else here + 9)) := by
  obtain ⟨a, b, one, two, same⟩ := same_word answer key
  obtain ⟨after, ran, frame, there⟩ := X86PlacedScalar.compare_branch
    (X86PlacedFrameAddress.nativeBase (X86Shift.linkedHandlers other)) extra vector point .notEqual 10 5 branch a b one two
  refine ⟨after, ran, X86StateFrame.registerOnly frame, ?_⟩
  by_cases hit : v = k
  · simpa [Comparison.evaluate, hit, same.mpr hit] using there
  · have differ : a ≠ b := fun equal => hit (same.mp equal)
    simpa [Comparison.evaluate, hit, differ] using there

end Compare

/-! ## The value of the entry that was passed -/

/-- 25 bytes: the header's position to `rcx`, the column's address to `rdx`, and the word that
they name to the register `d`. -/
def emitValue (h d : Fin 16) : List ℕ :=
  (X86DataLoad.code true 1 h 0 ++ X86DataLoad.code true 2 h 24) ++ NativeIndexedWord.loadToCode postingBase positionReg d

theorem emitValue_size (h d : Fin 16) : (emitValue h d).length = 25 := rfl

abbrev valueClobbers (d : Fin 16) : Finset Register := {.rcx, .rdx, .r10, key d, .rip}

private def positionAndColumn (p : Place) (c : Column p) (h : NativeLoads.Base) (first : h.register ≠ 1)
    (second : h.register ≠ 2) (i : ℕ) : List (NativeLoads.Load h p.header.pointer) :=
  [⟨1, first, 0, p.header.cell 0, BitVec.ofNat 64 (i + 1)⟩, ⟨2, second, 24, c.slot, c.region.atWord c.front⟩]

/-- **The value of the entry that the header has just passed**, in four instructions. -/
theorem value_fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} (p : Place) (c : Column p) (h : NativeLoads.Base)
    (first : h.register ≠ 1) (second : h.register ≠ 2) {d : Fin 16} (apart : d ≠ 10) {start : ℕ}
    (extent : start + 25 ≤ image.size) (code : Code image start (emitValue h.register d)) {before : Native}
    (point : At image before base start) (controls : Controls before) (source : lookup before h.register = some p.header.pointer)
    {i : ℕ} (within : i < p.window.count) (reader : p.Reader (i + 1) before) (held : c.Holds before) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches 4).run before = .ok () after ∧ Frame (valueClobbers d) ∅ before after ∧
      lookup after d = some (c.values i) ∧ Nonempty (At image after base (start + 25)) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨loads, fetch⟩ := NativeWords.code_append (show Code image start (_ ++ _) from code)
  rw [show (X86DataLoad.code true 1 h.register 0 ++ X86DataLoad.code true 2 h.register 24).length = 14 from rfl] at fetch
  have small : i + 1 < 2 ^ 64 := by
    have bounded : i + 1 ≤ p.window.count := within
    have := p.window.countWord.isLt
    unfold NativePostingWindow.Window.count at bounded
    omega
  have index : (BitVec.ofNat 64 (i + 1)).toNat = i + 1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have readable (op) (used : op ∈ positionAndColumn p c h first second i) : Reads before op.cell.address op.value := by
    simp only [positionAndColumn, List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl
    · exact reader.position
    · exact held.address
  obtain ⟨loaded, loadRun, loadFrame, fields, ⟨atFetch⟩⟩ := NativeLoads.fetched (X86Shift.linkedHandlers other) extra vector
    point controls (positionAndColumn p c h first second i) (show start + 14 ≤ image.size by omega) loads source readable
    (by simp [positionAndColumn])
  change At image loaded base (start + 14) at atFetch
  change (fetches 2).run before = .ok () loaded at loadRun
  have narrow : NativeLoads.clobbers (positionAndColumn p c h first second i) ⊆ ({.rcx, .rdx, .rip} : Finset Register) := by
    simp only [positionAndColumn, NativeLoads.clobbers, NativeWords.touched, NativeLoads.Load.wiring,
      Finset.union_subset_iff, Finset.empty_subset, and_true]
    decide
  have through := loadFrame.mono narrow (Finset.Subset.refl _)
  have position : lookup loaded 1 = some (BitVec.ofNat 64 (i + 1)) := fields _ List.mem_cons_self
  have address : lookup loaded 2 = some (c.region.atWord c.front) := fields _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have placed : c.front + (BitVec.ofNat 64 (i + 1)).toNat < c.length := index.symm ▸ c.inside within
  have there : Reads loaded ((c.region.wordCell ⟨c.front + (BitVec.ofNat 64 (i + 1)).toNat, placed⟩).cell 0).address (c.values i) := by
    have same : (⟨c.front + (BitVec.ofNat 64 (i + 1)).toNat, placed⟩ : Fin c.length) = ⟨c.front + (i + 1), c.inside within⟩ :=
      Fin.ext (congrArg (c.front + ·) index)
    rw [same]
    exact (held.value i within).preserved through (by simp)
  obtain ⟨after, fetchRun, fetchFrame, value, finish⟩ := NativeIndexedWord.fetched_load_to (X86Shift.linkedHandlers other) extra
    vector atFetch (controls.transport through (by decide)) (by omega) postingBase positionReg d apart c.region c.front
    (BitVec.ofNat 64 (i + 1)) (c.values i) placed address position there fetch
  refine ⟨after, fetches_then 2 2 before loaded after loadRun fetchRun, (through.trans fetchFrame).mono ?_ (by simp), value, finish⟩
  intro register touched
  simp only [NativeIndexedWord.loadClobbers, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at touched ⊢
  tauto

end Mettapedia.Machines.TIsa.Cursors
