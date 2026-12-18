module

public import Mettapedia.Machines.TIsa.WordExecution

/-!
# Loads and stores are their transform recipes

A state of the word machine is read as recipe cells (`cells`): its
registers, the base, length and mode words of its nine capabilities, and one
cell per byte. A byte that is not memory holds 256, a word that is no byte,
so no recipe reads it as one.

A load or a store of any width, at any address, continues exactly when its
recipe fires on a finite window of cells around the recipe's support, and the
window after the firing is the window of the state after the instruction
(`load_fires`, `load_of_fires`, `store_fires`, `store_of_fires`); the same
holds for ADDR (`address_fires_iff`). The recipe's address is the one the
capability check forms. The instruction step of
`WordExecution` and the recipes of `MemoryInstructions` are therefore one
meaning of t-ISA's memory instructions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.WordRecipes

open SourceSyntax WordExecution Cells CellEffects

abbrev Key := MemoryInstructions.Key

/-- The recipes' mode word: 0 absent, 1 read-only, 2 read-write. -/
def modeWord : Mode → Word
  | .absent => 0
  | .readOnly => 1
  | .readWrite => 2

/-- The word of a byte cell; 256 where there is no memory. -/
def byteCell : Option (BitVec 8) → Word
  | some byte => byte.zeroExtend 64
  | none => 256

/-- The recipe cells of a state. -/
def cells (state : State) : Key → Word
  | .register register => state.registers register
  | .byte address => byteCell (state.memory address)
  | .capabilityBase region => if h : region < 9 then (state.regions ⟨region, h⟩).base else 0
  | .capabilityLength region => if h : region < 9 then (state.regions ⟨region, h⟩).length else 0
  | .capabilityMode region => if h : region < 9 then modeWord (state.regions ⟨region, h⟩).mode else 0

theorem cells_write (state : State) (register : Reg) (value : Word) :
    cells (state.write register value) = Function.update (cells state) (.register register) value := by
  funext key
  cases key with
  | register other =>
    by_cases same : other = register
    · subst same
      simp [cells, State.write]
    · have different : (Memory.Key.register other : Key) ≠ .register register :=
        fun equal => same (Memory.Key.register.inj equal)
      rw [Function.update_of_ne different]
      simp [cells, State.write, Function.update_of_ne same]
  | byte _ | capabilityBase _ | capabilityLength _ | capabilityMode _ =>
    simp [cells, State.write]

/-- The capability check of the recipes reads the capability's own words. -/
theorem access_cells (state : State) (region : Region) (pointer : Reg) (displacement : BitVec 32)
    (width : Nat) :
    Memory.access? (cells state (.capabilityBase region.val)) (cells state (.capabilityLength region.val))
        (cells state (.register pointer)) displacement.toInt width =
      (state.regions region).access? (state.registers pointer) displacement width := by
  simp [cells, region.isLt, Capability.access?]

theorem mode_cells (state : State) (region : Region) :
    cells state (.capabilityMode region.val) = modeWord (state.regions region).mode := by
  simp [cells, region.isLt]

theorem readable_iff (mode : Mode) : (modeWord mode = 1 ∨ modeWord mode = 2) ↔ mode ≠ .absent := by
  cases mode <;> decide

theorem writable_iff (mode : Mode) : modeWord mode = 2 ↔ mode = .readWrite := by
  cases mode <;> decide

private theorem readByteWords_cons (word : Word) (words : List Word) :
    Memory.readByteWords? (word :: words) =
      if word.toNat < 256 then (Memory.readByteWords? words).map (word.extractLsb' 0 8 :: ·) else none := by
  unfold Memory.readByteWords?
  by_cases small : word.toNat < 256
  · by_cases rest : words.all (fun value => decide (value.toNat < 256)) = true
    · simp [small, rest]
    · simp [small, rest]
  · simp [small]

/-- Byte cells read the bytes, and read nothing when one of them is not memory. -/
theorem readByteWords_bytes (memory : ByteMemory) :
    ∀ (count address : Nat),
      Memory.readByteWords? ((List.range count).map fun index => byteCell (memory (address + index))) =
        readBytes memory address count
  | 0, _ => by simp [Memory.readByteWords?, readBytes]
  | count + 1, address => by
    have rest := readByteWords_bytes memory count (address + 1)
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, readByteWords_cons, Nat.add_zero]
    have shifted : ((fun index => byteCell (memory (address + index))) ∘ Nat.succ) =
        fun index => byteCell (memory (address + 1 + index)) := by
      funext index
      simp only [Function.comp_apply]
      congr 2
      omega
    rw [shifted, rest]
    simp only [readBytes]
    by_cases missing : memory address = none
    · simp [missing, byteCell]
    · obtain ⟨byte, present⟩ := Option.ne_none_iff_exists'.mp missing
      have small : (byte.zeroExtend 64).toNat < 256 := by
        simpa only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt
          (lt_of_lt_of_le byte.isLt (by decide : 2 ^ 8 ≤ 2 ^ 64))] using byte.isLt
      have extracted : (byte.zeroExtend 64).extractLsb' 0 8 = byte := by
        apply BitVec.eq_of_getLsbD_eq
        intro bit within
        have wide : bit < 64 := by omega
        simp [within, wide]
      simp only [present, byteCell, small, ↓reduceIte, extracted]
      cases readBytes memory (address + 1) count <;> rfl

/-- The byte cells of an access read the access's bytes, and read nothing when one of them is
not memory. -/
theorem readByteWords_cells (state : State) (count address : Nat) :
    Memory.readByteWords? ((Memory.byteKeys address count).map (cells state)) =
      readBytes state.memory address count := by
  rw [← readByteWords_bytes]
  simp [Memory.byteKeys, cells, Function.comp_def]

/-- The value a load recipe reads is the checked, normalized number of the access's bytes. -/
theorem loadValue_cells (state : State) (ty : TypeTag) (address count : Nat) :
    MemoryInstructions.loadValue ty ((Memory.byteKeys address count).map (cells state)) =
      (state.read address count).bind (MemoryInstructions.checkedWord ty) := by
  rw [MemoryInstructions.loadValue, readByteWords_cells]
  simp only [State.read, readNumber]
  cases readBytes state.memory address count <;> rfl

/-- **A load that continues is its recipe's firing.** -/
theorem load_fires (state after : State) (ty : TypeTag) (width : Width) (region : Region)
    (destination pointer : Reg) (displacement : BitVec 32)
    (ran : instruction state (.load ty width region destination pointer displacement) = .ok after) :
    ∃ address, (state.regions region).access? (state.registers pointer) displacement width.bytes = some address ∧
      ∀ keys : Finset Key,
        (MemoryInstructions.loadRecipe ty width region.val destination pointer displacement.toInt address).support ⊆
          keys →
        (profile [MemoryInstructions.loadRecipe ty width region.val destination pointer displacement.toInt address]).theory.rewrites
          (encode keys (cells state)) (encode keys (cells after)) := by
  simp only [instruction] at ran
  split at ran
  · cases ran
  · rename_i live
    split at ran
    · rename_i word fetched
      split at ran
      · rename_i value checked
        cases ran
        obtain ⟨address, located, read⟩ := Option.bind_eq_some_iff.mp fetched
        refine ⟨address, located, fun keys covers => ?_⟩
        apply (MemoryInstructions.load_rewrite_iff _ _ _ _ _ _ _ _ _ _).mpr
        refine ⟨value, covers, ?_, ?_, ?_, by rw [cells_write]⟩
        · rw [mode_cells]
          exact (readable_iff _).mpr live
        · rw [access_cells, located]
        · rw [loadValue_cells, read, Option.bind_some, checked]
      · cases ran
    · cases ran

/-- **A load recipe that fires is the load's run.** -/
theorem load_of_fires (state : State) (ty : TypeTag) (width : Width) (region : Region)
    (destination pointer : Reg) (displacement : BitVec 32) (address : Nat) (keys : Finset Key)
    (world : Multiset (Cell Key))
    (fires : (profile [MemoryInstructions.loadRecipe ty width region.val destination pointer displacement.toInt address]).theory.rewrites
      (encode keys (cells state)) world) :
    ∃ after, instruction state (.load ty width region destination pointer displacement) = .ok after ∧
      world = encode keys (cells after) := by
  obtain ⟨value, _, mode, located, loaded, endpoint⟩ :=
    (MemoryInstructions.load_rewrite_iff _ _ _ _ _ _ _ _ _ _).mp fires
  rw [mode_cells, readable_iff] at mode
  rw [access_cells] at located
  rw [loadValue_cells] at loaded
  obtain ⟨word, read, checked⟩ := Option.bind_eq_some_iff.mp loaded
  refine ⟨state.write destination value, ?_, by rw [cells_write]; exact endpoint⟩
  simp only [instruction, mode, ↓reduceIte, located, Option.bind_some, read, checked]

/-- The bytes a write places are read back at their addresses. -/
theorem writeBytes_at (memory : ByteMemory) (address : Nat) (bytes : List (BitVec 8)) :
    ∀ index, index < bytes.length → writeBytes memory address bytes (address + index) = bytes[index]? := by
  induction bytes generalizing memory address with
  | nil => intro index within; cases within
  | cons byte later ih =>
    intro index within
    cases index with
    | zero =>
      simp only [writeBytes, Nat.add_zero, List.getElem?_cons_zero]
      rw [writeBytes_outside _ _ later address (Or.inl (by omega)), Function.update_self]
    | succ index =>
      simp only [writeBytes, List.getElem?_cons_succ]
      rw [show address + (index + 1) = address + 1 + index by omega]
      exact ih _ _ index (by simpa using within)

/-- The cells a store writes: its bytes in the byte cells. -/
def storedCells (state : State) (address : Nat) (bytes : List (BitVec 8)) : Key → Word
  | .byte other => byteCell (writeBytes state.memory address bytes other)
  | key => cells state key

/-- The cells after a store: the stored bytes in the access, the old cells elsewhere. -/
theorem cells_storeBytes (state : State) (address : Nat) (bytes : List (BitVec 8)) :
    cells (state.storeBytes address bytes) =
      overwrite ((Memory.byteKeys address bytes.length : List Key).toFinset) (cells state)
        (storedCells state address bytes) := by
  funext key
  cases key with
  | byte other =>
    simp only [overwrite, cells, storedCells, State.storeBytes]
    split
    · rfl
    · rename_i outside
      have away : other < address ∨ address + bytes.length ≤ other := by
        by_contra inside
        apply outside
        simp only [Memory.byteKeys, List.mem_toFinset, List.mem_map, List.mem_range, Memory.Key.byte.injEq]
        exact ⟨other - address, by omega, by omega⟩
      rw [writeBytes_outside _ _ _ _ away]
  | register _ | capabilityBase _ | capabilityLength _ | capabilityMode _ =>
    simp [overwrite, cells, State.storeBytes, Memory.byteKeys]

/-- The word written into a byte cell of a store is the stored byte. -/
private theorem written_byte {written : Key → Word} {address count : Nat} {value : Word}
    (bytes : (Memory.byteKeys address count).map written = Memory.byteWords (unpackBytes count value))
    (index : Nat) (within : index < count) :
    written (.byte (address + index)) = byteCell (unpackBytes count value)[index]? := by
  have atIndex := congrArg (fun words => words[index]?) bytes
  simp only [Memory.byteKeys, List.getElem?_map, List.getElem?_range within, Option.map_some,
    Memory.byteWords] at atIndex
  rw [List.getElem?_eq_getElem (by rw [unpackBytes_length]; exact within), Option.map_some] at atIndex
  rw [Option.some.inj atIndex, List.getElem?_eq_getElem (by rw [unpackBytes_length]; exact within)]
  rfl

theorem storeRecipe_writes (width : Width) (region : Nat) (pointer source : Reg) (displacement : Int)
    (address : Nat) :
    (MemoryInstructions.storeRecipe width region pointer source displacement address).writes =
      (Memory.byteKeys address width.bytes : List Key).toFinset := by
  simp only [MemoryInstructions.storeRecipe, MemoryInstructions.storeSpec, Memory.Store.write_footprint,
    MemoryInstructions.memoryWidth_bytes]

/-- **A store that continues is its recipe's firing.** -/
theorem store_fires (state after : State) (width : Width) (region : Region) (pointer source : Reg)
    (displacement : BitVec 32)
    (ran : instruction state (.store width region pointer displacement source) = .ok after) :
    ∃ address, (state.regions region).access? (state.registers pointer) displacement width.bytes = some address ∧
      ∀ keys : Finset Key,
        (MemoryInstructions.storeRecipe width region.val pointer source displacement.toInt address).support ⊆ keys →
        (profile [MemoryInstructions.storeRecipe width region.val pointer source displacement.toInt address]).theory.rewrites
          (encode keys (cells state)) (encode keys (cells after)) := by
  simp only [instruction] at ran
  split at ran
  · cases ran
  · rename_i writable
    split at ran
    · rename_i address located
      cases ran
      refine ⟨address, located, fun keys covers => ?_⟩
      have length := unpackBytes_length width.bytes (state.registers source)
      apply (profile_rewrite_iff _ _ _ _).mpr
      refine ⟨_, List.mem_singleton_self _,
        storedCells state address (unpackBytes width.bytes (state.registers source)), covers, ?_, ?_⟩
      · apply (MemoryInstructions.store_guard_iff _ _ _ _ _ _ _ _).mpr
        refine ⟨?_, ?_, ?_⟩
        · rw [mode_cells]
          exact (writable_iff _).mpr (not_not.mp writable)
        · rw [access_cells, located]
        · apply List.ext_getElem
          · simp [Memory.byteKeys, Memory.byteWords, unpackBytes_length]
          · intro index first _
            have within : index < width.bytes := by simpa [Memory.byteKeys] using first
            simp only [Memory.byteKeys, List.getElem_map, List.getElem_range, Memory.byteWords]
            show storedCells state address _ (.byte (address + index)) = _
            simp only [storedCells]
            rw [writeBytes_at _ _ _ index (by rw [length]; exact within),
              List.getElem?_eq_getElem (by rw [length]; exact within)]
            rfl
      · rw [cells_storeBytes, length, storeRecipe_writes]
    · cases ran

/-- **A store recipe that fires is the store's run.** -/
theorem store_of_fires (state : State) (width : Width) (region : Region) (pointer source : Reg)
    (displacement : BitVec 32) (address : Nat) (keys : Finset Key) (world : Multiset (Cell Key))
    (fires : (profile [MemoryInstructions.storeRecipe width region.val pointer source displacement.toInt address]).theory.rewrites
      (encode keys (cells state)) world) :
    ∃ after, instruction state (.store width region pointer displacement source) = .ok after ∧
      world = encode keys (cells after) := by
  obtain ⟨recipe, member, written, covers, guarded, endpoint⟩ := (profile_rewrite_iff _ _ _ _).mp fires
  rw [List.mem_singleton] at member
  subst recipe
  obtain ⟨mode, located, bytes⟩ := (MemoryInstructions.store_guard_iff _ _ _ _ _ _ _ _).mp guarded
  rw [mode_cells, writable_iff] at mode
  rw [access_cells] at located
  have length := unpackBytes_length width.bytes (state.registers source)
  refine ⟨state.storeBytes address (unpackBytes width.bytes (state.registers source)), ?_, ?_⟩
  · simp only [instruction, mode, ne_eq, not_true_eq_false, ↓reduceIte, located]
  · rw [endpoint, cells_storeBytes, length, storeRecipe_writes]
    apply encode_congr
    intro key _
    simp only [overwrite]
    split
    · rename_i inside
      obtain ⟨index, within, rfl⟩ : ∃ index < width.bytes, key = .byte (address + index) := by
        simp only [Memory.byteKeys, List.mem_toFinset, List.mem_map, List.mem_range] at inside
        obtain ⟨index, within, equal⟩ := inside
        exact ⟨index, within, equal.symm⟩
      rw [written_byte bytes index within]
      simp only [storedCells]
      rw [writeBytes_at _ _ _ index (by rw [length]; exact within)]
      rfl
    · rfl

private theorem address_overwrite (region : Nat) (destination pointer : Reg) (index : Option Reg)
    (scale : Fin 4) (displacement : BitVec 32) (before after : Key → Word) :
    overwrite (MemoryInstructions.addressRecipe region destination pointer index scale displacement).writes
      before after = Function.update before (.register destination) (after (.register destination)) := by
  funext key
  by_cases same : key = .register destination
  · subst key
    simp [overwrite, Recipe.writes, MemoryInstructions.addressRecipe]
  · simp [overwrite, Recipe.writes, MemoryInstructions.addressRecipe, same]

/-- **An ADDR that continues is its recipe's firing**, and a firing ADDR recipe is its run. -/
theorem address_fires_iff (state : State) (region : Region) (destination pointer : Reg)
    (index : Option Reg) (scale : Fin 4) (displacement : BitVec 32) (keys : Finset Key)
    (covers : (MemoryInstructions.addressRecipe region.val destination pointer index scale displacement).support ⊆
      keys)
    (world : Multiset (Cell Key)) :
    (∃ after, instruction state (.address region destination pointer index scale displacement) = .ok after ∧
        world = encode keys (cells after)) ↔
      (profile [MemoryInstructions.addressRecipe region.val destination pointer index scale displacement]).theory.rewrites
        (encode keys (cells state)) world := by
  rw [profile_rewrite_iff]
  constructor
  · rintro ⟨after, ran, rfl⟩
    simp only [instruction] at ran
    split at ran
    · cases ran
    · rename_i live
      split at ran
      · rename_i formed formedSome
        cases ran
        refine ⟨_, List.mem_singleton_self _, cells (state.write destination (.ofNat 64 formed)), covers, ?_, ?_⟩
        · apply (MemoryInstructions.address_guard_iff _ _ _ _ _ _ _ _).mpr
          refine ⟨by rw [mode_cells]; exact (readable_iff _).mpr live, ?_⟩
          rw [cells_write, Function.update_self]
          cases index <;>
            simp_all [cells, region.isLt, MemoryInstructions.addressValue]
        · rw [address_overwrite, cells_write]
          simp
      · cases ran
  · rintro ⟨recipe, member, after, _, guarded, endpoint⟩
    rw [List.mem_singleton] at member
    subst recipe
    obtain ⟨mode, value⟩ := (MemoryInstructions.address_guard_iff _ _ _ _ _ _ _ _).mp guarded
    rw [mode_cells, readable_iff] at mode
    have formed : ∃ formed, MemoryInstructions.address? ⟨(state.regions region).base.toNat,
        (state.regions region).length.toNat⟩ (state.registers pointer).toNat
        ((index.map fun reg => (state.registers reg).toNat).getD 0) scale.val displacement.toInt = some formed ∧
        BitVec.ofNat 64 formed = after (.register destination) := by
      cases index <;>
        simpa [cells, region.isLt, MemoryInstructions.addressValue] using value
    obtain ⟨formed, formedSome, result⟩ := formed
    refine ⟨state.write destination (.ofNat 64 formed), ?_, ?_⟩
    · simp only [instruction, mode, ↓reduceIte, formedSome]
    · rw [endpoint, address_overwrite, cells_write, result]

namespace Controls

/-- The cells of a byte that is memory and of one that is not. -/
theorem missing_byte_is_no_byte :
    byteCell (some 0xab) = 0xab ∧ byteCell none = 256 ∧ Memory.readByteWords? [0xab, 256] = none := by
  decide

end Controls

end Mettapedia.Machines.TIsa.WordRecipes
