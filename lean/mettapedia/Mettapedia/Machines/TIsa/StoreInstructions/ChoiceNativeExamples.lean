import Mettapedia.Machines.TIsa.StoreInstructions.ChoiceOpenExamples

/-! Inhabited placement and memory contracts for the fetched cut and opening. -/

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory.Examples

open _root_.X86Registers X86RegisterRefinement X86Execution
open X86PlacedInstruction (At)
open X86PlacedMemory (Reads Controls CodeApart)
open ChoiceSegment (cut push)
open NativeStores (Native)
open WordFrameTransfer renaming address → wordAddress
local instance : MemoryPrimitives := X86Memory.ordinary

private def base : BitVec 48 := 32768
private def control : Vector (BitVec 64) 7 := Vector.ofFn (fun i => if i.val = 0 then 1024 else 0)
private def attributes : Vector (BitVec 16) 6 := Vector.ofFn (fun i => if i.val = 1 then 512 else 0)
private def visible : Vector (BitVec 16) 6 := Vector.replicate 6 0
private def ctrs : Vector (BitVec 64) 17 := Vector.replicate 17 0

private def pack (bytes : Array (BitVec 8)) (data : List (Nat × Word)) : List (Nat × BitVec 8) :=
  (List.ofFn fun i : Fin bytes.size => (32768 + i.val, bytes[i])) ++
    data.flatMap (fun (a, v) => (List.range 8).map fun i => (a + i, v.extractLsb' (8 * i) 8))

private def mapped (bytes : Array (BitVec 8)) (data : List (Nat × Word))
    (registers : List (Fin 16 × Word)) : Native :=
  let regs := (∅ : Std.ExtDHashMap Register RegisterType).insert .ms_reg false
  let regs := ((regs.insert .fault_reg false).insert .msrs control).insert .seg_hidden_attrs attributes
  let regs := regs.insert .app_view true
  let regs := ((regs.insert .rip 32768).insert .ctrs ctrs).insert .seg_visibles visible
  let regs := (regs.insert .rflags 0).insert .log_register_writes false
  registers.foldl (fun s (k, v) => put s k v) ⟨regs, (), Std.ExtHashMap.ofList (pack bytes data), (), 0, #[]⟩

private def records : List (Nat × Word) :=
  [(12288, 0), (12296, 2), (12304, 5), (16384, 17), (16392, 18), (16400, 17),
   (16408, 20), (16416, 21), (16424, 22), (16432, 23), (16440, 24)]

private def cutBytes := (((X86.emit layout (operands (sample true) 1) 0) ++ [0x90]).map
  (BitVec.ofNat 8)).toArray
private def cutData : List (Nat × Word) := [(4096, 3), (4104, 8), (8192, 1), (8200, 1), (8208, 6)] ++ records
def nativeCut : Native := mapped cutBytes cutData [(3, 8192), (6, 4096)]

private def openBytes := (((X86.openEmit site) ++ [0x90]).map (BitVec.ofNat 8)).toArray
private def openData : List (Nat × Word) := [(4096, 1), (4104, 6)] ++ records
def nativeOpen : Native := mapped openBytes openData
  [(2, 12288), (3, 16384), (6, 4096), (7, 2), (8, 7), (9, 6), (10, 99)]

private theorem mapped_memory (bytes : Array (BitVec 8)) (data : List (Nat × Word))
    (regs : List (Fin 16 × Word)) :
    (mapped bytes data regs).mem = Std.ExtHashMap.ofList (pack bytes data) := by
  have onlyRegisters (s : Native) (changes : List (Fin 16 × Word)) :
      (changes.foldl (fun s (k, v) => put s k v) s).mem = s.mem := by
    induction changes generalizing s with
    | nil => rfl
    | cons hd rest ih => rw [List.foldl_cons, ih]; cases hd; rfl
  unfold mapped
  exact onlyRegisters _ _

private theorem installed_image (bytes : Array (BitVec 8)) (data : List (Nat × Word))
    (regs : List (Fin 16 × Word))
    (separated : (pack bytes data).Pairwise (fun a b => (a.1 == b.1) = false))
    (short : 32768 + bytes.size < 2^47) :
    X86CodePlacement.Placed (mapped bytes data regs) base.toInt (.ofArray bytes) := by
  intro i v present
  obtain ⟨within, rfl⟩ := Array.getElem?_eq_some_iff.mp present
  have atByte : ((address base.toInt i).signExtend 52).toNat = 32768 + i := by
    have exactAddr := address_toInt base.toInt (by decide : -(2^47 : Int) ≤ base.toInt)
      (show base.toInt + bytes.size < (2^47 : Int) from by
        change (32768 : Int) + bytes.size < 2^47; exact_mod_cast short) i within.le
    have widened : ((address base.toInt i).signExtend 52).toInt = (32768 : Int) + i := by
      rw [BitVec.toInt_signExtend_of_le (by decide), exactAddr]
      rfl
    rw [← BitVec.toNat_toInt_of_sle (BitVec.sle_iff_toInt_le.mpr
      (by rw [widened]; change (0 : Int) ≤ 32768 + (i : Int); omega)), widened]
    omega
  rw [mapped_memory, atByte]
  apply Std.ExtHashMap.getElem?_ofList_of_mem (k := 32768 + i) (by simp) separated
  exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨i, within⟩, rfl⟩)

private theorem distinctCut : (pack cutBytes cutData).Pairwise (fun a b => (a.1 == b.1) = false) := by
  decide +kernel
private theorem distinctOpen : (pack openBytes openData).Pairwise (fun a b => (a.1 == b.1) = false) := by
  decide +kernel

private def cutPoint : At image nativeCut base 0 := by
  refine ⟨⟨control, attributes, ?_, ?_, ?_, ?_, by decide, by decide, ?_⟩,
    installed_image cutBytes cutData _ distinctCut (by decide), by decide, ?_, 0, ?_, ?_⟩
  all_goals simp [nativeCut, mapped, put, key, Std.ExtDHashMap.get?_insert] <;> rfl

private def openPoint : At openImage nativeOpen base 0 := by
  refine ⟨⟨control, attributes, ?_, ?_, ?_, ?_, by decide, by decide, ?_⟩,
    installed_image openBytes openData _ distinctOpen (by decide), by decide, ?_, 0, ?_, ?_⟩
  all_goals simp [nativeOpen, mapped, put, key, Std.ExtDHashMap.get?_insert] <;> rfl

private theorem mapped_word (bytes : Array (BitVec 8)) (data : List (Nat × Word))
    (regs : List (Fin 16 × Word))
    (apart : (pack bytes data).Pairwise (fun a b => (a.1 == b.1) = false))
    {n : Nat} (bank : WordRegion.Region n) (slot : Fin n) (value : Word)
    (atWord : (wordAddress bank slot, value) ∈ data)
    (geometry : ∀ i : Fin 8, X86WriteWords.physicalAddress (bank.cell slot).address i.val =
      wordAddress bank slot + i.val) :
    Reads (mapped bytes data regs) (bank.cell slot).address value := by
  intro i bound
  change (mapped bytes data regs).mem.get? (X86WriteWords.physicalAddress (bank.cell slot).address i) = _
  rw [mapped_memory, geometry ⟨i, bound⟩]
  apply Std.ExtHashMap.getElem?_ofList_of_mem (k := wordAddress bank slot + i) (by simp) apart
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨_, atWord, List.mem_map.mpr ⟨i, List.mem_range.mpr bound, rfl⟩⟩

private def coordinates {n : Nat} (bank : WordRegion.Region n) (slot : Fin n) : Prop :=
  ∀ i : Fin 8, X86WriteWords.physicalAddress (bank.cell slot).address i.val = wordAddress bank slot + i.val

private theorem headerCoordinates : ∀ slot : Fin 2, coordinates layout.header slot := by
  change ∀ (slot : Fin 2) (i : Fin 8),
    X86WriteWords.physicalAddress (layout.header.cell slot).address i.val = wordAddress layout.header slot + i.val
  decide +kernel

private theorem handleCoordinates : ∀ slot : Fin 3, coordinates layout.handles slot := by
  change ∀ (slot : Fin 3) (i : Fin 8),
    X86WriteWords.physicalAddress (layout.handles.cell slot).address i.val = wordAddress layout.handles slot + i.val
  decide +kernel

private theorem arenaCoordinates : ∀ slot : Fin 8, coordinates layout.arena slot := by
  change ∀ (slot : Fin 8) (i : Fin 8),
    X86WriteWords.physicalAddress (layout.arena.cell slot).address i.val = wordAddress layout.arena slot + i.val
  decide +kernel

private theorem cutResident : Represents (X86.read nativeCut) layout codec (sample true) := by
  have hs : ∀ slot : Fin 3, (wordAddress layout.handles slot, word ((sample true).active[slot.val]'slot.isLt))
      ∈ cutData := by decide +kernel
  have rs : ∀ slot : Fin 8, (wordAddress layout.arena slot, (sample true).records[slot.val]'slot.isLt)
      ∈ cutData := by decide +kernel
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · exact mapped_word cutBytes cutData _ distinctCut layout.header 0 _ (by decide) (headerCoordinates 0)
  · exact mapped_word cutBytes cutData _ distinctCut layout.header 1 _ (by decide) (headerCoordinates 1)
  · intro i bound
    exact mapped_word cutBytes cutData _ distinctCut layout.handles _ _ (hs ⟨i, bound⟩) (handleCoordinates _)
  · intro i bound
    exact ⟨_, rfl, mapped_word cutBytes cutData _ distinctCut layout.arena _ _ (rs ⟨i, bound⟩)
      (arenaCoordinates _)⟩

private theorem openResident : Represents (X86.read nativeOpen) layout codec afterCut := by
  have hs : (wordAddress layout.handles 0, word afterCut.active[0]) ∈ openData := by decide +kernel
  have rs : ∀ slot : Fin 6, (wordAddress layout.arena ⟨slot.val, slot.isLt.trans (by decide : 6 < 8)⟩,
      afterCut.records[slot.val]'slot.isLt) ∈ openData := by decide +kernel
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · exact mapped_word openBytes openData _ distinctOpen layout.header 0 _ (by decide) (headerCoordinates 0)
  · exact mapped_word openBytes openData _ distinctOpen layout.header 1 _ (by decide) (headerCoordinates 1)
  · intro i bound
    change i < 1 at bound
    obtain rfl : i = 0 := by omega
    exact mapped_word openBytes openData _ distinctOpen layout.handles 0 _ hs (handleCoordinates 0)
  · intro i bound
    exact ⟨_, rfl, mapped_word openBytes openData _ distinctOpen layout.arena _ _ (rs ⟨i, bound⟩)
      (arenaCoordinates _)⟩

private theorem native_inputs : ∀ slot, X86.read nativeCut layout.operands slot (operands (sample true) 1 slot) := by
  have resident : ∀ slot : Fin 3, (wordAddress layout.operands slot, operands (sample true) 1 slot)
      ∈ cutData := by decide +kernel
  have geo : ∀ (slot : Fin 3) (i : Fin 8), X86WriteWords.physicalAddress (layout.operands.cell slot).address i.val =
      wordAddress layout.operands slot + i.val := by decide +kernel
  intro slot
  exact mapped_word cutBytes cutData _ distinctCut layout.operands slot _ (resident slot) (geo slot)

private theorem apart_from_image (bytes : Array (BitVec 8)) (written : Finset Nat)
    (checked : ∀ i : Fin bytes.size, ((address base.toInt i.val).signExtend 52).toNat ∉ written) :
    CodeApart (.ofArray bytes) base written :=
  fun i _ present => checked ⟨i, (Array.getElem?_eq_some_iff.mp present).choose⟩

theorem fetched_cut_with_live_holder (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) :
    letI : OtherOpcodeHandlers := X86.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 9).run nativeCut = .ok () after ∧
      Represents (X86.read after) layout codec afterCut := by
  obtain ⟨after, ran, _, result, _⟩ :=
    X86.cut_exact layout (sample true) (sample_valid true) 1 other extra vector
      cutResident cutPoint
      (by refine ⟨visible, ctrs, ?_, ?_⟩; all_goals simp [nativeCut, mapped, put, key, Std.ExtDHashMap.get?_insert])
      (native_cut_has_the_same_bytes_for_either_holder true)
      (by simp [nativeCut, mapped, lookup, put, key, Std.ExtDHashMap.get?_insert]; rfl)
      (by simp [nativeCut, mapped, lookup, put, key]; rfl)
      native_inputs
      (apart_from_image cutBytes _ (by decide +kernel))
  exact ⟨after, ran, result⟩

theorem fetched_open_keeps_the_held_record (other : OtherOpcodeHandlers) (vector : VectorOpcodeHandlers) :
    letI : OtherOpcodeHandlers := other
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 4).run nativeOpen = .ok () after ∧
      Represents (X86.read after) layout codec (push afterCut 99) ∧
      X86.read after layout.arena (5 : Fin 8) 22 := by
  obtain ⟨after, ran, _, result, _⟩ :=
    X86.open_exact site (ChoiceSegment.cut_valid (sample_valid true) 1) 99 99 rfl other vector
      openResident openPoint
      (by refine ⟨visible, ctrs, ?_, ?_⟩; all_goals simp [nativeOpen, mapped, put, key, Std.ExtDHashMap.get?_insert])
      native_places_the_opening
      (by constructor <;> (simp [nativeOpen, mapped, lookup, put, key, Std.ExtDHashMap.get?_insert]; rfl))
      (apart_from_image openBytes _ (by decide +kernel))
  obtain ⟨value, encoded, retained⟩ := result.records 5 (by decide +kernel)
  have eq : some 22 = some value := encoded
  exact ⟨after, ran, result, (Option.some.inj eq).symm ▸ retained⟩

end Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory.Examples
