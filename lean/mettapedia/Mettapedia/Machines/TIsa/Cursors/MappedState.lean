module

public import Mettapedia.Machines.TIsa.StoreInstructions.ChoiceNativeExamples

/-!
# Premises of the fetched theorems at a concrete state

`ChoiceCutMemory.Examples.mapped bytes data registers` is a machine state with the code
`bytes` at address 32768, the 64-bit words of `data` in memory, and the given registers.
These lemmas give what the theorems about fetched code ask of a state: that the machine is
about to fetch the first of the bytes, that a listed word can be read, and what the
registers hold. The one condition is `Distinct`: no address is given two values. The kernel
decides it for a small state, and `distinct_of_words` gives it when the words lie apart.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Cursors

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls CodeApart Reads)
open StoreInstructions.ChoiceCutMemory.Examples (mapped pack control attributes visible ctrs)
attribute [local instance] X86Memory.ordinary

/-- The address at which `mapped` puts the code. -/
def codeBase : BitVec 48 := 32768

variable (bytes : Array (BitVec 8)) (data : List (ℕ × Word)) (registers : List (Fin 16 × Word))

/-- No physical address is given two values. -/
def Distinct : Prop := (pack bytes data).Pairwise fun a b => (a.1 == b.1) = false

instance : Decidable (Distinct bytes data) :=
  inferInstanceAs (Decidable ((pack bytes data).Pairwise fun a b => (a.1 == b.1) = false))

/-- The words need only lie apart from each other and below the code. -/
theorem distinct_of_words (below : ∀ w ∈ data, w.1 + 8 ≤ 32768)
    (apart : data.Pairwise fun v w => v.1 + 8 ≤ w.1 ∨ w.1 + 8 ≤ v.1) : Distinct bytes data := by
  unfold Distinct pack
  refine List.pairwise_append.mpr ⟨List.pairwise_ofFn.mpr fun i j earlier => ?_, List.pairwise_flatMap.mpr
    ⟨fun w _ => ?_, apart.imp fun {v w} away => ?_⟩, fun a code b word => ?_⟩
  · have : i.val < j.val := earlier
    simp only [beq_eq_false_iff_ne, ne_eq]
    omega
  · refine List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {i j} earlier => ?_)
    simp only [beq_eq_false_iff_ne, ne_eq]
    omega
  · intro a first b second
    obtain ⟨i, inside, rfl⟩ := List.mem_map.mp first
    obtain ⟨j, within, rfl⟩ := List.mem_map.mp second
    have := List.mem_range.mp inside
    have := List.mem_range.mp within
    simp only [beq_eq_false_iff_ne, ne_eq]
    omega
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp code
    obtain ⟨w, member, inWord⟩ := List.mem_flatMap.mp word
    obtain ⟨j, within, rfl⟩ := List.mem_map.mp inWord
    have := List.mem_range.mp within
    have := below w member
    simp only [beq_eq_false_iff_ne, ne_eq]
    omega

private theorem put_all_memory (state : X86RegisterRefinement.State) (values : List (Fin 16 × Word)) :
    (values.foldl (fun s (k, v) => put s k v) state).mem = state.mem := by
  induction values generalizing state with
  | nil => rfl
  | cons first rest ih => rw [List.foldl_cons, ih]; rfl

private theorem put_all_other (state : X86RegisterRefinement.State) (values : List (Fin 16 × Word))
    (register : Register) (special : ∀ i, key i ≠ register) :
    (values.foldl (fun s (k, v) => put s k v) state).regs.get? register = state.regs.get? register := by
  induction values generalizing state with
  | nil => rfl
  | cons first rest ih =>
    rw [List.foldl_cons, ih]
    exact (put_frame state first.1 first.2).registers register
      fun member => special first.1 (Finset.mem_singleton.mp member).symm

theorem mapped_memory : (mapped bytes data registers).mem = Std.ExtHashMap.ofList (pack bytes data) := by
  unfold mapped
  exact put_all_memory _ _

/-- A register holds the last value listed for it. -/
theorem mapped_lookup {i : Fin 16} {word : Word} (listed : registers.reverse.lookup i = some word) :
    lookup (mapped bytes data registers) i = some word := by
  unfold mapped
  generalize (⟨_, (), Std.ExtHashMap.ofList (pack bytes data), (), 0, #[]⟩ : X86RegisterRefinement.State) = state
  induction registers using List.reverseRecOn with
  | nil => cases listed
  | append_singleton init last ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.lookup_cons] at listed
    by_cases same : i = last.1
    · subst same
      simp only [beq_self_eq_true] at listed
      rw [lookup_put_same, Option.some.inj listed]
    · rw [beq_eq_false_iff_ne.mpr same] at listed
      rw [lookup_put_other _ _ _ _ (Ne.symm same)]
      exact ih listed

theorem physical_code (i : ℕ) (within : 32768 + i < 2 ^ 47) :
    ((address codeBase.toInt i).signExtend 52).toNat = 32768 + i := by
  have exact_ := address_toInt codeBase.toInt (by decide : -(2 ^ 47 : Int) ≤ codeBase.toInt)
    (show codeBase.toInt + i < (2 ^ 47 : Int) by change (32768 : Int) + i < 2 ^ 47; exact_mod_cast within) i le_rfl
  have widened : ((address codeBase.toInt i).signExtend 52).toInt = (32768 : Int) + i := by
    rw [BitVec.toInt_signExtend_of_le (by decide), exact_]
    rfl
  rw [← BitVec.toNat_toInt_of_sle (BitVec.sle_iff_toInt_le.mpr
    (by rw [widened]; change (0 : Int) ≤ 32768 + (i : Int); omega)), widened]
  omega

/-- **The machine is about to fetch the first byte of the code.** -/
theorem mapped_at (distinct : Distinct bytes data) (short : 32768 + bytes.size < 2 ^ 47) :
    Nonempty (At (.ofArray bytes) (mapped bytes data registers) codeBase 0) := by
  have placed : X86CodePlacement.Placed (mapped bytes data registers) codeBase.toInt (.ofArray bytes) := by
    intro i byte present
    obtain ⟨within, rfl⟩ := Array.getElem?_eq_some_iff.mp present
    rw [mapped_memory, physical_code i (by omega)]
    exact Std.ExtHashMap.getElem?_ofList_of_mem (k := 32768 + i) (by simp) distinct
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨i, within⟩, rfl⟩))
  refine ⟨⟨⟨control, attributes, ?_, ?_, ?_, ?_, by decide, by decide, ?_⟩, placed, ?_, ?_, 0, ?_, ?_⟩⟩
  case refine_6 => change (32768 : Int) + bytes.size < 2 ^ 47; exact_mod_cast short
  all_goals
    unfold mapped
    rw [put_all_other _ _ _ (by decide)]
    simp [Std.ExtDHashMap.get?_insert]
  rfl

theorem mapped_controls : Nonempty (Controls (mapped bytes data registers)) := by
  refine ⟨⟨visible, ctrs, ?_, ?_⟩⟩
  all_goals
    unfold mapped
    rw [put_all_other _ _ _ (by decide)]
    simp [Std.ExtDHashMap.get?_insert]

/-- A listed word is read at its address. -/
theorem mapped_reads (distinct : Distinct bytes data) {location : ℕ} {value : Word} (listed : (location, value) ∈ data)
    {cell : BitVec 48} (geometry : ∀ i : Fin 8, X86WriteWords.physicalAddress cell i.val = location + i.val) :
    Reads (mapped bytes data registers) cell value := by
  intro i within
  rw [mapped_memory, geometry ⟨i, within⟩]
  exact Std.ExtHashMap.getElem?_ofList_of_mem (k := location + i) (by simp) distinct
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, listed, List.mem_map.mpr ⟨i, List.mem_range.mpr within, rfl⟩⟩))

/-- The bytes of a block are found where they stand in the list that the image is made from. This
is seen without computing the list. -/
theorem code_in_list (front block back : List ℕ) :
    X86PlacedScalar.Code (.ofArray ((front ++ (block ++ back)).map (BitVec.ofNat 8)).toArray) front.length block := by
  refine (NativeImage.encodedAt_iff_points _ _ _ _).mpr fun i inside => ?_
  change ((front ++ (block ++ back)).map (BitVec.ofNat 8)).toArray[front.length + i]? = _
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left inside, List.getElem?_eq_getElem inside]
  rfl

/-- Bytes outside the code's addresses may be written while the code runs. -/
theorem code_apart (written : Finset ℕ) (short : 32768 + bytes.size < 2 ^ 47)
    (checked : ∀ byte ∈ written, byte < 32768 ∨ 32768 + bytes.size ≤ byte) :
    CodeApart (.ofArray bytes) codeBase written := by
  intro i byte present hit
  have within : i < bytes.size := (Array.getElem?_eq_some_iff.mp present).choose
  rw [physical_code i (by omega)] at hit
  rcases checked _ hit with below | above <;> omega

end Mettapedia.Machines.TIsa.Cursors
