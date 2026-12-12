module

public import Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutX86

/-! A suspended continuation can keep a choice above the cut. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory.Examples

open ChoiceSegment
open PackedOccurrences (Codes)
open WordFrameTransfer (address)

def sample (keep : Bool) : Segment Word :=
  ⟨[17, 18, 17, 20, 21, 22, 23, 24], [0, 2, 5], if keep then [5] else []⟩

theorem sample_valid (keep : Bool) : (sample keep).Valid := by
  cases keep <;>
    exact ⟨by simp [sample], by simp [sample], by decide⟩

theorem a_cut_changes_search_but_keeps_a_holder :
    view (sample true) = [22, 17, 17] ∧
    view (cut (sample true) 1) = [17] ∧
    (cut (sample true) 1).records.length = 6 ∧
    (cut (sample true) 1).records[5]? = some 22 := by decide +kernel

theorem reopening_uses_only_retired_space :
    view (push (cut (sample true) 1) 99) = [99, 17] ∧
    (push (cut (sample true) 1) 99).records[5]? = some 22 ∧
    (push (cut (sample true) 1) 99).records[6]? = some 99 := by decide +kernel

/-- Wrong: keep only the extent needed by the logical stack, and regard
its whole complement as allocatable. Five valid subsequent appends
under that allocator reach and overwrite a suspended continuation. -/
def forgetHolder : Segment Word :=
  let original := sample true
  ⟨original.records.take (activeFloor original 1), original.active.take 1, original.held⟩

theorem forgetting_the_holder_is_not_a_valid_cut : ¬ forgetHolder.Valid := by
  intro bad
  have live : 5 ∈ forgetHolder.held := by decide
  have below := bad.held 5 live
  change 5 < 1 at below
  omega

theorem premature_reuse_overwrites_the_live_record :
    (([98, 98, 98, 98, 99] : List Word).foldl (fun s frame => push s frame) forgetHolder).records[5]? =
      some 99 ∧ (sample true).records[5]? = some 22 := by decide +kernel

def header : WordRegion.Region 2 :=
  ⟨4096, by decide, X86CanonicalSpan.area_low _ _ (by decide), by decide⟩
def input : WordRegion.Region 3 :=
  ⟨8192, by decide, X86CanonicalSpan.area_low _ _ (by decide), by decide⟩
def handles : WordRegion.Region 3 :=
  ⟨12288, by decide, X86CanonicalSpan.area_low _ _ (by decide), by decide⟩
def arena : WordRegion.Region 8 :=
  ⟨16384, by decide, X86CanonicalSpan.area_low _ _ (by decide), by decide⟩
def layout : Layout 3 8 :=
  ⟨header, input, handles, arena, Or.inl (by decide), Or.inl (by decide), Or.inl (by decide)⟩

def codec : Codes Word :=
  ⟨some, some, fun {_ _} encoded => encoded.symm⟩

def machine (keep : Bool) : WordExecution.State :=
  let initial := sample keep
  ⟨fun r => if r = 3 then input.pointer else if r = 6 then header.pointer else 0,
    fun r => if r = TIsa.operandRegion then ⟨8192, 24, .readOnly⟩
      else if r = TIsa.headerRegion then ⟨4096, 16, .readWrite⟩ else ⟨0, 0, .absent⟩,
    fun _ => 0,
    fun loc => if loc = 4096 then some 3 else if loc = 4104 then some 8
      else if loc = 8192 then some (operands initial 1 0)
      else if loc = 8200 then some (operands initial 1 1)
      else if loc = 8208 then some (operands initial 1 2)
      else if 12288 ≤ loc ∧ loc < 12312 then initial.active[(loc - 12288) / 8]?.map word
      else if 16384 ≤ loc ∧ loc < 16448 then initial.records[(loc - 16384) / 8]?
      else none,
    100, 0⟩

theorem resident (keep : Bool) : Represents (TIsa.read (machine keep)) layout codec (sample keep) := by
  have savedHandles : ∀ (k : Bool) (i : Fin 3),
      (machine k).memory (address layout.handles i) =
        some (word ((sample k).active[i.val]'i.isLt)) := by decide +kernel
  have savedRecords : ∀ (k : Bool) (i : Fin 8),
      (machine k).memory (address layout.arena i) =
        some ((sample k).records[i.val]'i.isLt) := by decide +kernel
  refine ⟨by change 3 ≤ 3; decide, by change 8 ≤ 8; decide, rfl, rfl, ?_, ?_⟩
  · intro i bound
    exact savedHandles keep ⟨i, bound⟩
  · intro i bound
    exact ⟨_, rfl, savedRecords keep ⟨i, bound⟩⟩

theorem ready (keep : Bool) : TIsa.Ready layout (operands (sample keep) 1) (machine keep) := by
  cases keep
  all_goals
    refine ⟨by decide, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> rfl
    · intro i
      fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · intro i
      fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def run (keep : Bool) : Option (Option Word × Option Word × Option Word) :=
  match WordExecution.execute (machine keep) TIsa.program with
  | .continuing after => some (after.memory 4096, after.memory 4104, after.memory 16424)
  | .returned .. => none

theorem holder_moves_only_the_reusable_extent :
    run true = some (some 1, some 6, some 22) ∧
    run false = some (some 1, some 1, some 22) := by decide +kernel

def image : NativeImage.View :=
  NativeImage.View.ofArray (((X86.emit layout (operands (sample true) 1) 0) ++ [0x90]).map
    (BitVec.ofNat 8)).toArray

theorem native_cut_has_the_same_bytes_for_either_holder (keep : Bool) :
    X86.Placed image layout (operands (sample keep) 1) 0 := by
  apply X86.placed_of_emitted
  · decide +kernel
  · decide +kernel
  · cases keep <;> decide +kernel

end Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory.Examples
