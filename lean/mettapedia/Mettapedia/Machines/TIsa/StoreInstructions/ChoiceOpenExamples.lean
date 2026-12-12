module

public import Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutExamples
public import Mettapedia.Machines.TIsa.StoreInstructions.ChoiceOpenTIsa
public import Mettapedia.Machines.TIsa.StoreInstructions.ChoiceOpenX86

/-! Real opening instructions with a pinned frame above the cut. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory.Examples

open ChoiceSegment

def afterCut := cut (sample true) 1

theorem site : OpenSite layout afterCut :=
  ⟨by decide +kernel, by decide +kernel, Or.inl (by decide)⟩

def prepareOpen (cutState : WordExecution.State) : WordExecution.State :=
  { cutState with
    registers := fun r =>
      if r = 2 then handles.pointer else if r = 3 then arena.pointer else
      if r = 6 then header.pointer else if r = 7 then 2 else
      if r = 8 then 7 else if r = 9 then 6 else if r = 10 then 99 else cutState.registers r
    regions := fun r =>
      if r = TIsa.arenaRegion then ⟨16384, 64, .readWrite⟩
      else if r = TIsa.handleRegion then ⟨12288, 24, .readWrite⟩ else cutState.regions r }

def cutState : WordExecution.State :=
  match WordExecution.execute (machine true) TIsa.program with
  | .continuing after => after
  | .returned .. => machine true

theorem open_ready : TIsa.OpenReady site 99 (prepareOpen cutState) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  all_goals exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem open_resident : Represents (TIsa.read (prepareOpen cutState)) layout codec afterCut := by
  obtain ⟨previous, ran, _, stores⟩ := TIsa.cut_exact layout (sample true) (sample_valid true) 1
    (machine true) (resident true) (ready true)
  change Represents (TIsa.read cutState) layout codec (cut (sample true) 1)
  unfold cutState
  rw [ran]
  exact stores

def runOpened : Option (Option Word × Option Word × Option Word × Option Word × Option Word) := do
  match WordExecution.execute (machine true) TIsa.program with
  | .returned .. => none
  | .continuing after =>
    match WordExecution.execute (prepareOpen after) (TIsa.openProgram site) with
    | .returned .. => none
    | .continuing next =>
      some (next.memory 4096, next.memory 4104, next.memory 12296, next.memory 16424, next.memory 16432)

theorem opening_after_cut_writes_a_safe_slot :
    runOpened = some (some 2, some 7, some 6, some 22, some 99) := by decide +kernel

theorem overlapping_handle_and_payload_banks_are_refused :
    ¬ Aside handles handles := by
  intro clash
  rcases clash with first | second <;> omega

def openImage : NativeImage.View :=
  NativeImage.View.ofArray (((X86.openEmit site) ++ [0x90]).map (BitVec.ofNat 8)).toArray

theorem native_places_the_opening : X86.OpenPlaced openImage site 0 :=
  X86.open_placed_of_emitted openImage site 0 (by decide +kernel) (by decide +kernel)

end Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory.Examples
