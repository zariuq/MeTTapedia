module

public import Mettapedia.Machines.TIsa.StoreInstructions.RegisterStageX86
public import Mettapedia.Machines.TIsa.StoreInstructions.RegisterPlan

/-! The fetched x86 trace of the complete prepared register prefix. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.RegisterPlan.X86

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls)
open X86PlacedScalar (Code)
open RegisterDispatch (Bank words readStep)
open RegisterInstruction (Fields prepare)
open MemoryBinding (Native)
open Derivation (Matcher Store)
open Derivation.Conditions (RegisterCode Answers PointedMatch)
open PackedOccurrences (Codes)

local instance : MemoryPrimitives := X86Memory.ordinary

abbrev ImagePart := Bank × Fields

def emit (exit : Nat) : ℕ → List ImagePart → List ℕ
  | _, [] => []
  | start, (bank, fields) :: rest =>
    emitStage bank fields start exit ++ emit exit (start + stageWidth) rest

inductive Placed (image : NativeImage.View) (exit : Nat) : ℕ → List ImagePart → Prop where
  | nil {start : ℕ} : Placed image exit start []
  | cons {start : ℕ} {bank : Bank} {fields : Fields} {rest : List ImagePart} :
    StagePlaced image bank fields start exit → Placed image exit (start + stageWidth) rest →
    Placed image exit start ((bank, fields) :: rest)

theorem placed_of_emitted (image : NativeImage.View) (exit : Nat) (parts : List ImagePart) (start : ℕ)
    (room : start + (emit exit start parts).length ≤ image.size)
    (target : exit ≤ image.size) (short : image.size < 2^31)
    (code : Code image start (emit exit start parts)) : Placed image exit start parts := by
  induction parts generalizing start with
  | nil => exact .nil
  | cons first rest ih =>
    obtain ⟨bank, fields⟩ := first
    obtain ⟨one, later⟩ := NativeWords.code_append
      (show Code image start (emitStage bank fields start exit ++ emit exit (start + stageWidth) rest) from code)
    rw [stage_size] at later
    simp only [emit, List.length_append, stage_size] at room
    exact .cons (stage_placed image bank fields start exit (by omega) target short one)
      (ih _ (by omega) later)

def Resident (native : Native) (parts : List ImagePart) : Prop :=
  ∀ part ∈ parts, WordFrameTransfer.X86.Ready part.1 (words part.2) native

theorem Resident.kept {before after : Native} {parts : List ImagePart}
    (resident : Resident before parts) (quiet : X86StateFrame.Frame writes ∅ before after) :
    Resident after parts :=
  fun part member i => (resident part member i).preserved quiet (by simp)

variable {F T V B : Type} [DecidableEq V]
  {M : Matcher T V B} {A : Answers F T V B} {s : Store V} {codec : Codes (PointedMatch V B)}
  {code : RegisterCode F T} {seed : PointedMatch V B} {result : RegisterCode.Exit F T V B}

/-- Decode the actual value, current match and tag of the last stage.
All earlier stages have advanced their reply handle. -/
def Reports : ∀ {code seed result}, Plan M A s codec code seed result → Native → Prop
  | code, seed, result, .last fields _ _, after =>
    ∃ current tag, lookup after 9 = some current ∧ lookup after 11 = some tag ∧
      lookup after 10 = some fields.update ∧
      readStep codec (prepare M A s code seed) code fields current tag = some (.leave result)
  | _, _, _, .next _ _ _ _ rest, after => Reports rest after

set_option maxHeartbeats 750000 in
theorem fetched (plan : Plan M A s codec code seed result) (parts : List ImagePart)
    (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start exit : Nat} {before : Native}
    (point : At image before base start) (controls : Controls before) (placed : Placed image exit start parts)
    (aligned : parts.map Prod.snd = plan.records) (resident : Resident before parts)
    (zero : lookup before 0 = some 0) (one : lookup before 1 = some 1) (three : lookup before 14 = some 3)
    (atSeed : lookup before 9 = some plan.fields.expected) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ fuel after, (X86FuelPrefix.fetches fuel).run before = .ok () after ∧
      X86StateFrame.Frame writes ∅ before after ∧ Nonempty (At image after base exit) ∧
      Reports plan after ∧ RegisterCode.execute M A s code seed = result := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  induction plan generalizing parts before start with
  | @last code seed result fields packed done =>
    cases placed with
    | nil => simp [Plan.records] at aligned
    | @cons _ bank actual rest codeHere _ =>
      obtain ⟨sameFields, _⟩ : actual = fields ∧ rest.map Prod.snd = [] := List.cons.inj aligned
      subst actual
      have present : WordFrameTransfer.X86.Ready bank (words fields) before :=
        resident (bank, fields) List.mem_cons_self
      have active : lookup before 9 = some fields.expected := atSeed
      obtain ⟨after, ran, out⟩ := stage_fetched bank fields fields.expected other extra vector
        (image := image) (base := base) (start := start) (exit := exit) (before := before)
        point controls codeHere present zero one three active
      have noAdvance := last_tag packed done
      have atExit : Nonempty (At image after base exit) := by simpa only [if_neg noAdvance] using out.endpoint
      have matchReg : lookup after 9 = some fields.expected := by simpa only [if_neg noAdvance] using out.nextMatch
      refine ⟨_, after, ran, out.frame, atExit, ⟨_, _, matchReg, out.tag, out.reply, ?_⟩,
        (.last fields packed done : Plan M A s codec code seed result).exact_exit⟩
      obtain ⟨decoded, update, route⟩ := RegisterInstruction.route_exact codec _ seed packed
      rw [readStep, decoded, Option.bind_some, update, Option.bind_some, RegisterDispatch.read_tag,
        Option.bind_some, route]
      exact done
  | @next code seed result fields packed nextSeed walks remaining ih =>
    cases placed with
    | nil => simp [Plan.records] at aligned
    | @cons _ bank actual rest codeHere codeRest =>
      obtain ⟨sameFields, later⟩ : actual = fields ∧ rest.map Prod.snd = remaining.records := List.cons.inj aligned
      subst actual
      have present : WordFrameTransfer.X86.Ready bank (words fields) before :=
        resident (bank, fields) List.mem_cons_self
      have active : lookup before 9 = some fields.expected := atSeed
      obtain ⟨middle, ran, out⟩ := stage_fetched bank fields fields.expected other extra vector
        (image := image) (base := base) (start := start) (exit := exit) (before := before)
        point controls codeHere present zero one three active
      have advance := (next_tag packed walks).1
      have next : Nonempty (At image middle base (start + stageWidth)) := by
        simpa only [if_pos advance] using out.endpoint
      obtain ⟨next⟩ := next
      have matchReg : lookup middle 9 = some remaining.fields.expected := by
        simpa only [if_pos advance, passes_value packed walks remaining] using out.nextMatch
      have held : Resident middle rest := Resident.kept
        (fun part member => resident part (List.mem_cons_of_mem _ member)) out.frame
      obtain ⟨fuel, after, suffix, same, endpoint, report, _⟩ := ih rest next
        (controls.transport out.frame writes_data) codeRest later held
        ((out.frame.lookup 0 (by decide)).trans zero) ((out.frame.lookup 1 (by decide)).trans one)
        ((out.frame.lookup 14 (by decide)).trans three) matchReg
      exact ⟨_, after, X86FuelPrefix.fetches_then _ fuel before middle after ran suffix,
        (out.frame.trans same).mono (by simp) (by simp), endpoint, report,
        (.next fields packed nextSeed walks remaining : Plan M A s codec code seed result).exact_exit⟩

end Mettapedia.Machines.TIsa.StoreInstructions.RegisterPlan.X86
