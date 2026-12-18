module

public import Mettapedia.Machines.TIsa.StoreInstructions.RegisterPlan
public import Mettapedia.Machines.TIsa.FrameWords

/-!
# A register region as one SourceSyntax program

Each stage loads its own operand bank. The bank pointer is the operand
region's descriptor word advanced by the bank's offset in the region, so it
comes from the capability rather than from an address in the code. An
advance copies the actual reply to the match register and enters the next
stage; any other tag exits. Neither case publishes an object-space effect.
The decision trees read the constants zero and one from `v4` and `v1`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.RegisterPlan.TIsa

open SourceSyntax (Stmt)
open WordDecisionProgram (WordState)
open RegisterDispatch (Bank readStep)
open RegisterInstruction (Fields Tag prepare classify transfer)
open Derivation (Matcher Store)
open Derivation.Conditions (RegisterCode Answers PointedMatch)
open PackedOccurrences (Codes)

def moveReply : Stmt := .instruction (.move .u64 9 10)
def testAdvance : Stmt := .instruction (.compare .equal .u64 5 11 (.immediate 3))

/-- The operand bank pointer in `v3`: the operand region's descriptor word, advanced by
`offset` bytes through `v6`. -/
def bankPointer (offset : Nat) : Stmt :=
  .seq (.instruction (.loadFrame .pointer 3 (FrameWords.pointerSlot RegisterDispatch.TIsa.operandRegion)))
    (.seq (.instruction (.immediate .u64 6 (BitVec.ofNat 64 offset)))
      (.instruction (.address RegisterDispatch.TIsa.operandRegion 3 3 (some 6) 0 0)))

def stage (offset : Nat) (rest : Stmt) : Stmt :=
  .seq (bankPointer offset)
    (.seq RegisterDispatch.TIsa.program
      (.seq testAdvance (.branch 5 (.seq moveReply rest) .skip)))

/-- One stage per operand bank, each given by its offset in the operand region. -/
def emit : List Nat → Stmt
  | [] => .skip
  | offset :: rest => stage offset (emit rest)

structure Quiet (before after : WordState) : Prop where
  memory : after.memory = before.memory
  regions : after.regions = before.regions
  frame : after.frame = before.frame
  budget : after.budget = before.budget
  spent : after.spent = before.spent
  zero : after.registers 4 = before.registers 4
  one : after.registers 1 = before.registers 1

theorem Quiet.trans {first middle last : WordState}
    (left : Quiet first middle) (right : Quiet middle last) :
    Quiet first last :=
  ⟨right.memory.trans left.memory, right.regions.trans left.regions,
    right.frame.trans left.frame, right.budget.trans left.budget, right.spent.trans left.spent,
    right.zero.trans left.zero, right.one.trans left.one⟩

def Resident (before : WordState) (banks : List Bank) (fields : List Fields) : Prop :=
  List.Forall₂ (fun bank layout => RegisterDispatch.TIsa.Ready bank layout (before.write 3 bank.pointer)) banks fields

/-- Each bank lies at its offset from the operand region's base. -/
def Placed (before : WordState) (banks : List Bank) (offsets : List Nat) : Prop :=
  List.Forall₂ (fun (bank : Bank) offset =>
    (before.regions RegisterDispatch.TIsa.operandRegion).base.toNat + offset = bank.pointer.toNat) banks offsets

theorem Resident.kept {banks : List Bank} {fields : List Fields} {before after : WordState}
    (resident : Resident before banks fields) (quiet : Quiet before after) : Resident after banks fields := by
  exact resident.imp (fun bank values ready => by
    have region : (after.write 3 bank.pointer).regions = (before.write 3 bank.pointer).regions := quiet.regions
    have memory : (after.write 3 bank.pointer).memory = (before.write 3 bank.pointer).memory := quiet.memory
    exact ⟨region.symm ▸ ready.readable, rfl, region.symm ▸ ready.access,
      fun slot => (WordExecution.State.word_of_memory memory _).trans (ready.data slot)⟩)

theorem Placed.kept {banks : List Bank} {offsets : List Nat} {before after : WordState}
    (placed : Placed before banks offsets) (regions : after.regions = before.regions) :
    Placed after banks offsets := by
  unfold Placed at *
  rw [regions]
  exact placed

/-- The bank pointer of a placed, ready bank, read from a coherent frame. -/
theorem bankPointer_runs (before : WordState) (bank : Bank) (fields : Fields) (offset : Nat)
    (ready : RegisterDispatch.TIsa.Ready bank fields (before.write 3 bank.pointer))
    (coherent : FrameWords.Coherent before)
    (placed : (before.regions RegisterDispatch.TIsa.operandRegion).base.toNat + offset = bank.pointer.toNat) :
    WordExecution.execute before (bankPointer offset) =
      .continuing (((before.write 3 (before.regions RegisterDispatch.TIsa.operandRegion).base).write 6
        (BitVec.ofNat 64 offset)).write 3 bank.pointer) := by
  have access := ready.access 0
  have upper : bank.pointer.toNat ≤ (before.regions RegisterDispatch.TIsa.operandRegion).base.toNat +
      (before.regions RegisterDispatch.TIsa.operandRegion).length.toNat := access.pointerUpper
  have small : offset < 2 ^ 64 := by
    have := bank.pointer.isLt
    omega
  have offsetNat : (BitVec.ofNat 64 offset : Word).toNat = offset := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have loaded : WordExecution.instruction before
      (.loadFrame .pointer 3 (FrameWords.pointerSlot RegisterDispatch.TIsa.operandRegion)) =
        .ok (before.write 3 (before.regions RegisterDispatch.TIsa.operandRegion).base) := by
    rw [← (FrameWords.descriptor_words before coherent RegisterDispatch.TIsa.operandRegion).1]
    rfl
  have indexed : WordExecution.instruction (before.write 3 (before.regions RegisterDispatch.TIsa.operandRegion).base)
      (.immediate .u64 6 (BitVec.ofNat 64 offset)) =
        .ok ((before.write 3 (before.regions RegisterDispatch.TIsa.operandRegion).base).write 6
          (BitVec.ofNat 64 offset)) := rfl
  have addressed := WordExecution.address_region_base
    ((before.write 3 (before.regions RegisterDispatch.TIsa.operandRegion).base).write 6 (BitVec.ofNat 64 offset))
    RegisterDispatch.TIsa.operandRegion 3 3 6 ready.readable rfl access.fits
    (by
      change (BitVec.ofNat 64 offset : Word).toNat ≤
        (before.regions RegisterDispatch.TIsa.operandRegion).length.toNat
      rw [offsetNat]
      omega)
  have target : (BitVec.ofNat 64 ((before.regions RegisterDispatch.TIsa.operandRegion).base.toNat +
      (BitVec.ofNat 64 offset : Word).toNat) : Word) = bank.pointer := by
    rw [offsetNat, placed, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [WordExecution.execute] at addressed
  simp only [bankPointer, WordExecution.execute, loaded, indexed, Structured.Flow.thenContinue]
  rw [addressed]
  exact congrArg (fun word => Structured.Flow.continuing (WordExecution.State.write _ 3 word)) target

private theorem tagged_advance (tag : Tag) : tag.word.zeroExtend 64 = 3 ↔ tag = .advance := by
  cases tag <;> decide +kernel

theorem stage_runs (bank : Bank) (offset : Nat) (rest : Stmt) (before : WordState) (fields : Fields)
    (current : Word)
    (ready : RegisterDispatch.TIsa.Ready bank fields (before.write 3 bank.pointer))
    (coherent : FrameWords.Coherent before)
    (placed : (before.regions RegisterDispatch.TIsa.operandRegion).base.toNat + offset = bank.pointer.toNat)
    (zero : before.registers 4 = 0) (one : before.registers 1 = 1) (supplied : before.registers 9 = current) :
    ∃ after, Quiet before after ∧ after.registers 11 = (fields.route current).word.zeroExtend 64 ∧
      after.registers 10 = fields.update ∧ after.registers 9 = current ∧
      WordExecution.execute before (stage offset rest) =
        if fields.route current = .advance then WordExecution.execute (after.write 9 fields.update) rest
        else .continuing after := by
  let bound := ((before.write 3 (before.regions RegisterDispatch.TIsa.operandRegion).base).write 6
    (BitVec.ofNat 64 offset)).write 3 bank.pointer
  have boundReady : RegisterDispatch.TIsa.Ready bank fields bound :=
    ⟨ready.readable, by simp [bound, WordExecution.State.write], ready.access, ready.data⟩
  obtain ⟨reached, ran, out⟩ := RegisterDispatch.TIsa.executes boundReady current
    (by simpa [bound, WordExecution.State.write] using zero)
    (by simpa [bound, WordExecution.State.write] using one)
    (by simpa [bound, WordExecution.State.write] using supplied)
  let flag := booleanWord (decide (fields.route current = .advance))
  let after := reached.write 5 flag
  have binds : WordExecution.execute before (bankPointer offset) = .continuing bound :=
    bankPointer_runs before bank fields offset ready coherent placed
  have ranAt : WordExecution.execute bound RegisterDispatch.TIsa.program = .continuing reached := ran
  have compares : WordExecution.execute reached testAdvance = .continuing after := by
    change .continuing (reached.write 5 (booleanWord (Comparison.evaluate .equal (reached.registers 11) 3))) =
      Structured.Flow.continuing after
    rw [out.tag]
    have check : Comparison.evaluate .equal ((fields.route current).word.zeroExtend 64) 3 =
        decide (fields.route current = .advance) := by
      apply Bool.eq_iff_iff.mpr
      rw [Comparison.evaluate, beq_iff_eq, decide_eq_true_eq, tagged_advance]
    rw [check]
  have quiet : Quiet before after :=
    ⟨out.memory, out.regions, out.frame, out.budget, out.spent,
      (out.registers 4 (by decide)).trans (by simp [bound, WordExecution.State.write]),
      (out.registers 1 (by decide)).trans (by simp [bound, WordExecution.State.write])⟩
  refine ⟨after, quiet, out.tag, out.update, out.supplied, ?_⟩
  have first : WordExecution.execute before (stage offset rest) =
      WordExecution.execute after (.branch 5 (.seq moveReply rest) .skip) := by
    unfold stage
    rw [WordExecution.execute, binds]
    change WordExecution.execute bound (.seq RegisterDispatch.TIsa.program
      (.seq testAdvance (.branch 5 (.seq moveReply rest) .skip))) = _
    rw [WordExecution.execute, ranAt]
    change WordExecution.execute reached (.seq testAdvance (.branch 5 (.seq moveReply rest) .skip)) = _
    rw [WordExecution.execute, compares]
    rfl
  rw [first, WordExecution.branch_bool after 5 _ _ _ (by rfl)]
  simp only [decide_eq_true_eq]
  by_cases advance : fields.route current = .advance
  · simp only [ite_eq_left advance]
    have moves : WordExecution.execute after moveReply = .continuing (after.write 9 fields.update) := by
      change .continuing (after.write 9 (after.registers 10)) = Structured.Flow.continuing _
      rw [show after.registers 10 = fields.update from out.update]
    rw [WordExecution.execute, moves]
    rfl
  · simp only [ite_eq_right advance]
    rfl

variable {F T V B : Type} [DecidableEq V]
  {M : Matcher T V B} {A : Answers F T V B} {s : Store V} {codec : Codes (PointedMatch V B)}
  {code : RegisterCode F T} {seed : PointedMatch V B} {exit : RegisterCode.Exit F T V B}

/-- Read out the actual dispatch tag and match at the terminal stage. -/
def Reports : ∀ {code seed exit}, Plan M A s codec code seed exit → WordState → Prop
  | code, seed, exit, .last fields _ _, after =>
    readStep codec (prepare M A s code seed) code fields (after.registers 9) (after.registers 11) =
      some (.leave exit) ∧ after.registers 10 = fields.update
  | _, _, _, .next _ _ _ _ rest, after => Reports rest after

theorem executes (plan : Plan M A s codec code seed exit) (before : WordState) (banks : List Bank)
    (offsets : List Nat) (resident : Resident before banks plan.records) (placed : Placed before banks offsets)
    (coherent : FrameWords.Coherent before)
    (zero : before.registers 4 = 0) (one : before.registers 1 = 1)
    (seedReady : before.registers 9 = plan.fields.expected) :
    ∃ after, WordExecution.execute before (emit offsets) = .continuing after ∧
      Quiet before after ∧ Reports plan after ∧ RegisterCode.execute M A s code seed = exit := by
  induction plan generalizing before banks offsets with
  | @last code seed exit fields packed done =>
    cases resident with
    | cons initial empty =>
      cases empty
      rcases placed with _ | ⟨placedHere, placedRest⟩
      rcases placedRest with _ | ⟨_, _⟩
      obtain ⟨after, quiet, tag, reply, current, ran⟩ :=
        stage_runs _ _ (.skip) before fields fields.expected initial coherent placedHere zero one seedReady
      have last := last_tag packed done
      rw [ite_eq_right last] at ran
      refine ⟨after, ran, quiet, ⟨?_, reply⟩, (.last fields packed done : Plan M A s codec code seed exit).exact_exit⟩
      obtain ⟨identity, decoded, route⟩ := RegisterInstruction.route_exact codec _ seed packed
      rw [current, tag, readStep, identity, Option.bind_some, decoded, Option.bind_some,
        RegisterDispatch.read_tag, Option.bind_some, route]
      exact done
  | @next code seed exit fields packed nextSeed walks remaining ih =>
    cases resident with
    | cons initial next =>
      rcases placed with _ | ⟨placedHere, placedRest⟩
      obtain ⟨after, quiet, _, _, _, started⟩ :=
        stage_runs _ _ (emit _) before fields fields.expected initial coherent placedHere zero one seedReady
      have advance := (next_tag packed walks).1
      rw [ite_eq_left advance] at started
      let passed := after.write 9 fields.update
      have keep : Quiet before passed :=
        ⟨quiet.memory, quiet.regions, quiet.frame, quiet.budget, quiet.spent, quiet.zero, quiet.one⟩
      have nextArgs : passed.registers 9 = remaining.fields.expected := passes_value packed walks remaining
      have keptCoherent : FrameWords.Coherent passed := by
        intro region
        rw [show passed.regions = before.regions from keep.regions,
          show passed.frame = before.frame from keep.frame]
        exact coherent region
      obtain ⟨last, ran, same, report, _⟩ := ih passed _ _ (Resident.kept next keep)
        (Placed.kept placedRest keep.regions) keptCoherent
        (keep.zero.trans zero) (keep.one.trans one) nextArgs
      exact ⟨last, started.trans ran, keep.trans same, report,
        (.next fields packed nextSeed walks remaining : Plan M A s codec code seed exit).exact_exit⟩

end Mettapedia.Machines.TIsa.StoreInstructions.RegisterPlan.TIsa
