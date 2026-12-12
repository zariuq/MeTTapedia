module

public import Mettapedia.Machines.TIsa.StoreInstructions.RegisterPlan

/-!
# A register region as one SourceSyntax program

Each stage loads its own operand bank. An advance copies the actual reply
to the match register and enters the next stage; any other tag exits.
Neither case publishes an object-space effect.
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

def stage (bank : Bank) (rest : Stmt) : Stmt :=
  .seq (.instruction (.immediate .u64 3 bank.pointer))
    (.seq RegisterDispatch.TIsa.program
      (.seq testAdvance (.branch 5 (.seq moveReply rest) .skip)))

def emit : List Bank → Stmt
  | [] => .skip
  | bank :: rest => stage bank (emit rest)

structure Quiet (before after : WordState) : Prop where
  memory : after.memory = before.memory
  regions : after.regions = before.regions
  frame : after.frame = before.frame
  budget : after.budget = before.budget
  spent : after.spent = before.spent
  zero : after.registers 0 = before.registers 0
  one : after.registers 1 = before.registers 1

theorem Quiet.trans {first middle last : WordState}
    (left : Quiet first middle) (right : Quiet middle last) :
    Quiet first last :=
  ⟨right.memory.trans left.memory, right.regions.trans left.regions,
    right.frame.trans left.frame, right.budget.trans left.budget, right.spent.trans left.spent,
    right.zero.trans left.zero, right.one.trans left.one⟩

def Resident (before : WordState) (banks : List Bank) (fields : List Fields) : Prop :=
  List.Forall₂ (fun bank layout => RegisterDispatch.TIsa.Ready bank layout (before.write 3 bank.pointer)) banks fields

theorem Resident.kept {banks : List Bank} {fields : List Fields} {before after : WordState}
    (resident : Resident before banks fields) (quiet : Quiet before after) : Resident after banks fields := by
  exact resident.imp (fun bank values ready => by
    have region : (after.write 3 bank.pointer).regions = (before.write 3 bank.pointer).regions := quiet.regions
    have memory : (after.write 3 bank.pointer).memory = (before.write 3 bank.pointer).memory := quiet.memory
    exact ⟨region.symm ▸ ready.readable, rfl, region.symm ▸ ready.access, memory.symm ▸ ready.data⟩)

private theorem tagged_advance (tag : Tag) : tag.word.zeroExtend 64 = 3 ↔ tag = .advance := by
  cases tag <;> decide +kernel

theorem stage_runs (bank : Bank) (rest : Stmt) (before : WordState) (fields : Fields) (current : Word)
    (ready : RegisterDispatch.TIsa.Ready bank fields (before.write 3 bank.pointer))
    (zero : before.registers 0 = 0) (one : before.registers 1 = 1) (supplied : before.registers 9 = current) :
    ∃ after, Quiet before after ∧ after.registers 11 = (fields.route current).word.zeroExtend 64 ∧
      after.registers 10 = fields.update ∧ after.registers 9 = current ∧
      WordExecution.execute before (stage bank rest) =
        if fields.route current = .advance then WordExecution.execute (after.write 9 fields.update) rest
        else .continuing after := by
  let bound := before.write 3 bank.pointer
  obtain ⟨reached, ran, out⟩ := RegisterDispatch.TIsa.executes ready current zero one supplied
  let flag := booleanWord (decide (fields.route current = .advance))
  let after := reached.write 5 flag
  have binds : WordExecution.execute before (.instruction (.immediate .u64 3 bank.pointer)) = .continuing bound := rfl
  have ranAt : WordExecution.execute bound RegisterDispatch.TIsa.program = .continuing reached := ran
  have compares : WordExecution.execute reached testAdvance = .continuing after := by
    change .continuing (reached.write 5 (booleanWord (Comparison.evaluate .equal (reached.registers 11) 3))) =
      WordExecution.Flow.continuing after
    rw [out.tag]
    have check : Comparison.evaluate .equal ((fields.route current).word.zeroExtend 64) 3 =
        decide (fields.route current = .advance) := by
      apply Bool.eq_iff_iff.mpr
      rw [Comparison.evaluate, beq_iff_eq, decide_eq_true_eq, tagged_advance]
    rw [check]
  have quiet : Quiet before after :=
    ⟨out.memory, out.regions, out.frame, out.budget, out.spent,
      out.registers 0 (by decide), out.registers 1 (by decide)⟩
  refine ⟨after, quiet, out.tag, out.update, out.supplied, ?_⟩
  have first : WordExecution.execute before (stage bank rest) =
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
  · simp only [if_pos advance]
    have moves : WordExecution.execute after moveReply = .continuing (after.write 9 fields.update) := by
      change .continuing (after.write 9 (after.registers 10)) = WordExecution.Flow.continuing _
      rw [show after.registers 10 = fields.update from out.update]
    rw [WordExecution.execute, moves]
    rfl
  · simp only [if_neg advance]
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
    (resident : Resident before banks plan.records)
    (zero : before.registers 0 = 0) (one : before.registers 1 = 1)
    (seedReady : before.registers 9 = plan.fields.expected) :
    ∃ after, WordExecution.execute before (emit banks) = .continuing after ∧
      Quiet before after ∧ Reports plan after ∧ RegisterCode.execute M A s code seed = exit := by
  induction plan generalizing before banks with
  | @last code seed exit fields packed done =>
    cases resident with
    | cons initial empty =>
      cases empty
      obtain ⟨after, quiet, tag, reply, current, ran⟩ :=
        stage_runs _ (.skip) before fields fields.expected initial zero one seedReady
      have last := last_tag packed done
      rw [if_neg last] at ran
      refine ⟨after, ran, quiet, ⟨?_, reply⟩, (.last fields packed done : Plan M A s codec code seed exit).exact_exit⟩
      obtain ⟨identity, decoded, route⟩ := RegisterInstruction.route_exact codec _ seed packed
      rw [current, tag, readStep, identity, Option.bind_some, decoded, Option.bind_some,
        RegisterDispatch.read_tag, Option.bind_some, route]
      exact done
  | @next code seed exit fields packed nextSeed walks remaining ih =>
    cases resident with
    | cons initial next =>
      obtain ⟨after, quiet, _, _, _, started⟩ :=
        stage_runs _ (emit _) before fields fields.expected initial zero one seedReady
      have advance := (next_tag packed walks).1
      rw [if_pos advance] at started
      let passed := after.write 9 fields.update
      have keep : Quiet before passed :=
        ⟨quiet.memory, quiet.regions, quiet.frame, quiet.budget, quiet.spent, quiet.zero, quiet.one⟩
      have nextArgs : passed.registers 9 = remaining.fields.expected := passes_value packed walks remaining
      obtain ⟨last, ran, same, report, _⟩ := ih passed _ (Resident.kept next keep) (keep.zero.trans zero)
        (keep.one.trans one) nextArgs
      exact ⟨last, started.trans ran, keep.trans same, report,
        (.next fields packed nextSeed walks remaining : Plan M A s codec code seed exit).exact_exit⟩

end Mettapedia.Machines.TIsa.StoreInstructions.RegisterPlan.TIsa
