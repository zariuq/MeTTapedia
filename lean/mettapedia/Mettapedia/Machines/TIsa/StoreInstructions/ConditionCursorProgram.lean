module

public import Mettapedia.Machines.TIsa.WordExecution
public import Mettapedia.Machines.TIsa.StoreInstructions.ConditionAnswerTape

/-!
# t-ISA word program for the condition cursor

The header is three words: position, length, and the base of the
immutable reply tape. A live candidate writes back just the incremented
position. Exit codes distinguish exhaustion, rejection, and success.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ConditionCursorProgram

open SourceSyntax
open WordExecution (Usable QwordAccess)
abbrev WordState := WordExecution.State

def headerRegion : Region := 0
def tapeRegion : Region := 1

def writeTag (value : Word) : Stmt := .instruction (.immediate .u64 8 value)

def loads : Stmt :=
  .seq (.instruction (.load .u64 .word64 headerRegion 1 0 0))
    (.seq (.instruction (.load .u64 .word64 headerRegion 2 0 8))
      (.instruction (.load .u64 .word64 headerRegion 3 0 16)))

def available : Instr := .compare .lessUnsigned .u64 5 1 (.register 2)
def addressReply : Instr := .address tapeRegion 4 3 (some 1) 3 0
def readReply : Instr := .load .u64 .word64 tapeRegion 7 4 0
def increment : Stmt :=
  .seq (.instruction (.immediate .u64 6 1)) (.instruction (.binary .add .u64 1 1 6))
def save : Instr := .store .word64 headerRegion 0 0 1
def discriminate : Instr := .compare .notEqual .u64 5 7 (.immediate 0)

def availableProgram : Stmt :=
  .seq (.instruction addressReply) (.seq (.instruction readReply)
    (.seq increment (.seq (.instruction save)
      (.seq (.instruction discriminate) (.branch 5 (writeTag 2) (writeTag 1))))))

def program : Stmt :=
  .seq loads (.seq (.instruction available) (.branch 5 availableProgram (writeTag 0)))

def atReply (state : WordState) (pos : Nat) : Nat :=
  (state.regions tapeRegion).base.toNat + 8 * pos

def atPosition (state : WordState) : Nat := (state.regions headerRegion).base.toNat

structure Ready (words : List Word) (pos : Nat) (state : WordState) : Prop where
  header : Usable (state.regions headerRegion) 24
  tape : Usable (state.regions tapeRegion) (8 * words.length)
  pointer : state.registers 0 = (state.regions headerRegion).base
  position : state.memory (atPosition state) = some (BitVec.ofNat 64 pos)
  length : state.memory (atPosition state + 8) = some (BitVec.ofNat 64 words.length)
  base : state.memory (atPosition state + 16) = some (state.regions tapeRegion).base
  replies : ∀ i, ∀ inside : i < words.length, state.memory (atReply state i) = some words[i]
  bounded : pos ≤ words.length
  apart : atPosition state + 24 ≤ (state.regions tapeRegion).base.toNat ∨
    (state.regions tapeRegion).base.toNat + 8 * words.length ≤ atPosition state

private def loaded (state : WordState) (words : List Word) (pos : Nat) : WordState :=
  ((state.write 1 (BitVec.ofNat 64 pos)).write 2 (BitVec.ofNat 64 words.length)).write 3
    (state.regions tapeRegion).base

private theorem load_header {words : List Word} {pos : Nat} {state : WordState}
    (ready : Ready words pos state) : WordExecution.execute state loads = .continuing (loaded state words pos) := by
  let a := state.write 1 (BitVec.ofNat 64 pos)
  let b := a.write 2 (BitVec.ofNat 64 words.length)
  have first := WordExecution.load_base state headerRegion 24 0 ready.header (by decide) (by decide)
    1 0 0 (by decide) ready.pointer _ ready.position
  have second := WordExecution.load_base a headerRegion 24 8 ready.header (by decide) (by decide)
    2 0 8 (by decide) (by simpa [a, WordExecution.State.write] using ready.pointer) _ ready.length
  have third := WordExecution.load_base b headerRegion 24 16 ready.header (by decide) (by decide)
    3 0 16 (by decide) (by simpa [a, b, WordExecution.State.write] using ready.pointer) _ ready.base
  simp only [loads, WordExecution.execute, first, WordExecution.Flow.thenContinue,
    ← show a = state.write 1 (BitVec.ofNat 64 pos) from rfl, second, third, loaded, a, b]

private theorem address_index (cap : WordExecution.Capability) (len pos : Nat)
    (usable : Usable cap (8 * len)) (inside : pos < len) :
    MemoryInstructions.address? ⟨cap.base.toNat, cap.length.toNat⟩ cap.base.toNat pos 3 0 =
      some (cap.base.toNat + 8 * pos) := by
  let range : ByteRange := ⟨cap.base.toNat, cap.length.toNat⟩
  let target := cap.base.toNat + 8 * pos
  have enough := usable.enough
  have fits := usable.fits
  have valid : range.valid64 = true := by
    change decide (cap.base.toNat < 2^64 ∧ cap.base.toNat + cap.length.toNat ≤ 2^64) = true
    exact decide_eq_true ⟨cap.base.isLt, by omega⟩
  apply (MemoryInstructions.address?_iff _ _ _ _ _ _).mpr
  refine ⟨target, (checkedAddress?_iff _ _ _ _ _ _).mpr ⟨?_, ?_⟩,
    (checkedAddress?_iff _ _ _ _ _ _).mpr ⟨?_, ?_⟩⟩
  · simp [AddressAdmitted, addressTarget, addressSum, valid, range, ByteRange.stop]; omega
  · simp [target, addressTarget, addressSum]; omega
  · simp [AddressAdmitted, addressTarget, addressSum, valid, range, ByteRange.stop, target]; omega
  · simp [addressTarget, addressSum, target]; omega

private theorem access_reply {words : List Word} {pos : Nat} {state : WordState}
    (ready : Ready words pos state) (inside : pos < words.length) :
    QwordAccess (state.regions tapeRegion) (BitVec.ofNat 64 (atReply state pos)) 0 (atReply state pos) := by
  have enough := ready.tape.enough
  have fits := ready.tape.fits
  have aligned := ready.tape.aligned
  have noWrap : (BitVec.ofNat 64 (atReply state pos)).toNat = atReply state pos := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    unfold atReply
    omega
  refine ⟨fits, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [noWrap]; unfold atReply; omega
  · rw [noWrap]; unfold atReply; omega
  · unfold atReply; omega
  · unfold atReply; omega
  · rw [noWrap]; rfl
  · unfold atReply; omega

open WordExecution (instruction scalarInstruction)
open WordExecution.State (write store)

abbrev run := WordExecution.execute

private theorem inst_ok {s next : WordState} {i : Instr} (ran : instruction s i = .ok next) :
    run s (.instruction i) = .continuing next := by
  simp only [run, WordExecution.execute, ran]

private theorem seq_ok {s next : WordState} {first : Stmt} (rest : Stmt)
    (ran : run s first = .continuing next) :
    run s (.seq first rest) = run next rest := by
  simp only [run, WordExecution.execute, ran, WordExecution.Flow.thenContinue]

private theorem branch_ok (s : WordState) (reg : Reg) (flag : Bool) (yes no : Stmt)
    (found : s.registers reg = booleanWord flag) :
    run s (.branch reg yes no) = run s (if flag then yes else no) :=
  WordExecution.branch_bool s reg flag yes no found

def Reached (words : List Word) (pos : Nat) (before after : WordState) : Prop :=
  after.budget = before.budget ∧ after.spent = before.spent ∧
  after.regions = before.regions ∧ after.frame = before.frame ∧
  after.registers 0 = before.registers 0 ∧
  if inside : pos < words.length then
    after.registers 7 = words[pos] ∧
    after.registers 8 = (if words[pos] ≠ 0 then 2 else 1) ∧
    after.memory = (before.store (atPosition before) (BitVec.ofNat 64 (pos + 1))).memory
  else
    after.registers 8 = 0 ∧ after.memory = before.memory

private theorem set_tag (s : WordState) (value : Word) :
    run s (writeTag value) = .continuing (s.write 8 value) := rfl

theorem executes {words : List Word} {pos : Nat} {state : WordState} (ready : Ready words pos state) :
    ∃ after, run state program = .continuing after ∧ Reached words pos state after := by
  let head := loaded state words pos
  let checked := head.write 5 (booleanWord (decide (pos < words.length)))
  have fits := ready.tape.fits
  have enough := ready.tape.enough
  have posBound : pos < 2 ^ 64 := by have := ready.bounded; omega
  have lenBound : words.length < 2 ^ 64 := by omega
  have comparison :
      Comparison.evaluate .lessUnsigned (BitVec.ofNat 64 pos) (BitVec.ofNat 64 words.length) =
        decide (pos < words.length) := by
    change decide ((BitVec.ofNat 64 pos).toNat < (BitVec.ofNat 64 words.length).toNat) = _
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt posBound, Nat.mod_eq_of_lt lenBound]
  have cmp : instruction head available = .ok checked := by
    simp [head, checked, loaded, available, instruction, scalarInstruction, Instr.destination?, Instr.reads,
      ScalarInstructions.evaluate, ScalarInstructions.compareWords, ScalarInstructions.narrow, write, Function.update, comparison]
  have branch : run state program = run checked (if pos < words.length then availableProgram else writeTag 0) := by
    have flag : checked.registers 5 = booleanWord (decide (pos < words.length)) := by simp [checked, write]
    rw [program, seq_ok _ (load_header ready), seq_ok _ (inst_ok cmp)]
    rw [branch_ok checked 5 _ _ _ flag]
    simp only [decide_eq_true_eq]
  by_cases inside : pos < words.length
  · let word := words[pos]
    let addr := checked.write 4 (BitVec.ofNat 64 (atReply state pos))
    let read := addr.write 7 word
    let one := read.write 6 1
    let bumped := one.write 1 (BitVec.ofNat 64 (pos + 1))
    let saved := bumped.store (atPosition state) (BitVec.ofNat 64 (pos + 1))
    let tagged := saved.write 5 (booleanWord (decide (word ≠ 0)))
    have mode : (state.regions tapeRegion).mode ≠ .absent := by rw [ready.tape.writable]; decide
    have addrCall := address_index (state.regions tapeRegion) words.length pos ready.tape inside
    have posNat : (BitVec.ofNat 64 pos).toNat = pos := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt posBound]
    have form : instruction checked addressReply = .ok addr := by
      simp only [addressReply, instruction, show checked.regions = state.regions from rfl, if_neg mode,
        show checked.registers 3 = (state.regions tapeRegion).base from rfl,
        show checked.registers 1 = BitVec.ofNat 64 pos from rfl, Option.map_some, Option.getD_some,
        show (3 : Fin 4).val = 3 from rfl, show (0 : BitVec 32).toInt = 0 from rfl, posNat, addrCall]
      rfl
    have load : instruction addr readReply = .ok read := by
      have step := WordExecution.load_qword addr tapeRegion 7 4 0 (atReply state pos) word
        mode (access_reply (state := state) ready inside) (ready.replies pos inside)
      exact step
    have addOne : instruction read (.immediate .u64 6 1) = .ok one := rfl
    have bump : instruction one (.binary .add .u64 1 1 6) = .ok bumped := by
      simp [one, read, addr, checked, head, loaded, bumped, instruction, scalarInstruction, Instr.destination?,
        Instr.reads, ScalarInstructions.evaluate, ScalarInstructions.boolInputs, ScalarInstructions.normalize, Binary.evaluate,
        write, Function.update, ← BitVec.ofNat_add_ofNat]
    have keep : bumped.registers 0 = (bumped.regions headerRegion).base := by
      simpa [bumped, one, read, addr, checked, head, loaded, write, Function.update] using ready.pointer
    have savePosition : instruction bumped save = .ok saved := by
      exact WordExecution.store_base bumped headerRegion 24 0 ready.header
        (by decide) (by decide) 0 1 0 (by decide) keep
    have compare : Comparison.evaluate .notEqual word 0 = decide (word ≠ 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Comparison.evaluate, bne_iff_ne, decide_eq_true_eq]
    have select : instruction saved discriminate = .ok tagged := by
      change @Except.ok ExitStatus WordState
        (saved.write 5 (booleanWord (Comparison.evaluate .notEqual (saved.registers 7) 0))) = .ok tagged
      rw [show saved.registers 7 = word from rfl, compare]
    let tag : Word := if word ≠ 0 then 2 else 1
    refine ⟨tagged.write 8 tag, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · rw [branch, if_pos inside]
      have inc : run read increment = .continuing bumped :=
        (seq_ok _ (inst_ok addOne)).trans (inst_ok bump)
      rw [availableProgram, seq_ok _ (inst_ok form), seq_ok _ (inst_ok load),
        seq_ok _ inc, seq_ok _ (inst_ok savePosition), seq_ok _ (inst_ok select)]
      have flag : tagged.registers 5 = booleanWord (decide (word ≠ 0)) := by simp [tagged, write]
      rw [branch_ok tagged 5 _ _ _ flag]
      simp only [decide_eq_true_eq]
      by_cases success : word ≠ 0
      · simp only [tag, if_pos success, set_tag]
      · simp only [tag, if_neg success, set_tag]
    · rw [dif_pos inside]
      exact ⟨rfl, rfl, rfl⟩
  · refine ⟨checked.write 8 0, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · rw [branch, if_neg inside, set_tag]
    · rw [dif_neg inside]
      exact ⟨rfl, rfl⟩

/-- The exact write footprint permits another candidate or a retry on
the same tape. The header and tape cannot be overlaid. -/
theorem Reached.ready {words : List Word} {pos : Nat} {before after : WordState}
    (ready : Ready words pos before) (ran : Reached words pos before after) :
    Ready words (if pos < words.length then pos + 1 else pos) after := by
  obtain ⟨_, _, regions, _, pointer, out⟩ := ran
  have sameHeader : atPosition after = atPosition before := by simp only [atPosition, regions]
  have sameReply (i : Nat) : atReply after i = atReply before i := by simp only [atReply, regions]
  have samePointer : after.registers 0 = (after.regions headerRegion).base :=
    pointer.trans (ready.pointer.trans (congrArg (fun r => (r headerRegion).base) regions).symm)
  by_cases inside : pos < words.length
  · rw [dif_pos inside] at out
    obtain ⟨_, _, memory⟩ := out
    rw [if_pos inside]
    have notAt (i : Nat) (existsAt : i < words.length) : atReply before i ≠ atPosition before := by
      unfold atReply
      rcases ready.apart with left | right <;> omega
    have sameCell (address : Nat) (distinct : address ≠ atPosition before) :
        after.memory address = before.memory address := by
      rw [memory]
      simp only [store, Function.update_of_ne distinct]
    refine ⟨regions.symm ▸ ready.header, regions.symm ▸ ready.tape, samePointer, ?_, ?_, ?_, ?_, inside, ?_⟩
    · rw [sameHeader, memory]
      simp [store]
    · rw [sameHeader, sameCell _ (by omega)]
      exact ready.length
    · rw [sameHeader, sameCell _ (by omega), regions]
      exact ready.base
    · intro i existsAt
      rw [sameReply, sameCell _ (notAt i existsAt)]
      exact ready.replies i existsAt
    · rw [sameHeader, regions]
      exact ready.apart
  · rw [dif_neg inside] at out
    have memory := out.2
    rw [if_neg inside]
    refine ⟨regions.symm ▸ ready.header, regions.symm ▸ ready.tape, samePointer, ?_, ?_, ?_, ?_, ready.bounded, ?_⟩
    · rw [sameHeader, memory]; exact ready.position
    · rw [sameHeader, memory]; exact ready.length
    · rw [sameHeader, memory, regions]; exact ready.base
    · intro i existsAt
      rw [sameReply, memory]
      exact ready.replies i existsAt
    · rw [sameHeader, regions]; exact ready.apart

/-- Zero in the exit tag means exhaustion. Zero in the offered word
means a candidate was tried and rejected. -/
def offered (after : WordState) : Option Word :=
  if after.registers 8 = 0 then none else some (after.registers 7)

section Conditions

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition)
open Derivation (Matcher Store Instruction)
open Derivation.Conditions
open PackedOccurrences (Codes)
open ConditionAnswerTape (Tape window readStep)

variable {F T V B : Type} [DecidableEq V]
  {codes : Codes (B × V)} {M : Matcher T V B} {A : Answers F T V B}
  {c : Condition F T} {m : PointedMatch V B} {points : List V}

theorem exact_step (tape : Tape codes M A c m points) {pos : Nat} {before after : WordState}
    (ready : Ready tape.words pos before) (ran : Reached tape.words pos before after)
    (P : List (RuleWithCondition F T)) (a : Nat) (s : Store V) (sk : Success F T) (fk : Failure F T V B) :
    readStep codes a s c sk m fk points pos (offered after) =
      Derivation.Conditions.execute M A P
        (if pos < tape.words.length then .answerCandidate else .fail) (.ask a s c sk (points.drop pos) m fk) := by
  have fits := ready.tape.fits
  have enough := ready.tape.enough
  have wordFits : tape.words.length < 2 ^ 64 := by omega
  have length : (window tape wordFits).count = tape.words.length := by rw [ConditionAnswerTape.window_count, tape.length]
  obtain ⟨_, _, _, _, _, outcome⟩ := ran
  by_cases inside : pos < tape.words.length
  · rw [dif_pos inside] at outcome
    obtain ⟨value, tag, _⟩ := outcome
    have readWord : offered after = some tape.words[pos] := by
      unfold offered
      rw [tag, value]
      by_cases accept : tape.words[pos] ≠ 0
      · rw [if_pos accept]
        rfl
      · rw [if_neg accept]
        rfl
    rw [readWord, if_pos inside]
    have nativeInside : pos < (window tape wordFits).count := length.symm ▸ inside
    simpa only [ConditionAnswerTape.window_entries, List.getElem_toArray] using
      ConditionAnswerTape.candidate_exact P tape wordFits a s sk fk pos nativeInside
  · rw [dif_neg inside] at outcome
    have gone : pos = (window tape wordFits).count := by rw [length]; have bound := ready.bounded; omega
    rw [offered, outcome.1, if_pos rfl, if_neg inside]
    exact ConditionAnswerTape.exhausted_exact P tape wordFits a s sk fk pos gone

end Conditions

end Mettapedia.Machines.TIsa.StoreInstructions.ConditionCursorProgram
