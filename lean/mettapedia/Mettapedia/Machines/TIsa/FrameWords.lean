module

public import Mettapedia.Machines.TIsa.WritePolicy

/-!
# The frame's words during a run

A run reads the frame's words through `State.frameWord`. The allowance word
(slot 20) and the receipt word (slot 21) are projections of the state's
allowance and debit, so a read after a debit sees it (`allowance_word`,
`receipt_word`). The region descriptor words (slots `2r` and `2r + 1`) are the
capabilities' base and length when a run starts (`Coherent`); a run changes
neither the capabilities nor the frame (`execute_keeps`), so they stay
coherent at every point a run reaches (`coherent_preserved`).

The controls read the receipt after a debit, in straight-line code and at
every turn of a loop, with allowances that cover and that do not cover the
debits, and read it as BOOL where it is no Boolean word.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FrameWords

open SourceSyntax WordExecution

def pointerSlot (region : Region) : Fin 24 := ⟨2 * region.val, by omega⟩

def lengthSlot (region : Region) : Fin 24 := ⟨2 * region.val + 1, by omega⟩

/-- The frame's region descriptor words are the capabilities' base and length. -/
def Coherent (state : State) : Prop :=
  ∀ region : Region, state.frame (pointerSlot region) = (state.regions region).base ∧
    state.frame (lengthSlot region) = (state.regions region).length

/-- The frame words recording capabilities: slot `2r` is region `r`'s base and slot `2r + 1`
its length; the slots from 18 on are `rest`'s. -/
def record (regions : Region → Capability) (rest : Fin 24 → Word) (slot : Fin 24) : Word :=
  if inside : slot.val < 18 then
    if slot.val % 2 = 0 then (regions ⟨slot.val / 2, by omega⟩).base
    else (regions ⟨slot.val / 2, by omega⟩).length
  else rest slot

theorem record_coherent (state : State) (rest : Fin 24 → Word)
    (recorded : state.frame = record state.regions rest) : Coherent state := by
  intro region
  rw [recorded]
  fin_cases region <;> exact ⟨rfl, rfl⟩

theorem allowance_word (state : State) : state.frameWord 20 = state.budget := by
  simp [State.frameWord]

theorem receipt_word (state : State) : state.frameWord 21 = state.spent := by
  simp [State.frameWord]

theorem descriptor_words (state : State) (coherent : Coherent state) (region : Region) :
    state.frameWord (pointerSlot region) = (state.regions region).base ∧
      state.frameWord (lengthSlot region) = (state.regions region).length := by
  have small := region.isLt
  have apart : ∀ slot : Fin 24, slot.val ≤ 17 → slot ≠ 20 ∧ slot ≠ 21 := by
    intro slot low
    constructor <;> intro same <;> subst same <;> simp at low
  obtain ⟨p20, p21⟩ := apart (pointerSlot region) (by simp only [pointerSlot]; omega)
  obtain ⟨l20, l21⟩ := apart (lengthSlot region) (by simp only [lengthSlot]; omega)
  simp only [State.frameWord, p20, p21, l20, l21, ↓reduceIte]
  exact coherent region

/-- The policy that allows every write and every store. -/
def allowAll : WritePolicy.Policy := ⟨fun _ => true, fun _ _ _ => true⟩

theorem allowAll_accepts (code : Stmt) : allowAll.accepts code = true := by
  induction code with
  | instruction code =>
    cases code <;> simp [WritePolicy.Policy.accepts, WritePolicy.Policy.instruction, allowAll]
  | seq first second one two => simp [WritePolicy.Policy.accepts, one, two]
  | branch _ yes no one two => simp [WritePolicy.Policy.accepts, one, two]
  | counted _ _ _ body inner =>
    simp only [WritePolicy.Policy.accepts, inner, Bool.and_true]
    rfl
  | early _ _ _ _ body inner =>
    simp only [WritePolicy.Policy.accepts, inner, Bool.and_true]
    rfl
  | skip | ret | fund => rfl

/-- **A run keeps the capabilities and the frame**, however it ends. -/
theorem execute_keeps (state : State) (code : Stmt) :
    (execute state code).after.regions = state.regions ∧ (execute state code).after.frame = state.frame :=
  WritePolicy.Closed.execute (holds := fun s => s.regions = state.regions ∧ s.frame = state.frame)
    ⟨fun _ _ _ kept _ => kept, fun _ _ _ _ _ _ kept _ _ => kept, fun _ _ kept => kept⟩
    (allowAll_accepts code) ⟨rfl, rfl⟩

/-- **Coherence holds wherever a run reaches.** -/
theorem coherent_preserved (state : State) (code : Stmt) (coherent : Coherent state) :
    Coherent (execute state code).after := by
  obtain ⟨regions, frame⟩ := execute_keeps state code
  intro region
  rw [regions, frame]
  exact coherent region

namespace Controls

/-- An allowance, a receipt and frame words 20 and 21 recording them. -/
def start (budget spent : Word) : State where
  registers := fun _ => 0
  regions := fun _ => ⟨0, 0, .absent⟩
  frame := fun slot => if slot = 20 then budget else if slot = 21 then spent else 0
  memory := fun _ => none
  budget := budget
  spent := spent

def outcome : Flow → Option (ExitStatus × Word × Word)
  | .returned status payload state => some (status, payload, state.spent)
  | .continuing _ => none

/-- `FUND 3`, then read the receipt word into `v1`, and return it. -/
def debitThenRead : Stmt :=
  .seq (.fund 3) (.seq (.instruction (.loadFrame .u64 1 21)) (.ret .completed 1))

/-- From receipt 2: with allowance 10 the read sees the debit, `(completed, 5, 5)`;
with allowance 4 the debit fails first, `(exhausted, 4, 2)`. -/
theorem read_after_debit :
    outcome (execute (start 10 2) debitThenRead) = some (.completed, 5, 5) ∧
      outcome (execute (start 4 2) debitThenRead) = some (.exhausted, 4, 2) := by
  decide +kernel

/-- From receipt 0 and allowance 3: after `FUND 3` the receipt is 3, which is
no Boolean word, so reading it as BOOL is invalid input. -/
theorem receipt_read_as_boolean :
    outcome (execute (start 3 0)
      (.seq (.fund 3) (.seq (.instruction (.loadFrame .boolean 1 21)) (.ret .completed 1)))) =
        some (.invalidInput, 3, 3) := by
  decide +kernel

/-- Two loop turns, each `FUND 3` then reading the receipt into `v1` and adding it
into `v4`, from receipt 2. -/
def turns : Stmt :=
  .seq (.instruction (.immediate .u64 2 2))
    (.seq (.counted 3 2 2#32
        (.seq (.fund 3) (.seq (.instruction (.loadFrame .u64 1 21))
          (.instruction (.binary .add .u64 4 4 1)))))
      (.seq (.instruction (.binary .add .u64 5 1 4)) (.ret .completed 1)))

/-- With allowance 8 both turns pay: the last read is 8 and the receipt 8. With
allowance 7 the second debit fails: `(exhausted, 4)` with receipt 5. -/
theorem reads_at_every_turn :
    outcome (execute (start 8 2) turns) = some (.completed, 8, 8) ∧
      outcome (execute (start 7 2) turns) = some (.exhausted, 4, 5) ∧
      (match execute (start 8 2) turns with
        | .returned _ _ state => state.registers 4 == 13
        | .continuing _ => false) = true := by
  decide +kernel

end Controls

end Mettapedia.Machines.TIsa.FrameWords
