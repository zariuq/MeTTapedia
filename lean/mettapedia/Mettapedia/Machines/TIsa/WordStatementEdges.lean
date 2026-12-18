module

public import Mettapedia.Machines.TIsa.StatementEdges
public import Mettapedia.Machines.TIsa.WordRecipes

/-!
# t-ISA statements as programs of transform edges

The word machine's instance of `StatementEdges`. Its cells (`WordCell`) are the recipes' cells
(registers, one cell per byte, the base, length and mode words of the capabilities), the allowance,
the receipt and the frame words. Every instruction has edges (`instructionEdges`) whose effects are
local resource rewrites:

* a scalar instruction takes its operand registers and makes its destination
  (`ScalarInstructions.recipe`'s guard);
* ADDR, LOAD and STORE are their recipes (`MemoryInstructions`), LOAD and STORE with one edge per
  address the access can form;
* a frame load reads the frame word, or the allowance or the receipt at slots 20 and 21;
* CHECKED makes its destination when it does not overflow;
* each failure is an edge to the halt reading only the cells that decide it: the operands of a
  scalar instruction, the capability words and pointer of an access (and the accessed bytes for a
  load whose bytes are missing or not of its type), the frame word of a frame load, the operands of
  CHECKED (with `overflow`).

`realizes` proves that these edges realize every instruction step, both ways it can end, so
`run_is_chain` gives the main theorem: **every run of a t-ISA statement is a chain of firings of its
compiled edges** (`execute_is_chain`), ending at the exit point with the final state's cells, or at
the halt point with the run's outcome and payload. Every edge has its cells in a finite window
(`window`), so the configurations are finite multisets of cells (`inside_window`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.WordStatementEdges

open SourceSyntax WordExecution Cells CellEffects Control StatementEdges

/-! ## Cells -/

/-- **The cells of the word machine**: the recipes' cells, the allowance, the receipt and the frame
words. -/
inductive WordCell where
  | data (key : WordRecipes.Key)
  | budget
  | spent
  | frame (slot : Fin 24)
  deriving DecidableEq

/-- The cells of a state. -/
def cells (state : State) : WordCell → Word
  | .data key => WordRecipes.cells state key
  | .budget => state.budget
  | .spent => state.spent
  | .frame slot => state.frame slot

/-- The cell a frame load reads: the allowance at slot 20, the receipt at slot 21, otherwise the
frame word. -/
def frameCell (slot : Fin 24) : WordCell :=
  if slot = 20 then .budget else if slot = 21 then .spent else .frame slot

theorem cells_frameCell (state : State) (slot : Fin 24) : cells state (frameCell slot) = state.frameWord slot := by
  unfold frameCell State.frameWord
  split_ifs <;> rfl

theorem cells_write (state : State) (register : Reg) (value : Word) :
    cells (state.write register value) = Function.update (cells state) (.data (.register register)) value := by
  funext cell
  cases cell with
  | data key =>
      simp only [cells]
      rw [WordRecipes.cells_write]
      by_cases same : key = .register register
      · subst same
        simp
      · rw [Function.update_of_ne same, Function.update_of_ne (fun equal => same (WordCell.data.inj equal))]
        rfl
  | budget => rw [Function.update_of_ne (by simp)]; rfl
  | spent => rw [Function.update_of_ne (by simp)]; rfl
  | frame slot => rw [Function.update_of_ne (by simp)]; rfl

/-- A register's cell on the run's cells. -/
def registerSlot (register : Reg) : Slot WordCell := .cell (.data (.register register))

/-! ## The edges of an instruction -/

/-- A recipe over the recipes' cells, on the run's cells. -/
def lift (recipe : Recipe WordRecipes.Key) : Recipe (Slot WordCell) :=
  ⟨recipe.inputs.map (fun key => .cell (.data key)), recipe.outputs.map (fun key => .cell (.data key)),
    recipe.guard⟩

/-- A frame load: the word it reads, checked at its type, into the destination. -/
def frameRecipe (ty : TypeTag) (destination : Reg) (slot : Fin 24) : Recipe (Slot WordCell) :=
  ⟨[.cell (frameCell slot)], [registerSlot destination], fun inputs outputs => match inputs, outputs with
    | [word], [result] => MemoryInstructions.checkedWord ty word == some result
    | _, _ => false⟩

/-- CHECKED that does not overflow. -/
def checkedRecipe (operation : Checked) (destination left right : Reg) : Recipe (Slot WordCell) :=
  ⟨[registerSlot left, registerSlot right], [registerSlot destination], fun inputs outputs =>
    match inputs, outputs with
    | [a, b], [result] => !operation.overflows a b && result == operation.evaluate a b
    | _, _ => false⟩

/-- A scalar instruction into its destination. -/
def scalarRecipe (code : Instr) (destination : Reg) : Recipe (Slot WordCell) :=
  ⟨code.reads.map registerSlot, [registerSlot destination], (ScalarInstructions.recipe code destination).guard⟩

/-- A failure: when the cells read pass, the halt with the status as outcome and payload. -/
def failing (reads : List (Slot WordCell)) (passes : List Word → Bool) (status : ExitStatus) :
    Recipe (Slot WordCell) :=
  halting reads passes status (fun _ => status.word)

/-- The capability words of a region and a pointer register, on the run's cells. -/
def accessReads (region : Region) (pointer : Reg) : List (Slot WordCell) :=
  (Memory.capabilityKeys region.val ++ [Memory.Key.register pointer]).map fun key => .cell (.data key)

/-- The capability words, the pointer register and an access's bytes, on the run's cells. -/
def valueReads (region : Region) (pointer : Reg) (address width : ℕ) : List (Slot WordCell) :=
  (Memory.capabilityKeys region.val ++ Memory.Key.register pointer :: Memory.byteKeys address width).map
    fun key => .cell (.data key)

/-- The cells ADDR reads, on the run's cells. -/
def addressReads (region : Region) (pointer : Reg) (index : Option Reg) : List (Slot WordCell) :=
  (Memory.capabilityKeys region.val ++ [Memory.Key.register pointer] ++ index.toList.map Memory.Key.register).map
    fun key => .cell (.data key)

/-- ADDR fails: its region absent or its address outside the region. -/
def addressFails (index : Option Reg) (scale : Fin 4) (displacement : BitVec 32) : List Word → Bool
  | base :: length :: mode :: pointer :: values =>
      !(mode == 1 || mode == 2) ||
        ((MemoryInstructions.indexValue? index values).bind
          (MemoryInstructions.addressValue base length pointer scale displacement)).isNone
  | _ => false

/-- An access fails before its bytes: its region not of the mode it needs, or the access outside it. -/
def boundsFails (writing : Bool) (width : Width) (displacement : BitVec 32) : List Word → Bool
  | [base, length, mode, pointer] =>
      (if writing then mode != 2 else !(mode == 1 || mode == 2)) ||
        (Memory.access? base length pointer displacement.toInt width.bytes).isNone
  | _ => false

/-- A load fails at its bytes: a byte missing, or the number not of its type. -/
def valueFails (ty : TypeTag) (width : Width) (displacement : BitVec 32) (address : ℕ) : List Word → Bool
  | base :: length :: mode :: pointer :: bytes =>
      (mode == 1 || mode == 2) &&
        Memory.access? base length pointer displacement.toInt width.bytes == some address &&
        (MemoryInstructions.loadValue ty bytes).isNone
  | _ => false

/-- CHECKED overflows. -/
def checkedFails (operation : Checked) : List Word → Bool
  | [a, b] => operation.overflows a b
  | _ => false

/-- The edges of a scalar instruction: into its destination, or to the halt when it has no value. -/
def scalarEdges (halt : Word) (code : Instr) (point next : Word) : Edges WordCell := fun e =>
  match code.destination? with
  | some destination =>
      e = edge point next (scalarRecipe code destination) ∨
      e = edge point halt (failing (code.reads.map registerSlot)
        (fun words => (ScalarInstructions.evaluate code words).isNone) .invalidInput)
  | none => e = edge point halt (failing [] (fun _ => true) .invalidInput)

/-- **The edges of an instruction** from a point to the next, its failures to the halt. -/
def instructionEdges (halt : Word) (code : Instr) (point next : Word) : Edges WordCell := fun e =>
  match code with
  | .loadFrame ty destination slot =>
      e = edge point next (frameRecipe ty destination slot) ∨
      e = edge point halt (failing [.cell (frameCell slot)]
        (fun words => words.all fun word => (MemoryInstructions.checkedWord ty word).isNone) .invalidInput)
  | .address region destination pointer index scale displacement =>
      e = edge point next (lift (MemoryInstructions.addressRecipe region.val destination pointer index scale
        displacement)) ∨
      e = edge point halt (failing (addressReads region pointer index) (addressFails index scale displacement)
        .invalidInput)
  | .load ty width region destination pointer displacement =>
      (∃ address, address + width.bytes ≤ 2 ^ 64 ∧ e = edge point next
        (lift (MemoryInstructions.loadRecipe ty width region.val destination pointer displacement.toInt address))) ∨
      e = edge point halt (failing (accessReads region pointer) (boundsFails false width displacement) .invalidInput) ∨
      (∃ address, address + width.bytes ≤ 2 ^ 64 ∧ e = edge point halt
        (failing (valueReads region pointer address width.bytes) (valueFails ty width displacement address)
          .invalidInput))
  | .store width region pointer displacement value =>
      (∃ address, address + width.bytes ≤ 2 ^ 64 ∧ e = edge point next
        (lift (MemoryInstructions.storeRecipe width region.val pointer value displacement.toInt address))) ∨
      e = edge point halt (failing (accessReads region pointer) (boundsFails true width displacement) .invalidInput)
  | .checked operation destination left right =>
      e = edge point next (checkedRecipe operation destination left right) ∨
      e = edge point halt (failing [registerSlot left, registerSlot right] (checkedFails operation) .overflow)
  | code => scalarEdges halt code point next e

/-- **The layout of the word machine**: register, allowance and receipt cells, the halt point and the
instruction edges. -/
def layout (halt : Word) : Layout WordCell PEmpty false where
  register register := .data (.register register)
  budget := .budget
  spent := .spent
  halt := halt
  instruction := instructionEdges halt

/-- **The encoding of the word machine's states.** -/
def encoding (halt : Word) : Encoding machineView (layout halt) where
  cells := cells
  read _ _ := rfl
  budget _ := rfl
  spent _ := rfl
  write := cells_write
  setSpent state value := by
    change cells {state with spent := value} = Function.update (cells state) WordCell.spent value
    funext cell
    cases cell with
    | data key =>
        rw [Function.update_of_ne (show WordCell.data key ≠ WordCell.spent by simp)]
        cases key <;> rfl
    | budget => rw [Function.update_of_ne (show WordCell.budget ≠ WordCell.spent by simp)]; rfl
    | spent => exact (Function.update_self (β := fun _ => Word) WordCell.spent value (cells state)).symm
    | frame slot => rw [Function.update_of_ne (show WordCell.frame slot ≠ WordCell.spent by simp)]; rfl

/-! ## The edges realize the instruction steps -/

section Realize

variable {halt : Word} {keys : Finset (Location (Slot WordCell))}

/-- Through a lifted recipe the run's cells read as the recipes' cells. -/
theorem lift_guard (recipe : Recipe WordRecipes.Key) (before after : State) (remaining remaining' : ℕ → Word)
    (outcome outcome' payload payload' : Word) :
    (lift recipe).guard ((lift recipe).inputs.map (slots (cells before) remaining outcome payload))
      ((lift recipe).outputs.map (slots (cells after) remaining' outcome' payload')) =
    recipe.guard (recipe.inputs.map (WordRecipes.cells before)) (recipe.outputs.map (WordRecipes.cells after)) := by
  simp only [lift, List.map_map]
  rfl

/-- A lifted recipe keeps every cell its recipe does not write, when the step keeps the allowance,
the receipt and the frame. -/
theorem lift_outside (recipe : Recipe WordRecipes.Key) (before after : State) (remaining : ℕ → Word)
    (outcome payload : Word)
    (kept : ∀ key, key ∉ recipe.writes → WordRecipes.cells after key = WordRecipes.cells before key)
    (budget : after.budget = before.budget) (spent : after.spent = before.spent)
    (frame : after.frame = before.frame) :
    ∀ slot, slot ∉ (lift recipe).writes →
      slots (cells before) remaining outcome payload slot = slots (cells after) remaining outcome payload slot := by
  intro slot outside
  cases slot with
  | cell cell =>
      cases cell with
      | data key =>
          have notWritten : key ∉ recipe.writes := fun written => outside (by
            simp only [lift, Recipe.writes, List.mem_toFinset, List.mem_map] at written ⊢
            exact ⟨key, written, rfl⟩)
          exact (kept key notWritten).symm
      | budget => simp [slots, cells, budget]
      | spent => simp [slots, cells, spent]
      | frame => simp [slots, cells, frame]
  | remaining => rfl
  | outcome => rfl
  | payload => rfl

/-- A register write keeps every slot but the register's. -/
theorem write_outside (state : State) (register : Reg) (value : Word) (remaining : ℕ → Word) (outcome payload : Word)
    (slot : Slot WordCell) (different : slot ≠ registerSlot register) :
    slots (cells state) remaining outcome payload slot =
      slots (cells (state.write register value)) remaining outcome payload slot := by
  cases slot with
  | cell cell =>
      simp only [slots]
      rw [cells_write, Function.update_of_ne (fun same => different (by rw [same]; rfl))]
  | remaining => rfl
  | outcome => rfl
  | payload => rfl

/-- A write into a register by an edge into it. -/
theorem writes_register {effect : Recipe (Slot WordCell)} {register : Reg}
    (outputs : effect.outputs = [registerSlot register]) (state : State) (value : Word) (remaining : ℕ → Word)
    (outcome payload : Word) :
    ∀ slot, slot ∉ effect.writes →
      slots (cells state) remaining outcome payload slot =
        slots (cells (state.write register value)) remaining outcome payload slot := by
  intro slot outside
  apply write_outside
  intro same
  apply outside
  simp [Recipe.writes, outputs, same]

/-- The machine's word cells after a register write. -/
theorem word_write (state : State) (register : Reg) (value : Word) :
    WordRecipes.cells (state.write register value) = Function.update (WordRecipes.cells state) (.register register) value :=
  WordRecipes.cells_write state register value

/-- **A scalar step is a chain of firings of its edges.** -/
theorem scalar_continues {code : Instr} {point next : Word} (inside : Inside (scalarEdges halt code point next) keys)
    (state after : State) (remaining : ℕ → Word) (outcome payload : Word)
    (ran : scalarInstruction state code = .ok after) :
    Chain (scalarEdges halt code point next) keys (config point (cells state) remaining outcome payload)
      (config next (cells after) remaining outcome payload) := by
  unfold scalarInstruction at ran
  cases located : code.destination? with
  | none => rw [located] at ran; cases ran
  | some destination =>
      rw [located] at ran
      cases computed : ScalarInstructions.evaluate code (code.reads.map state.registers) with
      | none => rw [computed] at ran; cases ran
      | some value =>
          rw [computed] at ran
          cases ran
          have member : scalarEdges halt code point next (edge point next (scalarRecipe code destination)) := by
            unfold scalarEdges
            rw [located]
            exact .inl rfl
          apply moves inside member
          · simp only [scalarRecipe, ScalarInstructions.recipe, List.map_map, List.map_cons, List.map_nil]
            have reads : code.reads.map (slots (cells state) remaining outcome payload ∘ registerSlot) =
                code.reads.map state.registers := rfl
            rw [reads, computed]
            simp [slots, registerSlot, cells, WordRecipes.cells, State.write]
          · exact writes_register rfl state value remaining outcome payload

/-- **A scalar step that fails is a firing to the halt.** -/
theorem scalar_fails {code : Instr} {point next : Word} (inside : Inside (scalarEdges halt code point next) keys)
    (state : State) (status : ExitStatus) (remaining : ℕ → Word) (outcome payload : Word)
    (ran : scalarInstruction state code = .error status) :
    Chain (scalarEdges halt code point next) keys (config point (cells state) remaining outcome payload)
      (config halt (cells state) remaining status.word status.word) := by
  unfold scalarInstruction at ran
  cases located : code.destination? with
  | none =>
      rw [located] at ran
      cases ran
      have member : scalarEdges halt code point next (edge point halt (failing [] (fun _ => true) .invalidInput)) := by
        unfold scalarEdges
        rw [located]
      exact halts (layout := layout halt) inside member (cells state) remaining outcome payload rfl
  | some destination =>
      rw [located] at ran
      cases computed : ScalarInstructions.evaluate code (code.reads.map state.registers) with
      | some value => rw [computed] at ran; cases ran
      | none =>
          rw [computed] at ran
          cases ran
          have member : scalarEdges halt code point next (edge point halt (failing (code.reads.map registerSlot)
              (fun words => (ScalarInstructions.evaluate code words).isNone) .invalidInput)) := by
            unfold scalarEdges
            rw [located]
            exact .inr rfl
          have reads : (code.reads.map registerSlot).map (slots (cells state) remaining outcome payload) =
              code.reads.map state.registers := by
            rw [List.map_map]
            rfl
          exact halts (layout := layout halt) inside member (cells state) remaining outcome payload
            (by rw [reads, computed]; rfl)

/-- The stored bytes, read at the access's byte cells, are the bytes of the stored value. -/
theorem stored_bytes (state : State) (width : Width) (address : ℕ) (source : Reg) :
    (Memory.byteKeys address width.bytes).map
        (WordRecipes.cells (state.storeBytes address (unpackBytes width.bytes (state.registers source)))) =
      Memory.byteWords (unpackBytes width.bytes (state.registers source)) := by
  have length := unpackBytes_length width.bytes (state.registers source)
  apply List.ext_getElem
  · simp [Memory.byteKeys, Memory.byteWords, unpackBytes_length]
  · intro index first _
    have within : index < width.bytes := by simpa [Memory.byteKeys] using first
    simp only [Memory.byteKeys, List.getElem_map, List.getElem_range, Memory.byteWords]
    simp only [WordRecipes.cells, State.storeBytes]
    rw [WordRecipes.writeBytes_at _ _ _ index (by rw [length]; exact within),
      List.getElem?_eq_getElem (by rw [length]; exact within)]
    rfl

/-- A store keeps every recipe cell outside its access. -/
theorem stored_outside (state : State) (width : Width) (region : Region) (pointer source : Reg)
    (displacement : BitVec 32) (address : ℕ) :
    ∀ key, key ∉ (MemoryInstructions.storeRecipe width region.val pointer source displacement.toInt address).writes →
      WordRecipes.cells (state.storeBytes address (unpackBytes width.bytes (state.registers source))) key =
        WordRecipes.cells state key := by
  intro key outside
  rw [WordRecipes.cells_storeBytes, unpackBytes_length, ← WordRecipes.storeRecipe_writes width region.val pointer
    source displacement.toInt address]
  exact CellEffects.overwrite_outside _ _ _ key outside

/-- **A load is a chain of firings**, both ways it ends. -/
theorem load_realized {ty : TypeTag} {width : Width} {region : Region} {destination pointer : Reg}
    {displacement : BitVec 32} {point next : Word}
    (inside : Inside (instructionEdges halt (.load ty width region destination pointer displacement) point next) keys)
    (state : State) (remaining : ℕ → Word) (outcome payload : Word) :
    match instruction state (.load ty width region destination pointer displacement) with
    | .ok after => Chain (instructionEdges halt (.load ty width region destination pointer displacement) point next)
        keys (config point (cells state) remaining outcome payload) (config next (cells after) remaining outcome payload)
    | .error status => Chain (instructionEdges halt (.load ty width region destination pointer displacement) point next)
        keys (config point (cells state) remaining outcome payload) (config halt (cells state) remaining status.word
          status.word) := by
  have bounds : instructionEdges halt (.load ty width region destination pointer displacement) point next
      (edge point halt (failing (accessReads region pointer) (boundsFails false width displacement) .invalidInput)) :=
    .inr (.inl rfl)
  have boundsReads : (accessReads region pointer).map (slots (cells state) remaining outcome payload) =
      [(state.regions region).base, (state.regions region).length,
        WordRecipes.modeWord (state.regions region).mode, state.registers pointer] := by
    simp [accessReads, Memory.capabilityKeys, slots, cells, WordRecipes.cells, region.isLt]
  by_cases absent : (state.regions region).mode = .absent
  · have run : instruction state (.load ty width region destination pointer displacement) = .error .invalidInput := by
      simp only [instruction, absent, ↓reduceIte]
    rw [run]
    apply halts (layout := layout halt) inside bounds (cells state) remaining outcome payload
    rw [boundsReads]
    simp [boundsFails, absent, WordRecipes.modeWord]
  · have readable := (WordRecipes.readable_iff _).mpr absent
    cases located : (state.regions region).access? (state.registers pointer) displacement width.bytes with
    | none =>
        have run : instruction state (.load ty width region destination pointer displacement) =
            .error .invalidInput := by
          simp only [instruction, absent, ↓reduceIte, located, Option.bind_none]
        rw [run]
        apply halts (layout := layout halt) inside bounds (cells state) remaining outcome payload
        rw [boundsReads]
        have outsideRegion : Memory.access? (state.regions region).base (state.regions region).length
            (state.registers pointer) displacement.toInt width.bytes = none := located
        simp [boundsFails, outsideRegion]
    | some address =>
        have fits := Memory.access?_no_wrap _ _ _ _ _ _ located
        have value : instructionEdges halt (.load ty width region destination pointer displacement) point next
            (edge point halt (failing (valueReads region pointer address width.bytes)
              (valueFails ty width displacement address) .invalidInput)) := .inr (.inr ⟨address, fits, rfl⟩)
        have reads : (valueReads region pointer address width.bytes).map (slots (cells state) remaining outcome payload) =
            (Memory.capabilityKeys region.val ++ Memory.Key.register pointer ::
              Memory.byteKeys address width.bytes).map (WordRecipes.cells state) := by
          simp only [valueReads, List.map_map]
          rfl
        have mode : WordRecipes.cells state (.capabilityMode region.val) = 1 ∨
            WordRecipes.cells state (.capabilityMode region.val) = 2 := by
          rw [WordRecipes.mode_cells]
          exact readable
        have access : Memory.access? (WordRecipes.cells state (.capabilityBase region.val))
            (WordRecipes.cells state (.capabilityLength region.val)) (WordRecipes.cells state (.register pointer))
            displacement.toInt width.bytes = some address := by
          rw [WordRecipes.access_cells, located]
        cases fetched : state.read address width.bytes with
        | none =>
            have run : instruction state (.load ty width region destination pointer displacement) =
                .error .invalidInput := by
              simp only [instruction, absent, ↓reduceIte, located, Option.bind_some, fetched]
            rw [run]
            apply halts (layout := layout halt) inside value (cells state) remaining outcome payload
            rw [reads]
            have loaded := WordRecipes.loadValue_cells state ty address width.bytes
            rw [fetched, Option.bind_none] at loaded
            simp only [Memory.capabilityKeys, List.cons_append, List.nil_append, List.map_cons, valueFails]
            rw [access, loaded]
            rcases mode with live | live <;> simp [live]
        | some word =>
            cases checked : MemoryInstructions.checkedWord ty word with
            | none =>
                have run : instruction state (.load ty width region destination pointer displacement) =
                    .error .invalidInput := by
                  simp only [instruction, absent, ↓reduceIte, located, Option.bind_some, fetched, checked]
                rw [run]
                apply halts (layout := layout halt) inside value (cells state) remaining outcome payload
                rw [reads]
                have loaded := WordRecipes.loadValue_cells state ty address width.bytes
                rw [fetched, Option.bind_some, checked] at loaded
                simp only [Memory.capabilityKeys, List.cons_append, List.nil_append, List.map_cons, valueFails]
                rw [access, loaded]
                rcases mode with live | live <;> simp [live]
            | some loadedValue =>
                have run : instruction state (.load ty width region destination pointer displacement) =
                    .ok (state.write destination loadedValue) := by
                  simp only [instruction, absent, ↓reduceIte, located, Option.bind_some, fetched, checked]
                rw [run]
                have member : instructionEdges halt (.load ty width region destination pointer displacement) point next
                    (edge point next (lift (MemoryInstructions.loadRecipe ty width region.val destination pointer
                      displacement.toInt address))) := .inl ⟨address, fits, rfl⟩
                apply moves inside member
                · rw [lift_guard]
                  apply (MemoryInstructions.load_guard_iff _ _ _ _ _ _ _ _ _).mpr
                  refine ⟨mode, access, ?_⟩
                  rw [WordRecipes.loadValue_cells, fetched, Option.bind_some, checked, word_write,
                    Function.update_self]
                · exact writes_register rfl state loadedValue remaining outcome payload

/-- **A store is a chain of firings**, both ways it ends. -/
theorem store_realized {width : Width} {region : Region} {pointer source : Reg} {displacement : BitVec 32}
    {point next : Word}
    (inside : Inside (instructionEdges halt (.store width region pointer displacement source) point next) keys)
    (state : State) (remaining : ℕ → Word) (outcome payload : Word) :
    match instruction state (.store width region pointer displacement source) with
    | .ok after => Chain (instructionEdges halt (.store width region pointer displacement source) point next)
        keys (config point (cells state) remaining outcome payload) (config next (cells after) remaining outcome payload)
    | .error status => Chain (instructionEdges halt (.store width region pointer displacement source) point next)
        keys (config point (cells state) remaining outcome payload) (config halt (cells state) remaining status.word
          status.word) := by
  have bounds : instructionEdges halt (.store width region pointer displacement source) point next
      (edge point halt (failing (accessReads region pointer) (boundsFails true width displacement) .invalidInput)) :=
    .inr rfl
  have boundsReads : (accessReads region pointer).map (slots (cells state) remaining outcome payload) =
      [(state.regions region).base, (state.regions region).length,
        WordRecipes.modeWord (state.regions region).mode, state.registers pointer] := by
    simp [accessReads, Memory.capabilityKeys, slots, cells, WordRecipes.cells, region.isLt]
  by_cases writable : (state.regions region).mode = .readWrite
  · cases located : (state.regions region).access? (state.registers pointer) displacement width.bytes with
    | none =>
        have run : instruction state (.store width region pointer displacement source) = .error .invalidInput := by
          simp only [instruction, writable, ne_eq, not_true_eq_false, ↓reduceIte, located]
        rw [run]
        apply halts (layout := layout halt) inside bounds (cells state) remaining outcome payload
        rw [boundsReads]
        have outsideRegion : Memory.access? (state.regions region).base (state.regions region).length
            (state.registers pointer) displacement.toInt width.bytes = none := located
        simp [boundsFails, outsideRegion]
    | some address =>
        have fits := Memory.access?_no_wrap _ _ _ _ _ _ located
        have run : instruction state (.store width region pointer displacement source) =
            .ok (state.storeBytes address (unpackBytes width.bytes (state.registers source))) := by
          simp only [instruction, writable, ne_eq, not_true_eq_false, ↓reduceIte, located]
        rw [run]
        have member : instructionEdges halt (.store width region pointer displacement source) point next
            (edge point next (lift (MemoryInstructions.storeRecipe width region.val pointer source displacement.toInt
              address))) := .inl ⟨address, fits, rfl⟩
        apply moves inside member
        · rw [lift_guard]
          apply (MemoryInstructions.store_guard_iff _ _ _ _ _ _ _ _).mpr
          refine ⟨?_, ?_, stored_bytes state width address source⟩
          · rw [WordRecipes.mode_cells]
            exact (WordRecipes.writable_iff _).mpr writable
          · rw [WordRecipes.access_cells, located]
        · exact lift_outside _ state _ remaining outcome payload
            (stored_outside state width region pointer source displacement address) rfl rfl rfl
  · have run : instruction state (.store width region pointer displacement source) = .error .invalidInput := by
      simp only [instruction, ne_eq, writable, not_false_eq_true, ↓reduceIte]
    rw [run]
    apply halts (layout := layout halt) inside bounds (cells state) remaining outcome payload
    rw [boundsReads]
    have modeWord : WordRecipes.modeWord (state.regions region).mode ≠ 2 :=
      fun two => writable ((WordRecipes.writable_iff _).mp two)
    simp only [boundsFails, ↓reduceIte, Bool.or_eq_true, bne_iff_ne]
    exact .inl modeWord

/-- **ADDR is a chain of firings**, both ways it ends. -/
theorem address_realized {region : Region} {destination pointer : Reg} {index : Option Reg} {scale : Fin 4}
    {displacement : BitVec 32} {point next : Word}
    (inside : Inside (instructionEdges halt (.address region destination pointer index scale displacement) point next)
      keys)
    (state : State) (remaining : ℕ → Word) (outcome payload : Word) :
    match instruction state (.address region destination pointer index scale displacement) with
    | .ok after => Chain (instructionEdges halt (.address region destination pointer index scale displacement) point
        next) keys (config point (cells state) remaining outcome payload)
        (config next (cells after) remaining outcome payload)
    | .error status => Chain (instructionEdges halt (.address region destination pointer index scale displacement)
        point next) keys (config point (cells state) remaining outcome payload)
        (config halt (cells state) remaining status.word status.word) := by
  have failure : instructionEdges halt (.address region destination pointer index scale displacement) point next
      (edge point halt (failing (addressReads region pointer index) (addressFails index scale displacement)
        .invalidInput)) := .inr rfl
  have reads : (addressReads region pointer index).map (slots (cells state) remaining outcome payload) =
      (state.regions region).base :: (state.regions region).length ::
        WordRecipes.modeWord (state.regions region).mode :: state.registers pointer ::
          index.toList.map state.registers := by
    cases index <;> simp [addressReads, Memory.capabilityKeys, slots, cells, WordRecipes.cells, region.isLt]
  have offset : MemoryInstructions.indexValue? index (index.toList.map state.registers) =
      some (match index with | none => 0 | some index => state.registers index) := by
    cases index <;> rfl
  by_cases absent : (state.regions region).mode = .absent
  · have run : instruction state (.address region destination pointer index scale displacement) =
        .error .invalidInput := by
      simp only [instruction, absent, ↓reduceIte]
    rw [run]
    apply halts (layout := layout halt) inside failure (cells state) remaining outcome payload
    rw [reads]
    simp [addressFails, absent, WordRecipes.modeWord]
  · have readable := (WordRecipes.readable_iff _).mpr absent
    have index' : ((index.map fun reg => (state.registers reg).toNat).getD 0) =
        (match index with | none => 0 | some index => state.registers index).toNat := by
      cases index <;> rfl
    cases formed : MemoryInstructions.address? ⟨(state.regions region).base.toNat,
        (state.regions region).length.toNat⟩ (state.registers pointer).toNat
        ((index.map fun reg => (state.registers reg).toNat).getD 0) scale.val displacement.toInt with
    | none =>
        have run : instruction state (.address region destination pointer index scale displacement) =
            .error .invalidInput := by
          simp only [instruction, absent, ↓reduceIte, formed]
        rw [run]
        apply halts (layout := layout halt) inside failure (cells state) remaining outcome payload
        rw [reads]
        cases index <;> simp_all [addressFails, MemoryInstructions.indexValue?, MemoryInstructions.addressValue]
    | some address =>
        have run : instruction state (.address region destination pointer index scale displacement) =
            .ok (state.write destination (.ofNat 64 address)) := by
          simp only [instruction, absent, ↓reduceIte, formed]
        rw [run]
        have member : instructionEdges halt (.address region destination pointer index scale displacement) point next
            (edge point next (lift (MemoryInstructions.addressRecipe region.val destination pointer index scale
              displacement))) := .inl rfl
        apply moves inside member
        · rw [lift_guard]
          apply (MemoryInstructions.address_guard_iff _ _ _ _ _ _ _ _).mpr
          refine ⟨by rw [WordRecipes.mode_cells]; exact readable, ?_⟩
          rw [word_write, Function.update_self]
          rw [index'] at formed
          cases index <;> simp_all [WordRecipes.cells, region.isLt, MemoryInstructions.addressValue]
        · exact writes_register rfl state _ remaining outcome payload

/-- **A frame load is a chain of firings**, both ways it ends. -/
theorem frame_realized {ty : TypeTag} {destination : Reg} {slot : Fin 24} {point next : Word}
    (inside : Inside (instructionEdges halt (.loadFrame ty destination slot) point next) keys)
    (state : State) (remaining : ℕ → Word) (outcome payload : Word) :
    match instruction state (.loadFrame ty destination slot) with
    | .ok after => Chain (instructionEdges halt (.loadFrame ty destination slot) point next) keys
        (config point (cells state) remaining outcome payload) (config next (cells after) remaining outcome payload)
    | .error status => Chain (instructionEdges halt (.loadFrame ty destination slot) point next) keys
        (config point (cells state) remaining outcome payload)
        (config halt (cells state) remaining status.word status.word) := by
  cases checked : MemoryInstructions.checkedWord ty (state.frameWord slot) with
  | none =>
      have run : instruction state (.loadFrame ty destination slot) = .error .invalidInput := by
        simp only [instruction, checked]
      rw [run]
      have member : instructionEdges halt (.loadFrame ty destination slot) point next
          (edge point halt (failing [.cell (frameCell slot)]
            (fun words => words.all fun word => (MemoryInstructions.checkedWord ty word).isNone) .invalidInput)) :=
        .inr rfl
      apply halts (layout := layout halt) inside member (cells state) remaining outcome payload
      simp [slots, cells_frameCell, checked]
  | some value =>
      have run : instruction state (.loadFrame ty destination slot) = .ok (state.write destination value) := by
        simp only [instruction, checked]
      rw [run]
      have member : instructionEdges halt (.loadFrame ty destination slot) point next
          (edge point next (frameRecipe ty destination slot)) := .inl rfl
      apply moves inside member
      · simp only [frameRecipe, List.map_cons, List.map_nil, slots]
        rw [cells_frameCell, checked]
        simp [registerSlot, cells, WordRecipes.cells, State.write]
      · exact writes_register rfl state value remaining outcome payload

/-- **CHECKED is a chain of firings**, both ways it ends. -/
theorem checked_realized {operation : Checked} {destination left right : Reg} {point next : Word}
    (inside : Inside (instructionEdges halt (.checked operation destination left right) point next) keys)
    (state : State) (remaining : ℕ → Word) (outcome payload : Word) :
    match instruction state (.checked operation destination left right) with
    | .ok after => Chain (instructionEdges halt (.checked operation destination left right) point next) keys
        (config point (cells state) remaining outcome payload) (config next (cells after) remaining outcome payload)
    | .error status => Chain (instructionEdges halt (.checked operation destination left right) point next) keys
        (config point (cells state) remaining outcome payload)
        (config halt (cells state) remaining status.word status.word) := by
  by_cases overflow : operation.overflows (state.registers left) (state.registers right) = true
  · have run : instruction state (.checked operation destination left right) = .error .overflow := by
      simp only [instruction, overflow, ↓reduceIte]
    rw [run]
    have member : instructionEdges halt (.checked operation destination left right) point next
        (edge point halt (failing [registerSlot left, registerSlot right] (checkedFails operation) .overflow)) :=
      .inr rfl
    apply halts (layout := layout halt) inside member (cells state) remaining outcome payload
    simpa [checkedFails, slots, registerSlot, cells, WordRecipes.cells] using overflow
  · have run : instruction state (.checked operation destination left right) =
        .ok (state.write destination (operation.evaluate (state.registers left) (state.registers right))) := by
      simp only [instruction, overflow, Bool.false_eq_true, ↓reduceIte]
    rw [run]
    have member : instructionEdges halt (.checked operation destination left right) point next
        (edge point next (checkedRecipe operation destination left right)) := .inl rfl
    apply moves inside member
    · simp only [checkedRecipe, List.map_cons, List.map_nil, slots, registerSlot, cells, WordRecipes.cells]
      simp [overflow, State.write]
    · exact writes_register rfl state _ remaining outcome payload

/-- A scalar instruction is a chain of firings, both ways it ends. -/
theorem scalar_realized {code : Instr} {point next : Word} (inside : Inside (scalarEdges halt code point next) keys)
    (state : State) (remaining : ℕ → Word) (outcome payload : Word) :
    match scalarInstruction state code with
    | .ok after => Chain (scalarEdges halt code point next) keys (config point (cells state) remaining outcome payload)
        (config next (cells after) remaining outcome payload)
    | .error status => Chain (scalarEdges halt code point next) keys
        (config point (cells state) remaining outcome payload)
        (config halt (cells state) remaining status.word status.word) := by
  cases ran : scalarInstruction state code with
  | ok after => exact scalar_continues inside state after remaining outcome payload ran
  | error status => exact scalar_fails inside state status remaining outcome payload ran

/-- **Every instruction is a chain of firings of its edges**, both ways it ends. -/
theorem realized (code : Instr) {point next : Word} (inside : Inside (instructionEdges halt code point next) keys)
    (state : State) (remaining : ℕ → Word) (outcome payload : Word) :
    match instruction state code with
    | .ok after => Chain (instructionEdges halt code point next) keys
        (config point (cells state) remaining outcome payload) (config next (cells after) remaining outcome payload)
    | .error status => Chain (instructionEdges halt code point next) keys
        (config point (cells state) remaining outcome payload)
        (config halt (cells state) remaining status.word status.word) := by
  cases code with
  | load => exact load_realized inside state remaining outcome payload
  | store => exact store_realized inside state remaining outcome payload
  | address => exact address_realized inside state remaining outcome payload
  | loadFrame => exact frame_realized inside state remaining outcome payload
  | checked => exact checked_realized inside state remaining outcome payload
  | immediate ty destination value =>
      exact scalar_realized (halt := halt) (code := .immediate ty destination value) inside state remaining outcome
        payload
  | move ty destination source =>
      exact scalar_realized (halt := halt) (code := .move ty destination source) inside state remaining outcome payload
  | binary operation ty destination left right =>
      exact scalar_realized (halt := halt) (code := .binary operation ty destination left right) inside state remaining
        outcome payload
  | shift operation ty destination source amount =>
      exact scalar_realized (halt := halt) (code := .shift operation ty destination source amount) inside state
        remaining outcome payload
  | extract ty destination source low width =>
      exact scalar_realized (halt := halt) (code := .extract ty destination source low width) inside state remaining
        outcome payload
  | compare condition ty destination left right =>
      exact scalar_realized (halt := halt) (code := .compare condition ty destination left right) inside state
        remaining outcome payload
  | select ty destination condition yes no =>
      exact scalar_realized (halt := halt) (code := .select ty destination condition yes no) inside state remaining
        outcome payload

/-- **The word machine's instruction edges realize its instruction steps.** -/
theorem realizes (halt : Word) (keys : Finset (Location (Slot WordCell))) :
    Realizes machineView instruction (layout halt) (encoding halt) keys where
  continues code point next state after remaining outcome payload inside ran := by
    have chain := realized (halt := halt) code inside state remaining outcome payload
    rw [ran] at chain
    exact chain
  fails code point next state status remaining outcome payload inside ran := by
    have chain := realized (halt := halt) code inside state remaining outcome payload
    rw [ran] at chain
    exact chain

end Realize

/-! ## A finite window of cells -/

/-- The recipe cells in the window: every register, the capability words of the nine regions, and
every byte below `2^64`. -/
def dataWindow : Finset WordRecipes.Key :=
  (Finset.univ.image Memory.Key.register) ∪ ((Finset.range (2 ^ 64)).image Memory.Key.byte) ∪
    ((Finset.range 9).image Memory.Key.capabilityBase) ∪ ((Finset.range 9).image Memory.Key.capabilityLength) ∪
    ((Finset.range 9).image Memory.Key.capabilityMode)

/-- The machine cells in the window: the recipe cells, the allowance, the receipt and the frame words. -/
def cellWindow : Finset WordCell :=
  (dataWindow.image WordCell.data) ∪ {.budget, .spent} ∪ (Finset.univ.image WordCell.frame)

/-- **The window**: the control token, the machine cells, the turns left of the loops numbered
below `loops`, the outcome and the payload. -/
def window (loops : ℕ) : Finset (Location (Slot WordCell)) :=
  insert (.inl 0) (((cellWindow.image Slot.cell) ∪ ((Finset.range loops).image Slot.remaining) ∪
    {.outcome, .payload}).image Sum.inr)

theorem cell_mem (loops : ℕ) {cell : WordCell} (inside : cell ∈ cellWindow) :
    (Sum.inr (Slot.cell cell) : Location (Slot WordCell)) ∈ window loops := by
  simp only [window, Finset.mem_insert, Finset.mem_image, Finset.mem_union]
  exact .inr ⟨.cell cell, .inl (.inl ⟨cell, inside, rfl⟩), rfl⟩

theorem data_mem (loops : ℕ) {key : WordRecipes.Key} (inside : key ∈ dataWindow) :
    (Sum.inr (Slot.cell (.data key)) : Location (Slot WordCell)) ∈ window loops :=
  cell_mem loops (by simp only [cellWindow, Finset.mem_union, Finset.mem_image]; exact .inl (.inl ⟨key, inside, rfl⟩))

theorem register_mem (loops : ℕ) (register : Reg) :
    (Sum.inr (Slot.cell (.data (.register register))) : Location (Slot WordCell)) ∈ window loops :=
  data_mem loops (by simp [dataWindow])

theorem byte_mem (loops : ℕ) {address : ℕ} (small : address < 2 ^ 64) :
    (Sum.inr (Slot.cell (.data (.byte address))) : Location (Slot WordCell)) ∈ window loops :=
  data_mem loops (by simp [dataWindow]; omega)

theorem capability_mem (loops : ℕ) (region : Region) :
    ∀ key ∈ (Memory.capabilityKeys region.val : List WordRecipes.Key),
      (Sum.inr (Slot.cell (.data key)) : Location (Slot WordCell)) ∈ window loops := by
  intro key member
  apply data_mem
  simp only [Memory.capabilityKeys, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> simp [dataWindow, region.isLt]

theorem frameCell_mem (loops : ℕ) (slot : Fin 24) :
    (Sum.inr (Slot.cell (frameCell slot)) : Location (Slot WordCell)) ∈ window loops := by
  apply cell_mem
  unfold frameCell
  split_ifs <;> simp [cellWindow]

theorem cells_mem (loops : ℕ) (cell : WordCell) (inside : cell = .budget ∨ cell = .spent) :
    (Sum.inr (Slot.cell cell) : Location (Slot WordCell)) ∈ window loops := by
  apply cell_mem
  rcases inside with rfl | rfl <;> simp [cellWindow]

theorem remaining_mem {loops loop : ℕ} (below : loop < loops) :
    (Sum.inr (Slot.remaining loop) : Location (Slot WordCell)) ∈ window loops := by
  simp only [window, Finset.mem_insert, Finset.mem_image, Finset.mem_union]
  exact .inr ⟨.remaining loop, .inl (.inr ⟨loop, Finset.mem_range.mpr below, rfl⟩), rfl⟩

theorem ending_mem (loops : ℕ) (slot : Slot WordCell) (inside : slot = .outcome ∨ slot = .payload) :
    (Sum.inr slot : Location (Slot WordCell)) ∈ window loops := by
  simp only [window, Finset.mem_insert, Finset.mem_image, Finset.mem_union]
  refine .inr ⟨slot, .inr ?_, rfl⟩
  rcases inside with rfl | rfl <;> simp

/-- An edge whose slots are in the window has its cells in the window. -/
theorem edge_inside (loops : ℕ) (point next : Word) (effect : Recipe (Slot WordCell))
    (inputs : ∀ slot ∈ effect.inputs, (Sum.inr slot : Location (Slot WordCell)) ∈ window loops)
    (outputs : ∀ slot ∈ effect.outputs, (Sum.inr slot : Location (Slot WordCell)) ∈ window loops) :
    (edge point next effect).recipe.support ⊆ window loops := by
  intro location member
  simp only [Recipe.support, Recipe.writes, Edge.recipe, edge, Finset.mem_union, List.mem_toFinset,
    List.mem_cons, List.mem_map] at member
  have control : (Sum.inl 0 : Location (Slot WordCell)) ∈ window loops := by simp [window]
  rcases member with (rfl | ⟨slot, inside, rfl⟩) | (rfl | ⟨slot, inside, rfl⟩)
  · exact control
  · exact outputs slot inside
  · exact control
  · exact inputs slot inside

/-- The halting effects' outputs are in the window. -/
theorem halting_outputs (loops : ℕ) (reads : List (Slot WordCell)) (passes : List Word → Bool) (status : ExitStatus)
    (payload : List Word → Word) :
    ∀ slot ∈ (halting reads passes status payload).outputs, (Sum.inr slot : Location (Slot WordCell)) ∈ window loops := by
  intro slot member
  simp only [halting, List.mem_cons, List.not_mem_nil, or_false] at member
  exact ending_mem loops slot member

/-- The edges of a scalar instruction have their cells in the window. -/
theorem scalar_inside (loops : ℕ) (halt : Word) (code : Instr) (point next : Word) :
    Inside (scalarEdges halt code point next) (window loops) := by
  intro e member
  unfold scalarEdges at member
  cases located : code.destination? with
  | none =>
      rw [located] at member
      subst member
      exact edge_inside loops _ _ _ (by simp [failing, halting]) (halting_outputs loops _ _ _ _)
  | some destination =>
      rw [located] at member
      rcases member with rfl | rfl
      · exact edge_inside loops _ _ _ (by simp [scalarRecipe, registerSlot, register_mem]) (by simp [scalarRecipe, registerSlot, register_mem])
      · exact edge_inside loops _ _ _ (by simp [failing, halting, registerSlot, register_mem]) (halting_outputs loops _ _ _ _)

/-- **Every edge of an instruction has its cells in the window.** -/
theorem instruction_inside (loops : ℕ) (halt : Word) (code : Instr) (point next : Word) :
    Inside (instructionEdges halt code point next) (window loops) := by
  have accessIn : ∀ (region : Region) (pointer : Reg), ∀ slot ∈ accessReads region pointer,
      (Sum.inr slot : Location (Slot WordCell)) ∈ window loops := by
    intro region pointer slot member
    simp only [accessReads, List.map_append, List.mem_append, List.mem_map] at member
    rcases member with ⟨key, inside, rfl⟩ | ⟨key, inside, rfl⟩
    · exact capability_mem loops region key inside
    · simp only [List.mem_singleton] at inside
      subst inside
      exact register_mem loops pointer
  intro e member
  cases code with
  | loadFrame ty destination slot =>
      rcases member with rfl | rfl
      · exact edge_inside loops _ _ _ (by simp [frameRecipe, frameCell_mem]) (by simp [frameRecipe, registerSlot, register_mem])
      · exact edge_inside loops _ _ _ (by simp [failing, halting, frameCell_mem]) (halting_outputs loops _ _ _ _)
  | address region destination pointer index scale displacement =>
      rcases member with rfl | rfl
      · apply edge_inside
        · intro slot inside
          simp only [lift, MemoryInstructions.addressRecipe, List.map_append, List.mem_append, List.mem_map] at inside
          rcases inside with (⟨key, member, rfl⟩ | ⟨key, member, rfl⟩) | ⟨key, member, rfl⟩
          · exact capability_mem loops region key member
          · simp only [List.mem_singleton] at member; subst member; exact register_mem loops pointer
          · obtain ⟨register, _, rfl⟩ := member; exact register_mem loops register
        · intro slot inside
          simp only [lift, MemoryInstructions.addressRecipe, List.map_cons, List.map_nil, List.mem_singleton] at inside
          subst inside
          exact register_mem loops destination
      · apply edge_inside _ _ _ _ _ (halting_outputs loops _ _ _ _)
        intro slot inside
        simp only [halting, addressReads, List.map_append, List.mem_append, List.mem_map] at inside
        rcases inside with (⟨key, member, rfl⟩ | ⟨key, member, rfl⟩) | ⟨key, member, rfl⟩
        · exact capability_mem loops region key member
        · simp only [List.mem_singleton] at member; subst member; exact register_mem loops pointer
        · obtain ⟨register, _, rfl⟩ := member; exact register_mem loops register
  | load ty width region destination pointer displacement =>
      rcases member with ⟨address, fits, rfl⟩ | rfl | ⟨address, fits, rfl⟩
      · apply edge_inside
        · intro slot inside
          simp only [lift, MemoryInstructions.loadRecipe, List.map_append, List.map_cons, List.mem_append,
            List.mem_cons, List.mem_map] at inside
          rcases inside with ⟨key, member, rfl⟩ | rfl | ⟨key, member, rfl⟩
          · exact capability_mem loops region key member
          · exact register_mem loops pointer
          · simp only [Memory.byteKeys] at member
            obtain ⟨index, within, rfl⟩ := List.mem_map.mp member
            exact byte_mem loops (by have := List.mem_range.mp within; omega)
        · intro slot inside
          simp only [lift, MemoryInstructions.loadRecipe, List.map_cons, List.map_nil, List.mem_singleton] at inside
          subst inside
          exact register_mem loops destination
      · exact edge_inside _ _ _ _ (by simpa [failing, halting] using accessIn region pointer)
          (halting_outputs loops _ _ _ _)
      · apply edge_inside _ _ _ _ _ (halting_outputs loops _ _ _ _)
        intro slot inside
        simp only [halting, valueReads, List.map_append, List.map_cons, List.mem_append, List.mem_cons,
          List.mem_map] at inside
        rcases inside with ⟨key, member, rfl⟩ | rfl | ⟨key, member, rfl⟩
        · exact capability_mem loops region key member
        · exact register_mem loops pointer
        · simp only [Memory.byteKeys] at member
          obtain ⟨index, within, rfl⟩ := List.mem_map.mp member
          exact byte_mem loops (by have := List.mem_range.mp within; omega)
  | store width region pointer displacement source =>
      rcases member with ⟨address, fits, rfl⟩ | rfl
      · apply edge_inside
        · intro slot inside
          simp only [lift, MemoryInstructions.storeRecipe, MemoryInstructions.storeSpec, Memory.Store.recipe,
            List.map_append, List.mem_append, List.mem_map] at inside
          rcases inside with ⟨key, member, rfl⟩ | ⟨key, member, rfl⟩
          · exact capability_mem loops region key member
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl
            · exact register_mem loops pointer
            · exact register_mem loops source
        · intro slot inside
          simp only [lift, MemoryInstructions.storeRecipe, MemoryInstructions.storeSpec, Memory.Store.recipe,
            Memory.byteKeys, List.map_map, List.mem_map] at inside
          obtain ⟨index, within, rfl⟩ := inside
          rw [MemoryInstructions.memoryWidth_bytes] at within
          exact byte_mem loops (by have := List.mem_range.mp within; omega)
      · exact edge_inside _ _ _ _ (by simpa [failing, halting] using accessIn region pointer)
          (halting_outputs loops _ _ _ _)
  | checked operation destination left right =>
      rcases member with rfl | rfl
      · exact edge_inside loops _ _ _ (by simp [checkedRecipe, registerSlot, register_mem]) (by simp [checkedRecipe, registerSlot, register_mem])
      · exact edge_inside loops _ _ _ (by simp [failing, halting, registerSlot, register_mem]) (halting_outputs loops _ _ _ _)
  | immediate ty destination value => exact scalar_inside loops halt (.immediate ty destination value) point next e member
  | move ty destination source => exact scalar_inside loops halt (.move ty destination source) point next e member
  | binary operation ty destination left right =>
      exact scalar_inside loops halt (.binary operation ty destination left right) point next e member
  | shift operation ty destination source amount =>
      exact scalar_inside loops halt (.shift operation ty destination source amount) point next e member
  | extract ty destination source low width =>
      exact scalar_inside loops halt (.extract ty destination source low width) point next e member
  | compare condition ty destination left right =>
      exact scalar_inside loops halt (.compare condition ty destination left right) point next e member
  | select ty destination condition yes no =>
      exact scalar_inside loops halt (.select ty destination condition yes no) point next e member

/-- **Every edge of a compiled statement has its cells in the window** of the loops it numbers. -/
theorem inside_window (halt : Word) :
    ∀ (statement : Stmt) (entry exit : Word) (next loops : ℕ),
      (compile (layout halt) statement entry exit next).2 ≤ loops →
      Inside (compile (layout halt) statement entry exit next).1 (window loops)
  | .skip, _, _, _, loops, _ => by
      rintro e rfl
      exact edge_inside loops _ _ _ (by simp [jump]) (by simp [jump])
  | .instruction code, entry, exit, _, loops, _ => instruction_inside loops halt code entry exit
  | .seq first second, entry, exit, next, loops, bound => by
      have later := compile_next (layout halt) second (pointAt next) exit
        (compile (layout halt) first entry (pointAt next) (next + 1)).2
      rintro e (member | member)
      · exact inside_window halt first entry (pointAt next) (next + 1) loops (by simp only [compile] at bound; omega)
          e member
      · exact inside_window halt second (pointAt next) exit _ loops bound e member
  | .branch condition yes no, entry, exit, next, loops, bound => by
      have later := compile_next (layout halt) no (pointAt (next + 1)) exit
        (compile (layout halt) yes (pointAt next) exit (next + 2)).2
      rintro e (member | member | member)
      · rcases member with rfl | rfl | rfl
        · exact edge_inside loops _ _ _ (by simp [test, layout, register_mem]) (by simp [test])
        · exact edge_inside loops _ _ _ (by simp [test, layout, register_mem]) (by simp [test])
        · exact edge_inside loops _ _ _ (by simp [halting, layout, register_mem]) (halting_outputs loops _ _ _ _)
      · exact inside_window halt yes (pointAt next) exit (next + 2) loops (by simp only [compile] at bound; omega)
          e member
      · exact inside_window halt no (pointAt (next + 1)) exit _ loops bound e member
  | .counted index bound cap body, entry, exit, next, loops, bounded => by
      have bodyNext := compile_next (layout halt) body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)
      have below : next < loops := by simp only [compile] at bounded; omega
      rintro e (member | member)
      · rcases member with rfl | rfl | rfl | rfl | rfl
        · exact edge_inside loops _ _ _ (by simp [entering, layout, register_mem])
            (by simp [entering, layout, register_mem, remaining_mem below])
        · exact edge_inside loops _ _ _ (by simp [halting, layout, register_mem]) (halting_outputs loops _ _ _ _)
        · exact edge_inside loops _ _ _ (by simp [test, remaining_mem below]) (by simp [test])
        · exact edge_inside loops _ _ _ (by simp [advancing, layout, register_mem, remaining_mem below])
            (by simp [advancing, layout, register_mem, remaining_mem below])
        · exact edge_inside loops _ _ _ (by simp [test, remaining_mem below]) (by simp [test])
      · exact inside_window halt body _ _ (next + 3) loops (by simp only [compile] at bounded; omega) e member
  | .early index bound continuation cap body, entry, exit, next, loops, bounded => by
      have bodyNext := compile_next (layout halt) body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)
      have below : next < loops := by simp only [compile] at bounded; omega
      rintro e (member | member)
      · rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact edge_inside loops _ _ _ (by simp [entering, layout, register_mem])
            (by simp [entering, layout, register_mem, remaining_mem below])
        · exact edge_inside loops _ _ _ (by simp [halting, layout, register_mem]) (halting_outputs loops _ _ _ _)
        · exact edge_inside loops _ _ _ (by simp [test, remaining_mem below]) (by simp [test])
        · exact edge_inside loops _ _ _ (by simp [advancing, layout, register_mem, remaining_mem below])
            (by simp [advancing, layout, register_mem, remaining_mem below])
        · exact edge_inside loops _ _ _ (by simp [heading, layout, register_mem, remaining_mem below])
            (by simp [heading])
        · exact edge_inside loops _ _ _ (by simp [heading, layout, register_mem, remaining_mem below])
            (by simp [heading])
        · exact edge_inside loops _ _ _ (by simp [halting, layout, register_mem, remaining_mem below])
            (halting_outputs loops _ _ _ _)
        · exact edge_inside loops _ _ _ (by simp [test, layout, register_mem]) (by simp [test])
        · exact edge_inside loops _ _ _ (by simp [halting, layout, register_mem]) (halting_outputs loops _ _ _ _)
      · exact inside_window halt body _ _ (next + 3) loops (by simp only [compile] at bounded; omega) e member
  | .fund units, entry, exit, _, loops, _ => by
      rintro e (rfl | rfl)
      · exact edge_inside loops _ _ _ (by simp [paid, layout, cells_mem]) (by simp [paid, layout, cells_mem])
      · exact edge_inside loops _ _ _ (by simp [halting, layout, cells_mem]) (halting_outputs loops _ _ _ _)
  | .ret status result, entry, _, _, loops, _ => by
      rintro e rfl
      exact edge_inside loops _ _ _ (by simp [halting, layout, register_mem]) (halting_outputs loops _ _ _ _)

/-! ## Every run of a statement is a chain of firings -/

/-- **Every run of a t-ISA statement is a chain of firings of its compiled edges**, on the finite
window of its cells: from the configuration at the entry point with a state's cells, a run that
continues with a final state is a chain of firings to the configuration at the exit point with the
final state's cells, and a run that returns a status and a payload is a chain of firings to the halt
point with the final state's cells, the status as outcome and the payload. Each instruction's
firing is a local rewrite of the cells it reads and writes. -/
theorem execute_is_chain (halt : Word) (statement : Stmt) (entry exit : Word) (next : ℕ) (state : State)
    (remaining : ℕ → Word) (outcome payload : Word) :
    (∀ after, execute state statement = .continuing after →
      ∃ remaining' outcome' payload',
        Chain (compile (layout halt) statement entry exit next).1
          (window (compile (layout halt) statement entry exit next).2)
          (config entry (cells state) remaining outcome payload)
          (config exit (cells after) remaining' outcome' payload')) ∧
    (∀ status result after, execute state statement = .returned status result after →
      ∃ remaining',
        Chain (compile (layout halt) statement entry exit next).1
          (window (compile (layout halt) statement entry exit next).2)
          (config entry (cells state) remaining outcome payload)
          (config halt (cells after) remaining' status.word result)) := by
  have ends := run_is_chain instruction (realizes halt _) statement entry exit next state remaining outcome payload
    (inside_window halt statement entry exit next _ le_rfl)
  constructor
  · intro after ran
    change Ends (layout halt) (encoding halt) _ _ _ exit next remaining (execute state statement) at ends
    rw [ran] at ends
    obtain ⟨remaining', outcome', payload', _, chain⟩ := ends
    exact ⟨remaining', outcome', payload', chain⟩
  · intro status result after ran
    change Ends (layout halt) (encoding halt) _ _ _ exit next remaining (execute state statement) at ends
    rw [ran] at ends
    obtain ⟨remaining', _, chain⟩ := ends
    exact ⟨remaining', chain⟩


namespace Controls

/-- Region 0, `[64, 80)`, read-only, holds the words 3 and 4; `v5` points at it and `v2` is 2. -/
def start : State where
  registers := fun register => if register = 5 then 64 else if register = 2 then 2 else 0
  regions := fun region => if region = 0 then ⟨64, 16, .readOnly⟩ else ⟨0, 0, .absent⟩
  frame := fun _ => 0
  memory := alignedWords fun address => if address = 64 then some 3 else if address = 72 then some 4 else none
  budget := 1
  spent := 0

/-- `FUND 1; v3 := 0; COUNT_LOOP v1 < v2 (cap 4) { v7 := ADDR v5 + 8·v1; v4 := LOAD [v7]; v3 := v3 + v4 };
RETURN completed v3`: pay, then sum the region's words. -/
def summing : Stmt :=
  .seq (.fund 1)
    (.seq (.instruction (.immediate .u64 3 0))
      (.seq (.counted 1 2 4
          (.seq (.instruction (.address 0 7 5 (some 1) 3 0))
            (.seq (.instruction (.load .u64 .word64 0 4 7 0))
              (.instruction (.binary .add .u64 3 3 4)))))
        (.ret .completed 3)))

/-- The run returns `completed` with the sum `3 + 4`. -/
theorem summing_returns :
    (match execute start summing with
      | .returned status payload _ => some (status, payload)
      | .continuing _ => none) = some (.completed, 7) := by
  decide +kernel

/-- **The run of `summing` is a chain of firings of its edges**: from the entry point 1 with the
start's cells to the halt point 0 with the final cells, outcome `completed` and payload `7`. The
chain passes the FUND edge, the loop's entry, header and latch twice, an ADDR, a LOAD and an ADD
edge per turn, and the RETURN edge. -/
theorem summing_is_chain : ∃ after remaining, execute start summing = .returned .completed 7 after ∧
    Chain (compile (layout 0) summing 1 2 3).1 (window (compile (layout 0) summing 1 2 3).2)
      (config 1 (cells start) (fun _ => 0) 0 0) (config 0 (cells after) remaining ExitStatus.completed.word 7) := by
  have returned := summing_returns
  cases ran : execute start summing with
  | continuing after =>
      rw [ran] at returned
      cases returned
  | returned status payload after =>
      rw [ran] at returned
      simp only [Option.some.injEq, Prod.mk.injEq] at returned
      obtain ⟨rfl, rfl⟩ := returned
      obtain ⟨remaining, chain⟩ := (execute_is_chain 0 summing 1 2 3 start (fun _ => 0) 0 0).2 _ _ _ ran
      exact ⟨after, remaining, rfl, chain⟩

/-- **A store into a read-only region does not fire its edge**: at every address and with every
result, the store's recipe refuses the start's cells, whose mode word for region 0 is 1; the run
instead fails with `invalidInput`, a chain to the halt. -/
theorem readonly_store_refused :
    (∀ (address : ℕ) (after : WordRecipes.Key → Word),
      (MemoryInstructions.storeRecipe .word64 0 5 3 0 address).guard
        ((MemoryInstructions.storeRecipe .word64 0 5 3 0 address).inputs.map (WordRecipes.cells start))
        ((MemoryInstructions.storeRecipe .word64 0 5 3 0 address).outputs.map after) = false) ∧
      execute start (.instruction (.store .word64 0 5 0 3)) = .returned .invalidInput 3 start := by
  refine ⟨fun address after => ?_, rfl⟩
  cases guarded : (MemoryInstructions.storeRecipe .word64 0 5 3 0 address).guard
      ((MemoryInstructions.storeRecipe .word64 0 5 3 0 address).inputs.map (WordRecipes.cells start))
      ((MemoryInstructions.storeRecipe .word64 0 5 3 0 address).outputs.map after) with
  | false => rfl
  | true =>
      have mode := ((MemoryInstructions.store_guard_iff _ _ _ _ _ _ _ _).mp guarded).1
      exact absurd mode (by decide)

end Controls

end Mettapedia.Machines.TIsa.WordStatementEdges
