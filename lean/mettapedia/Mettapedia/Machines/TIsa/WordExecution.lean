module

public import Mettapedia.Machines.TIsa.MemoryInstructions
public import Mettapedia.Machines.TIsa.Structured
public import Mathlib.Tactic.Eqns
public meta import Lean.Meta.RecExt

/-!
# Structured t-ISA execution over capability-checked byte memory

Memory is bytes (`State.memory`). A load or store of width 1, 4 or 8 forms
its address as the pointer plus the displacement, without wraparound, and
checks that all of its bytes lie in the region (`Capability.access?`); it is
then the read or the write of exactly those bytes, little-endian, at any
address. Alignment is not part of the meaning. A loaded value is the
little-endian number of its bytes, checked when the declared type is BOOL
and normalized at the declared type; a store writes the low bytes of its
value. The word at an address (`State.word`) is the view of its eight bytes,
so a store of any width is seen by every word that overlaps it
(`State.word_store_same`, `State.read_storeBytes_apart`).

An unbacked or out-of-range access refuses before a write. A checked signed
operation whose integer result leaves the word range ends the run with
`overflow` before a write. The transition budget and its receipt are part of
the machine state, and the frame's allowance and receipt words are read as
them (`State.frameWord`).

The controls store one byte into a word and read the merged word, store a
word across two aligned words and read both back, and load and store four
and one bytes under every value type.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.WordExecution

open SourceSyntax
abbrev Registers := Reg → Word

structure Capability where
  base : Word
  length : Word
  mode : Mode

/-- The first byte of a `width`-byte access at `pointer + displacement`. The pointer
lies in the region, the sum is formed without wraparound, and all `width` bytes lie in
the region. -/
def Capability.access? (cap : Capability) (pointer : Word) (displacement : BitVec 32)
    (width : Nat) : Option Nat :=
  Memory.access? cap.base cap.length pointer displacement.toInt width

structure State where
  registers : Registers
  regions : Region → Capability
  frame : Fin 24 → Word
  memory : ByteMemory
  budget : Word
  spent : Word

def State.write (state : State) (destination : Reg) (value : Word) : State :=
  {state with registers := Function.update state.registers destination value}

/-- The little-endian number of the `count` bytes of a memory from `address` on, when
every one of them is present. -/
def readNumber (memory : ByteMemory) (address count : Nat) : Option Word :=
  (readBytes memory address count).map packBytes

/-- The little-endian number of the `count` bytes from `address` on, when every one of
them is memory. -/
def State.read (state : State) (address count : Nat) : Option Word :=
  readNumber state.memory address count

/-- The word of the eight bytes from `address` on. -/
abbrev State.word (state : State) (address : Nat) : Option Word := state.read address 8

/-- Write `bytes` from `address` on. -/
def State.storeBytes (state : State) (address : Nat) (bytes : List (BitVec 8)) : State :=
  {state with memory := writeBytes state.memory address bytes}

/-- Write the eight little-endian bytes of `value` from `address` on. -/
def State.store (state : State) (address : Nat) (value : Word) : State :=
  state.storeBytes address (unpackBytes 8 value)

/-- The frame word a run reads at a slot. The allowance word (slot 20) and the
receipt word (slot 21) are the state's own allowance and debit, so a read
after a debit sees the debit; every other word is the frame's. -/
def State.frameWord (state : State) (slot : Fin 24) : Word :=
  if slot = 20 then state.budget else if slot = 21 then state.spent else state.frame slot

/-! ## Bytes and the words over them -/

theorem readBytes_congr {left right : ByteMemory} (address count : Nat)
    (agree : ∀ index < count, left (address + index) = right (address + index)) :
    readBytes left address count = readBytes right address count := by
  induction count generalizing address with
  | zero => rfl
  | succ count ih =>
    have first : left address = right address := by simpa using agree 0 (Nat.succ_pos count)
    have rest : readBytes left (address + 1) count = readBytes right (address + 1) count :=
      ih (address + 1) fun index within => by
        have shifted := agree (index + 1) (by omega)
        rwa [show address + (index + 1) = address + 1 + index by omega] at shifted
    simp only [readBytes, first, rest]

/-- A read of bytes that a write does not touch sees the old bytes. -/
theorem readBytes_writeBytes_apart (memory : ByteMemory) (address : Nat) (bytes : List (BitVec 8))
    (other count : Nat) (apart : other + count ≤ address ∨ address + bytes.length ≤ other) :
    readBytes (writeBytes memory address bytes) other count = readBytes memory other count :=
  readBytes_congr other count fun index within =>
    writeBytes_outside memory address bytes (other + index) (by omega)

/-- A read of `count` bytes is the sequence of the `count` single-byte reads. -/
theorem readBytes_eq_mapM (memory : ByteMemory) (address count : Nat) :
    readBytes memory address count = (List.range count).mapM fun index => memory (address + index) := by
  induction count generalizing address with
  | zero => rfl
  | succ count ih =>
    rw [List.range_succ_eq_map, List.mapM_cons, List.mapM_map, readBytes, ih (address + 1)]
    simp only [Nat.add_zero, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

theorem readNumber_writeBytes_same (memory : ByteMemory) (address : Nat) (bytes : List (BitVec 8)) :
    readNumber (writeBytes memory address bytes) address bytes.length = some (packBytes bytes) := by
  simp only [readNumber, readBytes_after_write, Option.map_some]

theorem readNumber_writeBytes_apart (memory : ByteMemory) (address : Nat) (bytes : List (BitVec 8))
    (other count : Nat) (apart : other + count ≤ address ∨ address + bytes.length ≤ other) :
    readNumber (writeBytes memory address bytes) other count = readNumber memory other count := by
  simp only [readNumber, readBytes_writeBytes_apart _ _ _ _ _ apart]

/-- The word written at an address reads back there. -/
theorem readNumber_writeBytes_word (memory : ByteMemory) (address : Nat) (value : Word) :
    readNumber (writeBytes memory address (unpackBytes 8 value)) address 8 = some value := by
  have stored := readNumber_writeBytes_same memory address (unpackBytes 8 value)
  rwa [unpackBytes_length, pack_unpack64] at stored

private theorem mapM_congr {β : Type} (items : List Nat) (left right : Nat → Option β)
    (same : ∀ item ∈ items, left item = right item) : items.mapM left = items.mapM right := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    rw [List.mapM_cons, List.mapM_cons, same head List.mem_cons_self,
      ih fun item member => same item (List.mem_cons_of_mem _ member)]

/-- The bytes of words placed at multiples of eight: the byte at `address` is byte
`address % 8` of the word placed at `address - address % 8`. -/
def alignedWords (cells : Nat → Option Word) : ByteMemory := fun address =>
  (cells (address - address % 8)).map fun word => word.extractLsb' (8 * (address % 8)) 8

/-- A word placed at a multiple of eight reads back there. -/
theorem readNumber_alignedWords (cells : Nat → Option Word) (address : Nat) (word : Word)
    (aligned : address % 8 = 0) (placed : cells address = some word) :
    readNumber (alignedWords cells) address 8 = some word := by
  have bytes : ∀ index ∈ List.range 8,
      alignedWords cells (address + index) = some (word.extractLsb' (8 * index) 8) := by
    intro index member
    have within := List.mem_range.mp member
    have low : (address + index) % 8 = index := by omega
    simp only [alignedWords, low, Nat.add_sub_cancel, placed, Option.map_some]
  have collected : (List.range 8).mapM (fun index => some (word.extractLsb' (8 * index) 8)) =
      some ((List.range 8).map fun index => word.extractLsb' (8 * index) 8) := List.mapM_pure
  rw [readNumber, readBytes_eq_mapM, mapM_congr _ _ _ bytes, collected, Option.map_some]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro bit within
  interval_cases bit <;> simp [List.range_succ, packBytes]

theorem State.read_storeBytes_same (state : State) (address : Nat) (bytes : List (BitVec 8)) :
    (state.storeBytes address bytes).read address bytes.length = some (packBytes bytes) :=
  readNumber_writeBytes_same state.memory address bytes

theorem State.read_storeBytes_apart (state : State) (address : Nat) (bytes : List (BitVec 8))
    (other count : Nat) (apart : other + count ≤ address ∨ address + bytes.length ≤ other) :
    (state.storeBytes address bytes).read other count = state.read other count :=
  readNumber_writeBytes_apart state.memory address bytes other count apart

theorem State.memory_storeBytes_outside (state : State) (address : Nat) (bytes : List (BitVec 8))
    (other : Nat) (outside : other < address ∨ address + bytes.length ≤ other) :
    (state.storeBytes address bytes).memory other = state.memory other :=
  writeBytes_outside _ _ _ _ outside

/-- Two states whose bytes agree on a range read the same number there. -/
theorem State.read_congr {left right : State} (address count : Nat)
    (agree : ∀ index < count, left.memory (address + index) = right.memory (address + index)) :
    left.read address count = right.read address count := by
  simp only [State.read, readNumber, readBytes_congr address count agree]

/-- States with the same bytes read the same words. -/
theorem State.word_of_memory {left right : State} (same : left.memory = right.memory) (address : Nat) :
    left.word address = right.word address := by
  simp only [State.word, State.read, same]

theorem State.word_store_same (state : State) (address : Nat) (value : Word) :
    (state.store address value).word address = some value :=
  readNumber_writeBytes_word state.memory address value

/-- A word apart from a stored word is unchanged. -/
theorem State.word_store_apart (state : State) (address : Nat) (value : Word) (other : Nat)
    (apart : other + 8 ≤ address ∨ address + 8 ≤ other) :
    (state.store address value).word other = state.word other :=
  state.read_storeBytes_apart address (unpackBytes 8 value) other 8
    (by rw [unpackBytes_length]; exact apart)

theorem State.memory_store_outside (state : State) (address : Nat) (value : Word) (other : Nat)
    (outside : other < address ∨ address + 8 ≤ other) :
    (state.store address value).memory other = state.memory other :=
  state.memory_storeBytes_outside address (unpackBytes 8 value) other
    (by rw [unpackBytes_length]; exact outside)

/-! ## Instructions -/

abbrev scalarInstruction (state : State) (code : Instr) : Except ExitStatus State :=
  match code.destination? with
  | none => .error .invalidInput
  | some destination =>
    match ScalarInstructions.evaluate code (code.reads.map state.registers) with
    | some value => .ok (state.write destination value)
    | none => .error .invalidInput

def instruction (state : State) (instruction : Instr) : Except ExitStatus State :=
  match instruction with
  | .loadFrame ty dst slot =>
    match MemoryInstructions.checkedWord ty (state.frameWord slot) with
    | some value => .ok (state.write dst value)
    | none => .error .invalidInput
  | .address region dst base index scale displacement =>
    let cap := state.regions region
    if cap.mode = .absent then .error .invalidInput else
    let pointer := (state.registers base).toNat
    let offset := (index.map fun reg => (state.registers reg).toNat).getD 0
    match MemoryInstructions.address? ⟨cap.base.toNat, cap.length.toNat⟩ pointer offset scale.val
        displacement.toInt with
    | some formed => .ok (state.write dst (.ofNat 64 formed))
    | none => .error .invalidInput
  | .load ty width region dst pointer displacement =>
    let cap := state.regions region
    if cap.mode = .absent then .error .invalidInput else
    match (cap.access? (state.registers pointer) displacement width.bytes).bind
        (state.read · width.bytes) with
    | some word =>
      match MemoryInstructions.checkedWord ty word with
      | some value => .ok (state.write dst value)
      | none => .error .invalidInput
    | none => .error .invalidInput
  | .store width region pointer displacement value =>
    let cap := state.regions region
    if cap.mode ≠ .readWrite then .error .invalidInput else
    match cap.access? (state.registers pointer) displacement width.bytes with
    | some address => .ok (state.storeBytes address (unpackBytes width.bytes (state.registers value)))
    | none => .error .invalidInput
  | .checked operation dst left right =>
    let a := state.registers left
    let b := state.registers right
    if operation.overflows a b then .error .overflow else .ok (state.write dst (operation.evaluate a b))
  | scalar => scalarInstruction state scalar

/-! ## Statements

The statements of the word profile have the structured control of t-ISA
(`Structured.execute`) over the word machine (`machineView`) with the
instruction step above. The equations below present that one definition on
the word machine: `simp` and `rw` rewrite with them, so a run unfolds
statement by statement in the word profile's own terms. -/

-- Each control function is `Structured`'s at the word machine, with its equations registered
-- by `eqns`. Tagging it as recursive makes `simp` rewrite with those equations instead of
-- unfolding it into the general definition; `unfold` and `delta` still reach that definition.

/-- The registers, allowance and receipt of the word machine, as structured control
reads and writes them. -/
def machineView : Structured.Machine State :=
  ⟨State.registers, State.write, State.budget, State.spent, fun state spent => {state with spent}⟩

/-- How a statement of the word profile ends. -/
abbrev Flow := Structured.Flow State

export Structured (fail)

def fund (state : State) (units : BitVec 32) : Flow := Structured.fund machineView state units

theorem fund_eq (state : State) (units : BitVec 32) :
    fund state units =
      if state.budget - state.spent < units.zeroExtend 64 then fail .exhausted state
      else .continuing {state with spent := state.spent + units.zeroExtend 64} := rfl

attribute [eqns fund_eq] fund
run_meta Lean.Meta.markAsRecursive ``fund

def continueLoop (state : State) (guard : Option Reg) (next : State → Flow) : Flow :=
  Structured.continueLoop machineView state guard next

theorem continueLoop_none (state : State) (next : State → Flow) :
    continueLoop state none next = next state := rfl

theorem continueLoop_some (state : State) (next : State → Flow) (condition : Reg) :
    continueLoop state (some condition) next =
      if state.registers condition = 1 then next state
      else if state.registers condition = 0 then .continuing state
      else fail .invalidInput state := rfl

attribute [eqns continueLoop_none continueLoop_some] continueLoop
run_meta Lean.Meta.markAsRecursive ``continueLoop

def loop (body : State → Flow) (index : Reg) (guard : Option Reg) : Nat → State → Flow :=
  Structured.loop machineView body index guard

theorem loop_zero (body : State → Flow) (index : Reg) (guard : Option Reg) (state : State) :
    loop body index guard 0 state = .continuing state := rfl

theorem loop_succ (body : State → Flow) (index : Reg) (guard : Option Reg) (state : State)
    (remaining : Nat) :
    loop body index guard remaining.succ state =
      continueLoop state guard fun start =>
        (body start).thenContinue fun following =>
          continueLoop following guard fun next =>
            loop body index guard remaining (next.write index (next.registers index + 1)) := rfl

attribute [eqns loop_zero loop_succ] loop
run_meta Lean.Meta.markAsRecursive ``loop

/-- The run of a statement of the word profile. -/
def execute (state : State) (statement : Stmt) : Flow :=
  Structured.execute machineView instruction state statement

theorem execute_skip (state : State) : execute state .skip = .continuing state := rfl

theorem execute_instruction (state : State) (code : Instr) :
    execute state (.instruction code) =
      match instruction state code with
      | .ok following => .continuing following
      | .error status => fail status state := by
  change Structured.execute machineView instruction state (.instruction code) = _
  simp only [Structured.execute]
  cases instruction state code <;> rfl

theorem execute_seq (state : State) (first second : Stmt) :
    execute state (.seq first second) =
      (execute state first).thenContinue fun next => execute next second := rfl

theorem execute_branch (state : State) (condition : Reg) (yes no : Stmt) :
    execute state (.branch condition yes no) =
      if state.registers condition = 1 then execute state yes
      else if state.registers condition = 0 then execute state no
      else fail .invalidInput state := rfl

theorem execute_counted (state : State) (index bound : Reg) (cap : BitVec 32) (body : Stmt) :
    execute state (.counted index bound cap body) =
      if cap.toNat < (state.registers bound).toNat then fail .unsupported state
      else loop (fun next => execute next body) index none
        (state.registers bound).toNat (state.write index 0) := rfl

theorem execute_early (state : State) (index bound continuation : Reg) (cap : BitVec 32) (body : Stmt) :
    execute state (.early index bound continuation cap body) =
      if cap.toNat < (state.registers bound).toNat then fail .unsupported state
      else loop (fun next => execute next body) index (some continuation)
        (state.registers bound).toNat (state.write index 0) := rfl

theorem execute_fund (state : State) (units : BitVec 32) :
    execute state (.fund units) = fund state units := rfl

theorem execute_ret (state : State) (outcome : ExitStatus) (result : Reg) :
    execute state (.ret outcome result) = .returned outcome (state.registers result) state := rfl

attribute [eqns execute_skip execute_instruction execute_seq execute_branch execute_counted execute_early
  execute_fund execute_ret] execute
run_meta Lean.Meta.markAsRecursive ``execute

theorem branch_bool (state : State) (reg : Reg) (flag : Bool) (yes no : Stmt)
    (read : state.registers reg = booleanWord flag) :
    execute state (.branch reg yes no) = execute state (if flag then yes else no) := by
  rw [execute, read]
  cases flag <;> rfl

/-! ## Accesses -/

/-- A `width`-byte access through an interior pointer: the pointer lies in the region,
and the `width` bytes from `address`, the pointer plus the displacement, lie inside it.
Call frames use the same region capability at different saved frame offsets. -/
structure Access (cap : Capability) (pointer : Word) (displacement : BitVec 32)
    (width address : Nat) : Prop where
  fits : cap.base.toNat + cap.length.toNat < 2^64
  pointerLower : cap.base.toNat ≤ pointer.toNat
  pointerUpper : pointer.toNat ≤ cap.base.toNat + cap.length.toNat
  begins : cap.base.toNat ≤ address
  ends : address + width ≤ cap.base.toNat + cap.length.toNat
  exactAddress : (address : Int) = (pointer.toNat : Int) + displacement.toInt

theorem Access.checked {cap : Capability} {pointer : Word} {displacement : BitVec 32}
    {width address : Nat} (access : Access cap pointer displacement width address) :
    cap.access? pointer displacement width = some address := by
  apply (MemoryInstructions.access?_iff_inside cap.base cap.length pointer displacement width address
    access.fits access.pointerLower access.pointerUpper).mpr
  rw [← access.exactAddress]
  have lower := access.begins
  have upper := access.ends
  omega

/-- A load of any width and type through an access whose bytes are memory writes the
loaded number, checked and normalized at the declared type. -/
theorem load_access (state : State) (ty : TypeTag) (width : Width) (region : Region)
    (destination pointer : Reg) (displacement : BitVec 32) (address : Nat) (word value : Word)
    (live : (state.regions region).mode ≠ .absent)
    (access : Access (state.regions region) (state.registers pointer) displacement width.bytes address)
    (read : state.read address width.bytes = some word)
    (checked : MemoryInstructions.checkedWord ty word = some value) :
    instruction state (.load ty width region destination pointer displacement) =
      .ok (state.write destination value) := by
  simp only [instruction, live, ↓reduceIte, access.checked, Option.bind_some, read, checked]

/-- A load whose number is no value of the declared type, a BOOL load of a word above
one, refuses. -/
theorem load_access_refused (state : State) (ty : TypeTag) (width : Width) (region : Region)
    (destination pointer : Reg) (displacement : BitVec 32) (address : Nat) (word : Word)
    (live : (state.regions region).mode ≠ .absent)
    (access : Access (state.regions region) (state.registers pointer) displacement width.bytes address)
    (read : state.read address width.bytes = some word)
    (unchecked : MemoryInstructions.checkedWord ty word = none) :
    instruction state (.load ty width region destination pointer displacement) = .error .invalidInput := by
  simp only [instruction, live, ↓reduceIte, access.checked, Option.bind_some, read, unchecked]

/-- A store of any width through an access writes the low bytes of the value there. -/
theorem store_access (state : State) (width : Width) (region : Region) (pointer value : Reg)
    (displacement : BitVec 32) (address : Nat)
    (live : (state.regions region).mode = .readWrite)
    (access : Access (state.regions region) (state.registers pointer) displacement width.bytes address) :
    instruction state (.store width region pointer displacement value) =
      .ok (state.storeBytes address (unpackBytes width.bytes (state.registers value))) := by
  simp [instruction, live, access.checked]

theorem load_qword (state : State) (region : Region) (destination pointer : Reg)
    (displacement : BitVec 32) (address : Nat) (word : Word)
    (live : (state.regions region).mode ≠ .absent)
    (access : Access (state.regions region) (state.registers pointer) displacement 8 address)
    (read : state.word address = some word) :
    instruction state (.load .u64 .word64 region destination pointer displacement) =
      .ok (state.write destination word) := by
  exact load_access state .u64 .word64 region destination pointer displacement address word word live
    access read (by simp [MemoryInstructions.checkedWord, ScalarInstructions.boolInputs,
      ScalarInstructions.normalize])

theorem store_qword (state : State) (region : Region) (pointer value : Reg)
    (displacement : BitVec 32) (address : Nat)
    (live : (state.regions region).mode = .readWrite)
    (access : Access (state.regions region) (state.registers pointer) displacement 8 address) :
    instruction state (.store .word64 region pointer displacement value) =
      .ok (state.store address (state.registers value)) :=
  store_access state .word64 region pointer value displacement address live access

theorem qword_load_continues {state following : State} (region : Region) (destination pointer : Reg)
    (offset : BitVec 32)
    (ran : execute state (.instruction (.load .u64 .word64 region destination pointer offset)) =
      .continuing following) : ∃ word, following = state.write destination word := by
  by_cases absent : (state.regions region).mode = .absent
  · simp [execute, instruction, absent, fail] at ran
  · simp only [execute, instruction, absent, ↓reduceIte] at ran
    cases fetched : ((state.regions region).access? (state.registers pointer) offset
        Width.word64.bytes).bind (state.read · Width.word64.bytes) with
    | none => simp [fetched, fail] at ran
    | some word =>
      simp [fetched, MemoryInstructions.checkedWord, ScalarInstructions.boolInputs, ScalarInstructions.normalize] at ran
      exact ⟨word, ran.symm⟩

theorem qword_store_continues {state following : State} (region : Region) (pointer value : Reg)
    (offset : BitVec 32)
    (ran : execute state (.instruction (.store .word64 region pointer offset value)) =
      .continuing following) :
    ∃ location, following = state.store location (state.registers value) ∧
      (state.regions region).access? (state.registers pointer) offset 8 = some location := by
  by_cases writable : (state.regions region).mode = .readWrite
  · simp only [execute, instruction, writable] at ran
    cases addressed : (state.regions region).access? (state.registers pointer) offset Width.word64.bytes with
    | none => simp [addressed, fail] at ran
    | some location =>
      simp [addressed] at ran
      exact ⟨location, ran.symm, addressed⟩
  · simp [execute, instruction, writable, fail] at ran

/-- A capability usable for a word layout of `extent` bytes: writable, with a base
aligned to eight bytes and a representable end. The alignment is an admission fact
for aligned native accesses; the meaning of an access does not depend on it. -/
structure Usable (cap : Capability) (extent : Nat) : Prop where
  writable : cap.mode = .readWrite
  aligned : cap.base.toNat % 8 = 0
  enough : extent ≤ cap.length.toNat
  fits : cap.base.toNat + cap.length.toNat < 2^64

theorem address_at_offset (base length index : Word) (capability : base.toNat + length.toNat < 2^64)
    (inside : index.toNat ≤ length.toNat) :
    MemoryInstructions.address? ⟨base.toNat, length.toNat⟩ base.toNat index.toNat 0 0 =
      some (base.toNat + index.toNat) := by
  let range : ByteRange := ⟨base.toNat, length.toNat⟩
  let target := base.toNat + index.toNat
  have valid : range.valid64 = true := by
    change decide (base.toNat < 2^64 ∧ base.toNat + length.toNat ≤ 2^64) = true
    exact decide_eq_true ⟨base.isLt, by omega⟩
  have first : checkedAddress? range base.toNat index.toNat 0 0 = some target := by
    apply (checkedAddress?_iff _ _ _ _ _ _).mpr
    refine ⟨?_, ?_⟩
    · have small := index.isLt
      simp [AddressAdmitted, valid, range, ByteRange.stop, addressTarget, addressSum]
      omega
    · simp [target, addressTarget, addressSum]
      omega
  have second : checkedAddress? range target 0 0 0 = some target := by
    apply (checkedAddress?_iff _ _ _ _ _ _).mpr
    refine ⟨?_, ?_⟩
    · simp [AddressAdmitted, valid, range, target, ByteRange.stop, addressTarget, addressSum]
      omega
    · simp [addressTarget, addressSum]
  exact (MemoryInstructions.address?_iff _ _ _ _ _ _).mpr ⟨target, first, second⟩

theorem address_region_base (state : State) (region : Region) (destination base index : Reg)
    (live : (state.regions region).mode ≠ .absent)
    (baseRead : state.registers base = (state.regions region).base)
    (fits : (state.regions region).base.toNat + (state.regions region).length.toNat < 2^64)
    (inside : (state.registers index).toNat ≤ (state.regions region).length.toNat) :
    execute state (.instruction (.address region destination base (some index) 0 0)) =
      .continuing (state.write destination (.ofNat 64
        ((state.regions region).base.toNat + (state.registers index).toNat))) := by
  simp only [execute, instruction, live, ite_false, baseRead, Option.map_some, Option.getD_some,
    show (0 : Fin 4).val = 0 from rfl, show (0 : BitVec 32).toInt = 0 by decide]
  rw [address_at_offset _ _ _ fits inside]

theorem load_frame_pointer (state : State) (destination : Reg) (slot : Fin 24) :
    execute state (.instruction (.loadFrame .pointer destination slot)) =
      .continuing (state.write destination (state.frameWord slot)) := rfl

/-- An access at `offset` bytes from the base of a capability usable for `extent` bytes,
with the access inside the extent. -/
theorem base_access (cap : Capability) (pointer : Word) (base : pointer = cap.base)
    (extent offset width : Nat) (usable : Usable cap extent) (inside : offset + width ≤ extent)
    (displacement : BitVec 32) (represents : displacement.toInt = (offset : Int)) :
    Access cap pointer displacement width (cap.base.toNat + offset) := by
  subst base
  have enough := usable.enough
  have fits := usable.fits
  exact ⟨fits, le_rfl, by omega, by omega, by omega, by rw [represents]; omega⟩

theorem load_base (state : State) (region : Region) (extent offset : Nat)
    (usable : Usable (state.regions region) extent) (inside : offset + 8 ≤ extent)
    (dst pointer : Reg) (displacement : BitVec 32)
    (represents : displacement.toInt = (offset : Int))
    (base : state.registers pointer = (state.regions region).base)
    (word : Word) (memory : state.word ((state.regions region).base.toNat + offset) = some word) :
    instruction state (.load .u64 .word64 region dst pointer displacement) = .ok (state.write dst word) := by
  have live : (state.regions region).mode ≠ .absent := by rw [usable.writable]; decide
  exact load_qword state region dst pointer displacement _ word live
    (base_access _ _ base extent offset 8 usable inside displacement represents) memory

theorem store_base (state : State) (region : Region) (extent offset : Nat)
    (usable : Usable (state.regions region) extent) (inside : offset + 8 ≤ extent)
    (pointer value : Reg) (displacement : BitVec 32)
    (represents : displacement.toInt = (offset : Int))
    (base : state.registers pointer = (state.regions region).base) :
    instruction state (.store .word64 region pointer displacement value) =
      .ok (state.store ((state.regions region).base.toNat + offset) (state.registers value)) := by
  exact store_qword state region pointer value displacement _ usable.writable
    (base_access _ _ base extent offset 8 usable inside displacement represents)

theorem fund_exact (state : State) (units : BitVec 32) (valid : state.spent.toNat ≤ state.budget.toNat) :
    ((fund state units).after.spent.toNat, match fund state units with
      | .continuing _ => true | .returned .. => false) =
    if state.spent.toNat + units.toNat ≤ state.budget.toNat then
      (state.spent.toNat + units.toNat, true)
    else (state.spent.toNat, false) := by
  have debit : (units.zeroExtend 64).toNat = units.toNat := by
    simp only [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := units.isLt; omega)
  have difference : (state.budget - state.spent).toNat = state.budget.toNat - state.spent.toNat :=
    BitVec.toNat_sub_of_le valid
  by_cases fits : state.spent.toNat + units.toNat ≤ state.budget.toNat
  · have rest : ¬ (state.budget - state.spent) < units.zeroExtend 64 := by
      rw [BitVec.lt_def, debit, difference]
      omega
    have noWrap : state.spent.toNat + (units.zeroExtend 64).toNat < 2^64 := by
      rw [debit]
      have := state.budget.isLt
      omega
    simp only [fund, rest, ↓reduceIte, Structured.Flow.after, fits, BitVec.toNat_add_of_lt noWrap, debit]
  · have rest : (state.budget - state.spent) < units.zeroExtend 64 := by
      rw [BitVec.lt_def, debit, difference]
      omega
    simp only [fund, rest, ↓reduceIte, fail, Structured.Flow.after, fits]

namespace Controls

/-- Region 0 is `[64, 80)`, read-write, holding the bytes 1 to 16; `v1` points at its
base and `v2` holds `0x1122334455667788`. -/
def start : State where
  registers := fun register =>
    if register = 1 then 64 else if register = 2 then 0x1122334455667788 else 0
  regions := fun region => if region = 0 then ⟨64, 16, .readWrite⟩ else ⟨0, 0, .absent⟩
  frame := fun _ => 0
  memory := fun address => if 64 ≤ address ∧ address < 80 then some (BitVec.ofNat 8 (address - 63)) else none
  budget := 0
  spent := 0

def returnsOf : Flow → Option (ExitStatus × Word)
  | .returned status payload _ => some (status, payload)
  | .continuing _ => none

/-- Store at `base + stored`, then load the word at `base + loaded` into `v3` and return it. -/
def storeThenLoad (width : Width) (stored loaded : BitVec 32) : Stmt :=
  .seq (.instruction (.store width 0 1 stored 2))
    (.seq (.instruction (.load .u64 .word64 0 3 1 loaded)) (.ret .completed 3))

/-- A one-byte store at `base + 1` is seen by the word at `base`: its second byte is the
stored low byte `0x88`, and the others are the old bytes. -/
theorem byte_store_merges_into_word :
    returnsOf (execute start (storeThenLoad .byte 1 0)) = some (.completed, 0x0807060504038801) := by
  decide +kernel

/-- A word stored at `base + 1` crosses the aligned words at `base` and `base + 8`: the
first keeps its low byte and takes the stored word's low seven bytes, the second takes
the stored word's high byte and keeps its other seven bytes, and the word at `base + 1`
reads the stored word back. -/
theorem word_store_crosses_two_words :
    returnsOf (execute start (storeThenLoad .word64 1 0)) = some (.completed, 0x2233445566778801) ∧
      returnsOf (execute start (storeThenLoad .word64 1 8)) = some (.completed, 0x100f0e0d0c0b0a11) ∧
      returnsOf (execute start (storeThenLoad .word64 1 1)) = some (.completed, 0x1122334455667788) := by
  decide +kernel

/-- An eight-byte load at an unaligned address inside the region reads its bytes; one
that would end past the region refuses. -/
theorem unaligned_word_load :
    returnsOf (execute start (.seq (.instruction (.load .u64 .word64 0 3 1 3)) (.ret .completed 3))) =
        some (.completed, 0x0b0a090807060504) ∧
      returnsOf (execute start (.seq (.instruction (.load .u64 .word64 0 3 1 9)) (.ret .completed 3))) =
        some (.invalidInput, 3) := by
  decide +kernel

/-- Four bytes `0x80000000` at `base + 4`, then a four-byte load under each type. -/
def narrowLoad (ty : TypeTag) (width : Width) (loaded : BitVec 32) : Stmt :=
  .seq (.instruction (.immediate .u64 2 0x80000000))
    (.seq (.instruction (.store .word32 0 1 4 2))
      (.seq (.instruction (.load ty width 0 3 1 loaded)) (.ret .completed 3)))

/-- U32Z keeps the four bytes, I32S sign-extends them, U64 zero-extends them, and BOOL
refuses them. A one-byte load of `0x80` is `0x80` under I32S: the loaded number is
normalized, it is not a signed byte. -/
theorem narrow_loads_normalize :
    returnsOf (execute start (narrowLoad .u32z .word32 4)) = some (.completed, 0x80000000) ∧
      returnsOf (execute start (narrowLoad .i32s .word32 4)) = some (.completed, 0xffffffff80000000) ∧
      returnsOf (execute start (narrowLoad .u64 .word32 4)) = some (.completed, 0x80000000) ∧
      returnsOf (execute start (narrowLoad .boolean .word32 4)) = some (.invalidInput, 3) ∧
      returnsOf (execute start (narrowLoad .i32s .byte 7)) = some (.completed, 0x80) := by
  decide +kernel

/-- A four-byte store writes the low four bytes of its value and keeps the bytes after
them; a one-byte store of `1` loads as BOOL `1`, and of `2` is refused as BOOL. -/
theorem narrow_stores :
    returnsOf (execute start (storeThenLoad .word32 0 0)) = some (.completed, 0x0807060555667788) ∧
      returnsOf (execute start (.seq (.instruction (.immediate .u64 2 1))
        (.seq (.instruction (.store .byte 0 1 15 2))
          (.seq (.instruction (.load .boolean .byte 0 3 1 15)) (.ret .completed 3))))) =
        some (.completed, 1) ∧
      returnsOf (execute start (.seq (.instruction (.immediate .u64 2 2))
        (.seq (.instruction (.store .byte 0 1 15 2))
          (.seq (.instruction (.load .boolean .byte 0 3 1 15)) (.ret .completed 3))))) =
        some (.invalidInput, 3) := by
  decide +kernel

end Controls

end Mettapedia.Machines.TIsa.WordExecution
