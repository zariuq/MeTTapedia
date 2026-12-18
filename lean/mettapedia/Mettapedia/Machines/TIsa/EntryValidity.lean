module

public import Mettapedia.Machines.TIsa.TypeAdmission

/-!
# Valid entries, and the runs of admitted programs from them

A state is a **valid entry** for a program (`Entry`) when every live region
ends below `2^64`, the frame's descriptor words record the capabilities
(`FrameWords.Coherent`), every byte of every live region is memory
(`Backed`), each region has the mode the program declares, every declared
region is at least its declared minimum length and its base is a multiple of
its declared alignment when that alignment is above 1, no live region of
positive length starts at address 0 (`Nonnull`), every read-write region
shares no byte with any other live region (`Separated`), the entry registers
hold words of their declared types, and the receipt does not exceed the
allowance. These are the region conditions of entry validation on the state;
the frame is not memory here, so the conditions placing regions apart from the
frame's own bytes hold by construction (a run never writes the frame,
`FrameWords.execute_keeps`). `v0` is the frame: the entry typing gives it no
value type, admission locks it, and a run of an admitted program never writes
it (`frame_register_kept`).

**What the region conditions give.** No live region contains address 0, so no
run reads or writes that byte: a state that differs only there runs to the
same outcome, registers and live bytes (`null_unobserved`). An admitted
program stores only into read-write regions, so with separated regions it
never changes a byte of a read-only region (`readOnly_kept`), nor of a region
none of its stores names (`unstored_kept`); in general a region keeps its bytes
through a run whose stores name only regions apart from it (`kept_apart`).

**Authority.** A run touches only the bytes of its live regions: the run
from a state whose memory is restricted to those bytes is the restriction of
the run (`execute_restrict`). This holds for every program, because every
access checks its bounds before it reads or writes; it is the run-level form
of "every access is in bounds".

**Backed memory.** Runs keep memory backed (`backed_preserved`), and with
backed memory a load whose bounds check passes always reads its bytes
(`load_backed`): it refuses only by its bounds or its type, never for a
missing byte.

**The end-to-end law** (`valid_entry_exit`). An admitted program started
from a valid entry returns, and its exit keeps the entry's capabilities,
frame and `v0`, keeps memory backed and descriptor words coherent, and is
the same exit when the run starts from the live bytes alone.

The controls remove one byte of a region: the state is no valid entry, and
the load that completes from the whole region refuses from the holed one. Each
region condition is needed: with a read-write region over a read-only one,
every other condition holds and an admitted store through the read-write
region changes the read-only region's bytes; with two read-write regions over
each other, a store naming only the first changes the second; with a region at
address 0, every other condition holds and the loaded word depends on the
byte at address 0.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EntryValidity

open SourceSyntax WordExecution TypeAdmission

/-! ## The bytes of the live regions -/

/-- A byte of a live region. -/
def Live (regions : Region → Capability) (address : Nat) : Prop :=
  ∃ region, (regions region).mode ≠ .absent ∧ (regions region).base.toNat ≤ address ∧
    address < (regions region).base.toNat + (regions region).length.toNat

instance (regions : Region → Capability) (address : Nat) : Decidable (Live regions address) := by
  unfold Live
  infer_instance

/-- Every byte of every live region is memory. -/
def Backed (state : State) : Prop :=
  ∀ address, Live state.regions address → (state.memory address).isSome

/-- The state with its memory restricted to the bytes of its live regions. -/
def restrict (state : State) : State :=
  {state with memory := fun address => if Live state.regions address then state.memory address else none}

/-- The bytes of an accepted access of a live region are live. -/
theorem access_live {regions : Region → Capability} {region : Region}
    (live : (regions region).mode ≠ .absent) {pointer : Word} {displacement : BitVec 32}
    {width address : Nat} (accepted : (regions region).access? pointer displacement width = some address) :
    ∀ index < width, Live regions (address + index) := by
  intro index within
  have inside := Memory.access?_inside (regions region).base (regions region).length pointer
    displacement.toInt width address index accepted within
  exact ⟨region, live, inside.1, inside.2⟩

theorem read_restrict (state : State) {address count : Nat}
    (live : ∀ index < count, Live state.regions (address + index)) :
    (restrict state).read address count = state.read address count :=
  State.read_congr address count fun index within => by
    simp only [restrict, live index within, ↓reduceIte]

private theorem writeBytes_inside (left right : ByteMemory) :
    ∀ (address : Nat) (bytes : List (BitVec 8)) (other : Nat),
      address ≤ other → other < address + bytes.length →
        writeBytes left address bytes other = writeBytes right address bytes other
  | _, [], _, lower, upper => by simp at upper; omega
  | address, byte :: later, other, lower, upper => by
    simp only [writeBytes]
    by_cases first : other = address
    · subst first
      rw [writeBytes_outside _ _ _ _ (Or.inl (by omega)), writeBytes_outside _ _ _ _ (Or.inl (by omega)),
        Function.update_self, Function.update_self]
    · exact writeBytes_inside _ _ (address + 1) later other (by omega)
        (by simp only [List.length_cons] at upper; omega)

theorem restrict_storeBytes (state : State) {address : Nat} {bytes : List (BitVec 8)}
    (live : ∀ index < bytes.length, Live state.regions (address + index)) :
    restrict (state.storeBytes address bytes) = (restrict state).storeBytes address bytes := by
  simp only [restrict, State.storeBytes]
  congr 1
  funext other
  by_cases inside : address ≤ other ∧ other < address + bytes.length
  · have liveOther : Live state.regions other := by
      have := live (other - address) (by omega)
      rwa [show address + (other - address) = other by omega] at this
    simp only [liveOther, ↓reduceIte]
    exact writeBytes_inside _ _ address bytes other inside.1 inside.2
  · rw [writeBytes_outside _ _ _ _ (by omega), writeBytes_outside _ _ _ _ (by omega)]
    rfl

private theorem scalar_restrict (state : State) (code : Instr) :
    scalarInstruction (restrict state) code = (scalarInstruction state code).map restrict := by
  unfold scalarInstruction
  cases code.destination? with
  | none => rfl
  | some destination =>
    change (match ScalarInstructions.evaluate code (code.reads.map state.registers) with
      | some value => Except.ok ((restrict state).write destination value)
      | none => Except.error ExitStatus.invalidInput) = _
    cases ScalarInstructions.evaluate code (code.reads.map state.registers) <;> rfl

/-- **An instruction touches only live bytes.** -/
theorem instruction_restrict (state : State) (code : Instr) :
    instruction (restrict state) code = (instruction state code).map restrict := by
  have regions : (restrict state).regions = state.regions := rfl
  have registers : (restrict state).registers = state.registers := rfl
  cases code with
  | loadFrame ty destination slot =>
    have word : (restrict state).frameWord slot = state.frameWord slot := rfl
    simp only [instruction, word]
    cases MemoryInstructions.checkedWord ty (state.frameWord slot) <;> rfl
  | address region destination base index scale displacement =>
    by_cases absent : (state.regions region).mode = .absent
    · simp only [instruction, regions, absent, ↓reduceIte]
      rfl
    · simp only [instruction, regions, registers, absent, ↓reduceIte]
      cases MemoryInstructions.address? ⟨(state.regions region).base.toNat, (state.regions region).length.toNat⟩
        (state.registers base).toNat ((index.map fun reg => (state.registers reg).toNat).getD 0) scale.val
        displacement.toInt <;> rfl
  | load ty width region destination pointer displacement =>
    by_cases absent : (state.regions region).mode = .absent
    · simp only [instruction, regions, absent, ↓reduceIte]
      rfl
    · cases accepted : (state.regions region).access? (state.registers pointer) displacement width.bytes with
      | none =>
        simp only [instruction, regions, registers, absent, ↓reduceIte, accepted, Option.bind_none]
        rfl
      | some address =>
        have same := read_restrict state (access_live absent accepted)
        cases read : state.read address width.bytes with
        | none =>
          simp only [instruction, regions, registers, absent, ↓reduceIte, accepted, Option.bind_some, same, read]
          rfl
        | some word =>
          cases checked : MemoryInstructions.checkedWord ty word with
          | none =>
            simp only [instruction, regions, registers, absent, ↓reduceIte, accepted, Option.bind_some, same,
              read, checked]
            rfl
          | some value =>
            simp only [instruction, regions, registers, absent, ↓reduceIte, accepted, Option.bind_some, same,
              read, checked]
            rfl
  | store width region pointer displacement value =>
    by_cases writable : (state.regions region).mode = .readWrite
    · cases accepted : (state.regions region).access? (state.registers pointer) displacement width.bytes with
      | none =>
        simp only [instruction, regions, registers, writable, ne_eq, not_true_eq_false, ↓reduceIte, accepted]
        rfl
      | some address =>
        have live : (state.regions region).mode ≠ .absent := by
          rw [writable]
          decide
        have bytesLive := access_live live accepted
        rw [← unpackBytes_length width.bytes (state.registers value)] at bytesLive
        simp only [instruction, regions, registers, writable, ne_eq, not_true_eq_false, ↓reduceIte, accepted]
        change Except.ok ((restrict state).storeBytes address _) =
          Except.ok (restrict (state.storeBytes address _))
        rw [restrict_storeBytes state bytesLive]
    · simp only [instruction, regions, writable, ne_eq, not_false_eq_true, ↓reduceIte]
      rfl
  | checked operation destination left right =>
    simp only [instruction, registers]
    split_ifs <;> rfl
  | immediate ty destination value => exact scalar_restrict state (.immediate ty destination value)
  | move ty destination source => exact scalar_restrict state (.move ty destination source)
  | binary operation ty destination left right =>
    exact scalar_restrict state (.binary operation ty destination left right)
  | shift operation ty destination source amount =>
    exact scalar_restrict state (.shift operation ty destination source amount)
  | extract ty destination source low width =>
    exact scalar_restrict state (.extract ty destination source low width)
  | compare condition ty destination left right =>
    exact scalar_restrict state (.compare condition ty destination left right)
  | select ty destination condition yes no =>
    exact scalar_restrict state (.select ty destination condition yes no)

theorem restrict_morphism : Structured.Morphism machineView machineView restrict :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- **A run touches only live bytes.** The run from the live bytes of a state is the
restriction of the run: no byte outside the live regions is read or written. -/
theorem execute_restrict (state : State) (statement : Stmt) :
    execute (restrict state) statement = (execute state statement).map restrict :=
  Structured.execute_map restrict_morphism instruction instruction id rfl
    (fun code => ⟨code, rfl, fun state => instruction_restrict state code⟩)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) statement state

/-! ## Backed memory -/

private theorem writeBytes_isSome (memory : ByteMemory) :
    ∀ (address : Nat) (bytes : List (BitVec 8)) (other : Nat), (memory other).isSome →
      (writeBytes memory address bytes other).isSome
  | _, [], _, present => present
  | address, byte :: later, other, present => by
    simp only [writeBytes]
    apply writeBytes_isSome
    by_cases same : other = address
    · subst same
      simp
    · rwa [Function.update_of_ne same]

/-- **Runs keep memory backed.** -/
theorem backed_preserved (state : State) (code : Stmt) (backed : Backed state) :
    Backed (execute state code).after := by
  have regions := (FrameWords.execute_keeps state code).1
  have present := WritePolicy.Closed.execute
    (holds := fun reached => ∀ address, Live state.regions address → (reached.memory address).isSome)
    ⟨fun _ _ _ held _ => held,
      fun _ _ _ _ _ bytes held _ _ address live => writeBytes_isSome _ _ bytes address (held address live),
      fun _ _ held => held⟩
    (FrameWords.allowAll_accepts code) backed
  intro address live
  rw [regions] at live
  exact present address live

private theorem readBytes_present (memory : ByteMemory) :
    ∀ (address count : Nat), (∀ index < count, (memory (address + index)).isSome) →
      ∃ bytes, readBytes memory address count = some bytes
  | _, 0, _ => ⟨[], rfl⟩
  | address, count + 1, present => by
    obtain ⟨byte, first⟩ := Option.isSome_iff_exists.mp (by simpa using present 0 (by omega))
    obtain ⟨rest, later⟩ := readBytes_present memory (address + 1) count fun index within => by
      have shifted := present (index + 1) (by omega)
      rwa [show address + (index + 1) = address + 1 + index by omega] at shifted
    exact ⟨byte :: rest, by simp [readBytes, first, later]⟩

/-- With backed memory, the bytes of an accepted access of a live region are all present. -/
theorem read_backed (state : State) (backed : Backed state) {region : Region}
    (live : (state.regions region).mode ≠ .absent) {pointer : Word} {displacement : BitVec 32}
    {width address : Nat}
    (accepted : (state.regions region).access? pointer displacement width = some address) :
    ∃ word, state.read address width = some word := by
  obtain ⟨bytes, found⟩ := readBytes_present state.memory address width fun index within =>
    backed _ (access_live live accepted index within)
  exact ⟨packBytes bytes, by simp [State.read, readNumber, found]⟩

/-- **With backed memory a load refuses only by its bounds or its type.** When the region is
live and the bounds check accepts, the load reads its bytes and completes exactly when the read
number is a value of the declared type. -/
theorem load_backed (state : State) (backed : Backed state) (ty : TypeTag) (width : Width)
    (region : Region) (destination pointer : Reg) (displacement : BitVec 32) (address : Nat)
    (live : (state.regions region).mode ≠ .absent)
    (accepted : (state.regions region).access? (state.registers pointer) displacement width.bytes =
      some address) :
    ∃ word, state.read address width.bytes = some word ∧
      instruction state (.load ty width region destination pointer displacement) =
        match MemoryInstructions.checkedWord ty word with
        | some value => .ok (state.write destination value)
        | none => .error .invalidInput := by
  obtain ⟨word, read⟩ := read_backed state backed live accepted
  refine ⟨word, read, ?_⟩
  simp only [instruction, live, ↓reduceIte, accepted, Option.bind_some, read]
  rfl

/-! ## The frame register -/

/-- The policy that never writes `v0`. -/
def keepsFrame : WritePolicy.Policy := ⟨fun register => register != 0, fun _ _ _ => true⟩

/-- An admitted instruction writes no locked register. -/
theorem admitInstr_unlocked {decls : List RegionDecl} {locked : List Reg} {typing next : Typing}
    {code : Instr} (admitted : admitInstr decls locked typing code = some next) :
    ∀ destination, code.destination? = some destination → destination ∉ locked := by
  intro destination named locked'
  cases code <;> simp only [Instruction.destination?, Option.some.injEq, reduceCtorEq] at named <;>
    subst named <;> simp [admitInstr, locked'] at admitted

private theorem admitStmt_keepsFrame (decls : List RegionDecl) :
    ∀ (statement : Stmt) (locked : List Reg) (typing output : Typing) (returns : Bool),
      (0 : Reg) ∈ locked → admitStmt decls locked typing statement = some (output, returns) →
        keepsFrame.accepts statement = true := by
  intro statement
  induction statement with
  | skip | ret | fund => intros; rfl
  | instruction code =>
    intro locked typing output returns frame admitted
    simp only [admitStmt] at admitted
    obtain ⟨next, admittedCode, _⟩ := Option.map_eq_some_iff.mp admitted
    simp only [WritePolicy.Policy.accepts, WritePolicy.Policy.instruction]
    cases code with
    | store => rfl
    | _ =>
      simp only [keepsFrame, Instruction.destination?, Option.all_some, bne_iff_ne, ne_eq]
      intro same
      exact admitInstr_unlocked admittedCode _ rfl (same ▸ frame)
  | seq first second ihFirst ihSecond =>
    intro locked typing output returns frame admitted
    simp only [admitStmt] at admitted
    split at admitted
    · cases admitted
    · rename_i middle one firstAdmitted
      split at admitted
      · cases admitted
      · rename_i final two secondAdmitted
        simp only [WritePolicy.Policy.accepts, ihFirst locked typing middle one frame firstAdmitted,
          ihSecond locked middle final two frame secondAdmitted, Bool.and_self]
  | branch condition yes no ihYes ihNo =>
    intro locked typing output returns frame admitted
    simp only [admitStmt] at admitted
    split_ifs at admitted
    split at admitted
    · rename_i left one right two yesAdmitted noAdmitted
      simp only [WritePolicy.Policy.accepts, ihYes locked typing left one frame yesAdmitted,
        ihNo locked typing right two frame noAdmitted, Bool.and_self]
    · cases admitted
  | counted index bound cap body ih =>
    intro locked typing output returns frame admitted
    simp only [admitStmt] at admitted
    split_ifs at admitted with refused
    obtain ⟨invariant, found, _⟩ := Option.map_eq_some_iff.mp admitted
    obtain ⟨_, bodyOutput, bodyReturns, bodyAdmitted, _⟩ := fixpoint_sound rounds _ _ found
    have unlocked : index ≠ 0 := fun same => refused (Or.inl (same ▸ frame))
    have registerKept : keepsFrame.register index = true := by simp [keepsFrame, unlocked]
    have bodyKept := ih _ invariant bodyOutput bodyReturns
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ frame)) bodyAdmitted
    simp only [WritePolicy.Policy.accepts, registerKept, bodyKept, Bool.and_self]
  | early index bound continuation cap body ih =>
    intro locked typing output returns frame admitted
    simp only [admitStmt] at admitted
    split_ifs at admitted with refused
    split at admitted
    · rename_i invariant found
      obtain ⟨_, bodyOutput, bodyReturns, bodyAdmitted, _⟩ := fixpoint_sound rounds _ _ found
      have unlocked : index ≠ 0 := fun same => refused (Or.inl (same ▸ frame))
      have registerKept : keepsFrame.register index = true := by simp [keepsFrame, unlocked]
      have bodyKept := ih _ invariant bodyOutput bodyReturns
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ frame)) bodyAdmitted
      simp only [WritePolicy.Policy.accepts, registerKept, bodyKept, Bool.and_self]
    · cases admitted

/-- **`v0` is the frame: an admitted program never writes it.** -/
theorem frame_register_kept (program : Program) (admitted : admitProgram program = true) (state : State) :
    (execute state program.body).after.registers 0 = state.registers 0 := by
  simp only [admitProgram, Bool.and_eq_true] at admitted
  obtain ⟨_, body⟩ := admitted
  split at body
  · rename_i output found
    have accepts := admitStmt_keepsFrame program.regions program.body [0] _ output true
      (List.mem_singleton.mpr rfl) found
    exact WritePolicy.Closed.execute (holds := fun reached => reached.registers 0 = state.registers 0)
      ⟨fun reached register value held allowed => by
        have apart : (0 : Reg) ≠ register := by
          simp only [keepsFrame, bne_iff_ne, ne_eq] at allowed
          exact fun same => allowed same.symm
        simpa [State.write, Function.update_of_ne apart] using held,
        fun _ _ _ _ _ _ held _ _ => held, fun _ _ held => held⟩
      accepts rfl
  · cases body

/-! ## Valid entries -/

/-- The mode a program declares for a region. -/
def declaredMode (program : Program) (region : Region) : Mode :=
  match program.regions[region.val]? with
  | some decl => decl.mode
  | none => .absent

/-- **Two capabilities share no byte.** -/
def Disjoint (one two : Capability) : Prop :=
  ∀ address, one.base.toNat ≤ address → address < one.base.toNat + one.length.toNat →
    ¬ (two.base.toNat ≤ address ∧ address < two.base.toNat + two.length.toNat)

/-- **Disjointness is the entry check's comparison**: one of the two is empty, or one ends at or
before the other's base. -/
theorem disjoint_iff (one two : Capability) :
    Disjoint one two ↔ one.length.toNat = 0 ∨ two.length.toNat = 0 ∨
      one.base.toNat + one.length.toNat ≤ two.base.toNat ∨
      two.base.toNat + two.length.toNat ≤ one.base.toNat := by
  constructor
  · intro disjoint
    by_contra overlap
    simp only [not_or, not_le] at overlap
    obtain ⟨oneLong, twoLong, oneEnds, twoEnds⟩ := overlap
    by_cases order : one.base.toNat ≤ two.base.toNat
    · exact disjoint two.base.toNat order oneEnds ⟨le_refl _, by omega⟩
    · exact disjoint one.base.toNat (le_refl _) (by omega) ⟨by omega, twoEnds⟩
  · rintro separated address lower upper ⟨lower', upper'⟩
    rcases separated with empty | empty | below | below <;> omega

instance (one two : Capability) : Decidable (Disjoint one two) :=
  decidable_of_iff _ (disjoint_iff one two).symm

/-- **Separated regions**: every read-write region shares no byte with any other live region. -/
def Separated (regions : Region → Capability) : Prop :=
  ∀ region other, region ≠ other → (regions region).mode = .readWrite → (regions other).mode ≠ .absent →
    Disjoint (regions region) (regions other)

instance (regions : Region → Capability) : Decidable (Separated regions) := by
  unfold Separated
  infer_instance

/-- **No region at the null address**: every live region of positive length has a base other
than 0. -/
def Nonnull (regions : Region → Capability) : Prop :=
  ∀ region, (regions region).mode ≠ .absent → (regions region).length ≠ 0 → (regions region).base ≠ 0

instance (regions : Region → Capability) : Decidable (Nonnull regions) := by
  unfold Nonnull
  infer_instance

/-- **A valid entry** for a program. -/
structure Entry (program : Program) (state : State) : Prop where
  fits : ∀ region, (state.regions region).mode ≠ .absent →
    (state.regions region).base.toNat + (state.regions region).length.toNat < 2 ^ 64
  coherent : FrameWords.Coherent state
  backed : Backed state
  modes : ∀ region, (state.regions region).mode = declaredMode program region
  long : ∀ region decl, program.regions[region.val]? = some decl → decl.mode ≠ .absent →
    decl.minimum.toNat ≤ (state.regions region).length.toNat
  alignedBase : ∀ region decl, program.regions[region.val]? = some decl → decl.mode ≠ .absent →
    1 < decl.alignment.toNat → (state.regions region).base.toNat % decl.alignment.toNat = 0
  nonnull : Nonnull state.regions
  separate : Separated state.regions
  typed : Inv (entryTyping program) state
  receipt : state.spent.toNat ≤ state.budget.toNat

/-- A region the declarations make writable is read-write at a valid entry. -/
theorem writable_of_entry {program : Program} {state : State} (entry : Entry program state) {region : Region}
    (writable : TypeAdmission.writable program.regions region = true) :
    (state.regions region).mode = .readWrite := by
  rw [entry.modes region]
  unfold declaredMode
  unfold TypeAdmission.writable at writable
  cases located : program.regions[region.val]? with
  | none =>
      rw [located] at writable
      cases writable
  | some decl =>
      rw [located] at writable
      simpa using writable

/-- **An admitted program started from a valid entry runs to an exit.** The exit keeps the
entry's capabilities, frame and `v0`, its memory stays backed and its descriptor words coherent,
and the run from the entry's live bytes alone reaches the same exit on the live bytes. -/
theorem valid_entry_exit (program : Program) (admitted : admitProgram program = true) (state : State)
    (entry : Entry program state) :
    ∃ status payload after, execute state program.body = .returned status payload after ∧
      after.regions = state.regions ∧ after.frame = state.frame ∧
      after.registers 0 = state.registers 0 ∧ Backed after ∧ FrameWords.Coherent after ∧
      execute (restrict state) program.body = .returned status payload (restrict after) := by
  obtain ⟨status, payload, after, ran⟩ := program_returns program admitted state entry.typed entry.coherent
  have kept := FrameWords.execute_keeps state program.body
  have frame := frame_register_kept program admitted state
  have backed := backed_preserved state program.body entry.backed
  have coherent := FrameWords.coherent_preserved state program.body entry.coherent
  rw [ran] at kept frame backed coherent
  refine ⟨status, payload, after, ran, kept.1, kept.2, frame, backed, coherent, ?_⟩
  rw [execute_restrict, ran]
  rfl

/-! ## What the region conditions give -/

/-- **No live region contains address 0** at a valid entry. -/
theorem null_not_live {program : Program} {state : State} (entry : Entry program state) :
    ¬ Live state.regions 0 := by
  rintro ⟨region, live, lower, upper⟩
  have base : (state.regions region).base.toNat = 0 := by omega
  have long : (state.regions region).length ≠ 0 := fun zero => by
    have length : (state.regions region).length.toNat = 0 := by simp [zero]
    omega
  exact entry.nonnull region live long (BitVec.eq_of_toNat_eq (by rw [base]; rfl))

/-- **No run observes the byte at address 0.** At a valid entry no live region contains it, so a
state that differs from the entry only in that byte runs to the same flow on the live bytes: the same
outcome, payload and registers, and the same bytes in every live region. -/
theorem null_unobserved {program : Program} {state : State} (entry : Entry program state)
    (byte : Option (BitVec 8)) (statement : Stmt) :
    (execute {state with memory := Function.update state.memory 0 byte} statement).map restrict =
      (execute state statement).map restrict := by
  have notLive := null_not_live entry
  have same : restrict {state with memory := Function.update state.memory 0 byte} = restrict state := by
    unfold restrict
    congr 1
    funext address
    dsimp only
    by_cases live : Live state.regions address
    · have away : address ≠ 0 := fun zero => notLive (zero ▸ live)
      simp only [live, ↓reduceIte, Function.update_of_ne away]
    · simp only [live, ↓reduceIte]
  rw [← execute_restrict, ← execute_restrict, same]

/-- The policy of a statement whose stores name only the regions `into` allows. -/
def storesInto (into : Region → Bool) : WritePolicy.Policy := ⟨fun _ => true, fun region _ _ => into region⟩

/-- **A region keeps its bytes through a run whose stores name only regions apart from it.** -/
theorem kept_apart {state : State} {region : Region} {into : Region → Bool}
    (apart : ∀ other, into other = true → Disjoint (state.regions other) (state.regions region))
    {statement : Stmt} (accepts : (storesInto into).accepts statement = true) {address : Nat}
    (lower : (state.regions region).base.toNat ≤ address)
    (upper : address < (state.regions region).base.toNat + (state.regions region).length.toNat) :
    (execute state statement).after.memory address = state.memory address := by
  have kept := WritePolicy.Closed.execute
    (holds := fun reached => reached.regions = state.regions ∧ reached.memory address = state.memory address)
    ⟨fun _ _ _ held _ => held,
      fun reached other pointer displacement location bytes held allowed accepted => by
        refine ⟨held.1, ?_⟩
        rw [State.memory_storeBytes_outside _ _ _ _ ?_, held.2]
        by_contra inside
        simp only [not_or, not_lt] at inside
        have contained := Memory.access?_inside (reached.regions other).base (reached.regions other).length
          (reached.registers pointer) displacement.toInt bytes.length location (address - location) accepted
          (by omega)
        rw [held.1] at contained
        obtain ⟨low, high⟩ := contained
        rw [show location + (address - location) = address by omega] at low high
        exact apart other allowed address low high ⟨lower, upper⟩,
      fun _ _ held => held⟩
    accepts (state := state) ⟨rfl, rfl⟩
  exact kept.2

private theorem admitStmt_storesInto (decls : List RegionDecl) :
    ∀ (statement : Stmt) (locked : List Reg) (typing output : Typing) (returns : Bool),
      admitStmt decls locked typing statement = some (output, returns) →
        (storesInto (TypeAdmission.writable decls)).accepts statement = true := by
  intro statement
  induction statement with
  | skip | ret | fund => intros; rfl
  | instruction code =>
    intro locked typing output returns admitted
    simp only [admitStmt] at admitted
    obtain ⟨next, admittedCode, _⟩ := Option.map_eq_some_iff.mp admitted
    simp only [WritePolicy.Policy.accepts, WritePolicy.Policy.instruction]
    cases code with
    | store width region base displacement value =>
      simp only [admitInstr] at admittedCode
      split_ifs at admittedCode with refused
      simp only [not_or] at refused
      simpa [storesInto] using refused.1
    | _ => simp [storesInto, Instruction.destination?]
  | seq first second ihFirst ihSecond =>
    intro locked typing output returns admitted
    simp only [admitStmt] at admitted
    split at admitted
    · cases admitted
    · rename_i middle one firstAdmitted
      split at admitted
      · cases admitted
      · rename_i final two secondAdmitted
        simp only [WritePolicy.Policy.accepts, ihFirst locked typing middle one firstAdmitted,
          ihSecond locked middle final two secondAdmitted, Bool.and_self]
  | branch condition yes no ihYes ihNo =>
    intro locked typing output returns admitted
    simp only [admitStmt] at admitted
    split_ifs at admitted
    split at admitted
    · rename_i left one right two yesAdmitted noAdmitted
      simp only [WritePolicy.Policy.accepts, ihYes locked typing left one yesAdmitted,
        ihNo locked typing right two noAdmitted, Bool.and_self]
    · cases admitted
  | counted index bound cap body ih =>
    intro locked typing output returns admitted
    simp only [admitStmt] at admitted
    split_ifs at admitted with refused
    obtain ⟨invariant, found, _⟩ := Option.map_eq_some_iff.mp admitted
    obtain ⟨_, bodyOutput, bodyReturns, bodyAdmitted, _⟩ := fixpoint_sound rounds _ _ found
    have bodyStores := ih _ invariant bodyOutput bodyReturns bodyAdmitted
    simp only [WritePolicy.Policy.accepts, bodyStores]
    rfl
  | early index bound continuation cap body ih =>
    intro locked typing output returns admitted
    simp only [admitStmt] at admitted
    split_ifs at admitted with refused
    split at admitted
    · rename_i invariant found
      obtain ⟨_, bodyOutput, bodyReturns, bodyAdmitted, _⟩ := fixpoint_sound rounds _ _ found
      have bodyStores := ih _ invariant bodyOutput bodyReturns bodyAdmitted
      simp only [WritePolicy.Policy.accepts, bodyStores]
      rfl
    · cases admitted

/-- **An admitted program stores only into writable regions.** -/
theorem admitted_storesInto (program : Program) (admitted : admitProgram program = true) :
    (storesInto (TypeAdmission.writable program.regions)).accepts program.body = true := by
  simp only [admitProgram, Bool.and_eq_true] at admitted
  obtain ⟨_, body⟩ := admitted
  split at body
  · rename_i output found
    exact admitStmt_storesInto program.regions program.body [0] _ output true found
  · cases body

/-- A statement whose stores name only regions `first` allows, and only regions `second` allows,
stores only into regions both allow. -/
theorem storesInto_both {first second : Region → Bool} :
    ∀ statement : Stmt, (storesInto first).accepts statement = true →
      (storesInto second).accepts statement = true →
        (storesInto fun region => first region && second region).accepts statement = true
  | .instruction code, one, two => by
    cases code <;>
      simp_all [WritePolicy.Policy.accepts, WritePolicy.Policy.instruction, storesInto, Instruction.destination?]
  | .seq a b, one, two | .branch _ a b, one, two => by
    simp only [WritePolicy.Policy.accepts, Bool.and_eq_true] at one two ⊢
    exact ⟨storesInto_both a one.1 two.1, storesInto_both b one.2 two.2⟩
  | .counted _ _ _ body, one, two | .early _ _ _ _ body, one, two => by
    simp only [WritePolicy.Policy.accepts, Bool.and_eq_true] at one two ⊢
    exact ⟨rfl, storesInto_both body one.2 two.2⟩
  | .skip, _, _ | .ret _ _, _, _ | .fund _, _, _ => rfl

/-- **Read-only regions keep their bytes.** An admitted program started from a valid entry never
changes a byte of a read-only region: it stores only into read-write regions, and each of those shares
no byte with any other live region. -/
theorem readOnly_kept (program : Program) (admitted : admitProgram program = true) {state : State}
    (entry : Entry program state) {region : Region} (readOnly : (state.regions region).mode = .readOnly)
    {address : Nat} (lower : (state.regions region).base.toNat ≤ address)
    (upper : address < (state.regions region).base.toNat + (state.regions region).length.toNat) :
    (execute state program.body).after.memory address = state.memory address := by
  refine kept_apart (into := TypeAdmission.writable program.regions) (fun other writable => ?_)
    (admitted_storesInto program admitted) lower upper
  have mode := writable_of_entry entry writable
  refine entry.separate other region (fun same => ?_) mode (by rw [readOnly]; decide)
  rw [same, readOnly] at mode
  cases mode

/-- **A region no store names keeps its bytes.** An admitted program started from a valid entry, whose
stores name only regions other than `region`, never changes a byte of `region`. -/
theorem unstored_kept (program : Program) (admitted : admitProgram program = true) {state : State}
    (entry : Entry program state) {region : Region} (live : (state.regions region).mode ≠ .absent)
    (unnamed : (storesInto fun other => other != region).accepts program.body = true) {address : Nat}
    (lower : (state.regions region).base.toNat ≤ address)
    (upper : address < (state.regions region).base.toNat + (state.regions region).length.toNat) :
    (execute state program.body).after.memory address = state.memory address := by
  refine kept_apart (into := fun other => TypeAdmission.writable program.regions other && other != region)
    (fun other allowed => ?_) (storesInto_both program.body (admitted_storesInto program admitted) unnamed)
    lower upper
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at allowed
  exact entry.separate other region allowed.2 (writable_of_entry entry allowed.1) live

namespace Controls

/-- Region 0 is `[64, 80)`, read-write. -/
def regions : Region → Capability := fun region =>
  if region = 0 then ⟨64, 16, .readWrite⟩ else ⟨0, 0, .absent⟩

/-- The region's bytes are numbered by their addresses; `v1` points at its base. -/
def whole : State where
  registers := fun register => if register = 1 then 64 else 0
  regions := regions
  frame := FrameWords.record regions (fun _ => 0)
  memory := fun address => if 64 ≤ address ∧ address < 80 then some (BitVec.ofNat 8 address) else none
  budget := 10
  spent := 0

/-- The same state with the byte at `72` missing. -/
def holed : State := {whole with memory := fun address => if address = 72 then none else whole.memory address}

/-- Load the word at `v1 + 8` and return it. -/
def program : Program :=
  ⟨[⟨.readWrite, 16, 8⟩], [⟨1, .pointer, 0⟩], .seq (.instruction (.load .u64 .word64 0 2 1 8)) (.ret .completed 2)⟩

theorem program_admitted : admitProgram program = true := by decide

/-- The entry typing: `v1` points into region 0, and `v0` is the frame. -/
theorem entry_typing :
    entryTyping program = fun register => if register = 1 then some (.pointer 0) else none := by
  funext register
  fin_cases register <;> rfl

theorem whole_entry : Entry program whole where
  fits region _ := by
    simp only [whole, regions]
    split <;> decide
  coherent := FrameWords.record_coherent whole _ rfl
  backed := by
    rintro address ⟨region, live, lower, upper⟩
    by_cases zero : region = 0
    · subst zero
      simp only [whole, regions, ↓reduceIte] at lower upper
      simp only [whole]
      simp only [show 64 ≤ address ∧ address < 80 from ⟨by simpa using lower, by simpa using upper⟩]
      rfl
    · simp [whole, regions, zero] at live
  modes region := by
    fin_cases region <;> rfl
  long region decl located _ := by
    fin_cases region <;> change ([(⟨.readWrite, 16, 8⟩ : RegionDecl)] : List RegionDecl)[_]? = some decl at located <;>
      simp at located
    subst located
    decide
  alignedBase region decl located _ _ := by
    fin_cases region <;> change ([(⟨.readWrite, 16, 8⟩ : RegionDecl)] : List RegionDecl)[_]? = some decl at located <;>
      simp at located
    subst located
    decide
  nonnull := by decide
  separate := by decide
  typed register ty typed := by
    rw [entry_typing] at typed
    by_cases one : register = 1
    · subst one
      simp only [↓reduceIte, Option.some.injEq] at typed
      subst typed
      simp [Ty.Holds, whole, regions]
    · simp [one] at typed
  receipt := by decide

theorem holed_not_entry : ¬ Entry program holed := fun entry => by
  have present := entry.backed 72 ⟨0, by decide, by decide, by decide⟩
  simp [holed] at present

def outcome : Flow → Option (ExitStatus × Word)
  | .returned status payload _ => some (status, payload)
  | .continuing _ => none

/-- **The hole matters.** From the whole region the load completes with the word of the bytes
`72` to `79`; from the holed region the same load refuses. -/
theorem hole_matters :
    outcome (execute whole program.body) = some (.completed, 0x4f4e4d4c4b4a4948) ∧
      outcome (execute holed program.body) = some (.invalidInput, 3) := by
  decide +kernel

theorem outcome_map (flow : Flow) (change : State → State) : outcome (flow.map change) = outcome flow := by
  cases flow <;> rfl

/-! ### Each region condition is needed -/

/-- Region 0, `[64, 80)`, is read-write, and region 1, `[72, 88)`, has the given mode: the two share
the bytes 72 to 79. -/
def overlapping (mode : Mode) : Region → Capability := fun region =>
  if region = 0 then ⟨64, 16, .readWrite⟩ else if region = 1 then ⟨72, 16, mode⟩ else ⟨0, 0, .absent⟩

/-- The bytes 64 to 87 numbered by their addresses; `v1` points at region 0's base and `v2` holds 7. -/
def aliased (mode : Mode) : State where
  registers := fun register => if register = 1 then 64 else if register = 2 then 7 else 0
  regions := overlapping mode
  frame := FrameWords.record (overlapping mode) (fun _ => 0)
  memory := fun address => if 64 ≤ address ∧ address < 88 then some (BitVec.ofNat 8 address) else none
  budget := 10
  spent := 0

/-- Store `v2` at `v1 + 8`, inside region 0 and over region 1's first bytes, and return it. -/
def storeOver (mode : Mode) : Program :=
  ⟨[⟨.readWrite, 16, 8⟩, ⟨mode, 16, 8⟩], [⟨1, .pointer, 0⟩, ⟨2, .u64, 0⟩],
    .seq (.instruction (.store .word64 0 1 8 2)) (.ret .completed 2)⟩

theorem storeOver_typing (mode : Mode) :
    entryTyping (storeOver mode) = fun register =>
      if register = 1 then some (.pointer 0) else if register = 2 then some .u64 else none := by
  funext register
  fin_cases register <;> rfl

/-- **Every condition of a valid entry but separation holds at the aliased states**: there, being a
valid entry is being separated. -/
theorem aliased_entry_iff (mode : Mode) (live : mode ≠ .absent) :
    Entry (storeOver mode) (aliased mode) ↔ Separated (aliased mode).regions := by
  refine ⟨fun entry => entry.separate, fun separate => ?_⟩
  cases mode with
  | absent => exact absurd rfl live
  | readOnly | readWrite =>
    refine ⟨fun region _ => ?_, FrameWords.record_coherent _ _ rfl, ?_, fun region => ?_,
      fun region decl located _ => ?_, fun region decl located _ _ => ?_, by decide, separate, ?_, by decide⟩
    · fin_cases region <;> decide
    · rintro address ⟨region, present, lower, upper⟩
      have inside : 64 ≤ address ∧ address < 88 := by
        fin_cases region <;> simp_all [aliased, overlapping] <;> omega
      simp [aliased, inside]
    · fin_cases region <;> rfl
    · fin_cases region <;> simp [storeOver, Program.regions] at located <;> subst located <;> decide
    · fin_cases region <;> simp [storeOver, Program.regions] at located <;> subst located <;> decide
    · intro register ty typed
      rw [storeOver_typing] at typed
      by_cases one : register = 1
      · subst one
        simp only [↓reduceIte, Option.some.injEq] at typed
        subst typed
        simp [Ty.Holds, aliased, overlapping]
      · by_cases two : register = 2
        · subst two
          simp only [show (2 : Reg) ≠ 1 by decide, ↓reduceIte, Option.some.injEq] at typed
          subst typed
          exact True.intro
        · simp [one, two] at typed

theorem aliased_not_separated (mode : Mode) (live : mode ≠ .absent) : ¬ Separated (aliased mode).regions := by
  intro separate
  have disjoint := (disjoint_iff _ _).mp (separate 0 1 (by decide) rfl (by simpa [aliased, overlapping] using live))
  simp [aliased, overlapping] at disjoint

/-- **Read-only regions keep their bytes only when regions are separated.** With a read-only region 1
over the bytes of the read-write region 0, the program is admitted, every condition of a valid entry
but separation holds, and the store through region 0 changes byte 72, which lies in the read-only
region: the conclusion of `readOnly_kept` fails. -/
theorem readOnly_needs_separation :
    admitProgram (storeOver .readOnly) = true ∧
      (Entry (storeOver .readOnly) (aliased .readOnly) ↔ Separated (aliased .readOnly).regions) ∧
      ¬ Separated (aliased .readOnly).regions ∧
      (aliased .readOnly).regions 1 = ⟨72, 16, .readOnly⟩ ∧
      (execute (aliased .readOnly) (storeOver .readOnly).body).after.memory 72 = some 7 ∧
      (aliased .readOnly).memory 72 = some 72 :=
  ⟨by decide, aliased_entry_iff _ (by decide), aliased_not_separated _ (by decide), rfl, by decide +kernel, rfl⟩

/-- **A region no store names keeps its bytes only when regions are separated.** With two read-write
regions over each other, the program is admitted, its stores name only region 0, every condition of
a valid entry but separation holds, and its store changes byte 72 of region 1: the conclusion of
`unstored_kept` fails. -/
theorem unstored_needs_separation :
    admitProgram (storeOver .readWrite) = true ∧
      (storesInto fun other => other != 1).accepts (storeOver .readWrite).body = true ∧
      (Entry (storeOver .readWrite) (aliased .readWrite) ↔ Separated (aliased .readWrite).regions) ∧
      ¬ Separated (aliased .readWrite).regions ∧
      (aliased .readWrite).regions 1 = ⟨72, 16, .readWrite⟩ ∧
      (execute (aliased .readWrite) (storeOver .readWrite).body).after.memory 72 = some 7 ∧
      (aliased .readWrite).memory 72 = some 72 :=
  ⟨by decide, by decide, aliased_entry_iff _ (by decide), aliased_not_separated _ (by decide), rfl,
    by decide +kernel, rfl⟩

/-- Region 0, `[0, 16)`, is read-write at the null address. -/
def nullRegions : Region → Capability := fun region => if region = 0 then ⟨0, 16, .readWrite⟩ else ⟨0, 0, .absent⟩

/-- `v1` points at region 0's base, 0; the bytes 1 to 15 are numbered by their addresses and the byte
at address 0 is `first`. -/
def atNull (first : BitVec 8) : State where
  registers := fun _ => 0
  regions := nullRegions
  frame := FrameWords.record nullRegions (fun _ => 0)
  memory := fun address => if address = 0 then some first else if address < 16 then some (BitVec.ofNat 8 address)
    else none
  budget := 10
  spent := 0

/-- Load the word at `v1` and return it. -/
def loadNull : Program :=
  ⟨[⟨.readWrite, 16, 8⟩], [⟨1, .pointer, 0⟩], .seq (.instruction (.load .u64 .word64 0 2 1 0)) (.ret .completed 2)⟩

theorem atNull_entry_iff : Entry loadNull (atNull 0) ↔ Nonnull (atNull 0).regions := by
  refine ⟨fun entry => entry.nonnull, fun nonnull => ⟨fun region _ => ?_, FrameWords.record_coherent _ _ rfl, ?_,
    fun region => ?_, fun region decl located _ => ?_, fun region decl located _ _ => ?_, nonnull, by decide, ?_,
    by decide⟩⟩
  · fin_cases region <;> decide
  · rintro address ⟨region, present, lower, upper⟩
    have small : address < 16 := by
      fin_cases region <;> simp_all [atNull, nullRegions]
    by_cases at0 : address = 0 <;> simp [atNull, at0, small]
  · fin_cases region <;> rfl
  · fin_cases region <;> simp [loadNull, Program.regions] at located
    subst located
    decide
  · fin_cases region <;> simp [loadNull, Program.regions] at located
    subst located
    decide
  · intro register ty typed
    have typing : entryTyping loadNull = fun register => if register = 1 then some (.pointer 0) else none := by
      funext register
      fin_cases register <;> rfl
    rw [typing] at typed
    by_cases one : register = 1
    · subst one
      simp only [↓reduceIte, Option.some.injEq] at typed
      subst typed
      simp [Ty.Holds, atNull, nullRegions]
    · simp [one] at typed

/-- **The null byte is unobserved only when no region is at the null address.** With region 0 at
address 0, the program is admitted, every condition of a valid entry but `Nonnull` holds, and the word
the program loads and returns depends on the byte at address 0: the conclusion of `null_unobserved`
fails. -/
theorem null_needs_nonnull :
    admitProgram loadNull = true ∧ (Entry loadNull (atNull 0) ↔ Nonnull (atNull 0).regions) ∧
      ¬ Nonnull (atNull 0).regions ∧
      outcome (execute (atNull 0) loadNull.body) = some (.completed, 0x0706050403020100) ∧
      outcome (execute {atNull 0 with memory := Function.update (atNull 0).memory 0 (some 1)} loadNull.body) =
        some (.completed, 0x0706050403020101) ∧
      (execute {atNull 0 with memory := Function.update (atNull 0).memory 0 (some 1)} loadNull.body).map restrict ≠
        (execute (atNull 0) loadNull.body).map restrict := by
  have zero : outcome (execute (atNull 0) loadNull.body) = some (.completed, 0x0706050403020100) := by
    decide +kernel
  have one : outcome (execute {atNull 0 with memory := Function.update (atNull 0).memory 0 (some 1)}
      loadNull.body) = some (.completed, 0x0706050403020101) := by
    decide +kernel
  refine ⟨by decide, atNull_entry_iff, by decide, zero, one, fun same => ?_⟩
  have outcomes := congrArg outcome same
  rw [outcome_map, outcome_map, zero, one] at outcomes
  simp at outcomes

end Controls

end Mettapedia.Machines.TIsa.EntryValidity
