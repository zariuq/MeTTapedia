module

public import Mettapedia.Machines.TIsa.CheckedRealizations
public import Mettapedia.Machines.TIsa.AddressWindow
public import Mettapedia.Machines.TIsa.X86PlacedWordLoad
public import Mettapedia.Machines.TIsa.X86BoundedLoad
public import Mettapedia.Machines.TIsa.EntryValidity
public import Mettapedia.Machines.TIsa.X86PlacedAddress
public import Mettapedia.Machines.TIsa.PointerOffsets

/-!
# Realization under facts: one native instruction for LOAD, STORE and ADDR

A t-ISA LOAD or STORE checks its access against its region's capability, and an ADDR checks the
address it forms; their meanings are total over alignment. A native realization must refine those
meanings, and static **facts** decide how much of the checks it must perform.

**Facts.** Two facts license one native access (`Facts`):

* a **room fact** (`AddressWindow`): the pointer register's value lies in the region with `room`
  bytes of it from there, and the displacement is inside the room; under it the access check cannot
  refuse, so a LOAD is the read of the word at its effective address (`load_meaning`) and a STORE in a
  writable region is the write of its value's bytes there (`store_meaning`);
* an **alignment fact**: the effective address is a multiple of eight; under it the native access
  cannot raise a misalignment fault.

For ADDR the fact is that the formed address lies in the region (`AddressFacts`); under it ADDR
writes the address it forms (`address_meaning`).

**Facts from the declarations and a valid entry** (`facts_of_offset`). The program declares each
region's mode, minimum length and alignment, and a valid entry (`EntryValidity.Entry`) meets them:
every declared region at least its minimum length, its base a multiple of its alignment. For an access
through a register holding its region's base plus a known offset, the facts follow from the entry and
a check of the program's text (`staticAccessAt`: the displacement nonnegative, the offset plus the
displacement a multiple of eight whose eight bytes lie within the declared minimum, and the declared
alignment a multiple of eight). The offset is known for every pointer formed from a region's base by
the frame load of its descriptor (`frame_pointer`), ADDRs without index and copying moves: the offset
analysis `PointerOffsets.OffsetFacts.through` computes it, and `facts_after` gives the facts after any
statement that forms the pointer. The frame-relative LOAD and STORE (offset 0, `facts_of_entry`) are
then one native instruction with no fact hypotheses: `rv64_frame_load`, `rv64_frame_store`,
`x86_frame_load` and `x86_frame_store`, the x86 ones keeping x86's own placement fact
(`Canonical`); so is a LOAD through an ADDR-formed pointer (`rv64_offset_load`). Admission's pointer
typing alone gives no room: it places a pointer anywhere from its region's base to one past its end.
An indexed ADDR's result has no static offset; its accesses keep the dynamic check or the room facts
of `AddressWindow`.

**Realizations per target.**

* **RV64I**: one LD (`rv64_load`), one SD (`rv64_store`), one ADDI for ADDR without index
  (`rv64_address`), and SLLI then ADD for an indexed ADDR (`rv64_indexed_address`). LD's immediate has
  twelve bits; at any 32-bit displacement `LUI; ADDIW; ADD; LD` realizes the LOAD (`rv64_far_load`) and
  `LUI; ADDIW; ADD; SD` the STORE (`rv64_far_store`):
  LUI then ADDIW materialize every 32-bit displacement sign-extended (`materializes`). The RV64I
  machine here extends the decoded hart of `RV64CheckedArithmetic` with the bytes it addresses and
  decoded LD, SD, ADDI, SLLI, LUI and ADDIW (`RV64.step`); ADDI, SLLI, LUI and ADDIW are the pinned
  riscv-lean definitions, and LD and SD are stated here from the unprivileged ISA: the base ISA leaves
  a misaligned access to the execution environment, which may trap or emulate it, and this machine
  gives it no successor.
* **x86-64**, on the Sail-derived model: one MOV load (`x86_load`), one MOV store (`x86_store`), and
  one LEA for ADDR in each shape: without index (`x86_address`: the pointer as a scale-one index plus a
  32-bit displacement), with an index and no displacement (`x86_indexed_address`), and with an index
  and a displacement (`x86_displaced_address`: base, scaled index and 32-bit displacement). x86-64 adds one placement
  fact, the region in the lower canonical half (`Canonical`). Under the facts the access is an aligned
  canonical cell (`Facts.cell`), and one MOV at a placed point, from the base register holding the
  pointer's value, reads the word the native bytes hold there into its destination register
  (`X86PlacedWordLoad.loads`), or writes its source register's word there and changes nothing else but
  the program counter (`X86PlacedMemory.stores`). LEA checks nothing, so ADDR's facts are what make it
  agree with ADDR.

Without the facts the checked realization is needed: on x86-64 the bounded load runs eight or ten
instructions (`checked_load_count`), against one.

**Controls.** An aligned LD reads its word, and the same LD misaligned has no successor although the
t-ISA LOAD at that address still reads its word (the meaning is total; alignment only licenses the
native load). The x86 cell the facts give is computed, and above the canonical half no cell exists. At
a declared region of sixteen bytes aligned to eight, the static check admits displacement 8 and
refuses 16 and 4; the frame-relative LOAD and STORE at 8 are one LD and one SD with no fact
hypotheses; at 16 the run refuses. A pointer formed by ADDR 8 from the base is placed at offset 8, and
the LOAD through it at displacement 0 is one LD; at displacement 8 the check and the run refuse. ADDR
forms 72 as one ADDI does, and an indexed ADDR forms 72 as SLLI then ADD do; ADDR refuses to form 88
past the region's end while LEA forms it. No twelve-bit immediate reaches displacement 5000, and the
four-instruction LOAD and STORE there read and write its word. A displacement beyond the room is refused by the access
check (`AddressWindow.Controls.access_beyond_room_fails`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.AccessRealizations

open SourceSyntax WordExecution AddressWindow

/-! ## The facts and the meaning -/

/-- The effective address of an access through a register at a nonnegative displacement. -/
def effective (state : State) (pointer : Reg) (displacement : BitVec 32) : ℕ :=
  (state.registers pointer).toNat + displacement.toInt.toNat

/-- **The facts of a qword access through a register**: the region live and representable, the
pointer's value with `room` bytes of the region from it, the displacement inside the room, and the
effective address a multiple of eight. -/
structure Facts (state : State) (region : Region) (pointer : Reg) (displacement : BitVec 32) (room : ℕ) :
    Prop where
  live : (state.regions region).mode ≠ .absent
  fits : (state.regions region).base.toNat + (state.regions region).length.toNat < 2 ^ 64
  roomy : HasRoom (granted (state.regions region)) (state.registers pointer).toNat room
  nonnegative : 0 ≤ displacement.toInt
  within : displacement.toInt + 8 ≤ room
  aligned : effective state pointer displacement % 8 = 0

/-- **Under its facts a qword LOAD is the read of the word at its effective address**: the access
check cannot refuse it. -/
theorem load_meaning {state : State} {region : Region} {pointer : Reg} {displacement : BitVec 32}
    {room : ℕ} (facts : Facts state region pointer displacement room) (destination : Reg) {word : Word}
    (read : state.word (effective state pointer displacement) = some word) :
    instruction state (.load .u64 .word64 region destination pointer displacement) =
      .ok (state.write destination word) :=
  load_within_room state region destination pointer room displacement word facts.live facts.fits facts.roomy
    facts.nonnegative facts.within read

/-- The effective address lies below `2^64`. -/
theorem effective_small {state : State} {region : Region} {pointer : Reg} {displacement : BitVec 32}
    {room : ℕ} (facts : Facts state region pointer displacement room) :
    effective state pointer displacement + 8 ≤ 2 ^ 64 := by
  have roomy := facts.roomy
  have fits := facts.fits
  have within := facts.within
  have nonnegative := facts.nonnegative
  simp only [HasRoom, granted, ByteRange.stop] at roomy
  unfold effective
  omega

/-- A nonnegative displacement sign-extends to its own value. -/
theorem signExtend_toNat {displacement : BitVec 32} (nonnegative : 0 ≤ displacement.toInt) :
    (displacement.signExtend 64).toNat = displacement.toInt.toNat := by
  have msb : displacement.msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]
    rw [BitVec.toInt_eq_toNat_cond] at nonnegative
    split at nonnegative <;> omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false msb, BitVec.toNat_setWidth,
    BitVec.toInt_eq_toNat_of_msb msb]
  have := displacement.isLt
  simp
  omega

/-! ## RV64I with memory -/

namespace RV64

open RV64Checked (Hart XReg)

/-- A hart and the bytes it addresses, little-endian. -/
structure Machine where
  hart : Hart
  memory : ByteMemory

/-- RV64I's LD, decoded: `rd ← mem64[rs1 + sext(offset)]`. -/
structure Load where
  rd : XReg
  rs1 : XReg
  offset : BitVec 12
  deriving DecidableEq

/-- RV64I's SD, decoded: `mem64[rs1 + sext(offset)] ← rs2`. -/
structure Store where
  rs1 : XReg
  rs2 : XReg
  offset : BitVec 12
  deriving DecidableEq

/-- The instructions of the RV64I blocks: those of the checked sequences, LD and SD, the address
arithmetic ADDI (`rd ← rs1 + sext(immediate)`) and SLLI (`rd ← rs1 << shamt`), and the constant
materialization LUI (`rd ← sext(immediate · 2^12)`) and ADDIW (`rd ← sext(low 32 bits of
rs1 + sext(immediate))`). -/
inductive Instruction where
  | core (instruction : RV64Checked.Instruction)
  | ld (load : Load)
  | sd (store : Store)
  | addi (rd rs1 : XReg) (immediate : BitVec 12)
  | slli (rd rs1 : XReg) (shamt : BitVec 6)
  | lui (rd : XReg) (immediate : BitVec 20)
  | addiw (rd rs1 : XReg) (immediate : BitVec 12)

/-- The effective address of LD. -/
def Load.address (load : Load) (hart : Hart) : Word := hart.read load.rs1 + load.offset.signExtend 64

/-- The effective address of SD. -/
def Store.address (store : Store) (hart : Hart) : Word := hart.read store.rs1 + store.offset.signExtend 64

/-- **One instruction.** A core instruction steps the hart. LD reads the eight little-endian bytes at
an effective address that is a multiple of eight into `rd`, and SD writes the eight little-endian
bytes of `rs2` there; both continue at the next instruction. A misaligned LD or SD, which the base
ISA leaves to the execution environment, and an LD of a byte that is not memory have no successor.
ADDI, SLLI, LUI and ADDIW are the pinned riscv-lean definitions. -/
def step (machine : Machine) : Instruction → Option Machine
  | .core instruction => some {machine with hart := RV64Checked.step machine.hart instruction}
  | .ld load =>
      if (load.address machine.hart).toNat % 8 = 0 then
        (readNumber machine.memory (load.address machine.hart).toNat 8).map fun word =>
          {machine with hart := (machine.hart.write load.rd word).next}
      else none
  | .sd store =>
      if (store.address machine.hart).toNat % 8 = 0 then
        some ⟨machine.hart.next, writeBytes machine.memory (store.address machine.hart).toNat
          (unpackBytes 8 (machine.hart.read store.rs2))⟩
      else none
  | .addi rd rs1 immediate =>
      some {machine with hart := (machine.hart.write rd (Pinned.RV64.addi immediate (machine.hart.read rs1))).next}
  | .slli rd rs1 shamt =>
      some {machine with hart := (machine.hart.write rd (Pinned.RV64.slli shamt (machine.hart.read rs1))).next}
  | .lui rd immediate =>
      some {machine with hart := (machine.hart.write rd (Pinned.RV64.lui immediate)).next}
  | .addiw rd rs1 immediate =>
      some {machine with hart := (machine.hart.write rd (Pinned.RV64.addiw immediate (machine.hart.read rs1))).next}

/-- Decoded instructions by address. -/
abbrev Program := Word → Option Instruction

/-- Run `count` instructions, each fetched at the program counter. -/
def run (program : Program) : ℕ → Machine → Option Machine
  | 0, machine => some machine
  | count + 1, machine =>
      (program machine.hart.pc).bind fun instruction => (step machine instruction).bind (run program count)

/-- The RV64I target with memory. -/
def target (program : Program) : CheckedRealizations.Target := ⟨Machine, run program⟩

/-- A register written, then the next instruction: the register reads the written word. -/
theorem read_written {hart : Hart} {rd : XReg} (nonzero : rd ≠ 0) (value : Word) :
    ((hart.write rd value).next).read rd = value := by
  simp [RV64Checked.Hart.next, RV64Checked.Hart.read, RV64Checked.Hart.write, nonzero]

end RV64

/-! ## The realization law per target -/

/-- **On RV64I one LD realizes a qword LOAD under its facts.** With the pointer register's value in
`rs1`, the displacement as LD's immediate and the t-ISA bytes as the hart's memory, the LOAD writes
the word at its effective address, and the LD placed at the program counter writes the same word
into `rd` and continues at the next instruction, with the memory kept. -/
theorem rv64_load {state : State} {region : Region} {destination pointer : Reg} {displacement : BitVec 32}
    {room : ℕ} (facts : Facts state region pointer displacement room) {word : Word}
    (read : state.word (effective state pointer displacement) = some word)
    (program : RV64.Program) (machine : RV64.Machine) (load : RV64.Load)
    (placed : program machine.hart.pc = some (.ld load))
    (base : machine.hart.read load.rs1 = state.registers pointer)
    (immediate : load.offset.signExtend 64 = displacement.signExtend 64)
    (memory : machine.memory = state.memory) (nonzero : load.rd ≠ 0) :
    instruction state (.load .u64 .word64 region destination pointer displacement) =
        .ok (state.write destination word) ∧
      ∃ after, RV64.run program 1 machine = some after ∧ after.hart.read load.rd = word ∧
        after.hart.pc = machine.hart.pc + 4 ∧ after.memory = machine.memory := by
  refine ⟨load_meaning facts destination read, ?_⟩
  have small := effective_small facts
  have address : (load.address machine.hart).toNat = effective state pointer displacement := by
    unfold RV64.Load.address
    rw [base, immediate, BitVec.toNat_add, signExtend_toNat facts.nonnegative]
    unfold effective at small ⊢
    exact Nat.mod_eq_of_lt (by omega)
  have aligned : (load.address machine.hart).toNat % 8 = 0 := by
    rw [address]
    exact facts.aligned
  have bytes : readNumber machine.memory (load.address machine.hart).toNat 8 = some word := by
    rw [address, memory]
    exact read
  refine ⟨⟨(machine.hart.write load.rd word).next, machine.memory⟩, ?_, ?_, ?_, rfl⟩
  · simp only [RV64.run, placed, Option.bind_some, RV64.step, aligned, ↓reduceIte, bytes, Option.map_some]
  · simp [RV64Checked.Hart.next, RV64Checked.Hart.read, RV64Checked.Hart.write, nonzero]
  · simp [RV64Checked.Hart.next, RV64Checked.Hart.write, nonzero]

/-- **Under its facts, in a writable region, a qword STORE writes the eight bytes of its value at its
effective address**: the access check cannot refuse it. -/
theorem store_meaning {state : State} {region : Region} {pointer : Reg} {displacement : BitVec 32}
    {room : ℕ} (facts : Facts state region pointer displacement room)
    (writable : (state.regions region).mode = .readWrite) (value : Reg) :
    instruction state (.store .word64 region pointer displacement value) =
      .ok (state.store (effective state pointer displacement) (state.registers value)) :=
  store_within_room state region pointer value room displacement writable facts.fits facts.roomy
    facts.nonnegative facts.within

/-- **On RV64I one SD realizes a qword STORE under its facts.** With the pointer register's value in
`rs1`, the stored register's value in `rs2`, the displacement as SD's immediate and the t-ISA bytes as
the hart's memory, the STORE writes the eight bytes of its value at its effective address, and the SD
placed at the program counter writes the same bytes, keeps every register and continues at the next
instruction. -/
theorem rv64_store {state : State} {region : Region} {pointer value : Reg} {displacement : BitVec 32}
    {room : ℕ} (facts : Facts state region pointer displacement room)
    (writable : (state.regions region).mode = .readWrite)
    (program : RV64.Program) (machine : RV64.Machine) (store : RV64.Store)
    (placed : program machine.hart.pc = some (.sd store))
    (base : machine.hart.read store.rs1 = state.registers pointer)
    (source : machine.hart.read store.rs2 = state.registers value)
    (immediate : store.offset.signExtend 64 = displacement.signExtend 64)
    (memory : machine.memory = state.memory) :
    instruction state (.store .word64 region pointer displacement value) =
        .ok (state.store (effective state pointer displacement) (state.registers value)) ∧
      ∃ after, RV64.run program 1 machine = some after ∧
        after.memory = (state.store (effective state pointer displacement) (state.registers value)).memory ∧
        after.hart.x = machine.hart.x ∧ after.hart.pc = machine.hart.pc + 4 := by
  refine ⟨store_meaning facts writable value, ?_⟩
  have small := effective_small facts
  have address : (store.address machine.hart).toNat = effective state pointer displacement := by
    unfold RV64.Store.address
    rw [base, immediate, BitVec.toNat_add, signExtend_toNat facts.nonnegative]
    unfold effective at small ⊢
    exact Nat.mod_eq_of_lt (by omega)
  have aligned : (store.address machine.hart).toNat % 8 = 0 := by
    rw [address]
    exact facts.aligned
  refine ⟨⟨machine.hart.next, writeBytes machine.memory (store.address machine.hart).toNat
    (unpackBytes 8 (machine.hart.read store.rs2))⟩, ?_, ?_, rfl, rfl⟩
  · simp only [RV64.run, placed, Option.bind_some, RV64.step, aligned, ↓reduceIte]
  · rw [address, source, memory]
    rfl

/-! ## Displacements beyond twelve bits -/

/-- The twenty bits LUI loads for a displacement: the displacement plus half of `2^12`, without its
low twelve bits, so that the sign-extended low twelve bits complete it. -/
def upperPart (displacement : BitVec 32) : BitVec 20 := .ofNat 20 ((displacement.toNat + 2048) / 4096)

/-- The low twelve bits of a displacement, ADDIW's immediate. -/
def lowerPart (displacement : BitVec 32) : BitVec 12 := .ofNat 12 displacement.toNat

/-- **LUI then ADDIW materialize every 32-bit displacement, sign-extended to 64 bits.** -/
theorem materializes (displacement : BitVec 32) :
    Pinned.RV64.addiw (lowerPart displacement) (Pinned.RV64.lui (upperPart displacement)) =
      displacement.signExtend 64 := by
  unfold Pinned.RV64.addiw
  congr 1
  apply BitVec.eq_of_toNat_eq
  have small := displacement.isLt
  have upperValue : ((upperPart displacement) ++ (0x0 : BitVec 12)).toNat =
      (displacement.toNat + 2048) / 4096 % 2 ^ 20 * 4096 := by
    rw [BitVec.toNat_append, upperPart, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    simp
  unfold Pinned.RV64.lui lowerPart
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_signExtend, BitVec.toNat_setWidth, upperValue]
  by_cases lowMsb : (BitVec.ofNat 12 displacement.toNat).msb = true
  · have high : 2048 ≤ displacement.toNat % 4096 := by
      have := (BitVec.msb_eq_true_iff_two_mul_ge (x := BitVec.ofNat 12 displacement.toNat)).mp lowMsb
      rw [BitVec.toNat_ofNat] at this
      omega
    rw [ite_eq_left lowMsb]
    split <;> omega
  · have low : displacement.toNat % 4096 < 2048 := by
      have := (BitVec.msb_eq_false_iff_two_mul_lt (x := BitVec.ofNat 12 displacement.toNat)).mp
        (by simpa using lowMsb)
      rw [BitVec.toNat_ofNat] at this
      omega
    rw [ite_eq_right lowMsb]
    split <;> omega

/-- **On RV64I four instructions realize a qword LOAD at any displacement under its facts.** LD's
immediate has twelve bits; a t-ISA displacement has 32. With the pointer register's value in `rp`, a
scratch register `t` apart from `rp` and `x0`: `LUI t, hi; ADDIW t, t, lo; ADD t, t, rp; LD rd, 0(t)`
materializes the displacement, adds the pointer, and reads the word the LOAD reads into `rd`,
continuing four instructions on with the memory kept. -/
theorem rv64_far_load {state : State} {region : Region} {destination pointer : Reg} {displacement : BitVec 32}
    {room : ℕ} (facts : Facts state region pointer displacement room) {word : Word}
    (read : state.word (effective state pointer displacement) = some word)
    (program : RV64.Program) (machine : RV64.Machine) (rd rp t : RV64Checked.XReg)
    (upper : program machine.hart.pc = some (.lui t (upperPart displacement)))
    (lower : program (machine.hart.pc + 4) = some (.addiw t t (lowerPart displacement)))
    (sum : program (machine.hart.pc + 8) = some (.core (.add t t rp)))
    (load : program (machine.hart.pc + 12) = some (.ld ⟨rd, t, 0⟩))
    (base : machine.hart.read rp = state.registers pointer)
    (memory : machine.memory = state.memory) (scratch : t ≠ 0) (apart : t ≠ rp) (nonzero : rd ≠ 0) :
    instruction state (.load .u64 .word64 region destination pointer displacement) =
        .ok (state.write destination word) ∧
      ∃ after, RV64.run program 4 machine = some after ∧ after.hart.read rd = word ∧
        after.hart.pc = machine.hart.pc + 16 ∧ after.memory = machine.memory := by
  refine ⟨load_meaning facts destination read, ?_⟩
  have small := effective_small facts
  let first := (machine.hart.write t (Pinned.RV64.lui (upperPart displacement))).next
  let second := (first.write t (Pinned.RV64.addiw (lowerPart displacement) (first.read t))).next
  let third := (second.write t (Pinned.RV64.add (second.read rp) (second.read t))).next
  have firstT : first.read t = Pinned.RV64.lui (upperPart displacement) := RV64.read_written scratch _
  have secondT : second.read t = displacement.signExtend 64 := by
    rw [RV64.read_written scratch, firstT, materializes]
  have secondP : second.read rp = machine.hart.read rp := by
    simp [second, first, RV64Checked.Hart.next, RV64Checked.Hart.read, RV64Checked.Hart.write, scratch,
      Function.update_of_ne (Ne.symm apart)]
  have thirdT : third.read t = state.registers pointer + displacement.signExtend 64 := by
    rw [RV64.read_written scratch, secondP, secondT, base]
    unfold Pinned.RV64.add
    exact BitVec.add_comm _ _
  have pcs : first.pc = machine.hart.pc + 4 ∧ second.pc = machine.hart.pc + 8 ∧ third.pc = machine.hart.pc + 12 := by
    simp only [third, second, first, RV64Checked.Hart.next, RV64Checked.Hart.write, scratch, ↓reduceIte,
      BitVec.add_assoc]
    exact ⟨trivial, rfl, rfl⟩
  have address : (RV64.Load.address ⟨rd, t, 0⟩ third).toNat = effective state pointer displacement := by
    unfold RV64.Load.address
    change (third.read t + 0#64).toNat = _
    rw [BitVec.add_zero, thirdT, BitVec.toNat_add, signExtend_toNat facts.nonnegative]
    unfold effective at small ⊢
    exact Nat.mod_eq_of_lt (by omega)
  have aligned : (RV64.Load.address ⟨rd, t, 0⟩ third).toNat % 8 = 0 := by
    rw [address]
    exact facts.aligned
  have bytes : readNumber machine.memory (RV64.Load.address ⟨rd, t, 0⟩ third).toNat 8 = some word := by
    rw [address, memory]
    exact read
  refine ⟨⟨(third.write rd word).next, machine.memory⟩, ?_, RV64.read_written nonzero word, ?_, rfl⟩
  · simp only [RV64.run, upper, Option.bind_some, RV64.step]
    change (program first.pc).bind _ = _
    rw [pcs.1, lower]
    simp only [Option.bind_some]
    change (program second.pc).bind _ = _
    rw [pcs.2.1, sum]
    simp only [Option.bind_some]
    change (program third.pc).bind (fun instruction =>
      (RV64.step ⟨third, machine.memory⟩ instruction).bind (RV64.run program 0)) = _
    rw [pcs.2.2, load]
    simp only [Option.bind_some, RV64.step, aligned, ↓reduceIte, bytes, Option.map_some]
    rfl
  · simp only [RV64Checked.Hart.next, RV64Checked.Hart.write, nonzero, ↓reduceIte]
    rw [pcs.2.2, BitVec.add_assoc]
    rfl

/-- **On RV64I four instructions realize a qword STORE at any displacement under its facts**, in a
writable region. With the pointer register's value in `rp`, the stored register's value in `rs`, a
scratch register `t` apart from `rp`, `rs` and `x0`: `LUI t, hi; ADDIW t, t, lo; ADD t, t, rp;
SD rs, 0(t)` writes the eight bytes the STORE writes, changes no register but `t`, and continues four
instructions on. -/
theorem rv64_far_store {state : State} {region : Region} {pointer value : Reg} {displacement : BitVec 32}
    {room : ℕ} (facts : Facts state region pointer displacement room)
    (writable : (state.regions region).mode = .readWrite)
    (program : RV64.Program) (machine : RV64.Machine) (rp rs t : RV64Checked.XReg)
    (upper : program machine.hart.pc = some (.lui t (upperPart displacement)))
    (lower : program (machine.hart.pc + 4) = some (.addiw t t (lowerPart displacement)))
    (sum : program (machine.hart.pc + 8) = some (.core (.add t t rp)))
    (store : program (machine.hart.pc + 12) = some (.sd ⟨t, rs, 0⟩))
    (base : machine.hart.read rp = state.registers pointer)
    (source : machine.hart.read rs = state.registers value)
    (memory : machine.memory = state.memory) (scratch : t ≠ 0) (apart : t ≠ rp) (sourceApart : t ≠ rs) :
    instruction state (.store .word64 region pointer displacement value) =
        .ok (state.store (effective state pointer displacement) (state.registers value)) ∧
      ∃ after, RV64.run program 4 machine = some after ∧
        after.memory = (state.store (effective state pointer displacement) (state.registers value)).memory ∧
        (∀ register, register ≠ t → after.hart.read register = machine.hart.read register) ∧
        after.hart.pc = machine.hart.pc + 16 := by
  refine ⟨store_meaning facts writable value, ?_⟩
  have small := effective_small facts
  let first := (machine.hart.write t (Pinned.RV64.lui (upperPart displacement))).next
  let second := (first.write t (Pinned.RV64.addiw (lowerPart displacement) (first.read t))).next
  let third := (second.write t (Pinned.RV64.add (second.read rp) (second.read t))).next
  have kept : ∀ register, register ≠ t → third.read register = machine.hart.read register := by
    intro register other
    simp [third, second, first, RV64Checked.Hart.next, RV64Checked.Hart.read, RV64Checked.Hart.write, scratch,
      Function.update_of_ne other]
  have firstT : first.read t = Pinned.RV64.lui (upperPart displacement) := RV64.read_written scratch _
  have secondT : second.read t = displacement.signExtend 64 := by
    rw [RV64.read_written scratch, firstT, materializes]
  have secondP : second.read rp = machine.hart.read rp := by
    simp [second, first, RV64Checked.Hart.next, RV64Checked.Hart.read, RV64Checked.Hart.write, scratch,
      Function.update_of_ne (Ne.symm apart)]
  have thirdT : third.read t = state.registers pointer + displacement.signExtend 64 := by
    rw [RV64.read_written scratch, secondP, secondT, base]
    unfold Pinned.RV64.add
    exact BitVec.add_comm _ _
  have pcs : first.pc = machine.hart.pc + 4 ∧ second.pc = machine.hart.pc + 8 ∧ third.pc = machine.hart.pc + 12 := by
    simp only [third, second, first, RV64Checked.Hart.next, RV64Checked.Hart.write, scratch, ↓reduceIte,
      BitVec.add_assoc]
    exact ⟨trivial, rfl, rfl⟩
  have address : (RV64.Store.address ⟨t, rs, 0⟩ third).toNat = effective state pointer displacement := by
    unfold RV64.Store.address
    change (third.read t + 0#64).toNat = _
    rw [BitVec.add_zero, thirdT, BitVec.toNat_add, signExtend_toNat facts.nonnegative]
    unfold effective at small ⊢
    exact Nat.mod_eq_of_lt (by omega)
  have aligned : (RV64.Store.address ⟨t, rs, 0⟩ third).toNat % 8 = 0 := by
    rw [address]
    exact facts.aligned
  refine ⟨⟨third.next, writeBytes machine.memory (RV64.Store.address ⟨t, rs, 0⟩ third).toNat
    (unpackBytes 8 (third.read rs))⟩, ?_, ?_, ?_, ?_⟩
  · simp only [RV64.run, upper, Option.bind_some, RV64.step]
    change (program first.pc).bind _ = _
    rw [pcs.1, lower]
    simp only [Option.bind_some]
    change (program second.pc).bind _ = _
    rw [pcs.2.1, sum]
    simp only [Option.bind_some]
    change (program third.pc).bind (fun instruction =>
      (RV64.step ⟨third, machine.memory⟩ instruction).bind (RV64.run program 0)) = _
    rw [pcs.2.2, store]
    simp only [Option.bind_some, RV64.step, aligned, ↓reduceIte]
    rfl
  · rw [address, kept rs (Ne.symm sourceApart), source, memory]
    rfl
  · intro register other
    simp only [RV64Checked.Hart.next, RV64Checked.Hart.read]
    exact kept register other
  · simp only [RV64Checked.Hart.next]
    rw [pcs.2.2, BitVec.add_assoc]
    rfl

/-! ## ADDR under facts -/

/-- The index an ADDR reads: the index register's value, or zero without one. -/
def indexValue (state : State) (index : Option Reg) : ℕ :=
  (index.map fun register => (state.registers register).toNat).getD 0

/-- **The address an ADDR forms**: the pointer, plus the index scaled, plus the displacement. -/
def formed (state : State) (pointer : Reg) (index : Option Reg) (scale : Fin 4) (displacement : BitVec 32) : ℕ :=
  (state.registers pointer).toNat + indexValue state index * 2 ^ scale.val + displacement.toInt.toNat

/-- **The facts of an ADDR**: the region live and representable, the pointer in the region, the
displacement nonnegative, and the formed address inside the region. -/
structure AddressFacts (state : State) (region : Region) (pointer : Reg) (index : Option Reg) (scale : Fin 4)
    (displacement : BitVec 32) : Prop where
  live : (state.regions region).mode ≠ .absent
  fits : (state.regions region).base.toNat + (state.regions region).length.toNat < 2 ^ 64
  lower : (state.regions region).base.toNat ≤ (state.registers pointer).toNat
  nonnegative : 0 ≤ displacement.toInt
  upper : formed state pointer index scale displacement ≤
    (state.regions region).base.toNat + (state.regions region).length.toNat

/-- **Under its facts an ADDR writes the address it forms**: neither of its checks can refuse it. -/
theorem address_meaning {state : State} {region : Region} {pointer : Reg} {index : Option Reg} {scale : Fin 4}
    {displacement : BitVec 32} (facts : AddressFacts state region pointer index scale displacement)
    (destination : Reg) :
    instruction state (.address region destination pointer index scale displacement) =
      .ok (state.write destination (.ofNat 64 (formed state pointer index scale displacement))) := by
  apply address_instruction_some facts.live
  have upper := facts.upper
  have lower := facts.lower
  have fits := facts.fits
  have nonnegative := facts.nonnegative
  have small : displacement.toInt < 2 ^ 31 := by
    have := BitVec.toInt_lt (x := displacement)
    simpa using this
  have valid : (granted (state.regions region)).valid64 = true := by
    change decide (_ ∧ _) = true
    exact decide_eq_true ⟨(state.regions region).base.isLt, by
      simp only [granted, ByteRange.stop]
      omega⟩
  have scaled := Nat.mul_le_mul_left (indexValue state index) (Nat.one_le_two_pow (n := scale.val))
  unfold formed at upper ⊢
  change MemoryInstructions.address? (granted (state.regions region)) (state.registers pointer).toNat
    (indexValue state index) scale.val displacement.toInt = some _
  apply (MemoryInstructions.address?_iff _ _ _ _ _ _).mpr
  refine ⟨(state.registers pointer).toNat + indexValue state index * 2 ^ scale.val, ?_, ?_⟩
  · apply (checkedAddress?_iff _ _ _ _ _ _).mpr
    have scale3 := scale.isLt
    refine ⟨⟨valid, ?_⟩, ?_⟩
    · simp only [granted, ByteRange.stop, addressTarget, addressSum]
      omega
    · simp only [addressTarget, addressSum]
      omega
  · apply (checkedAddress?_iff _ _ _ _ _ _).mpr
    refine ⟨⟨valid, ?_⟩, ?_⟩
    · simp only [granted, ByteRange.stop, addressTarget, addressSum, pow_zero, mul_one]
      omega
    · simp only [addressTarget, addressSum, zero_mul, add_zero]
      omega

/-- **On RV64I one ADDI realizes an ADDR without index under its facts.** With the pointer register's
value in `rs1` and the displacement as ADDI's immediate, the ADDR writes the address it forms, and the
ADDI placed at the program counter writes the same word into `rd` and continues at the next
instruction, with the memory kept. -/
theorem rv64_address {state : State} {region : Region} {pointer : Reg} {displacement : BitVec 32}
    (facts : AddressFacts state region pointer none 0 displacement) (destination : Reg)
    (program : RV64.Program) (machine : RV64.Machine) (rd rs1 : RV64Checked.XReg) (immediate : BitVec 12)
    (placed : program machine.hart.pc = some (.addi rd rs1 immediate))
    (base : machine.hart.read rs1 = state.registers pointer)
    (fitsImmediate : immediate.signExtend 64 = displacement.signExtend 64) (nonzero : rd ≠ 0) :
    instruction state (.address region destination pointer none 0 displacement) =
        .ok (state.write destination (.ofNat 64 (formed state pointer none 0 displacement))) ∧
      ∃ after, RV64.run program 1 machine = some after ∧
        after.hart.read rd = .ofNat 64 (formed state pointer none 0 displacement) ∧
        after.hart.pc = machine.hart.pc + 4 ∧ after.memory = machine.memory := by
  refine ⟨address_meaning facts destination, ?_⟩
  have upper := facts.upper
  have fits := facts.fits
  have word : Pinned.RV64.addi immediate (machine.hart.read rs1) =
      .ofNat 64 (formed state pointer none 0 displacement) := by
    apply BitVec.eq_of_toNat_eq
    unfold Pinned.RV64.addi
    simp only [BitVec.add_eq]
    rw [base, fitsImmediate, BitVec.toNat_add, signExtend_toNat facts.nonnegative, BitVec.toNat_ofNat]
    unfold formed indexValue at upper ⊢
    simp only [Option.map_none, Option.getD_none, zero_mul, add_zero] at upper ⊢
  refine ⟨{machine with hart := (machine.hart.write rd (Pinned.RV64.addi immediate (machine.hart.read rs1))).next},
    ?_, ?_, ?_, rfl⟩
  · simp only [RV64.run, placed, Option.bind_some, RV64.step]
  · exact (RV64.read_written nonzero _).trans word
  · simp [RV64Checked.Hart.next, RV64Checked.Hart.write, nonzero]

/-- **On RV64I SLLI then ADD realize an indexed ADDR without displacement under its facts.** With the
pointer register's value in `rp` and the index register's in `ri`, a scratch register `t` apart from
`rp` and `x0`: `SLLI t, ri, scale; ADD rd, rp, t` writes the address the ADDR forms into `rd` and
continues two instructions on, with the memory kept. -/
theorem rv64_indexed_address {state : State} {region : Region} {pointer index : Reg} {scale : Fin 4}
    (facts : AddressFacts state region pointer (some index) scale 0) (destination : Reg)
    (program : RV64.Program) (machine : RV64.Machine) (rd rp ri t : RV64Checked.XReg)
    (shift : program machine.hart.pc = some (.slli t ri (.ofNat 6 scale.val)))
    (sum : program (machine.hart.pc + 4) = some (.core (.add rd rp t)))
    (pointerKnown : machine.hart.read rp = state.registers pointer)
    (indexKnown : machine.hart.read ri = state.registers index)
    (scratch : t ≠ 0) (apart : t ≠ rp) (nonzero : rd ≠ 0) :
    instruction state (.address region destination pointer (some index) scale 0) =
        .ok (state.write destination (.ofNat 64 (formed state pointer (some index) scale 0))) ∧
      ∃ after, RV64.run program 2 machine = some after ∧
        after.hart.read rd = .ofNat 64 (formed state pointer (some index) scale 0) ∧
        after.hart.pc = machine.hart.pc + 8 ∧ after.memory = machine.memory := by
  refine ⟨address_meaning facts destination, ?_⟩
  have upper := facts.upper
  have fits := facts.fits
  have scale3 := scale.isLt
  unfold formed indexValue at upper
  simp only [Option.map_some, Option.getD_some, show (0 : BitVec 32).toInt = 0 from rfl, Int.toNat_zero,
    add_zero] at upper
  let shifted := (machine.hart.write t (Pinned.RV64.slli (.ofNat 6 scale.val) (machine.hart.read ri))).next
  have shiftedPc : shifted.pc = machine.hart.pc + 4 := by
    simp [shifted, RV64Checked.Hart.next, RV64Checked.Hart.write, scratch]
  have readT : shifted.read t = Pinned.RV64.slli (.ofNat 6 scale.val) (machine.hart.read ri) := by
    simp [shifted, RV64Checked.Hart.next, RV64Checked.Hart.read, RV64Checked.Hart.write, scratch]
  have readP : shifted.read rp = machine.hart.read rp := by
    simp [shifted, RV64Checked.Hart.next, RV64Checked.Hart.read, RV64Checked.Hart.write, scratch,
      Function.update_of_ne (Ne.symm apart)]
  have scaleSmall : (BitVec.ofNat 6 scale.val).toNat = scale.val := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have word : Pinned.RV64.add (shifted.read t) (shifted.read rp) =
      .ofNat 64 (formed state pointer (some index) scale 0) := by
    apply BitVec.eq_of_toNat_eq
    rw [readT, readP, pointerKnown, indexKnown]
    unfold Pinned.RV64.add Pinned.RV64.slli
    rw [BitVec.toNat_add, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, scaleSmall, Nat.shiftLeft_eq,
      BitVec.toNat_ofNat]
    unfold formed indexValue
    simp only [Option.map_some, Option.getD_some, show (0 : BitVec 32).toInt = 0 from rfl, Int.toNat_zero,
      add_zero]
    omega
  refine ⟨{machine with hart := (shifted.write rd (Pinned.RV64.add (shifted.read t) (shifted.read rp))).next}, ?_,
    ?_, ?_, rfl⟩
  · simp only [RV64.run, shift, Option.bind_some, RV64.step]
    change (program shifted.pc).bind _ = _
    rw [shiftedPc, sum]
    rfl
  · exact (RV64.read_written nonzero _).trans word
  · simp only [RV64Checked.Hart.next, RV64Checked.Hart.write, nonzero, ↓reduceIte]
    rw [shiftedPc, BitVec.add_assoc]
    rfl

section X86

open _root_.X86Registers X86RegisterRefinement X86Execution
open X86PlacedInstruction (At)
open X86PlacedScalar (Code)
open X86PlacedMemory (Encoding Cell Controls Reads)
local instance : MemoryPrimitives := X86Memory.ordinary

/-- **x86-64's placement fact**: the region lies in the lower canonical half, below `2^47`. -/
def Canonical (state : WordExecution.State) (region : Region) : Prop :=
  (state.regions region).base.toNat + (state.regions region).length.toNat ≤ 2 ^ 47

/-- The effective address of an access licensed by facts in a canonical region lies below `2^47`. -/
theorem effective_canonical {state : WordExecution.State} {region : Region} {pointer : Reg}
    {displacement : BitVec 32} {room : ℕ} (facts : Facts state region pointer displacement room)
    (canonical : Canonical state region) : effective state pointer displacement + 8 ≤ 2 ^ 47 := by
  have roomy := facts.roomy
  have within := facts.within
  have nonnegative := facts.nonnegative
  simp only [HasRoom, granted, ByteRange.stop] at roomy
  unfold Canonical at canonical
  unfold effective
  omega

/-- **Under its facts, in a canonical region, an access is an aligned x86 cell**: the 48-bit address
of the effective address, whose sign-extension is the pointer plus the sign-extended displacement. -/
def Facts.cell {state : WordExecution.State} {region : Region} {pointer : Reg} {displacement : BitVec 32}
    {room : ℕ} (facts : Facts state region pointer displacement room) (canonical : Canonical state region) :
    Cell (state.registers pointer) displacement where
  address := BitVec.ofNat 48 (effective state pointer displacement)
  effective := by
    have below := effective_canonical facts canonical
    have msb : (BitVec.ofNat 48 (effective state pointer displacement)).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.signExtend_eq_setWidth_of_msb_false msb, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      BitVec.toNat_add, signExtend_toNat facts.nonnegative]
    unfold effective at below ⊢
    rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ 48), Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
  upper := by
    have below := effective_canonical facts canonical
    have msb : (BitVec.ofNat 48 (effective state pointer displacement)).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [BitVec.toInt_eq_toNat_of_msb msb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  aligned := by
    have below := effective_canonical facts canonical
    have aligned := facts.aligned
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have mask := Nat.and_two_pow_sub_one_eq_mod (effective state pointer displacement) 3
    norm_num at mask ⊢
    omega

/-- **On x86-64 one MOV realizes a qword LOAD under its facts.** In a canonical region, at a placed
point, with the base register holding the pointer's value and the native bytes at the effective
address holding the LOAD's word, the LOAD writes that word, and the one fetched MOV from the cell the
facts give writes the same word into its destination register and continues after itself. -/
theorem x86_load (other : OtherOpcodeHandlers) (vector : VectorOpcodeHandlers)
    {state : WordExecution.State} {region : Region} {destination pointer : Reg} {displacement : BitVec 32} {room : ℕ}
    (facts : Facts state region pointer displacement room) (canonical : Canonical state region) {word : Word}
    (read : state.word (effective state pointer displacement) = some word)
    {image : NativeImage.View} {native : X86RegisterRefinement.State} {base : BitVec 48} {offset : ℕ}
    (point : At image native base offset) (controls : Controls native) (encoding : Encoding)
    (target : Fin 16) (baseKnown : lookup native encoding.base = some (state.registers pointer))
    (bytes : Reads native (BitVec.ofNat 48 (effective state pointer displacement)) word)
    (extent : offset + encoding.length ≤ image.size)
    (code : Code image offset (X86PlacedWordLoad.bytes encoding target displacement)) :
    instruction state (.load .u64 .word64 region destination pointer displacement) =
        .ok (state.write destination word) ∧
      letI : OtherOpcodeHandlers := X86FrameLoad.linkedHandlers other
      letI : VectorOpcodeHandlers := vector
      ∃ after, (X86FuelPrefix.fetches 1).run native = .ok () after ∧
        lookup after target = some word ∧ Nonempty (At image after base (offset + encoding.length)) := by
  refine ⟨load_meaning facts destination read, ?_⟩
  obtain ⟨after, ran, _, found, next⟩ := X86PlacedWordLoad.loads other vector point controls encoding target
    displacement (state.registers pointer) word (facts.cell canonical) baseKnown bytes extent code
  exact ⟨after, ran, found, next⟩

/-- **On x86-64 one MOV realizes a qword STORE under its facts.** In a canonical, writable region, at a
placed point, with the base register holding the pointer's value and the source register the stored
register's value, the STORE writes the eight bytes of its value at its effective address, and the one
fetched MOV writes the same word at the cell the facts give, changes nothing else but the program
counter and those bytes, and continues after itself. -/
theorem x86_store (other : OtherOpcodeHandlers) (vector : VectorOpcodeHandlers)
    {state : WordExecution.State} {region : Region} {pointer value : Reg} {displacement : BitVec 32} {room : ℕ}
    (facts : Facts state region pointer displacement room) (canonical : Canonical state region)
    (writable : (state.regions region).mode = .readWrite)
    {image : NativeImage.View} {native : X86RegisterRefinement.State} {base : BitVec 48} {offset : ℕ}
    (point : At image native base offset) (controls : Controls native) (encoding : Encoding)
    (source : Fin 16) (baseKnown : lookup native encoding.base = some (state.registers pointer))
    (sourceKnown : lookup native source = some (state.registers value))
    (extent : offset + encoding.length ≤ image.size)
    (code : Code image offset (encoding.bytes source displacement))
    (apart : X86PlacedMemory.CodeApart image base (X86PlacedMemory.footprint (facts.cell canonical).address)) :
    instruction state (.store .word64 region pointer displacement value) =
        .ok (state.store (effective state pointer displacement) (state.registers value)) ∧
      letI : OtherOpcodeHandlers := other
      letI : VectorOpcodeHandlers := vector
      ∃ after, (X86FuelPrefix.fetches 1).run native = .ok () after ∧
        X86StateFrame.Frame {.rip} (X86PlacedMemory.footprint (BitVec.ofNat 48 (effective state pointer displacement)))
          native after ∧
        Reads after (BitVec.ofNat 48 (effective state pointer displacement)) (state.registers value) ∧
        Nonempty (At image after base (offset + encoding.length)) := by
  refine ⟨store_meaning facts writable value, ?_⟩
  exact X86PlacedMemory.stores other vector point controls encoding source displacement (state.registers pointer)
    (state.registers value) (facts.cell canonical) baseKnown sourceKnown extent code apart

/-- **On x86-64 one LEA realizes an ADDR without index under its facts.** At a placed point, with a
low index register other than `rsp` holding the pointer's value, `lea target, [source + displacement]`
(the pointer as a scale-one index, no base, a 32-bit displacement) runs in one fetch and writes the
address the ADDR forms into its destination, changing no other register but the instruction pointer.
The ADDR's scale is immaterial without an index. -/
theorem x86_address (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {state : WordExecution.State} {region : Region} {pointer : Reg} {scale : Fin 4} {displacement : BitVec 32}
    (facts : AddressFacts state region pointer none scale displacement) (destination : Reg)
    {image : NativeImage.View} {native : X86RegisterRefinement.State} {base : BitVec 48} {offset : ℕ}
    (point : At image native base offset) (inside : offset + 8 ≤ image.size) (target : Fin 16)
    (source : X86PreparedLea.Index) (sourceKnown : lookup native source.register = some (state.registers pointer))
    (code : Code image offset (X86PlacedAddress.code target source 0 displacement)) :
    instruction state (.address region destination pointer none scale displacement) =
        .ok (state.write destination (.ofNat 64 (formed state pointer none scale displacement))) ∧
      letI : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
      letI : VectorOpcodeHandlers := vector
      ∃ after, (X86FuelPrefix.fetches 1).run native = .ok () after ∧
        RegisterFrame {key target, .rip} native after ∧
        lookup after target = some (.ofNat 64 (formed state pointer none scale displacement)) ∧
        Nonempty (At image after base (offset + 8)) := by
  refine ⟨address_meaning facts destination, ?_⟩
  have value : state.registers pointer * BitVec.ofNat 64 (2 ^ (0 : Fin 4).val) + displacement.signExtend 64 =
      .ofNat 64 (formed state pointer none scale displacement) := by
    have upper := facts.upper
    have fits := facts.fits
    unfold formed indexValue at upper ⊢
    simp only [Option.map_none, Option.getD_none, zero_mul, add_zero] at upper ⊢
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_mul, signExtend_toNat facts.nonnegative, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, show 2 ^ (0 : Fin 4).val % 2 ^ 64 = 1 by decide, mul_one]
    omega
  obtain ⟨after, ran, frame, found, next⟩ := X86PlacedAddress.forms other extra vector point inside target source 0
    displacement code (state.registers pointer) sourceKnown
  exact ⟨after, ran, frame, found.trans (congrArg some value), next⟩

/-- **On x86-64 one LEA realizes an indexed ADDR without displacement under its facts.** At a placed
point, with a low base register other than `rbp` holding the pointer's value and a low index register
other than `rsp` holding the index's value, `lea target, [base + index * 2^scale]` runs in one fetch
and writes the address the ADDR forms into its destination, changing no other register but the
instruction pointer. -/
theorem x86_indexed_address (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) {state : WordExecution.State} {region : Region} {pointer index : Reg}
    {scale : Fin 4} (facts : AddressFacts state region pointer (some index) scale 0) (destination : Reg)
    {image : NativeImage.View} {native : X86RegisterRefinement.State} {base : BitVec 48} {offset : ℕ}
    (point : At image native base offset) (inside : offset + 4 ≤ image.size) (target : Fin 16)
    (baseRegister : X86IndexedAddress.Base) (indexRegister : X86PreparedLea.Index)
    (baseKnown : lookup native baseRegister.register = some (state.registers pointer))
    (indexKnown : lookup native indexRegister.register = some (state.registers index))
    (code : Code image offset (X86IndexedAddress.addressCode target indexRegister scale baseRegister)) :
    instruction state (.address region destination pointer (some index) scale 0) =
        .ok (state.write destination (.ofNat 64 (formed state pointer (some index) scale 0))) ∧
      letI : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
      letI : VectorOpcodeHandlers := vector
      ∃ after, (X86FuelPrefix.fetches 1).run native = .ok () after ∧
        RegisterFrame {key target, .rip} native after ∧
        lookup after target = some (.ofNat 64 (formed state pointer (some index) scale 0)) ∧
        Nonempty (At image after base (offset + 4)) := by
  refine ⟨address_meaning facts destination, ?_⟩
  have value : state.registers pointer + state.registers index * BitVec.ofNat 64 (2 ^ scale.val) =
      .ofNat 64 (formed state pointer (some index) scale 0) := by
    have upper := facts.upper
    have fits := facts.fits
    have scale3 := scale.isLt
    have power : 2 ^ scale.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    unfold formed indexValue at upper ⊢
    simp only [Option.map_some, Option.getD_some, show (0 : BitVec 32).toInt = 0 from rfl, Int.toNat_zero,
      add_zero] at upper ⊢
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt power,
      Nat.mod_eq_of_lt (by omega : (state.registers index).toNat * 2 ^ scale.val < 2 ^ 64)]
  obtain ⟨after, ran, frame, found, next⟩ := X86IndexedAddress.forms_address other extra vector point inside target
    indexRegister scale baseRegister code (state.registers pointer) (state.registers index) baseKnown indexKnown
  exact ⟨after, ran, frame, found.trans (congrArg some value), next⟩

/-- **On x86-64 one LEA realizes an indexed ADDR with a displacement under its facts.** At a placed
point, with a low base register other than `rbp` holding the pointer's value and a low index register
other than `rsp` holding the index's value, `lea target, [base + index * 2^scale + displacement]` runs
in one fetch and writes the address the ADDR forms into its destination, changing no other register
but the instruction pointer. -/
theorem x86_displaced_address (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) {state : WordExecution.State} {region : Region} {pointer index : Reg}
    {scale : Fin 4} {displacement : BitVec 32}
    (facts : AddressFacts state region pointer (some index) scale displacement) (destination : Reg)
    {image : NativeImage.View} {native : X86RegisterRefinement.State} {base : BitVec 48} {offset : ℕ}
    (point : At image native base offset) (inside : offset + 8 ≤ image.size) (target : Fin 16)
    (baseRegister : X86IndexedAddress.Base) (indexRegister : X86PreparedLea.Index)
    (baseKnown : lookup native baseRegister.register = some (state.registers pointer))
    (indexKnown : lookup native indexRegister.register = some (state.registers index))
    (code : Code image offset (X86PlacedAddress.displacedCode target indexRegister scale baseRegister displacement)) :
    instruction state (.address region destination pointer (some index) scale displacement) =
        .ok (state.write destination (.ofNat 64 (formed state pointer (some index) scale displacement))) ∧
      letI : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
      letI : VectorOpcodeHandlers := vector
      ∃ after, (X86FuelPrefix.fetches 1).run native = .ok () after ∧
        RegisterFrame {key target, .rip} native after ∧
        lookup after target = some (.ofNat 64 (formed state pointer (some index) scale displacement)) ∧
        Nonempty (At image after base (offset + 8)) := by
  refine ⟨address_meaning facts destination, ?_⟩
  have value : state.registers pointer + state.registers index * BitVec.ofNat 64 (2 ^ scale.val) +
      displacement.signExtend 64 = .ofNat 64 (formed state pointer (some index) scale displacement) := by
    have upper := facts.upper
    have fits := facts.fits
    have scale3 := scale.isLt
    have power : 2 ^ scale.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    unfold formed indexValue at upper ⊢
    simp only [Option.map_some, Option.getD_some] at upper ⊢
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt power, signExtend_toNat facts.nonnegative,
      Nat.mod_eq_of_lt (by omega : (state.registers index).toNat * 2 ^ scale.val < 2 ^ 64)]
    omega
  obtain ⟨after, ran, frame, found, next⟩ := X86PlacedAddress.forms_displaced other extra vector point inside target
    indexRegister scale baseRegister displacement code (state.registers pointer) (state.registers index) baseKnown
    indexKnown
  exact ⟨after, ran, frame, found.trans (congrArg some value), next⟩

/-- **Without the facts the checked load runs eight or ten instructions**: the bounded load's
prefix of bounds tests, its branch and its MOV, against the one MOV the facts license. -/
theorem checked_load_count (code : X86BoundedLoad.Instruction) :
    X86BoundedLoad.count code = 8 ∨ X86BoundedLoad.count code = 10 := by
  unfold X86BoundedLoad.count X86Bounds.offsetSteps
  split <;> simp

end X86

/-! ## Facts from the declarations and a valid entry -/

section Declared

open EntryValidity (Entry declaredMode writable_of_entry)

/-- **A qword access through a pointer at a known offset from its region's base, statically inside
the declared region**, decided from the program's text: the region declared, the displacement
nonnegative, the offset plus the displacement a multiple of eight whose eight bytes lie within the
declared minimum length, and the declared alignment at least eight and a multiple of eight. -/
def staticAccessAt (program : Program) (region : Region) (offset : ℕ) (displacement : BitVec 32) : Bool :=
  match program.regions[region.val]? with
  | some decl => decl.mode != .absent && decide (0 ≤ displacement.toInt) &&
      decide ((offset + displacement.toInt.toNat) % 8 = 0) &&
      decide (offset + displacement.toInt.toNat + 8 ≤ decl.minimum.toNat) &&
      decide (8 ≤ decl.alignment.toNat) && decide (decl.alignment.toNat % 8 = 0)
  | none => false

/-- **A qword access through a register holding its region's base, statically inside the declared
region**: the access at offset 0. -/
def staticAccess (program : Program) (region : Region) (displacement : BitVec 32) : Bool :=
  staticAccessAt program region 0 displacement

/-- **The facts of an access through a pointer at a known offset follow from a valid entry and the
static check.** In a state with a valid entry's regions and a register holding its region's base plus
`offset`, an access at a displacement statically inside the declared region at that offset has its
facts, with the bytes from the pointer to the region's end as room: the region is live and
representable, the declared minimum length gives the room, and the declared alignment gives the
effective address's alignment. -/
theorem facts_of_offset {program : Program} {state : State} (entry : Entry program state) {region : Region}
    {offset : ℕ} {displacement : BitVec 32} (static : staticAccessAt program region offset displacement = true)
    {other : State} (regions : other.regions = state.regions) {pointer : Reg}
    (atOffset : (other.registers pointer).toNat = (other.regions region).base.toNat + offset) :
    Facts other region pointer displacement ((other.regions region).length.toNat - offset) := by
  unfold staticAccessAt at static
  split at static
  · rename_i decl located
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at static
    obtain ⟨⟨⟨⟨⟨declared, nonnegative⟩, multiple⟩, within⟩, alignLow⟩, alignMultiple⟩ := static
    have mode : (state.regions region).mode = decl.mode := by
      rw [entry.modes region]
      unfold declaredMode
      rw [located]
    have long := entry.long region decl located declared
    have alignedBase := entry.alignedBase region decl located declared (by omega)
    have fits := entry.fits region (by rw [mode]; exact declared)
    have baseEight : (state.regions region).base.toNat % 8 = 0 := by
      have mods := Nat.mod_mod_of_dvd (state.regions region).base.toNat (Nat.dvd_of_mod_eq_zero alignMultiple)
      rw [alignedBase] at mods
      omega
    rw [regions] at atOffset ⊢
    refine ⟨?_, ?_, ?_, nonnegative, ?_, ?_⟩
    · rw [regions, mode]
      exact declared
    · rw [regions]
      exact fits
    · unfold HasRoom granted
      simp only [ByteRange.stop, regions, atOffset]
      omega
    · omega
    · unfold effective
      rw [atOffset]
      omega
  · cases static

/-- **The facts of a frame-relative access follow from a valid entry and the static check.** In a
state with a valid entry's regions and a register holding its region's base, an access at a
displacement statically inside the declared region has its facts, with the region's length as room. -/
theorem facts_of_entry {program : Program} {state : State} (entry : Entry program state) {region : Region}
    {displacement : BitVec 32} (static : staticAccess program region displacement = true) {other : State}
    (regions : other.regions = state.regions) {pointer : Reg}
    (atBase : other.registers pointer = (other.regions region).base) :
    Facts other region pointer displacement (other.regions region).length.toNat := by
  have facts := facts_of_offset (offset := 0) entry static regions (by rw [atBase, Nat.add_zero])
  rwa [Nat.sub_zero] at facts

/-- **The facts of an access through a pointer the offset analysis places.** From a valid entry, after
a statement that continues, a register the analysis places at an offset in a region
(`PointerOffsets.OffsetFacts.through`), formed from the region's base by frame loads, ADDRs without
index and copying moves, has the facts of any access statically inside the declared region at that
offset. -/
theorem facts_after {program : Program} {state : State} (entry : Entry program state) {leading : Stmt}
    {middle : State} (ran : execute state leading = .continuing middle) {pointer : Reg}
    {fact : PointerOffsets.OffsetFact}
    (recorded : PointerOffsets.OffsetFacts.empty.through leading pointer = some fact)
    {displacement : BitVec 32} (static : staticAccessAt program fact.region fact.offset displacement = true) :
    Facts middle fact.region pointer displacement ((middle.regions fact.region).length.toNat - fact.offset) := by
  have holds := (PointerOffsets.OffsetFacts.empty_holds state).through entry.coherent ran
  have regions : middle.regions = state.regions := by
    have kept := (FrameWords.execute_keeps state leading).1
    rwa [ran] at kept
  exact facts_of_offset entry static regions (holds pointer fact recorded)

/-- **On RV64I a qword LOAD through a pointer the offset analysis places is one LD, with no fact
hypotheses.** From a valid entry, after a statement that continues and forms the pointer, the LOAD at a
displacement statically inside the declared region at the pointer's offset reads the word at the
pointer plus the displacement, and one LD from a register holding the pointer reads the same word. -/
theorem rv64_offset_load {program : Program} {state : State} (entry : Entry program state) {leading : Stmt}
    {middle : State} (ran : execute state leading = .continuing middle) {pointer destination : Reg}
    {fact : PointerOffsets.OffsetFact}
    (recorded : PointerOffsets.OffsetFacts.empty.through leading pointer = some fact)
    {displacement : BitVec 32} (static : staticAccessAt program fact.region fact.offset displacement = true)
    {word : Word} (read : middle.word (effective middle pointer displacement) = some word)
    (code : RV64.Program) (machine : RV64.Machine) (load : RV64.Load)
    (placed : code machine.hart.pc = some (.ld load))
    (base : machine.hart.read load.rs1 = middle.registers pointer)
    (immediate : load.offset.signExtend 64 = displacement.signExtend 64)
    (memory : machine.memory = middle.memory) (nonzero : load.rd ≠ 0) :
    execute state (.seq leading (.instruction (.load .u64 .word64 fact.region destination pointer displacement))) =
        .continuing (middle.write destination word) ∧
      ∃ after, RV64.run code 1 machine = some after ∧ after.hart.read load.rd = word ∧
        after.hart.pc = machine.hart.pc + 4 ∧ after.memory = machine.memory := by
  obtain ⟨loaded, native⟩ := rv64_load (facts_after entry ran recorded static) read code machine load placed base
    immediate memory nonzero
  refine ⟨?_, native⟩
  rw [execute_seq, ran]
  simp only [Structured.Flow.thenContinue]
  rw [execute_instruction, loaded]

/-- **The frame load of a region's descriptor points a register at the region's base** at a valid
entry: the descriptor words record the capabilities. -/
theorem frame_pointer {program : Program} {state : State} (entry : Entry program state) (pointer : Reg)
    (region : Region) :
    execute state (.instruction (.loadFrame .pointer pointer (FrameWords.pointerSlot region))) =
      .continuing (state.write pointer (state.regions region).base) := by
  rw [load_frame_pointer, (FrameWords.descriptor_words state entry.coherent region).1]

/-- **On RV64I a frame-relative qword LOAD statically inside its declared region is one LD, with no
fact hypotheses.** From a valid entry, the frame load of the region's descriptor and the LOAD through
the pointer it forms read the word at the region's base plus the displacement; one LD from a register
holding the base reads the same word. The facts come from the entry and the static check
(`facts_of_entry`). -/
theorem rv64_frame_load {program : Program} {state : State} (entry : Entry program state) {region : Region}
    {pointer destination : Reg} {displacement : BitVec 32} (static : staticAccess program region displacement = true)
    {word : Word} (read : state.word ((state.regions region).base.toNat + displacement.toInt.toNat) = some word)
    (code : RV64.Program) (machine : RV64.Machine) (load : RV64.Load)
    (placed : code machine.hart.pc = some (.ld load))
    (base : machine.hart.read load.rs1 = (state.regions region).base)
    (immediate : load.offset.signExtend 64 = displacement.signExtend 64)
    (memory : machine.memory = state.memory) (nonzero : load.rd ≠ 0) :
    execute state (.seq (.instruction (.loadFrame .pointer pointer (FrameWords.pointerSlot region)))
        (.instruction (.load .u64 .word64 region destination pointer displacement))) =
      .continuing ((state.write pointer (state.regions region).base).write destination word) ∧
      ∃ after, RV64.run code 1 machine = some after ∧ after.hart.read load.rd = word ∧
        after.hart.pc = machine.hart.pc + 4 ∧ after.memory = machine.memory := by
  have atBase : (state.write pointer (state.regions region).base).registers pointer =
      ((state.write pointer (state.regions region).base).regions region).base := by
    simp [State.write]
  have facts := facts_of_entry entry static (other := state.write pointer (state.regions region).base) rfl atBase
  have read' : (state.write pointer (state.regions region).base).word
      (effective (state.write pointer (state.regions region).base) pointer displacement) = some word := by
    unfold effective
    rw [atBase]
    exact read
  obtain ⟨loaded, native⟩ := rv64_load facts read' code machine load placed
    (by rw [base]; exact atBase.symm) immediate memory nonzero
  refine ⟨?_, native⟩
  rw [execute_seq, frame_pointer entry]
  simp only [Structured.Flow.thenContinue]
  rw [execute_instruction, loaded]

/-- **On RV64I a frame-relative qword STORE statically inside its declared, writable region is one SD,
with no fact hypotheses.** From a valid entry, the frame load of the region's descriptor and the STORE
through the pointer it forms write the eight bytes of the stored register at the region's base plus
the displacement; one SD from registers holding the base and the stored word writes the same bytes. -/
theorem rv64_frame_store {program : Program} {state : State} (entry : Entry program state) {region : Region}
    {pointer value : Reg} {displacement : BitVec 32} (static : staticAccess program region displacement = true)
    (writable : TypeAdmission.writable program.regions region = true)
    (code : RV64.Program) (machine : RV64.Machine) (store : RV64.Store)
    (placed : code machine.hart.pc = some (.sd store))
    (base : machine.hart.read store.rs1 = (state.regions region).base)
    (source : machine.hart.read store.rs2 = (state.write pointer (state.regions region).base).registers value)
    (immediate : store.offset.signExtend 64 = displacement.signExtend 64)
    (memory : machine.memory = state.memory) :
    execute state (.seq (.instruction (.loadFrame .pointer pointer (FrameWords.pointerSlot region)))
        (.instruction (.store .word64 region pointer displacement value))) =
      .continuing ((state.write pointer (state.regions region).base).store
        ((state.regions region).base.toNat + displacement.toInt.toNat)
        ((state.write pointer (state.regions region).base).registers value)) ∧
      ∃ after, RV64.run code 1 machine = some after ∧
        after.memory = ((state.write pointer (state.regions region).base).store
          ((state.regions region).base.toNat + displacement.toInt.toNat)
          ((state.write pointer (state.regions region).base).registers value)).memory ∧
        after.hart.x = machine.hart.x ∧ after.hart.pc = machine.hart.pc + 4 := by
  have atBase : (state.write pointer (state.regions region).base).registers pointer =
      ((state.write pointer (state.regions region).base).regions region).base := by
    simp [State.write]
  have facts := facts_of_entry entry static (other := state.write pointer (state.regions region).base) rfl atBase
  have effectiveAt : effective (state.write pointer (state.regions region).base) pointer displacement =
      (state.regions region).base.toNat + displacement.toInt.toNat := by
    unfold effective
    rw [atBase]
    rfl
  obtain ⟨stored, native⟩ := rv64_store facts (writable_of_entry entry writable) code machine store placed
    (by rw [base]; exact atBase.symm) source immediate memory
  rw [effectiveAt] at stored native
  refine ⟨?_, native⟩
  rw [execute_seq, frame_pointer entry]
  simp only [Structured.Flow.thenContinue]
  rw [execute_instruction, stored]

end Declared

section X86

open _root_.X86Registers X86RegisterRefinement X86Execution
open X86PlacedInstruction (At)
open X86PlacedScalar (Code)
open X86PlacedMemory (Encoding Cell Controls Reads)
open EntryValidity (Entry writable_of_entry)
local instance : MemoryPrimitives := X86Memory.ordinary

/-- **On x86-64 a frame-relative qword LOAD statically inside its declared, canonical region is one
MOV, with no fact hypotheses but the canonical placement.** From a valid entry, the frame load of the
region's descriptor and the LOAD through the pointer it forms read the word at the region's base plus
the displacement; one fetched MOV from a base register holding the base reads the same word. -/
theorem x86_frame_load (other : OtherOpcodeHandlers) (vector : VectorOpcodeHandlers)
    {program : Program} {state : WordExecution.State} (entry : Entry program state) {region : Region}
    {pointer destination : Reg} {displacement : BitVec 32} (static : staticAccess program region displacement = true)
    (canonical : Canonical state region) {word : Word}
    (read : state.word ((state.regions region).base.toNat + displacement.toInt.toNat) = some word)
    {image : NativeImage.View} {native : X86RegisterRefinement.State} {base : BitVec 48} {offset : ℕ}
    (point : At image native base offset) (controls : Controls native) (encoding : Encoding)
    (target : Fin 16) (baseKnown : lookup native encoding.base = some (state.regions region).base)
    (bytes : Reads native (BitVec.ofNat 48 ((state.regions region).base.toNat + displacement.toInt.toNat)) word)
    (extent : offset + encoding.length ≤ image.size)
    (code : Code image offset (X86PlacedWordLoad.bytes encoding target displacement)) :
    execute state (.seq (.instruction (.loadFrame .pointer pointer (FrameWords.pointerSlot region)))
        (.instruction (.load .u64 .word64 region destination pointer displacement))) =
      .continuing ((state.write pointer (state.regions region).base).write destination word) ∧
      letI : OtherOpcodeHandlers := X86FrameLoad.linkedHandlers other
      letI : VectorOpcodeHandlers := vector
      ∃ after, (X86FuelPrefix.fetches 1).run native = .ok () after ∧
        lookup after target = some word ∧ Nonempty (At image after base (offset + encoding.length)) := by
  have atBase : (state.write pointer (state.regions region).base).registers pointer =
      ((state.write pointer (state.regions region).base).regions region).base := by
    simp [State.write]
  have facts := facts_of_entry entry static (other := state.write pointer (state.regions region).base) rfl atBase
  have effectiveAt : effective (state.write pointer (state.regions region).base) pointer displacement =
      (state.regions region).base.toNat + displacement.toInt.toNat := by
    unfold effective
    rw [atBase]
    rfl
  have read' : (state.write pointer (state.regions region).base).word
      (effective (state.write pointer (state.regions region).base) pointer displacement) = some word := by
    rw [effectiveAt]
    exact read
  obtain ⟨loaded, native⟩ := x86_load other vector facts canonical read' point controls encoding target
    (by rw [baseKnown]; exact congrArg some atBase.symm) (by rw [effectiveAt]; exact bytes) extent code
  refine ⟨?_, native⟩
  rw [execute_seq, frame_pointer entry]
  simp only [Structured.Flow.thenContinue]
  rw [execute_instruction, loaded]

/-- **On x86-64 a frame-relative qword STORE statically inside its declared, writable, canonical region
is one MOV, with no fact hypotheses but the canonical placement.** From a valid entry, the frame load
of the region's descriptor and the STORE through the pointer it forms write the stored register's
bytes at the region's base plus the displacement; one fetched MOV from base and source registers
holding the base and the stored word writes the same word there and changes nothing else but the
program counter. -/
theorem x86_frame_store (other : OtherOpcodeHandlers) (vector : VectorOpcodeHandlers)
    {program : Program} {state : WordExecution.State} (entry : Entry program state) {region : Region}
    {pointer value : Reg} {displacement : BitVec 32} (static : staticAccess program region displacement = true)
    (writable : TypeAdmission.writable program.regions region = true) (canonical : Canonical state region)
    {image : NativeImage.View} {native : X86RegisterRefinement.State} {base : BitVec 48} {offset : ℕ}
    (point : At image native base offset) (controls : Controls native) (encoding : Encoding)
    (source : Fin 16) (baseKnown : lookup native encoding.base = some (state.regions region).base)
    (sourceKnown : lookup native source = some ((state.write pointer (state.regions region).base).registers value))
    (extent : offset + encoding.length ≤ image.size)
    (code : Code image offset (encoding.bytes source displacement))
    (apart : X86PlacedMemory.CodeApart image base
      (X86PlacedMemory.footprint (BitVec.ofNat 48 ((state.regions region).base.toNat + displacement.toInt.toNat)))) :
    execute state (.seq (.instruction (.loadFrame .pointer pointer (FrameWords.pointerSlot region)))
        (.instruction (.store .word64 region pointer displacement value))) =
      .continuing ((state.write pointer (state.regions region).base).store
        ((state.regions region).base.toNat + displacement.toInt.toNat)
        ((state.write pointer (state.regions region).base).registers value)) ∧
      letI : OtherOpcodeHandlers := other
      letI : VectorOpcodeHandlers := vector
      ∃ after, (X86FuelPrefix.fetches 1).run native = .ok () after ∧
        X86StateFrame.Frame {.rip}
          (X86PlacedMemory.footprint (BitVec.ofNat 48 ((state.regions region).base.toNat + displacement.toInt.toNat)))
          native after ∧
        Reads after (BitVec.ofNat 48 ((state.regions region).base.toNat + displacement.toInt.toNat))
          ((state.write pointer (state.regions region).base).registers value) ∧
        Nonempty (At image after base (offset + encoding.length)) := by
  have atBase : (state.write pointer (state.regions region).base).registers pointer =
      ((state.write pointer (state.regions region).base).regions region).base := by
    simp [State.write]
  have facts := facts_of_entry entry static (other := state.write pointer (state.regions region).base) rfl atBase
  have effectiveAt : effective (state.write pointer (state.regions region).base) pointer displacement =
      (state.regions region).base.toNat + displacement.toInt.toNat := by
    unfold effective
    rw [atBase]
    rfl
  obtain ⟨stored, native⟩ := x86_store other vector facts canonical (writable_of_entry entry writable) point
    controls encoding source (by rw [baseKnown]; exact congrArg some atBase.symm) sourceKnown extent code
    (by
      change X86PlacedMemory.CodeApart image base
        (X86PlacedMemory.footprint (BitVec.ofNat 48 (effective (state.write pointer (state.regions region).base)
          pointer displacement)))
      rw [effectiveAt]
      exact apart)
  rw [effectiveAt] at stored native
  refine ⟨?_, native⟩
  rw [execute_seq, frame_pointer entry]
  simp only [Structured.Flow.thenContinue]
  rw [execute_instruction, stored]

end X86

/-! ## Controls -/

namespace Controls

/-- Region 0, `[64, 80)`, holds the words `0x1122334455667788` and `0x99`; `v1` points at its base. -/
def start : State where
  registers := fun register => if register = 1 then 64 else 0
  regions := fun region => if region = 0 then ⟨64, 16, .readOnly⟩ else ⟨0, 0, .absent⟩
  frame := fun _ => 0
  memory := alignedWords fun address =>
    if address = 64 then some 0x1122334455667788 else if address = 72 then some 0x99 else none
  budget := 0
  spent := 0

/-- The facts of the access at displacement 8 through `v1`, with sixteen bytes of room. -/
theorem start_facts : Facts start 0 1 8 16 where
  live := by decide
  fits := by decide
  roomy := by decide
  nonnegative := by decide
  within := by decide
  aligned := by decide

/-- Region 0 lies in the lower canonical half. -/
theorem start_canonical : Canonical start 0 := by
  unfold Canonical
  decide

/-- **The facts give the x86 cell**: the access at displacement 8 through `v1` is the aligned cell
at 72. -/
theorem start_cell : (start_facts.cell start_canonical).address = 72 := by decide +kernel

/-- **The canonical fact is needed**: for a pointer at `2^47` and displacement 0 no x86 cell exists,
whatever its address. -/
theorem no_cell_above_canonical (cell : X86PlacedMemory.Cell (BitVec.ofNat 64 (2 ^ 47)) 0) : False := by
  have same := congrArg BitVec.toInt cell.effective
  rw [BitVec.toInt_signExtend_of_le (by decide)] at same
  have upper := cell.upper
  have value : (BitVec.ofNat 64 (2 ^ 47) + (0 : BitVec 32).signExtend 64).toInt = 2 ^ 47 := by
    decide +kernel
  omega

/-- A hart whose `x10` holds 64, over the same bytes, with an LD of `x11` at displacement 8 placed at
`0x1000`, and the same LD at displacement 3. -/
def hart : RV64.Machine := ⟨⟨fun register => if register = 10 then 64 else 0, 0x1000⟩, start.memory⟩

def aligned : RV64.Program := fun address => if address = 0x1000 then some (.ld ⟨11, 10, 8⟩) else none

def misaligned : RV64.Program := fun address => if address = 0x1000 then some (.ld ⟨11, 10, 3⟩) else none

/-- **The aligned LD reads the word**: one step writes `0x99` into `x11` and reaches `0x1004`. -/
theorem aligned_ld_reads :
    (RV64.run aligned 1 hart).map (fun after => (after.hart.read 11, after.hart.pc)) = some (0x99, 0x1004) := by
  decide +kernel

/-- **The law at the controls**: the t-ISA LOAD at displacement 8 through `v1` and the aligned LD
both give `0x99`. -/
theorem law_at_controls :
    instruction start (.load .u64 .word64 0 2 1 8) = .ok (start.write 2 0x99) ∧
      ∃ after, RV64.run aligned 1 hart = some after ∧ after.hart.read 11 = 0x99 ∧
        after.hart.pc = hart.hart.pc + 4 ∧ after.memory = hart.memory :=
  rv64_load start_facts (by decide +kernel) aligned hart ⟨11, 10, 8⟩ rfl (by decide) (by decide) rfl (by decide)

/-- **Alignment licenses the native load; it is not part of the meaning**: at displacement 3 the
t-ISA LOAD still reads the eight bytes from 67, while the same LD misaligned has no successor. -/
theorem misaligned_has_no_native_load :
    (match instruction start (.load .u64 .word64 0 2 1 3) with
      | .ok after => some (after.registers 2)
      | .error _ => none) = some 0x991122334455 ∧
      RV64.run misaligned 1 hart = none := by
  constructor
  · decide +kernel
  · rfl


/-! ### Facts from a valid entry, STORE and ADDR -/

open EntryValidity.Controls (whole whole_entry) in
/-- **The static check at the controls**: region 0 is declared read-write, sixteen bytes long and
aligned to eight. The access at displacement 8 is statically inside it; those at 16 (beyond the
declared length) and at 4 (not a multiple of eight) are not. -/
theorem static_at_controls :
    staticAccess EntryValidity.Controls.program 0 8 = true ∧
      staticAccess EntryValidity.Controls.program 0 16 = false ∧
      staticAccess EntryValidity.Controls.program 0 4 = false := by
  decide

/-- A hart whose `x10` holds the base 64 and `x12` the word 64, over the valid entry's bytes. -/
def wholeHart : RV64.Machine :=
  ⟨⟨fun register => if register = 10 then 64 else if register = 12 then 64 else 0, 0x1000⟩,
    EntryValidity.Controls.whole.memory⟩

def frameLd : RV64.Program := fun address => if address = 0x1000 then some (.ld ⟨11, 10, 8⟩) else none

def frameSd : RV64.Program := fun address => if address = 0x1000 then some (.sd ⟨10, 12, 8⟩) else none

/-- **The frame-relative LOAD at the controls has its realization with no fact hypotheses**: from the
valid entry, the frame load of region 0's descriptor and the LOAD at displacement 8 read the word of
the bytes 72 to 79, and one LD from `x10`, which holds the base, reads the same word. -/
theorem frame_load_at_controls :
    execute EntryValidity.Controls.whole (.seq (.instruction (.loadFrame .pointer 3 (FrameWords.pointerSlot 0)))
        (.instruction (.load .u64 .word64 0 2 3 8))) =
      .continuing ((EntryValidity.Controls.whole.write 3 (EntryValidity.Controls.whole.regions 0).base).write 2
        0x4f4e4d4c4b4a4948) ∧
      ∃ after, RV64.run frameLd 1 wholeHart = some after ∧ after.hart.read 11 = 0x4f4e4d4c4b4a4948 ∧
        after.hart.pc = wholeHart.hart.pc + 4 ∧ after.memory = wholeHart.memory :=
  rv64_frame_load EntryValidity.Controls.whole_entry (by decide) (by decide +kernel) frameLd wholeHart ⟨11, 10, 8⟩
    rfl (by decide) (by decide) rfl (by decide)

/-- **The frame-relative STORE at the controls has its realization with no fact hypotheses**: the
frame load of region 0's descriptor and the STORE of `v1` at displacement 8 write the bytes of `v1`'s
word at 72, and one SD from `x10` and `x12` writes the same bytes. -/
theorem frame_store_at_controls :
    execute EntryValidity.Controls.whole (.seq (.instruction (.loadFrame .pointer 3 (FrameWords.pointerSlot 0)))
        (.instruction (.store .word64 0 3 8 1))) =
      .continuing ((EntryValidity.Controls.whole.write 3 (EntryValidity.Controls.whole.regions 0).base).store
        ((EntryValidity.Controls.whole.regions 0).base.toNat + (8 : BitVec 32).toInt.toNat)
        ((EntryValidity.Controls.whole.write 3 (EntryValidity.Controls.whole.regions 0).base).registers 1)) ∧
      ∃ after, RV64.run frameSd 1 wholeHart = some after ∧
        after.memory = ((EntryValidity.Controls.whole.write 3 (EntryValidity.Controls.whole.regions 0).base).store
          ((EntryValidity.Controls.whole.regions 0).base.toNat + (8 : BitVec 32).toInt.toNat)
          ((EntryValidity.Controls.whole.write 3 (EntryValidity.Controls.whole.regions 0).base).registers 1)).memory ∧
        after.hart.x = wholeHart.hart.x ∧ after.hart.pc = wholeHart.hart.pc + 4 :=
  rv64_frame_store EntryValidity.Controls.whole_entry (by decide) (by decide) frameSd wholeHart ⟨10, 12, 8⟩ rfl
    (by decide) (by decide) (by decide) rfl

/-- **Beyond the declared minimum the static check refuses, and the run may refuse**: at displacement
16 the frame-relative LOAD of region 0 reads past its sixteen bytes and returns `invalidInput`. -/
theorem beyond_minimum_refused :
    staticAccess EntryValidity.Controls.program 0 16 = false ∧
      (match execute EntryValidity.Controls.whole
          (.seq (.instruction (.loadFrame .pointer 3 (FrameWords.pointerSlot 0)))
            (.instruction (.load .u64 .word64 0 2 3 16))) with
        | .returned status _ _ => some status
        | .continuing _ => none) = some .invalidInput := by
  constructor
  · decide
  · decide +kernel

/-- The start state with `v2` holding the index 1. -/
def indexed : State := {start with registers := fun register =>
  if register = 1 then 64 else if register = 2 then 1 else 0}

def addiProgram : RV64.Program := fun address => if address = 0x1000 then some (.addi 11 10 8) else none

def shiftAddProgram : RV64.Program := fun address =>
  if address = 0x1000 then some (.slli 5 13 3) else if address = 0x1004 then some (.core (.add 11 10 5)) else none

/-- A hart whose `x10` holds 64 and `x13` holds the index 1. -/
def indexHart : RV64.Machine :=
  ⟨⟨fun register => if register = 10 then 64 else if register = 13 then 1 else 0, 0x1000⟩, start.memory⟩

/-- **ADDR at the controls**: `v4 := ADDR v1 + 8` forms 72, as one ADDI does; `v4 := ADDR v1 + 8·v2`
with `v2 = 1` forms 72, as `SLLI x5, x13, 3; ADD x11, x10, x5` does. -/
theorem address_at_controls :
    formed start 1 none 0 8 = 72 ∧ formed indexed 1 (some 2) 3 0 = 72 ∧
      (instruction start (.address 0 4 1 none 0 8) = .ok (start.write 4 (.ofNat 64 (formed start 1 none 0 8))) ∧
        ∃ after, RV64.run addiProgram 1 hart = some after ∧
          after.hart.read 11 = .ofNat 64 (formed start 1 none 0 8) ∧
          after.hart.pc = hart.hart.pc + 4 ∧ after.memory = hart.memory) ∧
      (instruction indexed (.address 0 4 1 (some 2) 3 0) =
          .ok (indexed.write 4 (.ofNat 64 (formed indexed 1 (some 2) 3 0))) ∧
        ∃ after, RV64.run shiftAddProgram 2 indexHart = some after ∧
          after.hart.read 11 = .ofNat 64 (formed indexed 1 (some 2) 3 0) ∧
          after.hart.pc = indexHart.hart.pc + 8 ∧ after.memory = indexHart.memory) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · exact rv64_address ⟨by decide, by decide, by decide, by decide, by decide⟩ 4 addiProgram hart 11 10 8 rfl
      (by decide) (by decide) (by decide)
  · exact rv64_indexed_address ⟨by decide, by decide, by decide, by decide, by decide⟩ 4 shiftAddProgram indexHart
      11 10 13 5 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Displacements beyond twelve bits -/

/-- Region 0, `[64, 8256)`, holds at each multiple of eight the word of its address; `v1` points at
its base. -/
def farState : State where
  registers := fun register => if register = 1 then 64 else 0
  regions := fun region => if region = 0 then ⟨64, 8192, .readOnly⟩ else ⟨0, 0, .absent⟩
  frame := fun _ => 0
  memory := alignedWords fun address => if 64 ≤ address ∧ address < 8256 then some (BitVec.ofNat 64 address) else none
  budget := 0
  spent := 0

/-- The facts of the access at displacement 5000 through `v1`, with the region's 8192 bytes of room. -/
theorem far_facts : Facts farState 0 1 5000 8192 where
  live := by decide
  fits := by decide
  roomy := by decide
  nonnegative := by decide
  within := by decide
  aligned := by decide

/-- `LUI x5, 1; ADDIW x5, x5, 904; ADD x5, x5, x10; LD x11, 0(x5)` from `0x1000`. -/
def farProgram : RV64.Program := fun address =>
  if address = 0x1000 then some (.lui 5 (upperPart 5000))
  else if address = 0x1004 then some (.addiw 5 5 (lowerPart 5000))
  else if address = 0x1008 then some (.core (.add 5 5 10))
  else if address = 0x100c then some (.ld ⟨11, 5, 0⟩)
  else none

/-- A hart whose `x10` holds the base 64, over the region's bytes. -/
def farHart : RV64.Machine := ⟨⟨fun register => if register = 10 then 64 else 0, 0x1000⟩, farState.memory⟩

/-- **Twelve bits cannot reach displacement 5000**: no LD immediate sign-extends to it. -/
theorem twelve_bits_cannot_reach : ∀ offset : BitVec 12, offset.signExtend 64 ≠ (5000 : BitVec 32).signExtend 64 := by
  decide +kernel

/-- **The split rounds**: 5000 is LUI 1 and ADDIW 904; 3000 is LUI 1 and ADDIW 3000, whose sign
extension is `-1096`, so the upper part is rounded up. -/
theorem split_at_controls :
    upperPart 5000 = 1 ∧ lowerPart 5000 = 904 ∧ upperPart 3000 = 1 ∧ lowerPart 3000 = 3000 ∧
      (lowerPart 3000).signExtend 64 = -1096 := by
  decide

/-- **The far LOAD at the controls**: the t-ISA LOAD at displacement 5000 through `v1` reads the word
5064 at byte 5064, and the four RV64I instructions read the same word into `x11`. -/
theorem far_load_at_controls :
    instruction farState (.load .u64 .word64 0 2 1 5000) = .ok (farState.write 2 5064) ∧
      ∃ after, RV64.run farProgram 4 farHart = some after ∧ after.hart.read 11 = 5064 ∧
        after.hart.pc = farHart.hart.pc + 16 ∧ after.memory = farHart.memory :=
  rv64_far_load far_facts (by decide +kernel) farProgram farHart 11 10 5 rfl rfl rfl rfl (by decide) rfl
    (by decide) (by decide) (by decide)

/-- The same bytes in a read-write region. -/
def farWritable : State :=
  {farState with regions := fun region => if region = 0 then ⟨64, 8192, .readWrite⟩ else ⟨0, 0, .absent⟩}

theorem far_writable_facts : Facts farWritable 0 1 5000 8192 where
  live := by decide
  fits := by decide
  roomy := by decide
  nonnegative := by decide
  within := by decide
  aligned := by decide

/-- `LUI x5, 1; ADDIW x5, x5, 904; ADD x5, x5, x10; SD x12, 0(x5)` from `0x1000`. -/
def farSdProgram : RV64.Program := fun address =>
  if address = 0x1000 then some (.lui 5 (upperPart 5000))
  else if address = 0x1004 then some (.addiw 5 5 (lowerPart 5000))
  else if address = 0x1008 then some (.core (.add 5 5 10))
  else if address = 0x100c then some (.sd ⟨5, 12, 0⟩)
  else none

/-- **The far STORE at the controls**: the t-ISA STORE of `v2` at displacement 5000 through `v1` and the
four RV64I instructions write the same bytes at 5064, and only the scratch register `x5` changes. -/
theorem far_store_at_controls :
    instruction farWritable (.store .word64 0 1 5000 2) =
        .ok (farWritable.store (effective farWritable 1 5000) (farWritable.registers 2)) ∧
      ∃ after, RV64.run farSdProgram 4 farHart = some after ∧
        after.memory = (farWritable.store (effective farWritable 1 5000) (farWritable.registers 2)).memory ∧
        (∀ register, register ≠ 5 → after.hart.read register = farHart.hart.read register) ∧
        after.hart.pc = farHart.hart.pc + 16 :=
  rv64_far_store far_writable_facts rfl farSdProgram farHart 10 12 5 rfl rfl rfl rfl (by decide) (by decide) rfl
    (by decide) (by decide) (by decide)

/-- **LEA never checks, so the ADDR facts are needed.** From `v1 = 64` in `[64, 80)`, ADDR at
displacement 24 would form 88, beyond the region's end, and refuses; the LEA of the same pointer and
displacement forms 88 regardless. -/
theorem lea_needs_facts :
    instruction start (.address 0 4 1 none 0 24) = .error .invalidInput ∧
      start.registers 1 * BitVec.ofNat 64 (2 ^ (0 : Fin 4).val) + (24 : BitVec 32).signExtend 64 = 88 := by
  exact ⟨rfl, by decide⟩

/-! ### Facts for a pointer formed by ADDR -/

/-- The valid entry, after `v3 := LOAD_FRAME PTR frame[0]` and `v4 := ADDR v3 + 8`. -/
def formedState : State := (execute EntryValidity.Controls.whole PointerOffsets.Controls.formed).after

theorem formed_continues :
    execute EntryValidity.Controls.whole PointerOffsets.Controls.formed = .continuing formedState := by
  have continuing : (match execute EntryValidity.Controls.whole PointerOffsets.Controls.formed with
      | .continuing _ => true
      | .returned _ _ _ => false) = true := by decide +kernel
  unfold formedState
  revert continuing
  cases execute EntryValidity.Controls.whole PointerOffsets.Controls.formed with
  | continuing _ => intro _; rfl
  | returned _ _ _ => intro impossible; cases impossible

/-- A hart whose `x10` holds 72, the formed pointer, over the formed state's bytes. -/
def formedHart : RV64.Machine := ⟨⟨fun register => if register = 10 then 72 else 0, 0x1000⟩, formedState.memory⟩

def formedLd : RV64.Program := fun address => if address = 0x1000 then some (.ld ⟨11, 10, 0⟩) else none

/-- **The static facts cover a pointer that is not a region's base.** In the valid entry's program,
`v4` is formed from region 0's base by ADDR 8; the analysis places it at offset 8, the access at
displacement 0 there is statically inside the declared sixteen bytes, and the LOAD through `v4` is one
LD reading the bytes 72 to 79. -/
theorem offset_load_at_controls :
    PointerOffsets.OffsetFacts.empty.through PointerOffsets.Controls.formed 4 = some ⟨0, 8⟩ ∧
      staticAccessAt EntryValidity.Controls.program 0 8 0 = true ∧
      execute EntryValidity.Controls.whole
          (.seq PointerOffsets.Controls.formed (.instruction (.load .u64 .word64 0 2 4 0))) =
        .continuing (formedState.write 2 0x4f4e4d4c4b4a4948) ∧
      ∃ after, RV64.run formedLd 1 formedHart = some after ∧ after.hart.read 11 = 0x4f4e4d4c4b4a4948 ∧
        after.hart.pc = formedHart.hart.pc + 4 ∧ after.memory = formedHart.memory :=
  ⟨by decide, by decide,
    rv64_offset_load (fact := ⟨0, 8⟩) EntryValidity.Controls.whole_entry formed_continues (by decide) (by decide)
      (by decide +kernel) formedLd formedHart ⟨11, 10, 0⟩ rfl (by decide +kernel) (by decide) rfl (by decide)⟩

/-- **Beyond the declared minimum at the pointer's offset the check refuses, and the run refuses**: at
displacement 8 through `v4`, offset 8 plus 8 plus the word's 8 bytes exceed the sixteen declared
bytes, and the LOAD reads past the region's end. -/
theorem offset_beyond_refused :
    staticAccessAt EntryValidity.Controls.program 0 8 8 = false ∧
      (match execute EntryValidity.Controls.whole
          (.seq PointerOffsets.Controls.formed (.instruction (.load .u64 .word64 0 2 4 8))) with
        | .returned status _ _ => some status
        | .continuing _ => none) = some .invalidInput := by
  constructor
  · decide
  · decide +kernel

end Controls

end Mettapedia.Machines.TIsa.AccessRealizations
