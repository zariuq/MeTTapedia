module

public import Mettapedia.Machines.TIsa.X86IndexedAddress

/-!
# Placed LEAs of displaced addresses

Two placed LEAs form addresses with a 32-bit displacement in one fetch. Each reads no data memory and
writes no flag: only the destination and the instruction pointer change.

* `lea destination, [index * 2^scale + displacement]` (`forms`): a SIB byte whose base field means no
  base, the displacement after it. With scale 0 it adds a sign-extended displacement to a register.
* `lea destination, [base + index * 2^scale + displacement]` (`forms_displaced`): ModRM mod 10 with a
  SIB byte, the displacement after it. Its effective address is `effective_displaced`, its handler
  `displaced_handler`.

Base and index are low registers, the index not `rsp`, the base not `rbp` (whose mod-00 SIB encoding
means no base). The operations are the generated Sail model's, as for the other handlers
(`X86IndexedAddress.fetched`, `X86IndexedAddress.effective_scaled`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Mettapedia.Machines.TIsa.X86PlacedAddress

open _root_.X86Registers X86RegisterRefinement X86RegisterEncoding X86Execution
open X86PreparedLea (Index)
open X86PlacedInstruction (At)
open X86PlacedScalar (Code)
open X86IndexedAddress (scaledSib sibModRM handlers)
local instance : MemoryPrimitives := X86Memory.ordinary

/-- `lea destination, [index * 2^scale + displacement]`. -/
def code (destination : Fin 16) (index : Index) (scale : Fin 4) (displacement : BitVec 32) : List Nat :=
  [(rex true destination 0).toNat, 0x8d, (sibModRM destination).toNat, (scaledSib index scale).toNat] ++
    X86Bounds.little32 displacement

private theorem codeByte {image : NativeImage.View} {state : State} {base : BitVec 48} {start : Nat}
    (point : At image state base start) (inside : start ≤ image.size) {bytes : List Nat}
    (placed : Code image start bytes) (offset value : Nat) (found : bytes[offset]? = some value) :
    state.mem.get? ((address base.toInt (start + offset)).signExtend 52).toNat = some (.ofNat 8 value) := by
  have byte := point.bytes _ inside bytes placed offset value found
  rwa [point.relative_address start offset inside] at byte

private theorem loads_word {image : NativeImage.View} {state : State} {base : BitVec 48} {start : Nat}
    (point : At image state base start) (at4 : Nat) (inside : start + at4 + 4 ≤ image.size) {bytes : List Nat}
    (placed : Code image start bytes) (immediate : BitVec 32)
    (encoded : ∀ i : Fin 4, bytes[at4 + i.val]? = some (immediate.extractLsb' (8 * i.val) 8).toNat) :
    ∀ offset < 4, state.mem.get?
      ((address (address base.toInt (start + at4)).toInt offset).signExtend 52).toNat =
      some (immediate.extractLsb' (8 * offset) 8) := by
  intro offset fits
  rw [point.relative_address (start + at4) offset (by omega), Nat.add_assoc]
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using
    codeByte point (by omega) placed _ _ (encoded ⟨offset, fits⟩)

/-- **One placed LEA forms a scaled register plus a displacement**: at a placed point, the eight
bytes of `lea destination, [index * 2^scale + displacement]` run in one fetch, write
`index * 2^scale + displacement` (the displacement sign-extended) into the destination, change no
register but the destination and the instruction pointer, and continue after themselves. -/
theorem forms (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {state : State} {base : BitVec 48} {start : Nat}
    (point : At image state base start) (inside : start + 8 ≤ image.size)
    (destination : Fin 16) (index : Index) (scale : Fin 4) (displacement : BitVec 32)
    (bytes : Code image start (code destination index scale displacement))
    (offset : Word) (offsetKnown : lookup state index.register = some offset) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 1).run state = .ok () after ∧
      RegisterFrame {key destination, .rip} state after ∧
      lookup after destination = some (offset * BitVec.ofNat 64 (2 ^ scale.val) + displacement.signExtend 64) ∧
      Nonempty (At image after base (start + 8)) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  let origin := point.basis (by omega)
  let atDisp := address base.toInt (start + 4)
  let next := address base.toInt (start + 8)
  have beforeDisp : origin.next.toInt + 1 = atDisp.toInt := by
    change (address base.toInt (start + 3)).toInt + 1 = (address base.toInt (start + 4)).toInt
    rw [point.location _ (by omega), point.location _ (by omega)]
    omega
  have advance : atDisp.toInt + (4 : Fin 8).val = next.toInt := by
    change (address base.toInt (start + 4)).toInt + 4 = (address base.toInt (start + 8)).toInt
    rw [point.location _ (by omega), point.location _ inside]
    omega
  have present := loads_word point 4 inside bytes displacement (by intro i; fin_cases i <;> rfl)
  have effective := X86IndexedAddress.effective_scaled state destination index scale atDisp
    (address base.toInt start |>.signExtend 64) offset displacement point.mode.attributes
    (X86LegacyFetch.packet (0x8d#8)) (X86LegacyFetch.packet_address _)
    (by
      change (address base.toInt (start + 4)).toInt + 4 ≤ (2 ^ 47 : Int)
      rw [point.location _ (by omega)]
      have := point.upper
      omega)
    point.mode.segments point.mode.application point.rip present offsetKnown
  have ran := X86IndexedAddress.fetched (handlers other extra) vector state destination (scaledSib index scale)
    origin atDisp next (offset * BitVec.ofNat 64 (2 ^ scale.val) + displacement.signExtend 64) 4 beforeDisp
    advance effective point.quiet
    (by simpa only [origin, X86PlacedInstruction.At.basis, Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
      codeByte point (by omega) bytes 0 _ rfl)
    (codeByte point (by omega) bytes 1 0x8d rfl)
    (by
      have byte := codeByte point (by omega) bytes 2 _ rfl
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at byte
      exact byte)
    (by
      have byte := codeByte point (by omega) bytes 3 _ rfl
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at byte
      exact byte)
  let value := offset * BitVec.ofNat 64 (2 ^ scale.val) + displacement.signExtend 64
  let after := X86Move.putPointer (put state destination value) next
  have kept : RegisterFrame {key destination, .rip} state after :=
    ((put_frame _ _ _).trans (pointer_frame _ _)).mono (by intro register; simp)
  exact ⟨after, X86FuelPrefix.fetches_one _ _ ran, kept,
    by rw [show after = X86Move.putPointer _ _ from rfl, X86Move.lookup_putPointer, lookup_put_same],
    ⟨point.advance kept (by
      intro register member
      simp only [Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl
      · fin_cases destination <;> decide
      · decide) (X86FuelPrefix.pointer_rip _ _) point.flags
      ((kept.registers .rflags (by fin_cases destination <;> decide)).trans point.knownFlags)⟩⟩

/-! ## A base, a scaled index and a displacement -/

/-- ModRM byte of a mod-10 SIB operand, a 32-bit displacement after the SIB byte, with `destination`
in the reg field. -/
def displacedModRM (destination : Fin 16) : BitVec 8 := .ofNat 8 (128 + 8 * (destination.val % 8) + 4)

/-- `lea destination, [base + index * 2^scale + displacement]`. -/
def displacedCode (destination : Fin 16) (index : Index) (scale : Fin 4) (base : X86IndexedAddress.Base)
    (displacement : BitVec 32) : List Nat :=
  [(rex true destination 0).toNat, 0x8d, (displacedModRM destination).toNat,
    (X86IndexedAddress.basedSib index scale base).toNat] ++ X86Bounds.little32 displacement

private theorem displaced_modrm_fields (destination : Fin 16) :
    Functions._get_modr_m_r_m (displacedModRM destination) = (4#3) ∧
      Functions._get_modr_m_mod (displacedModRM destination) = (2#2) ∧
      Functions.reg_index (Functions._get_modr_m_reg (displacedModRM destination)) (rex true destination 0) (2#2) =
        BitVec.ofNat 4 destination.val ∧
      Functions.x86_decode_sib_p (displacedModRM destination) false = true := by
  revert destination
  decide +kernel

private theorem based_fields (destination : Fin 16) (index : Index) (scale : Fin 4) (base : X86IndexedAddress.Base) :
    Sail.BitVec.toNatInt (Functions.reg_index (Functions._get_sib_base (X86IndexedAddress.basedSib index scale base))
        (rex true destination 0) (0#2)) = (base.register.val : Int) ∧
      Functions.eq_bits_nat (Functions.reg_index (Functions._get_sib_index (X86IndexedAddress.basedSib index scale base))
        (rex true destination 0) (1#2)) 4 = false ∧
      Sail.BitVec.toNatInt (Functions.reg_index (Functions._get_sib_index (X86IndexedAddress.basedSib index scale base))
        (rex true destination 0) (1#2)) = (index.register.val : Int) ∧
      Sail.BitVec.toNatInt (Functions._get_sib_scale (X86IndexedAddress.basedSib index scale base)) = (scale.val : Int) := by
  have all : ∀ destination : Fin 16, ∀ i : Fin 8, ∀ distinct : i.val ≠ 4, ∀ scale : Fin 4,
      ∀ b : Fin 8, ∀ notFive : b.val ≠ 5,
      let index : Index := ⟨i, distinct⟩
      let base : X86IndexedAddress.Base := ⟨b, notFive⟩
      Sail.BitVec.toNatInt (Functions.reg_index (Functions._get_sib_base (X86IndexedAddress.basedSib index scale base))
          (rex true destination 0) (0#2)) = (base.register.val : Int) ∧
        Functions.eq_bits_nat (Functions.reg_index (Functions._get_sib_index (X86IndexedAddress.basedSib index scale base))
          (rex true destination 0) (1#2)) 4 = false ∧
        Sail.BitVec.toNatInt (Functions.reg_index (Functions._get_sib_index (X86IndexedAddress.basedSib index scale base))
          (rex true destination 0) (1#2)) = (index.register.val : Int) ∧
        Sail.BitVec.toNatInt (Functions._get_sib_scale (X86IndexedAddress.basedSib index scale base)) =
          (scale.val : Int) := by
    decide +kernel
  exact all destination index.val index.property scale base.val base.property

private theorem scaled_word (offset : Word) (scale : Fin 4) :
    BitVec.ofInt 64 (Functions.ash_left_int offset.toInt (scale.val : Int).toNat) =
      offset * BitVec.ofNat 64 (2 ^ scale.val) := by
  rw [Functions.ash_left_int]
  change BitVec.ofInt 64 (offset.toInt * (2 : Int) ^ scale.val) = _
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt]
  congr 1

/-- The effective address of a mod-10 SIB operand with a base and an index: the base, plus the index
scaled, plus the sign-extended 32-bit displacement read after the SIB byte, which it consumes. -/
theorem effective_displaced (state : State) (destination : Fin 16) (index : Index) (scale : Fin 4)
    (base : X86IndexedAddress.Base) (atDisp : BitVec 48) (pointer baseValue offset : Word)
    (displacement : BitVec 32) (attributes : Vector (BitVec 16) 6) (prefixes : BitVec 52)
    (addressOverride : Functions._get_prefixes_adr prefixes = (0#8))
    (upper : atDisp.toInt + 4 ≤ (2 ^ 47 : Int))
    (segments : state.regs.get? .seg_hidden_attrs = some attributes)
    (application : state.regs.get? .app_view = some true)
    (ip : state.regs.get? .rip = some pointer)
    (present : ∀ i < 4, state.mem.get? ((address atDisp.toInt i).signExtend 52).toNat =
      some (displacement.extractLsb' (8 * i) 8))
    (baseKnown : lookup state base.register = some baseValue)
    (offsetKnown : lookup state index.register = some offset) :
    (Functions.x86_effective_addr .Mode_64bit prefixes atDisp (rex true destination 0) (4#3) (2#2)
      (X86IndexedAddress.basedSib index scale base) (0#3)).run state =
      .ok (baseValue + offset * BitVec.ofNat 64 (2 ^ scale.val) + displacement.signExtend 64, (4 : Int)) state := by
  have fields := based_fields destination index scale base
  unfold Functions.x86_effective_addr
  rw [addressOverride]
  simp only [show Functions.select_address_size .Mode_64bit (some prefixes) = (pure 8 : SailM Int) by
    simp [Functions.select_address_size, Functions.in_64bit_mode, addressOverride],
    pure_bind, show ((2 : Int) == 8) = false from rfl, Bool.false_eq_true, ite_false]
  unfold Functions.x86_effective_addr_32_64 Functions.x86_effective_addr_from_sib
  simp only [show Functions.eq_bits_nat (2#2) 0 = false from rfl, show Functions.eq_bits_nat (2#2) 1 = false from rfl,
    show Functions.eq_bits_nat (2#2) 2 = true from rfl, show Functions.eq_bits_nat (4#3) 4 = true from rfl,
    show Functions.select_address_size .Mode_64bit none = (pure 8 : SailM Int) from rfl,
    show Int.toNat (8 : Int) = 8 from rfl, Bool.false_eq_true, ite_false, ite_true, pure_bind, bind_assoc]
  rw [show Sail.BitVec.signExtend atDisp 64 = atDisp.signExtend 64 from rfl, run_bind,
    X86ReadWords.signed_displacement_exact state atDisp attributes pointer displacement upper segments application ip
      present]
  dsimp only
  simp only [Functions.in_64bit_mode, ite_true, fields.1, run_bind]
  rw [rgfi_exact state base.register baseValue baseKnown]
  dsimp only
  simp only [fields.2.1, Bool.false_eq_true, ite_false, fields.2.2.1]
  simp only [run_pure]
  rw [rgfi_exact state index.register offset offsetKnown]
  dsimp only
  rw [fields.2.2.2, ite_eq_right (by decide : ¬ ((103#8) == (0#8)) = true)]
  simp only [X86Alu.bits_of_int_eq, BitVec.ofInt_add, BitVec.ofInt_toInt, scaled_word]

private theorem consumed_bits (consumed : Fin 8) :
    Sail.BitVec.zeroExtend (Functions.bits_of_int (consumed.val : Int) 3) 48 = BitVec.ofNat 48 consumed.val ∧
      (BitVec.ofNat 48 consumed.val).toInt = consumed.val := by
  revert consumed
  decide +kernel

/-- LEA of a mod-10 SIB operand into `destination`, given its effective address. -/
theorem displaced_handler (state : State) (destination : Fin 16) (sib : BitVec 8) (start atByte next : BitVec 48)
    (prefixes : BitVec 52) (value : Word) (consumed : Fin 8)
    (effective : (Functions.x86_effective_addr .Mode_64bit prefixes atByte (rex true destination 0) (4#3) (2#2) sib
      (0#3)).run state = .ok (value, (consumed.val : Int)) state)
    (advance : atByte.toInt + consumed.val = next.toInt)
    (length : Functions.check_instruction_length start next (0#3) = none)
    (quiet : state.regs.get? .log_register_writes = some false) :
    (Functions.x86_lea .Mode_64bit start atByte prefixes (rex true destination 0) (0x8d#8)
      (displacedModRM destination) sib).run state =
      .ok () (X86Move.putPointer (put state destination value) next) := by
  have fields := displaced_modrm_fields destination
  have bits := consumed_bits consumed
  unfold Functions.x86_lea
  rw [X86Move.operand_size64 destination 0 prefixes]
  simp only [pure_bind, show Functions.check_range 2 8 8 = (pure 8 : SailM Int) from rfl]
  rw [fields.1, fields.2.1, run_bind, effective]
  dsimp only
  rw [bits.1, run_bind, X86PrefixRead.add_pointer_checked state atByte _ next (by rw [bits.2]; exact advance)]
  dsimp only
  rw [length, ite_eq_right (by decide : ¬Functions.is_some (none : Option Int) = true)]
  have roundtrip : Functions.sail_mask 64 (Functions.trunc_signed 8 value) = value := by
    unfold Functions.trunc_signed Functions.sail_mask Functions.sail_mask_signed
    simp [Sail.BitVec.truncate]
  rw [show Int.toNat (8 : Int) = 8 from rfl, roundtrip, show Functions.bits_of_int 8 4 = (8#4) from rfl,
    fields.2.2.1, run_bind, X86QwordLoad.write_destination64 state destination 0 value quiet]
  apply X86Move.write_pointer64
  simpa only [diagnostic_put] using quiet

/-- The one-byte dispatch of LEA with a memory operand of mod 10. -/
theorem displaced_dispatch (other : OtherOpcodeHandlers) (rexByte modrm sib : BitVec 8) (start temp : BitVec 48)
    (memoryOperand : Functions._get_modr_m_mod modrm = (2#2)) :
    letI : OtherOpcodeHandlers := X86PreparedLea.linked other
    Functions.one_byte_opcode_execute .Mode_64bit start temp (X86LegacyFetch.packet (0x8d#8)) rexByte (0x8d#8)
        modrm sib =
      Functions.x86_lea .Mode_64bit start temp (X86LegacyFetch.packet (0x8d#8)) rexByte (0x8d#8) modrm sib := by
  let : OtherOpcodeHandlers := X86PreparedLea.linked other
  have step : Functions.one_byte_opcode_execute .Mode_64bit start temp (X86LegacyFetch.packet (0x8d#8)) rexByte
      (0x8d#8) modrm sib =
      (do
        if ((Functions._get_modr_m_mod modrm == 0b11#2) ||
            (0xF0#8 == Functions._get_prefixes_lck (X86LegacyFetch.packet (0x8d#8))))
        then Functions.x86_fault "(:UD)" else pure ()
        Functions.x86_lea .Mode_64bit start temp (X86LegacyFetch.packet (0x8d#8)) rexByte (0x8d#8) modrm sib) := rfl
  rw [step, memoryOperand]
  simp only [show ((2#2 : BitVec 2) == 0b11#2) = false from rfl,
    show (0xF0#8 == Functions._get_prefixes_lck (X86LegacyFetch.packet (0x8d#8))) = false from by decide,
    Bool.false_or, Bool.false_eq_true, ite_false]

/-- The fetched LEA with a mod-10 SIB operand: REX.W with `destination`'s R bit, `8d`, the ModRM, the
SIB byte, then the four displacement bytes. -/
theorem displaced_fetched (other : OtherOpcodeHandlers) (vector : VectorOpcodeHandlers) (state : State)
    (destination : Fin 16) (sib : BitVec 8) (origin : X86LegacyFetch.Basis state) (atByte next : BitVec 48)
    (value : Word) (beforeByte : origin.next.toInt + 1 = atByte.toInt) (advance : atByte.toInt + 4 = next.toInt)
    (effective : (Functions.x86_effective_addr .Mode_64bit (X86LegacyFetch.packet (0x8d#8)) atByte
      (rex true destination 0) (4#3) (2#2) sib (0#3)).run state = .ok (value, (4 : Int)) state)
    (quiet : state.regs.get? .log_register_writes = some false)
    (rexByte : state.mem.get? (origin.address.signExtend 52).toNat = some (rex true destination 0))
    (opcodeByte : state.mem.get? (origin.opcodeAddress.signExtend 52).toNat = some (0x8d#8))
    (modrmByte : state.mem.get? (origin.modrmAddress.signExtend 52).toNat = some (displacedModRM destination))
    (sibByte : state.mem.get? (origin.next.signExtend 52).toNat = some sib) :
    letI : OtherOpcodeHandlers := X86PreparedLea.linked other
    letI : VectorOpcodeHandlers := vector
    (Functions.x86_fetch_decode_execute ()).run state =
      .ok () (X86Move.putPointer (put state destination value) next) := by
  let : OtherOpcodeHandlers := X86PreparedLea.linked other
  let : VectorOpcodeHandlers := vector
  have shape : X86LegacyFetch.RegularOpcode (0x8d#8) := (X86LegacyFetch.checkOpcode_iff _).mp (by decide +kernel)
  rw [X86SibStore.fetch_to_dispatch_sib (0x8d#8) shape true state origin atByte destination 0
    (displacedModRM destination) sib (displaced_modrm_fields destination).2.2.2 beforeByte rexByte opcodeByte
    modrmByte sibByte]
  rw [displaced_dispatch other _ _ _ _ _ (displaced_modrm_fields destination).2.1]
  have length : Functions.check_instruction_length origin.address next (0#3) = none := by
    apply X86FrameLoad.length_from_distance _ _ 8 (by omega)
    have := origin.step3
    have := origin.step2
    omega
  exact displaced_handler state destination sib origin.address atByte next (X86LegacyFetch.packet (0x8d#8)) value 4
    effective advance length quiet

/-- **One placed LEA forms a base plus a scaled index plus a displacement**: at a placed point, the
eight bytes of `lea destination, [base + index * 2^scale + displacement]` run in one fetch, write
`base + index * 2^scale + displacement` (the displacement sign-extended) into the destination, change
no register but the destination and the instruction pointer, and continue after themselves. -/
theorem forms_displaced (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {state : State} {base : BitVec 48} {start : Nat}
    (point : At image state base start) (inside : start + 8 ≤ image.size)
    (destination : Fin 16) (index : Index) (scale : Fin 4) (baseRegister : X86IndexedAddress.Base)
    (displacement : BitVec 32)
    (bytes : Code image start (displacedCode destination index scale baseRegister displacement))
    (baseValue offset : Word) (baseKnown : lookup state baseRegister.register = some baseValue)
    (offsetKnown : lookup state index.register = some offset) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 1).run state = .ok () after ∧
      RegisterFrame {key destination, .rip} state after ∧
      lookup after destination =
        some (baseValue + offset * BitVec.ofNat 64 (2 ^ scale.val) + displacement.signExtend 64) ∧
      Nonempty (At image after base (start + 8)) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  let origin := point.basis (by omega)
  let atDisp := address base.toInt (start + 4)
  let next := address base.toInt (start + 8)
  have beforeDisp : origin.next.toInt + 1 = atDisp.toInt := by
    change (address base.toInt (start + 3)).toInt + 1 = (address base.toInt (start + 4)).toInt
    rw [point.location _ (by omega), point.location _ (by omega)]
    omega
  have advance : atDisp.toInt + 4 = next.toInt := by
    change (address base.toInt (start + 4)).toInt + 4 = (address base.toInt (start + 8)).toInt
    rw [point.location _ (by omega), point.location _ inside]
    omega
  have present := loads_word point 4 inside bytes displacement (by intro i; fin_cases i <;> rfl)
  have effective := effective_displaced state destination index scale baseRegister atDisp
    (address base.toInt start |>.signExtend 64) baseValue offset displacement point.mode.attributes
    (X86LegacyFetch.packet (0x8d#8)) (X86LegacyFetch.packet_address _)
    (by
      change (address base.toInt (start + 4)).toInt + 4 ≤ (2 ^ 47 : Int)
      rw [point.location _ (by omega)]
      have := point.upper
      omega)
    point.mode.segments point.mode.application point.rip present baseKnown offsetKnown
  have ran := displaced_fetched (handlers other extra) vector state destination
    (X86IndexedAddress.basedSib index scale baseRegister) origin atDisp next
    (baseValue + offset * BitVec.ofNat 64 (2 ^ scale.val) + displacement.signExtend 64) beforeDisp advance effective
    point.quiet
    (by simpa only [origin, X86PlacedInstruction.At.basis, Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
      codeByte point (by omega) bytes 0 _ rfl)
    (codeByte point (by omega) bytes 1 0x8d rfl)
    (by
      have byte := codeByte point (by omega) bytes 2 _ rfl
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at byte
      exact byte)
    (by
      have byte := codeByte point (by omega) bytes 3 _ rfl
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at byte
      exact byte)
  let value := baseValue + offset * BitVec.ofNat 64 (2 ^ scale.val) + displacement.signExtend 64
  let after := X86Move.putPointer (put state destination value) next
  have kept : RegisterFrame {key destination, .rip} state after :=
    ((put_frame _ _ _).trans (pointer_frame _ _)).mono (by intro register; simp)
  exact ⟨after, X86FuelPrefix.fetches_one _ _ ran, kept,
    by rw [show after = X86Move.putPointer _ _ from rfl, X86Move.lookup_putPointer, lookup_put_same],
    ⟨point.advance kept (by
      intro register member
      simp only [Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl
      · fin_cases destination <;> decide
      · decide) (X86FuelPrefix.pointer_rip _ _) point.flags
      ((kept.registers .rflags (by fin_cases destination <;> decide)).trans point.knownFlags)⟩⟩

end Mettapedia.Machines.TIsa.X86PlacedAddress
