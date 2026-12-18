module

public import Mettapedia.Machines.TIsa.PreparedFrameAccess
public import Mettapedia.Machines.TIsa.WritePolicy
public import Mettapedia.Machines.TIsa.WordEffects

/-!
# Room after a formed pointer

ADDR checks its indexed pointer `e = pointer + index * 2^scale` and its displaced
result `e + displacement` separately, each inside the region. With displacement
`-S`, the checked `e` is the end of `S` bytes after the result, so a successful
ADDR leaves room `S` after the pointer it forms, with or without an index. The
check of the displaced target alone gives no room; the check of `e` does.

Frame formation decides a windowed check. One ADDR whose index carries
`offset + S` and whose displacement is `-S`, and the pair that forms the end
`P + S` and then takes `S` back, each succeed exactly when `[P, P + S]` lies in
the region, for `P = pointer + offset`, and both form `P`. With `S = 0` the
windowed check is the plain formation check. A prepared frame formed either way
satisfies the frame layout: the capability's mode, base alignment and
representable end are premises, while the frame's extent and its pointer are
established by the formation.

Through a pointer with room `S`, a qword access at displacement `o` with
`0 ≤ o` and `o + 8 ≤ S` satisfies the access law, at any alignment, so the
access check of the semantics passes and the access is the read or write of
that word. With `B` bytes known before the pointer, `-B ≤ o` suffices.

Room facts record, for some registers, a region and its bytes on both sides of
the register's value: `before` bytes before it and `room` bytes from it. Any
successful ADDR with displacement `d` leaves `-d` bytes of room. Without an
index, from a register with a fact, a displacement with `0 ≤ d ≤ room` or
`-before ≤ d < 0` passes both checks of ADDR, so it needs no check, and moves
the fact by `d`. An indexed ADDR from `c` bytes after the region's base, under
the check `pointer + index * 2^scale + max 0 (d + ext) ≤ stop`, passes both
checks and leaves `c + d` bytes before its result and `max (-d) ext` of room. A
move that copies its word copies the source's fact, any other write of the
register forgets it, and no word instruction changes a capability. At a merge
the smaller number of bytes on each side survives, and a bounded loop forgets
the fact of every register it may write. Facts true before a statement give the
facts through it in every state the statement continues with.

Inside a loop, the states at which `WordExecution.loop` starts its body are the
iteration starts; the loop consults its body only there. Facts true where a loop
is entered hold at every iteration start, and after the loop, when the index has
no fact and either the body never writes a fact register, or one run of the body
gives the facts back by the analysis, as when it forms a clobbered pointer again.
A load through a register with a fact, within its room, then passes the access
check at every iteration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.AddressWindow

open SourceSyntax WordExecution PreparedFrameAccess

/-! ## Room -/

/-- `pointer` lies in `range` with at least `room` bytes after it inside `range`. -/
def HasRoom (range : ByteRange) (pointer room : Nat) : Prop :=
  range.base ≤ pointer ∧ pointer + room ≤ range.stop

instance (range : ByteRange) (pointer room : Nat) : Decidable (HasRoom range pointer room) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem HasRoom.mono {range : ByteRange} {pointer room smaller : Nat}
    (roomy : HasRoom range pointer room) (le : smaller ≤ room) : HasRoom range pointer smaller :=
  ⟨roomy.1, by have := roomy.2; omega⟩

/-- The bytes a capability grants, as ADDR and the access check read them. -/
def granted (cap : Capability) : ByteRange := ⟨cap.base.toNat, cap.length.toNat⟩

/-! ## Room after ADDR -/

/-- A checked displacement of `-room` leaves `room` bytes after its result: the checked
pointer is their end. -/
theorem checked_negative_room (range : ByteRange) (pointer room result : Nat)
    (formed : checkedAddress? range pointer 0 0 (-(room : Int)) = some result) :
    HasRoom range result room ∧ result + room = pointer := by
  obtain ⟨admitted, rfl⟩ := (checkedAddress?_iff range pointer 0 0 result _).mp formed
  rcases admitted with ⟨_, _, upper, _, _, _, _, _, nonnegative, _, lower, _⟩
  simp only [addressTarget, addressSum, Nat.zero_mul, Nat.add_zero] at nonnegative lower ⊢
  exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- Every successful ADDR leaves `-displacement` bytes after its result, because the indexed
pointer is checked before it is displaced. A nonnegative displacement leaves no room. -/
theorem address_room (range : ByteRange) (pointer index scale result : Nat) (displacement : Int)
    (formed : MemoryInstructions.address? range pointer index scale displacement = some result) :
    HasRoom range result (-displacement).toNat := by
  obtain ⟨intermediate, _, second⟩ :=
    (MemoryInstructions.address?_iff range pointer index scale result displacement).mp formed
  obtain ⟨admitted, rfl⟩ :=
    (checkedAddress?_iff range intermediate 0 0 result displacement).mp second
  rcases admitted with ⟨_, _, upper, _, _, _, _, _, nonnegative, _, lower, below⟩
  simp only [addressTarget, addressSum, Nat.zero_mul, Nat.add_zero] at nonnegative lower below ⊢
  exact ⟨by omega, by omega⟩

/-- The room law: an ADDR with displacement `-room`, with or without an index, forms a
pointer with `room` bytes after it in the region. -/
theorem address_negative_room (range : ByteRange) (pointer index scale room result : Nat)
    (formed : MemoryInstructions.address? range pointer index scale (-(room : Int)) = some result) :
    HasRoom range result room := by
  have general := address_room range pointer index scale result _ formed
  rwa [show (-(-(room : Int))).toNat = room by omega] at general

/-! ## Room on both sides -/

/-- `[pointer - before, pointer + room)` lies in `range`: the range has `before` bytes before
the pointer and `room` bytes from it. -/
def Spans (range : ByteRange) (pointer before room : Nat) : Prop :=
  range.base + before ≤ pointer ∧ pointer + room ≤ range.stop

instance (range : ByteRange) (pointer before room : Nat) :
    Decidable (Spans range pointer before room) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem Spans.mono {range : ByteRange} {pointer before room fewer smaller : Nat}
    (spans : Spans range pointer before room) (fewerLe : fewer ≤ before)
    (smallerLe : smaller ≤ room) : Spans range pointer fewer smaller :=
  ⟨by have := spans.1; omega, by have := spans.2; omega⟩

theorem Spans.hasRoom {range : ByteRange} {pointer before room : Nat}
    (spans : Spans range pointer before room) : HasRoom range pointer room :=
  ⟨by have := spans.1; omega, spans.2⟩

theorem spans_zero_iff (range : ByteRange) (pointer room : Nat) :
    Spans range pointer 0 room ↔ HasRoom range pointer room :=
  ⟨fun spans => spans.hasRoom, fun roomy => ⟨by have := roomy.1; omega, roomy.2⟩⟩

/-- Any successful ADDR: its result has no known bytes before it and `-displacement` bytes of
room, which is room `b` for a displacement `-b`. -/
theorem address_spans (range : ByteRange) (pointer index scale result : Nat)
    (displacement : Int)
    (formed : MemoryInstructions.address? range pointer index scale displacement = some result) :
    Spans range result 0 (-displacement).toNat :=
  (spans_zero_iff _ _ _).mpr (address_room range pointer index scale result displacement formed)

/-- A successful ADDR without an index displaces the pointer itself, inside the range. -/
theorem unindexed_address (range : ByteRange) (pointer scale result : Nat) (displacement : Int)
    (formed : MemoryInstructions.address? range pointer 0 scale displacement = some result) :
    (result : Int) = pointer + displacement ∧ range.base ≤ result ∧ result ≤ range.stop := by
  obtain ⟨intermediate, first, second⟩ :=
    (MemoryInstructions.address?_iff range pointer 0 scale result displacement).mp formed
  obtain ⟨-, rfl⟩ := (checkedAddress?_iff range pointer 0 scale intermediate 0).mp first
  obtain ⟨⟨_, _, _, _, _, _, _, _, nonnegative, _, lower, upper⟩, rfl⟩ :=
    (checkedAddress?_iff _ _ 0 0 result displacement).mp second
  simp only [addressTarget, addressSum, Nat.zero_mul, Nat.add_zero] at nonnegative lower upper ⊢
  exact ⟨by omega, by omega, by omega⟩

/-- Moving forward within the room: without an index, from a pointer with `before` bytes
before it and `room` bytes of room, a displacement `d ≤ room` passes both checks of ADDR, and
the result has `before + d` bytes before it and `room - d` of room. -/
theorem forward_within_room (range : ByteRange) (pointer before room scale forward : Nat)
    (fits : range.stop < 2 ^ 64) (spans : Spans range pointer before room)
    (scaleSmall : scale ≤ 3) (small : forward < 2 ^ 31) (within : forward ≤ room) :
    checkedAddress? range pointer 0 scale 0 = some pointer ∧
      checkedAddress? range pointer 0 0 forward = some (pointer + forward) ∧
      MemoryInstructions.address? range pointer 0 scale forward = some (pointer + forward) ∧
      Spans range (pointer + forward) (before + forward) (room - forward) := by
  obtain ⟨lower, ending⟩ := spans
  have valid : range.valid64 = true := decide_eq_true ⟨by omega, by omega⟩
  have first : checkedAddress? range pointer 0 scale 0 = some pointer := by
    apply (checkedAddress?_iff _ _ _ _ _ _).mpr
    refine ⟨⟨valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      (try simp only [addressTarget, addressSum, Nat.zero_mul, Nat.add_zero]) <;> omega
  have second : checkedAddress? range pointer 0 0 forward = some (pointer + forward) := by
    apply (checkedAddress?_iff _ _ _ _ _ _).mpr
    refine ⟨⟨valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      (try simp only [addressTarget, addressSum, Nat.zero_mul, Nat.add_zero]) <;> omega
  exact ⟨first, second, (MemoryInstructions.address?_iff _ _ _ _ _ _).mpr ⟨_, first, second⟩,
    by omega, by omega⟩

/-- Moving back within the bytes before: without an index, from a pointer with `before` bytes
before it and `room` bytes of room, a displacement `-b` with `b ≤ before` passes both checks of
ADDR, and the result has `before - b` bytes before it and `room + b` of room. -/
theorem backward_within_before (range : ByteRange) (pointer before room scale back : Nat)
    (fits : range.stop < 2 ^ 64) (spans : Spans range pointer before room)
    (scaleSmall : scale ≤ 3) (small : back ≤ 2 ^ 31) (within : back ≤ before) :
    checkedAddress? range pointer 0 scale 0 = some pointer ∧
      checkedAddress? range pointer 0 0 (-(back : Int)) = some (pointer - back) ∧
      MemoryInstructions.address? range pointer 0 scale (-(back : Int)) =
        some (pointer - back) ∧
      Spans range (pointer - back) (before - back) (room + back) := by
  obtain ⟨lower, ending⟩ := spans
  have valid : range.valid64 = true := decide_eq_true ⟨by omega, by omega⟩
  have first : checkedAddress? range pointer 0 scale 0 = some pointer := by
    apply (checkedAddress?_iff _ _ _ _ _ _).mpr
    refine ⟨⟨valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      (try simp only [addressTarget, addressSum, Nat.zero_mul, Nat.add_zero]) <;> omega
  have second : checkedAddress? range pointer 0 0 (-(back : Int)) = some (pointer - back) := by
    apply (checkedAddress?_iff _ _ _ _ _ _).mpr
    refine ⟨⟨valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      (try simp only [addressTarget, addressSum, Nat.zero_mul, Nat.add_zero]) <;> omega
  exact ⟨first, second, (MemoryInstructions.address?_iff _ _ _ _ _ _).mpr ⟨_, first, second⟩,
    by omega, by omega⟩

/-- The extent rule. An indexed ADDR from a pointer with `before` bytes before it, with
displacement `d` and `before + d ≥ 0`, under the extent check
`pointer + index * 2^scale + max 0 (d + ext) ≤ stop`: both checks of ADDR pass, and the result
has `before + d` bytes before it and `max (-d) ext` bytes of room, which is `ext` when
`d ≥ 0`. -/
theorem indexed_extent (range : ByteRange) (pointer index scale before ext : Nat)
    (displacement : Int) (fits : range.stop < 2 ^ 64) (scaleSmall : scale ≤ 3)
    (lowest : -(2 ^ 31 : Int) ≤ displacement) (highest : displacement < 2 ^ 31)
    (lower : range.base + before ≤ pointer) (reach : 0 ≤ (before : Int) + displacement)
    (checked : ((pointer + index * 2 ^ scale : Nat) : Int) + max 0 (displacement + ext) ≤
      range.stop) :
    MemoryInstructions.address? range pointer index scale displacement =
        some (((pointer + index * 2 ^ scale : Nat) : Int) + displacement).toNat ∧
      Spans range (((pointer + index * 2 ^ scale : Nat) : Int) + displacement).toNat
        ((before : Int) + displacement).toNat (max (-displacement).toNat ext) := by
  obtain ⟨offset, scaled⟩ : ∃ offset, index * 2 ^ scale = offset := ⟨_, rfl⟩
  rw [scaled] at checked ⊢
  have valid : range.valid64 = true := decide_eq_true ⟨by omega, by omega⟩
  have first : checkedAddress? range pointer index scale 0 = some (pointer + offset) := by
    apply (checkedAddress?_iff _ _ _ _ _ _).mpr
    refine ⟨⟨valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      (try simp only [addressTarget, addressSum, scaled]) <;> omega
  have second : checkedAddress? range (pointer + offset) 0 0 displacement =
      some (((pointer + offset : Nat) : Int) + displacement).toNat := by
    apply (checkedAddress?_iff _ _ _ _ _ _).mpr
    refine ⟨⟨valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      (try simp only [addressTarget, addressSum, Nat.zero_mul, Nat.add_zero]) <;> omega
  exact ⟨(MemoryInstructions.address?_iff _ _ _ _ _ _).mpr ⟨_, first, second⟩, by omega,
    by omega⟩

/-! ## The windowed check decided by frame formation -/

/-- `[pointer, pointer + room]` lies in the range, and its end is a representable address. -/
def WindowAdmitted (range : ByteRange) (pointer room : Nat) : Prop :=
  range.valid64 = true ∧ pointer + room < 2 ^ 64 ∧ HasRoom range pointer room

instance (range : ByteRange) (pointer room : Nat) :
    Decidable (WindowAdmitted range pointer room) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The windowed check: the pointer itself, when `room` bytes after it lie in the range. -/
def checkedWindow? (range : ByteRange) (pointer room : Nat) : Option Nat :=
  if WindowAdmitted range pointer room then some pointer else none

theorem checkedWindow?_iff (range : ByteRange) (pointer room result : Nat) :
    checkedWindow? range pointer room = some result ↔
      WindowAdmitted range pointer room ∧ result = pointer := by
  unfold checkedWindow?
  by_cases admitted : WindowAdmitted range pointer room
  · rw [ite_eq_left admitted]
    exact ⟨fun same => ⟨admitted, (Option.some.inj same).symm⟩, fun ⟨_, same⟩ => by rw [same]⟩
  · rw [ite_eq_right admitted]
    exact ⟨fun impossible => (by cases impossible), fun ⟨window, _⟩ => absurd window admitted⟩

/-- Less room is admitted wherever more room is. -/
theorem checkedWindow?_antitone {range : ByteRange} {pointer room smaller result : Nat}
    (formed : checkedWindow? range pointer room = some result) (le : smaller ≤ room) :
    checkedWindow? range pointer smaller = some result := by
  obtain ⟨⟨valid, representable, roomy⟩, rfl⟩ := (checkedWindow?_iff _ _ _ _).mp formed
  exact (checkedWindow?_iff _ _ _ _).mpr ⟨⟨valid, by omega, roomy.mono le⟩, rfl⟩

/-- One ADDR whose index carries `offset + room` and whose displacement is `-room` decides
the windowed check of `pointer + offset`, and forms that pointer. -/
theorem single_formation_eq (range : ByteRange) (pointer offset room : Nat)
    (lower : range.base ≤ pointer) (small : room ≤ 2 ^ 31) :
    MemoryInstructions.address? range pointer (offset + room) 0 (-(room : Int)) =
      checkedWindow? range (pointer + offset) room := by
  unfold checkedWindow?
  by_cases window : WindowAdmitted range (pointer + offset) room
  · rw [ite_eq_left window]
    obtain ⟨valid, representable, _, ending⟩ := window
    apply (MemoryInstructions.address?_iff _ _ _ _ _ _).mpr
    refine ⟨pointer + offset + room, ?_, ?_⟩
    · apply (checkedAddress?_iff _ _ _ _ _ _).mpr
      refine ⟨⟨valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        (try simp only [addressTarget, addressSum, pow_zero, Nat.mul_one]) <;> omega
    · apply (checkedAddress?_iff _ _ _ _ _ _).mpr
      refine ⟨⟨valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        (try simp only [addressTarget, addressSum, pow_zero, Nat.mul_one,
          Nat.add_zero]) <;> omega
  · rw [ite_eq_right window]
    cases formed : MemoryInstructions.address? range pointer (offset + room) 0 (-(room : Int)) with
    | none => rfl
    | some result =>
      exfalso
      apply window
      obtain ⟨intermediate, first, -⟩ := (MemoryInstructions.address?_iff _ _ _ _ _ _).mp formed
      obtain ⟨⟨valid, _, _, _, _, _, _, _, _, bound, _, upper⟩, -⟩ :=
        (checkedAddress?_iff _ _ _ _ _ _).mp first
      simp only [addressTarget, addressSum, pow_zero, Nat.mul_one] at bound upper
      exact ⟨valid, by omega, by omega, by omega⟩

/-- The first ADDR of the pair forms the end `pointer + offset + room` of the window exactly
when the window is admitted. -/
theorem formation_end_eq (range : ByteRange) (pointer offset room : Nat)
    (lower : range.base ≤ pointer) (small : room < 2 ^ 31) :
    MemoryInstructions.address? range pointer offset 0 room =
      (checkedWindow? range (pointer + offset) room).map (· + room) := by
  unfold checkedWindow?
  by_cases window : WindowAdmitted range (pointer + offset) room
  · rw [ite_eq_left window]
    obtain ⟨valid, representable, _, ending⟩ := window
    apply (MemoryInstructions.address?_iff _ _ _ _ _ _).mpr
    refine ⟨pointer + offset, ?_, ?_⟩
    · apply (checkedAddress?_iff _ _ _ _ _ _).mpr
      refine ⟨⟨valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        (try simp only [addressTarget, addressSum, pow_zero, Nat.mul_one]) <;> omega
    · apply (checkedAddress?_iff _ _ _ _ _ _).mpr
      refine ⟨⟨valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        (try simp only [addressTarget, addressSum, pow_zero, Nat.mul_one,
          Nat.add_zero]) <;> omega
  · rw [ite_eq_right window]
    cases formed : MemoryInstructions.address? range pointer offset 0 (room : Int) with
    | none => rfl
    | some result =>
      exfalso
      apply window
      obtain ⟨intermediate, first, second⟩ :=
        (MemoryInstructions.address?_iff _ _ _ _ _ _).mp formed
      obtain ⟨⟨valid, _, _, _, _, _, _, _, _, _, _, _⟩, rfl⟩ :=
        (checkedAddress?_iff _ _ _ _ _ _).mp first
      obtain ⟨⟨_, _, _, _, _, _, _, _, _, bound, _, upper⟩, -⟩ :=
        (checkedAddress?_iff _ _ _ _ _ _).mp second
      simp only [addressTarget, addressSum, pow_zero, Nat.mul_one,
        Nat.add_zero] at bound upper
      exact ⟨valid, by omega, by omega, by omega⟩

/-- From the end of an admitted window, the ADDR taking `room` back forms its start. -/
theorem formation_back (range : ByteRange) (pointer room : Nat)
    (window : WindowAdmitted range pointer room) (small : room ≤ 2 ^ 31) :
    MemoryInstructions.address? range (pointer + room) 0 0 (-(room : Int)) = some pointer := by
  obtain ⟨valid, representable, lower, ending⟩ := window
  apply (MemoryInstructions.address?_iff _ _ _ _ _ _).mpr
  refine ⟨pointer + room, ?_, ?_⟩
  · apply (checkedAddress?_iff _ _ _ _ _ _).mpr
    refine ⟨⟨valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      (try simp only [addressTarget, addressSum, pow_zero, Nat.mul_one,
        Nat.add_zero]) <;> omega
  · apply (checkedAddress?_iff _ _ _ _ _ _).mpr
    refine ⟨⟨valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      (try simp only [addressTarget, addressSum, pow_zero, Nat.mul_one,
        Nat.add_zero]) <;> omega

/-- The pair that forms the end of the window and then takes `room` back decides the same
windowed check as the single ADDR, and forms the same pointer. -/
theorem paired_formation_eq (range : ByteRange) (pointer offset room : Nat)
    (lower : range.base ≤ pointer) (small : room < 2 ^ 31) :
    (MemoryInstructions.address? range pointer offset 0 room).bind
        (fun ending => MemoryInstructions.address? range ending 0 0 (-(room : Int))) =
      checkedWindow? range (pointer + offset) room := by
  rw [formation_end_eq range pointer offset room lower small]
  cases windowed : checkedWindow? range (pointer + offset) room with
  | none => rfl
  | some formed =>
    obtain ⟨window, rfl⟩ := (checkedWindow?_iff _ _ _ _).mp windowed
    exact formation_back range _ room window (by omega)

/-- With no room, the windowed check is the plain ADDR check of the formed pointer. -/
theorem window_zero_is_formation (range : ByteRange) (pointer offset : Nat)
    (lower : range.base ≤ pointer) :
    MemoryInstructions.address? range pointer offset 0 0 =
      checkedWindow? range (pointer + offset) 0 := by
  simpa using single_formation_eq range pointer offset 0 lower (Nat.zero_le _)

/-- An admitted window gives its pointer the room. -/
theorem checkedWindow?_room {range : ByteRange} {pointer room result : Nat}
    (formed : checkedWindow? range pointer room = some result) :
    result = pointer ∧ HasRoom range pointer room ∧ pointer + room < 2 ^ 64 := by
  obtain ⟨⟨_, representable, roomy⟩, rfl⟩ := (checkedWindow?_iff _ _ _ _).mp formed
  exact ⟨rfl, roomy, representable⟩

namespace Controls

/-- The target check alone gives no room. The indexed pointer `120` lies past the end of
`[100, 116)`; the displaced target `112` is inside, without `8` bytes after it. ADDR checks
the indexed pointer and refuses. -/
theorem target_check_alone_gives_no_room :
    checkedAddress? ⟨100, 16⟩ 100 20 0 (-8) = some 112 ∧ ¬HasRoom ⟨100, 16⟩ 112 8 ∧
      MemoryInstructions.address? ⟨100, 16⟩ 100 20 0 (-8) = none := by decide

/-- A positive displacement says nothing about the room after the result: this one forms
the end of the region. -/
theorem positive_displacement_leaves_no_room :
    MemoryInstructions.address? ⟨64, 16⟩ 72 0 0 8 = some 80 ∧ ¬HasRoom ⟨64, 16⟩ 80 1 := by
  decide

/-- A frame exactly at the end of `[64, 80)` with eight bytes of room: both formations
refuse, while the plain formation of the same pointer succeeds. -/
theorem formations_refuse_the_end :
    MemoryInstructions.address? ⟨64, 16⟩ 64 (16 + 8) 0 (-8) = none ∧
    (MemoryInstructions.address? ⟨64, 16⟩ 64 16 0 8).bind
        (fun ending => MemoryInstructions.address? ⟨64, 16⟩ ending 0 0 (-8)) = none ∧
    MemoryInstructions.address? ⟨64, 16⟩ 64 16 0 0 = some 80 := by decide

/-- A frame of four metadata words and five slots, `72` bytes at offset `16` of `[64, 320)`:
both formations admit it and form `80`. -/
theorem frame_formations_admit :
    MemoryInstructions.address? ⟨64, 256⟩ 64 (16 + 72) 0 (-72) = some 80 ∧
    (MemoryInstructions.address? ⟨64, 256⟩ 64 16 0 72).bind
        (fun ending => MemoryInstructions.address? ⟨64, 256⟩ ending 0 0 (-72)) = some 80 := by
  decide

end Controls

/-! ## The ADDR step of the word semantics -/

/-- The ADDR step on a present capability forms its pointer with `address?` over the bytes
the capability grants. -/
theorem address_step (state : State) (region : Region) (dst base : Reg) (index : Option Reg)
    (scale : Fin 4) (displacement : BitVec 32) (live : (state.regions region).mode ≠ .absent) :
    instruction state (.address region dst base index scale displacement) =
      match MemoryInstructions.address? (granted (state.regions region))
          (state.registers base).toNat ((index.map fun reg => (state.registers reg).toNat).getD 0)
          scale.val displacement.toInt with
      | some formed => .ok (state.write dst (.ofNat 64 formed))
      | none => .error .invalidInput := by
  simp only [instruction, ite_eq_right live]
  rfl

theorem address_step_some {state : State} {region : Region} {dst base : Reg}
    {index : Option Reg} {scale : Fin 4} {displacement : BitVec 32} {formed : Nat}
    (live : (state.regions region).mode ≠ .absent)
    (computed : MemoryInstructions.address? (granted (state.regions region))
      (state.registers base).toNat ((index.map fun reg => (state.registers reg).toNat).getD 0)
      scale.val displacement.toInt = some formed) :
    execute state (.instruction (.address region dst base index scale displacement)) =
      .continuing (state.write dst (.ofNat 64 formed)) := by
  simp only [execute, address_step state region dst base index scale displacement live, computed]

theorem address_step_none {state : State} {region : Region} {dst base : Reg}
    {index : Option Reg} {scale : Fin 4} {displacement : BitVec 32}
    (live : (state.regions region).mode ≠ .absent)
    (computed : MemoryInstructions.address? (granted (state.regions region))
      (state.registers base).toNat ((index.map fun reg => (state.registers reg).toNat).getD 0)
      scale.val displacement.toInt = none) :
    execute state (.instruction (.address region dst base index scale displacement)) =
      fail .invalidInput state := by
  simp only [execute, address_step state region dst base index scale displacement live, computed]

/-- A successful ADDR step writes the pointer `address?` forms. -/
theorem address_step_result {state following : State} {region : Region} {dst base : Reg}
    {index : Option Reg} {scale : Fin 4} {displacement : BitVec 32}
    (ran : instruction state (.address region dst base index scale displacement) =
      .ok following) :
    ∃ formed, MemoryInstructions.address? (granted (state.regions region))
        (state.registers base).toNat ((index.map fun reg => (state.registers reg).toNat).getD 0)
        scale.val displacement.toInt = some formed ∧
      following = state.write dst (.ofNat 64 formed) := by
  by_cases absent : (state.regions region).mode = .absent
  · simp [instruction, absent] at ran
  · rw [address_step state region dst base index scale displacement absent] at ran
    split at ran
    · next formed formedEq =>
      cases ran
      exact ⟨formed, formedEq, rfl⟩
    · cases ran

theorem address_instruction_some {state : State} {region : Region} {dst base : Reg}
    {index : Option Reg} {scale : Fin 4} {displacement : BitVec 32} {formed : Nat}
    (live : (state.regions region).mode ≠ .absent)
    (computed : MemoryInstructions.address? (granted (state.regions region))
      (state.registers base).toNat ((index.map fun reg => (state.registers reg).toNat).getD 0)
      scale.val displacement.toInt = some formed) :
    instruction state (.address region dst base index scale displacement) =
      .ok (state.write dst (.ofNat 64 formed)) := by
  simp only [address_step state region dst base index scale displacement live, computed]

/-- The room law at the ADDR step: the destination is the only register written, no
capability changes, and the formed pointer has `-displacement` bytes of room in its region. -/
theorem address_step_room {state following : State} {region : Region} {dst base : Reg}
    {index : Option Reg} {scale : Fin 4} {displacement : BitVec 32}
    (ran : instruction state (.address region dst base index scale displacement) =
      .ok following) :
    following.regions = state.regions ∧
      (∀ reg, reg ≠ dst → following.registers reg = state.registers reg) ∧
      HasRoom (granted (following.regions region)) (following.registers dst).toNat
        (-displacement.toInt).toNat := by
  by_cases absent : (state.regions region).mode = .absent
  · simp [instruction, absent] at ran
  · rw [address_step state region dst base index scale displacement absent] at ran
    split at ran
    · next formed formedEq =>
      cases ran
      have bounded := MemoryInstructions.address?_no_wrap _ _ _ _ _ _ formedEq
      refine ⟨rfl, fun reg other => Function.update_of_ne other _ _, ?_⟩
      show HasRoom (granted (state.regions region))
        (Function.update state.registers dst (BitVec.ofNat 64 formed) dst).toNat _
      rw [Function.update_self, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]
      exact address_room _ _ _ _ _ _ formedEq
    · cases ran

/-- The room law against the word semantics: an ADDR step with displacement `-room`, with or
without an index, writes a pointer with `room` bytes after it in its region. -/
theorem address_step_negative_room {state following : State} {region : Region}
    {dst base : Reg} {index : Option Reg} {scale : Fin 4} {displacement : BitVec 32}
    {room : Nat} (negative : displacement.toInt = -(room : Int))
    (ran : instruction state (.address region dst base index scale displacement) =
      .ok following) :
    HasRoom (granted (following.regions region)) (following.registers dst).toNat room := by
  have roomy := (address_step_room ran).2.2
  rwa [negative, show (-(-(room : Int))).toNat = room by omega] at roomy

theorem instruction_of_continuing {state following : State} {code : Instr}
    (ran : execute state (.instruction code) = .continuing following) :
    instruction state code = .ok following := by
  simp only [execute] at ran
  split at ran
  · next reached stepped =>
    cases ran
    exact stepped
  · cases ran

/-- The room law against the statement semantics: an ADDR statement with displacement
`-room`, with or without an index, that continues writes a pointer with `room` bytes after
it in its region. -/
theorem execute_address_negative_room {state following : State} {region : Region}
    {dst base : Reg} {index : Option Reg} {scale : Fin 4} {displacement : BitVec 32}
    {room : Nat} (negative : displacement.toInt = -(room : Int))
    (ran : execute state (.instruction (.address region dst base index scale displacement)) =
      .continuing following) :
    HasRoom (granted (following.regions region)) (following.registers dst).toNat room :=
  address_step_negative_room negative (instruction_of_continuing ran)

theorem room_le_of_negative {displacement : BitVec 32} {room : Nat}
    (negative : displacement.toInt = -(room : Int)) : room ≤ 2 ^ 31 := by
  have lowest : -(2 ^ 31 : Int) ≤ displacement.toInt := by simpa using displacement.le_toInt
  omega

theorem room_lt_of_positive {displacement : BitVec 32} {room : Nat}
    (positive : displacement.toInt = (room : Int)) : room < 2 ^ 31 := by
  have highest : displacement.toInt < (2 ^ 31 : Int) := by simpa using displacement.toInt_lt
  omega

/-! ## Frame formation in the word semantics -/

/-- One frame formation: ADDR from a pointer in the region with an index register holding
`offset + room` and displacement `-room`. It continues exactly when the window of `room`
bytes at `pointer + offset` is admitted, writing that pointer, and otherwise stops with
invalid input. -/
theorem single_formation (state : State) (region : Region) (dst base index : Reg)
    (offset room : Nat) (displacement : BitVec 32)
    (live : (state.regions region).mode ≠ .absent)
    (lower : (state.regions region).base.toNat ≤ (state.registers base).toNat)
    (indexRead : (state.registers index).toNat = offset + room)
    (negative : displacement.toInt = -(room : Int)) :
    execute state (.instruction (.address region dst base (some index) 0 displacement)) =
      match checkedWindow? (granted (state.regions region))
          ((state.registers base).toNat + offset) room with
      | some formed => .continuing (state.write dst (.ofNat 64 formed))
      | none => fail .invalidInput state := by
  have formation := single_formation_eq (granted (state.regions region)) _ offset room lower
    (room_le_of_negative negative)
  cases windowed : checkedWindow? (granted (state.regions region))
      ((state.registers base).toNat + offset) room with
  | none =>
    rw [windowed] at formation
    exact address_step_none live (by simpa [indexRead, negative] using formation)
  | some formed =>
    rw [windowed] at formation
    exact address_step_some live (by simpa [indexRead, negative] using formation)

/-- The paired frame formation: ADDR forms the end `pointer + offset + room` of the window
from an index register holding `offset`, and a second ADDR takes `room` back. It continues
exactly when the same window is admitted, and otherwise stops at the first ADDR. -/
theorem paired_formation (state : State) (region : Region) (dst middle base index : Reg)
    (offset room : Nat) (up down : BitVec 32)
    (live : (state.regions region).mode ≠ .absent)
    (lower : (state.regions region).base.toNat ≤ (state.registers base).toNat)
    (indexRead : (state.registers index).toNat = offset)
    (upward : up.toInt = (room : Int)) (downward : down.toInt = -(room : Int)) :
    execute state (.seq (.instruction (.address region middle base (some index) 0 up))
        (.instruction (.address region dst middle none 0 down))) =
      match checkedWindow? (granted (state.regions region))
          ((state.registers base).toNat + offset) room with
      | some formed => .continuing ((state.write middle (.ofNat 64 (formed + room))).write dst
          (.ofNat 64 formed))
      | none => fail .invalidInput state := by
  have small := room_lt_of_positive upward
  have ending := formation_end_eq (granted (state.regions region)) _ offset room lower small
  show (execute state (.instruction (.address region middle base (some index) 0 up))).thenContinue
      (fun next => execute next (.instruction (.address region dst middle none 0 down))) = _
  cases windowed : checkedWindow? (granted (state.regions region))
      ((state.registers base).toNat + offset) room with
  | none =>
    rw [windowed] at ending
    rw [address_step_none live (by simpa [indexRead, upward] using ending)]
    rfl
  | some formed =>
    rw [windowed] at ending
    obtain ⟨rfl, _, representable⟩ := checkedWindow?_room windowed
    obtain ⟨window, -⟩ := (checkedWindow?_iff _ _ _ _).mp windowed
    rw [address_step_some live (by simpa [indexRead, upward] using ending)]
    have literal : (state.registers base).toNat + offset + room < 18446744073709551616 := by
      simpa using representable
    show execute (state.write middle _) (.instruction (.address region dst middle none 0 down)) = _
    exact address_step_some (state := state.write middle
        (BitVec.ofNat 64 ((state.registers base).toNat + offset + room))) live (by
      simpa [State.write, Nat.mod_eq_of_lt literal, downward] using
        formation_back (granted (state.regions region)) _ room window (by omega))

/-- A prepared frame formed by one ADDR satisfies the frame layout at its offset. The
capability's mode, base alignment and representable end, the offset's alignment and the size
of the frame's displacements are premises; the frame's extent inside the capability and the
frame pointer are established by the formation. -/
theorem frameLayout_of_single_formation {state following : State} {convention : Convention}
    {base index : Reg} {offset width : Nat} {displacement : BitVec 32}
    (writable : (state.regions convention.region).mode = .readWrite)
    (baseAligned : (state.regions convention.region).base.toNat % 8 = 0)
    (fits : (state.regions convention.region).base.toNat +
      (state.regions convention.region).length.toNat < 2 ^ 64)
    (alignedOffset : offset % 8 = 0)
    (displacementFits : 8 * (convention.metadata + width) < 2 ^ 31)
    (baseRead : state.registers base = (state.regions convention.region).base)
    (indexRead : (state.registers index).toNat = offset + 8 * (convention.metadata + width))
    (negative : displacement.toInt = -((8 * (convention.metadata + width) : Nat) : Int))
    (ran : execute state (.instruction (.address convention.region convention.pointer base
      (some index) 0 displacement)) = .continuing following) :
    FrameLayout convention following offset width := by
  have live : (state.regions convention.region).mode ≠ .absent := by rw [writable]; decide
  have baseNat : (state.registers base).toNat = (state.regions convention.region).base.toNat := by
    rw [baseRead]
  rw [single_formation state convention.region convention.pointer base index offset _
    displacement live (le_of_eq baseNat.symm) indexRead negative] at ran
  split at ran
  · next formed windowed =>
    cases ran
    obtain ⟨rfl, ⟨_, ending⟩, representable⟩ := checkedWindow?_room windowed
    simp only [granted, ByteRange.stop] at ending
    refine ⟨(show Usable (state.regions convention.region)
      (offset + 8 * (convention.metadata + width)) from
        ⟨writable, baseAligned, by omega, fits⟩), ?_, alignedOffset, displacementFits⟩
    show (Function.update state.registers convention.pointer
      (BitVec.ofNat 64 ((state.registers base).toNat + offset)) convention.pointer).toNat =
        (state.regions convention.region).base.toNat + offset
    rw [Function.update_self, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), baseNat]
  · simp [fail] at ran

/-- A prepared frame formed by the pair of ADDRs satisfies the frame layout at its offset,
with the same premises; the size of the frame's displacements follows from the first ADDR's
displacement. -/
theorem frameLayout_of_paired_formation {state following : State} {convention : Convention}
    {middle base index : Reg} {offset width : Nat} {up down : BitVec 32}
    (writable : (state.regions convention.region).mode = .readWrite)
    (baseAligned : (state.regions convention.region).base.toNat % 8 = 0)
    (fits : (state.regions convention.region).base.toNat +
      (state.regions convention.region).length.toNat < 2 ^ 64)
    (alignedOffset : offset % 8 = 0)
    (baseRead : state.registers base = (state.regions convention.region).base)
    (indexRead : (state.registers index).toNat = offset)
    (upward : up.toInt = ((8 * (convention.metadata + width) : Nat) : Int))
    (downward : down.toInt = -((8 * (convention.metadata + width) : Nat) : Int))
    (ran : execute state (.seq
      (.instruction (.address convention.region middle base (some index) 0 up))
      (.instruction (.address convention.region convention.pointer middle none 0 down))) =
        .continuing following) :
    FrameLayout convention following offset width := by
  have live : (state.regions convention.region).mode ≠ .absent := by rw [writable]; decide
  have baseNat : (state.registers base).toNat = (state.regions convention.region).base.toNat := by
    rw [baseRead]
  rw [paired_formation state convention.region convention.pointer middle base index offset _
    up down live (le_of_eq baseNat.symm) indexRead upward downward] at ran
  split at ran
  · next formed windowed =>
    cases ran
    obtain ⟨rfl, ⟨_, ending⟩, representable⟩ := checkedWindow?_room windowed
    simp only [granted, ByteRange.stop] at ending
    refine ⟨(show Usable (state.regions convention.region)
      (offset + 8 * (convention.metadata + width)) from
        ⟨writable, baseAligned, by omega, fits⟩), ?_, alignedOffset, room_lt_of_positive upward⟩
    show (Function.update (Function.update state.registers middle _) convention.pointer
      (BitVec.ofNat 64 ((state.registers base).toNat + offset)) convention.pointer).toNat =
        (state.regions convention.region).base.toNat + offset
    rw [Function.update_self, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), baseNat]
  · simp [fail] at ran

/-! ## Accesses inside the room -/

/-- Through a pointer with `room` bytes after it, a qword access at a nonnegative
displacement `o` with `o + 8 ≤ room` satisfies the access law of the word semantics. -/
theorem qwordAccess_of_room {cap : Capability} {pointer : Word} {room : Nat}
    (fits : cap.base.toNat + cap.length.toNat < 2 ^ 64)
    (roomy : HasRoom (granted cap) pointer.toNat room)
    (displacement : BitVec 32) (nonnegative : 0 ≤ displacement.toInt)
    (within : displacement.toInt + 8 ≤ room) :
    Access cap pointer displacement 8 (pointer.toNat + displacement.toInt.toNat) := by
  obtain ⟨lower, ending⟩ := roomy
  simp only [granted, ByteRange.stop] at lower ending
  exact ⟨fits, lower, by omega, by omega, by omega, by omega⟩

/-- Through a pointer with `before` bytes before it and `room` bytes of room, a qword access
at displacement `o` with `-before ≤ o` and `o + 8 ≤ room` satisfies the access law of the word
semantics. -/
theorem qwordAccess_of_spans {cap : Capability} {pointer : Word} {before room : Nat}
    (fits : cap.base.toNat + cap.length.toNat < 2 ^ 64)
    (spans : Spans (granted cap) pointer.toNat before room)
    (displacement : BitVec 32) (reach : -(before : Int) ≤ displacement.toInt)
    (within : displacement.toInt + 8 ≤ room) :
    Access cap pointer displacement 8 ((pointer.toNat : Int) + displacement.toInt).toNat := by
  obtain ⟨lower, ending⟩ := spans
  simp only [granted, ByteRange.stop] at lower ending
  exact ⟨fits, by omega, by omega, by omega, by omega, by omega⟩

/-- A qword load through a register with room passes the access check: it is the read of the
word at the pointer plus the displacement. -/
theorem load_within_room (state : State) (region : Region) (dst pointer : Reg) (room : Nat)
    (displacement : BitVec 32) (word : Word)
    (live : (state.regions region).mode ≠ .absent)
    (fits : (state.regions region).base.toNat + (state.regions region).length.toNat < 2 ^ 64)
    (roomy : HasRoom (granted (state.regions region)) (state.registers pointer).toNat room)
    (nonnegative : 0 ≤ displacement.toInt) (within : displacement.toInt + 8 ≤ room)
    (read : state.word ((state.registers pointer).toNat + displacement.toInt.toNat) =
      some word) :
    instruction state (.load .u64 .word64 region dst pointer displacement) =
      .ok (state.write dst word) :=
  load_qword state region dst pointer displacement _ word live
    (qwordAccess_of_room fits roomy displacement nonnegative within) read

/-- A qword store through a register with room passes the access check: it writes the word at
the pointer plus the displacement. -/
theorem store_within_room (state : State) (region : Region) (pointer value : Reg) (room : Nat)
    (displacement : BitVec 32)
    (writable : (state.regions region).mode = .readWrite)
    (fits : (state.regions region).base.toNat + (state.regions region).length.toNat < 2 ^ 64)
    (roomy : HasRoom (granted (state.regions region)) (state.registers pointer).toNat room)
    (nonnegative : 0 ≤ displacement.toInt) (within : displacement.toInt + 8 ≤ room) :
    instruction state (.store .word64 region pointer displacement value) =
      .ok (state.store ((state.registers pointer).toNat + displacement.toInt.toNat)
        (state.registers value)) :=
  store_qword state region pointer value displacement _ writable
    (qwordAccess_of_room fits roomy displacement nonnegative within)

namespace Controls

/-- The room bounds the access. A pointer with exactly eight bytes of room before the end of
`[64, 80)`, accessed at displacement `8`, is outside every qword access, and the access check
of the semantics refuses it. -/
theorem access_beyond_room_fails :
    HasRoom (granted ⟨64, 16, .readWrite⟩) (72 : Word).toNat 8 ∧
    (¬∃ address, Access ⟨64, 16, .readWrite⟩ 72 (8 : BitVec 32) 8 address) ∧
    Capability.access? ⟨64, 16, .readWrite⟩ 72 (8 : BitVec 32) 8 = none := by
  refine ⟨by decide, ?_, by decide⟩
  rintro ⟨address, access⟩
  have exactAddress := access.exactAddress
  have ends := access.ends
  have eight : (8 : BitVec 32).toInt = 8 := by decide
  have pointer : (72 : Word).toNat = 72 := by decide
  have start : (64 : Word).toNat = 64 := by decide
  have size : (16 : Word).toNat = 16 := by decide
  simp only [eight, pointer, start, size] at exactAddress ends
  omega

end Controls

/-! ## What a word instruction writes -/

private theorem scalar_frame {state following : State} (code : Instr)
    (ran : scalarInstruction state code = .ok following) :
    following.regions = state.regions ∧
      ∀ reg, code.destination? ≠ some reg → following.registers reg = state.registers reg := by
  unfold scalarInstruction at ran
  split at ran
  · cases ran
  · rename_i dst named
    split at ran
    · cases ran
      refine ⟨rfl, fun reg other => Function.update_of_ne ?_ _ _⟩
      rintro rfl
      exact other named
    · cases ran

/-- No word instruction changes a capability, and a successful instruction writes no
register other than its destination. -/
theorem instruction_frame {state following : State} {code : Instr}
    (ran : instruction state code = .ok following) :
    following.regions = state.regions ∧
      ∀ reg, code.destination? ≠ some reg → following.registers reg = state.registers reg := by
  have written : ∀ (dst : Reg) (value : Word), code.destination? = some dst →
      following = state.write dst value → following.regions = state.regions ∧
        ∀ reg, code.destination? ≠ some reg → following.registers reg = state.registers reg := by
    rintro dst value named rfl
    refine ⟨rfl, fun reg other => Function.update_of_ne ?_ _ _⟩
    rintro rfl
    exact other named
  cases code
  case immediate ty dst value => exact scalar_frame (.immediate ty dst value) ran
  case move ty dst source => exact scalar_frame (.move ty dst source) ran
  case binary op ty dst left right => exact scalar_frame (.binary op ty dst left right) ran
  case shift op ty dst source amount => exact scalar_frame (.shift op ty dst source amount) ran
  case extract ty dst source low width =>
    exact scalar_frame (.extract ty dst source low width) ran
  case compare op ty dst left right => exact scalar_frame (.compare op ty dst left right) ran
  case select ty dst cond yes no => exact scalar_frame (.select ty dst cond yes no) ran
  case address region dst base index scale displacement =>
    obtain ⟨regions, others, -⟩ := address_step_room ran
    exact ⟨regions, fun reg other => others reg (fun same => other (by subst same; rfl))⟩
  case load ty width region dst base displacement =>
    simp only [instruction] at ran
    split at ran
    · cases ran
    · split at ran
      · split at ran
        · cases ran
          exact written dst _ rfl rfl
        · cases ran
      · cases ran
  case checked operation dst left right =>
    simp only [instruction] at ran
    split at ran
    · cases ran
    · exact written dst _ rfl (Except.ok.inj ran).symm
  case loadFrame ty dst slot =>
    simp only [instruction] at ran
    split at ran
    · cases ran
      exact written dst _ rfl rfl
    · cases ran
  case store width region base displacement source =>
    simp only [instruction] at ran
    split at ran
    · cases ran
    · split at ran
      · cases ran
        exact ⟨rfl, fun _ _ => rfl⟩
      · cases ran

/-- The move step normalizes its source at the move's type tag. -/
theorem move_instruction (state : State) (ty : TypeTag) (dst source : Reg) :
    instruction state (.move ty dst source) =
      if ScalarInstructions.boolInputs ty [state.registers source] then
        .ok (state.write dst (ScalarInstructions.normalize ty (state.registers source)))
      else .error .invalidInput := by
  simp only [instruction, scalarInstruction, Instr.destination?, Instr.reads, List.map,
    ScalarInstructions.evaluate]
  by_cases ok : ScalarInstructions.boolInputs ty [state.registers source] = true
  · simp [ok]
  · simp [ok]

/-- Type tags at which a move copies its source word unchanged. -/
def copiesWord : TypeTag → Bool
  | .u32z | .i32s => false
  | _ => true

theorem normalize_of_copiesWord {ty : TypeTag} (copies : copiesWord ty = true) (value : Word) :
    ScalarInstructions.normalize ty value = value := by
  cases ty <;> first | rfl | cases copies

/-! ## Room facts -/

/-- A room fact about a register: its value lies in `region`, with `before` bytes of the
region before it and `room` bytes from it. -/
structure RoomFact where
  region : Region
  before : Nat
  room : Nat
  deriving DecidableEq

/-- Room facts for some registers. -/
abbrev RoomFacts := Reg → Option RoomFact

namespace RoomFacts

/-- No facts. -/
def empty : RoomFacts := fun _ => none

/-- The facts are true of a state. -/
def Holds (facts : RoomFacts) (state : State) : Prop :=
  ∀ reg fact, facts reg = some fact →
    Spans (granted (state.regions fact.region)) (state.registers reg).toNat fact.before fact.room

theorem empty_holds (state : State) : empty.Holds state :=
  fun _ _ recorded => by cases recorded

/-- `weaker` records, for each register, the region `stronger` records, with at most its
bytes on each side. -/
def Below (weaker stronger : RoomFacts) : Prop :=
  ∀ reg fact, weaker reg = some fact → ∃ more, stronger reg = some more ∧
    more.region = fact.region ∧ fact.before ≤ more.before ∧ fact.room ≤ more.room

theorem Holds.of_below {weaker stronger : RoomFacts} {state : State}
    (holds : stronger.Holds state) (below : weaker.Below stronger) : weaker.Holds state := by
  intro reg fact recorded
  obtain ⟨more, strong, sameRegion, fewer, smaller⟩ := below reg fact recorded
  have spans := holds reg more strong
  rw [sameRegion] at spans
  exact spans.mono fewer smaller

/-- A write of `dst` keeps the facts of every other register, and the fact recorded for `dst`
is true of the new state. -/
theorem Holds.update {facts : RoomFacts} {state following : State} (holds : facts.Holds state)
    {dst : Reg} {fact : Option RoomFact}
    (regions : following.regions = state.regions)
    (others : ∀ reg, reg ≠ dst → following.registers reg = state.registers reg)
    (sound : ∀ recorded, fact = some recorded →
      Spans (granted (following.regions recorded.region)) (following.registers dst).toNat
        recorded.before recorded.room) :
    RoomFacts.Holds (Function.update facts dst fact) following := by
  intro reg recorded entry
  by_cases same : reg = dst
  · subst same
    rw [Function.update_self] at entry
    exact sound recorded entry
  · rw [Function.update_of_ne same] at entry
    rw [regions, others reg same]
    exact holds reg recorded entry

/-! ### The fact ADDR establishes -/

/-- The fact ADDR establishes for its result. Without an index, from a register with a fact in
the same region, a displacement `d ≥ 0` moves `d` bytes from the room to the bytes before and
a displacement `-b` moves `b` bytes back; otherwise the result has the room a negative
displacement leaves. -/
def addressFact (facts : RoomFacts) (region : Region) (source : Reg) (index : Option Reg)
    (displacement : Int) : RoomFact :=
  match index, facts source with
  | none, some fact =>
    if fact.region = region then
      if 0 ≤ displacement then
        ⟨region, fact.before + displacement.toNat, fact.room - displacement.toNat⟩
      else ⟨region, fact.before - (-displacement).toNat, fact.room + (-displacement).toNat⟩
    else ⟨region, 0, (-displacement).toNat⟩
  | _, _ => ⟨region, 0, (-displacement).toNat⟩

theorem addressFact_region (facts : RoomFacts) (region : Region) (source : Reg)
    (index : Option Reg) (displacement : Int) :
    (facts.addressFact region source index displacement).region = region := by
  unfold addressFact
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

/-- The fact ADDR establishes is true of its result whenever ADDR succeeds. -/
theorem addressFact_spans {facts : RoomFacts} {state : State} (holds : facts.Holds state)
    {region : Region} {source : Reg} {index : Option Reg} {scale : Nat} {displacement : Int}
    {result : Nat}
    (formed : MemoryInstructions.address? (granted (state.regions region))
      (state.registers source).toNat ((index.map fun reg => (state.registers reg).toNat).getD 0)
      scale displacement = some result) :
    Spans (granted (state.regions region)) result
      (facts.addressFact region source index displacement).before
      (facts.addressFact region source index displacement).room := by
  have fallback : Spans (granted (state.regions region)) result 0 (-displacement).toNat :=
    address_spans _ _ _ _ _ _ formed
  unfold addressFact
  cases index with
  | some _ => exact fallback
  | none =>
    cases recorded : facts source with
    | none => exact fallback
    | some fact =>
      dsimp only
      split
      · next sameRegion =>
        have spans := holds source fact recorded
        rw [sameRegion] at spans
        obtain ⟨lower, upper⟩ := spans
        obtain ⟨equal, inside, below⟩ := unindexed_address _ _ _ _ _ formed
        split
        · dsimp only
          exact ⟨by omega, by omega⟩
        · dsimp only
          exact ⟨by omega, by omega⟩
      · exact fallback

/-! ### Transfer through an instruction -/

/-- The facts after an instruction. ADDR establishes `addressFact` for its result; a move
that copies its word copies the source's fact; any other write forgets the written
register's fact. -/
def transfer (facts : RoomFacts) (code : Instr) : RoomFacts :=
  match code with
  | .address region dst source index _ displacement =>
      Function.update facts dst (some (facts.addressFact region source index displacement.toInt))
  | .move ty dst source =>
      Function.update facts dst (if copiesWord ty then facts source else none)
  | other =>
    match other.destination? with
    | some dst => Function.update facts dst none
    | none => facts

/-- Soundness of the transfer: facts true before a successful instruction give facts true
after it. -/
theorem Holds.transfer {facts : RoomFacts} {state following : State} {code : Instr}
    (holds : facts.Holds state) (ran : instruction state code = .ok following) :
    (facts.transfer code).Holds following := by
  obtain ⟨regions, others⟩ := instruction_frame ran
  cases code
  case address region dst source index scale displacement =>
    obtain ⟨formed, formedEq, rfl⟩ := address_step_result ran
    have bounded := MemoryInstructions.address?_no_wrap _ _ _ _ _ _ formedEq
    refine holds.update rfl (fun reg apart => Function.update_of_ne apart _ _) ?_
    rintro recorded entry
    cases entry
    rw [addressFact_region]
    show Spans (granted (state.regions region))
      (Function.update state.registers dst (BitVec.ofNat 64 formed) dst).toNat _ _
    rw [Function.update_self, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]
    exact addressFact_spans holds formedEq
  case move ty dst source =>
    have value : following.registers dst =
        ScalarInstructions.normalize ty (state.registers source) := by
      rw [move_instruction] at ran
      split at ran
      · cases ran
        exact Function.update_self _ _ _
      · cases ran
    refine holds.update regions
      (fun reg apart => others reg (fun same => apart (Option.some.inj same).symm)) ?_
    intro recorded entry
    split at entry
    · next copies =>
      rw [regions, value, normalize_of_copiesWord copies]
      exact holds source recorded entry
    · cases entry
  all_goals
    first
    | exact holds.update regions
        (fun reg apart => others reg (fun same => apart (Option.some.inj same).symm))
        (fun _ impossible => by cases impossible)
    | intro reg fact recorded
      rw [regions, others reg (by simp [Instr.destination?])]
      exact holds reg fact recorded

/-! ### ADDR within the facts -/

/-- Moving forward within a fact's room needs no check: without an index, from a register
whose fact in the ADDR's region has room at least `d ≥ 0`, ADDR succeeds and forms
`pointer + d`. -/
theorem Holds.forward_step {facts : RoomFacts} {state : State} (holds : facts.Holds state)
    {region : Region} {dst source : Reg} {scale : Fin 4} {displacement : BitVec 32}
    {fact : RoomFact} (recorded : facts source = some fact) (inRegion : fact.region = region)
    (live : (state.regions region).mode ≠ .absent)
    (fits : (state.regions region).base.toNat + (state.regions region).length.toNat < 2 ^ 64)
    (nonnegative : 0 ≤ displacement.toInt) (within : displacement.toInt ≤ fact.room) :
    instruction state (.address region dst source none scale displacement) =
      .ok (state.write dst
        (.ofNat 64 ((state.registers source).toNat + displacement.toInt.toNat))) := by
  have spans := holds source fact recorded
  rw [inRegion] at spans
  have highest : displacement.toInt < (2 ^ 31 : Int) := by simpa using displacement.toInt_lt
  obtain ⟨-, -, formed, -⟩ := forward_within_room (granted (state.regions region))
    (state.registers source).toNat fact.before fact.room scale.val displacement.toInt.toNat
    (by simpa only [granted, ByteRange.stop] using fits) spans
    (by have := scale.isLt; omega) (by omega) (by omega)
  rw [show ((displacement.toInt.toNat : Nat) : Int) = displacement.toInt by omega] at formed
  exact address_instruction_some live formed

/-- Moving back within a fact's bytes before needs no check: without an index, from a
register whose fact in the ADDR's region has at least `b` bytes before it, a displacement `-b`
succeeds and forms `pointer - b`. -/
theorem Holds.backward_step {facts : RoomFacts} {state : State} (holds : facts.Holds state)
    {region : Region} {dst source : Reg} {scale : Fin 4} {displacement : BitVec 32}
    {fact : RoomFact} (recorded : facts source = some fact) (inRegion : fact.region = region)
    (live : (state.regions region).mode ≠ .absent)
    (fits : (state.regions region).base.toNat + (state.regions region).length.toNat < 2 ^ 64)
    (nonpositive : displacement.toInt ≤ 0)
    (within : (-displacement.toInt).toNat ≤ fact.before) :
    instruction state (.address region dst source none scale displacement) =
      .ok (state.write dst
        (.ofNat 64 ((state.registers source).toNat - (-displacement.toInt).toNat))) := by
  have spans := holds source fact recorded
  rw [inRegion] at spans
  have lowest : -(2 ^ 31 : Int) ≤ displacement.toInt := by simpa using displacement.le_toInt
  obtain ⟨-, -, formed, -⟩ := backward_within_before (granted (state.regions region))
    (state.registers source).toNat fact.before fact.room scale.val (-displacement.toInt).toNat
    (by simpa only [granted, ByteRange.stop] using fits) spans
    (by have := scale.isLt; omega) (by omega) within
  rw [show -(((-displacement.toInt).toNat : Nat) : Int) = displacement.toInt by omega] at formed
  exact address_instruction_some live formed

/-- The extent rule against the word semantics. Under the extent check on the actual pointer
and index, an indexed ADDR from a register whose fact in the ADDR's region has `c` bytes
before it, with `c + d ≥ 0`, succeeds, and the facts hold with `c + d` bytes before the
result and `max (-d) ext` bytes of room. -/
theorem Holds.indexed_extent {facts : RoomFacts} {state : State} (holds : facts.Holds state)
    {region : Region} {dst source : Reg} {index : Option Reg} {scale : Fin 4}
    {displacement : BitVec 32} {fact : RoomFact} (ext : Nat)
    (recorded : facts source = some fact) (inRegion : fact.region = region)
    (live : (state.regions region).mode ≠ .absent)
    (fits : (state.regions region).base.toNat + (state.regions region).length.toNat < 2 ^ 64)
    (reach : 0 ≤ (fact.before : Int) + displacement.toInt)
    (checked : (((state.registers source).toNat +
        (index.map fun reg => (state.registers reg).toNat).getD 0 * 2 ^ scale.val : Nat) :
        Int) + max 0 (displacement.toInt + ext) ≤ (granted (state.regions region)).stop) :
    ∃ following, instruction state (.address region dst source index scale displacement) =
        .ok following ∧
      RoomFacts.Holds (Function.update facts dst (some ⟨region,
        ((fact.before : Int) + displacement.toInt).toNat,
        max (-displacement.toInt).toNat ext⟩)) following := by
  have spans := holds source fact recorded
  rw [inRegion] at spans
  have lowest : -(2 ^ 31 : Int) ≤ displacement.toInt := by simpa using displacement.le_toInt
  have highest : displacement.toInt < (2 ^ 31 : Int) := by simpa using displacement.toInt_lt
  obtain ⟨formed, spansResult⟩ := AddressWindow.indexed_extent (granted (state.regions region))
    (state.registers source).toNat ((index.map fun reg => (state.registers reg).toNat).getD 0)
    scale.val fact.before ext displacement.toInt
    (by simpa only [granted, ByteRange.stop] using fits) (by have := scale.isLt; omega)
    lowest highest spans.1 reach checked
  have bounded := MemoryInstructions.address?_no_wrap _ _ _ _ _ _ formed
  refine ⟨_, address_instruction_some live formed, ?_⟩
  refine holds.update rfl (fun reg apart => Function.update_of_ne apart _ _) ?_
  rintro recorded' entry
  cases entry
  show Spans (granted (state.regions region))
    (Function.update state.registers dst (BitVec.ofNat 64 _) dst).toNat _ _
  rw [Function.update_self, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]
  exact spansResult

/-! ### Merges -/

/-- The fact at a merge: where both sides record the same region, the smaller number of
bytes on each side. -/
def joinFact : Option RoomFact → Option RoomFact → Option RoomFact
  | some left, some right =>
    if left.region = right.region then
      some ⟨left.region, min left.before right.before, min left.room right.room⟩
    else none
  | _, _ => none

/-- The facts at a control-flow merge. -/
def join (left right : RoomFacts) : RoomFacts := fun reg => joinFact (left reg) (right reg)

theorem join_below_left (left right : RoomFacts) : (left.join right).Below left := by
  intro reg fact recorded
  unfold join at recorded
  generalize left reg = onLeft at recorded ⊢
  generalize right reg = onRight at recorded
  rcases onLeft with _ | leftFact <;> rcases onRight with _ | rightFact
  all_goals simp only [joinFact] at recorded
  · cases recorded
  · cases recorded
  · cases recorded
  · split at recorded
    · cases recorded
      exact ⟨leftFact, rfl, rfl, Nat.min_le_left _ _, Nat.min_le_left _ _⟩
    · cases recorded

theorem join_below_right (left right : RoomFacts) : (left.join right).Below right := by
  intro reg fact recorded
  unfold join at recorded
  generalize left reg = onLeft at recorded
  generalize right reg = onRight at recorded ⊢
  rcases onLeft with _ | leftFact <;> rcases onRight with _ | rightFact
  all_goals simp only [joinFact] at recorded
  · cases recorded
  · cases recorded
  · cases recorded
  · split at recorded
    · next same =>
      cases recorded
      exact ⟨rightFact, rfl, same.symm, Nat.min_le_right _ _, Nat.min_le_right _ _⟩
    · cases recorded

/-- The merged facts hold whichever side was taken. -/
theorem Holds.join {left right : RoomFacts} {state : State}
    (taken : left.Holds state ∨ right.Holds state) : (left.join right).Holds state := by
  rcases taken with holds | holds
  · exact holds.of_below (join_below_left left right)
  · exact holds.of_below (join_below_right left right)

end RoomFacts

namespace Controls

open RoomFacts in
/-- A narrower re-formation replaces the room. From the end `80` of `[64, 80)`, forming
register `2` with room `16` and then re-forming it with room `8` leaves room `8`: the earlier
room is false of the new pointer `72`, and the access at displacement `8` through it fails
the access check. -/
theorem narrower_reformation_replaces_room :
    ((empty.transfer (.address 0 2 1 none 0 (BitVec.ofInt 32 (-16)))).transfer
        (.address 0 2 1 none 0 (BitVec.ofInt 32 (-8)))) 2 = some ⟨0, 0, 8⟩ ∧
    MemoryInstructions.address? ⟨64, 16⟩ 80 0 0 (-16) = some 64 ∧
    MemoryInstructions.address? ⟨64, 16⟩ 80 0 0 (-8) = some 72 ∧
    ¬HasRoom ⟨64, 16⟩ 72 16 ∧ ¬(8 + 8 ≤ 8) ∧
    Capability.access? ⟨64, 16, .readWrite⟩ 72 (8 : BitVec 32) 8 = none := by decide

/-- A state with register `2` at the base `64` of `[64, 80)`. -/
def clobberState : State where
  registers := fun reg => if reg = 2 then 64 else if reg = 1 then 80 else 0
  regions := fun _ => ⟨64, 16, .readWrite⟩
  frame := fun _ => 0
  memory := fun _ => none
  budget := 0
  spent := 0

open RoomFacts in
/-- Any other write of the register removes its fact. Register `2` has room `16` before an
immediate write of `1000`; the transfer forgets the fact, and keeping it would be false of
the state the write produces. -/
theorem other_write_forgets :
    RoomFacts.Holds (Function.update empty 2 (some ⟨0, 0, 16⟩)) clobberState ∧
    instruction clobberState (.immediate .u64 2 1000) = .ok (clobberState.write 2 1000) ∧
    RoomFacts.transfer (Function.update empty 2 (some ⟨0, 0, 16⟩)) (.immediate .u64 2 1000) 2 =
      none ∧
    ¬RoomFacts.Holds (Function.update empty 2 (some ⟨0, 0, 16⟩)) (clobberState.write 2 1000) := by
  refine ⟨?_, rfl, by decide, ?_⟩
  · intro reg fact recorded
    by_cases same : reg = 2
    · subst same
      simp only [Function.update_self, Option.some.injEq] at recorded
      subst recorded
      decide
    · rw [Function.update_of_ne same] at recorded
      cases recorded
  · intro holds
    have claimed := holds 2 ⟨0, 0, 16⟩ (Function.update_self _ _ _)
    revert claimed
    decide

/-- A state with register `1` at `72` in `[64, 80)`: eight bytes before it and eight of
room. -/
def spanState : State where
  registers := fun reg => if reg = 1 then 72 else 0
  regions := fun _ => ⟨64, 16, .readWrite⟩
  frame := fun _ => 0
  memory := fun _ => none
  budget := 0
  spent := 0

open RoomFacts in
/-- The rules without a check cover exactly the fact's bytes. Register `1` has the fact
`(8, 8)` in `[64, 80)`. Moving forward by `8` or back by `8` passes the checks of ADDR;
moving forward by `16 > 8` or back by `16 > 8` fails them. -/
theorem beyond_the_fact_fails :
    RoomFacts.Holds (Function.update empty 1 (some ⟨0, 8, 8⟩)) spanState ∧
    instruction spanState (.address 0 2 1 none 0 8) = .ok (spanState.write 2 80) ∧
    instruction spanState (.address 0 2 1 none 0 (BitVec.ofInt 32 (-8))) =
      .ok (spanState.write 2 64) ∧
    instruction spanState (.address 0 2 1 none 0 16) = .error .invalidInput ∧
    instruction spanState (.address 0 2 1 none 0 (BitVec.ofInt 32 (-16))) =
      .error .invalidInput := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro reg fact recorded
  by_cases same : reg = 1
  · subst same
    simp only [Function.update_self, Option.some.injEq] at recorded
    subst recorded
    decide
  · rw [Function.update_of_ne same] at recorded
    cases recorded

end Controls

/-! ## Room facts across statements -/

/-- Whether a statement may write a register. -/
def writes : Stmt → Reg → Bool
  | .instruction code, reg => decide (code.destination? = some reg)
  | .seq first second, reg => writes first reg || writes second reg
  | .branch _ yes no, reg => writes yes reg || writes no reg
  | .counted index _ _ body, reg => decide (index = reg) || writes body reg
  | .early index _ _ _ body, reg => decide (index = reg) || writes body reg
  | _, _ => false

/-- A write policy that allows every register a statement may write, and every store,
accepts the statement. -/
theorem accepts_of_writes (policy : WritePolicy.Policy) (code : Stmt)
    (allowed : ∀ reg, writes code reg = true → policy.register reg = true)
    (stores : ∀ region pointer displacement, policy.store region pointer displacement = true) :
    policy.accepts code = true := by
  induction code with
  | skip | ret | fund => rfl
  | instruction code =>
    show policy.instruction code = true
    unfold WritePolicy.Policy.instruction
    split
    · exact stores _ _ _
    · cases named : code.destination? with
      | none => rfl
      | some dst => exact allowed dst (by simp [writes, named])
  | seq first second firstIH secondIH =>
    simp only [WritePolicy.Policy.accepts, Bool.and_eq_true]
    exact ⟨firstIH (fun reg written => allowed reg (by simp [writes, written])),
      secondIH (fun reg written => allowed reg (by simp [writes, written]))⟩
  | branch condition yes no yesIH noIH =>
    simp only [WritePolicy.Policy.accepts, Bool.and_eq_true]
    exact ⟨yesIH (fun reg written => allowed reg (by simp [writes, written])),
      noIH (fun reg written => allowed reg (by simp [writes, written]))⟩
  | counted index bound cap body ih =>
    simp only [WritePolicy.Policy.accepts, Bool.and_eq_true]
    exact ⟨allowed index (by simp [writes]),
      ih (fun reg written => allowed reg (by simp [writes, written]))⟩
  | early index bound continuation cap body ih =>
    simp only [WritePolicy.Policy.accepts, Bool.and_eq_true]
    exact ⟨allowed index (by simp [writes]),
      ih (fun reg written => allowed reg (by simp [writes, written]))⟩

namespace RoomFacts

/-- The write policy that allows exactly the registers without a fact, and every store. -/
def policy (facts : RoomFacts) : WritePolicy.Policy :=
  ⟨fun reg => (facts reg).isNone, fun _ _ _ => true⟩

/-- Room facts are closed under the writes their policy allows, every store and fuel
accounting. -/
theorem closed (facts : RoomFacts) : WritePolicy.Closed facts.policy facts.Holds := by
  refine ⟨?_, fun _ _ _ _ _ _ holds _ _ => holds, fun _ _ holds => holds⟩
  intro state register value holds allowed reg fact recorded
  by_cases same : reg = register
  · subst same
    simp [policy, recorded] at allowed
  · show Spans (granted (state.regions fact.region))
      (Function.update state.registers register value reg).toNat fact.before fact.room
    rw [Function.update_of_ne same]
    exact holds reg fact recorded

/-- Room facts survive any statement that writes none of their registers, through
branches, bounded loops and early returns. -/
theorem Holds.execute_avoiding {facts : RoomFacts} {state : State} {code : Stmt}
    (holds : facts.Holds state) (avoids : facts.policy.accepts code = true) :
    facts.Holds (execute state code).after :=
  facts.closed.execute avoids holds

/-- The facts with every register a statement may write forgotten. -/
def forgetWrites (facts : RoomFacts) (code : Stmt) : RoomFacts := fun reg =>
  if writes code reg then none else facts reg

theorem forgetWrites_below (facts : RoomFacts) (code : Stmt) :
    (facts.forgetWrites code).Below facts := by
  intro reg fact recorded
  unfold forgetWrites at recorded
  split at recorded
  · cases recorded
  · exact ⟨fact, recorded, rfl, Nat.le_refl _, Nat.le_refl _⟩

theorem forgetWrites_accepts (facts : RoomFacts) (code : Stmt) :
    (facts.forgetWrites code).policy.accepts code = true :=
  accepts_of_writes _ code (fun reg written => by simp [policy, forgetWrites, written])
    (fun _ _ _ => rfl)

/-- The facts through a statement that continues: transfer through each instruction, merge
at branches, and forget at a bounded loop every register the loop may write. -/
def through (facts : RoomFacts) : Stmt → RoomFacts
  | .instruction code => facts.transfer code
  | .seq first second => (facts.through first).through second
  | .branch _ yes no => (facts.through yes).join (facts.through no)
  | .counted index bound cap body => facts.forgetWrites (.counted index bound cap body)
  | .early index bound continuation cap body =>
      facts.forgetWrites (.early index bound continuation cap body)
  | _ => facts

/-- Soundness for statements: when a statement continues from a state where the facts
hold, the facts through it hold of the state it continues with. -/
theorem Holds.through {facts : RoomFacts} {state following : State} {code : Stmt}
    (holds : facts.Holds state) (ran : execute state code = .continuing following) :
    (facts.through code).Holds following := by
  induction code generalizing facts state following with
  | skip =>
    cases ran
    exact holds
  | ret => cases ran
  | fund units =>
    simp only [execute, WordExecution.fund] at ran
    split at ran
    · cases ran
    · cases ran
      exact holds
  | instruction code => exact holds.transfer (instruction_of_continuing ran)
  | seq first second firstIH secondIH =>
    simp only [execute] at ran
    cases started : execute state first with
    | continuing middle =>
      rw [started] at ran
      exact secondIH (firstIH holds started) ran
    | returned =>
      rw [started] at ran
      cases ran
  | branch condition yes no yesIH noIH =>
    simp only [execute] at ran
    split at ran
    · exact Holds.join (Or.inl (yesIH holds ran))
    · split at ran
      · exact Holds.join (Or.inr (noIH holds ran))
      · cases ran
  | counted index bound cap body _ =>
    have kept := (holds.of_below (forgetWrites_below facts _)).execute_avoiding
      (forgetWrites_accepts facts (.counted index bound cap body))
    rw [ran] at kept
    exact kept
  | early index bound continuation cap body _ =>
    have kept := (holds.of_below (forgetWrites_below facts _)).execute_avoiding
      (forgetWrites_accepts facts (.early index bound continuation cap body))
    rw [ran] at kept
    exact kept

end RoomFacts

/-! ## Room facts across loop iterations -/

/-- The guard lets a loop go on: there is no guard, or the guard register holds `1`. -/
def Proceeds (guard : Option Reg) (state : State) : Prop :=
  ∀ condition, guard = some condition → state.registers condition = 1

/-- The states at which `WordExecution.loop` starts its body, following its recursion: the state
it is entered with, when the guard lets it go on, and the starts after a run of the body that
continues, the guard again letting the loop go on and the index advanced by one. -/
inductive LoopStart (body : State → Flow) (index : Reg) (guard : Option Reg) :
    Nat → State → State → Prop
  | here {count : Nat} {state : State} (entered : Proceeds guard state) :
      LoopStart body index guard (count + 1) state state
  | later {count : Nat} {state following start : State} (entered : Proceeds guard state)
      (ran : body state = .continuing following) (again : Proceeds guard following)
      (rest : LoopStart body index guard count
        (following.write index (following.registers index + 1)) start) :
      LoopStart body index guard (count + 1) state start

theorem continueLoop_congr {state : State} {guard : Option Reg} {first second : State → Flow}
    (agree : Proceeds guard state → first state = second state) :
    continueLoop state guard first = continueLoop state guard second := by
  cases guard with
  | none => exact agree (fun _ impossible => by cases impossible)
  | some condition =>
    simp only [continueLoop]
    split
    all_goals first
      | rfl
      | exact agree (fun _ named => by cases named; assumption)

theorem continueLoop_continuing {state final : State} {guard : Option Reg}
    {next : State → Flow} (ran : continueLoop state guard next = .continuing final) :
    (Proceeds guard state ∧ next state = .continuing final) ∨ final = state := by
  cases guard with
  | none => exact Or.inl ⟨fun _ impossible => (by cases impossible), ran⟩
  | some condition =>
    simp only [continueLoop] at ran
    split at ran
    · next proceeds =>
      exact Or.inl ⟨fun _ named => (by cases named; exact proceeds), ran⟩
    · split at ran
      · cases ran
        exact Or.inr rfl
      · cases ran

/-- A loop consults its body only at its starts: bodies that agree at every start give the
same loop. -/
theorem loop_congr {first second : State → Flow} {index : Reg} {guard : Option Reg} :
    ∀ (count : Nat) (state : State),
      (∀ start, LoopStart first index guard count state start → first start = second start) →
      loop first index guard count state = loop second index guard count state
  | 0, _, _ => rfl
  | count + 1, state, agree => by
    simp only [loop]
    apply continueLoop_congr
    intro entered
    show (first state).thenContinue _ = (second state).thenContinue _
    have same := agree state (.here entered)
    rw [same]
    cases ran : second state with
    | returned => rfl
    | continuing following =>
      simp only [Structured.Flow.thenContinue]
      apply continueLoop_congr
      intro again
      exact loop_congr count _ (fun start rest =>
        agree start (.later entered (same.trans ran) again rest))

/-- A property true where a loop is entered, kept by every run of the body that continues and
by every write of the index, is true at every start of the body. -/
theorem LoopStart.invariant {body : State → Flow} {index : Reg} {guard : Option Reg}
    {count : Nat} {entry start : State} (started : LoopStart body index guard count entry start)
    (inv : State → Prop)
    (keeps : ∀ state following, inv state → body state = .continuing following → inv following)
    (bumps : ∀ state value, inv state → inv (state.write index value)) (holds : inv entry) :
    inv start := by
  revert holds
  induction started with
  | here => exact id
  | later _ ran _ _ ih => exact fun holds => ih (bumps _ _ (keeps _ _ holds ran))

/-- The same property is true of the state the loop continues with. -/
theorem loop_invariant {body : State → Flow} {index : Reg} {guard : Option Reg}
    (inv : State → Prop)
    (keeps : ∀ state following, inv state → body state = .continuing following → inv following)
    (bumps : ∀ state value, inv state → inv (state.write index value)) :
    ∀ (count : Nat) (entry final : State), inv entry →
      loop body index guard count entry = .continuing final → inv final
  | 0, entry, final, holds, ran => by
    simp only [loop] at ran
    cases ran
    exact holds
  | count + 1, entry, final, holds, ran => by
    simp only [loop] at ran
    rcases continueLoop_continuing ran with ⟨_, started⟩ | rfl
    · have started : (body entry).thenContinue _ = .continuing final := started
      cases stepped : body entry with
      | returned =>
        rw [stepped] at started
        cases started
      | continuing following =>
        rw [stepped] at started
        have kept := keeps entry following holds stepped
        simp only [Structured.Flow.thenContinue] at started
        rcases continueLoop_continuing started with ⟨_, rest⟩ | rfl
        · exact loop_invariant inv keeps bumps count _ final (bumps _ _ kept) rest
        · exact kept
    · exact holds

/-- The states at which a loop statement starts its body as `execute` runs it: `loop` from the
index set to `0`, once the bound is within the cap. -/
def IterationStart (state : State) : Stmt → State → Prop
  | .counted index bound cap body, start =>
      (state.registers bound).toNat ≤ cap.toNat ∧
        LoopStart (fun next => execute next body) index none (state.registers bound).toNat
          (state.write index 0) start
  | .early index bound continuation cap body, start =>
      (state.registers bound).toNat ≤ cap.toNat ∧
        LoopStart (fun next => execute next body) index (some continuation)
          (state.registers bound).toNat (state.write index 0) start
  | _, _ => False

theorem execute_counted (state : State) (index bound : Reg) (cap : BitVec 32) (body : Stmt)
    (allowed : (state.registers bound).toNat ≤ cap.toNat) :
    execute state (.counted index bound cap body) =
      loop (fun next => execute next body) index none (state.registers bound).toNat
        (state.write index 0) := by
  simp only [execute, ite_eq_right (show ¬cap.toNat < (state.registers bound).toNat by omega)]

theorem execute_early (state : State) (index bound continuation : Reg) (cap : BitVec 32)
    (body : Stmt) (allowed : (state.registers bound).toNat ≤ cap.toNat) :
    execute state (.early index bound continuation cap body) =
      loop (fun next => execute next body) index (some continuation)
        (state.registers bound).toNat (state.write index 0) := by
  simp only [execute, ite_eq_right (show ¬cap.toNat < (state.registers bound).toNat by omega)]

/-- A counted loop statement consults its body only at its iteration starts. -/
theorem execute_counted_congr (state : State) (index bound : Reg) (cap : BitVec 32)
    (first second : Stmt)
    (agree : ∀ start, IterationStart state (.counted index bound cap first) start →
      execute start first = execute start second) :
    execute state (.counted index bound cap first) =
      execute state (.counted index bound cap second) := by
  by_cases allowed : (state.registers bound).toNat ≤ cap.toNat
  · rw [execute_counted _ _ _ _ _ allowed, execute_counted _ _ _ _ _ allowed]
    exact loop_congr _ _ (fun start started => agree start ⟨allowed, started⟩)
  · simp only [execute, ite_eq_left (show cap.toNat < (state.registers bound).toNat by omega)]

/-- An early-exit loop statement consults its body only at its iteration starts. -/
theorem execute_early_congr (state : State) (index bound continuation : Reg) (cap : BitVec 32)
    (first second : Stmt)
    (agree : ∀ start, IterationStart state (.early index bound continuation cap first) start →
      execute start first = execute start second) :
    execute state (.early index bound continuation cap first) =
      execute state (.early index bound continuation cap second) := by
  by_cases allowed : (state.registers bound).toNat ≤ cap.toNat
  · rw [execute_early _ _ _ _ _ _ allowed, execute_early _ _ _ _ _ _ allowed]
    exact loop_congr _ _ (fun start started => agree start ⟨allowed, started⟩)
  · simp only [execute, ite_eq_left (show cap.toNat < (state.registers bound).toNat by omega)]

/-- No statement changes a capability. -/
theorem execute_regions (state : State) (code : Stmt) :
    (execute state code).after.regions = state.regions :=
  WritePolicy.Closed.execute (policy := ⟨fun _ => true, fun _ _ _ => true⟩)
    (holds := fun current => current.regions = state.regions)
    ⟨fun _ _ _ same _ => same, fun _ _ _ _ _ _ same _ _ => same, fun _ _ same => same⟩
    (accepts_of_writes _ code (fun _ _ => rfl) (fun _ _ _ => rfl)) rfl

/-- The capabilities are the same at every start of a loop. -/
theorem LoopStart.regions {body : Stmt} {index : Reg} {guard : Option Reg} {count : Nat}
    {entry start : State}
    (started : LoopStart (fun next => execute next body) index guard count entry start) :
    start.regions = entry.regions :=
  started.invariant (fun current => current.regions = entry.regions)
    (fun state following same ran => by
      have kept := execute_regions state body
      rw [show execute state body = .continuing following from ran] at kept
      exact kept.trans same)
    (fun _ _ same => same) rfl

/-- A register that the body never writes and that is not the index has the same value at every
start of the loop. -/
theorem LoopStart.register {body : Stmt} {index reg : Reg} {guard : Option Reg} {count : Nat}
    {entry start : State} (policy : WritePolicy.Policy) (avoids : policy.accepts body = true)
    (unwritten : policy.register reg = false) (apart : reg ≠ index)
    (started : LoopStart (fun next => execute next body) index guard count entry start) :
    start.registers reg = entry.registers reg :=
  started.invariant (fun current => current.registers reg = entry.registers reg)
    (fun state following same ran => by
      have kept := WordEffects.preserves_register policy body state avoids reg unwritten
      rw [show execute state body = .continuing following from ran] at kept
      exact kept.trans same)
    (fun state value same => by
      show Function.update state.registers index value reg = entry.registers reg
      rw [Function.update_of_ne apart]
      exact same) rfl

namespace RoomFacts

/-- Writing a register without a fact keeps the facts. -/
theorem Holds.write_free {facts : RoomFacts} {state : State} (holds : facts.Holds state)
    {reg : Reg} (free : facts reg = none) (value : Word) :
    facts.Holds (state.write reg value) := by
  intro other fact recorded
  have apart : other ≠ reg := by
    rintro rfl
    rw [free] at recorded
    cases recorded
  show Spans (granted (state.regions fact.region))
    (Function.update state.registers reg value other).toNat fact.before fact.room
  rw [Function.update_of_ne apart]
  exact holds other fact recorded

theorem free_of_policy {facts : RoomFacts} {reg : Reg}
    (allowed : facts.policy.register reg = true) : facts reg = none := by
  simpa [policy] using allowed

/-- Room facts true where a loop is entered hold at every start of its body, when the body never
writes their registers and the index has no fact. -/
theorem Holds.loopStart_of_avoids {facts : RoomFacts} {body : Stmt} {index : Reg}
    {guard : Option Reg} {count : Nat} {entry start : State} (holds : facts.Holds entry)
    (avoids : facts.policy.accepts body = true) (indexFree : facts index = none)
    (started : LoopStart (fun next => execute next body) index guard count entry start) :
    facts.Holds start :=
  started.invariant facts.Holds
    (fun state following ready ran => by
      have kept := ready.execute_avoiding avoids
      rw [show execute state body = .continuing following from ran] at kept
      exact kept)
    (fun _ value ready => ready.write_free indexFree value) holds

/-- Room facts true where a loop is entered hold at every start of its body, when one run of the
body gives back at least the same facts by the analysis and the index has no fact. This covers a
body that writes a fact register and forms it again. -/
theorem Holds.loopStart_of_through {facts : RoomFacts} {body : Stmt} {index : Reg}
    {guard : Option Reg} {count : Nat} {entry start : State} (holds : facts.Holds entry)
    (keeps : facts.Below (facts.through body)) (indexFree : facts index = none)
    (started : LoopStart (fun next => execute next body) index guard count entry start) :
    facts.Holds start :=
  started.invariant facts.Holds (fun _ _ ready ran => (ready.through ran).of_below keeps)
    (fun _ value ready => ready.write_free indexFree value) holds

/-- Under the same conditions, the facts hold of the state the loop continues with. -/
theorem Holds.loop_of_through {facts : RoomFacts} {body : Stmt} {index : Reg}
    {guard : Option Reg} {count : Nat} {entry final : State} (holds : facts.Holds entry)
    (keeps : facts.Below (facts.through body)) (indexFree : facts index = none)
    (ran : loop (fun next => execute next body) index guard count entry = .continuing final) :
    facts.Holds final :=
  loop_invariant facts.Holds (fun _ _ ready stepped => (ready.through stepped).of_below keeps)
    (fun _ value ready => ready.write_free indexFree value) count entry final holds ran

theorem iterationStart_loop {facts : RoomFacts} {state start : State} {code : Stmt}
    (avoids : facts.policy.accepts code = true) (started : IterationStart state code start) :
    ∃ index guard count body, facts index = none ∧ facts.policy.accepts body = true ∧
      LoopStart (fun next => execute next body) index guard count (state.write index 0)
        start := by
  cases code
  case counted index bound cap body =>
    obtain ⟨indexAllowed, bodyAvoids⟩ := Bool.and_eq_true_iff.mp avoids
    exact ⟨index, none, _, body, free_of_policy indexAllowed, bodyAvoids, started.2⟩
  case early index bound continuation cap body =>
    obtain ⟨indexAllowed, bodyAvoids⟩ := Bool.and_eq_true_iff.mp avoids
    exact ⟨index, some continuation, _, body, free_of_policy indexAllowed, bodyAvoids,
      started.2⟩
  all_goals exact (started : False).elim

/-- Room facts true before a loop statement whose index has no fact and whose body never writes
their registers hold at the start of every iteration. After the loop they hold by
`Holds.execute_avoiding`. -/
theorem Holds.iterationStart {facts : RoomFacts} {state start : State} {code : Stmt}
    (holds : facts.Holds state) (avoids : facts.policy.accepts code = true)
    (started : IterationStart state code start) : facts.Holds start := by
  obtain ⟨index, guard, count, body, free, bodyAvoids, looped⟩ :=
    iterationStart_loop avoids started
  exact (holds.write_free free 0).loopStart_of_avoids bodyAvoids free looped

/-- A qword load through a register with a fact, at a displacement within its room, passes the
access check: it is the read of the word at the pointer plus the displacement. -/
theorem Holds.load {facts : RoomFacts} {state : State} (holds : facts.Holds state)
    {dst pointer : Reg} {fact : RoomFact} (recorded : facts pointer = some fact)
    (live : (state.regions fact.region).mode ≠ .absent)
    (fits : (state.regions fact.region).base.toNat +
      (state.regions fact.region).length.toNat < 2 ^ 64)
    (displacement : BitVec 32) (nonnegative : 0 ≤ displacement.toInt)
    (within : displacement.toInt + 8 ≤ fact.room)
    (word : Word)
    (read : state.word ((state.registers pointer).toNat + displacement.toInt.toNat) =
      some word) :
    instruction state (.load .u64 .word64 fact.region dst pointer displacement) =
      .ok (state.write dst word) :=
  load_within_room state fact.region dst pointer fact.room displacement word live fits
    (holds pointer fact recorded).hasRoom nonnegative within read

/-- Inside a loop statement whose index has no fact and whose body never writes the fact
registers, an access through a register with a fact, at a displacement within its room, passes
the access check at the start of every iteration: the capability and the pointer are those of
the loop's entry. -/
theorem Holds.access_at_iterationStart {facts : RoomFacts} {state start : State} {code : Stmt}
    (holds : facts.Holds state) (avoids : facts.policy.accepts code = true)
    (started : IterationStart state code start) {pointer : Reg} {fact : RoomFact}
    (recorded : facts pointer = some fact)
    (fits : (state.regions fact.region).base.toNat +
      (state.regions fact.region).length.toNat < 2 ^ 64)
    (displacement : BitVec 32) (nonnegative : 0 ≤ displacement.toInt)
    (within : displacement.toInt + 8 ≤ fact.room) :
    start.regions = state.regions ∧ start.registers pointer = state.registers pointer ∧
      Access (start.regions fact.region) (start.registers pointer) displacement 8
        ((state.registers pointer).toNat + displacement.toInt.toNat) := by
  obtain ⟨index, guard, count, body, free, bodyAvoids, looped⟩ :=
    iterationStart_loop avoids started
  have startHolds := (holds.write_free free 0).loopStart_of_avoids bodyAvoids free looped
  have regions : start.regions = state.regions := looped.regions
  have apart : pointer ≠ index := by
    rintro rfl
    rw [free] at recorded
    cases recorded
  have unwritten : facts.policy.register pointer = false := by simp [policy, recorded]
  have same : start.registers pointer = state.registers pointer :=
    (looped.register facts.policy bodyAvoids unwritten apart).trans
      (Function.update_of_ne apart _ _)
  refine ⟨regions, same, ?_⟩
  have roomy := (startHolds pointer fact recorded).hasRoom
  rw [same, regions] at roomy
  rw [same, regions]
  exact qwordAccess_of_room fits roomy displacement nonnegative within

/-- The load through such a register, at the start of every iteration, is the read of the word
at the address the register gives at the loop's entry. -/
theorem Holds.load_at_iterationStart {facts : RoomFacts} {state start : State} {code : Stmt}
    (holds : facts.Holds state) (avoids : facts.policy.accepts code = true)
    (started : IterationStart state code start) {dst pointer : Reg} {fact : RoomFact}
    (recorded : facts pointer = some fact)
    (live : (state.regions fact.region).mode ≠ .absent)
    (fits : (state.regions fact.region).base.toNat +
      (state.regions fact.region).length.toNat < 2 ^ 64)
    (displacement : BitVec 32) (nonnegative : 0 ≤ displacement.toInt)
    (within : displacement.toInt + 8 ≤ fact.room)
    (word : Word)
    (read : start.word ((state.registers pointer).toNat + displacement.toInt.toNat) =
      some word) :
    instruction start (.load .u64 .word64 fact.region dst pointer displacement) =
      .ok (start.write dst word) := by
  obtain ⟨regions, -, access⟩ := holds.access_at_iterationStart avoids started recorded fits
    displacement nonnegative within
  exact load_qword start fact.region dst pointer displacement _ word
    (by rw [regions]; exact live) access read

end RoomFacts

/-! ## A prepared frame, formed and read -/

namespace Example

/-- Bytes whose word at every multiple of eight is that address. -/
def addressWords : ByteMemory := alignedWords fun address => some (BitVec.ofNat 64 address)

/-- The region `[64, 320)`, its base in register `8` and the index `88` in register `1`;
the word at each multiple of eight is the address itself. -/
def frameState : State where
  registers := fun reg => if reg = 8 then 64 else if reg = 1 then 88 else 0
  regions := fun _ => ⟨64, 256, .readWrite⟩
  frame := fun _ => 0
  memory := addressWords
  budget := 0
  spent := 0

/-- Four metadata words before the slots; the frame pointer is register `2` in region `0`. -/
def frameConvention : Convention := ⟨0, 2, 4⟩

/-- The formation of a frame of five slots at offset `16`: `S = 8 * (4 + 5) = 72`, the
index carries `16 + 72` and the displacement is `-72`. -/
def formation : Instr := .address 0 2 8 (some 1) 0 (BitVec.ofInt 32 (-72))

/-- The state after the formation: the frame pointer is `80 = 64 + 16`. -/
def formed : State := frameState.write 2 (BitVec.ofNat 64 80)

theorem formation_runs : execute frameState (.instruction formation) = .continuing formed := by
  have window : checkedWindow? (granted (frameState.regions 0))
      ((frameState.registers 8).toNat + 16) 72 = some 80 := by decide
  rw [formation, single_formation frameState 0 2 8 1 16 72 (BitVec.ofInt 32 (-72)) (by decide)
    (by decide) (by decide) (by decide), window]
  rfl

/-- The formation establishes the frame layout. -/
theorem formed_layout : FrameLayout frameConvention formed 16 5 :=
  frameLayout_of_single_formation (base := 8) (index := 1)
    (displacement := BitVec.ofInt 32 (-72)) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) formation_runs

/-- Slot `2` of the formed frame loads the word at `64 + 16 + 8 * (4 + 2) = 128`. -/
theorem slot_loads :
    execute formed (load frameConvention 3 (slotByte frameConvention (2 : Fin 5))) =
      .continuing (formed.write 3 (BitVec.ofNat 64 128)) :=
  formed_layout.loadsSlot 3 2 _ (by decide)

/-- The formation records room `72` for the frame pointer, and the facts hold after it. -/
theorem formation_records_room :
    RoomFacts.empty.transfer formation 2 = some ⟨0, 0, 72⟩ ∧
      (RoomFacts.empty.transfer formation).Holds formed :=
  ⟨by decide,
    (RoomFacts.empty_holds frameState).transfer (instruction_of_continuing formation_runs)⟩

/-- The room fact certifies the same slot load: displacement `48` with `48 + 8 ≤ 72`. -/
theorem slot_load_within_room :
    instruction formed (.load .u64 .word64 0 3 2 (BitVec.ofNat 32 48)) =
      .ok (formed.write 3 (BitVec.ofNat 64 128)) :=
  load_within_room formed 0 3 2 72 (BitVec.ofNat 32 48) (BitVec.ofNat 64 128) (by decide)
    (by decide) (formation_records_room.2 2 ⟨0, 0, 72⟩ formation_records_room.1).hasRoom
    (by decide) (by decide) (by decide)

/-- Moving the frame pointer forward to slot `2` needs no check, since `48 ≤ 72`; the moved
pointer `128` has `48` bytes before it and `24` of room. -/
theorem slot_pointer_needs_no_check :
    instruction formed (.address 0 3 2 none 0 48) =
        .ok (formed.write 3 (.ofNat 64 ((formed.registers 2).toNat +
          (48 : BitVec 32).toInt.toNat))) ∧
      (RoomFacts.empty.transfer formation).transfer (.address 0 3 2 none 0 48) 3 =
        some ⟨0, 48, 24⟩ :=
  ⟨formation_records_room.2.forward_step formation_records_room.1 rfl (by decide) (by decide)
    (by decide) (by decide), by decide⟩

end Example

/-! ## Loops over a prepared frame -/

namespace LoopExample

/-- The region `[64, 320)`; register `8` holds its base, register `1` the frame offset `16`,
register `2` the frame pointer `80` and register `5` the iteration count `2`. The word at each
multiple of eight is the address itself. -/
def entryState : State where
  registers := fun reg =>
    if reg = 8 then 64 else if reg = 1 then 16 else if reg = 2 then 80
    else if reg = 5 then 2 else 0
  regions := fun _ => ⟨64, 256, .readWrite⟩
  frame := fun _ => 0
  memory := Example.addressWords
  budget := 0
  spent := 0

/-- The frame pointer, register `2`, has room `72` in region `0`. -/
def frameFacts : RoomFacts := Function.update RoomFacts.empty 2 (some ⟨0, 0, 72⟩)

theorem frameFacts_hold : frameFacts.Holds entryState := by
  intro reg fact recorded
  by_cases same : reg = 2
  · subst same
    simp only [frameFacts, Function.update_self, Option.some.injEq] at recorded
    subst recorded
    decide
  · simp only [frameFacts, Function.update_of_ne same] at recorded
    cases recorded

/-- Load slot `2` into register `3`: `48` bytes after the frame pointer. -/
def slotLoad : Instr := .load .u64 .word64 0 3 2 48

/-- A counted loop over register `4`, as many times as register `5` says, at most `8`. -/
def counted (body : Stmt) : Stmt := .counted 4 5 8 body

/-- Loads the slot and uses register `7` as scratch. -/
def keepingBody : Stmt := .seq (.instruction slotLoad) (.instruction (.immediate .u64 7 1000))

/-- Loads the slot and then uses the frame pointer as scratch. -/
def clobberingBody : Stmt :=
  .seq (.instruction slotLoad) (.instruction (.immediate .u64 2 1000))

/-- Also uses the frame pointer as scratch, then forms it again by the pair of ADDRs: the end
`64 + 16 + 72` into register `6`, and `72` back into register `2`. -/
def reformingBody : Stmt :=
  .seq (.instruction slotLoad) (.seq (.instruction (.immediate .u64 2 1000))
    (.seq (.instruction (.address 0 6 8 (some 1) 0 72))
      (.instruction (.address 0 2 6 none 0 (BitVec.ofInt 32 (-72))))))

/-- Whether a run stopped, and with which status. -/
def stoppedWith : Flow → Option ExitStatus
  | .continuing _ => none
  | .returned status _ _ => some status

/-- A body that never writes the frame pointer: the slot access passes the access check at the
start of every iteration, at the address `128`, and the loop runs to the end. -/
theorem keeping_loop :
    frameFacts.policy.accepts (counted keepingBody) = true ∧
    (∀ start, IterationStart entryState (counted keepingBody) start →
      Access (start.regions 0) (start.registers 2) 48 8 128) ∧
    stoppedWith (execute entryState (counted keepingBody)) = none := by
  refine ⟨by decide, fun start started => ?_, by decide⟩
  exact (frameFacts_hold.access_at_iterationStart (pointer := 2) (fact := ⟨0, 0, 72⟩)
    (by decide) started (by decide) (by decide) 48 (by decide) (by decide)).2.2

/-- A body that uses the frame pointer as scratch writes a fact register, and the fact is lost:
at the second iteration start the frame pointer is `1000`, without room `72`, the access check
of the slot load fails there, and the run stops with invalid input. -/
theorem clobbering_loop :
    frameFacts.policy.accepts (counted clobberingBody) = false ∧
    (∃ start, IterationStart entryState (counted clobberingBody) start ∧
      start.registers 4 = 1 ∧ start.registers 2 = 1000 ∧
      ¬HasRoom (granted (start.regions 0)) (start.registers 2).toNat 72 ∧
      (start.regions 0).access? (start.registers 2) 48 8 = none) ∧
    stoppedWith (execute entryState (counted clobberingBody)) = some .invalidInput := by
  refine ⟨by decide, ⟨_, ⟨by decide, .later (fun _ named => by cases named) rfl
    (fun _ named => by cases named) (.here (fun _ named => by cases named))⟩,
    ?_, ?_, ?_, ?_⟩, by decide⟩
  all_goals decide

/-- A body that uses the frame pointer as scratch and then forms it again by the pair of ADDRs:
it writes a fact register, yet one run of it gives the fact back by the analysis, so the facts
hold at the start of every iteration. At the second iteration start the frame pointer is `80`
again, with room `72`, the slot access passes there, and the loop runs to the end. -/
theorem reforming_loop :
    frameFacts.policy.accepts (counted reformingBody) = false ∧
    frameFacts.through reformingBody 2 = some ⟨0, 0, 72⟩ ∧
    (∀ start, IterationStart entryState (counted reformingBody) start →
      frameFacts.Holds start) ∧
    (∃ start, IterationStart entryState (counted reformingBody) start ∧
      start.registers 4 = 1 ∧ start.registers 2 = 80 ∧
      HasRoom (granted (start.regions 0)) (start.registers 2).toNat 72 ∧
      (start.regions 0).access? (start.registers 2) 48 8 = some 128) ∧
    stoppedWith (execute entryState (counted reformingBody)) = none := by
  have keeps : frameFacts.Below (frameFacts.through reformingBody) := by
    intro reg fact recorded
    by_cases same : reg = 2
    · subst same
      simp only [frameFacts, Function.update_self, Option.some.injEq] at recorded
      subst recorded
      exact ⟨⟨0, 0, 72⟩, by decide, rfl, Nat.le_refl _, Nat.le_refl _⟩
    · simp only [frameFacts, Function.update_of_ne same] at recorded
      cases recorded
  refine ⟨by decide, by decide, fun start started => ?_, ⟨_, ⟨by decide,
    .later (fun _ named => by cases named) rfl (fun _ named => by cases named)
      (.here (fun _ named => by cases named))⟩, ?_, ?_, ?_, ?_⟩, by decide⟩
  · exact (frameFacts_hold.write_free (by decide) 0).loopStart_of_through keeps (by decide)
      started.2
  all_goals decide

end LoopExample

end Mettapedia.Machines.TIsa.AddressWindow
