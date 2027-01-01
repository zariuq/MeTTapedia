module

public import Mettapedia.Machines.TIsa.Hoisting.WordTest
public import Mettapedia.Machines.TIsa.Places.Access

/-!
# Affinely indexed pointers and accesses

A position describes a pointer as a constant offset from the region
base, plus a nonnegative multiple of the current iteration, plus a
signed displacement. Checks cover every intermediate pointer and
the exclusive end of every access. Permissions and value checks
remain separate from the arithmetic.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Hoisting

open SourceSyntax WordExecution


structure Position where
  start : ℕ
  stride : ℕ
  delta : Int

namespace Position

def Represents (v : Position) (cap : Capability) (i : ℕ) (ptr : Word) : Prop :=
  Span.Inside v.start v.stride i cap.length.toNat v.delta ∧
  (ptr.toNat : Int) = cap.base.toNat + Span.atOffset v.start v.stride i v.delta

def seed (offset : ℕ) : Position := ⟨offset,0,0⟩

theorem initial {cap : Capability} {ptr : Word} (i : ℕ)
    (lo : cap.base.toNat ≤ ptr.toNat) (hi : ptr.toNat ≤ cap.base.toNat + cap.length.toNat) :
    (seed (ptr - cap.base).toNat).Represents cap i ptr := by
  rw [BitVec.toNat_sub_of_le lo]
  simp only [Represents, seed, Span.Inside, Span.atOffset, Nat.zero_mul, Nat.cast_zero]
  omega

variable {v : Position} {cap : Capability} {i n : ℕ} {ptr : Word}

theorem Represents.inside (h : v.Represents cap i ptr) :
    cap.base.toNat ≤ ptr.toNat ∧ ptr.toNat ≤ cap.base.toNat + cap.length.toNat := by
  obtain ⟨⟨lo,hi⟩,eq⟩ := h
  omega

def strideAt (v : Position) (indexed : Bool) (scale : Fin 4) :=
  v.stride + if indexed then 2^scale.val else 0

def next (v : Position) (indexed : Bool) (scale : Fin 4) (disp : BitVec 32) : Position :=
  ⟨v.start,v.strideAt indexed scale,v.delta + disp.toInt⟩

def Formation (v : Position) (cap : Capability) (n : ℕ)
    (indexed : Bool) (scale : Fin 4) (disp : BitVec 32) : Prop :=
  (Span.pair v.delta (v.delta + disp.toInt)).Ends
    v.start (v.strideAt indexed scale) n cap.length.toNat

def Access (v : Position) (cap : Capability) (n : ℕ)
    (disp : BitVec 32) (width : Width) : Prop :=
  (Span.access v.delta disp.toInt width.bytes).Ends
    v.start v.stride n cap.length.toNat

/-- An access uses a checked integral address, including for a negative
displacement. The access width may be one, four or eight bytes. -/
theorem access (disp : BitVec 32) (width : Width)
    (fits : cap.base.toNat + cap.length.toNat < 2 ^ 64)
    (known : v.Represents cap i ptr) (turn : i < n)
    (entry : v.Access cap n disp width) :
    cap.access? ptr disp width.bytes = some ((ptr.toNat : Int) + disp.toInt).toNat := by
  obtain ⟨lo,hi⟩ := known.inside
  obtain ⟨_,⟨left,_⟩,_,right⟩ := Span.access_points entry turn
  have pos := known.2
  unfold Span.atOffset at left right pos
  exact (MemoryInstructions.access?_iff_inside _ _ _ _ _ _ fits lo hi).mpr
    ⟨by omega,by omega,rfl⟩

private theorem shift_eq (v : Position) (i : ℕ) (indexed : Bool) (s : Fin 4) :
    v.strideAt indexed s * i = v.stride * i + (if indexed then i else 0) * 2^s.val := by
  cases indexed <;> simp [strideAt, Nat.mul_add, Nat.mul_comm]

/-- ADDR first checks the undisplaced sum. Both checks are licensed by
the same sweep. The result can feed the next address calculation. -/
theorem form (indexed : Bool) (scale : Fin 4) (disp : BitVec 32)
    (fits : cap.base.toNat + cap.length.toNat < 2 ^ 64)
    (known : v.Represents cap i ptr) (turn : i < n)
    (entry : v.Formation cap n indexed scale disp) :
    ∃ a, MemoryInstructions.address? ⟨cap.base.toNat,cap.length.toNat⟩
      ptr.toNat (if indexed then i else 0) scale.val disp.toInt = some a ∧
      (v.next indexed scale disp).Represents cap i (BitVec.ofNat 64 a) := by
  let j := if indexed then i else 0
  let mid := ptr.toNat + j * 2^scale.val
  let endAt := (mid : Int) + disp.toInt
  obtain ⟨lo,hi⟩ := known.inside
  have pos := known.2
  obtain ⟨p,q⟩ := Span.Safe.pair (Span.Ends.safe entry) turn
  have saved := q
  unfold Span.Inside Span.atOffset at p q
  unfold Span.atOffset at pos
  rw [shift_eq] at p q
  have middle : cap.base.toNat ≤ mid ∧ mid ≤ cap.base.toNat + cap.length.toNat := by
    dsimp only [mid,j]
    omega
  have last : (cap.base.toNat : Int) ≤ endAt ∧ endAt ≤ (cap.base.toNat : Int) + cap.length.toNat := by
    dsimp only [endAt,mid,j]
    omega
  have upper : endAt < 2 ^ 64 := by omega
  have ends : endAt.toNat < 2^64 := by omega
  have valid : (ByteRange.mk cap.base.toNat cap.length.toNat).valid64 = true := by
    change decide (cap.base.toNat < 2 ^ 64 ∧ cap.base.toNat + cap.length.toNat ≤ 2 ^ 64) = true
    exact decide_eq_true ⟨cap.base.isLt,by omega⟩
  have factor : scale.val ≤ 3 := by omega
  have shift : j * 2^scale.val < 2^64 := by unfold mid at middle; omega
  have sum : mid < 2^64 := by omega
  have dl : -(2^31 : Int) ≤ disp.toInt := by simpa using disp.le_toInt
  have dh : disp.toInt < 2^31 := by simpa using disp.toInt_lt
  have index : addressSum ptr.toNat (if indexed then i else 0) scale.val = mid := rfl
  refine ⟨endAt.toNat, (MemoryInstructions.address?_iff ..).mpr ⟨mid, ?_, ?_⟩, saved, ?_⟩
  · apply (checkedAddress?_iff ..).mpr
    refine ⟨⟨valid,lo,hi,factor,shift,sum,by decide,by decide,?_,?_,?_,?_⟩,?_⟩ <;>
      simp only [addressTarget, index, Int.add_zero, ByteRange.stop, Int.toNat_natCast] <;> omega
  · apply (checkedAddress?_iff ..).mpr
    refine ⟨⟨valid,middle.1,middle.2,by decide,by simp,?_,dl,dh,?_,?_,?_,?_⟩,?_⟩ <;>
      simp only [addressTarget,addressSum,Nat.zero_mul,Nat.add_zero,ByteRange.stop] <;>
      first | rfl | (unfold endAt at last upper ends; omega)
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ends, Int.toNat_of_nonneg (by omega)]
    simp only [next, Span.atOffset, shift_eq]
    dsimp only [endAt,mid,j]
    omega

end Position

end Mettapedia.Machines.TIsa.Hoisting
