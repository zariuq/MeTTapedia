module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Bits

/-!
# Term words at a machine boundary

Even words carry signed 63-bit integers. Odd words reserve three bits
for a symbol, an expression, a truth value or a reference to a foreign
owner. A reference can be passed through in its owning view. Any
operation that must inspect its value returns to the caller. Expression offsets count bytes, while a
field is selected by a word index.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

inductive Literal where
  | integer (bits : BitVec 63)
  | name (id : BitVec 32)
  | truth (b : Bool)
  deriving DecidableEq

def Literal.word : Literal → Word
  | .integer bits => bits.signExtend 64 <<< 1
  | .name id => (id.setWidth 64 <<< 3) ||| 1
  | .truth b => (booleanWord b <<< 3) ||| 5

def ptr (p : Nat) : Word :=
  ((BitVec.ofNat 61 p).setWidth 64 <<< 3) ||| 3

def tag (w : Word) : Word := w &&& 7
def even (w : Word) := w &&& 1 = 0

def counted (w : Word) : Option Word :=
  if w &&& 1 = 0 then some (Shift.rightSigned.evaluate w 1) else none

def index (w : Word) : Word := Shift.rightUnsigned.evaluate w 3

/-- Only defined on the canonical words supplied by the calling
convention. It is not a validator for arbitrary incoming bytes. -/
def decode (w : Word) : Option Literal :=
  if w &&& 1 = 0 then some (.integer ((w >>> 1).setWidth 63))
  else if tag w = 1 then some (.name ((index w).setWidth 32))
  else if tag w = 5 then some (.truth (index w != 0)) else none

theorem decode_word (a : Literal) : decode a.word = some a := by
  cases a with
  | integer x => rw [decode,Literal.word,ite_eq_left (Bits.even_shift _),Bits.unsigned]
  | name i =>
    have odd := Bits.odd (i.setWidth 64) 1 (by decide) (by decide)
    have low := Bits.low_three (i.setWidth 64) 1 (by decide)
    rw [decode,Literal.word,ite_eq_right odd,tag,ite_eq_left low,index,Shift.evaluate,
      Bits.upper_word i 1 (by decide) (by decide)]
  | truth b => cases b <;> decide +kernel

theorem word_inj {x y : Literal} : x.word = y.word ↔ x = y := by
  refine ⟨fun h => ?_,congrArg Literal.word⟩
  have eq := congrArg decode h
  rwa [decode_word,decode_word,Option.some.injEq] at eq

theorem native (a : Literal) : tag a.word ≠ 3 ∧ tag a.word ≠ 7 := by
  cases a with
  | integer x =>
    have even : (x.signExtend 64 <<< 1).toNat % 2 = 0 := by
      rw [← Bits.bit,Bits.even_shift];rfl
    have low := Bits.three (x.signExtend 64 <<< 1)
    change (tag (x.signExtend 64 <<< 1)).toNat = _ at low
    constructor <;> intro wrong <;> rw [Literal.word] at wrong <;>
      rw [wrong] at low
    · change 3 = _ at low;omega
    · change 7 = _ at low;omega
  | name i =>
    rw [Literal.word,tag,Bits.low_three _ 1 (by decide)]
    decide
  | truth b => cases b <;> decide +kernel

theorem ptr_kind (p : Nat) : tag (ptr p) = 3 ∧ counted (ptr p) = none := by
  unfold ptr
  exact ⟨Bits.low_three _ 3 (by decide),
    by rw [counted,ite_eq_right (Bits.odd _ 3 (by decide) (by decide))]⟩

theorem ptr_index {p : Nat} (fits : p < 2^61) : (index (ptr p)).toNat = p := by
  rw [ptr,index,Shift.evaluate,Bits.upper _ _ (by decide) (by decide),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fits]

theorem ptr_add {p i : Nat} (fits : p < 2^61) (endOk : p+i < 2^64) :
    (index (ptr p) + BitVec.ofNat 64 i).toNat = p+i := by
  rw [BitVec.toNat_add,ptr_index fits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt endOk]

theorem ptr_inj {p q : Nat} (hp : p < 2^61) (hq : q < 2^61)
    (same : ptr p = ptr q) : p = q := by
  rw [← ptr_index hp,← ptr_index hq,same]

theorem count_integer (x : BitVec 63) :
    counted (Literal.word (.integer x)) = some (x.signExtend 64) := by
  rw [counted,Literal.word,ite_eq_left (Bits.even_shift _),Shift.evaluate,Bits.signed]

theorem count_name (x : BitVec 32) : counted (Literal.word (.name x)) = none := by
  rw [counted,Literal.word,ite_eq_right (Bits.odd _ 1 (by decide) (by decide))]

theorem count_truth (b : Bool) : counted (Literal.word (.truth b)) = none := by
  cases b <;> decide +kernel

theorem signed_value (x : BitVec 63) : (x.signExtend 64).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le (by decide)

/-- A signed whole value can enter an even word precisely on this interval. -/
def encodable (n : Int) := -(2^62) ≤ n ∧ n < 2^62

theorem encodable_iff (n : Int) : encodable n ↔ ∃ x : BitVec 63, x.toInt = n := by
  constructor
  · intro h
    exact ⟨BitVec.ofInt 63 n,BitVec.toInt_ofInt_eq_self (by decide) h.1 h.2⟩
  · rintro ⟨x,rfl⟩
    exact ⟨BitVec.le_toInt _,BitVec.toInt_lt⟩

theorem integer_roundtrip (x : BitVec 63) :
    ((counted (Literal.word (.integer x))).map BitVec.toInt) = some x.toInt := by
  rw [count_integer,Option.map_some,signed_value]

theorem boundary :
    encodable (-(2^62)) ∧ encodable (2^62-1) ∧ ¬encodable (2^62) ∧
    ¬encodable (-(2^62)-1) := by unfold encodable;omega

theorem alias_high :
    ptr 0 = ptr (2^61) ∧ tag (ptr 0) = 3 := by decide +kernel

/-- An index into the current invocation's external value table.
The same tag can have a different convention in a different image.
No arithmetic, field projection or literal comparison opens it. -/
def foreignWord (slot : BitVec 61) : Word := (slot.setWidth 64 <<< 3) ||| 7

theorem foreign_tag (slot : BitVec 61) : tag (foreignWord slot) = 7 := by
  exact Bits.low_three _ 7 (by decide)

theorem foreign_count (slot : BitVec 61) : counted (foreignWord slot) = none := by
  rw [counted,foreignWord,ite_eq_right (Bits.odd _ 7 (by decide) (by decide))]

theorem foreign_inj {a b : BitVec 61} (same : foreignWord a = foreignWord b) : a = b := by
  have eq := congrArg (fun w : Word => (w >>> 3).setWidth 61) same
  simp only [foreignWord,Bits.upper_word (w := 61) _ 7 le_rfl (by decide)] at eq
  exact eq

theorem foreign_not_ptr (slot : BitVec 61) (p : Nat) : foreignWord slot ≠ ptr p := by
  intro eq
  have wrong := congrArg tag eq
  rw [foreign_tag,(ptr_kind p).1] at wrong
  contradiction

theorem foreign_not_literal (slot : BitVec 61) (a : Literal) : foreignWord slot ≠ a.word := by
  intro eq
  exact (native a).2 ((congrArg tag eq.symm).trans (foreign_tag slot))

end Mettapedia.Machines.TIsa.EquationCompiler.Records
