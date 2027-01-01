module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.WordBounds

/-!
# Words proved available after an index

A region has a 64-bit length in bytes, hence fewer than 2^61 complete
words. Indices are words and address arithmetic is modular. Counts in
a reachability fact are natural numbers. The distinction matters for
both signed and unsigned comparisons.

An end comparison may be recorded before the starting index is known
to be small. That conclusion is conditional until an independent width
bound or a successful access supplies the missing premise.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.IndexFacts

open Records.WordBounds

def words (bytes : Word) : Nat := bytes.toNat / 8

def limit (bytes : Word) : Word := bytes >>> 3

def plus (x : Word) (k : Nat) := x + BitVec.ofNat 64 k

/-- At least n complete words remain, starting at index x. -/
def Room (bytes x : Word) (n : Nat) : Prop := x.toNat + n ≤ words bytes

/-- The extra word at the endpoint belongs to a strict comparison.
Equality and inequality alone are not lower-than comparisons. -/
def extra : Comparison → Option Nat
  | .lessUnsigned | .lessSigned => some 1
  | .lessEqualUnsigned | .lessEqualSigned => some 0
  | _ => none

variable {bytes x : Word} {k n d c : Nat} {test : Comparison}

theorem count (b : Word) : (limit b).toNat = words b := by
  rw [limit,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rfl

theorem short (b : Word) : words b < 2^61 := by
  unfold words
  omega

theorem small (room : Room bytes x n) : x.toNat < 2^61 := by
  unfold Room at room
  have := short bytes
  omega

theorem Room.fewer (room : Room bytes x n) (le : k ≤ n) : Room bytes x k :=
  Nat.le_trans (Nat.add_le_add_left le _) room

theorem exact_plus (index : x.toNat < 2^61) (step : k ≤ 2^61) :
    (plus x k).toNat = x.toNat + k := by
  have literal : (BitVec.ofNat 64 k).toNat = k := Nat.mod_eq_of_lt (by omega)
  rw [plus,plus_exact index.le (literal.le.trans step),literal]

private theorem nonnegative {v : Word} (h : v.toNat < 2^63) : v.toInt = v.toNat := by
  rw [BitVec.toInt,ite_eq_left (by omega)]

/-- Exact, including the boundary between the last word and the
first invalid one. Neither the addition nor the sign bit can wrap. -/
theorem compare_iff (kind : extra test = some d) (index : x.toNat < 2^61)
    (step : k ≤ 2^61) :
    test.evaluate (plus x k) (limit bytes) = true ↔ Room bytes x (k+d) := by
  have eq := exact_plus index step
  have top := count bytes
  have width := short bytes
  have le : plus x k ≤ limit bytes ↔ (plus x k).toNat ≤ (limit bytes).toNat := Iff.rfl
  have lt : plus x k < limit bytes ↔ (plus x k).toNat < (limit bytes).toNat := Iff.rfl
  have a : (plus x k).toInt = (plus x k).toNat := nonnegative (by omega)
  have b : (limit bytes).toInt = (limit bytes).toNat := nonnegative (by omega)
  cases test <;> simp [extra] at kind <;> subst d <;>
    simp only [Comparison.evaluate,decide_eq_true_eq,le,lt,BitVec.slt_iff_toInt_lt,
      BitVec.sle_iff_toInt_le,a,b,Room] <;> omega

/-- A comparison can be used after the base becomes known to point
inside this region. A non-strict comparison grants no extra word. -/
theorem after_comparison (kind : extra test = some d)
    (passed : test.evaluate (plus x k) (limit bytes))
    (index : x.toNat < words bytes) (step : k ≤ 2^61) (within : n ≤ k+d) :
    x.toNat + n ≤ words bytes :=
  ((compare_iff kind (index.trans (short bytes)) step).mp passed).fewer within

/-- Moving forward by c retains the suffix and its exact index. The
boundary c = n is valid as a pointer with zero words remaining. -/
theorem Room.advance (room : Room bytes x n) (step : c ≤ n) :
    (plus x c).toNat = x.toNat+c ∧ Room bytes (plus x c) (n-c) := by
  have span : c ≤ 2^61 := by have := short bytes; unfold Room at room; omega
  have eq := exact_plus (small room) span
  unfold Room at *
  exact ⟨eq,by omega⟩

/-- A successful access through an offset alias. Only the small base
permits transporting the knowledge back to the original index. -/
theorem from_shift (index : x.toNat < 2^61) (step : k ≤ 2^61)
    (read : Room bytes (plus x k) n) : Room bytes x (k+n) := by
  unfold Room at *
  rw [exact_plus index step] at read
  rwa [← Nat.add_assoc]

/-- A word right at the end must not be used. -/
theorem strict_needed :
    Comparison.lessEqualUnsigned.evaluate (plus 9 7) (limit 128) = true ∧
      ¬ Room 128 9 8 := by
  unfold Room words
  decide +kernel

/-- A large displacement fools the unsigned and signed checks even
when the base index itself is already known to be valid. -/
theorem wrapped :
    let k := 2^64-1
    Room 128 9 1 ∧ 8 ≤ k+1 ∧
      Comparison.lessUnsigned.evaluate (plus 9 k) (limit 128) = true ∧
      Comparison.lessSigned.evaluate (plus 9 k) (limit 128) = true ∧ ¬ Room 128 9 8 := by
  simp only [Room,words]
  decide +kernel

theorem signed_high_bit :
    let k := 2^63
    Room 128 9 1 ∧
      Comparison.lessSigned.evaluate (plus 9 k) (limit 128) = true ∧
      Comparison.lessUnsigned.evaluate (plus 9 k) (limit 128) = false ∧ ¬ Room 128 9 (k+1) := by
  simp only [Room,words]
  decide +kernel

theorem unknown_start :
    let x : Word := 18446744073709551615
    Room 128 (plus x 1) 1 ∧ ¬ Room 128 x 2 := by
  simp only [Room,words]
  decide +kernel

end Mettapedia.Machines.TIsa.EquationCompiler.IndexFacts
