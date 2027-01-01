module

public import Mathlib.Data.Nat.Bitwise

/-!
# Four sorts of entries in one table

A type and an executable body have independent specializations. A
numerical identity alone does not distinguish them. Two tag bits
select the role of the row and its interpretation. Only the body
instance splits the remaining field between a parameter map and the
number of arguments.

The bound applies on a read, even when building a new row already
checks it. An oversized parameter map can otherwise yield an older
instance or even an unspecialized body.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.StatementKeys

inductive Request where
  | call (count : Nat)
  | instanceOf (parameters count : Nat)
  | statement (used : Nat)
  | body (used : Nat)
  deriving DecidableEq

namespace Request

/-- The maximal region that decodes to the original request in this
layout. Clients may impose smaller bounds for their own operations. -/
def fits : Request → Bool
  | .call n | .statement n | .body n => decide (n < 2^30)
  | .instanceOf m n => decide (m < 2^24 ∧ n < 64)

/-- The host word, including wraparound for inputs outside the region. -/
def word (q : Request) : Nat :=
  (match q with
    | .call n => n
    | .instanceOf m n => 1 <<< 30 ||| (m <<< 6) ||| n
    | .statement n => 2 <<< 30 ||| n
    | .body n => 3 <<< 30 ||| n) % 2^32

def unpack (w : Nat) : Request :=
  if w < 2^30 then .call w
  else if w < 2^31 then .instanceOf ((w - 2^30) / 64) (w % 64)
  else if w < 3 * 2^30 then .statement (w - 2^31)
  else .body (w - 3 * 2^30)

private theorem bits {x k : Nat} (y : Nat) (h : x < 2^k) :
    (y <<< k ||| x) = y * 2^k + x := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]

theorem instance_word {m n : Nat} (map : m < 2^24) (count : n < 64) :
    word (.instanceOf m n) = 2^30 + 64 * m + n := by
  have bound : m <<< 6 ||| n < 2^30 := by
    rw [bits (k := 6) m count]
    omega
  unfold word
  simp only [Nat.or_assoc]
  rw [bits 1 bound, bits (k := 6) m count, Nat.mod_eq_of_lt (by omega)]
  omega

theorem decode {q : Request} (ok : q.fits = true) : unpack q.word = q := by
  cases q with
  | call n =>
    simp only [fits, decide_eq_true_eq] at ok
    simp only [word, Nat.mod_eq_of_lt (show n < 2^32 by omega), unpack, ite_eq_left ok]
  | instanceOf m n =>
    simp only [fits, decide_eq_true_eq] at ok
    rw [instance_word ok.1 ok.2]
    simp only [unpack]
    split <;> [omega; skip]
    split
    · congr 1 <;> omega
    · omega
  | statement n =>
    simp only [fits, decide_eq_true_eq] at ok
    simp only [word]
    rw [bits 2 ok, Nat.mod_eq_of_lt (by omega)]
    rw [unpack, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    exact congrArg statement (by omega)
  | body n =>
    simp only [fits, decide_eq_true_eq] at ok
    simp only [word]
    rw [bits 3 ok, Nat.mod_eq_of_lt (by omega)]
    rw [unpack, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact congrArg body (by omega)

theorem image {w : Nat} (h : w < 2^32) : (unpack w).fits = true := by
  unfold unpack
  split_ifs <;> simp only [fits, decide_eq_true_eq] <;> omega

theorem region (q : Request) : unpack q.word = q ↔ q.fits = true := by
  refine ⟨fun h => ?_, decode⟩
  have yes := image (w := q.word) (Nat.mod_lt _ (by decide))
  exact h ▸ yes

theorem exact {q r : Request} (hq : q.fits = true) (hr : r.fits = true) :
    q.word = r.word ↔ q = r := by
  refine ⟨fun e => ?_, by rintro rfl; rfl⟩
  exact (decode hq).symm.trans ((congrArg unpack e).trans (decode hr))

end Request

/-- Distinguish the first coordinate as well. A valid slot says
nothing about whose body is stored there without this coordinate. -/
def read {A : Type} (table : Nat → Nat → Option A) (owner : Nat) (q : Request) : Option A :=
  if q.fits then table owner q.word else none

def write {A : Type} (table : Nat → Nat → Option A) (owner : Nat) (q : Request) (v : A) :
    Nat → Nat → Option A :=
  fun i j => if q.fits && i == owner && j == q.word then some v else table i j

theorem after_write {A : Type} (table : Nat → Nat → Option A)
    (i j : Nat) (q r : Request) (v : A) :
    read (write table i q v) j r =
      if q.fits ∧ i = j ∧ q = r then some v else read table j r := by
  by_cases a : q.fits = true
  · by_cases b : r.fits = true
    · by_cases s : i = j
      · subst j
        by_cases e : q = r
        · subst r
          simp [read, write, a]
        · simp [read, write, a, b, Request.exact b a, e, Ne.symm e]
      · simp [read, write, a, b, s, Ne.symm s]
    · have diff : q ≠ r := by rintro rfl; contradiction
      simp [read, b, diff]
  · simp [read, write, a]

namespace Controls

open Request

theorem boundary :
    word (.instanceOf 16777215 63) = 2147483647 ∧
    word (.statement 0) = 2147483648 := by decide

theorem map_alias :
    word (.instanceOf 16777219 7) = word (.instanceOf 3 7) ∧
    word (.instanceOf 33554432 7) = word (.body 7) := by decide

theorem count_alias : word (.instanceOf 0 64) = word (.instanceOf 1 0) := by decide

theorem no_false_hit (t : Nat → Nat → Option Nat) :
    read (write t 8 (.instanceOf 3 7) 41) 8 (.instanceOf 16777219 7) = none := by
  simp [read, fits]

end Controls

end Mettapedia.Machines.StatementKeys
