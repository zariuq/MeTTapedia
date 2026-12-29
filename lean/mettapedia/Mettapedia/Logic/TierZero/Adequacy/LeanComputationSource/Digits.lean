module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.EvenOddRec
import Mathlib.Tactic.Ring

/-!
# Arithmetic with binary digits

`LeanLiterals.module` has 54 inferences for eleven judgments about numbers in binary digits, for example
`sum(a, b, c) |- sum(Even a, Odd b, Odd c)`. Here they are one inductive type (`Derived`), and the numbers of Lean say
what they derive. That the page has these inferences for the eleven judgments and no others is proved in
`Arithmetic.lean`.

* `holds_of_derived`: what is derived is true. This holds for all terms, whatever numbers one takes for those parts
  that are no digits.
* `derived_of_holds`: every true statement about numbers is derived.
* `answered_of_derived`: if the given terms write numbers, the last term of what is derived writes the right number.
* `proper_of_derived`: for most of the judgments it has no zero in front, if the given numbers have none. For the others
  it can have one, for example in a product by 0.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Arithmetic

/-! ## Numbers in binary digits -/

/-- A number in binary digits, the last digit first: `even n` is 2n and `odd n` is 2n + 1. Where the digits end there
may be another term. -/
inductive Digits (L : Type)
  | other (l : L)
  | zero
  | even (n : Digits L)
  | odd (n : Digits L)

namespace Digits
variable {L : Type}

/-- **The number `n`, without a zero in front.** So 6 is `even (odd (odd zero))`. -/
def number (n : Nat) : Digits L := n.binaryRec zero fun last _ others => bif last then odd others else even others

theorem number_zero : (number 0 : Digits L) = zero := Nat.binaryRec_zero _ _

theorem number_odd (n : Nat) : (number (2 * n + 1) : Digits L) = odd (number n) :=
  Nat.binaryRec_eq (motive := fun _ => Digits L) true n (.inr fun _ => rfl)

theorem number_even {n : Nat} (positive : n ≠ 0) : (number (2 * n) : Digits L) = even (number n) :=
  Nat.binaryRec_eq (motive := fun _ => Digits L) false n (.inr fun none => (positive none).elim)

/-- What holds of 0 and passes from n to 2n and to 2n + 1 holds of all numbers. For 2n one may take n to be positive. -/
theorem cases_digits {P : Nat → Prop} (zero : P 0) (even : ∀ n, n ≠ 0 → P n → P (2 * n))
    (odd : ∀ n, P n → P (2 * n + 1)) (n : Nat) : P n :=
  n.evenOddRec zero (fun n holds => by
    rcases Nat.eq_zero_or_pos n with rfl | positive
    · exact zero
    · exact even n positive.ne' holds) odd

/-- **The value**, where every other term `l` has the value `ρ l`. -/
def value (ρ : L → Nat) : Digits L → Nat
  | other l => ρ l
  | zero => 0
  | even n => 2 * n.value ρ
  | odd n => 2 * n.value ρ + 1

theorem value_number (ρ : L → Nat) (n : Nat) : (number n).value ρ = n := by
  induction n using cases_digits with
  | zero => rw [number_zero, value]
  | even n positive same => rw [number_even positive, value, same]
  | odd n same => rw [number_odd, value, same]

theorem number_injective : Function.Injective (number : Nat → Digits L) := fun m n same => by
  rw [← value_number (fun _ => 0) m, same, value_number]

/-- Whether there is no zero in front. -/
def Proper : Digits L → Prop
  | other _ | zero => True
  | even n => n ≠ zero ∧ n.Proper
  | odd n => n.Proper

theorem proper_number (n : Nat) : (number n : Digits L).Proper := by
  induction n using cases_digits with
  | zero => rw [number_zero]; trivial
  | even n positive proper =>
      rw [number_even positive]
      exact ⟨fun none => positive (number_injective (none.trans number_zero.symm)), proper⟩
  | odd n proper => rw [number_odd]; exact proper

/-- **The digits write the number `n`**, perhaps with zeros in front. -/
inductive Writes : Digits L → Nat → Prop
  | zero : Writes zero 0
  | even {t n} : Writes t n → Writes (even t) (2 * n)
  | odd {t n} : Writes t n → Writes (odd t) (2 * n + 1)

theorem writes_number (n : Nat) : Writes (number n : Digits L) n := by
  induction n using cases_digits with
  | zero => rw [number_zero]; exact .zero
  | even n positive writes => rw [number_even positive]; exact writes.even
  | odd n writes => rw [number_odd]; exact writes.odd

theorem Writes.value_eq {t : Digits L} {n : Nat} (writes : Writes t n) (ρ : L → Nat) : t.value ρ = n := by
  induction writes with
  | zero => rfl
  | even _ same => rw [value, same]
  | odd _ same => rw [value, same]

/-- **What has the same value everywhere is a number.** -/
theorem writes_of_value {t : Digits L} {n : Nat} (same : ∀ ρ, t.value ρ = n) : Writes t n := by
  have small : ∀ (bound : Nat) (t : Digits L), t.value (fun _ => bound) < bound →
      Writes t (t.value fun _ => bound) := by
    intro bound t
    induction t with
    | other l => exact fun less => (Nat.lt_irrefl _ less).elim
    | zero => exact fun _ => .zero
    | even t writes => exact fun less => (writes (by rw [value] at less; omega)).even
    | odd t writes => exact fun less => (writes (by rw [value] at less; omega)).odd
  have here := small (n + 1) t (by rw [same]; exact Nat.lt_succ_self n)
  rwa [same] at here

/-- A number can be written in one way without a zero in front. -/
theorem Writes.eq_number {t : Digits L} {n : Nat} (writes : Writes t n) (proper : t.Proper) : t = number n := by
  induction writes with
  | zero => rw [number_zero]
  | @even t n writes same =>
      obtain rfl := same proper.2
      rw [number_even]
      rintro rfl
      exact proper.1 number_zero
  | odd _ same => rw [number_odd, same proper]

/-- Digits without a zero in front have a positive value at 1, unless they are 0. -/
theorem Proper.positive : ∀ {t : Digits L}, t.Proper → t ≠ zero → 0 < t.value fun _ => 1
  | other _, _, _ => Nat.one_pos
  | zero, _, ne => (ne rfl).elim
  | even _, proper, _ => Nat.mul_pos (by decide) (proper.2.positive proper.1)
  | odd _, _, _ => Nat.succ_pos _
end Digits

/-! ## Statements about numbers -/

/-- The operations of Lean's library that the page computes. `digitwise i j k` has the digit `i` where only the second
number has 1, `j` where only the first has 1, and `k` where both have. -/
inductive Operation
  | add | sub | mul | pow | div | mod | shiftLeft | shiftRight | gcd
  | digitwise (i j k : Bool)

/-- **What an operation gives**, in Lean's own numbers. -/
def Operation.apply : Operation → Nat → Nat → Nat
  | .add, m, n => m + n
  | .sub, m, n => m - n
  | .mul, m, n => m * n
  | .pow, m, n => m ^ n
  | .div, m, n => m / n
  | .mod, m, n => m % n
  | .shiftLeft, m, n => m <<< n
  | .shiftRight, m, n => m >>> n
  | .gcd, m, n => m.gcd n
  | .digitwise i j k, m, n => Nat.bitwise (fun a b => if a then (if b then k else j) else b && i) m n

/-- **A statement about numbers**, with elements of `D` in the places of the numbers. -/
inductive Statement (D : Type)
  | next (a b : D)
  | sum (a b c : D)
  | less (a b : D)
  | product (a b c : D)
  | power (a b c : D)
  | quotient (a b q r : D)
  | behind (a b c : D)
  | residue (a b m r : D)
  | logarithm (a b : D)
  | follows (i : Bool) (a b : D)
  | gives (o : Operation) (a b c : D)

namespace Statement

def map {D E : Type} (f : D → E) : Statement D → Statement E
  | next a b => next (f a) (f b)
  | sum a b c => sum (f a) (f b) (f c)
  | less a b => less (f a) (f b)
  | product a b c => product (f a) (f b) (f c)
  | power a b c => power (f a) (f b) (f c)
  | quotient a b q r => quotient (f a) (f b) (f q) (f r)
  | behind a b c => behind (f a) (f b) (f c)
  | residue a b m r => residue (f a) (f b) (f m) (f r)
  | logarithm a b => logarithm (f a) (f b)
  | follows i a b => follows i (f a) (f b)
  | gives o a b c => gives o (f a) (f b) (f c)

/-- **What a statement says.** Division by 0 and the logarithm of 0 are Lean's: `a / 0 = 0`, `a % 0 = a` and
`log2 0 = 0`. -/
def Holds : Statement Nat → Prop
  | next a b => b = a + 1
  | sum a b c => c = a + b
  | less a b => a < b
  | product a b c => c = a * b
  | power a b c => c = a ^ b
  | quotient a b q r => q = a / b ∧ r = a % b
  | behind a b c => c = a / 2 ^ b
  | residue a b m r => r = a ^ b % m
  | logarithm a b => b = a.log2
  | follows i a b => b = 2 * a + i.toNat
  | gives o a b c => c = o.apply a b
end Statement

open Digits Statement

variable {L : Type}

/-! ## The inferences -/

/-- **What the inferences of the page derive.** Every constructor is one of them and has its name. -/
inductive Derived : Statement (Digits L) → Prop
  | nextZero : Derived (.next zero (odd zero))
  | nextEven {n} : Derived (.next (even n) (odd n))
  | nextOdd {n m} : Derived (.next n m) → Derived (.next (odd n) (even m))
  | zeroSum {b} : Derived (.sum zero b b)
  | sumZero {a} : Derived (.sum a zero a)
  | sumEvenEven {a b c} : Derived (.sum a b c) → Derived (.sum (even a) (even b) (even c))
  | sumEvenOdd {a b c} : Derived (.sum a b c) → Derived (.sum (even a) (odd b) (odd c))
  | sumOddEven {a b c} : Derived (.sum a b c) → Derived (.sum (odd a) (even b) (odd c))
  | sumOddOdd {a b c d} : Derived (.sum a b c) → Derived (.next c d) → Derived (.sum (odd a) (odd b) (even d))
  | less {a b c d} : Derived (.sum a d c) → Derived (.next c b) → Derived (.less a b)
  | zeroProduct {b} : Derived (.product zero b zero)
  | productZero {a} : Derived (.product a zero zero)
  | evenProduct {a b c} : Derived (.product a b c) → Derived (.product (even a) b (even c))
  | oddProduct {a b c d} : Derived (.product a b c) → Derived (.sum (even c) b d) → Derived (.product (odd a) b d)
  | powerZero {a} : Derived (.power a zero (odd zero))
  | powerEven {a b c d} : Derived (.power a b c) → Derived (.product c c d) → Derived (.power a (even b) d)
  | powerOdd {a b c d e} : Derived (.power a b c) → Derived (.product c c d) → Derived (.product a d e) →
      Derived (.power a (odd b) e)
  | quotient {a b q r c} : Derived (.product q b c) → Derived (.sum c r a) → Derived (.less r b) →
      Derived (.quotient a b q r)
  | quotientZero {a} : Derived (.quotient a zero zero a)
  | behindNone {a} : Derived (.behind a zero a)
  | behindAll {b} : Derived (.behind zero b zero)
  | behindEven {a b c d} : Derived (.next b d) → Derived (.behind a b c) → Derived (.behind (even a) d c)
  | behindOdd {a b c d} : Derived (.next b d) → Derived (.behind a b c) → Derived (.behind (odd a) d c)
  | residueZero {a m q r} : Derived (.quotient (odd zero) m q r) → Derived (.residue a zero m r)
  | residueEven {a b m s c q r} : Derived (.residue a b m s) → Derived (.product s s c) →
      Derived (.quotient c m q r) → Derived (.residue a (even b) m r)
  | residueOdd {a b m s c d q r} : Derived (.residue a b m s) → Derived (.product s s c) → Derived (.product a c d) →
      Derived (.quotient d m q r) → Derived (.residue a (odd b) m r)
  | givesSum {a b c} : Derived (.sum a b c) → Derived (.gives .add a b c)
  | givesDifference {a b c} : Derived (.sum c b a) → Derived (.gives .sub a b c)
  | givesNothing {a b} : Derived (.less a b) → Derived (.gives .sub a b zero)
  | givesProduct {a b c} : Derived (.product a b c) → Derived (.gives .mul a b c)
  | givesPower {a b c} : Derived (.power a b c) → Derived (.gives .pow a b c)
  | givesQuotient {a b q r} : Derived (.quotient a b q r) → Derived (.gives .div a b q)
  | givesRemainder {a b q r} : Derived (.quotient a b q r) → Derived (.gives .mod a b r)
  | givesShiftedZero {b} : Derived (.gives .shiftLeft zero b zero)
  | givesShifted {a b c d} : Derived (.less zero a) → Derived (.power (even (odd zero)) b d) →
      Derived (.product d a c) →
      Derived (.gives .shiftLeft a b c)
  | givesBehind {a b c} : Derived (.behind a b c) → Derived (.gives .shiftRight a b c)
  | givesDivisor {b} : Derived (.gives .gcd zero b b)
  | givesSmaller {a b c q r} : Derived (.less zero a) → Derived (.quotient b a q r) → Derived (.gives .gcd r a c) →
      Derived (.gives .gcd a b c)
  | logarithmZero : Derived (.logarithm zero zero)
  | logarithmOne : Derived (.logarithm (odd zero) zero)
  | logarithmEven {a b c} : Derived (.less zero a) → Derived (.logarithm a b) → Derived (.next b c) →
      Derived (.logarithm (even a) c)
  | logarithmOdd {a b c} : Derived (.less zero a) → Derived (.logarithm a b) → Derived (.next b c) →
      Derived (.logarithm (odd a) c)
  | followsOn {n} : Derived (.follows true n (odd n))
  | followsZero : Derived (.follows false zero zero)
  | followsEven {n} : Derived (.follows false (even n) (even (even n)))
  | followsOdd {n} : Derived (.follows false (odd n) (even (odd n)))
  | givesSecond {j k b} : Derived (.gives (.digitwise true j k) zero b b)
  | givesNoSecond {j k b} : Derived (.gives (.digitwise false j k) zero b zero)
  | givesFirst {i k a} : Derived (.gives (.digitwise i true k) a zero a)
  | givesNoFirst {i k a} : Derived (.gives (.digitwise i false k) a zero zero)
  | givesEvenEven {i j k a b c d} : Derived (.gives (.digitwise i j k) a b c) → Derived (.follows false c d) →
      Derived (.gives (.digitwise i j k) (even a) (even b) d)
  | givesEvenOdd {i j k a b c d} : Derived (.gives (.digitwise i j k) a b c) → Derived (.follows i c d) →
      Derived (.gives (.digitwise i j k) (even a) (odd b) d)
  | givesOddEven {i j k a b c d} : Derived (.gives (.digitwise i j k) a b c) → Derived (.follows j c d) →
      Derived (.gives (.digitwise i j k) (odd a) (even b) d)
  | givesOddOdd {i j k a b c d} : Derived (.gives (.digitwise i j k) a b c) → Derived (.follows k c d) →
      Derived (.gives (.digitwise i j k) (odd a) (odd b) d)

/-! ## What is derived is true -/

section Numbers

theorem digitwise_zero (i j k : Bool) (n : Nat) : (Operation.digitwise i j k).apply 0 n = if i then n else 0 :=
  (Nat.bitwise_zero_left n).trans (by simp)

theorem digitwise_at_zero (i j k : Bool) (m : Nat) : (Operation.digitwise i j k).apply m 0 = if j then m else 0 :=
  (Nat.bitwise_zero_right m).trans (by simp)

/-- The operation is applied digit by digit. -/
theorem digitwise_digits (i j k x y : Bool) (m n : Nat) :
    (Operation.digitwise i j k).apply (2 * m + x.toNat) (2 * n + y.toNat) =
      2 * (Operation.digitwise i j k).apply m n + (if x then (if y then k else j) else y && i).toNat := by
  rw [← Nat.bit_val, ← Nat.bit_val, ← Nat.bit_val]
  exact Nat.bitwise_bit (by simp) x m y n

theorem log2_odd {n : Nat} (positive : n ≠ 0) : (2 * n + 1).log2 = n.log2 + 1 := by
  rw [Nat.log2_def, ite_eq_left (by omega), show (2 * n + 1) / 2 = n by omega]

theorem half_behind (m n : Nat) (x : Bool) : (2 * m + x.toNat) / 2 ^ (n + 1) = m / 2 ^ n := by
  rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
  congr 1
  cases x
  · exact Nat.mul_div_cancel_left m (by decide)
  · rw [Bool.toNat_true]
    omega

theorem residue_square (a b m : Nat) : a ^ b % m * (a ^ b % m) % m = a ^ (2 * b) % m := by
  rw [← Nat.mul_mod, ← pow_add, Nat.two_mul]

theorem residue_next (a b m : Nat) : a * (a ^ b % m * (a ^ b % m)) % m = a ^ (2 * b + 1) % m := by
  rw [Nat.mul_mod, residue_square, ← Nat.mul_mod, ← pow_succ']
end Numbers

/-- **What is derived is true**, whatever numbers one takes for the parts that are no digits. -/
theorem holds_of_derived (ρ : L → Nat) {x : Statement (Digits L)} (derived : Derived x) : (x.map (value ρ)).Holds := by
  induction derived <;> simp only [Statement.map, Holds, value] at *
  all_goals try omega
  case evenProduct same => rw [same, Nat.mul_assoc]
  case oddProduct product sum => rw [sum, product]; ring
  case powerZero => exact (pow_zero _).symm
  case powerEven power square => rw [square, power]; ring
  case powerOdd power square product => rw [product, square, power]; ring
  case quotient product sum less =>
    have positive : 0 < value ρ _ := Nat.zero_lt_of_lt less
    rw [sum, product, Nat.add_comm]
    exact ⟨by rw [Nat.add_mul_div_right _ _ positive, Nat.div_eq_of_lt less, Nat.zero_add],
      by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt less]⟩
  case behindAll => exact (Nat.zero_div _).symm
  case behindEven next behind => rw [next, behind]; exact (half_behind _ _ false).symm
  case behindOdd next behind => rw [next, behind]; exact (half_behind _ _ true).symm
  case residueZero quotient => exact quotient.2
  case residueEven root square quotient => rw [quotient.2, square, root, residue_square]
  case residueOdd root square product quotient => rw [quotient.2, product, square, root, residue_next]
  case givesSum same => exact same
  case givesDifference same => exact (Nat.sub_eq_of_eq_add same).symm
  case givesNothing less => exact (Nat.sub_eq_zero_of_le less.le).symm
  case givesProduct same => exact same
  case givesPower same => exact same
  case givesQuotient same => exact same.1
  case givesRemainder same => exact same.2
  case givesShiftedZero => exact (Nat.zero_shiftLeft _).symm
  case givesShifted _ power product =>
    rw [product, power]
    exact (Nat.mul_comm _ _).trans (Nat.shiftLeft_eq _ _).symm
  case givesBehind same => exact same.trans (Nat.shiftRight_eq_div_pow _ _).symm
  case givesDivisor => exact (Nat.gcd_zero_left _).symm
  case givesSmaller less quotient same => rw [same, quotient.2]; exact (Nat.gcd_rec _ _).symm
  case logarithmZero => exact Nat.log2_zero.symm
  case logarithmOne => decide
  case logarithmEven less root next => rw [next, root, Nat.log2_two_mul less.ne']
  case logarithmOdd less root next => rw [next, root, log2_odd less.ne']
  case followsOn => rfl
  case followsZero => rfl
  case followsEven => rfl
  case followsOdd => rfl
  case givesSecond => exact (digitwise_zero true _ _ _).symm
  case givesNoSecond => exact (digitwise_zero false _ _ _).symm
  case givesFirst => exact (digitwise_at_zero _ true _ _).symm
  case givesNoFirst => exact (digitwise_at_zero _ false _ _).symm
  case givesEvenEven same follows => rw [follows, same]; exact (digitwise_digits _ _ _ false false _ _).symm
  case givesEvenOdd same follows => rw [follows, same]; exact (digitwise_digits _ _ _ false true _ _).symm
  case givesOddEven same follows => rw [follows, same]; exact (digitwise_digits _ _ _ true false _ _).symm
  case givesOddOdd same follows => rw [follows, same]; exact (digitwise_digits _ _ _ true true _ _).symm

/-! ## What is true is derived -/

theorem number_one : (number 1 : Digits L) = odd zero := (number_odd 0).trans (congrArg odd number_zero)

theorem number_two : (number 2 : Digits L) = even (odd zero) :=
  (number_even Nat.one_ne_zero).trans (congrArg even number_one)

theorem derived_next (n : Nat) : Derived (.next (number n : Digits L) (number (n + 1))) := by
  induction n using cases_digits with
  | zero => rw [number_zero, Nat.zero_add, number_one]; exact .nextZero
  | even n positive _ => rw [number_even positive, number_odd]; exact .nextEven
  | odd n derived =>
      rw [number_odd, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, number_even n.succ_ne_zero]
      exact .nextOdd derived

theorem derived_sum (m n : Nat) : Derived (.sum (number m : Digits L) (number n) (number (m + n))) := by
  induction m using cases_digits generalizing n with
  | zero => rw [number_zero, Nat.zero_add]; exact .zeroSum
  | even m positive derived =>
      induction n using cases_digits with
      | zero => rw [number_zero, Nat.add_zero]; exact .sumZero
      | even n positive' _ =>
          rw [show 2 * m + 2 * n = 2 * (m + n) by omega, number_even positive, number_even positive',
            number_even (by omega)]
          exact .sumEvenEven (derived n)
      | odd n _ =>
          rw [show 2 * m + (2 * n + 1) = 2 * (m + n) + 1 by omega, number_even positive, number_odd, number_odd]
          exact .sumEvenOdd (derived n)
  | odd m derived =>
      induction n using cases_digits with
      | zero => rw [number_zero, Nat.add_zero]; exact .sumZero
      | even n positive _ =>
          rw [show 2 * m + 1 + 2 * n = 2 * (m + n) + 1 by omega, number_odd, number_even positive, number_odd]
          exact .sumOddEven (derived n)
      | odd n _ =>
          rw [show 2 * m + 1 + (2 * n + 1) = 2 * (m + n + 1) by omega, number_odd, number_odd,
            number_even (m + n).succ_ne_zero]
          exact .sumOddOdd (derived n) (derived_next _)

/-- The other way to write 0 can be added to a positive number. -/
theorem derived_sum_even_zero {n : Nat} (positive : n ≠ 0) :
    Derived (.sum (even zero : Digits L) (number n) (number n)) := by
  induction n using cases_digits with
  | zero => exact (positive rfl).elim
  | even n some _ => rw [number_even some]; exact .sumEvenEven .zeroSum
  | odd n _ => rw [number_odd]; exact .sumEvenOdd .zeroSum

theorem derived_less {m n : Nat} (less : m < n) : Derived (.less (number m : Digits L) (number n)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt less
  exact .less (derived_sum m d) (derived_next (m + d))

theorem derived_positive {n : Nat} (positive : n ≠ 0) : Derived (.less (zero : Digits L) (number n)) :=
  number_zero ▸ derived_less (Nat.pos_of_ne_zero positive)

theorem derived_product (m n : Nat) : Derived (.product (number m : Digits L) (number n) (number (m * n))) := by
  rcases eq_or_ne n 0 with rfl | some
  · rw [Nat.mul_zero, number_zero]
    exact .productZero
  induction m using cases_digits with
  | zero => rw [Nat.zero_mul, number_zero]; exact .zeroProduct
  | even m positive derived =>
      rw [number_even positive, Nat.mul_assoc, number_even (Nat.mul_ne_zero positive some)]
      exact .evenProduct derived
  | odd m derived =>
      rw [number_odd, show (2 * m + 1) * n = 2 * (m * n) + n by ring]
      refine .oddProduct derived ?_
      rcases eq_or_ne (m * n) 0 with none | positive
      · rw [none, number_zero, Nat.mul_zero, Nat.zero_add]
        exact derived_sum_even_zero some
      · rw [← number_even positive]
        exact derived_sum _ _

theorem derived_power (m n : Nat) : Derived (.power (number m : Digits L) (number n) (number (m ^ n))) := by
  induction n using cases_digits with
  | zero => rw [pow_zero, number_zero, number_one]; exact .powerZero
  | even n positive derived =>
      rw [number_even positive, Nat.two_mul, pow_add]
      exact .powerEven derived (derived_product _ _)
  | odd n derived =>
      rw [number_odd, pow_succ', Nat.two_mul, pow_add]
      exact .powerOdd derived (derived_product _ _) (derived_product _ _)

theorem derived_quotient (m n : Nat) :
    Derived (.quotient (number m : Digits L) (number n) (number (m / n)) (number (m % n))) := by
  rcases Nat.eq_zero_or_pos n with rfl | positive
  · rw [Nat.div_zero, Nat.mod_zero, number_zero]
    exact .quotientZero
  · have sum := derived_sum (L := L) (m / n * n) (m % n)
    rw [Nat.div_add_mod'] at sum
    exact .quotient (derived_product (m / n) n) sum (derived_less (Nat.mod_lt m positive))

theorem derived_behind (m n : Nat) : Derived (.behind (number m : Digits L) (number n) (number (m / 2 ^ n))) := by
  induction n generalizing m with
  | zero => rw [pow_zero, Nat.div_one, number_zero]; exact .behindNone
  | succ n derived =>
      induction m using cases_digits with
      | zero => rw [Nat.zero_div, number_zero]; exact .behindAll
      | even m positive _ =>
          rw [number_even positive, show 2 * m / 2 ^ (n + 1) = m / 2 ^ n from half_behind m n false]
          exact .behindEven (derived_next n) (derived m)
      | odd m _ =>
          rw [number_odd, show (2 * m + 1) / 2 ^ (n + 1) = m / 2 ^ n from half_behind m n true]
          exact .behindOdd (derived_next n) (derived m)

theorem derived_residue (a b m : Nat) :
    Derived (.residue (number a : Digits L) (number b) (number m) (number (a ^ b % m))) := by
  induction b using cases_digits with
  | zero =>
      rw [pow_zero, number_zero]
      exact .residueZero (number_one ▸ derived_quotient 1 m)
  | even b positive derived =>
      rw [number_even positive, ← residue_square]
      exact .residueEven derived (derived_product _ _) (derived_quotient _ m)
  | odd b derived =>
      rw [number_odd, ← residue_next]
      exact .residueOdd derived (derived_product _ _) (derived_product _ _) (derived_quotient _ m)

theorem derived_logarithm (m : Nat) : Derived (.logarithm (number m : Digits L) (number m.log2)) := by
  induction m using cases_digits with
  | zero => rw [Nat.log2_zero, number_zero]; exact .logarithmZero
  | even m positive derived =>
      rw [number_even positive, Nat.log2_two_mul positive]
      exact .logarithmEven (derived_positive positive) derived (derived_next _)
  | odd m derived =>
      rcases eq_or_ne m 0 with rfl | positive
      · rw [number_odd, number_zero, show Nat.log2 (2 * 0 + 1) = 0 by decide, number_zero]
        exact .logarithmOne
      · rw [number_odd, log2_odd positive]
        exact .logarithmOdd (derived_positive positive) derived (derived_next _)

theorem derived_follows : ∀ (i : Bool) (m : Nat), Derived (.follows i (number m : Digits L) (number (2 * m + i.toNat)))
  | true, m => by rw [Bool.toNat_true, number_odd]; exact .followsOn
  | false, m => by
      rw [Bool.toNat_false, Nat.add_zero]
      induction m using cases_digits with
      | zero => rw [Nat.mul_zero, number_zero]; exact .followsZero
      | even m positive _ =>
          rw [number_even (Nat.mul_ne_zero two_ne_zero positive), number_even positive]
          exact .followsEven
      | odd m _ => rw [number_even (2 * m).succ_ne_zero, number_odd]; exact .followsOdd

theorem derived_gcd (m n : Nat) : Derived (.gives .gcd (number m : Digits L) (number n) (number (m.gcd n))) := by
  induction m using Nat.strong_induction_on generalizing n with
  | _ m derived =>
    rcases eq_or_ne m 0 with rfl | positive
    · rw [Nat.gcd_zero_left, number_zero]
      exact .givesDivisor
    · rw [Nat.gcd_rec]
      exact .givesSmaller (derived_positive positive) (derived_quotient n m)
        (derived _ (Nat.mod_lt n (Nat.pos_of_ne_zero positive)) m)

theorem derived_digitwise (i j k : Bool) (m n : Nat) : Derived (.gives (.digitwise i j k) (number m : Digits L)
    (number n) (number ((Operation.digitwise i j k).apply m n))) := by
  induction m using cases_digits generalizing n with
  | zero =>
      rw [digitwise_zero, number_zero]
      cases i
      · exact number_zero ▸ .givesNoSecond
      · exact .givesSecond
  | even m positive derived =>
      induction n using cases_digits with
      | zero =>
          rw [digitwise_at_zero, number_zero]
          cases j
          · exact number_zero ▸ .givesNoFirst
          · exact .givesFirst
      | even n positive' _ =>
          rw [show (Operation.digitwise i j k).apply (2 * m) (2 * n) = _ from digitwise_digits i j k false false m n,
            number_even positive, number_even positive']
          exact .givesEvenEven (derived n) (derived_follows false _)
      | odd n _ =>
          rw [show (Operation.digitwise i j k).apply (2 * m) (2 * n + 1) = _ from
            digitwise_digits i j k false true m n, number_even positive, number_odd]
          exact .givesEvenOdd (derived n) (derived_follows i _)
  | odd m derived =>
      induction n using cases_digits with
      | zero =>
          rw [digitwise_at_zero, number_zero]
          cases j
          · exact number_zero ▸ .givesNoFirst
          · exact .givesFirst
      | even n positive _ =>
          rw [show (Operation.digitwise i j k).apply (2 * m + 1) (2 * n) = _ from
            digitwise_digits i j k true false m n, number_odd, number_even positive]
          exact .givesOddEven (derived n) (derived_follows j _)
      | odd n _ =>
          rw [show (Operation.digitwise i j k).apply (2 * m + 1) (2 * n + 1) = _ from
            digitwise_digits i j k true true m n, number_odd, number_odd]
          exact .givesOddOdd (derived n) (derived_follows k _)

theorem derived_gives (o : Operation) (m n : Nat) :
    Derived (.gives o (number m : Digits L) (number n) (number (o.apply m n))) := by
  cases o with
  | add => exact .givesSum (derived_sum m n)
  | sub =>
      rcases Nat.lt_or_ge m n with less | least
      · rw [show Operation.sub.apply m n = 0 from Nat.sub_eq_zero_of_le less.le, number_zero]
        exact .givesNothing (derived_less less)
      · have sum := derived_sum (L := L) (m - n) n
        rw [Nat.sub_add_cancel least] at sum
        exact .givesDifference sum
  | mul => exact .givesProduct (derived_product m n)
  | pow => exact .givesPower (derived_power m n)
  | div => exact .givesQuotient (derived_quotient m n)
  | mod => exact .givesRemainder (derived_quotient m n)
  | shiftLeft =>
      rw [show Operation.shiftLeft.apply m n = 2 ^ n * m from (Nat.shiftLeft_eq m n).trans (Nat.mul_comm _ _)]
      by_cases none : m = 0
      · rw [none, Nat.mul_zero, number_zero]
        exact .givesShiftedZero
      · exact .givesShifted (derived_positive none) (number_two ▸ derived_power 2 n) (derived_product _ _)
  | shiftRight =>
      rw [show Operation.shiftRight.apply m n = m / 2 ^ n from Nat.shiftRight_eq_div_pow m n]
      exact .givesBehind (derived_behind m n)
  | gcd => exact derived_gcd m n
  | digitwise i j k => exact derived_digitwise i j k m n

/-- **Every true statement about numbers is derived.** -/
theorem derived_of_holds {x : Statement Nat} (holds : x.Holds) : Derived (x.map number : Statement (Digits L)) := by
  cases x with
  | next a b => obtain rfl := holds; exact derived_next a
  | sum a b c => obtain rfl := holds; exact derived_sum a b
  | less a b => exact derived_less holds
  | product a b c => obtain rfl := holds; exact derived_product a b
  | power a b c => obtain rfl := holds; exact derived_power a b
  | quotient a b q r => obtain ⟨rfl, rfl⟩ := holds; exact derived_quotient a b
  | behind a b c => obtain rfl := holds; exact derived_behind a b
  | residue a b m r => obtain rfl := holds; exact derived_residue a b m
  | logarithm a b => obtain rfl := holds; exact derived_logarithm a
  | follows i a b => obtain rfl := holds; exact derived_follows i a
  | gives o a b c => obtain rfl := holds; exact derived_gives o a b

theorem map_map {D E G : Type} (f : D → E) (g : E → G) (x : Statement D) : (x.map f).map g = x.map (g ∘ f) := by
  cases x <;> rfl

theorem map_id {D : Type} (x : Statement D) : x.map id = x := by cases x <;> rfl

/-- **Exactly the true statements about numbers are derived.** -/
theorem derived_iff_holds (x : Statement Nat) : Derived (x.map number : Statement (Digits L)) ↔ x.Holds := by
  refine ⟨fun derived => ?_, derived_of_holds⟩
  have holds := holds_of_derived (fun _ => 0) derived
  rwa [map_map, show value (fun _ : L => 0) ∘ number = id from funext (value_number _), map_id] at holds

/-! ## The last term -/

namespace Statement

/-- **What the last term of a statement has to write**, given what the others write. For `quotient` these are the last
two terms, and `less` has none. -/
def Answered {D : Type} (Writes : D → Nat → Prop) : Statement D → Prop
  | next a b => ∀ m, Writes a m → Writes b (m + 1)
  | sum a b c => ∀ m n, Writes a m → Writes b n → Writes c (m + n)
  | less a b => ∀ m n, Writes a m → Writes b n → m < n
  | product a b c => ∀ m n, Writes a m → Writes b n → Writes c (m * n)
  | power a b c => ∀ m n, Writes a m → Writes b n → Writes c (m ^ n)
  | quotient a b q r => ∀ m n, Writes a m → Writes b n → Writes q (m / n) ∧ Writes r (m % n)
  | behind a b c => ∀ m n, Writes a m → Writes b n → Writes c (m / 2 ^ n)
  | residue a b k r => ∀ m n l, Writes a m → Writes b n → Writes k l → Writes r (m ^ n % l)
  | logarithm a b => ∀ m, Writes a m → Writes b m.log2
  | follows i a b => ∀ m, Writes a m → Writes b (2 * m + i.toNat)
  | gives o a b c => ∀ m n, Writes a m → Writes b n → Writes c (o.apply m n)
end Statement

/-- **The last term of what is derived writes the right number.** So nothing is derived for it where there is no such
number. -/
theorem answered_of_derived {x : Statement (Digits L)} (derived : Derived x) : x.Answered Digits.Writes := by
  have holds := fun ρ => holds_of_derived ρ derived
  cases x with
  | next a b => exact fun m wa => writes_of_value fun ρ => (holds ρ).trans (by rw [wa.value_eq])
  | sum a b c => exact fun m n wa wb => writes_of_value fun ρ => (holds ρ).trans (by rw [wa.value_eq, wb.value_eq])
  | less a b =>
      intro m n wa wb
      have less : value (fun _ => 0) a < value (fun _ => 0) b := holds fun _ => 0
      rwa [wa.value_eq, wb.value_eq] at less
  | product a b c => exact fun m n wa wb => writes_of_value fun ρ => (holds ρ).trans (by rw [wa.value_eq, wb.value_eq])
  | power a b c => exact fun m n wa wb => writes_of_value fun ρ => (holds ρ).trans (by rw [wa.value_eq, wb.value_eq])
  | quotient a b q r =>
      exact fun m n wa wb => ⟨writes_of_value fun ρ => (holds ρ).1.trans (by rw [wa.value_eq, wb.value_eq]),
        writes_of_value fun ρ => (holds ρ).2.trans (by rw [wa.value_eq, wb.value_eq])⟩
  | behind a b c => exact fun m n wa wb => writes_of_value fun ρ => (holds ρ).trans (by rw [wa.value_eq, wb.value_eq])
  | residue a b k r =>
      exact fun m n l wa wb wk => writes_of_value fun ρ => (holds ρ).trans (by
        rw [wa.value_eq, wb.value_eq, wk.value_eq])
  | logarithm a b => exact fun m wa => writes_of_value fun ρ => (holds ρ).trans (by rw [wa.value_eq])
  | follows i a b => exact fun m wa => writes_of_value fun ρ => (holds ρ).trans (by rw [wa.value_eq])
  | gives o a b c => exact fun m n wa wb => writes_of_value fun ρ => (holds ρ).trans (by rw [wa.value_eq, wb.value_eq])

/-! ## Zeros in front -/

theorem next_ne_zero {n m : Digits L} (derived : Derived (.next n m)) : m ≠ zero := by
  rintro rfl
  have holds : 0 = n.value (fun _ => 0) + 1 := holds_of_derived (fun _ => 0) derived
  omega

theorem product_ne_zero {a b c : Digits L} (derived : Derived (.product a b c)) (first : a.Proper) (second : b.Proper)
    (some : a ≠ zero) (some' : b ≠ zero) : c ≠ zero := by
  rintro rfl
  have holds : 0 = a.value (fun _ => 1) * b.value fun _ => 1 := holds_of_derived (fun _ => 1) derived
  exact (Nat.mul_pos (first.positive some) (second.positive some')).ne holds

/-- The operations that never write a zero in front of the result. -/
def Operation.single : Operation → Bool
  | .add | .pow | .shiftLeft | .shiftRight | .digitwise .. => true
  | _ => false

/-- **Which statements have no zero in front of the last term**, if there is none in front of the given ones. For a
product by 0 this is not so, and nothing is said about the judgments that are not named here. For sums two more facts
are needed, about the two ways to write 0. -/
def Statement.Proper : Statement (Digits L) → Prop
  | .next a b => a.Proper → b.Proper
  | .sum a b c => (a.Proper → b.Proper → c.Proper) ∧ (a = zero → c = b) ∧
      (a = even zero → b ≠ zero → b.Proper → c.Proper)
  | .product a b c => a.Proper → b.Proper → b ≠ zero ∨ a = zero → c.Proper
  | .power a b c => a.Proper → b.Proper → c.Proper
  | .behind a _ c => a.Proper → c.Proper
  | .logarithm a b => a.Proper → b.Proper
  | .follows _ a b => a.Proper → b.Proper
  | .gives o a b c => a.Proper → b.Proper → o.single = true ∨ o = .mul ∧ (b ≠ zero ∨ a = zero) → c.Proper
  | _ => True

theorem proper_of_derived {x : Statement (Digits L)} (derived : Derived x) : x.Proper := by
  induction derived with
  | nextZero => exact fun _ => trivial
  | nextEven => exact fun proper => proper.2
  | nextOdd derived same => exact fun proper => ⟨next_ne_zero derived, same proper⟩
  | zeroSum => exact ⟨fun _ proper => proper, fun _ => rfl, nofun⟩
  | sumZero => exact ⟨fun proper _ => proper, id, fun _ some => (some rfl).elim⟩
  | @sumEvenEven a b c derived sum =>
      refine ⟨fun first second => ⟨?_, sum.1 first.2 second.2⟩, nofun, fun same _ proper => ?_⟩
      · rintro rfl
        have holds : 0 = a.value (fun _ => 1) + b.value fun _ => 1 := holds_of_derived (fun _ => 1) derived
        have positive := first.2.positive first.1
        omega
      · rw [sum.2.1 (Digits.even.inj same)]
        exact proper
  | sumEvenOdd _ sum =>
      refine ⟨fun first second => sum.1 first.2 second, nofun, fun same _ proper => ?_⟩
      rw [sum.2.1 (Digits.even.inj same)]
      exact proper
  | sumOddEven _ sum => exact ⟨fun first second => sum.1 first second.2, nofun, nofun⟩
  | sumOddOdd _ derived sum next =>
      exact ⟨fun first second => ⟨next_ne_zero derived, next (sum.1 first second)⟩, nofun, nofun⟩
  | zeroProduct | productZero => exact fun _ _ _ => trivial
  | evenProduct derived product =>
      intro first second either
      have some := either.resolve_right nofun
      exact ⟨product_ne_zero derived first.2 second first.1 some, product first.2 second (.inl some)⟩
  | @oddProduct a b c d _ _ product sum =>
      intro first second either
      have some := either.resolve_right nofun
      by_cases none : c = zero
      · exact sum.2.2 (congrArg even none) some second
      · exact sum.1 ⟨none, product first second (.inl some)⟩ second
  | powerZero => exact fun _ _ => trivial
  | powerEven _ _ power square =>
      exact fun first second => square (power first second.2) (power first second.2) (ne_or_eq _ _)
  | @powerOdd a b c d e derived squared _ power square product =>
      intro first second
      refine product first (square (power first second) (power first second) (ne_or_eq _ _)) ?_
      rcases eq_or_ne a zero with none | some
      · exact .inr none
      · refine .inl (product_ne_zero squared (power first second) (power first second) ?_ ?_) <;>
        · rintro rfl
          have holds : 0 = a.value (fun _ => 1) ^ b.value fun _ => 1 := holds_of_derived (fun _ => 1) derived
          exact (Nat.pow_pos (first.positive some)).ne holds
  | behindNone | behindAll => exact id
  | behindEven _ _ _ behind => exact fun proper => behind proper.2
  | behindOdd _ _ _ behind => exact behind
  | givesSum _ sum => exact fun first second _ => sum.1 first second
  | givesProduct _ product => exact fun first second which => product first second (which.resolve_left nofun).2
  | givesPower _ power => exact fun first second _ => power first second
  | givesBehind _ behind => exact fun first _ _ => behind first
  | givesNothing | givesShiftedZero | givesNoSecond | givesNoFirst => exact fun _ _ _ => trivial
  | @givesShifted a b c d positive _ _ _ power product =>
      intro first second _
      have some : a ≠ zero := by
        rintro rfl
        exact (Nat.lt_irrefl _) (holds_of_derived (fun _ => 0) positive)
      exact product (power ⟨nofun, trivial⟩ second) first (.inl some)
  | givesDifference | givesQuotient | givesRemainder | givesDivisor | givesSmaller =>
      exact fun _ _ which => which.elim nofun nofun
  | logarithmZero | logarithmOne => exact fun _ => trivial
  | logarithmEven _ _ _ _ root next => exact fun proper => next (root proper.2)
  | logarithmOdd _ _ _ _ root next => exact fun proper => next (root proper)
  | followsOn => exact id
  | followsZero => exact id
  | followsEven | followsOdd => exact fun proper => ⟨nofun, proper⟩
  | givesSecond => exact fun _ second _ => second
  | givesFirst => exact fun first _ _ => first
  | givesEvenEven _ _ gives follows => exact fun first second _ => follows (gives first.2 second.2 (.inl rfl))
  | givesEvenOdd _ _ gives follows => exact fun first second _ => follows (gives first.2 second (.inl rfl))
  | givesOddEven _ _ gives follows => exact fun first second _ => follows (gives first second.2 (.inl rfl))
  | givesOddOdd _ _ gives follows => exact fun first second _ => follows (gives first second (.inl rfl))
  | less | quotient | quotientZero | residueZero | residueEven | residueOdd => trivial

/-! ## One answer

For given numbers these judgments are derived for exactly one last term, the number without a zero in front. -/

theorem next_iff (m : Nat) (c : Digits L) : Derived (.next (number m) c) ↔ c = number (m + 1) :=
  ⟨fun derived => (answered_of_derived derived m (writes_number m)).eq_number
    (proper_of_derived derived (proper_number m)), (· ▸ derived_next m)⟩

theorem sum_iff (m n : Nat) (c : Digits L) : Derived (.sum (number m) (number n) c) ↔ c = number (m + n) :=
  ⟨fun derived => (answered_of_derived derived m n (writes_number m) (writes_number n)).eq_number
    ((proper_of_derived derived).1 (proper_number m) (proper_number n)), (· ▸ derived_sum m n)⟩

theorem some_or_none {m n : Nat} (either : n ≠ 0 ∨ m = 0) :
    (number n : Digits L) ≠ zero ∨ (number m : Digits L) = zero := by
  rcases either with some | rfl
  · exact .inl fun none => some (number_injective (none.trans number_zero.symm))
  · exact .inr number_zero

theorem product_iff {m n : Nat} (either : n ≠ 0 ∨ m = 0) (c : Digits L) :
    Derived (.product (number m) (number n) c) ↔ c = number (m * n) :=
  ⟨fun derived => (answered_of_derived derived m n (writes_number m) (writes_number n)).eq_number
    (proper_of_derived derived (proper_number m) (proper_number n) (some_or_none either)), (· ▸ derived_product m n)⟩

theorem power_iff (m n : Nat) (c : Digits L) : Derived (.power (number m) (number n) c) ↔ c = number (m ^ n) :=
  ⟨fun derived => (answered_of_derived derived m n (writes_number m) (writes_number n)).eq_number
    (proper_of_derived derived (proper_number m) (proper_number n)), (· ▸ derived_power m n)⟩

theorem behind_iff (m n : Nat) (c : Digits L) : Derived (.behind (number m) (number n) c) ↔ c = number (m / 2 ^ n) :=
  ⟨fun derived => (answered_of_derived derived m n (writes_number m) (writes_number n)).eq_number
    (proper_of_derived derived (proper_number m)), (· ▸ derived_behind m n)⟩

theorem logarithm_iff (m : Nat) (c : Digits L) : Derived (.logarithm (number m) c) ↔ c = number m.log2 :=
  ⟨fun derived => (answered_of_derived derived m (writes_number m)).eq_number
    (proper_of_derived derived (proper_number m)), (· ▸ derived_logarithm m)⟩

theorem follows_iff (i : Bool) (m : Nat) (c : Digits L) :
    Derived (.follows i (number m) c) ↔ c = number (2 * m + i.toNat) :=
  ⟨fun derived => (answered_of_derived derived m (writes_number m)).eq_number
    (proper_of_derived derived (proper_number m)), (· ▸ derived_follows i m)⟩

theorem gives_iff {o : Operation} {m n : Nat} (which : o.single = true ∨ o = .mul ∧ (n ≠ 0 ∨ m = 0)) (c : Digits L) :
    Derived (.gives o (number m) (number n) c) ↔ c = number (o.apply m n) :=
  ⟨fun derived => (answered_of_derived derived m n (writes_number m) (writes_number n)).eq_number
    (proper_of_derived derived (proper_number m) (proper_number n) (which.imp_right (.imp_right some_or_none))),
    (· ▸ derived_gives o m n)⟩

/-! ## Two answers

A zero can stand in front of a product by 0, and so in front of a quotient, of a remainder and of what is computed with
them. For these judgments "exactly the number" would be wrong. -/

/-- `Even Zero` writes 0, but it is not the number 0. -/
theorem even_zero : Writes (even zero : Digits L) 0 ∧ ∀ n, number n ≠ (even zero : Digits L) :=
  ⟨.even .zero, fun n same => (same ▸ proper_number n).1 rfl⟩

/-- 1 · 0 = 0, written `Even Zero`. -/
theorem product_by_zero : Derived (.product (number 1) (number 0) (even zero) : Statement (Digits L)) := by
  rw [number_one, number_zero]
  exact .oddProduct .zeroProduct .sumZero

/-- 1 = 1 · 1 + 0, with `Even Zero` for the remainder. -/
theorem quotient_of_one : Derived (.quotient (number 1) (number 1) (number 1) (even zero) : Statement (Digits L)) := by
  rw [number_one]
  exact .quotient (.oddProduct .zeroProduct (.sumEvenOdd .zeroSum)) (.sumOddEven .zeroSum) (.less .sumZero .nextEven)

/-- 1 = 0 · 2 + 1, with `Even Zero` for the quotient. -/
theorem quotient_by_two : Derived (.quotient (number 1) (number 2) (even zero) (number 1) : Statement (Digits L)) := by
  rw [number_one, number_two]
  exact .quotient (.evenProduct .zeroProduct) (.sumEvenOdd .zeroSum) (.less .sumZero (.nextOdd .nextZero))

/-- 1 to the power 0 has the remainder 0 for 1. -/
theorem residue_of_one : Derived (.residue (number 1) (number 0) (number 1) (even zero) : Statement (Digits L)) := by
  rw [number_zero]
  exact .residueZero (number_one ▸ quotient_of_one)

/-- `Odd (Even Zero)` writes 1. It is the greatest common divisor of 4 and 7 beside `Odd Zero`: the remainders 3, 1 and
0 are computed, and each of them can have a zero in front. -/
theorem gcd_four_seven : Derived (.gives .gcd (number 4) (number 7) (odd (even zero)) : Statement (Digits L)) := by
  have two : Derived (.next (odd (even zero)) (even (odd zero)) : Statement (Digits L)) := .nextOdd .nextEven
  have same : Derived (.product (odd zero) (odd (even zero)) (odd (even zero)) : Statement (Digits L)) :=
    .oddProduct .zeroProduct (.sumEvenOdd .zeroSum)
  have last : Derived (.gives .gcd (odd (even zero)) (odd (odd (even zero))) (odd (even zero)) :
      Statement (Digits L)) :=
    .givesSmaller (.less .zeroSum .nextEven)
      (.quotient (q := odd (odd zero)) (.oddProduct same (.sumEvenOdd (.sumOddEven .sumZero))) .sumZero
        (.less .zeroSum .nextEven)) .givesDivisor
  have rest : Derived (.quotient (even (even (odd zero))) (odd (odd (even zero))) (odd zero) (odd (even zero)) :
      Statement (Digits L)) :=
    .quotient (.oddProduct .zeroProduct (.sumEvenOdd .zeroSum)) (.sumOddOdd (.sumOddEven .sumZero) two)
      (.less (.sumOddOdd (.sumEvenEven .zeroSum) .nextEven) .nextEven)
  have first : Derived (.quotient (odd (odd (odd zero))) (even (even (odd zero))) (odd zero) (odd (odd (even zero))) :
      Statement (Digits L)) :=
    .quotient (.oddProduct .zeroProduct (.sumEvenEven .zeroSum)) (.sumEvenOdd (.sumEvenOdd (.sumOddEven .zeroSum)))
      (.less .sumZero (.nextOdd (.nextOdd .nextEven)))
  rw [show 7 = 2 * (2 * 1 + 1) + 1 by rfl, show 4 = 2 * (2 * 1) by rfl, number_odd, number_odd,
    number_even (by decide), number_even (by decide), number_one]
  exact .givesSmaller (.less .zeroSum (.nextOdd (.nextOdd .nextZero))) first
    (.givesSmaller (.less .zeroSum .nextEven) rest last)

/-- **Second answers**, each with a zero in front. -/
theorem second_answers : ∀ x ∈ ([
    .product (number 1) (number 0) (even zero),
    .quotient (number 1) (number 1) (number 1) (even zero),
    .quotient (number 1) (number 2) (even zero) (number 1),
    .residue (number 1) (number 0) (number 1) (even zero),
    .gives .sub (number 1) (number 1) (even zero),
    .gives .mul (number 1) (number 0) (even zero),
    .gives .div (number 1) (number 2) (even zero),
    .gives .mod (number 1) (number 1) (even zero),
    .gives .gcd (number 4) (number 7) (odd (even zero))] : List (Statement (Digits L))), Derived x := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨product_by_zero, quotient_of_one, quotient_by_two, residue_of_one, .givesDifference ?_,
    .givesProduct product_by_zero, .givesQuotient quotient_by_two, .givesRemainder quotient_of_one, gcd_four_seven⟩
  rw [number_one]
  exact .sumEvenOdd .zeroSum

/-- Zero has exactly its usual spelling after any shift. The shift can be
decided directly, without forming the power of two. -/
theorem shift_zero_iff (n : Nat) (c : Digits L) :
    Derived (.gives .shiftLeft zero (number n) c) ↔ c = zero := by
  simpa only [Operation.apply, Nat.zero_shiftLeft, number_zero] using
    (gives_iff (o := .shiftLeft) (m := 0) (n := n) (.inl rfl) c)

/-- The multiplication presentation alone also yielded this redundant zero. -/
theorem shift_no_redundant_zero (n : Nat) :
    ¬ Derived (.gives .shiftLeft zero (number n) (even zero) : Statement (Digits L)) :=
  fun proof => nomatch (shift_zero_iff n _).mp proof

/-- 5 + 3 = 8. -/
example : Derived (.sum (number 5) (number 3) (number 8) : Statement (Digits L)) := derived_sum 5 3

/-- 5 + 3 is not 12, which differs from 8 in one digit. -/
example : ¬ Derived (.sum (number 5) (number 3) (number 12) : Statement (Digits L)) := fun derived =>
  absurd ((derived_iff_holds (.sum 5 3 12)).mp derived) (by decide : ¬ 12 = 5 + 3)

/-! ## The first term

For a given sum the first term is a difference, and for a given next number it is the previous one. -/

/-- What comes before a number `m` writes `m - 1`. So nothing comes before 0. -/
theorem previous_of_derived {m : Nat} {c : Digits L} (derived : Derived (.next c (number m))) :
    m ≠ 0 ∧ Writes c (m - 1) := by
  have holds (ρ : L → Nat) : m = c.value ρ + 1 := (value_number ρ m).symm.trans (holds_of_derived ρ derived)
  exact ⟨by have := holds fun _ => 0; omega, writes_of_value fun ρ => by have := holds ρ; omega⟩

/-- What gives `m` when `n` is added writes `m - n`. So there is nothing if `m < n`. -/
theorem difference_of_derived {m n : Nat} {c : Digits L} (derived : Derived (.sum c (number n) (number m))) :
    n ≤ m ∧ Writes c (m - n) := by
  have holds (ρ : L → Nat) : m = c.value ρ + n := (value_number ρ m).symm.trans
    ((holds_of_derived ρ derived).trans (congrArg (c.value ρ + ·) (value_number ρ n)))
  exact ⟨by have := holds fun _ => 0; omega, writes_of_value fun ρ => by have := holds ρ; omega⟩

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Arithmetic
