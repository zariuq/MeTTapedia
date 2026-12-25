module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Digits

/-!
# Differences and quotients, digit by digit

`LeanLiterals.module` says what a sum and a product is. From this one can check a difference or a quotient, but one
does not find it. `LeanComputation.module` adds nine judgments that find them. Their 26 inferences are one inductive
type here (`Computed`), with the constructors in the order of the page.

* `Question.Means`: what the judgments mean. A difference `c` of `a` and `b` is a number with `c + b = a` and
  `b + c = a`. Three of the judgments claim nothing: `positive`, `dividing` and `reduced`. They are steps on the way,
  and what is found with them is checked by a product and two sums.
* `computed_previous`, `computed_difference`, `computed_smaller`, `computed_divided`: the inferences find the number
  before every positive number, the difference of two numbers where the second one is not greater, and every quotient
  with its remainder.

That they find nothing wrong is proved in `KernelArithmetic.lean`, for the text itself.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Arithmetic

open Digits Statement

variable {L : Type}

/-! ## The questions -/

/-- **A question of the kernel about numbers**: a judgment of the logic, or one of the nine that the kernel adds. -/
inductive Question (D : Type)
  | logic (x : Statement D)
  | following (a b : D)
  | previous (a b : D)
  | doubled (a b : D)
  | positive (a : D)
  | difference (a b c : D)
  | smaller (a b : D)
  | dividing (a b q r : D)
  | divided (a b q r : D)
  | reduced (a b : D) (i : Bool) (c : D)

namespace Question

def map {D E : Type} (f : D → E) : Question D → Question E
  | logic x => logic (x.map f)
  | following a b => following (f a) (f b)
  | previous a b => previous (f a) (f b)
  | doubled a b => doubled (f a) (f b)
  | positive a => positive (f a)
  | difference a b c => difference (f a) (f b) (f c)
  | smaller a b => smaller (f a) (f b)
  | dividing a b q r => dividing (f a) (f b) (f q) (f r)
  | divided a b q r => divided (f a) (f b) (f q) (f r)
  | reduced a b i c => reduced (f a) (f b) i (f c)

theorem map_map {D E G : Type} (f : D → E) (g : E → G) (q : Question D) : (q.map f).map g = q.map (g ∘ f) := by
  cases q with
  | logic x => exact congrArg logic (Arithmetic.map_map f g x)
  | _ => rfl

/-- **What a question means** in the logic. `positive`, `dividing` and `reduced` claim nothing. -/
def Means : Question (Digits L) → Prop
  | logic x => Derived x
  | following a b => Derived (.next a b)
  | previous a b => Derived (.next b a)
  | doubled a b => Derived (.follows false a b)
  | difference a b c => Derived (.sum c b a) ∧ Derived (.sum b c a)
  | smaller a b => Derived (.less a b)
  | divided a b q r => Derived (.quotient a b q r)
  | positive _ | dividing .. | reduced .. => True
end Question

/-! ## The inferences -/

/-- **What the inferences of the kernel derive.** Every constructor but the first is one of them and has its name. -/
inductive Computed : Question (Digits L) → Prop
  | logic {x} : Derived x → Computed (.logic x)
  | followingZero : Computed (.following zero (odd zero))
  | followingEven {n} : Computed (.following (even n) (odd n))
  | followingOdd {n m} : Computed (.following n m) → Computed (.following (odd n) (even m))
  | previousOne : Computed (.previous (odd zero) zero)
  | previousOddEven {n} : Computed (.previous (odd (even n)) (even (even n)))
  | previousOddOdd {n} : Computed (.previous (odd (odd n)) (even (odd n)))
  | previousEven {n m} : Computed (.previous m n) → Computed (.previous (even m) (odd n))
  | doubledZero : Computed (.doubled zero zero)
  | doubledEven {n} : Computed (.doubled (even n) (even (even n)))
  | doubledOdd {n} : Computed (.doubled (odd n) (even (odd n)))
  | positiveEven {n} : Computed (.positive (even n))
  | positiveOdd {n} : Computed (.positive (odd n))
  | differenceNone {a} : Computed (.difference a zero a)
  | differenceSame {a} : Computed (.difference a a zero)
  | differenceEven {a b c} : Computed (.difference a b c) → Computed (.positive c) →
      Computed (.difference (even a) (even b) (even c))
  | differenceOdd {a b c} : Computed (.difference a b c) → Computed (.positive c) →
      Computed (.difference (odd a) (odd b) (even c))
  | differenceOddEven {a b c} : Computed (.difference a b c) → Computed (.difference (odd a) (even b) (odd c))
  | differenceEvenOdd {a b c d} : Computed (.previous a d) → Computed (.difference d b c) →
      Computed (.difference (even a) (odd b) (odd c))
  | smaller {a b c d} : Computed (.previous b c) → Computed (.difference c a d) → Computed (.smaller a b)
  | reducedOff {a b} : Computed (.smaller a b) → Computed (.reduced a b false a)
  | reducedOn {a b c} : Computed (.difference a b c) → Computed (.reduced a b true c)
  | dividingNone {b} : Computed (.dividing zero b zero zero)
  | dividingEven {a b q r s i t p} : Computed (.dividing a b q r) → Computed (.doubled r s) →
      Computed (.reduced s b i t) → Computed (.logic (.follows i q p)) → Computed (.dividing (even a) b p t)
  | dividingOdd {a b q r i t p} : Computed (.dividing a b q r) → Computed (.reduced (odd r) b i t) →
      Computed (.logic (.follows i q p)) → Computed (.dividing (odd a) b p t)
  | dividedByNone {a} : Computed (.divided a zero zero a)
  | divided {a b q r c} : Computed (.smaller zero b) → Computed (.dividing a b q r) →
      Computed (.logic (.product q b c)) → Computed (.logic (.sum c r a)) → Computed (.smaller r b) →
      Computed (.divided a b q r)

/-! ## What is found -/

/-- A positive number is written with a digit in front of others. -/
theorem even_or_odd {n : Nat} (positive : n ≠ 0) :
    ∃ m : Digits L, number n = even m ∨ number n = odd m := by
  induction n using cases_digits with
  | zero => exact (positive rfl).elim
  | even n some _ => exact ⟨_, .inl (number_even some)⟩
  | odd n _ => exact ⟨_, .inr (number_odd n)⟩

theorem computed_following (n : Nat) : Computed (.following (number n : Digits L) (number (n + 1))) := by
  induction n using cases_digits with
  | zero => rw [number_zero, Nat.zero_add, number_one]; exact .followingZero
  | even n positive _ => rw [number_even positive, number_odd]; exact .followingEven
  | odd n computed =>
      rw [number_odd, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, number_even n.succ_ne_zero]
      exact .followingOdd computed

/-- **The number before `n + 1` is `n`.** -/
theorem computed_previous (n : Nat) : Computed (.previous (number (n + 1) : Digits L) (number n)) := by
  induction n using cases_digits with
  | zero => rw [number_zero, Nat.zero_add, number_one]; exact .previousOne
  | even n positive _ =>
      rw [number_even positive, number_odd]
      obtain ⟨m, same | same⟩ := even_or_odd (L := L) positive
      · rw [same]; exact .previousOddEven
      · rw [same]; exact .previousOddOdd
  | odd n computed =>
      rw [number_odd, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, number_even n.succ_ne_zero]
      exact .previousEven computed

theorem computed_doubled (n : Nat) : Computed (.doubled (number n : Digits L) (number (2 * n))) := by
  by_cases positive : n = 0
  · rw [positive, number_zero]; exact .doubledZero
  · rw [number_even positive]
    obtain ⟨m, same | same⟩ := even_or_odd (L := L) positive
    · rw [same]; exact .doubledEven
    · rw [same]; exact .doubledOdd

theorem computed_positive {n : Nat} (positive : n ≠ 0) : Computed (.positive (number n : Digits L)) := by
  obtain ⟨m, same | same⟩ := even_or_odd (L := L) positive
  · rw [same]; exact .positiveEven
  · rw [same]; exact .positiveOdd

/-- **The difference of two numbers** is found if the second one is not greater. -/
theorem computed_difference {m n : Nat} (least : n ≤ m) :
    Computed (.difference (number m : Digits L) (number n) (number (m - n))) := by
  induction n using cases_digits generalizing m with
  | zero => rw [number_zero, Nat.sub_zero]; exact .differenceNone
  | even n positive computed =>
      by_cases same : m = 2 * n
      · rw [same, Nat.sub_self, number_zero]; exact .differenceSame
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
      · have more : k - n ≠ 0 := by omega
        rw [show 2 * k - 2 * n = 2 * (k - n) by omega, number_even positive, number_even (by omega), number_even more]
        exact .differenceEven (computed (by omega)) (computed_positive more)
      · rw [show 2 * k + 1 - 2 * n = 2 * (k - n) + 1 by omega, number_even positive, number_odd, number_odd]
        exact .differenceOddEven (computed (by omega))
  | odd n computed =>
      by_cases same : m = 2 * n + 1
      · rw [same, Nat.sub_self, number_zero]; exact .differenceSame
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
      · obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
        rw [show 2 * (d + 1) - (2 * n + 1) = 2 * (d - n) + 1 by omega, number_odd, number_odd,
          number_even d.succ_ne_zero]
        exact .differenceEvenOdd (computed_previous d) (computed (by omega))
      · have more : k - n ≠ 0 := by omega
        rw [show 2 * k + 1 - (2 * n + 1) = 2 * (k - n) by omega, number_odd, number_odd, number_even more]
        exact .differenceOdd (computed (by omega)) (computed_positive more)

theorem computed_smaller {m n : Nat} (less : m < n) : Computed (.smaller (number m : Digits L) (number n)) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  exact .smaller (computed_previous d) (computed_difference (Nat.le_of_lt_succ less))

/-- The remainder is found with the quotient. A number is divided digit by digit: with a further digit the remainder
becomes twice as great, or greater by 1, and is reduced once. -/
theorem computed_dividing (m : Nat) {n : Nat} (positive : n ≠ 0) :
    Computed (.dividing (number m : Digits L) (number n) (number (m / n)) (number (m % n))) := by
  have reduced (s : Nat) : ∃ (i : Bool) (t : Nat), Computed (.reduced (number s : Digits L) (number n) i (number t)) ∧
      s = i.toNat * n + t ∧ (s < 2 * n → t < n) := by
    by_cases less : s < n
    · exact ⟨false, s, .reducedOff (computed_smaller less), by simp, fun _ => less⟩
    · exact ⟨true, s - n, .reducedOn (computed_difference (by omega)), by simp; omega, fun _ => by omega⟩
  have join {k s t : Nat} {i : Bool} (x : Nat) (whole : s = 2 * (k % n) + x) (small : x ≤ 1)
      (same : s = i.toNat * n + t) (less : s < 2 * n → t < n) :
      (2 * k + x) / n = 2 * (k / n) + i.toNat ∧ (2 * k + x) % n = t := by
    have rest := Nat.mod_lt k (Nat.pos_of_ne_zero positive)
    have parts := Nat.div_add_mod k n
    refine (Nat.div_mod_unique (Nat.pos_of_ne_zero positive)).mpr ⟨?_, less (by omega)⟩
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm n i.toNat]
    omega
  induction m using cases_digits with
  | zero => rw [Nat.zero_div, Nat.zero_mod, number_zero]; exact .dividingNone
  | even k some computed =>
      obtain ⟨i, t, found, same, less⟩ := reduced (2 * (k % n))
      obtain ⟨quotient, remainder⟩ := join (k := k) 0 rfl (by omega) same less
      rw [Nat.add_zero] at quotient remainder
      rw [quotient, remainder, number_even some]
      exact .dividingEven computed (computed_doubled _) found (.logic (derived_follows i _))
  | odd k computed =>
      obtain ⟨i, t, found, same, less⟩ := reduced (2 * (k % n) + 1)
      obtain ⟨quotient, remainder⟩ := join (k := k) 1 rfl (by omega) same less
      rw [quotient, remainder, number_odd]
      exact .dividingOdd computed (number_odd (L := L) _ ▸ found) (.logic (derived_follows i _))

/-- **Every quotient is found, with its remainder.** Where 0 divides, the quotient is 0 and the remainder is the
number. -/
theorem computed_divided (m n : Nat) :
    Computed (.divided (number m : Digits L) (number n) (number (m / n)) (number (m % n))) := by
  by_cases positive : n = 0
  · rw [positive, Nat.div_zero, Nat.mod_zero, number_zero]; exact .dividedByNone
  · refine .divided (number_zero (L := L) ▸ computed_smaller (Nat.pos_of_ne_zero positive))
      (computed_dividing m positive) (.logic (derived_product _ _)) (.logic ?_)
      (computed_smaller (Nat.mod_lt m (Nat.pos_of_ne_zero positive)))
    have whole := derived_sum (L := L) (m / n * n) (m % n)
    rwa [Nat.div_add_mod'] at whole

/-! ## Examples -/

section Examples

/-- 5 - 3 = 2, and 17 divided by 5 is 3 with the remainder 2. -/
example : Computed (.difference (number 5 : Digits L) (number 3) (number 2)) ∧
    Computed (.divided (number 17 : Digits L) (number 5) (number 3) (number 2)) :=
  ⟨computed_difference (by decide), computed_divided 17 5⟩

/-- There is no number before 0, and none is smaller than 0. -/
example (a : Digits L) : ¬ Computed (.previous zero a) ∧ ¬ Computed (.smaller a zero) :=
  ⟨nofun, fun | .smaller before _ => nomatch before⟩
end Examples

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Arithmetic
