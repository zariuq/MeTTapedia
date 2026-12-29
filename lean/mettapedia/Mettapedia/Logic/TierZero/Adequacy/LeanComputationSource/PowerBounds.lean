module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Differences

/-!
# Small lower bounds for powers and left shifts

A positive base licenses the bounds zero and one on any power. A left
shift preserves every lower bound on its input. These facts hold at
every valuation, even for an open tail.

For the page one needs more. A witness supplies a result of `gives`
and a difference in both orders of the sum, with the original input
spellings. The criteria below distinguish missing digits from redundant
high zeros. All proofs work symbolically in the exponent.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Arithmetic.PowerBounds

open Digits

variable {L : Type} {j k n m p : Digits L} {a b : Nat}

/-- A result term and the two arithmetic premises of `DefDifference`. -/
abbrev Bounded (op : Operation) (j n m : Digits L) : Prop :=
  ∃ p d, Derived (.gives op j n p) ∧ Derived (.sum d m p) ∧ Derived (.sum m d p)

/-- The numerical consequence of `BoundPower`, even when no result can be written. -/
theorem power_le (ρ : L → Nat) (prev : Derived (.next k j))
    (small : m = zero ∨ m = odd zero) : m.value ρ ≤ j.value ρ ^ n.value ρ := by
  have pos : j.value ρ = k.value ρ + 1 := holds_of_derived ρ prev
  rcases small with rfl | rfl
  · exact Nat.zero_le _
  · exact Nat.pow_pos (by omega)

/-- The numerical consequence of `BoundShift`. -/
theorem shift_le (ρ : L → Nat) (diff : Derived (.sum k m j)) :
    m.value ρ ≤ j.value ρ <<< n.value ρ := by
  have le : j.value ρ = k.value ρ + m.value ρ := holds_of_derived ρ diff
  rw [Nat.shiftLeft_eq]
  exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))

/-! ## Computing with written operands, including leading zeros -/

private theorem successor (w : Writes j a) : ∃ p, Derived (.next j p) := by
  induction w with
  | zero => exact ⟨_, .nextZero⟩
  | even => exact ⟨_, .nextEven⟩
  | odd _ ih =>
    obtain ⟨_, h⟩ := ih
    exact ⟨_, .nextOdd h⟩

private theorem add (left : Writes j a) (right : Writes n b) : ∃ p, Derived (.sum j n p) := by
  induction left generalizing n b with
  | zero => exact ⟨_, .zeroSum⟩
  | even _ ih =>
    cases right with
    | zero => exact ⟨_, .sumZero⟩
    | even w =>
      obtain ⟨_, h⟩ := ih w
      exact ⟨_, .sumEvenEven h⟩
    | odd w =>
      obtain ⟨_, h⟩ := ih w
      exact ⟨_, .sumEvenOdd h⟩
  | odd v ih =>
    cases right with
    | zero => exact ⟨_, .sumZero⟩
    | even w =>
      obtain ⟨_, h⟩ := ih w
      exact ⟨_, .sumOddEven h⟩
    | odd w =>
      obtain ⟨_, h⟩ := ih w
      obtain ⟨_, carry⟩ := successor (answered_of_derived h _ _ v w)
      exact ⟨_, .sumOddOdd h carry⟩

private theorem multiply (left : Writes j a) (right : Writes n b) : ∃ p, Derived (.product j n p) := by
  induction left with
  | zero => exact ⟨_, .zeroProduct⟩
  | even _ ih =>
    obtain ⟨_, h⟩ := ih
    exact ⟨_, .evenProduct h⟩
  | odd v ih =>
    obtain ⟨_, h⟩ := ih
    obtain ⟨_, more⟩ := add (Writes.even (answered_of_derived h _ _ v right)) right
    exact ⟨_, .oddProduct h more⟩

/-- Power is total on written operands. Neither operand needs to be proper. -/
theorem power_exists (base : Writes j a) (exp : Writes n b) : ∃ p, Derived (.power j n p) := by
  induction exp with
  | zero => exact ⟨_, .powerZero⟩
  | even w ih =>
    obtain ⟨_, h⟩ := ih
    have root := answered_of_derived h _ _ base w
    obtain ⟨_, sq⟩ := multiply root root
    exact ⟨_, .powerEven h sq⟩
  | odd w ih =>
    obtain ⟨_, h⟩ := ih
    have root := answered_of_derived h _ _ base w
    obtain ⟨_, sq⟩ := multiply root root
    obtain ⟨_, product⟩ := multiply base (answered_of_derived sq _ _ root root)
    exact ⟨_, .powerOdd h sq product⟩

private theorem power_at_zero (exp : Writes n b) (none : b = 0) : Derived (.power j n (odd zero)) := by
  induction exp with
  | zero => exact .powerZero
  | even _ ih =>
    exact .powerEven (ih (by omega)) (.oddProduct .zeroProduct (.sumEvenOdd .zeroSum))
  | odd => omega

/-- A canonical base also permits a canonical power with a padded exponent. -/
theorem power_number (a : Nat) (exp : Writes n b) : Derived (.power (number a) n (number (a ^ b))) := by
  induction exp with
  | zero => rw [pow_zero, number_one]; exact .powerZero
  | even _ ih =>
    rw [Nat.two_mul, pow_add]
    exact .powerEven ih (derived_product _ _)
  | odd _ ih =>
    rw [pow_succ', Nat.two_mul, pow_add]
    exact .powerOdd ih (derived_product _ _) (derived_product _ _)

/-! ## Subtraction in the original spelling

A higher digit can be zero. In particular a numerical comparison alone
does not ensure that the left operand fits in the written result.
Taking a predecessor without shortening it keeps the room needed for
a borrow in the next column.
-/

/-- Number of visible binary positions, including padding. -/
def width : Digits L → Nat
  | .other _ | .zero => 0
  | .even x | .odd x => width x + 1

private theorem next_width (h : Derived (.next k j)) : width k ≤ width j := by
  induction k generalizing j with
  | other | zero => exact Nat.zero_le _
  | even => cases h; exact Nat.le_refl _
  | odd _ ih => cases h with
    | nextOdd step => exact Nat.succ_le_succ (ih step)

private theorem sum_width (h : Derived (.sum k m j)) : width m ≤ width j := by
  induction m generalizing k j with
  | other | zero => exact Nat.zero_le _
  | even _ ih => cases h with
    | zeroSum => exact Nat.le_refl _
    | sumEvenEven h | sumOddEven h => exact Nat.succ_le_succ (ih h)
  | odd _ ih => cases h with
    | zeroSum => exact Nat.le_refl _
    | sumEvenOdd h => exact Nat.succ_le_succ (ih h)
    | sumOddOdd h next => exact Nat.succ_le_succ (Nat.le_trans (ih h) (next_width next))

private theorem predecessor (pos : 0 < p.value (fun _ => 0)) :
    ∃ d, Derived (.next d p) ∧ width d = width p := by
  induction p with
  | other | zero => exact (Nat.lt_irrefl 0 pos).elim
  | odd t => exact ⟨even t, .nextEven, rfl⟩
  | even t ih =>
    rw [value] at pos
    obtain ⟨d, step, len⟩ := ih (by omega)
    exact ⟨odd d, .nextOdd step, congrArg (· + 1) len⟩

/-- Positivity at the least valuation is exactly the existence of
a predecessor in the logic, including when the high tail is open. -/
theorem next_iff_positive : (∃ d, Derived (.next d j)) ↔ 0 < j.value (fun _ => 0) := by
  constructor
  · rintro ⟨d, prev⟩
    have eq : j.value (fun _ => 0) = d.value (fun _ => 0) + 1 := holds_of_derived _ prev
    omega
  · intro pos
    obtain ⟨d, step, _⟩ := predecessor pos
    exact ⟨d, step⟩

/-- A written bound fits exactly when its value and its width fit.
The result may end in an open tail. -/
theorem sum_iff (w : Writes m a) :
    (∃ d, Derived (.sum d m p) ∧ Derived (.sum m d p)) ↔
      width m ≤ width p ∧ a ≤ p.value (fun _ => 0) := by
  constructor
  · rintro ⟨d, add, _⟩
    refine ⟨sum_width add, ?_⟩
    have h : p.value (fun _ => 0) = d.value (fun _ => 0) + m.value (fun _ => 0) :=
      holds_of_derived _ add
    rw [w.value_eq] at h
    omega
  · rintro ⟨fit, le⟩
    induction w generalizing p with
    | zero => exact ⟨p, .sumZero, .zeroSum⟩
    | even _ ih =>
      cases p with
      | zero | other => simp [width] at fit
      | even p =>
        obtain ⟨d, l, r⟩ := ih (Nat.le_of_succ_le_succ fit) (by rw [value] at le; omega)
        exact ⟨even d, .sumEvenEven l, .sumEvenEven r⟩
      | odd p =>
        obtain ⟨d, l, r⟩ := ih (Nat.le_of_succ_le_succ fit) (by rw [value] at le; omega)
        exact ⟨odd d, .sumOddEven l, .sumEvenOdd r⟩
    | odd _ ih =>
      cases p with
      | zero | other => simp [width] at fit
      | odd p =>
        obtain ⟨d, l, r⟩ := ih (Nat.le_of_succ_le_succ fit) (by rw [value] at le; omega)
        exact ⟨even d, .sumEvenOdd l, .sumOddEven r⟩
      | even p =>
        rw [value] at le
        obtain ⟨q, step, len⟩ := predecessor (p := p) (by omega)
        have eq : p.value (fun _ => 0) = q.value (fun _ => 0) + 1 := holds_of_derived _ step
        obtain ⟨d, l, r⟩ := ih (p := q) (by rw [len]; exact Nat.le_of_succ_le_succ fit) (by omega)
        exact ⟨odd d, .sumOddOdd l step, .sumOddOdd r step⟩

private theorem one_fits (pos : 0 < p.value (fun _ => 0)) : width (odd zero : Digits L) ≤ width p := by
  cases p with
  | zero | other => exact (Nat.lt_irrefl 0 pos).elim
  | even | odd => exact Nat.succ_le_succ (Nat.zero_le _)

private theorem power_bound (prev : Derived (.next k j)) (small : m = zero ∨ m = odd zero)
    (h : Derived (.power j n p)) : Bounded .pow j n m := by
  have le := power_le (n := n) (fun _ => 0) prev small
  have eq : p.value (fun _ => 0) = j.value (fun _ => 0) ^ n.value (fun _ => 0) := holds_of_derived _ h
  rw [← eq] at le
  rcases small with rfl | rfl
  · exact ⟨p, p, .givesPower h, .sumZero, .zeroSum⟩
  · obtain ⟨d, l, r⟩ := (sum_iff (m := (odd zero : Digits L)) (p := p) (.odd .zero)).mpr
      ⟨one_fits le, le⟩
    exact ⟨p, d, .givesPower h, l, r⟩

/-- The arithmetic witness for `BoundPower` on arbitrary written inputs. -/
theorem power (base : Writes j a) (exp : Writes n b) (prev : Derived (.next k j))
    (small : m = zero ∨ m = odd zero) : Bounded .pow j n m := by
  obtain ⟨_, h⟩ := power_exists base exp
  exact power_bound prev small h

/-! ## Exactly when exponentiation can be witnessed -/

private theorem product_base (h : Derived (.product j n p)) (nz : n ≠ zero) :
    ∃ a, Writes j a := by
  induction j generalizing p with
  | zero => exact ⟨_, .zero⟩
  | other => cases h; contradiction
  | even _ ih => cases h with
    | productZero => contradiction
    | evenProduct prod =>
      obtain ⟨_, w⟩ := ih prod
      exact ⟨_, .even w⟩
  | odd _ ih => cases h with
    | productZero => contradiction
    | oddProduct prod _ =>
      obtain ⟨_, w⟩ := ih prod
      exact ⟨_, .odd w⟩

/-- A power derivation must read every exponent digit. Once an on-bit
occurs it must also read the base, even when the exponent is padded. -/
theorem power_inputs (h : Derived (.power j n p)) :
    ∃ b, Writes n b ∧ (b = 0 ∨ ∃ a, Writes j a) := by
  induction n generalizing p with
  | other => cases h
  | zero => exact ⟨0, .zero, .inl rfl⟩
  | even _ ih => cases h with
    | powerEven root _ =>
      obtain ⟨_, w, none | base⟩ := ih root
      · exact ⟨_, .even w, .inl (by rw [none])⟩
      · exact ⟨_, .even w, .inr base⟩
  | odd t ih => cases h with
    | @powerOdd _ _ c d _ root square prod =>
      obtain ⟨b, w, cond⟩ := ih root
      refine ⟨_, .odd w, .inr ?_⟩
      rcases cond with rfl | base
      · have val : c.value (fun _ => 0) = j.value (fun _ => 0) ^ t.value (fun _ => 0) :=
          holds_of_derived _ root
        rw [w.value_eq, pow_zero] at val
        have sq : d.value (fun _ => 0) = c.value (fun _ => 0) * c.value (fun _ => 0) :=
          holds_of_derived _ square
        rw [val] at sq
        exact product_base prod (by rintro rfl; contradiction)
      · exact base

theorem power_iff (prev : Derived (.next k j)) (small : m = zero ∨ m = odd zero) :
    Bounded .pow j n m ↔ ∃ b, Writes n b ∧ (b = 0 ∨ ∃ a, Writes j a) := by
  constructor
  · rintro ⟨_, _, gives, _, _⟩
    cases gives with
    | givesPower proof => exact power_inputs proof
  · rintro ⟨_, exp, none | ⟨_, base⟩⟩
    · exact power_bound prev small (power_at_zero exp none)
    · exact power base exp prev small

/-! ## Shifting and open tails -/

/-- A sum can carry a tail from at most one summand. -/
private theorem sum_split (h : Derived (.sum k m j)) :
    Derived (.sum m k j) ∧
      (k.value (fun _ => 0) = k.value (fun _ => 1) ∨ m.value (fun _ => 0) = m.value (fun _ => 1)) := by
  induction k generalizing m j with
  | other => cases h; exact ⟨.zeroSum, .inr rfl⟩
  | zero => cases h <;> exact ⟨.sumZero, .inl rfl⟩
  | even _ ih =>
    cases h with
    | sumZero => exact ⟨.zeroSum, .inr rfl⟩
    | sumEvenEven h =>
      obtain ⟨swap, closed⟩ := ih h
      exact ⟨.sumEvenEven swap, by simp only [value]; omega⟩
    | sumEvenOdd h =>
      obtain ⟨swap, closed⟩ := ih h
      exact ⟨.sumOddEven swap, by simp only [value]; omega⟩
  | odd _ ih =>
    cases h with
    | sumZero => exact ⟨.zeroSum, .inr rfl⟩
    | sumOddEven h =>
      obtain ⟨swap, closed⟩ := ih h
      exact ⟨.sumEvenOdd swap, by simp only [value]; omega⟩
    | sumOddOdd h next =>
      obtain ⟨swap, closed⟩ := ih h
      exact ⟨.sumOddOdd swap next, by simp only [value]; omega⟩

/-- The sum used by `IsAtMost` also supplies the other orientation
required by `DefDifference`, even at open operands. -/
theorem sum_commute (h : Derived (.sum k m j)) : Derived (.sum m k j) :=
  (sum_split h).1

private theorem written (eq : m.value (fun _ => 0) = m.value (fun _ => 1)) :
    ∃ a, Writes m a := by
  induction m with
  | other => contradiction
  | zero => exact ⟨_, .zero⟩
  | even _ ih =>
    obtain ⟨_, w⟩ := ih (by simp only [value] at eq; omega)
    exact ⟨_, .even w⟩
  | odd _ ih =>
    obtain ⟨_, w⟩ := ih (by simp only [value] at eq; omega)
    exact ⟨_, .odd w⟩

theorem written_bound (w : Writes j a) (diff : Derived (.sum k m j)) : ∃ i, Writes m i := by
  apply written
  have eq (ρ : L → Nat) : a = k.value ρ + m.value ρ :=
    (w.value_eq ρ).symm.trans (holds_of_derived ρ diff)
  have := eq fun _ => 0
  have := eq fun _ => 1
  have := (sum_split diff).2
  omega

private theorem one_times (pos : 0 < j.value (fun _ => 0)) :
    Derived (.product (odd zero) j j) := by
  refine .oddProduct .zeroProduct ?_
  cases j with
  | zero | other => exact (Nat.lt_irrefl 0 pos).elim
  | even => exact .sumEvenEven .zeroSum
  | odd => exact .sumEvenOdd .zeroSum

private theorem shifted_width (pos : 0 < j.value (fun _ => 0)) (b : Nat) :
    ∃ p, Derived (.product (number (2 ^ b)) j p) ∧ width j ≤ width p := by
  induction b with
  | zero =>
    rw [pow_zero, number_one]
    exact ⟨j, one_times pos, Nat.le_refl _⟩
  | succ b ih =>
    obtain ⟨p, h, fit⟩ := ih
    have nz : 2 ^ b ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
    rw [pow_succ', number_even nz]
    exact ⟨even p, .evenProduct h, Nat.le_succ_of_le fit⟩

private theorem shifted (pos : 0 < j.value (fun _ => 0)) (exp : Writes n b)
    (diff : Derived (.sum k m j)) (bound : b = 0 ∨ ∃ i, Writes m i) :
    Bounded .shiftLeft j n m := by
  obtain ⟨_, prev, _⟩ := predecessor pos
  have positive : Derived (.less zero j) := .less .zeroSum prev
  have pow := power_number 2 exp
  rw [number_two] at pow
  rcases bound with rfl | ⟨i, w⟩
  · rw [pow_zero, number_one] at pow
    exact ⟨j, k, .givesShifted positive pow (one_times pos), diff, (sum_split diff).1⟩
  · obtain ⟨p, prod, fit⟩ := shifted_width pos b
    have result : Derived (.gives .shiftLeft j n p) := .givesShifted positive pow prod
    have eq : p.value (fun _ => 0) = j.value (fun _ => 0) <<< n.value (fun _ => 0) :=
      holds_of_derived _ result
    have le := shift_le (n := n) (fun _ => 0) diff
    rw [w.value_eq, ← eq] at le
    obtain ⟨d, l, r⟩ := (sum_iff (p := p) w).mpr ⟨Nat.le_trans (sum_width diff) fit, le⟩
    exact ⟨p, d, result, l, r⟩

/-- The arithmetic witness for `BoundShift`. The shape restriction on
zero comes from `givesShiftedZero`. A positive base may have padding. -/
theorem shift (base : Writes j a) (exp : Writes n b) (regular : j = zero ∨ 0 < a)
    (diff : Derived (.sum k m j)) : Bounded .shiftLeft j n m := by
  rcases regular with rfl | pos
  · exact ⟨_, _, .givesShiftedZero, diff, (sum_split diff).1⟩
  · exact shifted (by rwa [base.value_eq]) exp diff (.inr (written_bound base diff))

/-! If the bound has an open tail, both sums have to copy that tail.
The difference of their values at two valuations would then stay the
same through a positive shift, which is impossible. -/

private theorem shifted_bound_written {d : Digits L} (diff : Derived (.sum k m j))
    (result : Derived (.gives .shiftLeft j n p)) (sum : Derived (.sum d m p))
    (exp : Writes n b) (positive : b ≠ 0) : ∃ a, Writes m a := by
  apply written
  rcases (sum_split diff).2 with ck | fixed
  · rcases (sum_split sum).2 with cd | fixed
    · have eq (ρ : L → Nat) : k.value ρ + m.value ρ = j.value ρ :=
        Eq.symm (holds_of_derived ρ diff)
      have mul (ρ : L → Nat) : j.value ρ * 2 ^ b = d.value ρ + m.value ρ := by
        have h : p.value ρ = j.value ρ <<< n.value ρ := holds_of_derived ρ result
        rw [exp.value_eq, Nat.shiftLeft_eq] at h
        exact h.symm.trans (holds_of_derived ρ sum)
      have first := eq fun _ => 0
      have second := eq fun _ => 1
      have first' := mul fun _ => 0
      have second' := mul fun _ => 1
      have big := Nat.one_lt_pow positive (by decide : 1 < 2)
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt (Nat.lt_trans (by decide : 0 < 1) big)
      rw [Nat.zero_add] at ht
      rw [ht, Nat.mul_succ] at first' second'
      have scaled : j.value (fun _ => 0) * t = j.value (fun _ => 1) * t := by omega
      have := Nat.eq_of_mul_eq_mul_right (show 0 < t by omega) scaled
      omega
    · exact fixed
  · exact fixed

/-- Syntactic zero needs no exponent at all. In all other cases, the
input must be uniformly positive. A positive shift also needs the bound
to be written, even though the base itself may have an open tail. -/
theorem shift_iff (diff : Derived (.sum k m j)) :
    Bounded .shiftLeft j n m ↔
      j = zero ∨ ∃ b, Writes n b ∧ 0 < j.value (fun _ => 0) ∧ (b = 0 ∨ ∃ a, Writes m a) := by
  constructor
  · rintro ⟨p, d, result, sum, _⟩
    cases result with
    | givesShiftedZero => exact .inl rfl
    | givesShifted less pow prod =>
      obtain ⟨b, exp, _⟩ := power_inputs pow
      refine .inr ⟨b, exp, holds_of_derived (fun _ => 0) less, ?_⟩
      rcases Nat.eq_zero_or_pos b with none | pos
      · exact .inl none
      · exact .inr (shifted_bound_written diff (.givesShifted less pow prod) sum exp (Nat.ne_of_gt pos))
  · rintro (rfl | ⟨b, exp, pos, bound⟩)
    · exact ⟨_, _, .givesShiftedZero, diff, (sum_split diff).1⟩
    · exact shifted pos exp diff bound

/-! ## Reusing a supplied result

The general multiplication judgment can spell a product by zero in
more than one way. In a power, whenever the right factor is syntactic
zero, the left factor is syntactic zero too. This remains true for
inputs with redundant zeros, independently of their numerical value.
-/

private theorem next_unique {p q : Digits L}
    (h : Derived (.next j p)) (e : Derived (.next j q)) : p = q := by
  induction j generalizing p q with
  | other => cases h
  | zero | even => cases h; cases e; rfl
  | odd _ ih =>
    cases h with
    | nextOdd h =>
      cases e with
      | nextOdd e => exact congrArg even (ih h e)

private theorem sum_unique {p q : Digits L}
    (h : Derived (.sum j n p)) (e : Derived (.sum j n q)) : p = q := by
  induction j generalizing n p q with
  | zero => exact ((proper_of_derived h).2.1 rfl).trans ((proper_of_derived e).2.1 rfl).symm
  | other => cases h; cases e; rfl
  | even _ ih =>
    cases h with
    | sumZero => cases e; rfl
    | sumEvenEven h => cases e with
      | sumEvenEven e => exact congrArg even (ih h e)
    | sumEvenOdd h => cases e with
      | sumEvenOdd e => exact congrArg odd (ih h e)
  | odd _ ih =>
    cases h with
    | sumZero => cases e; rfl
    | sumOddEven h => cases e with
      | sumOddEven e => exact congrArg odd (ih h e)
    | sumOddOdd h h' => cases e with
      | sumOddOdd e e' =>
        cases ih h e
        exact congrArg even (next_unique h' e')

private theorem product_unique {p q : Digits L} (nz : n ≠ zero)
    (h : Derived (.product j n p)) (e : Derived (.product j n q)) : p = q := by
  induction j generalizing p q with
  | zero => cases h <;> cases e <;> rfl
  | other => cases h; contradiction
  | even _ ih =>
    cases h with
    | productZero => contradiction
    | evenProduct h => cases e with
      | productZero => contradiction
      | evenProduct e => exact congrArg even (ih h e)
  | odd _ ih =>
    cases h with
    | productZero => contradiction
    | oddProduct h h' => cases e with
      | productZero => contradiction
      | oddProduct e e' =>
        cases ih h e
        exact sum_unique h' e'

private theorem product_shape {p q : Digits L} (guard : j ≠ zero → n ≠ zero)
    (h : Derived (.product j n p)) (e : Derived (.product j n q)) :
    p = q ∧ (j ≠ zero → p ≠ zero) := by
  constructor
  · cases j with
    | zero => cases h <;> cases e <;> rfl
    | other | even | odd => exact product_unique (guard (by nofun)) h e
  · rintro left rfl
    have right := guard left
    cases h with
    | zeroProduct | productZero => contradiction
    | oddProduct _ sum => cases sum

private theorem power_shape {p q : Digits L}
    (h : Derived (.power j n p)) (e : Derived (.power j n q)) :
    p = q ∧ (j ≠ zero → p ≠ zero) := by
  induction n generalizing p q with
  | other => cases h
  | zero => cases h; cases e; exact ⟨rfl, fun _ => by nofun⟩
  | even _ ih =>
    cases h with
    | powerEven h sq => cases e with
      | powerEven e sq' =>
        obtain ⟨rfl, nz⟩ := ih h e
        obtain ⟨same, nz'⟩ := product_shape id sq sq'
        exact ⟨same, nz' ∘ nz⟩
  | odd _ ih =>
    cases h with
    | powerOdd h sq prod => cases e with
      | powerOdd e sq' prod' =>
        obtain ⟨rfl, nz⟩ := ih h e
        obtain ⟨rfl, nz'⟩ := product_shape id sq sq'
        exact product_shape (nz' ∘ nz) prod prod'

theorem power_unique {p q : Digits L}
    (h : Derived (.power j n p)) (e : Derived (.power j n q)) : p = q :=
  (power_shape h e).1

theorem shift_unique {p q : Digits L}
    (h : Derived (.gives .shiftLeft j n p)) (e : Derived (.gives .shiftLeft j n q)) : p = q := by
  cases h with
  | givesShiftedZero => cases e with
    | givesShiftedZero => rfl
    | givesShifted bad _ _ => exact (Nat.lt_irrefl 0 (holds_of_derived (fun _ => 0) bad)).elim
  | givesShifted less pow prod =>
    have pos : 0 < j.value (fun _ => 0) := holds_of_derived _ less
    have nz : j ≠ zero := by rintro rfl; exact Nat.lt_irrefl 0 pos
    cases e with
    | givesShiftedZero => contradiction
    | givesShifted _ pow' prod' =>
      obtain rfl := power_unique pow pow'
      exact product_unique nz prod prod'

/-- The gap belongs to the supplied answer, including its spelling. -/
theorem sum_for_result {op : Operation} (which : op = .shiftLeft ∨ op = .pow)
    (bound : Bounded op j n m) (out : Derived (.gives op j n p)) :
    ∃ d, Derived (.sum m d p) := by
  obtain ⟨q, d, result, _, sum⟩ := bound
  suffices q = p by exact ⟨d, this ▸ sum⟩
  rcases which with rfl | rfl
  · exact shift_unique result out
  · cases result with
    | givesPower result => cases out with
      | givesPower out => exact power_unique result out

/-! ## Sharpness and separating cases -/

/-- For canonical operands the witness has exactly the numerical meaning. -/
theorem canonical_iff (op : Operation) (a b m : Nat) :
    Bounded op (number a : Digits L) (number b) (number m) ↔ m ≤ op.apply a b := by
  constructor
  · rintro ⟨p, d, gives, sum, _⟩
    let ρ : L → Nat := fun _ => 0
    have result : p.value ρ = op.apply ((number a).value ρ) ((number b).value ρ) :=
      holds_of_derived ρ gives
    have diff : p.value ρ = d.value ρ + (number m).value ρ := holds_of_derived ρ sum
    simp only [value_number] at result diff
    omega
  · intro le
    refine ⟨_, number (op.apply a b - m), derived_gives op a b, ?_, ?_⟩
    · simpa only [Nat.sub_add_cancel le] using derived_sum (L := L) (op.apply a b - m) m
    · simpa only [Nat.add_sub_of_le le] using derived_sum (L := L) m (op.apply a b - m)

/-- The largest uniform bound for all powers of positive bases is one. -/
theorem uniform_power (m : Nat) :
    (∀ a b, Bounded .pow (number (a + 1) : Digits L) (number b) (number m)) ↔ m ≤ 1 := by
  constructor
  · intro all
    simpa only [Operation.apply, pow_zero] using (canonical_iff _ _ _ _).mp (all 0 0)
  · intro le a b
    exact (canonical_iff _ _ _ _).mpr (Nat.le_trans le (Nat.pow_pos (Nat.succ_pos a)))

/-- The largest bound independent of the shift distance is the input itself. -/
theorem uniform_shift (a m : Nat) :
    (∀ b, Bounded .shiftLeft (number a : Digits L) (number b) (number m)) ↔ m ≤ a := by
  constructor
  · intro all
    simpa only [Operation.apply, Nat.shiftLeft_zero] using (canonical_iff _ _ _ _).mp (all 0)
  · intro le b
    apply (canonical_iff _ _ _ _).mpr
    rw [Operation.apply, Nat.shiftLeft_eq]
    exact Nat.le_trans le (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))

/-- Both `previous` and the small bound are available, yet a positive
exponent must inspect the open base. An exponent writing zero works. -/
theorem open_power (x : L) :
    Computed (.previous (odd (even (other x))) (even (even (other x)))) ∧
    Bounded .pow (odd (even (other x))) (even zero) (odd zero) ∧
    ¬ Bounded .pow (odd (even (other x))) (odd zero) (odd zero) := by
  refine ⟨.previousOddEven, (power_iff .nextEven (.inr rfl)).mpr ⟨_, .even .zero, .inl rfl⟩, ?_⟩
  intro bound
  obtain ⟨b, exp, none | ⟨a, base⟩⟩ := (power_iff .nextEven (.inr rfl)).mp bound
  · have := exp.value_eq (fun _ => 0)
    simp only [value] at this
    omega
  · have := base.value_eq (fun _ => 0)
    have := base.value_eq (fun _ => 1)
    simp only [value] at *
    omega

/-- A nonzero symbolic base can be shifted above a written bound.
It cannot keep itself as an open bound after a positive shift. -/
theorem open_shift (x : L) :
    Computed (.difference (odd (even (other x))) (odd zero) (even (even (other x)))) ∧
    Bounded .shiftLeft (odd (even (other x))) (odd zero) (odd zero) ∧
    ¬ Bounded .shiftLeft (odd (even (other x))) (odd zero) (odd (even (other x))) := by
  refine ⟨.differenceOdd .differenceNone .positiveEven,
    (shift_iff (.sumEvenOdd .sumZero)).mpr
      (.inr ⟨_, .odd .zero, Nat.succ_pos _, .inr ⟨_, .odd .zero⟩⟩), ?_⟩
  intro bound
  rcases (shift_iff .zeroSum).mp bound with h | ⟨b, exp, _, none | ⟨a, written⟩⟩
  · contradiction
  · have := exp.value_eq (fun _ => 0)
    simp only [value] at this
    omega
  · have := written.value_eq (fun _ => 0)
    have := written.value_eq (fun _ => 1)
    simp only [value] at *
    omega

/-- Redundant zero satisfies the actual difference premise but has no
shift derivation. Syntactic zero works even at an open distance. -/
theorem padded_zero (n : Digits L) :
    Computed (.difference (even zero : Digits L) zero (even zero)) ∧
    Bounded .shiftLeft zero n zero ∧ ¬ ∃ p, Derived (.gives .shiftLeft (even zero) n p) := by
  refine ⟨.differenceNone, ⟨_, _, .givesShiftedZero, .zeroSum, .sumZero⟩, ?_⟩
  rintro ⟨p, h⟩
  cases h with
  | givesShifted less _ _ => exact Nat.lt_irrefl 0 (holds_of_derived (fun _ => 0) less)

/-- The shift result keeps enough digits for a padded positive lower bound. -/
theorem padded_positive (exp : Writes n b) :
    Bounded .shiftLeft (odd (even zero)) n (odd (even zero)) :=
  shift (.odd (.even .zero)) exp (.inr (Nat.succ_pos _)) .zeroSum

/-- An open distance blocks both searches at a positive input, even
when zero is the bound. -/
theorem open_exponent (x : L) :
    ¬ Bounded .pow (odd zero) (other x) zero ∧ ¬ Bounded .shiftLeft (odd zero) (other x) zero := by
  constructor
  · intro h
    obtain ⟨_, w, _⟩ := (power_iff .nextZero (.inl rfl)).mp h
    cases w
  · intro h
    rcases (shift_iff .sumZero).mp h with bad | ⟨_, w, _⟩
    · contradiction
    · cases w

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Arithmetic.PowerBounds
