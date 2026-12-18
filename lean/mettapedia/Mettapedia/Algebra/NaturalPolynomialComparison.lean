module

public import Mettapedia.Algebra.NaturalPolynomialLinearity

/-!
# Comparing a positive polynomial to a specified affine map

When the target slope is known, the input can depend on that slope.
The test at zero fixes the intercept. On the diagonal, the secant
from zero is itself a natural polynomial. If its value at B is less
than B, the secant must be constant.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algebra.NaturalPolynomialLinearity

variable {f g : Map₂} {B : ℕ}

theorem Polynomial.small (p : Polynomial f) (small : f B B < B) :
    ∀ x y, f x y = f B B := by
  induction p with
  | constant => intros; rfl
  | left | right => exact False.elim (Nat.lt_irrefl _ small)
  | @add f g _ _ u v =>
    change f B B + g B B < B at small
    exact fun x y => congrArg₂ Nat.add (u (by omega) x y) (v (by omega) x y)
  | @mul f g _ _ u v =>
    change f B B * g B B < B at small
    intro x y
    change f x y * g x y = f B B * g B B
    by_cases hz : f B B = 0
    · rw [u (by omega) x y, hz, zero_mul, zero_mul]
    by_cases ht : g B B = 0
    · rw [v (by omega) x y, ht, mul_zero, mul_zero]
    rw [u (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ht)) small) x y,
      v (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hz)) small) x y]

theorem Polynomial.secant (p : Polynomial f) :
    ∃ q, Polynomial q ∧ ∀ n, f n n = f 0 0 + n * q n n := by
  induction p with
  | constant => exact ⟨_, .constant 0, by simp⟩
  | left | right => exact ⟨_, .constant 1, by simp⟩
  | add _ _ u v =>
    obtain ⟨a,pa,ha⟩ := u
    obtain ⟨b,pb,hb⟩ := v
    refine ⟨_, .add pa pb, fun n => ?_⟩
    dsimp only
    rw [ha n, hb n]
    ring
  | @mul f g _ pg u v =>
    obtain ⟨a,pa,ha⟩ := u
    obtain ⟨b,pb,hb⟩ := v
    refine ⟨_, .add (.mul pa pg) (.mul (.constant (f 0 0)) pb), fun n => ?_⟩
    dsimp only
    rw [ha n, hb n]
    ring

theorem Polynomial.agrees_iff (p : Polynomial f) {c k : ℕ} (above : k < B) :
    (f 0 0 = c ∧ f B B = c + B*k) ↔ ∀ n, f n n = c + n*k := by
  constructor
  · rintro ⟨hz,hb⟩
    obtain ⟨q,pos,e⟩ := p.secant
    have same := e B
    rw [hb, hz] at same
    have eq : k = q B B :=
      Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel same)
    intro n
    rw [e n, pos.small (show q B B < B by omega) n n, hz, eq]
  · exact fun h => ⟨by simpa using h 0, h B⟩

/-- Among tests that include zero, no positive second input at most k
is sufficient for all plans. The quadratic keeps natural coefficients. -/
theorem smaller_probe_fails (c k : ℕ) (low : B ≤ k) :
    ∃ f, Polynomial f ∧ f 0 0 = c ∧ f B B = c + B*k ∧
      f (B+1) (B+1) ≠ c + (B+1)*k := by
  refine ⟨_, .add (.constant c) (.mul .left (.add .right (.constant (k-B)))), ?_, ?_, ?_⟩
  · simp
  · simp [Nat.add_sub_of_le low]
  have next : B+1 + (k-B) = k+1 := by omega
  rw [next,Nat.mul_succ]
  omega

/-- Clipping preserves the arithmetic needed to compare against a
fixed maximum, including the case of a large factor multiplied by zero. -/
theorem cap_add (c x y : ℕ) :
    min (min x c + min y c) c = min (x+y) c := by omega

private theorem cap_left (c x y : ℕ) :
    min (min x c * y) c = min (x*y) c := by
  rcases le_total x c with h | h
  · rw [min_eq_left h]
  cases y with
  | zero => simp
  | succ k =>
    rw [min_eq_right h, min_eq_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)),
      min_eq_right (h.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)))]

theorem cap_mul (c x y : ℕ) :
    min (min x c * min y c) c = min (x*y) c := by
  rw [cap_left, Nat.mul_comm, cap_left, Nat.mul_comm]

theorem cap_eq_iff {c x target : ℕ} (above : target < c) :
    min x c = target ↔ x = target := by omega

end Mettapedia.Algebra.NaturalPolynomialLinearity
