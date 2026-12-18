module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Detecting affine maps among natural polynomials

Evaluate a nonnegative polynomial on the diagonal at 0, 1 and 2.
Vanishing second difference rules out *all* terms of degree at least
two, including mixed terms. One more evaluation separates the two
slopes. No inference is made from the samples alone: the closure
under addition and multiplication of natural projections and constants
is essential.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algebra.NaturalPolynomialLinearity

abbrev Map₂ := ℕ → ℕ → ℕ

inductive Polynomial : Map₂ → Prop where
  | constant (n : ℕ) : Polynomial (fun _ _ => n)
  | left : Polynomial (fun x _ => x)
  | right : Polynomial (fun _ y => y)
  | add {f g} : Polynomial f → Polynomial g → Polynomial (fun x y => f x y + g x y)
  | mul {f g} : Polynomial f → Polynomial g → Polynomial (fun x y => f x y * g x y)

def Affine (f : Map₂) : Prop :=
  ∃ a b c : ℕ, ∀ x y, f x y = a + b*x + c*y

def Straight (f : Map₂) : Prop := f 2 2 + f 0 0 = 2 * f 1 1

variable {f g : Map₂}

private structure Bounds (f : Map₂) : Prop where
  grows : f 0 0 ≤ f 1 1
  convex : 2 * f 1 1 ≤ f 2 2 + f 0 0
  rigid : Straight f → Affine f

private theorem Bounds.const_of_flat (p : Bounds f) (flat : f 2 2 = f 0 0) :
    ∀ x y, f x y = f 0 0 := by
  have tight : Straight f := by
    unfold Straight
    have := p.grows
    have := p.convex
    omega
  obtain ⟨a,b,c,h⟩ := p.rigid tight
  have h0 := h 0 0
  have h2 := h 2 2
  obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 0 := by omega
  simp [h]

private theorem Bounds.plus (p : Bounds f) (q : Bounds g) :
    Bounds (fun x y => f x y + g x y) where
  grows := Nat.add_le_add p.grows q.grows
  convex := by linarith only [p.convex,q.convex]
  rigid := by
    intro tight
    simp only [Straight] at tight
    have := p.convex
    have := q.convex
    obtain ⟨a,b,c,h⟩ := p.rigid (by unfold Straight; omega)
    obtain ⟨d,e,k,t⟩ := q.rigid (by unfold Straight; omega)
    exact ⟨a+d,b+e,c+k,fun x y => by simp only [h,t]; ring⟩

private theorem Bounds.scaled (p : Bounds f) (n : ℕ)
    (tight : Straight (fun x y => n * f x y)) :
    Affine (fun x y => n * f x y) := by
  by_cases hz : n = 0
  · exact ⟨0,0,0,by simp [hz]⟩
  have eq : n * (f 2 2 + f 0 0) = n * (2 * f 1 1) := by
    simp only [Straight] at tight
    rw [Nat.mul_add, tight, Nat.mul_left_comm 2]
  obtain ⟨a,b,c,h⟩ := p.rigid (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hz) eq)
  exact ⟨n*a,n*b,n*c,fun x y => by simp only [h]; ring⟩

private theorem Bounds.times (p : Bounds f) (q : Bounds g) :
    Bounds (fun x y => f x y * g x y) := by
  have hf : f 0 0 ≤ f 2 2 := by linarith only [p.grows, p.convex]
  have hg : g 0 0 ≤ g 2 2 := by linarith only [q.grows, q.convex]
  have mid := Nat.mul_le_mul p.convex q.convex
  refine ⟨Nat.mul_le_mul p.grows q.grows, ?_, ?_⟩
  · nlinarith only [hf,hg,mid]
  · intro tight
    simp only [Straight] at tight
    rcases hf.eq_or_lt with flat | rising
    · simp only [p.const_of_flat flat.symm] at tight ⊢
      exact q.scaled _ tight
    have flat : g 2 2 = g 0 0 := by
      by_contra h
      have := lt_of_le_of_ne hg (Ne.symm h)
      nlinarith only [rising, this, tight, mid]
    simp only [q.const_of_flat flat, Nat.mul_comm _ (g 0 0)] at tight ⊢
    exact p.scaled _ tight

private theorem bounds (p : Polynomial f) : Bounds f := by
  induction p with
  | constant k =>
    exact ⟨le_rfl, by omega, fun _ => ⟨k,0,0,by simp⟩⟩
  | left => exact ⟨by decide, by decide, fun _ => ⟨0,1,0,by simp⟩⟩
  | right => exact ⟨by decide, by decide, fun _ => ⟨0,0,1,by simp⟩⟩
  | add _ _ p q => exact p.plus q
  | mul _ _ p q => exact p.times q

theorem affine_iff (p : Polynomial f) : Affine f ↔ Straight f := by
  refine ⟨?_, (bounds p).rigid⟩
  rintro ⟨a,b,c,h⟩
  simp only [Straight,h]
  ring

structure Line where
  bias : ℕ
  first : ℕ
  second : ℕ
  deriving DecidableEq, Repr

def Line.eval (l : Line) (x y : ℕ) := l.bias + l.first * x + l.second * y

/-- Four calls. The diagonal tests the degree, but cannot distinguish
the two projections. The off-diagonal call fixes their contributions. -/
def probe (f : Map₂) : Option Line :=
  let a := f 0 0
  let c := f 1 1
  if f 2 2 + a = 2*c then
    let b := f 1 0
    some ⟨a, b-a, c-b⟩
  else none

theorem probe_eval (l : Line) : probe l.eval = some l := by
  rcases l with ⟨a,b,c⟩
  simp [probe, Line.eval]
  omega

theorem probe_iff (p : Polynomial f) (l : Line) :
    probe f = some l ↔ ∀ x y, f x y = l.eval x y := by
  constructor
  · intro found
    have tight : Straight f := by
      unfold probe at found
      dsimp only at found
      split at found
      · assumption
      · contradiction
    obtain ⟨a,b,c,h⟩ := (affine_iff p).mpr tight
    have equal : f = Line.eval ⟨a,b,c⟩ := funext fun x => funext (h x)
    rw [equal, probe_eval] at found
    cases found
    exact h
  · intro exact
    rw [show f = l.eval from funext fun x => funext (exact x), probe_eval]

theorem refuses_iff (p : Polynomial f) : probe f = none ↔ ¬ Affine f := by
  rw [affine_iff p]
  simp [Straight,probe]

theorem diagonal_alone : (∀ n : ℕ, (fun x _ => x) n n = (fun _ y => y) n n) ∧
    probe (fun x _ => x) ≠ probe (fun _ y => y) := by
  exact ⟨fun _ => rfl, by decide⟩

theorem axes_miss_product :
    (∀ n : ℕ, n * 0 = 0 ∧ 0 * n = 0) ∧ probe (fun x y => x * y) = none :=
  ⟨fun n => ⟨Nat.mul_zero n, Nat.zero_mul n⟩, by decide⟩

/-- Even a total monotone function outside this grammar can agree with
all four observations without agreeing everywhere. -/
theorem threshold_counterexample :
    probe (fun x _ => x - 2) = probe (fun _ _ => 0) ∧ (3 : ℕ) - 2 ≠ 0 := by
  decide

end Mettapedia.Algebra.NaturalPolynomialLinearity
