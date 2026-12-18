module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Tactic

/-!
# How many observations determine an affine recurrence forecast?

An affine law says that the defect from a homogeneous linear recurrence
is constant. The defect operators commute. Composing two such operators
leaves a constant on either of the streams in question, giving a
finite determining prefix even for models with different orders and
different coefficients. No such certificate is inferred for an arbitrary
external source merely from a finite fit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algebra.AffineForecast

variable {R : Type*} [CommRing R] (p q : LinearRecurrence R) (u v : ℕ → R)

def defect (n : ℕ) : R :=
  u (n + p.order) - ∑ i, p.coeffs i * u (n + i)

def Follows (a : R) : Prop := ∀ n, defect p u n = a

theorem commute : defect p (defect q u) = defect q (defect p u) := by
  funext n
  simp only [defect, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have swap : (∑ i, ∑ j, p.coeffs i * (q.coeffs j * u (n + i + j))) =
      ∑ j, ∑ i, q.coeffs j * (p.coeffs i * u (n + j + i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_right_comm n, mul_left_comm]
  rw [swap, Nat.add_right_comm n p.order q.order]
  simp_rw [Nat.add_right_comm n p.order, Nat.add_right_comm n q.order]
  ring

theorem same_defect (equal : defect p u = defect p v)
    (init : ∀ i : Fin p.order, u i = v i) : u = v := by
  have sub : p.IsSolution (u - v) := by
    intro n
    have h := congrFun equal n
    simp only [defect] at h
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    linear_combination h
  have zero : p.IsSolution (fun _ => 0) := by simp [LinearRecurrence.IsSolution]
  exact sub_eq_zero.mp ((p.eq_mk_of_is_sol_of_eq_init' (init := fun _ => 0)
    sub (by intro i; simp [init])).trans
    (p.eq_mk_of_is_sol_of_eq_init' (init := fun _ => 0) zero (fun _ => rfl)).symm)

theorem finite_read (n : ℕ) (same : ∀ i ≤ n + p.order, u i = v i) :
    defect p u n = defect p v n := by
  unfold defect
  rw [same _ le_rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [same _ (Nat.add_le_add_left i.isLt.le n)]

/-- Agreement on p+q+1 terms determines agreement everywhere.
Nothing here requires linear independence of the training rows. -/
theorem determined {a b : R} (left : Follows p u a) (right : Follows q v b)
    (sample : ∀ n ≤ p.order + q.order, u n = v n) : u = v := by
  have observed : ∀ i ≤ q.order, defect p u i = defect p v i := by
    intro i hi
    apply finite_read
    exact fun j hj => sample _ (by omega)
  apply same_defect p
  · apply same_defect q
    · have h := finite_read q _ _ 0 (by simpa using observed)
      funext n
      refine Eq.trans ?_ (h.trans ?_)
      · rw [show defect p u = fun _ => a from funext left]
        rfl
      · rw [commute q p v]
        rw [show defect q v = fun _ => b from funext right]
        rfl
    · exact fun i => observed _ i.isLt.le
  · exact fun i => sample _ (by omega)

/-- The extension from initial data is generated without consulting
future observations. -/
def stream (a : R) (init : Fin p.order → R) : ℕ → R
  | n => if h : n < p.order then init ⟨n,h⟩ else
    a + ∑ i : Fin p.order,
      have _ : n - p.order + i < n := by omega
      p.coeffs i * stream a init (n - p.order + i)

theorem initial (a : R) (init : Fin p.order → R) (i : Fin p.order) :
    stream p a init i = init i := by
  rw [stream, dite_eq_left i.isLt]

theorem follows_stream (a : R) (init : Fin p.order → R) :
    Follows p (stream p a init) a := by
  intro n
  unfold defect
  rw [stream]
  simp

/-- A finite replay of the recurrence through the supplied observations
is exact on that prefix. No total law about the observed source is used. -/
theorem replay_prefix {a : R} {n : ℕ}
    (check : ∀ i, i + p.order < n → defect p u i = a) :
    ∀ k < n, stream p a (fun i => u i) k = u k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rw [stream]
    split
    · rfl
    · rename_i h
      have off := Nat.sub_add_cancel (Nat.le_of_not_gt h)
      have recAt := check (k - p.order) (by rwa [off])
      rw [defect, off, sub_eq_iff_eq_add] at recAt
      rw [recAt]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih _ (by omega) (by omega)]

def next (a : R) (window : Fin p.order → R) : R :=
  a + ∑ i, p.coeffs i * window i

def advance (a : R) (window : Fin p.order → R) : Fin p.order → R :=
  fun i => if h : i.val + 1 < p.order then window ⟨i.val + 1, h⟩ else next p a window

def execute (a : R) : ℕ → (Fin p.order → R) → R
  | 0, window => if h : 0 < p.order then window ⟨0,h⟩ else a
  | n+1, window => execute a n (advance p a window)

theorem shift {a : R} (law : Follows p u a) (n : ℕ) :
    advance p a (fun i => u (n + i)) = fun i : Fin p.order => u (n + 1 + i.val) := by
  funext i
  simp only [advance, next]
  split
  · congr 1; omega
  · have eq := law n
    rw [defect, sub_eq_iff_eq_add] at eq
    rw [← eq]
    congr 1; omega

theorem run {a : R} (law : Follows p u a) (n k : ℕ) :
    execute p a k (fun i => u (n + i)) = u (n + k) := by
  induction k generalizing n with
  | zero =>
    rw [execute]
    split
    · rfl
    · rename_i h
      have e : p.order = 0 := by omega
      have eq := law n
      simp only [defect, sub_eq_iff_eq_add] at eq
      have emp : IsEmpty (Fin p.order) := ⟨fun i => (Nat.not_lt_zero i.val) (i.isLt.trans_le e.le)⟩
      simp only [Finset.sum_of_isEmpty, add_zero, e] at eq
      exact eq.symm
  | succ k ih =>
    rw [execute, shift p u law, ih]
    congr 1; omega

theorem execution (a : R) (init : Fin p.order → R) (k : ℕ) :
    execute p a k init = stream p a init k := by
  have h := run p _ (follows_stream p a init) 0 k
  simpa [initial] using h

/-- After observing all but the last term of the bound, even two
positive-order integer laws may still diverge on the very next term. -/
def echo (k : ℕ) (slope : ℤ) : LinearRecurrence ℤ :=
  ⟨k+1, fun i => if i = 0 then slope else 0⟩

def pulse (k : ℕ) (slope : ℤ) : ℕ → ℤ :=
  stream (echo k slope) 1 (fun _ => 0)

theorem pulse_step (k n : ℕ) (slope : ℤ) :
    pulse k slope (n + (k+1)) = 1 + slope * pulse k slope n := by
  have step := follows_stream (echo k slope) 1 (fun _ => 0) n
  simp [echo, defect, sub_eq_iff_eq_add, ite_mul] at step
  split at step
  · exact step
  · rename_i h; exact (h (Finset.mem_univ _)).elim

theorem pulse_init (k n : ℕ) (slope : ℤ) (h : n < k+1) : pulse k slope n = 0 :=
  initial (echo k slope) 1 (fun _ => 0) ⟨n,h⟩

theorem sharp (k : ℕ) :
    (∀ n < (k+1)+(k+1), pulse k 0 n = pulse k 1 n) ∧
      pulse k 0 ((k+1)+(k+1)) ≠ pulse k 1 ((k+1)+(k+1)) := by
  constructor
  · intro n hn
    by_cases small : n < k+1
    · rw [pulse_init _ _ _ small, pulse_init _ _ _ small]
    · have h : n - (k+1) < k+1 := by omega
      rw [← Nat.sub_add_cancel (Nat.le_of_not_gt small), pulse_step, pulse_step,
        pulse_init _ _ _ h, pulse_init _ _ _ h]
      norm_num
  · have one : pulse k 1 (k+1) = 1 := by
      simpa [pulse_init k 0 1 (by omega)] using pulse_step k 0 1
    rw [pulse_step, pulse_step, one]
    norm_num

end Mettapedia.Algebra.AffineForecast
