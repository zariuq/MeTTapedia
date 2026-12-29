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

/-- Suppose a family of candidate streams agrees with a common history
of length L. Select a shortest-order candidate as the reference. Only
the remaining part of the sum-of-orders bound must be forecast. -/
theorem consensus {ι : Type*} (laws : ι → LinearRecurrence R) (streams : ι → ℕ → R)
    (fit : ∀ i, ∃ a, Follows (laws i) (streams i) a) (anchor : ι)
    {L M : ℕ} (upper : ∀ i, (laws i).order ≤ M)
    (past : ∀ i n, n < L → streams i n = streams anchor n) :
    (∀ i, streams i = streams anchor) ↔
      ∀ i d, d < (laws anchor).order + M + 1 - L →
        streams i (L+d) = streams anchor (L+d) := by
  refine ⟨fun all i _ _ => congrFun (all i) _,?_⟩
  intro future i
  obtain ⟨a,left⟩ := fit i
  obtain ⟨b,right⟩ := fit anchor
  apply determined _ _ _ _ left right
  intro n hn
  by_cases before : n < L
  · exact past i n before
  · have := upper i
    simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt before)] using future i (n-L) (by omega)

/-- All the seed values come from the supplied data. Every residual
test reads only that data, by `finite_read` and the strict cutoff.
No continuation of the observations is given to the forecaster. -/
theorem candidates {ι : Type*} (laws : ι → LinearRecurrence R) (offset : ι → R)
    {L M : ℕ} (history : Fin L → R) (anchor : ι)
    (upper : ∀ i, (laws i).order ≤ M)
    (observed : ∀ i, (laws i).order ≤ L)
    (check : ∀ i n, n + (laws i).order < L →
      defect (laws i) (fun k => if h : k < L then history ⟨k,h⟩ else 0) n = offset i) :
    let model := fun i => stream (laws i) (offset i) (fun j => history (Fin.castLE (observed i) j))
    (∀ i, model i = model anchor) ↔
      ∀ i d, d < (laws anchor).order + M + 1 - L →
        model i (L+d) = model anchor (L+d) := by
  intro model
  let data (k : ℕ) := if h : k < L then history ⟨k,h⟩ else 0
  have training (i) (n) (hn : n < L) : model i n = data n := by
    have seed : (fun j : Fin (laws i).order => history (Fin.castLE (observed i) j)) =
        fun j : Fin (laws i).order => data j := by
      funext j
      dsimp only [data]
      rw [dite_eq_left (j.isLt.trans_le (observed i))]
      rfl
    unfold model
    rw [seed]
    exact replay_prefix (laws i) data (check i) n hn
  apply consensus laws model (fun i => ⟨_,follows_stream _ _ _⟩) anchor upper
  exact fun i n hn => (training i n hn).trans (training anchor n hn).symm

private def step (k n : ℕ) : ℤ := if n < k then 0 else 1

private theorem delayed (k : ℕ) : Follows ⟨k,fun _ => 0⟩ (step k) 1 := by
  intro n
  simp [defect,step]

/-- For orders k ≤ m with m positive, delay the
first 1 until k, then either stay at 1 or add 1 to the value m steps
back. Even the last term of the comparison can be decisive. -/
theorem sharp_orders (k m : ℕ) (le : k ≤ m) :
    ∃ (p q : LinearRecurrence ℤ) (x y : ℕ → ℤ) (a b : ℤ),
      p.order = k ∧ q.order = m ∧ Follows p x a ∧ Follows q y b ∧
      (∀ n < k + m, x n = y n) ∧ x (k+m) ≠ y (k+m) := by
  cases m with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact ⟨⟨0,fun _ => 0⟩,⟨0,fun _ => 0⟩,step 0,fun _ => 0,1,0,
      rfl,rfl,delayed _,by intro n; simp [defect],by simp,by simp [step]⟩
  | succ m =>
    let y := stream (echo m 1) 1 (fun i => step k i)
    have early (n : ℕ) (lt : n < m+1) : y n = step k n :=
      initial (echo m 1) 1 (fun i => step k i) ⟨n,lt⟩
    have later (n : ℕ) : y (n + (m+1)) = 1 + y n := by
      have h := follows_stream (echo m 1) 1 (fun i => step k i) n
      simp only [defect,sub_eq_iff_eq_add] at h
      change y (n + (m+1)) = 1 + ∑ i : Fin (m+1), (if i = 0 then (1 : ℤ) else 0) * y (n+i) at h
      simpa [ite_mul] using h
    have upto (n : ℕ) (hn : n < k + (m+1)) : step k n = y n := by
      by_cases small : n < m+1
      · exact (early n small).symm
      · have hk : n - (m+1) < k := by omega
        have r := later (n-(m+1))
        rw [Nat.sub_add_cancel (by omega),early (n-(m+1)) (hk.trans_le le)] at r
        simp [step,r,hk,show ¬n < k by omega]
    refine ⟨⟨k,fun _ => 0⟩,echo m 1,step k,y,1,1,rfl,rfl,delayed _,
      follows_stream _ _ _,upto,?_⟩
    rw [later,← upto k (by omega)]
    norm_num [step]

/-- A shorter-order description of either stream would contradict
the finite determination bound. Thus the sharp examples do not rely
on artificially padding an order with zero coefficients. -/
theorem required_order {a b : R} {n : ℕ} (left : Follows p u a) (right : Follows q v b)
    (past : ∀ i < n, u i = v i) (apart : u n ≠ v n) :
    n ≤ p.order + q.order := by
  by_contra! h
  exact apart (congrFun (determined p q u v left right
    (fun i hi => past i (hi.trans_lt h))) n)

/-- The least uniform number of additional observations, after a common
history of length L. Lower bounds already hold for integer coefficients. -/
theorem extra_iff (k m L d : ℕ) (le : k ≤ m) :
    (∀ (p q : LinearRecurrence ℤ) (x y : ℕ → ℤ) (a b : ℤ),
      p.order ≤ k → q.order ≤ m → Follows p x a → Follows q y b →
      (∀ i < L, x i = y i) → (∀ j < d, x (L+j) = y (L+j)) → x = y) ↔
    k + m + 1 - L ≤ d := by
  constructor
  · intro all
    by_contra! short
    obtain ⟨p,q,x,y,a,b,hp,hq,l,r,initials,last⟩ := sharp_orders k m le
    have same := all p q x y a b hp.le hq.le l r
      (fun i hi => initials i (by omega)) (fun j hj => initials _ (by omega))
    exact last (congrFun same _)
  · intro enough p q x y a b hp hq l r past future
    apply determined p q x y l r
    intro n hn
    by_cases earlier : n < L
    · exact past n earlier
    simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt earlier)] using future (n-L) (by omega)

section Observation

variable {ι : Type*} [Fintype ι] [DecidableEq R]
    (laws : ι → LinearRecurrence R) (streams : ι → ℕ → R) (anchor : ι)

/-- First position separating any two forecasts, counting from zero.
There is no need to test every pair of models. -/
def probe (L M : ℕ) : Option ℕ :=
  (List.range' L ((laws anchor).order + M + 1 - L)).find? fun n =>
    !(decide (∀ i, streams i n = streams anchor n))

variable {L M : ℕ} (fit : ∀ i, ∃ a, Follows (laws i) (streams i) a)
    (upper : ∀ i, (laws i).order ≤ M)
    (past : ∀ i n, n < L → streams i n = streams anchor n)
include fit upper past

theorem no_probe :
    probe laws streams anchor L M = none ↔ ∀ i, streams i = streams anchor := by
  rw [consensus laws streams fit anchor upper past,probe,List.find?_range'_eq_none]
  simp only [Bool.not_not,decide_eq_true_eq]
  constructor
  · intro all i d hd
    exact all (L+d) (by omega) (by omega) i
  · intro future n hn last i
    simpa only [Nat.add_sub_of_le hn] using future i (n-L) (by omega)

/-- The first separation in the finite scan is the first separation
among *all* positions. A shorter observation cannot distinguish the laws. -/
theorem first_probe (n : ℕ) :
    probe laws streams anchor L M = some n ↔
      (∃ i j, streams i n ≠ streams j n) ∧
        ∀ d < n, ∀ i j, streams i d = streams j d := by
  simp only [probe,List.find?_range'_eq_some,List.mem_range'_1,Bool.not_not,
    Bool.not_eq_eq_eq_not,Bool.not_true,decide_eq_false_iff_not,decide_eq_true_eq]
  constructor
  · rintro ⟨different,_,earlier⟩
    push Not at different
    obtain ⟨i,diff⟩ := different
    refine ⟨⟨i,anchor,diff⟩,?_⟩
    intro d hd i j
    have same (x : ι) : streams x d = streams anchor d :=
      if h : d < L then past x d h else earlier d (Nat.le_of_not_gt h) hd x
    exact (same i).trans (same j).symm
  · rintro ⟨⟨i,j,different⟩,earlier⟩
    have limit : n < L + ((laws anchor).order + M + 1 - L) := by
      by_contra! h
      have all := (consensus laws streams fit anchor upper past).mpr
        (fun x d hd => earlier (L+d) (by omega) x anchor)
      exact different (congrFun ((all i).trans (all j).symm) n)
    have seen : L ≤ n := by
      by_contra! h
      exact different ((past i n h).trans (past j n h).symm)
    exact ⟨fun all => different ((all i).trans (all j).symm),⟨seen,limit⟩,
      fun d _ hd x => earlier d hd x anchor⟩

end Observation

end Mettapedia.Algebra.AffineForecast
