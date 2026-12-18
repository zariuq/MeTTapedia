module

public import Mettapedia.Logic.Metaphysics.PairedShadows
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# When was the outcome selected?

Two experiments from one simulated snapshot share the first d independent
fair bits. Thereafter the two tapes are independent. The uncompressed
expectation visits each concrete ordered pair; the compressed experiment
retains only the number of initial agreements. No branch count by itself
specifies a probability law.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.Metaphysics.CommitmentDepth
open PairedShadows

abbrev Test := Path → Path → ℚ

def next (i j : Bool) (f : Test) : Test := fun x y => f (i::x) (j::y)

def explore : ℕ → ℕ → Test → ℚ
  | 0, _, f => f [] []
  | k+1, 0, f =>
    (explore k 0 (next false false f) + explore k 0 (next false true f) +
      explore k 0 (next true false f) + explore k 0 (next true true f)) / 4
  | k+1, d+1, f =>
    (explore k d (next false false f) + explore k d (next true true f)) / 2

def single : ℕ → (Path → ℚ) → ℚ
  | 0, f => f []
  | k+1, f => (single k (fun x => f (false::x)) + single k (fun x => f (true::x))) / 2

theorem one_tape (k d : ℕ) (f : Path → ℚ) :
    explore k d (fun x _ => f x) = single k f ∧
    explore k d (fun _ y => f y) = single k f := by
  induction k generalizing d f with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    cases d <;> constructor <;> rw [explore, single] <;> unfold next <;>
      simp only [(ih _ _).1, (ih _ _).2] <;> ring

theorem constant (k d : ℕ) (v : ℚ) : explore k d (fun _ _ => v) = v := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => cases d <;> rw [explore] <;> unfold next <;> simp only [ih] <;> ring

/-- Only one recursive call, even on the independent tail. -/
def scan : ℕ → ℕ → (ℕ → ℚ) → ℚ
  | 0, _, p => p 0
  | k+1, 0, p => (p 0 + scan k 0 (fun n => p (n+1))) / 2
  | k+1, d+1, p => scan k d (fun n => p (n+1))

theorem contract (k d : ℕ) (p : ℕ → ℚ) :
    explore k d (fun x y => p (common x y)) = scan k d p := by
  induction k generalizing p d with
  | zero => rfl
  | succ k ih =>
    cases d <;> rw [explore,scan] <;> unfold next <;>
      simp [common, constant, ih _ (fun n => p (n+1))]
    ring

def agree (k d : ℕ) := explore k d (fun x y => if common x y = k then 1 else 0)

theorem likelihood (k d : ℕ) : agree k d = (1/2 : ℚ) ^ (k-d) := by
  unfold agree
  rw [contract k d (fun n => if n = k then 1 else 0)]
  induction k generalizing d with
  | zero => simp [scan]
  | succ k ih =>
    cases d with
    | zero =>
      simp only [scan, Nat.zero_ne_add_one, ite_false, Nat.succ.injEq, ih,
        Nat.sub_zero, pow_succ]
      ring
    | succ d => simpa [scan] using ih d

theorem recover (k d : ℕ) :
    2 * agree (k+1) d - agree k d = if k < d then 1 else 0 := by
  rw [likelihood, likelihood]
  split
  · rw [Nat.sub_eq_zero_of_le (by omega : k+1 ≤ d),
      Nat.sub_eq_zero_of_le (by omega : k ≤ d)]
    norm_num
  · rw [show k+1-d = k-d+1 by omega, pow_succ]
    ring

section Mixtures

variable {I : Type*} (idx : Finset I) (w : I → ℚ) (depthOf : I → ℕ)

def agreement (k : ℕ) := ∑ i ∈ idx, w i * agree k (depthOf i)
def tailMass (k : ℕ) := ∑ i ∈ idx, if k < depthOf i then w i else 0

/-- Linear inversion even for unnormalized weights. At each finite cut
the last bin can represent all deeper choices including infinite sharing. -/
theorem reconstruction (k : ℕ) :
    2 * agreement idx w depthOf (k+1) - agreement idx w depthOf k =
      tailMass idx w depthOf k := by
  unfold agreement tailMass
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg (w i * ·) (recover k (depthOf i))
  split <;> simp_all only [ite_true, ite_false, mul_zero, mul_one] <;> linarith

end Mixtures

theorem single_insufficient :
    (∀ f : Path → ℚ, explore 1 1 (fun x _ => f x) = explore 1 0 (fun x _ => f x)) ∧
    agree 1 1 = 1 ∧ agree 1 0 = 1/2 ∧
    agree 1 1 / (agree 1 1 + agree 1 0) = 2/3 := by
  refine ⟨fun f => (one_tape 1 1 f).1.trans (one_tape 1 0 f).1.symm, ?_⟩
  norm_num [likelihood]

theorem scan_shift (k d : ℕ) (p : ℕ → ℚ) :
    scan k d (fun i => 1 + p i) = 1 + scan k d p := by
  induction k generalizing d p with
  | zero => rfl
  | succ k ih =>
    cases d <;> rw [scan, scan, ih _ (fun n => p (n+1))]
    ring

/-- Cost in paired probes: stop at a mismatch, otherwise read to the cut. -/
def probes (k n : ℕ) : ℚ := (min k (n+1) : ℕ)

theorem expected (k d : ℕ) :
    scan k d (probes k) = (min k d : ℕ) + 2 * (1 - (1/2 : ℚ) ^ (k-d)) := by
  induction k generalizing d with
  | zero => simp [scan,probes]
  | succ k ih =>
    have shift : (fun n => probes (k+1) (n+1)) = fun n => 1 + probes k n := by
      funext n
      unfold probes
      rw [show min (k+1) (n+1+1) = min k (n+1) + 1 by omega, Nat.cast_add, Nat.cast_one, add_comm]
    cases d with
    | zero =>
      rw [scan, shift, scan_shift, ih, Nat.sub_zero, Nat.sub_zero, pow_succ]
      simp [probes]; ring
    | succ d =>
      rw [scan, shift, scan_shift, ih, Nat.succ_min_succ, Nat.succ_sub_succ_eq_sub]
      push_cast
      ring

theorem under_two (k : ℕ) :
    explore k 0 (fun x y => probes k (common x y)) < 2 := by
  rw [contract k 0 (probes k), expected]
  have pos : 0 < (1/2 : ℚ)^k := by positivity
  simp only [Nat.min_zero, Nat.cast_zero, Nat.sub_zero]
  linarith

theorem best_worst (k : ℕ) :
    (∀ n, 1 ≤ probes (k+1) n ∧ probes (k+1) n ≤ k+1) ∧
    probes (k+1) 0 = 1 ∧ probes (k+1) (k+1) = k+1 := by
  unfold probes
  norm_cast
  exact ⟨fun n => by omega, by omega, by omega⟩

/-- A sequential observer at cut m sees only the truncated agreement
length. All compatible completions must give the same verdict. -/
theorem optimal (k m n : ℕ) (hn : n ≤ k) :
    (∀ j ≤ k, min m j = min m n → (j = k ↔ n = k)) ↔ min k (n+1) ≤ m := by
  constructor
  · intro test
    by_contra bad
    have e := test k le_rfl (by omega)
    have f := test m (by omega) (by omega)
    omega
  · intro enough j bound same
    omega

/-- All hidden depths at or above the observed horizon give the
very same word distribution, including for non-symmetric payoffs. -/
theorem ceiling (k d : ℕ) (enough : k ≤ d) (p : Test) :
    explore k d p = explore k k p := by
  induction k generalizing d p with
  | zero => rfl
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d => rw [explore, explore, ih d (by omega), ih d (by omega)]

theorem no_uniform_cut (k : ℕ) :
    (∀ p, explore k k p = explore k (k+1) p) ∧ agree (k+1) k ≠ agree (k+1) (k+1) := by
  refine ⟨fun p => (ceiling _ _ (by omega) p).symm, ?_⟩
  norm_num [likelihood]

def point (x y : Path) : Test := fun a b => if a = x ∧ b = y then 1 else 0

/-- The probability of an *individual* transcript is constant inside
each orbit, but different orbits do not have the same size. -/
theorem point_law (k d : ℕ) (x y : Path) (hx : x.length = k) (hy : y.length = k) :
    explore k d (point x y) =
      if min k d ≤ common x y then (1/2 : ℚ)^k * (1/2 : ℚ)^(k-d) else 0 := by
  induction k generalizing d x y with
  | zero =>
    simp at hx hy
    subst x y
    simp [explore,point]
  | succ k ih =>
    cases x with
    | nil => simp at hx
    | cons i x =>
      cases y with
      | nil => simp at hy
      | cons j y =>
        simp only [List.length_cons, Nat.succ.injEq] at hx hy
        have row (a b : Bool) : next a b (point (i::x) (j::y)) =
            if a = i ∧ b = j then point x y else fun _ _ => 0 := by
          funext u v
          by_cases l : a = i <;> by_cases r : b = j <;> simp [point,next,l,r]
        cases d with
        | zero =>
          rw [explore]
          cases i <;> cases j <;> simp [row,constant,ih 0 x y hx hy, pow_succ] <;> ring
        | succ d =>
          rw [explore, Nat.succ_min_succ, Nat.succ_sub_succ_eq_sub]
          cases i <;> cases j <;>
            simp [row,constant,ih d x y hx hy,common,pow_succ] <;>
            split <;> ring

def likelihoodAt {k : ℕ} (p : Twins k) (d : ℕ) :=
  explore k d (point p.val.1 p.val.2)

/-- A client allowed to vary the hidden hypothesis recovers every
prefix class. No strictly smaller key works for all those clients. -/
theorem likelihood_iff {k : ℕ} (p q : Twins k) :
    likelihoodAt p = likelihoodAt q ↔ rank p = rank q := by
  have pos (x : Twins k) (d : ℕ) :
      0 < likelihoodAt x d ↔ min k d ≤ (rank x).val := by
    unfold likelihoodAt
    rw [point_law k d _ _ x.property.1 x.property.2]
    change 0 < (if min k d ≤ (rank x).val then _ else _) ↔ _
    split <;> first | exact iff_of_true (by positivity) ‹_› | simp_all
  constructor
  · intro eq
    have same (d : ℕ) := (pos p d).symm.trans ((iff_of_eq
      (congrArg (fun f => 0 < f d) eq)).trans (pos q d))
    apply Fin.ext
    have := same (rank p).val
    have := same (rank q).val
    omega
  · intro eq
    funext d
    unfold likelihoodAt
    rw [point_law _ _ _ _ p.property.1 p.property.2,
        point_law _ _ _ _ q.property.1 q.property.2]
    rw [show common p.val.1 p.val.2 = common q.val.1 q.val.2 from congrArg Fin.val eq]

variable {k : ℕ}

/-- Repeated trials share one unknown d but use independent random
tapes. Accumulate evidence by the more restrictive observed prefix. -/
def bound : List (Twins k) → ℕ
  | [] => k
  | x :: xs => min (rank x).val (bound xs)

def joint (xs : List (Twins k)) (d : ℕ) :=
  (xs.map (fun x => likelihoodAt x d)).prod

theorem sufficient (xs : List (Twins k)) (d : ℕ) (hd : d ≤ k) :
    joint xs d = if d ≤ bound xs then ((1/2 : ℚ)^k * (1/2 : ℚ)^(k-d))^xs.length
      else 0 := by
  induction xs with
  | nil => simp [joint, bound, hd]
  | cons x xs ih =>
    change likelihoodAt x d * joint xs d = _
    rw [ih, likelihoodAt, point_law k d _ _ x.property.1 x.property.2,
      min_eq_right hd, bound, List.length_cons, pow_succ']
    change (if d ≤ (rank x).val then _ else _) * _ = _
    by_cases h : d ≤ (rank x).val <;> by_cases y : d ≤ bound xs <;> simp [le_min_iff,h,y]

theorem revision (xs : List (Twins k)) (p : Twins k) :
    (xs ++ [p]).length = xs.length + 1 ∧ bound (xs ++ [p]) = min (bound xs) (rank p).val := by
  refine ⟨by simp, ?_⟩
  induction xs with
  | nil => simp [bound,min_comm]
  | cons _ _ ih => simp [bound,ih,min_assoc]

theorem evidence_at {d n : ℕ} (p : Twins k) (xs : List (Twins k))
    (ok : d ≤ k) (seen : n = bound xs) (possible : d ≤ n) :
    joint (p::xs) d = likelihoodAt p d *
      ((1/2 : ℚ)^k * (1/2 : ℚ)^(k-d))^xs.length := by
  change _ * joint xs d = _
  rw [sufficient xs d ok, ite_eq_left (seen ▸ possible)]

theorem congruent (k d : ℕ) (f g : Test)
    (same : ∀ x y, x.length = k → y.length = k → f x y = g x y) :
    explore k d f = explore k d g := by
  induction k generalizing d f g with
  | zero => exact same [] [] rfl rfl
  | succ k ih =>
    have step (i j : Bool) (n) :
        explore k n (next i j f) = explore k n (next i j g) :=
      ih n _ _ fun x y hx hy => same _ _ (congrArg Nat.succ hx) (congrArg Nat.succ hy)
    cases d <;> simp only [explore,step]

/-- Every payoff invariant under simultaneous tree relabelling can be
priced by a table of just k+1 entries. Values outside the cut are unused. -/
theorem invariant_scan (k : ℕ) (f : Test)
    (inv : ∀ p q : Twins k, (∃ π ∈ Ultrainfinite.treeAut,
      π p.val.1 = q.val.1 ∧ π p.val.2 = q.val.2) →
      f p.val.1 p.val.2 = f q.val.1 q.val.2) :
    ∃ table : Fin (k+1) → ℚ, ∀ d,
      explore k d f = scan k d (fun i => table ⟨min i k, by omega⟩) := by
  obtain ⟨table,exactAt,_⟩ := (compress_iff (fun p : Twins k => f p.val.1 p.val.2)).mpr inv
  refine ⟨table, fun d => ?_⟩
  rw [← contract]
  apply congruent
  intro x y hx hy
  have key : (⟨min (common x y) k, by omega⟩ : Fin (k+1)) = rank ⟨(x,y),hx,hy⟩ :=
    Fin.ext (min_eq_left ((common_le ..).trans_eq hx))
  exact (exactAt ⟨(x,y),hx,hy⟩).symm.trans (congrArg table key.symm)

/-- A distribution of depths specified by its successive survival
probabilities. The residual may stay positive forever. -/
structure Tail where
  mass : ℕ → ℚ
  unit : mass 0 = 1
  next_le : ∀ i, mass (i+1) ≤ mass i
  nonneg : ∀ i, 0 ≤ mass i

namespace Tail

def observed (t : Tail) (k : ℕ) :=
  (∑ i ∈ Finset.range k, (t.mass i - t.mass (i+1)) * agree k i) + t.mass k

theorem normalized (t : Tail) (k : ℕ) :
    (∑ i ∈ Finset.range k, (t.mass i - t.mass (i+1))) + t.mass k = 1 := by
  induction k with
  | zero => simp [t.unit]
  | succ k ih => rw [Finset.sum_range_succ]; linarith

theorem inverse (t : Tail) (k : ℕ) :
    2 * t.observed (k+1) - t.observed k = t.mass (k+1) := by
  have step :
      2 * (∑ i ∈ Finset.range (k+1), (t.mass i - t.mass (i+1)) * agree (k+1) i) =
      ∑ i ∈ Finset.range (k+1), (t.mass i - t.mass (i+1)) * agree k i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have e := recover k i
    rw [ite_eq_right (not_lt.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))] at e
    rw [mul_left_comm, sub_eq_zero.mp e]
  unfold observed
  rw [mul_add, step, Finset.sum_range_succ, likelihood k k]
  simp only [Nat.sub_self, pow_zero]; ring

theorem identifiable : Function.Injective observed := by
  intro t u e
  have eq : t.mass = u.mass := by
    funext k
    cases k with
    | zero => rw [t.unit,u.unit]
    | succ k => rw [← inverse, ← u.inverse, e]
  cases t; cases u; congr

def forever : Tail := ⟨fun _ => 1, rfl, fun _ => le_rfl, fun _ => by norm_num⟩

theorem forever_observed (k : ℕ) : forever.observed k = 1 := by simp [observed,forever]

end Tail

end Mettapedia.Logic.Metaphysics.CommitmentDepth
