module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Computability.Halting
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Dynamics of the scope of concern

An agent gives its own interests fixed weight one. Its other coordinates
record the weights given to other parties. Independent reinforcement is
a countermodel to a dichotomy between self-only and universal concern.
It is a deliberately simple behavioral model. Neither the motive for
exclusion nor the ethics of a policy can be inferred from its weights.

A separate bounded simulation shows why a general decision procedure for
the eventual scope of arbitrary computable policies is unavailable.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.CareDynamics

open Filter Topology

/-- Smooth reinforcement on the unit interval. -/
def reinforce (x : ℝ) : ℝ := x ^ 2 * (3 - 2 * x)

theorem reflect (x : ℝ) : 1 - reinforce x = reinforce (1 - x) := by
  unfold reinforce
  ring

theorem unit_invariant {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) 1) :
    reinforce x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hl, hu⟩ := h
  have pos (y : ℝ) (hy : y ≤ 1) : 0 ≤ reinforce y :=
    mul_nonneg (sq_nonneg _) (by linarith)
  exact ⟨pos x hu, sub_nonneg.mp ((reflect x).symm ▸ pos (1 - x) (by linarith))⟩

private theorem contract {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1/4)) :
    0 ≤ reinforce x ∧ reinforce x ≤ (3/4) * x := by
  obtain ⟨hl, hu⟩ := hx
  refine ⟨mul_nonneg (sq_nonneg _) (by linarith), ?_⟩
  have h := mul_le_mul_of_nonneg_left hu hl
  have pos := mul_nonneg (sq_nonneg x) hl
  unfold reinforce
  nlinarith

theorem near_zero {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) (1/4)) :
    Tendsto (fun n => reinforce^[n] x) atTop (𝓝 0) := by
  have bound (n : ℕ) : 0 ≤ reinforce^[n] x ∧ reinforce^[n] x ≤ (3/4 : ℝ)^n * x := by
    induction n with
    | zero => simpa using h.1
    | succ n ih =>
      have cap : (3/4 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have small := (mul_le_of_le_one_left h.1 cap).trans h.2
      have step := contract (x := reinforce^[n] x) ⟨ih.1, ih.2.trans small⟩
      rw [Function.iterate_succ_apply', pow_succ']
      exact ⟨step.1, step.2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih.2 (by norm_num))⟩
  have lim : Tendsto (fun n : ℕ => (3/4 : ℝ)^n * x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 3/4 by norm_num) (by norm_num)).mul_const x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun n => (bound n).1) (fun n => (bound n).2)

theorem near_one {x : ℝ} (h : x ∈ Set.Icc (3/4 : ℝ) 1) :
    Tendsto (fun n => reinforce^[n] x) atTop (𝓝 1) := by
  have hx : 1 - x ∈ Set.Icc (0 : ℝ) (1/4) := ⟨sub_nonneg.mpr h.2, by linarith [h.1]⟩
  have eq (n : ℕ) : reinforce^[n] x = 1 - reinforce^[n] (1 - x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, reflect]
  simp_rw [eq]
  simpa using (near_zero hx).const_sub 1

variable {Person : Type}

/-- With finitely many others each corner has a relative neighborhood
in the cube in which all trajectories converge to that corner. -/
def corner (included : Person → Bool) (p : Person) : ℝ := if included p then 1 else 0

def step (x : Person → ℝ) (p : Person) := reinforce (x p)

theorem fixed (included : Person → Bool) : step (corner included) = corner included := by
  funext p
  cases h : included p <;> norm_num [step, corner, h, reinforce]

theorem attracts (included : Person → Bool) (x : Person → ℝ)
    (close : ∀ p, x p ∈ (if included p then Set.Icc (3/4 : ℝ) 1 else Set.Icc 0 (1/4))) :
    Tendsto (fun n => step^[n] x) atTop (𝓝 (corner included)) := by
  apply tendsto_pi_nhds.mpr
  intro p
  have eq (n : ℕ) : step^[n] x p = reinforce^[n] (x p) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step, ih]
  simp_rw [eq]
  cases h : included p
  · simpa [corner, h] using near_zero (x := x p) (by simpa [h] using close p)
  · simpa [corner, h] using near_one (x := x p) (by simpa [h] using close p)

/-- With just two other parties a third outcome already exists. -/
theorem selective :
    corner (id : Bool → Bool) ≠ corner (fun _ => false) ∧
    corner (id : Bool → Bool) ≠ corner (fun _ => true) := by
  constructor
  · intro h
    simpa [corner] using congrFun h true
  · intro h
    simpa [corner] using congrFun h false

/-- Two coupled coordinates. Each party's weight comes from the
reinforced previous weight of the other. -/
def exchange (x : Bool → ℝ) (p : Bool) := reinforce (x (!p))

theorem exchange_even (x : Bool → ℝ) (n : ℕ) :
    exchange^[2*n] x = step^[2*n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm]
    rw [Function.iterate_add_apply, Function.iterate_add_apply, ih]
    funext p
    cases p <;> rfl

/-- In a whole rectangle of starting states, the two weights approach
opposite corners on alternate steps. This is a period-two orbit. -/
theorem exchange_cycle (x : Bool → ℝ)
    (close : ∀ p, x p ∈ (if p then Set.Icc (3/4 : ℝ) 1 else Set.Icc 0 (1/4))) :
    Tendsto (fun n => exchange^[2*n] x) atTop (𝓝 (corner id)) ∧
    Tendsto (fun n => exchange^[2*n+1] x) atTop (𝓝 (corner Bool.not)) := by
  have base := attracts id x close
  have times : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have even : Tendsto (fun n => exchange^[2*n] x) atTop (𝓝 (corner id)) := by
    simp_rw [exchange_even]
    exact base.comp times
  refine ⟨even, ?_⟩
  have cont : Continuous exchange := by
    apply continuous_pi
    intro p
    unfold exchange reinforce
    fun_prop
  have other : exchange (corner id) = corner Bool.not := by
    funext p
    cases p <;> norm_num [corner, exchange, reinforce]
  simp_rw [Function.iterate_succ_apply']
  rw [← other]
  exact (cont.tendsto _).comp even

/-! ## Contact between two parties

Before reinforcement, mix each weight with the pair's mean. The parameter
a ∈ [0,1] is the fraction of the original contrast retained. A value of
one means no mixing. The two parties are exchangeable under this rule.

The transition at a = 2/3 is a theorem for this cubic, rather than a
universal ethical threshold. Distinguish the existence of unequal fixed
points from attraction: the latter is proved in a positive-contact example.
-/

namespace Contact

noncomputable def mix (a x y : ℝ) := a * x + (1 - a) * ((x + y) / 2)

noncomputable def update (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (reinforce (mix a p.1 p.2), reinforce (mix a p.2 p.1))

theorem exchangeable (a : ℝ) (p : ℝ × ℝ) :
    update a p.swap = (update a p).swap := rfl

theorem scalar_fixed (x : ℝ) : reinforce x = x ↔ x = 0 ∨ x = 1/2 ∨ x = 1 := by
  have fact : reinforce x - x = x * (2*x-1) * (1-x) := by unfold reinforce; ring
  rw [← sub_eq_zero, fact, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ((h|h)|h)
    · exact .inl h
    · exact .inr (.inl (by linarith))
    · exact .inr (.inr (by linarith))
  · rintro (h|h|h)
    · exact .inl (.inl h)
    · exact .inl (.inr (by linarith))
    · exact .inr (by linarith)

/-- The exact gain on the difference of the two weights. -/
theorem contrast (a x y : ℝ) :
    (update a (x,y)).1 - (update a (x,y)).2 =
      (x-y) * (a * (3/2 - 3/2 * (x+y-1)^2 - (a*(x-y))^2 / 2)) := by
  simp only [update, reinforce, mix]
  ring

def Selective (a : ℝ) : Prop :=
  ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1,
    x ≠ y ∧ update a (x,y) = (x,y)

/-- Exactly when a distinction can persist at a fixed point. -/
theorem selective_iff {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    Selective a ↔ 2/3 < a := by
  constructor
  · rintro ⟨x, _, y, _, ne, fix⟩
    have eq := contrast a x y
    rw [fix] at eq
    change x-y = _ at eq
    have gain := mul_left_cancel₀ (sub_ne_zero.mpr ne) ((mul_one (x-y)).trans eq)
    have ap : 0 < a := lt_of_le_of_ne ha.1 (by
      rintro e
      rw [← e] at gain
      norm_num at gain)
    have term := sq_pos_of_ne_zero (mul_ne_zero ap.ne' (sub_ne_zero.mpr ne))
    have less : 3/2 - 3/2 * (x+y-1)^2 - (a*(x-y))^2 / 2 < 3/2 :=
      by linarith [sq_nonneg (x+y-1)]
    linarith [mul_lt_mul_of_pos_left less ap]
  · intro h
    have ap : 0 < a := by linarith
    have cube : 0 < a^3 := by positivity
    have num : 0 < 3*a-2 := by linarith
    let d := Real.sqrt ((3*a-2)/a^3)
    have dp : 0 < d := Real.sqrt_pos.mpr (div_pos num cube)
    have balance : a^3 * d^2 = 3*a-2 := by
      unfold d
      rw [Real.sq_sqrt (div_pos num cube).le, mul_div_cancel₀ _ cube.ne']
    have small : 3*a-2 ≤ a^3 := by
      nlinarith [mul_nonneg (sq_nonneg (1-a)) (show 0 ≤ a+2 by linarith)]
    have d2 : d^2 ≤ 1 := by
      apply le_of_mul_le_mul_left _ cube
      rw [balance, mul_one]
      exact small
    have du : d ≤ 1 := by nlinarith
    let x := (1-d)/2
    have fx : reinforce (mix a x (1-x)) = x := by
      rw [← sub_eq_zero]
      calc
        _ = d/4 * (a^3*d^2 - (3*a-2)) := by unfold reinforce mix x; ring
        _ = 0 := by rw [balance]; ring
    have range : x ∈ Set.Icc (0 : ℝ) 1 := by
      unfold x
      constructor <;> linarith
    have rev : mix a (1-x) x = 1 - mix a x (1-x) := by unfold mix; ring
    refine ⟨x, range, 1-x, ⟨by linarith [range.2], by linarith [range.1]⟩,
      by unfold x; linarith, ?_⟩
    simp only [update, rev, ← reflect, fx]

/-- With both parties in contact, the point (11/256, 245/256) attracts
a nonempty open box. The two pre-reinforcement levels there are 1/8
and 7/8. The argument gives a geometric estimate at every step. -/
private theorem low_error {z r : ℝ} (hr : r ≤ 1/16) (hz : |z-1/8| ≤ r) :
    |reinforce z - 11/256| ≤ (15/16) * r := by
  have bounds := abs_le.mp hz
  have zl : 1/16 ≤ z := by linarith
  have zu : z ≤ 3/16 := by linarith
  let c := 3 * (z+1/8) - 2 * (z^2 + z/8 + (1/8)^2)
  have hc : |c| ≤ 15/16 := by
    unfold c
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg z]
  have factor : reinforce z - 11/256 = c * (z-1/8) := by unfold c reinforce; ring
  rw [factor, abs_mul]
  exact mul_le_mul hc hz (abs_nonneg _) (by norm_num)

private theorem local_step {x y r : ℝ} (hr : r ≤ 1/16)
    (hx : |x - 11/256| ≤ r) (hy : |y - 245/256| ≤ r) :
    |reinforce (mix (32/39) x y) - 11/256| ≤ (15/16) * r ∧
    |reinforce (mix (32/39) y x) - 245/256| ≤ (15/16) * r := by
  have bx := abs_le.mp hx
  have by' := abs_le.mp hy
  constructor
  · apply low_error hr
    rw [abs_le]
    unfold mix
    constructor <;> linarith
  · have eq : reinforce (mix (32/39) y x) - 245/256 =
        -(reinforce (1 - mix (32/39) y x) - 11/256) := by rw [← reflect]; ring
    rw [eq, abs_neg]
    apply low_error hr
    rw [abs_le]
    unfold mix
    constructor <;> linarith

theorem coupled_attractor {p : ℝ × ℝ}
    (hx : |p.1 - 11/256| ≤ 1/16) (hy : |p.2 - 245/256| ≤ 1/16) :
    Tendsto (fun n => (update (32/39))^[n] p) atTop (𝓝 (11/256, 245/256)) := by
  let r (n : ℕ) := (15/16 : ℝ)^n * (1/16)
  have bound (n : ℕ) :
      |((update (32/39))^[n] p).1 - 11/256| ≤ r n ∧
      |((update (32/39))^[n] p).2 - 245/256| ≤ r n := by
    induction n with
    | zero => simpa [r] using And.intro hx hy
    | succ n ih =>
      have cap : r n ≤ 1/16 :=
        mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
      have rec' : r (n+1) = 15/16 * r n := by unfold r; rw [pow_succ', mul_assoc]
      rw [Function.iterate_succ_apply', rec']
      exact local_step cap ih.1 ih.2
  have lim : Tendsto r atTop (𝓝 0) := by
    simpa only [r, zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 15/16 by norm_num) (by norm_num)).mul_const (1/16)
  have left : Tendsto (fun n => ((update (32/39))^[n] p).1) atTop (𝓝 (11/256 : ℝ)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by simpa only [Real.dist_eq] using (bound n).1) lim
  have right : Tendsto (fun n => ((update (32/39))^[n] p).2) atTop (𝓝 (245/256 : ℝ)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by simpa only [Real.dist_eq] using (bound n).2) lim
  exact left.prodMk_nhds right

end Contact

/-! ## Open environments

A correction can remove friction while a change in the environment adds
new friction. The same inequalities apply to expected values under a fixed
distribution of histories, with exposure the probability of an unresolved
challenge. No identification of friction with thermodynamic entropy is made.
-/

/-- Every exposure has to be paid for by a decrease in a nonnegative
potential or by a new disturbance. Zero exposure permits idle steps. -/
theorem exposure_budget (friction exposure shock : ℕ → ℝ) (rate : ℝ)
    (nonneg : ∀ t, 0 ≤ friction t)
    (drift : ∀ t, friction (t+1) + rate * exposure t ≤ friction t + shock t)
    (n : ℕ) :
    rate * (∑ t ∈ Finset.range n, exposure t) ≤
      friction 0 + ∑ t ∈ Finset.range n, shock t := by
  have aux (k : ℕ) : friction k + rate * (∑ t ∈ Finset.range k, exposure t) ≤
      friction 0 + ∑ t ∈ Finset.range k, shock t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      linarith [drift k]
  linarith [aux n, nonneg n]

/-- Persistent disturbance can exactly pay for perpetual unresolved
pressure, even with a positive coefficient and bounded friction. -/
theorem sustained (r : ℝ) (hr : 0 < r) :
    ∃ f e s : ℕ → ℝ, (∀ n, f n = 1 ∧ e n = 1 ∧ s n = r) ∧
      ∀ n, 0 < r ∧ f (n+1) + r * e n ≤ f n + s n := by
  exact ⟨fun _ => 1, fun _ => 1, fun _ => r, fun _ => ⟨rfl, rfl, rfl⟩,
    fun _ => ⟨hr, by simp⟩⟩

/-- If the cumulative disturbance is bounded, nonnegative exposure tends
to zero. A vanishing exposure alone does not determine the final values. -/
theorem exposure_vanishes (friction exposure shock : ℕ → ℝ) (rate cap : ℝ)
    (pos : 0 < rate) (nonneg : ∀ t, 0 ≤ friction t)
    (en : ∀ t, 0 ≤ exposure t)
    (bounded : ∀ n, (∑ t ∈ Finset.range n, shock t) ≤ cap)
    (drift : ∀ t, friction (t+1) + rate * exposure t ≤ friction t + shock t) :
    Tendsto exposure atTop (𝓝 0) := by
  have sm : Summable exposure := by
    refine summable_of_sum_range_le en (c := (friction 0 + cap) / rate) ?_
    intro n
    apply (le_div_iff₀ pos).mpr
    linarith [bounded n, exposure_budget friction exposure shock rate nonneg drift n]
  exact sm.tendsto_atTop_zero

namespace Contact

/-! ## Basins under strong mixing

The bias is the sum of the two weights minus one. The contrast is their
difference. With at least one third mixing, the contrast decays, even
at the critical parameter. When the contrast is small, every nonzero
bias is amplified towards the pole of its own sign.
-/

private theorem decay (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t)
    (e : ℕ → ℝ) (he : ∀ t, 0 ≤ e t)
    {r : ℝ} (pos : 0 < r) (step : ∀ n, f (n+1) + r * e n ≤ f n) :
    Tendsto e atTop (𝓝 0) := by
  exact exposure_vanishes f e (fun _ => 0) r 0 pos hf he
    (by simp) (by simpa using step)

private theorem shrink {b d a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (2/3))
    (bounds : |b| + |d| ≤ 1) :
    |d * (a * (3/2 - 3/2 * b^2 - (a*d)^2 / 2))| + 1/16 * |d|^3 ≤ |d| := by
  obtain ⟨hl,hu⟩ := ha
  have sq : b^2 + d^2 ≤ 1 := by
    nlinarith [mul_nonneg (abs_nonneg b) (abs_nonneg d), sq_abs b, sq_abs d,
      abs_nonneg b, abs_nonneg d]
  have small : (a*d)^2 ≤ d^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg d) (by nlinarith)
  rw [abs_mul, abs_of_nonneg (mul_nonneg hl (by linarith [sq_nonneg d] : 0 ≤
    3/2 - 3/2 * b^2 - (a*d)^2 / 2))]
  have drop : a * (3/2 - 3/2 * b^2 - (a*d)^2 / 2) + 1/16 * d^2 ≤ 1 := by
    have slope : a * (3/2 - 3/2 * b^2 - (a*d)^2 / 2) ≤ a * (3/2) - a^3 * d^2 / 2 := by
      nlinarith [mul_nonneg hl (sq_nonneg b)]
    by_cases h : a ≤ 1/2
    · nlinarith [mul_nonneg (pow_nonneg hl 3) (sq_nonneg d), sq_nonneg b]
    · have cub : (1/2 : ℝ)^3 ≤ a^3 := pow_le_pow_left₀ (by norm_num) (le_of_not_ge h) 3
      nlinarith [mul_le_mul_of_nonneg_right cub (sq_nonneg d)]
  rw [← sq_abs d] at drop
  nlinarith only [mul_le_mul_of_nonneg_left drop (abs_nonneg d)]

private theorem vanish_contrast (b d : ℕ → ℝ) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) (2/3)) (bounds : ∀ n, |b n| + |d n| ≤ 1)
    (next : ∀ n, d (n+1) = d n * (a * (3/2 - 3/2 * b n ^ 2 - (a*d n)^2 / 2))) :
    Tendsto d atTop (𝓝 0) := by
  have lim : Tendsto (fun n => |d n|^3) atTop (𝓝 0) :=
    decay (fun n => |d n|) (fun n => abs_nonneg _) _ (fun n => by positivity)
      (r := 1/16) (by norm_num) fun n => by rw [next]; exact shrink ha (bounds n)
  apply tendsto_iff_dist_tendsto_zero.mpr
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [lim.eventually (gt_mem_nhds (pow_pos hε 3))] with n hn
  simp only [Real.dist_eq, sub_zero, abs_abs]
  exact lt_of_not_ge fun h => (not_lt.mpr (pow_le_pow_left₀ hε.le h 3)) hn

private theorem amplify (b d : ℕ → ℝ) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) (2/3)) (bounds : ∀ n, |b n| + |d n| ≤ 1)
    (next : ∀ n, b (n+1) = b n * ((3 - b n ^ 2 - 3 * (a*d n)^2) / 2))
    (pos : 0 < b 0) (lim : Tendsto d atTop (𝓝 0)) :
    Tendsto b atTop (𝓝 1) := by
  have small (n : ℕ) : 3 * (a*d n)^2 ≤ 4/3 * d n^2 := by
    rw [mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right (show a^2 ≤ 4/9 by
      nlinarith [ha.1, ha.2]) (sq_nonneg (d n))]
  have bd (n : ℕ) : |b n| ≤ 1 ∧ |d n| ≤ 1 := by
    constructor <;> linarith [bounds n, abs_nonneg (d n), abs_nonneg (b n)]
  have positive (n : ℕ) : 0 < b n := by
    induction n with
    | zero => exact pos
    | succ n ih =>
      rw [next]
      apply mul_pos ih
      nlinarith [small n, (bd n).1, (bd n).2, sq_abs (b n), sq_abs (d n),
        abs_nonneg (b n), abs_nonneg (d n)]
  have cap (n : ℕ) : 0 ≤ 1 - b n := by linarith [(le_abs_self (b n)).trans (bd n).1]
  obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.abs.eventually
    (gt_mem_nhds (show |(0 : ℝ)| < 1/2 by norm_num)))
  have gain (n : ℕ) (hn : k ≤ n) :
      b n / 6 * (1 - b n) ≤ b (n+1) - b n := by
    have h : |d n| < 1/2 := hk n hn
    have off : d n ^ 2 ≤ (1 - b n) / 2 := by
      nlinarith [sq_abs (d n), abs_nonneg (d n), bounds n, le_abs_self (b n)]
    have mul : (1 - b n) / 6 ≤ ((3 - b n ^ 2 - 3 * (a*d n)^2) / 2) - 1 := by
      nlinarith [small n, positive n, cap n]
    rw [next]
    nlinarith only [mul_le_mul_of_nonneg_left mul (positive n).le]
  have inc (n : ℕ) : b k ≤ b (n + k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_add]
      linarith [gain (n+k) (by omega), mul_nonneg (div_nonneg (positive (n+k)).le
        (by norm_num : (0 : ℝ) ≤ 6)) (cap (n+k))]
  let f := fun n => 1 - b (n+k)
  have nn (n : ℕ) : 0 ≤ f n := cap _
  have tend : Tendsto f atTop (𝓝 0) := by
    refine decay f nn f nn (r := b k / 6) (div_pos (positive _) (by norm_num)) ?_
    intro n
    unfold f
    rw [Nat.succ_add]
    nlinarith [gain (n+k) (by omega), mul_le_mul_of_nonneg_right (inc n) (cap (n+k))]
  apply (tendsto_add_atTop_iff_nat k).mp
  simpa [f] using tend.const_sub 1

private theorem in_square {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (2/3))
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    reinforce (mix a x y) ∈ Set.Icc (0 : ℝ) 1 := by
  apply unit_invariant
  have convex (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ mix a s t :=
    add_nonneg (mul_nonneg ha.1 hs) (mul_nonneg (by linarith [ha.2])
      (div_nonneg (add_nonneg hs ht) (by norm_num)))
  have upper : 1 - mix a x y = mix a (1-x) (1-y) := by unfold mix; ring
  exact ⟨convex x y hx.1 hy.1, sub_nonneg.mp
    (upper.symm ▸ convex _ _ (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2))⟩

/-- At or above one third mixing, the initial mean decides the limit.
The exact tie converges to the midpoint, so no pole captures all starts. -/
theorem basins {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (2/3)) {p : ℝ × ℝ}
    (hx : p.1 ∈ Set.Icc (0 : ℝ) 1) (hy : p.2 ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => (update a)^[n] p) atTop
      (𝓝 (if p.1 + p.2 < 1 then (0,0) else
        if p.1 + p.2 = 1 then (1/2,1/2) else (1,1))) := by
  let z := fun n : ℕ => (update a)^[n] p
  let b := fun n => (z n).1 + (z n).2 - 1
  let d := fun n => (z n).1 - (z n).2
  have step (n : ℕ) : z (n+1) = update a (z n) := Function.iterate_succ_apply' _ _ _
  have ok (n : ℕ) : (z n).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (z n).2 ∈ Set.Icc (0 : ℝ) 1 := by
    induction n with
    | zero => exact ⟨hx,hy⟩
    | succ n ih =>
      rw [step]
      exact ⟨in_square ha ih.1 ih.2, in_square ha ih.2 ih.1⟩
  have bounds (n : ℕ) : |b n| + |d n| ≤ 1 := by
    obtain ⟨⟨h₁,h₂⟩, h₃, h₄⟩ := ok n
    unfold b d
    rcases le_total 0 ((z n).1 + (z n).2 - 1) with hb | hb <;>
      rcases le_total 0 ((z n).1 - (z n).2) with hd | hd <;>
      simp only [abs_of_nonneg, abs_of_nonpos, hb, hd] <;> linarith
  have db (n : ℕ) : b (n+1) = b n * ((3 - b n ^ 2 - 3 * (a*d n)^2) / 2) := by
    unfold b d
    rw [step]
    simp only [update, reinforce, mix]
    ring
  have dd (n : ℕ) : d (n+1) = d n * (a * (3/2 - 3/2 * b n ^ 2 - (a*d n)^2 / 2)) := by
    unfold d
    rw [step]
    exact contrast a (z n).1 (z n).2
  have flat := vanish_contrast b d ha bounds dd
  have both (v : ℝ) (lim : Tendsto b atTop (𝓝 v)) :
      Tendsto z atTop (𝓝 ((v + 1)/2, (v + 1)/2)) := by
    have eq : z = fun n => ((b n + 1 + d n)/2, (b n + 1 - d n)/2) := by
      funext n
      apply Prod.ext <;> simp only [b,d] <;> ring
    rw [eq]
    simpa using ((((lim.add_const 1).add flat).div_const 2).prodMk_nhds
      (((lim.add_const 1).sub flat).div_const 2))
  have start : b 0 = p.1 + p.2 - 1 := rfl
  split_ifs with low tie
  · have neg := amplify (fun n => -b n) d ha (by simpa using bounds)
      (by intro n; rw [db]; ring) (by linarith) flat
    have lim : Tendsto b atTop (𝓝 (-1)) := by simpa using neg.neg
    simpa [z] using both _ lim
  · have zero (n : ℕ) : b n = 0 := by
      induction n with
      | zero => linarith
      | succ n ih => rw [db, ih, zero_mul]
    have lim : Tendsto b atTop (𝓝 0) := by
      rw [show b = fun _ => 0 from funext zero]
      exact tendsto_const_nhds
    simpa [z] using both _ lim
  · have lim := amplify b d ha bounds db
      (by rw [start]; exact sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt low) (Ne.symm tie))) flat
    have h := both 1 lim
    norm_num [z] at h
    exact h

end Contact

section GeneralPolicies

open Nat.Partrec (Code)
open Nat.Partrec.Code

/-- Whether a bounded simulation has produced an answer yet. Every
finite step is computable by `Nat.Partrec.Code.primrec_evaln`. -/
def includesOther (c : Code) (t : ℕ) : Bool := (evaln t c 0).isSome

theorem bounded_read : Primrec fun p : ℕ × Code => includesOther p.2 p.1 :=
  Primrec.option_isSome.comp
    (primrec_evaln.comp (Primrec.id.pair (Primrec.const 0)))

def EventuallyInclusive (c : Code) : Prop :=
  ∃ n, ∀ t ≥ n, includesOther c t = true

theorem inclusive_iff (c : Code) : EventuallyInclusive c ↔ (eval c 0).Dom := by
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h n le_rfl)
    exact (evaln_sound hx).1
  · intro h
    obtain ⟨n, hn⟩ := evaln_complete.mp (Part.get_mem h)
    exact ⟨n, fun t ht => Option.isSome_iff_exists.mpr ⟨_, evaln_mono ht hn⟩⟩

theorem no_general_forecast : ¬ ComputablePred EventuallyInclusive := by
  rw [show EventuallyInclusive = (fun c => (eval c 0).Dom) from
    funext fun c => propext (inclusive_iff c)]
  exact ComputablePred.halting_problem 0

/-- Even the promise that the scope eventually stabilizes is insufficient. -/
theorem stabilizes (c : Code) : ∃ b, ∃ n, ∀ t ≥ n, includesOther c t = b := by
  by_cases h : EventuallyInclusive c
  · exact ⟨true, h⟩
  · refine ⟨false, 0, fun t _ => ?_⟩
    cases eq : includesOther c t with
    | false => rfl
    | true =>
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp eq
      exact (h ((inclusive_iff c).mpr (evaln_sound hx).1)).elim

end GeneralPolicies
end Mettapedia.CognitiveArchitecture.CareDynamics
