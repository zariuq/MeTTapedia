module

public import Mettapedia.CognitiveArchitecture.CareDynamics
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Individual departures and collective persistence

A positive opportunity to leave and a positive probability of *taking*
that opportunity are different assumptions. Only the latter enters these
results. Probabilities are conditional on not having left earlier. No
independence between different dates is necessary.

A second example has two groups. Each individual can switch either way,
but a majority can sustain itself because the rates depend on the current
population. This is a fixed-population mean field model with exogenous
parameters. It assigns no moral meaning to either group.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Mettapedia.CognitiveArchitecture.CarePersistence

open Filter Topology

/-- Probability of remaining continuously through the first n steps. -/
def stay (exit : ℕ → ℝ) (n : ℕ) := ∏ i ∈ Finset.range n, (1 - exit i)

/-- The floor need only hold along the uninterrupted history. -/
theorem geometric (exit : ℕ → ℝ) {q : ℝ} (floor : ∀ i, q ≤ exit i)
    (cap : ∀ i, exit i ≤ 1) (n : ℕ) :
    0 ≤ stay exit n ∧ stay exit n ≤ (1-q)^n := by
  constructor
  · exact Finset.prod_nonneg fun i _ => sub_nonneg.mpr (cap i)
  · calc
      stay exit n ≤ ∏ _i ∈ Finset.range n, (1-q) :=
        Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr (cap i))
          (fun i _ => sub_le_sub_left (floor i) _)
      _ = _ := by simp

theorem no_permanent_stay (exit : ℕ → ℝ) {q : ℝ} (positive : 0 < q)
    (floor : ∀ i, q ≤ exit i) (cap : ∀ i, exit i ≤ 1) :
    Tendsto (stay exit) atTop (𝓝 0) := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr ((floor 0).trans (cap 0))) (sub_lt_self (1 : ℝ) positive)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun n => (geometric exit floor cap n).1) (fun n => (geometric exit floor cap n).2)

/-- A positive chance every day may leave half the population in place
forever. The finite product telescopes. -/
theorem vanishing_chance :
    ∃ exit : ℕ → ℝ, (∀ t, 0 < exit t ∧ exit t < 1) ∧
      Tendsto (stay exit) atTop (𝓝 (1/2)) := by
  let e (t : ℕ) := 1 / ((t : ℝ) + 2)^2
  have f (n : ℕ) : stay e n = ((n : ℝ)+2) / (2*((n : ℝ)+1)) := by
    induction n with
    | zero => norm_num [stay]
    | succ n ih =>
      unfold stay at *
      rw [Finset.prod_range_succ, ih, Nat.cast_succ]
      simp only [e]
      field_simp
      ring
  refine ⟨e, fun t => ⟨by unfold e; positivity, ?_⟩, ?_⟩
  · unfold e
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  · have hl : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have eq : stay e = fun n : ℕ => (1 + ((n : ℝ)+1)⁻¹) / 2 := by
      funext n
      rw [f]
      field_simp
      ring
    rw [eq]
    simpa using (hl.const_add 1).div_const 2

/-! ## Re-entry by imitation

A fraction 2q resamples its affiliation by a fair coin. The remainder
switches if two independent population draws both belong to the other
group. These are probabilities, without any requirement to implement the
coin through forced reassignment. At q = 0 the aggregate dynamics recover
the reinforcement map in CareDynamics.
-/

def switch (q target : ℝ) := q + (1-2*q) * target^2

def next (q x : ℝ) := (1-x) * switch q x + x * (1-switch q (1-x))

theorem switch_bounds {q x : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1/2))
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    q ≤ switch q x ∧ switch q x ≤ 1-q := by
  have hn : 0 ≤ 1-2*q := by linarith [hq.2]
  have sq : x^2 ≤ 1 := by nlinarith [hx.1, hx.2]
  unfold switch
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hn (sq_nonneg _))
  · nlinarith only [mul_le_mul_of_nonneg_left sq hn]

theorem mixture (q x : ℝ) : next q x = q + (1-2*q) * CareDynamics.reinforce x := by
  unfold next switch CareDynamics.reinforce
  ring

def biasStep (q d : ℝ) := (1-2*q) * d * (3-d^2)/2

theorem centered (q x : ℝ) : 2*next q x - 1 = biasStep q (2*x-1) := by
  unfold biasStep next switch
  ring

theorem bias_mono {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1/2)) :
    MonotoneOn (biasStep q) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy le
  have diff : biasStep q y - biasStep q x =
      (1-2*q)*(y-x)*(3-(x^2+x*y+y^2))/2 := by unfold biasStep; ring
  apply sub_nonneg.mp
  rw [diff]
  have bound : 0 ≤ 3 - (x^2+x*y+y^2) := by
    nlinarith [hx.1, hx.2, hy.1, hy.2, mul_le_mul_of_nonneg_left le hx.1]
  exact div_nonneg (mul_nonneg (mul_nonneg (by linarith [hq.2]) (sub_nonneg.mpr le)) bound)
    (by norm_num)

/-- A fixed imbalance is possible exactly below a switching floor of
one sixth. The equality at the critical value belongs to the balanced
regime. -/
theorem nonzero_fixed_iff {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1/2)) :
    (∃ d ∈ Set.Ioc (0 : ℝ) 1, biasStep q d = d) ↔ q < 1/6 := by
  constructor
  · rintro ⟨d,hd,fix⟩
    have h : (1-2*q)*(3-d^2)/2 = 1 := by
      apply mul_left_cancel₀ hd.1.ne'
      rw [mul_one]
      calc
        _ = biasStep q d := by unfold biasStep; ring
        _ = d := fix
    have hp : 0 < 1-2*q := by
      apply lt_of_le_of_ne (by linarith [hq.2] : 0 ≤ 1-2*q)
      intro e
      rw [← e, zero_mul] at h
      norm_num at h
    linarith [mul_pos hp (sq_pos_of_pos hd.1)]
  · intro small
    have hp : 0 < 1-2*q := by linarith
    have hn : 0 < 1-6*q := by linarith
    let d := Real.sqrt ((1-6*q)/(1-2*q))
    have pos : 0 < d := Real.sqrt_pos.2 (div_pos hn hp)
    have identity : (1-2*q)*d^2 = 1-6*q := by
      rw [show d^2 = _ from Real.sq_sqrt (div_pos hn hp).le, mul_div_cancel₀ _ hp.ne']
    have smallD : d^2 ≤ 1 := by nlinarith [hq.1]
    refine ⟨d, ⟨pos, by nlinarith⟩, ?_⟩
    unfold biasStep
    nlinarith only [congrArg (fun t => d*t) identity]

private theorem maps {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1/2)) :
    Set.MapsTo (biasStep q) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
  intro d hd
  have lower := bias_mono hq (Set.left_mem_Icc.mpr zero_le_one) hd hd.1
  have upper := bias_mono hq hd (Set.right_mem_Icc.mpr zero_le_one) hd.2
  constructor
  · simpa [biasStep] using lower
  · exact upper.trans (by unfold biasStep; linarith [hq.1])

/-- An initial positive imbalance is amplified or damped monotonically.
Its limit is positive exactly below the threshold. In particular,
persistent *population* imbalance coexists with loss of all uninterrupted
*individual* membership for every positive floor below one sixth. -/
theorem long_run {q d : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1/2))
    (hd : d ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ b ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n => (biasStep q)^[n] d) atTop (𝓝 b) ∧
      biasStep q b = b ∧ (0 < b ↔ q < 1/6) := by
  let f := fun n => (biasStep q)^[n] d
  have step (n : ℕ) : f (n+1) = biasStep q (f n) := Function.iterate_succ_apply' _ _ _
  have ok (n : ℕ) : f n ∈ Set.Icc (0 : ℝ) 1 :=
    (maps hq).iterate n ⟨hd.1.le, hd.2⟩
  have le : Monotone f ∨ Antitone f := by
    rcases le_total (f 0) (f 1) with up|down
    · left
      apply monotone_nat_of_le_succ
      intro n
      induction n with
      | zero => exact up
      | succ n ih =>
        exact (step n).le.trans ((bias_mono hq (ok n) (ok (n+1)) ih).trans (step _).ge)
    · right
      apply antitone_nat_of_succ_le
      intro n
      induction n with
      | zero => exact down
      | succ n ih =>
        exact (step _).le.trans ((bias_mono hq (ok (n+1)) (ok n) ih).trans (step _).ge)
  have conv : ∃ b, Tendsto f atTop (𝓝 b) := by
    rcases le with inc | dec
    · exact ⟨_, tendsto_atTop_ciSup inc ⟨1, Set.forall_mem_range.mpr fun i => (ok i).2⟩⟩
    · exact ⟨_, tendsto_atTop_ciInf dec ⟨0, Set.forall_mem_range.mpr fun i => (ok i).1⟩⟩
  obtain ⟨b, lim⟩ := conv
  have hb := isClosed_Icc.mem_of_tendsto lim (Eventually.of_forall ok)
  have fix : biasStep q b = b := by
    have cont : Continuous (biasStep q) := by unfold biasStep; fun_prop
    have later := (tendsto_add_atTop_iff_nat 1).mpr lim
    simp_rw [step] at later
    exact tendsto_nhds_unique ((cont.tendsto b).comp lim) later
  refine ⟨b, hb, lim, fix, fun pos => (nonzero_fixed_iff hq).mp ⟨b, ⟨pos, hb.2⟩, fix⟩, ?_⟩
  intro small
  obtain ⟨u, hu, eq⟩ := (nonzero_fixed_iff hq).mpr small
  have hu' : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le,hu.2⟩
  have bound : ∀ n, min d u ≤ f n := by
    intro n
    induction n with
    | zero => exact min_le_left _ _
    | succ n ih =>
      rw [step]
      have h : min d u ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_min hd.1.le hu.1.le, (min_le_left d u).trans hd.2⟩
      apply le_trans _ (bias_mono hq h (ok n) ih)
      have k : (1-2*q)*(3-u^2)/2 = 1 := by
        apply mul_left_cancel₀ hu.1.ne'
        rw [mul_one]
        calc
          _ = biasStep q u := by unfold biasStep; ring
          _ = u := eq
      have hh : (min d u)^2 ≤ u^2 := pow_le_pow_left₀ h.1 (min_le_right _ _) 2
      have t : 1 ≤ (1-2*q)*(3-(min d u)^2)/2 := by
        linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 1-2*q by linarith [hq.2])]
      unfold biasStep
      linarith only [mul_le_mul_of_nonneg_left t h.1]
  exact lt_of_lt_of_le (lt_min hd.1 hu.1)
    (le_of_tendsto_of_tendsto tendsto_const_nhds lim (Eventually.of_forall bound))

/-- Persistent collective preference can coexist with complete turnover
of the continuously affiliated cohort. Membership at a later date may
again include former members. -/
theorem turnover_and_majority {q x : ℝ} (positive : 0 < q) (small : q < 1/6)
    (hx : x ∈ Set.Ioc (1/2 : ℝ) 1) :
    let population := fun n => (next q)^[n] x
    ∃ b > (1/2 : ℝ), Tendsto population atTop (𝓝 b) ∧
      Tendsto (stay fun n => switch q (1-population n)) atTop (𝓝 0) := by
  intro population
  have hq : q ∈ Set.Icc (0 : ℝ) (1/2) := ⟨positive.le, by linarith⟩
  have hd : 2*x-1 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let d := fun n => (biasStep q)^[n] (2*x-1)
  have link (n : ℕ) : 2*population n-1 = d n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change 2 * (next q)^[n+1] x - 1 = (biasStep q)^[n+1] (2*x-1)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', centered]
      exact congrArg (biasStep q) ih
  have cap (n : ℕ) : 1-population n ∈ Set.Icc (0 : ℝ) 1 := by
    have range : d n ∈ Set.Icc (0 : ℝ) 1 := (maps hq).iterate n ⟨hd.1.le, hd.2⟩
    constructor <;> linarith [range.1, range.2, link n]
  obtain ⟨b, _, lim, _, pos⟩ := long_run hq hd
  refine ⟨(b+1)/2, by linarith [pos.mpr small], ?_, ?_⟩
  · have eq : population = fun n => (d n+1)/2 :=
      funext fun n => by linarith [link n]
    rw [eq]
    exact (lim.add_const 1).div_const 2
  · exact no_permanent_stay _ positive (fun i => (switch_bounds hq (cap i)).1)
      (fun i => (switch_bounds hq (cap i)).2.trans (sub_le_self _ positive.le))

end Mettapedia.CognitiveArchitecture.CarePersistence
end
