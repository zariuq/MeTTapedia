module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

/-!
# Goal attention that cannot see the work

A goal kernel keeps a short-term importance (STI) for every goal. At each pass it
multiplies every goal's STI by a decay factor `d` and then, when the total is over a
budget, multiplies them all by one common factor. Nothing in that rule depends on which
goal was worked on: a goal's STI goes up only when the agent rewrites it by hand.

The first part proves that such a rule is useless as an account of current work,
whatever its decay factor and budget:

* `blind_run_work_independent`: the STI of every goal after any number of passes is the
  same whatever goals were worked on in between;
* `blind_run_order`: a goal that starts below another stays below it forever, however
  much it is worked on and however long the other is ignored;
* `blind_run_tendsto_zero`, `blind_worked_goal_falls_below`: a goal worked on at every
  pass still decays to zero, so it falls below any threshold, a cull threshold included.

`godelclawStep` is that rule as godelclaw's goal kernel ran it (decay by `19/20`, then
scaling down to a budget), and the `godelclaw_*` theorems apply the first part to it.

The second part is the repair the kernel now runs. The agent chooses a focused goal; a
pass with evidence of work on it (`some w`) raises it by `σ`, capped at `1` and at the
budget, and shrinks the other goals to what the budget has left, while a pass without
such evidence (`none`) only decays and scales. Then

* `reserve_none`: without evidence of work nothing is raised;
* `reserve_floor`: after a pass with work, the focused goal has STI at least
  `min B (min 1 σ)`, above the cull threshold when that is;
* `reserve_idle`: a goal not worked on still decays;
* `reserve_budget`: a pass with work never takes the total over the budget;
* `reserve_run_overtakes`: a goal worked on at every pass eventually ranks above every
  goal that is never worked on;
* `reserve_informative`: work leaves different attention than no work.

`godelclawFocusStep` is the repaired rule with godelclaw's constants (decay `19/20`,
stimulus `1/5`, its budget scaling).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.GoalAttention

open Filter Topology

variable {ι : Type*}

/-- STI after `n` passes, starting from `s`, when what pass `k` learns about the work is
`w k` and `step` turns it and the current STI into the next. -/
def run {α : Type*} (step : α → (ι → ℝ) → ι → ℝ) (w : ℕ → α) : ℕ → (ι → ℝ) → ι → ℝ
  | 0, s => s
  | n + 1, s => step (w n) (run step w n s)

@[simp] theorem run_zero {α : Type*} (step : α → (ι → ℝ) → ι → ℝ) (w : ℕ → α) (s : ι → ℝ) :
    run step w 0 s = s := rfl

@[simp] theorem run_succ {α : Type*} (step : α → (ι → ℝ) → ι → ℝ) (w : ℕ → α) (n : ℕ)
    (s : ι → ℝ) : run step w (n + 1) s = step (w n) (run step w n s) := rfl

/-- Decay every goal by `d`, then multiply all of them by `κ` of the decayed values (the
budget scaling). -/
def decayScale (d : ℝ) (κ : (ι → ℝ) → ℝ) (s : ι → ℝ) (g : ι) : ℝ :=
  κ (fun x => d * s x) * (d * s g)

theorem decayScale_nonneg (d : ℝ) (κ : (ι → ℝ) → ℝ) (hd : 0 ≤ d) (hκ0 : ∀ s, 0 ≤ κ s)
    (s : ι → ℝ) (g : ι) (hs : 0 ≤ s g) : 0 ≤ decayScale d κ s g :=
  mul_nonneg (hκ0 _) (mul_nonneg hd hs)

theorem decayScale_le (d : ℝ) (κ : (ι → ℝ) → ℝ) (hd : 0 ≤ d) (hκ1 : ∀ s, κ s ≤ 1)
    (s : ι → ℝ) (g : ι) (hs : 0 ≤ s g) : decayScale d κ s g ≤ d * s g := by
  have hds : 0 ≤ d * s g := mul_nonneg hd hs
  calc κ (fun x => d * s x) * (d * s g) ≤ 1 * (d * s g) := mul_le_mul_of_nonneg_right (hκ1 _) hds
    _ = d * s g := one_mul _

/-! ## The rule that ignores the work -/

/-- The kernel told which goal was worked on, ignoring it. -/
def blindStep (d : ℝ) (κ : (ι → ℝ) → ℝ) : ι → (ι → ℝ) → ι → ℝ :=
  fun _ s => decayScale d κ s

/-- Whatever was worked on, attention evolves the same way. -/
theorem blind_run_work_independent (d : ℝ) (κ : (ι → ℝ) → ℝ) (w w' : ℕ → ι) (n : ℕ)
    (s : ι → ℝ) : run (blindStep d κ) w n s = run (blindStep d κ) w' n s := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run_succ, ih]; rfl

/-- A goal below another stays below it, for every pattern of work. In particular a goal
worked on at every pass never overtakes one that is never worked on. -/
theorem blind_run_order (d : ℝ) (κ : (ι → ℝ) → ℝ) (hd : 0 < d) (hκ : ∀ s, 0 < κ s)
    (w : ℕ → ι) (s : ι → ℝ) {g h : ι} (hgh : s g < s h) (n : ℕ) :
    run (blindStep d κ) w n s g < run (blindStep d κ) w n s h := by
  induction n with
  | zero => simpa using hgh
  | succ n ih =>
    simp only [run_succ, blindStep, decayScale]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ih hd) (hκ _)

theorem blind_run_bounds (d : ℝ) (κ : (ι → ℝ) → ℝ) (hd : 0 ≤ d) (hκ0 : ∀ s, 0 ≤ κ s)
    (hκ1 : ∀ s, κ s ≤ 1) (w : ℕ → ι) (s : ι → ℝ) (g : ι) (hs : 0 ≤ s g) (n : ℕ) :
    0 ≤ run (blindStep d κ) w n s g ∧ run (blindStep d κ) w n s g ≤ d ^ n * s g := by
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    simp only [run_succ, blindStep]
    refine ⟨decayScale_nonneg d κ hd hκ0 _ g h0, ?_⟩
    calc decayScale d κ (run (blindStep d κ) w n s) g
        ≤ d * run (blindStep d κ) w n s g := decayScale_le d κ hd hκ1 _ g h0
      _ ≤ d * (d ^ n * s g) := mul_le_mul_of_nonneg_left h1 hd
      _ = d ^ (n + 1) * s g := by ring

/-- Every goal decays to zero, including one worked on at every pass. -/
theorem blind_run_tendsto_zero (d : ℝ) (κ : (ι → ℝ) → ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hκ0 : ∀ s, 0 ≤ κ s) (hκ1 : ∀ s, κ s ≤ 1) (w : ℕ → ι) (s : ι → ℝ) (g : ι)
    (hs : 0 ≤ s g) :
    Tendsto (fun n => run (blindStep d κ) w n s g) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => d ^ n * s g) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const (s g)
  exact squeeze_zero (fun n => (blind_run_bounds d κ hd0 hκ0 hκ1 w s g hs n).1)
    (fun n => (blind_run_bounds d κ hd0 hκ0 hκ1 w s g hs n).2) hpow

/-- A goal worked on at every pass falls below any positive threshold and stays there. -/
theorem blind_worked_goal_falls_below (d : ℝ) (κ : (ι → ℝ) → ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hκ0 : ∀ s, 0 ≤ κ s) (hκ1 : ∀ s, κ s ≤ 1) (s : ι → ℝ) (g : ι) (hs : 0 ≤ s g)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ N, ∀ n ≥ N, run (blindStep d κ) (fun _ => g) n s g < θ :=
  eventually_atTop.1 <|
    (blind_run_tendsto_zero d κ hd0 hd1 hκ0 hκ1 (fun _ => g) s g hs).eventually
      (gt_mem_nhds hθ)

/-! ## The rule godelclaw's goal kernel ran -/

/-- Scaling to a budget `B`: when the total STI is over a positive budget, every goal is
multiplied by `B / total`; otherwise nothing changes. -/
noncomputable def budgetFactor [Fintype ι] (B : ℝ) (s : ι → ℝ) : ℝ :=
  if 0 < B ∧ B < ∑ x, s x then B / ∑ x, s x else 1

theorem budgetFactor_pos [Fintype ι] (B : ℝ) (s : ι → ℝ) : 0 < budgetFactor B s := by
  unfold budgetFactor
  split_ifs with h
  · exact div_pos h.1 (h.1.trans h.2)
  · exact one_pos

theorem budgetFactor_le_one [Fintype ι] (B : ℝ) (s : ι → ℝ) : budgetFactor B s ≤ 1 := by
  unfold budgetFactor
  split_ifs with h
  · rw [div_le_one (h.1.trans h.2)]
    exact h.2.le
  · exact le_rfl

/-- The goal kernel's rule at each pass: decay by `19/20`, then scale to the budget. -/
noncomputable def godelclawStep [Fintype ι] (B : ℝ) : ι → (ι → ℝ) → ι → ℝ :=
  blindStep (19 / 20) (budgetFactor B)

theorem godelclaw_work_independent [Fintype ι] (B : ℝ) (w w' : ℕ → ι) (n : ℕ)
    (s : ι → ℝ) : run (godelclawStep B) w n s = run (godelclawStep B) w' n s :=
  blind_run_work_independent _ _ w w' n s

theorem godelclaw_order [Fintype ι] (B : ℝ) (w : ℕ → ι) (s : ι → ℝ) {g h : ι}
    (hgh : s g < s h) (n : ℕ) : run (godelclawStep B) w n s g < run (godelclawStep B) w n s h :=
  blind_run_order _ _ (by norm_num) (budgetFactor_pos B) w s hgh n

/-- Under that rule, a goal worked on at every pass falls below the cull threshold `1/20`
and stays there. -/
theorem godelclaw_worked_goal_falls_below_cull [Fintype ι] (B : ℝ) (s : ι → ℝ) (g : ι)
    (hs : 0 ≤ s g) : ∃ N, ∀ n ≥ N, run (godelclawStep B) (fun _ => g) n s g < 1 / 20 :=
  blind_worked_goal_falls_below _ _ (by norm_num) (by norm_num)
    (fun s => (budgetFactor_pos B s).le) (budgetFactor_le_one B) s g hs (by norm_num)

/-! ## The repaired rule: work feeds the goal it serves, inside the budget -/

variable [DecidableEq ι] [Fintype ι]

/-- Total STI of the goals other than `w`. -/
def others (x : ι → ℝ) (w : ι) : ℝ := ∑ g ∈ Finset.univ.erase w, x g

/-- The focused goal's STI after a pass with work on it: raised by `σ`, capped at `1` and
at the budget `B`. -/
noncomputable def peak (d σ B : ℝ) (κ : (ι → ℝ) → ℝ) (s : ι → ℝ) (w : ι) : ℝ :=
  min B (min 1 (decayScale d κ s w + σ))

/-- The factor that leaves the other goals what the budget has left. -/
noncomputable def share (d σ B : ℝ) (κ : (ι → ℝ) → ℝ) (s : ι → ℝ) (w : ι) : ℝ :=
  if 0 < others (decayScale d κ s) w ∧ B < peak d σ B κ s w + others (decayScale d κ s) w then
    (B - peak d σ B κ s w) / others (decayScale d κ s) w
  else 1

/-- A pass of the repaired kernel. Without evidence of work (`none`) it only decays and
scales. After work on the focused goal `w` (`some w`) it gives `w` its `peak` and scales
the other goals by `share`. -/
noncomputable def reserveStep (d σ B : ℝ) (κ : (ι → ℝ) → ℝ) :
    Option ι → (ι → ℝ) → ι → ℝ
  | none, s => decayScale d κ s
  | some w, s => fun g => if g = w then peak d σ B κ s w else share d σ B κ s w * decayScale d κ s g

/-- Without evidence of work nothing is raised: the pass only decays and scales. -/
theorem reserve_none (d σ B : ℝ) (κ : (ι → ℝ) → ℝ) (s : ι → ℝ) :
    reserveStep d σ B κ none s = decayScale d κ s := rfl

theorem share_bounds (d σ B : ℝ) (κ : (ι → ℝ) → ℝ) (s : ι → ℝ) (w : ι) :
    0 ≤ share d σ B κ s w ∧ share d σ B κ s w ≤ 1 := by
  have hm : peak d σ B κ s w ≤ B := min_le_left _ _
  unfold share
  split_ifs with h
  · obtain ⟨ho, hB⟩ := h
    refine ⟨div_nonneg (by linarith) ho.le, ?_⟩
    rw [div_le_one ho]
    linarith
  · exact ⟨zero_le_one, le_rfl⟩

/-- After a pass with work on it, the focused goal has STI at least `min B (min 1 σ)`. -/
theorem reserve_floor (d σ B : ℝ) (κ : (ι → ℝ) → ℝ) (hd : 0 ≤ d) (hκ0 : ∀ s, 0 ≤ κ s)
    (s : ι → ℝ) (w : ι) (hs : 0 ≤ s w) :
    min B (min 1 σ) ≤ reserveStep d σ B κ (some w) s w := by
  have hx := decayScale_nonneg d κ hd hκ0 s w hs
  simp only [reserveStep, peak]
  exact min_le_min_left B (min_le_min_left 1 (by linarith))

/-- A goal not worked on still decays. -/
theorem reserve_idle (d σ B : ℝ) (κ : (ι → ℝ) → ℝ) (hd : 0 ≤ d) (hκ0 : ∀ s, 0 ≤ κ s)
    (hκ1 : ∀ s, κ s ≤ 1) (s : ι → ℝ) {g w : ι} (hg : g ≠ w) (hs : 0 ≤ s g) :
    0 ≤ reserveStep d σ B κ (some w) s g ∧ reserveStep d σ B κ (some w) s g ≤ d * s g := by
  obtain ⟨c0, c1⟩ := share_bounds d σ B κ s w
  have hx0 := decayScale_nonneg d κ hd hκ0 s g hs
  have hx1 := decayScale_le d κ hd hκ1 s g hs
  simp only [reserveStep, hg]
  refine ⟨mul_nonneg c0 hx0, ?_⟩
  calc share d σ B κ s w * decayScale d κ s g ≤ 1 * decayScale d κ s g :=
        mul_le_mul_of_nonneg_right c1 hx0
    _ = decayScale d κ s g := one_mul _
    _ ≤ d * s g := hx1

/-- A pass with work never takes the total over the budget. -/
theorem reserve_budget (d σ B : ℝ) (κ : (ι → ℝ) → ℝ) (hd : 0 ≤ d) (hκ0 : ∀ s, 0 ≤ κ s)
    (s : ι → ℝ) (hs : ∀ g, 0 ≤ s g) (w : ι) :
    ∑ g, reserveStep d σ B κ (some w) s g ≤ B := by
  have hx : ∀ g, 0 ≤ decayScale d κ s g := fun g => decayScale_nonneg d κ hd hκ0 s g (hs g)
  have ho : 0 ≤ others (decayScale d κ s) w := Finset.sum_nonneg (fun g _ => hx g)
  have hm : peak d σ B κ s w ≤ B := min_le_left _ _
  have hsplit : ∑ g, reserveStep d σ B κ (some w) s g =
      peak d σ B κ s w + share d σ B κ s w * others (decayScale d κ s) w := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w)]
    simp only [reserveStep, others, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun g hg => ?_)
    simp [Finset.ne_of_mem_erase hg]
  rw [hsplit]
  unfold share
  split_ifs with h
  · rw [div_mul_cancel₀ _ h.1.ne']
    linarith
  · by_cases hpos : 0 < others (decayScale d κ s) w
    · have hle : peak d σ B κ s w + others (decayScale d κ s) w ≤ B :=
        not_lt.1 (fun hlt => h ⟨hpos, hlt⟩)
      linarith
    · have h0 : others (decayScale d κ s) w = 0 := le_antisymm (not_lt.1 hpos) ho
      rw [h0]
      linarith

/-- A goal worked on at every pass eventually ranks above every goal never worked on. -/
theorem reserve_run_overtakes (d σ B : ℝ) (κ : (ι → ℝ) → ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hσ : 0 < σ) (hB : 0 < B) (hκ0 : ∀ s, 0 ≤ κ s) (hκ1 : ∀ s, κ s ≤ 1) (s : ι → ℝ)
    (hs0 : ∀ x, 0 ≤ s x) (hs1 : ∀ x, s x ≤ 1) {g h : ι} (hhg : h ≠ g) :
    ∃ N, ∀ n ≥ N, run (reserveStep d σ B κ) (fun _ => some g) n s h <
      run (reserveStep d σ B κ) (fun _ => some g) n s g := by
  set m := min B (min 1 σ) with hm
  have hm0 : 0 < m := lt_min hB (lt_min one_pos hσ)
  have hg0 : ∀ n, 0 ≤ run (reserveStep d σ B κ) (fun _ => some g) n s g := by
    intro n
    induction n with
    | zero => exact hs0 g
    | succ n ih => exact hm0.le.trans (reserve_floor d σ B κ hd0 hκ0 _ g ih)
  have hgm : ∀ n, m ≤ run (reserveStep d σ B κ) (fun _ => some g) (n + 1) s g := fun n =>
    reserve_floor d σ B κ hd0 hκ0 _ g (hg0 n)
  have hh : ∀ n, 0 ≤ run (reserveStep d σ B κ) (fun _ => some g) n s h ∧
      run (reserveStep d σ B κ) (fun _ => some g) n s h ≤ d ^ n * s h := by
    intro n
    induction n with
    | zero => simpa using hs0 h
    | succ n ih =>
      obtain ⟨i0, i1⟩ := ih
      obtain ⟨j0, j1⟩ := reserve_idle d σ B κ hd0 hκ0 hκ1
        (run (reserveStep d σ B κ) (fun _ => some g) n s) hhg i0
      refine ⟨j0, j1.trans ?_⟩
      calc d * run (reserveStep d σ B κ) (fun _ => some g) n s h ≤ d * (d ^ n * s h) :=
            mul_le_mul_of_nonneg_left i1 hd0
        _ = d ^ (n + 1) * s h := by ring
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 <|
    (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).eventually (gt_mem_nhds hm0)
  refine ⟨max N0 1, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hpow : d ^ (k + 1) < m := hN0 _ (le_trans (le_max_left _ _) hn)
  calc run (reserveStep d σ B κ) (fun _ => some g) (k + 1) s h ≤ d ^ (k + 1) * s h := (hh _).2
    _ ≤ d ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left (hs1 h) (pow_nonneg hd0 _)
    _ = d ^ (k + 1) := mul_one _
    _ < m := hpow
    _ ≤ run (reserveStep d σ B κ) (fun _ => some g) (k + 1) s g := hgm k

/-- Work leaves different attention than no work: from no attention at all, a pass with
work on `g` gives `g` a positive STI, while a pass without it leaves `g` at zero. -/
theorem reserve_informative (d σ B : ℝ) (κ : (ι → ℝ) → ℝ) (hσ : 0 < σ) (hB : 0 < B) (g : ι) :
    run (reserveStep d σ B κ) (fun _ => some g) 1 0 g ≠
      run (reserveStep d σ B κ) (fun _ => none) 1 0 g := by
  have hm0 : 0 < min B (min 1 σ) := lt_min hB (lt_min one_pos hσ)
  simp only [run_succ, run_zero, reserveStep, peak, decayScale, Pi.zero_apply, mul_zero,
    zero_add]
  exact hm0.ne'

/-- The repaired rule with godelclaw's constants: decay `19/20`, stimulus `1/5`, and its
budget scaling. -/
noncomputable def godelclawFocusStep (B : ℝ) : Option ι → (ι → ℝ) → ι → ℝ :=
  reserveStep (19 / 20) (1 / 5) B (budgetFactor B)

theorem godelclaw_focus_budget (B : ℝ) (s : ι → ℝ) (hs : ∀ g, 0 ≤ s g) (w : ι) :
    ∑ g, godelclawFocusStep B (some w) s g ≤ B :=
  reserve_budget _ _ _ _ (by norm_num) (fun s => (budgetFactor_pos B s).le) s hs w

theorem godelclaw_focus_overtakes (B : ℝ) (hB : 0 < B) (s : ι → ℝ) (hs0 : ∀ x, 0 ≤ s x)
    (hs1 : ∀ x, s x ≤ 1) {g h : ι} (hhg : h ≠ g) :
    ∃ N, ∀ n ≥ N, run (godelclawFocusStep B) (fun _ => some g) n s h <
      run (godelclawFocusStep B) (fun _ => some g) n s g :=
  reserve_run_overtakes _ _ _ _ (by norm_num) (by norm_num) (by norm_num) hB
    (fun s => (budgetFactor_pos B s).le) (budgetFactor_le_one B) s hs0 hs1 hhg

end Mettapedia.CognitiveArchitecture.GoalAttention
