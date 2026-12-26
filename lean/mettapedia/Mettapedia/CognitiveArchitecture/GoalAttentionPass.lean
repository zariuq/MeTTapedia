module

public import Mettapedia.CognitiveArchitecture.GoalAttention
public import Mettapedia.CognitiveArchitecture.GoalAttentionSpreading

/-!
# A goal kernel fed by attention spreading

`GoalAttention` proves that a goal kernel which only decays and rescales cannot see the work,
and repairs it for one goal: after work on the focused goal, a pass raises that goal inside the
budget. `GoalAttentionSpreading` models attention spreading over memories and goals as a random
walk with restart. This file joins the two: at every pass each goal takes a stimulus from
spreading, so the work feeds every goal it is linked to, not only the focus.

A pass is told the focus worked on, if any (`some w` or `none`), a stimulus `τ ≥ 0` for every
goal, and the current STI `s`. Every goal decays by `d`, takes its stimulus and is capped at
`1`, giving `min 1 (d * s g + τ g)`; then all goals are multiplied by one factor `κ` of these
values (`feedScale`). After work on the focus `w`, `w` gets `min B (min 1 (x w + σ))` from the
scaled values `x`, and the other goals are multiplied by the share that fits the budget `B`
(`focusStep`, the focus branch of `reserveStep` on any vector). The focus's own stimulus is set
to zero, since it takes its raise from the focus branch (`passStep`). godelclaw's goal kernel
runs this with decay `19/20`, focus stimulus `1/5` and scaling down to the budget
(`godelclawPassStep`). Its stimulus is `1/5` times each goal's activation after two rounds of
spreading from the memories used since the last pass, plus the focus if it was worked on.

* Compatibility. Without stimulus a pass is `reserveStep`'s pass (`passStep_eq_reserveStep`),
  and a run is its run (`passRun_eq_run_reserveStep`). For godelclaw that is
  `godelclawFocusStep` (`godelclawPassStep_zero`, `godelclawPassRun_zero`), and without work on
  a focus the old `godelclawStep` (`godelclawPassStep_none_zero`). The stimulus changes nothing
  while no work reaches a goal.
* Budget. Every pass keeps every value in `[0, 1]` (`passStep_bounds`, `passRun_bounds`) and,
  for `B > 0`, the total at most `B` (`passStep_sum_le`, `passRun_sum_le`,
  `godelclaw_run_budget`), with or without a focus.
* Isolation decays. A goal that is never the focus and never stimulated loses at least the
  factor `d` at every pass, because scaling and sharing only shrink: after `n` passes it holds
  at most `d ^ n` times its start (`passRun_isolated`), so it fades to zero
  (`passRun_isolated_tendsto_zero`).
* Fed goals keep a floor. A pass leaves every goal other than the focus at least
  `min 1 (B / card ι)` times its capped stimulus `min 1 (τ g)` when no focus was worked on
  (`passStep_none_floor`) and, for `B ≥ 1`, at least `min 1 ((B - 1) / (card ι - 1))` times it
  in every case (`passStep_some_floor`, `passStep_floor`). The share left by the focus is
  computed on scaled values, so it undoes the budget scaling instead of compounding it. A goal
  that is never the focus and is stimulated by at least `τ₀` at every pass therefore never
  falls below these factors times `min 1 τ₀` (`passRun_floor_none`, `passRun_floor`). The floor
  is positive for `B > 1`, at least two goals and `τ₀ > 0` (`floor_pos`). Under the rule that
  ignores the work, every goal decays to zero, even one worked on at every pass
  (`GoalAttention.blind_run_tendsto_zero`).
* Own stimulus helps. For `B > 0`, raising a goal's own stimulus and nothing else never lowers
  its value after the pass, with or without a focus (`passStep_mono_self`). Raising the other
  goals' stimulus can lower it, through the budget.
* Composition with spreading. The stimulus is `σ` times each goal's activation after two
  rounds of spreading started at the seeds (`spreadStimulus`). A goal that is not a seed and
  that no seed reaches along positive links gets none (`spreadStimulus_eq_zero`). A goal within
  two positive links of a seed gets a positive one when the restart probability is below one
  (`spreadStimulus_pos`, `spreadStimulus_ge_path`). Under godelclaw's pass, then, a goal the
  work never reaches fades (`godelclaw_unreached_fades`), a pass in which the work reaches a
  goal leaves it positive (`godelclaw_reached_pos`), and a goal the work keeps reaching along
  the same links keeps a positive floor (`godelclaw_reached_floor`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.GoalAttentionPass

open Filter Topology
open Mettapedia.CognitiveArchitecture.GoalAttention
open Mettapedia.CognitiveArchitecture.GoalAttentionSpreading

variable {ι : Type*}

/-! ## Decay, feed and scale -/

/-- A goal's value after decay by `d` and feeding by its stimulus `τ`, capped at `1`. -/
noncomputable def fed (d : ℝ) (τ s : ι → ℝ) (g : ι) : ℝ := min 1 (d * s g + τ g)

/-- Decay every goal by `d`, feed it its stimulus `τ` and cap it at `1`, then multiply all of
them by `κ` of the fed values (the budget scaling). -/
noncomputable def feedScale (d : ℝ) (κ : (ι → ℝ) → ℝ) (τ s : ι → ℝ) (g : ι) : ℝ :=
  κ (fun x => min 1 (d * s x + τ x)) * min 1 (d * s g + τ g)

theorem feedScale_eq (d : ℝ) (κ : (ι → ℝ) → ℝ) (τ s : ι → ℝ) (g : ι) :
    feedScale d κ τ s g = κ (fed d τ s) * fed d τ s g := rfl

theorem fed_le_one (d : ℝ) (τ s : ι → ℝ) (g : ι) : fed d τ s g ≤ 1 := min_le_left _ _

theorem fed_nonneg {d : ℝ} {τ s : ι → ℝ} {g : ι} (hd : 0 ≤ d) (hτ : 0 ≤ τ g) (hs : 0 ≤ s g) :
    0 ≤ fed d τ s g :=
  le_min zero_le_one (add_nonneg (mul_nonneg hd hs) hτ)

/-- The fed value is at least the capped stimulus. -/
theorem min_one_le_fed {d : ℝ} {τ s : ι → ℝ} {g : ι} (hd : 0 ≤ d) (hs : 0 ≤ s g) :
    min 1 (τ g) ≤ fed d τ s g :=
  min_le_min_left 1 (le_add_of_nonneg_left (mul_nonneg hd hs))

theorem feedScale_nonneg {d : ℝ} {κ : (ι → ℝ) → ℝ} {τ s : ι → ℝ} {g : ι} (hd : 0 ≤ d)
    (hκ0 : ∀ f, 0 ≤ κ f) (hτ : 0 ≤ τ g) (hs : 0 ≤ s g) : 0 ≤ feedScale d κ τ s g :=
  mul_nonneg (hκ0 _) (fed_nonneg hd hτ hs)

theorem feedScale_le_fed {d : ℝ} {κ : (ι → ℝ) → ℝ} {τ s : ι → ℝ} {g : ι} (hd : 0 ≤ d)
    (hκ1 : ∀ f, κ f ≤ 1) (hτ : 0 ≤ τ g) (hs : 0 ≤ s g) : feedScale d κ τ s g ≤ fed d τ s g := by
  rw [feedScale_eq]
  exact mul_le_of_le_one_left (fed_nonneg hd hτ hs) (hκ1 _)

private theorem unit_mul_le_one {c a : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : a ≤ 1) :
    c * a ≤ 1 := by
  nlinarith [mul_nonneg hc0 (sub_nonneg.2 ha)]

/-- Without stimulus, decay, feed and scale is decay and scale: for STI at most `1` the cap
never acts. -/
theorem feedScale_zero {d : ℝ} (κ : (ι → ℝ) → ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {s : ι → ℝ}
    (hs : ∀ x, s x ≤ 1) : feedScale d κ 0 s = decayScale d κ s := by
  have h : ∀ x, min 1 (d * s x) = d * s x := fun x =>
    min_eq_right (unit_mul_le_one hd0 hd1 (hs x))
  funext g
  simp only [feedScale, decayScale, Pi.zero_apply, add_zero, h]

/-! ## Floor factors -/

/-- The floor factor with a focus is at most the one without: for `B ≥ 1` and any number `n`
of goals, `min 1 ((B - 1) / (n - 1)) ≤ min 1 (B / n)`. -/
theorem focus_floor_le {B : ℝ} (hB : 1 ≤ B) (n : ℕ) :
    min 1 ((B - 1) / ((n : ℝ) - 1)) ≤ min 1 (B / n) := by
  rcases le_or_gt n 1 with hn | hn
  · have hn' : (n : ℝ) - 1 ≤ 0 := by
      have : (n : ℝ) ≤ 1 := by exact_mod_cast hn
      linarith
    calc min 1 ((B - 1) / ((n : ℝ) - 1)) ≤ (B - 1) / ((n : ℝ) - 1) := min_le_right _ _
      _ ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith) hn'
      _ ≤ min 1 (B / n) := le_min zero_le_one (div_nonneg (by linarith) (Nat.cast_nonneg n))
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rcases le_or_gt B n with hBn | hBn
    · refine min_le_min_left 1 ?_
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · have h1 : 1 ≤ B / n := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      rw [min_eq_left h1]
      exact min_le_left _ _

/-- The floor is positive for `B > 1`, at least two goals and a positive stimulus. -/
theorem floor_pos {B τ₀ : ℝ} (hB : 1 < B) {n : ℕ} (hn : 2 ≤ n) (hτ₀ : 0 < τ₀) :
    0 < min 1 ((B - 1) / ((n : ℝ) - 1)) * min 1 τ₀ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (lt_min one_pos (div_pos (by linarith) (by linarith))) (lt_min one_pos hτ₀)

section Kernel

variable [Fintype ι]

/-- Scaling to a positive budget leaves a total of at most `B`. -/
theorem budgetFactor_mul_sum_le {B : ℝ} (hB : 0 < B) (f : ι → ℝ) :
    budgetFactor B f * ∑ x, f x ≤ B := by
  unfold budgetFactor
  split_ifs with h
  · rw [div_mul_cancel₀ _ (hB.trans h.2).ne']
  · rw [one_mul]
    exact not_lt.1 fun hlt => h ⟨hB, hlt⟩

/-- Scaling values at most `1` to the budget multiplies them by at least `min 1 (B / card ι)`. -/
theorem budgetFactor_ge (B : ℝ) {f : ι → ℝ} (hf : ∀ x, f x ≤ 1) :
    min 1 (B / Fintype.card ι) ≤ budgetFactor B f := by
  unfold budgetFactor
  split_ifs with h
  · obtain ⟨hB, hlt⟩ := h
    have hsum : ∑ x, f x ≤ Fintype.card ι :=
      (Finset.sum_le_sum fun x _ => hf x).trans_eq (by simp)
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_left hB.le (hB.trans hlt) hsum)
  · exact min_le_left _ _

/-- Decay, feed and scaling to a positive budget leave a total of at most `B`. -/
theorem sum_feedScale_le {B : ℝ} (hB : 0 < B) (d : ℝ) (τ s : ι → ℝ) :
    ∑ g, feedScale d (budgetFactor B) τ s g ≤ B := by
  simp only [feedScale_eq]
  rw [← Finset.mul_sum]
  exact budgetFactor_mul_sum_le hB _

variable [DecidableEq ι]

/-! ## The focus branch on any vector -/

/-- The focused goal's value after a pass with work on it, from the scaled values `x`: raised
by `σ`, capped at `1` and at the budget `B`. -/
noncomputable def focusPeak (σ B : ℝ) (x : ι → ℝ) (w : ι) : ℝ := min B (min 1 (x w + σ))

/-- The factor that leaves the goals other than the focus `w` what the budget has left. -/
noncomputable def focusShare (σ B : ℝ) (x : ι → ℝ) (w : ι) : ℝ :=
  if 0 < others x w ∧ B < focusPeak σ B x w + others x w then
    (B - focusPeak σ B x w) / others x w
  else 1

/-- The focus branch of a pass on the scaled values `x`: the focus `w` gets its `focusPeak`, and
every other goal is multiplied by `focusShare`. -/
noncomputable def focusStep (σ B : ℝ) (x : ι → ℝ) (w g : ι) : ℝ :=
  if g = w then focusPeak σ B x w else focusShare σ B x w * x g

/-- `reserveStep`'s focus branch is `focusStep` on the decayed and scaled values. -/
theorem reserveStep_some (d σ B : ℝ) (κ : (ι → ℝ) → ℝ) (s : ι → ℝ) (w : ι) :
    reserveStep d σ B κ (some w) s = focusStep σ B (decayScale d κ s) w := rfl

/-- `focusStep` on any vector is `reserveStep`'s focus branch with neither decay nor scaling, so
`GoalAttention`'s bounds for that branch apply to it. -/
theorem focusStep_eq_reserveStep (σ B : ℝ) (x : ι → ℝ) (w : ι) :
    focusStep σ B x w = reserveStep 1 σ B (fun _ => 1) (some w) x := by
  have hx : decayScale 1 (fun _ => (1 : ℝ)) x = x := funext fun g => by simp [decayScale]
  rw [reserveStep_some, hx]

theorem focusStep_self (σ B : ℝ) (x : ι → ℝ) (w : ι) :
    focusStep σ B x w w = focusPeak σ B x w :=
  ite_eq_left rfl

theorem focusStep_of_ne (σ B : ℝ) (x : ι → ℝ) {g w : ι} (h : g ≠ w) :
    focusStep σ B x w g = focusShare σ B x w * x g :=
  ite_eq_right h

omit [Fintype ι] [DecidableEq ι] in
theorem focusPeak_le_one (σ B : ℝ) (x : ι → ℝ) (w : ι) : focusPeak σ B x w ≤ 1 :=
  (min_le_right _ _).trans (min_le_left _ _)

omit [Fintype ι] [DecidableEq ι] in
theorem focusPeak_le (σ B : ℝ) (x : ι → ℝ) (w : ι) : focusPeak σ B x w ≤ B := min_le_left _ _

/-- The focus branch only shrinks the goals other than the focus. -/
theorem focusStep_idle (σ B : ℝ) (x : ι → ℝ) {g w : ι} (hg : g ≠ w) (hx : 0 ≤ x g) :
    0 ≤ focusStep σ B x w g ∧ focusStep σ B x w g ≤ x g := by
  obtain ⟨h0, h1⟩ := reserve_idle 1 σ B (fun _ => 1) zero_le_one (fun _ => zero_le_one)
    (fun _ => le_rfl) x hg hx
  rw [focusStep_eq_reserveStep]
  exact ⟨h0, h1.trans_eq (one_mul _)⟩

/-- The focus branch never takes the total of a nonnegative vector over the budget. -/
theorem focusStep_sum_le (σ B : ℝ) {x : ι → ℝ} (hx : ∀ g, 0 ≤ x g) (w : ι) :
    ∑ g, focusStep σ B x w g ≤ B := by
  rw [focusStep_eq_reserveStep]
  exact reserve_budget 1 σ B (fun _ => 1) zero_le_one (fun _ => zero_le_one) x hx w

/-! ## The pass -/

/-- One pass of the goal kernel fed by spreading. It is told the focus worked on (`some w`, or
`none` when no focus was worked on), the stimulus `τ` and the current STI `s`. Every goal decays,
takes its stimulus and is capped at `1`, and all goals are scaled together (`feedScale`). After
work on `w`, the focus branch raises `w` and fits the other goals into the budget; the focus's
own stimulus is set to `0`, since it takes its raise from the focus branch. -/
noncomputable def passStep (d σ B : ℝ) (κ : (ι → ℝ) → ℝ) :
    Option ι → (ι → ℝ) → (ι → ℝ) → ι → ℝ
  | none, τ, s => feedScale d κ τ s
  | some w, τ, s => focusStep σ B (feedScale d κ (Function.update τ w 0) s) w

theorem passStep_none (d σ B : ℝ) (κ : (ι → ℝ) → ℝ) (τ s : ι → ℝ) :
    passStep d σ B κ none τ s = feedScale d κ τ s := rfl

theorem passStep_some (d σ B : ℝ) (κ : (ι → ℝ) → ℝ) (w : ι) (τ s : ι → ℝ) :
    passStep d σ B κ (some w) τ s = focusStep σ B (feedScale d κ (Function.update τ w 0) s) w :=
  rfl

/-- STI after `n` passes from `s`, when pass `k` is told the focus worked on, `o k`, and the
stimulus, `τ k`. -/
noncomputable def passRun (d σ B : ℝ) (κ : (ι → ℝ) → ℝ) (o : ℕ → Option ι)
    (τ : ℕ → ι → ℝ) : ℕ → (ι → ℝ) → ι → ℝ :=
  run (fun p : Option ι × (ι → ℝ) => passStep d σ B κ p.1 p.2) (fun k => (o k, τ k))

@[simp] theorem passRun_zero (d σ B : ℝ) (κ : (ι → ℝ) → ℝ) (o : ℕ → Option ι)
    (τ : ℕ → ι → ℝ) (s : ι → ℝ) : passRun d σ B κ o τ 0 s = s := rfl

@[simp] theorem passRun_succ (d σ B : ℝ) (κ : (ι → ℝ) → ℝ) (o : ℕ → Option ι)
    (τ : ℕ → ι → ℝ) (n : ℕ) (s : ι → ℝ) :
    passRun d σ B κ o τ (n + 1) s = passStep d σ B κ (o n) (τ n) (passRun d σ B κ o τ n s) :=
  rfl

/-- godelclaw's pass: decay `19/20`, focus stimulus `1/5`, scaling down to the budget `B`. -/
noncomputable def godelclawPassStep (B : ℝ) : Option ι → (ι → ℝ) → (ι → ℝ) → ι → ℝ :=
  passStep (19 / 20) (1 / 5) B (budgetFactor B)

/-- `n` of godelclaw's passes. -/
noncomputable def godelclawPassRun (B : ℝ) (o : ℕ → Option ι) (τ : ℕ → ι → ℝ) :
    ℕ → (ι → ℝ) → ι → ℝ :=
  passRun (19 / 20) (1 / 5) B (budgetFactor B) o τ

/-! ## Compatibility -/

/-- **Compatibility.** Without stimulus a pass is `reserveStep`'s pass, for STI at most `1`. -/
theorem passStep_eq_reserveStep {d : ℝ} (σ B : ℝ) (κ : (ι → ℝ) → ℝ) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) {s : ι → ℝ} (hs : ∀ x, s x ≤ 1) (o : Option ι) :
    passStep d σ B κ o 0 s = reserveStep d σ B κ o s := by
  cases o with
  | none => exact feedScale_zero κ hd0 hd1 hs
  | some w =>
    have h0 : Function.update (0 : ι → ℝ) w 0 = 0 := by simp
    rw [passStep_some, reserveStep_some, h0, feedScale_zero κ hd0 hd1 hs]

/-- `reserveStep` keeps every STI at most `1`. -/
theorem reserveStep_le_one {d σ B : ℝ} {κ : (ι → ℝ) → ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hκ0 : ∀ f, 0 ≤ κ f) (hκ1 : ∀ f, κ f ≤ 1) {s : ι → ℝ} (hs : ∀ x, s x ≤ 1) (o : Option ι)
    (g : ι) : reserveStep d σ B κ o s g ≤ 1 := by
  have hx : ∀ x, decayScale d κ s x ≤ 1 := fun x =>
    unit_mul_le_one (hκ0 _) (hκ1 _) (unit_mul_le_one hd0 hd1 (hs x))
  cases o with
  | none => exact hx g
  | some w =>
    rw [reserveStep_some]
    by_cases hgw : g = w
    · subst hgw
      rw [focusStep_self]
      exact focusPeak_le_one _ _ _ _
    · rw [focusStep_of_ne _ _ _ hgw]
      obtain ⟨c0, c1⟩ := share_bounds d σ B κ s w
      exact unit_mul_le_one c0 c1 (hx g)

theorem run_reserveStep_le_one {d σ B : ℝ} {κ : (ι → ℝ) → ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hκ0 : ∀ f, 0 ≤ κ f) (hκ1 : ∀ f, κ f ≤ 1) (o : ℕ → Option ι) {s : ι → ℝ}
    (hs : ∀ x, s x ≤ 1) (n : ℕ) (g : ι) : run (reserveStep d σ B κ) o n s g ≤ 1 := by
  induction n generalizing g with
  | zero => exact hs g
  | succ n ih =>
    rw [run_succ]
    exact reserveStep_le_one hd0 hd1 hκ0 hκ1 ih (o n) g

/-- **Compatibility of runs.** Without stimulus, passes from STI at most `1` follow the run of
`reserveStep` exactly. -/
theorem passRun_eq_run_reserveStep {d : ℝ} (σ B : ℝ) {κ : (ι → ℝ) → ℝ} (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) (hκ0 : ∀ f, 0 ≤ κ f) (hκ1 : ∀ f, κ f ≤ 1) (o : ℕ → Option ι) {s : ι → ℝ}
    (hs : ∀ x, s x ≤ 1) (n : ℕ) :
    passRun d σ B κ o (fun _ => 0) n s = run (reserveStep d σ B κ) o n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [passRun_succ, run_succ, ih]
    exact passStep_eq_reserveStep σ B κ hd0 hd1 (run_reserveStep_le_one hd0 hd1 hκ0 hκ1 o hs n)
      (o n)

/-- Without stimulus, godelclaw's pass is the repaired rule `godelclawFocusStep`. -/
theorem godelclawPassStep_zero (B : ℝ) {s : ι → ℝ} (hs : ∀ x, s x ≤ 1) (o : Option ι) :
    godelclawPassStep B o 0 s = godelclawFocusStep B o s :=
  passStep_eq_reserveStep _ _ _ (by norm_num) (by norm_num) hs o

/-- Without stimulus and without work on a focus, godelclaw's pass is the old rule
`godelclawStep` (which ignores the goal it is told about). -/
theorem godelclawPassStep_none_zero (B : ℝ) {s : ι → ℝ} (hs : ∀ x, s x ≤ 1) (w : ι) :
    godelclawPassStep B none 0 s = godelclawStep B w s :=
  godelclawPassStep_zero B hs none

/-- Without stimulus, godelclaw's passes from STI at most `1` follow the run of
`godelclawFocusStep` exactly. -/
theorem godelclawPassRun_zero (B : ℝ) (o : ℕ → Option ι) {s : ι → ℝ} (hs : ∀ x, s x ≤ 1)
    (n : ℕ) : godelclawPassRun B o (fun _ => 0) n s = run (godelclawFocusStep B) o n s :=
  passRun_eq_run_reserveStep _ _ (by norm_num) (by norm_num)
    (fun f => (budgetFactor_pos B f).le) (budgetFactor_le_one B) o hs n

/-! ## Budget -/

omit [Fintype ι] in
theorem update_nonneg {τ : ι → ℝ} (hτ : ∀ x, 0 ≤ τ x) (w x : ι) :
    0 ≤ Function.update τ w 0 x := by
  rw [Function.update_apply]
  split_ifs
  · exact le_rfl
  · exact hτ x

/-- **Bounds.** A pass keeps every value in `[0, 1]`. -/
theorem passStep_bounds {d σ B : ℝ} {κ : (ι → ℝ) → ℝ} (hd : 0 ≤ d) (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    (hκ0 : ∀ f, 0 ≤ κ f) (hκ1 : ∀ f, κ f ≤ 1) {τ s : ι → ℝ} (hτ : ∀ x, 0 ≤ τ x)
    (hs : ∀ x, 0 ≤ s x) (o : Option ι) (g : ι) :
    0 ≤ passStep d σ B κ o τ s g ∧ passStep d σ B κ o τ s g ≤ 1 := by
  have key : ∀ τ' : ι → ℝ, (∀ x, 0 ≤ τ' x) → ∀ x,
      0 ≤ feedScale d κ τ' s x ∧ feedScale d κ τ' s x ≤ 1 := fun τ' hτ' x =>
    ⟨feedScale_nonneg hd hκ0 (hτ' x) (hs x),
      (feedScale_le_fed hd hκ1 (hτ' x) (hs x)).trans (fed_le_one _ _ _ _)⟩
  cases o with
  | none => exact key τ hτ g
  | some w =>
    have hx := key _ (update_nonneg hτ w)
    rw [passStep_some]
    by_cases hgw : g = w
    · subst hgw
      rw [focusStep_self]
      exact ⟨le_min hB (le_min zero_le_one (add_nonneg (hx g).1 hσ)), focusPeak_le_one _ _ _ _⟩
    · obtain ⟨h0, h1⟩ := focusStep_idle σ B _ hgw (hx g).1
      exact ⟨h0, h1.trans (hx g).2⟩

/-- **Budget.** For `B > 0` a pass never takes the total over the budget, with or without work
on a focus. -/
theorem passStep_sum_le {d σ B : ℝ} (hd : 0 ≤ d) (hB : 0 < B) {τ s : ι → ℝ}
    (hτ : ∀ x, 0 ≤ τ x) (hs : ∀ x, 0 ≤ s x) (o : Option ι) :
    ∑ g, passStep d σ B (budgetFactor B) o τ s g ≤ B := by
  cases o with
  | none => exact sum_feedScale_le hB d τ s
  | some w =>
    rw [passStep_some]
    exact focusStep_sum_le σ B (fun x => feedScale_nonneg hd (fun f => (budgetFactor_pos B f).le)
      (update_nonneg hτ w x) (hs x)) w

theorem passRun_nonneg {d σ B : ℝ} {κ : (ι → ℝ) → ℝ} (hd : 0 ≤ d) (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    (hκ0 : ∀ f, 0 ≤ κ f) (hκ1 : ∀ f, κ f ≤ 1) (o : ℕ → Option ι) {τ : ℕ → ι → ℝ}
    (hτ : ∀ n x, 0 ≤ τ n x) {s : ι → ℝ} (hs : ∀ x, 0 ≤ s x) (n : ℕ) (g : ι) :
    0 ≤ passRun d σ B κ o τ n s g := by
  induction n generalizing g with
  | zero => exact hs g
  | succ n ih =>
    rw [passRun_succ]
    exact (passStep_bounds hd hσ hB hκ0 hκ1 (hτ n) ih (o n) g).1

/-- **Bounds for runs.** From STI in `[0, 1]`, every pass keeps every value in `[0, 1]`. -/
theorem passRun_bounds {d σ B : ℝ} {κ : (ι → ℝ) → ℝ} (hd : 0 ≤ d) (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    (hκ0 : ∀ f, 0 ≤ κ f) (hκ1 : ∀ f, κ f ≤ 1) (o : ℕ → Option ι) {τ : ℕ → ι → ℝ}
    (hτ : ∀ n x, 0 ≤ τ n x) {s : ι → ℝ} (hs0 : ∀ x, 0 ≤ s x) (hs1 : ∀ x, s x ≤ 1) (n : ℕ)
    (g : ι) : 0 ≤ passRun d σ B κ o τ n s g ∧ passRun d σ B κ o τ n s g ≤ 1 := by
  cases n with
  | zero => exact ⟨hs0 g, hs1 g⟩
  | succ n =>
    rw [passRun_succ]
    exact passStep_bounds hd hσ hB hκ0 hκ1 (hτ n)
      (passRun_nonneg hd hσ hB hκ0 hκ1 o hτ hs0 n) (o n) g

/-- **Budget for runs.** For `B > 0`, after every pass the total is at most `B`. -/
theorem passRun_sum_le {d σ B : ℝ} (hd : 0 ≤ d) (hσ : 0 ≤ σ) (hB : 0 < B) (o : ℕ → Option ι)
    {τ : ℕ → ι → ℝ} (hτ : ∀ n x, 0 ≤ τ n x) {s : ι → ℝ} (hs : ∀ x, 0 ≤ s x) (n : ℕ) :
    ∑ g, passRun d σ B (budgetFactor B) o τ (n + 1) s g ≤ B := by
  simp only [passRun_succ]
  exact passStep_sum_le hd hB (hτ n) (passRun_nonneg hd hσ hB.le
    (fun f => (budgetFactor_pos B f).le) (budgetFactor_le_one B) o hτ hs n) (o n)

/-- godelclaw's passes keep every goal in `[0, 1]` and, for `B > 0`, the total within the
budget after every pass. -/
theorem godelclaw_run_budget {B : ℝ} (hB : 0 < B) (o : ℕ → Option ι) {τ : ℕ → ι → ℝ}
    (hτ : ∀ n x, 0 ≤ τ n x) {s : ι → ℝ} (hs0 : ∀ x, 0 ≤ s x) (hs1 : ∀ x, s x ≤ 1) (n : ℕ) :
    (∀ g, 0 ≤ godelclawPassRun B o τ n s g ∧ godelclawPassRun B o τ n s g ≤ 1) ∧
      ∑ g, godelclawPassRun B o τ (n + 1) s g ≤ B :=
  ⟨fun g => passRun_bounds (by norm_num) (by norm_num) hB.le
      (fun f => (budgetFactor_pos B f).le) (budgetFactor_le_one B) o hτ hs0 hs1 n g,
    passRun_sum_le (by norm_num) (by norm_num) hB o hτ hs0 n⟩

/-! ## Isolation decays -/

/-- A pass shrinks a goal that is not the focus and gets no stimulus by at least the factor `d`:
the feed adds nothing, and scaling and sharing only shrink. -/
theorem passStep_isolated {d σ B : ℝ} {κ : (ι → ℝ) → ℝ} (hd : 0 ≤ d) (hκ0 : ∀ f, 0 ≤ κ f)
    (hκ1 : ∀ f, κ f ≤ 1) {o : Option ι} {g : ι} (ho : o ≠ some g) {τ s : ι → ℝ}
    (hτ : τ g = 0) (hs : 0 ≤ s g) :
    0 ≤ passStep d σ B κ o τ s g ∧ passStep d σ B κ o τ s g ≤ d * s g := by
  have key : ∀ τ' : ι → ℝ, τ' g = 0 →
      0 ≤ feedScale d κ τ' s g ∧ feedScale d κ τ' s g ≤ d * s g := by
    intro τ' h
    refine ⟨feedScale_nonneg hd hκ0 h.symm.le hs,
      (feedScale_le_fed hd hκ1 h.symm.le hs).trans ?_⟩
    show min 1 (d * s g + τ' g) ≤ d * s g
    rw [h, add_zero]
    exact min_le_right _ _
  cases o with
  | none => exact key τ hτ
  | some w =>
    have hgw : g ≠ w := fun h => ho (by rw [h])
    have hx := key (Function.update τ w 0) (by rw [Function.update_of_ne hgw, hτ])
    rw [passStep_some]
    obtain ⟨h0, h1⟩ := focusStep_idle σ B _ hgw hx.1
    exact ⟨h0, h1.trans hx.2⟩

/-- **Isolation decays.** A goal that is never the focus and never stimulated holds at most
`d ^ n` times its start after `n` passes. -/
theorem passRun_isolated {d σ B : ℝ} {κ : (ι → ℝ) → ℝ} (hd : 0 ≤ d) (hκ0 : ∀ f, 0 ≤ κ f)
    (hκ1 : ∀ f, κ f ≤ 1) {o : ℕ → Option ι} {τ : ℕ → ι → ℝ} {s : ι → ℝ} {g : ι}
    (ho : ∀ n, o n ≠ some g) (hτ : ∀ n, τ n g = 0) (hs : 0 ≤ s g) (n : ℕ) :
    0 ≤ passRun d σ B κ o τ n s g ∧ passRun d σ B κ o τ n s g ≤ d ^ n * s g := by
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    obtain ⟨j0, j1⟩ := passStep_isolated (σ := σ) (B := B) hd hκ0 hκ1 (ho n) (hτ n) h0
    rw [passRun_succ]
    refine ⟨j0, j1.trans ?_⟩
    calc d * passRun d σ B κ o τ n s g ≤ d * (d ^ n * s g) := mul_le_mul_of_nonneg_left h1 hd
      _ = d ^ (n + 1) * s g := by ring

/-- **Isolation decays to zero.** For `d < 1`, a goal that is never the focus and never
stimulated fades to zero, as every goal did under the rule that ignores the work. -/
theorem passRun_isolated_tendsto_zero {d σ B : ℝ} {κ : (ι → ℝ) → ℝ} (hd0 : 0 ≤ d)
    (hd1 : d < 1) (hκ0 : ∀ f, 0 ≤ κ f) (hκ1 : ∀ f, κ f ≤ 1) {o : ℕ → Option ι}
    {τ : ℕ → ι → ℝ} {s : ι → ℝ} {g : ι} (ho : ∀ n, o n ≠ some g) (hτ : ∀ n, τ n g = 0)
    (hs : 0 ≤ s g) : Tendsto (fun n => passRun d σ B κ o τ n s g) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => d ^ n * s g) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const (s g)
  exact squeeze_zero (fun n => (passRun_isolated (σ := σ) (B := B) hd0 hκ0 hκ1 ho hτ hs n).1)
    (fun n => (passRun_isolated (σ := σ) (B := B) hd0 hκ0 hκ1 ho hτ hs n).2) hpow

/-! ## Fed goals keep a floor -/

/-- The goals other than `w`, each at most `1`, hold at most `card ι - 1` together. -/
theorem others_le {f : ι → ℝ} (hf : ∀ x, f x ≤ 1) (w : ι) :
    others f w ≤ Fintype.card ι - 1 := by
  have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨w⟩
  unfold others
  calc ∑ g ∈ Finset.univ.erase w, f g ≤ ∑ _g ∈ Finset.univ.erase w, (1 : ℝ) :=
        Finset.sum_le_sum fun g _ => hf g
    _ = Fintype.card ι - 1 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ,
          nsmul_eq_mul, mul_one, Nat.cast_sub h1, Nat.cast_one]

theorem passStep_nonneg_of_ne {d σ B : ℝ} {κ : (ι → ℝ) → ℝ} (hd : 0 ≤ d) (hκ0 : ∀ f, 0 ≤ κ f)
    {o : Option ι} {g : ι} (ho : o ≠ some g) {τ s : ι → ℝ} (hτ : 0 ≤ τ g) (hs : 0 ≤ s g) :
    0 ≤ passStep d σ B κ o τ s g := by
  cases o with
  | none => exact feedScale_nonneg hd hκ0 hτ hs
  | some w =>
    have hgw : g ≠ w := fun h => ho (by rw [h])
    rw [passStep_some]
    exact (focusStep_idle σ B _ hgw
      (feedScale_nonneg hd hκ0 (by rwa [Function.update_of_ne hgw]) hs)).1

/-- A goal that is never the focus and gets a nonnegative stimulus stays nonnegative. -/
theorem passRun_nonneg_of_ne {d σ B : ℝ} {κ : (ι → ℝ) → ℝ} (hd : 0 ≤ d) (hκ0 : ∀ f, 0 ≤ κ f)
    {o : ℕ → Option ι} {τ : ℕ → ι → ℝ} {s : ι → ℝ} {g : ι} (ho : ∀ n, o n ≠ some g)
    (hτ : ∀ n, 0 ≤ τ n g) (hs : 0 ≤ s g) (n : ℕ) : 0 ≤ passRun d σ B κ o τ n s g := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [passRun_succ]
    exact passStep_nonneg_of_ne hd hκ0 (ho n) (hτ n) ih

/-- **Floor without a focus.** A pass without work on a focus leaves every goal at least
`min 1 (B / card ι)` times its capped stimulus. -/
theorem passStep_none_floor {d σ B : ℝ} (hd : 0 ≤ d) {τ s : ι → ℝ} {g : ι} (hτ : 0 ≤ τ g)
    (hs : 0 ≤ s g) :
    min 1 (B / Fintype.card ι) * min 1 (τ g) ≤ passStep d σ B (budgetFactor B) none τ s g := by
  rw [passStep_none, feedScale_eq]
  exact mul_le_mul (budgetFactor_ge B (fed_le_one d τ s)) (min_one_le_fed hd hs)
    (le_min zero_le_one hτ) (budgetFactor_pos B _).le

/-- **Floor with a focus.** For `B ≥ 1`, a pass with work on a focus `w` leaves every other goal
at least `min 1 ((B - 1) / (card ι - 1))` times its capped stimulus. The share left by the focus
is computed on the scaled values, so it undoes the budget scaling instead of compounding it. -/
theorem passStep_some_floor {d σ B : ℝ} (hd : 0 ≤ d) (hB : 1 ≤ B) {τ s : ι → ℝ} {g w : ι}
    (hgw : g ≠ w) (hτ : 0 ≤ τ g) (hs : 0 ≤ s g) :
    min 1 ((B - 1) / (Fintype.card ι - 1)) * min 1 (τ g) ≤
      passStep d σ B (budgetFactor B) (some w) τ s g := by
  rw [passStep_some, focusStep_of_ne σ B _ hgw]
  have hτg : Function.update τ w 0 g = τ g := Function.update_of_ne hgw 0 τ
  set τ' := Function.update τ w 0 with hτ'
  have hf1 : ∀ y, fed d τ' s y ≤ 1 := fed_le_one d τ' s
  have hfg : min 1 (τ g) ≤ fed d τ' s g := by
    have h := min_one_le_fed (τ := τ') hd hs
    rwa [hτg] at h
  have hf0 : 0 ≤ fed d τ' s g := (le_min zero_le_one hτ).trans hfg
  have hκ : 0 < budgetFactor B (fed d τ' s) := budgetFactor_pos B _
  have hxg : feedScale d (budgetFactor B) τ' s g = budgetFactor B (fed d τ' s) * fed d τ' s g :=
    rfl
  have hO : others (feedScale d (budgetFactor B) τ' s) w =
      budgetFactor B (fed d τ' s) * others (fed d τ' s) w := by
    unfold others
    rw [Finset.mul_sum]
    rfl
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by
    have h : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨g⟩
    exact_mod_cast h
  have hc0 : 0 ≤ min 1 ((B - 1) / ((Fintype.card ι : ℝ) - 1)) :=
    le_min zero_le_one (div_nonneg (by linarith) (by linarith))
  refine (mul_le_mul_of_nonneg_left hfg hc0).trans ?_
  rw [hxg]
  unfold focusShare
  split_ifs with h
  · rw [hO] at h ⊢
    have hO0 : 0 < others (fed d τ' s) w := pos_of_mul_pos_right h.1 hκ.le
    have hP1 := focusPeak_le_one σ B (feedScale d (budgetFactor B) τ' s) w
    have hPB := focusPeak_le σ B (feedScale d (budgetFactor B) τ' s) w
    have hle : (B - 1) / ((Fintype.card ι : ℝ) - 1) ≤
        (B - focusPeak σ B (feedScale d (budgetFactor B) τ' s) w) / others (fed d τ' s) w :=
      div_le_div₀ (by linarith) (by linarith) hO0 (others_le hf1 w)
    have hκ' : budgetFactor B (fed d τ' s) ≠ 0 := hκ.ne'
    have hO' : others (fed d τ' s) w ≠ 0 := hO0.ne'
    calc min 1 ((B - 1) / ((Fintype.card ι : ℝ) - 1)) * fed d τ' s g
        ≤ (B - focusPeak σ B (feedScale d (budgetFactor B) τ' s) w) / others (fed d τ' s) w *
            fed d τ' s g :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hle) hf0
      _ = (B - focusPeak σ B (feedScale d (budgetFactor B) τ' s) w) /
            (budgetFactor B (fed d τ' s) * others (fed d τ' s) w) *
            (budgetFactor B (fed d τ' s) * fed d τ' s g) := by
          field_simp
  · rw [one_mul]
    exact mul_le_mul_of_nonneg_right ((focus_floor_le hB _).trans (budgetFactor_ge B hf1)) hf0

/-- **Floor.** For `B ≥ 1`, a pass leaves every goal other than the focus at least
`min 1 ((B - 1) / (card ι - 1))` times its capped stimulus, with or without work on a focus. -/
theorem passStep_floor {d σ B : ℝ} (hd : 0 ≤ d) (hB : 1 ≤ B) {o : Option ι} {g : ι}
    (ho : o ≠ some g) {τ s : ι → ℝ} (hτ : 0 ≤ τ g) (hs : 0 ≤ s g) :
    min 1 ((B - 1) / (Fintype.card ι - 1)) * min 1 (τ g) ≤
      passStep d σ B (budgetFactor B) o τ s g := by
  cases o with
  | none =>
    exact (mul_le_mul_of_nonneg_right (focus_floor_le hB _) (le_min zero_le_one hτ)).trans
      (passStep_none_floor hd hτ hs)
  | some w => exact passStep_some_floor hd hB (fun h => ho (by rw [h])) hτ hs

/-- **Fed goals keep a floor.** For `B ≥ 1`, a goal that is never the focus and is stimulated by
at least `τ₀ ≥ 0` at every pass holds at least `min 1 ((B - 1) / (card ι - 1)) * min 1 τ₀` after
every pass, whatever the focus does. The floor is positive for `B > 1`, at least two goals and
`τ₀ > 0` (`floor_pos`). Contrast `GoalAttention.blind_run_tendsto_zero`: under the rule that
ignores the work, even a goal worked on at every pass decays to zero. -/
theorem passRun_floor {d σ B : ℝ} (hd : 0 ≤ d) (hB : 1 ≤ B) {o : ℕ → Option ι}
    {τ : ℕ → ι → ℝ} {s : ι → ℝ} {g : ι} (ho : ∀ n, o n ≠ some g) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (hτ : ∀ n, τ₀ ≤ τ n g) (hs : 0 ≤ s g) (n : ℕ) :
    min 1 ((B - 1) / (Fintype.card ι - 1)) * min 1 τ₀ ≤
      passRun d σ B (budgetFactor B) o τ (n + 1) s g := by
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by
    have h : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨g⟩
    exact_mod_cast h
  have hc0 : 0 ≤ min 1 ((B - 1) / ((Fintype.card ι : ℝ) - 1)) :=
    le_min zero_le_one (div_nonneg (by linarith) (by linarith))
  rw [passRun_succ]
  exact (mul_le_mul_of_nonneg_left (min_le_min_left 1 (hτ n)) hc0).trans
    (passStep_floor hd hB (ho n) (hτ₀.trans (hτ n))
      (passRun_nonneg_of_ne hd (fun f => (budgetFactor_pos B f).le) ho
        (fun k => hτ₀.trans (hτ k)) hs n))

/-- **Fed goals keep a floor, without a focus.** When no focus is ever worked on, a goal
stimulated by at least `τ₀ ≥ 0` at every pass holds at least `min 1 (B / card ι) * min 1 τ₀`
after every pass, a positive floor for `B > 0` and `τ₀ > 0`. -/
theorem passRun_floor_none {d σ B : ℝ} (hd : 0 ≤ d) (hB : 0 ≤ B) {o : ℕ → Option ι}
    (ho : ∀ n, o n = none) {τ : ℕ → ι → ℝ} {s : ι → ℝ} {g : ι} {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (hτ : ∀ n, τ₀ ≤ τ n g) (hs : 0 ≤ s g) (n : ℕ) :
    min 1 (B / Fintype.card ι) * min 1 τ₀ ≤ passRun d σ B (budgetFactor B) o τ (n + 1) s g := by
  have hne : ∀ k, o k ≠ some g := fun k => by simp [ho k]
  have hnn := passRun_nonneg_of_ne (σ := σ) (B := B) hd (fun f => (budgetFactor_pos B f).le)
    hne (fun k => hτ₀.trans (hτ k)) hs n
  rw [passRun_succ, ho n]
  exact (mul_le_mul_of_nonneg_left (min_le_min_left 1 (hτ n))
    (le_min zero_le_one (div_nonneg hB (Nat.cast_nonneg _)))).trans
    (passStep_none_floor hd (hτ₀.trans (hτ n)) hnn)

/-! ## Own stimulus helps -/

omit [DecidableEq ι] in
/-- A larger total never gets a larger budget factor. -/
theorem budgetFactor_anti {B : ℝ} {f f' : ι → ℝ} (hle : ∑ x, f x ≤ ∑ x, f' x) :
    budgetFactor B f' ≤ budgetFactor B f := by
  unfold budgetFactor
  split_ifs with h1 h2 h2
  · exact div_le_div_of_nonneg_left h1.1.le (h2.1.trans h2.2) hle
  · exact (div_le_one₀ (h1.1.trans h1.2)).2 h1.2.le
  · exact (h1 ⟨h2.1, h2.2.trans_le hle⟩).elim
  · exact le_rfl

/-- Raising one nonnegative value `f g` alone does not lower its value after scaling to the
budget. -/
theorem budgetFactor_mul_mono {B : ℝ} (hB : 0 < B) {f f' : ι → ℝ} {g : ι} (hf : ∀ x, 0 ≤ f x)
    (hfg : f g ≤ f' g) (hf' : ∀ x, x ≠ g → f' x = f x) :
    budgetFactor B f * f g ≤ budgetFactor B f' * f' g := by
  have hR : others f' g = others f g :=
    Finset.sum_congr rfl fun x hx => hf' x (Finset.ne_of_mem_erase hx)
  have hR0 : 0 ≤ others f g := Finset.sum_nonneg fun x _ => hf x
  have hsum : ∑ x, f x = f g + others f g :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ g)).symm
  have hsum' : ∑ x, f' x = f' g + others f g := by
    rw [← hR]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ g)).symm
  have ha := hf g
  unfold budgetFactor
  rw [hsum, hsum']
  split_ifs with h1 h2 h2
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg hB.le hR0) (sub_nonneg.2 hfg)]
  · exact (h2 ⟨hB, by linarith [h1.2]⟩).elim
  · have h3 : f g + others f g ≤ B := not_lt.1 fun h => h1 ⟨hB, h⟩
    rw [one_mul, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hR0 (sub_nonneg.2 hfg), mul_nonneg (ha.trans hfg) (sub_nonneg.2 h3)]
  · rw [one_mul, one_mul]
    exact hfg

/-- The focus branch on scaled values `κ * f`: a goal other than the focus gets the smaller of
its scaled value and `B - focusPeak` times its part of the other goals' total. -/
theorem focusStep_scaled {σ B κ : ℝ} (hκ : 0 < κ) {f : ι → ℝ} (hf : ∀ y, 0 ≤ f y) {g w : ι}
    (hgw : g ≠ w) :
    focusStep σ B (fun y => κ * f y) w g =
      min (κ * f g) ((B - focusPeak σ B (fun y => κ * f y) w) * (f g / others f w)) := by
  have hO : others (fun y => κ * f y) w = κ * others f w := by
    simp only [others, Finset.mul_sum]
  have hO0 : 0 ≤ others f w := Finset.sum_nonneg fun y _ => hf y
  have hgO : f g ≤ others f w :=
    Finset.single_le_sum (fun y _ => hf y) (Finset.mem_erase.2 ⟨hgw, Finset.mem_univ g⟩)
  have hPB := focusPeak_le σ B (fun y => κ * f y) w
  rw [focusStep_of_ne σ B _ hgw]
  unfold focusShare
  rw [hO]
  rcases hO0.lt_or_eq with hpos | hzero
  · have hκO : 0 < κ * others f w := mul_pos hκ hpos
    have hx0 : 0 ≤ κ * f g := mul_nonneg hκ.le (hf g)
    have hκ' : κ ≠ 0 := hκ.ne'
    have hO' : others f w ≠ 0 := hpos.ne'
    have hratio : (B - focusPeak σ B (fun y => κ * f y) w) * (f g / others f w) =
        (B - focusPeak σ B (fun y => κ * f y) w) / (κ * others f w) * (κ * f g) := by
      field_simp
    rw [hratio]
    split_ifs with h
    · refine (min_eq_right ?_).symm
      exact mul_le_of_le_one_left hx0 ((div_le_one₀ hκO).2 (by linarith [h.2]))
    · rw [one_mul]
      refine (min_eq_left ?_).symm
      have h' : focusPeak σ B (fun y => κ * f y) w + κ * others f w ≤ B :=
        not_lt.1 fun hlt => h ⟨hκO, hlt⟩
      have h1 : 1 ≤ (B - focusPeak σ B (fun y => κ * f y) w) / (κ * others f w) := by
        rw [le_div_iff₀ hκO]
        linarith
      exact le_mul_of_one_le_left hx0 h1
  · have hfg : f g = 0 := le_antisymm (hgO.trans_eq hzero.symm) (hf g)
    rw [← hzero]
    simp [hfg]

omit [Fintype ι] [DecidableEq ι] in
theorem fed_raise {d : ℝ} {τ τ' s : ι → ℝ} {g : ι} (hg : τ g ≤ τ' g)
    (hτ' : ∀ x, x ≠ g → τ' x = τ x) :
    fed d τ s g ≤ fed d τ' s g ∧ ∀ x, x ≠ g → fed d τ' s x = fed d τ s x :=
  ⟨min_le_min_left 1 (add_le_add le_rfl hg), fun x hx => by simp only [fed, hτ' x hx]⟩

omit [Fintype ι] in
theorem update_raise {τ τ' : ι → ℝ} {g w : ι} (hgw : g ≠ w) (hg : τ g ≤ τ' g)
    (hτ' : ∀ x, x ≠ g → τ' x = τ x) :
    Function.update τ w 0 g ≤ Function.update τ' w 0 g ∧
      ∀ x, x ≠ g → Function.update τ' w 0 x = Function.update τ w 0 x := by
  refine ⟨by rwa [Function.update_of_ne hgw, Function.update_of_ne hgw], fun x hx => ?_⟩
  simp only [Function.update_apply]
  split_ifs
  · rfl
  · exact hτ' x hx

/-- **Own stimulus helps.** For `B > 0`, raising a goal's own stimulus, and nothing else, never
lowers the goal's value after the pass, with or without work on a focus. -/
theorem passStep_mono_self {d σ B : ℝ} (hd : 0 ≤ d) (hB : 0 < B) {τ τ' s : ι → ℝ} {g : ι}
    (hτ : ∀ x, 0 ≤ τ x) (hs : ∀ x, 0 ≤ s x) (hg : τ g ≤ τ' g)
    (hτ' : ∀ x, x ≠ g → τ' x = τ x) (o : Option ι) :
    passStep d σ B (budgetFactor B) o τ s g ≤ passStep d σ B (budgetFactor B) o τ' s g := by
  have hτ'0 : ∀ x, 0 ≤ τ' x := fun x => by
    by_cases hx : x = g
    · subst hx
      exact (hτ x).trans hg
    · rw [hτ' x hx]
      exact hτ x
  cases o with
  | none =>
    obtain ⟨h1, h2⟩ := fed_raise (d := d) (s := s) hg hτ'
    simp only [passStep_none, feedScale_eq]
    exact budgetFactor_mul_mono hB (fun x => fed_nonneg hd (hτ x) (hs x)) h1 h2
  | some w =>
    by_cases hgw : g = w
    · subst hgw
      have h : Function.update τ' g 0 = Function.update τ g 0 := by
        funext x
        simp only [Function.update_apply]
        split_ifs with hx
        · rfl
        · exact hτ' x hx
      rw [passStep_some, passStep_some, h]
    · obtain ⟨u1, u2⟩ := update_raise hgw hg hτ'
      obtain ⟨h1, h2⟩ := fed_raise (d := d) (s := s) u1 u2
      set f := fed d (Function.update τ w 0) s with hf_def
      set f' := fed d (Function.update τ' w 0) s with hf'_def
      have hf : ∀ x, 0 ≤ f x := fun x => fed_nonneg hd (update_nonneg hτ w x) (hs x)
      have hf' : ∀ x, 0 ≤ f' x := fun x => fed_nonneg hd (update_nonneg hτ'0 w x) (hs x)
      have e1 : feedScale d (budgetFactor B) (Function.update τ w 0) s =
          fun y => budgetFactor B f * f y := rfl
      have e2 : feedScale d (budgetFactor B) (Function.update τ' w 0) s =
          fun y => budgetFactor B f' * f' y := rfl
      rw [passStep_some, passStep_some, e1, e2,
        focusStep_scaled (budgetFactor_pos B f) hf hgw,
        focusStep_scaled (budgetFactor_pos B f') hf' hgw]
      refine min_le_min (budgetFactor_mul_mono hB hf h1 h2) ?_
      -- The focus takes no more after the raise, and `g`'s part of the others grows.
      have hle : ∀ x, f x ≤ f' x := fun x => by
        by_cases hx : x = g
        · subst hx
          exact h1
        · exact (h2 x hx).ge
      have hκ : budgetFactor B f' ≤ budgetFactor B f :=
        budgetFactor_anti (Finset.sum_le_sum fun x _ => hle x)
      have hw : f' w = f w := h2 w (fun h => hgw h.symm)
      have hP : focusPeak σ B (fun y => budgetFactor B f' * f' y) w ≤
          focusPeak σ B (fun y => budgetFactor B f * f y) w := by
        refine min_le_min_left B (min_le_min_left 1 ?_)
        show budgetFactor B f' * f' w + σ ≤ budgetFactor B f * f w + σ
        rw [hw]
        exact add_le_add (mul_le_mul_of_nonneg_right hκ (hf w)) le_rfl
      have hP' := focusPeak_le σ B (fun y => budgetFactor B f' * f' y) w
      have hgmem : g ∈ Finset.univ.erase w := Finset.mem_erase.2 ⟨hgw, Finset.mem_univ g⟩
      set R := ∑ x ∈ (Finset.univ.erase w).erase g, f x with hR_def
      have hR0 : 0 ≤ R := Finset.sum_nonneg fun x _ => hf x
      have hO : others f w = f g + R := (Finset.add_sum_erase _ _ hgmem).symm
      have hO' : others f' w = f' g + R := by
        unfold others
        rw [← Finset.add_sum_erase _ f' hgmem, hR_def]
        congr 1
        exact Finset.sum_congr rfl fun x hx => h2 x (Finset.ne_of_mem_erase hx)
      have hratio : f g / others f w ≤ f' g / others f' w := by
        rw [hO, hO']
        rcases (add_nonneg (hf g) hR0).lt_or_eq with hpos | hzero
        · rw [div_le_div_iff₀ hpos (by linarith)]
          nlinarith [mul_nonneg hR0 (sub_nonneg.2 h1)]
        · rw [← hzero, div_zero]
          exact div_nonneg (hf' g) (add_nonneg (hf' g) hR0)
      exact mul_le_mul (by linarith) hratio
        (div_nonneg (hf g) (Finset.sum_nonneg fun x _ => hf x)) (by linarith)

end Kernel

/-! ## Composition with spreading -/

section Bridge

variable {ν : Type*} [Fintype ν]

/-- The stimulus spreading gives the goals: `σ` times each goal's activation after two
synchronous rounds of spreading started at the seeds `x` (in godelclaw, the memories used since
the last pass and the focus if it was worked on, with equal shares). The goals are nodes of the
attention graph through `e`, for instance `Sum.inl` into the goals and memories `ι ⊕ μ`. -/
def spreadStimulus (S : Spreading ν) (σ : ℝ) (e : ι → ν) (x : ν → ℝ) (g : ι) : ℝ :=
  σ * (S.step x)^[2] x (e g)

theorem spreadStimulus_nonneg (S : Spreading ν) {σ : ℝ} (hσ : 0 ≤ σ) (e : ι → ν) {x : ν → ℝ}
    (hx : ∀ u, 0 ≤ x u) (g : ι) : 0 ≤ spreadStimulus S σ e x g :=
  mul_nonneg hσ (S.iterate_nonneg hx hx 2 (e g))

/-- **Unreached goals get nothing.** A goal that is not a seed, and that no seed reaches along
one or more positive links, gets no stimulus. -/
theorem spreadStimulus_eq_zero (S : Spreading ν) (σ : ℝ) (e : ι → ν) {x : ν → ℝ} {g : ι}
    (hseed : x (e g) = 0) (hreach : ∀ u, x u ≠ 0 → ¬ Relation.TransGen S.Edge u (e g)) :
    spreadStimulus S σ e x g = 0 := by
  have h : (S.step x)^[2] x (e g) = 0 :=
    S.iterate_isolated_eq_zero x x (e g) (fun u hu => hreach u (hu.elim id id)) hseed 1
  rw [spreadStimulus, h, mul_zero]

/-- **Reached goals get at least the path bound.** A goal at the end of a walk of at most two
links from a seed gets at least `σ * α * (1 - α)^L` times the seed's weight times the shares
along the walk. -/
theorem spreadStimulus_ge_path (S : Spreading ν) {σ : ℝ} (hσ : 0 ≤ σ) (e : ι → ν) {x : ν → ℝ}
    (hx : ∀ u, 0 ≤ x u) (v : ℕ → ν) {L : ℕ} (hL : L ≤ 2) {g : ι} (hvg : v L = e g) :
    σ * (S.α * (1 - S.α) ^ L * x (v 0) * S.pathWeight v L) ≤ spreadStimulus S σ e x g := by
  rw [spreadStimulus, ← hvg]
  refine mul_le_mul_of_nonneg_left ?_ hσ
  rcases Nat.lt_or_ge L 2 with hL2 | hL2
  · exact S.iterate_ge_path hx hx v L (by omega)
  · obtain rfl : L = 2 := le_antisymm hL hL2
    have hw : 0 ≤ (1 - S.α) ^ 2 * x (v 0) * S.pathWeight v 2 :=
      mul_nonneg (mul_nonneg (pow_nonneg S.one_sub_α_nonneg 2) (hx _))
        (Finset.prod_nonneg fun i _ => S.P_nonneg _ _)
    calc S.α * (1 - S.α) ^ 2 * x (v 0) * S.pathWeight v 2
        = S.α * ((1 - S.α) ^ 2 * x (v 0) * S.pathWeight v 2) := by ring
      _ ≤ 1 * ((1 - S.α) ^ 2 * x (v 0) * S.pathWeight v 2) :=
          mul_le_mul_of_nonneg_right S.α_le_one hw
      _ = (1 - S.α) ^ 2 * x (v 0) * S.pathWeight v 2 := one_mul _
      _ ≤ (S.step x)^[2] x (v 2) := S.iterate_ge_start_path hx hx v 2

/-- **Reached goals get a positive stimulus.** For restart probability below one, a goal within
two positive links of a seed gets a positive stimulus. -/
theorem spreadStimulus_pos (S : Spreading ν) (hα : S.α < 1) {σ : ℝ} (hσ : 0 < σ) (e : ι → ν)
    {x : ν → ℝ} (hx : ∀ u, 0 ≤ x u) {v : ℕ → ν} {L : ℕ} (hL : L ≤ 2) (h0 : 0 < x (v 0))
    (hv : ∀ i < L, S.Edge (v i) (v (i + 1))) {g : ι} (hvg : v L = e g) :
    0 < spreadStimulus S σ e x g := by
  rw [spreadStimulus, ← hvg]
  exact mul_pos hσ (S.iterate_seed_pos_of_path hα hx h0 hv hL)

variable [DecidableEq ι] [Fintype ι]

/-- **A goal the work never reaches fades.** Run godelclaw's passes, each fed by two rounds of
spreading over any graph `S n` from any seeds `x n`. A goal that is never the focus, never a
seed, and that no seed reaches along positive links fades to zero. -/
theorem godelclaw_unreached_fades (B : ℝ) (S : ℕ → Spreading ν) (e : ι → ν) (x : ℕ → ν → ℝ)
    (o : ℕ → Option ι) (s : ι → ℝ) {g : ι} (ho : ∀ n, o n ≠ some g)
    (hseed : ∀ n, x n (e g) = 0)
    (hreach : ∀ n u, x n u ≠ 0 → ¬ Relation.TransGen (S n).Edge u (e g)) (hs : 0 ≤ s g) :
    Tendsto (fun n => godelclawPassRun B o (fun k => spreadStimulus (S k) (1 / 5) e (x k)) n s g)
      atTop (𝓝 0) :=
  passRun_isolated_tendsto_zero (by norm_num) (by norm_num) (fun f => (budgetFactor_pos B f).le)
    (budgetFactor_le_one B) ho (fun n => spreadStimulus_eq_zero (S n) _ e (hseed n) (hreach n))
    hs

/-- **A pass in which the work reaches a goal leaves it positive.** For `B > 1` and restart
probability below one: if a goal is not the focus and lies within two positive links of a seed,
godelclaw's pass leaves it a positive STI, whatever it held before. -/
theorem godelclaw_reached_pos {B : ℝ} (hB : 1 < B) (S : Spreading ν) (hα : S.α < 1)
    (e : ι → ν) {x : ν → ℝ} (hx : ∀ u, 0 ≤ x u) {o : Option ι} {g : ι} (ho : o ≠ some g)
    {v : ℕ → ν} {L : ℕ} (hL : L ≤ 2) (h0 : 0 < x (v 0)) (hv : ∀ i < L, S.Edge (v i) (v (i + 1)))
    (hvg : v L = e g) {s : ι → ℝ} (hs : 0 ≤ s g) :
    0 < godelclawPassStep B o (spreadStimulus S (1 / 5) e x) s g := by
  have hτ := spreadStimulus_pos S hα (by norm_num : (0 : ℝ) < 1 / 5) e hx hL h0 hv hvg
  have hd : (0 : ℝ) ≤ 19 / 20 := by norm_num
  cases o with
  | none =>
    have hn : (0 : ℝ) < Fintype.card ι := by
      have h : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨g⟩
      exact_mod_cast h
    exact (mul_pos (lt_min one_pos (div_pos (by linarith) hn)) (lt_min one_pos hτ)).trans_le
      (passStep_none_floor hd hτ.le hs)
  | some w =>
    have hgw : g ≠ w := fun h => ho (by rw [h])
    have hn : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨g, w, hgw⟩
    exact (floor_pos hB hn hτ).trans_le (passStep_some_floor hd hB.le hgw hτ.le hs)

/-- **A goal the work keeps reaching keeps a floor.** For `B > 1` and restart probability below
one: suppose that at every pass the start of one fixed walk of at most two positive links to the
goal is a seed of weight at least `x₀ > 0`, and that the goal is never the focus. Then
godelclaw's passes keep the goal's STI above a positive constant after every pass. With at least
two goals the constant is `min 1 ((B - 1) / (card ι - 1)) * min 1 τ₀`, where
`τ₀ = (1/5) * α * (1 - α)^L * x₀` times the shares along the walk (`passRun_floor`,
`spreadStimulus_ge_path`). With equal shares on the seeds, every seed weighs at least one over
the number of nodes. -/
theorem godelclaw_reached_floor {B : ℝ} (hB : 1 < B) (S : Spreading ν) (hα : S.α < 1)
    (e : ι → ν) {x : ℕ → ν → ℝ} (hx : ∀ n u, 0 ≤ x n u) {o : ℕ → Option ι} {g : ι}
    (ho : ∀ n, o n ≠ some g) {v : ℕ → ν} {L : ℕ} (hL : L ≤ 2)
    (hv : ∀ i < L, S.Edge (v i) (v (i + 1))) (hvg : v L = e g) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (h0 : ∀ n, x₀ ≤ x n (v 0)) {s : ι → ℝ} (hs : 0 ≤ s g) :
    ∃ c > 0, ∀ n,
      c ≤ godelclawPassRun B o (fun k => spreadStimulus S (1 / 5) e (x k)) (n + 1) s g := by
  set τ₀ := 1 / 5 * (S.α * (1 - S.α) ^ L * x₀ * S.pathWeight v L) with hτ₀_def
  have hτ₀ : 0 < τ₀ := mul_pos (by norm_num)
    (mul_pos (mul_pos (mul_pos S.α_pos (pow_pos (sub_pos.2 hα) L)) hx₀) (S.pathWeight_pos hv))
  have hτ : ∀ n, τ₀ ≤ spreadStimulus S (1 / 5) e (x n) g := by
    intro n
    have hcoef : 0 ≤ S.α * (1 - S.α) ^ L := mul_nonneg S.α_pos.le (pow_nonneg S.one_sub_α_nonneg L)
    have hpw : 0 ≤ S.pathWeight v L := Finset.prod_nonneg fun i _ => S.P_nonneg _ _
    refine le_trans ?_ (spreadStimulus_ge_path S (by norm_num) e (hx n) v hL hvg)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h0 n) hcoef) hpw) (by norm_num)
  by_cases hcard : 2 ≤ Fintype.card ι
  · exact ⟨_, floor_pos hB hcard hτ₀, fun n => passRun_floor (by norm_num) hB.le ho hτ₀.le hτ hs n⟩
  · -- A single goal: no other goal can be the focus, so no focus is ever worked on.
    have hnone : ∀ n, o n = none := by
      intro n
      cases h : o n with
      | none => rfl
      | some w =>
        exfalso
        have hwg : w = g := by
          by_contra hwg
          exact hcard (Fintype.one_lt_card_iff.2 ⟨w, g, hwg⟩)
        exact ho n (h.trans (by rw [hwg]))
    have hn : (0 : ℝ) < Fintype.card ι := by
      have h : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨g⟩
      exact_mod_cast h
    exact ⟨_, mul_pos (lt_min one_pos (div_pos (by linarith) hn)) (lt_min one_pos hτ₀),
      fun n => passRun_floor_none (by norm_num) (by linarith) hnone hτ₀.le hτ hs n⟩

end Bridge

end Mettapedia.CognitiveArchitecture.GoalAttentionPass
