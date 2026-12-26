module

public import Mettapedia.CognitiveArchitecture.GoalAttention

/-!
# Intentional goal tanks

A goal kernel keeps a tank level for every top-level goal (root). The tanks are fed by the
agent's stated intent, counted only on turns that did work.

At every turn the agent states an intent `v ≥ 0`, a weight for every root. Its normalized form
(`normalize`) is `v` divided by its total when that is positive, and `0` otherwise. A pass looks
back on the turns since the last pass, an interval of `Turn`s, each telling whether the turn did
work and what the intent was. A turn that did work counts only with a stated intent, one of
positive total (`statedIntents`). The pass credit (`credit`) is the average of the normalized
intents over the turns that did work and stated an intent, and `0` when there is none: work with
no stated intent neither feeds nor dilutes any tank. Each pass keeps the fraction `d ∈ [0, 1)` of
every tank and refills the rest from the credit, `ℓ ↦ d • ℓ + (1 - d) • credit` (`tankStep`,
`tankRun`). godelclaw's goal kernel runs this with `d = 49/50` (`godelclawTankPass`,
`godelclawTankRun`).

* Normalization and credit. A nonnegative intent normalizes to nonnegative values with total `1`,
  or total `0` exactly when its own total is `0` (`normalize_nonneg`, `sum_normalize`,
  `sum_normalize_eq_zero_iff`). The credit is nonnegative with total at most `1` (`credit_nonneg`,
  `sum_credit_le`, `credit_valid`). Its total is `1` when some turn that did work stated an intent,
  and otherwise the credit is `0` (`sum_credit_of_stated`, `credit_of_unstated`). For nonnegative
  intents, then, the total is `1` exactly when some turn that did work has a nonzero intent, and
  `0` otherwise (`sum_credit_eq_one_iff`, `sum_credit_eq_zero_iff`). Turns that did no work do
  not count at all: the credit of an interval is the credit of its turns that did work
  (`credit_filter_worked`), inserting such a turn anywhere, with any intent, changes nothing
  (`credit_insert_idle`), and without any turn that did work the credit is `0` (`credit_of_idle`).
  Nor does a turn that did work with no stated intent, such as all-zero weights: inserting it
  anywhere changes nothing either (`credit_insert_unstated`). A root that no turn that did work
  intended gets no credit (`credit_eq_zero_of_unintended`).
* Bounds. For `d ∈ [0, 1]` and valid credits (nonnegative, total at most `1`), levels in `[0, 1]`
  stay in `[0, 1]`, and a total of at most `1` stays at most `1`, after every pass
  (`tankRun_mem_unit`, `tankRun_sum_le`, `tankRun_bounds`, `godelclaw_tank_bounds`).
* Unserved roots drain. A root with credit `0` at each of `n` passes holds exactly `d ^ n` times its
  start (`tankRun_unserved`), and for `d < 1` it tends to `0` (`tankRun_unserved_tendsto_zero`).
  Under godelclaw's passes, a root that no turn that did work intended drains like `(49/50) ^ n`
  (`godelclaw_unintended_drains`, `godelclaw_unintended_tendsto`).
* Served roots keep a floor. A root with credit at least `c₀` at each of `n` passes holds at least
  `d ^ n * ℓ₀ + (1 - d ^ n) * c₀` (`tankRun_floor`, `godelclaw_served_floor`). It never falls below
  `c₀` if it starts at or above it (`tankRun_ge_of_start`), and for `d < 1` it is eventually above
  `c₀ - ε` for every `ε > 0` (`tankRun_eventually_ge`, `godelclaw_served_eventually`).
* Monotonicity. More credit to a root, or a higher start, never gives it a lower level, after one
  pass or after `n` (`tankStep_mono`, `tankRun_mono`, `godelclaw_mono`). A root's level depends
  only on its own start and its own credits (`tankRun_congr`).
* Idle passes. A pass over an interval in which no turn did work is pure decay `ℓ ↦ d • ℓ`
  (`tankStep_idle`, `godelclaw_idle_pass`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.IntentionalGoalTanks

open Filter Topology
open Mettapedia.CognitiveArchitecture.GoalAttention (run)

variable {ι : Type*}

/-! ## Turns -/

/-- A turn: whether it did work, and the intent the agent stated. -/
structure Turn (ι : Type*) where
  /-- Whether the turn did work. -/
  worked : Bool
  /-- The stated intent, a weight for every root. -/
  intent : ι → ℝ

/-- The intents of the turns of an interval that did work, in order. -/
def workedIntents (ts : List (Turn ι)) : List (ι → ℝ) :=
  (ts.filter (·.worked)).map (·.intent)

theorem mem_workedIntents {ts : List (Turn ι)} {v : ι → ℝ} :
    v ∈ workedIntents ts ↔ ∃ t ∈ ts, t.worked = true ∧ t.intent = v := by
  simp only [workedIntents, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨t, ⟨ht, h1⟩, rfl⟩
    exact ⟨t, ht, h1, rfl⟩
  · rintro ⟨t, ht, h1, rfl⟩
    exact ⟨t, ⟨ht, h1⟩, rfl⟩

/-! ## Normalization and credit -/

section Credit

variable [Fintype ι]

/-- The normalized intent: `v` divided by its total when that is positive, and `0` otherwise. -/
noncomputable def normalize (v : ι → ℝ) (g : ι) : ℝ :=
  if 0 < ∑ x, v x then v g / ∑ x, v x else 0

theorem normalize_of_pos {v : ι → ℝ} (h : 0 < ∑ x, v x) (g : ι) :
    normalize v g = v g / ∑ x, v x :=
  ite_eq_left h

theorem normalize_of_not_pos {v : ι → ℝ} (h : ¬ 0 < ∑ x, v x) (g : ι) : normalize v g = 0 :=
  ite_eq_right h

/-- **Normalization is nonnegative**, for a nonnegative intent. -/
theorem normalize_nonneg {v : ι → ℝ} (hv : ∀ x, 0 ≤ v x) (g : ι) : 0 ≤ normalize v g := by
  unfold normalize
  split_ifs with h
  · exact div_nonneg (hv g) h.le
  · exact le_rfl

theorem sum_normalize_of_pos {v : ι → ℝ} (h : 0 < ∑ x, v x) : ∑ g, normalize v g = 1 := by
  simp only [normalize_of_pos h]
  rw [← Finset.sum_div, div_self h.ne']

theorem sum_normalize_of_not_pos {v : ι → ℝ} (h : ¬ 0 < ∑ x, v x) :
    ∑ g, normalize v g = 0 := by
  simp only [normalize_of_not_pos h, Finset.sum_const_zero]

theorem sum_normalize_le_one (v : ι → ℝ) : ∑ g, normalize v g ≤ 1 := by
  by_cases h : 0 < ∑ x, v x
  · rw [sum_normalize_of_pos h]
  · rw [sum_normalize_of_not_pos h]
    exact zero_le_one

theorem sum_normalize_nonneg (v : ι → ℝ) : 0 ≤ ∑ g, normalize v g := by
  by_cases h : 0 < ∑ x, v x
  · rw [sum_normalize_of_pos h]
    exact zero_le_one
  · rw [sum_normalize_of_not_pos h]

/-- A nonnegative intent is zero exactly when its total is. -/
theorem intent_sum_eq_zero_iff {v : ι → ℝ} (hv : ∀ x, 0 ≤ v x) : ∑ x, v x = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext x
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hv y).1 h x (Finset.mem_univ x)
  · rintro rfl
    simp

/-- **Normalization.** A nonnegative intent normalizes to a total of `1`, or of `0` exactly when
its own total is `0`. -/
theorem sum_normalize {v : ι → ℝ} (hv : ∀ x, 0 ≤ v x) :
    ∑ g, normalize v g = if ∑ x, v x = 0 then 0 else 1 := by
  split_ifs with h
  · exact sum_normalize_of_not_pos (by rw [h]; exact lt_irrefl 0)
  · exact sum_normalize_of_pos ((Finset.sum_nonneg fun x _ => hv x).lt_of_ne (Ne.symm h))

theorem sum_normalize_eq_zero_iff {v : ι → ℝ} (hv : ∀ x, 0 ≤ v x) :
    ∑ g, normalize v g = 0 ↔ ∑ x, v x = 0 := by
  rw [sum_normalize hv]
  split_ifs with h <;> simp [h]

theorem sum_normalize_eq_one_iff {v : ι → ℝ} (hv : ∀ x, 0 ≤ v x) :
    ∑ g, normalize v g = 1 ↔ v ≠ 0 := by
  rw [sum_normalize hv, ne_eq, ← intent_sum_eq_zero_iff hv]
  split_ifs with h <;> simp [h]

/-- The intents of the turns of an interval that did work and stated an intent, one of positive
total, in order. -/
noncomputable def statedIntents (ts : List (Turn ι)) : List (ι → ℝ) :=
  (workedIntents ts).filter fun v => 0 < ∑ x, v x

theorem mem_statedIntents {ts : List (Turn ι)} {v : ι → ℝ} :
    v ∈ statedIntents ts ↔ ∃ t ∈ ts, t.worked = true ∧ t.intent = v ∧ 0 < ∑ x, v x := by
  simp only [statedIntents, List.mem_filter, decide_eq_true_eq, mem_workedIntents]
  constructor
  · rintro ⟨⟨t, ht, h1, rfl⟩, hpos⟩
    exact ⟨t, ht, h1, rfl, hpos⟩
  · rintro ⟨t, ht, h1, rfl, hpos⟩
    exact ⟨⟨t, ht, h1, rfl⟩, hpos⟩

theorem statedIntents_eq_nil {ts : List (Turn ι)} :
    statedIntents ts = [] ↔ ∀ t ∈ ts, t.worked = true → ¬ 0 < ∑ x, t.intent x := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h t ht h1 hpos
    exact h t.intent (mem_statedIntents.2 ⟨t, ht, h1, rfl, hpos⟩)
  · intro h v hv
    obtain ⟨t, ht, h1, rfl, hpos⟩ := mem_statedIntents.1 hv
    exact h t ht h1 hpos

/-- The credit of an interval of turns: the average of the normalized intents over its turns that
did work and stated an intent, one of positive total. With no such turn the sum and the count are
both `0`, and so is the credit. -/
noncomputable def credit (ts : List (Turn ι)) (g : ι) : ℝ :=
  ((statedIntents ts).map fun v => normalize v g).sum / (statedIntents ts).length

/-- **Credit is nonnegative**, for nonnegative intents. -/
theorem credit_nonneg {ts : List (Turn ι)} (hts : ∀ t ∈ ts, ∀ x, 0 ≤ t.intent x) (g : ι) :
    0 ≤ credit ts g := by
  unfold credit
  refine div_nonneg (List.sum_nonneg fun a ha => ?_) (Nat.cast_nonneg _)
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
  obtain ⟨t, ht, -, rfl, -⟩ := mem_statedIntents.1 hv
  exact normalize_nonneg (hts t ht) g

private theorem sum_list_sum_comm (L : List (ι → ℝ)) (f : (ι → ℝ) → ι → ℝ) :
    ∑ g, (L.map fun v => f v g).sum = (L.map fun v => ∑ g, f v g).sum := by
  induction L with
  | nil => simp
  | cons v L ih => simp [Finset.sum_add_distrib, ih]

/-- Every stated intent normalizes to a total of `1`, so the credit's total is the number of
stated intents divided by itself. -/
private theorem sum_credit_eq (ts : List (Turn ι)) :
    ∑ g, credit ts g = ((statedIntents ts).length : ℝ) / (statedIntents ts).length := by
  simp only [credit]
  rw [← Finset.sum_div, sum_list_sum_comm]
  have h : ((statedIntents ts).map fun v => ∑ g, normalize v g) =
      (statedIntents ts).map fun _ => (1 : ℝ) :=
    List.map_congr_left fun v hv => by
      obtain ⟨t, -, -, rfl, hpos⟩ := mem_statedIntents.1 hv
      exact sum_normalize_of_pos hpos
  rw [h]
  simp

/-- **Full credit.** When some turn that did work stated an intent, one of positive total, the
credit's total is `1`. -/
theorem sum_credit_of_stated {ts : List (Turn ι)}
    (h : ∃ t ∈ ts, t.worked = true ∧ 0 < ∑ x, t.intent x) : ∑ g, credit ts g = 1 := by
  obtain ⟨t, ht, h1, hpos⟩ := h
  have hne : statedIntents ts ≠ [] :=
    List.ne_nil_of_mem (mem_statedIntents.2 ⟨t, ht, h1, rfl, hpos⟩)
  rw [sum_credit_eq, div_self]
  exact Nat.cast_ne_zero.2 fun h0 => hne (List.length_eq_zero_iff.1 h0)

/-- **No stated intent, no credit.** When no turn that did work stated an intent, the credit is
`0`. -/
theorem credit_of_unstated {ts : List (Turn ι)}
    (h : ∀ t ∈ ts, t.worked = true → ¬ 0 < ∑ x, t.intent x) : credit ts = 0 := by
  funext g
  simp [credit, statedIntents_eq_nil.2 h]

/-- **The credit's total is at most `1`.** -/
theorem sum_credit_le (ts : List (Turn ι)) : ∑ g, credit ts g ≤ 1 := by
  by_cases h : ∃ t ∈ ts, t.worked = true ∧ 0 < ∑ x, t.intent x
  · exact (sum_credit_of_stated h).le
  · rw [credit_of_unstated fun t ht h1 hpos => h ⟨t, ht, h1, hpos⟩]
    simp

/-- A nonnegative intent has a positive total exactly when it is nonzero. -/
theorem intent_sum_pos_iff {v : ι → ℝ} (hv : ∀ x, 0 ≤ v x) : 0 < ∑ x, v x ↔ v ≠ 0 := by
  rw [ne_eq, ← intent_sum_eq_zero_iff hv]
  exact ⟨fun h => h.ne', fun h => (Finset.sum_nonneg fun x _ => hv x).lt_of_ne (Ne.symm h)⟩

/-- **Credit total.** For nonnegative intents, the credit's total is `1` exactly when some turn
that did work has a nonzero intent. -/
theorem sum_credit_eq_one_iff {ts : List (Turn ι)} (hts : ∀ t ∈ ts, ∀ x, 0 ≤ t.intent x) :
    ∑ g, credit ts g = 1 ↔ ∃ t ∈ ts, t.worked = true ∧ t.intent ≠ 0 := by
  constructor
  · intro h
    by_contra hno
    have h0 : credit ts = 0 := credit_of_unstated fun t ht h1 hpos =>
      hno ⟨t, ht, h1, (intent_sum_pos_iff (hts t ht)).1 hpos⟩
    rw [h0] at h
    simp at h
  · rintro ⟨t, ht, h1, hne⟩
    exact sum_credit_of_stated ⟨t, ht, h1, (intent_sum_pos_iff (hts t ht)).2 hne⟩

/-- **Credit total, otherwise.** For nonnegative intents, the credit's total is `0` exactly when
every turn that did work has the zero intent. -/
theorem sum_credit_eq_zero_iff {ts : List (Turn ι)} (hts : ∀ t ∈ ts, ∀ x, 0 ≤ t.intent x) :
    ∑ g, credit ts g = 0 ↔ ∀ t ∈ ts, t.worked = true → t.intent = 0 := by
  constructor
  · intro h t ht h1
    by_contra hne
    rw [sum_credit_of_stated ⟨t, ht, h1, (intent_sum_pos_iff (hts t ht)).2 hne⟩] at h
    exact one_ne_zero h
  · intro h
    rw [credit_of_unstated fun t ht h1 hpos =>
      (intent_sum_pos_iff (hts t ht)).1 hpos (h t ht h1)]
    simp

/-- **Turns that did no work do not count.** The credit of an interval is the credit of its turns
that did work. -/
theorem credit_filter_worked (ts : List (Turn ι)) :
    credit (ts.filter (·.worked)) = credit ts := by
  have h : statedIntents (ts.filter (·.worked)) = statedIntents ts := by
    simp [statedIntents, workedIntents, List.filter_filter]
  funext g
  simp only [credit, h]

/-- Inserting a turn that did no work anywhere in an interval, whatever its intent, leaves the
credit unchanged. -/
theorem credit_insert_idle (ts ts' : List (Turn ι)) (v : ι → ℝ) :
    credit (ts ++ ⟨false, v⟩ :: ts') = credit (ts ++ ts') := by
  have h : statedIntents (ts ++ ⟨false, v⟩ :: ts') = statedIntents (ts ++ ts') := by
    simp [statedIntents, workedIntents, List.filter_append]
  funext g
  simp only [credit, h]

/-- **Work with no stated intent neither feeds nor dilutes.** Inserting a turn that did work but
stated no intent, its weights of total at most `0` (all zero, for nonnegative weights), anywhere
in an interval leaves the credit unchanged. -/
theorem credit_insert_unstated (ts ts' : List (Turn ι)) {v : ι → ℝ} (hv : ¬ 0 < ∑ x, v x) :
    credit (ts ++ ⟨true, v⟩ :: ts') = credit (ts ++ ts') := by
  have h : statedIntents (ts ++ ⟨true, v⟩ :: ts') = statedIntents (ts ++ ts') := by
    simp [statedIntents, workedIntents, List.filter_append, hv]
  funext g
  simp only [credit, h]

/-- Without any turn that did work, the credit is `0`. -/
theorem credit_of_idle {ts : List (Turn ι)} (h : ∀ t ∈ ts, t.worked = false) : credit ts = 0 :=
  credit_of_unstated fun t ht h1 => absurd ((h t ht).symm.trans h1) Bool.false_ne_true

/-- A root that no turn that did work intended gets no credit. -/
theorem credit_eq_zero_of_unintended {ts : List (Turn ι)} {g : ι}
    (h : ∀ t ∈ ts, t.worked = true → t.intent g = 0) : credit ts g = 0 := by
  have hsum : ((statedIntents ts).map fun v => normalize v g).sum = 0 := by
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
    obtain ⟨t, ht, h1, rfl, -⟩ := mem_statedIntents.1 hv
    simp [normalize, h t ht h1]
  rw [credit, hsum, zero_div]

/-- One turn that did work credits its normalized intent. -/
theorem credit_single (v : ι → ℝ) : credit [⟨true, v⟩] = normalize v := by
  funext g
  by_cases hv : 0 < ∑ x, v x
  · simp [credit, statedIntents, workedIntents, hv]
  · simp [credit, statedIntents, workedIntents, hv, normalize_of_not_pos hv]

/-- A valid credit: nonnegative, with total at most `1`. -/
def ValidCredit (c : ι → ℝ) : Prop := (∀ x, 0 ≤ c x) ∧ ∑ x, c x ≤ 1

theorem ValidCredit.le_one {c : ι → ℝ} (hc : ValidCredit c) (x : ι) : c x ≤ 1 :=
  (Finset.single_le_sum (fun y _ => hc.1 y) (Finset.mem_univ x)).trans hc.2

/-- **The credit of an interval is valid**, for nonnegative intents. -/
theorem credit_valid {ts : List (Turn ι)} (hts : ∀ t ∈ ts, ∀ x, 0 ≤ t.intent x) :
    ValidCredit (credit ts) :=
  ⟨credit_nonneg hts, sum_credit_le ts⟩

end Credit

/-! ## Tanks -/

/-- One pass: each tank keeps the fraction `d` of its level and takes the rest from its credit
`c`. -/
def tankStep (d : ℝ) (c ℓ : ι → ℝ) : ι → ℝ := d • ℓ + (1 - d) • c

@[simp] theorem tankStep_apply (d : ℝ) (c ℓ : ι → ℝ) (g : ι) :
    tankStep d c ℓ g = d * ℓ g + (1 - d) * c g := rfl

/-- Tank levels after `n` passes from `ℓ`, pass `k` taking the credit `c k`. -/
def tankRun (d : ℝ) (c : ℕ → ι → ℝ) : ℕ → (ι → ℝ) → ι → ℝ := run (tankStep d) c

@[simp] theorem tankRun_zero (d : ℝ) (c : ℕ → ι → ℝ) (ℓ : ι → ℝ) : tankRun d c 0 ℓ = ℓ := rfl

@[simp] theorem tankRun_succ (d : ℝ) (c : ℕ → ι → ℝ) (n : ℕ) (ℓ : ι → ℝ) :
    tankRun d c (n + 1) ℓ = tankStep d (c n) (tankRun d c n ℓ) := rfl

/-! ## Bounds -/

/-- For `d ∈ [0, 1]`, a pass keeps a level in `[0, 1]` when the credit is in `[0, 1]`. -/
theorem tankStep_mem_unit {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {c ℓ : ι → ℝ} {g : ι}
    (hc0 : 0 ≤ c g) (hc1 : c g ≤ 1) (hℓ0 : 0 ≤ ℓ g) (hℓ1 : ℓ g ≤ 1) :
    0 ≤ tankStep d c ℓ g ∧ tankStep d c ℓ g ≤ 1 := by
  have h1d : 0 ≤ 1 - d := sub_nonneg.2 hd1
  rw [tankStep_apply]
  exact ⟨add_nonneg (mul_nonneg hd0 hℓ0) (mul_nonneg h1d hc0),
    by nlinarith [mul_le_mul_of_nonneg_left hℓ1 hd0, mul_le_mul_of_nonneg_left hc1 h1d]⟩

section Finite

variable [Fintype ι]

/-- A pass takes the total to `d` times the old total plus `1 - d` times the credit's total. -/
theorem sum_tankStep (d : ℝ) (c ℓ : ι → ℝ) :
    ∑ x, tankStep d c ℓ x = d * ∑ x, ℓ x + (1 - d) * ∑ x, c x := by
  simp only [tankStep_apply, Finset.sum_add_distrib, Finset.mul_sum]

theorem tankStep_sum_le {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {c ℓ : ι → ℝ}
    (hc : ∑ x, c x ≤ 1) (hℓ : ∑ x, ℓ x ≤ 1) : ∑ x, tankStep d c ℓ x ≤ 1 := by
  rw [sum_tankStep]
  nlinarith [mul_le_mul_of_nonneg_left hℓ hd0, mul_le_mul_of_nonneg_left hc (sub_nonneg.2 hd1)]

/-- **Bounds for runs.** For `d ∈ [0, 1]` and valid credits, levels that start in `[0, 1]` stay
in `[0, 1]` after every pass. -/
theorem tankRun_mem_unit {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {c : ℕ → ι → ℝ}
    (hc : ∀ k, ValidCredit (c k)) {ℓ : ι → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x ∧ ℓ x ≤ 1) (n : ℕ) (x : ι) :
    0 ≤ tankRun d c n ℓ x ∧ tankRun d c n ℓ x ≤ 1 := by
  induction n generalizing x with
  | zero => exact hℓ x
  | succ n ih =>
    rw [tankRun_succ]
    exact tankStep_mem_unit hd0 hd1 ((hc n).1 x) ((hc n).le_one x) (ih x).1 (ih x).2

/-- **Total bound for runs.** For `d ∈ [0, 1]` and credits of total at most `1`, a total of at
most `1` stays at most `1` after every pass. -/
theorem tankRun_sum_le {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {c : ℕ → ι → ℝ}
    (hc : ∀ k, ∑ x, c k x ≤ 1) {ℓ : ι → ℝ} (hℓ : ∑ x, ℓ x ≤ 1) (n : ℕ) :
    ∑ x, tankRun d c n ℓ x ≤ 1 := by
  induction n with
  | zero => exact hℓ
  | succ n ih =>
    rw [tankRun_succ]
    exact tankStep_sum_le hd0 hd1 (hc n) ih

/-- **Bounds.** For `d ∈ [0, 1]` and valid credits, levels in `[0, 1]` with total at most `1`
stay so after every pass. -/
theorem tankRun_bounds {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {c : ℕ → ι → ℝ}
    (hc : ∀ k, ValidCredit (c k)) {ℓ : ι → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x ∧ ℓ x ≤ 1)
    (hs : ∑ x, ℓ x ≤ 1) (n : ℕ) :
    (∀ x, 0 ≤ tankRun d c n ℓ x ∧ tankRun d c n ℓ x ≤ 1) ∧ ∑ x, tankRun d c n ℓ x ≤ 1 :=
  ⟨tankRun_mem_unit hd0 hd1 hc hℓ n, tankRun_sum_le hd0 hd1 (fun k => (hc k).2) hs n⟩

end Finite

/-! ## Unserved roots drain -/

/-- **Unserved roots drain.** A root with credit `0` at each of `n` passes holds exactly `d ^ n`
times its start. -/
theorem tankRun_unserved {d : ℝ} {c : ℕ → ι → ℝ} {g : ι} {n : ℕ} (hc : ∀ k < n, c k g = 0)
    (ℓ : ι → ℝ) : tankRun d c n ℓ g = d ^ n * ℓ g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tankRun_succ, tankStep_apply, ih fun k hk => hc k (Nat.lt_succ_of_lt hk),
      hc n (Nat.lt_succ_self n), pow_succ]
    ring

/-- **Unserved roots drain to zero.** For `d ∈ [0, 1)`, a root that never gets credit tends to
`0`. -/
theorem tankRun_unserved_tendsto_zero {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) {c : ℕ → ι → ℝ}
    {g : ι} (hc : ∀ k, c k g = 0) (ℓ : ι → ℝ) :
    Tendsto (fun n => tankRun d c n ℓ g) atTop (𝓝 0) := by
  have h : (fun n => tankRun d c n ℓ g) = fun n => d ^ n * ℓ g :=
    funext fun n => tankRun_unserved (fun k _ => hc k) ℓ
  rw [h]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const (ℓ g)

/-! ## Served roots keep a floor -/

/-- **Served roots keep a floor.** For `d ∈ [0, 1]`, a root with credit at least `c₀` at each of
`n` passes holds at least `d ^ n * ℓ₀ + (1 - d ^ n) * c₀`, where `ℓ₀` is its start. -/
theorem tankRun_floor {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {c : ℕ → ι → ℝ} {g : ι} {c₀ : ℝ}
    {n : ℕ} (hc : ∀ k < n, c₀ ≤ c k g) (ℓ : ι → ℝ) :
    d ^ n * ℓ g + (1 - d ^ n) * c₀ ≤ tankRun d c n ℓ g := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih fun k hk => hc k (Nat.lt_succ_of_lt hk)
    rw [tankRun_succ, tankStep_apply]
    calc d ^ (n + 1) * ℓ g + (1 - d ^ (n + 1)) * c₀
        = d * (d ^ n * ℓ g + (1 - d ^ n) * c₀) + (1 - d) * c₀ := by ring
      _ ≤ d * tankRun d c n ℓ g + (1 - d) * c n g :=
          add_le_add (mul_le_mul_of_nonneg_left ih' hd0)
            (mul_le_mul_of_nonneg_left (hc n (Nat.lt_succ_self n)) (sub_nonneg.2 hd1))

/-- A root that starts at or above `c₀` and gets credit at least `c₀` at every pass never falls
below `c₀`. -/
theorem tankRun_ge_of_start {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {c : ℕ → ι → ℝ} {g : ι}
    {c₀ : ℝ} {n : ℕ} (hc : ∀ k < n, c₀ ≤ c k g) {ℓ : ι → ℝ} (hℓ : c₀ ≤ ℓ g) :
    c₀ ≤ tankRun d c n ℓ g := by
  refine le_trans ?_ (tankRun_floor hd0 hd1 hc ℓ)
  nlinarith [mul_le_mul_of_nonneg_left hℓ (pow_nonneg hd0 n)]

/-- **Served roots keep a floor, in the limit.** For `d ∈ [0, 1)`, a root with credit at least
`c₀` at every pass is eventually above `c₀ - ε`, for every `ε > 0`. -/
theorem tankRun_eventually_ge {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) {c : ℕ → ι → ℝ} {g : ι}
    {c₀ : ℝ} (hc : ∀ k, c₀ ≤ c k g) (ℓ : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, c₀ - ε ≤ tankRun d c n ℓ g := by
  have hlim : Tendsto (fun n : ℕ => d ^ n * (ℓ g - c₀)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const (ℓ g - c₀)
  filter_upwards [hlim.eventually (lt_mem_nhds (neg_lt_zero.2 hε))] with n hn
  have hf := tankRun_floor (n := n) hd0 hd1.le (fun k _ => hc k) ℓ
  nlinarith [hf, hn]

/-! ## Monotonicity -/

/-- **Monotonicity of a pass.** For `d ∈ [0, 1]`, more credit to a root, or a higher start, never
gives it a lower level. -/
theorem tankStep_mono {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {c c' ℓ ℓ' : ι → ℝ} {g : ι}
    (hc : c g ≤ c' g) (hℓ : ℓ g ≤ ℓ' g) : tankStep d c ℓ g ≤ tankStep d c' ℓ' g := by
  simp only [tankStep_apply]
  exact add_le_add (mul_le_mul_of_nonneg_left hℓ hd0)
    (mul_le_mul_of_nonneg_left hc (sub_nonneg.2 hd1))

/-- **Monotonicity of runs.** For `d ∈ [0, 1]`, more credit to a root at each of `n` passes, or a
higher start, never gives it a lower level after them. -/
theorem tankRun_mono {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {c c' : ℕ → ι → ℝ} {ℓ ℓ' : ι → ℝ}
    {g : ι} {n : ℕ} (hc : ∀ k < n, c k g ≤ c' k g) (hℓ : ℓ g ≤ ℓ' g) :
    tankRun d c n ℓ g ≤ tankRun d c' n ℓ' g := by
  induction n with
  | zero => exact hℓ
  | succ n ih =>
    rw [tankRun_succ, tankRun_succ]
    exact tankStep_mono hd0 hd1 (hc n (Nat.lt_succ_self n))
      (ih fun k hk => hc k (Nat.lt_succ_of_lt hk))

/-- **Roots do not interact.** A root's level depends only on its own start and its own
credits. -/
theorem tankRun_congr {d : ℝ} {c c' : ℕ → ι → ℝ} {ℓ ℓ' : ι → ℝ} {g : ι} {n : ℕ}
    (hc : ∀ k < n, c k g = c' k g) (hℓ : ℓ g = ℓ' g) :
    tankRun d c n ℓ g = tankRun d c' n ℓ' g := by
  induction n with
  | zero => exact hℓ
  | succ n ih =>
    rw [tankRun_succ, tankRun_succ, tankStep_apply, tankStep_apply,
      ih fun k hk => hc k (Nat.lt_succ_of_lt hk), hc n (Nat.lt_succ_self n)]

/-! ## Idle passes and godelclaw's kernel -/

section Intervals

variable [Fintype ι]

/-- **Idle passes.** A pass over an interval in which no turn did work is pure decay. -/
theorem tankStep_idle (d : ℝ) {ts : List (Turn ι)} (h : ∀ t ∈ ts, t.worked = false)
    (ℓ : ι → ℝ) : tankStep d (credit ts) ℓ = d • ℓ := by
  rw [credit_of_idle h, tankStep, smul_zero, add_zero]

/-- godelclaw's pass over an interval of turns: decay `49/50`, credit from the interval. -/
noncomputable def godelclawTankPass (ts : List (Turn ι)) (ℓ : ι → ℝ) : ι → ℝ :=
  tankStep (49 / 50) (credit ts) ℓ

/-- `n` of godelclaw's passes, pass `k` over the interval `I k`. -/
noncomputable def godelclawTankRun (I : ℕ → List (Turn ι)) : ℕ → (ι → ℝ) → ι → ℝ :=
  tankRun (49 / 50) fun k => credit (I k)

/-- godelclaw's passes keep every level in `[0, 1]` and the total at most `1`, for nonnegative
intents. -/
theorem godelclaw_tank_bounds {I : ℕ → List (Turn ι)}
    (hI : ∀ k, ∀ t ∈ I k, ∀ x, 0 ≤ t.intent x) {ℓ : ι → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x ∧ ℓ x ≤ 1)
    (hs : ∑ x, ℓ x ≤ 1) (n : ℕ) :
    (∀ x, 0 ≤ godelclawTankRun I n ℓ x ∧ godelclawTankRun I n ℓ x ≤ 1) ∧
      ∑ x, godelclawTankRun I n ℓ x ≤ 1 :=
  tankRun_bounds (by norm_num) (by norm_num) (fun k => credit_valid (hI k)) hℓ hs n

/-- godelclaw's pass over an interval in which no turn did work is decay by `49/50`. -/
theorem godelclaw_idle_pass {ts : List (Turn ι)} (h : ∀ t ∈ ts, t.worked = false) (ℓ : ι → ℝ) :
    godelclawTankPass ts ℓ = (49 / 50 : ℝ) • ℓ :=
  tankStep_idle _ h ℓ

/-- Under godelclaw's passes, a root that no turn that did work intended at each of `n` passes
holds exactly `(49/50) ^ n` times its start. -/
theorem godelclaw_unintended_drains {I : ℕ → List (Turn ι)} {g : ι} {n : ℕ}
    (hI : ∀ k < n, ∀ t ∈ I k, t.worked = true → t.intent g = 0) (ℓ : ι → ℝ) :
    godelclawTankRun I n ℓ g = (49 / 50) ^ n * ℓ g :=
  tankRun_unserved (fun k hk => credit_eq_zero_of_unintended (hI k hk)) ℓ

/-- Under godelclaw's passes, a root that no turn that did work ever intends drains to `0`. -/
theorem godelclaw_unintended_tendsto {I : ℕ → List (Turn ι)} {g : ι}
    (hI : ∀ k, ∀ t ∈ I k, t.worked = true → t.intent g = 0) (ℓ : ι → ℝ) :
    Tendsto (fun n => godelclawTankRun I n ℓ g) atTop (𝓝 0) :=
  tankRun_unserved_tendsto_zero (by norm_num) (by norm_num)
    (fun k => credit_eq_zero_of_unintended (hI k)) ℓ

/-- Under godelclaw's passes, a root with credit at least `c₀` at each of `n` passes holds at
least `(49/50) ^ n * ℓ₀ + (1 - (49/50) ^ n) * c₀`. -/
theorem godelclaw_served_floor {I : ℕ → List (Turn ι)} {g : ι} {c₀ : ℝ} {n : ℕ}
    (hc : ∀ k < n, c₀ ≤ credit (I k) g) (ℓ : ι → ℝ) :
    (49 / 50) ^ n * ℓ g + (1 - (49 / 50) ^ n) * c₀ ≤ godelclawTankRun I n ℓ g :=
  tankRun_floor (by norm_num) (by norm_num) hc ℓ

/-- Under godelclaw's passes, a root with credit at least `c₀` at every pass is eventually above
`c₀ - ε`, for every `ε > 0`. -/
theorem godelclaw_served_eventually {I : ℕ → List (Turn ι)} {g : ι} {c₀ : ℝ}
    (hc : ∀ k, c₀ ≤ credit (I k) g) (ℓ : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, c₀ - ε ≤ godelclawTankRun I n ℓ g :=
  tankRun_eventually_ge (by norm_num) (by norm_num) hc ℓ hε

/-- Under godelclaw's passes, more credit to a root, or a higher start, never gives it a lower
level. -/
theorem godelclaw_mono {I I' : ℕ → List (Turn ι)} {ℓ ℓ' : ι → ℝ} {g : ι} {n : ℕ}
    (hc : ∀ k < n, credit (I k) g ≤ credit (I' k) g) (hℓ : ℓ g ≤ ℓ' g) :
    godelclawTankRun I n ℓ g ≤ godelclawTankRun I' n ℓ' g :=
  tankRun_mono (by norm_num) (by norm_num) hc hℓ

end Intervals

end Mettapedia.CognitiveArchitecture.IntentionalGoalTanks
