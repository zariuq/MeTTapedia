module

public import Mettapedia.CognitiveArchitecture.SchematicEvidence
public import Mettapedia.CognitiveArchitecture.IntentionalGoalTanks
public import Mettapedia.PLN.Evidence.WeightedEvidence
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# How much recent work helped a goal

An agent works in stretches. At the end of one it may say which goals the stretch was for and
whether it helped them: yes, partly, no, or not yet. Every goal keeps two fading numbers, how much
helped and how much was counted. Its level is the ratio of the two, and unknown before the first
result (`Tally`, `report`, `level`).

This is the strength of a cognitive schematic "in this context, this action leads to this goal"
(Goertzel, Pennachin and Geisweiller, *Engineering General Intelligence*, Part 1, sections 2.5 and
2.6), read in two ways from one record. Weighted by similarity to the present occasion, the record
gives the forecast for an action. Weighted by recency over everything done, it gives the level.

* The level is the average of the results that are known, recent results weighing more
  (`level_of_reports`). The pair of numbers is PLN evidence that fades (`tick_eq_fadeThenFuse`).
* It is the average of the strengths of everything done, each weighted by how much of the record it
  makes up, all under the same weights (`mean_eq_sum_share_mul_strength`).
* It errs by at most the dissimilarity of the recalled occasions plus the average error of their
  observed results (`mean_close`, which weights `SchematicEvidence.estimate_close`).
* If the wrong goal is named on a share `p` of the record's weight, it is off by at most `p`
  (`mean_relabel`).
* Nothing else moves the two numbers (`run_eq_known`): a result still to come, a report without new
  work and a report in which no result is known change nothing (`report_notYet`, `report_idle`,
  `contribution_eq_none`).
* Once work stops helping, the level halves within 35 counted stretches at the retention `49/50`
  (`level_halves`), because no more than 50 are ever counted (`counted_le`).
* A level fed by declarations is the same whether the work succeeded or failed, and a steady
  declaration is where it ends (`declared_blind`, `declared_tendsto`).

Whether an answer is true is an input. So is the choice of the goals that are named.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.OutcomeStrength

/-! ## Weighted averages of results -/

section Mean

variable {ι : Type}

/-- The average result of the recalled occasions under the given weights; unknown without weight. -/
def mean (recalled : Finset ι) (weight seen : ι → ℚ) : Option ℚ :=
  if ∑ i ∈ recalled, weight i = 0 then none
  else some ((∑ i ∈ recalled, weight i * seen i) / ∑ i ∈ recalled, weight i)

/-- Equal weights give the plain average of `SchematicEvidence`. -/
theorem mean_one (recalled : Finset ι) (seen : ι → ℚ) :
    mean recalled (fun _ => 1) seen = SchematicEvidence.estimate recalled seen := by
  have card : ∑ _i ∈ recalled, (1 : ℚ) = recalled.card := by simp
  simp only [mean, SchematicEvidence.estimate, card, one_mul, Nat.cast_eq_zero]

/-- An occasion of weight zero changes nothing. -/
theorem mean_insert_zero [DecidableEq ι] (recalled : Finset ι) (weight seen : ι → ℚ) (i : ι)
    (none : weight i = 0) : mean (insert i recalled) weight seen = mean recalled weight seen := by
  by_cases h : i ∈ recalled
  · rw [Finset.insert_eq_of_mem h]
  · simp [mean, Finset.sum_insert h, none]

/-- **One record, two readings.** Group the record by the kind of occasion, such as context and
action. The level is the average over kinds of the strength within each kind, weighted by the share
of the record that the kind makes up. -/
theorem mean_eq_sum_share_mul_strength {κ : Type} [Fintype κ] [DecidableEq κ] (kind : ι → κ)
    (recalled : Finset ι) (weight seen : ι → ℚ) (nonneg : ∀ i ∈ recalled, 0 ≤ weight i)
    (some_weight : ∑ i ∈ recalled, weight i ≠ 0) :
    mean recalled weight seen = some (∑ k,
      (∑ i ∈ recalled with kind i = k, weight i) / (∑ i ∈ recalled, weight i) *
        (mean {i ∈ recalled | kind i = k} weight seen).getD 0) := by
  rw [mean, ite_eq_right some_weight]
  congr 1
  rw [← Finset.sum_fiberwise recalled kind fun i => weight i * seen i, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : ∑ i ∈ recalled with kind i = k, weight i = 0
  · have zero : ∀ i ∈ {i ∈ recalled | kind i = k}, weight i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
        nonneg i (Finset.mem_filter.mp hi).1).mp h
    rw [Finset.sum_eq_zero fun i hi => by rw [zero i hi, zero_mul], h]
    simp
  · rw [mean, ite_eq_right h, Option.getD_some]
    field_simp

variable {C : Type}

/-- **How far off a level or forecast can be.** Suppose every recalled occasion happened where the
true contribution differs from the present one by at most `r`, and the observation errors average
to at most `e` under the weights. Then the weighted average is within `r + e` of the truth here. -/
theorem mean_close (truth : C → ℚ) (here : C) (context : ι → C) (weight seen : ι → ℚ)
    {recalled : Finset ι} (nonneg : ∀ i ∈ recalled, 0 ≤ weight i)
    (some_weight : 0 < ∑ i ∈ recalled, weight i) {r e : ℚ}
    (similar : ∀ i ∈ recalled, |truth (context i) - truth here| ≤ r)
    (observed : |∑ i ∈ recalled, weight i * (seen i - truth (context i))| ≤
      (∑ i ∈ recalled, weight i) * e) :
    ∃ m, mean recalled weight seen = some m ∧ |m - truth here| ≤ r + e := by
  refine ⟨_, ite_eq_right some_weight.ne', ?_⟩
  have drift : |∑ i ∈ recalled, weight i * (truth (context i) - truth here)| ≤
      (∑ i ∈ recalled, weight i) * r := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [abs_mul, abs_of_nonneg (nonneg i hi)]
    exact mul_le_mul_of_nonneg_left (similar i hi) (nonneg i hi)
  have split : (∑ i ∈ recalled, weight i * seen i) / (∑ i ∈ recalled, weight i) - truth here =
      (∑ i ∈ recalled, weight i * (seen i - truth (context i)) +
        ∑ i ∈ recalled, weight i * (truth (context i) - truth here)) /
        ∑ i ∈ recalled, weight i := by
    rw [← Finset.sum_add_distrib, eq_div_iff some_weight.ne', sub_mul,
      div_mul_cancel₀ _ some_weight.ne', Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [split, abs_div, abs_of_pos some_weight, div_le_iff₀ some_weight]
  linarith [abs_add_le (∑ i ∈ recalled, weight i * (seen i - truth (context i)))
    (∑ i ∈ recalled, weight i * (truth (context i) - truth here))]

/-- **Wrong names.** Two readings of the same occasions, each between zero and one, that agree
outside a set `wrong` give averages that differ by at most the share of the weight on `wrong`. -/
theorem mean_relabel [DecidableEq ι] {recalled wrong : Finset ι} (weight seen seen' : ι → ℚ)
    (nonneg : ∀ i ∈ recalled, 0 ≤ weight i) (some_weight : 0 < ∑ i ∈ recalled, weight i)
    (sub : wrong ⊆ recalled) (agree : ∀ i ∈ recalled, i ∉ wrong → seen i = seen' i)
    (unit : ∀ i ∈ wrong, |seen i - seen' i| ≤ 1) :
    ∃ m m', mean recalled weight seen = some m ∧ mean recalled weight seen' = some m' ∧
      |m - m'| ≤ (∑ i ∈ wrong, weight i) / ∑ i ∈ recalled, weight i := by
  refine ⟨_, _, ite_eq_right some_weight.ne', ite_eq_right some_weight.ne', ?_⟩
  rw [← sub_div, abs_div, abs_of_pos some_weight]
  refine div_le_div_of_nonneg_right ?_ some_weight.le
  rw [← Finset.sum_sub_distrib,
    ← Finset.sum_subset sub fun i hi out => by rw [agree i hi out, sub_self]]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (nonneg i (sub hi))]
  exact mul_le_of_le_one_right (nonneg i (sub hi)) (unit i hi)

end Mean

/-! ## The record an agent keeps for one goal -/

/-- How much helped and how much was counted. -/
structure Tally where
  helped : ℚ
  counted : ℚ

/-- Nothing has been reported yet. -/
def Tally.empty : Tally := ⟨0, 0⟩

/-- Count one result: what was there fades by the retention `d`, the new result enters in full. -/
def tick (d : ℚ) (t : Tally) (c : ℚ) : Tally := ⟨d * t.helped + c, d * t.counted + 1⟩

/-- The share of recent work that helped the goal; unknown before the first result. -/
def level (t : Tally) : Option ℚ := if t.counted = 0 then none else some (t.helped / t.counted)

theorem level_empty : level .empty = none := rfl

/-! ### What a report says about a goal -/

section Reports

variable {G : Type}

/-- What a report says about the goal `g`. The report names some goals, each with its contribution
or, while the result is still to come, with `none`. For a goal it does not name, the stretch did
nothing (`some 0`), provided that the report knows the result for some goal at all. -/
def contribution [DecidableEq G] (said : List (G × Option ℚ)) (g : G) : Option ℚ :=
  match said.lookup g with
  | some answer => answer
  | none => if said.any fun a => a.2.isSome then some 0 else none

/-- Take in what a report says about a goal. `worked` tells whether there was work since the last
rest. -/
def report (d : ℚ) (worked : Bool) (t : Tally) (said : Option ℚ) : Tally :=
  match worked, said with
  | true, some c => tick d t c
  | _, _ => t

theorem report_notYet (d : ℚ) (worked : Bool) (t : Tally) : report d worked t none = t := by
  cases worked <;> rfl

/-- Without work since the last rest nothing is counted. An agent that clears the mark of work in
the step that counts a stretch therefore cannot count it again by repeating its report. -/
theorem report_idle (d : ℚ) (t : Tally) (said : Option ℚ) : report d false t said = t := rfl

/-- A report in which no result is known says nothing about any goal. -/
theorem contribution_eq_none [DecidableEq G] {said : List (G × Option ℚ)}
    (open_ : ∀ a ∈ said, a.2 = none) (g : G) : contribution said g = none := by
  have any : (said.any fun a => a.2.isSome) = false := by
    rw [List.any_eq_false]
    exact fun a ha => by simp [open_ a ha]
  unfold contribution
  split
  next answer h =>
    obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.mp h
    exact open_ (g, answer) (by simp)
  next => rw [any]; rfl

/-- **Each known result counts once, and nothing else does.** The tally after any list of reports is
the tally of the results that are known for stretches with work, in their order. -/
theorem run_eq_known (d : ℚ) (reports : List (Bool × Option ℚ)) (t : Tally) :
    reports.foldl (fun t r => report d r.1 t r.2) t =
      (reports.filterMap fun r => bif r.1 then r.2 else none).foldl (tick d) t := by
  induction reports generalizing t with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨worked, said⟩ := r
    cases worked <;> cases said <;> exact ih _

end Reports

/-! ### The level is the average result -/

section Level

variable {d : ℚ}

/-- The tally after counting the results `c 0`, …, `c (n - 1)`, the oldest first. -/
def tally (d : ℚ) (c : ℕ → ℚ) : ℕ → Tally
  | 0 => .empty
  | n + 1 => tick d (tally d c n) (c n)

/-- The two numbers are sums over the results, a result `k` steps old weighing `d ^ k`. -/
theorem tally_eq (d : ℚ) (c : ℕ → ℚ) (n : ℕ) :
    (tally d c n).helped = ∑ i ∈ Finset.range n, d ^ (n - 1 - i) * c i ∧
      (tally d c n).counted = ∑ i ∈ Finset.range n, d ^ (n - 1 - i) := by
  induction n with
  | zero => simp [tally, Tally.empty]
  | succ n ih =>
    have older : ∀ i ∈ Finset.range n, d ^ (n - i) = d * d ^ (n - 1 - i) := fun i hi => by
      rw [← pow_succ']
      congr 1
      have := Finset.mem_range.mp hi
      omega
    constructor
    · rw [tally, tick, ih.1, Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [older i hi, mul_assoc]
    · rw [tally, tick, ih.2, Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero]
      congr 1
      exact Finset.sum_congr rfl fun i hi => (older i hi).symm

/-- **The level is the average result**, recent results weighing more. -/
theorem level_of_results (d : ℚ) (c : ℕ → ℚ) (n : ℕ) :
    level (tally d c n) = mean (Finset.range n) (fun i => d ^ (n - 1 - i)) c := by
  rw [level, mean, (tally_eq d c n).1, (tally_eq d c n).2]

/-- Counting a list of results one by one gives the indexed tally of any sequence that begins with
that list. -/
theorem foldl_eq_tally (d : ℚ) (results : List ℚ) (c : ℕ → ℚ)
    (reads : ∀ i < results.length, results[i]? = some (c i)) :
    results.foldl (tick d) .empty = tally d c results.length := by
  induction results using List.reverseRecOn with
  | nil => rfl
  | append_singleton earlier last ih =>
    have here : last = c earlier.length := by simpa using reads earlier.length (by simp)
    have before : ∀ i < earlier.length, earlier[i]? = some (c i) := by
      intro i hi
      rw [← List.getElem?_append_left (l₂ := [last]) hi]
      exact reads i (by simp; omega)
    rw [List.foldl_append, List.length_append, List.length_singleton, tally, List.foldl_cons,
      List.foldl_nil, ih before, here]

/-- **From the reports to the average.** After any reports, the level is the average of the results
that were known for stretches with work, a result `k` known results old weighing `d ^ k`. -/
theorem level_of_reports (d : ℚ) (reports : List (Bool × Option ℚ)) :
    let known := reports.filterMap fun r => bif r.1 then r.2 else none
    level (reports.foldl (fun t r => report d r.1 t r.2) .empty) =
      mean (Finset.range known.length) (fun i => d ^ (known.length - 1 - i))
        (fun i => known[i]?.getD 0) := by
  intro known
  rw [run_eq_known, foldl_eq_tally d known (fun i => known[i]?.getD 0), level_of_results]
  intro i hi
  simp [List.getElem?_eq_getElem hi]

/-- No more than `1 / (1 - d)` stretches are ever counted. -/
theorem counted_le (hd0 : 0 ≤ d) (hd1 : d < 1) (c : ℕ → ℚ) (n : ℕ) :
    (tally d c n).counted ≤ 1 / (1 - d) := by
  have pos : 0 < 1 - d := sub_pos.mpr hd1
  induction n with
  | zero => simpa [tally, Tally.empty] using hd1.le
  | succ n ih =>
    rw [tally, tick]
    calc d * (tally d c n).counted + 1 ≤ d * (1 / (1 - d)) + 1 := by gcongr
      _ = 1 / (1 - d) := by field_simp; ring

/-- Results that did not help only fade what was there. -/
theorem tick_zero_iterate (d : ℚ) (n : ℕ) (t : Tally) :
    ((tick d · 0)^[n] t).helped = d ^ n * t.helped ∧
      ((tick d · 0)^[n] t).counted = d ^ n * t.counted + ∑ i ∈ Finset.range n, d ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', tick]
    refine ⟨by rw [ih.1, pow_succ]; ring, ?_⟩
    rw [ih.2, Finset.sum_range_succ', pow_succ, mul_add, Finset.mul_sum]
    simp only [pow_succ, pow_zero]
    have : ∀ i ∈ Finset.range n, d * d ^ i = d ^ i * d := fun i _ => mul_comm _ _
    rw [Finset.sum_congr rfl this]
    ring

/-- **Letting go.** With the retention `49/50`, a goal that work no longer helps has at most half
its level after 35 more counted stretches, provided no more than 50 were counted before; by
`counted_le` that always holds. -/
theorem level_halves (t : Tally) (helped : 0 ≤ t.helped) (some_counted : 0 < t.counted)
    (atMost : t.counted ≤ 50) :
    ∃ before after, level t = some before ∧ level ((tick (49 / 50) · 0)^[35] t) = some after ∧
      after ≤ before / 2 := by
  obtain ⟨h, w⟩ := tick_zero_iterate (49 / 50) 35 t
  have geo : ∑ i ∈ Finset.range 35, (49 / 50 : ℚ) ^ i = (1 - (49 / 50) ^ 35) * 50 := by
    rw [geom_sum_eq (by norm_num)]
    ring
  have half : (49 / 50 : ℚ) ^ 35 ≤ 1 / 2 := by norm_num
  have fade : (0 : ℚ) < (49 / 50) ^ 35 := by positivity
  have pos : 0 < (49 / 50 : ℚ) ^ 35 * t.counted + (1 - (49 / 50) ^ 35) * 50 := by
    have := mul_pos fade some_counted
    linarith
  refine ⟨_, _, ite_eq_right some_counted.ne', ite_eq_right (by rw [w, geo]; exact pos.ne'), ?_⟩
  rw [h, w, geo, div_div, div_le_div_iff₀ pos (by positivity)]
  have room : (49 / 50 : ℚ) ^ 35 * (t.counted * 2) ≤
      (49 / 50) ^ 35 * t.counted + (1 - (49 / 50) ^ 35) * 50 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left room helped]

end Level

/-! ### The pair is PLN evidence -/

section PLN

open PLN.Evidence PLN.Evidence.WeightedEvidence
open scoped ENNReal

/-- The tally as positive and negative evidence. -/
noncomputable def evidence (t : Tally) : WeightedEvidence :=
  ⟨ENNReal.ofReal t.helped, ENNReal.ofReal (t.counted - t.helped : ℚ)⟩

/-- Counting a result is the fade-then-fuse step of weighted PLN evidence: old evidence fades by the
retention, the new result enters with positive part `c` and negative part `1 - c`. -/
theorem tick_eq_fadeThenFuse {d c : ℚ} (hd : 0 ≤ d) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (t : Tally)
    (helped : 0 ≤ t.helped) (bounded : t.helped ≤ t.counted) :
    evidence (tick d t c) =
      fadeThenFuse (ENNReal.ofReal d) (evidence t)
        ⟨ENNReal.ofReal c, ENNReal.ofReal (1 - c : ℚ)⟩ := by
  have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : (0 : ℝ) ≤ t.helped := by exact_mod_cast helped
  have hc : (0 : ℝ) ≤ c := by exact_mod_cast hc0
  have hb : (0 : ℝ) ≤ ((t.counted - t.helped : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.mpr bounded
  have hn : (0 : ℝ) ≤ ((1 - c : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hc1
  apply BinaryEvidence.ext'
  · change ENNReal.ofReal ((d * t.helped + c : ℚ) : ℝ) =
      ENNReal.ofReal d * ENNReal.ofReal t.helped + ENNReal.ofReal c
    rw [← ENNReal.ofReal_mul hd', ← ENNReal.ofReal_add (mul_nonneg hd' ht) hc]
    push_cast
    rfl
  · change ENNReal.ofReal ((d * t.counted + 1 - (d * t.helped + c) : ℚ) : ℝ) =
      ENNReal.ofReal d * ENNReal.ofReal ((t.counted - t.helped : ℚ) : ℝ) +
        ENNReal.ofReal ((1 - c : ℚ) : ℝ)
    rw [← ENNReal.ofReal_mul hd', ← ENNReal.ofReal_add (mul_nonneg hd' hb) hn]
    congr 1
    push_cast
    ring

end PLN

/-! ### What a declared level cannot show -/

section Declared

open IntentionalGoalTanks Filter Topology

/-- **A declared level is blind to what came of the work.** After any number of stretches, each
declared as `v`, the declared level is the same whether every stretch helped or none did. The level
fed by results is one in the first case and zero in the second. -/
theorem declared_blind (v : ℝ) (n : ℕ) (ℓ : Unit → ℝ) :
    ∃ helped failed : ℕ → ℝ × ℚ,
      (∀ k, helped k = (v, 1)) ∧ (∀ k, failed k = (v, 0)) ∧
      tankRun (49 / 50) (fun k _ => (helped k).1) (n + 1) ℓ =
        tankRun (49 / 50) (fun k _ => (failed k).1) (n + 1) ℓ ∧
      level (tally (49 / 50) (fun k => (helped k).2) (n + 1)) = some 1 ∧
      level (tally (49 / 50) (fun k => (failed k).2) (n + 1)) = some 0 := by
  have pos : 0 < ∑ i ∈ Finset.range (n + 1), (49 / 50 : ℚ) ^ (n + 1 - 1 - i) :=
    Finset.sum_pos (fun i _ => by positivity) (by simp)
  refine ⟨fun _ => (v, 1), fun _ => (v, 0), fun _ => rfl, fun _ => rfl, rfl, ?_, ?_⟩
  · simp only [level_of_results, mean, mul_one, ite_eq_right pos.ne', div_self pos.ne']
  · simp only [level_of_results, mean, mul_zero, Finset.sum_const_zero, zero_div,
      ite_eq_right pos.ne']

/-- A steady declaration is where a declared level ends, wherever it started. -/
theorem declared_tendsto {ι : Type} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (v : ℝ) (ℓ : ι → ℝ)
    (g : ι) : Tendsto (fun n => tankRun d (fun _ _ => v) n ℓ g) atTop (𝓝 v) := by
  have closed : ∀ n, tankRun d (fun _ _ => v) n ℓ g = v + d ^ n * (ℓ g - v) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [tankRun_succ, tankStep_apply, ih, pow_succ]; ring
  simp only [closed]
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const (ℓ g - v)).const_add v

end Declared

/-! ## Examples -/

/-- The first stretch helped goal `0`. The second was for goal `1`, partly helped it, and its result
for goal `0` is still to come. Goal `2` was never named. -/
example :
    let after (g : Fin 3) := [[(0, some 1)], [(1, some (1 / 2)), (0, none)]].foldl
      (fun t said => report (49 / 50) true t (contribution said g)) Tally.empty
    level (after 0) = some 1 ∧ level (after 1) = some (25 / 99) ∧ level (after 2) = some 0 := by
  norm_num [List.lookup, contribution, report, tick, level, Tally.empty]

end Mettapedia.CognitiveArchitecture.OutcomeStrength
