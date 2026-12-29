module

public import Mettapedia.Machines.Resources.KeptDerivations
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Keeping a derivation whose source may change

Somebody derives an answer from a source and may keep the derivation.  In every round the answer is asked for or not, and
then one has to decide whether to hold the derivation through this round.  To derive it costs `D` units.  To hold it costs
what the round says (`Round.keep`): one unit if nothing happened, and more if the source was edited, since then the
derivation has to be repaired.  Nobody knows what comes next.

Without edits this is rent or buy (`Machines.Order.RentOrBuy`).  The best factor against the least cost in hindsight is
`2 - 1/D`, and with coins `1 / (1 - (1 - 1/D) ^ D)` (Karlin, Manasse, McGeoch and Owicki, *Competitive randomized algorithms
for nonuniform problems*, 1994).  **Edits change nothing**, however often they come and whatever each repair costs in
whole units.

* `best_isLeast`, `best_question`: the least cost in hindsight.  From one question to the next it is what holding would have
  cost, or `D` if that is less.
* `mixed_cost_le`: whoever is patient up to some limit, which may be drawn by lot, has to look at two things only: what is
  lost if no question comes any more, and what is lost between two questions.
* `exact_factor`: without coins the best factor is `2 - 1/D`.  The limit `D - 1` attains it.
* `exact_factor_with_coins`: with coins it is `factor D`, which is `1 / (1 - (1 - 1/D) ^ D)` (`factor_eq`).
* `good_iff_good_unedited`: whatever lot over limits of patience keeps a factor without edits, keeps it with them.
* `parts_matter`: that every round costs a whole multiple of a quiet one cannot be left out.  If a repair costs a fifth of a quiet
  round and a derivation three of them, no policy keeps the factor that can be kept without edits.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Resources.RepairedDerivations

open scoped ENNReal
open MeasureTheory

/-! ## Rounds, policies and what they cost -/

/-- One round: whether the answer is asked for, and what it costs to hold the derivation through the round.  An edit of
the source makes a round dearer, by the repair. -/
structure Round where
  asked : Bool
  keep : ℕ

/-- Nothing happens. -/
abbrev quiet : Round := ⟨false, 1⟩

/-- The answer is asked for. -/
abbrev question : Round := ⟨true, 1⟩

/-- What a round costs: a derivation if none is held and one is needed, now or to be held; and the holding. -/
def step (D : ℕ) (held : Bool) (r : Round) (holds : Bool) : ℕ :=
  (if held then 0 else if r.asked || holds then D else 0) + if holds then r.keep else 0

/-- A policy says after these rounds whether to hold the derivation. -/
abbrev Policy := List Round → Bool

/-- What is left of a policy after a round. -/
def Policy.after (π : Policy) (r : Round) : Policy := fun rest => π (r :: rest)

/-- What a policy pays. -/
def cost (D : ℕ) : Policy → Bool → List Round → ℕ
  | _, _, [] => 0
  | π, held, r :: rest => step D held r (π [r]) + cost D (π.after r) (π [r]) rest

/-- The least cost for somebody who knows what comes. -/
def best (D : ℕ) : Bool → List Round → ℕ
  | _, [] => 0
  | held, r :: rest => min (step D held r false + best D false rest) (step D held r true + best D true rest)

theorem cost_congr {D : ℕ} {π π' : Policy} (same : ∀ h, h ≠ [] → π h = π' h) (held : Bool) (rounds : List Round) :
    cost D π held rounds = cost D π' held rounds := by
  induction rounds generalizing π π' held with
  | nil => rfl
  | cons r rest ih =>
    rw [cost, cost, same [r] (by simp), ih (π := π.after r) (π' := π'.after r) fun h _ => same (r :: h) (by simp)]

theorem best_le_cost (D : ℕ) (π : Policy) (held : Bool) (rounds : List Round) : best D held rounds ≤ cost D π held rounds := by
  induction rounds generalizing π held with
  | nil => exact le_rfl
  | cons r rest ih =>
    rw [best, cost]
    cases π [r]
    · exact (min_le_left _ _).trans (Nat.add_le_add_left (ih _ _) _)
    · exact (min_le_right _ _).trans (Nat.add_le_add_left (ih _ _) _)

theorem exists_cost_eq_best (D : ℕ) (held : Bool) (rounds : List Round) : ∃ π : Policy, cost D π held rounds = best D held rounds := by
  induction rounds generalizing held with
  | nil => exact ⟨fun _ => false, rfl⟩
  | cons r rest ih =>
    obtain ⟨b, least⟩ : ∃ b, best D held (r :: rest) = step D held r b + best D b rest := by
      rcases min_choice (step D held r false + best D false rest) (step D held r true + best D true rest) with is | is
      · exact ⟨false, is⟩
      · exact ⟨true, is⟩
    obtain ⟨π, attains⟩ := ih b
    refine ⟨fun h => match h with | [] => false | [_] => b | _ :: h => π h, ?_⟩
    rw [cost, least, ← attains]
    refine congrArg _ (cost_congr (fun h some => ?_) b rest)
    cases h with
    | nil => exact absurd rfl some
    | cons _ _ => rfl

/-- `best` is the least that any policy pays on these rounds. -/
theorem best_isLeast (D : ℕ) (held : Bool) (rounds : List Round) :
    IsLeast {c | ∃ π : Policy, cost D π held rounds = c} (best D held rounds) :=
  ⟨exists_cost_eq_best D held rounds, fun _ ⟨π, is⟩ => is ▸ best_le_cost D π held rounds⟩

/-! ## The least cost in hindsight -/

/-- What is owed for these rounds if holding would have cost `x` since the last question: at each question that, or a
derivation if this is less. -/
def owed (D : ℕ) : ℕ → List Round → ℕ
  | _, [] => 0
  | x, r :: rest => if r.asked then min x D + owed D r.keep rest else owed D (x + r.keep) rest

theorem best_false_le (D : ℕ) (rounds : List Round) : best D false rounds ≤ D + best D true rounds := by
  induction rounds with
  | nil => exact Nat.zero_le _
  | cons r rest ih =>
    simp only [best, step]
    cases r.asked <;> simp <;> omega

theorem min_best (D x : ℕ) (rounds : List Round) :
    min (x + best D true rounds) (best D false rounds) = owed D x rounds := by
  induction rounds generalizing x with
  | nil => simp [best, owed]
  | cons r rest ih =>
    have := best_false_le D rest
    cases now : r.asked with
    | true =>
      have := ih r.keep
      simp only [best, step, owed, now]
      simp
      omega
    | false =>
      have := ih (x + r.keep)
      simp only [best, step, owed, now]
      simp
      omega

/-- After the first question, which costs a derivation, the least cost is what is owed. -/
theorem best_question (D : ℕ) {r : Round} (asked : r.asked = true) (rest : List Round) :
    best D false (r :: rest) = D + owed D r.keep rest := by
  have := min_best D r.keep rest
  simp only [best, step, asked]
  simp
  omega

/-- Before the first question nothing has to be paid. -/
theorem best_before (D : ℕ) {r : Round} (silent : r.asked = false) (rest : List Round) :
    best D false (r :: rest) = best D false rest := by
  have := best_false_le D rest
  simp only [best, step, silent]
  simp
  omega

/-! ## Patience -/

/-- What holding has cost since the last question, if there was one. -/
def next (since : Option ℕ) (r : Round) : Option ℕ := if r.asked then some r.keep else since.map (· + r.keep)

/-- Hold as long as holding costs no more than `k` from one question to the next. -/
def patient (k : ℕ) (since : Option ℕ) : Policy := fun rounds => (rounds.foldl next since).any (· ≤ k)

variable {D : ℕ}

theorem cost_patient (k : ℕ) (since : Option ℕ) (held : Bool) (r : Round) (rest : List Round) :
    cost D (patient k since) held (r :: rest) = step D held r ((next since r).any (· ≤ k)) +
      cost D (patient k (next since r)) ((next since r).any (· ≤ k)) rest := rfl

/-- The induction behind `mixed_cost_le`.  `paid i` is what the policy `i` has paid for holding since the last question. -/
theorem mixed_owed_le {ι : Type*} [Fintype ι] {p : ι → ℝ≥0∞} {k : ι → ℕ} {c : ℝ≥0∞}
    (silence : ∑ i, p i * (k i + D : ℕ) ≤ c * D)
    (between : ∀ x, ∑ i, p i * (if x ≤ k i then x else k i + D : ℕ) ≤ c * (min x D : ℕ))
    (x : ℕ) (paid : ι → ℕ) (all : ∀ i, x ≤ k i → paid i = x) (most : ∀ i, paid i ≤ k i) (rounds : List Round) :
    ∑ i, p i * (D + paid i + cost D (patient (k i) (some x)) (decide (x ≤ k i)) rounds : ℕ) ≤ c * (D + owed D x rounds : ℕ) := by
  induction rounds generalizing x paid with
  | nil =>
    refine (Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl (Nat.cast_le.mpr ?_)).trans (silence.trans (by simp [owed]))
    have := most i
    rw [cost]
    omega
  | cons r rest ih =>
    cases now : r.asked with
    | true =>
      have later := ih r.keep (fun i => if r.keep ≤ k i then r.keep else 0) (fun i le => ite_eq_left le)
        (fun i => by split_ifs <;> omega)
      calc ∑ i, p i * (D + paid i + cost D (patient (k i) (some x)) (decide (x ≤ k i)) (r :: rest) : ℕ)
          ≤ ∑ i, (p i * (if x ≤ k i then x else k i + D : ℕ) + p i * (D + (if r.keep ≤ k i then r.keep else 0) +
              cost D (patient (k i) (some r.keep)) (decide (r.keep ≤ k i)) rest : ℕ)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← mul_add, ← Nat.cast_add]
            refine mul_le_mul' le_rfl (Nat.cast_le.mpr ?_)
            have := all i
            have := most i
            rw [cost_patient, next, now]
            simp only [step, now, Option.any_some, ite_true, Bool.true_or, decide_eq_true_eq]
            split_ifs <;> omega
        _ ≤ c * (min x D : ℕ) + c * (D + owed D r.keep rest : ℕ) := by
            rw [Finset.sum_add_distrib]
            exact add_le_add (between x) later
        _ = c * (D + owed D x (r :: rest) : ℕ) := by
            rw [← mul_add, ← Nat.cast_add, owed, now, ite_eq_left rfl]
            congr 2
            omega
    | false =>
      have later := ih (x + r.keep) (fun i => paid i + if x + r.keep ≤ k i then r.keep else 0)
        (fun i le => by rw [ite_eq_left le, all i (by omega)])
        (fun i => by
          have := all i
          have := most i
          split_ifs <;> omega)
      calc ∑ i, p i * (D + paid i + cost D (patient (k i) (some x)) (decide (x ≤ k i)) (r :: rest) : ℕ)
          = ∑ i, p i * (D + (paid i + if x + r.keep ≤ k i then r.keep else 0) +
              cost D (patient (k i) (some (x + r.keep))) (decide (x + r.keep ≤ k i)) rest : ℕ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 2
            rw [cost_patient, next, now]
            simp only [step, now, Option.map_some, Option.any_some, Bool.false_or, Bool.false_eq_true, ite_false, decide_eq_true_eq]
            split_ifs <;> omega
        _ ≤ c * (D + owed D x (r :: rest) : ℕ) := by
            rw [owed, now]
            simpa using later

/-- **Two things decide.**  Let the limit of patience be `k i` with probability `p i`.  If a silence that never ends, and every
time `x` between two questions, cost no more than `c` times the least, then nothing does, whatever edits come. -/
theorem mixed_cost_le {ι : Type*} [Fintype ι] {p : ι → ℝ≥0∞} {k : ι → ℕ} {c : ℝ≥0∞}
    (silence : ∑ i, p i * (k i + D : ℕ) ≤ c * D)
    (between : ∀ x, ∑ i, p i * (if x ≤ k i then x else k i + D : ℕ) ≤ c * (min x D : ℕ)) (rounds : List Round) :
    ∑ i, p i * (cost D (patient (k i) none) false rounds : ℕ) ≤ c * (best D false rounds : ℕ) := by
  induction rounds with
  | nil => simp [cost]
  | cons r rest ih =>
    cases now : r.asked with
    | true =>
      have := mixed_owed_le silence between r.keep (fun i => if r.keep ≤ k i then r.keep else 0) (fun i le => ite_eq_left le)
        (fun i => by split_ifs <;> omega) rest
      rw [best_question D now]
      refine (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)).trans this
      congr 2
      rw [cost_patient, next, now]
      simp [step, now]
    | false =>
      rw [best_before D now]
      refine (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)).trans ih
      congr 2
      rw [cost_patient, next, now]
      simp [step, now]

/-- What stays bounded does not count in the long run. -/
theorem le_of_forall_mul_le {a b d : ℝ≥0∞} (finite : b ≠ ⊤) (each : ∀ m : ℕ, (m : ℝ≥0∞) * a ≤ b + m * d) : a ≤ d := by
  by_contra less
  rw [not_le] at less
  obtain ⟨m, many⟩ := ENNReal.exists_nat_mul_gt (tsub_pos_of_lt less).ne' finite
  have low : (m : ℝ≥0∞) * d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) less.ne_top
  refine absurd (each m) (not_le.mpr ?_)
  calc b + m * d < m * (a - d) + m * d := (ENNReal.add_lt_add_iff_right low).mpr many
    _ = m * a := by rw [← mul_add, tsub_add_cancel_of_le less.le]

/-! ## Edits never matter to patience -/

theorem cost_silence (k x n : ℕ) :
    cost D (patient k (some x)) (decide (x ≤ k)) (List.replicate n quiet) = min n (k - x) := by
  induction n generalizing x with
  | zero => simp [cost]
  | succ n ih =>
    rw [List.replicate_succ, cost_patient, next]
    have := ih (x + 1)
    simp only [Bool.false_eq_true, ite_false, Option.map_some, Option.any_some, this, step, Bool.false_or, decide_eq_true_eq]
    split_ifs <;> omega

/-- `m` times `j` quiet rounds and a question. -/
def asks (j : ℕ) : ℕ → List Round
  | 0 => []
  | m + 1 => List.replicate j quiet ++ question :: asks j m

theorem cost_patient_append (k x j : ℕ) (rest : List Round) :
    cost D (patient k (some x)) (decide (x ≤ k)) (List.replicate j quiet ++ question :: rest) =
      min j (k - x) + (if x + j ≤ k then 0 else D) + ((if 1 ≤ k then 1 else 0) + cost D (patient k (some 1)) (decide (1 ≤ k)) rest) := by
  induction j generalizing x with
  | zero =>
    rw [List.replicate_zero, List.nil_append, cost_patient, next]
    simp only [ite_true, Option.any_some, step, Bool.true_or, decide_eq_true_eq]
    split_ifs <;> omega
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, cost_patient, next]
    have := ih (x + 1)
    simp only [Bool.false_eq_true, ite_false, Option.map_some, Option.any_some, this, step, Bool.false_or, decide_eq_true_eq]
    split_ifs <;> omega

theorem cost_asks (k j m : ℕ) :
    (if 1 ≤ k then 1 else 0) + cost D (patient k (some 1)) (decide (1 ≤ k)) (asks j m) =
      m * (if j + 1 ≤ k then j + 1 else k + D) + if 1 ≤ k then 1 else 0 := by
  induction m with
  | zero => simp [asks, cost]
  | succ m ih =>
    rw [asks, cost_patient_append, ih, Nat.succ_mul]
    split_ifs <;> omega

theorem owed_silence (x j : ℕ) (rest : List Round) :
    owed D x (List.replicate j quiet ++ question :: rest) = min (x + j) D + owed D 1 rest := by
  induction j generalizing x with
  | zero => simp [owed]
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, owed]
    simp only [Bool.false_eq_true, ite_false]
    rw [ih, Nat.add_assoc, Nat.add_comm 1 j]

theorem owed_asks (j m : ℕ) : owed D 1 (asks j m) = m * min (j + 1) D := by
  induction m with
  | zero => simp [asks, owed]
  | succ m ih => rw [asks, owed_silence, ih, Nat.succ_mul, Nat.add_comm 1 j, Nat.add_comm]

theorem owed_quiet (x n : ℕ) : owed D x (List.replicate n quiet) = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, owed, ih]

/-- **Edits never matter to patience.**  A lot over limits of patience keeps a factor whatever comes exactly if it keeps it as
long as nothing is ever edited. -/
theorem good_iff_good_unedited (positive : 0 < D) {ι : Type*} [Fintype ι] {p : ι → ℝ≥0∞} {k : ι → ℕ} {c : ℝ≥0∞} :
    (∀ rounds, ∑ i, p i * (cost D (patient (k i) none) false rounds : ℕ) ≤ c * (best D false rounds : ℕ)) ↔
      ∀ rounds, (∀ r ∈ rounds, r.keep = 1) → ∑ i, p i * (cost D (patient (k i) none) false rounds : ℕ) ≤ c * (best D false rounds : ℕ) := by
  refine ⟨fun good rounds _ => good rounds, fun good => ?_⟩
  -- after the first question the state is always the same
  have first (k : ℕ) (rest : List Round) : cost D (patient k none) false (question :: rest) =
      D + ((if 1 ≤ k then 1 else 0) + cost D (patient k (some 1)) (decide (1 ≤ k)) rest) := by
    rw [cost_patient, next]
    simp only [ite_true, Option.any_some, step, Bool.true_or, Bool.false_eq_true, ite_false, decide_eq_true_eq]
    omega
  refine mixed_cost_le ?_ fun x => ?_
  · -- one question, and then silence
    have silent := good (question :: List.replicate (∑ i, k i) quiet) (by simp +contextual [List.mem_replicate])
    rw [best_question D rfl, owed_quiet, Nat.add_zero] at silent
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) silent
    rw [first, cost_silence]
    have : k i ≤ ∑ i, k i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    congr 2
    split_ifs <;> omega
  · -- questions again and again, always after the same time
    cases x with
    | zero => simp
    | succ j =>
      rcases eq_or_ne c ⊤ with rfl | small
      · rw [ENNReal.top_mul (by exact_mod_cast (by omega : min (j + 1) D ≠ 0))]
        exact le_top
      refine le_of_forall_mul_le (ENNReal.mul_ne_top small (ENNReal.natCast_ne_top D)) fun m => ?_
      have unedited (m : ℕ) : ∀ r ∈ asks j m, r.keep = 1 := by
        induction m with
        | zero => simp [asks]
        | succ m ih =>
          intro r inside
          simp only [asks, List.mem_append, List.mem_replicate, List.mem_cons] at inside
          rcases inside with ⟨_, rfl⟩ | rfl | later
          · rfl
          · rfl
          · exact ih r later
      have often := good (question :: asks j m) (by
        intro r inside
        rcases List.mem_cons.mp inside with rfl | later
        · rfl
        · exact unedited m r later)
      rw [best_question D rfl, owed_asks] at often
      calc (m : ℝ≥0∞) * ∑ i, p i * (if j + 1 ≤ k i then j + 1 else k i + D : ℕ)
          = ∑ i, p i * (m * (if j + 1 ≤ k i then j + 1 else k i + D) : ℕ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Nat.cast_mul]
            ring
        _ ≤ ∑ i, p i * (cost D (patient (k i) none) false (question :: asks j m) : ℕ) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl (Nat.cast_le.mpr ?_)
            rw [first, cost_asks]
            omega
        _ ≤ c * (D + m * min (j + 1) D : ℕ) := often
        _ = c * D + m * (c * (min (j + 1) D : ℕ)) := by
            push_cast
            ring

/-! ## Without coins -/

/-- The limit `D - 1` pays at most `2 - 1/D` times the least cost, whatever comes. -/
theorem cost_patient_le (positive : 0 < D) (rounds : List Round) :
    (cost D (patient (D - 1) none) false rounds : ℝ≥0∞) ≤ (2 * D - 1 : ℕ) / D * best D false rounds := by
  have nonzero : (D : ℝ≥0∞) ≠ 0 := by exact_mod_cast positive.ne'
  have whole : ((2 * D - 1 : ℕ) : ℝ≥0∞) / D * D = (2 * D - 1 : ℕ) := ENNReal.div_mul_cancel nonzero (ENNReal.natCast_ne_top D)
  have more : (1 : ℝ≥0∞) ≤ (2 * D - 1 : ℕ) / D := by
    rw [ENNReal.le_div_iff_mul_le (.inl nonzero) (.inl (ENNReal.natCast_ne_top D)), one_mul]
    exact_mod_cast (by omega : D ≤ 2 * D - 1)
  have := mixed_cost_le (ι := Unit) (D := D) (p := fun _ => 1) (k := fun _ => D - 1) (c := (2 * D - 1 : ℕ) / D)
    (by
      simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, whole]
      exact_mod_cast (by omega : D - 1 + D ≤ 2 * D - 1))
    (fun x => by
      simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
      by_cases less : x ≤ D - 1
      · rw [ite_eq_left less, min_eq_left (by omega)]
        exact le_mul_of_one_le_left' more
      · rw [ite_eq_right less, min_eq_right (by omega), whole]
        exact_mod_cast (by omega : D - 1 + D ≤ 2 * D - 1)) rounds
  simpa using this

theorem cost_question (π : Policy) (held : Bool) (rest : List Round) :
    cost D π held (question :: rest) = (if held then 0 else D) + cost D π true (question :: rest) := by
  simp only [cost, step]
  cases held <;> simp
  omega

/-- The source of the lower bound.  It asks, waits while the derivation is held, and asks again as soon as it has been let go.
Every such gap brings the policy nearer to `2 - 1/D` times the least cost; a policy that holds for `D - 1` rounds is there
when the questions end. -/
theorem pay_off (positive : 0 < D) (n : ℕ) (π : Policy) (debt : ℕ) (few : debt ≤ n * (D - 1)) (small : debt ≤ D * (D - 1)) :
    ∃ rest, (2 * D - 1) * owed D 1 rest + debt ≤ D * cost D π true (question :: rest) := by
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at few small
  have twice : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
  rw [twice]
  induction n generalizing π debt with
  | zero =>
    obtain rfl : debt = 0 := by simpa using few
    exact ⟨[], by simp [owed]⟩
  | succ n ih =>
    -- once it has let go, it is asked again
    have again (π : Policy) (j : ℕ) (gain : ℕ) (is : (2 * d + 1) * (j + 1) + gain = (d + 1) * j + (d + 1) * (d + 1)) (much : d ≤ gain) :
        ∃ rest, (2 * d + 1) * ((j + 1) + owed (d + 1) 1 rest) + debt ≤
          (d + 1) * (j + cost (d + 1) π false (question :: rest)) := by
      obtain ⟨rest, enough⟩ := ih π (debt - gain) (by rw [Nat.succ_mul] at few; omega) (by omega)
      refine ⟨rest, ?_⟩
      rw [cost_question]
      simp only [Bool.false_eq_true, ite_false]
      have : debt ≤ debt - gain + gain := by omega
      linarith
    -- while it holds, nothing happens
    have wait (m : ℕ) : ∀ j π, j + m = d → 0 < j → ∃ rest, (2 * d + 1) * owed (d + 1) j rest + debt ≤
        (d + 1) * (j + cost (d + 1) π true rest) := by
      induction m with
      | zero =>
        rintro j π rfl _
        exact ⟨[], by simpa [owed, cost] using small⟩
      | succ m wait =>
        intro j π is some
        cases now : π [quiet] with
        | true =>
          obtain ⟨rest, enough⟩ := wait (j + 1) (π.after quiet) (by omega) (by omega)
          refine ⟨quiet :: rest, ?_⟩
          simp only [owed, cost, now, step]
          simpa [Nat.add_assoc] using enough
        | false =>
          subst is
          obtain ⟨rest, enough⟩ := again (π.after quiet) j ((j + (m + 1)) * (m + 1)) (by ring) (Nat.le_mul_of_pos_right _ (by omega))
          refine ⟨quiet :: question :: rest, ?_⟩
          have : min (j + 1) (j + (m + 1) + 1) = j + 1 := by omega
          simp only [owed, now, step, this, cost.eq_2 _ _ _ quiet]
          simpa using enough
    cases now : π [question] with
    | true =>
      rcases Nat.eq_zero_or_pos d with rfl | some
      · obtain rfl : debt = 0 := by simpa using small
        exact ⟨[], by simp [owed]⟩
      · obtain ⟨rest, enough⟩ := wait (d - 1) 1 (π.after question) (by omega) one_pos
        refine ⟨rest, ?_⟩
        rw [cost, now]
        simpa [step] using enough
    | false =>
      obtain ⟨rest, enough⟩ := again (π.after question) 0 (d * d) (by ring) (Nat.le_mul_self d)
      refine ⟨question :: rest, ?_⟩
      have : min 1 (d + 1) = 1 := by omega
      rw [cost, now]
      simp only [owed, step, this]
      simpa using enough

/-- **No policy without coins does better**: some rounds, without any edit, make it pay `2 - 1/D` times the least cost. -/
theorem exists_dear (positive : 0 < D) (π : Policy) :
    ∃ rounds, 0 < best D false rounds ∧ (2 * D - 1) * best D false rounds ≤ D * cost D π false rounds := by
  obtain ⟨rest, enough⟩ := pay_off positive D π (D * (D - 1)) le_rfl le_rfl
  refine ⟨question :: rest, ?_, ?_⟩
  · rw [best_question D rfl]
    omega
  · rw [best_question D rfl, cost_question]
    obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
    have twice : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
    simp only [twice, Nat.add_sub_cancel, Bool.false_eq_true, ite_false] at enough ⊢
    nlinarith

/-- **The exact factor without coins is `2 - 1/D`**, with edits as without them. -/
theorem exact_factor (positive : 0 < D) :
    IsLeast {c : ℝ≥0∞ | ∃ π : Policy, ∀ rounds, (cost D π false rounds : ℝ≥0∞) ≤ c * best D false rounds} ((2 * D - 1 : ℕ) / D) := by
  refine ⟨⟨_, cost_patient_le positive⟩, fun c ⟨π, good⟩ => ?_⟩
  obtain ⟨rounds, some, dear⟩ := exists_dear positive π
  have nonzero : (best D false rounds : ℝ≥0∞) ≠ 0 := by exact_mod_cast some.ne'
  rw [ENNReal.div_le_iff (by exact_mod_cast positive.ne') (ENNReal.natCast_ne_top D)]
  refine (ENNReal.mul_le_mul_iff_left nonzero (ENNReal.natCast_ne_top _)).mp ?_
  calc ((2 * D - 1 : ℕ) : ℝ≥0∞) * best D false rounds ≤ D * cost D π false rounds := by exact_mod_cast dear
    _ ≤ D * (c * best D false rounds) := by gcongr; exact good rounds
    _ = c * D * best D false rounds := by ring

/-! ## With coins: the numbers

`still D` is `1 - 1/D`, the chance that a quiet round is followed by another one in the hardest case. -/

/-- `1 - 1/D`. -/
noncomputable def still (D : ℕ) : ℝ≥0∞ := (D - 1 : ℕ) / D

theorem mul_inv (positive : 0 < D) : (D : ℝ≥0∞) * (D : ℝ≥0∞)⁻¹ = 1 :=
  ENNReal.mul_inv_cancel (by exact_mod_cast positive.ne') (ENNReal.natCast_ne_top D)

theorem mul_still (positive : 0 < D) : (D : ℝ≥0∞) * still D = (D - 1 : ℕ) :=
  ENNReal.mul_div_cancel (by exact_mod_cast positive.ne') (ENNReal.natCast_ne_top D)

theorem one_add_mul_still (positive : 0 < D) : 1 + (D : ℝ≥0∞) * still D = D := by
  rw [mul_still positive]
  exact_mod_cast (by omega : 1 + (D - 1) = D)

theorem inv_add_still (positive : 0 < D) : (D : ℝ≥0∞)⁻¹ + still D = 1 := by
  have whole : 1 + ((D - 1 : ℕ) : ℝ≥0∞) = D := by exact_mod_cast (by omega : 1 + (D - 1) = D)
  calc (D : ℝ≥0∞)⁻¹ + still D = (1 + (D - 1 : ℕ)) * (D : ℝ≥0∞)⁻¹ := by rw [still, div_eq_mul_inv, one_add_mul]
    _ = 1 := by rw [whole, mul_inv positive]

/-- What is left of `D` after `n` steps of waiting, and what has been spent. -/
theorem spent_add_left (positive : 0 < D) (n : ℕ) : ∑ i ∈ Finset.range n, still D ^ i + D * still D ^ n = D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    refine Eq.trans (congrArg _ ?_) ih
    calc still D ^ n + D * still D ^ (n + 1) = (1 + D * still D) * still D ^ n := by ring
      _ = D * still D ^ n := by rw [one_add_mul_still positive]

/-- The mean of the least cost between two questions in the hardest case. -/
noncomputable def meanLeast (D : ℕ) : ℝ≥0∞ := ∑ i ∈ Finset.range D, still D ^ i

theorem one_le_meanLeast (positive : 0 < D) : 1 ≤ meanLeast D := by
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  rw [meanLeast, Finset.sum_range_succ', pow_zero]
  exact le_add_self

theorem meanLeast_ne_zero (positive : 0 < D) : meanLeast D ≠ 0 :=
  (zero_lt_one.trans_le (one_le_meanLeast positive)).ne'

theorem meanLeast_le (positive : 0 < D) : meanLeast D ≤ D :=
  (self_le_add_right _ _).trans (spent_add_left positive D).le

theorem meanLeast_ne_top (positive : 0 < D) : meanLeast D ≠ ⊤ :=
  ((meanLeast_le positive).trans_lt (ENNReal.natCast_lt_top D)).ne

/-- The best factor with coins. -/
noncomputable def factor (D : ℕ) : ℝ≥0∞ := D / meanLeast D

theorem factor_mul (positive : 0 < D) : factor D * meanLeast D = D :=
  ENNReal.div_mul_cancel (meanLeast_ne_zero positive) (meanLeast_ne_top positive)

/-- **In closed form** the factor is `1 / (1 - (1 - 1/D) ^ D)`. -/
theorem factor_eq (positive : 0 < D) : (factor D).toReal = 1 / (1 - (1 - 1 / D : ℝ) ^ D) := by
  have real : (0 : ℝ) < D := by exact_mod_cast positive
  have still_real : (still D).toReal = 1 - 1 / D := by
    rw [still, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_sub positive, Nat.cast_one,
      sub_div, div_self real.ne']
  have finite : still D ≠ ⊤ := by
    rw [still]
    exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by exact_mod_cast positive.ne')
  have spent : (meanLeast D + D * still D ^ D).toReal = (D : ℝ≥0∞).toReal := congrArg ENNReal.toReal (spent_add_left positive D)
  rw [ENNReal.toReal_add (meanLeast_ne_top positive) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top D) (ENNReal.pow_ne_top finite)),
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, still_real] at spent
  have mean : (meanLeast D).toReal = D * (1 - (1 - 1 / D : ℝ) ^ D) := by linarith
  have some : (0 : ℝ) < (meanLeast D).toReal :=
    ENNReal.toReal_pos (meanLeast_ne_zero positive) (meanLeast_ne_top positive)
  rw [factor, ENNReal.toReal_div, ENNReal.toReal_natCast, mean]
  rw [mean] at some
  have : (0 : ℝ) < 1 - (1 - 1 / D : ℝ) ^ D := (mul_pos_iff_of_pos_left real).mp some
  field_simp

/-- It is never more than `1 / (1 - 1/e)`, which is about `1.58`. -/
theorem factor_le (positive : 0 < D) : (factor D).toReal ≤ 1 / (1 - Real.exp (-1)) := by
  rw [factor_eq positive]
  have small : (1 - 1 / D : ℝ) ^ D ≤ Real.exp (-1) := Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast positive)
  have : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-! ## A good policy with coins -/

/-- A policy with coins: before the first round chance picks one of many policies. -/
structure RandomPolicy where
  Ω : Type*
  [space : MeasurableSpace Ω]
  chance : Measure Ω
  [probability : IsProbabilityMeasure chance]
  hold : Ω → Policy
  measurable : ∀ rounds, Measurable fun ω => hold ω rounds

attribute [instance] RandomPolicy.space RandomPolicy.probability

/-- What a policy with coins pays on average. -/
noncomputable def RandomPolicy.cost (D : ℕ) (R : RandomPolicy) (rounds : List Round) : ℝ≥0∞ :=
  ∫⁻ ω, (RepairedDerivations.cost D (R.hold ω) false rounds : ℝ≥0∞) ∂R.chance

/-- The lot that makes all times between two questions equally good: the limit `D - 1 - i` has the weight `(1 - 1/D) ^ i`. -/
theorem balanced (positive : 0 < D) (x : ℕ) :
    ∑ i ∈ Finset.range D, still D ^ i * (if x ≤ D - 1 - i then x else D - 1 - i + D : ℕ) = D * (min x D : ℕ) := by
  -- one more round of waiting always costs `D` more, weights included
  have upTo (x : ℕ) (inside : x ≤ D) :
      ∑ i ∈ Finset.range D, still D ^ i * (if x ≤ D - 1 - i then x else D - 1 - i + D : ℕ) = D * (x : ℕ) := by
    induction x with
    | zero => simp
    | succ x ih =>
      obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 + x := ⟨D - 1 - x, by omega⟩
      have grows : ∀ i ∈ Finset.range (n + 1 + x),
          still (n + 1 + x) ^ i * (if x + 1 ≤ n + 1 + x - 1 - i then x + 1 else n + 1 + x - 1 - i + (n + 1 + x) : ℕ) =
            still (n + 1 + x) ^ i * (if x ≤ n + 1 + x - 1 - i then x else n + 1 + x - 1 - i + (n + 1 + x) : ℕ) +
              still (n + 1 + x) ^ i * (if i < n then 1 else if i = n then n + 1 + x else 0 : ℕ) := by
        intro i inside
        rw [← mul_add, ← Nat.cast_add]
        congr 2
        have := Finset.mem_range.mp inside
        split_ifs <;> omega
      rw [Finset.sum_congr rfl grows, Finset.sum_add_distrib, ih (by omega)]
      have rest : ∑ i ∈ Finset.range (n + 1 + x), still (n + 1 + x) ^ i * (if i < n then 1 else if i = n then n + 1 + x else 0 : ℕ) =
          (n + 1 + x : ℕ) := by
        rw [Finset.sum_range_add, Finset.sum_range_succ]
        have none : ∑ i ∈ Finset.range x, still (n + 1 + x) ^ (n + 1 + i) *
            ((if n + 1 + i < n then 1 else if n + 1 + i = n then n + 1 + x else 0 : ℕ) : ℝ≥0∞) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            simp
        have first : ∑ i ∈ Finset.range n, still (n + 1 + x) ^ i * ((if i < n then 1 else if i = n then n + 1 + x else 0 : ℕ) : ℝ≥0∞) =
            ∑ i ∈ Finset.range n, still (n + 1 + x) ^ i :=
          Finset.sum_congr rfl fun i inside => by
            rw [ite_eq_left (Finset.mem_range.mp inside)]
            simp
        rw [none, first, add_zero, ite_eq_right (lt_irrefl n), ite_eq_left rfl]
        rw [mul_comm]
        exact spent_add_left positive n
      rw [rest]
      push_cast
      ring
  rcases Nat.le_total x D with less | more
  · rw [min_eq_left less]
    exact upTo x less
  · rw [min_eq_right more, ← upTo D le_rfl]
    refine Finset.sum_congr rfl fun i inside => ?_
    have := Finset.mem_range.mp inside
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **With coins `factor D` can be kept**, whatever comes. -/
theorem exists_random_policy (positive : 0 < D) :
    ∃ R : RandomPolicy.{0}, ∀ rounds, R.cost D rounds ≤ factor D * best D false rounds := by
  have nonzero := meanLeast_ne_zero positive
  have finite := meanLeast_ne_top positive
  -- one lot for each limit below `D`
  let p : Fin D → ℝ≥0∞ := fun i => still D ^ (i : ℕ) / meanLeast D
  have total (f : ℕ → ℝ≥0∞) : ∑ i : Fin D, p i * f i = (∑ i ∈ Finset.range D, still D ^ i * f i) / meanLeast D := by
    rw [Fin.sum_univ_eq_sum_range (fun i => still D ^ i / meanLeast D * f i) D, ENNReal.div_eq_inv_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.div_eq_inv_mul, mul_assoc]
  have one : ∑ i, p i = 1 := by
    have := total fun _ => 1
    simp only [mul_one] at this
    rw [this]
    exact ENNReal.div_self nonzero finite
  have between (x : ℕ) : ∑ i : Fin D, p i * (if x ≤ D - 1 - i then x else D - 1 - i + D : ℕ) ≤ factor D * (min x D : ℕ) := by
    rw [total fun i => ((if x ≤ D - 1 - i then x else D - 1 - i + D : ℕ) : ℝ≥0∞), balanced positive, factor, ENNReal.div_eq_inv_mul,
      ENNReal.div_eq_inv_mul, mul_assoc]
  have silence : ∑ i : Fin D, p i * (D - 1 - i + D : ℕ) ≤ factor D * D := by
    have := between D
    rw [min_self] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) this
    have := i.isLt
    rw [ite_eq_right (by omega)]
  let lot : PMF (Fin D) := PMF.ofFintype p one
  refine ⟨⟨Fin D, lot.toMeasure, fun i => patient (D - 1 - i) none, fun _ => Measurable.of_discrete⟩, fun rounds => ?_⟩
  refine le_trans (le_of_eq ?_) (mixed_cost_le silence between rounds)
  change ∫⁻ i, _ ∂lot.toMeasure = _
  rw [lintegral_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i), PMF.ofFintype_apply, mul_comm]

/-! ## No policy with coins does better

The source asks again and again.  After each question quiet rounds follow, and each of them is the last one before the next question
with chance `1/D`; if none was after `D` rounds, `D - 1` more are certain.  Then whatever a policy does, a gap costs it `D` on
average. -/

/-- The mean over one gap: `n` rounds more in which the next question may come. -/
noncomputable def meanGap (D : ℕ) : ℕ → (List Round → ℝ≥0∞) → ℝ≥0∞
  | 0, f => f (List.replicate (D - 1) quiet ++ [question])
  | n + 1, f => (D : ℝ≥0∞)⁻¹ * f [question] + still D * meanGap D n fun gap => f (quiet :: gap)

/-- The mean over `m` gaps. -/
noncomputable def meanGaps (D : ℕ) : ℕ → (List Round → ℝ≥0∞) → ℝ≥0∞
  | 0, f => f []
  | m + 1, f => meanGap D D fun gap => meanGaps D m fun rest => f (gap ++ rest)

theorem meanGap_mono {f g : List Round → ℝ≥0∞} (le : ∀ rounds, f rounds ≤ g rounds) (n : ℕ) : meanGap D n f ≤ meanGap D n g := by
  induction n generalizing f g with
  | zero => exact le _
  | succ n ih => exact add_le_add (mul_le_mul' le_rfl (le _)) (mul_le_mul' le_rfl (ih fun _ => le _))

theorem meanGaps_mono {f g : List Round → ℝ≥0∞} (le : ∀ rounds, f rounds ≤ g rounds) (m : ℕ) : meanGaps D m f ≤ meanGaps D m g := by
  induction m generalizing f g with
  | zero => exact le _
  | succ m ih => exact meanGap_mono (fun _ => ih fun _ => le _) D

theorem meanGap_add (positive : 0 < D) (a : ℝ≥0∞) (f : List Round → ℝ≥0∞) (n : ℕ) :
    (meanGap D n fun rounds => a + f rounds) = a + meanGap D n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [meanGap, meanGap, ih fun gap => f (quiet :: gap)]
    calc (D : ℝ≥0∞)⁻¹ * (a + f [question]) + still D * (a + meanGap D n fun gap => f (quiet :: gap))
        = ((D : ℝ≥0∞)⁻¹ + still D) * a + ((D : ℝ≥0∞)⁻¹ * f [question] + still D * meanGap D n fun gap => f (quiet :: gap)) := by ring
      _ = _ := by rw [inv_add_still positive, one_mul]

theorem meanGaps_add (positive : 0 < D) (a : ℝ≥0∞) (f : List Round → ℝ≥0∞) (m : ℕ) :
    (meanGaps D m fun rounds => a + f rounds) = a + meanGaps D m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [meanGaps, meanGaps, ← meanGap_add positive]
    exact congrArg _ (funext fun gap => ih fun rest => f (gap ++ rest))

theorem meanGap_mul (c : ℝ≥0∞) (f : List Round → ℝ≥0∞) (n : ℕ) : (meanGap D n fun rounds => c * f rounds) = c * meanGap D n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [meanGap, meanGap, ih fun gap => f (quiet :: gap)]
    ring

theorem meanGaps_mul (c : ℝ≥0∞) (f : List Round → ℝ≥0∞) (m : ℕ) : (meanGaps D m fun rounds => c * f rounds) = c * meanGaps D m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [meanGaps, meanGaps, ← meanGap_mul]
    exact congrArg _ (funext fun gap => ih fun rest => f (gap ++ rest))

/-- After `j` quiet rounds, at the next question: a policy that held has paid `j`, or has to pay a derivation; one that did
not hold has to pay a derivation. -/
theorem after_silence (j : ℕ) (few : j ≤ D) (π : Policy) (held : Bool) :
    ∃ (π' : Policy) (a : ℕ), (if held then j else D) ≤ a ∧
      ∀ rest, cost D π held (List.replicate j quiet ++ question :: rest) = a + cost D π' true (question :: rest) := by
  induction j generalizing π held with
  | zero => exact ⟨π, if held then 0 else D, le_rfl, fun rest => cost_question π held rest⟩
  | succ j ih =>
    obtain ⟨π', a, enough, same⟩ := ih (by omega) (π.after quiet) (π [quiet])
    refine ⟨π', step D held quiet (π [quiet]) + a, ?_, fun rest => ?_⟩
    · revert enough
      cases held <;> cases π [quiet] <;> simp [step] <;> omega
    · rw [List.replicate_succ, List.cons_append, cost, same, Nat.add_assoc]

/-- **Whatever a policy does, `m` gaps cost it `m * D` on average.** -/
theorem gaps_cost (positive : 0 < D) (m : ℕ) (π : Policy) :
    ((m * D : ℕ) : ℝ≥0∞) ≤ meanGaps D m fun rest => (cost D π true (question :: rest) : ℕ) := by
  induction m generalizing π with
  | zero => simp
  | succ m ih =>
    -- with `n` rounds more in which the next question may come
    have ahead (n : ℕ) : ∀ (π : Policy) (held : Bool), (((if held then D - 1 else D) + m * D : ℕ) : ℝ≥0∞) ≤
        meanGap D n fun gap => meanGaps D m fun rest => (cost D π held (gap ++ rest) : ℕ) := by
      induction n with
      | zero =>
        intro π held
        obtain ⟨π', a, enough, same⟩ := after_silence (D := D) (D - 1) (by omega) π held
        rw [meanGap]
        simp only [List.append_assoc, List.singleton_append, same, Nat.cast_add]
        rw [meanGaps_add positive]
        exact add_le_add (by exact_mod_cast enough) (ih π')
      | succ n ahead =>
        intro π held
        have asked : (((if held then 0 else D) + m * D : ℕ) : ℝ≥0∞) ≤ meanGaps D m fun rest => (cost D π held ([question] ++ rest) : ℕ) := by
          simp only [List.singleton_append, cost_question π held, Nat.cast_add]
          rw [meanGaps_add positive]
          exact add_le_add le_rfl (ih π)
        have later : ((D + m * D : ℕ) : ℝ≥0∞) ≤ meanGap D n fun gap => meanGaps D m fun rest => (cost D π held (quiet :: gap ++ rest) : ℕ) := by
          simp only [List.cons_append, cost, Nat.cast_add]
          have (gap : List Round) := meanGaps_add positive (step D held quiet (π [quiet]) : ℝ≥0∞)
            (fun rest => (cost D (π.after quiet) (π [quiet]) (gap ++ rest) : ℝ≥0∞)) m
          simp only [this]
          rw [meanGap_add positive]
          refine le_trans ?_ (add_le_add le_rfl (ahead (π.after quiet) (π [quiet])))
          have : D + m * D ≤ step D held quiet (π [quiet]) + ((if π [quiet] then D - 1 else D) + m * D) := by
            cases held <;> cases π [quiet] <;> simp [step] <;> omega
          exact_mod_cast this
        rw [meanGap]
        refine le_trans ?_ (add_le_add (mul_le_mul' le_rfl asked) (mul_le_mul' le_rfl later))
        cases held
        · simp only [Bool.false_eq_true, ite_false]
          rw [← add_mul, inv_add_still positive, one_mul]
        · simp only [ite_true, Nat.zero_add]
          calc ((D - 1 + m * D : ℕ) : ℝ≥0∞) = D * still D + ((D : ℝ≥0∞)⁻¹ + still D) * (m * D : ℕ) := by
                rw [mul_still positive, inv_add_still positive, one_mul, Nat.cast_add]
            _ = (D : ℝ≥0∞)⁻¹ * (m * D : ℕ) + still D * (D + m * D : ℕ) := by
                push_cast
                ring
            _ ≤ _ := le_rfl
    rw [meanGaps]
    simp only [cost, Nat.cast_add]
    have (gap : List Round) := meanGaps_add positive (step D true question (π [question]) : ℝ≥0∞)
      (fun rest => (cost D (π.after question) (π [question]) (gap ++ rest) : ℝ≥0∞)) m
    simp only [this]
    rw [meanGap_add positive]
    refine le_trans ?_ (add_le_add le_rfl (ahead D (π.after question) (π [question])))
    have : (m + 1) * D ≤ step D true question (π [question]) + ((if π [question] then D - 1 else D) + m * D) := by
      rw [Nat.succ_mul]
      cases π [question] <;> simp [step] <;> omega
    exact_mod_cast this

/-- What is owed for `m` gaps on average. -/
theorem gaps_owed (positive : 0 < D) (m : ℕ) : (meanGaps D m fun rest => (owed D 1 rest : ℕ)) = m * meanLeast D := by
  induction m with
  | zero => simp [meanGaps, owed]
  | succ m ih =>
    have ahead (n : ℕ) : ∀ x, 0 < x → n + x = D + 1 → (meanGap D n fun gap => meanGaps D m fun rest => (owed D x (gap ++ rest) : ℕ)) =
        (x - 1 : ℕ) + ∑ i ∈ Finset.range n, still D ^ i + m * meanLeast D := by
      induction n with
      | zero =>
        rintro x _ is
        obtain rfl : x = D + 1 := by omega
        rw [meanGap]
        simp only [List.append_assoc, List.singleton_append, owed_silence, Nat.cast_add]
        rw [meanGaps_add positive, ih, min_eq_right (by omega)]
        simp
      | succ n ahead =>
        intro x some is
        have asked : (meanGaps D m fun rest => (owed D x ([question] ++ rest) : ℕ)) = x + m * meanLeast D := by
          simp only [List.singleton_append, owed, ite_true, Nat.cast_add]
          rw [meanGaps_add positive, ih, min_eq_left (by omega)]
        have later := ahead (x + 1) (by omega) (by omega)
        rw [meanGap, asked]
        simp only [List.cons_append, owed, Bool.false_eq_true, ite_false]
        rw [later, Nat.add_sub_cancel, geom_sum_succ]
        have whole : ((x - 1 : ℕ) : ℝ≥0∞) + 1 = x := by exact_mod_cast (by omega : x - 1 + 1 = x)
        calc (D : ℝ≥0∞)⁻¹ * (x + m * meanLeast D) + still D * (x + ∑ i ∈ Finset.range n, still D ^ i + m * meanLeast D)
            = ((D : ℝ≥0∞)⁻¹ + still D) * (x + m * meanLeast D) + still D * ∑ i ∈ Finset.range n, still D ^ i := by ring
          _ = x + m * meanLeast D + still D * ∑ i ∈ Finset.range n, still D ^ i := by rw [inv_add_still positive, one_mul]
          _ = _ := by
            nth_rw 1 [← whole]
            ring
    rw [meanGaps, ahead D 1 one_pos rfl]
    push_cast
    rw [meanLeast]
    ring

/-! ## The mean over rounds and the mean over coins -/

section Chance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem measurable_cost (D : ℕ) {π : Ω → Policy} (measurable : ∀ rounds, Measurable fun ω => π ω rounds) {held : Ω → Bool}
    (start : Measurable held) (rounds : List Round) :
    Measurable fun ω => (cost D (π ω) (held ω) rounds : ℝ≥0∞) := by
  induction rounds generalizing π held with
  | nil => simp only [cost, measurable_const]
  | cons r rest ih =>
    simp only [cost, Nat.cast_add]
    refine Measurable.add ?_ (ih (fun rounds => measurable (r :: rounds)) (measurable [r]))
    exact (Measurable.of_discrete (f := fun b : Bool × Bool => (step D b.1 r b.2 : ℝ≥0∞))).comp (start.prodMk (measurable [r]))

theorem measurable_meanGap {f : Ω → List Round → ℝ≥0∞} (measurable : ∀ rounds, Measurable fun ω => f ω rounds) (n : ℕ) :
    Measurable fun ω => meanGap D n (f ω) := by
  induction n generalizing f with
  | zero => exact measurable _
  | succ n ih => exact ((measurable _).const_mul _).add ((ih fun gap => measurable (quiet :: gap)).const_mul _)

theorem measurable_meanGaps {f : Ω → List Round → ℝ≥0∞} (measurable : ∀ rounds, Measurable fun ω => f ω rounds) (m : ℕ) :
    Measurable fun ω => meanGaps D m (f ω) := by
  induction m generalizing f with
  | zero => exact measurable _
  | succ m ih => exact measurable_meanGap (fun gap => ih fun rest => measurable (gap ++ rest)) D

theorem lintegral_meanGap {f : Ω → List Round → ℝ≥0∞} (measurable : ∀ rounds, Measurable fun ω => f ω rounds) (n : ℕ) :
    ∫⁻ ω, meanGap D n (f ω) ∂μ = meanGap D n fun rounds => ∫⁻ ω, f ω rounds ∂μ := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [meanGap]
    rw [lintegral_add_left ((measurable _).const_mul _), lintegral_const_mul _ (measurable _),
      lintegral_const_mul _ (measurable_meanGap (fun gap => measurable (quiet :: gap)) n), ih fun gap => measurable (quiet :: gap)]

theorem lintegral_meanGaps {f : Ω → List Round → ℝ≥0∞} (measurable : ∀ rounds, Measurable fun ω => f ω rounds) (m : ℕ) :
    ∫⁻ ω, meanGaps D m (f ω) ∂μ = meanGaps D m fun rounds => ∫⁻ ω, f ω rounds ∂μ := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [meanGaps]
    rw [lintegral_meanGap fun gap => measurable_meanGaps (fun rest => measurable (gap ++ rest)) m]
    exact congrArg _ (funext fun gap => ih fun rest => measurable (gap ++ rest))

end Chance

/-- **No policy with coins keeps a smaller factor**, not even if the source is never edited. -/
theorem factor_le_of_good (positive : 0 < D) (R : RandomPolicy) {c : ℝ≥0∞}
    (good : ∀ rounds, R.cost D rounds ≤ c * best D false rounds) : factor D ≤ c := by
  have nonzero := meanLeast_ne_zero positive
  have finite := meanLeast_ne_top positive
  rcases eq_or_ne c ⊤ with rfl | small
  · exact le_top
  -- on the average over `m` gaps
  have each (m : ℕ) : (D : ℝ≥0∞) + m * D ≤ c * (D + m * meanLeast D) := by
    calc (D : ℝ≥0∞) + m * D ≤ D + ∫⁻ ω, meanGaps D m (fun rest => (cost D (R.hold ω) true (question :: rest) : ℕ)) ∂R.chance := by
          refine add_le_add le_rfl ?_
          calc (m : ℝ≥0∞) * D = ∫⁻ _, ((m * D : ℕ) : ℝ≥0∞) ∂R.chance := by rw [lintegral_const, measure_univ, mul_one, Nat.cast_mul]
            _ ≤ _ := lintegral_mono fun ω => gaps_cost positive m (R.hold ω)
      _ = meanGaps D m fun rest => R.cost D (question :: rest) := by
          have measurable (rest : List Round) : Measurable fun ω => ((cost D (R.hold ω) true (question :: rest) : ℕ) : ℝ≥0∞) :=
            measurable_cost D R.measurable measurable_const _
          rw [lintegral_meanGaps measurable, ← meanGaps_add positive]
          refine congrArg _ (funext fun rest => ?_)
          rw [RandomPolicy.cost]
          simp only [cost_question _ false, Bool.false_eq_true, ite_false, Nat.cast_add]
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ meanGaps D m fun rest => c * (D + (owed D 1 rest : ℕ)) :=
          meanGaps_mono (fun rest => (good _).trans (le_of_eq (by rw [best_question D rfl, Nat.cast_add]))) m
      _ = c * (D + m * meanLeast D) := by rw [meanGaps_mul, meanGaps_add positive, gaps_owed positive]
  rw [factor, ENNReal.div_le_iff nonzero finite]
  -- and with `m` growing the first derivation does not count
  refine le_of_forall_mul_le (ENNReal.mul_ne_top small (ENNReal.natCast_ne_top D)) fun m => ?_
  calc (m : ℝ≥0∞) * D ≤ D + m * D := le_add_self
    _ ≤ c * (D + m * meanLeast D) := each m
    _ = c * D + m * (c * meanLeast D) := by ring

/-- **The exact factor with coins is `1 / (1 - (1 - 1/D) ^ D)`** (`factor_eq`), with edits as without them. -/
theorem exact_factor_with_coins (positive : 0 < D) :
    IsLeast {c : ℝ≥0∞ | ∃ R : RandomPolicy.{0}, ∀ rounds, R.cost D rounds ≤ c * best D false rounds} (factor D) :=
  ⟨exists_random_policy positive, fun _ ⟨R, good⟩ => factor_le_of_good positive R good⟩

/-! ## Whole units are needed -/

/-- A round in which holding costs `u` times as much. -/
def Round.scale (u : ℕ) (r : Round) : Round := ⟨r.asked, u * r.keep⟩

theorem step_scale (u : ℕ) (held : Bool) (r : Round) (holds : Bool) :
    step (u * D) held (r.scale u) holds = u * step D held r holds := by
  obtain ⟨asked, keep⟩ := r
  cases held <;> cases asked <;> cases holds <;> simp [step, Round.scale, Nat.mul_add]

theorem cost_scale (u : ℕ) (π : Policy) (held : Bool) (rounds : List Round) :
    cost (u * D) π held (rounds.map (Round.scale u)) = u * cost D (fun h => π (h.map (Round.scale u))) held rounds := by
  induction rounds generalizing π held with
  | nil => rfl
  | cons r rest ih =>
    rw [List.map_cons, cost, cost, ih (π.after _), step_scale, Nat.mul_add]
    rfl

theorem best_scale (u : ℕ) (held : Bool) (rounds : List Round) :
    best (u * D) held (rounds.map (Round.scale u)) = u * best D held rounds := by
  induction rounds generalizing held with
  | nil => rfl
  | cons r rest ih =>
    rw [List.map_cons, best, best, ih, ih, step_scale, step_scale, ← Nat.mul_add, ← Nat.mul_add, Nat.mul_min_mul_left]

/-- **If all rounds cost multiples of a quiet round** `u`, and a derivation `D` of them, the factor `2 - 1/D` can be kept. -/
theorem exists_good_scaled (positive : 0 < D) (u : ℕ) (some : 0 < u) :
    ∃ π : Policy, ∀ rounds : List Round,
      (cost (u * D) π false (rounds.map (Round.scale u)) : ℝ≥0∞) ≤ (2 * D - 1 : ℕ) / D * best (u * D) false (rounds.map (Round.scale u)) := by
  refine ⟨fun h => patient (D - 1) none (h.map fun r => ⟨r.asked, r.keep / u⟩), fun rounds => ?_⟩
  rw [cost_scale, best_scale]
  have same : (fun h : List Round => patient (D - 1) none ((h.map (Round.scale u)).map fun r => ⟨r.asked, r.keep / u⟩)) =
      patient (D - 1) none := by
    funext h
    rw [List.map_map]
    refine congrArg _ ((List.map_congr_left fun r _ => ?_).trans (List.map_id h))
    simp [Round.scale, Nat.mul_div_cancel_left _ some]
  rw [same, Nat.cast_mul, Nat.cast_mul, mul_left_comm]
  exact mul_le_mul' le_rfl (cost_patient_le positive rounds)

/-- **A repair that costs a part of a quiet round can matter.**  Let a quiet round cost 5 and a derivation 15, three quiet
rounds.  Then `2 - 1/3` can be kept as long as nothing is edited (`exists_good_scaled`).  If an edit makes a round cost 6, no
policy keeps it. -/
theorem parts_matter (π : Policy) :
    ∃ rounds : List Round, (∀ r ∈ rounds, r = ⟨true, 5⟩ ∨ r = ⟨false, 6⟩) ∧ 5 * best 15 false rounds < 3 * cost 15 π false rounds := by
  -- what may still be lost, after a question
  have lost (n : ℕ) : ∀ (π : Policy) (allowed : ℕ), allowed < 5 * (n + 1) → allowed < 33 →
      ∃ rest : List Round, (∀ r ∈ rest, r = ⟨true, 5⟩ ∨ r = ⟨false, 6⟩) ∧
        5 * owed 15 5 rest + allowed < 3 * cost 15 π true (⟨true, 5⟩ :: rest) := by
    induction n with
    | zero =>
      intro π allowed few _
      cases now : π [⟨true, 5⟩] with
      | true =>
        refine ⟨[], by simp, ?_⟩
        simp only [owed, cost, now, step]
        simp
        omega
      | false =>
        refine ⟨[⟨true, 5⟩], by simp, ?_⟩
        simp only [owed, cost, now, step]
        simp
        omega
    | succ n ih =>
      intro π allowed few small
      cases now : π [⟨true, 5⟩] with
      | false =>
        obtain ⟨rest, fine, less⟩ := ih (π.after ⟨true, 5⟩) (allowed - 20) (by omega) (by omega)
        refine ⟨⟨true, 5⟩ :: rest, by simpa using fine, ?_⟩
        rw [cost, now]
        simp only [cost, step, owed] at less ⊢
        simp at less ⊢
        omega
      | true =>
        cases later : π.after ⟨true, 5⟩ [⟨false, 6⟩] with
        | true =>
          refine ⟨[⟨false, 6⟩], by simp, ?_⟩
          rw [cost, now, cost, later]
          simp only [cost, step, owed]
          simp
          omega
        | false =>
          obtain ⟨rest, fine, less⟩ := ih ((π.after ⟨true, 5⟩).after ⟨false, 6⟩) (allowed - 5) (by omega) (by omega)
          refine ⟨⟨false, 6⟩ :: ⟨true, 5⟩ :: rest, by simpa using fine, ?_⟩
          rw [cost, now, cost, later]
          simp only [cost, step, owed] at less ⊢
          simp at less ⊢
          omega
  obtain ⟨rest, fine, less⟩ := lost 6 π 30 (by omega) (by omega)
  refine ⟨⟨true, 5⟩ :: rest, by simpa using fine, ?_⟩
  rw [best_question 15 rfl]
  simp only [cost, step] at less ⊢
  simp at less ⊢
  omega

/-! ## Examples -/

/-- If a derivation costs four quiet rounds, the factors are `7/4` without coins and `256/175`, about `1.46`, with them. -/
example : (factor 4).toReal = 256 / 175 := by
  rw [factor_eq (by omega)]
  norm_num

/-- Whoever never lets go pays without end after one question. -/
theorem holding_for_ever_unbounded (n : ℕ) :
    cost D (fun _ => true) false (question :: List.replicate n quiet) = D + 1 + n ∧
      best D false (question :: List.replicate n quiet) = D := by
  have held (n : ℕ) : cost D (fun _ => true) true (List.replicate n quiet) = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have same : (Policy.after (fun _ => true) quiet) = fun _ => true := rfl
      rw [List.replicate_succ, cost, same, ih]
      simp [step, Nat.add_comm]
  have none (n x : ℕ) : owed D x (List.replicate n quiet) = 0 := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, owed, ih]
  have same : (Policy.after (fun _ => true) question) = fun _ => true := rfl
  constructor
  · rw [cost, same, held]
    simp [step]
  · rw [best_question D rfl, none, Nat.add_zero]

end Mettapedia.Machines.Resources.RepairedDerivations
