module

public import Mettapedia.Logic.WorldModel.DefiniteViews.Budget
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# With coins the price of a question is almost linear

There are infinitely many yes/no questions, and one agent with coins is to hold a coherent view of all of
them at once.  Without coins it may have to change its answer to question `q` as often as `2 ^ q` times.

* `averagePrice_budgetAgent_le`: with coins, against sources that are fixed in advance, one agent changes its
  answer to every question `q` at most `2 (q + 1) ℓ (ℓ + 1)` times on average, where `ℓ` is the logarithm of
  `q + 2` to the base two.  The questions are answered in groups of `2, 4, 8, …`, and group `k` gets the share
  `1 / ((k + 1) (k + 2))` of a `Budget`.  The weight of an answer to group `k` is then the power
  `(k + 1) / (2 k + 6)` of the sum of the weights of its continuations (`exponent_doublingBudget`).
* `quadratic_price`: much less is impossible.  Every agent with coins that never contradicts what it was
  told meets a source, fixed in advance, on which its answers to the first `8 n` questions change at least
  `n (n + 1)` times on average.  The source first leaves only a code, a set of views any two of which differ
  in more than `n` answers, and then excludes its members in a random order.  So some question `q < 8 n`
  costs at least `(n + 1) / 8` (`exists_question_with_linear_price`).

Hence the best exponent is one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter MeasureTheory
open scoped ENNReal

universe uW uL uO

variable {World : Type uW} {Law : Type uL}

/-! ## Groups of 2, 4, 8, … questions -/

/-- Group `j` has `2 ^ (j + 1)` questions. -/
def doubling (j : ℕ) : ℕ := 2 ^ (j + 1)

theorem doubling_pos (j : ℕ) : 0 < doubling j := pow_pos two_pos _

theorem firstOf_doubling (j : ℕ) : firstOf doubling j + 2 = 2 ^ (j + 1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [firstOf_succ, pow_succ 2 (j + 1), doubling]
    omega

/-- The answers to one group, as one answer. -/
abbrev GroupAnswer (j : ℕ) : Type := Fin (doubling j) → Bool

theorem card_groupAnswer (j : ℕ) : Fintype.card (GroupAnswer j) = 2 ^ 2 ^ (j + 1) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, doubling]

theorem log_card_groupAnswer (j : ℕ) : Real.log (Fintype.card (GroupAnswer j)) = 2 ^ (j + 1) * Real.log 2 := by
  rw [card_groupAnswer]
  push_cast
  rw [Real.log_pow]
  push_cast
  rfl

/-- The sum of `1 / ((k + 1) (k + 2))` telescopes to one. -/
theorem hasSum_shares : HasSum (fun k : ℕ => 1 / (((k : ℝ) + 1) * (k + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k => by positivity]
  have partial_ (n : ℕ) : ∑ k ∈ Finset.range n, 1 / (((k : ℝ) + 1) * (k + 2)) = 1 - 1 / (n + 1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  simp only [partial_]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat

/-- **The budget**: group `k` gets the share `1 / ((k + 1) (k + 2))`. -/
noncomputable def doublingBudget : Budget GroupAnswer where
  share k := 1 / (((k : ℝ) + 1) * (k + 2))
  positive k := by positivity
  summable := hasSum_shares.summable
  two_answers k := by
    rw [card_groupAnswer]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ 2 ^ (k + 1) := Nat.pow_le_pow_right two_pos (Nat.one_le_two_pow)
  falling k := by
    rw [log_card_groupAnswer, log_card_groupAnswer]
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    refine div_le_div₀ (by positivity) (one_div_le_one_div_of_le (by positivity) (by nlinarith)) (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ _)) (by positivity))

/-- **The exponents of this budget** are `1/6, 2/8, 3/10, 4/12, …` -/
theorem exponent_doublingBudget (k : ℕ) : doublingBudget.exponents.exponent k = (k + 1) / (2 * (k + 3)) := by
  have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  change (_ / Real.log _) / (_ / Real.log _) = _
  rw [log_card_groupAnswer, log_card_groupAnswer]
  simp only [doublingBudget]
  push_cast
  field_simp
  ring

/-- What the levels below `k` cost with this budget. -/
theorem priceBound_doubling_le (k : ℕ) :
    priceBound doublingBudget.exponents k ≤ 2 * Real.log 2 * (k * (k + 1)) * (2 ^ k - 1) := by
  have whole : doublingBudget.rest 0 = 1 := hasSum_shares.tsum_eq
  have positive : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rw [Budget.priceBound_eq, whole]
  calc ∑ i ∈ Finset.range k, 1 * (doublingBudget.size i / doublingBudget.share i)
      = ∑ i ∈ Finset.range k, 2 * Real.log 2 * ((i + 1) * (i + 2)) * 2 ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Budget.size, log_card_groupAnswer]
        simp only [doublingBudget]
        field_simp
        ring
    _ ≤ ∑ i ∈ Finset.range k, 2 * Real.log 2 * (k * (k + 1)) * 2 ^ i := by
        refine Finset.sum_le_sum fun i member => ?_
        have less : (i + 1 : ℝ) ≤ k := by exact_mod_cast Finset.mem_range.mp member
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        have : ((i : ℝ) + 1) * (i + 2) ≤ k * (k + 1) :=
          mul_le_mul less (by linarith) (by linarith) (by linarith)
        gcongr
    _ = _ := by
        rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
        norm_num

/-- **One agent with coins for all questions at once**: the drawing agent with this budget, read question by
question. -/
noncomputable def budgetAgent (Sat : World → Law → Prop) (ask : World → ℕ → Bool) :
    RandomAgent.{uL, 0, 0} Law fun _ => Bool :=
  (drawnAgent doublingBudget.exponents Sat (askGroups doubling ask)).single doubling_pos

/-- **Its price is almost linear**: on every source that is satisfiable so far it changes its answer to
question `q` on average at most `2 (q + 1) ℓ (ℓ + 1)` times, where `ℓ` is the logarithm of `q + 2` to the base
two, rounded down. -/
theorem averagePrice_budgetAgent_le {Sat : World → Law → Prop} {ask : World → ℕ → Bool} {L : ℕ → Law}
    (soFar : SatisfiableSoFar Sat L) (q : ℕ) : averagePrice (budgetAgent Sat ask) q L ≤
      (2 * (q + 1) * (Nat.log 2 (q + 2) * (Nat.log 2 (q + 2) + 1)) : ℕ) := by
  refine (averagePrice_single_le doubling_pos _ q L).trans
    ((averagePrice_drawnAgent_le (ask := askGroups doubling ask) doublingBudget.exponents soFar _).trans ?_)
  let k : ℕ := groupOf doubling_pos q + 1
  change ENNReal.ofReal (priceBound doublingBudget.exponents k) ≤ _
  have size : 2 ^ (groupOf doubling_pos q + 1) ≤ q + 2 := by
    have := firstOf_groupOf_le doubling_pos q
    have := firstOf_doubling (groupOf doubling_pos q)
    omega
  have log : k ≤ Nat.log 2 (q + 2) := Nat.le_log_of_pow_le one_lt_two size
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((priceBound_doubling_le k).trans ?_)
  have small : 2 * Real.log 2 ≤ 2 := by linarith [Real.log_two_lt_d9]
  have power : (2 : ℝ) ^ k - 1 ≤ q + 1 := by
    have : (2 : ℝ) ^ k ≤ q + 2 := by exact_mod_cast size
    linarith
  have one : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have log' : (k : ℝ) ≤ Nat.log 2 (q + 2) := by exact_mod_cast log
  push_cast
  calc 2 * Real.log 2 * (k * (k + 1)) * (2 ^ k - 1)
      ≤ 2 * (Nat.log 2 (q + 2) * (Nat.log 2 (q + 2) + 1)) * (q + 1) := by gcongr
    _ = _ := by ring

/-- Almost surely it never contradicts what it was told. -/
theorem neverContradicts_budgetAgent (Sat : World → Law → Prop) (ask : World → ℕ → Bool) (m : ℕ) :
    NeverContradicts Sat ask m (budgetAgent Sat ask) :=
  NeverContradicts.single doubling_pos (fun m => neverContradicts_drawnAgent _ m) m

/-- On every source that is satisfiable so far it almost surely settles on a view that is coherent so far. -/
theorem settles_budgetAgent {Sat : World → Law → Prop} {ask : World → ℕ → Bool} {L : ℕ → Law}
    (soFar : SatisfiableSoFar Sat L) : ∀ᵐ outcome ∂(budgetAgent Sat ask).coins,
      ∃ v, Settles (run ((budgetAgent Sat ask).agent outcome) L) v ∧ CoherentSoFar Sat ask L v := by
  have settles := settles_drawnAgent (ask := askGroups doubling ask) doublingBudget.exponents soFar
  exact settles.mono fun outcome ⟨v, settles, coherent⟩ =>
    ⟨single doubling_pos v, settles.single doubling_pos, coherent.single doubling_pos⟩

/-! ## Codes -/

/-- `1 + b / 2 ≤ H (2 ^ b)`. -/
theorem le_harmonicSum_two_pow (b : ℕ) : (b + 2 : ℕ) ≤ 2 * harmonicSum (2 ^ b) := by
  induction b with
  | zero => simp [harmonicSum]
  | succ b ih =>
    have double : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
    rw [harmonicSum, double, Finset.sum_range_add, ← harmonicSum, mul_add]
    have later : 1 ≤ 2 * ∑ i ∈ Finset.range (2 ^ b), ((2 ^ b + i + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      have count : (2 : ℝ≥0∞) * ∑ _i ∈ Finset.range (2 ^ b), ((2 * 2 ^ b : ℕ) : ℝ≥0∞)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
        push_cast
        exact ENNReal.mul_inv_cancel (by simp) (by finiteness)
      rw [← count]
      gcongr with i member
      have := Finset.mem_range.mp member
      omega
    calc ((b + 1 + 2 : ℕ) : ℝ≥0∞) = (b + 2 : ℕ) + 1 := by push_cast; ring
      _ ≤ _ := add_le_add ih later

/-- A ball in the space of answers to `8 n` yes/no questions: at most `32 ^ n` ways differ from a given one in
at most `n` answers. -/
theorem card_ball_le (n : ℕ) (x : Fin (8 * n) → Bool) :
    (Finset.univ.filter fun y => hammingDist x y ≤ n).card ≤ 32 ^ n := by
  classical
  -- give the way `y` the weight `8` to the number of answers in which it agrees with `x`
  have total : ∑ y : Fin (8 * n) → Bool, ∏ i, (if x i = y i then 8 else 1) = 9 ^ (8 * n) := by
    have := (Finset.prod_univ_sum (fun _ : Fin (8 * n) => (Finset.univ : Finset Bool))
      fun i b => if x i = b then 8 else 1).symm
    rw [Fintype.piFinset_univ] at this
    rw [this]
    have each (i : Fin (8 * n)) : ∑ b : Bool, (if x i = b then 8 else 1) = 9 := by cases x i <;> rfl
    rw [Finset.prod_congr rfl fun i _ => each i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have heavy (y : Fin (8 * n) → Bool) (near : hammingDist x y ≤ n) :
      8 ^ (7 * n) ≤ ∏ i, (if x i = y i then 8 else 1) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have split := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (8 * n))))
      fun i => x i = y i
    rw [Finset.card_univ, Fintype.card_fin] at split
    change (Finset.univ.filter fun i => ¬ x i = y i).card ≤ n at near
    omega
  have bound : (Finset.univ.filter fun y => hammingDist x y ≤ n).card * 8 ^ (7 * n) ≤ 9 ^ (8 * n) := by
    rw [← total, ← smul_eq_mul]
    exact (Finset.card_nsmul_le_sum _ _ _ fun y member => heavy y (Finset.mem_filter.mp member).2).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have power : 9 ^ (8 * n) ≤ 32 ^ n * 8 ^ (7 * n) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) n
  exact Nat.le_of_mul_le_mul_right (bound.trans power) (by positivity)

/-- **A code**: at least `8 ^ n` ways to answer `8 n` yes/no questions, any two of which differ in more than
`n` answers.  Any code that cannot be enlarged is that large (Gilbert, Varshamov). -/
theorem exists_code (n : ℕ) : ∃ C : Finset (Fin (8 * n) → Bool), 8 ^ n ≤ C.card ∧
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → n < hammingDist x y := by
  classical
  let Code (C : Finset (Fin (8 * n) → Bool)) : Prop := ∀ x ∈ C, ∀ y ∈ C, x ≠ y → n < hammingDist x y
  obtain ⟨C, member, largest⟩ := Finset.exists_max_image (Finset.univ.filter Code) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x inside => absurd inside (Finset.notMem_empty x)⟩⟩
  have code : Code C := (Finset.mem_filter.mp member).2
  refine ⟨C, ?_, code⟩
  have cover : (Finset.univ : Finset (Fin (8 * n) → Bool)) ⊆
      C.biUnion fun x => Finset.univ.filter fun y => hammingDist x y ≤ n := by
    intro y _
    by_contra outside
    have far (x : Fin (8 * n) → Bool) (inside : x ∈ C) : n < hammingDist x y := by
      by_contra near
      exact outside (Finset.mem_biUnion.mpr
        ⟨x, inside, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp near⟩⟩)
    have new : y ∉ C := fun inside => by simpa using far y inside
    have longer : Code (insert y C) := by
      intro x hx z hz different
      rcases Finset.mem_insert.mp hx with equal | hx <;> rcases Finset.mem_insert.mp hz with equal' | hz
      · exact absurd (equal.trans equal'.symm) different
      · rw [equal, hammingDist_comm]
        exact far z hz
      · rw [equal']
        exact far x hx
      · exact code x hx z hz different
    have := largest _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, longer⟩)
    rw [Finset.card_insert_of_notMem new] at this
    omega
  have count := (Finset.card_le_card cover).trans (Finset.card_biUnion_le_card_mul C _ (32 ^ n)
    fun x _ => card_ball_le n x)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at count
  have power : 2 ^ (8 * n) = 8 ^ n * 32 ^ n := by
    rw [pow_mul, ← mul_pow]
    norm_num
  exact Nat.le_of_mul_le_mul_right (power ▸ count) (by positivity)

/-! ## The lower bound -/

/-- When every change of the first `m` answers changes more than `d` of them, the prices add up to more than
`d` times the number of these changes. -/
theorem mul_encard_laterChanges_le {r : ℕ → ℕ → Bool} {m start d : ℕ}
    (far : ∀ n ∈ laterChanges (A := fun _ => Bool) r m start,
      d < hammingDist (beginning (A := fun _ => Bool) m (r (n + 1))) (beginning (A := fun _ => Bool) m (r n))) :
    ((d + 1 : ℕ) : ℝ≥0∞) * ((laterChanges (A := fun _ => Bool) r m start).encard : ℝ≥0∞) ≤
      ∑ q ∈ Finset.range m, (price (A := fun _ => Bool) r q : ℝ≥0∞) := by
  classical
  let S : Set ℕ := laterChanges (A := fun _ => Bool) r m start
  have count : ((S.encard : ℕ∞) : ℝ≥0∞) = ∑' n, S.indicator 1 n := by
    rw [← ENNReal.tsum_set_one, tsum_subtype S fun _ => (1 : ℝ≥0∞)]
    rfl
  change ((d + 1 : ℕ) : ℝ≥0∞) * (S.encard : ℝ≥0∞) ≤ _
  rw [count, ← ENNReal.tsum_mul_left]
  simp only [price_eq_tsum]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_le_tsum fun n => ?_
  by_cases inside : n ∈ S
  · rw [Set.indicator_of_mem inside, Pi.one_apply, mul_one]
    have changed : ∑ q ∈ Finset.range m, ({n | r (n + 1) q ≠ r n q} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞) n =
        (hammingDist (beginning (A := fun _ => Bool) m (r (n + 1))) (beginning (A := fun _ => Bool) m (r n)) : ℕ) := by
      rw [hammingDist, Finset.card_filter, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range
        (fun q => ({n | r (n + 1) q ≠ r n q} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞) n)]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases different : r (n + 1) q = r n q
      · simp [beginning, different]
      · simp [beginning, different]
    rw [changed]
    exact_mod_cast far n inside
  · rw [Set.indicator_of_notMem inside, mul_zero]
    exact zero_le

/-- **With coins the prices of the first `8 n` questions add up to at least `n (n + 1)`** on some source that
is fixed in advance, for every agent that never contradicts what it was told. -/
theorem quadratic_price (n : ℕ) (R : RandomAgent.{0, 0, uO} (Exclusion fun _ => Bool) fun _ => Bool)
    (honest : NeverContradicts Exclusion.Holds id (8 * n) R) :
    ∃ L, Satisfiable Exclusion.Holds L ∧
      (n * (n + 1) : ℕ) ≤ ∑ q ∈ Finset.range (8 * n), averagePrice R q L := by
  classical
  obtain ⟨C, large, code⟩ := exists_code n
  have nonempty : C.Nonempty := Finset.card_pos.mp ((pow_pos (by norm_num) n).trans_le large)
  have : Nonempty C := nonempty.to_subtype
  -- first exclude all ways that are not in the code
  let before : List (Exclusion fun _ => Bool) :=
    (Finset.univ.filter fun p : Fin (8 * n) → Bool => p ∉ C).toList.map Exclusion.first
  have told {x : ℕ → Bool} : x ∈ possible Exclusion.Holds before ↔ beginning (8 * n) x ∈ C := by
    rw [mem_possible]
    constructor
    · intro all
      by_contra outside
      exact all (Exclusion.first (beginning (8 * n) x)) (List.mem_map.mpr
        ⟨_, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, outside⟩), rfl⟩) rfl
    · intro inside law member
      obtain ⟨p, excluded, rfl⟩ := List.mem_map.mp member
      have outside : p ∉ C := (Finset.mem_filter.mp (Finset.mem_toList.mp excluded)).2
      exact fun same => outside (same ▸ inside)
  let extend (p : Fin (8 * n) → Bool) (q : ℕ) : Bool := if less : q < 8 * n then p ⟨q, less⟩ else false
  have extends_ (p : Fin (8 * n) → Bool) : beginning (A := fun _ => Bool) (8 * n) (extend p) = p :=
    funext fun i => by simp [beginning, extend]
  obtain ⟨L, satisfiable, begins, forced⟩ := exists_source_for_coins (ask := id) R honest
    (V := C) Subtype.val Subtype.val_injective before
    (fun p => ⟨extend p.1, told.mpr ((extends_ p.1).symm ▸ p.2), extends_ p.1⟩)
    (fun w member => ⟨⟨_, told.mp member⟩, rfl⟩) (fun p => Exclusion.first p.1) (fun _ _ => Iff.rfl)
    Exclusion.nothing fun _ => trivial
  refine ⟨L, satisfiable, ?_⟩
  let S (outcome : R.Outcome) : Set ℕ := laterChanges (run (R.agent outcome) L) (8 * n) before.length
  -- afterwards every change leads from one member of the code to another
  have pay : ∀ᵐ outcome ∂R.coins, ((n + 1 : ℕ) : ℝ≥0∞) * ((S outcome).encard : ℝ≥0∞) ≤
      ∑ q ∈ Finset.range (8 * n), (price (run (R.agent outcome) L) q : ℝ≥0∞) := by
    have honestly : ∀ᵐ outcome ∂R.coins, ∀ k, ∃ w ∈ possible Exclusion.Holds (history L k),
        beginning (8 * n) (id w) = beginning (8 * n) (run (R.agent outcome) L k) :=
      ae_all_iff.mpr fun k => honest _ (satisfiable.soFar k)
    refine honestly.mono fun outcome good => mul_encard_laterChanges_le fun k ⟨late, changed⟩ => ?_
    have inside (j : ℕ) (late : before.length ≤ j) : beginning (8 * n) (run (R.agent outcome) L j) ∈ C := by
      obtain ⟨w, member, same⟩ := good j
      have first : w ∈ possible Exclusion.Holds (history L before.length) := possible_anti L late member
      rw [begins] at first
      exact same ▸ told.mp first
    exact code _ (inside (k + 1) (late.trans (Nat.le_succ k))) _ (inside k late) changed
  have enough : ((n : ℕ) : ℝ≥0∞) ≤ ∫⁻ outcome, ((S outcome).encard : ℝ≥0∞) ∂R.coins := by
    have : ((n + 1 : ℕ) : ℝ≥0∞) ≤ harmonicSum (Fintype.card C) := by
      have power : 2 ^ (3 * n) ≤ Fintype.card C := by
        rw [Fintype.card_coe, pow_mul]
        exact large
      refine le_trans ?_ (harmonicSum_mono power)
      have := le_harmonicSum_two_pow (3 * n)
      have half : (2 : ℝ≥0∞) * (n + 1 : ℕ) ≤ 2 * harmonicSum (2 ^ (3 * n)) := by
        refine le_trans ?_ this
        exact_mod_cast (by omega : 2 * (n + 1) ≤ 3 * n + 2)
      exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp half
    have := this.trans forced
    rw [Nat.cast_add, Nat.cast_one] at this
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp this
  calc ((n * (n + 1) : ℕ) : ℝ≥0∞) = (n + 1 : ℕ) * (n : ℕ) := by push_cast; ring
    _ ≤ (n + 1 : ℕ) * ∫⁻ outcome, ((S outcome).encard : ℝ≥0∞) ∂R.coins := by gcongr
    _ ≤ ∫⁻ outcome, (n + 1 : ℕ) * ((S outcome).encard : ℝ≥0∞) ∂R.coins := lintegral_const_mul_le _ _
    _ ≤ ∫⁻ outcome, ∑ q ∈ Finset.range (8 * n), (price (run (R.agent outcome) L) q : ℝ≥0∞) ∂R.coins :=
        lintegral_mono_ae pay
    _ = ∑ q ∈ Finset.range (8 * n), averagePrice R q L :=
        lintegral_finsetSum _ fun q _ => R.measurable_price L q

/-- **Linear is necessary**: for every `n > 0` some question below `8 n` costs at least `(n + 1) / 8`. -/
theorem exists_question_with_linear_price {n : ℕ} (positive : 0 < n)
    (R : RandomAgent.{0, 0, uO} (Exclusion fun _ => Bool) fun _ => Bool)
    (honest : NeverContradicts Exclusion.Holds id (8 * n) R) :
    ∃ L, Satisfiable Exclusion.Holds L ∧ ∃ q < 8 * n, (n + 1 : ℕ) ≤ 8 * averagePrice R q L := by
  obtain ⟨L, satisfiable, total⟩ := quadratic_price n R honest
  refine ⟨L, satisfiable, ?_⟩
  by_contra none
  have small (q : ℕ) (less : q < 8 * n) : 8 * averagePrice R q L < (n + 1 : ℕ) :=
    not_le.mp fun enough => none ⟨q, less, enough⟩
  have sum : ∑ q ∈ Finset.range (8 * n), 8 * averagePrice R q L <
      ∑ _q ∈ Finset.range (8 * n), ((n + 1 : ℕ) : ℝ≥0∞) :=
    ENNReal.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩
      fun q member => small q (Finset.mem_range.mp member)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  have : (8 : ℝ≥0∞) * (n * (n + 1) : ℕ) ≤ 8 * ∑ q ∈ Finset.range (8 * n), averagePrice R q L := by gcongr
  have equal : (8 : ℝ≥0∞) * (n * (n + 1) : ℕ) = ((8 * n : ℕ) : ℝ≥0∞) * (n + 1 : ℕ) := by push_cast; ring
  exact absurd (equal ▸ this) (not_le.mpr sum)

end Mettapedia.Logic.WorldModel.DefiniteViews
