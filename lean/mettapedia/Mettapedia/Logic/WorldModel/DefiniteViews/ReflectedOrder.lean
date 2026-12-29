module

public import Mettapedia.Logic.WorldModel.DefiniteViews.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Topology.Compactness.Compact

/-!
# One agent for every source, and what it pays

Let every question have finitely many possible answers.  Order the views by the *reflected order*:
like the lexicographic order, but the answers to a question are read forwards after an even place and
backwards after an odd one.  For yes/no questions this is the reflected binary code of Frank Gray;
its point is that neighbours differ in one answer.  The agent `firstView` always gives the answers of
the first view that is still possible.

* `place`: the place of the first `k` answers in the reflected order.
* `price_firstView_le`: along any shrinking sequence of non-empty sets of views, the answer to
  question `q` changes at most `(a q - 1) * ∏ i < q, a i` times, where question `i` has `a i` possible
  answers.  For yes/no questions this is `2 ^ q`.
* `exists_agent`: hence one agent settles on every source whose finite parts are satisfiable, on a view
  that is coherent so far at every stage.  Worlds, laws and sources are arbitrary; no computability is
  assumed.  `exists_agent_coherent` is the case of laws that finitely many answers can refute.
* **Groups.**  The questions may be divided into groups, with one order for each group and no exchange
  between them.  The exponent then counts only the questions of the same group, and the joint result is
  coherent so far whenever the views that are coherent so far form a product over the groups
  (`groupwise_coherentSoFar`).  That is a condition on the final set of views, not on the wording of
  the laws: `Control.connected_but_independent`.  Without it the groups can end up incoherent
  (`Control.dependent_groups_fail`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter
open Mettapedia.Logic.WorldModel.OpenEnded
open Mettapedia.Logic.WorldModel.FiniteEvidence

universe uW uL uA uG

/-- Finitely many possible answers to every question, numbered from zero. -/
structure Numbering (A : ℕ → Type uA) where
  size : ℕ → ℕ
  num : ∀ q, A q → ℕ
  num_lt : ∀ q y, num q y < size q
  num_injective : ∀ q, Function.Injective (num q)

/-- Any finite types of answers can be numbered, with their cardinalities as sizes. -/
noncomputable def Numbering.ofFintype (A : ℕ → Type uA) [∀ q, Fintype (A q)] : Numbering A where
  size q := Fintype.card (A q)
  num q y := Fintype.equivFin (A q) y
  num_lt q y := (Fintype.equivFin (A q) y).isLt
  num_injective q := Fin.val_injective.comp (Fintype.equivFin (A q)).injective

/-- Yes/no questions: `false` is zero and `true` is one. -/
def Numbering.bool : Numbering fun _ => Bool where
  size _ := 2
  num _ := Bool.toNat
  num_lt _ y := by cases y <;> decide
  num_injective _ := by intro x y; cases x <;> cases y <;> decide

/-- Read `d` forwards after an even place, backwards after an odd one. -/
def reflect (a t d : ℕ) : ℕ := if t % 2 = 0 then d else a - 1 - d

theorem reflect_lt {a t d : ℕ} (h : d < a) : reflect a t d < a := by
  unfold reflect
  split <;> omega

theorem reflect_injective {a t d d' : ℕ} (h : d < a) (h' : d' < a)
    (same : reflect a t d = reflect a t d') : d = d' := by
  unfold reflect at same
  split at same <;> omega

variable {A : ℕ → Type uA} (N : Numbering A) (B : ℕ → Prop) [DecidablePred B]

/-- The place of the first `k` answers in the reflected order, looking only at the questions in `B`. -/
def place (x : ∀ q, A q) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if B k then N.size k * place x k + reflect (N.size k) (place x k) (N.num k (x k))
      else place x k

/-- The number of ways to answer those of the first `k` questions that lie in `B`. -/
def ways (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, if B i then N.size i else 1

variable {N B}

theorem place_succ_of_mem {x : ∀ q, A q} {k : ℕ} (h : B k) : place N B x (k + 1) =
    N.size k * place N B x k + reflect (N.size k) (place N B x k) (N.num k (x k)) := by
  simp [place, h]

theorem place_succ_of_not_mem {x : ∀ q, A q} {k : ℕ} (h : ¬ B k) :
    place N B x (k + 1) = place N B x k := by
  simp [place, h]

theorem place_lt_ways (x : ∀ q, A q) (k : ℕ) : place N B x k < ways N B k := by
  induction k with
  | zero => simp [place, ways]
  | succ k ih =>
    rw [ways, Finset.prod_range_succ, ← ways]
    by_cases h : B k
    · rw [place_succ_of_mem h, ite_eq_left h]
      have small := reflect_lt (t := place N B x k) (N.num_lt k (x k))
      calc N.size k * place N B x k + reflect (N.size k) (place N B x k) (N.num k (x k))
          < N.size k * place N B x k + N.size k := by omega
        _ = N.size k * (place N B x k + 1) := by ring
        _ ≤ N.size k * ways N B k := Nat.mul_le_mul_left _ ih
        _ = ways N B k * N.size k := Nat.mul_comm _ _
    · rw [place_succ_of_not_mem h, ite_eq_right h, mul_one]
      exact ih

/-- An earlier place of the first answers stays earlier whatever answers follow. -/
theorem place_lt_place {x y : ∀ q, A q} {k m : ℕ} (le : k ≤ m)
    (less : place N B x k < place N B y k) : place N B x m < place N B y m := by
  induction m, le using Nat.le_induction with
  | base => exact less
  | succ m _ ih =>
    by_cases h : B m
    · rw [place_succ_of_mem h, place_succ_of_mem h]
      have small := reflect_lt (t := place N B x m) (N.num_lt m (x m))
      calc N.size m * place N B x m + reflect (N.size m) (place N B x m) (N.num m (x m))
          < N.size m * (place N B x m + 1) := by rw [mul_add, mul_one]; omega
        _ ≤ N.size m * place N B y m := Nat.mul_le_mul_left _ ih
        _ ≤ _ := Nat.le_add_right _ _
    · rwa [place_succ_of_not_mem h, place_succ_of_not_mem h]

/-- The place determines the last answer. -/
theorem answer_eq_of_place_eq {x y : ∀ q, A q} {q : ℕ} (h : B q)
    (same : place N B x (q + 1) = place N B y (q + 1)) : x q = y q := by
  have before : place N B x q = place N B y q := by
    rcases lt_trichotomy (place N B x q) (place N B y q) with less | equal | less
    · exact absurd same (Nat.ne_of_lt (place_lt_place (Nat.le_succ q) less))
    · exact equal
    · exact absurd same.symm (Nat.ne_of_lt (place_lt_place (Nat.le_succ q) less))
  rw [place_succ_of_mem h, place_succ_of_mem h, before] at same
  exact N.num_injective q (reflect_injective (N.num_lt _ _) (N.num_lt _ _) (Nat.add_left_cancel same))

/-! ## The first possible view -/

variable (N B)

/-- The first place taken by a view in `K`, for the first `k` answers. -/
noncomputable def least (K : Set (∀ q, A q)) (k : ℕ) : ℕ := sInf ((fun x => place N B x k) '' K)

variable {N B}

theorem least_le {K : Set (∀ q, A q)} {x : ∀ q, A q} (member : x ∈ K) (k : ℕ) :
    least N B K k ≤ place N B x k := Nat.sInf_le ⟨x, member, rfl⟩

/-- One view takes the first place for all numbers of answers up to `k` at once. -/
theorem exists_least {K : Set (∀ q, A q)} (nonempty : K.Nonempty) (k : ℕ) :
    ∃ x ∈ K, ∀ j ≤ k, place N B x j = least N B K j := by
  obtain ⟨x, member, first⟩ := Nat.sInf_mem (nonempty.image fun x => place N B x k)
  refine ⟨x, member, fun j le => le_antisymm ?_ (least_le member j)⟩
  obtain ⟨y, member', first'⟩ := Nat.sInf_mem (nonempty.image fun x => place N B x j)
  by_contra later
  have less : place N B y j < place N B x j := by
    change place N B y j = least N B K j at first'
    omega
  have := place_lt_place le less
  have := least_le (N := N) (B := B) member' k
  change place N B x k = least N B K k at first
  omega

theorem least_mono {K K' : Set (∀ q, A q)} (sub : K' ⊆ K) (nonempty : K'.Nonempty) (k : ℕ) :
    least N B K k ≤ least N B K' k := by
  obtain ⟨x, member, first⟩ := exists_least (N := N) (B := B) nonempty k
  exact (least_le (sub member) k).trans_eq (first k le_rfl)

theorem least_lt_ways {K : Set (∀ q, A q)} (nonempty : K.Nonempty) (k : ℕ) :
    least N B K k < ways N B k := by
  obtain ⟨x, _, first⟩ := exists_least (N := N) (B := B) nonempty k
  exact first k le_rfl ▸ place_lt_ways x k

variable (N B) in
open Classical in
/-- **The first possible view**: the answer to question `q` is the one given by the views in `K` that
come first when the answers up to `q` are compared.  Only the questions in `B` count. -/
noncomputable def firstView [∀ q, Nonempty (A q)] (K : Set (∀ q, A q)) (q : ℕ) : A q :=
  if nonempty : K.Nonempty then (exists_least (N := N) (B := B) nonempty (q + 1)).choose q
  else Classical.arbitrary _

variable [∀ q, Nonempty (A q)]

theorem firstView_eq {K : Set (∀ q, A q)} {x : ∀ q, A q} {q : ℕ} (h : B q) (member : x ∈ K)
    (first : place N B x (q + 1) = least N B K (q + 1)) : firstView N B K q = x q := by
  have nonempty : K.Nonempty := ⟨x, member⟩
  rw [firstView, dite_eq_left nonempty]
  have spec := (exists_least (N := N) (B := B) nonempty (q + 1)).choose_spec
  exact answer_eq_of_place_eq h ((spec.2 (q + 1) le_rfl).trans first.symm)

/-- **Every finite part of the first possible view is part of a possible view.** -/
theorem exists_agrees_firstView {K : Set (∀ q, A q)} (nonempty : K.Nonempty) (k : ℕ) :
    ∃ x ∈ K, ∀ q < k, B q → x q = firstView N B K q := by
  obtain ⟨x, member, first⟩ := exists_least (N := N) (B := B) nonempty k
  exact ⟨x, member, fun q less h => (firstView_eq h member (first (q + 1) less)).symm⟩

/-- The number of changes of the last answer on the way to place `p`. -/
def passed (a p : ℕ) : ℕ := p - p / a

theorem passed_mono {a : ℕ} (positive : 0 < a) : Monotone (passed a) := by
  refine monotone_nat_of_le_succ fun p => ?_
  unfold passed
  have : (p + 1) / a ≤ p / a + 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred positive]
    have := Nat.div_add_mod p a
    have := Nat.mod_lt p positive
    rw [mul_add, mul_one]
    omega
  have := Nat.div_le_self p a
  omega

theorem passed_eq {a t r : ℕ} (small : r < a) : passed a (a * t + r) = (a - 1) * t + r := by
  have positive : 0 < a := by omega
  rw [passed, Nat.mul_add_div positive, Nat.div_eq_of_lt small, add_zero, Nat.sub_mul, one_mul]
  have : t ≤ a * t := Nat.le_mul_of_pos_left t positive
  omega

omit [∀ q, Nonempty (A q)] in
/-- Between two places with the same number of changes the last answer is the same. -/
theorem answer_eq_of_passed_eq {x y : ∀ q, A q} {q : ℕ} (h : B q)
    (le : place N B x (q + 1) ≤ place N B y (q + 1))
    (same : passed (N.size q) (place N B x (q + 1)) = passed (N.size q) (place N B y (q + 1))) :
    x q = y q := by
  have small := N.num_lt q (x q)
  have small' := N.num_lt q (y q)
  apply N.num_injective q
  rw [place_succ_of_mem h, place_succ_of_mem h] at le same
  generalize place N B x q = t at le same
  generalize place N B y q = t' at le same
  generalize N.num q (x q) = d at *
  generalize N.num q (y q) = d' at *
  generalize N.size q = a at *
  have r := reflect_lt (t := t) small
  have r' := reflect_lt (t := t') small'
  rw [passed_eq r, passed_eq r'] at same
  -- `t = t'`, or `t'` is the next block and both digits stand at the common boundary
  have ordered : t ≤ t' := by
    by_contra later
    have : a * (t' + 1) ≤ a * t := Nat.mul_le_mul_left a (by omega)
    rw [mul_add, mul_one] at this
    omega
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le ordered
  have expand : (a - 1) * (t + e) = (a - 1) * t + (a - 1) * e := by ring
  rw [expand] at same
  rcases Nat.eq_zero_or_pos e with rfl | positive
  · simp only [add_zero, mul_zero] at *
    exact reflect_injective (t := t) small small' (by omega)
  · by_cases one : e = 1
    · subst one
      rw [mul_one] at same
      unfold reflect at *
      have parity : t % 2 = 0 ∧ (t + 1) % 2 ≠ 0 ∨ t % 2 ≠ 0 ∧ (t + 1) % 2 = 0 := by omega
      rcases parity with ⟨even, odd⟩ | ⟨odd, even⟩
      · rw [ite_eq_left even] at *
        rw [ite_eq_right odd] at *
        omega
      · rw [ite_eq_right odd] at *
        rw [ite_eq_left even] at *
        omega
    · have two : (a - 1) * 2 ≤ (a - 1) * e := Nat.mul_le_mul_left _ (by omega)
      omega

omit [∀ q, Nonempty (A q)] in
/-- The first possible view has seen at most `(a q - 1) * ∏ i < q, a i` changes of its answer to `q`. -/
theorem passed_least_le {K : Set (∀ q, A q)} (nonempty : K.Nonempty) {q : ℕ} (h : B q) :
    passed (N.size q) (least N B K (q + 1)) ≤ (N.size q - 1) * ways N B q := by
  obtain ⟨x, _, first⟩ := exists_least (N := N) (B := B) nonempty (q + 1)
  have small := reflect_lt (t := place N B x q) (N.num_lt q (x q))
  have before := place_lt_ways (N := N) (B := B) x q
  rw [← first (q + 1) le_rfl, place_succ_of_mem h, passed_eq small]
  calc (N.size q - 1) * place N B x q + reflect (N.size q) (place N B x q) (N.num q (x q))
      ≤ (N.size q - 1) * place N B x q + (N.size q - 1) := by omega
    _ = (N.size q - 1) * (place N B x q + 1) := by ring
    _ ≤ (N.size q - 1) * ways N B q := Nat.mul_le_mul_left _ before

omit [∀ q, Nonempty (A q)] in
/-- When views are excluded, the number of changes seen does not decrease. -/
theorem passed_least_mono {K K' : Set (∀ q, A q)} (sub : K' ⊆ K) (nonempty : K'.Nonempty) (q : ℕ) :
    passed (N.size q) (least N B K (q + 1)) ≤ passed (N.size q) (least N B K' (q + 1)) := by
  obtain ⟨x, _⟩ := nonempty
  exact passed_mono ((Nat.zero_le _).trans_lt (N.num_lt q (x q)))
    (least_mono sub ⟨x, by assumption⟩ (q + 1))

/-- When views are excluded and that number stays the same, so does the answer. -/
theorem firstView_eq_of_passed_eq {K K' : Set (∀ q, A q)} (sub : K' ⊆ K) (nonempty : K'.Nonempty)
    {q : ℕ} (h : B q)
    (same : passed (N.size q) (least N B K' (q + 1)) = passed (N.size q) (least N B K (q + 1))) :
    firstView N B K' q = firstView N B K q := by
  obtain ⟨x, member, first⟩ := exists_least (N := N) (B := B) (nonempty.mono sub) (q + 1)
  obtain ⟨y, member', first'⟩ := exists_least (N := N) (B := B) nonempty (q + 1)
  rw [firstView_eq h member (first _ le_rfl), firstView_eq h member' (first' _ le_rfl)]
  refine (answer_eq_of_passed_eq (N := N) (B := B) h ?_ ?_).symm
  · rw [first _ le_rfl, first' _ le_rfl]
    exact least_mono sub nonempty _
  · rw [first _ le_rfl, first' _ le_rfl]
    exact same.symm

/-- **The price of the first possible view**, when views are only excluded except at no more than `k`
stages, where others may become possible again.  With `k = 0`, for shrinking sets, the answer to
question `q` changes at most `(a q - 1) * ∏ i < q, a i` times, the product running over the questions
in `B`. -/
theorem price_firstView_le_of_drops {K : ℕ → Set (∀ q, A q)} {D : Set ℕ} {k : ℕ} (few : D.encard ≤ k)
    (shrinking : ∀ n ∉ D, K (n + 1) ⊆ K n) (nonempty : ∀ n, (K n).Nonempty) {q : ℕ} (h : B q) :
    price (fun n => firstView N B (K n)) q ≤ ((k + 1) * ((N.size q - 1) * ways N B q) + k : ℕ) := by
  have changes := encard_changes_le_of_drops (f := fun n => passed (N.size q) (least N B (K n) (q + 1)))
    few (fun n steady => passed_least_mono (shrinking n steady) (nonempty _) q)
    fun n => passed_least_le (nonempty n) h
  have covered : {n | firstView N B (K (n + 1)) q ≠ firstView N B (K n) q} ⊆
      {n | n ∉ D ∧ passed (N.size q) (least N B (K (n + 1)) (q + 1)) ≠
        passed (N.size q) (least N B (K n) (q + 1))} ∪ D := by
    intro n changed
    by_cases drop : n ∈ D
    · exact Or.inr drop
    · exact Or.inl ⟨drop, fun same =>
        changed (firstView_eq_of_passed_eq (shrinking n drop) (nonempty _) h same)⟩
  refine (encard_le_encard covered).trans ((encard_union_le _ _).trans ?_)
  push_cast at changes ⊢
  exact add_le_add changes few

/-- **Along shrinking sets of possible views, the answer to question `q` changes at most
`(a q - 1) * ∏ i < q, a i` times**, the product running over the questions in `B`. -/
theorem price_firstView_le {K : ℕ → Set (∀ q, A q)} (shrinking : Antitone K)
    (nonempty : ∀ n, (K n).Nonempty) {q : ℕ} (h : B q) :
    price (fun n => firstView N B (K n)) q ≤ ((N.size q - 1) * ways N B q : ℕ) := by
  simpa using price_firstView_le_of_drops (D := ∅) (k := 0) (by simp)
    (fun n _ => shrinking (Nat.le_succ n)) nonempty h

omit [∀ q, Nonempty (A q)] in
/-- All prices together: the first `m` answers change at most one time less than there are ways to
answer them. -/
theorem sum_prices (N : Numbering A) (positive : ∀ q, 0 < N.size q) (m : ℕ) :
    ∑ q ∈ Finset.range m, (N.size q - 1) * ways N (fun _ => True) q = ways N (fun _ => True) m - 1 := by
  induction m with
  | zero => simp [ways]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have step : ways N (fun _ => True) (m + 1) = ways N (fun _ => True) m * N.size m := by
      simp [ways, Finset.prod_range_succ]
    have one : 0 < ways N (fun _ => True) m := by
      simp only [ways, ite_true]
      exact Finset.prod_pos fun i _ => positive i
    rw [step, Nat.sub_mul, one_mul, Nat.mul_comm (N.size m)]
    have : ways N (fun _ => True) m ≤ ways N (fun _ => True) m * N.size m :=
      Nat.le_mul_of_pos_right _ (positive m)
    omega

/-- For yes/no questions there are `2 ^ q` ways to answer the questions before question `q`. -/
theorem ways_bool (q : ℕ) : ways Numbering.bool (fun _ => True) q = 2 ^ q := by
  simp [ways, Numbering.bool]

/-! ## The agent -/

section Agent

variable {World : Type uW} {Law : Type uL} (Sat : World → Law → Prop) (ask : World → ∀ q, A q)
  {G : Type uG} (group : ℕ → G) (N)

open Classical in
/-- **The agent**: group by group, the first view that is still possible.  With a single group this is
the first possible view of all questions. -/
noncomputable def firstPossible : Agent Law A := fun laws q =>
  firstView N (fun i => group i = group q) (ask '' possible Sat laws) q

variable {Sat ask group N} {L : ℕ → Law}

open Classical in
theorem firstPossible_eq {laws : List Law} {q : ℕ} {c : G} (h : group q = c) :
    firstPossible N Sat ask group laws q =
      firstView N (fun i => group i = c) (ask '' possible Sat laws) q := by
  subst h
  rfl

omit [∀ q, Nonempty (A q)] in
theorem image_possible_anti : Antitone fun n => ask '' possible Sat (history L n) :=
  fun _ _ le => image_mono (possible_anti L le)

open Classical in
/-- **The price of the agent**: only the questions of the same group count. -/
theorem price_firstPossible_le (soFar : SatisfiableSoFar Sat L) (q : ℕ) :
    price (run (firstPossible N Sat ask group) L) q ≤
      ((N.size q - 1) * ways N (fun i => group i = group q) q : ℕ) :=
  price_firstView_le (N := N) (B := fun i => group i = group q)
    (K := fun n => ask '' possible Sat (history L n)) image_possible_anti
    (fun n => (soFar n).image ask) rfl

/-- **The agent settles**, and in each group every finite part of the final view fits every finite
part of the laws. -/
theorem exists_settles_firstPossible (soFar : SatisfiableSoFar Sat L) :
    ∃ v, Settles (run (firstPossible N Sat ask group) L) v ∧
      ∀ c n k, ∃ w ∈ possible Sat (history L n), ∀ q < k, group q = c → ask w q = v q := by
  classical
  obtain ⟨v, settles⟩ := exists_settles_of_price_ne_top (r := run (firstPossible N Sat ask group) L)
    fun q => ne_top_of_le_ne_top (ENat.natCast_ne_top _) (price_firstPossible_le soFar q)
  refine ⟨v, settles, fun c n k => ?_⟩
  have all : ∀ᶠ m in atTop, ∀ q ∈ Finset.range k, run (firstPossible N Sat ask group) L m q = v q :=
    (Filter.eventually_all_finset _).mpr fun q _ => settles q
  obtain ⟨m, later, agrees⟩ := ((eventually_ge_atTop n).and all).exists
  obtain ⟨_, ⟨w, member, rfl⟩, first⟩ :=
    exists_agrees_firstView (N := N) (B := fun i => group i = c) ((soFar m).image ask) k
  refine ⟨w, possible_anti L later member, fun q less h => ?_⟩
  rw [first q less h, ← firstPossible_eq h]
  exact agrees q (Finset.mem_range.mpr less)

/-- **One agent for every source.**  Let every question have finitely many possible answers.  Then one
agent settles on every source whose finite parts are satisfiable, on a view that is coherent so far at
every stage, and changes its answer to question `q` at most `(a q - 1) * ∏ i < q, a i` times.  Worlds,
laws and sources are arbitrary. -/
theorem exists_agent (N : Numbering A) (Sat : World → Law → Prop) (ask : World → ∀ q, A q) :
    ∃ agent : Agent Law A, ∀ L : ℕ → Law, SatisfiableSoFar Sat L →
      ∃ v, Settles (run agent L) v ∧ CoherentSoFar Sat ask L v ∧
        ∀ q, price (run agent L) q ≤ ((N.size q - 1) * ∏ i ∈ Finset.range q, N.size i : ℕ) := by
  classical
  refine ⟨firstPossible N Sat ask fun _ => (), fun L soFar => ?_⟩
  obtain ⟨v, settles, fits⟩ := exists_settles_firstPossible (N := N) (ask := ask) (group := fun _ => ()) soFar
  refine ⟨v, settles, fun n k => ?_, fun q => ?_⟩
  · obtain ⟨w, member, agrees⟩ := fits () n k
    exact ⟨w, member, fun q less => agrees q less rfl⟩
  · simpa [ways] using price_firstPossible_le (N := N) (ask := ask) (group := fun _ => ()) soFar q

/-- **For laws that finitely many answers can refute, the final view is coherent.** -/
theorem exists_agent_coherent (N : Numbering A) (Sat : World → Law → Prop) (ask : World → ∀ q, A q)
    (complete : LimitsRealized ask)
    (refutable : ∀ law, FinitelyRefutable (questionObservation ask) fun w => Sat w law) :
    ∃ agent : Agent Law A, ∀ L : ℕ → Law, SatisfiableSoFar Sat L →
      ∃ v, Settles (run agent L) v ∧ Coherent Sat ask L v ∧
        ∀ q, price (run agent L) q ≤ ((N.size q - 1) * ∏ i ∈ Finset.range q, N.size i : ℕ) := by
  obtain ⟨agent, good⟩ := exists_agent N Sat ask
  refine ⟨agent, fun L soFar => ?_⟩
  obtain ⟨v, settles, coherent, cheap⟩ := good L soFar
  exact ⟨v, settles, coherent_of_coherentSoFar complete (fun i => refutable (L i)) coherent, cheap⟩

/-- Yes/no questions: the answer to question `q` changes at most `2 ^ q` times. -/
theorem exists_agent_yes_no (Sat : World → Law → Prop) (ask : World → ℕ → Bool)
    (complete : LimitsRealized ask)
    (refutable : ∀ law, FinitelyRefutable (questionObservation ask) fun w => Sat w law) :
    ∃ agent : Agent Law fun _ => Bool, ∀ L : ℕ → Law, SatisfiableSoFar Sat L →
      ∃ v, Settles (run agent L) v ∧ Coherent Sat ask L v ∧
        ∀ q, price (run agent L) q ≤ (2 ^ q : ℕ) := by
  obtain ⟨agent, good⟩ := exists_agent_coherent Numbering.bool Sat ask complete refutable
  exact ⟨agent, fun L soFar => (good L soFar).imp fun v all =>
    ⟨all.1, all.2.1, fun q => by simpa [Numbering.bool] using all.2.2 q⟩⟩

/-! ## Groups that never talk to each other -/

omit [∀ q, Nonempty (A q)] in
/-- What fits the laws at every stage on the questions of one group is part of a view that is coherent
so far. -/
theorem exists_coherentSoFar_extending (N : Numbering A) {c : G} {v : ∀ q, A q}
    (fits : ∀ n k, ∃ w ∈ possible Sat (history L n), ∀ q < k, group q = c → ask w q = v q) :
    ∃ u, CoherentSoFar Sat ask L u ∧ ∀ q, group q = c → u q = v q := by
  let _ : ∀ q, TopologicalSpace (A q) := fun _ => ⊥
  have _ : ∀ q, DiscreteTopology (A q) := fun _ => ⟨rfl⟩
  have _ : ∀ q, Finite (A q) := fun q =>
    Finite.of_injective (fun y => (⟨N.num q y, N.num_lt q y⟩ : Fin (N.size q)))
      fun _ _ same => N.num_injective q (Fin.mk.inj same)
  let C (n : ℕ) : Set (∀ q, A q) :=
    closure (ask '' possible Sat (history L n)) ∩ {x | ∀ q < n, group q = c → x q = v q}
  have closed (n : ℕ) : IsClosed (C n) := by
    refine isClosed_closure.inter ?_
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact isClosed_eq (continuous_apply q) continuous_const
  obtain ⟨u, member⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n x inside => ⟨closure_mono (image_mono (possible_anti L (Nat.le_succ n))) inside.1,
      fun q less => inside.2 q (Nat.lt_succ_of_lt less)⟩)
    (fun n => by
      obtain ⟨w, member, agrees⟩ := fits n n
      exact ⟨ask w, subset_closure ⟨w, member, rfl⟩, agrees⟩)
    (closed 0).isCompact closed
  rw [mem_iInter] at member
  exact ⟨u, coherentSoFar_iff_mem_closure.mpr fun n => (member n).1,
    fun q h => (member (q + 1)).2 q (Nat.lt_succ_self q) h⟩

/-- The views that are coherent so far form a **product over the groups**: a view that agrees on each
group with some such view is one itself.  This speaks about the views, not about the laws. -/
def ProductOver (Sat : World → Law → Prop) (ask : World → ∀ q, A q) (L : ℕ → Law) (group : ℕ → G) : Prop :=
  ∀ v, (∀ c, ∃ u, CoherentSoFar Sat ask L u ∧ ∀ q, group q = c → u q = v q) → CoherentSoFar Sat ask L v

open Classical in
/-- **Independence makes coherence cheap.**  If the views that are coherent so far form a product over
the groups, separate agents for the groups, which never exchange anything, settle together on a view that
is coherent so far, and each pays only for the questions of its own group.  Before that their joint view may
contradict laws that were already told. -/
theorem groupwise_coherentSoFar (N : Numbering A) (soFar : SatisfiableSoFar Sat L)
    (product : ProductOver Sat ask L group) :
    ∃ v, Settles (run (firstPossible N Sat ask group) L) v ∧ CoherentSoFar Sat ask L v ∧
      ∀ q, price (run (firstPossible N Sat ask group) L) q ≤
        ((N.size q - 1) * ways N (fun i => group i = group q) q : ℕ) := by
  obtain ⟨v, settles, fits⟩ := exists_settles_firstPossible (N := N) (ask := ask) (group := group) soFar
  exact ⟨v, settles, product v fun c => exists_coherentSoFar_extending N (fits c),
    fun q => price_firstPossible_le soFar q⟩

omit [∀ q, Nonempty (A q)] in
/-- **A sufficient test on the wording**: every law speaks about the answers of one group only, and
answers to different groups can be combined in one world. -/
theorem productOver_of_laws_within_groups (of : ℕ → G)
    (within : ∀ i w w', (∀ q, group q = of i → ask w q = ask w' q) → (Sat w (L i) ↔ Sat w' (L i)))
    (mix : ∀ w : G → World, ∃ w', ∀ q, ask w' q = ask (w (group q)) q) :
    ProductOver Sat ask L group := by
  intro v parts n k
  choose u coherent agrees using parts
  choose w member near using fun c => coherent c n k
  obtain ⟨joint, answers⟩ := mix w
  refine ⟨joint, mem_possible_history.mpr fun i less => ?_, fun q less => ?_⟩
  · refine (within i joint (w (of i)) fun q h => ?_).mpr (mem_possible_history.mp (member _) i less)
    rw [answers q, h]
  · rw [answers q, near _ q less]
    exact agrees _ q rfl

end Agent

/-! ## Controls -/

namespace Control

/-- Clauses with two literals about the first two questions, and the clause that says nothing. -/
inductive Clause
  | eitherOf (first second : Bool)
  | nothing

/-- `eitherOf a b` says: the first answer is `a` or the second is `b`. -/
def holds (x : ℕ → Bool) : Clause → Prop
  | .eitherOf a b => x 0 = a ∨ x 1 = b
  | .nothing => True

/-- First "x or y", then "x or not y". -/
def connected : ℕ → Clause
  | 0 => .eitherOf true true
  | 1 => .eitherOf true false
  | _ => .nothing

theorem connected_coherent_iff (v : ℕ → Bool) :
    CoherentSoFar holds id connected v ↔ v 0 = true := by
  constructor
  · intro coherent
    obtain ⟨w, member, agrees⟩ := coherent 2 1
    have either := mem_possible_history.mp member 0 (by omega)
    have either' := mem_possible_history.mp member 1 (by omega)
    have same : w 0 = v 0 := agrees 0 (by omega)
    simp only [connected, holds] at either either'
    rw [← same]
    rcases either with yes | yes
    · exact yes
    · rcases either' with yes' | no
      · exact yes'
      · rw [yes] at no
        exact absurd no (by decide)
  · intro yes n k
    refine ⟨v, mem_possible_history.mpr fun i _ => ?_, fun _ _ => rfl⟩
    match i with
    | 0 => exact Or.inl yes
    | 1 => exact Or.inl yes
    | _ + 2 => trivial

/-- **Connected in writing, independent in meaning.**  Both clauses mention both questions, and the
first one speaks about neither of them alone; yet the coherent views are a product over single
questions. -/
theorem connected_but_independent :
    ProductOver holds (id : (ℕ → Bool) → ℕ → Bool) connected (id : ℕ → ℕ) ∧
      ∀ c, ∃ x y : ℕ → Bool, x c = y c ∧ ¬ (holds x (connected 0) ↔ holds y (connected 0)) := by
  constructor
  · intro v parts
    obtain ⟨u, coherent, agrees⟩ := parts 0
    exact (connected_coherent_iff v).mpr (agrees 0 rfl ▸ (connected_coherent_iff u).mp coherent)
  · intro c
    refine ⟨fun _ => false, fun i => decide (i = if c = 0 then 1 else 0), ?_, ?_⟩
    · by_cases zero : c = 0 <;> simp [zero]
    · by_cases zero : c = 0 <;> simp [zero, connected, holds]

/-- "x or y", and nothing else. -/
def onlyOne : ℕ → Clause
  | 0 => .eitherOf true true
  | _ => .nothing

/-- **Without the product the groups can fail.**  Two agents that never talk, one for each question,
both settle on the first possible answer `false`, and together they break the only law. -/
theorem dependent_groups_fail :
    ∃ v, Settles (run (firstPossible Numbering.bool holds (id : (ℕ → Bool) → ℕ → Bool) (id : ℕ → ℕ)) onlyOne) v ∧
      ¬ CoherentSoFar holds id onlyOne v := by
  classical
  have first (n q : ℕ) (small : q < 2) :
      run (firstPossible Numbering.bool holds (id : (ℕ → Bool) → ℕ → Bool) (id : ℕ → ℕ)) onlyOne n q = false := by
    let x : ℕ → Bool := fun i => decide (i ≠ q)
    have member : x ∈ id '' possible holds (history onlyOne n) := by
      refine ⟨x, mem_possible_history.mpr fun i _ => ?_, rfl⟩
      match i with
      | 0 =>
        have : q = 0 ∨ q = 1 := by omega
        rcases this with rfl | rfl <;> simp [onlyOne, holds, x]
      | _ + 1 => trivial
    have zero : ∀ k ≤ q, place Numbering.bool (fun i => id i = id q) x k = 0 := by
      intro k le
      induction k with
      | zero => rfl
      | succ k ih => rw [place_succ_of_not_mem (by simp only [id]; omega), ih (by omega)]
    have place_zero : place Numbering.bool (fun i => id i = id q) x (q + 1) = 0 := by
      rw [place_succ_of_mem (B := fun i => id i = id q) (k := q) rfl, zero q le_rfl]
      simp [reflect, Numbering.bool, x]
    have answer := firstView_eq (N := Numbering.bool) (B := fun i => id i = id q) (q := q) rfl member
      (le_antisymm (by rw [place_zero]; exact Nat.zero_le _) (least_le member _))
    have here : run (firstPossible Numbering.bool holds (id : (ℕ → Bool) → ℕ → Bool) (id : ℕ → ℕ))
        onlyOne n q = x q := by
      unfold run firstPossible
      convert answer
    exact here.trans (show x q = false by simp [x])
  have soFar : SatisfiableSoFar holds onlyOne := fun n =>
    ⟨fun _ => true, mem_possible_history.mpr fun i _ => match i with
      | 0 => Or.inl rfl
      | _ + 1 => trivial⟩
  obtain ⟨v, settles, _⟩ := exists_settles_firstPossible (N := Numbering.bool)
    (ask := (id : (ℕ → Bool) → ℕ → Bool)) (group := (id : ℕ → ℕ)) soFar
  have no (q : ℕ) (small : q < 2) : v q = false := by
    obtain ⟨n, same⟩ := (settles q).exists
    exact same.symm.trans (first n q small)
  refine ⟨v, settles, fun coherent => ?_⟩
  obtain ⟨w, member, agrees⟩ := coherent 1 2
  have either := mem_possible_history.mp member 0 (by omega)
  simp only [onlyOne, holds] at either
  have at0 : w 0 = v 0 := agrees 0 (by omega)
  have at1 : w 1 = v 1 := agrees 1 (by omega)
  rw [at0, at1, no 0 (by omega), no 1 (by omega)] at either
  exact absurd either (by decide)

end Control

end Mettapedia.Logic.WorldModel.DefiniteViews
