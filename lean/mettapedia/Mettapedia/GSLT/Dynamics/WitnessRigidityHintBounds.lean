module

public import Mettapedia.GSLT.Dynamics.WitnessRigidityContinuation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Randomized query bounds, order-hint tradeoffs, and affine sign trees

This module extends `WitnessRigidityContinuation` with three exact
information-theoretic lower and upper bounds for subset-budget feasibility
(`Feasible n`) and connects them to compressed region-labeled continuation
verification caches.

## Contents

1. **Exact randomized pass/fail query complexity.**
   For any finite randomized query protocol over `QueryTree n` with false
   rejection probability at most `α` on `allPassProfile n` and false acceptance
   probability at most `β` on every `uniqueFailureProfile S`
   (`S ∈ nontrivialSubsets n`), the expected number of queries evaluated on
   `allPassProfile n` is at least `(1 - α - β) * (2^n - n - 1)`
   (`randomized_passFail_expected_ge`). For all `0 ≤ α, β` with `α + β ≤ 1`,
   an explicit three-way mixture attains this bound with equality while meeting
   the error bounds on every profile (`randomized_passFail_attainable`).

2. **Exact order-hint label-vs-tests tradeoff.**
   Every weak order on `Fin n` (`n ≥ 2`) induces a canonical prefix chain in
   `OrderChain n hn`, of exact cardinality `n! / 2` (`card_orderChain`).
   Any family of `k` subset tests supports at most `2^(k - (n - 1))` chains in
   multiplicative form `(# chains) * 2^(n - 1) ≤ 2^k` (`chains_in_family_le`).
   Consequently, every `m`-labeled verification menu (`LabeledMenu`) or
   `m`-labeled adaptive query tree family (`LabeledQueryTrees`) of per-label
   cost at most `k` obeys `(n! / 2) * 2^(n - 1) ≤ m * 2^k`
   (`label_menu_tradeoff`, `label_queryTrees_tradeoff`), attained with equality
   at `m = n! / 2`, `k = n - 1` (`label_menu_attainable`,
   `label_queryTrees_attainable`).

3. **Exact 3-way affine sign decision-tree lower bound.**
   The canonical strictly positive profile `(1, 1, 4, 6, ..., 2(n - 1))`
   (`tightCanonical`) makes all `n - 1` prefix inequalities simultaneously
   tight while remaining strictly slack on every non-prefix subset
   (`tightCanonical_prefix_sum`, `tightCanonical_strict_of_ne_prefix`).
   Its `n! / 2` distinct permutations (`tightProfile`) are separated along
   affine rays `b₁ + ε (b₁ - b₂)`, forcing every 3-way affine sign tree
   deciding `Feasible n` on strictly positive profiles to assign them pairwise
   distinct leaves and hence have depth `d` obeying `n! / 2 ≤ 3^d`
   (`affine_sign_tree_depth_bound`).

4. **Continuation hint-cache bridge and concrete controls.**
   Four positive and negative controls instantiate all three bounds and connect
   region-labeled verification menus to `WitnessRigidityContinuation`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.WitnessRigidityHintBounds

open scoped BigOperators
open Mettapedia.GSLT.Dynamics.WitnessRigidityContinuation
open Mettapedia.GSLT.Dynamics.EditableContinuation

/-! ## Section 1: Exact randomized pass/fail query complexity -/

section RandomizedPassFail

/-- Exact number of subset queries evaluated by a deterministic `QueryTree` on
budget profile `b`. -/
def queriesUsed {n : ℕ} (b : Fin n → ℚ) : QueryTree n → ℕ
  | .leaf _ => 0
  | .branch S _ onPass onFail =>
      if ((S.card : ℚ) * ((S.card : ℚ) - 1)) ≤ ∑ i ∈ S, b i then
        1 + queriesUsed b onPass
      else
        1 + queriesUsed b onFail

/-- Finset of distinct subset queries evaluated by a deterministic `QueryTree`
on budget profile `b`. -/
def queriedSets {n : ℕ} (b : Fin n → ℚ) : QueryTree n → Finset (Finset (Fin n))
  | .leaf _ => ∅
  | .branch S _ onPass onFail =>
      if ((S.card : ℚ) * ((S.card : ℚ) - 1)) ≤ ∑ i ∈ S, b i then
        insert S (queriedSets b onPass)
      else
        insert S (queriedSets b onFail)

theorem queriesUsed_le_depth {n : ℕ} (b : Fin n → ℚ) (t : QueryTree n) :
    queriesUsed b t ≤ t.depth := by
  induction t with
  | leaf _ => simp [queriesUsed, QueryTree.depth]
  | branch S _ onPass onFail ihPass ihFail =>
    simp only [queriesUsed, QueryTree.depth]
    split_ifs <;> omega

theorem card_queriedSets_le_queriesUsed {n : ℕ} (b : Fin n → ℚ) (t : QueryTree n) :
    (queriedSets b t).card ≤ queriesUsed b t := by
  induction t with
  | leaf _ => simp [queriedSets, queriesUsed]
  | branch S _ onPass onFail ihPass ihFail =>
    simp only [queriedSets, queriesUsed]
    split_ifs
    · exact le_trans (Finset.card_insert_le _ _) (by omega)
    · exact le_trans (Finset.card_insert_le _ _) (by omega)

theorem queriedSets_allPass {n : ℕ} (t : QueryTree n) :
    queriedSets (allPassProfile n) t = t.passPathQueries := by
  induction t with
  | leaf _ => rfl
  | branch S hS onPass _ ihPass _ =>
    have hPass : ((S.card : ℚ) * ((S.card : ℚ) - 1)) ≤ ∑ i ∈ S, allPassProfile n i :=
      allPassProfile_feasible n S hS
    simp only [queriedSets, QueryTree.passPathQueries, hPass, ↓reduceIte, ihPass]

theorem card_passPathQueries_le_queriesUsed_allPass {n : ℕ} (t : QueryTree n) :
    t.passPathQueries.card ≤ queriesUsed (allPassProfile n) t := by
  rw [← queriedSets_allPass]
  exact card_queriedSets_le_queriesUsed (allPassProfile n) t

theorem queriesUsed_conjunction_allPass {n : ℕ}
    (qs : List {S : Finset (Fin n) // 2 ≤ S.card}) :
    queriesUsed (allPassProfile n) (QueryTree.conjunction qs) = qs.length := by
  induction qs with
  | nil => rfl
  | cons q rest ih =>
    have hPass : ((q.1.card : ℚ) * ((q.1.card : ℚ) - 1)) ≤ ∑ i ∈ q.1, allPassProfile n i :=
      allPassProfile_feasible n q.1 q.2
    simp only [QueryTree.conjunction, queriesUsed, hPass, ↓reduceIte, ih, List.length_cons]
    omega

theorem nat_add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega

theorem card_nontrivialSubsets_cast_rat (n : ℕ) :
    ((nontrivialSubsets n).card : ℚ) = (2 : ℚ) ^ n - (n : ℚ) - 1 := by
  rw [card_nontrivialSubsets]
  have hle : n + 1 ≤ 2 ^ n := nat_add_one_le_two_pow n
  have hsub : 2 ^ n - n - 1 = 2 ^ n - (n + 1) := by omega
  rw [hsub, Nat.cast_sub hle]
  push_cast
  ring

/-- Deterministic indistinguishability: if a tree does not query `S` along its
all-pass path, it produces the same outcome on `uniqueFailureProfile S` and
`allPassProfile n`. -/
theorem eval_uniqueFailure_eq_allPass_of_notMem_passPath {n : ℕ}
    (t : QueryTree n) {S : Finset (Fin n)} (hS : S ∈ nontrivialSubsets n)
    (hNotMem : S ∉ t.passPathQueries) :
    t.eval (uniqueFailureProfile S) = t.eval (allPassProfile n) := by
  rw [mem_nontrivialSubsets] at hS
  symm
  apply QueryTree.eval_eq_of_pass_on_passPath
  · intro T hT
    exact allPassProfile_feasible n T (t.mem_passPathQueries_card_ge_two hT)
  · intro T hT
    have hNe : T ≠ S := fun hEq => hNotMem (hEq ▸ hT)
    exact uniqueFailureProfile_passes_other hS (t.mem_passPathQueries_card_ge_two hT) hNe

/-- Pointwise deterministic indicator inequality underlying the randomized lower
bound: distinguishing `allPassProfile n` from `uniqueFailureProfile S` forces
`S` onto the all-pass query path. -/
theorem deterministic_query_indicator_bound {n : ℕ} (t : QueryTree n)
    {S : Finset (Fin n)} (hS : S ∈ nontrivialSubsets n) :
    (1 : ℚ)
      - (if t.eval (allPassProfile n) = false then (1 : ℚ) else 0)
      - (if t.eval (uniqueFailureProfile S) = true then (1 : ℚ) else 0)
      ≤ if S ∈ t.passPathQueries then (1 : ℚ) else 0 := by
  cases hAll : t.eval (allPassProfile n) <;> cases hFail : t.eval (uniqueFailureProfile S)
  · by_cases hMem : S ∈ t.passPathQueries <;> simp [hMem]
  · by_cases hMem : S ∈ t.passPathQueries <;> simp [hMem]
  · have hMem : S ∈ t.passPathQueries := by
      by_contra hNotMem
      have hEq := eval_uniqueFailure_eq_allPass_of_notMem_passPath t hS hNotMem
      rw [hAll, hFail] at hEq
      exact Bool.false_ne_true hEq
    simp [hMem]
  · by_cases hMem : S ∈ t.passPathQueries <;> simp [hMem]

/-- A finite randomized pass/fail query protocol over `QueryTree n`, represented
as a finite rational probability distribution indexed by `Fin size`. -/
structure RandomizedQueryProtocol (n : ℕ) where
  size : ℕ
  weight : Fin size → ℚ
  tree : Fin size → QueryTree n
  weight_nonneg : ∀ i, 0 ≤ weight i
  sum_weight : ∑ i : Fin size, weight i = 1

namespace RandomizedQueryProtocol

/-- Acceptance probability of protocol `μ` on budget profile `b`. -/
def probAccept {n : ℕ} (μ : RandomizedQueryProtocol n) (b : Fin n → ℚ) : ℚ :=
  ∑ i : Fin μ.size, if (μ.tree i).eval b = true then μ.weight i else 0

/-- Rejection probability of protocol `μ` on budget profile `b`. -/
def probReject {n : ℕ} (μ : RandomizedQueryProtocol n) (b : Fin n → ℚ) : ℚ :=
  ∑ i : Fin μ.size, if (μ.tree i).eval b = false then μ.weight i else 0

/-- Expected number of subset queries evaluated by protocol `μ` on profile `b`. -/
def expectedQueries {n : ℕ} (μ : RandomizedQueryProtocol n) (b : Fin n → ℚ) : ℚ :=
  ∑ i : Fin μ.size, μ.weight i * (queriesUsed b (μ.tree i) : ℚ)

theorem probAccept_add_probReject {n : ℕ} (μ : RandomizedQueryProtocol n) (b : Fin n → ℚ) :
    μ.probAccept b + μ.probReject b = 1 := by
  unfold probAccept probReject
  rw [← Finset.sum_add_distrib]
  have hPoint : ∀ i : Fin μ.size,
      (if (μ.tree i).eval b = true then μ.weight i else 0) +
      (if (μ.tree i).eval b = false then μ.weight i else 0) = μ.weight i := by
    intro i
    cases (μ.tree i).eval b <;> simp
  simp_rw [hPoint]
  exact μ.sum_weight

end RandomizedQueryProtocol

/-- Exact worst-case expected-query lower bound for randomized pass/fail query
protocols: even on the single feasible input `allPassProfile n`, any protocol
with false rejection `≤ α` on `allPassProfile n` and false acceptance `≤ β` on
every `uniqueFailureProfile S` evaluates at least `(1 - α - β) * (2^n - n - 1)`
queries in expectation. -/
theorem randomized_passFail_expected_ge {n : ℕ} (μ : RandomizedQueryProtocol n) (α β : ℚ)
    (hRej : μ.probReject (allPassProfile n) ≤ α)
    (hAcc : ∀ S ∈ nontrivialSubsets n, μ.probAccept (uniqueFailureProfile S) ≤ β) :
    (1 - α - β) * ((2 : ℚ) ^ n - (n : ℚ) - 1) ≤ μ.expectedQueries (allPassProfile n) := by
  have hPerSubset : ∀ S ∈ nontrivialSubsets n,
      1 - α - β ≤
        ∑ i : Fin μ.size, μ.weight i * (if S ∈ (μ.tree i).passPathQueries then (1 : ℚ) else 0) := by
    intro S hS
    have hErr : 1 - α - β ≤
        1 - μ.probReject (allPassProfile n) - μ.probAccept (uniqueFailureProfile S) := by
      have hAccS := hAcc S hS
      linarith
    have hDecomp :
        1 - μ.probReject (allPassProfile n) - μ.probAccept (uniqueFailureProfile S) =
        ∑ i : Fin μ.size, μ.weight i *
          (1 - (if (μ.tree i).eval (allPassProfile n) = false then (1 : ℚ) else 0)
             - (if (μ.tree i).eval (uniqueFailureProfile S) = true then (1 : ℚ) else 0)) := by
      unfold RandomizedQueryProtocol.probReject RandomizedQueryProtocol.probAccept
      conv_lhs => rw [← μ.sum_weight]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases (μ.tree i).eval (allPassProfile n) <;>
        cases (μ.tree i).eval (uniqueFailureProfile S) <;> simp
    rw [hDecomp] at hErr
    refine le_trans hErr ?_
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left
      (deterministic_query_indicator_bound (μ.tree i) hS) (μ.weight_nonneg i)
  have hSumSubsets :
      ∑ S ∈ nontrivialSubsets n, (1 - α - β) ≤
        ∑ S ∈ nontrivialSubsets n,
          ∑ i : Fin μ.size, μ.weight i * (if S ∈ (μ.tree i).passPathQueries then (1 : ℚ) else 0) :=
    Finset.sum_le_sum hPerSubset
  have hLHS : ∑ _S ∈ nontrivialSubsets n, (1 - α - β) =
      (1 - α - β) * ((2 : ℚ) ^ n - (n : ℚ) - 1) := by
    rw [Finset.sum_const, nsmul_eq_mul, card_nontrivialSubsets_cast_rat, mul_comm]
  rw [hLHS, Finset.sum_comm] at hSumSubsets
  refine le_trans hSumSubsets ?_
  unfold RandomizedQueryProtocol.expectedQueries
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (μ.weight_nonneg i)
  have hFilterSub :
      (nontrivialSubsets n).filter (fun S => S ∈ (μ.tree i).passPathQueries) ⊆
        (μ.tree i).passPathQueries := by
    intro S hS
    exact (Finset.mem_filter.mp hS).2
  have hCardLe :
      ((nontrivialSubsets n).filter (fun S => S ∈ (μ.tree i).passPathQueries)).card ≤
        queriesUsed (allPassProfile n) (μ.tree i) :=
    le_trans (Finset.card_le_card hFilterSub)
      (card_passPathQueries_le_queriesUsed_allPass (μ.tree i))
  calc
    ∑ S ∈ nontrivialSubsets n, (if S ∈ (μ.tree i).passPathQueries then (1 : ℚ) else 0)
        = (((nontrivialSubsets n).filter (fun S => S ∈ (μ.tree i).passPathQueries)).card : ℚ) := by
          rw [Finset.sum_boole]
    _ ≤ (queriesUsed (allPassProfile n) (μ.tree i) : ℚ) := by
          exact_mod_cast hCardLe

/-- Canonical enumeration of all nontrivial subsets of `Fin n`. -/
noncomputable def exactNontrivialQueries (n : ℕ) : List {S : Finset (Fin n) // 2 ≤ S.card} :=
  ((nontrivialSubsets n).attach.toList).map fun s => ⟨s.1, (mem_nontrivialSubsets s.1).mp s.2⟩

theorem length_exactNontrivialQueries (n : ℕ) :
    (exactNontrivialQueries n).length = 2 ^ n - n - 1 := by
  rw [exactNontrivialQueries, List.length_map, Finset.length_toList,
    Finset.card_attach, card_nontrivialSubsets]

/-- Exact deterministic conjunction tree querying every nontrivial subset once. -/
noncomputable def exactPassFailTree (n : ℕ) : QueryTree n :=
  QueryTree.conjunction (exactNontrivialQueries n)

theorem exactPassFailTree_decides (n : ℕ) : (exactPassFailTree n).DecidesFeasible := by
  intro b
  rw [exactPassFailTree, QueryTree.eval_conjunction]
  constructor
  · intro hAll S hS
    have hMem : S ∈ nontrivialSubsets n := (mem_nontrivialSubsets S).mpr hS
    have hAttach : ⟨S, hMem⟩ ∈ (nontrivialSubsets n).attach.toList := by
      rw [Finset.mem_toList]
      exact Finset.mem_attach _ ⟨S, hMem⟩
    have hIn : (⟨S, hS⟩ : {S : Finset (Fin n) // 2 ≤ S.card}) ∈ exactNontrivialQueries n :=
      List.mem_map.mpr ⟨⟨S, hMem⟩, hAttach, rfl⟩
    exact hAll ⟨S, hS⟩ hIn
  · intro hFeas q _
    exact hFeas q.1 q.2

theorem exactPassFailTree_depth (n : ℕ) :
    (exactPassFailTree n).depth = 2 ^ n - n - 1 := by
  rw [exactPassFailTree, QueryTree.depth_conjunction, length_exactNontrivialQueries]

theorem exactPassFailTree_queriesUsed_allPass (n : ℕ) :
    queriesUsed (allPassProfile n) (exactPassFailTree n) = 2 ^ n - n - 1 := by
  rw [exactPassFailTree, queriesUsed_conjunction_allPass, length_exactNontrivialQueries]

/-- Explicit three-way mixture protocol: reject immediately with probability `α`,
accept immediately with probability `β`, and run `exactPassFailTree n` with
probability `1 - α - β`. -/
noncomputable def threeWayProtocol (n : ℕ) (α β : ℚ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1) : RandomizedQueryProtocol n where
  size := 3
  weight := fun i =>
    match i with
    | ⟨0, _⟩ => α
    | ⟨1, _⟩ => β
    | ⟨2, _⟩ => 1 - α - β
  tree := fun i =>
    match i with
    | ⟨0, _⟩ => .leaf false
    | ⟨1, _⟩ => .leaf true
    | ⟨2, _⟩ => exactPassFailTree n
  weight_nonneg := by
    intro i
    fin_cases i
    · exact hα
    · exact hβ
    · linarith
  sum_weight := by
    rw [Fin.sum_univ_three]
    dsimp only
    ring

theorem threeWayProtocol_probReject_feasible {n : ℕ} {α β : ℚ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1)
    {b : Fin n → ℚ} (hb : Feasible n b) :
    (threeWayProtocol n α β hα hβ hαβ).probReject b = α := by
  have hExact : (exactPassFailTree n).eval b = true :=
    (exactPassFailTree_decides n b).mpr hb
  change (∑ i : Fin 3,
      if ((threeWayProtocol n α β hα hβ hαβ).tree i).eval b = false then
        (threeWayProtocol n α β hα hβ hαβ).weight i else 0) = α
  rw [Fin.sum_univ_three]
  simp [threeWayProtocol, QueryTree.eval, hExact]

theorem threeWayProtocol_probAccept_infeasible {n : ℕ} {α β : ℚ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1)
    {b : Fin n → ℚ} (hb : ¬ Feasible n b) :
    (threeWayProtocol n α β hα hβ hαβ).probAccept b = β := by
  have hExact : (exactPassFailTree n).eval b = false := by
    cases h : (exactPassFailTree n).eval b with
    | false => rfl
    | true => exact absurd ((exactPassFailTree_decides n b).mp h) hb
  change (∑ i : Fin 3,
      if ((threeWayProtocol n α β hα hβ hαβ).tree i).eval b = true then
        (threeWayProtocol n α β hα hβ hαβ).weight i else 0) = β
  rw [Fin.sum_univ_three]
  simp [threeWayProtocol, QueryTree.eval, hExact]

theorem threeWayProtocol_expectedQueries_allPass {n : ℕ} {α β : ℚ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1) :
    (threeWayProtocol n α β hα hβ hαβ).expectedQueries (allPassProfile n) =
      (1 - α - β) * ((2 : ℚ) ^ n - (n : ℚ) - 1) := by
  change (∑ i : Fin 3,
      (threeWayProtocol n α β hα hβ hαβ).weight i *
        (queriesUsed (allPassProfile n) ((threeWayProtocol n α β hα hβ hαβ).tree i) : ℚ)) =
      (1 - α - β) * ((2 : ℚ) ^ n - (n : ℚ) - 1)
  rw [Fin.sum_univ_three]
  simp only [threeWayProtocol, queriesUsed, exactPassFailTree_queriesUsed_allPass,
    Nat.cast_zero, mul_zero, zero_add]
  have hCast : ((2 ^ n - n - 1 : ℕ) : ℚ) = (2 : ℚ) ^ n - (n : ℚ) - 1 := by
    rw [← card_nontrivialSubsets n, card_nontrivialSubsets_cast_rat]
  rw [hCast]

theorem threeWayProtocol_expectedQueries_le {n : ℕ} {α β : ℚ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1) (b : Fin n → ℚ) :
    (threeWayProtocol n α β hα hβ hαβ).expectedQueries b ≤
      (1 - α - β) * ((2 : ℚ) ^ n - (n : ℚ) - 1) := by
  change (∑ i : Fin 3,
      (threeWayProtocol n α β hα hβ hαβ).weight i *
        (queriesUsed b ((threeWayProtocol n α β hα hβ hαβ).tree i) : ℚ)) ≤
      (1 - α - β) * ((2 : ℚ) ^ n - (n : ℚ) - 1)
  rw [Fin.sum_univ_three]
  simp only [threeWayProtocol, queriesUsed, Nat.cast_zero, mul_zero, zero_add]
  have hCast : ((2 ^ n - n - 1 : ℕ) : ℚ) = (2 : ℚ) ^ n - (n : ℚ) - 1 := by
    rw [← card_nontrivialSubsets n, card_nontrivialSubsets_cast_rat]
  rw [← hCast]
  have hLe : queriesUsed b (exactPassFailTree n) ≤ 2 ^ n - n - 1 := by
    rw [← exactPassFailTree_depth n]
    exact queriesUsed_le_depth b (exactPassFailTree n)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hLe) (by linarith)

/-- Exact attainability of the randomized pass/fail lower bound: for any valid
rational error parameters `0 ≤ α`, `0 ≤ β`, `α + β ≤ 1`, there exists a
randomized query protocol with false rejection `≤ α` on all feasible inputs,
false acceptance `≤ β` on all infeasible inputs, worst-case expected queries at
most `(1 - α - β) * (2^n - n - 1)`, and exact equality on `allPassProfile n`. -/
theorem randomized_passFail_attainable (n : ℕ) (α β : ℚ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1) :
    ∃ μ : RandomizedQueryProtocol n,
      (∀ b : Fin n → ℚ, Feasible n b → μ.probReject b ≤ α) ∧
      (∀ b : Fin n → ℚ, ¬ Feasible n b → μ.probAccept b ≤ β) ∧
      (∀ b : Fin n → ℚ, μ.expectedQueries b ≤ (1 - α - β) * ((2 : ℚ) ^ n - (n : ℚ) - 1)) ∧
      μ.expectedQueries (allPassProfile n) = (1 - α - β) * ((2 : ℚ) ^ n - (n : ℚ) - 1) := by
  refine ⟨threeWayProtocol n α β hα hβ hαβ, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rw [threeWayProtocol_probReject_feasible hα hβ hαβ hb]
  · intro b hb
    rw [threeWayProtocol_probAccept_infeasible hα hβ hαβ hb]
  · exact threeWayProtocol_expectedQueries_le hα hβ hαβ
  · exact threeWayProtocol_expectedQueries_allPass hα hβ hαβ

end RandomizedPassFail

/-! ## Section 2: Order chains and exact label-vs-tests tradeoff -/

section LabelVsTests

/-- Transposition swapping indices `0` and `1` in `Fin n` (`n ≥ 2`). -/
def swap01 {n : ℕ} (hn : 2 ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩

theorem swap01_mul_self {n : ℕ} (hn : 2 ≤ n) : swap01 hn * swap01 hn = 1 := by
  ext i
  simp [swap01]

theorem swap01_symm {n : ℕ} (hn : 2 ≤ n) : (swap01 hn).symm = swap01 hn :=
  Equiv.symm_swap _ _

theorem swap01_apply_zero {n : ℕ} (hn : 2 ≤ n) :
    swap01 hn ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
  Equiv.swap_apply_left _ _

theorem swap01_apply_one {n : ℕ} (hn : 2 ≤ n) :
    swap01 hn ⟨1, by omega⟩ = ⟨0, by omega⟩ :=
  Equiv.swap_apply_right _ _

theorem swap01_apply_ge_two {n : ℕ} (hn : 2 ≤ n) {j : Fin n} (hj : 2 ≤ j.val) :
    swap01 hn j = j := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h; have := congrArg Fin.val h; dsimp at this; omega
  · intro h; have := congrArg Fin.val h; dsimp at this; omega

/-- Canonical representative of a maximal nontrivial prefix chain
`P₂ ⊂ P₃ ⊂ ... ⊂ Pₙ = Fin n` (`|Pₖ| = k`): a permutation `π` normalized so
that `π 0 < π 1` within the unordered pair `P₂ = {π 0, π 1}`. -/
def OrderChain (n : ℕ) (hn : 2 ≤ n) : Type :=
  { π : Equiv.Perm (Fin n) // π ⟨0, by omega⟩ < π ⟨1, by omega⟩ }

instance {n : ℕ} {hn : 2 ≤ n} : DecidableEq (OrderChain n hn) :=
  inferInstanceAs (DecidableEq { π : Equiv.Perm (Fin n) // π ⟨0, by omega⟩ < π ⟨1, by omega⟩ })

instance {n : ℕ} {hn : 2 ≤ n} : Fintype (OrderChain n hn) :=
  inferInstanceAs (Fintype { π : Equiv.Perm (Fin n) // π ⟨0, by omega⟩ < π ⟨1, by omega⟩ })

/-- Exact count of canonical order chains: `n! / 2` (with `2 * card = n!`). -/
theorem two_mul_card_orderChain {n : ℕ} (hn : 2 ≤ n) :
    2 * Fintype.card (OrderChain n hn) = n.factorial := by
  let p : Equiv.Perm (Fin n) → Prop := fun π => π ⟨0, by omega⟩ < π ⟨1, by omega⟩
  let q : Equiv.Perm (Fin n) → Prop := fun π => π ⟨1, by omega⟩ < π ⟨0, by omega⟩
  let A : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter p
  let B : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter q
  have hDisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro π hA hB
    exact lt_asymm (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB).2
  have hUnion : A ∪ B = Finset.univ := by
    ext π
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, p, q]
    have hNe : π ⟨0, by omega⟩ ≠ π ⟨1, by omega⟩ := by
      intro hEq
      have h01 := π.injective hEq
      have := congrArg Fin.val h01
      dsimp at this
      omega
    exact lt_or_gt_of_ne hNe
  have hCardAB : A.card = B.card := by
    refine Finset.card_bij (fun π _ => π * swap01 hn) ?_ ?_ ?_
    · intro π hπ
      have hlt : π ⟨0, by omega⟩ < π ⟨1, by omega⟩ := (Finset.mem_filter.mp hπ).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [q, Equiv.Perm.mul_apply, swap01_apply_zero, swap01_apply_one] using hlt
    · intro π₁ _ π₂ _ hEq
      have hMul := congrArg (· * swap01 hn) hEq
      simpa [mul_assoc, swap01_mul_self] using hMul
    · intro σ hσ
      have hlt : σ ⟨1, by omega⟩ < σ ⟨0, by omega⟩ := (Finset.mem_filter.mp hσ).2
      refine ⟨σ * swap01 hn, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [p, Equiv.Perm.mul_apply, swap01_apply_zero, swap01_apply_one] using hlt
      · simp [mul_assoc, swap01_mul_self]
  have hTotal : (A ∪ B).card = n.factorial := by
    rw [hUnion, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hDisj, ← hCardAB] at hTotal
  have hSubtype : Fintype.card (OrderChain n hn) = A.card := by
    have hEquiv : OrderChain n hn ≃ { π : Equiv.Perm (Fin n) // p π } := Equiv.refl _
    rw [Fintype.card_congr hEquiv, Fintype.card_subtype]
  rw [hSubtype]
  omega

theorem card_orderChain {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (OrderChain n hn) = n.factorial / 2 := by
  have h := two_mul_card_orderChain hn
  omega

namespace OrderChain

/-- The `k`-element prefix subset `{π 0, ..., π (k - 1)}` of an order chain. -/
def chainPrefix {n : ℕ} {hn : 2 ≤ n} (C : OrderChain n hn) (k : ℕ) : Finset (Fin n) :=
  (prefixSet n k).map C.1.toEmbedding

theorem card_chainPrefix {n : ℕ} {hn : 2 ≤ n} (C : OrderChain n hn) {k : ℕ} (hk : k ≤ n) :
    (C.chainPrefix k).card = k := by
  rw [chainPrefix, Finset.card_map, card_prefixSet hk]

theorem mem_chainPrefix {n : ℕ} {hn : 2 ≤ n} (C : OrderChain n hn) (k : ℕ) (x : Fin n) :
    x ∈ C.chainPrefix k ↔ (C.1.symm x).val < k := by
  simp only [chainPrefix, Finset.mem_map, prefixSet, Finset.mem_filter, Finset.mem_univ,
    true_and, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using hj
  · intro hx
    exact ⟨C.1.symm x, hx, C.1.apply_symm_apply x⟩

/-- Two canonical order chains are equal iff all of their nontrivial prefix
subsets (`k = 2, ..., n`) agree. -/
theorem ext_chainPrefix {n : ℕ} {hn : 2 ≤ n} {C₁ C₂ : OrderChain n hn}
    (h : ∀ k, 2 ≤ k → k ≤ n → C₁.chainPrefix k = C₂.chainPrefix k) :
    C₁ = C₂ := by
  have h0lt : 0 < n := by omega
  have h1lt : 1 < n := by omega
  let i0 : Fin n := ⟨0, h0lt⟩
  let i1 : Fin n := ⟨1, h1lt⟩
  apply Subtype.ext
  apply Equiv.ext
  intro i
  by_cases hi2 : 2 ≤ i.val
  · have hIn1 : C₁.1 i ∈ C₁.chainPrefix (i.val + 1) := by
      rw [mem_chainPrefix, Equiv.symm_apply_apply]
      omega
    have hNotIn1 : C₁.1 i ∉ C₁.chainPrefix i.val := by
      rw [mem_chainPrefix, Equiv.symm_apply_apply]
      omega
    rw [h (i.val + 1) (by omega) i.isLt] at hIn1
    rw [h i.val hi2 (le_of_lt i.isLt)] at hNotIn1
    rw [mem_chainPrefix] at hIn1 hNotIn1
    have hVal : (C₂.1.symm (C₁.1 i)).val = i.val := by omega
    have hFin : C₂.1.symm (C₁.1 i) = i := Fin.ext hVal
    have hApply := congrArg C₂.1 hFin
    simpa using hApply
  · have hEq2 : C₁.chainPrefix 2 = C₂.chainPrefix 2 := h 2 le_rfl hn
    have h0Mem : C₁.1 i0 ∈ C₂.chainPrefix 2 := by
      rw [← hEq2, mem_chainPrefix, Equiv.symm_apply_apply]
      simp [i0]
    have h1Mem : C₁.1 i1 ∈ C₂.chainPrefix 2 := by
      rw [← hEq2, mem_chainPrefix, Equiv.symm_apply_apply]
      simp [i1]
    rw [mem_chainPrefix] at h0Mem h1Mem
    have h0Cases : C₁.1 i0 = C₂.1 i0 ∨ C₁.1 i0 = C₂.1 i1 := by
      have hv : (C₂.1.symm (C₁.1 i0)).val = 0 ∨ (C₂.1.symm (C₁.1 i0)).val = 1 := by omega
      rcases hv with hv | hv
      · left
        have hFin : C₂.1.symm (C₁.1 i0) = i0 := Fin.ext hv
        simpa using (congrArg C₂.1 hFin)
      · right
        have hFin : C₂.1.symm (C₁.1 i0) = i1 := Fin.ext hv
        simpa using (congrArg C₂.1 hFin)
    have h1Cases : C₁.1 i1 = C₂.1 i0 ∨ C₁.1 i1 = C₂.1 i1 := by
      have hv : (C₂.1.symm (C₁.1 i1)).val = 0 ∨ (C₂.1.symm (C₁.1 i1)).val = 1 := by omega
      rcases hv with hv | hv
      · left
        have hFin : C₂.1.symm (C₁.1 i1) = i0 := Fin.ext hv
        simpa using (congrArg C₂.1 hFin)
      · right
        have hFin : C₂.1.symm (C₁.1 i1) = i1 := Fin.ext hv
        simpa using (congrArg C₂.1 hFin)
    have hC1lt : C₁.1 i0 < C₁.1 i1 := C₁.2
    have hC2lt : C₂.1 i0 < C₂.1 i1 := C₂.2
    have h0Eq : C₁.1 i0 = C₂.1 i0 := by
      rcases h0Cases with h0 | h0
      · exact h0
      · rcases h1Cases with h1 | h1
        · exact absurd (h0 ▸ h1 ▸ hC1lt) (lt_asymm hC2lt)
        · have hEq01 : C₁.1 i0 = C₁.1 i1 := h0.trans h1.symm
          exact absurd hC1lt (by rw [hEq01]; exact lt_irrefl _)
    have h1Eq : C₁.1 i1 = C₂.1 i1 := by
      rcases h1Cases with h1 | h1
      · have hEq01 : C₁.1 i0 = C₁.1 i1 := h0Eq.trans h1.symm
        exact absurd hC1lt (by rw [hEq01]; exact lt_irrefl _)
      · exact h1
    by_cases h0 : i.val = 0
    · have hi0 : i = i0 := Fin.ext h0
      rw [hi0]
      exact h0Eq
    · have hi1 : i = i1 := Fin.ext (show i.val = 1 by omega)
      rw [hi1]
      exact h1Eq

end OrderChain

/-- Normalize an arbitrary permutation `π : Equiv.Perm (Fin n)` into its
canonical `OrderChain n hn`, swapping positions `0` and `1` if needed. -/
def chainOfPerm {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) : OrderChain n hn :=
  if h : π ⟨0, by omega⟩ < π ⟨1, by omega⟩ then
    ⟨π, h⟩
  else
    ⟨π * swap01 hn, by
      have hNe : π ⟨0, by omega⟩ ≠ π ⟨1, by omega⟩ := by
        intro hEq
        have := congrArg Fin.val (π.injective hEq)
        dsimp at this
        omega
      have hgt : π ⟨1, by omega⟩ < π ⟨0, by omega⟩ := lt_of_le_of_ne (not_lt.mp h) hNe.symm
      simpa [Equiv.Perm.mul_apply, swap01_apply_zero, swap01_apply_one] using hgt⟩

theorem prefixSet_map_swap01 {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (prefixSet n k).map (swap01 hn).toEmbedding = prefixSet n k := by
  have hSwapLt : ∀ j : Fin n, j.val < k → (swap01 hn j).val < k := by
    intro j hj
    by_cases hj2 : 2 ≤ j.val
    · rwa [swap01_apply_ge_two hn hj2]
    · by_cases hj0 : j.val = 0
      · have hEq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hEq, swap01_apply_zero]
        exact lt_of_lt_of_le (by decide : 1 < 2) hk
      · have hEq : j = ⟨1, by omega⟩ := Fin.ext (show j.val = 1 by omega)
        rw [hEq, swap01_apply_one]
        exact lt_of_lt_of_le (by decide : 0 < 2) hk
  ext i
  simp only [Finset.mem_map, prefixSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hSwapLt j hj
  · intro hi
    exact ⟨swap01 hn i, hSwapLt i hi, by simp [swap01]⟩

theorem chainOfPerm_chainPrefix {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n))
    {k : ℕ} (hk : 2 ≤ k) :
    (chainOfPerm hn π).chainPrefix k = (prefixSet n k).map π.toEmbedding := by
  by_cases h : π ⟨0, by omega⟩ < π ⟨1, by omega⟩
  · simp [OrderChain.chainPrefix, chainOfPerm, h]
  · simp only [OrderChain.chainPrefix, chainOfPerm, h, ↓reduceDIte]
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj' : swap01 hn j ∈ (prefixSet n k).map (swap01 hn).toEmbedding :=
        Finset.mem_map.mpr ⟨j, hj, rfl⟩
      rw [prefixSet_map_swap01 hn hk] at hj'
      exact ⟨swap01 hn j, hj', rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have hj' : swap01 hn j ∈ (prefixSet n k).map (swap01 hn).toEmbedding :=
        Finset.mem_map.mpr ⟨j, hj, rfl⟩
      rw [prefixSet_map_swap01 hn hk] at hj'
      exact ⟨swap01 hn j, hj', by simp [swap01]⟩

theorem chainOfPerm_eq_iff {n : ℕ} (hn : 2 ≤ n) (π₁ π₂ : Equiv.Perm (Fin n)) :
    chainOfPerm hn π₁ = chainOfPerm hn π₂ ↔ π₁ = π₂ ∨ π₁ = π₂ * swap01 hn := by
  constructor
  · intro hEq
    have hVal := congrArg Subtype.val hEq
    by_cases h1 : π₁ ⟨0, by omega⟩ < π₁ ⟨1, by omega⟩ <;>
    by_cases h2 : π₂ ⟨0, by omega⟩ < π₂ ⟨1, by omega⟩ <;>
    simp only [chainOfPerm, h1, h2, ↓reduceDIte] at hVal
    · exact Or.inl hVal
    · exact Or.inr hVal
    · right
      have hMul := congrArg (· * swap01 hn) hVal
      simpa [mul_assoc, swap01_mul_self] using hMul
    · left
      have hMul := congrArg (· * swap01 hn) hVal
      simpa [mul_assoc, swap01_mul_self] using hMul
  · rintro (rfl | rfl)
    · rfl
    · apply OrderChain.ext_chainPrefix
      intro k hk _
      rw [chainOfPerm_chainPrefix hn (π₂ * swap01 hn) hk, chainOfPerm_chainPrefix hn π₂ hk]
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hj' : swap01 hn j ∈ (prefixSet n k).map (swap01 hn).toEmbedding :=
          Finset.mem_map.mpr ⟨j, hj, rfl⟩
        rw [prefixSet_map_swap01 hn hk] at hj'
        exact ⟨swap01 hn j, hj', rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hj' : swap01 hn j ∈ (prefixSet n k).map (swap01 hn).toEmbedding :=
          Finset.mem_map.mpr ⟨j, hj, rfl⟩
        rw [prefixSet_map_swap01 hn hk] at hj'
        exact ⟨swap01 hn j, hj', by simp [swap01]⟩

/-- Budget profile `b` respects order chain `C` when `b` is weakly sorted by
one of the two permutations generating `C`. -/
def RespectsChain {n : ℕ} {hn : 2 ≤ n} (C : OrderChain n hn) (b : Fin n → ℚ) : Prop :=
  Monotone (b ∘ C.1) ∨ Monotone (b ∘ (C.1 * swap01 hn))

/-- Every rational budget profile respects the canonical order chain induced by
its sorting permutation `Tuple.sort b`. -/
theorem respectsChain_sort {n : ℕ} (hn : 2 ≤ n) (b : Fin n → ℚ) :
    RespectsChain (chainOfPerm hn (Tuple.sort b)) b := by
  have hMono : Monotone (b ∘ Tuple.sort b) := Tuple.monotone_sort b
  by_cases h : (Tuple.sort b) ⟨0, by omega⟩ < (Tuple.sort b) ⟨1, by omega⟩
  · left
    simpa [chainOfPerm, h] using hMono
  · right
    simp only [chainOfPerm, h, ↓reduceDIte, mul_assoc, swap01_mul_self, mul_one]
    exact hMono

theorem allPassProfile_respectsChain {n : ℕ} {hn : 2 ≤ n} (C : OrderChain n hn) :
    RespectsChain C (allPassProfile n) :=
  Or.inl fun _ _ _ => le_rfl

/-- Feasibility on any profile respecting order chain `C` collapses to the
`n - 1` prefix inequalities of `C`. -/
theorem feasible_iff_chain_prefixes {n : ℕ} {hn : 2 ≤ n} {C : OrderChain n hn}
    {b : Fin n → ℚ} (hResp : RespectsChain C b) :
    Feasible n b ↔ ∀ k, 2 ≤ k → k ≤ n → SubsetFeasible (C.chainPrefix k) b := by
  rcases hResp with hMono | hMono
  · rw [← feasible_comp_perm b C.1, sorted_feasible_iff_prefixes hMono]
    constructor
    · intro hPref k hk2 hkn
      have hCard : (C.chainPrefix k).card = k := C.card_chainPrefix hkn
      have hSum : ∑ i ∈ C.chainPrefix k, b i = ∑ i ∈ prefixSet n k, (b ∘ C.1) i := by
        simp [OrderChain.chainPrefix, Finset.sum_map]
      simpa [SubsetFeasible, hCard, hSum] using hPref k hk2 hkn
    · intro hChain k hk2 hkn
      have hCard : (C.chainPrefix k).card = k := C.card_chainPrefix hkn
      have hSum : ∑ i ∈ C.chainPrefix k, b i = ∑ i ∈ prefixSet n k, (b ∘ C.1) i := by
        simp [OrderChain.chainPrefix, Finset.sum_map]
      simpa [SubsetFeasible, hCard, hSum] using hChain k hk2 hkn
  · rw [← feasible_comp_perm b (C.1 * swap01 hn), sorted_feasible_iff_prefixes hMono]
    have hPrefMap : ∀ k, 2 ≤ k →
        ∑ i ∈ C.chainPrefix k, b i = ∑ i ∈ prefixSet n k, (b ∘ (C.1 * swap01 hn)) i := by
      intro k hk2
      have hSwap : (prefixSet n k).map (C.1 * swap01 hn).toEmbedding = C.chainPrefix k := by
        rw [OrderChain.chainPrefix]
        ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hj' : swap01 hn j ∈ (prefixSet n k).map (swap01 hn).toEmbedding :=
            Finset.mem_map.mpr ⟨j, hj, rfl⟩
          rw [prefixSet_map_swap01 hn hk2] at hj'
          exact ⟨swap01 hn j, hj', rfl⟩
        · rintro ⟨j, hj, rfl⟩
          have hj' : swap01 hn j ∈ (prefixSet n k).map (swap01 hn).toEmbedding :=
            Finset.mem_map.mpr ⟨j, hj, rfl⟩
          rw [prefixSet_map_swap01 hn hk2] at hj'
          exact ⟨swap01 hn j, hj', by simp [swap01]⟩
      rw [← hSwap, Finset.sum_map]
      rfl
    constructor
    · intro hPref k hk2 hkn
      have hCard : (C.chainPrefix k).card = k := C.card_chainPrefix hkn
      simpa [SubsetFeasible, hCard, hPrefMap k hk2] using hPref k hk2 hkn
    · intro hChain k hk2 hkn
      have hCard : (C.chainPrefix k).card = k := C.card_chainPrefix hkn
      simpa [SubsetFeasible, hCard, hPrefMap k hk2] using hChain k hk2 hkn

/-- Every unique-failure profile for a prefix of `C` respects `C`. -/
theorem uniqueFailureProfile_chainPrefix_respectsChain {n : ℕ} {hn : 2 ≤ n}
    (C : OrderChain n hn) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    RespectsChain C (uniqueFailureProfile (C.chainPrefix k)) := by
  left
  have hComp : uniqueFailureProfile (C.chainPrefix k) ∘ C.1 =
      uniqueFailureProfile (prefixSet n k) := by
    ext j
    simp only [Function.comp_apply, uniqueFailureProfile, C.card_chainPrefix hkn,
      card_prefixSet hkn, OrderChain.mem_chainPrefix, Equiv.symm_apply_apply]
    simp [prefixSet]
  rw [hComp]
  exact uniqueFailureProfile_prefixSet_monotone hk2 hkn

/-- Every coordinate of `uniqueFailureProfile P` (`|P| ≥ 2`) is nonnegative. -/
theorem uniqueFailureProfile_nonneg {n : ℕ} {P : Finset (Fin n)} (hP : 2 ≤ P.card) (i : Fin n) :
    0 ≤ uniqueFailureProfile P i := by
  unfold uniqueFailureProfile
  split_ifs
  · have hP2 : (2 : ℚ) ≤ (P.card : ℚ) := by exact_mod_cast hP
    have hInv : 1 / (2 * (P.card : ℚ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  · positivity

/-- For any `P` with `|P| ≥ 2`, `uniqueFailureProfile P` passes EVERY subset
`S ≠ P` regardless of whether `|S| ≥ 2` or `|S| < 2`. -/
theorem uniqueFailureProfile_passes_ne {n : ℕ} {P S : Finset (Fin n)}
    (hP : 2 ≤ P.card) (hNe : S ≠ P) :
    SubsetFeasible S (uniqueFailureProfile P) := by
  by_cases hS : 2 ≤ S.card
  · exact uniqueFailureProfile_passes_other hP hS hNe
  · unfold SubsetFeasible
    have hLHS : (S.card : ℚ) * ((S.card : ℚ) - 1) = 0 := by
      have hCases : S.card = 0 ∨ S.card = 1 := by omega
      rcases hCases with h | h <;> simp [h]
    rw [hLHS]
    exact Finset.sum_nonneg fun i _ => uniqueFailureProfile_nonneg hP i

/-- Order chains whose `n - 1` nontrivial prefix subsets all belong to `M`. -/
def chainsSupportedBy {n : ℕ} (hn : 2 ≤ n) (M : Finset (Finset (Fin n))) :
    Finset (OrderChain n hn) :=
  Finset.univ.filter fun C => ∀ j : Fin (n - 1), C.chainPrefix (j.val + 2) ∈ M

theorem mem_chainsSupportedBy {n : ℕ} (hn : 2 ≤ n) (M : Finset (Finset (Fin n)))
    (C : OrderChain n hn) :
    C ∈ chainsSupportedBy hn M ↔ ∀ k, 2 ≤ k → k ≤ n → C.chainPrefix k ∈ M := by
  simp only [chainsSupportedBy, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h k hk2 hkn
    have hAt := h ⟨k - 2, by omega⟩
    have hEq : k - 2 + 2 = k := by omega
    rwa [hEq] at hAt
  · intro h j
    exact h (j.val + 2) (by omega) (by omega)

theorem two_mul_le_two_pow (a : ℕ) : 2 * a ≤ 2 ^ a := by
  induction a with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have h2 : 2 ≤ 2 ^ (m + 1) := by
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        rw [Nat.pow_succ]
        omega
      rw [Nat.pow_succ]
      omega

/-- Core combinatorial bound: a set family `M` of cardinality `|M|` can contain
all `n - 1` prefix subsets of at most `2^(|M| - (n - 1))` order chains, written
division-free as `(chainsSupportedBy hn M).card * 2^(n - 1) ≤ 2^M.card`. -/
theorem chains_in_family_le {n : ℕ} (hn : 2 ≤ n) (M : Finset (Finset (Fin n))) :
    (chainsSupportedBy hn M).card * 2 ^ (n - 1) ≤ 2 ^ M.card := by
  let layer : Fin (n - 1) → Finset (Finset (Fin n)) :=
    fun j => M.filter (fun S => S.card = j.val + 2)
  have hLayerDisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (n - 1)))) layer := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro S hSa hSb
    have ha := (Finset.mem_filter.mp hSa).2
    have hb := (Finset.mem_filter.mp hSb).2
    exact hab (Fin.ext (by omega))
  have hSumLayersLe : ∑ j : Fin (n - 1), (layer j).card ≤ M.card := by
    rw [← Finset.card_biUnion hLayerDisj]
    refine Finset.card_le_card ?_
    intro S hS
    rw [Finset.mem_biUnion] at hS
    obtain ⟨j, _, hSj⟩ := hS
    exact (Finset.mem_filter.mp hSj).1
  let toTuple : OrderChain n hn → (Fin (n - 1) → Finset (Fin n)) :=
    fun C j => C.chainPrefix (j.val + 2)
  have hInj : Set.InjOn toTuple (chainsSupportedBy hn M : Set (OrderChain n hn)) := by
    intro C₁ _ C₂ _ hEq
    apply OrderChain.ext_chainPrefix
    intro k hk2 hkn
    have hj : k - 2 < n - 1 := by omega
    have hAt := congrFun hEq ⟨k - 2, hj⟩
    dsimp [toTuple] at hAt
    have hkEq : k - 2 + 2 = k := by omega
    rwa [hkEq] at hAt
  have hMapsTo : (chainsSupportedBy hn M).image toTuple ⊆ Fintype.piFinset layer := by
    intro f hf
    rw [Finset.mem_image] at hf
    obtain ⟨C, hC, rfl⟩ := hf
    rw [Fintype.mem_piFinset]
    intro j
    have hMemM : C.chainPrefix (j.val + 2) ∈ M :=
      (mem_chainsSupportedBy hn M C).mp hC (j.val + 2) (by omega) (by omega)
    exact Finset.mem_filter.mpr ⟨hMemM, C.card_chainPrefix (by omega)⟩
  have hCardLeProd : (chainsSupportedBy hn M).card ≤ ∏ j : Fin (n - 1), (layer j).card := by
    calc
      (chainsSupportedBy hn M).card
          = ((chainsSupportedBy hn M).image toTuple).card :=
            (Finset.card_image_of_injOn hInj).symm
      _ ≤ (Fintype.piFinset layer).card := Finset.card_le_card hMapsTo
      _ = ∏ j : Fin (n - 1), (layer j).card := Fintype.card_piFinset layer
  calc
    (chainsSupportedBy hn M).card * 2 ^ (n - 1)
        ≤ (∏ j : Fin (n - 1), (layer j).card) * (∏ _j : Fin (n - 1), 2) := by
          have hPow : (∏ _j : Fin (n - 1), (2 : ℕ)) = 2 ^ (n - 1) := by
            simp
          rw [hPow]
          exact Nat.mul_le_mul_right _ hCardLeProd
    _ = ∏ j : Fin (n - 1), ((layer j).card * 2) := by
          rw [Finset.prod_mul_distrib]
    _ ≤ ∏ j : Fin (n - 1), 2 ^ (layer j).card := by
          refine Finset.prod_le_prod fun j _ => ?_
          simpa [Nat.mul_comm] using two_mul_le_two_pow (layer j).card
    _ = 2 ^ (∑ j : Fin (n - 1), (layer j).card) := by
          rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ 2 ^ M.card := Nat.pow_le_pow_right (by decide) hSumLayersLe

/-- A compressed order-hint verification table with `m` hint labels and at most
`k` stored subset tests per label deciding `Feasible n` on every profile
respecting its order chain. -/
structure LabeledMenu (n : ℕ) (hn : 2 ≤ n) (m k : ℕ) where
  label : OrderChain n hn → Fin m
  menu : Fin m → Finset (Finset (Fin n))
  menu_card_le : ∀ ℓ : Fin m, (menu ℓ).card ≤ k
  decides : ∀ (C : OrderChain n hn) (b : Fin n → ℚ),
    RespectsChain C b →
    (Feasible n b ↔ ∀ S ∈ menu (label C), SubsetFeasible S b)

theorem LabeledMenu.chain_supported {n : ℕ} {hn : 2 ≤ n} {m k : ℕ}
    (L : LabeledMenu n hn m k) (C : OrderChain n hn) :
    C ∈ chainsSupportedBy hn (L.menu (L.label C)) := by
  rw [mem_chainsSupportedBy]
  intro j hj2 hjn
  by_contra hNotMem
  let P : Finset (Fin n) := C.chainPrefix j
  have hPCard : 2 ≤ P.card := by
    rw [C.card_chainPrefix hjn]
    exact hj2
  have hResp : RespectsChain C (uniqueFailureProfile P) :=
    uniqueFailureProfile_chainPrefix_respectsChain C hj2 hjn
  have hAllPass : ∀ S ∈ L.menu (L.label C), SubsetFeasible S (uniqueFailureProfile P) := by
    intro S hS
    have hNe : S ≠ P := fun hEq => hNotMem (by simpa [P, hEq] using hS)
    exact uniqueFailureProfile_passes_ne hPCard hNe
  have hFeas : Feasible n (uniqueFailureProfile P) := (L.decides C _ hResp).mpr hAllPass
  exact uniqueFailureProfile_fails_self hPCard (hFeas P hPCard)

/-- Exact label-vs-tests tradeoff for compressed order-hint menus:
`(n! / 2) * 2^(n - 1) ≤ m * 2^k`. -/
theorem label_menu_tradeoff {n : ℕ} {hn : 2 ≤ n} {m k : ℕ}
    (L : LabeledMenu n hn m k) :
    (n.factorial / 2) * 2 ^ (n - 1) ≤ m * 2 ^ k := by
  have hCover : (Finset.univ : Finset (OrderChain n hn)) ⊆
      (Finset.univ : Finset (Fin m)).biUnion (fun ℓ => chainsSupportedBy hn (L.menu ℓ)) := by
    intro C _
    exact Finset.mem_biUnion.mpr ⟨L.label C, Finset.mem_univ _, L.chain_supported C⟩
  have hCardChains : n.factorial / 2 ≤
      ∑ ℓ : Fin m, (chainsSupportedBy hn (L.menu ℓ)).card := by
    calc
      n.factorial / 2 = Fintype.card (OrderChain n hn) := (card_orderChain hn).symm
      _ = (Finset.univ : Finset (OrderChain n hn)).card := rfl
      _ ≤ ((Finset.univ : Finset (Fin m)).biUnion
            (fun ℓ => chainsSupportedBy hn (L.menu ℓ))).card := Finset.card_le_card hCover
      _ ≤ ∑ ℓ : Fin m, (chainsSupportedBy hn (L.menu ℓ)).card := Finset.card_biUnion_le
  calc
    (n.factorial / 2) * 2 ^ (n - 1)
        ≤ (∑ ℓ : Fin m, (chainsSupportedBy hn (L.menu ℓ)).card) * 2 ^ (n - 1) :=
          Nat.mul_le_mul_right _ hCardChains
    _ = ∑ ℓ : Fin m, (chainsSupportedBy hn (L.menu ℓ)).card * 2 ^ (n - 1) := by
          rw [Finset.sum_mul]
    _ ≤ ∑ ℓ : Fin m, 2 ^ (L.menu ℓ).card :=
          Finset.sum_le_sum fun ℓ _ => chains_in_family_le hn (L.menu ℓ)
    _ ≤ ∑ _ℓ : Fin m, 2 ^ k :=
          Finset.sum_le_sum fun ℓ _ => Nat.pow_le_pow_right (by decide) (L.menu_card_le ℓ)
    _ = m * 2 ^ k := by
          simp

/-- Canonical attaining labeled menu with `m = n! / 2` labels (one per order
chain) and `k = n - 1` prefix tests per label. -/
noncomputable def canonicalLabeledMenu (n : ℕ) (hn : 2 ≤ n) :
    LabeledMenu n hn (n.factorial / 2) (n - 1) :=
  let e : OrderChain n hn ≃ Fin (n.factorial / 2) :=
    Fintype.equivFinOfCardEq (card_orderChain hn)
  { label := e
    menu := fun ℓ => (Finset.range (n - 1)).image (fun j => (e.symm ℓ).chainPrefix (j + 2))
    menu_card_le := fun ℓ => by
      exact le_trans Finset.card_image_le (by simp)
    decides := fun C b hResp => by
      rw [feasible_iff_chain_prefixes hResp]
      simp only [Equiv.symm_apply_apply, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro hPref S ⟨j, hj, rfl⟩
        exact hPref (j + 2) (by omega) (by omega)
      · intro hMenu k hk2 hkn
        have hMem : ∃ j < n - 1, C.chainPrefix (j + 2) = C.chainPrefix k :=
          ⟨k - 2, by omega, by congr 1; omega⟩
        exact hMenu (C.chainPrefix k) hMem }

/-- Exact attainability of the label-vs-tests tradeoff: for every `n ≥ 2`,
`canonicalLabeledMenu n hn` uses `m = n! / 2` labels and exactly `k = n - 1`
nontrivial prefix tests per label, attaining exact equality in
`label_menu_tradeoff`. -/
theorem label_menu_attainable (n : ℕ) (hn : 2 ≤ n) :
    ∃ L : LabeledMenu n hn (n.factorial / 2) (n - 1),
      (∀ ℓ, (L.menu ℓ).card = n - 1) ∧
      (∀ ℓ, ∀ S ∈ L.menu ℓ, 2 ≤ S.card) := by
  refine ⟨canonicalLabeledMenu n hn, ?_, ?_⟩
  · intro ℓ
    dsimp only [canonicalLabeledMenu]
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hEq
    have ha' : a + 2 ≤ n := by have := Finset.mem_range.mp ha; omega
    have hb' : b + 2 ≤ n := by have := Finset.mem_range.mp hb; omega
    have hCardEq := congrArg Finset.card hEq
    rw [OrderChain.card_chainPrefix _ ha', OrderChain.card_chainPrefix _ hb'] at hCardEq
    omega
  · intro ℓ S hS
    dsimp only [canonicalLabeledMenu] at hS
    rw [Finset.mem_image] at hS
    obtain ⟨j, hj, rfl⟩ := hS
    have hjlt : j < n - 1 := Finset.mem_range.mp hj
    rw [OrderChain.card_chainPrefix _ (by omega)]
    omega

/-- Adaptive generalization: each of the `m` hint labels selects an adaptive
pass/fail `QueryTree n` of depth at most `k`. -/
structure LabeledQueryTrees (n : ℕ) (hn : 2 ≤ n) (m k : ℕ) where
  label : OrderChain n hn → Fin m
  tree : Fin m → QueryTree n
  depth_le : ∀ ℓ : Fin m, (tree ℓ).depth ≤ k
  decides : ∀ (C : OrderChain n hn) (b : Fin n → ℚ),
    RespectsChain C b →
    ((tree (label C)).eval b = true ↔ Feasible n b)

theorem LabeledQueryTrees.passPath_supports_chain {n : ℕ} {hn : 2 ≤ n} {m k : ℕ}
    (T : LabeledQueryTrees n hn m k) (C : OrderChain n hn) :
    C ∈ chainsSupportedBy hn (T.tree (T.label C)).passPathQueries := by
  rw [mem_chainsSupportedBy]
  intro j hj2 hjn
  by_contra hNotMem
  let P : Finset (Fin n) := C.chainPrefix j
  have hPCard : 2 ≤ P.card := by
    rw [C.card_chainPrefix hjn]
    exact hj2
  have hPMem : P ∈ nontrivialSubsets n := (mem_nontrivialSubsets P).mpr hPCard
  have hEq := eval_uniqueFailure_eq_allPass_of_notMem_passPath (T.tree (T.label C)) hPMem hNotMem
  have hAllTrue : (T.tree (T.label C)).eval (allPassProfile n) = true :=
    (T.decides C (allPassProfile n) (allPassProfile_respectsChain C)).mpr (allPassProfile_feasible n)
  have hFailTrue : (T.tree (T.label C)).eval (uniqueFailureProfile P) = true :=
    hEq.trans hAllTrue
  have hFeas : Feasible n (uniqueFailureProfile P) :=
    (T.decides C _ (uniqueFailureProfile_chainPrefix_respectsChain C hj2 hjn)).mp hFailTrue
  exact uniqueFailureProfile_fails_self hPCard (hFeas P hPCard)

/-- Even adaptive depth-`k` pass/fail trees per hint label satisfy the exact
same tradeoff `(n! / 2) * 2^(n - 1) ≤ m * 2^k`. -/
theorem label_queryTrees_tradeoff {n : ℕ} {hn : 2 ≤ n} {m k : ℕ}
    (T : LabeledQueryTrees n hn m k) :
    (n.factorial / 2) * 2 ^ (n - 1) ≤ m * 2 ^ k := by
  have hCover : (Finset.univ : Finset (OrderChain n hn)) ⊆
      (Finset.univ : Finset (Fin m)).biUnion
        (fun ℓ => chainsSupportedBy hn (T.tree ℓ).passPathQueries) := by
    intro C _
    exact Finset.mem_biUnion.mpr ⟨T.label C, Finset.mem_univ _, T.passPath_supports_chain C⟩
  have hCardChains : n.factorial / 2 ≤
      ∑ ℓ : Fin m, (chainsSupportedBy hn (T.tree ℓ).passPathQueries).card := by
    calc
      n.factorial / 2 = Fintype.card (OrderChain n hn) := (card_orderChain hn).symm
      _ = (Finset.univ : Finset (OrderChain n hn)).card := rfl
      _ ≤ ((Finset.univ : Finset (Fin m)).biUnion
            (fun ℓ => chainsSupportedBy hn (T.tree ℓ).passPathQueries)).card :=
          Finset.card_le_card hCover
      _ ≤ ∑ ℓ : Fin m, (chainsSupportedBy hn (T.tree ℓ).passPathQueries).card :=
          Finset.card_biUnion_le
  calc
    (n.factorial / 2) * 2 ^ (n - 1)
        ≤ (∑ ℓ : Fin m, (chainsSupportedBy hn (T.tree ℓ).passPathQueries).card) * 2 ^ (n - 1) :=
          Nat.mul_le_mul_right _ hCardChains
    _ = ∑ ℓ : Fin m, (chainsSupportedBy hn (T.tree ℓ).passPathQueries).card * 2 ^ (n - 1) := by
          rw [Finset.sum_mul]
    _ ≤ ∑ ℓ : Fin m, 2 ^ (T.tree ℓ).passPathQueries.card :=
          Finset.sum_le_sum fun ℓ _ => chains_in_family_le hn (T.tree ℓ).passPathQueries
    _ ≤ ∑ _ℓ : Fin m, 2 ^ k :=
          Finset.sum_le_sum fun ℓ _ =>
            Nat.pow_le_pow_right (by decide)
              (le_trans (T.tree ℓ).card_passPathQueries_le_depth (T.depth_le ℓ))
    _ = m * 2 ^ k := by
          simp

/-- Exact attainability for adaptive labeled query trees at `m = n! / 2`,
`k = n - 1`. -/
theorem label_queryTrees_attainable (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (LabeledQueryTrees n hn (n.factorial / 2) (n - 1)) := by
  let e : OrderChain n hn ≃ Fin (n.factorial / 2) :=
    Fintype.equivFinOfCardEq (card_orderChain hn)
  let chainQueries : OrderChain n hn → List {S : Finset (Fin n) // 2 ≤ S.card} := fun C =>
    (List.range (n - 1)).attach.map fun ⟨j, hj⟩ =>
      ⟨C.chainPrefix (j + 2), by
        have hjlt : j < n - 1 := List.mem_range.mp hj
        rw [C.card_chainPrefix (by omega)]
        omega⟩
  refine ⟨{
    label := e
    tree := fun ℓ => QueryTree.conjunction (chainQueries (e.symm ℓ))
    depth_le := fun ℓ => by
      rw [QueryTree.depth_conjunction]
      simp [chainQueries]
    decides := fun C b hResp => by
      rw [Equiv.symm_apply_apply, QueryTree.eval_conjunction, feasible_iff_chain_prefixes hResp]
      constructor
      · intro hAll k hk2 hkn
        have hMemRange : k - 2 ∈ List.range (n - 1) := List.mem_range.mpr (by omega)
        have hIn : (⟨C.chainPrefix ((k - 2) + 2), by
            rw [C.card_chainPrefix (by omega)]; omega⟩ :
            {S : Finset (Fin n) // 2 ≤ S.card}) ∈ chainQueries C := by
          exact List.mem_map.mpr ⟨⟨k - 2, hMemRange⟩, List.mem_attach _ _, rfl⟩
        have hSub := hAll _ hIn
        have hEq : (k - 2) + 2 = k := by omega
        simpa [hEq] using hSub
      · intro hPref q hq
        rw [List.mem_map] at hq
        obtain ⟨⟨j, hj⟩, _, rfl⟩ := hq
        have hjlt : j < n - 1 := List.mem_range.mp hj
        exact hPref (j + 2) (by omega) (by omega)
  }⟩

end LabelVsTests

/-! ## Section 3: Tight positive profiles and 3-way affine sign tree lower bound -/

section AffineSignTrees

/-- Canonical strictly positive tight profile `(1, 1, 4, 6, ..., 2(n - 1))`. -/
def tightCanonical (n : ℕ) (j : Fin n) : ℚ :=
  if j.val < 2 then 1 else (2 * j.val : ℚ)

theorem tightCanonical_ge_one (n : ℕ) (j : Fin n) : 1 ≤ tightCanonical n j := by
  unfold tightCanonical
  split_ifs with h
  · exact le_rfl
  · have hj : (2 : ℚ) ≤ (j.val : ℚ) := by exact_mod_cast (by omega : 2 ≤ j.val)
    linarith

theorem tightCanonical_pos (n : ℕ) (j : Fin n) : 0 < tightCanonical n j :=
  lt_of_lt_of_le (by norm_num) (tightCanonical_ge_one n j)

theorem tightCanonical_monotone (n : ℕ) : Monotone (tightCanonical n) := by
  intro i j hij
  unfold tightCanonical
  have hijNat : i.val ≤ j.val := hij
  split_ifs with hi hj hj
  · exact le_rfl
  · have hjQ : (2 : ℚ) ≤ (j.val : ℚ) := by exact_mod_cast (by omega : 2 ≤ j.val)
    linarith
  · omega
  · have hijQ : (i.val : ℚ) ≤ (j.val : ℚ) := by exact_mod_cast hijNat
    linarith

theorem tightCanonical_strict_step {n : ℕ} {i j : Fin n} (hij : i.val < j.val)
    (hj : 2 ≤ j.val) :
    tightCanonical n i < tightCanonical n j := by
  unfold tightCanonical
  have hjNot : ¬ j.val < 2 := by omega
  simp only [hjNot, ↓reduceIte]
  split_ifs with hi
  · have hjQ : (2 : ℚ) ≤ (j.val : ℚ) := by exact_mod_cast hj
    linarith
  · have hijQ : (i.val : ℚ) < (j.val : ℚ) := by exact_mod_cast hij
    linarith

theorem tightCanonical_swap01 {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    tightCanonical n (swap01 hn j) = tightCanonical n j := by
  by_cases hj2 : 2 ≤ j.val
  · rw [swap01_apply_ge_two hn hj2]
  · by_cases hj0 : j.val = 0
    · have hEq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hEq, swap01_apply_zero]
      simp [tightCanonical]
    · have hEq : j = ⟨1, by omega⟩ := Fin.ext (show j.val = 1 by omega)
      rw [hEq, swap01_apply_one]
      simp [tightCanonical]

/-- Every nontrivial prefix inequality `k = 2, ..., n` is simultaneously tight
on `tightCanonical n`. -/
theorem tightCanonical_prefix_sum {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ prefixSet n k, tightCanonical n i = (k : ℚ) * ((k : ℚ) - 1) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm
      have hSet : prefixSet n 2 = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext i
        simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hi
          by_cases h0 : i.val = 0
          · left; exact Fin.ext h0
          · right; exact Fin.ext (show i.val = 1 by omega)
        · rintro (rfl | rfl) <;> simp
      rw [hSet, Finset.sum_pair]
      · simp [tightCanonical]
        norm_num
      · intro hEq
        have := congrArg Fin.val hEq
        simp at this
    · have hm2 : 2 ≤ m := by omega
      have hmn : m ≤ n := by omega
      let x : Fin n := ⟨m, hkn⟩
      have hxNotMem : x ∉ prefixSet n m := by
        simp [prefixSet, x]
      have hInsert : prefixSet n (m + 1) = insert x (prefixSet n m) := by
        ext i
        simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, x]
        constructor
        · intro hi
          by_cases him : i.val = m
          · left; exact Fin.ext him
          · right; omega
        · rintro (rfl | hi)
          · simp
          · omega
      rw [hInsert, Finset.sum_insert hxNotMem, ih hm2 hmn]
      have hxVal : tightCanonical n x = (2 * (m : ℚ)) := by
        have hNotLt : ¬ x.val < 2 := by dsimp [x]; omega
        simp [tightCanonical, hNotLt, x]
      rw [hxVal]
      push_cast
      ring

theorem tightCanonical_feasible (n : ℕ) : Feasible n (tightCanonical n) := by
  rw [sorted_feasible_iff_prefixes (tightCanonical_monotone n)]
  intro k hk2 hkn
  rw [tightCanonical_prefix_sum hk2 hkn]

/-- Every non-prefix nontrivial subset has a strictly positive slack on
`tightCanonical n`. -/
theorem tightCanonical_strict_of_ne_prefix {n : ℕ} {S : Finset (Fin n)}
    (hS : 2 ≤ S.card) (hNe : S ≠ prefixSet n S.card) :
    ((S.card : ℚ) * ((S.card : ℚ) - 1)) < ∑ i ∈ S, tightCanonical n i := by
  set k := S.card
  have hkn : k ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  let e : Fin k ↪o Fin n := S.orderEmbOfFin rfl
  let ι : Fin k ↪ Fin n :=
    ⟨fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩,
     fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  have hPrefSum : ∑ i ∈ prefixSet n k, tightCanonical n i =
      ∑ j : Fin k, tightCanonical n (ι j) := by
    rw [prefixSet_eq_map hkn, Finset.sum_map]
  have hSSum : ∑ i ∈ S, tightCanonical n i = ∑ j : Fin k, tightCanonical n (e j) := by
    have hMap : (Finset.univ : Finset (Fin k)).map e.toEmbedding = S := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨j, rfl⟩
        exact Finset.orderEmbOfFin_mem S rfl j
      · intro hi
        have hi' : i ∈ (S : Set (Fin n)) := hi
        rw [← Finset.range_orderEmbOfFin S rfl] at hi'
        exact hi'
    conv_lhs => rw [← hMap]
    rw [Finset.sum_map]
    rfl
  have hNotSub : ¬ (S ⊆ prefixSet n k) := by
    intro hSub
    apply hNe
    exact Finset.eq_of_subset_of_card_le hSub (by rw [card_prefixSet hkn])
  rw [Finset.not_subset] at hNotSub
  obtain ⟨x, hxS, hxNotPref⟩ := hNotSub
  have hxGe : k ≤ x.val := by
    simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hxNotPref
    exact hxNotPref
  have hxRange : x ∈ Set.range e := by
    rw [Finset.range_orderEmbOfFin S rfl]
    exact hxS
  obtain ⟨j₀, hj₀⟩ := hxRange
  rw [← tightCanonical_prefix_sum hS hkn, hPrefSum, hSSum]
  refine Finset.sum_lt_sum ?_ ?_
  · intro j _
    exact tightCanonical_monotone n (strictMono_fin_le e e.strictMono j)
  · refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
    apply tightCanonical_strict_step
    · rw [hj₀]
      exact lt_of_lt_of_le j₀.isLt hxGe
    · rw [hj₀]
      omega

/-- Permuted strictly positive tight profile associated with an order chain `C`. -/
def tightProfile {n : ℕ} {hn : 2 ≤ n} (C : OrderChain n hn) : Fin n → ℚ :=
  tightCanonical n ∘ C.1.symm

theorem tightProfile_ge_one {n : ℕ} {hn : 2 ≤ n} (C : OrderChain n hn) (i : Fin n) :
    1 ≤ tightProfile C i :=
  tightCanonical_ge_one n (C.1.symm i)

theorem tightProfile_pos {n : ℕ} {hn : 2 ≤ n} (C : OrderChain n hn) (i : Fin n) :
    0 < tightProfile C i :=
  tightCanonical_pos n (C.1.symm i)

theorem tightProfile_feasible {n : ℕ} {hn : 2 ≤ n} (C : OrderChain n hn) :
    Feasible n (tightProfile C) :=
  (feasible_comp_perm (tightCanonical n) C.1.symm).mpr (tightCanonical_feasible n)

theorem tightProfile_prefix_sum {n : ℕ} {hn : 2 ≤ n} (C : OrderChain n hn)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ C.chainPrefix k, tightProfile C i = (k : ℚ) * ((k : ℚ) - 1) := by
  simp only [OrderChain.chainPrefix, tightProfile, Finset.sum_map, Equiv.coe_toEmbedding,
    Function.comp_apply, Equiv.symm_apply_apply]
  exact tightCanonical_prefix_sum hk2 hkn

theorem tightProfile_strict_of_ne_prefix {n : ℕ} {hn : 2 ≤ n} (C : OrderChain n hn)
    {S : Finset (Fin n)} (hS : 2 ≤ S.card) (hNe : S ≠ C.chainPrefix S.card) :
    ((S.card : ℚ) * ((S.card : ℚ) - 1)) < ∑ i ∈ S, tightProfile C i := by
  let T : Finset (Fin n) := S.map C.1.symm.toEmbedding
  have hTCard : T.card = S.card := Finset.card_map _
  have hTNe : T ≠ prefixSet n T.card := by
    intro hEq
    apply hNe
    rw [hTCard] at hEq
    ext x
    constructor
    · intro hx
      have hMemT : C.1.symm x ∈ T := Finset.mem_map.mpr ⟨x, hx, rfl⟩
      rw [hEq] at hMemT
      exact Finset.mem_map.mpr ⟨C.1.symm x, hMemT, C.1.apply_symm_apply x⟩
    · intro hx
      rw [OrderChain.chainPrefix, Finset.mem_map] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [← hEq, Finset.mem_map] at hj
      obtain ⟨y, hyS, hyEq⟩ := hj
      have hxy : y = C.1 j := by
        have := congrArg C.1 hyEq
        simpa using this
      exact hxy ▸ hyS
  have hSum : ∑ i ∈ S, tightProfile C i = ∑ j ∈ T, tightCanonical n j := by
    simp [T, tightProfile, Finset.sum_map]
  rw [hSum, ← hTCard]
  exact tightCanonical_strict_of_ne_prefix (by omega) hTNe

theorem tightProfile_chainOfPerm {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    tightProfile (chainOfPerm hn π) = tightCanonical n ∘ π.symm := by
  by_cases h : π ⟨0, by omega⟩ < π ⟨1, by omega⟩
  · simp [tightProfile, chainOfPerm, h]
  · ext i
    simp only [tightProfile, chainOfPerm, h, ↓reduceDIte, Function.comp_apply,
      Equiv.Perm.mul_def, Equiv.symm_trans_apply, swap01_symm]
    exact tightCanonical_swap01 hn (π.symm i)

/-- Distinct order chains yield distinct tight positive profiles. -/
theorem tightProfile_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (tightProfile (hn := hn)) := by
  intro C₁ C₂ hEq
  by_contra hNe
  have hDiffPref : ∃ k, 2 ≤ k ∧ k ≤ n ∧ C₁.chainPrefix k ≠ C₂.chainPrefix k := by
    by_contra hAll
    push Not at hAll
    exact hNe (OrderChain.ext_chainPrefix hAll)
  obtain ⟨k, hk2, hkn, hPrefNe⟩ := hDiffPref
  let P := C₁.chainPrefix k
  have hPCard : P.card = k := C₁.card_chainPrefix hkn
  have hSum1 : ∑ i ∈ P, tightProfile C₁ i = (k : ℚ) * ((k : ℚ) - 1) :=
    tightProfile_prefix_sum C₁ hk2 hkn
  have hSum2 : (k : ℚ) * ((k : ℚ) - 1) < ∑ i ∈ P, tightProfile C₂ i := by
    have hNe2 : P ≠ C₂.chainPrefix P.card := by rwa [hPCard]
    simpa [hPCard] using tightProfile_strict_of_ne_prefix C₂ (by omega) hNe2
  rw [hEq] at hSum1
  linarith

/-- Exact chain recovery: two permutations of `tightCanonical n` coincide iff
they induce the exact same canonical `OrderChain n hn` (yielding `n! / 2`
pairwise distinct strictly positive tight profiles). -/
theorem tightProfile_eq_iff_chainOfPerm_eq {n : ℕ} (hn : 2 ≤ n)
    (π₁ π₂ : Equiv.Perm (Fin n)) :
    tightCanonical n ∘ π₁.symm = tightCanonical n ∘ π₂.symm ↔
      chainOfPerm hn π₁ = chainOfPerm hn π₂ := by
  rw [← tightProfile_chainOfPerm hn π₁, ← tightProfile_chainOfPerm hn π₂]
  exact (tightProfile_injective hn).eq_iff

/-- Affine ray extending past `b₁` in the direction `b₁ - b₂`:
`rayPoint b₁ b₂ ε i = b₁ i + ε * (b₁ i - b₂ i)`. -/
def rayPoint {n : ℕ} (b₁ b₂ : Fin n → ℚ) (ε : ℚ) : Fin n → ℚ :=
  fun i => b₁ i + ε * (b₁ i - b₂ i)

/-- Every ray point past `tightProfile C₁` away from any distinct
`tightProfile C₂` (`ε > 0`) violates a tight prefix inequality of `C₁` and is
therefore infeasible. -/
theorem tightProfile_ray_infeasible {n : ℕ} {hn : 2 ≤ n} {C₁ C₂ : OrderChain n hn}
    (hNe : C₁ ≠ C₂) {ε : ℚ} (hε : 0 < ε) :
    ¬ Feasible n (rayPoint (tightProfile C₁) (tightProfile C₂) ε) := by
  have hDiffPref : ∃ k, 2 ≤ k ∧ k ≤ n ∧ C₁.chainPrefix k ≠ C₂.chainPrefix k := by
    by_contra hAll
    push Not at hAll
    exact hNe (OrderChain.ext_chainPrefix hAll)
  obtain ⟨k, hk2, hkn, hPrefNe⟩ := hDiffPref
  let P := C₁.chainPrefix k
  have hPCard : P.card = k := C₁.card_chainPrefix hkn
  have hSum1 : ∑ i ∈ P, tightProfile C₁ i = (k : ℚ) * ((k : ℚ) - 1) :=
    tightProfile_prefix_sum C₁ hk2 hkn
  have hSum2 : (k : ℚ) * ((k : ℚ) - 1) < ∑ i ∈ P, tightProfile C₂ i := by
    have hNe2 : P ≠ C₂.chainPrefix P.card := by rwa [hPCard]
    simpa [hPCard] using tightProfile_strict_of_ne_prefix C₂ (by omega) hNe2
  intro hFeas
  have hSub := hFeas P (by omega)
  simp only [SubsetFeasible, hPCard, rayPoint] at hSub
  have hRaySum :
      ∑ i ∈ P, (tightProfile C₁ i + ε * (tightProfile C₁ i - tightProfile C₂ i)) =
        (∑ i ∈ P, tightProfile C₁ i) +
        ε * ((∑ i ∈ P, tightProfile C₁ i) - (∑ i ∈ P, tightProfile C₂ i)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hRaySum, hSum1] at hSub
  nlinarith

/-- For any profile `b₁` with all coordinates `≥ 1`, the ray `rayPoint b₁ b₂ ε`
remains strictly positive for all sufficiently small `ε > 0`. -/
theorem exists_rayPoint_pos_of_ge_one {n : ℕ} (b₁ b₂ : Fin n → ℚ)
    (hGe1 : ∀ i, 1 ≤ b₁ i) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ ε : ℚ, 0 < ε → ε < δ → ∀ i : Fin n, 0 < rayPoint b₁ b₂ ε i := by
  let M : ℚ := 1 + ∑ j : Fin n, |b₁ j - b₂ j|
  have hSumNonneg : 0 ≤ ∑ j : Fin n, |b₁ j - b₂ j| :=
    Finset.sum_nonneg fun j _ => abs_nonneg _
  have hMPos : 0 < M := by dsimp [M]; linarith
  refine ⟨1 / M, div_pos (by norm_num) hMPos, ?_⟩
  intro ε hεPos hεLt i
  have hAbsLe : |b₁ i - b₂ i| ≤ ∑ j : Fin n, |b₁ j - b₂ j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (b₁ j - b₂ j)) (Finset.mem_univ i)
  have hAbsLtM : |b₁ i - b₂ i| < M := by dsimp [M]; linarith
  have hEpsM : ε * M < 1 := by
    rwa [lt_div_iff₀ hMPos] at hεLt
  have hEpsAbs : ε * |b₁ i - b₂ i| < 1 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hAbsLtM hεPos) (le_of_lt hEpsM)
  have hNegAbs : -|b₁ i - b₂ i| ≤ b₁ i - b₂ i := neg_abs_le _
  have h1 : 1 ≤ b₁ i := hGe1 i
  unfold rayPoint
  nlinarith

/-- An affine functional `L(b) = const + ∑ i, coeffs i * b i` on `Fin n → ℚ`. -/
structure AffineForm (n : ℕ) where
  const : ℚ
  coeffs : Fin n → ℚ

/-- Evaluation of an affine functional on a budget profile `b`. -/
def AffineForm.eval {n : ℕ} (L : AffineForm n) (b : Fin n → ℚ) : ℚ :=
  L.const + ∑ i : Fin n, L.coeffs i * b i

theorem AffineForm.eval_rayPoint {n : ℕ} (L : AffineForm n) (b₁ b₂ : Fin n → ℚ) (ε : ℚ) :
    L.eval (rayPoint b₁ b₂ ε) = L.eval b₁ + ε * (L.eval b₁ - L.eval b₂) := by
  unfold AffineForm.eval rayPoint
  have hSum :
      ∑ i : Fin n, L.coeffs i * (b₁ i + ε * (b₁ i - b₂ i)) =
        (∑ i : Fin n, L.coeffs i * b₁ i) +
        ε * ((∑ i : Fin n, L.coeffs i * b₁ i) - (∑ i : Fin n, L.coeffs i * b₂ i)) := by
    have hPoint : ∀ i : Fin n,
        L.coeffs i * (b₁ i + ε * (b₁ i - b₂ i)) =
          L.coeffs i * b₁ i + ε * (L.coeffs i * b₁ i - L.coeffs i * b₂ i) := by
      intro i; ring
    simp_rw [hPoint]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hSum]
  ring

/-- 3-way affine sign decision tree: each internal node evaluates an arbitrary
rational affine functional `L` and branches on `L(b) < 0`, `L(b) = 0`, or
`L(b) > 0`. -/
inductive AffineSignTree (n : ℕ) where
  | leaf (result : Bool) : AffineSignTree n
  | branch (form : AffineForm n)
      (ltTree eqTree gtTree : AffineSignTree n) : AffineSignTree n

namespace AffineSignTree

/-- Worst-case depth of a 3-way affine sign decision tree. -/
def depth {n : ℕ} : AffineSignTree n → ℕ
  | .leaf _ => 0
  | .branch _ l e g => 1 + max l.depth (max e.depth g.depth)

/-- Total number of leaves in a 3-way affine sign decision tree. -/
def leafCount {n : ℕ} : AffineSignTree n → ℕ
  | .leaf _ => 1
  | .branch _ l e g => l.leafCount + e.leafCount + g.leafCount

theorem leafCount_pos {n : ℕ} (t : AffineSignTree n) : 0 < t.leafCount := by
  induction t with
  | leaf _ => exact Nat.zero_lt_one
  | branch _ l e g ihl _ _ =>
    simp only [leafCount]
    omega

theorem leafCount_le_three_pow_depth {n : ℕ} (t : AffineSignTree n) :
    t.leafCount ≤ 3 ^ t.depth := by
  induction t with
  | leaf _ => simp [leafCount, depth]
  | branch _ l e g ihl ihe ihg =>
    simp only [leafCount, depth]
    set d := max l.depth (max e.depth g.depth)
    have hld : l.depth ≤ d := le_max_left _ _
    have hed : e.depth ≤ d := le_trans (le_max_left _ _) (le_max_right _ _)
    have hgd : g.depth ≤ d := le_trans (le_max_right _ _) (le_max_right _ _)
    have h1 : l.leafCount ≤ 3 ^ d := le_trans ihl (Nat.pow_le_pow_right (by decide) hld)
    have h2 : e.leafCount ≤ 3 ^ d := le_trans ihe (Nat.pow_le_pow_right (by decide) hed)
    have h3 : g.leafCount ≤ 3 ^ d := le_trans ihg (Nat.pow_le_pow_right (by decide) hgd)
    rw [Nat.add_comm 1 d, Nat.pow_succ]
    omega

/-- Evaluation of a 3-way affine sign decision tree on profile `b`. -/
def eval {n : ℕ} (b : Fin n → ℚ) : AffineSignTree n → Bool
  | .leaf r => r
  | .branch L l e g =>
      if L.eval b < 0 then l.eval b
      else if L.eval b = 0 then e.eval b
      else g.eval b

/-- Index of the unique leaf reached by profile `b` in `Fin t.leafCount`. -/
def leafIndex {n : ℕ} (b : Fin n → ℚ) : (t : AffineSignTree n) → Fin t.leafCount
  | .leaf _ => ⟨0, Nat.zero_lt_one⟩
  | .branch L l e g =>
      if L.eval b < 0 then
        ⟨(l.leafIndex b).val, by simp only [leafCount]; omega⟩
      else if L.eval b = 0 then
        ⟨l.leafCount + (e.leafIndex b).val, by simp only [leafCount]; omega⟩
      else
        ⟨l.leafCount + e.leafCount + (g.leafIndex b).val, by simp only [leafCount]; omega⟩

theorem leafIndex_branch_lt {n : ℕ} (L : AffineForm n) (l e g : AffineSignTree n)
    (b : Fin n → ℚ) (h : L.eval b < 0) :
    ((AffineSignTree.branch L l e g).leafIndex b).val = (l.leafIndex b).val := by
  simp [leafIndex, h]

theorem leafIndex_branch_eq {n : ℕ} (L : AffineForm n) (l e g : AffineSignTree n)
    (b : Fin n → ℚ) (h : L.eval b = 0) :
    ((AffineSignTree.branch L l e g).leafIndex b).val = l.leafCount + (e.leafIndex b).val := by
  simp [leafIndex, h]

theorem leafIndex_branch_gt {n : ℕ} (L : AffineForm n) (l e g : AffineSignTree n)
    (b : Fin n → ℚ) (h : 0 < L.eval b) :
    ((AffineSignTree.branch L l e g).leafIndex b).val =
      l.leafCount + e.leafCount + (g.leafIndex b).val := by
  have hNlt : ¬ L.eval b < 0 := not_lt.mpr (le_of_lt h)
  have hNeq : L.eval b ≠ 0 := ne_of_gt h
  simp [leafIndex, hNlt, hNeq]

/-- A 3-way affine sign tree decides `Feasible n` on all strictly positive
rational profiles. -/
def DecidesFeasibleOnPos {n : ℕ} (t : AffineSignTree n) : Prop :=
  ∀ b : Fin n → ℚ, (∀ i : Fin n, 0 < b i) → (t.eval b = true ↔ Feasible n b)

/-- Convexity of affine sign-tree leaves along rays: if `b₁` and `b₂` reach the
same leaf of `t`, then for all sufficiently small `ε > 0`, `rayPoint b₁ b₂ ε`
reaches the exact same leaf and obtains the exact same output as `b₁`. -/
theorem exists_ray_same_eval {n : ℕ} (t : AffineSignTree n) (b₁ b₂ : Fin n → ℚ)
    (hSame : t.leafIndex b₁ = t.leafIndex b₂) :
    ∃ δ : ℚ, 0 < δ ∧
      ∀ ε : ℚ, 0 < ε → ε < δ →
        t.leafIndex (rayPoint b₁ b₂ ε) = t.leafIndex b₁ ∧
        t.eval (rayPoint b₁ b₂ ε) = t.eval b₁ := by
  induction t with
  | leaf r =>
    exact ⟨1, by norm_num, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | branch L l e g ihl ihe ihg =>
    have hValEq : ((AffineSignTree.branch L l e g).leafIndex b₁).val =
        ((AffineSignTree.branch L l e g).leafIndex b₂).val :=
      congrArg Fin.val hSame
    rcases lt_trichotomy (L.eval b₁) 0 with h1lt | h1eq | h1gt
    · have h2lt : L.eval b₂ < 0 := by
        rcases lt_trichotomy (L.eval b₂) 0 with h2lt | h2eq | h2gt
        · exact h2lt
        · rw [leafIndex_branch_lt L l e g b₁ h1lt, leafIndex_branch_eq L l e g b₂ h2eq] at hValEq
          have := (l.leafIndex b₁).isLt
          omega
        · rw [leafIndex_branch_lt L l e g b₁ h1lt, leafIndex_branch_gt L l e g b₂ h2gt] at hValEq
          have := (l.leafIndex b₁).isLt
          omega
      have hSubSame : l.leafIndex b₁ = l.leafIndex b₂ := by
        apply Fin.ext
        rwa [leafIndex_branch_lt L l e g b₁ h1lt, leafIndex_branch_lt L l e g b₂ h2lt] at hValEq
      obtain ⟨δ₁, hδ₁, hRec⟩ := ihl hSubSame
      have hStep : ∃ δ₀ : ℚ, 0 < δ₀ ∧
          ∀ ε : ℚ, 0 < ε → ε < δ₀ → L.eval (rayPoint b₁ b₂ ε) < 0 := by
        by_cases hd : L.eval b₁ - L.eval b₂ ≤ 0
        · refine ⟨1, by norm_num, fun ε hε _ => ?_⟩
          rw [L.eval_rayPoint]
          nlinarith
        · have hdPos : 0 < L.eval b₁ - L.eval b₂ := not_le.mp hd
          refine ⟨(-L.eval b₁) / (L.eval b₁ - L.eval b₂),
            div_pos (by linarith) hdPos, fun ε _ hεLt => ?_⟩
          rw [L.eval_rayPoint]
          have hMul : ε * (L.eval b₁ - L.eval b₂) < -L.eval b₁ :=
            (lt_div_iff₀ hdPos).mp hεLt
          linarith
      obtain ⟨δ₀, hδ₀, hSign⟩ := hStep
      refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun ε hεPos hεLt => ?_⟩
      have hRayLt : L.eval (rayPoint b₁ b₂ ε) < 0 :=
        hSign ε hεPos (lt_of_lt_of_le hεLt (min_le_left _ _))
      obtain ⟨hIdx, hEv⟩ := hRec ε hεPos (lt_of_lt_of_le hεLt (min_le_right _ _))
      constructor
      · apply Fin.ext
        rw [leafIndex_branch_lt L l e g _ hRayLt, leafIndex_branch_lt L l e g _ h1lt]
        exact congrArg Fin.val hIdx
      · simp only [eval, hRayLt, h1lt, ↓reduceIte, hEv]
    · have h2eq : L.eval b₂ = 0 := by
        rcases lt_trichotomy (L.eval b₂) 0 with h2lt | h2eq | h2gt
        · rw [leafIndex_branch_eq L l e g b₁ h1eq, leafIndex_branch_lt L l e g b₂ h2lt] at hValEq
          have := (l.leafIndex b₂).isLt
          omega
        · exact h2eq
        · rw [leafIndex_branch_eq L l e g b₁ h1eq, leafIndex_branch_gt L l e g b₂ h2gt] at hValEq
          have := (e.leafIndex b₁).isLt
          omega
      have hSubSame : e.leafIndex b₁ = e.leafIndex b₂ := by
        apply Fin.ext
        rw [leafIndex_branch_eq L l e g b₁ h1eq, leafIndex_branch_eq L l e g b₂ h2eq] at hValEq
        omega
      obtain ⟨δ₁, hδ₁, hRec⟩ := ihe hSubSame
      refine ⟨δ₁, hδ₁, fun ε hεPos hεLt => ?_⟩
      have hRayEq : L.eval (rayPoint b₁ b₂ ε) = 0 := by
        rw [L.eval_rayPoint, h1eq, h2eq]
        ring
      obtain ⟨hIdx, hEv⟩ := hRec ε hεPos hεLt
      constructor
      · apply Fin.ext
        rw [leafIndex_branch_eq L l e g _ hRayEq, leafIndex_branch_eq L l e g _ h1eq]
        exact congrArg (l.leafCount + ·) (congrArg Fin.val hIdx)
      · simp only [eval, hRayEq, h1eq, lt_irrefl, ↓reduceIte, hEv]
    · have h2gt : 0 < L.eval b₂ := by
        rcases lt_trichotomy (L.eval b₂) 0 with h2lt | h2eq | h2gt
        · rw [leafIndex_branch_gt L l e g b₁ h1gt, leafIndex_branch_lt L l e g b₂ h2lt] at hValEq
          have := (l.leafIndex b₂).isLt
          omega
        · rw [leafIndex_branch_gt L l e g b₁ h1gt, leafIndex_branch_eq L l e g b₂ h2eq] at hValEq
          have := (e.leafIndex b₂).isLt
          omega
        · exact h2gt
      have hSubSame : g.leafIndex b₁ = g.leafIndex b₂ := by
        apply Fin.ext
        rw [leafIndex_branch_gt L l e g b₁ h1gt, leafIndex_branch_gt L l e g b₂ h2gt] at hValEq
        omega
      obtain ⟨δ₁, hδ₁, hRec⟩ := ihg hSubSame
      have hStep : ∃ δ₀ : ℚ, 0 < δ₀ ∧
          ∀ ε : ℚ, 0 < ε → ε < δ₀ → 0 < L.eval (rayPoint b₁ b₂ ε) := by
        by_cases hd : 0 ≤ L.eval b₁ - L.eval b₂
        · refine ⟨1, by norm_num, fun ε hε _ => ?_⟩
          rw [L.eval_rayPoint]
          nlinarith
        · have hdNeg : 0 < -(L.eval b₁ - L.eval b₂) := by linarith
          refine ⟨L.eval b₁ / (-(L.eval b₁ - L.eval b₂)),
            div_pos h1gt hdNeg, fun ε _ hεLt => ?_⟩
          rw [L.eval_rayPoint]
          have hMul : ε * (-(L.eval b₁ - L.eval b₂)) < L.eval b₁ :=
            (lt_div_iff₀ hdNeg).mp hεLt
          linarith
      obtain ⟨δ₀, hδ₀, hSign⟩ := hStep
      refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun ε hεPos hεLt => ?_⟩
      have hRayGt : 0 < L.eval (rayPoint b₁ b₂ ε) :=
        hSign ε hεPos (lt_of_lt_of_le hεLt (min_le_left _ _))
      have h1nlt : ¬ L.eval b₁ < 0 := not_lt.mpr (le_of_lt h1gt)
      have h1neq : L.eval b₁ ≠ 0 := ne_of_gt h1gt
      have hRayNlt : ¬ L.eval (rayPoint b₁ b₂ ε) < 0 := not_lt.mpr (le_of_lt hRayGt)
      have hRayNeq : L.eval (rayPoint b₁ b₂ ε) ≠ 0 := ne_of_gt hRayGt
      obtain ⟨hIdx, hEv⟩ := hRec ε hεPos (lt_of_lt_of_le hεLt (min_le_right _ _))
      constructor
      · apply Fin.ext
        rw [leafIndex_branch_gt L l e g _ hRayGt, leafIndex_branch_gt L l e g _ h1gt]
        exact congrArg (l.leafCount + e.leafCount + ·) (congrArg Fin.val hIdx)
      · simp only [eval, hRayNlt, hRayNeq, h1nlt, h1neq, ↓reduceIte, hEv]

/-- Any 3-way affine sign tree deciding `Feasible n` on strictly positive inputs
must map the `n! / 2` canonical tight profiles to pairwise distinct leaves. -/
theorem leafIndex_tightProfile_injective {n : ℕ} {hn : 2 ≤ n}
    (t : AffineSignTree n) (hDec : t.DecidesFeasibleOnPos) :
    Function.Injective (fun C : OrderChain n hn => t.leafIndex (tightProfile C)) := by
  intro C₁ C₂ hSame
  by_contra hNe
  obtain ⟨δTree, hδTree, hRayEval⟩ :=
    t.exists_ray_same_eval (tightProfile C₁) (tightProfile C₂) hSame
  obtain ⟨δPos, hδPos, hRayPos⟩ :=
    exists_rayPoint_pos_of_ge_one (tightProfile C₁) (tightProfile C₂) (tightProfile_ge_one C₁)
  let ε : ℚ := min δTree δPos / 2
  have hεPos : 0 < ε := by
    dsimp [ε]
    have := lt_min hδTree hδPos
    linarith
  have hεTree : ε < δTree := by
    dsimp [ε]
    have hMinLe : min δTree δPos ≤ δTree := min_le_left _ _
    have hMinPos : 0 < min δTree δPos := lt_min hδTree hδPos
    linarith
  have hεPosLt : ε < δPos := by
    dsimp [ε]
    have hMinLe : min δTree δPos ≤ δPos := min_le_right _ _
    have hMinPos : 0 < min δTree δPos := lt_min hδTree hδPos
    linarith
  have hEvalC1 : t.eval (tightProfile C₁) = true :=
    (hDec (tightProfile C₁) (tightProfile_pos C₁)).mpr (tightProfile_feasible C₁)
  have hEvalRay : t.eval (rayPoint (tightProfile C₁) (tightProfile C₂) ε) = true :=
    (hRayEval ε hεPos hεTree).2.trans hEvalC1
  have hPosRay : ∀ i : Fin n, 0 < rayPoint (tightProfile C₁) (tightProfile C₂) ε i :=
    hRayPos ε hεPos hεPosLt
  have hFeasRay : Feasible n (rayPoint (tightProfile C₁) (tightProfile C₂) ε) :=
    (hDec _ hPosRay).mp hEvalRay
  exact tightProfile_ray_infeasible hNe hεPos hFeasRay

end AffineSignTree

/-- Exact 3-way affine sign decision-tree depth lower bound: even restricted to
strictly positive rational inputs, every 3-way affine sign tree deciding
`Feasible n` (`n ≥ 2`) has at least `n! / 2` leaves and therefore obeys
`n! / 2 ≤ 3 ^ t.depth`. -/
theorem affine_sign_tree_depth_bound {n : ℕ} (hn : 2 ≤ n)
    (t : AffineSignTree n) (hDec : t.DecidesFeasibleOnPos) :
    n.factorial / 2 ≤ 3 ^ t.depth := by
  calc
    n.factorial / 2 = Fintype.card (OrderChain n hn) := (card_orderChain hn).symm
    _ ≤ Fintype.card (Fin t.leafCount) :=
      Fintype.card_le_of_injective _ (t.leafIndex_tightProfile_injective (hn := hn) hDec)
    _ = t.leafCount := Fintype.card_fin t.leafCount
    _ ≤ 3 ^ t.depth := t.leafCount_le_three_pow_depth

end AffineSignTrees

/-! ## Section 4: Continuation hint-cache bridge and concrete controls -/

section ContinuationHintCacheAndControls

/-! ### Bridge to continuation hint caches (`WitnessRigidityContinuation`) -/

/-- A region-labeled continuation verification cache storing `m` hint entries
and at most `k` subset-budget checks per entry to gate admission of an
`EditableContinuation.Cut` whose packet carries an `n`-request rational budget
profile. -/
structure ContinuationHintCache (n : ℕ) (hn : 2 ≤ n) (m k : ℕ) where
  menuTable : LabeledMenu n hn m k

/-- Admission gate evaluated from a `ContinuationHintCache` using the weak order
of the incoming budget profile `b`. -/
def ContinuationHintCache.admitFromCache {n : ℕ} {hn : 2 ≤ n} {m k : ℕ}
    (cache : ContinuationHintCache n hn m k) :
    Unit → (Fin n → ℚ) → Unit → Bool :=
  fun _ b _ =>
    let C := chainOfPerm hn (Tuple.sort b)
    decide (∀ S ∈ cache.menuTable.menu (cache.menuTable.label C), SubsetFeasible S b)

theorem ContinuationHintCache.admitFromCache_iff_feasible {n : ℕ} {hn : 2 ≤ n} {m k : ℕ}
    (cache : ContinuationHintCache n hn m k) (b : Fin n → ℚ) :
    cache.admitFromCache () b () = true ↔ Feasible n b := by
  simp only [admitFromCache, decide_eq_true_eq]
  exact (cache.menuTable.decides (chainOfPerm hn (Tuple.sort b)) b
    (respectsChain_sort hn b)).symm

/-- Direct bridge to `WitnessRigidityContinuation.cutAdmits`: the cache gate
admits an `EditableContinuation.Cut` iff its current budget packet is feasible. -/
theorem ContinuationHintCache.cutAdmits_iff_feasible {Event : Type}
    {n : ℕ} {hn : 2 ≤ n} {m k : ℕ}
    (cache : ContinuationHintCache n hn m k)
    (s : Cut (Fin n → ℚ) Unit Unit Event) :
    cutAdmits cache.admitFromCache () s ↔ Feasible n s.current.packet :=
  cache.admitFromCache_iff_feasible s.current.packet

/-- When the current budget packet is feasible, replacing at cut `s` under
`cache.admitFromCache` executes the exact edited suffix (`EditableContinuation.edit_suffix`). -/
theorem ContinuationHintCache.admitFromCache_edit_suffix {Event : Type}
    {n : ℕ} {hn : 2 ≤ n} {m k : ℕ}
    (cache : ContinuationHintCache n hn m k)
    (s : Cut (Fin n → ℚ) Unit Unit Event)
    (step : EditableContinuation.Step Unit (Fin n → ℚ) Unit Event)
    (hFeas : Feasible n s.current.packet) :
    EditableContinuation.run
      (EditableContinuation.replace s cache.admitFromCache (EditableContinuation.view s).1 ())
      step =
      let (a, world₁) := step () s.current.packet s.world
      let (b, world₂) := EditableContinuation.drain step s.later world₁
      (s.accepted ++ a ++ b, world₂) :=
  EditableContinuation.edit_suffix s cache.admitFromCache ()
    ((cache.admitFromCache_iff_feasible s.current.packet).mpr hFeas) step

/-- Every sound `ContinuationHintCache` obeys the exact hint-labels vs
stored-checks lower bound `(n! / 2) * 2^(n - 1) ≤ m * 2^k`. -/
theorem continuationHintCache_tradeoff {n : ℕ} {hn : 2 ≤ n} {m k : ℕ}
    (cache : ContinuationHintCache n hn m k) :
    (n.factorial / 2) * 2 ^ (n - 1) ≤ m * 2 ^ k :=
  label_menu_tradeoff cache.menuTable

/-- Exact irredundancy of a region's `n - 1` prefix checks: dropping any check
from the canonical check pool for order chain `C` breaks feasibility detection
on a witness respecting `C`. -/
theorem region_prefix_checks_irredundant {n : ℕ} {hn : 2 ≤ n} (C : OrderChain n hn)
    {D : Finset (Finset (Fin n))}
    (hSSub : D ⊂ (Finset.range (n - 1)).image (fun j => C.chainPrefix (j + 2))) :
    ∃ b : Fin n → ℚ,
      RespectsChain C b ∧
      ¬ Feasible n b ∧
      (∀ S ∈ D, SubsetFeasible S b) := by
  obtain ⟨P, hPIn, hPNotD⟩ := Finset.exists_of_ssubset hSSub
  rw [Finset.mem_image] at hPIn
  obtain ⟨j, hj, rfl⟩ := hPIn
  have hjlt : j < n - 1 := Finset.mem_range.mp hj
  have hPCard : 2 ≤ (C.chainPrefix (j + 2)).card := by
    rw [C.card_chainPrefix (by omega)]
    omega
  refine ⟨uniqueFailureProfile (C.chainPrefix (j + 2)),
    uniqueFailureProfile_chainPrefix_respectsChain C (by omega) (by omega),
    fun hFeas => uniqueFailureProfile_fails_self hPCard (hFeas _ hPCard), ?_⟩
  intro S hSD
  have hNe : S ≠ C.chainPrefix (j + 2) := fun hEq => hPNotD (hEq ▸ hSD)
  exact uniqueFailureProfile_passes_ne hPCard hNe

/-- Observation-change survival view of a single region's prefix tests: on the
finite witness universe `Fin (n - 1)` representing the `n - 1` unique-failure
profiles of order chain `C`, each prefix check `j` corresponds to the singleton
detection test `{j}`. Any compression preserving a strict subset of those tests
fails survival for the omitted test (by `all_compressions_survive_iff_union`). -/
theorem region_observation_survival_requires_all_prefixes {n : ℕ} (j₀ : Fin (n - 1)) :
    let Old : Set (Finset (Fin (n - 1))) :=
      { A | ∃ j : Fin (n - 1), j ≠ j₀ ∧ A = {j} }
    ¬ (∀ S D : Finset (Fin (n - 1)), D ⊆ S →
        (∀ A ∈ Old, PreservesTest D S A) → PreservesTest D S ({j₀} : Finset (Fin (n - 1)))) := by
  intro Old hSurv
  rw [all_compressions_survive_iff_union] at hSurv
  obtain ⟨A, ⟨j, hjNe, rfl⟩, hj₀Mem, _⟩ := hSurv j₀ (Finset.mem_singleton_self j₀)
  exact hjNe (Finset.mem_singleton.mp hj₀Mem).symm

/-! ### Control 1: Randomized bound on `n = 4` with `α = 1/10`, `β = 1/5` -/

/-- Control 1: on `n = 4` (`2^4 - 4 - 1 = 11`) with `α = 1/10` and `β = 1/5`,
1. every randomized protocol meeting those error bounds evaluates at least
   `77 / 10` queries in expectation on `allPassProfile 4`;
2. an explicit three-way mixture attains exact `77 / 10` expected queries on
   `allPassProfile 4` and at most `77 / 10` on every profile;
3. no qualifying protocol can achieve `≤ 7` expected queries on `allPassProfile 4`. -/
theorem control1_randomized_n4 :
    (∀ μ : RandomizedQueryProtocol 4,
      μ.probReject (allPassProfile 4) ≤ 1 / 10 →
      (∀ S ∈ nontrivialSubsets 4, μ.probAccept (uniqueFailureProfile S) ≤ 1 / 5) →
      (77 / 10 : ℚ) ≤ μ.expectedQueries (allPassProfile 4)) ∧
    (∃ μ : RandomizedQueryProtocol 4,
      (∀ b : Fin 4 → ℚ, Feasible 4 b → μ.probReject b ≤ 1 / 10) ∧
      (∀ b : Fin 4 → ℚ, ¬ Feasible 4 b → μ.probAccept b ≤ 1 / 5) ∧
      (∀ b : Fin 4 → ℚ, μ.expectedQueries b ≤ (77 / 10 : ℚ)) ∧
      μ.expectedQueries (allPassProfile 4) = (77 / 10 : ℚ)) ∧
    (¬ ∃ μ : RandomizedQueryProtocol 4,
      μ.probReject (allPassProfile 4) ≤ 1 / 10 ∧
      (∀ S ∈ nontrivialSubsets 4, μ.probAccept (uniqueFailureProfile S) ≤ 1 / 5) ∧
      μ.expectedQueries (allPassProfile 4) ≤ 7) := by
  have hConst : (1 - (1 / 10 : ℚ) - (1 / 5 : ℚ)) * ((2 : ℚ) ^ 4 - ((4 : ℕ) : ℚ) - 1) =
      77 / 10 := by
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro μ hRej hAcc
    have hGe := randomized_passFail_expected_ge μ (1 / 10) (1 / 5) hRej hAcc
    rwa [hConst] at hGe
  · obtain ⟨μ, hRej, hAcc, hLe, hEq⟩ :=
      randomized_passFail_attainable 4 (1 / 10) (1 / 5) (by norm_num) (by norm_num) (by norm_num)
    rw [hConst] at hLe hEq
    exact ⟨μ, hRej, hAcc, hLe, hEq⟩
  · rintro ⟨μ, hRej, hAcc, hLe7⟩
    have hGe := randomized_passFail_expected_ge μ (1 / 10) (1 / 5) hRej hAcc
    rw [hConst] at hGe
    linarith

/-! ### Control 2: Label-vs-tests tradeoff on `n = 3` and `n = 4` -/

/-- Control 2: exact positive and negative label-vs-tests controls on `n = 3`
(`m * 2^k ≥ 12`, attained at `(3, 2)`, impossible at `(3, 1)` and `(2, 2)`) and
`n = 4` (`m * 2^k ≥ 96`, attained at `(12, 3)`, impossible at `(12, 2)` and
`(11, 3)`). -/
theorem control2_label_menu_n3_n4 :
    (∀ m k, LabeledMenu 3 (by decide) m k → 12 ≤ m * 2 ^ k) ∧
    Nonempty (LabeledMenu 3 (by decide) 3 2) ∧
    IsEmpty (LabeledMenu 3 (by decide) 3 1) ∧
    IsEmpty (LabeledMenu 3 (by decide) 2 2) ∧
    (∀ m k, LabeledMenu 4 (by decide) m k → 96 ≤ m * 2 ^ k) ∧
    Nonempty (LabeledMenu 4 (by decide) 12 3) ∧
    IsEmpty (LabeledMenu 4 (by decide) 12 2) ∧
    IsEmpty (LabeledMenu 4 (by decide) 11 3) := by
  have h3Val : (Nat.factorial 3 / 2) * 2 ^ (3 - 1) = 12 := by decide
  have h4Val : (Nat.factorial 4 / 2) * 2 ^ (4 - 1) = 96 := by decide
  have h3Fact : Nat.factorial 3 / 2 = 3 := by decide
  have h4Fact : Nat.factorial 4 / 2 = 12 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m k L
    have h := label_menu_tradeoff L
    rw [h3Val] at h
    exact h
  · exact ⟨Eq.ndrec (motive := fun m => LabeledMenu 3 (by decide) m 2)
      (canonicalLabeledMenu 3 (by decide)) h3Fact⟩
  · refine ⟨fun L => ?_⟩
    have h := label_menu_tradeoff L
    rw [h3Val] at h
    norm_num at h
  · refine ⟨fun L => ?_⟩
    have h := label_menu_tradeoff L
    rw [h3Val] at h
    norm_num at h
  · intro m k L
    have h := label_menu_tradeoff L
    rw [h4Val] at h
    exact h
  · exact ⟨Eq.ndrec (motive := fun m => LabeledMenu 4 (by decide) m 3)
      (canonicalLabeledMenu 4 (by decide)) h4Fact⟩
  · refine ⟨fun L => ?_⟩
    have h := label_menu_tradeoff L
    rw [h4Val] at h
    norm_num at h
  · refine ⟨fun L => ?_⟩
    have h := label_menu_tradeoff L
    rw [h4Val] at h
    norm_num at h

/-! ### Control 3: Affine 3-way sign tree bounds (`n = 4`, `n = 5`) and explicit tight ray break -/

/-- Canonical order chain on `Fin 4` obtained by swapping positions `1` and `2`,
giving tight profile `(1, 4, 1, 6)`. -/
def swap12Chain4 : OrderChain 4 (by decide) :=
  ⟨Equiv.swap (1 : Fin 4) (2 : Fin 4), by decide⟩

theorem control3_tight4_and_ray_break :
    tightCanonical 4 0 = 1 ∧
    tightCanonical 4 1 = 1 ∧
    tightCanonical 4 2 = 4 ∧
    tightCanonical 4 3 = 6 ∧
    (∀ i : Fin 4, 0 < tightCanonical 4 i) ∧
    Feasible 4 (tightCanonical 4) ∧
    ∑ i ∈ prefixSet 4 2, tightCanonical 4 i = 2 ∧
    ∑ i ∈ prefixSet 4 3, tightCanonical 4 i = 6 ∧
    ∑ i ∈ prefixSet 4 4, tightCanonical 4 i = 12 ∧
    tightProfile swap12Chain4 0 = 1 ∧
    tightProfile swap12Chain4 1 = 4 ∧
    tightProfile swap12Chain4 2 = 1 ∧
    tightProfile swap12Chain4 3 = 6 ∧
    tightCanonical 4 ≠ tightProfile swap12Chain4 ∧
    (∀ ε : ℚ, 0 < ε →
      ¬ SubsetFeasible ({0, 1} : Finset (Fin 4))
          (rayPoint (tightCanonical 4) (tightProfile swap12Chain4) ε)) ∧
    (∀ i : Fin 4,
      0 < rayPoint (tightCanonical 4) (tightProfile swap12Chain4) (1 / 10) i) ∧
    ¬ Feasible 4 (rayPoint (tightCanonical 4) (tightProfile swap12Chain4) (1 / 10)) := by
  have hSwap0 : tightProfile swap12Chain4 0 = 1 := by
    have h0 : (swap12Chain4.1.symm (0 : Fin 4)) = (0 : Fin 4) := by decide
    simp [tightProfile, h0, tightCanonical]
  have hSwap1 : tightProfile swap12Chain4 1 = 4 := by
    have h1 : (swap12Chain4.1.symm (1 : Fin 4)) = (2 : Fin 4) := by decide
    simp [tightProfile, h1, tightCanonical]
    norm_num
  have hSwap2 : tightProfile swap12Chain4 2 = 1 := by
    have h2 : (swap12Chain4.1.symm (2 : Fin 4)) = (1 : Fin 4) := by decide
    simp [tightProfile, h2, tightCanonical]
  have hSwap3 : tightProfile swap12Chain4 3 = 6 := by
    have h3 : (swap12Chain4.1.symm (3 : Fin 4)) = (3 : Fin 4) := by decide
    simp [tightProfile, h3, tightCanonical]
    norm_num
  have hRayFails01 : ∀ ε : ℚ, 0 < ε →
      ¬ SubsetFeasible ({0, 1} : Finset (Fin 4))
          (rayPoint (tightCanonical 4) (tightProfile swap12Chain4) ε) := by
    intro ε hε hSub
    simp only [SubsetFeasible] at hSub
    have hCard : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    have hSum : ∑ i ∈ ({0, 1} : Finset (Fin 4)),
        rayPoint (tightCanonical 4) (tightProfile swap12Chain4) ε i = 2 - 3 * ε := by
      rw [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
      simp only [rayPoint, tightCanonical, hSwap0, hSwap1]
      norm_num
      ring
    rw [hCard, hSum] at hSub
    norm_num at hSub
    linarith
  refine ⟨by simp [tightCanonical], by simp [tightCanonical],
    by simp [tightCanonical]; norm_num, by simp [tightCanonical]; norm_num,
    tightCanonical_pos 4, tightCanonical_feasible 4,
    by rw [tightCanonical_prefix_sum (n := 4) (k := 2) (by decide) (by decide)]; norm_num,
    by rw [tightCanonical_prefix_sum (n := 4) (k := 3) (by decide) (by decide)]; norm_num,
    by rw [tightCanonical_prefix_sum (n := 4) (k := 4) (by decide) (by decide)]; norm_num,
    hSwap0, hSwap1, hSwap2, hSwap3, ?_, hRayFails01, ?_, ?_⟩
  · intro hEq
    have h1 := congrFun hEq 1
    rw [hSwap1] at h1
    simp [tightCanonical] at h1
  · intro i
    fin_cases i
    · change 0 < rayPoint (tightCanonical 4) (tightProfile swap12Chain4) (1 / 10) 0
      rw [rayPoint, hSwap0]; simp [tightCanonical]
    · change 0 < rayPoint (tightCanonical 4) (tightProfile swap12Chain4) (1 / 10) 1
      rw [rayPoint, hSwap1]; simp [tightCanonical]; norm_num
    · change 0 < rayPoint (tightCanonical 4) (tightProfile swap12Chain4) (1 / 10) 2
      rw [rayPoint, hSwap2]; simp [tightCanonical]; norm_num
    · change 0 < rayPoint (tightCanonical 4) (tightProfile swap12Chain4) (1 / 10) 3
      rw [rayPoint, hSwap3]; simp [tightCanonical]; norm_num
  · intro hFeas
    exact hRayFails01 (1 / 10) (by norm_num) (hFeas {0, 1} (by decide))

/-- Control 3 depth bounds: on `n = 4`, `12 ≤ 3^d` forces `d ≥ 3` (`d ≤ 2`
impossible); on `n = 5`, `60 ≤ 3^d` forces `d ≥ 4` (`d ≤ 3` impossible). -/
theorem control3_affine_sign_tree_n4_n5 :
    (∀ t : AffineSignTree 4, t.DecidesFeasibleOnPos → 12 ≤ 3 ^ t.depth ∧ 3 ≤ t.depth) ∧
    (¬ ∃ t : AffineSignTree 4, t.DecidesFeasibleOnPos ∧ t.depth ≤ 2) ∧
    (∀ t : AffineSignTree 5, t.DecidesFeasibleOnPos → 60 ≤ 3 ^ t.depth ∧ 4 ≤ t.depth) ∧
    (¬ ∃ t : AffineSignTree 5, t.DecidesFeasibleOnPos ∧ t.depth ≤ 3) := by
  have h4Fact : Nat.factorial 4 / 2 = 12 := by decide
  have h5Fact : Nat.factorial 5 / 2 = 60 := by decide
  have h4Ge3 : ∀ d : ℕ, 12 ≤ 3 ^ d → 3 ≤ d := by
    intro d hd
    by_contra hlt
    have hle : d ≤ 2 := by omega
    have hPow : 3 ^ d ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide) hle
    norm_num at hPow
    omega
  have h5Ge4 : ∀ d : ℕ, 60 ≤ 3 ^ d → 4 ≤ d := by
    intro d hd
    by_contra hlt
    have hle : d ≤ 3 := by omega
    have hPow : 3 ^ d ≤ 3 ^ 3 := Nat.pow_le_pow_right (by decide) hle
    norm_num at hPow
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t hDec
    have hPow : 12 ≤ 3 ^ t.depth := by
      simpa [h4Fact] using affine_sign_tree_depth_bound (n := 4) (by decide) t hDec
    exact ⟨hPow, h4Ge3 t.depth hPow⟩
  · rintro ⟨t, hDec, hLe⟩
    have hPow : 12 ≤ 3 ^ t.depth := by
      simpa [h4Fact] using affine_sign_tree_depth_bound (n := 4) (by decide) t hDec
    have := h4Ge3 t.depth hPow
    omega
  · intro t hDec
    have hPow : 60 ≤ 3 ^ t.depth := by
      simpa [h5Fact] using affine_sign_tree_depth_bound (n := 5) (by decide) t hDec
    exact ⟨hPow, h5Ge4 t.depth hPow⟩
  · rintro ⟨t, hDec, hLe⟩
    have hPow : 60 ≤ 3 ^ t.depth := by
      simpa [h5Fact] using affine_sign_tree_depth_bound (n := 5) (by decide) t hDec
    have := h5Ge4 t.depth hPow
    omega

/-! ### Control 4: Continuation hint cache on `n = 4` correlated requests -/

/-- Control 4: concrete continuation hint-cache budget comparison on `n = 4`
correlated requests:
1. A sound `ContinuationHintCache` with `m = 12` order hints and `k = 3` stored
   subset checks per hint exists and gates `EditableContinuation.Cut` admission
   iff `Feasible 4 b`.
2. Every sound `ContinuationHintCache` on `n = 4` satisfies `96 ≤ m * 2^k`,
   ruling out `(m = 12, k = 2)`, `(m = 6, k = 3)`, and `(m = 1, k = 6)`.
3. With `m = 1` hint (no order index), even an adaptive `LabeledQueryTrees`
   requires at least `k ≥ 7` by the multiplicative bound (and `k ≥ 11` by
   `adaptive_passFail_depth_ge`).
4. Dropping any of the `3` prefix checks of a fixed order chain breaks exact
   feasibility detection on a profile respecting that chain. -/
theorem control4_continuation_hint_cache_n4 :
    (∃ cache : ContinuationHintCache 4 (by decide) 12 3,
      ∀ b : Fin 4 → ℚ, cache.admitFromCache () b () = true ↔ Feasible 4 b) ∧
    (∀ m k, ContinuationHintCache 4 (by decide) m k → 96 ≤ m * 2 ^ k) ∧
    IsEmpty (ContinuationHintCache 4 (by decide) 12 2) ∧
    IsEmpty (ContinuationHintCache 4 (by decide) 6 3) ∧
    IsEmpty (ContinuationHintCache 4 (by decide) 1 6) ∧
    (∀ t : QueryTree 4, t.DecidesFeasible → 11 ≤ t.depth) ∧
    (∀ (C : OrderChain 4 (by decide)) (D : Finset (Finset (Fin 4))),
      D ⊂ (Finset.range 3).image (fun j => C.chainPrefix (j + 2)) →
      ∃ b : Fin 4 → ℚ, RespectsChain C b ∧ ¬ Feasible 4 b ∧ ∀ S ∈ D, SubsetFeasible S b) := by
  have h4Val : (Nat.factorial 4 / 2) * 2 ^ (4 - 1) = 96 := by decide
  have h4Fact : Nat.factorial 4 / 2 = 12 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨Eq.ndrec (motive := fun m => LabeledMenu 4 (by decide) m 3)
        (canonicalLabeledMenu 4 (by decide)) h4Fact⟩, ?_⟩
    intro b
    exact ContinuationHintCache.admitFromCache_iff_feasible _ b
  · intro m k cache
    have h := continuationHintCache_tradeoff cache
    rw [h4Val] at h
    exact h
  · refine ⟨fun cache => ?_⟩
    have h := continuationHintCache_tradeoff cache
    rw [h4Val] at h
    norm_num at h
  · refine ⟨fun cache => ?_⟩
    have h := continuationHintCache_tradeoff cache
    rw [h4Val] at h
    norm_num at h
  · refine ⟨fun cache => ?_⟩
    have h := continuationHintCache_tradeoff cache
    rw [h4Val] at h
    norm_num at h
  · intro t hDec
    simpa using adaptive_passFail_depth_ge t hDec
  · intro C D hSSub
    exact region_prefix_checks_irredundant C hSSub

end ContinuationHintCacheAndControls

end Mettapedia.GSLT.Dynamics.WitnessRigidityHintBounds
