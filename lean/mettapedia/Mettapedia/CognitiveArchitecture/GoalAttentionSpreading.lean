module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic
public import Mettapedia.ProbabilityTheory.MarkovChain.Restart

/-!
# Goals as ordinary nodes of the attention graph

`GoalAttention` shows that a goal kernel which only decays and rescales cannot see the work.
The repair studied here makes goals nodes of the same attention graph as memory records, so
that attention reaches a goal the way it reaches a record: by spreading along links.

godelclaw's memory attention spreads activation over its current linked records, with
normalized outgoing weights and restart, synchronously, two rounds by default. Links come
from cosine nearest neighbours, from co-use learning and from explicit links. On a finite set
of nodes `ι` (records and goals alike) take transition shares `P u v ≥ 0` whose rows sum to
one, a restart probability `α` with `0 < α ≤ 1`, and a stimulus `s ≥ 0`. One round maps
activation `x` to

  `step s x v = α * s v + (1 - α) * ∑ u, x u * P u v`

(`step_apply`). This is personalized PageRank, a random walk with restart: `walk` is the
`RestartWalk` whose columns are the rows of `P`, and the contraction and fixed-point facts
below are its theorems. `normalize` turns raw link weights into such shares; by convention a
node without outgoing links keeps its activation through a self-loop (`ofWeights_edge`).

* Rounds and limit. A round contracts the ℓ¹ distance by `1 - α` (`l1_step_sub_le`); with
  `α = 1` it returns the stimulus whatever its input (`step_of_α_eq_one`). `limit s` is the
  unique fixed point (`step_limit`, `eq_limit_of_step_eq`, `existsUnique_fixed`), rounds
  from any start converge to it (`tendsto_iterate`), and the ℓ¹ error shrinks by `1 - α`
  per round (`l1_iterate_sub_limit_le`). It is the series `α ∑ₖ (1 - α)^k s Pᵏ`
  (`hasSum_limit`).
* Conservation. After `n` rounds the total is `∑ s + (1 - α)^n (∑ x₀ - ∑ s)`
  (`mass_iterate`), and the limit carries the stimulus's total (`mass_limit`). A unit
  stimulus and a unit start keep total one in every round (`mass_iterate_eq_one`) and at the
  limit (`mass_limit_eq_one`). Nonnegative stimulus and start keep activation nonnegative
  (`iterate_nonneg`, `limit_nonneg`).
* Monotonicity and linearity. More stimulus and a larger start give at least as much
  activation everywhere, after every round (`iterate_mono`) and at the limit
  (`limit_mono`). The limit is linear in the stimulus (`limit_add`, `limit_smul`,
  `limitLinear`).
* Isolation. Activation only ever sits on nodes reachable along positive edges from the
  stimulus or the start (`iterate_ne_zero_reach`, `limit_ne_zero_reach`); a node reachable
  from neither holds nothing (`iterate_eq_zero_of_unreachable`,
  `limit_eq_zero_of_unreachable`). If no node carrying stimulus or start feeds a goal `g`
  along a path of one or more positive edges, then after every round `g` holds exactly its
  own direct stimulus `α * s g` (`iterate_isolated`); at the limit only the stimulus counts
  (`limit_isolated`). Such a goal without direct stimulus holds nothing
  (`iterate_isolated_eq_zero`, `limit_isolated_eq_zero`).
* Positive path. Along a walk `u = v₀ → v₁ → ⋯ → v_L = g`, after `n ≥ L + 1` rounds from a
  nonnegative start and at the limit, `g` holds at least
  `α * (1 - α)^L * s u * ∏ᵢ P vᵢ vᵢ₊₁` (`iterate_ge_path`, `limit_ge_path`). This bound is
  positive when `α < 1`, `s u > 0` and every edge is positive (`path_bound_pos`,
  `limit_pos_of_path`). Activation present at the start travels one link per round
  (`iterate_ge_start_path`), so rounds started at the stimulus reach every goal within `n`
  positive links of stimulated work after `n` rounds (`iterate_seed_pos_of_path`). For
  `α < 1` a goal has positive attention at the limit exactly when a path of positive edges
  leads to it from stimulated work (`limit_pos_iff`).
* Comparison. For `α < 1`, a goal fed by a positive path from stimulated work ranks strictly
  above a goal that has no direct stimulus and that nothing stimulated feeds: at the limit
  (`limit_lt_of_path`), after at least `L + 1` rounds from a nonnegative start
  (`iterate_lt_of_path`), and after at least `L` rounds started at the stimulus
  (`iterate_seed_lt_of_path`). In particular two rounds started at the stimulus rank every
  goal within two positive links of stimulated work above every such isolated goal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.GoalAttentionSpreading

open Filter Topology Matrix
open Mettapedia.ProbabilityTheory.MarkovChain.Restart
  (RestartWalk l1 mass l1_nonneg abs_coordinate_le_l1)

variable {ι : Type*} [Fintype ι]

/-! ## The model -/

/-- Attention spreading on a finite graph whose nodes `ι` are memory records and goals alike.

`P u v` is the share of `u`'s activation that one round passes to `v`: shares are
nonnegative and every row sums to one (`ofWeights` builds them from raw link weights).
`α ∈ (0, 1]` is the restart probability. -/
structure Spreading (ι : Type*) [Fintype ι] where
  /-- The share of `u`'s activation passed to `v` in one round. -/
  P : ι → ι → ℝ
  P_nonneg : ∀ u v, 0 ≤ P u v
  P_row : ∀ u, ∑ v, P u v = 1
  /-- The restart probability. -/
  α : ℝ
  α_pos : 0 < α
  α_le_one : α ≤ 1

namespace Spreading

variable (S : Spreading ι)

theorem one_sub_α_nonneg : 0 ≤ 1 - S.α := sub_nonneg.mpr S.α_le_one

/-- Propagation along the links: `push x v = ∑ u, x u * P u v`, the row vector `x P`. -/
def push (x : ι → ℝ) (v : ι) : ℝ := ∑ u, x u * S.P u v

/-- One round of spreading with stimulus `s`: restart at the stimulus with weight `α`, and
pass the rest of the activation along the links. -/
def step (s x : ι → ℝ) (v : ι) : ℝ := S.α * s v + (1 - S.α) * S.push x v

/-- A round, written out: `step s x v = α * s v + (1 - α) * ∑ u, x u * P u v`. -/
theorem step_apply (s x : ι → ℝ) (v : ι) :
    S.step s x v = S.α * s v + (1 - S.α) * ∑ u, x u * S.P u v := rfl

/-- A positive edge: a round passes a positive share of `u`'s activation to `v`. -/
def Edge (u v : ι) : Prop := 0 < S.P u v

/-- The restarting walk of the rounds: a step of the walk goes from a column to a row, so its
matrix is `P` transposed. -/
def walk : RestartWalk ι where
  P := Matrix.of fun v u => S.P u v
  nonneg v u := S.P_nonneg u v
  col_le u := (S.P_row u).le
  α := S.α
  α_pos := S.α_pos
  α_le := S.α_le_one

theorem walk_mulVec (x : ι → ℝ) : S.walk.P *ᵥ x = S.push x := by
  funext v
  rw [RestartWalk.mulVec_apply]
  exact Finset.sum_congr rfl fun u _ => mul_comm (S.P u v) (x u)

theorem walk_step (s x : ι → ℝ) : S.walk.step s x = S.step s x := by
  funext v
  simp only [RestartWalk.step, walk_mulVec, step, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rfl

theorem push_nonneg {x : ι → ℝ} (hx : ∀ u, 0 ≤ x u) (v : ι) : 0 ≤ S.push x v :=
  Finset.sum_nonneg fun u _ => mul_nonneg (hx u) (S.P_nonneg u v)

/-- Propagation does not increase the ℓ¹ norm. -/
theorem l1_push_le (x : ι → ℝ) : l1 (S.push x) ≤ l1 x := by
  rw [← walk_mulVec]
  exact S.walk.l1_mulVec_le x

/-- Propagation conserves total mass. -/
theorem mass_push (x : ι → ℝ) : mass (S.push x) = mass x := by
  rw [← walk_mulVec]
  exact S.walk.mass_mulVec_of_stochastic S.P_row x

/-! ## Rounds: contraction -/

theorem step_sub (s x y : ι → ℝ) (v : ι) :
    S.step s x v - S.step s y v = (1 - S.α) * S.push (x - y) v := by
  simp only [← walk_step, ← walk_mulVec]
  exact congrFun (S.walk.step_sub s x y) v

/-- **Contraction.** One round contracts the ℓ¹ distance by the factor `1 - α`. -/
theorem l1_step_sub_le (s x y : ι → ℝ) :
    l1 (S.step s x - S.step s y) ≤ (1 - S.α) * l1 (x - y) := by
  simp only [← walk_step]
  exact S.walk.step_contract s x y

/-- With `α = 1` a round forgets its input: it returns the stimulus. -/
theorem step_of_α_eq_one (h : S.α = 1) (s x : ι → ℝ) : S.step s x = s := by
  funext v
  simp [step, h]

/-- `n` rounds contract the ℓ¹ distance by `(1 - α)^n`. -/
theorem l1_iterate_sub_le (s x y : ι → ℝ) (n : ℕ) :
    l1 ((S.step s)^[n] x - (S.step s)^[n] y) ≤ (1 - S.α) ^ n * l1 (x - y) := by
  rw [← funext (S.walk_step s)]
  exact S.walk.iterate_contract s n x y

/-! ## The limit: the unique fixed point -/

/-- The limit of the rounds, `x*`: the unique fixed point of `step s`. -/
noncomputable def limit (s : ι → ℝ) : ι → ℝ := S.walk.ppr s

/-- **Fixed point.** The limit is a fixed point of a round. -/
theorem step_limit (s : ι → ℝ) : S.step s (S.limit s) = S.limit s := by
  rw [← walk_step]
  exact S.walk.ppr_fixed s

/-- **Uniqueness.** Every fixed point of a round is the limit. -/
theorem eq_limit_of_step_eq {s x : ι → ℝ} (h : S.step s x = x) : x = S.limit s :=
  S.walk.ppr_unique ((S.walk_step s x).trans h)

/-- A round has exactly one fixed point. -/
theorem existsUnique_fixed (s : ι → ℝ) : ∃! x, S.step s x = x :=
  ⟨S.limit s, S.step_limit s, fun _ hx => S.eq_limit_of_step_eq hx⟩

theorem iterate_limit (s : ι → ℝ) (n : ℕ) : (S.step s)^[n] (S.limit s) = S.limit s :=
  Function.iterate_fixed (S.step_limit s) n

/-- **Rate.** After `n` rounds from any start the ℓ¹ distance to the limit has shrunk by
`(1 - α)^n`. -/
theorem l1_iterate_sub_limit_le (s x0 : ι → ℝ) (n : ℕ) :
    l1 ((S.step s)^[n] x0 - S.limit s) ≤ (1 - S.α) ^ n * l1 (x0 - S.limit s) := by
  have h := S.l1_iterate_sub_le s x0 (S.limit s) n
  rwa [S.iterate_limit] at h

/-- **Convergence.** The rounds converge to the limit from any start. -/
theorem tendsto_iterate (s x0 : ι → ℝ) :
    Tendsto (fun n => (S.step s)^[n] x0) atTop (𝓝 (S.limit s)) := by
  have hpow : Tendsto (fun n : ℕ => (1 - S.α) ^ n * l1 (x0 - S.limit s)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one S.one_sub_α_nonneg
      (by linarith [S.α_pos])).mul_const (l1 (x0 - S.limit s))
  refine tendsto_pi_nhds.2 fun v => ?_
  have h : Tendsto (fun n => (S.step s)^[n] x0 v - S.limit s v) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hpow
    rw [Real.norm_eq_abs]
    exact (abs_coordinate_le_l1 ((S.step s)^[n] x0 - S.limit s) v).trans
      (S.l1_iterate_sub_limit_le s x0 n)
  exact tendsto_sub_nhds_zero_iff.1 h

theorem tendsto_iterate_apply (s x0 : ι → ℝ) (v : ι) :
    Tendsto (fun n => (S.step s)^[n] x0 v) atTop (𝓝 (S.limit s v)) :=
  tendsto_pi_nhds.1 (S.tendsto_iterate s x0) v

/-- A coordinate of the limit equals `c` when that coordinate equals `c` after every round. -/
theorem limit_apply_eq_of_iterate {s x0 : ι → ℝ} {v : ι} {c : ℝ}
    (h : ∀ n, (S.step s)^[n + 1] x0 v = c) : S.limit s v = c := by
  have h1 : Tendsto (fun n => (S.step s)^[n + 1] x0 v) atTop (𝓝 (S.limit s v)) :=
    (tendsto_add_atTop_iff_nat 1).2 (S.tendsto_iterate_apply s x0 v)
  simp only [h] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-! ## The series form -/

theorem l1_push_iterate_le (x : ι → ℝ) (k : ℕ) : l1 (S.push^[k] x) ≤ l1 x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (S.l1_push_le _).trans ih

/-- `n` rounds from no activation are the first `n` terms of the series. -/
theorem iterate_zero_eq_sum (s : ι → ℝ) (n : ℕ) (v : ι) :
    (S.step s)^[n] 0 v = ∑ k ∈ Finset.range n, S.α * (1 - S.α) ^ k * S.push^[k] s v := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    have h1 : S.push ((S.step s)^[n] 0) v =
        ∑ k ∈ Finset.range n, S.α * (1 - S.α) ^ k * S.push^[k + 1] s v := by
      simp only [push, ih, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Function.iterate_succ_apply']
      simp only [push, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    have h2 : ∀ k ∈ Finset.range n, (1 - S.α) * (S.α * (1 - S.α) ^ k * S.push^[k + 1] s v) =
        S.α * (1 - S.α) ^ (k + 1) * S.push^[k + 1] s v := fun k _ => by ring
    rw [Function.iterate_succ_apply', Finset.sum_range_succ']
    simp only [step, h1, Finset.mul_sum, Function.iterate_zero, id_eq, pow_zero, mul_one]
    rw [Finset.sum_congr rfl h2]
    ring

/-- **Series form.** `x* = α ∑ₖ (1 - α)^k (s Pᵏ)`, coordinate by coordinate. -/
theorem hasSum_limit (s : ι → ℝ) (v : ι) :
    HasSum (fun k => S.α * (1 - S.α) ^ k * S.push^[k] s v) (S.limit s v) := by
  have hsum : Summable (fun k => S.α * (1 - S.α) ^ k * S.push^[k] s v) := by
    refine Summable.of_norm_bounded (g := fun k => S.α * l1 s * (1 - S.α) ^ k)
      ((summable_geometric_of_lt_one S.one_sub_α_nonneg (by linarith [S.α_pos])).mul_left _)
      fun k => ?_
    have h1 : |S.push^[k] s v| ≤ l1 s := (abs_coordinate_le_l1 _ v).trans (S.l1_push_iterate_le s k)
    have h2 : 0 ≤ S.α * (1 - S.α) ^ k := mul_nonneg S.α_pos.le (pow_nonneg S.one_sub_α_nonneg k)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2]
    calc S.α * (1 - S.α) ^ k * |S.push^[k] s v| ≤ S.α * (1 - S.α) ^ k * l1 s :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = S.α * l1 s * (1 - S.α) ^ k := by ring
  rw [hsum.hasSum_iff_tendsto_nat]
  exact (S.tendsto_iterate_apply s 0 v).congr fun n => S.iterate_zero_eq_sum s n v

/-! ## Conservation and nonnegativity -/

theorem mass_step (s x : ι → ℝ) : mass (S.step s x) = S.α * mass s + (1 - S.α) * mass x := by
  rw [← S.mass_push x]
  simp only [mass, step, Finset.sum_add_distrib, Finset.mul_sum]

/-- The total after `n` rounds: `∑ s + (1 - α)^n (∑ x₀ - ∑ s)`. -/
theorem mass_iterate (s x0 : ι → ℝ) (n : ℕ) :
    mass ((S.step s)^[n] x0) = mass s + (1 - S.α) ^ n * (mass x0 - mass s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', mass_step, ih]
    ring

/-- **Conservation.** A unit stimulus and a unit start keep total one in every round. -/
theorem mass_iterate_eq_one {s x0 : ι → ℝ} (hs : mass s = 1) (hx0 : mass x0 = 1) (n : ℕ) :
    mass ((S.step s)^[n] x0) = 1 := by
  rw [S.mass_iterate, hs, hx0]
  ring

/-- **Conservation at the limit.** The limit carries the stimulus's total. -/
theorem mass_limit (s : ι → ℝ) : mass (S.limit s) = mass s :=
  S.walk.ppr_mass S.P_row s

/-- **Conservation at the limit** for a unit stimulus. -/
theorem mass_limit_eq_one {s : ι → ℝ} (hs : mass s = 1) : mass (S.limit s) = 1 :=
  (S.mass_limit s).trans hs

theorem step_nonneg {s x : ι → ℝ} (hs : ∀ v, 0 ≤ s v) (hx : ∀ u, 0 ≤ x u) (v : ι) :
    0 ≤ S.step s x v :=
  add_nonneg (mul_nonneg S.α_pos.le (hs v))
    (mul_nonneg S.one_sub_α_nonneg (S.push_nonneg hx v))

/-- **Nonnegativity** is kept in every round. -/
theorem iterate_nonneg {s x0 : ι → ℝ} (hs : ∀ v, 0 ≤ s v) (hx0 : ∀ v, 0 ≤ x0 v) (n : ℕ)
    (v : ι) : 0 ≤ (S.step s)^[n] x0 v := by
  induction n generalizing v with
  | zero => exact hx0 v
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact S.step_nonneg hs ih v

/-- **Nonnegativity** at the limit. -/
theorem limit_nonneg {s : ι → ℝ} (hs : ∀ v, 0 ≤ s v) (v : ι) : 0 ≤ S.limit s v :=
  S.walk.ppr_nonneg hs v

/-! ## Monotonicity and linearity -/

theorem step_mono {s s' x x' : ι → ℝ} (hs : ∀ v, s v ≤ s' v) (hx : ∀ u, x u ≤ x' u)
    (v : ι) : S.step s x v ≤ S.step s' x' v := by
  have hpush : S.push x v ≤ S.push x' v :=
    Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hx u) (S.P_nonneg u v)
  have h1 := mul_le_mul_of_nonneg_left (hs v) S.α_pos.le
  have h2 := mul_le_mul_of_nonneg_left hpush S.one_sub_α_nonneg
  simp only [step]
  linarith

/-- **Monotonicity of the rounds.** More stimulus and a larger start give at least as much
activation everywhere after every round. -/
theorem iterate_mono {s s' x0 x0' : ι → ℝ} (hs : ∀ v, s v ≤ s' v) (hx : ∀ v, x0 v ≤ x0' v)
    (n : ℕ) (v : ι) : (S.step s)^[n] x0 v ≤ (S.step s')^[n] x0' v := by
  induction n generalizing v with
  | zero => exact hx v
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact S.step_mono hs ih v

/-- **Monotonicity of the limit.** -/
theorem limit_mono {s s' : ι → ℝ} (h : ∀ v, s v ≤ s' v) (v : ι) :
    S.limit s v ≤ S.limit s' v :=
  S.walk.ppr_mono h v

/-- **Linearity**: stimuli add. -/
theorem limit_add (s t : ι → ℝ) : S.limit (s + t) = S.limit s + S.limit t :=
  S.walk.ppr_add s t

/-- **Linearity**: stimuli scale. -/
theorem limit_smul (c : ℝ) (s : ι → ℝ) : S.limit (c • s) = c • S.limit s :=
  S.walk.ppr_smul c s

/-- The limit as a linear map of the stimulus. -/
noncomputable def limitLinear : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := S.limit
  map_add' := S.limit_add
  map_smul' := S.limit_smul

theorem limitLinear_apply (s : ι → ℝ) : S.limitLinear s = S.limit s := rfl

/-! ## Isolation -/

/-- Activation sits only where the stimulus or the start can reach: a node holding
activation after some rounds is reachable along positive edges, in zero or more steps, from
a node where the stimulus or the start is nonzero. -/
theorem iterate_ne_zero_reach (s x0 : ι → ℝ) (n : ℕ) (v : ι)
    (h : (S.step s)^[n] x0 v ≠ 0) :
    ∃ u, (s u ≠ 0 ∨ x0 u ≠ 0) ∧ Relation.ReflTransGen S.Edge u v := by
  induction n generalizing v with
  | zero => exact ⟨v, Or.inr h, Relation.ReflTransGen.refl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    by_cases hsv : s v = 0
    · have hpush : ∑ u, (S.step s)^[n] x0 u * S.P u v ≠ 0 := by
        intro hp
        apply h
        simp only [step, push, hsv, hp, mul_zero, add_zero]
      obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpush
      obtain ⟨w, hw, hwu⟩ := ih u (left_ne_zero_of_mul hu)
      exact ⟨w, hw, hwu.tail
        (lt_of_le_of_ne (S.P_nonneg u v) (Ne.symm (right_ne_zero_of_mul hu)))⟩
    · exact ⟨v, Or.inl hsv, Relation.ReflTransGen.refl⟩

/-- The same at the limit: a node with nonzero limit is reachable from the stimulus. -/
theorem limit_ne_zero_reach (s : ι → ℝ) (v : ι) (h : S.limit s v ≠ 0) :
    ∃ u, s u ≠ 0 ∧ Relation.ReflTransGen S.Edge u v := by
  by_contra hno
  apply h
  refine S.limit_apply_eq_of_iterate (x0 := 0) fun n => ?_
  by_contra hn
  obtain ⟨u, hu, huv⟩ := S.iterate_ne_zero_reach s 0 (n + 1) v hn
  exact hno ⟨u, hu.resolve_right fun h0 => h0 rfl, huv⟩

/-- A node that no node carrying stimulus or start reaches, along zero or more positive
edges, holds nothing in any round. -/
theorem iterate_eq_zero_of_unreachable (s x0 : ι → ℝ) (g : ι)
    (hg : ∀ u, (s u ≠ 0 ∨ x0 u ≠ 0) → ¬ Relation.ReflTransGen S.Edge u g) (n : ℕ) :
    (S.step s)^[n] x0 g = 0 := by
  by_contra hne
  obtain ⟨u, hu, hug⟩ := S.iterate_ne_zero_reach s x0 n g hne
  exact hg u hu hug

/-- A node that no stimulated node reaches holds nothing at the limit. -/
theorem limit_eq_zero_of_unreachable (s : ι → ℝ) (g : ι)
    (hg : ∀ u, s u ≠ 0 → ¬ Relation.ReflTransGen S.Edge u g) : S.limit s g = 0 := by
  by_contra hne
  obtain ⟨u, hu, hug⟩ := S.limit_ne_zero_reach s g hne
  exact hg u hu hug

/-- **Isolation.** If no node where the stimulus or the start is nonzero feeds the goal `g`
along a path of one or more positive edges, then after every round `g` holds exactly its
own direct stimulus `α * s g`. -/
theorem iterate_isolated (s x0 : ι → ℝ) (g : ι)
    (hg : ∀ u, (s u ≠ 0 ∨ x0 u ≠ 0) → ¬ Relation.TransGen S.Edge u g) (n : ℕ) :
    (S.step s)^[n + 1] x0 g = S.α * s g := by
  rw [Function.iterate_succ_apply']
  have hpush : S.push ((S.step s)^[n] x0) g = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    by_contra hu
    obtain ⟨w, hw, hwu⟩ := S.iterate_ne_zero_reach s x0 n u (left_ne_zero_of_mul hu)
    exact hg w hw (Relation.TransGen.tail' hwu
      (lt_of_le_of_ne (S.P_nonneg u g) (Ne.symm (right_ne_zero_of_mul hu))))
  simp only [step, hpush, mul_zero, add_zero]

/-- **Isolation at the limit.** If no stimulated node feeds the goal `g` along a path of
one or more positive edges, the limit gives `g` exactly its own direct stimulus. -/
theorem limit_isolated (s : ι → ℝ) (g : ι)
    (hg : ∀ u, s u ≠ 0 → ¬ Relation.TransGen S.Edge u g) : S.limit s g = S.α * s g :=
  S.limit_apply_eq_of_iterate (x0 := 0) fun n =>
    S.iterate_isolated s 0 g (fun u hu => hg u (hu.resolve_right fun h0 => h0 rfl)) n

/-- An isolated goal without direct stimulus has no activation after any round. -/
theorem iterate_isolated_eq_zero (s x0 : ι → ℝ) (g : ι)
    (hg : ∀ u, (s u ≠ 0 ∨ x0 u ≠ 0) → ¬ Relation.TransGen S.Edge u g) (hsg : s g = 0)
    (n : ℕ) : (S.step s)^[n + 1] x0 g = 0 := by
  rw [S.iterate_isolated s x0 g hg n, hsg, mul_zero]

/-- An isolated goal without direct stimulus has no activation at the limit. -/
theorem limit_isolated_eq_zero (s : ι → ℝ) (g : ι)
    (hg : ∀ u, s u ≠ 0 → ¬ Relation.TransGen S.Edge u g) (hsg : s g = 0) :
    S.limit s g = 0 := by
  rw [S.limit_isolated s g hg, hsg, mul_zero]

/-! ## Positive paths -/

/-- The weight of a walk `v 0 → v 1 → ⋯ → v L`: the product of its shares. -/
def pathWeight (v : ℕ → ι) (L : ℕ) : ℝ := ∏ i ∈ Finset.range L, S.P (v i) (v (i + 1))

theorem pathWeight_pos {v : ℕ → ι} {L : ℕ} (hv : ∀ i < L, S.Edge (v i) (v (i + 1))) :
    0 < S.pathWeight v L := by
  unfold pathWeight
  exact Finset.prod_pos fun i hi => hv i (Finset.mem_range.1 hi)

theorem step_ge_stimulus {s x : ι → ℝ} (hx : ∀ u, 0 ≤ x u) (v : ι) :
    S.α * s v ≤ S.step s x v := by
  have := mul_nonneg S.one_sub_α_nonneg (S.push_nonneg hx v)
  simp only [step]
  linarith

/-- One round passes at least `(1 - α) * x u * P u v` from `u` to `v`. -/
theorem step_ge_edge {s x : ι → ℝ} (hs : ∀ v, 0 ≤ s v) (hx : ∀ u, 0 ≤ x u) (u v : ι) :
    (1 - S.α) * (x u * S.P u v) ≤ S.step s x v := by
  have h1 : x u * S.P u v ≤ S.push x v :=
    Finset.single_le_sum (f := fun w => x w * S.P w v)
      (fun w _ => mul_nonneg (hx w) (S.P_nonneg w v)) (Finset.mem_univ u)
  have h2 := mul_le_mul_of_nonneg_left h1 S.one_sub_α_nonneg
  have h3 := mul_nonneg S.α_pos.le (hs v)
  simp only [step]
  linarith

/-- **Positive path, finite rounds.** Along any walk `v 0 → ⋯ → v L`, after `n ≥ L + 1`
rounds from a nonnegative start, the end of the walk holds at least
`α * (1 - α)^L * s (v 0)` times the product of the shares along the walk. -/
theorem iterate_ge_path {s x0 : ι → ℝ} (hs : ∀ v, 0 ≤ s v) (hx0 : ∀ v, 0 ≤ x0 v)
    (v : ℕ → ι) (L : ℕ) {n : ℕ} (hn : L + 1 ≤ n) :
    S.α * (1 - S.α) ^ L * s (v 0) * S.pathWeight v L ≤ (S.step s)^[n] x0 (v L) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + L := ⟨n - (L + 1), by omega⟩
  clear hn
  induction L with
  | zero =>
    simp only [pathWeight, Finset.range_zero, Finset.prod_empty, pow_zero, mul_one, add_zero]
    rw [Function.iterate_succ_apply']
    exact S.step_ge_stimulus (S.iterate_nonneg hs hx0 m) (v 0)
  | succ L ih =>
    rw [show m + 1 + (L + 1) = m + 1 + L + 1 by omega, Function.iterate_succ_apply']
    have hstep := S.step_ge_edge hs (S.iterate_nonneg hs hx0 (m + 1 + L)) (v L) (v (L + 1))
    calc S.α * (1 - S.α) ^ (L + 1) * s (v 0) * S.pathWeight v (L + 1)
        = (1 - S.α) * ((S.α * (1 - S.α) ^ L * s (v 0) * S.pathWeight v L) *
            S.P (v L) (v (L + 1))) := by
          simp only [pathWeight, Finset.prod_range_succ]
          ring
      _ ≤ (1 - S.α) * ((S.step s)^[m + 1 + L] x0 (v L) * S.P (v L) (v (L + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ih (S.P_nonneg _ _))
            S.one_sub_α_nonneg
      _ ≤ _ := hstep

/-- **Positive path, limit.** Along any walk `v 0 → ⋯ → v L`, the limit gives the end of the
walk at least `α * (1 - α)^L * s (v 0)` times the product of the shares along the walk. -/
theorem limit_ge_path {s : ι → ℝ} (hs : ∀ v, 0 ≤ s v) (v : ℕ → ι) (L : ℕ) :
    S.α * (1 - S.α) ^ L * s (v 0) * S.pathWeight v L ≤ S.limit s (v L) := by
  have h := S.iterate_ge_path hs (S.limit_nonneg hs) v L (n := L + 1) le_rfl
  rwa [S.iterate_limit] at h

/-- The path bound is positive when `α < 1`, the walk starts at stimulated work and every
edge on it is positive. -/
theorem path_bound_pos (hα : S.α < 1) {s : ι → ℝ} {v : ℕ → ι} {L : ℕ} (hs0 : 0 < s (v 0))
    (hv : ∀ i < L, S.Edge (v i) (v (i + 1))) :
    0 < S.α * (1 - S.α) ^ L * s (v 0) * S.pathWeight v L :=
  mul_pos (mul_pos (mul_pos S.α_pos (pow_pos (sub_pos.mpr hα) L)) hs0) (S.pathWeight_pos hv)

/-- A goal at the end of a positive walk from stimulated work has positive attention at the
limit (`α < 1`). -/
theorem limit_pos_of_path (hα : S.α < 1) {s : ι → ℝ} (hs : ∀ v, 0 ≤ s v) {v : ℕ → ι}
    {L : ℕ} (hs0 : 0 < s (v 0)) (hv : ∀ i < L, S.Edge (v i) (v (i + 1))) :
    0 < S.limit s (v L) :=
  (S.path_bound_pos hα hs0 hv).trans_le (S.limit_ge_path hs v L)

/-- Activation present at the start travels one link per round: after `L` rounds the end of
a walk `v 0 → ⋯ → v L` holds at least `(1 - α)^L * x₀ (v 0)` times the walk's shares. -/
theorem iterate_ge_start_path {s x0 : ι → ℝ} (hs : ∀ v, 0 ≤ s v) (hx0 : ∀ v, 0 ≤ x0 v)
    (v : ℕ → ι) (L : ℕ) :
    (1 - S.α) ^ L * x0 (v 0) * S.pathWeight v L ≤ (S.step s)^[L] x0 (v L) := by
  induction L with
  | zero => simp [pathWeight]
  | succ L ih =>
    rw [Function.iterate_succ_apply']
    have hstep := S.step_ge_edge hs (S.iterate_nonneg hs hx0 L) (v L) (v (L + 1))
    calc (1 - S.α) ^ (L + 1) * x0 (v 0) * S.pathWeight v (L + 1)
        = (1 - S.α) * (((1 - S.α) ^ L * x0 (v 0) * S.pathWeight v L) *
            S.P (v L) (v (L + 1))) := by
          simp only [pathWeight, Finset.prod_range_succ]
          ring
      _ ≤ (1 - S.α) * ((S.step s)^[L] x0 (v L) * S.P (v L) (v (L + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ih (S.P_nonneg _ _))
            S.one_sub_α_nonneg
      _ ≤ _ := hstep

/-- Rounds started at the stimulus: after `n ≥ L` rounds a goal at the end of a positive walk
of `L` links from stimulated work has positive attention (`α < 1`). -/
theorem iterate_seed_pos_of_path (hα : S.α < 1) {s : ι → ℝ} (hs : ∀ v, 0 ≤ s v)
    {v : ℕ → ι} {L : ℕ} (hs0 : 0 < s (v 0)) (hv : ∀ i < L, S.Edge (v i) (v (i + 1)))
    {n : ℕ} (hn : L ≤ n) : 0 < (S.step s)^[n] s (v L) := by
  rcases Nat.lt_or_ge L n with h | h
  · exact (S.path_bound_pos hα hs0 hv).trans_le (S.iterate_ge_path hs hs v L h)
  · obtain rfl : n = L := le_antisymm h hn
    exact (mul_pos (mul_pos (pow_pos (sub_pos.mpr hα) _) hs0) (S.pathWeight_pos hv)).trans_le
      (S.iterate_ge_start_path hs hs v _)

/-- For `α < 1`, a goal has positive attention at the limit exactly when a path of positive
edges leads to it from a stimulated node. -/
theorem limit_pos_iff (hα : S.α < 1) {s : ι → ℝ} (hs : ∀ v, 0 ≤ s v) (g : ι) :
    0 < S.limit s g ↔ ∃ u, 0 < s u ∧ Relation.ReflTransGen S.Edge u g := by
  constructor
  · intro hg
    obtain ⟨u, hu, hug⟩ := S.limit_ne_zero_reach s g hg.ne'
    exact ⟨u, lt_of_le_of_ne (hs u) (Ne.symm hu), hug⟩
  · rintro ⟨u, hu, hug⟩
    induction hug with
    | refl =>
      have h2 := S.step_ge_stimulus (s := s) (S.limit_nonneg hs) u
      rw [S.step_limit] at h2
      exact (mul_pos S.α_pos hu).trans_le h2
    | @tail b c _ hbc ih =>
      have h2 := S.step_ge_edge hs (S.limit_nonneg hs) b c
      rw [S.step_limit] at h2
      exact (mul_pos (sub_pos.mpr hα) (mul_pos ih hbc)).trans_le h2

/-! ## Comparison -/

/-- **Comparison at the limit.** For `α < 1`, a goal fed by a positive walk from stimulated
work ranks strictly above a goal `h` without direct stimulus that no stimulated node feeds. -/
theorem limit_lt_of_path (hα : S.α < 1) {s : ι → ℝ} (hs : ∀ v, 0 ≤ s v) {v : ℕ → ι}
    {L : ℕ} (hs0 : 0 < s (v 0)) (hv : ∀ i < L, S.Edge (v i) (v (i + 1))) {h : ι}
    (hsh : s h = 0) (hiso : ∀ u, s u ≠ 0 → ¬ Relation.TransGen S.Edge u h) :
    S.limit s h < S.limit s (v L) := by
  rw [S.limit_isolated_eq_zero s h hiso hsh]
  exact S.limit_pos_of_path hα hs hs0 hv

/-- **Comparison after finitely many rounds.** For `α < 1` and a nonnegative start, after
`n ≥ L + 1` rounds a goal fed by a positive walk of `L` links from stimulated work ranks
strictly above a goal `h` without direct stimulus that nothing carrying stimulus or start
feeds. -/
theorem iterate_lt_of_path (hα : S.α < 1) {s x0 : ι → ℝ} (hs : ∀ v, 0 ≤ s v)
    (hx0 : ∀ v, 0 ≤ x0 v) {v : ℕ → ι} {L : ℕ} (hs0 : 0 < s (v 0))
    (hv : ∀ i < L, S.Edge (v i) (v (i + 1))) {h : ι} (hsh : s h = 0)
    (hiso : ∀ u, (s u ≠ 0 ∨ x0 u ≠ 0) → ¬ Relation.TransGen S.Edge u h) {n : ℕ}
    (hn : L + 1 ≤ n) : (S.step s)^[n] x0 h < (S.step s)^[n] x0 (v L) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [S.iterate_isolated_eq_zero s x0 h hiso hsh m]
  exact (S.path_bound_pos hα hs0 hv).trans_le (S.iterate_ge_path hs hx0 v L hn)

/-- **Comparison for rounds started at the stimulus.** For `α < 1`, after `n ≥ L` rounds
started at the stimulus, a goal fed by a positive walk of `L` links from stimulated work
ranks strictly above a goal `h` without direct stimulus that no stimulated node feeds. -/
theorem iterate_seed_lt_of_path (hα : S.α < 1) {s : ι → ℝ} (hs : ∀ v, 0 ≤ s v) {v : ℕ → ι}
    {L : ℕ} (hs0 : 0 < s (v 0)) (hv : ∀ i < L, S.Edge (v i) (v (i + 1))) {h : ι}
    (hsh : s h = 0) (hiso : ∀ u, s u ≠ 0 → ¬ Relation.TransGen S.Edge u h) {n : ℕ}
    (hn : L ≤ n) : (S.step s)^[n] s h < (S.step s)^[n] s (v L) := by
  have h0 : (S.step s)^[n] s h = 0 := by
    cases n with
    | zero => simpa using hsh
    | succ n =>
      exact S.iterate_isolated_eq_zero s s h (fun u hu => hiso u (hu.elim id id)) hsh n
  rw [h0]
  exact S.iterate_seed_pos_of_path hα hs hs0 hv hn

end Spreading

/-! ## Shares from raw link weights -/

section Weights

variable [DecidableEq ι]

/-- Normalized outgoing weights of raw link weights `w` (nearest neighbours, co-use,
explicit links): `w u v / ∑ v', w u v'`. Convention: a node without outgoing weight keeps
its activation through a self-loop of share one. -/
noncomputable def normalize (w : ι → ι → ℝ) (u v : ι) : ℝ :=
  if ∑ v', w u v' = 0 then (if u = v then 1 else 0) else w u v / ∑ v', w u v'

theorem normalize_nonneg {w : ι → ι → ℝ} (hw : ∀ u v, 0 ≤ w u v) (u v : ι) :
    0 ≤ normalize w u v := by
  unfold normalize
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg (hw u v) (Finset.sum_nonneg fun v' _ => hw u v')

theorem normalize_row (w : ι → ι → ℝ) (u : ι) : ∑ v, normalize w u v = 1 := by
  unfold normalize
  by_cases h : ∑ v', w u v' = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    rw [← Finset.sum_div, div_self h]

/-- Spreading over the normalized shares of nonnegative raw link weights `w`. -/
noncomputable def ofWeights (w : ι → ι → ℝ) (hw : ∀ u v, 0 ≤ w u v) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α ≤ 1) : Spreading ι where
  P := normalize w
  P_nonneg := normalize_nonneg hw
  P_row := normalize_row w
  α := α
  α_pos := hα0
  α_le_one := hα1

/-- The positive edges of spreading over raw link weights are the positive links, plus a
self-loop at each node without outgoing weight. -/
theorem ofWeights_edge (w : ι → ι → ℝ) (hw : ∀ u v, 0 ≤ w u v) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (u v : ι) :
    (ofWeights w hw α hα0 hα1).Edge u v ↔ 0 < w u v ∨ (∑ v', w u v' = 0 ∧ u = v) := by
  show 0 < normalize w u v ↔ _
  unfold normalize
  split_ifs with h huv
  · exact ⟨fun _ => Or.inr ⟨h, huv⟩, fun _ => one_pos⟩
  · have hz : w u v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun v' _ => hw u v')).1 h v (Finset.mem_univ v)
    simp [hz, huv]
  · have hpos : 0 < ∑ v', w u v' :=
      lt_of_le_of_ne (Finset.sum_nonneg fun v' _ => hw u v') (Ne.symm h)
    simp only [h, false_and, or_false]
    exact div_pos_iff_of_pos_right hpos

end Weights

end Mettapedia.CognitiveArchitecture.GoalAttentionSpreading
