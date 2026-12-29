module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.ZMod.Basic

/-!
# Incremental algebraic laws for multiset-rewriting state engines

This module formalizes three algebraic laws underlying generic incremental multiset-rewriting
engines, complementing `MultisetLexDelta`:

## Main results

* **Incremental abelian multiset hash homomorphism** (`multisetHash`, `multisetHashHom`,
  `multisetHash_sub`, `multisetHash_step`, `ne_of_multisetHash_ne`): for any commutative additive
  group `(G, +)` and atom hash `h : α → G`, `S ↦ (S.map h).sum` is an additive monoid homomorphism
  satisfying `multisetHash h (S - T + M) = multisetHash h S - multisetHash h T + multisetHash h M`
  whenever `T ≤ S`, giving a sound inequality prefilter with zero false negatives. Characteristic-2
  combining (XOR over `ZMod 2`) cancels every duplicate pair identically
  (`control_xor_cancels_duplicates`), whereas modular addition over `ZMod 65536` preserves
  duplicate pairs whenever `2 * h a ≠ 0` (`multisetHash_pair_ne_zero_zmod`,
  `control_add_distinguishes_duplicates`).
* **Frame-local incremental key-indexed bucket maintenance and equi-join completeness**
  (`bucketOf`, `bucketOf_add`, `bucketOf_sub`, `bucketOf_step`, `bucketOf_step_unchanged`,
  `sub_of_all_key_eq_iff_bucket`, `pair_mem_same_key_iff_bucket`, `ready_key_change_in_delta`):
  filtering a multiset into key buckets commutes with addition, subtraction, and step updates;
  buckets for keys outside the delta footprint `(T + M).map key` are untouched; any multiset
  pattern (including repeated atoms) whose elements share key `k` matches `S` iff it matches
  `bucketOf key k S`; and any bucket-local readiness predicate can flip only on keys in
  `(T + M).map key`.
* **Disjoint-consumption commuting steps and clash-free wave draining** (`PosStep`, `Enabled`,
  `applyStep`, `Independent`, `applyStep_comm_of_independent`, `ClashFreeWave`, `StepsEnabled`,
  `applySteps`, `applyWave`, `stepsEnabled_of_clashFreeWave_perm`, `applySteps_eq_wave`,
  `applySteps_perm_eq`): under distinct-occurrence enabling `st.take + st.read ≤ S`, independent
  steps stay mutually enabled and satisfy the exact diamond law, and any clash-free wave of steps
  is sequentially enabled in every permutation order and converges to the exact batch wave result
  `S - waveTake ws + waveMake ws`, with matching incremental hash and bucket updates.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.MultisetIncrementalState

section IncrementalHash

variable {α G : Type*} [AddCommGroup G]

/-- Abelian multiset hash obtained by summing atom hashes in a commutative additive group `G`. -/
def multisetHash (h : α → G) (S : Multiset α) : G :=
  (S.map h).sum

/-- `multisetHash h` bundled as an additive monoid homomorphism `Multiset α →+ G`. -/
def multisetHashHom (h : α → G) : Multiset α →+ G where
  toFun := multisetHash h
  map_zero' := by simp [multisetHash]
  map_add' S₁ S₂ := by simp [multisetHash]

@[simp]
theorem multisetHashHom_apply (h : α → G) (S : Multiset α) :
    multisetHashHom h S = multisetHash h S :=
  rfl

@[simp]
theorem multisetHash_zero (h : α → G) : multisetHash h 0 = 0 := by
  simp [multisetHash]

@[simp]
theorem multisetHash_singleton (h : α → G) (a : α) : multisetHash h {a} = h a := by
  simp [multisetHash]

@[simp]
theorem multisetHash_add (h : α → G) (S₁ S₂ : Multiset α) :
    multisetHash h (S₁ + S₂) = multisetHash h S₁ + multisetHash h S₂ := by
  simp [multisetHash]

@[simp]
theorem multisetHash_cons (h : α → G) (a : α) (S : Multiset α) :
    multisetHash h (a ::ₘ S) = h a + multisetHash h S := by
  simp [multisetHash]

@[simp]
theorem multisetHash_nsmul (h : α → G) (n : ℕ) (S : Multiset α) :
    multisetHash h (n • S) = n • multisetHash h S :=
  (multisetHashHom h).map_nsmul n S

@[simp]
theorem multisetHash_replicate (h : α → G) (n : ℕ) (a : α) :
    multisetHash h (Multiset.replicate n a) = n • h a := by
  simp [multisetHash]

theorem multisetHash_list_sum (h : α → G) (xs : List (Multiset α)) :
    multisetHash h xs.sum = (xs.map (multisetHash h)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- Exact subtraction law for the abelian multiset hash on a sub-multiset `T ≤ S`. -/
theorem multisetHash_sub [DecidableEq α] (h : α → G) {S T : Multiset α} (hT : T ≤ S) :
    multisetHash h (S - T) = multisetHash h S - multisetHash h T := by
  apply eq_sub_of_add_eq
  rw [← multisetHash_add, Multiset.sub_add_cancel hT]

/-- Exact incremental step law: updating the abelian hash across `S - T + M` depends only on the
previous hash and the delta hashes of `T` and `M`. -/
theorem multisetHash_step [DecidableEq α] (h : α → G) {S T M : Multiset α} (hT : T ≤ S) :
    multisetHash h (S - T + M) =
      multisetHash h S - multisetHash h T + multisetHash h M := by
  rw [multisetHash_add, multisetHash_sub h hT]

/-- Sound hash prefilter: distinct abelian hashes certify distinct multisets (zero false
negatives). -/
theorem ne_of_multisetHash_ne {h : α → G} {S₁ S₂ : Multiset α}
    (hne : multisetHash h S₁ ≠ multisetHash h S₂) : S₁ ≠ S₂ :=
  fun heq => hne (congrArg (multisetHash h) heq)

/-- General duplicate-distinction criterion: in any commutative additive group, `{a, a}` has
nonzero hash iff `h a + h a ≠ 0`. -/
theorem multisetHash_pair_ne_zero_iff (h : α → G) (a : α) :
    multisetHash h ({a, a} : Multiset α) ≠ multisetHash h 0 ↔ h a + h a ≠ 0 := by
  simp [multisetHash]

/-- Duplicate-distinction criterion over `ZMod n`: whenever `2 * h a ≠ 0`, the multiset `{a, a}`
has a hash strictly distinct from the empty multiset `0`. -/
theorem multisetHash_pair_ne_zero_zmod {n : ℕ} (h : α → ZMod n) {a : α}
    (h2 : (2 : ZMod n) * h a ≠ 0) :
    multisetHash h ({a, a} : Multiset α) ≠ multisetHash h 0 := by
  rw [multisetHash_pair_ne_zero_iff]
  rwa [← two_mul]

/-- Universal characteristic-2 cancellation: over `ZMod 2`, doubling any multiset collapses its hash
to zero. -/
theorem multisetHash_add_self_zmod2 (h : α → ZMod 2) (S : Multiset α) :
    multisetHash h (S + S) = 0 := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [multisetHash_add]
  exact h2 (multisetHash h S)

end IncrementalHash

section KeyBuckets

variable {α K : Type*} [DecidableEq K]

/-- Sub-multiset of atoms in `S` whose key equals `k`. -/
def bucketOf (key : α → K) (k : K) (S : Multiset α) : Multiset α :=
  S.filter (fun a => key a = k)

@[simp]
theorem bucketOf_zero (key : α → K) (k : K) : bucketOf key k 0 = 0 := by
  simp [bucketOf]

theorem bucketOf_singleton_of_eq (key : α → K) {k : K} {a : α} (hk : key a = k) :
    bucketOf key k {a} = {a} := by
  simp [bucketOf, hk]

theorem bucketOf_singleton_of_ne (key : α → K) {k : K} {a : α} (hk : key a ≠ k) :
    bucketOf key k {a} = 0 := by
  simp [bucketOf, hk]

theorem bucketOf_le (key : α → K) (k : K) (S : Multiset α) : bucketOf key k S ≤ S :=
  Multiset.filter_le _ S

theorem mem_bucketOf {key : α → K} {k : K} {S : Multiset α} {a : α} :
    a ∈ bucketOf key k S ↔ a ∈ S ∧ key a = k :=
  Multiset.mem_filter

theorem bucketOf_eq_zero_iff (key : α → K) (k : K) (S : Multiset α) :
    bucketOf key k S = 0 ↔ k ∉ S.map key := by
  constructor
  · intro hzero hmem
    rcases Multiset.mem_map.mp hmem with ⟨a, haS, hak⟩
    have haB : a ∈ bucketOf key k S := mem_bucketOf.mpr ⟨haS, hak⟩
    rw [hzero] at haB
    exact Multiset.notMem_zero a haB
  · intro hnot
    refine Multiset.eq_zero_of_forall_notMem fun a ha => ?_
    rcases mem_bucketOf.mp ha with ⟨haS, hak⟩
    exact hnot (Multiset.mem_map.mpr ⟨a, haS, hak⟩)

theorem bucketOf_eq_zero_of_notMem_map (key : α → K) {k : K} {S : Multiset α}
    (hk : k ∉ S.map key) : bucketOf key k S = 0 :=
  (bucketOf_eq_zero_iff key k S).mpr hk

/-- Exact additivity of key buckets. -/
theorem bucketOf_add (key : α → K) (k : K) (S₁ S₂ : Multiset α) :
    bucketOf key k (S₁ + S₂) = bucketOf key k S₁ + bucketOf key k S₂ :=
  Multiset.filter_add _ S₁ S₂

variable [DecidableEq α]

/-- Multiplicity in bucket `k` matches `S` on atoms with key `k`. -/
theorem count_bucketOf_eq (key : α → K) {k : K} {a : α} (hk : key a = k) (S : Multiset α) :
    (bucketOf key k S).count a = S.count a := by
  simp [bucketOf, hk]

/-- Multiplicity in bucket `k` is zero on atoms whose key differs from `k`. -/
theorem count_bucketOf_ne (key : α → K) {k : K} {a : α} (hk : key a ≠ k) (S : Multiset α) :
    (bucketOf key k S).count a = 0 := by
  simp [bucketOf, hk]

theorem bucketOf_mono (key : α → K) (k : K) {T S : Multiset α} (hT : T ≤ S) :
    bucketOf key k T ≤ bucketOf key k S := by
  rw [Multiset.le_iff_count]
  intro a
  by_cases hk : key a = k
  · rw [count_bucketOf_eq key hk, count_bucketOf_eq key hk]
    exact Multiset.le_iff_count.mp hT a
  · rw [count_bucketOf_ne key hk, count_bucketOf_ne key hk]

/-- Exact subtraction law for key buckets (holds pointwise on counts, and in particular for
`T ≤ S`). -/
theorem bucketOf_sub (key : α → K) (k : K) (S T : Multiset α) :
    bucketOf key k (S - T) = bucketOf key k S - bucketOf key k T := by
  refine Multiset.ext.mpr fun a => ?_
  by_cases hk : key a = k
  · rw [Multiset.count_sub, count_bucketOf_eq key hk, count_bucketOf_eq key hk,
      count_bucketOf_eq key hk, Multiset.count_sub]
  · rw [Multiset.count_sub, count_bucketOf_ne key hk, count_bucketOf_ne key hk,
      count_bucketOf_ne key hk]

/-- Exact incremental bucket update for a rewrite step `S - T + M`. -/
theorem bucketOf_step (key : α → K) (k : K) (S T M : Multiset α) :
    bucketOf key k (S - T + M) =
      bucketOf key k S - bucketOf key k T + bucketOf key k M := by
  rw [bucketOf_add, bucketOf_sub]

/-- Frame locality: any key absent from both `T.map key` and `M.map key` has an unchanged bucket
across `S - T + M`. -/
theorem bucketOf_step_unchanged (key : α → K) (k : K) (S T M : Multiset α)
    (hT : k ∉ T.map key) (hM : k ∉ M.map key) :
    bucketOf key k (S - T + M) = bucketOf key k S := by
  rw [bucketOf_step, bucketOf_eq_zero_of_notMem_map key hT,
    bucketOf_eq_zero_of_notMem_map key hM, tsub_zero, add_zero]

/-- Frame locality phrased over the combined delta footprint `(T + M).map key`. -/
theorem bucketOf_step_unchanged_of_notMem_delta (key : α → K) (k : K) (S T M : Multiset α)
    (hk : k ∉ (T + M).map key) :
    bucketOf key k (S - T + M) = bucketOf key k S := by
  rw [Multiset.map_add, Multiset.mem_add, not_or] at hk
  exact bucketOf_step_unchanged key k S T M hk.1 hk.2

/-- Frame locality phrased elementwise over atoms in `T + M`. -/
theorem bucketOf_step_unchanged_of_forall_ne (key : α → K) (k : K) (S T M : Multiset α)
    (hk : ∀ a ∈ T + M, key a ≠ k) :
    bucketOf key k (S - T + M) = bucketOf key k S := by
  refine bucketOf_step_unchanged_of_notMem_delta key k S T M ?_
  intro hmem
  rcases Multiset.mem_map.mp hmem with ⟨a, ha, hak⟩
  exact hk a ha hak

/-- General `k`-ary equi-join bucket soundness and completeness: a multiset pattern instance `P`
whose atoms all share key `k` occurs in `S` iff it occurs in `bucketOf key k S`. -/
theorem sub_of_all_key_eq_iff_bucket (key : α → K) (k : K) {P S : Multiset α}
    (hP : ∀ a ∈ P, key a = k) :
    P ≤ S ↔ P ≤ bucketOf key k S := by
  constructor
  · intro hPS
    rw [Multiset.le_iff_count]
    intro a
    by_cases hk : key a = k
    · rw [count_bucketOf_eq key hk]
      exact Multiset.le_iff_count.mp hPS a
    · have ha : a ∉ P := fun hmem => hk (hP a hmem)
      rw [Multiset.count_eq_zero_of_notMem ha]
      exact Nat.zero_le _
  · intro hPB
    exact hPB.trans (bucketOf_le key k S)

/-- Binary equi-join bucket soundness and completeness: for any two atoms `a, b` with the same key
(whether distinct or identical with multiplicity `≥ 2`), `{a, b} ≤ S` iff `{a, b}` occurs in
`bucketOf key (key a) S`. -/
theorem pair_mem_same_key_iff_bucket (key : α → K) {a b : α} (hab : key a = key b)
    (S : Multiset α) :
    ({a, b} : Multiset α) ≤ S ↔ ({a, b} : Multiset α) ≤ bucketOf key (key a) S := by
  refine sub_of_all_key_eq_iff_bucket key (key a) ?_
  intro x hx
  change x ∈ a ::ₘ ({b} : Multiset α) at hx
  rcases Multiset.mem_cons.mp hx with rfl | hxb
  · rfl
  · rw [Multiset.mem_singleton.mp hxb]
    exact hab.symm

/-- Ready-key change localization: if a single-bucket readiness predicate flips truth value across
`S - T + M`, then the key `k` must belong to the delta footprint `(T + M).map key`. -/
theorem ready_key_change_in_delta (key : α → K) (Ready : Multiset α → Prop) (k : K)
    (S T M : Multiset α)
    (hflip : Ready (bucketOf key k S) ↔ ¬ Ready (bucketOf key k (S - T + M))) :
    k ∈ (T + M).map key := by
  by_contra hnot
  rw [bucketOf_step_unchanged_of_notMem_delta key k S T M hnot] at hflip
  exact iff_not_self hflip

/-- One-sided ready-key localization: a bucket that becomes ready after `S - T + M` must lie in
`(T + M).map key`. -/
theorem ready_key_became_ready_in_delta (key : α → K) (Ready : Multiset α → Prop) (k : K)
    (S T M : Multiset α)
    (hbefore : ¬ Ready (bucketOf key k S))
    (hafter : Ready (bucketOf key k (S - T + M))) :
    k ∈ (T + M).map key := by
  by_contra hnot
  rw [bucketOf_step_unchanged_of_notMem_delta key k S T M hnot] at hafter
  exact hbefore hafter

/-- One-sided ready-key localization: a bucket that stops being ready after `S - T + M` must lie
in `(T + M).map key`. -/
theorem ready_key_lost_ready_in_delta (key : α → K) (Ready : Multiset α → Prop) (k : K)
    (S T M : Multiset α)
    (hbefore : Ready (bucketOf key k S))
    (hafter : ¬ Ready (bucketOf key k (S - T + M))) :
    k ∈ (T + M).map key := by
  by_contra hnot
  rw [bucketOf_step_unchanged_of_notMem_delta key k S T M hnot] at hafter
  exact hafter hbefore

end KeyBuckets

section CommutingWaves

variable {α : Type*}

/-- A guarded positive multiset rewrite step: consumes `take`, requires distinct co-occurring
witnesses `read` alongside `take`, and produces `make`. -/
structure PosStep (α : Type*) where
  take : Multiset α
  read : Multiset α
  make : Multiset α

/-- Distinct-occurrence enabling condition: `st.take` and `st.read` jointly fit in `S`. -/
def Enabled (S : Multiset α) (st : PosStep α) : Prop :=
  st.take + st.read ≤ S

/-- Joint independence of two steps at `S`: both consumed multisets fit simultaneously in `S`
alongside either step's read guard. -/
def Independent (S : Multiset α) (st₁ st₂ : PosStep α) : Prop :=
  st₁.take + st₂.take + st₁.read ≤ S ∧ st₁.take + st₂.take + st₂.read ≤ S

/-- Total consumed multiset of a list of rewrite steps. -/
def waveTake (ws : List (PosStep α)) : Multiset α :=
  (ws.map PosStep.take).sum

/-- Total produced multiset of a list of rewrite steps. -/
def waveMake (ws : List (PosStep α)) : Multiset α :=
  (ws.map PosStep.make).sum

/-- A list of rewrite steps is a clash-free wave at `S` when all consumptions fit simultaneously
in `S` together with every step's read guard. -/
def ClashFreeWave (S : Multiset α) (ws : List (PosStep α)) : Prop :=
  ∀ st ∈ ws, waveTake ws + st.read ≤ S

theorem take_le_of_enabled {S : Multiset α} {st : PosStep α} (h : Enabled S st) :
    st.take ≤ S :=
  le_trans (Multiset.le_add_right _ _) h

theorem read_le_of_enabled {S : Multiset α} {st : PosStep α} (h : Enabled S st) :
    st.read ≤ S :=
  le_trans (Multiset.le_add_left _ _) h

theorem enabled_of_le {S₁ S₂ : Multiset α} {st : PosStep α}
    (h : Enabled S₁ st) (hle : S₁ ≤ S₂) : Enabled S₂ st :=
  le_trans h hle

/-- Symmetry of step independence. -/
theorem independent_symm {S : Multiset α} {st₁ st₂ : PosStep α}
    (h : Independent S st₁ st₂) : Independent S st₂ st₁ := by
  refine ⟨?_, ?_⟩
  · simpa [add_comm] using h.2
  · simpa [add_comm] using h.1

theorem takes_le_of_independent {S : Multiset α} {st₁ st₂ : PosStep α}
    (h : Independent S st₁ st₂) : st₁.take + st₂.take ≤ S :=
  le_trans (Multiset.le_add_right _ _) h.1

theorem enabled_left_of_independent {S : Multiset α} {st₁ st₂ : PosStep α}
    (h : Independent S st₁ st₂) : Enabled S st₁ :=
  le_trans (add_le_add_left (Multiset.le_add_right st₁.take st₂.take) st₁.read) h.1

theorem enabled_right_of_independent {S : Multiset α} {st₁ st₂ : PosStep α}
    (h : Independent S st₁ st₂) : Enabled S st₂ :=
  enabled_left_of_independent (independent_symm h)

@[simp]
theorem waveTake_nil : waveTake ([] : List (PosStep α)) = 0 := rfl

@[simp]
theorem waveTake_cons (st : PosStep α) (ws : List (PosStep α)) :
    waveTake (st :: ws) = st.take + waveTake ws := rfl

@[simp]
theorem waveMake_nil : waveMake ([] : List (PosStep α)) = 0 := rfl

@[simp]
theorem waveMake_cons (st : PosStep α) (ws : List (PosStep α)) :
    waveMake (st :: ws) = st.make + waveMake ws := rfl

theorem waveTake_perm {ws₁ ws₂ : List (PosStep α)} (hp : ws₁.Perm ws₂) :
    waveTake ws₁ = waveTake ws₂ :=
  (hp.map PosStep.take).sum_eq

theorem waveMake_perm {ws₁ ws₂ : List (PosStep α)} (hp : ws₁.Perm ws₂) :
    waveMake ws₁ = waveMake ws₂ :=
  (hp.map PosStep.make).sum_eq

theorem waveTake_le_of_clashFreeWave {S : Multiset α} {ws : List (PosStep α)}
    (hw : ClashFreeWave S ws) : waveTake ws ≤ S := by
  cases ws with
  | nil => exact Multiset.zero_le S
  | cons st ws =>
    exact le_trans (Multiset.le_add_right _ _) (hw st List.mem_cons_self)

theorem clashFreeWave_of_perm {S : Multiset α} {ws₁ ws₂ : List (PosStep α)}
    (hp : ws₁.Perm ws₂) (hw : ClashFreeWave S ws₁) : ClashFreeWave S ws₂ := by
  intro st hmem
  rw [waveTake_perm hp.symm]
  exact hw st (hp.mem_iff.mpr hmem)

/-- Pure linear specialization: when every step has empty `read`, fitting `waveTake ws ≤ S`
suffices for a clash-free wave. -/
theorem clashFreeWave_of_linear {S : Multiset α} {ws : List (PosStep α)}
    (hread : ∀ st ∈ ws, st.read = 0) (htake : waveTake ws ≤ S) :
    ClashFreeWave S ws := by
  intro st hmem
  rw [hread st hmem, add_zero]
  exact htake

/-- Two-element clash-free waves coincide exactly with pairwise `Independent`. -/
theorem clashFreeWave_pair_iff (S : Multiset α) (st₁ st₂ : PosStep α) :
    ClashFreeWave S [st₁, st₂] ↔ Independent S st₁ st₂ := by
  constructor
  · intro hw
    refine ⟨?_, ?_⟩
    · simpa [waveTake] using hw st₁ (by simp)
    · simpa [waveTake] using hw st₂ (by simp)
  · rintro ⟨h1, h2⟩ st hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · simpa [waveTake] using h1
    · simpa [waveTake] using h2

variable [DecidableEq α]

/-- Apply a positive multiset rewrite step `S ↦ S - st.take + st.make`. -/
def applyStep (S : Multiset α) (st : PosStep α) : Multiset α :=
  S - st.take + st.make

/-- Sequential execution of a list of rewrite steps from left to right. -/
def applySteps (S : Multiset α) : List (PosStep α) → Multiset α
  | [] => S
  | st :: ws => applySteps (applyStep S st) ws

/-- Single-shot batch application of a wave `ws` to `S`. -/
def applyWave (S : Multiset α) (ws : List (PosStep α)) : Multiset α :=
  S - waveTake ws + waveMake ws

/-- Sequential enabledness of a list of rewrite steps starting from `S`. -/
def StepsEnabled (S : Multiset α) : List (PosStep α) → Prop
  | [] => True
  | st :: ws => Enabled S st ∧ StepsEnabled (applyStep S st) ws

/-- Core residual-subtraction law: when `T₁ + T₂ ≤ S`, the second consumption `T₂` is covered by
`S - T₁` and never subtracts from `M₁`. -/
theorem sub_add_sub_add_eq {S T₁ M₁ T₂ M₂ : Multiset α} (h : T₁ + T₂ ≤ S) :
    S - T₁ + M₁ - T₂ + M₂ = S - (T₁ + T₂) + (M₁ + M₂) := by
  refine Multiset.ext.mpr fun a => ?_
  have hle : T₁.count a + T₂.count a ≤ S.count a := by
    simpa [Multiset.count_add] using Multiset.le_iff_count.mp h a
  simp only [Multiset.count_add, Multiset.count_sub]
  omega

/-- Firing the left independent step leaves the right step enabled. -/
theorem enabled_after_independent_left {S : Multiset α} {st₁ st₂ : PosStep α}
    (h : Independent S st₁ st₂) : Enabled (applyStep S st₁) st₂ := by
  rw [Enabled, applyStep, Multiset.le_iff_count]
  intro a
  have hle : st₁.take.count a + st₂.take.count a + st₂.read.count a ≤ S.count a := by
    simpa [Multiset.count_add] using Multiset.le_iff_count.mp h.2 a
  simp only [Multiset.count_add, Multiset.count_sub]
  omega

/-- Firing the right independent step leaves the left step enabled. -/
theorem enabled_after_independent_right {S : Multiset α} {st₁ st₂ : PosStep α}
    (h : Independent S st₁ st₂) : Enabled (applyStep S st₂) st₁ :=
  enabled_after_independent_left (independent_symm h)

/-- Closed-form batch outcome of firing two independent steps in sequence. -/
theorem applyStep_applyStep_eq_of_independent {S : Multiset α} {st₁ st₂ : PosStep α}
    (h : Independent S st₁ st₂) :
    applyStep (applyStep S st₁) st₂ =
      S - (st₁.take + st₂.take) + (st₁.make + st₂.make) :=
  sub_add_sub_add_eq (takes_le_of_independent h)

/-- Exact diamond / commutation theorem for independent guarded multiset steps. -/
theorem applyStep_comm_of_independent {S : Multiset α} {st₁ st₂ : PosStep α}
    (h : Independent S st₁ st₂) :
    applyStep (applyStep S st₁) st₂ = applyStep (applyStep S st₂) st₁ := by
  rw [applyStep_applyStep_eq_of_independent h,
    applyStep_applyStep_eq_of_independent (independent_symm h),
    add_comm st₁.take st₂.take, add_comm st₁.make st₂.make]

@[simp]
theorem applySteps_nil (S : Multiset α) : applySteps S [] = S := rfl

@[simp]
theorem applySteps_cons (S : Multiset α) (st : PosStep α) (ws : List (PosStep α)) :
    applySteps S (st :: ws) = applySteps (applyStep S st) ws := rfl

theorem applySteps_append (S : Multiset α) (ws₁ ws₂ : List (PosStep α)) :
    applySteps S (ws₁ ++ ws₂) = applySteps (applySteps S ws₁) ws₂ := by
  induction ws₁ generalizing S with
  | nil => rfl
  | cons st ws₁ ih => exact ih (applyStep S st)

theorem applyWave_perm (S : Multiset α) {ws₁ ws₂ : List (PosStep α)} (hp : ws₁.Perm ws₂) :
    applyWave S ws₁ = applyWave S ws₂ := by
  rw [applyWave, applyWave, waveTake_perm hp, waveMake_perm hp]

/-- Firing the head step of a clash-free wave leaves the remaining tail clash-free. -/
theorem clashFreeWave_tail_after_head {S : Multiset α} {st : PosStep α} {ws : List (PosStep α)}
    (hw : ClashFreeWave S (st :: ws)) :
    ClashFreeWave (applyStep S st) ws := by
  intro st' hmem
  rw [applyStep, Multiset.le_iff_count]
  intro a
  have hle : st.take.count a + (waveTake ws).count a + st'.read.count a ≤ S.count a := by
    have h0 := hw st' (List.mem_cons_of_mem st hmem)
    simpa [waveTake, Multiset.count_add, add_assoc] using Multiset.le_iff_count.mp h0 a
  simp only [Multiset.count_add, Multiset.count_sub]
  omega

/-- Every clash-free wave is sequentially enabled from `S`. -/
theorem stepsEnabled_of_clashFreeWave {S : Multiset α} {ws : List (PosStep α)}
    (hw : ClashFreeWave S ws) : StepsEnabled S ws := by
  induction ws generalizing S with
  | nil => trivial
  | cons st ws ih =>
    refine ⟨?_, ih (clashFreeWave_tail_after_head hw)⟩
    rw [Enabled, Multiset.le_iff_count]
    intro a
    have h0 := hw st List.mem_cons_self
    have hle : st.take.count a + (waveTake ws).count a + st.read.count a ≤ S.count a := by
      simpa [waveTake, Multiset.count_add, add_assoc] using Multiset.le_iff_count.mp h0 a
    simp only [Multiset.count_add]
    omega

/-- Sequential execution of any clash-free wave equals the single-shot batch wave result
`S - waveTake ws + waveMake ws`. -/
theorem applySteps_eq_wave {S : Multiset α} {ws : List (PosStep α)}
    (hw : ClashFreeWave S ws) :
    applySteps S ws = applyWave S ws := by
  induction ws generalizing S with
  | nil =>
    simp [applySteps, applyWave]
  | cons st ws ih =>
    rw [applySteps_cons, ih (clashFreeWave_tail_after_head hw), applyWave, applyStep]
    have htake : st.take + waveTake ws ≤ S := by
      simpa [waveTake] using waveTake_le_of_clashFreeWave hw
    rw [sub_add_sub_add_eq htake]
    rfl

/-- Every permutation of a clash-free wave is sequentially enabled from `S`. -/
theorem stepsEnabled_of_clashFreeWave_perm {S : Multiset α} {ws ws' : List (PosStep α)}
    (hw : ClashFreeWave S ws) (hp : ws'.Perm ws) : StepsEnabled S ws' :=
  stepsEnabled_of_clashFreeWave (clashFreeWave_of_perm hp.symm hw)

/-- Every permutation of a clash-free wave reaches the exact batch wave outcome
`S - waveTake ws + waveMake ws`. -/
theorem applySteps_eq_wave_of_perm {S : Multiset α} {ws ws' : List (PosStep α)}
    (hw : ClashFreeWave S ws) (hp : ws'.Perm ws) :
    applySteps S ws' = applyWave S ws := by
  rw [applySteps_eq_wave (clashFreeWave_of_perm hp.symm hw), applyWave_perm S hp]

/-- Permutation invariance: every permutation of a clash-free wave reaches the exact same final
multiset. -/
theorem applySteps_perm_eq {S : Multiset α} {ws ws' : List (PosStep α)}
    (hw : ClashFreeWave S ws) (hp : ws'.Perm ws) :
    applySteps S ws' = applySteps S ws := by
  rw [applySteps_eq_wave_of_perm hw hp, applySteps_eq_wave hw]

/-- Incremental abelian hash update for a clash-free wave executed in any order. -/
theorem multisetHash_applySteps_of_clashFreeWave {G : Type*} [AddCommGroup G]
    (h : α → G) {S : Multiset α} {ws : List (PosStep α)} (hw : ClashFreeWave S ws) :
    multisetHash h (applySteps S ws) =
      multisetHash h S -
        (ws.map (fun st => multisetHash h st.take)).sum +
        (ws.map (fun st => multisetHash h st.make)).sum := by
  rw [applySteps_eq_wave hw, applyWave,
    multisetHash_step h (waveTake_le_of_clashFreeWave hw),
    waveTake, waveMake, multisetHash_list_sum, multisetHash_list_sum,
    List.map_map, List.map_map]
  rfl

/-- Incremental key-bucket update for a clash-free wave. -/
theorem bucketOf_applySteps_of_clashFreeWave {K : Type*} [DecidableEq K]
    (key : α → K) (k : K) {S : Multiset α} {ws : List (PosStep α)} (hw : ClashFreeWave S ws) :
    bucketOf key k (applySteps S ws) =
      bucketOf key k S - bucketOf key k (waveTake ws) + bucketOf key k (waveMake ws) := by
  rw [applySteps_eq_wave hw, applyWave, bucketOf_step]

/-- Frame locality across a full clash-free wave: untouched keys preserve their buckets. -/
theorem bucketOf_applySteps_unchanged {K : Type*} [DecidableEq K]
    (key : α → K) (k : K) {S : Multiset α} {ws : List (PosStep α)} (hw : ClashFreeWave S ws)
    (hT : k ∉ (waveTake ws).map key) (hM : k ∉ (waveMake ws).map key) :
    bucketOf key k (applySteps S ws) = bucketOf key k S := by
  rw [applySteps_eq_wave hw, applyWave, bucketOf_step_unchanged key k S _ _ hT hM]

end CommutingWaves

section Controls

/-- Negative control for Part 1: over `ZMod 2` (XOR / characteristic 2), every atom hash `h` maps
every duplicate pair `{a, a}` to the empty hash `0`, erasing multiplicity modulo 2. -/
theorem control_xor_cancels_duplicates {α : Type*} (h : α → ZMod 2) (a : α) :
    multisetHash h ({a, a} : Multiset α) = multisetHash h 0 := by
  have hpair : ({a, a} : Multiset α) = ({a} : Multiset α) + {a} := rfl
  rw [hpair, multisetHash_add_self_zmod2, multisetHash_zero]

/-- Positive contrast for Part 1: over `ZMod 65536`, modular addition distinguishes duplicate pairs
from the empty multiset whenever `2 * h a ≠ 0`, witnessed concretely on `{0, 0}`. -/
theorem control_add_distinguishes_duplicates :
    let h : ℕ → ZMod 65536 := fun n => (n : ZMod 65536) + 1
    (2 : ZMod 65536) * h 0 ≠ 0 ∧
      multisetHash h ({0, 0} : Multiset ℕ) ≠ multisetHash h 0 := by
  dsimp only
  have h2 : (2 : ZMod 65536) * ((0 : ZMod 65536) + 1) ≠ 0 := by decide
  exact ⟨h2, multisetHash_pair_ne_zero_zmod (fun n : ℕ => (n : ZMod 65536) + 1) h2⟩

/-- Positive control for Part 1: concrete incremental hash update and sound inequality rejection
over `ZMod 65536`. -/
theorem control_hash_step :
    let h : ℕ → ZMod 65536 := fun n => (n : ZMod 65536) + 10
    let S : Multiset ℕ := {1, 1, 2, 5}
    let T : Multiset ℕ := {1, 5}
    let M : Multiset ℕ := {4, 4}
    T ≤ S ∧
      multisetHash h (S - T + M) =
        multisetHash h S - multisetHash h T + multisetHash h M ∧
      multisetHash h (S - T + M) ≠ multisetHash h S ∧
      S - T + M ≠ S := by
  dsimp only
  have hT : ({1, 5} : Multiset ℕ) ≤ {1, 1, 2, 5} := by decide
  have hstep := multisetHash_step (fun n : ℕ => (n : ZMod 65536) + 10)
    (M := ({4, 4} : Multiset ℕ)) hT
  have hne_hash :
      multisetHash (fun n : ℕ => (n : ZMod 65536) + 10)
        (({1, 1, 2, 5} : Multiset ℕ) - {1, 5} + {4, 4}) ≠
      multisetHash (fun n : ℕ => (n : ZMod 65536) + 10) {1, 1, 2, 5} := by
    rw [hstep]
    simp only [multisetHash]
    decide
  exact ⟨hT, hstep, hne_hash, ne_of_multisetHash_ne hne_hash⟩

/-- Positive control for Part 2: updating keys `0 mod 3` leaves the `1 mod 3` bucket intact,
updates the `0 mod 3` bucket incrementally, and preserves both distinct-atom and duplicate-atom
same-key equi-join matches. -/
theorem control_bucket_locality :
    let key : ℕ → ℕ := fun n => n % 3
    let S : Multiset ℕ := {1, 3, 4, 6, 7}
    let T : Multiset ℕ := {3, 6}
    let M : Multiset ℕ := {9, 9}
    bucketOf key 1 (S - T + M) = bucketOf key 1 S ∧
      bucketOf key 1 (S - T + M) = {1, 4, 7} ∧
      bucketOf key 0 (S - T + M) = {9, 9} ∧
      ({1, 4} : Multiset ℕ) ≤ bucketOf key 1 (S - T + M) ∧
      ({9, 9} : Multiset ℕ) ≤ bucketOf key 0 (S - T + M) := by
  dsimp only
  have hloc : bucketOf (fun n => n % 3) 1 (({1, 3, 4, 6, 7} : Multiset ℕ) - {3, 6} + {9, 9}) =
      bucketOf (fun n => n % 3) 1 {1, 3, 4, 6, 7} :=
    bucketOf_step_unchanged (fun n => n % 3) 1 {1, 3, 4, 6, 7} {3, 6} {9, 9}
      (by decide) (by decide)
  refine ⟨hloc, ?_, by decide, ?_, by decide⟩
  · rw [hloc]
    decide
  · rw [hloc]
    exact (pair_mem_same_key_iff_bucket (fun n => n % 3) (a := 1) (b := 4) rfl
      {1, 3, 4, 6, 7}).mp (by decide)

/-- Negative control for Part 2: a cross-key pair `{1, 3}` occurs in `{1, 3}` yet fails to occur in
any single `mod 3` bucket, witnessing the necessity of the equi-join hypothesis `key a = key b`. -/
theorem control_bucket_cross_key_not_in_single_bucket :
    let key : ℕ → ℕ := fun n => n % 3
    let S : Multiset ℕ := {1, 3}
    ({1, 3} : Multiset ℕ) ≤ S ∧
      ¬ ({1, 3} : Multiset ℕ) ≤ bucketOf key (key 1) S ∧
      ¬ ({1, 3} : Multiset ℕ) ≤ bucketOf key (key 3) S := by
  refine ⟨by decide, by decide, by decide⟩

/-- Negative control for Part 3: two steps competing for the same single atom `{0}` are each
individually enabled, fail `Independent`, mutually disable each other, and produce distinct
outcomes `{1} ≠ {2}`. -/
theorem control_contention_not_commute :
    let S : Multiset ℕ := {0}
    let st₁ : PosStep ℕ := ⟨{0}, 0, {1}⟩
    let st₂ : PosStep ℕ := ⟨{0}, 0, {2}⟩
    Enabled S st₁ ∧
      Enabled S st₂ ∧
      ¬ Independent S st₁ st₂ ∧
      ¬ Enabled (applyStep S st₁) st₂ ∧
      ¬ Enabled (applyStep S st₂) st₁ ∧
      applyStep S st₁ ≠ applyStep S st₂ := by
  dsimp only [Enabled, Independent, applyStep]
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide⟩
  intro h
  exact absurd h.1 (by decide)

/-- Negative control for Part 3: a reader `⟨0, {0}, {1}⟩` and a consumer `⟨{0}, 0, {2}⟩` on a
single copy `S = {0}` violate `Independent`; firing the consumer disables the reader, whereas
firing the reader first allows both to run and reach `{1, 2} ≠ {2}`. -/
theorem control_read_conflict_breaks_independence :
    let S : Multiset ℕ := {0}
    let stRead : PosStep ℕ := ⟨0, {0}, {1}⟩
    let stTake : PosStep ℕ := ⟨{0}, 0, {2}⟩
    Enabled S stRead ∧
      Enabled S stTake ∧
      ¬ Independent S stRead stTake ∧
      ¬ Enabled (applyStep S stTake) stRead ∧
      Enabled (applyStep S stRead) stTake ∧
      applyStep (applyStep S stRead) stTake = ({1, 2} : Multiset ℕ) ∧
      applyStep S stTake = ({2} : Multiset ℕ) ∧
      applyStep (applyStep S stRead) stTake ≠ applyStep S stTake := by
  dsimp only [Enabled, Independent, applyStep]
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩
  intro h
  exact absurd h.1 (by decide)

/-- Positive control for Part 3: a nontrivial 3-step clash-free wave with both consumptions and
reads (including two copies of `0`, one consumed and one read) is sequentially enabled in distinct
permutation orders and converges to the exact batch wave result `{0, 5, 10, 20, 30}`. -/
theorem control_positive_wave_commutes :
    let S : Multiset ℕ := {0, 0, 1, 5}
    let st₁ : PosStep ℕ := ⟨{0}, 0, {10}⟩
    let st₂ : PosStep ℕ := ⟨0, {0}, {20}⟩
    let st₃ : PosStep ℕ := ⟨{1}, {5}, {30}⟩
    let ws : List (PosStep ℕ) := [st₁, st₂, st₃]
    let ws' : List (PosStep ℕ) := [st₃, st₁, st₂]
    ClashFreeWave S ws ∧
      StepsEnabled S ws ∧
      StepsEnabled S ws' ∧
      applySteps S ws = applySteps S ws' ∧
      applySteps S ws = applyWave S ws ∧
      applyWave S ws = ({0, 5, 10, 20, 30} : Multiset ℕ) := by
  dsimp only
  let S : Multiset ℕ := {0, 0, 1, 5}
  let st₁ : PosStep ℕ := ⟨{0}, 0, {10}⟩
  let st₂ : PosStep ℕ := ⟨0, {0}, {20}⟩
  let st₃ : PosStep ℕ := ⟨{1}, {5}, {30}⟩
  let ws : List (PosStep ℕ) := [st₁, st₂, st₃]
  let ws' : List (PosStep ℕ) := [st₃, st₁, st₂]
  have hw : ClashFreeWave S ws := by
    intro st hmem
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · change ({0} + (0 + ({1} + 0)) + 0 : Multiset ℕ) ≤ {0, 0, 1, 5}
      decide
    · change ({0} + (0 + ({1} + 0)) + {0} : Multiset ℕ) ≤ {0, 0, 1, 5}
      decide
    · change ({0} + (0 + ({1} + 0)) + {5} : Multiset ℕ) ≤ {0, 0, 1, 5}
      decide
  have hp : ws'.Perm ws := by
    have h1 : [st₃, st₁, st₂].Perm [st₁, st₃, st₂] := List.Perm.swap st₁ st₃ [st₂]
    have h2 : [st₁, st₃, st₂].Perm [st₁, st₂, st₃] := List.Perm.cons st₁ (List.Perm.swap st₂ st₃ [])
    exact h1.trans h2
  refine ⟨hw, stepsEnabled_of_clashFreeWave hw, stepsEnabled_of_clashFreeWave_perm hw hp,
    (applySteps_perm_eq hw hp).symm, applySteps_eq_wave hw, ?_⟩
  change ({0, 0, 1, 5} : Multiset ℕ) - ({0} + (0 + ({1} + 0))) + ({10} + ({20} + ({30} + 0))) =
    {0, 5, 10, 20, 30}
  decide

end Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.MultisetIncrementalState
