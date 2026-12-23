module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.List.Dedup
public import Mathlib.Order.Setoid.Basic
public import Mettapedia.GSLT.Dynamics.MemoizationObserver
public import Mettapedia.GSLT.Dynamics.CacheCoherence
public import Mettapedia.GSLT.Memo.ReuseEconomics
public import Mettapedia.GSLT.Weighting.Keys
public import Mettapedia.OSLF.Syntax.NominalControls

/-!
# Quotient Keys, Content Addressing, and Reuse Economics

This module separates three questions that are often conflated in discussions of
content addressing:

1. **Semantic exactness (kernel characterization).** Reusing
   `Mettapedia.GSLT.Dynamics.MemoizationObserver.SoundKey`, a key `key : X → K`
   is sound for every observer respecting an equivalence `s : Setoid X` if and
   only if `Setoid.ker key ≤ s` (`soundKey_for_all_respecting_iff`). Requiring
   in addition that `key` identify all `s`-equivalent inputs holds if and only if
   `s = Setoid.ker key` (`exact_quotient_key_iff`), equivalently unique injective
   factorization through `Quotient s` (`ker_eq_iff_unique_injective_factor`).
   That is a kernel characterization of exact quotient keys, **not** a cost
   optimality theorem. We bridge it to table coherence and reuse
   (`MemoizationObserver.Coherent`, `MemoizationObserver.Reused`), rule-key
   partitions (`Mettapedia.GSLT.Weighting.Partition`), and mutable-store
   observations (`Mettapedia.GSLT.Dynamics.CacheCoherence.ReadsDetermine`), where
   canonicalizing a query alone does not track store mutations unless paired
   with captured readings.
2. **Fixed-size hash collision obstruction.** By general finite pigeonhole on any
   `[Fintype K]`, whenever `s` has at least `Fintype.card K + 1` distinct
   classes, no map `h : X → K` satisfies `Setoid.ker h ≤ s`
   (`finite_hash_not_sound_of_more_classes`), and a memo table keyed solely by
   `h` returns a wrong answer on a concrete two-input sequence
   (`finite_hash_exists_wrong_answer`). Fixed-width digests (such as 256-bit
   cryptographic hashes) therefore belong as transport or bucket commitments
   paired with exact canonical-key or structural equality, not as standalone
   lossless keys (`ker_digestOfCanon_eq`).
3. **Cost-model break-even economics.** Built directly on
   `Mettapedia.GSLT.Memo.ReuseEconomics.Interval` and
   `ReuseEconomics.BlackBox.optimal_count`, we price uncached evaluation
   (`plainCost`), raw-key caching (`rawCacheCost`), and canonical quotient-key
   caching (`canonCacheCost`) over a finite known query trace `xs : List X`
   under stated unit costs and no capacity eviction. Canonicalization is **not**
   unconditionally cheapest: with equal lookup costs, canonical caching strictly
   beats raw caching if and only if total canonicalization work is strictly less
   than the cold-miss savings from collapsing equivalent spellings,
   `n * canonCost < (dRaw - dQuot) * (recompute + insertOverhead)`
   (`canonCache_beats_rawCache_iff`), and raw caching strictly wins whenever no
   collapse occurs and canonicalization has positive cost
   (`rawCache_beats_canonCache_when_no_collapse`).
4. **Nominal α-equivalence instantiation.** Reusing
   `Mettapedia.OSLF.Binding.Nominal` (`Raw`, `AlphaEq`, `Raw.toNative`, and
   `Controls`), we prove exactness of `Raw.toNative` on scoped raw terms for any
   binding signature, construct a computable exact canonical key on all terms of
   `Controls.lamSig`, and exhibit concrete workloads showing both regimes
   (canonical caching winning and raw caching winning), a no-collapse control,
   shadowing/open-term controls, and the general finite-hash obstruction.

Scope note: the cost comparisons apply to a finite known trace with fixed per-hit
and per-miss unit costs and unbounded table capacity (matching
`ReuseEconomics`); they make no claim about unknown online demand or capacity
eviction policies.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.CoalitionLogic.QuotientKeyEconomics

open Mettapedia.GSLT.Dynamics.MemoizationObserver
open Mettapedia.GSLT.Dynamics.CacheCoherence
open Mettapedia.GSLT.Memo
open Mettapedia.GSLT.Weighting
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (EquationInvariant)

universe uX uK uO uH

/-! ## 1. Kernel Soundness and Invariant-Observer Factorization -/

/-- An observer `obs : X → O` respects an equivalence `s : Setoid X` when
`s`-equivalent inputs produce equal observations. -/
def RespectsEquiv {X : Type uX} {O : Type uO} (s : Setoid X) (obs : X → O) : Prop :=
  ∀ x y, s.r x y → obs x = obs y

theorem respectsEquiv_iff_le_ker {X : Type uX} {O : Type uO}
    (s : Setoid X) (obs : X → O) :
    RespectsEquiv s obs ↔ s ≤ Setoid.ker obs :=
  Iff.rfl

theorem soundKey_iff_ker_le_ker {X : Type uX} {K : Type uK} {O : Type uO}
    (key : X → K) (obs : X → O) :
    SoundKey key obs ↔ Setoid.ker key ≤ Setoid.ker obs :=
  Iff.rfl

/-- Universe-polymorphic soundness transfer: any key whose kernel refines `s`
serves every `s`-respecting observer in any output universe. -/
theorem soundKey_of_ker_le {X : Type uX} {K : Type uK} {O : Type uO}
    {s : Setoid X} {key : X → K} {obs : X → O}
    (hker : Setoid.ker key ≤ s) (hobs : RespectsEquiv s obs) :
    SoundKey key obs :=
  fun x y hxy => hobs x y (hker hxy)

/-- The quotient projection `Quotient.mk s` is the universal `s`-respecting
observer: serving it is equivalent to `Setoid.ker key ≤ s`. -/
theorem soundKey_quotientMk_iff {X : Type uX} {K : Type uK}
    (s : Setoid X) (key : X → K) :
    SoundKey key (Quotient.mk s) ↔ Setoid.ker key ≤ s := by
  constructor
  · intro hs x y hxy
    exact Quotient.exact (hs x y hxy)
  · intro hker
    exact soundKey_of_ker_le hker (fun _ _ h => Quotient.sound h)

/-- **Kernel soundness characterization**: `key` satisfies
`MemoizationObserver.SoundKey key obs` for every `s`-respecting observer `obs`
if and only if `Setoid.ker key ≤ s`. -/
theorem soundKey_for_all_respecting_iff {X : Type uX} {K : Type uK}
    (s : Setoid X) (key : X → K) :
    (∀ (O : Type uX) (obs : X → O), RespectsEquiv s obs → SoundKey key obs) ↔
      Setoid.ker key ≤ s := by
  constructor
  · intro hall
    exact (soundKey_quotientMk_iff s key).mp
      (hall (Quotient s) (Quotient.mk s) (fun _ _ h => Quotient.sound h))
  · intro hker _ obs hobs
    exact soundKey_of_ker_le hker hobs

/-- **Exact quotient key characterization**: `key` serves every `s`-respecting
observer and identifies all `s`-equivalent inputs if and only if
`s = Setoid.ker key`. This characterizes semantic exactness of a key; whether
computing `key` lowers execution cost is governed by Section 3. -/
theorem exact_quotient_key_iff {X : Type uX} {K : Type uK}
    (s : Setoid X) (key : X → K) :
    ((∀ (O : Type uX) (obs : X → O), RespectsEquiv s obs → SoundKey key obs) ∧
        RespectsEquiv s key) ↔
      s = Setoid.ker key := by
  rw [soundKey_for_all_respecting_iff, respectsEquiv_iff_le_ker]
  constructor
  · rintro ⟨hker, hle⟩
    exact le_antisymm hle hker
  · rintro rfl
    exact ⟨le_rfl, le_rfl⟩

/-- `s = Setoid.ker key` is equivalent to unique injective factorization of `key`
through `Quotient.mk s`. -/
theorem ker_eq_iff_unique_injective_factor {X : Type uX} {K : Type uK}
    (s : Setoid X) (key : X → K) :
    s = Setoid.ker key ↔
      ∃! kbar : Quotient s → K, Function.Injective kbar ∧ key = kbar ∘ Quotient.mk s := by
  constructor
  · intro hEq
    have hcomp : RespectsEquiv s key := fun x y h => by
      rw [hEq] at h
      exact h
    have hsound : Setoid.ker key ≤ s := by
      rw [hEq]
    refine ⟨Quotient.lift key hcomp, ⟨?_, rfl⟩, ?_⟩
    · intro q₁ q₂ hq
      refine Quotient.inductionOn₂ q₁ q₂ (fun x y h => ?_) hq
      exact Quotient.sound (hsound h)
    · rintro kbar' ⟨_, hfac⟩
      funext q
      refine Quotient.inductionOn q fun x => ?_
      exact (congrFun hfac x).symm
  · rintro ⟨kbar, ⟨hinj, hfac⟩, _⟩
    apply Setoid.ext
    intro x y
    constructor
    · intro hrel
      change key x = key y
      have hq : Quotient.mk s x = Quotient.mk s y := Quotient.sound hrel
      have hk := congrArg kbar hq
      simpa [hfac] using hk
    · intro hkey
      change key x = key y at hkey
      have hq : kbar (Quotient.mk s x) = kbar (Quotient.mk s y) := by
        simpa [hfac] using hkey
      exact Quotient.exact (hinj hq)

/-! ### Bridges to `MemoizationObserver`, `GSLT.Weighting.Partition`, and `CacheCoherence` -/

/-- Any store step preserves coherence for every `s`-respecting observer once
`Setoid.ker key ≤ s`. -/
theorem coherent_store_of_ker_le {X : Type uX} {K : Type uK} {O : Type uO}
    [DecidableEq K] {s : Setoid X} {key : X → K} {obs : X → O} {table : Table K O}
    (hker : Setoid.ker key ≤ s) (hobs : RespectsEquiv s obs)
    (hcoh : Coherent key obs table) (x : X) :
    Coherent key obs (store key obs table x) :=
  coherent_store_of_soundKey (soundKey_of_ker_le hker hobs) hcoh x

/-- Every table built from `Table.empty` along a list of inputs is coherent for
every `s`-respecting observer whenever `Setoid.ker key ≤ s`. -/
theorem coherent_foldl_store_of_ker_le {X : Type uX} {K : Type uK} {O : Type uO}
    [DecidableEq K] {s : Setoid X} {key : X → K} {obs : X → O}
    (hker : Setoid.ker key ≤ s) (hobs : RespectsEquiv s obs) (inputs : List X) :
    Coherent key obs (inputs.foldl (store key obs) Table.empty) :=
  coherent_foldl_store_of_soundKey (soundKey_of_ker_le hker hobs) inputs

/-- A coherent table for `(key, obs)` returns the exact observation of every
`s`-equivalent representative. -/
theorem lookupOrCompute_eq_of_coherent_ker_le {X : Type uX} {K : Type uK} {O : Type uO}
    {s : Setoid X} {key : X → K} {obs : X → O} {table : Table K O}
    (hobs : RespectsEquiv s obs) (hcoh : Coherent key obs table)
    {x y : X} (hrel : s.r x y) :
    lookupOrCompute key obs table x = obs y := by
  rw [lookupOrCompute_eq_obs hcoh x, hobs x y hrel]

/-- If `s ≤ Setoid.ker key`, storing `x` turns every `s`-equivalent input `y`
into a cache hit (`MemoizationObserver.Reused`). -/
theorem reused_of_equiv_of_le_ker {X : Type uX} {K : Type uK} {O : Type uO}
    [DecidableEq K] {s : Setoid X} {key : X → K} {obs : X → O} {table : Table K O}
    (hle : s ≤ Setoid.ker key) {x y : X} (hrel : s.r x y) :
    Reused key (store key obs table x) y := by
  have hk : key y = key x := (hle hrel).symm
  unfold Reused
  rw [hk, store_key]
  rfl

/-- Contrast for raw syntactic keys (`id`): distinct raw spellings miss in the
single-entry store even when they are semantically equivalent. -/
theorem not_reused_id_of_ne {X : Type uX} {O : Type uO} [DecidableEq X]
    {obs : X → O} {x y : X} (hne : x ≠ y) :
    ¬ Reused (id : X → X) (store id obs Table.empty x) y := by
  simp [Reused, store, Table.empty, hne.symm]

/-- Any key `key : X → K` induces a `GSLT.Weighting.Partition` of any domain
predicate `lhs : X → Prop` via `Partition.of_classify`. -/
theorem keyPartition {X : Type uX} {K : Type uK} (lhs : X → Prop) (key : X → K) :
    Partition lhs (fun k x => ∃ _ : lhs x, key x = k) :=
  Partition.of_classify (lhs := lhs) (fun r => key r.val)

/-- On the total domain `⊤`, the cells of `keyPartition` are invariant under `s`
if and only if `s ≤ Setoid.ker key`. -/
theorem keyPartition_top_invariant_iff {X : Type uX} {K : Type uK}
    (s : Setoid X) (key : X → K) :
    (∀ k x y, s.r x y →
        ((∃ _ : (⊤ : X → Prop) x, key x = k) ↔ (∃ _ : (⊤ : X → Prop) y, key y = k))) ↔
      s ≤ Setoid.ker key := by
  constructor
  · intro hinv x y hrel
    exact ((hinv (key x) x y hrel).mp ⟨trivial, rfl⟩).2.symm
  · intro hle k x y hrel
    have hk : key x = key y := hle hrel
    constructor
    · rintro ⟨_, hx⟩
      exact ⟨trivial, hk.symm.trans hx⟩
    · rintro ⟨_, hy⟩
      exact ⟨trivial, hk.trans hy⟩

/-- For any GSLT `S`, a key that respects `S.Equiv` makes every cell of
`keyPartition ⊤ key` an `EquationInvariant` predicate. -/
theorem gslt_keyPartition_equationInvariant {K : Type uK}
    (S : Mettapedia.GSLT.GSLT.{uX}) (key : S.Term → K)
    (hinv : ∀ a b, S.Equiv a b → key a = key b) (k : K) :
    EquationInvariant S (fun x => ∃ _ : (⊤ : S.Term → Prop) x, key x = k) := by
  intro a b hab
  have hk := hinv a b hab
  constructor
  · rintro ⟨_, ha⟩
    exact ⟨trivial, hk.symm.trans ha⟩
  · rintro ⟨_, hb⟩
    exact ⟨trivial, hk.trans hb⟩

section MutableStores

open Mettapedia.Machines

variable {Dep Reading Query Answer K : Type} [DecidableEq Dep]

/-- Quotient-keyed reading key for a store-dependent observation: pairs a
canonical query key with the consulted stores and their captured readings. -/
def quotientReadingKey (canon : Query → K)
    (consults : RevisionEnvironment Dep Reading → Query → List Dep)
    (point : RevisionEnvironment Dep Reading × Query) : K × List Dep × List Reading :=
  (canon point.2, consults point.1 point.2, (consults point.1 point.2).map point.1.current)

/-- **Where quotient keys meet mutable stores (`CacheCoherence`)**: when an
observation depends on mutable stores, canonicalizing the query is sound when
paired with the consulted store readings, provided `authorized env` and
`consults env` respect the query equivalence `s` and `ReadsDetermine` holds. -/
theorem soundKey_quotientReadingKey
    {s : Setoid Query} {canon : Query → K}
    {authorized : RevisionEnvironment Dep Reading → Query → Answer}
    {consults : RevisionEnvironment Dep Reading → Query → List Dep}
    (hker : Setoid.ker canon ≤ s)
    (determines : ReadsDetermine authorized consults)
    (hauth : ∀ env, RespectsEquiv s (authorized env))
    (hcons : ∀ env, RespectsEquiv s (consults env)) :
    SoundKey (quotientReadingKey canon consults) (fun point => authorized point.1 point.2) := by
  rintro ⟨first, q₁⟩ ⟨second, q₂⟩ hsame
  simp only [quotientReadingKey, Prod.mk.injEq] at hsame
  obtain ⟨hcanon, hstores, hreadings⟩ := hsame
  have hrel : s.r q₁ q₂ := hker hcanon
  have hconsFirst : consults first q₁ = consults first q₂ := hcons first q₁ q₂ hrel
  have hstores' : consults first q₂ = consults second q₂ := hconsFirst.symm.trans hstores
  rw [hconsFirst, hstores'] at hreadings
  have hagrees : RevisionEnvironment.AgreesOn (consults second q₂).toFinset first second := by
    intro dep hdep
    exact List.map_inj_left.mp hreadings dep (List.mem_toFinset.mp hdep)
  calc
    authorized first q₁ = authorized first q₂ := hauth first q₁ q₂ hrel
    _ = authorized second q₂ := determines second first q₂ hagrees

/-- Negative control for mutable stores: a key that retains only the canonical
query (forgetting store readings) is unsound for a store-dependent observation. -/
theorem queryOnlyKey_unsound_for_mutable_store :
    ¬ SoundKey (fun point : RevisionEnvironment Unit Bool × Unit => point.2)
      (fun point => point.1.current point.2) := by
  intro hsound
  have h := hsound (⟨fun _ => false⟩, ()) (⟨fun _ => true⟩, ()) rfl
  simp at h

end MutableStores

/-! ## 2. Fixed-Size Hash Collision Obstruction -/

/-- **General pigeonhole collision**: if an equivalence `s` has at least
`Fintype.card K + 1` pairwise inequivalent representatives, then every map
`h : X → K` collides on two `s`-inequivalent inputs. -/
theorem finite_hash_collision_of_more_classes {X : Type uX} {K : Type uK} [Fintype K]
    (s : Setoid X) (rep : Fin (Fintype.card K + 1) → X)
    (hsep : ∀ i j, i ≠ j → ¬ s.r (rep i) (rep j)) (h : X → K) :
    ∃ x y, h x = h y ∧ ¬ s.r x y := by
  have hlt : Fintype.card K < Fintype.card (Fin (Fintype.card K + 1)) := by
    simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (h ∘ rep) hlt
  exact ⟨rep i, rep j, heq, hsep i j hij⟩

/-- **Fixed-size hash obstruction**: for any finite digest space `[Fintype K]`,
whenever `s` has at least `Fintype.card K + 1` pairwise inequivalent inputs,
no hash `h : X → K` satisfies `Setoid.ker h ≤ s`, and hence `h` fails
`MemoizationObserver.SoundKey h (Quotient.mk s)`.

Consequently, fixed-width digests (such as 256-bit cryptographic hashes) cannot
serve as standalone lossless memoization keys on unbounded term or theory spaces;
they act as transport or bucket commitments paired with exact canonical key
comparison or structural verification. -/
theorem finite_hash_not_sound_of_more_classes {X : Type uX} {K : Type uK} [Fintype K]
    (s : Setoid X) (rep : Fin (Fintype.card K + 1) → X)
    (hsep : ∀ i j, i ≠ j → ¬ s.r (rep i) (rep j)) (h : X → K) :
    ¬ (Setoid.ker h ≤ s) ∧ ¬ SoundKey h (Quotient.mk s) := by
  obtain ⟨x, y, heq, hns⟩ := finite_hash_collision_of_more_classes s rep hsep h
  have hnotker : ¬ (Setoid.ker h ≤ s) := fun hle => hns (hle heq)
  exact ⟨hnotker, fun hs => hnotker ((soundKey_quotientMk_iff s h).mp hs)⟩

/-- Operational witness of the hash obstruction: for any finite digest space `K`
with `DecidableEq`, a memo table keyed solely by `h : X → K` returns a wrong
quotient answer on a concrete two-input sequence. -/
theorem finite_hash_exists_wrong_answer {X : Type uX} {K : Type uK}
    [Fintype K] [DecidableEq K] (s : Setoid X) (rep : Fin (Fintype.card K + 1) → X)
    (hsep : ∀ i j, i ≠ j → ¬ s.r (rep i) (rep j)) (h : X → K) :
    ∃ x y,
      lookupOrCompute h (Quotient.mk s) (store h (Quotient.mk s) Table.empty x) y ≠
        Quotient.mk s y :=
  exists_wrong_answer_of_not_soundKey
    (finite_hash_not_sound_of_more_classes s rep hsep h).2

/-- Pairing any hash `h` with a canonical key `canon` (bucket lookup followed by
exact canonical comparison) refines `Setoid.ker canon`, preserving soundness. -/
theorem ker_hashPairedWithCanon_le {X : Type uX} {H : Type uH} {K : Type uK}
    (h : X → H) (canon : X → K) :
    Setoid.ker (fun x => (h x, canon x)) ≤ Setoid.ker canon := by
  intro x y hxy
  exact (Prod.mk.inj hxy).2

/-- When the digest is computed from the canonical key (`digest ∘ canon`),
pairing digest and canonical key preserves the exact quotient kernel: fixed-size
digests serve safely as index/transport commitments without losing either
soundness or canonical reuse. -/
theorem ker_digestOfCanon_eq {X : Type uX} {H : Type uH} {K : Type uK}
    (digest : K → H) (canon : X → K) :
    Setoid.ker (fun x => (digest (canon x), canon x)) = Setoid.ker canon := by
  apply Setoid.ext
  intro x y
  constructor
  · intro hxy
    exact (Prod.mk.inj hxy).2
  · intro hxy
    change canon x = canon y at hxy
    change (digest (canon x), canon x) = (digest (canon y), canon y)
    rw [hxy]

/-! ## 3. Cost Model for Canonicalization vs. Raw Syntactic Keys -/

/-- Unit costs for evaluating a finite query trace under uncached execution,
raw-key caching, or canonical quotient-key caching. -/
structure KeyPrices where
  recompute : ℕ
  canonCost : ℕ
  rawLookup : ℕ
  canonLookup : ℕ
  insertOverhead : ℕ
  deriving DecidableEq, Repr

/-- Total cost of uncached evaluation across `n` queries. -/
def plainCost (recompute n : ℕ) : ℕ :=
  n * recompute

/-- Total cost of a raw-key memo table across `n` queries with `dRaw` distinct
raw inputs: each cold input pays `recompute + insertOverhead`, and every query
pays `rawLookup`. -/
def rawCacheCost (recompute rawLookup insertOverhead n dRaw : ℕ) : ℕ :=
  dRaw * (recompute + insertOverhead) + n * rawLookup

/-- Total cost of a canonical quotient-key memo table across `n` queries with
`dQuot` distinct canonical keys: each cold equivalence class pays
`recompute + insertOverhead`, and every query pays `canonCost + canonLookup`. -/
def canonCacheCost (recompute canonLookup canonCost insertOverhead n dQuot : ℕ) : ℕ :=
  dQuot * (recompute + insertOverhead) + n * (canonCost + canonLookup)

/-- Number of distinct raw inputs in a finite workload trace. -/
def rawDistinct {X : Type uX} [DecidableEq X] (xs : List X) : ℕ :=
  xs.dedup.length

/-- Number of distinct canonical keys in a finite workload trace. -/
def quotDistinct {X : Type uX} {K : Type uK} [DecidableEq K]
    (canon : X → K) (xs : List X) : ℕ :=
  (xs.map canon).dedup.length

/-! ### Exact bridge to `ReuseEconomics.Interval` and `ReuseEconomics.BlackBox` -/

/-- The `ReuseEconomics.Interval` representing `d` cold misses and `n - d`
repeat hits with per-query serve cost `serve` (either `rawLookup` for raw
caching or `canonCost + canonLookup` for canonical caching). -/
def cacheInterval (recompute serve insertOverhead n d : ℕ) : ReuseEconomics.Interval where
  cold := d * recompute
  overhead := d * (insertOverhead + serve)
  repeats := List.replicate (n - d) (recompute, serve)

theorem cacheInterval_plain_eq (recompute serve insertOverhead n d : ℕ) (hd : d ≤ n) :
    (cacheInterval recompute serve insertOverhead n d).plain = plainCost recompute n := by
  simp only [cacheInterval, ReuseEconomics.Interval.plain, plainCost,
    List.map_replicate, List.sum_replicate, smul_eq_mul]
  rw [← Nat.add_mul, Nat.add_sub_of_le hd]

theorem cacheInterval_retain_eq (recompute serve insertOverhead n d : ℕ) (hd : d ≤ n) :
    (cacheInterval recompute serve insertOverhead n d).retain =
      d * (recompute + insertOverhead) + n * serve := by
  simp only [cacheInterval, ReuseEconomics.Interval.retain,
    List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hsub : d * serve + (n - d) * serve = n * serve := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hd]
  rw [Nat.mul_add d recompute insertOverhead, Nat.mul_add d insertOverhead serve]
  omega

theorem cacheInterval_retain_raw_eq (recompute rawLookup insertOverhead n dRaw : ℕ)
    (hd : dRaw ≤ n) :
    (cacheInterval recompute rawLookup insertOverhead n dRaw).retain =
      rawCacheCost recompute rawLookup insertOverhead n dRaw :=
  cacheInterval_retain_eq recompute rawLookup insertOverhead n dRaw hd

theorem cacheInterval_retain_canon_eq (recompute canonLookup canonCost insertOverhead n dQuot : ℕ)
    (hd : dQuot ≤ n) :
    (cacheInterval recompute (canonCost + canonLookup) insertOverhead n dQuot).retain =
      canonCacheCost recompute canonLookup canonCost insertOverhead n dQuot :=
  cacheInterval_retain_eq recompute (canonCost + canonLookup) insertOverhead n dQuot hd

theorem dedup_length_eq_toFinset_card {α : Type*} [DecidableEq α] (l : List α) :
    l.dedup.length = l.toFinset.card := by
  rw [← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup l)]

theorem dRaw_le_length {X : Type uX} [DecidableEq X] (xs : List X) :
    xs.dedup.length ≤ xs.length :=
  (List.dedup_sublist xs).length_le

/-- Canonicalizing a trace never increases the number of distinct keys. -/
theorem dQuot_le_dRaw {X : Type uX} {K : Type uK} [DecidableEq X] [DecidableEq K]
    (canon : X → K) (xs : List X) :
    (xs.map canon).dedup.length ≤ xs.dedup.length := by
  rw [dedup_length_eq_toFinset_card, dedup_length_eq_toFinset_card]
  have himg : (xs.map canon).toFinset = xs.toFinset.image canon := by
    ext k
    simp
  rw [himg]
  exact Finset.card_image_le

theorem dQuot_le_length {X : Type uX} {K : Type uK} [DecidableEq X] [DecidableEq K]
    (canon : X → K) (xs : List X) :
    (xs.map canon).dedup.length ≤ xs.length :=
  (dQuot_le_dRaw canon xs).trans (dRaw_le_length xs)

/-- Whenever a trace contains two distinct raw inputs that `canon` maps to the
same key (for instance, two distinct `s`-equivalent spellings under an
`s`-invariant key), canonicalization strictly reduces the cold-miss count. -/
theorem dQuot_lt_dRaw_of_equiv_pair {X : Type uX} {K : Type uK}
    [DecidableEq X] [DecidableEq K] (canon : X → K) (xs : List X)
    {x y : X} (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) (hcanon : canon x = canon y) :
    (xs.map canon).dedup.length < xs.dedup.length := by
  rw [dedup_length_eq_toFinset_card, dedup_length_eq_toFinset_card]
  have himg : (xs.map canon).toFinset = (xs.toFinset.erase y).image canon := by
    ext k
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases hzy : z = y
      · subst hzy
        exact ⟨x, ⟨hne, hx⟩, hcanon⟩
      · exact ⟨z, ⟨hzy, hz⟩, rfl⟩
    · rintro ⟨z, ⟨_, hz⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
  rw [himg]
  have hle : ((xs.toFinset.erase y).image canon).card ≤ (xs.toFinset.erase y).card :=
    Finset.card_image_le
  have hpos : 0 < xs.toFinset.card := Finset.card_pos.mpr ⟨y, List.mem_toFinset.mpr hy⟩
  have herase : (xs.toFinset.erase y).card = xs.toFinset.card - 1 :=
    Finset.card_erase_of_mem (List.mem_toFinset.mpr hy)
  omega

/-- Conversely, when every pair of inputs in `xs` with equal canonical keys is
already syntactically equal (e.g. pairwise `s`-inequivalent inputs under a sound
key `Setoid.ker canon ≤ s`), canonicalization achieves zero miss reduction. -/
theorem dQuot_eq_dRaw_of_pairwise_inequiv {X : Type uX} {K : Type uK}
    [DecidableEq X] [DecidableEq K] {s : Setoid X} {canon : X → K}
    (hker : Setoid.ker canon ≤ s) (xs : List X)
    (hdistinct : ∀ x ∈ xs, ∀ y ∈ xs, s.r x y → x = y) :
    (xs.map canon).dedup.length = xs.dedup.length := by
  rw [dedup_length_eq_toFinset_card, dedup_length_eq_toFinset_card]
  have himg : (xs.map canon).toFinset = xs.toFinset.image canon := by
    ext k
    simp
  rw [himg]
  refine Finset.card_image_of_injOn ?_
  intro x hx y hy hxy
  exact hdistinct x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) (hker hxy)

/-- `rawDistinct xs` equals the exact black-box minimum evaluation count from
`ReuseEconomics.BlackBox.optimal_count` for an initially empty raw cache. -/
theorem rawDistinct_eq_blackBox_min {X : Type uX} [DecidableEq X] (xs : List X) :
    (∃ w, ReuseEconomics.BlackBox.Schedule ∅ xs w ∧ w.length = rawDistinct xs) ∧
      ∀ w, ReuseEconomics.BlackBox.Schedule ∅ xs w → rawDistinct xs ≤ w.length := by
  have hopt := ReuseEconomics.BlackBox.optimal_count (∅ : Finset X) xs
  have hcard : xs.toFinset.card = rawDistinct xs := (dedup_length_eq_toFinset_card xs).symm
  rw [← hcard]
  simpa using hopt

/-- `quotDistinct canon xs` equals the exact black-box minimum evaluation count
from `ReuseEconomics.BlackBox.optimal_count` for an initially empty canonical
cache. -/
theorem quotDistinct_eq_blackBox_min {X : Type uX} {K : Type uK} [DecidableEq K]
    (canon : X → K) (xs : List X) :
    (∃ w, ReuseEconomics.BlackBox.Schedule ∅ (xs.map canon) w ∧
        w.length = quotDistinct canon xs) ∧
      ∀ w, ReuseEconomics.BlackBox.Schedule ∅ (xs.map canon) w →
        quotDistinct canon xs ≤ w.length := by
  have hopt := ReuseEconomics.BlackBox.optimal_count (∅ : Finset K) (xs.map canon)
  have hcard : (xs.map canon).toFinset.card = quotDistinct canon xs :=
    (dedup_length_eq_toFinset_card (xs.map canon)).symm
  rw [← hcard]
  simpa using hopt

/-! ### Exact Break-Even and Cost-Optimality Theorems -/

/-- General break-even condition comparing canonical caching to raw caching when
their table lookup costs may differ. -/
theorem canonCache_beats_rawCache_general_iff
    (recompute rawLookup canonLookup canonCost insertOverhead n dRaw dQuot : ℕ)
    (hle : dQuot ≤ dRaw) :
    canonCacheCost recompute canonLookup canonCost insertOverhead n dQuot <
        rawCacheCost recompute rawLookup insertOverhead n dRaw ↔
      n * (canonCost + canonLookup) <
        (dRaw - dQuot) * (recompute + insertOverhead) + n * rawLookup := by
  unfold canonCacheCost rawCacheCost
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hsub : dQuot + k - dQuot = k := Nat.add_sub_cancel_left dQuot k
  rw [hsub, Nat.add_mul]
  omega

/-- **Canonical vs. raw break-even theorem (equal lookup costs)**: canonical
quotient caching strictly beats raw syntactic caching if and only if the total
canonicalization work `n * canonCost` is strictly smaller than the cold-miss
savings `(dRaw - dQuot) * (recompute + insertOverhead)` gained by collapsing
equivalent spellings. -/
theorem canonCache_beats_rawCache_iff
    (recompute lookup canonCost insertOverhead n dRaw dQuot : ℕ)
    (hle : dQuot ≤ dRaw) :
    canonCacheCost recompute lookup canonCost insertOverhead n dQuot <
        rawCacheCost recompute lookup insertOverhead n dRaw ↔
      n * canonCost < (dRaw - dQuot) * (recompute + insertOverhead) := by
  rw [canonCache_beats_rawCache_general_iff recompute lookup lookup canonCost insertOverhead
    n dRaw dQuot hle, Nat.mul_add]
  omega

/-- **Canonical caching vs. plain recomputation**, derived directly from
`ReuseEconomics.retain_wins_iff`. -/
theorem canonCache_beats_plain_iff
    (recompute canonLookup canonCost insertOverhead n dQuot : ℕ) (hd : dQuot ≤ n) :
    canonCacheCost recompute canonLookup canonCost insertOverhead n dQuot <
        plainCost recompute n ↔
      dQuot * insertOverhead + n * (canonCost + canonLookup) <
        (n - dQuot) * recompute := by
  rw [← cacheInterval_retain_canon_eq recompute canonLookup canonCost insertOverhead n dQuot hd,
    ← cacheInterval_plain_eq recompute (canonCost + canonLookup) insertOverhead n dQuot hd,
    ReuseEconomics.retain_wins_iff]
  simp only [cacheInterval, List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hsum : dQuot * (canonCost + canonLookup) + (n - dQuot) * (canonCost + canonLookup) =
      n * (canonCost + canonLookup) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hd]
  rw [Nat.mul_add dQuot insertOverhead (canonCost + canonLookup)]
  omega

/-- Closed-form break-even between canonical caching and plain recomputation
when serving a hit costs no more than recomputing, derived directly from
`ReuseEconomics.constant_break_even`. -/
theorem canonCache_beats_plain_break_even
    (recompute canonLookup canonCost insertOverhead n dQuot : ℕ)
    (hd : dQuot ≤ n) (hserve : canonCost + canonLookup ≤ recompute) :
    canonCacheCost recompute canonLookup canonCost insertOverhead n dQuot <
        plainCost recompute n ↔
      dQuot * (insertOverhead + (canonCost + canonLookup)) <
        (n - dQuot) * (recompute - (canonCost + canonLookup)) := by
  have hbe := ReuseEconomics.constant_break_even
    (dQuot * recompute) (dQuot * (insertOverhead + (canonCost + canonLookup)))
    (n - dQuot) recompute (canonCost + canonLookup) hserve
  have hplain : dQuot * recompute + (n - dQuot) * recompute = plainCost recompute n := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hd, plainCost]
  have hcanon : dQuot * recompute + dQuot * (insertOverhead + (canonCost + canonLookup)) +
      (n - dQuot) * (canonCost + canonLookup) =
      canonCacheCost recompute canonLookup canonCost insertOverhead n dQuot := by
    have h1 := cacheInterval_retain_canon_eq recompute canonLookup canonCost insertOverhead
      n dQuot hd
    simpa [cacheInterval, ReuseEconomics.Interval.retain, List.map_replicate,
      List.sum_replicate, smul_eq_mul] using h1
  rw [hcanon, hplain] at hbe
  exact hbe

/-- **Raw caching vs. plain recomputation**, derived directly from
`ReuseEconomics.retain_wins_iff`. -/
theorem rawCache_beats_plain_iff
    (recompute rawLookup insertOverhead n dRaw : ℕ) (hd : dRaw ≤ n) :
    rawCacheCost recompute rawLookup insertOverhead n dRaw < plainCost recompute n ↔
      dRaw * insertOverhead + n * rawLookup < (n - dRaw) * recompute := by
  rw [← cacheInterval_retain_raw_eq recompute rawLookup insertOverhead n dRaw hd,
    ← cacheInterval_plain_eq recompute rawLookup insertOverhead n dRaw hd,
    ReuseEconomics.retain_wins_iff]
  simp only [cacheInterval, List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hsum : dRaw * rawLookup + (n - dRaw) * rawLookup = n * rawLookup := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hd]
  rw [Nat.mul_add dRaw insertOverhead rawLookup]
  omega

/-- Trace-level canonical vs. raw break-even: applies directly to any finite
workload `xs` using `dQuot_le_dRaw`. -/
theorem trace_canonCache_beats_rawCache_iff {X : Type uX} {K : Type uK}
    [DecidableEq X] [DecidableEq K] (canon : X → K) (xs : List X)
    (recompute lookup canonCost insertOverhead : ℕ) :
    canonCacheCost recompute lookup canonCost insertOverhead xs.length (quotDistinct canon xs) <
        rawCacheCost recompute lookup insertOverhead xs.length (rawDistinct xs) ↔
      xs.length * canonCost <
        (rawDistinct xs - quotDistinct canon xs) * (recompute + insertOverhead) :=
  canonCache_beats_rawCache_iff recompute lookup canonCost insertOverhead
    xs.length (rawDistinct xs) (quotDistinct canon xs) (dQuot_le_dRaw canon xs)

/-- Trace-level canonical vs. plain break-even: applies directly to any finite
workload `xs` using `dQuot_le_length`. -/
theorem trace_canonCache_beats_plain_iff {X : Type uX} {K : Type uK}
    [DecidableEq X] [DecidableEq K] (canon : X → K) (xs : List X)
    (recompute canonLookup canonCost insertOverhead : ℕ) :
    canonCacheCost recompute canonLookup canonCost insertOverhead xs.length (quotDistinct canon xs) <
        plainCost recompute xs.length ↔
      quotDistinct canon xs * insertOverhead + xs.length * (canonCost + canonLookup) <
        (xs.length - quotDistinct canon xs) * recompute :=
  canonCache_beats_plain_iff recompute canonLookup canonCost insertOverhead
    xs.length (quotDistinct canon xs) (dQuot_le_length canon xs)

/-- **Canonicalization is not unconditionally optimal**: when no equivalent
spellings collapse (`dQuot = dRaw`) and canonicalization has positive total cost
(with equal lookup costs), raw syntactic caching is strictly cheaper. -/
theorem rawCache_beats_canonCache_when_no_collapse
    (recompute lookup canonCost insertOverhead n d : ℕ)
    (hpos : 0 < n * canonCost) :
    rawCacheCost recompute lookup insertOverhead n d <
      canonCacheCost recompute lookup canonCost insertOverhead n d := by
  unfold rawCacheCost canonCacheCost
  rw [Nat.mul_add n canonCost lookup]
  omega

/-- Trace-level consequence: on any non-empty workload whose inputs are pairwise
`s`-inequivalent, raw caching strictly beats every sound canonicalizer
(`Setoid.ker canon ≤ s`) whenever `0 < canonCost` and lookup costs match. -/
theorem trace_rawCache_beats_canonCache_of_pairwise_inequiv
    {X : Type uX} {K : Type uK} [DecidableEq X] [DecidableEq K]
    {s : Setoid X} {canon : X → K} (hker : Setoid.ker canon ≤ s)
    (xs : List X) (hne : xs ≠ [])
    (hdistinct : ∀ x ∈ xs, ∀ y ∈ xs, s.r x y → x = y)
    (recompute lookup canonCost insertOverhead : ℕ) (hcpos : 0 < canonCost) :
    rawCacheCost recompute lookup insertOverhead xs.length (rawDistinct xs) <
      canonCacheCost recompute lookup canonCost insertOverhead xs.length
        (quotDistinct canon xs) := by
  have heq : quotDistinct canon xs = rawDistinct xs :=
    dQuot_eq_dRaw_of_pairwise_inequiv hker xs hdistinct
  rw [heq]
  have hlen : 0 < xs.length := List.length_pos_iff.mpr hne
  exact rawCache_beats_canonCache_when_no_collapse recompute lookup canonCost insertOverhead
    xs.length (rawDistinct xs) (Nat.mul_pos hlen hcpos)

/-! ### Finite-Trace Strategy Selection -/

/-- The three fixed evaluation strategies compared on a finite query trace. -/
inductive KeyStrategy where
  | plain
  | rawCache
  | canonCache
  deriving DecidableEq, Repr

/-- Cost of a chosen strategy on a trace of `n` queries with `dRaw` distinct raw
inputs and `dQuot` distinct canonical keys under stated prices `p`. -/
def strategyCost (p : KeyPrices) (n dRaw dQuot : ℕ) : KeyStrategy → ℕ
  | .plain => plainCost p.recompute n
  | .rawCache => rawCacheCost p.recompute p.rawLookup p.insertOverhead n dRaw
  | .canonCache => canonCacheCost p.recompute p.canonLookup p.canonCost p.insertOverhead n dQuot

/-- Cheapest fixed strategy among `{plain, rawCache, canonCache}` for a finite
known workload and stated unit prices (ties break in favor of less machinery:
`plain`, then `rawCache`, then `canonCache`). -/
def bestStrategy (p : KeyPrices) (n dRaw dQuot : ℕ) : KeyStrategy :=
  let cPlain := strategyCost p n dRaw dQuot .plain
  let cRaw := strategyCost p n dRaw dQuot .rawCache
  let cCanon := strategyCost p n dRaw dQuot .canonCache
  if cRaw < cPlain then
    if cCanon < cRaw then .canonCache else .rawCache
  else
    if cCanon < cPlain then .canonCache else .plain

/-- `bestStrategy` attains the minimum cost among the three fixed strategies on
the given finite workload and prices. -/
theorem bestStrategy_minimal (p : KeyPrices) (n dRaw dQuot : ℕ) (st : KeyStrategy) :
    strategyCost p n dRaw dQuot (bestStrategy p n dRaw dQuot) ≤
      strategyCost p n dRaw dQuot st := by
  unfold bestStrategy
  dsimp only
  split
  · split
    · cases st <;> omega
    · cases st <;> omega
  · split
    · cases st <;> omega
    · cases st <;> omega

/-! ## 4. Nominal α-Equivalence Control (Reusing `OSLF.Binding.Nominal`) -/

section NominalGeneral

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.Nominal

/-- For any binding signature `S`, named context `ν`, and sort `s`, the native
nameless reading `Raw.toNative ν` from `NominalQuotient` is an exact quotient
key for `Raw.scopedSetoid ν s` (its kernel equals α-equivalence). -/
theorem scopedToNative_exact_quotient_key (S : Signature) [DecidableEq S.Srt]
    {Γ : Ctx S} (ν : Names Γ) (s : S.Srt) :
    Raw.scopedSetoid ν s = Setoid.ker (fun t : Raw.Scoped ν s => t.1.toNative ν t.2) := by
  apply Setoid.ext
  intro t u
  exact (Raw.toNative_eq_iff ν t.2 u.2).symm

/-- Consequently, `Raw.toNative ν` serves every α-invariant observer on
`Raw.Scoped ν s` and identifies all α-equivalent scoped raw terms. -/
theorem scopedToNative_serves_all_alpha_observers (S : Signature) [DecidableEq S.Srt]
    {Γ : Ctx S} (ν : Names Γ) (s : S.Srt) :
    (∀ (O : Type) (obs : Raw.Scoped ν s → O),
        RespectsEquiv (Raw.scopedSetoid ν s) obs →
          SoundKey (fun t : Raw.Scoped ν s => t.1.toNative ν t.2) obs) ∧
      RespectsEquiv (Raw.scopedSetoid ν s) (fun t : Raw.Scoped ν s => t.1.toNative ν t.2) :=
  (exact_quotient_key_iff (Raw.scopedSetoid ν s)
    (fun t : Raw.Scoped ν s => t.1.toNative ν t.2)).mpr
    (scopedToNative_exact_quotient_key S ν s)

end NominalGeneral

namespace NominalControl

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.Nominal
open Mettapedia.OSLF.Binding.Nominal.Controls

/-! ### Structural `DecidableEq` on raw terms (for computing `rawDistinct`) -/

def decEqNames {σ : Type} : ∀ {bs : List σ} (a b : Names bs), Decidable (a = b)
  | [], .nil, .nil => isTrue rfl
  | _ :: _, .cons n r, .cons m s =>
      match decEq n m, decEqNames r s with
      | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
      | isFalse h, _ => isFalse (fun e => h (by cases e; rfl))
      | _, isFalse h => isFalse (fun e => h (by cases e; rfl))

mutual
def decEqRaw {S : Signature} [∀ s, DecidableEq (S.Op s)] :
    ∀ {s : S.Srt} (a b : Raw S s), Decidable (a = b)
  | _, .atom m, .atom n =>
      match decEq m n with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (fun e => h (by cases e; rfl))
  | _, .atom _, .op _ _ => isFalse (fun e => by cases e)
  | _, .op _ _, .atom _ => isFalse (fun e => by cases e)
  | _, .op o₁ a₁, .op o₂ a₂ =>
      match decEq o₁ o₂ with
      | isFalse h => isFalse (fun e => h (by cases e; rfl))
      | isTrue h => by
          subst h
          exact match decEqRawArgs a₁ a₂ with
            | isTrue ha => isTrue (by subst ha; rfl)
            | isFalse ha => isFalse (fun e => ha (by cases e; rfl))

def decEqRawArgs {S : Signature} [∀ s, DecidableEq (S.Op s)] :
    ∀ {as : List (List S.Srt × S.Srt)} (a b : RawArgs S as), Decidable (a = b)
  | [], .nil, .nil => isTrue rfl
  | _ :: _, .cons xs₁ t₁ tl₁, .cons xs₂ t₂ tl₂ =>
      match decEqNames xs₁ xs₂, decEqRaw t₁ t₂, decEqRawArgs tl₁ tl₂ with
      | isTrue h₁, isTrue h₂, isTrue h₃ => isTrue (by subst h₁; subst h₂; subst h₃; rfl)
      | isFalse h, _, _ => isFalse (fun e => h (by cases e; rfl))
      | _, isFalse h, _ => isFalse (fun e => h (by cases e; rfl))
      | _, _, isFalse h => isFalse (fun e => h (by cases e; rfl))
end

local instance : DecidableEq Tm := decEqRaw

/-! ### Exact canonical key on all terms of `Controls.lamSig` (open and closed) -/

/-- Sorted list of free atom names of a raw term over `lamSig`. -/
def freeNames (t : Tm) : List ℕ :=
  (t.free.image Atom.name).sort (· ≤ ·)

/-- Named context built from a list of atom names at sort `star`. -/
def namesOfNatList : (ns : List ℕ) → Names (ns.map fun _ => star)
  | [] => .nil
  | n :: rest => .cons n (namesOfNatList rest)

theorem atoms_namesOfNatList :
    ∀ ns : List ℕ, (namesOfNatList ns).atoms = ns.map (fun n => (⟨star, n⟩ : Atom lamSig.Srt))
  | [] => rfl
  | n :: rest => by
      simp [namesOfNatList, atoms_namesOfNatList rest]

theorem free_mem_namesOfNatList (t : Tm) :
    ∀ a ∈ t.free, a ∈ (namesOfNatList (freeNames t)).atoms := by
  intro a ha
  rw [atoms_namesOfNatList, List.mem_map]
  refine ⟨a.name, ?_, ?_⟩
  · rw [freeNames, Finset.mem_sort]
    exact Finset.mem_image_of_mem Atom.name ha
  · cases a with
    | mk s n =>
      cases s
      rfl

/-- Canonical α-invariant key for any raw term (open or closed) of `lamSig`:
the sorted list of its free atom names paired with its native de Bruijn reading
(`NominalQuotient.Raw.toNative`) in that canonical free-atom context. -/
abbrev CanonKey := Σ ns : List ℕ, Term lamSig (ns.map fun _ => star) star

def canonNominalKey (t : Tm) : CanonKey :=
  ⟨freeNames t, t.toNative (namesOfNatList (freeNames t)) (free_mem_namesOfNatList t)⟩

private theorem canonKey_eq_iff_of_eq_ctx {ns₁ ns₂ : List ℕ} (hns : ns₁ = ns₂)
    {t u : Tm} (ht : ∀ a ∈ t.free, a ∈ (namesOfNatList ns₁).atoms)
    (hu : ∀ a ∈ u.free, a ∈ (namesOfNatList ns₂).atoms) :
    (⟨ns₁, t.toNative (namesOfNatList ns₁) ht⟩ : CanonKey) =
      ⟨ns₂, u.toNative (namesOfNatList ns₂) hu⟩ ↔ AlphaEq t u := by
  subst hns
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  exact Raw.toNative_eq_iff (namesOfNatList ns₁) ht hu

/-- `canonNominalKey` identifies two raw terms of `lamSig` if and only if they
are α-equivalent in the sense of `Mettapedia.OSLF.Binding.Nominal.AlphaEq`. -/
theorem canonNominalKey_eq_iff (t u : Tm) :
    canonNominalKey t = canonNominalKey u ↔ AlphaEq t u := by
  constructor
  · intro h
    exact (canonKey_eq_iff_of_eq_ctx (congrArg Sigma.fst h)
      (free_mem_namesOfNatList t) (free_mem_namesOfNatList u)).mp h
  · intro hα
    have hns : freeNames t = freeNames u := by
      simp [freeNames, hα.free_eq]
    exact (canonKey_eq_iff_of_eq_ctx hns
      (free_mem_namesOfNatList t) (free_mem_namesOfNatList u)).mpr hα

/-- `canonNominalKey` is an exact quotient key for `alphaSetoid lamSig star`. -/
theorem canonNominalKey_exact_quotient_key :
    alphaSetoid lamSig star = Setoid.ker canonNominalKey := by
  apply Setoid.ext
  intro t u
  exact (canonNominalKey_eq_iff t u).symm

/-! ### Concrete α-Equivalent Raw Nominal Terms and Cost Regimes -/

/-- `λ0.0` as a raw nominal term of `Controls.lamSig`. -/
def idTerm0 : Tm := lam 0 (var 0)

/-- `λ1.1` as a raw nominal term of `Controls.lamSig`. -/
def idTerm1 : Tm := lam 1 (var 1)

/-- `λ0.0` and `λ1.1` are α-equivalent (`Controls.alpha_lam_id`) yet distinct
as raw syntax. -/
theorem idTerm0_alphaEq_and_ne_idTerm1 : AlphaEq idTerm0 idTerm1 ∧ idTerm0 ≠ idTerm1 := by
  refine ⟨alpha_lam_id, ?_⟩
  intro h
  have hocc := congrArg Raw.occurs h
  revert hocc
  decide

/-- Operational `MemoizationObserver` control on `idTerm0` and `idTerm1`: for
every α-invariant observer `obs`, storing `idTerm0` under `canonNominalKey`
yields a coherent cache hit on `idTerm1`, whereas storing `idTerm0` under the
raw syntactic key `id` misses on `idTerm1`. -/
theorem nominal_idTerm_reuse_vs_raw_miss {O : Type} (obs : Tm → O)
    (hobs : RespectsEquiv (alphaSetoid lamSig star) obs) :
    Reused canonNominalKey (store canonNominalKey obs Table.empty idTerm0) idTerm1 ∧
      lookupOrCompute canonNominalKey obs
        (store canonNominalKey obs Table.empty idTerm0) idTerm1 = obs idTerm1 ∧
      ¬ Reused (id : Tm → Tm) (store id obs Table.empty idTerm0) idTerm1 := by
  have hker : Setoid.ker canonNominalKey ≤ alphaSetoid lamSig star := by
    rw [← canonNominalKey_exact_quotient_key]
  have hle : alphaSetoid lamSig star ≤ Setoid.ker canonNominalKey := by
    rw [canonNominalKey_exact_quotient_key]
  refine ⟨reused_of_equiv_of_le_ker hle alpha_lam_id, ?_,
    not_reused_id_of_ne idTerm0_alphaEq_and_ne_idTerm1.2⟩
  exact lookupOrCompute_eq_obs
    (coherent_store_of_ker_le hker hobs (coherent_empty canonNominalKey obs) idTerm0) idTerm1

/-- Concrete 10-query workload alternating two α-equivalent raw spellings. -/
def alternatingTrace : List Tm :=
  [idTerm0, idTerm1, idTerm0, idTerm1, idTerm0, idTerm1, idTerm0, idTerm1, idTerm0, idTerm1]

/-- On `alternatingTrace`, raw syntax has `dRaw = 2` distinct inputs while the
α-invariant canonical key collapses them to `dQuot = 1` equivalence class. -/
theorem alternatingTrace_counts :
    alternatingTrace.length = 10 ∧
      rawDistinct alternatingTrace = 2 ∧
      quotDistinct canonNominalKey alternatingTrace = 1 := by
  have hne : idTerm0 ≠ idTerm1 := idTerm0_alphaEq_and_ne_idTerm1.2
  have hck : canonNominalKey idTerm0 = canonNominalKey idTerm1 :=
    (canonNominalKey_eq_iff idTerm0 idTerm1).mpr alpha_lam_id
  refine ⟨rfl, ?_, ?_⟩
  · rw [rawDistinct, dedup_length_eq_toFinset_card]
    have hset : alternatingTrace.toFinset = {idTerm0, idTerm1} := by
      ext t
      simp [alternatingTrace]
    rw [hset, Finset.card_pair hne]
  · rw [quotDistinct, dedup_length_eq_toFinset_card]
    have hset : (alternatingTrace.map canonNominalKey).toFinset = {canonNominalKey idTerm1} := by
      ext k
      simp [alternatingTrace, hck]
    rw [hset, Finset.card_singleton]

/-- **Regime 1 (canonical caching wins)**: at `recompute = 100`, `canonCost = 2`,
`lookup = 1`, `insertOverhead = 0` over `alternatingTrace` (`n = 10`, `dRaw = 2`,
`dQuot = 1`), avoiding one cold recomputation (saving 100) outweighs 10
canonicalizations (costing 20): `130 < 210 < 1000`. -/
theorem nominal_canon_wins_regime :
    let p : KeyPrices := ⟨100, 2, 1, 1, 0⟩
    let n := alternatingTrace.length
    let dRaw := rawDistinct alternatingTrace
    let dQuot := quotDistinct canonNominalKey alternatingTrace
    strategyCost p n dRaw dQuot .canonCache = 130 ∧
      strategyCost p n dRaw dQuot .rawCache = 210 ∧
      strategyCost p n dRaw dQuot .plain = 1000 ∧
      strategyCost p n dRaw dQuot .canonCache < strategyCost p n dRaw dQuot .rawCache ∧
      strategyCost p n dRaw dQuot .rawCache < strategyCost p n dRaw dQuot .plain ∧
      bestStrategy p n dRaw dQuot = .canonCache := by
  obtain ⟨hn, hraw, hquot⟩ := alternatingTrace_counts
  simp only [hn, hraw, hquot, strategyCost, bestStrategy, plainCost, rawCacheCost, canonCacheCost]
  decide

/-- **Regime 2 (raw caching wins on the same alternating trace)**: at
`recompute = 10`, `canonCost = 20`, `lookup = 1`, `insertOverhead = 0` over
`alternatingTrace` (`n = 10`, `dRaw = 2`, `dQuot = 1`), paying `10 * 20 = 200`
to canonicalize outweighs saving one recomputation of cost `10`:
`30 < 100 < 220`. -/
theorem nominal_raw_wins_regime :
    let p : KeyPrices := ⟨10, 20, 1, 1, 0⟩
    let n := alternatingTrace.length
    let dRaw := rawDistinct alternatingTrace
    let dQuot := quotDistinct canonNominalKey alternatingTrace
    strategyCost p n dRaw dQuot .rawCache = 30 ∧
      strategyCost p n dRaw dQuot .plain = 100 ∧
      strategyCost p n dRaw dQuot .canonCache = 220 ∧
      strategyCost p n dRaw dQuot .rawCache < strategyCost p n dRaw dQuot .plain ∧
      strategyCost p n dRaw dQuot .plain < strategyCost p n dRaw dQuot .canonCache ∧
      bestStrategy p n dRaw dQuot = .rawCache := by
  obtain ⟨hn, hraw, hquot⟩ := alternatingTrace_counts
  simp only [hn, hraw, hquot, strategyCost, bestStrategy, plainCost, rawCacheCost, canonCacheCost]
  decide

/-! ### Negative Control: Pairwise α-Inequivalent Workload (No Collapse) -/

/-- `λ0.λ1.0` (first projection) and `λ0.λ1.1` (second projection). -/
def fstTerm : Tm := lam 0 (lam 1 (var 0))
def sndTerm : Tm := lam 0 (lam 1 (var 1))

def nonCollapsingTrace : List Tm :=
  [fstTerm, sndTerm, fstTerm, sndTerm, fstTerm, sndTerm, fstTerm, sndTerm, fstTerm, sndTerm]

/-- On `nonCollapsingTrace`, `fstTerm` and `sndTerm` are α-inequivalent
(`Controls.not_alpha_fst_snd`), so `dQuot = dRaw = 2` and raw caching strictly
beats canonical caching even at the low canonicalization cost `canonCost = 2`. -/
theorem nominal_no_collapse_control :
    let p : KeyPrices := ⟨100, 2, 1, 1, 0⟩
    let n := nonCollapsingTrace.length
    let dRaw := rawDistinct nonCollapsingTrace
    let dQuot := quotDistinct canonNominalKey nonCollapsingTrace
    dRaw = 2 ∧
      dQuot = 2 ∧
      strategyCost p n dRaw dQuot .rawCache = 210 ∧
      strategyCost p n dRaw dQuot .canonCache = 230 ∧
      strategyCost p n dRaw dQuot .rawCache < strategyCost p n dRaw dQuot .canonCache ∧
      bestStrategy p n dRaw dQuot = .rawCache := by
  have hnotα : ¬ AlphaEq fstTerm sndTerm := not_alpha_fst_snd
  have hne : fstTerm ≠ sndTerm := fun h => hnotα (h ▸ AlphaEq.refl fstTerm)
  have hckne : canonNominalKey fstTerm ≠ canonNominalKey sndTerm :=
    fun h => hnotα ((canonNominalKey_eq_iff fstTerm sndTerm).mp h)
  have hraw : rawDistinct nonCollapsingTrace = 2 := by
    rw [rawDistinct, dedup_length_eq_toFinset_card]
    have hset : nonCollapsingTrace.toFinset = {fstTerm, sndTerm} := by
      ext t
      simp [nonCollapsingTrace]
    rw [hset, Finset.card_pair hne]
  have hquot : quotDistinct canonNominalKey nonCollapsingTrace = 2 := by
    rw [quotDistinct, dedup_length_eq_toFinset_card]
    have hset : (nonCollapsingTrace.map canonNominalKey).toFinset =
        {canonNominalKey fstTerm, canonNominalKey sndTerm} := by
      ext k
      simp [nonCollapsingTrace]
    rw [hset, Finset.card_pair hckne]
  have hn : nonCollapsingTrace.length = 10 := rfl
  simp only [hn, hraw, hquot, strategyCost, bestStrategy, plainCost, rawCacheCost, canonCacheCost]
  decide

/-! ### Shadowing and Open-Term Controls -/

/-- `canonNominalKey` handles shadowing (`[0,0]0 ≈α [1,0]1` vs. `[0,1]1`) and
open terms (`bindUse([0]0, 0) ≈α bindUse([1]1, 0)`) directly through
`NominalControls`. -/
theorem nominal_open_and_shadowing_controls :
    canonNominalKey (lam2 0 0 (var 0)) = canonNominalKey (lam2 1 0 (var 1)) ∧
      canonNominalKey (lam2 0 0 (var 0)) ≠ canonNominalKey (lam2 0 1 (var 1)) ∧
      canonNominalKey boundAndFree = canonNominalKey binderRenamed := by
  refine ⟨(canonNominalKey_eq_iff _ _).mpr shadow_alpha, ?_,
    (canonNominalKey_eq_iff _ _).mpr alpha_binder_renamed⟩
  intro h
  exact shadow_not_alpha ((canonNominalKey_eq_iff _ _).mp h)

/-! ### General Finite-Digest Obstruction on Raw Nominal Terms -/

/-- No fixed-width hash `h : Tm → K` into any finite type `[Fintype K]`
(including 256-bit cryptographic digests) is sound for nominal α-equivalence,
because free atoms `var 0, var 1, …, var (Fintype.card K)` are pairwise
α-inequivalent. -/
theorem nominal_finite_hash_never_sound {K : Type uK} [Fintype K] (h : Tm → K) :
    ¬ (Setoid.ker h ≤ alphaSetoid lamSig star) ∧
      ¬ SoundKey h (Alpha.mk (S := lamSig) (s := star)) := by
  refine finite_hash_not_sound_of_more_classes (alphaSetoid lamSig star)
    (fun i : Fin (Fintype.card K + 1) => var i.val) ?_ h
  intro i j hij hα
  have hfree := hα.free_eq
  simp only [var, Raw.free_atom, Finset.singleton_inj, Atom.mk.injEq, true_and] at hfree
  exact hij (Fin.ext hfree)

end NominalControl

end Mettapedia.GSLT.Coordination.CoalitionLogic.QuotientKeyEconomics
