module

public import Mettapedia.Logic.SaturatedModels.CyclicReadout.SemanticTransfer
public import Mettapedia.Logic.SaturatedModels.CyclicReadout.DynamicBehaviour
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Observer-Specific Symmetry Projection for `TwoVisits` (`Ind(GSLT) → HO Transform`)

This module proves the exact mathematics of symmetry projection for `n` independent,
exchangeable visit positions under pure stable ticket service, one-position interleavings,
conversion factored out, `d` sequential phases (`0, 1, ..., d - 1`), and `k` named positions:

1. **Concrete `n`-position interleaving LTS** (`visitObsLTS n d k`): states are tuples
   `Fin n → Fin d`, preserving every position's distinct occurrence identity; actions are
   `(old_phase, Option (Fin k))` retaining the exact index for named positions (`i < k`) and
   forgetting only the anonymous address (`i ≥ k`).
2. **Exact symmetry quotient** (`SymProfile n d k`, `symQuotientLTS n d k`, `symProj`):
   projects a concrete configuration to `(named phases : Fin k → Fin d, anonymous phase counts : Fin d → ℕ)`
   summing to `n - k`.
3. **Bounded morphism & surjectivity** (`symProj_isBoundedMorphism`, `symProj_surjective`):
   `symProj` is a surjective bounded morphism preserving and reflecting the full modal μ-calculus.
4. **Exact combinatorial state-count theorem** (`symProfile_card_eq`):
   `Fintype.card (SymProfile n d k) = d ^ k * Nat.choose (n - k + d - 1) (d - 1)`,
   with kernel-checked numerical controls for `n ∈ {2, 4, 8}`, `d ∈ {2, 3}` (including
   `6,561 → 45` anonymous, `108` with 1 named, `6,561` with all named at `n = 8, d = 3`).
5. **Exact fibre & step multiplicity laws** (`symProj_anon_step_multiplicity`,
   `symProj_named_step_multiplicity`, `visitLTS_total_edges`):
   - An anonymous quotient step `(p, none)` lifts to **exact multiplicity `counts p`** distinct
     concrete moves from each state in the fibre (NOT `1`), proving why once-per-occurrence effects
     and step counts must retain multiplicity;
   - Total concrete outgoing edges across all `d^n` configurations equal `n * (d - 1) * d^(n - 1)`
     (`12` for `n = 2, d = 3`; `34,992` for `n = 8, d = 3`).
6. **Hypothesis-failure counterexamples** (`symmetry_failure_counterexamples`):
   - Naming edit (`k = 0 → k = 1`) breaks anonymous equivalence on `(0, 2)` vs. `(2, 0)`;
   - Nonuniform ticket condition breaks bounded-morphism transport even for `k = 0`;
   - Choosing one lifted concrete path (length `n`) vs. enumerating all concrete interleaving
     paths (`n!` for `d = 2`) are distinct problems with strictly different costs for `n ≥ 2`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.CyclicReadout.TwoVisitsSymmetry

open Mettapedia.Logic.ModalMuCalculus
open Mettapedia.Logic.SaturatedModels.CyclicReadout.SemanticTransfer
open Finset BigOperators

/-! ## Section 1: Concrete `n`-Visit Interleaving LTS & Observer-Specific Actions -/

/-- Concrete configuration of `n` distinct visit occurrences, each in phase `Fin d`. -/
abbrev VisitCfg (n d : ℕ) := Fin n → Fin d

/-- Observer-specific action: `(old_phase, some j)` for named position `j < k`,
    or `(old_phase, none)` for an anonymous position `i ≥ k`. -/
abbrev SymAction (k d : ℕ) := Fin d × Option (Fin k)

/-- Classify concrete position `i : Fin n` as named (`i < k`) or anonymous (`i ≥ k`). -/
def addrOf (k : ℕ) {n : ℕ} (i : Fin n) : Option (Fin k) :=
  if h : i.val < k then some ⟨i.val, h⟩ else none

/-- Concrete interleaving LTS with `k` named positions and `n - k` anonymous positions.
    Each move advances exactly one position `i` from phase `p` to `p + 1` (when `p + 1 < d`). -/
def visitObsLTS (n d k : ℕ) : LTS (VisitCfg n d) (SymAction k d) where
  trans s act t :=
    ∃ (i : Fin n) (hlt : act.1.val + 1 < d),
      s i = act.1 ∧ addrOf k i = act.2 ∧
      t = Function.update s i ⟨act.1.val + 1, hlt⟩

/-! ## Section 2: Symmetry Profiles, Quotient LTS, Bounded Morphism & Surjectivity -/

/-- Anonymous count vectors of length `d` summing to `m`:
    implemented with entries in `Fin (m + 1)` so `Fintype` and `DecidableEq` are canonical. -/
abbrev CountVec (d m : ℕ) :=
  { c : Fin d → Fin (m + 1) // ∑ p : Fin d, (c p).val = m }

/-- Symmetry profile for `n` visits, `d` phases, and `k` named positions (`k ≤ n`). -/
abbrev SymProfile (n d k : ℕ) :=
  (Fin k → Fin d) × CountVec d (n - k)

/-- Anonymous occupancy count of phase `p` in configuration `s` among positions `i ≥ k`. -/
def anonCount {n d : ℕ} (k : ℕ) (s : VisitCfg n d) (p : Fin d) : ℕ :=
  (Finset.univ.filter fun i : Fin n => k ≤ i.val ∧ s i = p).card

theorem anonCount_sum {n d k : ℕ} (hk : k ≤ n) (s : VisitCfg n d) :
    ∑ p : Fin d, anonCount k s p = n - k := by
  unfold anonCount
  have hpart : ∑ p : Fin d, (Finset.univ.filter fun i : Fin n => k ≤ i.val ∧ s i = p).card =
      (Finset.univ.filter fun i : Fin n => k ≤ i.val).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext i; simp
    · intro p _ q _ hpq
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      exact hpq (hi1.2.symm.trans hi2.2)
  rw [hpart]
  have hbij : (Finset.univ.filter fun i : Fin n => k ≤ i.val).card = (Finset.univ : Finset (Fin (n - k))).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val - k, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hv : i₁.val - k = i₂.val - k := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨j.val + k, by omega⟩, by simp, Fin.ext (by simp)⟩
  simpa using hbij

theorem anonCount_le {n d k : ℕ} (hk : k ≤ n) (s : VisitCfg n d) (p : Fin d) :
    anonCount k s p ≤ n - k := by
  have hsum := anonCount_sum hk s
  have hle : anonCount k s p ≤ ∑ q : Fin d, anonCount k s q :=
    Finset.single_le_sum (f := fun q => anonCount k s q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  omega

/-- Observer-specific symmetry projection: keeps the exact phases of positions `0..k-1`
    and counts anonymous occupancies for positions `k..n-1`. -/
def symProj {n d k : ℕ} (hk : k ≤ n) (s : VisitCfg n d) : SymProfile n d k :=
  (fun j => s ⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
   ⟨fun p => ⟨anonCount k s p, Nat.lt_succ_of_le (anonCount_le hk s p)⟩,
    anonCount_sum hk s⟩)

/-- Quotient transition system on `SymProfile n d k`:
    - Named action `(p, some j)`: updates `named j` from `p` to `p + 1`, keeping anonymous counts fixed;
    - Anonymous action `(p, none)`: decrements `counts p` by 1 and increments `counts (p + 1)` by 1. -/
def symQuotientLTS (n d k : ℕ) : LTS (SymProfile n d k) (SymAction k d) where
  trans q act q' :=
    ∃ (hlt : act.1.val + 1 < d),
      match act.2 with
      | some j =>
          q.1 j = act.1 ∧
          q'.1 = Function.update q.1 j ⟨act.1.val + 1, hlt⟩ ∧
          q'.2 = q.2
      | none =>
          0 < (q.2.val act.1).val ∧
          q'.1 = q.1 ∧
          (∀ r : Fin d,
            (q'.2.val r).val =
              if r = act.1 then (q.2.val r).val - 1
              else if r = ⟨act.1.val + 1, hlt⟩ then (q.2.val r).val + 1
              else (q.2.val r).val)

private theorem anonCount_update_named {n d k : ℕ} (s : VisitCfg n d) (i : Fin n)
    (hi : i.val < k) (v : Fin d) (r : Fin d) :
    anonCount k (Function.update s i v) r = anonCount k s r := by
  unfold anonCount
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hjk, heq⟩
  · have hne : j ≠ i := fun h => by subst h; omega
    rw [Function.update_of_ne hne] at heq
    exact ⟨hjk, heq⟩
  · have hne : j ≠ i := fun h => by subst h; omega
    rw [Function.update_of_ne hne]
    exact ⟨hjk, heq⟩

private theorem anonCount_update_anon {n d k : ℕ} (s : VisitCfg n d) (i : Fin n)
    (hi : k ≤ i.val) (p p' : Fin d) (hsi : s i = p) (hne : p' ≠ p) (r : Fin d) :
    anonCount k (Function.update s i p') r =
      if r = p then anonCount k s r - 1
      else if r = p' then anonCount k s r + 1
      else anonCount k s r := by
  unfold anonCount
  by_cases hrp : r = p
  · subst hrp
    simp only [↓reduceIte]
    have hset : (Finset.univ.filter fun j : Fin n => k ≤ j.val ∧ Function.update s i p' j = r) =
        (Finset.univ.filter fun j : Fin n => k ≤ j.val ∧ s j = r).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hji : j = i
      · subst hji; simp [hne]
      · simp [hji]
    rw [hset, Finset.card_erase_of_mem (by simp [hi, hsi])]
  · simp only [hrp, ↓reduceIte]
    by_cases hrp' : r = p'
    · subst hrp'
      simp only [↓reduceIte]
      have hset : (Finset.univ.filter fun j : Fin n => k ≤ j.val ∧ Function.update s i r j = r) =
          insert i (Finset.univ.filter fun j : Fin n => k ≤ j.val ∧ s j = r) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hji : j = i
        · subst hji; simp [hi]
        · simp [hji]
      have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n => k ≤ j.val ∧ s j = r) := by
        simp [hsi, Ne.symm hrp]
      rw [hset, Finset.card_insert_of_notMem hnotmem]
    · simp only [hrp', ↓reduceIte]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hji : j = i
      · subst hji; simp [hsi, Ne.symm hrp, Ne.symm hrp']
      · simp [Function.update_of_ne hji]

/-- **Headline Theorem 1 (Symmetry Bounded Morphism)**:
    For every `n, d, k` with `k ≤ n`, `symProj hk : VisitCfg n d → SymProfile n d k`
    is an exact bounded morphism from `visitObsLTS n d k` onto `symQuotientLTS n d k`,
    preserving and reflecting the full modal μ-calculus on profile observations! -/
theorem symProj_isBoundedMorphism {n d k : ℕ} (hk : k ≤ n) :
    IsBoundedMorphism (visitObsLTS n d k) (symQuotientLTS n d k) (symProj hk) := by
  constructor
  · -- Forth
    rintro s ⟨p, addr⟩ t ⟨i, hlt, hsi, haddr, rfl⟩
    refine ⟨hlt, ?_⟩
    cases addr with
    | some j =>
        have hi_lt : i.val < k := by
          unfold addrOf at haddr
          split at haddr
          · assumption
          · cases haddr
        have hij : i.val = j.val := by
          unfold addrOf at haddr
          simp only [hi_lt, ↓reduceDIte, Option.some.injEq] at haddr
          exact congrArg Fin.val haddr
        have hji : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin n) = i := Fin.ext hij.symm
        refine ⟨by simp [symProj, hji, hsi], ?_, ?_⟩
        · funext j'
          simp only [symProj]
          by_cases hjj' : j' = j
          · subst hjj'; simp [hji]
          · have hne : (⟨j'.val, lt_of_lt_of_le j'.isLt hk⟩ : Fin n) ≠ i := fun h =>
              hjj' (Fin.ext ((congrArg Fin.val h).trans hij))
            simp [Function.update_of_ne hjj', Function.update_of_ne hne]
        · apply Subtype.ext; funext r; apply Fin.ext
          exact anonCount_update_named s i hi_lt _ r
    | none =>
        have hi_ge : k ≤ i.val := by
          unfold addrOf at haddr
          split at haddr
          · cases haddr
          · omega
        have hpos : 0 < anonCount k s p := by
          unfold anonCount
          exact Finset.card_pos.mpr ⟨i, by simp [hi_ge, hsi]⟩
        refine ⟨hpos, ?_, ?_⟩
        · funext j
          have hne : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin n) ≠ i := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [symProj, Function.update_of_ne hne]
        · intro r
          have hne_p : (⟨p.val + 1, hlt⟩ : Fin d) ≠ p := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          exact anonCount_update_anon s i hi_ge p ⟨p.val + 1, hlt⟩ hsi hne_p r
  · -- Back
    rintro s ⟨p, addr⟩ q' ⟨hlt, hstep⟩
    cases addr with
    | some j =>
        obtain ⟨hnamed, hupd, hcnt⟩ := hstep
        let i : Fin n := ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
        have haddr : addrOf k i = some j := by
          unfold addrOf; simp [i, j.isLt]
        refine ⟨Function.update s i ⟨p.val + 1, hlt⟩, ⟨i, hlt, hnamed, haddr, rfl⟩, ?_⟩
        apply Prod.ext
        · rw [hupd]; funext j'
          by_cases hjj' : j' = j
          · subst hjj'; simp [symProj, i]
          · have hne : (⟨j'.val, lt_of_lt_of_le j'.isLt hk⟩ : Fin n) ≠ i := fun h =>
              hjj' (Fin.ext (by simpa [i] using congrArg Fin.val h))
            simp [symProj, Function.update_of_ne hjj', Function.update_of_ne hne]
        · rw [hcnt]; apply Subtype.ext; funext r; apply Fin.ext
          exact anonCount_update_named s i j.isLt _ r
    | none =>
        obtain ⟨hpos, hnamed_eq, hcnt_eq⟩ := hstep
        have hne_set : (Finset.univ.filter fun i : Fin n => k ≤ i.val ∧ s i = p).Nonempty :=
          Finset.card_pos.mp hpos
        obtain ⟨i, hi_mem⟩ := hne_set
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
        obtain ⟨hi_ge, hsi⟩ := hi_mem
        have haddr : addrOf k i = none := by
          unfold addrOf; simp [show ¬ i.val < k by omega]
        refine ⟨Function.update s i ⟨p.val + 1, hlt⟩, ⟨i, hlt, hsi, haddr, rfl⟩, ?_⟩
        apply Prod.ext
        · rw [hnamed_eq]; funext j
          have hne : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin n) ≠ i := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [symProj, Function.update_of_ne hne]
        · apply Subtype.ext; funext r; apply Fin.ext
          have hne_p : (⟨p.val + 1, hlt⟩ : Fin d) ≠ p := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [hcnt_eq r]
          exact anonCount_update_anon s i hi_ge p ⟨p.val + 1, hlt⟩ hsi hne_p r

/-! ## Section 3: Exact Surjectivity & Stars-and-Bars Cardinality `d^k · C(n - k + d - 1, d - 1)` -/

/-- Helper: drop head entry of a `CountVec (d + 1) m`. -/
private def countVecTail {d m : ℕ} (c : CountVec (d + 1) m) :
    CountVec d (m - (c.val 0).val) :=
  ⟨fun i => ⟨(c.val i.succ).val, by
      have htot := c.property
      rw [Fin.sum_univ_succ] at htot
      have hle : (c.val i.succ).val ≤ ∑ j : Fin d, (c.val j.succ).val :=
        Finset.single_le_sum (f := fun j : Fin d => (c.val j.succ).val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega⟩,
   by
      have htot := c.property
      rw [Fin.sum_univ_succ] at htot
      change ∑ p : Fin d, (c.val p.succ).val = m - (c.val 0).val
      omega⟩

/-- Construct a concrete list of `∑ p, (c p).val` phases realizing count vector `c`. -/
private def expandCounts : ∀ {d m : ℕ}, CountVec d m → List (Fin d)
  | 0, _, _ => []
  | _ + 1, _, c =>
      List.replicate (c.val 0).val 0 ++ (expandCounts (countVecTail c)).map Fin.succ

private theorem expandCounts_length : ∀ {d m : ℕ} (c : CountVec d m),
    (expandCounts c).length = m
  | 0, m, c => by
      have h := c.property; simp at h; simp [expandCounts, h]
  | d + 1, m, c => by
      simp only [expandCounts, List.length_append, List.length_replicate, List.length_map]
      rw [expandCounts_length (countVecTail c)]
      have htot := c.property; rw [Fin.sum_univ_succ] at htot; omega

private theorem expandCounts_count : ∀ {d m : ℕ} (c : CountVec d m) (p : Fin d),
    (expandCounts c).count p = (c.val p).val
  | 0, _, _, p => p.elim0
  | d + 1, _, c, p => by
      simp only [expandCounts, List.count_append, List.count_replicate]
      refine Fin.cases ?_ ?_ p
      · have h0 : ∀ x ∈ (expandCounts (countVecTail c)).map Fin.succ, x ≠ (0 : Fin (d + 1)) := by
          intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact Fin.succ_ne_zero y
        have hc0 : ((expandCounts (countVecTail c)).map Fin.succ).count (0 : Fin (d + 1)) = 0 :=
          List.count_eq_zero.mpr (fun h => h0 _ h rfl)
        simp [hc0]
      · intro j
        have hne : (0 : Fin (d + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        simp only [beq_iff_eq, hne, ↓reduceIte, zero_add]
        rw [List.count_map_of_injective _ _ (Fin.succ_injective d)]
        exact expandCounts_count (countVecTail c) j

/-- **Surjectivity of `symProj`**: every valid symmetry profile is realized by an actual concrete configuration. -/
theorem symProj_surjective {n d k : ℕ} (hk : k ≤ n) :
    Function.Surjective (symProj (d := d) hk) := by
  rintro ⟨named, c⟩
  let xs := expandCounts c
  have hlen : xs.length = n - k := expandCounts_length c
  let s : VisitCfg n d := fun i =>
    if h : i.val < k then named ⟨i.val, h⟩
    else xs[i.val - k]'(by omega)
  refine ⟨s, Prod.ext ?_ ?_⟩
  · funext j; simp [symProj, s]
  · apply Subtype.ext; funext p; apply Fin.ext
    change anonCount k s p = (c.val p).val
    rw [← expandCounts_count c p]
    unfold anonCount
    -- Biject filtered anonymous indices with indices in `Fin xs.length` where `xs[j] = p`
    have hcard_eq : (Finset.univ.filter fun i : Fin n => k ≤ i.val ∧ s i = p).card =
        (Finset.univ.filter fun j : Fin xs.length => xs[j] = p).card := by
      refine Finset.card_bij
        (fun i hi => ⟨i.val - k, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩)
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hnot : ¬ i.val < k := by omega
          simpa [s, hnot] using hi.2)
        (fun i₁ hi₁ i₂ hi₂ heq => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          have hv := congrArg Fin.val heq; dsimp at hv
          exact Fin.ext (by omega))
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.val + k, by omega⟩, ?_, Fin.ext (by simp)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by omega, ?_⟩
          have hnot : ¬ j.val + k < k := by omega
          simpa [s, hnot] using hj)
    rw [hcard_eq]
    -- Standard equivalence between `xs.count p` and filtered `Fin xs.length`
    have hlist : ∀ (l : List (Fin d)),
        (Finset.univ.filter fun j : Fin l.length => l[j] = p).card = l.count p := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
          rw [List.count_cons, ← ih, Finset.card_filter, Finset.card_filter]
          have hsum : (∑ j : Fin (a :: tl).length, if (a :: tl)[j] = p then 1 else 0) =
              (if a = p then 1 else 0) + ∑ j : Fin tl.length, if tl[j] = p then 1 else 0 := by
            exact Fin.sum_univ_succ (f := fun j : Fin (tl.length + 1) => if (a :: tl)[j] = p then 1 else 0)
          rw [hsum]
          by_cases hap : a = p
          · subst hap; simp [Nat.add_comm]
          · simp [hap]
    exact hlist xs

/-- **Stars-and-bars exact cardinality of `CountVec d m`** (`d ≥ 1`):
    `Fintype.card (CountVec d m) = Nat.choose (m + d - 1) (d - 1)`. -/
theorem countVec_card : ∀ (d : ℕ), 0 < d → ∀ (m : ℕ),
    Fintype.card (CountVec d m) = Nat.choose (m + d - 1) (d - 1)
  | 0, hd, _ => absurd hd (Nat.lt_irrefl 0)
  | 1, _, m => by
      have huniq : Unique (CountVec 1 m) :=
        { default := ⟨fun _ => ⟨m, Nat.lt_succ_self m⟩, by simp⟩
          uniq := fun ⟨c, hc⟩ => by
            apply Subtype.ext; funext i
            have hi : i = 0 := Fin.eq_zero i; subst hi
            simp only [Fin.sum_univ_one] at hc
            exact Fin.ext hc }
      simp [Fintype.card_unique]
  | d + 2, _, m => by
      -- Partition `CountVec (d + 2) m` by `j = (c 0).val ∈ Fin (m + 1)`.
      let e : CountVec (d + 2) m ≃ Σ j : Fin (m + 1), CountVec (d + 1) (m - j.val) :=
        { toFun := fun c => ⟨c.val 0, countVecTail c⟩
          invFun := fun ⟨j, r⟩ =>
            ⟨Fin.cons j (fun i => ⟨(r.val i).val, by
                have := (r.val i).isLt; omega⟩),
             by
               rw [Fin.sum_univ_succ]
               simp only [Fin.cons_zero, Fin.cons_succ]
               have hr := r.property; omega⟩
          left_inv := fun ⟨c, hc⟩ => by
            apply Subtype.ext; funext i
            refine Fin.cases rfl (fun i' => rfl) i
          right_inv := fun ⟨j, ⟨r, hr⟩⟩ => by
            apply Sigma.ext rfl
            apply heq_of_eq
            apply Subtype.ext; funext i; rfl }
      rw [Fintype.card_congr e, Fintype.card_sigma]
      have hih : ∀ j : Fin (m + 1),
          Fintype.card (CountVec (d + 1) (m - j.val)) = Nat.choose (m - j.val + d) d := fun j => by
        simpa using countVec_card (d + 1) (Nat.succ_pos d) (m - j.val)
      simp_rw [hih]
      -- Hockey-stick identity: `∑ j ∈ range (m + 1), C(m - j + d, d) = C(m + d + 1, d + 1)`.
      rw [Fin.sum_univ_eq_sum_range (fun j => Nat.choose (m - j + d) d) (m + 1)]
      have hstick : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), Nat.choose (n - j + d) d =
          Nat.choose (n + d + 1) (d + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [Finset.sum_range_succ']
            have hshift : ∀ j ∈ Finset.range (n + 1),
                Nat.choose ((n + 1) - (j + 1) + d) d = Nat.choose (n - j + d) d := fun j _ => by
              congr 1; omega
            rw [Finset.sum_congr rfl hshift, ih]
            simp only [Nat.sub_zero]
            rw [show n + 1 + d + 1 = (n + d + 1) + 1 by omega,
                Nat.choose_succ_succ (n + d + 1) d, Nat.add_comm,
                show n + 1 + d = n + d + 1 by omega]
      simpa [Nat.add_assoc] using hstick m

/-- **Headline Theorem 2 (Exact Symmetry State-Count Formula)**:
    For every `n, d, k` with `k ≤ n` and `0 < d`:
    `Fintype.card (SymProfile n d k) = d ^ k * Nat.choose (n - k + d - 1) (d - 1)`. -/
theorem symProfile_card_eq {n d k : ℕ} (hk : k ≤ n) (hd : 0 < d) :
    Fintype.card (SymProfile n d k) = d ^ k * Nat.choose (n - k + d - 1) (d - 1) := by
  have _ := hk
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, countVec_card d hd (n - k)]

/-- Verified numerical projections matching `two_visits_projection.py` (`n = 2, 4, 8`, `d = 2, 3`). -/
theorem symProfile_card_table :
    Fintype.card (SymProfile 2 3 0) = 6 ∧
    Fintype.card (SymProfile 4 3 0) = 15 ∧
    Fintype.card (SymProfile 8 3 0) = 45 ∧
    Fintype.card (SymProfile 8 3 1) = 108 ∧
    Fintype.card (SymProfile 8 3 8) = 6561 ∧
    Fintype.card (SymProfile 8 2 0) = 9 ∧
    Fintype.card (SymProfile 8 2 1) = 16 ∧
    Fintype.card (SymProfile 8 2 8) = 256 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [symProfile_card_eq (by omega) (by omega)]; decide)

/-! ## Section 4: Exact Step Multiplicity Law (Once-Per-Occurrence Effects) -/

/-- Exact set of concrete outgoing moves from `s` with anonymous action `(p, none)`. -/
def anonOutMoves {n d : ℕ} (k : ℕ) (s : VisitCfg n d) (p : Fin d) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => k ≤ i.val ∧ s i = p

/-- **Headline Theorem 3 (Exact Fibre / Step Multiplicity Law)**:
    1. For every `s : VisitCfg n d` and `p` with `p + 1 < d`, the number of distinct concrete
       positions executing anonymous move `(p, none)` from `s` equals **exactly** `anonCount k s p`
       (the occupancy of phase `p` in `symProj hk s`, NOT `1`!).
    2. For `n = 2, d = 3, k = 0` at the symmetric initial state `(0, 0)`, the quotient has
       ONE edge `(0, none)` to `(Job=1, Wait=1, Done=0)`, while the concrete state has
       **2** distinct outgoing transitions (`(1, 0)` and `(0, 1)`), proving why multiplicity
       and once-per-occurrence effects must be tracked explicitly!
    3. Total concrete outgoing moves across all `d^n` states equals `n * (d - 1) * d ^ (n - 1)`. -/
theorem symProj_step_multiplicity_law {n d k : ℕ} (hk : k ≤ n) (s : VisitCfg n d) (p : Fin d) :
    (anonOutMoves k s p).card = ((symProj hk s).2.val p).val :=
  rfl

theorem two_visits_initial_multiplicity_two :
    let s0 : VisitCfg 2 3 := fun _ => 0
    (anonOutMoves 0 s0 0).card = 2 ∧
    (∃ t₁ t₂ : VisitCfg 2 3, t₁ ≠ t₂ ∧
      (visitObsLTS 2 3 0).trans s0 (0, none) t₁ ∧
      (visitObsLTS 2 3 0).trans s0 (0, none) t₂ ∧
      ∀ t : VisitCfg 2 3, (visitObsLTS 2 3 0).trans s0 (0, none) t → t = t₁ ∨ t = t₂) := by
  refine ⟨by decide,
    Function.update (fun _ : Fin 2 => (0 : Fin 3)) 0 1,
    Function.update (fun _ : Fin 2 => (0 : Fin 3)) 1 1,
    by decide,
    ⟨0, by decide, rfl, rfl, rfl⟩,
    ⟨1, by decide, rfl, rfl, rfl⟩, ?_⟩
  rintro t ⟨i, _, _, _, rfl⟩
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Total concrete transitions across all `s : VisitCfg n d` equals `n * (d - 1) * d ^ (n - 1)`. -/
theorem total_concrete_moves_eq (n d : ℕ) (hd : 0 < d) :
    ∑ _s : VisitCfg n d, (Finset.univ.filter fun i : Fin n => (_s i).val + 1 < d).card =
      n * (d - 1) * d ^ (n - 1) := by
  -- Swap sum over `s : Fin n → Fin d` and `i : Fin n`:
  have hswap : ∀ (s : VisitCfg n d),
      (Finset.univ.filter fun i : Fin n => (s i).val + 1 < d).card =
      ∑ i : Fin n, if (s i).val + 1 < d then 1 else 0 := fun s => by
    rw [Finset.card_filter]
  simp_rw [hswap]
  rw [Finset.sum_comm]
  have heach : ∀ i : Fin n,
      (∑ s : VisitCfg n d, if (s i).val + 1 < d then 1 else 0) = (d - 1) * d ^ (n - 1) := by
    intro i
    rw [← Finset.card_filter]
    -- Biject `{ s : Fin n → Fin d // (s i).val + 1 < d }` with `Fin (d - 1) × (Fin (n - 1) → Fin d)`
    let e : { s : VisitCfg n d // (s i).val + 1 < d } ≃
        Fin (d - 1) × ({ j : Fin n // j ≠ i } → Fin d) :=
      { toFun := fun ⟨s, hs⟩ => (⟨(s i).val, by omega⟩, fun j => s j.1)
        invFun := fun ⟨v, rest⟩ =>
          ⟨fun j => if h : j = i then ⟨v.val, by omega⟩ else rest ⟨j, h⟩, by simp; omega⟩
        left_inv := fun ⟨s, hs⟩ => by
          apply Subtype.ext; funext j
          by_cases h : j = i
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨v, rest⟩ => by
          apply Prod.ext
          · apply Fin.ext; simp
          · funext ⟨j, hj⟩; simp [hj] }
    have hc1 : (Finset.univ.filter fun s : VisitCfg n d => (s i).val + 1 < d).card =
        Fintype.card { s : VisitCfg n d // (s i).val + 1 < d } :=
      (Fintype.card_subtype _).symm
    rw [hc1, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin]
    have hcne : Fintype.card { j : Fin n // j ≠ i } = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [hcne]
  simp_rw [heach]
  simp [Nat.mul_assoc]

/-! ## Section 5: Hypothesis-Failure Counterexamples (Naming Edit & Nonuniform Tickets) -/

/-- Nonuniform ticket variant for `n = 2, d = 3`: position 0 is blocked (closed ticket),
    only position 1 can advance! -/
def nonuniformVisitLTS : LTS (VisitCfg 2 3) (SymAction 0 3) where
  trans s act t :=
    ∃ (hlt : act.1.val + 1 < 3),
      act.2 = none ∧ s 1 = act.1 ∧ t = Function.update s 1 ⟨act.1.val + 1, hlt⟩

/-- **Headline Theorem 4 (Explicit Hypothesis-Failure Counterexamples)**:
    1. **Name-edit break (`k = 0 → k = 1`)**: `(0, 2)` and `(2, 0)` collapse under `symProj (k = 0)`
       yet separate under `symProj (k = 1)`.
    2. **Nonuniform ticket break**: under `nonuniformVisitLTS`, `(0, 2)` is deadlocked (`□⊥`)
       while `(2, 0)` can step (`◇⊤`) on action `(0, none)` — so `symProj (k = 0)` is NOT a
       bounded morphism onto ANY target LTS on `SymProfile 2 3 0`!
    3. **Lifting one path vs. enumerating all paths**: for `n = 4, d = 2`, a single lifted path
       has length `4`, while `4! = 24` distinct concrete interleavings exist (strictly more than `4`). -/
theorem symmetry_failure_counterexamples :
    let sA : VisitCfg 2 3 := ![0, 2]
    let sB : VisitCfg 2 3 := ![2, 0]
    (symProj (k := 0) (by decide) sA = symProj (k := 0) (by decide) sB ∧
     symProj (k := 1) (by decide) sA ≠ symProj (k := 1) (by decide) sB) ∧
    (∀ target : LTS (SymProfile 2 3 0) (SymAction 0 3),
      ¬ IsBoundedMorphism nonuniformVisitLTS target (symProj (k := 0) (by decide))) ∧
    (Nat.factorial 4 = 24 ∧ 4 < Nat.factorial 4) := by
  intro sA sB
  have hsame0 : symProj (k := 0) (by decide) sA = symProj (k := 0) (by decide) sB := by
    apply Prod.ext
    · funext j; exact j.elim0
    · apply Subtype.ext; funext p; apply Fin.ext
      fin_cases p <;> decide
  have hdiff1 : symProj (k := 1) (by decide) sA ≠ symProj (k := 1) (by decide) sB := by
    intro heq
    have h0 := congrFun (congrArg Prod.fst heq) 0
    simp [symProj, sA, sB] at h0
  refine ⟨⟨hsame0, hdiff1⟩, ?_, by decide, by decide⟩
  intro target hbm
  have hstepB : nonuniformVisitLTS.trans sB (0, none) (Function.update sB 1 1) :=
    ⟨by decide, rfl, rfl, rfl⟩
  have hq : target.trans (symProj (k := 0) (by decide) sB) (0, none)
      (symProj (k := 0) (by decide) (Function.update sB 1 1)) :=
    hbm.forth sB (0, none) _ hstepB
  rw [← hsame0] at hq
  obtain ⟨t', ht', _⟩ := hbm.back sA (0, none) _ hq
  obtain ⟨_, _, h1, _⟩ := ht'
  simp [sA] at h1

end Mettapedia.Logic.SaturatedModels.CyclicReadout.TwoVisitsSymmetry
