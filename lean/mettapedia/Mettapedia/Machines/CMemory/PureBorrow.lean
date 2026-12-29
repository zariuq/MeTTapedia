module

public import Mettapedia.Machines.CMemory.Borrowing
public import Lean.Elab.Tactic.Omega

/-!
# Pure Borrow: Relay Memory-Bubble Core and History/Memory Equivalence

This module formalizes a strict (call-by-value, monomorphic) core calculus for
Pure Borrow (Matsushita & Ishii, PLDI 2026) over a single shared syntax with two
operational semantics:

1. **Mutative semantics (`MutStep`)**: executes with an explicit global heap
   `Heap := Loc → Option Expr`, updating references destructively in place,
   allocating fresh locations on `newRef`, and deallocating locations on `freeRef`.
2. **History-based pure semantics (`HistStep`)**: executes with zero global
   memory. Owned references carry their values directly; live lifetime tokens
   `Now α` and ended lifetime tokens `End α` carry borrow-update histories
   `Hist := List (BorPath × CellVal)` recording updates along borrow paths;
   `reclaim` restores the lender's updated value purely by replaying the recorded
   history.

The shared core supports all five ownership/borrowing mechanisms together with
genuine nondeterministic parallel evaluation:
- linear ownership (`Ref T`, `newRef`, `freeRef`) with leak freedom,
- exclusive mutable borrowing and arbitrary-depth nested reborrowing
  (`borrow`, `joinMut`, `derefMut`, `readMut`, `updateRef`, `dropMut`),
- shared read-only borrowing (`share`, `copyShare`, `dropShare`, `derefShare`, `copyVal`),
- disjoint pair splitting (`splitMut`, `splitShare`) bridged directly to
  `CMemory.Borrowing.Region`, `regionGeometry`, `Loan`, `Ordered`, `Access`,
  and `exclusive_access_disjoint`,
- scoped lifetime introduction, ending, and reclamation
  (`withLifetime`, `endLifetime`, `reclaim`, `execBO`, `sexecBO`),
- nondeterministic parallel evaluation (`par` and `parBO`).

Metatheory established constructively (zero holes, zero custom axioms):
- **Theorem 5.1** (`hist_strong_confluence`, `hist_church_rosser`,
  `hist_normal_form_unique`): exact diamond property and Church–Rosser confluence
  for `HistStep`.
- **Theorems 5.2 & 5.3** (`typed_implies_assoc`, `assoc_terminal_leak_free`):
  every well-typed closed program starts associated, and every terminal associated
  configuration of an ownership-free type has empty global heap.
- **Theorem 5.4** (`safe_mut_progress`, `safe_hist_progress`): progress for both
  semantics on all associated non-terminal configurations.
- **Theorem 5.5 & Corollaries 5.6, 5.8** (`assoc_bisimulation`,
  `assoc_preservation_mut`, `assoc_preservation_hist`, `mut_behavior_unique`,
  `mut_iff_hist_value`): full forward/backward lockstep bisimulation between
  `MutStep` and `HistStep`, safety preservation, behavior uniqueness under
  nondeterminism, and observable equivalence between the mutative and history
  semantics.
- **Spatial Loans Bridge** (`borPathGeometry`, `pureBorrow_spatial_exclusive_disjoint`,
  `pureBorrow_spatial_split_writable`, `pureBorrow_spatial_overlap_refused`):
  native `CMemory.Borrowing.Geometry BorPath` instantiation without depth bounds.
- **Constructive Controls** (Section 10): 4 positive controls (Pure Borrow Fig. 23,
  parallel split-borrow non-trivial diamond in both orders, shared parallel reads +
  reclaim + write, nested reborrow `Mut [β, α]` propagation) and 5 negative controls
  (early free while borrowed, write while shared, leaked `Ref`, early reclaim before
  `endLifetime`, overlapping mutable split).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CMemory.PureBorrow

open Mettapedia.Machines.CMemory.Borrowing

/-! ## Section 1: Lifetimes, Locations, Borrow Paths, and Path Independence -/

/-- Static/dynamic lifetime identifier. -/
abbrev Lif := Nat

/-- Heap location identifier (used only by the mutative semantics). -/
abbrev Loc := Nat

/-- Borrow identifier uniquely determined by its lifetime and per-lifetime counter. -/
structure BorId where
  lif : Lif
  idx : Nat
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

/-- One navigation step inside a borrowed value tree. -/
inductive PathStep where
  | deref
  | fst
  | snd
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

/-- Borrow path identifying a sub-component of a borrowed object. -/
inductive BorPath where
  | base (δ : BorId)
  | step (p : BorPath) (s : PathStep)
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

namespace BorPath

/-- Root borrow identifier of a borrow path. -/
def root : BorPath → BorId
  | base δ => δ
  | step p _ => p.root

/-- Number of pair-splitting steps (`.fst` or `.snd`) along a path. -/
def splitDepth : BorPath → Nat
  | base _ => 0
  | step p .deref => p.splitDepth
  | step p .fst => p.splitDepth + 1
  | step p .snd => p.splitDepth + 1

/-- Total length of a borrow path. -/
def depth : BorPath → Nat
  | base _ => 0
  | step p _ => p.depth + 1

/-- Prefix order on borrow paths: `Prefix p q` means `q` extends `p`. -/
inductive Prefix : BorPath → BorPath → Prop where
  | refl (p : BorPath) : Prefix p p
  | step {p q : BorPath} (s : PathStep) : Prefix p q → Prefix p (.step q s)

/-- Prefix order is transitive. -/
theorem Prefix.trans {p q r : BorPath} (hpq : Prefix p q) (hqr : Prefix q r) : Prefix p r := by
  induction hqr with
  | refl => exact hpq
  | step s _ ih => exact Prefix.step s ih

/-- Prefix implies depth inequality. -/
theorem Prefix.depth_le {p q : BorPath} (h : Prefix p q) : p.depth ≤ q.depth := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ _ ih => exact Nat.le_trans ih (Nat.le_succ _)

/-- Prefix implies split-depth inequality. -/
theorem Prefix.splitDepth_le {p q : BorPath} (h : Prefix p q) : p.splitDepth ≤ q.splitDepth := by
  induction h with
  | refl => exact Nat.le_refl _
  | step s _ ih =>
    cases s <;> simp only [splitDepth] <;> omega

/-- Prefix preserves root borrow identifier. -/
theorem Prefix.root_eq {p q : BorPath} (h : Prefix p q) : p.root = q.root := by
  induction h with
  | refl => rfl
  | step _ _ ih => exact ih

/-- Prefix order is antisymmetric. -/
theorem Prefix.antisymm {p q : BorPath} (hpq : Prefix p q) (hqp : Prefix q p) : p = q := by
  cases hpq with
  | refl => rfl
  | step s h =>
    have h1 := h.depth_le
    have h2 := hqp.depth_le
    simp only [depth] at h2
    omega

/-- A path cannot be a prefix of a strict ancestor. -/
theorem Prefix.not_step_left {p : BorPath} {s : PathStep} : ¬Prefix (.step p s) p := by
  intro h
  have hd := h.depth_le
  simp only [depth] at hd
  omega

/-- Inversion of `Prefix (.step p s₁) (.step q s₂)`. -/
theorem Prefix.of_step_ne {p q : BorPath} {s₁ s₂ : PathStep}
    (h : Prefix (.step p s₁) (.step q s₂)) :
    (p = q ∧ s₁ = s₂) ∨ Prefix (.step p s₁) q := by
  cases h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | step _ h' => exact Or.inr h'

/-- Two sibling steps `p.s₁` and `p.s₂` with `s₁ ≠ s₂` are never prefixes of a common extension. -/
theorem Prefix.disjoint_siblings {p q : BorPath} {s₁ s₂ : PathStep}
    (hne : s₁ ≠ s₂) (h1 : Prefix (.step p s₁) q) (h2 : Prefix (.step p s₂) q) : False := by
  induction q with
  | base δ =>
    cases h1
  | step q' s ih =>
    rcases Prefix.of_step_ne h1 with ⟨rfl, rfl⟩ | h1'
    · rcases Prefix.of_step_ne h2 with ⟨_, hs⟩ | h2'
      · exact hne hs.symm
      · have hd := h2'.depth_le
        simp only [depth] at hd
        omega
    · rcases Prefix.of_step_ne h2 with ⟨rfl, rfl⟩ | h2'
      · have hd := h1'.depth_le
        simp only [depth] at hd
        omega
      · exact ih h1' h2'

/-- Every path with root `δ` is an extension of `base δ`. -/
theorem Prefix.base_root (p : BorPath) : Prefix (.base p.root) p := by
  induction p with
  | base δ => exact Prefix.refl _
  | step p s ih => exact Prefix.step s ih

/-- Decidable Boolean check for prefix order. -/
def isPrefix : BorPath → BorPath → Bool
  | p, q =>
    if p = q then true
    else
      match q with
      | base _ => false
      | step q' _ => isPrefix p q'

theorem isPrefix_eq_true_iff (p q : BorPath) : isPrefix p q = true ↔ Prefix p q := by
  induction q with
  | base δ =>
    constructor
    · intro h
      unfold isPrefix at h
      by_cases heq : p = base δ
      · subst heq; exact Prefix.refl _
      · rw [ite_eq_right_iff.mpr (fun h => absurd h heq)] at h; cases h
    · intro h
      cases h
      simp [isPrefix]
  | step q' s ih =>
    constructor
    · intro h
      unfold isPrefix at h
      by_cases heq : p = step q' s
      · subst heq; exact Prefix.refl _
      · rw [ite_eq_right_iff.mpr (fun h => absurd h heq)] at h
        exact Prefix.step s (ih.mp h)
    · intro h
      cases h with
      | refl => simp [isPrefix]
      | step _ h' =>
        unfold isPrefix
        by_cases heq : p = step q' s
        · rw [ite_eq_left_iff.mpr (fun h => absurd heq h)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h heq)]
          exact ih.mpr h'

instance (p q : BorPath) : Decidable (Prefix p q) :=
  decidable_of_iff (isPrefix p q = true) (isPrefix_eq_true_iff p q)

/-- Two paths are independent iff neither is a prefix of the other. -/
def Indep (p q : BorPath) : Prop := ¬Prefix p q ∧ ¬Prefix q p

instance (p q : BorPath) : Decidable (Indep p q) :=
  inferInstanceAs (Decidable (¬Prefix p q ∧ ¬Prefix q p))

theorem Indep.symm {p q : BorPath} (h : Indep p q) : Indep q p := ⟨h.2, h.1⟩

theorem Indep.ne {p q : BorPath} (h : Indep p q) : p ≠ q := by
  intro heq; subst heq; exact h.1 (Prefix.refl _)

theorem Indep.of_root_ne {p q : BorPath} (h : p.root ≠ q.root) : Indep p q :=
  ⟨fun hpq => h hpq.root_eq, fun hqp => h hqp.root_eq.symm⟩

theorem Indep.of_step_ne (p : BorPath) {s₁ s₂ : PathStep} (h : s₁ ≠ s₂) :
    Indep (.step p s₁) (.step p s₂) :=
  ⟨fun h1 => Prefix.disjoint_siblings h h1 (Prefix.refl _),
   fun h2 => Prefix.disjoint_siblings h (Prefix.refl _) h2⟩

theorem Indep.extend_left {p q : BorPath} (h : Indep p q) (s : PathStep) :
    Indep (.step p s) q := by
  refine ⟨?_, ?_⟩
  · intro h1
    exact h.1 (Prefix.trans (Prefix.step s (Prefix.refl p)) h1)
  · intro h2
    cases h2 with
    | refl => exact h.1 (Prefix.step s (Prefix.refl p))
    | step _ h2' => exact h.2 h2'

theorem Indep.extend_right {p q : BorPath} (h : Indep p q) (s : PathStep) :
    Indep p (.step q s) := (h.symm.extend_left s).symm

theorem Indep.extend {p q : BorPath} (h : Indep p q) (s₁ s₂ : PathStep) :
    Indep (.step p s₁) (.step q s₂) :=
  (h.extend_left s₁).extend_right s₂

/-- Any two paths with the same root are either comparable or diverge at distinct sibling steps. -/
theorem trichotomy_or_diverge (p q : BorPath) :
    Prefix p q ∨ Prefix q p ∨
    (p.root ≠ q.root) ∨
    (∃ r s₁ s₂, s₁ ≠ s₂ ∧ Prefix (.step r s₁) p ∧ Prefix (.step r s₂) q) := by
  induction p with
  | base δ =>
    by_cases hr : δ = q.root
    · subst hr; exact Or.inl (Prefix.base_root q)
    · exact Or.inr (Or.inr (Or.inl hr))
  | step p' s₁ ih =>
    rcases ih with hpq | hqp | hroot | ⟨r, a, b, hne, ha, hb⟩
    · by_cases hcur : Prefix (.step p' s₁) q
      · exact Or.inl hcur
      · have hstep : q = p' ∨ ∃ s₂, s₂ ≠ s₁ ∧ Prefix (.step p' s₂) q := by
          induction q with
          | base δ =>
            cases hpq
            exact Or.inl rfl
          | step q' s₂ ihq =>
            cases hpq with
            | refl => exact Or.inl rfl
            | step _ hpq' =>
              by_cases hcur' : Prefix (.step p' s₁) q'
              · exact absurd (Prefix.step s₂ hcur') hcur
              · rcases ihq hpq' hcur' with rfl | ⟨s₃, hne3, hs3⟩
                · refine Or.inr ⟨s₂, ?_, Prefix.refl _⟩
                  intro heq; subst heq; exact hcur (Prefix.refl _)
                · exact Or.inr ⟨s₃, hne3, Prefix.step s₂ hs3⟩
        rcases hstep with rfl | ⟨s₂, hne2, hs2⟩
        · exact Or.inr (Or.inl (Prefix.step s₁ (Prefix.refl _)))
        · exact Or.inr (Or.inr (Or.inr ⟨p', s₁, s₂, hne2.symm, Prefix.refl _, hs2⟩))
    · exact Or.inr (Or.inl (Prefix.step s₁ hqp))
    · exact Or.inr (Or.inr (Or.inl hroot))
    · exact Or.inr (Or.inr (Or.inr ⟨r, a, b, hne, Prefix.step s₁ ha, hb⟩))

/-- Two paths have a pair-split divergence (different roots, or `.fst` vs `.snd` at a common ancestor). -/
def PairDisjoint (p q : BorPath) : Prop :=
  p.root ≠ q.root ∨
  ∃ r, (Prefix (.step r .fst) p ∧ Prefix (.step r .snd) q) ∨
       (Prefix (.step r .snd) p ∧ Prefix (.step r .fst) q)

theorem PairDisjoint.indep {p q : BorPath} (h : PairDisjoint p q) : Indep p q := by
  rcases h with hroot | ⟨r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact Indep.of_root_ne hroot
  · refine ⟨?_, ?_⟩
    · intro hpq; exact Prefix.disjoint_siblings (by decide) (Prefix.trans h1 hpq) h2
    · intro hqp; exact Prefix.disjoint_siblings (by decide) h1 (Prefix.trans h2 hqp)
  · refine ⟨?_, ?_⟩
    · intro hpq; exact Prefix.disjoint_siblings (by decide) h2 (Prefix.trans h1 hpq)
    · intro hqp; exact Prefix.disjoint_siblings (by decide) (Prefix.trans h2 hqp) h1

end BorPath

/-! ## Section 2: Bridge to `CMemory.Borrowing` (`Region`, `Loan`, `Ordered`, `Access`) -/

/-- Injective Cantor pairing encoding a `BorId` as a `CMemory.Borrowing.Region.root`. -/
def borRootKey (δ : BorId) : Nat :=
  let s := δ.lif + δ.idx
  s * (s + 1) / 2 + δ.idx

private theorem mul_succ_even (a : Nat) : ∃ m, a * (a + 1) = 2 * m := by
  induction a with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + (k + 1), ?_⟩
    have hexp : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
      calc (k + 1) * (k + 1 + 1) = (k + 1) * (k + 1) + (k + 1) * 1 := Nat.mul_add _ _ _
        _ = (k + 1) * k + (k + 1) * 1 + (k + 1) * 1 := by rw [Nat.mul_add (k + 1) k 1]
        _ = k * (k + 1) + 2 * (k + 1) := by rw [Nat.mul_comm (k + 1) k]; omega
    omega

private theorem tri_lt_of_lt {a b : Nat} (h : a < b) :
    a * (a + 1) / 2 + a < b * (b + 1) / 2 := by
  have h1 : a + 1 ≤ b := h
  have h2 : (a + 1) * (a + 2) ≤ b * (b + 1) := Nat.mul_le_mul h1 (Nat.add_le_add_right h1 1)
  have hdiv : (a + 1) * (a + 2) / 2 ≤ b * (b + 1) / 2 := Nat.div_le_div_right h2
  obtain ⟨m, hm⟩ := mul_succ_even a
  have hm2 : (a + 1) * (a + 2) = 2 * (m + a + 1) := by
    have : (a + 1) * (a + 2) = a * (a + 1) + 2 * (a + 1) := by
      calc (a + 1) * (a + 2) = (a + 1) * a + (a + 1) * 2 := Nat.mul_add _ _ _
        _ = a * (a + 1) + 2 * (a + 1) := by rw [Nat.mul_comm (a + 1) a, Nat.mul_comm (a + 1) 2]
    omega
  have hstep : a * (a + 1) / 2 + (a + 1) = (a + 1) * (a + 2) / 2 := by
    rw [hm, hm2]
    omega
  omega

theorem borRootKey_injective : Function.Injective borRootKey := by
  intro a b h
  cases a with | mk al ai =>
  cases b with | mk bl bi =>
  simp only [borRootKey] at h
  have h1 : ai ≤ al + ai := Nat.le_add_left ai al
  have h2 : bi ≤ bl + bi := Nat.le_add_left bi bl
  rcases Nat.lt_trichotomy (al + ai) (bl + bi) with hlt | heq | hgt
  · have ht := tri_lt_of_lt hlt
    omega
  · have htri : (al + ai) * (al + ai + 1) / 2 = (bl + bi) * (bl + bi + 1) / 2 := by rw [heq]
    rw [htri] at h
    have hidx : ai = bi := Nat.add_left_cancel h
    have hlif : al = bl := Nat.add_right_cancel (hidx ▸ heq)
    simp [hlif, hidx]
  · have ht := tri_lt_of_lt hgt
    omega

/-- Dyadic slot region associated with a borrow path inside an allocation
root of width `2 ^ maxDepth`. Pair splits bisect the region into disjoint halves;
`deref` accesses the contained reference target within the same region. -/
def regionOf (root maxDepth : Nat) : BorPath → Borrowing.Region
  | .base _ => ⟨root, 0, 2 ^ maxDepth⟩
  | .step p .deref => regionOf root maxDepth p
  | .step p .fst =>
    let r := regionOf root maxDepth p
    ⟨r.root, r.first, r.count / 2⟩
  | .step p .snd =>
    let r := regionOf root maxDepth p
    ⟨r.root, r.first + r.count / 2, r.count / 2⟩

theorem regionOf_root (root D : Nat) (p : BorPath) :
    (regionOf root D p).root = root := by
  induction p with
  | base _ => rfl
  | step p s ih =>
    cases s <;> simp [regionOf, ih]

theorem regionOf_count (root D : Nat) (p : BorPath) (hd : p.splitDepth ≤ D) :
    (regionOf root D p).count = 2 ^ (D - p.splitDepth) := by
  induction p with
  | base _ => simp [regionOf, BorPath.splitDepth]
  | step p s ih =>
    cases s with
    | deref =>
      simp only [regionOf, BorPath.splitDepth] at hd ⊢
      exact ih hd
    | fst =>
      simp only [BorPath.splitDepth] at hd
      have hp : p.splitDepth ≤ D := by omega
      have hih := ih hp
      simp only [regionOf, BorPath.splitDepth, hih]
      have hexp : D - p.splitDepth = (D - (p.splitDepth + 1)) + 1 := by omega
      rw [hexp, Nat.pow_succ]
      omega
    | snd =>
      simp only [BorPath.splitDepth] at hd
      have hp : p.splitDepth ≤ D := by omega
      have hih := ih hp
      simp only [regionOf, BorPath.splitDepth, hih]
      have hexp : D - p.splitDepth = (D - (p.splitDepth + 1)) + 1 := by omega
      rw [hexp, Nat.pow_succ]
      omega

theorem regionOf_contains_step (root D : Nat) (p : BorPath) (s : PathStep)
    (hd : (BorPath.step p s).splitDepth ≤ D) :
    (regionOf root D p).Contains (regionOf root D (.step p s)) := by
  cases s with
  | deref =>
    exact Borrowing.Region.contains_refl _
  | fst =>
    simp only [BorPath.splitDepth] at hd
    have hc := regionOf_count root D p (by omega)
    have hexp : D - p.splitDepth = (D - (p.splitDepth + 1)) + 1 := by omega
    show (regionOf root D p).root = (regionOf root D p).root ∧
      (regionOf root D p).first ≤ (regionOf root D p).first ∧
      (regionOf root D p).first + (regionOf root D p).count / 2 ≤
      (regionOf root D p).first + (regionOf root D p).count
    refine ⟨rfl, Nat.le_refl _, ?_⟩
    rw [hc, hexp, Nat.pow_succ]
    omega
  | snd =>
    simp only [BorPath.splitDepth] at hd
    have hc := regionOf_count root D p (by omega)
    have hexp : D - p.splitDepth = (D - (p.splitDepth + 1)) + 1 := by omega
    show (regionOf root D p).root = (regionOf root D p).root ∧
      (regionOf root D p).first ≤ (regionOf root D p).first + (regionOf root D p).count / 2 ∧
      (regionOf root D p).first + (regionOf root D p).count / 2 + (regionOf root D p).count / 2 ≤
      (regionOf root D p).first + (regionOf root D p).count
    refine ⟨rfl, ?_, ?_⟩
    · omega
    · rw [hc, hexp, Nat.pow_succ]
      omega

theorem regionOf_contains_of_prefix (root D : Nat) {p q : BorPath}
    (hd : q.splitDepth ≤ D) (hpq : BorPath.Prefix p q) :
    (regionOf root D p).Contains (regionOf root D q) := by
  induction hpq with
  | refl => exact Borrowing.Region.contains_refl _
  | step s _ ih =>
    have hd' : _ ≤ D :=
      Nat.le_trans (BorPath.Prefix.splitDepth_le (BorPath.Prefix.step s (BorPath.Prefix.refl _))) hd
    exact Borrowing.Region.contains_trans (ih hd') (regionOf_contains_step root D _ s hd)

theorem regionOf_fst_snd_disjoint (root D : Nat) (p : BorPath) :
    (regionOf root D (.step p .fst)).Disjoint (regionOf root D (.step p .snd)) := by
  apply Or.inr
  apply Or.inl
  show (regionOf root D p).first + (regionOf root D p).count / 2 ≤
    (regionOf root D p).first + (regionOf root D p).count / 2
  exact Nat.le_refl _

/-- Pair-disjoint borrow paths map to disjoint `CMemory.Borrowing.Region`s. -/
theorem regionOf_pairDisjoint {rootOf : BorId → Nat} (hinj : Function.Injective rootOf)
    (D : Nat) {p q : BorPath} (hdp : p.splitDepth ≤ D) (hdq : q.splitDepth ≤ D)
    (hdisj : BorPath.PairDisjoint p q) :
    (regionOf (rootOf p.root) D p).Disjoint (regionOf (rootOf q.root) D q) := by
  rcases hdisj with hroot | ⟨r, ⟨hp, hq⟩ | ⟨hp, hq⟩⟩
  · apply Or.inl
    rw [regionOf_root, regionOf_root]
    intro heq
    exact hroot (hinj heq)
  · have hpr : p.root = r.root := hp.root_eq.symm
    have hqr : q.root = r.root := hq.root_eq.symm
    rw [hpr, hqr]
    exact Borrowing.Region.disjoint_subregions
      (regionOf_fst_snd_disjoint (rootOf r.root) D r)
      (regionOf_contains_of_prefix (rootOf r.root) D hdp hp)
      (regionOf_contains_of_prefix (rootOf r.root) D hdq hq)
  · have hpr : p.root = r.root := hp.root_eq.symm
    have hqr : q.root = r.root := hq.root_eq.symm
    rw [hpr, hqr]
    exact Borrowing.Region.disjoint_symm <|
      Borrowing.Region.disjoint_subregions
        (regionOf_fst_snd_disjoint (rootOf r.root) D r)
        (regionOf_contains_of_prefix (rootOf r.root) D hdq hq)
        (regionOf_contains_of_prefix (rootOf r.root) D hdp hp)

/-- Concrete bridge record mapping a live Pure Borrow loan into `CMemory.Borrowing.Loan`. -/
structure BorrowLoan where
  loanId : Nat
  path : BorPath
  mode : Borrowing.Mode
  ancestors : List Nat
  deriving DecidableEq, Repr, BEq

/-- Translate a Pure Borrow loan into a `CMemory.Borrowing.Loan` using `borRootKey`. -/
def BorrowLoan.toCMemory (D : Nat) (bl : BorrowLoan) : Borrowing.Loan :=
  ⟨bl.loanId, regionOf (borRootKey bl.path.root) D bl.path, bl.mode, bl.ancestors⟩

/-- Lineage-ordered list of Pure Borrow loans induces `CMemory.Borrowing.Ordered`. -/
def BorrowLoansOrdered (ls : List BorrowLoan) : Prop :=
  ∀ l ∈ ls, ∀ anc ∈ l.ancestors, anc < l.loanId

theorem borrowLoans_toCMemory_ordered (D : Nat) {ls : List BorrowLoan}
    (h : BorrowLoansOrdered ls) :
    Borrowing.Ordered (ls.map (BorrowLoan.toCMemory D)) := by
  intro l hmem parent hanc
  rcases List.mem_map.mp hmem with ⟨bl, hbl, rfl⟩
  exact h bl hbl parent hanc

/-- Direct bridge to `CMemory.Borrowing.exclusive_access_disjoint`: any two
distinct usable Pure Borrow loans where at least one writes operate on disjoint
`CMemory.Borrowing.Region`s. -/
theorem pureBorrow_exclusive_access_disjoint (D : Nat) {ls : List BorrowLoan}
    (hord : BorrowLoansOrdered ls) {a b : Nat} {x y : Borrowing.Region} {writeB : Bool}
    (hne : a ≠ b)
    (ha : Borrowing.Access (ls.map (BorrowLoan.toCMemory D)) a x true)
    (hb : Borrowing.Access (ls.map (BorrowLoan.toCMemory D)) b y writeB) :
    x.Disjoint y :=
  Borrowing.exclusive_access_disjoint (borrowLoans_toCMemory_ordered D hord) hne ha hb

/-- Splitting an exclusive parent loan on path `p` into child loans on `p.fst` and
`p.snd` yields an `Ordered` `CMemory.Borrowing` loan table in which BOTH split
children simultaneously hold exclusive write `Access`. -/
theorem split_mut_loans_both_writable (D : Nat) (p : BorPath)
    {idP idL idR : Nat} (hPL : idP < idL) (hPR : idP < idR) :
    let blP : BorrowLoan := ⟨idP, p, .exclusive, []⟩
    let blL : BorrowLoan := ⟨idL, .step p .fst, .exclusive, [idP]⟩
    let blR : BorrowLoan := ⟨idR, .step p .snd, .exclusive, [idP]⟩
    let loans := [blP, blL, blR].map (BorrowLoan.toCMemory D)
    Borrowing.Ordered loans ∧
    Borrowing.Access loans idL (blL.toCMemory D).region true ∧
    Borrowing.Access loans idR (blR.toCMemory D).region true := by
  intro blP blL blR loans
  have hdisj : (regionOf (borRootKey p.root) D (.step p .fst)).Disjoint
      (regionOf (borRootKey p.root) D (.step p .snd)) :=
    regionOf_fst_snd_disjoint (borRootKey p.root) D p
  have hord : BorrowLoansOrdered [blP, blL, blR] := by
    intro l hmem anc hanc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · cases hanc
    · simp only [blL, List.mem_singleton] at hanc; subst hanc; exact hPL
    · simp only [blR, List.mem_singleton] at hanc; subst hanc; exact hPR
  refine ⟨borrowLoans_toCMemory_ordered D hord, ?_, ?_⟩
  · refine ⟨blL.toCMemory D, by simp [loans], rfl, Borrowing.Region.contains_refl _, fun _ => rfl, ?_⟩
    intro other hmem hne hoverlap
    simp only [loans, List.map, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact Or.inl (by simp [blL, blP, BorrowLoan.toCMemory])
    · exact absurd rfl hne
    · exact absurd hdisj hoverlap
  · refine ⟨blR.toCMemory D, by simp [loans], rfl, Borrowing.Region.contains_refl _, fun _ => rfl, ?_⟩
    intro other hmem hne hoverlap
    simp only [loans, List.map, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact Or.inl (by simp [blR, blP, BorrowLoan.toCMemory])
    · exact absurd (Borrowing.Region.disjoint_symm hdisj) hoverlap
    · exact absurd rfl hne

/-- Two duplicated `.shared` loans over the same borrow path permit simultaneous
read `Access` while rejecting write `Access`. -/
theorem shared_loans_read_only (D : Nat) (p : BorPath) {id₁ id₂ : Nat} (hne : id₁ ≠ id₂) :
    let bl₁ : BorrowLoan := ⟨id₁, p, .shared, []⟩
    let bl₂ : BorrowLoan := ⟨id₂, p, .shared, []⟩
    let loans := [bl₁, bl₂].map (BorrowLoan.toCMemory D)
    Borrowing.Access loans id₁ (bl₁.toCMemory D).region false ∧
    Borrowing.Access loans id₂ (bl₂.toCMemory D).region false ∧
    ¬Borrowing.Access loans id₁ (bl₁.toCMemory D).region true := by
  intro bl₁ bl₂ loans
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨bl₁.toCMemory D, by simp [loans], rfl, Borrowing.Region.contains_refl _, ?_, ?_⟩
    · intro h; cases h
    · intro other hmem hne' _
      simp only [loans, List.map, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact absurd rfl hne'
      · exact Or.inr ⟨rfl, rfl⟩
  · refine ⟨bl₂.toCMemory D, by simp [loans], rfl, Borrowing.Region.contains_refl _, ?_, ?_⟩
    · intro h; cases h
    · intro other hmem hne' _
      simp only [loans, List.map, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hne'
  · rintro ⟨l, hmem, hid, _, hmode, _⟩
    simp only [loans, List.map, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · have := hmode rfl; cases this
    · simp [bl₂, BorrowLoan.toCMemory] at hid
      exact hne hid.symm

/-- A live borrow loan on borrow root `δ` blocks release authority on `borRootKey δ`. -/
theorem live_borrow_prevents_release (D : Nat) (ls : List BorrowLoan)
    (bl : BorrowLoan) (hmem : bl ∈ ls) (auth : Borrowing.ReleaseAuthority)
    (hroot : auth.root = borRootKey bl.path.root) (actor family : Nat) :
    ¬Borrowing.MayRelease (ls.map (BorrowLoan.toCMemory D)) auth actor family :=
  Borrowing.live_loan_prevents_release (List.mem_map_of_mem hmem)
    (by simp [BorrowLoan.toCMemory, regionOf_root, hroot])

/-- A nested reborrow child loan prevents ending its parent loan until the child ends. -/
theorem reborrow_blocks_parent_end (D : Nat) (p : BorPath) {idP idC : Nat} :
    let blP : BorrowLoan := ⟨idP, p, .exclusive, []⟩
    let blC : BorrowLoan := ⟨idC, p, .exclusive, [idP]⟩
    let loans := [blP, blC].map (BorrowLoan.toCMemory D)
    ¬Borrowing.MayEnd loans idP := by
  intro blP blC loans h
  exact h.2 (blC.toCMemory D) (by simp [loans]) (by simp [blC, BorrowLoan.toCMemory])

/-! ## Section 3: Shared Core Syntax, Types, Substitution, and History Restoration -/

/-- Monomorphic linear-lifetime types of the Pure Borrow core calculus. -/
inductive Ty where
  | unit
  | nat
  | bool
  | pair (t₁ t₂ : Ty)
  | ref (t : Ty)
  | nowL (α : Lif)
  | endL (α : Lif)
  | mutL (L : List Lif) (t : Ty)
  | shareL (L : List Lif) (t : Ty)
  | lendL (α : Lif) (t : Ty)
  | bo (L : List Lif) (t : Ty)
  deriving DecidableEq, Repr, BEq

/-- Base scalar types copyable out of `Mut` / `Share` and readable without consuming `Mut`. -/
inductive BaseTy : Ty → Prop where
  | unit : BaseTy .unit
  | nat : BaseTy .nat
  | bool : BaseTy .bool

/-- Heap-storable data types (`Ref` payloads: arbitrary trees of scalars, pairs, and nested refs). -/
inductive CellTy : Ty → Prop where
  | unit : CellTy .unit
  | nat : CellTy .nat
  | bool : CellTy .bool
  | pair {t₁ t₂ : Ty} : CellTy t₁ → CellTy t₂ → CellTy (.pair t₁ t₂)
  | ref {t : Ty} : CellTy t → CellTy (.ref t)

/-- Borrowable data types (any `CellTy`, any nested `Mut` over a `BorrowTy`, and pairs thereof). -/
inductive BorrowTy : Ty → Prop where
  | unit : BorrowTy .unit
  | nat : BorrowTy .nat
  | bool : BorrowTy .bool
  | pair {t₁ t₂ : Ty} : BorrowTy t₁ → BorrowTy t₂ → BorrowTy (.pair t₁ t₂)
  | ref {t : Ty} : CellTy t → BorrowTy (.ref t)
  | mutL {L : List Lif} {t : Ty} : BorrowTy t → BorrowTy (.mutL L t)

theorem CellTy.toBorrowTy {t : Ty} (h : CellTy t) : BorrowTy t := by
  induction h with
  | unit => exact .unit
  | nat => exact .nat
  | bool => exact .bool
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2
  | ref h => exact .ref h

/-- Unrestricted (duplicable and droppable) types: scalars, `End α`, `Share L t`,
and pairs of unrestricted types. Note `Ref`, `Lend`, `Now`, `Mut`, and `BO` are strictly linear. -/
inductive Unrestricted : Ty → Prop where
  | unit : Unrestricted .unit
  | nat : Unrestricted .nat
  | bool : Unrestricted .bool
  | endL (α : Lif) : Unrestricted (.endL α)
  | shareL (L : List Lif) (t : Ty) : Unrestricted (.shareL L t)
  | pair {t₁ t₂ : Ty} : Unrestricted t₁ → Unrestricted t₂ → Unrestricted (.pair t₁ t₂)

/-- Ownership-free return types guaranteed to leave an empty heap at termination
(excludes `Ref`, `Lend`, `Now`, `BO`). -/
inductive OwnFree : Ty → Prop where
  | unit : OwnFree .unit
  | nat : OwnFree .nat
  | bool : OwnFree .bool
  | endL (α : Lif) : OwnFree (.endL α)
  | mutL (L : List Lif) (t : Ty) : OwnFree (.mutL L t)
  | shareL (L : List Lif) (t : Ty) : OwnFree (.shareL L t)
  | pair {t₁ t₂ : Ty} : OwnFree t₁ → OwnFree t₂ → OwnFree (.pair t₁ t₂)

theorem BaseTy.toCellTy {t : Ty} (h : BaseTy t) : CellTy t := by
  cases h <;> constructor

theorem BaseTy.toUnrestricted {t : Ty} (h : BaseTy t) : Unrestricted t := by
  cases h <;> constructor

theorem Unrestricted.toOwnFree {t : Ty} (h : Unrestricted t) : OwnFree t := by
  induction h with
  | unit => exact .unit
  | nat => exact .nat
  | bool => exact .bool
  | endL α => exact .endL α
  | shareL L t => exact .shareL L t
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2

/-- Pure value trees storable inside heap references and recorded in borrow histories.
Separating `CellVal` keeps `Expr` a first-order non-nested inductive type with full
structural induction and decidable equality. -/
inductive CellVal where
  | unit
  | nat (n : Nat)
  | bool (b : Bool)
  | pair (v₁ v₂ : CellVal)
  | refVal (v : CellVal)
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

/-- Chronological borrow-update history: list of `(path, newCellContent)` updates. -/
abbrev Hist := List (BorPath × CellVal)

/-- Single shared expression syntax for source programs, mutative runtime states,
and history-based pure runtime states. -/
inductive Expr where
  -- Surface expressions (typed by `HasType`)
  | var (i : Nat)
  | unit
  | nat (n : Nat)
  | bool (b : Bool)
  | add (e₁ e₂ : Expr)
  | pair (e₁ e₂ : Expr)
  | letIn (e₁ e₂ : Expr)
  | letPair (e₁ e₂ : Expr)
  | par (e₁ e₂ : Expr)
  | newRef (e : Expr)
  | freeRef (e : Expr)
  | withLifetime (α : Lif) (body : Expr)
  | endLifetime (e : Expr)
  | borrow (eNow eVal : Expr)
  | joinMut (e : Expr)
  | dropMut (e : Expr)
  | share (e : Expr)
  | copyShare (e : Expr)
  | dropShare (e : Expr)
  | copyVal (e : Expr)
  | splitMut (e : Expr)
  | splitShare (e : Expr)
  | reclaim (eLend eEnd : Expr)
  | execBO (eNow eBO : Expr)
  | pureBO (e : Expr)
  | bindBO (e₁ e₂ : Expr)
  | sexecBO (eNow eBO : Expr)
  | parBO (e₁ e₂ : Expr)
  | derefMut (e : Expr)
  | derefShare (e : Expr)
  | readMut (e : Expr)
  | updateRef (eMut eNew : Expr)
  -- Mutative runtime expressions
  | refLoc (ℓ : Loc)
  | nowTok (α : Lif)
  | endTok (α : Lif)
  | mutVal (L : List Lif) (v : Expr)
  | shareVal (L : List Lif) (v : Expr)
  | lendVal (α : Lif) (v : Expr)
  | doneVal (v : Expr)
  | execCont (α : Lif) (e : Expr)
  | exeBO (e : Expr)
  | bindCont (e body : Expr)
  | sexecCont (β : Lif) (e : Expr)
  | parBOCont (e₁ e₂ : Expr)
  -- History runtime expressions
  | refVal (v : Expr)
  | nowTokH (α : Lif) (H : Hist) (nextBor : Nat)
  | endTokH (α : Lif) (H : Hist)
  | mutValH (ps : List BorPath) (L : List Lif) (v : Expr)
  | shareValH (L : List Lif) (v : Expr)
  | lendValH (δ : BorId) (α : Lif) (v : Expr)
  | doneValH (H : Hist) (v : Expr)
  | execContH (α : Lif) (nextBor : Nat) (e : Expr)
  | exeBOH (H : Hist) (e : Expr)
  | bindContH (e body : Expr)
  | sexecContH (β : Lif) (nextBor : Nat) (Hout Hin : Hist) (e : Expr)
  | parBOContH (Hbase : Hist) (e₁ e₂ : Expr)
  deriving DecidableEq, Repr

/-- Embed a history `CellVal` back into `Expr`. -/
def CellVal.toExpr : CellVal → Expr
  | .unit => .unit
  | .nat n => .nat n
  | .bool b => .bool b
  | .pair v₁ v₂ => .pair v₁.toExpr v₂.toExpr
  | .refVal v => .refVal v.toExpr

/-- Extract a `CellVal` from a history value expression, when it is a pure cell value. -/
def Expr.toCellVal? : Expr → Option CellVal
  | .unit => some .unit
  | .nat n => some (.nat n)
  | .bool b => some (.bool b)
  | .pair e₁ e₂ =>
    match e₁.toCellVal?, e₂.toCellVal? with
    | some v₁, some v₂ => some (.pair v₁ v₂)
    | _, _ => none
  | .refVal e =>
    match e.toCellVal? with
    | some v => some (.refVal v)
    | none => none
  | _ => none

theorem CellVal.toExpr_toCellVal? (cv : CellVal) : cv.toExpr.toCellVal? = some cv := by
  induction cv with
  | unit => rfl
  | nat _ => rfl
  | bool _ => rfl
  | pair _ _ ih1 ih2 => simp [CellVal.toExpr, Expr.toCellVal?, ih1, ih2]
  | refVal _ ih => simp [CellVal.toExpr, Expr.toCellVal?, ih]

theorem Expr.toCellVal?_eq_some {e : Expr} {cv : CellVal} (h : e.toCellVal? = some cv) :
    e = cv.toExpr := by
  induction e generalizing cv with
  | unit => cases h; rfl
  | nat n => cases h; rfl
  | bool b => cases h; rfl
  | pair e₁ e₂ ih1 ih2 =>
    unfold Expr.toCellVal? at h
    cases h1 : e₁.toCellVal? with
    | none => simp [h1] at h
    | some c1 =>
      cases h2 : e₂.toCellVal? with
      | none => simp [h1, h2] at h
      | some c2 =>
        simp [h1, h2] at h
        subst h
        simp [CellVal.toExpr, ih1 h1, ih2 h2]
  | refVal e ih =>
    unfold Expr.toCellVal? at h
    cases h1 : e.toCellVal? with
    | none => simp [h1] at h
    | some c1 =>
      simp [h1] at h
      subst h
      simp [CellVal.toExpr, ih h1]
  | _ => cases h

theorem CellVal.toExpr_injective : Function.Injective CellVal.toExpr := by
  intro a b h
  have h1 := CellVal.toExpr_toCellVal? a
  have h2 := CellVal.toExpr_toCellVal? b
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

/-- Values of the shared language (including `BO` value constructors applied to values). -/
inductive IsVal : Expr → Prop where
  | unit : IsVal .unit
  | nat (n : Nat) : IsVal (.nat n)
  | bool (b : Bool) : IsVal (.bool b)
  | pair {v₁ v₂ : Expr} : IsVal v₁ → IsVal v₂ → IsVal (.pair v₁ v₂)
  -- BO value constructors
  | pureBO {v : Expr} : IsVal v → IsVal (.pureBO v)
  | bindBO {v₁ : Expr} (e₂ : Expr) : IsVal v₁ → IsVal (.bindBO v₁ e₂)
  | sexecBO {v₁ v₂ : Expr} : IsVal v₁ → IsVal v₂ → IsVal (.sexecBO v₁ v₂)
  | parBO {v₁ v₂ : Expr} : IsVal v₁ → IsVal v₂ → IsVal (.parBO v₁ v₂)
  | derefMut {v : Expr} : IsVal v → IsVal (.derefMut v)
  | derefShare {v : Expr} : IsVal v → IsVal (.derefShare v)
  | readMut {v : Expr} : IsVal v → IsVal (.readMut v)
  | updateRef {v₁ v₂ : Expr} : IsVal v₁ → IsVal v₂ → IsVal (.updateRef v₁ v₂)
  -- Mutative runtime values
  | refLoc (ℓ : Loc) : IsVal (.refLoc ℓ)
  | nowTok (α : Lif) : IsVal (.nowTok α)
  | endTok (α : Lif) : IsVal (.endTok α)
  | mutVal (L : List Lif) {v : Expr} : IsVal v → IsVal (.mutVal L v)
  | shareVal (L : List Lif) {v : Expr} : IsVal v → IsVal (.shareVal L v)
  | lendVal (α : Lif) {v : Expr} : IsVal v → IsVal (.lendVal α v)
  -- History runtime values
  | refVal {v : Expr} : IsVal v → IsVal (.refVal v)
  | nowTokH (α : Lif) (H : Hist) (k : Nat) : IsVal (.nowTokH α H k)
  | endTokH (α : Lif) (H : Hist) : IsVal (.endTokH α H)
  | mutValH (ps : List BorPath) (L : List Lif) {v : Expr} : IsVal v → IsVal (.mutValH ps L v)
  | shareValH (L : List Lif) {v : Expr} : IsVal v → IsVal (.shareValH L v)
  | lendValH (δ : BorId) (α : Lif) {v : Expr} : IsVal v → IsVal (.lendValH δ α v)

theorem CellVal.toExpr_isVal (cv : CellVal) : IsVal cv.toExpr := by
  induction cv with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2
  | refVal _ ih => exact .refVal ih

/-- Capture-avoiding substitution of a CLOSED value `v` for de Bruijn variable `k`. -/
def subst (k : Nat) (v : Expr) : Expr → Expr
  | .var i => if i = k then v else if i > k then .var (i - 1) else .var i
  | .unit => .unit
  | .nat n => .nat n
  | .bool b => .bool b
  | .add e₁ e₂ => .add (subst k v e₁) (subst k v e₂)
  | .pair e₁ e₂ => .pair (subst k v e₁) (subst k v e₂)
  | .letIn e₁ e₂ => .letIn (subst k v e₁) (subst (k + 1) v e₂)
  | .letPair e₁ e₂ => .letPair (subst k v e₁) (subst (k + 2) v e₂)
  | .par e₁ e₂ => .par (subst k v e₁) (subst k v e₂)
  | .newRef e => .newRef (subst k v e)
  | .freeRef e => .freeRef (subst k v e)
  | .withLifetime α body => .withLifetime α (subst (k + 1) v body)
  | .endLifetime e => .endLifetime (subst k v e)
  | .borrow e₁ e₂ => .borrow (subst k v e₁) (subst k v e₂)
  | .joinMut e => .joinMut (subst k v e)
  | .dropMut e => .dropMut (subst k v e)
  | .share e => .share (subst k v e)
  | .copyShare e => .copyShare (subst k v e)
  | .dropShare e => .dropShare (subst k v e)
  | .copyVal e => .copyVal (subst k v e)
  | .splitMut e => .splitMut (subst k v e)
  | .splitShare e => .splitShare (subst k v e)
  | .reclaim e₁ e₂ => .reclaim (subst k v e₁) (subst k v e₂)
  | .execBO e₁ e₂ => .execBO (subst k v e₁) (subst k v e₂)
  | .pureBO e => .pureBO (subst k v e)
  | .bindBO e₁ e₂ => .bindBO (subst k v e₁) (subst (k + 1) v e₂)
  | .sexecBO e₁ e₂ => .sexecBO (subst k v e₁) (subst k v e₂)
  | .parBO e₁ e₂ => .parBO (subst k v e₁) (subst k v e₂)
  | .derefMut e => .derefMut (subst k v e)
  | .derefShare e => .derefShare (subst k v e)
  | .readMut e => .readMut (subst k v e)
  | .updateRef e₁ e₂ => .updateRef (subst k v e₁) (subst k v e₂)
  | .refLoc ℓ => .refLoc ℓ
  | .nowTok α => .nowTok α
  | .endTok α => .endTok α
  | .mutVal L e => .mutVal L (subst k v e)
  | .shareVal L e => .shareVal L (subst k v e)
  | .lendVal α e => .lendVal α (subst k v e)
  | .doneVal e => .doneVal (subst k v e)
  | .execCont α e => .execCont α (subst k v e)
  | .exeBO e => .exeBO (subst k v e)
  | .bindCont e body => .bindCont (subst k v e) (subst (k + 1) v body)
  | .sexecCont β e => .sexecCont β (subst k v e)
  | .parBOCont e₁ e₂ => .parBOCont (subst k v e₁) (subst k v e₂)
  | .refVal e => .refVal (subst k v e)
  | .nowTokH α H nextBor => .nowTokH α H nextBor
  | .endTokH α H => .endTokH α H
  | .mutValH ps L e => .mutValH ps L (subst k v e)
  | .shareValH L e => .shareValH L (subst k v e)
  | .lendValH δ α e => .lendValH δ α (subst k v e)
  | .doneValH H e => .doneValH H (subst k v e)
  | .execContH α nextBor e => .execContH α nextBor (subst k v e)
  | .exeBOH H e => .exeBOH H (subst k v e)
  | .bindContH e body => .bindContH (subst k v e) (subst (k + 1) v body)
  | .sexecContH β nextBor Hout Hin e => .sexecContH β nextBor Hout Hin (subst k v e)
  | .parBOContH Hbase e₁ e₂ => .parBOContH Hbase (subst k v e₁) (subst k v e₂)

/-- Lifetimes introduced by `withLifetime` inside an expression. -/
def introLifs : Expr → List Lif
  | .var _ | .unit | .nat _ | .bool _ => []
  | .add e₁ e₂ | .pair e₁ e₂ | .letIn e₁ e₂ | .letPair e₁ e₂ | .par e₁ e₂ =>
    introLifs e₁ ++ introLifs e₂
  | .newRef e | .freeRef e | .endLifetime e | .joinMut e | .dropMut e
  | .share e | .copyShare e | .dropShare e | .copyVal e | .splitMut e
  | .splitShare e | .pureBO e | .derefMut e | .derefShare e | .readMut e =>
    introLifs e
  | .withLifetime α body => α :: introLifs body
  | .borrow e₁ e₂ | .reclaim e₁ e₂ | .execBO e₁ e₂ | .bindBO e₁ e₂
  | .sexecBO e₁ e₂ | .parBO e₁ e₂ | .updateRef e₁ e₂ =>
    introLifs e₁ ++ introLifs e₂
  | .refLoc _ | .nowTok _ | .endTok _ => []
  | .mutVal _ e | .shareVal _ e | .lendVal _ e | .doneVal e
  | .execCont _ e | .exeBO e | .sexecCont _ e => introLifs e
  | .bindCont e₁ e₂ | .parBOCont e₁ e₂ => introLifs e₁ ++ introLifs e₂
  | .refVal e | .mutValH _ _ e | .shareValH _ e | .lendValH _ _ e
  | .doneValH _ e | .execContH _ _ e | .exeBOH _ e | .sexecContH _ _ _ _ e =>
    introLifs e
  | .nowTokH _ _ _ | .endTokH _ _ => []
  | .bindContH e₁ e₂ | .parBOContH _ e₁ e₂ => introLifs e₁ ++ introLifs e₂

/-- Apply a single borrow-path update `(pUpd, vUpd)` to a history value `v` rooted at `pCur`. -/
def restoreOne (pUpd : BorPath) (vUpd : CellVal) (pCur : BorPath) : Expr → Expr
  | .refVal inner =>
    if pCur = pUpd then .refVal vUpd.toExpr
    else .refVal (restoreOne pUpd vUpd (.step pCur .deref) inner)
  | .pair a b =>
    .pair (restoreOne pUpd vUpd (.step pCur .fst) a)
          (restoreOne pUpd vUpd (.step pCur .snd) b)
  | .mutValH ps L inner =>
    .mutValH ps L (restoreOne pUpd vUpd pCur inner)
  | other => other

/-- Replay a chronological history `H` onto a lent value `v` rooted at path `p`. -/
def restore (H : Hist) (p : BorPath) (v : Expr) : Expr :=
  H.foldl (fun acc entry => restoreOne entry.1 entry.2 p acc) v

/-- Monoid identity law for history replay. -/
theorem restore_nil (p : BorPath) (v : Expr) : restore [] p v = v := rfl

/-- Monoid action law for sequential history composition (`++`). -/
theorem restore_append (H₁ H₂ : Hist) (p : BorPath) (v : Expr) :
    restore (H₁ ++ H₂) p v = restore H₂ p (restore H₁ p v) :=
  List.foldl_append

/-- An update at a path `pUpd` not extending `pCur` leaves `restoreOne` unchanged. -/
theorem restoreOne_irrel {pUpd pCur : BorPath} (h : ¬BorPath.Prefix pCur pUpd)
    (vUpd : CellVal) (v : Expr) : restoreOne pUpd vUpd pCur v = v := by
  induction v generalizing pCur with
  | refVal inner ih =>
    unfold restoreOne
    have hne : pCur ≠ pUpd := fun heq => h (heq ▸ BorPath.Prefix.refl _)
    have hsub : ¬BorPath.Prefix (.step pCur .deref) pUpd := fun hs =>
      h (BorPath.Prefix.trans (BorPath.Prefix.step .deref (BorPath.Prefix.refl _)) hs)
    simp [hne, ih hsub]
  | pair a b iha ihb =>
    unfold restoreOne
    have ha : ¬BorPath.Prefix (.step pCur .fst) pUpd := fun hs =>
      h (BorPath.Prefix.trans (BorPath.Prefix.step .fst (BorPath.Prefix.refl _)) hs)
    have hb : ¬BorPath.Prefix (.step pCur .snd) pUpd := fun hs =>
      h (BorPath.Prefix.trans (BorPath.Prefix.step .snd (BorPath.Prefix.refl _)) hs)
    simp [iha ha, ihb hb]
  | mutValH ps L inner ih =>
    unfold restoreOne
    simp [ih h]
  | _ => rfl

/-- Updating along any history whose entries do not extend `pCur` is the identity. -/
theorem restore_irrel {H : Hist} {pCur : BorPath}
    (h : ∀ e ∈ H, ¬BorPath.Prefix pCur e.1) (v : Expr) :
    restore H pCur v = v := by
  induction H generalizing v with
  | nil => rfl
  | cons hd tl ih =>
    simp only [restore, List.foldl_cons]
    rw [restoreOne_irrel (h hd (List.mem_cons_self ..))]
    exact ih (fun e he => h e (List.mem_cons_of_mem _ he)) v

/-- Independent single updates commute on every value and every root path. -/
theorem restoreOne_comm {q₁ q₂ : BorPath} (hind : BorPath.Indep q₁ q₂)
    (w₁ w₂ : CellVal) (pCur : BorPath) (v : Expr) :
    restoreOne q₂ w₂ pCur (restoreOne q₁ w₁ pCur v) =
    restoreOne q₁ w₁ pCur (restoreOne q₂ w₂ pCur v) := by
  induction v generalizing pCur with
  | refVal inner ih =>
    by_cases h1 : pCur = q₁
    · subst h1
      have hne : pCur ≠ q₂ := hind.ne
      have hsub : ¬BorPath.Prefix (.step pCur .deref) q₂ := fun hs =>
        hind.1 (BorPath.Prefix.trans (BorPath.Prefix.step .deref (BorPath.Prefix.refl _)) hs)
      simp [restoreOne, hne, restoreOne_irrel hsub]
    · by_cases h2 : pCur = q₂
      · subst h2
        have hsub : ¬BorPath.Prefix (.step pCur .deref) q₁ := fun hs =>
          hind.2 (BorPath.Prefix.trans (BorPath.Prefix.step .deref (BorPath.Prefix.refl _)) hs)
        simp [restoreOne, h1, restoreOne_irrel hsub]
      · simp [restoreOne, h1, h2, ih (.step pCur .deref)]
  | pair a b iha ihb =>
    simp [restoreOne, iha (.step pCur .fst), ihb (.step pCur .snd)]
  | mutValH ps L inner ih =>
    simp [restoreOne, ih pCur]
  | _ => rfl

/-- Pointwise independence between two histories. -/
def IndepHist (H₁ H₂ : Hist) : Prop :=
  ∀ e₁ ∈ H₁, ∀ e₂ ∈ H₂, BorPath.Indep e₁.1 e₂.1

/-- Commutativity of `restore` over path-independent histories (justifying parallel `parBO`). -/
theorem restore_comm {H₁ H₂ : Hist} (h : IndepHist H₁ H₂) (pCur : BorPath) (v : Expr) :
    restore (H₁ ++ H₂) pCur v = restore (H₂ ++ H₁) pCur v := by
  induction H₁ generalizing v with
  | nil => simp [restore]
  | cons hd tl ih =>
    have hhd : ∀ e₂ ∈ H₂, BorPath.Indep hd.1 e₂.1 :=
      fun e₂ he₂ => h hd (List.mem_cons_self ..) e₂ he₂
    have htl : IndepHist tl H₂ :=
      fun e₁ he₁ e₂ he₂ => h e₁ (List.mem_cons_of_mem _ he₁) e₂ he₂
    have hswap : ∀ (H : Hist) (v0 : Expr),
        (∀ e ∈ H, BorPath.Indep hd.1 e.1) →
        restore H pCur (restoreOne hd.1 hd.2 pCur v0) =
        restoreOne hd.1 hd.2 pCur (restore H pCur v0) := by
      intro H
      induction H with
      | nil => intro _ _; rfl
      | cons e es ihe =>
        intro v0 hall
        simp only [restore, List.foldl_cons]
        rw [restoreOne_comm (hall e (List.mem_cons_self ..))]
        exact ihe _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    calc
      restore ((hd :: tl) ++ H₂) pCur v
        = restore (tl ++ H₂) pCur (restoreOne hd.1 hd.2 pCur v) := rfl
      _ = restore (H₂ ++ tl) pCur (restoreOne hd.1 hd.2 pCur v) := ih htl _
      _ = restore tl pCur (restore H₂ pCur (restoreOne hd.1 hd.2 pCur v)) := restore_append ..
      _ = restore tl pCur (restoreOne hd.1 hd.2 pCur (restore H₂ pCur v)) := by
          rw [hswap H₂ v hhd]
      _ = restore (H₂ ++ (hd :: tl)) pCur v := by
          rw [restore_append]; rfl

theorem restoreOne_isVal (pUpd : BorPath) (vUpd : CellVal) (pCur : BorPath)
    {v : Expr} (hv : IsVal v) :
    IsVal (restoreOne pUpd vUpd pCur v) := by
  induction hv generalizing pCur with
  | refVal _ ih =>
    unfold restoreOne
    split
    · exact .refVal vUpd.toExpr_isVal
    · exact .refVal (ih (.step pCur .deref))
  | pair _ _ ih1 ih2 => exact .pair (ih1 (.step pCur .fst)) (ih2 (.step pCur .snd))
  | mutValH ps L _ ih => exact .mutValH ps L (ih pCur)
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pureBO h => exact .pureBO h
  | bindBO e h => exact .bindBO e h
  | sexecBO h1 h2 => exact .sexecBO h1 h2
  | parBO h1 h2 => exact .parBO h1 h2
  | derefMut h => exact .derefMut h
  | derefShare h => exact .derefShare h
  | readMut h => exact .readMut h
  | updateRef h1 h2 => exact .updateRef h1 h2
  | refLoc ℓ => exact .refLoc ℓ
  | nowTok α => exact .nowTok α
  | endTok α => exact .endTok α
  | mutVal L h => exact .mutVal L h
  | shareVal L h => exact .shareVal L h
  | lendVal α h => exact .lendVal α h
  | nowTokH α H k => exact .nowTokH α H k
  | endTokH α H => exact .endTokH α H
  | shareValH L h => exact .shareValH L h
  | lendValH δ α h => exact .lendValH δ α h

theorem restore_isVal (H : Hist) (pCur : BorPath) {v : Expr} (hv : IsVal v) :
    IsVal (restore H pCur v) := by
  induction H generalizing v with
  | nil => exact hv
  | cons hd tl ih =>
    exact ih (restoreOne_isVal hd.1 hd.2 pCur hv)

/-! ## Section 4: Linear-Lifetime Type System -/

/-- Linear de Bruijn typing context (`none` marks a consumed/split-away slot). -/
abbrev Ctx := List (Option Ty)

/-- A context with no unused linear variables. -/
inductive CtxEmpty : Ctx → Prop where
  | nil : CtxEmpty []
  | consNone {Γ : Ctx} : CtxEmpty Γ → CtxEmpty (none :: Γ)
  | consUnr {Γ : Ctx} {T : Ty} : Unrestricted T → CtxEmpty Γ → CtxEmpty (some T :: Γ)

/-- Single variable lookup in a linear context (all other slots must be empty or unrestricted). -/
inductive CtxLookup : Ctx → Nat → Ty → Prop where
  | zero {Γ : Ctx} {T : Ty} : CtxEmpty Γ → CtxLookup (some T :: Γ) 0 T
  | succNone {Γ : Ctx} {i : Nat} {T : Ty} :
      CtxLookup Γ i T → CtxLookup (none :: Γ) (i + 1) T
  | succUnr {Γ : Ctx} {i : Nat} {U T : Ty} :
      Unrestricted U → CtxLookup Γ i T → CtxLookup (some U :: Γ) (i + 1) T

/-- Pointwise linear context splitting `Γ = Γ₁ + Γ₂` (unrestricted slots may duplicate). -/
inductive CtxSplit : Ctx → Ctx → Ctx → Prop where
  | nil : CtxSplit [] [] []
  | consNone {Γ Γ₁ Γ₂ : Ctx} :
      CtxSplit Γ Γ₁ Γ₂ → CtxSplit (none :: Γ) (none :: Γ₁) (none :: Γ₂)
  | consLeft {Γ Γ₁ Γ₂ : Ctx} {T : Ty} :
      CtxSplit Γ Γ₁ Γ₂ → CtxSplit (some T :: Γ) (some T :: Γ₁) (none :: Γ₂)
  | consRight {Γ Γ₁ Γ₂ : Ctx} {T : Ty} :
      CtxSplit Γ Γ₁ Γ₂ → CtxSplit (some T :: Γ) (none :: Γ₁) (some T :: Γ₂)
  | consBoth {Γ Γ₁ Γ₂ : Ctx} {T : Ty} :
      Unrestricted T → CtxSplit Γ Γ₁ Γ₂ → CtxSplit (some T :: Γ) (some T :: Γ₁) (some T :: Γ₂)

/-- Static lifetime inclusion `L₁ ⊆ L₂` (every lifetime required by `L₁` is active in `L₂`). -/
def LifSubset (L₁ L₂ : List Lif) : Prop := ∀ α ∈ L₁, α ∈ L₂

/-- Surface linear-lifetime typing judgment `HasType Γ e T`.
Only source expressions (never runtime-only values or frames) are typed here. -/
inductive HasType : Ctx → Expr → Ty → Prop where
  | var {Γ : Ctx} {i : Nat} {T : Ty} :
      CtxLookup Γ i T → HasType Γ (.var i) T
  | unit {Γ : Ctx} :
      CtxEmpty Γ → HasType Γ .unit .unit
  | nat {Γ : Ctx} (n : Nat) :
      CtxEmpty Γ → HasType Γ (.nat n) .nat
  | bool {Γ : Ctx} (b : Bool) :
      CtxEmpty Γ → HasType Γ (.bool b) .bool
  | add {Γ Γ₁ Γ₂ : Ctx} {e₁ e₂ : Expr} :
      CtxSplit Γ Γ₁ Γ₂ →
      List.Disjoint (introLifs e₁) (introLifs e₂) →
      HasType Γ₁ e₁ .nat → HasType Γ₂ e₂ .nat →
      HasType Γ (.add e₁ e₂) .nat
  | pair {Γ Γ₁ Γ₂ : Ctx} {e₁ e₂ : Expr} {T₁ T₂ : Ty} :
      CtxSplit Γ Γ₁ Γ₂ →
      List.Disjoint (introLifs e₁) (introLifs e₂) →
      HasType Γ₁ e₁ T₁ → HasType Γ₂ e₂ T₂ →
      HasType Γ (.pair e₁ e₂) (.pair T₁ T₂)
  | letIn {Γ Γ₁ Γ₂ : Ctx} {e₁ e₂ : Expr} {T₁ T₂ : Ty} :
      CtxSplit Γ Γ₁ Γ₂ →
      List.Disjoint (introLifs e₁) (introLifs e₂) →
      HasType Γ₁ e₁ T₁ → HasType (some T₁ :: Γ₂) e₂ T₂ →
      HasType Γ (.letIn e₁ e₂) T₂
  | letPair {Γ Γ₁ Γ₂ : Ctx} {e₁ e₂ : Expr} {T₁ T₂ U : Ty} :
      CtxSplit Γ Γ₁ Γ₂ →
      List.Disjoint (introLifs e₁) (introLifs e₂) →
      HasType Γ₁ e₁ (.pair T₁ T₂) → HasType (some T₂ :: some T₁ :: Γ₂) e₂ U →
      HasType Γ (.letPair e₁ e₂) U
  | par {Γ Γ₁ Γ₂ : Ctx} {e₁ e₂ : Expr} {T₁ T₂ : Ty} :
      CtxSplit Γ Γ₁ Γ₂ →
      List.Disjoint (introLifs e₁) (introLifs e₂) →
      HasType Γ₁ e₁ T₁ → HasType Γ₂ e₂ T₂ →
      HasType Γ (.par e₁ e₂) (.pair T₁ T₂)
  -- Mechanism 1: Own
  | newRef {Γ : Ctx} {e : Expr} {T : Ty} :
      CellTy T → HasType Γ e T → HasType Γ (.newRef e) (.ref T)
  | freeRef {Γ : Ctx} {e : Expr} {T : Ty} :
      HasType Γ e (.ref T) → HasType Γ (.freeRef e) T
  -- Mechanism 5: Scoped lifetimes & reclaim
  | withLifetime {Γ : Ctx} (α : Lif) {body : Expr} {T : Ty} :
      α ∉ introLifs body →
      HasType (some (.nowL α) :: Γ) body T →
      HasType Γ (.withLifetime α body) T
  | endLifetime {Γ : Ctx} {e : Expr} {α : Lif} :
      HasType Γ e (.nowL α) → HasType Γ (.endLifetime e) (.endL α)
  | reclaim {Γ Γ₁ Γ₂ : Ctx} {e₁ e₂ : Expr} {α : Lif} {T : Ty} :
      CtxSplit Γ Γ₁ Γ₂ →
      List.Disjoint (introLifs e₁) (introLifs e₂) →
      HasType Γ₁ e₁ (.lendL α T) → HasType Γ₂ e₂ (.endL α) →
      HasType Γ (.reclaim e₁ e₂) T
  -- Mechanism 2: Exclusive borrow & nested reborrow
  | borrow {Γ Γ₁ Γ₂ : Ctx} {e₁ e₂ : Expr} {α : Lif} {T : Ty} :
      CtxSplit Γ Γ₁ Γ₂ →
      List.Disjoint (introLifs e₁) (introLifs e₂) →
      BorrowTy T →
      HasType Γ₁ e₁ (.nowL α) → HasType Γ₂ e₂ T →
      HasType Γ (.borrow e₁ e₂) (.pair (.nowL α) (.pair (.mutL [α] T) (.lendL α T)))
  | joinMut {Γ : Ctx} {e : Expr} {L₁ L₂ : List Lif} {T : Ty} :
      HasType Γ e (.mutL L₁ (.mutL L₂ T)) →
      HasType Γ (.joinMut e) (.mutL (L₁ ++ L₂) T)
  | dropMut {Γ : Ctx} {e : Expr} {L : List Lif} {T : Ty} :
      HasType Γ e (.mutL L T) → HasType Γ (.dropMut e) .unit
  -- Mechanism 3: Shared borrow
  | share {Γ : Ctx} {e : Expr} {L : List Lif} {T : Ty} :
      HasType Γ e (.mutL L T) → HasType Γ (.share e) (.shareL L T)
  | copyShare {Γ : Ctx} {e : Expr} {L : List Lif} {T : Ty} :
      HasType Γ e (.shareL L T) →
      HasType Γ (.copyShare e) (.pair (.shareL L T) (.shareL L T))
  | dropShare {Γ : Ctx} {e : Expr} {L : List Lif} {T : Ty} :
      HasType Γ e (.shareL L T) → HasType Γ (.dropShare e) .unit
  | copyValMut {Γ : Ctx} {e : Expr} {L : List Lif} {T : Ty} :
      BaseTy T → HasType Γ e (.mutL L T) → HasType Γ (.copyVal e) T
  | copyValShare {Γ : Ctx} {e : Expr} {L : List Lif} {T : Ty} :
      BaseTy T → HasType Γ e (.shareL L T) → HasType Γ (.copyVal e) T
  -- Mechanism 4: Disjoint split
  | splitMut {Γ : Ctx} {e : Expr} {L : List Lif} {T₁ T₂ : Ty} :
      HasType Γ e (.mutL L (.pair T₁ T₂)) →
      HasType Γ (.splitMut e) (.pair (.mutL L T₁) (.mutL L T₂))
  | splitShare {Γ : Ctx} {e : Expr} {L : List Lif} {T₁ T₂ : Ty} :
      HasType Γ e (.shareL L (.pair T₁ T₂)) →
      HasType Γ (.splitShare e) (.pair (.shareL L T₁) (.shareL L T₂))
  -- Borrow monad & parallel execution
  | execBO {Γ Γ₁ Γ₂ : Ctx} {e₁ e₂ : Expr} {α : Lif} {T : Ty} :
      CtxSplit Γ Γ₁ Γ₂ →
      List.Disjoint (introLifs e₁) (introLifs e₂) →
      HasType Γ₁ e₁ (.nowL α) → HasType Γ₂ e₂ (.bo [α] T) →
      HasType Γ (.execBO e₁ e₂) (.pair (.nowL α) T)
  | pureBO {Γ : Ctx} {e : Expr} {L : List Lif} {T : Ty} :
      HasType Γ e T → HasType Γ (.pureBO e) (.bo L T)
  | bindBO {Γ Γ₁ Γ₂ : Ctx} {e₁ e₂ : Expr} {L : List Lif} {T₁ T₂ : Ty} :
      CtxSplit Γ Γ₁ Γ₂ →
      List.Disjoint (introLifs e₁) (introLifs e₂) →
      HasType Γ₁ e₁ (.bo L T₁) → HasType (some T₁ :: Γ₂) e₂ (.bo L T₂) →
      HasType Γ (.bindBO e₁ e₂) (.bo L T₂)
  | sexecBO {Γ Γ₁ Γ₂ : Ctx} {e₁ e₂ : Expr} {β : Lif} {L : List Lif} {T : Ty} :
      CtxSplit Γ Γ₁ Γ₂ →
      List.Disjoint (introLifs e₁) (introLifs e₂) →
      HasType Γ₁ e₁ (.nowL β) → HasType Γ₂ e₂ (.bo (β :: L) T) →
      HasType Γ (.sexecBO e₁ e₂) (.bo L (.pair (.nowL β) T))
  | parBO {Γ Γ₁ Γ₂ : Ctx} {e₁ e₂ : Expr} {L : List Lif} {T₁ T₂ : Ty} :
      CtxSplit Γ Γ₁ Γ₂ →
      List.Disjoint (introLifs e₁) (introLifs e₂) →
      HasType Γ₁ e₁ (.bo L T₁) → HasType Γ₂ e₂ (.bo L T₂) →
      HasType Γ (.parBO e₁ e₂) (.bo L (.pair T₁ T₂))
  | derefMut {Γ : Ctx} {e : Expr} {L L' : List Lif} {T : Ty} :
      LifSubset L L' →
      HasType Γ e (.mutL L (.ref T)) →
      HasType Γ (.derefMut e) (.bo L' (.mutL L T))
  | derefShare {Γ : Ctx} {e : Expr} {L L' : List Lif} {T : Ty} :
      LifSubset L L' →
      HasType Γ e (.shareL L (.ref T)) →
      HasType Γ (.derefShare e) (.bo L' (.shareL L T))
  | readMut {Γ : Ctx} {e : Expr} {L L' : List Lif} {T : Ty} :
      BaseTy T → LifSubset L L' →
      HasType Γ e (.mutL L (.ref T)) →
      HasType Γ (.readMut e) (.bo L' (.pair (.mutL L (.ref T)) T))
  | updateRef {Γ Γ₁ Γ₂ : Ctx} {e₁ e₂ : Expr} {L L' : List Lif} {T : Ty} :
      CtxSplit Γ Γ₁ Γ₂ →
      List.Disjoint (introLifs e₁) (introLifs e₂) →
      LifSubset L L' →
      HasType Γ₁ e₁ (.mutL L (.ref T)) → HasType Γ₂ e₂ T →
      HasType Γ (.updateRef e₁ e₂) (.bo L' (.pair (.mutL L (.ref T)) T))

/-! ## Section 5: Two Operational Semantics (`MutStep` and `HistStep`) -/

/-- Global heap mapping locations to stored values (used ONLY by `MutStep`). -/
abbrev Heap := Loc → Option Expr

namespace Heap

def empty : Heap := fun _ => none

def update (M : Heap) (ℓ : Loc) (v : Expr) : Heap :=
  fun k => if k = ℓ then some v else M k

def erase (M : Heap) (ℓ : Loc) : Heap :=
  fun k => if k = ℓ then none else M k

def FiniteSupport (M : Heap) : Prop :=
  ∃ bound : Nat, ∀ ℓ, bound ≤ ℓ → M ℓ = none

theorem finiteSupport_empty : FiniteSupport empty := ⟨0, fun _ _ => rfl⟩

theorem finiteSupport_update {M : Heap} (h : FiniteSupport M) (ℓ : Loc) (v : Expr) :
    FiniteSupport (update M ℓ v) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨max b (ℓ + 1), fun k hk => ?_⟩
  have hne : k ≠ ℓ := by omega
  have hge : b ≤ k := by omega
  simp [update, hne, hb k hge]

theorem finiteSupport_erase {M : Heap} (h : FiniteSupport M) (ℓ : Loc) :
    FiniteSupport (erase M ℓ) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun k hk => ?_⟩
  by_cases hne : k = ℓ
  · simp [erase, hne]
  · simp [erase, hne, hb k hk]

theorem exists_fresh {M : Heap} (h : FiniteSupport M) : ∃ ℓ, M ℓ = none := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, hb b (Nat.le_refl _)⟩

end Heap

/-- Configuration of the mutative semantics: explicit global heap plus expression. -/
structure MutConfig where
  heap : Heap
  expr : Expr

def MutConfig.init (e : Expr) : MutConfig := ⟨Heap.empty, e⟩

/-- Configuration of the history-based pure semantics: pure expression, zero global heap. -/
abbrev HistConfig := Expr

def HistConfig.init (e : Expr) : HistConfig := e

/-- Small-step mutative operational semantics (`MutStep`). -/
inductive MutStep : MutConfig → MutConfig → Prop where
  -- Arithmetic
  | addL {M M' e₁ e₁' e₂} :
      MutStep ⟨M, e₁⟩ ⟨M', e₁'⟩ → MutStep ⟨M, .add e₁ e₂⟩ ⟨M', .add e₁' e₂⟩
  | addR {M M' v₁ e₂ e₂'} :
      IsVal v₁ → MutStep ⟨M, e₂⟩ ⟨M', e₂'⟩ → MutStep ⟨M, .add v₁ e₂⟩ ⟨M', .add v₁ e₂'⟩
  | addVal {M m n} :
      MutStep ⟨M, .add (.nat m) (.nat n)⟩ ⟨M, .nat (m + n)⟩
  -- Pairs
  | pairL {M M' e₁ e₁' e₂} :
      MutStep ⟨M, e₁⟩ ⟨M', e₁'⟩ → MutStep ⟨M, .pair e₁ e₂⟩ ⟨M', .pair e₁' e₂⟩
  | pairR {M M' v₁ e₂ e₂'} :
      IsVal v₁ → MutStep ⟨M, e₂⟩ ⟨M', e₂'⟩ → MutStep ⟨M, .pair v₁ e₂⟩ ⟨M', .pair v₁ e₂'⟩
  -- Let / LetPair
  | letInStep {M M' e₁ e₁' e₂} :
      MutStep ⟨M, e₁⟩ ⟨M', e₁'⟩ → MutStep ⟨M, .letIn e₁ e₂⟩ ⟨M', .letIn e₁' e₂⟩
  | letInVal {M v₁ e₂} :
      IsVal v₁ → MutStep ⟨M, .letIn v₁ e₂⟩ ⟨M, subst 0 v₁ e₂⟩
  | letPairStep {M M' e₁ e₁' e₂} :
      MutStep ⟨M, e₁⟩ ⟨M', e₁'⟩ → MutStep ⟨M, .letPair e₁ e₂⟩ ⟨M', .letPair e₁' e₂⟩
  | letPairVal {M v₁ v₂ e₂} :
      IsVal v₁ → IsVal v₂ →
      MutStep ⟨M, .letPair (.pair v₁ v₂) e₂⟩ ⟨M, subst 0 v₂ (subst 1 v₁ e₂)⟩
  -- Parallel nondeterministic evaluation
  | parL {M M' e₁ e₁' e₂} :
      MutStep ⟨M, e₁⟩ ⟨M', e₁'⟩ → MutStep ⟨M, .par e₁ e₂⟩ ⟨M', .par e₁' e₂⟩
  | parR {M M' e₁ e₂ e₂'} :
      MutStep ⟨M, e₂⟩ ⟨M', e₂'⟩ → MutStep ⟨M, .par e₁ e₂⟩ ⟨M', .par e₁ e₂'⟩
  | parVal {M v₁ v₂} :
      IsVal v₁ → IsVal v₂ → MutStep ⟨M, .par v₁ v₂⟩ ⟨M, .pair v₁ v₂⟩
  -- Own: newRef, freeRef
  | newRefStep {M M' e e'} :
      MutStep ⟨M, e⟩ ⟨M', e'⟩ → MutStep ⟨M, .newRef e⟩ ⟨M', .newRef e'⟩
  | newRefVal {M v ℓ} :
      IsVal v → M ℓ = none →
      MutStep ⟨M, .newRef v⟩ ⟨M.update ℓ v, .refLoc ℓ⟩
  | freeRefStep {M M' e e'} :
      MutStep ⟨M, e⟩ ⟨M', e'⟩ → MutStep ⟨M, .freeRef e⟩ ⟨M', .freeRef e'⟩
  | freeRefVal {M ℓ v} :
      M ℓ = some v →
      MutStep ⟨M, .freeRef (.refLoc ℓ)⟩ ⟨M.erase ℓ, v⟩
  -- Lifetimes & reclaim
  | withLifetimeStep {M α body} :
      MutStep ⟨M, .withLifetime α body⟩ ⟨M, subst 0 (.nowTok α) body⟩
  | endLifetimeStep {M M' e e'} :
      MutStep ⟨M, e⟩ ⟨M', e'⟩ → MutStep ⟨M, .endLifetime e⟩ ⟨M', .endLifetime e'⟩
  | endLifetimeVal {M α} :
      MutStep ⟨M, .endLifetime (.nowTok α)⟩ ⟨M, .endTok α⟩
  | reclaimL {M M' e₁ e₁' e₂} :
      MutStep ⟨M, e₁⟩ ⟨M', e₁'⟩ → MutStep ⟨M, .reclaim e₁ e₂⟩ ⟨M', .reclaim e₁' e₂⟩
  | reclaimR {M M' v₁ e₂ e₂'} :
      IsVal v₁ → MutStep ⟨M, e₂⟩ ⟨M', e₂'⟩ → MutStep ⟨M, .reclaim v₁ e₂⟩ ⟨M', .reclaim v₁ e₂'⟩
  | reclaimVal {M α v} :
      IsVal v → MutStep ⟨M, .reclaim (.lendVal α v) (.endTok α)⟩ ⟨M, v⟩
  -- Borrow, joinMut, dropMut
  | borrowL {M M' e₁ e₁' e₂} :
      MutStep ⟨M, e₁⟩ ⟨M', e₁'⟩ → MutStep ⟨M, .borrow e₁ e₂⟩ ⟨M', .borrow e₁' e₂⟩
  | borrowR {M M' v₁ e₂ e₂'} :
      IsVal v₁ → MutStep ⟨M, e₂⟩ ⟨M', e₂'⟩ → MutStep ⟨M, .borrow v₁ e₂⟩ ⟨M', .borrow v₁ e₂'⟩
  | borrowVal {M α v} :
      IsVal v →
      MutStep ⟨M, .borrow (.nowTok α) v⟩
        ⟨M, .pair (.nowTok α) (.pair (.mutVal [α] v) (.lendVal α v))⟩
  | joinMutStep {M M' e e'} :
      MutStep ⟨M, e⟩ ⟨M', e'⟩ → MutStep ⟨M, .joinMut e⟩ ⟨M', .joinMut e'⟩
  | joinMutVal {M L₁ L₂ v} :
      IsVal v → MutStep ⟨M, .joinMut (.mutVal L₁ (.mutVal L₂ v))⟩ ⟨M, .mutVal (L₁ ++ L₂) v⟩
  | dropMutStep {M M' e e'} :
      MutStep ⟨M, e⟩ ⟨M', e'⟩ → MutStep ⟨M, .dropMut e⟩ ⟨M', .dropMut e'⟩
  | dropMutVal {M L v} :
      IsVal v → MutStep ⟨M, .dropMut (.mutVal L v)⟩ ⟨M, .unit⟩
  -- Share, copyShare, dropShare, copyVal
  | shareStep {M M' e e'} :
      MutStep ⟨M, e⟩ ⟨M', e'⟩ → MutStep ⟨M, .share e⟩ ⟨M', .share e'⟩
  | shareValStep {M L v} :
      IsVal v → MutStep ⟨M, .share (.mutVal L v)⟩ ⟨M, .shareVal L v⟩
  | copyShareStep {M M' e e'} :
      MutStep ⟨M, e⟩ ⟨M', e'⟩ → MutStep ⟨M, .copyShare e⟩ ⟨M', .copyShare e'⟩
  | copyShareVal {M L v} :
      IsVal v →
      MutStep ⟨M, .copyShare (.shareVal L v)⟩ ⟨M, .pair (.shareVal L v) (.shareVal L v)⟩
  | dropShareStep {M M' e e'} :
      MutStep ⟨M, e⟩ ⟨M', e'⟩ → MutStep ⟨M, .dropShare e⟩ ⟨M', .dropShare e'⟩
  | dropShareVal {M L v} :
      IsVal v → MutStep ⟨M, .dropShare (.shareVal L v)⟩ ⟨M, .unit⟩
  | copyValStep {M M' e e'} :
      MutStep ⟨M, e⟩ ⟨M', e'⟩ → MutStep ⟨M, .copyVal e⟩ ⟨M', .copyVal e'⟩
  | copyValMut {M L v} :
      IsVal v → MutStep ⟨M, .copyVal (.mutVal L v)⟩ ⟨M, v⟩
  | copyValShare {M L v} :
      IsVal v → MutStep ⟨M, .copyVal (.shareVal L v)⟩ ⟨M, v⟩
  -- Split
  | splitMutStep {M M' e e'} :
      MutStep ⟨M, e⟩ ⟨M', e'⟩ → MutStep ⟨M, .splitMut e⟩ ⟨M', .splitMut e'⟩
  | splitMutVal {M L v₁ v₂} :
      IsVal v₁ → IsVal v₂ →
      MutStep ⟨M, .splitMut (.mutVal L (.pair v₁ v₂))⟩
        ⟨M, .pair (.mutVal L v₁) (.mutVal L v₂)⟩
  | splitShareStep {M M' e e'} :
      MutStep ⟨M, e⟩ ⟨M', e'⟩ → MutStep ⟨M, .splitShare e⟩ ⟨M', .splitShare e'⟩
  | splitShareVal {M L v₁ v₂} :
      IsVal v₁ → IsVal v₂ →
      MutStep ⟨M, .splitShare (.shareVal L (.pair v₁ v₂))⟩
        ⟨M, .pair (.shareVal L v₁) (.shareVal L v₂)⟩
  -- BO constructor argument evaluation (producing BO values)
  | pureBOStep {M M' e e'} :
      MutStep ⟨M, e⟩ ⟨M', e'⟩ → MutStep ⟨M, .pureBO e⟩ ⟨M', .pureBO e'⟩
  | bindBOStep {M M' e₁ e₁' e₂} :
      MutStep ⟨M, e₁⟩ ⟨M', e₁'⟩ → MutStep ⟨M, .bindBO e₁ e₂⟩ ⟨M', .bindBO e₁' e₂⟩
  | sexecBOL {M M' e₁ e₁' e₂} :
      MutStep ⟨M, e₁⟩ ⟨M', e₁'⟩ → MutStep ⟨M, .sexecBO e₁ e₂⟩ ⟨M', .sexecBO e₁' e₂⟩
  | sexecBOR {M M' v₁ e₂ e₂'} :
      IsVal v₁ → MutStep ⟨M, e₂⟩ ⟨M', e₂'⟩ → MutStep ⟨M, .sexecBO v₁ e₂⟩ ⟨M', .sexecBO v₁ e₂'⟩
  | parBOL {M M' e₁ e₁' e₂} :
      MutStep ⟨M, e₁⟩ ⟨M', e₁'⟩ → MutStep ⟨M, .parBO e₁ e₂⟩ ⟨M', .parBO e₁' e₂⟩
  | parBOR {M M' v₁ e₂ e₂'} :
      IsVal v₁ → MutStep ⟨M, e₂⟩ ⟨M', e₂'⟩ → MutStep ⟨M, .parBO v₁ e₂⟩ ⟨M', .parBO v₁ e₂'⟩
  | derefMutStep {M M' e e'} :
      MutStep ⟨M, e⟩ ⟨M', e'⟩ → MutStep ⟨M, .derefMut e⟩ ⟨M', .derefMut e'⟩
  | derefShareStep {M M' e e'} :
      MutStep ⟨M, e⟩ ⟨M', e'⟩ → MutStep ⟨M, .derefShare e⟩ ⟨M', .derefShare e'⟩
  | readMutStep {M M' e e'} :
      MutStep ⟨M, e⟩ ⟨M', e'⟩ → MutStep ⟨M, .readMut e⟩ ⟨M', .readMut e'⟩
  | updateRefL {M M' e₁ e₁' e₂} :
      MutStep ⟨M, e₁⟩ ⟨M', e₁'⟩ → MutStep ⟨M, .updateRef e₁ e₂⟩ ⟨M', .updateRef e₁' e₂⟩
  | updateRefR {M M' v₁ e₂ e₂'} :
      IsVal v₁ → MutStep ⟨M, e₂⟩ ⟨M', e₂'⟩ → MutStep ⟨M, .updateRef v₁ e₂⟩ ⟨M', .updateRef v₁ e₂'⟩
  -- BO execution
  | execBOL {M M' e₁ e₁' e₂} :
      MutStep ⟨M, e₁⟩ ⟨M', e₁'⟩ → MutStep ⟨M, .execBO e₁ e₂⟩ ⟨M', .execBO e₁' e₂⟩
  | execBOR {M M' v₁ e₂ e₂'} :
      IsVal v₁ → MutStep ⟨M, e₂⟩ ⟨M', e₂'⟩ → MutStep ⟨M, .execBO v₁ e₂⟩ ⟨M', .execBO v₁ e₂'⟩
  | execBOStart {M α bo} :
      IsVal bo → MutStep ⟨M, .execBO (.nowTok α) bo⟩ ⟨M, .execCont α (.exeBO bo)⟩
  | execContStep {M M' α e e'} :
      MutStep ⟨M, e⟩ ⟨M', e'⟩ → MutStep ⟨M, .execCont α e⟩ ⟨M', .execCont α e'⟩
  | execContDone {M α v} :
      IsVal v → MutStep ⟨M, .execCont α (.doneVal v)⟩ ⟨M, .pair (.nowTok α) v⟩
  | exeBOStep {M M' e e'} :
      MutStep ⟨M, e⟩ ⟨M', e'⟩ → MutStep ⟨M, .exeBO e⟩ ⟨M', .exeBO e'⟩
  | exePure {M v} :
      IsVal v → MutStep ⟨M, .exeBO (.pureBO v)⟩ ⟨M, .doneVal v⟩
  | exeBind {M b₁ body} :
      IsVal b₁ → MutStep ⟨M, .exeBO (.bindBO b₁ body)⟩ ⟨M, .bindCont (.exeBO b₁) body⟩
  | bindContStep {M M' e e' body} :
      MutStep ⟨M, e⟩ ⟨M', e'⟩ → MutStep ⟨M, .bindCont e body⟩ ⟨M', .bindCont e' body⟩
  | bindContDone {M v body} :
      IsVal v → MutStep ⟨M, .bindCont (.doneVal v) body⟩ ⟨M, .exeBO (subst 0 v body)⟩
  | exeSexec {M β bo} :
      IsVal bo → MutStep ⟨M, .exeBO (.sexecBO (.nowTok β) bo)⟩ ⟨M, .sexecCont β (.exeBO bo)⟩
  | sexecContStep {M M' β e e'} :
      MutStep ⟨M, e⟩ ⟨M', e'⟩ → MutStep ⟨M, .sexecCont β e⟩ ⟨M', .sexecCont β e'⟩
  | sexecContDone {M β v} :
      IsVal v → MutStep ⟨M, .sexecCont β (.doneVal v)⟩ ⟨M, .doneVal (.pair (.nowTok β) v)⟩
  | exePar {M b₁ b₂} :
      IsVal b₁ → IsVal b₂ →
      MutStep ⟨M, .exeBO (.parBO b₁ b₂)⟩ ⟨M, .parBOCont (.exeBO b₁) (.exeBO b₂)⟩
  | parBOContL {M M' e₁ e₁' e₂} :
      MutStep ⟨M, e₁⟩ ⟨M', e₁'⟩ → MutStep ⟨M, .parBOCont e₁ e₂⟩ ⟨M', .parBOCont e₁' e₂⟩
  | parBOContR {M M' e₁ e₂ e₂'} :
      MutStep ⟨M, e₂⟩ ⟨M', e₂'⟩ → MutStep ⟨M, .parBOCont e₁ e₂⟩ ⟨M', .parBOCont e₁ e₂'⟩
  | parBOContDone {M v₁ v₂} :
      IsVal v₁ → IsVal v₂ →
      MutStep ⟨M, .parBOCont (.doneVal v₁) (.doneVal v₂)⟩ ⟨M, .doneVal (.pair v₁ v₂)⟩
  | exeDerefMut {M L ℓ v} :
      M ℓ = some v →
      MutStep ⟨M, .exeBO (.derefMut (.mutVal L (.refLoc ℓ)))⟩ ⟨M, .doneVal (.mutVal L v)⟩
  | exeDerefShare {M L ℓ v} :
      M ℓ = some v →
      MutStep ⟨M, .exeBO (.derefShare (.shareVal L (.refLoc ℓ)))⟩ ⟨M, .doneVal (.shareVal L v)⟩
  | exeReadMut {M L ℓ v} :
      M ℓ = some v →
      MutStep ⟨M, .exeBO (.readMut (.mutVal L (.refLoc ℓ)))⟩
        ⟨M, .doneVal (.pair (.mutVal L (.refLoc ℓ)) v)⟩
  | exeUpdateRef {M L ℓ vOld vNew} :
      IsVal vNew → M ℓ = some vOld →
      MutStep ⟨M, .exeBO (.updateRef (.mutVal L (.refLoc ℓ)) vNew)⟩
        ⟨M.update ℓ vNew, .doneVal (.pair (.mutVal L (.refLoc ℓ)) vOld)⟩

/-- Small-step history-based pure operational semantics (`HistStep`): ZERO global memory. -/
inductive HistStep : HistConfig → HistConfig → Prop where
  -- Arithmetic
  | addL {e₁ e₁' e₂} :
      HistStep e₁ e₁' → HistStep (.add e₁ e₂) (.add e₁' e₂)
  | addR {v₁ e₂ e₂'} :
      IsVal v₁ → HistStep e₂ e₂' → HistStep (.add v₁ e₂) (.add v₁ e₂')
  | addVal {m n} :
      HistStep (.add (.nat m) (.nat n)) (.nat (m + n))
  -- Pairs
  | pairL {e₁ e₁' e₂} :
      HistStep e₁ e₁' → HistStep (.pair e₁ e₂) (.pair e₁' e₂)
  | pairR {v₁ e₂ e₂'} :
      IsVal v₁ → HistStep e₂ e₂' → HistStep (.pair v₁ e₂) (.pair v₁ e₂')
  -- Let / LetPair
  | letInStep {e₁ e₁' e₂} :
      HistStep e₁ e₁' → HistStep (.letIn e₁ e₂) (.letIn e₁' e₂)
  | letInVal {v₁ e₂} :
      IsVal v₁ → HistStep (.letIn v₁ e₂) (subst 0 v₁ e₂)
  | letPairStep {e₁ e₁' e₂} :
      HistStep e₁ e₁' → HistStep (.letPair e₁ e₂) (.letPair e₁' e₂)
  | letPairVal {v₁ v₂ e₂} :
      IsVal v₁ → IsVal v₂ →
      HistStep (.letPair (.pair v₁ v₂) e₂) (subst 0 v₂ (subst 1 v₁ e₂))
  -- Parallel nondeterministic evaluation
  | parL {e₁ e₁' e₂} :
      HistStep e₁ e₁' → HistStep (.par e₁ e₂) (.par e₁' e₂)
  | parR {e₁ e₂ e₂'} :
      HistStep e₂ e₂' → HistStep (.par e₁ e₂) (.par e₁ e₂')
  | parVal {v₁ v₂} :
      IsVal v₁ → IsVal v₂ → HistStep (.par v₁ v₂) (.pair v₁ v₂)
  -- Own: pure value-carrying Ref
  | newRefStep {e e'} :
      HistStep e e' → HistStep (.newRef e) (.newRef e')
  | newRefVal {v} :
      IsVal v → HistStep (.newRef v) (.refVal v)
  | freeRefStep {e e'} :
      HistStep e e' → HistStep (.freeRef e) (.freeRef e')
  | freeRefVal {v} :
      IsVal v → HistStep (.freeRef (.refVal v)) v
  -- Lifetimes & history-based reclaim
  | withLifetimeStep {α body} :
      HistStep (.withLifetime α body) (subst 0 (.nowTokH α [] 0) body)
  | endLifetimeStep {e e'} :
      HistStep e e' → HistStep (.endLifetime e) (.endLifetime e')
  | endLifetimeVal {α H k} :
      HistStep (.endLifetime (.nowTokH α H k)) (.endTokH α H)
  | reclaimL {e₁ e₁' e₂} :
      HistStep e₁ e₁' → HistStep (.reclaim e₁ e₂) (.reclaim e₁' e₂)
  | reclaimR {v₁ e₂ e₂'} :
      IsVal v₁ → HistStep e₂ e₂' → HistStep (.reclaim v₁ e₂) (.reclaim v₁ e₂')
  | reclaimVal {δ α v H} :
      IsVal v →
      HistStep (.reclaim (.lendValH δ α v) (.endTokH α H)) (restore H (.base δ) v)
  -- Borrow, joinMut, dropMut
  | borrowL {e₁ e₁' e₂} :
      HistStep e₁ e₁' → HistStep (.borrow e₁ e₂) (.borrow e₁' e₂)
  | borrowR {v₁ e₂ e₂'} :
      IsVal v₁ → HistStep e₂ e₂' → HistStep (.borrow v₁ e₂) (.borrow v₁ e₂')
  | borrowVal {α H k v} :
      IsVal v →
      HistStep (.borrow (.nowTokH α H k) v)
        (.pair (.nowTokH α H (k + 1))
          (.pair (.mutValH [.base ⟨α, k⟩] [α] v) (.lendValH ⟨α, k⟩ α v)))
  | joinMutStep {e e'} :
      HistStep e e' → HistStep (.joinMut e) (.joinMut e')
  | joinMutVal {ps₁ L₁ ps₂ L₂ v} :
      IsVal v →
      HistStep (.joinMut (.mutValH ps₁ L₁ (.mutValH ps₂ L₂ v)))
        (.mutValH (ps₁ ++ ps₂) (L₁ ++ L₂) v)
  | dropMutStep {e e'} :
      HistStep e e' → HistStep (.dropMut e) (.dropMut e')
  | dropMutVal {ps L v} :
      IsVal v → HistStep (.dropMut (.mutValH ps L v)) .unit
  -- Share, copyShare, dropShare, copyVal
  | shareStep {e e'} :
      HistStep e e' → HistStep (.share e) (.share e')
  | shareValStep {ps L v} :
      IsVal v → HistStep (.share (.mutValH ps L v)) (.shareValH L v)
  | copyShareStep {e e'} :
      HistStep e e' → HistStep (.copyShare e) (.copyShare e')
  | copyShareVal {L v} :
      IsVal v →
      HistStep (.copyShare (.shareValH L v)) (.pair (.shareValH L v) (.shareValH L v))
  | dropShareStep {e e'} :
      HistStep e e' → HistStep (.dropShare e) (.dropShare e')
  | dropShareVal {L v} :
      IsVal v → HistStep (.dropShare (.shareValH L v)) .unit
  | copyValStep {e e'} :
      HistStep e e' → HistStep (.copyVal e) (.copyVal e')
  | copyValMut {ps L v} :
      IsVal v → HistStep (.copyVal (.mutValH ps L v)) v
  | copyValShare {L v} :
      IsVal v → HistStep (.copyVal (.shareValH L v)) v
  -- Split
  | splitMutStep {e e'} :
      HistStep e e' → HistStep (.splitMut e) (.splitMut e')
  | splitMutVal {ps L v₁ v₂} :
      IsVal v₁ → IsVal v₂ →
      HistStep (.splitMut (.mutValH ps L (.pair v₁ v₂)))
        (.pair (.mutValH (ps.map (BorPath.step · .fst)) L v₁)
               (.mutValH (ps.map (BorPath.step · .snd)) L v₂))
  | splitShareStep {e e'} :
      HistStep e e' → HistStep (.splitShare e) (.splitShare e')
  | splitShareVal {L v₁ v₂} :
      IsVal v₁ → IsVal v₂ →
      HistStep (.splitShare (.shareValH L (.pair v₁ v₂)))
        (.pair (.shareValH L v₁) (.shareValH L v₂))
  -- BO constructor argument evaluation
  | pureBOStep {e e'} :
      HistStep e e' → HistStep (.pureBO e) (.pureBO e')
  | bindBOStep {e₁ e₁' e₂} :
      HistStep e₁ e₁' → HistStep (.bindBO e₁ e₂) (.bindBO e₁' e₂)
  | sexecBOL {e₁ e₁' e₂} :
      HistStep e₁ e₁' → HistStep (.sexecBO e₁ e₂) (.sexecBO e₁' e₂)
  | sexecBOR {v₁ e₂ e₂'} :
      IsVal v₁ → HistStep e₂ e₂' → HistStep (.sexecBO v₁ e₂) (.sexecBO v₁ e₂')
  | parBOL {e₁ e₁' e₂} :
      HistStep e₁ e₁' → HistStep (.parBO e₁ e₂) (.parBO e₁' e₂)
  | parBOR {v₁ e₂ e₂'} :
      IsVal v₁ → HistStep e₂ e₂' → HistStep (.parBO v₁ e₂) (.parBO v₁ e₂')
  | derefMutStep {e e'} :
      HistStep e e' → HistStep (.derefMut e) (.derefMut e')
  | derefShareStep {e e'} :
      HistStep e e' → HistStep (.derefShare e) (.derefShare e')
  | readMutStep {e e'} :
      HistStep e e' → HistStep (.readMut e) (.readMut e')
  | updateRefL {e₁ e₁' e₂} :
      HistStep e₁ e₁' → HistStep (.updateRef e₁ e₂) (.updateRef e₁' e₂)
  | updateRefR {v₁ e₂ e₂'} :
      IsVal v₁ → HistStep e₂ e₂' → HistStep (.updateRef v₁ e₂) (.updateRef v₁ e₂')
  -- BO execution with local histories
  | execBOL {e₁ e₁' e₂} :
      HistStep e₁ e₁' → HistStep (.execBO e₁ e₂) (.execBO e₁' e₂)
  | execBOR {v₁ e₂ e₂'} :
      IsVal v₁ → HistStep e₂ e₂' → HistStep (.execBO v₁ e₂) (.execBO v₁ e₂')
  | execBOStart {α H k bo} :
      IsVal bo →
      HistStep (.execBO (.nowTokH α H k) bo) (.execContH α k (.exeBOH H bo))
  | execContHStep {α k e e'} :
      HistStep e e' → HistStep (.execContH α k e) (.execContH α k e')
  | execContHDone {α k H v} :
      IsVal v →
      HistStep (.execContH α k (.doneValH H v)) (.pair (.nowTokH α H k) v)
  | exeBOHStep {H e e'} :
      HistStep e e' → HistStep (.exeBOH H e) (.exeBOH H e')
  | exePureH {H v} :
      IsVal v → HistStep (.exeBOH H (.pureBO v)) (.doneValH H v)
  | exeBindH {H b₁ body} :
      IsVal b₁ → HistStep (.exeBOH H (.bindBO b₁ body)) (.bindContH (.exeBOH H b₁) body)
  | bindContHStep {e e' body} :
      HistStep e e' → HistStep (.bindContH e body) (.bindContH e' body)
  | bindContHDone {H v body} :
      IsVal v →
      HistStep (.bindContH (.doneValH H v) body) (.exeBOH H (subst 0 v body))
  | exeSexecH {H β Hβ kβ bo} :
      IsVal bo →
      HistStep (.exeBOH H (.sexecBO (.nowTokH β Hβ kβ) bo))
        (.sexecContH β kβ H Hβ (.exeBOH [] bo))
  | sexecContHStep {β kβ Hout Hin e e'} :
      HistStep e e' →
      HistStep (.sexecContH β kβ Hout Hin e) (.sexecContH β kβ Hout Hin e')
  | sexecContHDone {β kβ Hout Hin H₀ v} :
      IsVal v →
      HistStep (.sexecContH β kβ Hout Hin (.doneValH H₀ v))
        (.doneValH (Hout ++ H₀) (.pair (.nowTokH β (Hin ++ H₀) kβ) v))
  | exeParH {H b₁ b₂} :
      IsVal b₁ → IsVal b₂ →
      HistStep (.exeBOH H (.parBO b₁ b₂))
        (.parBOContH H (.exeBOH [] b₁) (.exeBOH [] b₂))
  | parBOContHL {H e₁ e₁' e₂} :
      HistStep e₁ e₁' → HistStep (.parBOContH H e₁ e₂) (.parBOContH H e₁' e₂)
  | parBOContHR {H e₁ e₂ e₂'} :
      HistStep e₂ e₂' → HistStep (.parBOContH H e₁ e₂) (.parBOContH H e₁ e₂')
  | parBOContHDone {H H₁ H₂ v₁ v₂} :
      IsVal v₁ → IsVal v₂ →
      HistStep (.parBOContH H (.doneValH H₁ v₁) (.doneValH H₂ v₂))
        (.doneValH (H ++ H₁ ++ H₂) (.pair v₁ v₂))
  | exeDerefMutH {H ps L v} :
      IsVal v →
      HistStep (.exeBOH H (.derefMut (.mutValH ps L (.refVal v))))
        (.doneValH H (.mutValH (ps.map (BorPath.step · .deref)) L v))
  | exeDerefShareH {H L v} :
      IsVal v →
      HistStep (.exeBOH H (.derefShare (.shareValH L (.refVal v))))
        (.doneValH H (.shareValH L v))
  | exeReadMutH {H ps L v} :
      IsVal v →
      HistStep (.exeBOH H (.readMut (.mutValH ps L (.refVal v))))
        (.doneValH H (.pair (.mutValH ps L (.refVal v)) v))
  | exeUpdateRefH {H ps L vOld vNew cvNew} :
      IsVal vOld → vNew.toCellVal? = some cvNew →
      HistStep (.exeBOH H (.updateRef (.mutValH ps L (.refVal vOld)) vNew))
        (.doneValH (H ++ ps.map (fun p => (p, cvNew)))
          (.pair (.mutValH ps L (.refVal vNew)) vOld))

/-- Reflexive-transitive closure of `MutStep`. -/
inductive MutSteps : MutConfig → MutConfig → Prop where
  | refl (G : MutConfig) : MutSteps G G
  | step {G₁ G₂ G₃ : MutConfig} : MutStep G₁ G₂ → MutSteps G₂ G₃ → MutSteps G₁ G₃

theorem MutSteps.trans {G₁ G₂ G₃ : MutConfig}
    (h1 : MutSteps G₁ G₂) (h2 : MutSteps G₂ G₃) : MutSteps G₁ G₃ := by
  induction h1 with
  | refl => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem MutSteps.single {G₁ G₂ : MutConfig} (h : MutStep G₁ G₂) : MutSteps G₁ G₂ :=
  .step h (.refl _)

/-- Reflexive-transitive closure of `HistStep`. -/
inductive HistSteps : HistConfig → HistConfig → Prop where
  | refl (G : HistConfig) : HistSteps G G
  | step {G₁ G₂ G₃ : HistConfig} : HistStep G₁ G₂ → HistSteps G₂ G₃ → HistSteps G₁ G₃

theorem HistSteps.trans {G₁ G₂ G₃ : HistConfig}
    (h1 : HistSteps G₁ G₂) (h2 : HistSteps G₂ G₃) : HistSteps G₁ G₃ := by
  induction h1 with
  | refl => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem HistSteps.single {G₁ G₂ : HistConfig} (h : HistStep G₁ G₂) : HistSteps G₁ G₂ :=
  .step h (.refl _)

/-! ## Section 6: Theorem 5.1 — Strong Confluence and Church–Rosser of `HistStep` -/

/-- Values cannot take a `HistStep`. -/
theorem val_no_histStep {v e' : Expr} (hv : IsVal v) (hs : HistStep v e') : False := by
  induction hv generalizing e' with
  | pair h1 h2 ih1 ih2 =>
    cases hs with
    | pairL s => exact ih1 s
    | pairR _ s => exact ih2 s
  | pureBO h ih => cases hs with | pureBOStep s => exact ih s
  | bindBO _ h ih => cases hs with | bindBOStep s => exact ih s
  | sexecBO h1 h2 ih1 ih2 =>
    cases hs with
    | sexecBOL s => exact ih1 s
    | sexecBOR _ s => exact ih2 s
  | parBO h1 h2 ih1 ih2 =>
    cases hs with
    | parBOL s => exact ih1 s
    | parBOR _ s => exact ih2 s
  | derefMut h ih => cases hs with | derefMutStep s => exact ih s
  | derefShare h ih => cases hs with | derefShareStep s => exact ih s
  | readMut h ih => cases hs with | readMutStep s => exact ih s
  | updateRef h1 h2 ih1 ih2 =>
    cases hs with
    | updateRefL s => exact ih1 s
    | updateRefR _ s => exact ih2 s
  | _ => cases hs

/-- Values cannot take a `MutStep`. -/
theorem val_no_mutStep {M M' : Heap} {v e' : Expr} (hv : IsVal v)
    (hs : MutStep ⟨M, v⟩ ⟨M', e'⟩) : False := by
  induction hv generalizing M M' e' with
  | pair h1 h2 ih1 ih2 =>
    cases hs with
    | pairL s => exact ih1 s
    | pairR _ s => exact ih2 s
  | pureBO h ih => cases hs with | pureBOStep s => exact ih s
  | bindBO _ h ih => cases hs with | bindBOStep s => exact ih s
  | sexecBO h1 h2 ih1 ih2 =>
    cases hs with
    | sexecBOL s => exact ih1 s
    | sexecBOR _ s => exact ih2 s
  | parBO h1 h2 ih1 ih2 =>
    cases hs with
    | parBOL s => exact ih1 s
    | parBOR _ s => exact ih2 s
  | derefMut h ih => cases hs with | derefMutStep s => exact ih s
  | derefShare h ih => cases hs with | derefShareStep s => exact ih s
  | readMut h ih => cases hs with | readMutStep s => exact ih s
  | updateRef h1 h2 ih1 ih2 =>
    cases hs with
    | updateRefL s => exact ih1 s
    | updateRefR _ s => exact ih2 s
  | _ => cases hs

/-- Completed BO results (`doneValH`) cannot take a `HistStep`. -/
theorem doneValH_no_histStep {H' : Hist} {v e' : Expr} (hs : HistStep (.doneValH H' v) e') :
    False := by
  cases hs

/-- **Theorem 5.1 (Strong Confluence / Diamond Property of `HistStep`)**:
If `G → G₁` and `G → G₂` with `G₁ ≠ G₂`, then there exists `Gjoin` such that
`G₁ → Gjoin` and `G₂ → Gjoin`. -/
theorem hist_strong_confluence {G G₁ G₂ : HistConfig}
    (h1 : HistStep G G₁) (h2 : HistStep G G₂) (hne : G₁ ≠ G₂) :
    ∃ Gjoin, HistStep G₁ Gjoin ∧ HistStep G₂ Gjoin := by
  induction h1 generalizing G₂ with
  | addL s1 ih =>
    cases h2 with
    | addL s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.add · _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.add u _, .addL hu1, .addL hu2⟩
    | addR hv _ => exact absurd s1 (val_no_histStep hv)
    | addVal => exact absurd s1 (val_no_histStep (.nat _))
  | addR hv s1 ih =>
    cases h2 with
    | addL s2 => exact absurd s2 (val_no_histStep hv)
    | addR _ s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.add _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.add _ u, .addR hv hu1, .addR hv hu2⟩
    | addVal => exact absurd s1 (val_no_histStep (.nat _))
  | addVal =>
    cases h2 with
    | addL s2 => exact absurd s2 (val_no_histStep (.nat _))
    | addR _ s2 => exact absurd s2 (val_no_histStep (.nat _))
    | addVal => exact absurd rfl hne
  | pairL s1 ih =>
    cases h2 with
    | pairL s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.pair · _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.pair u _, .pairL hu1, .pairL hu2⟩
    | pairR hv _ => exact absurd s1 (val_no_histStep hv)
  | pairR hv s1 ih =>
    cases h2 with
    | pairL s2 => exact absurd s2 (val_no_histStep hv)
    | pairR _ s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.pair _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.pair _ u, .pairR hv hu1, .pairR hv hu2⟩
  | letInStep s1 ih =>
    cases h2 with
    | letInStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.letIn · _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.letIn u _, .letInStep hu1, .letInStep hu2⟩
    | letInVal hv => exact absurd s1 (val_no_histStep hv)
  | letInVal hv =>
    cases h2 with
    | letInStep s2 => exact absurd s2 (val_no_histStep hv)
    | letInVal _ => exact absurd rfl hne
  | letPairStep s1 ih =>
    cases h2 with
    | letPairStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.letPair · _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.letPair u _, .letPairStep hu1, .letPairStep hu2⟩
    | letPairVal hv1 hv2 => exact absurd s1 (val_no_histStep (.pair hv1 hv2))
  | letPairVal hv1 hv2 =>
    cases h2 with
    | letPairStep s2 => exact absurd s2 (val_no_histStep (.pair hv1 hv2))
    | letPairVal _ _ => exact absurd rfl hne
  | parL s1 ih =>
    cases h2 with
    | parL s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.par · _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.par u _, .parL hu1, .parL hu2⟩
    | parR s2 => exact ⟨.par _ _, .parR s2, .parL s1⟩
    | parVal hv1 _ => exact absurd s1 (val_no_histStep hv1)
  | parR s1 ih =>
    cases h2 with
    | parL s2 => exact ⟨.par _ _, .parL s2, .parR s1⟩
    | parR s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.par _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.par _ u, .parR hu1, .parR hu2⟩
    | parVal _ hv2 => exact absurd s1 (val_no_histStep hv2)
  | parVal hv1 hv2 =>
    cases h2 with
    | parL s2 => exact absurd s2 (val_no_histStep hv1)
    | parR s2 => exact absurd s2 (val_no_histStep hv2)
    | parVal _ _ => exact absurd rfl hne
  | newRefStep s1 ih =>
    cases h2 with
    | newRefStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg Expr.newRef heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.newRef u, .newRefStep hu1, .newRefStep hu2⟩
    | newRefVal hv => exact absurd s1 (val_no_histStep hv)
  | newRefVal hv =>
    cases h2 with
    | newRefStep s2 => exact absurd s2 (val_no_histStep hv)
    | newRefVal _ => exact absurd rfl hne
  | freeRefStep s1 ih =>
    cases h2 with
    | freeRefStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg Expr.freeRef heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.freeRef u, .freeRefStep hu1, .freeRefStep hu2⟩
    | freeRefVal hv => exact absurd s1 (val_no_histStep (.refVal hv))
  | freeRefVal hv =>
    cases h2 with
    | freeRefStep s2 => exact absurd s2 (val_no_histStep (.refVal hv))
    | freeRefVal _ => exact absurd rfl hne
  | withLifetimeStep =>
    cases h2; exact absurd rfl hne
  | endLifetimeStep s1 ih =>
    cases h2 with
    | endLifetimeStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg Expr.endLifetime heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.endLifetime u, .endLifetimeStep hu1, .endLifetimeStep hu2⟩
    | endLifetimeVal => exact absurd s1 (val_no_histStep (.nowTokH _ _ _))
  | endLifetimeVal =>
    cases h2 with
    | endLifetimeStep s2 => exact absurd s2 (val_no_histStep (.nowTokH _ _ _))
    | endLifetimeVal => exact absurd rfl hne
  | reclaimL s1 ih =>
    cases h2 with
    | reclaimL s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.reclaim · _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.reclaim u _, .reclaimL hu1, .reclaimL hu2⟩
    | reclaimR hv _ => exact absurd s1 (val_no_histStep hv)
    | reclaimVal hv => exact absurd s1 (val_no_histStep (.lendValH _ _ hv))
  | reclaimR hv s1 ih =>
    cases h2 with
    | reclaimL s2 => exact absurd s2 (val_no_histStep hv)
    | reclaimR _ s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.reclaim _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.reclaim _ u, .reclaimR hv hu1, .reclaimR hv hu2⟩
    | reclaimVal _ => exact absurd s1 (val_no_histStep (.endTokH _ _))
  | reclaimVal hv =>
    cases h2 with
    | reclaimL s2 => exact absurd s2 (val_no_histStep (.lendValH _ _ hv))
    | reclaimR _ s2 => exact absurd s2 (val_no_histStep (.endTokH _ _))
    | reclaimVal _ => exact absurd rfl hne
  | borrowL s1 ih =>
    cases h2 with
    | borrowL s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.borrow · _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.borrow u _, .borrowL hu1, .borrowL hu2⟩
    | borrowR hv _ => exact absurd s1 (val_no_histStep hv)
    | borrowVal _ => exact absurd s1 (val_no_histStep (.nowTokH _ _ _))
  | borrowR hv s1 ih =>
    cases h2 with
    | borrowL s2 => exact absurd s2 (val_no_histStep hv)
    | borrowR _ s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.borrow _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.borrow _ u, .borrowR hv hu1, .borrowR hv hu2⟩
    | borrowVal hv2 => exact absurd s1 (val_no_histStep hv2)
  | borrowVal hv =>
    cases h2 with
    | borrowL s2 => exact absurd s2 (val_no_histStep (.nowTokH _ _ _))
    | borrowR _ s2 => exact absurd s2 (val_no_histStep hv)
    | borrowVal _ => exact absurd rfl hne
  | joinMutStep s1 ih =>
    cases h2 with
    | joinMutStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg Expr.joinMut heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.joinMut u, .joinMutStep hu1, .joinMutStep hu2⟩
    | joinMutVal hv => exact absurd s1 (val_no_histStep (.mutValH _ _ (.mutValH _ _ hv)))
  | joinMutVal hv =>
    cases h2 with
    | joinMutStep s2 => exact absurd s2 (val_no_histStep (.mutValH _ _ (.mutValH _ _ hv)))
    | joinMutVal _ => exact absurd rfl hne
  | dropMutStep s1 ih =>
    cases h2 with
    | dropMutStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg Expr.dropMut heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.dropMut u, .dropMutStep hu1, .dropMutStep hu2⟩
    | dropMutVal hv => exact absurd s1 (val_no_histStep (.mutValH _ _ hv))
  | dropMutVal hv =>
    cases h2 with
    | dropMutStep s2 => exact absurd s2 (val_no_histStep (.mutValH _ _ hv))
    | dropMutVal _ => exact absurd rfl hne
  | shareStep s1 ih =>
    cases h2 with
    | shareStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg Expr.share heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.share u, .shareStep hu1, .shareStep hu2⟩
    | shareValStep hv => exact absurd s1 (val_no_histStep (.mutValH _ _ hv))
  | shareValStep hv =>
    cases h2 with
    | shareStep s2 => exact absurd s2 (val_no_histStep (.mutValH _ _ hv))
    | shareValStep _ => exact absurd rfl hne
  | copyShareStep s1 ih =>
    cases h2 with
    | copyShareStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg Expr.copyShare heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.copyShare u, .copyShareStep hu1, .copyShareStep hu2⟩
    | copyShareVal hv => exact absurd s1 (val_no_histStep (.shareValH _ hv))
  | copyShareVal hv =>
    cases h2 with
    | copyShareStep s2 => exact absurd s2 (val_no_histStep (.shareValH _ hv))
    | copyShareVal _ => exact absurd rfl hne
  | dropShareStep s1 ih =>
    cases h2 with
    | dropShareStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg Expr.dropShare heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.dropShare u, .dropShareStep hu1, .dropShareStep hu2⟩
    | dropShareVal hv => exact absurd s1 (val_no_histStep (.shareValH _ hv))
  | dropShareVal hv =>
    cases h2 with
    | dropShareStep s2 => exact absurd s2 (val_no_histStep (.shareValH _ hv))
    | dropShareVal _ => exact absurd rfl hne
  | copyValStep s1 ih =>
    cases h2 with
    | copyValStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg Expr.copyVal heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.copyVal u, .copyValStep hu1, .copyValStep hu2⟩
    | copyValMut hv => exact absurd s1 (val_no_histStep (.mutValH _ _ hv))
    | copyValShare hv => exact absurd s1 (val_no_histStep (.shareValH _ hv))
  | copyValMut hv =>
    cases h2 with
    | copyValStep s2 => exact absurd s2 (val_no_histStep (.mutValH _ _ hv))
    | copyValMut _ => exact absurd rfl hne
  | copyValShare hv =>
    cases h2 with
    | copyValStep s2 => exact absurd s2 (val_no_histStep (.shareValH _ hv))
    | copyValShare _ => exact absurd rfl hne
  | splitMutStep s1 ih =>
    cases h2 with
    | splitMutStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg Expr.splitMut heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.splitMut u, .splitMutStep hu1, .splitMutStep hu2⟩
    | splitMutVal hv1 hv2 => exact absurd s1 (val_no_histStep (.mutValH _ _ (.pair hv1 hv2)))
  | splitMutVal hv1 hv2 =>
    cases h2 with
    | splitMutStep s2 => exact absurd s2 (val_no_histStep (.mutValH _ _ (.pair hv1 hv2)))
    | splitMutVal _ _ => exact absurd rfl hne
  | splitShareStep s1 ih =>
    cases h2 with
    | splitShareStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg Expr.splitShare heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.splitShare u, .splitShareStep hu1, .splitShareStep hu2⟩
    | splitShareVal hv1 hv2 => exact absurd s1 (val_no_histStep (.shareValH _ (.pair hv1 hv2)))
  | splitShareVal hv1 hv2 =>
    cases h2 with
    | splitShareStep s2 => exact absurd s2 (val_no_histStep (.shareValH _ (.pair hv1 hv2)))
    | splitShareVal _ _ => exact absurd rfl hne
  | pureBOStep s1 ih =>
    cases h2 with
    | pureBOStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg Expr.pureBO heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.pureBO u, .pureBOStep hu1, .pureBOStep hu2⟩
  | bindBOStep s1 ih =>
    cases h2 with
    | bindBOStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.bindBO · _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.bindBO u _, .bindBOStep hu1, .bindBOStep hu2⟩
  | sexecBOL s1 ih =>
    cases h2 with
    | sexecBOL s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.sexecBO · _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.sexecBO u _, .sexecBOL hu1, .sexecBOL hu2⟩
    | sexecBOR hv _ => exact absurd s1 (val_no_histStep hv)
  | sexecBOR hv s1 ih =>
    cases h2 with
    | sexecBOL s2 => exact absurd s2 (val_no_histStep hv)
    | sexecBOR _ s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.sexecBO _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.sexecBO _ u, .sexecBOR hv hu1, .sexecBOR hv hu2⟩
  | parBOL s1 ih =>
    cases h2 with
    | parBOL s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.parBO · _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.parBO u _, .parBOL hu1, .parBOL hu2⟩
    | parBOR hv _ => exact absurd s1 (val_no_histStep hv)
  | parBOR hv s1 ih =>
    cases h2 with
    | parBOL s2 => exact absurd s2 (val_no_histStep hv)
    | parBOR _ s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.parBO _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.parBO _ u, .parBOR hv hu1, .parBOR hv hu2⟩
  | derefMutStep s1 ih =>
    cases h2 with
    | derefMutStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg Expr.derefMut heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.derefMut u, .derefMutStep hu1, .derefMutStep hu2⟩
  | derefShareStep s1 ih =>
    cases h2 with
    | derefShareStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg Expr.derefShare heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.derefShare u, .derefShareStep hu1, .derefShareStep hu2⟩
  | readMutStep s1 ih =>
    cases h2 with
    | readMutStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg Expr.readMut heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.readMut u, .readMutStep hu1, .readMutStep hu2⟩
  | updateRefL s1 ih =>
    cases h2 with
    | updateRefL s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.updateRef · _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.updateRef u _, .updateRefL hu1, .updateRefL hu2⟩
    | updateRefR hv _ => exact absurd s1 (val_no_histStep hv)
  | updateRefR hv s1 ih =>
    cases h2 with
    | updateRefL s2 => exact absurd s2 (val_no_histStep hv)
    | updateRefR _ s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.updateRef _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.updateRef _ u, .updateRefR hv hu1, .updateRefR hv hu2⟩
  | execBOL s1 ih =>
    cases h2 with
    | execBOL s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.execBO · _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.execBO u _, .execBOL hu1, .execBOL hu2⟩
    | execBOR hv _ => exact absurd s1 (val_no_histStep hv)
    | execBOStart _ => exact absurd s1 (val_no_histStep (.nowTokH _ _ _))
  | execBOR hv s1 ih =>
    cases h2 with
    | execBOL s2 => exact absurd s2 (val_no_histStep hv)
    | execBOR _ s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.execBO _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.execBO _ u, .execBOR hv hu1, .execBOR hv hu2⟩
    | execBOStart hbo => exact absurd s1 (val_no_histStep hbo)
  | execBOStart hbo =>
    cases h2 with
    | execBOL s2 => exact absurd s2 (val_no_histStep (.nowTokH _ _ _))
    | execBOR _ s2 => exact absurd s2 (val_no_histStep hbo)
    | execBOStart _ => exact absurd rfl hne
  | execContHStep s1 ih =>
    cases h2 with
    | execContHStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.execContH _ _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.execContH _ _ u, .execContHStep hu1, .execContHStep hu2⟩
    | execContHDone _ => exact absurd s1 doneValH_no_histStep
  | execContHDone _ =>
    cases h2 with
    | execContHStep s2 => exact absurd s2 doneValH_no_histStep
    | execContHDone _ => exact absurd rfl hne
  | exeBOHStep s1 ih =>
    cases h2 with
    | exeBOHStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.exeBOH _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.exeBOH _ u, .exeBOHStep hu1, .exeBOHStep hu2⟩
    | exePureH hv => exact absurd s1 (val_no_histStep (.pureBO hv))
    | exeBindH hv => exact absurd s1 (val_no_histStep (.bindBO _ hv))
    | exeSexecH hv => exact absurd s1 (val_no_histStep (.sexecBO (.nowTokH _ _ _) hv))
    | exeParH h1 h2 => exact absurd s1 (val_no_histStep (.parBO h1 h2))
    | exeDerefMutH hv => exact absurd s1 (val_no_histStep (.derefMut (.mutValH _ _ (.refVal hv))))
    | exeDerefShareH hv => exact absurd s1 (val_no_histStep (.derefShare (.shareValH _ (.refVal hv))))
    | exeReadMutH hv => exact absurd s1 (val_no_histStep (.readMut (.mutValH _ _ (.refVal hv))))
    | exeUpdateRefH h1 hcv =>
      have h2' : IsVal _ := (Expr.toCellVal?_eq_some hcv) ▸ CellVal.toExpr_isVal _
      exact absurd s1 (val_no_histStep (.updateRef (.mutValH _ _ (.refVal h1)) h2'))
  | exePureH hv =>
    cases h2 with
    | exeBOHStep s2 => exact absurd s2 (val_no_histStep (.pureBO hv))
    | exePureH _ => exact absurd rfl hne
  | exeBindH hv =>
    cases h2 with
    | exeBOHStep s2 => exact absurd s2 (val_no_histStep (.bindBO _ hv))
    | exeBindH _ => exact absurd rfl hne
  | bindContHStep s1 ih =>
    cases h2 with
    | bindContHStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.bindContH · _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.bindContH u _, .bindContHStep hu1, .bindContHStep hu2⟩
    | bindContHDone _ => exact absurd s1 doneValH_no_histStep
  | bindContHDone _ =>
    cases h2 with
    | bindContHStep s2 => exact absurd s2 doneValH_no_histStep
    | bindContHDone _ => exact absurd rfl hne
  | exeSexecH hv =>
    cases h2 with
    | exeBOHStep s2 => exact absurd s2 (val_no_histStep (.sexecBO (.nowTokH _ _ _) hv))
    | exeSexecH _ => exact absurd rfl hne
  | sexecContHStep s1 ih =>
    cases h2 with
    | sexecContHStep s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.sexecContH _ _ _ _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.sexecContH _ _ _ _ u, .sexecContHStep hu1, .sexecContHStep hu2⟩
    | sexecContHDone _ => exact absurd s1 doneValH_no_histStep
  | sexecContHDone _ =>
    cases h2 with
    | sexecContHStep s2 => exact absurd s2 doneValH_no_histStep
    | sexecContHDone _ => exact absurd rfl hne
  | exeParH h1 h2' =>
    cases h2 with
    | exeBOHStep s2 => exact absurd s2 (val_no_histStep (.parBO h1 h2'))
    | exeParH _ _ => exact absurd rfl hne
  | parBOContHL s1 ih =>
    cases h2 with
    | parBOContHL s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.parBOContH _ · _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.parBOContH _ u _, .parBOContHL hu1, .parBOContHL hu2⟩
    | parBOContHR s2 => exact ⟨.parBOContH _ _ _, .parBOContHR s2, .parBOContHL s1⟩
    | parBOContHDone _ _ => exact absurd s1 doneValH_no_histStep
  | parBOContHR s1 ih =>
    cases h2 with
    | parBOContHL s2 => exact ⟨.parBOContH _ _ _, .parBOContHL s2, .parBOContHR s1⟩
    | parBOContHR s2 =>
      have hne' : _ ≠ _ := fun heq => hne (congrArg (Expr.parBOContH _ _) heq)
      obtain ⟨u, hu1, hu2⟩ := ih s2 hne'
      exact ⟨.parBOContH _ _ u, .parBOContHR hu1, .parBOContHR hu2⟩
    | parBOContHDone _ _ => exact absurd s1 doneValH_no_histStep
  | parBOContHDone _ _ =>
    cases h2 with
    | parBOContHL s2 => exact absurd s2 doneValH_no_histStep
    | parBOContHR s2 => exact absurd s2 doneValH_no_histStep
    | parBOContHDone _ _ => exact absurd rfl hne
  | exeDerefMutH hv =>
    cases h2 with
    | exeBOHStep s2 => exact absurd s2 (val_no_histStep (.derefMut (.mutValH _ _ (.refVal hv))))
    | exeDerefMutH _ => exact absurd rfl hne
  | exeDerefShareH hv =>
    cases h2 with
    | exeBOHStep s2 => exact absurd s2 (val_no_histStep (.derefShare (.shareValH _ (.refVal hv))))
    | exeDerefShareH _ => exact absurd rfl hne
  | exeReadMutH hv =>
    cases h2 with
    | exeBOHStep s2 => exact absurd s2 (val_no_histStep (.readMut (.mutValH _ _ (.refVal hv))))
    | exeReadMutH _ => exact absurd rfl hne
  | exeUpdateRefH h1 hcv =>
    cases h2 with
    | exeBOHStep s2 =>
      have h2' : IsVal _ := (Expr.toCellVal?_eq_some hcv) ▸ CellVal.toExpr_isVal _
      exact absurd s2 (val_no_histStep (.updateRef (.mutValH _ _ (.refVal h1)) h2'))
    | exeUpdateRefH _ hcv2 =>
      rw [hcv] at hcv2
      cases hcv2
      exact absurd rfl hne

/-- Strip lemma: one step vs multi-step join in at most one step on the right. -/
theorem hist_strip {G G₁ G₂ : HistConfig}
    (h1 : HistStep G G₁) (h2 : HistSteps G G₂) :
    ∃ Gjoin, HistSteps G₁ Gjoin ∧ (G₂ = Gjoin ∨ HistStep G₂ Gjoin) := by
  induction h2 generalizing G₁ with
  | refl => exact ⟨G₁, .refl _, Or.inr h1⟩
  | @step _ Gmid _ s rest ih =>
    by_cases heq : G₁ = Gmid
    · subst heq; exact ⟨_, rest, Or.inl rfl⟩
    · obtain ⟨u, hu1, hu2⟩ := hist_strong_confluence h1 s heq
      obtain ⟨Gjoin, hG1, hG2⟩ := ih hu2
      exact ⟨Gjoin, .step hu1 hG1, hG2⟩

/-- **Church–Rosser confluence of `HistStep`**. -/
theorem hist_church_rosser {G G₁ G₂ : HistConfig}
    (h1 : HistSteps G G₁) (h2 : HistSteps G G₂) :
    ∃ Gjoin, HistSteps G₁ Gjoin ∧ HistSteps G₂ Gjoin := by
  induction h1 generalizing G₂ with
  | refl => exact ⟨G₂, h2, .refl _⟩
  | step s _ ih =>
    obtain ⟨u, hu1, hu2⟩ := hist_strip s h2
    obtain ⟨Gjoin, hG1, hG2⟩ := ih hu1
    rcases hu2 with rfl | hs
    · exact ⟨Gjoin, hG1, hG2⟩
    · exact ⟨Gjoin, hG1, .step hs hG2⟩

/-- Uniqueness of normal forms (values) in `HistStep`. -/
theorem hist_normal_form_unique {G v₁ v₂ : HistConfig}
    (h1 : HistSteps G v₁) (h2 : HistSteps G v₂)
    (hv1 : IsVal v₁) (hv2 : IsVal v₂) : v₁ = v₂ := by
  obtain ⟨u, hu1, hu2⟩ := hist_church_rosser h1 h2
  cases hu1 with
  | refl =>
    cases hu2 with
    | refl => rfl
    | step s _ => exact absurd s (val_no_histStep hv2)
  | step s _ => exact absurd s (val_no_histStep hv1)

/-- Step-bounded reduction in `HistStep` (used to prove termination vs divergence). -/
inductive HistStepN : Nat → HistConfig → HistConfig → Prop where
  | zero (G : HistConfig) : HistStepN 0 G G
  | succ {n : Nat} {G₁ G₂ G₃ : HistConfig} :
      HistStep G₁ G₂ → HistStepN n G₂ G₃ → HistStepN (n + 1) G₁ G₃

theorem HistSteps.toStepN {G₁ G₂ : HistConfig} (h : HistSteps G₁ G₂) :
    ∃ n, HistStepN n G₁ G₂ := by
  induction h with
  | refl => exact ⟨0, .zero _⟩
  | step s _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .succ s hn⟩

/-- Exact diamond property implies every step strictly decreases distance to the normal form. -/
theorem hist_diamond_length {n : Nat} {G v G' : HistConfig}
    (hn : HistStepN n G v) (hv : IsVal v) (hs : HistStep G G') :
    ∃ m, m < n ∧ HistStepN m G' v := by
  induction n generalizing G G' with
  | zero =>
    cases hn
    exact absurd hs (val_no_histStep hv)
  | succ k ih =>
    cases hn with
    | @succ _ _ Gmid _ s1 rest =>
      by_cases heq : G' = Gmid
      · subst heq; exact ⟨k, Nat.lt_succ_self k, rest⟩
      · obtain ⟨u, hu1, hu2⟩ := hist_strong_confluence hs s1 heq
        obtain ⟨m, hm, hmv⟩ := ih rest hu2
        exact ⟨m + 1, Nat.succ_lt_succ hm, .succ hu1 hmv⟩

/-- A `HistConfig` that reaches a value cannot also have an infinite reduction sequence. -/
theorem hist_no_term_and_div {G v : HistConfig}
    (hterm : HistSteps G v) (hv : IsVal v)
    (seq : Nat → HistConfig) (h0 : seq 0 = G)
    (hstep : ∀ i, HistStep (seq i) (seq (i + 1))) : False := by
  obtain ⟨n, hn⟩ := hterm.toStepN
  have haux : ∀ (n : Nat) (k : Nat), HistStepN n (seq k) v → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro k hk
      obtain ⟨m, hm, hmv⟩ := hist_diamond_length hk hv (hstep k)
      exact ih m hm (k + 1) hmv
  rw [← h0] at hn
  exact haux n 0 hn

/-! ## Section 7: Dynamic Relational Association System (`Assoc`) -/

/-- Set of heap locations. -/
abbrev LocSet := Loc → Prop

def LocEmpty : LocSet := fun _ => False
def LocSingle (ℓ : Loc) : LocSet := fun k => k = ℓ
def LocUnion (S₁ S₂ : LocSet) : LocSet := fun ℓ => S₁ ℓ ∨ S₂ ℓ
def LocSub (S₁ S₂ : LocSet) : Prop := ∀ ℓ, S₁ ℓ → S₂ ℓ
def LocDisj (S₁ S₂ : LocSet) : Prop := ∀ ℓ, ¬(S₁ ℓ ∧ S₂ ℓ)

theorem LocDisj.symm {S₁ S₂ : LocSet} (h : LocDisj S₁ S₂) : LocDisj S₂ S₁ :=
  fun ℓ ⟨h2, h1⟩ => h ℓ ⟨h1, h2⟩

theorem LocDisj.empty_left (S : LocSet) : LocDisj LocEmpty S :=
  fun _ ⟨h, _⟩ => h

theorem LocDisj.empty_right (S : LocSet) : LocDisj S LocEmpty :=
  fun _ ⟨_, h⟩ => h

theorem LocDisj.mono {S₁ S₁' S₂ S₂' : LocSet}
    (h1 : LocSub S₁' S₁) (h2 : LocSub S₂' S₂) (hd : LocDisj S₁ S₂) :
    LocDisj S₁' S₂' :=
  fun ℓ ⟨a, b⟩ => hd ℓ ⟨h1 ℓ a, h2 ℓ b⟩

theorem LocDisj.union_left {A B C : LocSet} (hAC : LocDisj A C) (hBC : LocDisj B C) :
    LocDisj (LocUnion A B) C := by
  intro ℓ ⟨hab, hc⟩
  rcases hab with ha | hb
  · exact hAC ℓ ⟨ha, hc⟩
  · exact hBC ℓ ⟨hb, hc⟩

theorem LocDisj.union_right {A B C : LocSet} (hAB : LocDisj A B) (hAC : LocDisj A C) :
    LocDisj A (LocUnion B C) :=
  (LocDisj.union_left hAB.symm hAC.symm).symm

/-- Set of borrow paths and prefix-independence between path sets. -/
abbrev PathSet := BorPath → Prop
def PathEmpty : PathSet := fun _ => False
def PathUnion (P₁ P₂ : PathSet) : PathSet := fun p => P₁ p ∨ P₂ p
def PathSub (P₁ P₂ : PathSet) : Prop := ∀ p, P₁ p → P₂ p
def PathDisj (P₁ P₂ : PathSet) : Prop := ∀ p q, P₁ p → P₂ q → BorPath.Indep p q

theorem PathDisj.symm {P₁ P₂ : PathSet} (h : PathDisj P₁ P₂) : PathDisj P₂ P₁ :=
  fun p q hp hq => (h q p hq hp).symm

theorem PathDisj.empty_left (P : PathSet) : PathDisj PathEmpty P :=
  fun _ _ h _ => False.elim h

theorem PathDisj.empty_right (P : PathSet) : PathDisj P PathEmpty :=
  fun _ _ _ h => False.elim h

theorem PathDisj.mono {P₁ P₁' P₂ P₂' : PathSet}
    (h1 : PathSub P₁' P₁) (h2 : PathSub P₂' P₂) (hd : PathDisj P₁ P₂) :
    PathDisj P₁' P₂' :=
  fun p q hp hq => hd p q (h1 p hp) (h2 q hq)

theorem PathDisj.union_left {A B C : PathSet} (hAC : PathDisj A C) (hBC : PathDisj B C) :
    PathDisj (PathUnion A B) C := by
  intro p q hp hq
  rcases hp with ha | hb
  · exact hAC p q ha hq
  · exact hBC p q hb hq

theorem PathDisj.union_right {A B C : PathSet} (hAB : PathDisj A B) (hAC : PathDisj A C) :
    PathDisj A (PathUnion B C) :=
  (PathDisj.union_left hAB.symm hAC.symm).symm

/-- Predicate asserting every entry in a history lies in a path budget `P`. -/
def HistIn (H : Hist) (P : PathSet) : Prop := ∀ e ∈ H, P e.1

theorem HistIn.nil (P : PathSet) : HistIn [] P := fun _ h => by cases h

theorem HistIn.append {H₁ H₂ : Hist} {P : PathSet}
    (h1 : HistIn H₁ P) (h2 : HistIn H₂ P) : HistIn (H₁ ++ H₂) P := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h

theorem HistIn.mono {H : Hist} {P₁ P₂ : PathSet} (h : HistIn H P₁) (hsub : PathSub P₁ P₂) :
    HistIn H P₂ :=
  fun e he => hsub e.1 (h e he)

theorem indepHist_of_pathDisj {H₁ H₂ : Hist} {P₁ P₂ : PathSet}
    (h1 : HistIn H₁ P₁) (h2 : HistIn H₂ P₂) (hd : PathDisj P₁ P₂) :
    IndepHist H₁ H₂ :=
  fun e₁ he₁ e₂ he₂ => hd e₁.1 e₂.1 (h1 e₁ he₁) (h2 e₂ he₂)

/-- Semantic equivalence of histories under `restore`. -/
def HistEquiv (H₁ H₂ : Hist) : Prop :=
  ∀ p v, restore H₁ p v = restore H₂ p v

theorem HistEquiv.refl (H : Hist) : HistEquiv H H := fun _ _ => rfl
theorem HistEquiv.symm {H₁ H₂ : Hist} (h : HistEquiv H₁ H₂) : HistEquiv H₂ H₁ :=
  fun p v => (h p v).symm
theorem HistEquiv.trans {H₁ H₂ H₃ : Hist} (h1 : HistEquiv H₁ H₂) (h2 : HistEquiv H₂ H₃) :
    HistEquiv H₁ H₃ :=
  fun p v => (h1 p v).trans (h2 p v)

theorem HistEquiv.append_left (Hpre : Hist) {H₁ H₂ : Hist} (h : HistEquiv H₁ H₂) :
    HistEquiv (Hpre ++ H₁) (Hpre ++ H₂) := by
  intro p v
  rw [restore_append, restore_append, h]

theorem HistEquiv.append_right {H₁ H₂ : Hist} (h : HistEquiv H₁ H₂) (Hpost : Hist) :
    HistEquiv (H₁ ++ Hpost) (H₂ ++ Hpost) := by
  intro p v
  rw [restore_append, restore_append, h]

theorem HistEquiv.par_insert_left (Hbase H₁ H₂ Δ : Hist) (hind : IndepHist Δ H₂) :
    HistEquiv (Hbase ++ (H₁ ++ Δ) ++ H₂) ((Hbase ++ H₁ ++ H₂) ++ Δ) := by
  intro p v
  calc
    restore (Hbase ++ (H₁ ++ Δ) ++ H₂) p v
      = restore (Δ ++ H₂) p (restore (Hbase ++ H₁) p v) := by
          simp only [List.append_assoc, restore_append]
    _ = restore (H₂ ++ Δ) p (restore (Hbase ++ H₁) p v) := restore_comm hind p _
    _ = restore ((Hbase ++ H₁ ++ H₂) ++ Δ) p v := by
          simp only [List.append_assoc, restore_append]

theorem HistEquiv.par_insert_right (Hbase H₁ H₂ Δ : Hist) :
    HistEquiv (Hbase ++ H₁ ++ (H₂ ++ Δ)) ((Hbase ++ H₁ ++ H₂) ++ Δ) := by
  intro p v
  simp only [List.append_assoc]

/-! ### Heap-data association (`CellAssoc`), reachability (`ReachLoc`), and path lookup (`PathAt`) -/

/-- Exact relational association for pure heap-storable values (`CellTy T`).
Independent of `World`: `S` is the exact tree of distinct heap locations owned by `vm`. -/
inductive CellAssoc (M : Heap) : LocSet → Expr → Expr → Ty → Prop where
  | unit : CellAssoc M LocEmpty .unit .unit .unit
  | nat (n : Nat) : CellAssoc M LocEmpty (.nat n) (.nat n) .nat
  | bool (b : Bool) : CellAssoc M LocEmpty (.bool b) (.bool b) .bool
  | pair {S₁ S₂ : LocSet} {a₁ a₂ b₁ b₂ : Expr} {T₁ T₂ : Ty} :
      LocDisj S₁ S₂ →
      CellAssoc M S₁ a₁ b₁ T₁ → CellAssoc M S₂ a₂ b₂ T₂ →
      CellAssoc M (LocUnion S₁ S₂) (.pair a₁ a₂) (.pair b₁ b₂) (.pair T₁ T₂)
  | ref {S_in : LocSet} {ℓ : Loc} {wm wh : Expr} {U : Ty} :
      M ℓ = some wm → ¬S_in ℓ →
      CellAssoc M S_in wm wh U →
      CellAssoc M (LocUnion (LocSingle ℓ) S_in) (.refLoc ℓ) (.refVal wh) (.ref U)

/-- Locations reachable from a mutative data/borrow value in heap `M`. -/
inductive ReachLoc (M : Heap) : Expr → Loc → Prop where
  | refHere (ℓ : Loc) : ReachLoc M (.refLoc ℓ) ℓ
  | refStep {ℓ ℓ' : Loc} {w : Expr} :
      M ℓ = some w → ReachLoc M w ℓ' → ReachLoc M (.refLoc ℓ) ℓ'
  | pairL {a b : Expr} {ℓ : Loc} : ReachLoc M a ℓ → ReachLoc M (.pair a b) ℓ
  | pairR {a b : Expr} {ℓ : Loc} : ReachLoc M b ℓ → ReachLoc M (.pair a b) ℓ
  | mutIn {L : List Lif} {w : Expr} {ℓ : Loc} : ReachLoc M w ℓ → ReachLoc M (.mutVal L w) ℓ

/-- Exact structural position `pTarget` of a subvalue `um` inside a mutative value `vm`
rooted at `pCur` under heap `M`. -/
inductive PathAt (M : Heap) : BorPath → Expr → BorPath → Expr → Prop where
  | here (p : BorPath) (v : Expr) : PathAt M p v p v
  | deref {p q : BorPath} {ℓ : Loc} {w u : Expr} :
      M ℓ = some w → PathAt M (.step p .deref) w q u → PathAt M p (.refLoc ℓ) q u
  | fst {p q : BorPath} {a b u : Expr} :
      PathAt M (.step p .fst) a q u → PathAt M p (.pair a b) q u
  | snd {p q : BorPath} {a b u : Expr} :
      PathAt M (.step p .snd) b q u → PathAt M p (.pair a b) q u
  | mutWrap {p q : BorPath} {L : List Lif} {w u : Expr} :
      PathAt M p w q u → PathAt M p (.mutVal L w) q u

theorem CellAssoc.isVal_mut {M S vm vh T} (h : CellAssoc M S vm vh T) : IsVal vm := by
  induction h with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair _ _ _ ih1 ih2 => exact .pair ih1 ih2
  | ref _ _ _ => exact .refLoc _

theorem CellAssoc.isVal_hist {M S vm vh T} (h : CellAssoc M S vm vh T) : IsVal vh := by
  induction h with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair _ _ _ ih1 ih2 => exact .pair ih1 ih2
  | ref _ _ _ ih => exact .refVal ih

theorem CellAssoc.toCellVal {M S vm vh T} (h : CellAssoc M S vm vh T) :
    ∃ cv, vh.toCellVal? = some cv := by
  induction h with
  | unit => exact ⟨.unit, rfl⟩
  | nat n => exact ⟨.nat n, rfl⟩
  | bool b => exact ⟨.bool b, rfl⟩
  | pair _ _ _ ih1 ih2 =>
    obtain ⟨c1, hc1⟩ := ih1
    obtain ⟨c2, hc2⟩ := ih2
    exact ⟨.pair c1 c2, by simp [Expr.toCellVal?, hc1, hc2]⟩
  | ref _ _ _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨.refVal c, by simp [Expr.toCellVal?, hc]⟩

theorem CellAssoc.cellTy {M S vm vh T} (h : CellAssoc M S vm vh T) : CellTy T := by
  induction h with
  | unit => exact .unit
  | nat _ => exact .nat
  | bool _ => exact .bool
  | pair _ _ _ ih1 ih2 => exact .pair ih1 ih2
  | ref _ _ _ ih => exact .ref ih

theorem CellAssoc.introLifs_empty {M S vm vh T} (h : CellAssoc M S vm vh T) :
    introLifs vm = [] ∧ introLifs vh = [] := by
  induction h with
  | unit | nat _ | bool _ => exact ⟨rfl, rfl⟩
  | pair _ _ _ ih1 ih2 => simp [introLifs, ih1.1, ih1.2, ih2.1, ih2.2]
  | ref _ _ _ ih => simp [introLifs, ih.2]

theorem CellAssoc.in_dom {M S vm vh T} (h : CellAssoc M S vm vh T) :
    ∀ ℓ, S ℓ → ∃ w, M ℓ = some w := by
  induction h with
  | unit | nat _ | bool _ => intro _ h; cases h
  | pair _ _ _ ih1 ih2 =>
    intro ℓ h
    rcases h with h1 | h2
    · exact ih1 ℓ h1
    · exact ih2 ℓ h2
  | ref hm _ _ ih =>
    intro ℓ h
    rcases h with rfl | hin
    · exact ⟨_, hm⟩
    · exact ih ℓ hin

theorem CellAssoc.reachLoc_iff {M S vm vh T} (h : CellAssoc M S vm vh T) :
    ∀ ℓ, S ℓ ↔ ReachLoc M vm ℓ := by
  induction h with
  | unit | nat _ | bool _ =>
    intro ℓ; constructor
    · intro h; cases h
    · intro h; cases h
  | pair _ _ _ ih1 ih2 =>
    intro ℓ; constructor
    · intro h
      rcases h with h1 | h2
      · exact .pairL ((ih1 ℓ).mp h1)
      · exact .pairR ((ih2 ℓ).mp h2)
    · intro h
      cases h with
      | pairL h1 => exact Or.inl ((ih1 ℓ).mpr h1)
      | pairR h2 => exact Or.inr ((ih2 ℓ).mpr h2)
  | ref hm _ _ ih =>
    intro ℓ; constructor
    · intro h
      rcases h with rfl | hin
      · exact .refHere _
      · exact .refStep hm ((ih ℓ).mp hin)
    · intro h
      cases h with
      | refHere => exact Or.inl rfl
      | refStep hm' h' =>
        rw [hm] at hm'
        cases hm'
        exact Or.inr ((ih ℓ).mpr h')

theorem CellAssoc.frame_agree {M M' S vm vh T} (h : CellAssoc M S vm vh T)
    (hagree : ∀ ℓ, S ℓ → M' ℓ = M ℓ) : CellAssoc M' S vm vh T := by
  induction h with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair hd _ _ ih1 ih2 =>
    exact .pair hd (ih1 (fun ℓ h => hagree ℓ (Or.inl h)))
                   (ih2 (fun ℓ h => hagree ℓ (Or.inr h)))
  | ref hm hnot _ ih =>
    exact .ref (by rw [hagree _ (Or.inl rfl), hm]) hnot
      (ih (fun ℓ h => hagree ℓ (Or.inr h)))

theorem CellAssoc.frame_update {M S vm vh T} (h : CellAssoc M S vm vh T)
    {ℓ : Loc} (hnot : ¬S ℓ) (w : Expr) : CellAssoc (M.update ℓ w) S vm vh T :=
  h.frame_agree (fun k hk => by
    have hne : k ≠ ℓ := fun heq => hnot (heq ▸ hk)
    simp [Heap.update, hne])

theorem CellAssoc.frame_erase {M S vm vh T} (h : CellAssoc M S vm vh T)
    {ℓ : Loc} (hnot : ¬S ℓ) : CellAssoc (M.erase ℓ) S vm vh T :=
  h.frame_agree (fun k hk => by
    have hne : k ≠ ℓ := fun heq => hnot (heq ▸ hk)
    simp [Heap.erase, hne])

theorem CellAssoc.baseTy_eq {M S vm vh T} (hb : BaseTy T) (h : CellAssoc M S vm vh T) :
    vm = vh ∧ ∀ ℓ, ¬S ℓ := by
  cases hb <;> cases h <;> exact ⟨rfl, fun _ h => h⟩

theorem CellAssoc.unique {M S₁ S₂ vm vh₁ vh₂ T}
    (h1 : CellAssoc M S₁ vm vh₁ T) (h2 : CellAssoc M S₂ vm vh₂ T) :
    (∀ ℓ, S₁ ℓ ↔ S₂ ℓ) ∧ vh₁ = vh₂ := by
  induction h1 generalizing S₂ vh₂ with
  | unit => cases h2; exact ⟨fun _ => Iff.rfl, rfl⟩
  | nat n => cases h2; exact ⟨fun _ => Iff.rfl, rfl⟩
  | bool b => cases h2; exact ⟨fun _ => Iff.rfl, rfl⟩
  | pair _ _ _ ih1 ih2 =>
    cases h2 with
    | pair _ h2a h2b =>
      obtain ⟨hs1, hv1⟩ := ih1 h2a
      obtain ⟨hs2, hv2⟩ := ih2 h2b
      refine ⟨fun ℓ => ?_, by rw [hv1, hv2]⟩
      simp only [LocUnion, hs1 ℓ, hs2 ℓ]
  | ref hm _ _ ih =>
    cases h2 with
    | ref hm' _ h2in =>
      rw [hm] at hm'
      cases hm'
      obtain ⟨hsin, hvin⟩ := ih h2in
      refine ⟨fun ℓ => ?_, by rw [hvin]⟩
      simp only [LocUnion, LocSingle, hsin ℓ]

theorem CellAssoc.ty_unique {M S₁ S₂ vm vh₁ vh₂ T₁ T₂}
    (h1 : CellAssoc M S₁ vm vh₁ T₁) (h2 : CellAssoc M S₂ vm vh₂ T₂) : T₁ = T₂ := by
  induction h1 generalizing S₂ vh₂ T₂ with
  | unit => cases h2; rfl
  | nat _ => cases h2; rfl
  | bool _ => cases h2; rfl
  | pair _ _ _ ih1 ih2 =>
    cases h2 with
    | pair _ ha hb => rw [ih1 ha, ih2 hb]
  | ref hm _ _ ih =>
    cases h2 with
    | ref hm' _ hin =>
      rw [hm] at hm'; cases hm'
      rw [ih hin]

theorem CellAssoc.eq_set {M S₁ S₂ vm vh T} (h : CellAssoc M S₁ vm vh T)
    (heq : ∀ ℓ, S₁ ℓ ↔ S₂ ℓ) : CellAssoc M S₂ vm vh T := by
  have hs : S₁ = S₂ := funext fun ℓ => propext (heq ℓ)
  exact hs ▸ h

theorem PathAt.prefix {M pCur vm pTarget um} (h : PathAt M pCur vm pTarget um) :
    BorPath.Prefix pCur pTarget := by
  induction h with
  | here => exact .refl _
  | deref _ _ ih => exact BorPath.Prefix.trans (.step .deref (.refl _)) ih
  | fst _ ih => exact BorPath.Prefix.trans (.step .fst (.refl _)) ih
  | snd _ ih => exact BorPath.Prefix.trans (.step .snd (.refl _)) ih
  | mutWrap _ ih => exact ih

theorem PathAt.trans {M p q r v u w} (h1 : PathAt M p v q u) (h2 : PathAt M q u r w) :
    PathAt M p v r w := by
  induction h1 with
  | here => exact h2
  | deref hm _ ih => exact .deref hm (ih h2)
  | fst _ ih => exact .fst (ih h2)
  | snd _ ih => exact .snd (ih h2)
  | mutWrap _ ih => exact .mutWrap (ih h2)

theorem PathAt.step_deref {M p q v ℓ w} (h : PathAt M p v q (.refLoc ℓ)) (hm : M ℓ = some w) :
    PathAt M p v (.step q .deref) w :=
  h.trans (.deref hm (.here _ _))

theorem PathAt.step_fst {M p q v a b} (h : PathAt M p v q (.pair a b)) :
    PathAt M p v (.step q .fst) a :=
  h.trans (.fst (.here _ _))

theorem PathAt.step_snd {M p q v a b} (h : PathAt M p v q (.pair a b)) :
    PathAt M p v (.step q .snd) b :=
  h.trans (.snd (.here _ _))

theorem PathAt.step_mutWrap {M p q v L w} (h : PathAt M p v q (.mutVal L w)) :
    PathAt M p v q w :=
  h.trans (.mutWrap (.here _ _))

theorem PathAt.reach_loc {M p q v ℓ} (h : PathAt M p v q (.refLoc ℓ)) :
    ReachLoc M v ℓ := by
  generalize hu : Expr.refLoc ℓ = u at h
  induction h with
  | here => subst hu; exact .refHere ℓ
  | deref hm _ ih => exact .refStep hm (ih hu)
  | fst _ ih => exact .pairL (ih hu)
  | snd _ ih => exact .pairR (ih hu)
  | mutWrap _ ih => exact .mutIn (ih hu)

theorem PathAt.frame_agree {M M' p q v u} (h : PathAt M p v q u)
    (hagree : ∀ ℓ, ReachLoc M v ℓ → M' ℓ = M ℓ) : PathAt M' p v q u := by
  induction h with
  | here => exact .here _ _
  | deref hm _ ih =>
    exact .deref (by rw [hagree _ (.refHere _), hm])
      (ih (fun ℓ hℓ => hagree ℓ (.refStep hm hℓ)))
  | fst _ ih => exact .fst (ih (fun ℓ hℓ => hagree ℓ (.pairL hℓ)))
  | snd _ ih => exact .snd (ih (fun ℓ hℓ => hagree ℓ (.pairR hℓ)))
  | mutWrap _ ih => exact .mutWrap (ih (fun ℓ hℓ => hagree ℓ (.mutIn hℓ)))

theorem ReachLoc.frame_agree {M M' v ℓ} (h : ReachLoc M v ℓ)
    (hagree : ∀ k, ReachLoc M v k → M' k = M k) : ReachLoc M' v ℓ := by
  induction h with
  | refHere => exact .refHere _
  | refStep hm _ ih =>
    exact .refStep (by rw [hagree _ (.refHere _), hm])
      (ih (fun k hk => hagree k (.refStep hm hk)))
  | pairL _ ih => exact .pairL (ih (fun k hk => hagree k (.pairL hk)))
  | pairR _ ih => exact .pairR (ih (fun k hk => hagree k (.pairR hk)))
  | mutIn _ ih => exact .mutIn (ih (fun k hk => hagree k (.mutIn hk)))

/-- Extracting the exact sub-reference at `PathAt M pCur vm pTarget (.refLoc ℓ)` from `CellAssoc`. -/
theorem CellAssoc.path_sub_ref {M S vm vh T pCur pTarget ℓ}
    (hc : CellAssoc M S vm vh T) (hp : PathAt M pCur vm pTarget (.refLoc ℓ)) :
    S ℓ ∧ ∃ U S_old wm wh,
      M ℓ = some wm ∧ LocSub S_old S ∧ ¬S_old ℓ ∧ CellAssoc M S_old wm wh U := by
  generalize hu : Expr.refLoc ℓ = u at hp
  induction hc generalizing pCur pTarget with
  | unit | nat _ | bool _ =>
    cases hp; cases hu
  | pair hd h1 h2 ih1 ih2 =>
    cases hp with
    | here => cases hu
    | fst hp1 =>
      obtain ⟨hℓ, U, Sold, wm, wh, hm, hsub, hnot, hca⟩ := ih1 hp1
      exact ⟨Or.inl hℓ, U, Sold, wm, wh, hm, fun k hk => Or.inl (hsub k hk), hnot, hca⟩
    | snd hp2 =>
      obtain ⟨hℓ, U, Sold, wm, wh, hm, hsub, hnot, hca⟩ := ih2 hp2
      exact ⟨Or.inr hℓ, U, Sold, wm, wh, hm, fun k hk => Or.inr (hsub k hk), hnot, hca⟩
  | ref hm₀ hnot₀ hin ih =>
    cases hp with
    | here =>
      cases hu
      exact ⟨Or.inl rfl, _, _, _, _, hm₀, fun k hk => Or.inr hk, hnot₀, hin⟩
    | deref hm' hpin =>
      rw [hm₀] at hm'; cases hm'
      obtain ⟨hℓ, U, Sold, wm, wh, hm, hsub, hnot, hca⟩ := ih hpin
      exact ⟨Or.inr hℓ, U, Sold, wm, wh, hm, fun k hk => Or.inr (hsub k hk), hnot, hca⟩

/-- Exact updated location set after replacing the contents of `ℓ` (from `S_old` to `S_new`). -/
def updateOwned (ℓ : Loc) (S_old S_new S : LocSet) : LocSet :=
  fun k => (S k ∧ ¬S_old k) ∨ (S ℓ ∧ S_new k)

theorem updateOwned_of_not_mem {ℓ : Loc} {S_old S_new S : LocSet}
    (hnot : ¬S ℓ) (hdisjOld : LocDisj S S_old) :
    ∀ k, updateOwned ℓ S_old S_new S k ↔ S k := by
  intro k
  constructor
  · rintro (⟨hk, _⟩ | ⟨hℓ, _⟩)
    · exact hk
    · exact absurd hℓ hnot
  · intro hk
    exact Or.inl ⟨hk, fun ho => hdisjOld k ⟨hk, ho⟩⟩

theorem updateOwned_disj {ℓ : Loc} {S_old S_new S₁ S₂ : LocSet}
    (hd12 : LocDisj S₁ S₂) (hdn1 : LocDisj S_new S₁) (hdn2 : LocDisj S_new S₂) :
    LocDisj (updateOwned ℓ S_old S_new S₁) (updateOwned ℓ S_old S_new S₂) := by
  intro k ⟨h1, h2⟩
  rcases h1 with ⟨a1, _⟩ | ⟨l1, n1⟩
  · rcases h2 with ⟨a2, _⟩ | ⟨_, n2⟩
    · exact hd12 k ⟨a1, a2⟩
    · exact hdn1 k ⟨n2, a1⟩
  · rcases h2 with ⟨a2, _⟩ | ⟨l2, _⟩
    · exact hdn2 k ⟨n1, a2⟩
    · exact hd12 ℓ ⟨l1, l2⟩

theorem updateOwned_union {ℓ : Loc} {S_old S_new S₁ S₂ : LocSet} :
    ∀ k, updateOwned ℓ S_old S_new (LocUnion S₁ S₂) k ↔
      LocUnion (updateOwned ℓ S_old S_new S₁) (updateOwned ℓ S_old S_new S₂) k := by
  intro k
  constructor
  · rintro (⟨h1 | h2, hno⟩ | ⟨l1 | l2, hn⟩)
    · exact Or.inl (Or.inl ⟨h1, hno⟩)
    · exact Or.inr (Or.inl ⟨h2, hno⟩)
    · exact Or.inl (Or.inr ⟨l1, hn⟩)
    · exact Or.inr (Or.inr ⟨l2, hn⟩)
  · rintro ((⟨h1, hno⟩ | ⟨l1, hn⟩) | (⟨h2, hno⟩ | ⟨l2, hn⟩))
    · exact Or.inl ⟨Or.inl h1, hno⟩
    · exact Or.inr ⟨Or.inl l1, hn⟩
    · exact Or.inl ⟨Or.inr h2, hno⟩
    · exact Or.inr ⟨Or.inr l2, hn⟩

/-- **Crown Jewel Lemma**: updating `M ℓ` from `vmOld` (owning `S_old`) to `vmNew`
(owning `S_new`) matches `restoreOne pTarget cvNew pCur` on `CellAssoc`, transforming
the owned set cleanly via `updateOwned ℓ S_old S_new S`. -/
theorem CellAssoc.update_at_path {M S vm vh T pCur pTarget ℓ U S_old S_new vmOld vhOld vmNew cvNew}
    (hc : CellAssoc M S vm vh T)
    (hp : PathAt M pCur vm pTarget (.refLoc ℓ))
    (hmOld : M ℓ = some vmOld)
    (hOld : CellAssoc M S_old vmOld vhOld U)
    (hNew : CellAssoc M S_new vmNew cvNew.toExpr U)
    (hdisjNew : LocDisj S_new S) :
    CellAssoc (M.update ℓ vmNew) (updateOwned ℓ S_old S_new S)
      vm (restoreOne pTarget cvNew pCur vh) T := by
  generalize hu : Expr.refLoc ℓ = u at hp
  induction hc generalizing pCur pTarget with
  | unit | nat _ | bool _ =>
    cases hp; cases hu
  | @pair S₁ S₂ a₁ a₂ b₁ b₂ T₁ T₂ hd h1 h2 ih1 ih2 =>
    cases hp with
    | here => cases hu
    | fst hp1 =>
      have hℓ1 : S₁ ℓ := (h1.path_sub_ref (hu ▸ hp1)).1
      have hnotℓ2 : ¬S₂ ℓ := fun h => hd ℓ ⟨hℓ1, h⟩
      have hsub1 : LocSub S_old S₁ := by
        obtain ⟨_, U', Sold', wm', wh', hm', hsub', _, hca'⟩ := h1.path_sub_ref (hu ▸ hp1)
        rw [hmOld] at hm'; cases hm'
        -- wait: U and U' match because wm' = vmOld; prove S_old = Sold' via ReachLoc!
        intro k hk
        have hr := (hOld.reachLoc_iff k).mp hk
        exact hsub' k ((hca'.reachLoc_iff k).mpr hr)
      have hdisjOld2 : LocDisj S₂ S_old := LocDisj.mono (fun _ h => h) hsub1 hd.symm
      have hdisjNew1 : LocDisj S_new S₁ := fun k ⟨hn, h1k⟩ => hdisjNew k ⟨hn, Or.inl h1k⟩
      have hdisjNew2 : LocDisj S_new S₂ := fun k ⟨hn, h2k⟩ => hdisjNew k ⟨hn, Or.inr h2k⟩
      have hL := ih1 hdisjNew1 hp1
      have hR : CellAssoc (M.update ℓ vmNew) S₂ a₂ b₂ T₂ := h2.frame_update hnotℓ2 vmNew
      have hR' : CellAssoc (M.update ℓ vmNew) (updateOwned ℓ S_old S_new S₂) a₂ b₂ T₂ :=
        hR.eq_set (fun k => (updateOwned_of_not_mem hnotℓ2 hdisjOld2 k).symm)
      have hnotSnd : ¬BorPath.Prefix (.step pCur .snd) pTarget := by
        intro hsnd
        exact BorPath.Prefix.disjoint_siblings (by decide) hp1.prefix hsnd
      unfold restoreOne
      rw [restoreOne_irrel hnotSnd]
      exact (CellAssoc.pair (updateOwned_disj hd hdisjNew1 hdisjNew2) hL hR').eq_set
        (fun k => (updateOwned_union k).symm)
    | snd hp2 =>
      have hℓ2 : S₂ ℓ := (h2.path_sub_ref (hu ▸ hp2)).1
      have hnotℓ1 : ¬S₁ ℓ := fun h => hd ℓ ⟨h, hℓ2⟩
      have hsub2 : LocSub S_old S₂ := by
        obtain ⟨_, U', Sold', wm', wh', hm', hsub', _, hca'⟩ := h2.path_sub_ref (hu ▸ hp2)
        rw [hmOld] at hm'; cases hm'
        intro k hk
        have hr := (hOld.reachLoc_iff k).mp hk
        exact hsub' k ((hca'.reachLoc_iff k).mpr hr)
      have hdisjOld1 : LocDisj S₁ S_old := LocDisj.mono (fun _ h => h) hsub2 hd
      have hdisjNew1 : LocDisj S_new S₁ := fun k ⟨hn, h1k⟩ => hdisjNew k ⟨hn, Or.inl h1k⟩
      have hdisjNew2 : LocDisj S_new S₂ := fun k ⟨hn, h2k⟩ => hdisjNew k ⟨hn, Or.inr h2k⟩
      have hR := ih2 hdisjNew2 hp2
      have hL : CellAssoc (M.update ℓ vmNew) S₁ a₁ b₁ T₁ := h1.frame_update hnotℓ1 vmNew
      have hL' : CellAssoc (M.update ℓ vmNew) (updateOwned ℓ S_old S_new S₁) a₁ b₁ T₁ :=
        hL.eq_set (fun k => (updateOwned_of_not_mem hnotℓ1 hdisjOld1 k).symm)
      have hnotFst : ¬BorPath.Prefix (.step pCur .fst) pTarget := by
        intro hfst
        exact BorPath.Prefix.disjoint_siblings (by decide) hfst hp2.prefix
      unfold restoreOne
      rw [restoreOne_irrel hnotFst]
      exact (CellAssoc.pair (updateOwned_disj hd hdisjNew1 hdisjNew2) hL' hR).eq_set
        (fun k => (updateOwned_union k).symm)
  | @ref S_in ℓ₀ wm₀ wh₀ U₀ hm₀ hnot₀ hin ih =>
    cases hp with
    | here =>
      cases hu
      rw [hm₀] at hmOld; cases hmOld
      have hS_eq : ∀ k, S_old k ↔ S_in k := fun k =>
        (hOld.reachLoc_iff k).trans (hin.reachLoc_iff k).symm
      have hnotNew : ¬S_new ℓ := fun h => hdisjNew ℓ ⟨h, Or.inl rfl⟩
      have hUeq : U₀ = U := CellAssoc.ty_unique hin hOld
      subst hUeq
      unfold restoreOne
      simp only [ite_true]
      refine (CellAssoc.ref (by simp [Heap.update]) hnotNew (hNew.frame_update hnotNew vmNew)).eq_set ?_
      intro k
      constructor
      · rintro (rfl | hnk)
        · exact Or.inl ⟨Or.inl rfl, fun ho => hnot₀ ((hS_eq k).mp ho)⟩
        · exact Or.inr ⟨Or.inl rfl, hnk⟩
      · rintro (⟨rfl | hink, hno⟩ | ⟨_, hnk⟩)
        · exact Or.inl rfl
        · exact absurd ((hS_eq k).mpr hink) hno
        · exact Or.inr hnk
    | deref hm' hpin =>
      rw [hm₀] at hm'; cases hm'
      have hℓin : S_in ℓ := (hin.path_sub_ref (hu ▸ hpin)).1
      have hneℓ : ℓ₀ ≠ ℓ := fun heq => hnot₀ (heq ▸ hℓin)
      have hsubIn : LocSub S_old S_in := by
        obtain ⟨_, U', Sold', wm', wh', hm'', hsub', _, hca'⟩ := hin.path_sub_ref (hu ▸ hpin)
        rw [hmOld] at hm''; cases hm''
        intro k hk
        exact hsub' k ((hca'.reachLoc_iff k).mpr ((hOld.reachLoc_iff k).mp hk))
      have hnotOld0 : ¬S_old ℓ₀ := fun ho => hnot₀ (hsubIn ℓ₀ ho)
      have hnotNew0 : ¬S_new ℓ₀ := fun hn => hdisjNew ℓ₀ ⟨hn, Or.inl rfl⟩
      have hdisjNewIn : LocDisj S_new S_in := fun k ⟨hn, hi⟩ => hdisjNew k ⟨hn, Or.inr hi⟩
      have hRec := ih hdisjNewIn hpin
      have hneP : pCur ≠ pTarget := by
        intro heq; subst heq
        exact BorPath.Prefix.not_step_left hpin.prefix
      unfold restoreOne
      rw [ite_eq_right_iff.mpr (fun h => absurd h hneP)]
      have hnotUpd0 : ¬updateOwned ℓ S_old S_new S_in ℓ₀ := by
        rintro (⟨hi, _⟩ | ⟨_, hn⟩)
        · exact hnot₀ hi
        · exact hnotNew0 hn
      refine (CellAssoc.ref (by simp [Heap.update, hneℓ, hm₀]) hnotUpd0 hRec).eq_set ?_
      intro k
      constructor
      · rintro (rfl | (⟨hi, hno⟩ | ⟨hℓ, hn⟩))
        · exact Or.inl ⟨Or.inl rfl, hnotOld0⟩
        · exact Or.inl ⟨Or.inr hi, hno⟩
        · exact Or.inr ⟨Or.inr hℓ, hn⟩
      · rintro (⟨rfl | hi, hno⟩ | ⟨hℓ0 | hℓ, hn⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hi, hno⟩)
        · exact absurd hℓ0.symm hneℓ
        · exact Or.inr (Or.inr ⟨hℓ, hn⟩)

/-! ### Skeleton association (`SkelAssoc`), global borrow world (`World`), and borrow association -/

def ClosedExpr (e : Expr) : Prop := ∀ k v, subst k v e = e

theorem CellVal.toExpr_closed (cv : CellVal) : ClosedExpr cv.toExpr := by
  intro k v
  induction cv with
  | unit | nat _ | bool _ => rfl
  | pair _ _ i1 i2 => simp [CellVal.toExpr, subst, i1, i2]
  | refVal _ i => simp [CellVal.toExpr, subst, i]

def CellVal.restoreOne (pUpd : BorPath) (vUpd : CellVal) (pCur : BorPath) : CellVal → CellVal
  | .refVal inner =>
    if pCur = pUpd then .refVal vUpd
    else .refVal (CellVal.restoreOne pUpd vUpd (.step pCur .deref) inner)
  | .pair a b =>
    .pair (CellVal.restoreOne pUpd vUpd (.step pCur .fst) a)
          (CellVal.restoreOne pUpd vUpd (.step pCur .snd) b)
  | other => other

theorem CellVal.restoreOne_toExpr (pUpd : BorPath) (vUpd : CellVal) (pCur : BorPath) (cv : CellVal) :
    PureBorrow.restoreOne pUpd vUpd pCur cv.toExpr =
      (CellVal.restoreOne pUpd vUpd pCur cv).toExpr := by
  induction cv generalizing pCur with
  | unit | nat _ | bool _ => rfl
  | pair a b iha ihb =>
    simp [CellVal.toExpr, PureBorrow.restoreOne, CellVal.restoreOne, iha, ihb]
  | refVal inner ih =>
    unfold CellVal.toExpr PureBorrow.restoreOne CellVal.restoreOne
    split
    · rfl
    · simp [ih]

/-- Skeleton association for dead (expired-lifetime) `Mut` and `Share` values.
Independent of heap `M` and world `W`: dead references need not remain allocated. -/
inductive SkelAssoc : Expr → Expr → Ty → Prop where
  | unit : SkelAssoc .unit .unit .unit
  | nat (n : Nat) : SkelAssoc (.nat n) (.nat n) .nat
  | bool (b : Bool) : SkelAssoc (.bool b) (.bool b) .bool
  | pair {a₁ a₂ b₁ b₂ : Expr} {T₁ T₂ : Ty} :
      SkelAssoc a₁ b₁ T₁ → SkelAssoc a₂ b₂ T₂ → SkelAssoc (.pair a₁ a₂) (.pair b₁ b₂) (.pair T₁ T₂)
  | ref {ℓ : Loc} {cv : CellVal} {T : Ty} :
      SkelAssoc (.refLoc ℓ) (.refVal cv.toExpr) (.ref T)
  | mutL {ps : List BorPath} {L : List Lif} {a b : Expr} {T : Ty} :
      SkelAssoc a b T → SkelAssoc (.mutVal L a) (.mutValH ps L b) (.mutL L T)
  | shareL {L : List Lif} {a b : Expr} {T : Ty} :
      SkelAssoc a b T → SkelAssoc (.shareVal L a) (.shareValH L b) (.shareL L T)
  | endL {α : Lif} {H : Hist} :
      SkelAssoc (.endTok α) (.endTokH α H) (.endL α)

theorem SkelAssoc.isVal {vm vh T} (h : SkelAssoc vm vh T) : IsVal vm ∧ IsVal vh := by
  induction h with
  | unit => exact ⟨.unit, .unit⟩
  | nat n => exact ⟨.nat n, .nat n⟩
  | bool b => exact ⟨.bool b, .bool b⟩
  | pair _ _ ih1 ih2 => exact ⟨.pair ih1.1 ih2.1, .pair ih1.2 ih2.2⟩
  | ref => exact ⟨.refLoc _, .refVal (CellVal.toExpr_isVal _)⟩
  | mutL _ ih => exact ⟨.mutVal _ ih.1, .mutValH _ _ ih.2⟩
  | shareL _ ih => exact ⟨.shareVal _ ih.1, .shareValH _ ih.2⟩
  | endL => exact ⟨.endTok _, .endTokH _ _⟩

theorem SkelAssoc.closed {vm vh T} (h : SkelAssoc vm vh T) :
    ClosedExpr vm ∧ ClosedExpr vh := by
  induction h with
  | unit | nat _ | bool _ | endL => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | pair _ _ ih1 ih2 =>
    exact ⟨fun k v => by simp [subst, ih1.1 k v, ih2.1 k v],
           fun k v => by simp [subst, ih1.2 k v, ih2.2 k v]⟩
  | ref =>
    exact ⟨fun _ _ => rfl, fun k v => by simp [subst, CellVal.toExpr_closed _ k v]⟩
  | mutL _ ih =>
    exact ⟨fun k v => by simp [subst, ih.1 k v], fun k v => by simp [subst, ih.2 k v]⟩
  | shareL _ ih =>
    exact ⟨fun k v => by simp [subst, ih.1 k v], fun k v => by simp [subst, ih.2 k v]⟩

theorem SkelAssoc.baseTy_eq {vm vh T} (hb : BaseTy T) (h : SkelAssoc vm vh T) : vm = vh := by
  cases hb <;> cases h <;> rfl

theorem CellAssoc.toSkel {M S vm vh T} (h : CellAssoc M S vm vh T) : SkelAssoc vm vh T := by
  induction h with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair _ _ _ ih1 ih2 => exact .pair ih1 ih2
  | ref _ _ hin =>
    obtain ⟨cv, hcv⟩ := hin.toCellVal
    rw [Expr.toCellVal?_eq_some hcv]
    exact .ref

theorem SkelAssoc.restoreOne_pres {vm vh T} (h : SkelAssoc vm vh T)
    (pUpd : BorPath) (vUpd : CellVal) (pCur : BorPath) :
    SkelAssoc vm (PureBorrow.restoreOne pUpd vUpd pCur vh) T := by
  induction h generalizing pCur with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair _ _ ih1 ih2 => exact .pair (ih1 _) (ih2 _)
  | ref =>
    unfold PureBorrow.restoreOne
    split
    · exact .ref
    · rw [CellVal.restoreOne_toExpr]; exact .ref
  | mutL _ ih => exact .mutL (ih pCur)
  | shareL _ _ => exact .shareL ‹_›
  | endL => exact .endL

theorem SkelAssoc.restore_pres {vm vh T} (h : SkelAssoc vm vh T) (H : Hist) (pCur : BorPath) :
    SkelAssoc vm (restore H pCur vh) T := by
  induction H generalizing vh with
  | nil => exact h
  | cons hd tl ih => exact ih (h.restoreOne_pres hd.1 hd.2 pCur)

/-- State of a lifetime in the global borrow world. -/
inductive LifState where
  | unused
  | live (H : Hist) (nextBor : Nat)
  | dead (H : Hist)

/-- Recorded snapshot of an active/ended borrow in the global world. -/
structure BorEntry where
  lif : Lif
  origMut : Expr
  origHist : Expr
  ty : Ty
  reclaimed : Bool
  birth : Nat

/-- Global ghost world summarizing lifetimes and recorded borrows of a configuration. -/
structure World where
  lifs : Lif → LifState
  bors : BorId → Option BorEntry
  nextBirth : Nat

namespace World

def empty : World := ⟨fun _ => .unused, fun _ => none, 0⟩

def setLif (W : World) (α : Lif) (st : LifState) : World :=
  ⟨fun β => if β = α then st else W.lifs β, W.bors, W.nextBirth⟩

def setBor (W : World) (δ : BorId) (entry : BorEntry) : World :=
  ⟨W.lifs, fun δ' => if δ' = δ then some entry else W.bors δ', W.nextBirth⟩

def addBor (W : World) (δ : BorId) (entry : BorEntry) : World :=
  ⟨W.lifs, fun δ' => if δ' = δ then some entry else W.bors δ', W.nextBirth + 1⟩

def histOf (W : World) (α : Lif) : Hist :=
  match W.lifs α with
  | .unused => []
  | .live H _ => H
  | .dead H => H

def killLif (W : World) (α : Lif) : World :=
  W.setLif α (.dead (W.histOf α))

def isLive (W : World) (α : Lif) : Prop :=
  ∃ H k, W.lifs α = .live H k

def isDead (W : World) (α : Lif) : Prop :=
  ∃ H, W.lifs α = .dead H

def allLive (W : World) (L : List Lif) : Prop :=
  ∀ α ∈ L, W.isLive α

def someDead (W : World) (L : List Lif) : Prop :=
  ∃ α ∈ L, W.isDead α

end World

/-- Locations live-reachable from a mutative value in `(M, W)`: only descends into
`mutVal L w` when all lifetimes in `L` are currently live. -/
inductive ReachLocW (M : Heap) (W : World) : Expr → Loc → Prop where
  | refHere (ℓ : Loc) : ReachLocW M W (.refLoc ℓ) ℓ
  | refStep {ℓ ℓ' : Loc} {w : Expr} :
      M ℓ = some w → ReachLocW M W w ℓ' → ReachLocW M W (.refLoc ℓ) ℓ'
  | pairL {a b : Expr} {ℓ : Loc} : ReachLocW M W a ℓ → ReachLocW M W (.pair a b) ℓ
  | pairR {a b : Expr} {ℓ : Loc} : ReachLocW M W b ℓ → ReachLocW M W (.pair a b) ℓ
  | mutIn {L : List Lif} {w : Expr} {ℓ : Loc} :
      W.allLive L → ReachLocW M W w ℓ → ReachLocW M W (.mutVal L w) ℓ

/-- Live path lookup inside `(M, W)`: enters `mutVal L w` only when `W.allLive L`. -/
inductive PathAtW (M : Heap) (W : World) : BorPath → Expr → BorPath → Expr → Prop where
  | here (p : BorPath) (v : Expr) : PathAtW M W p v p v
  | deref {p q : BorPath} {ℓ : Loc} {w u : Expr} :
      M ℓ = some w → PathAtW M W (.step p .deref) w q u → PathAtW M W p (.refLoc ℓ) q u
  | fst {p q : BorPath} {a b u : Expr} :
      PathAtW M W (.step p .fst) a q u → PathAtW M W p (.pair a b) q u
  | snd {p q : BorPath} {a b u : Expr} :
      PathAtW M W (.step p .snd) b q u → PathAtW M W p (.pair a b) q u
  | mutWrap {p q : BorPath} {L : List Lif} {w u : Expr} :
      W.allLive L → PathAtW M W p w q u → PathAtW M W p (.mutVal L w) q u

theorem PathAtW.toPathAt {M W p v q u} (h : PathAtW M W p v q u) : PathAt M p v q u := by
  induction h with
  | here => exact .here _ _
  | deref hm _ ih => exact .deref hm ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | mutWrap _ _ ih => exact .mutWrap ih

theorem PathAtW.prefix {M W p v q u} (h : PathAtW M W p v q u) : BorPath.Prefix p q :=
  h.toPathAt.prefix

theorem PathAtW.trans {M W p q r v u w}
    (h1 : PathAtW M W p v q u) (h2 : PathAtW M W q u r w) : PathAtW M W p v r w := by
  induction h1 with
  | here => exact h2
  | deref hm _ ih => exact .deref hm (ih h2)
  | fst _ ih => exact .fst (ih h2)
  | snd _ ih => exact .snd (ih h2)
  | mutWrap hl _ ih => exact .mutWrap hl (ih h2)

theorem PathAtW.reachLocW {M W p q v ℓ} (h : PathAtW M W p v q (.refLoc ℓ)) :
    ReachLocW M W v ℓ := by
  generalize hu : Expr.refLoc ℓ = u at h
  induction h with
  | here => subst hu; exact .refHere ℓ
  | deref hm _ ih => exact .refStep hm (ih hu)
  | fst _ ih => exact .pairL (ih hu)
  | snd _ ih => exact .pairR (ih hu)
  | mutWrap hl _ ih => exact .mutIn hl (ih hu)

/-- Every `mutVal` encountered along live-reachable paths of a mutative value is already
decided (all-live or some-dead) in `W`, so activating an `unused` lifetime cannot unlock it. -/
inductive MutDecided (M : Heap) (W : World) : Expr → Prop where
  | unit : MutDecided M W .unit
  | nat (n : Nat) : MutDecided M W (.nat n)
  | bool (b : Bool) : MutDecided M W (.bool b)
  | pair {a b : Expr} : MutDecided M W a → MutDecided M W b → MutDecided M W (.pair a b)
  | ref {ℓ : Loc} {w : Expr} : M ℓ = some w → MutDecided M W w → MutDecided M W (.refLoc ℓ)
  | mutLive {L : List Lif} {w : Expr} : W.allLive L → MutDecided M W w → MutDecided M W (.mutVal L w)
  | mutDead {L : List Lif} {w : Expr} : W.someDead L → MutDecided M W (.mutVal L w)

/-- Every `mutValH` encountered along live paths of a history value is already decided in `W`. -/
inductive MutDecidedH (W : World) : Expr → Prop where
  | unit : MutDecidedH W .unit
  | nat (n : Nat) : MutDecidedH W (.nat n)
  | bool (b : Bool) : MutDecidedH W (.bool b)
  | pair {a b : Expr} : MutDecidedH W a → MutDecidedH W b → MutDecidedH W (.pair a b)
  | refVal {w : Expr} : MutDecidedH W (.refVal w)
  | mutLive {ps : List BorPath} {L : List Lif} {w : Expr} :
      W.allLive L → MutDecidedH W w → MutDecidedH W (.mutValH ps L w)
  | mutDead {ps : List BorPath} {L : List Lif} {w : Expr} :
      W.someDead L → MutDecidedH W (.mutValH ps L w)

/-- Borrow paths live-reachable inside a history borrowable value under `W`. -/
inductive ReachPathW (W : World) : Expr → BorPath → Prop where
  | mutHere {ps : List BorPath} {L : List Lif} {w : Expr} {p q : BorPath} :
      W.allLive L → p ∈ ps → BorPath.Prefix p q → ReachPathW W (.mutValH ps L w) q
  | mutIn {ps : List BorPath} {L : List Lif} {w : Expr} {q : BorPath} :
      W.allLive L → ReachPathW W w q → ReachPathW W (.mutValH ps L w) q
  | pairL {a b : Expr} {q : BorPath} : ReachPathW W a q → ReachPathW W (.pair a b) q
  | pairR {a b : Expr} {q : BorPath} : ReachPathW W b q → ReachPathW W (.pair a b) q

/-- Tree non-aliasing: every live-reachable `refLoc ℓ` in `v` appears at a unique borrow path. -/
def NoAlias (M : Heap) (W : World) (v : Expr) : Prop :=
  ∀ p q₁ q₂ ℓ, PathAtW M W p v q₁ (.refLoc ℓ) → PathAtW M W p v q₂ (.refLoc ℓ) → q₁ = q₂

/-- Global well-formedness of `(M, W)`: borrow indices are strictly below `nextBor`,
birth timestamps are strictly below `nextBirth`, lifetimes of recorded borrows are active/dead,
every unreclaimed borrow's live-reachable locations are allocated/unaliased/decided, and any
later-born unreclaimed borrow cannot reach locations or overlapping paths of an earlier-born
unreclaimed borrow once the earlier borrow's lifetime is killed. -/
def World.WellFormed (M : Heap) (W : World) : Prop :=
  (∀ δ entry, W.bors δ = some entry →
    entry.lif = δ.lif ∧
    entry.birth < W.nextBirth ∧
    W.lifs δ.lif ≠ .unused ∧
    (∀ H k, W.lifs δ.lif = .live H k → δ.idx < k) ∧
    (entry.reclaimed = false →
      (∀ k, ReachLocW M W entry.origMut k → M k ≠ none) ∧
      NoAlias M W entry.origMut ∧
      MutDecided M W entry.origMut ∧
      MutDecidedH W entry.origHist ∧
      (∀ q, ReachPathW W entry.origHist q → W.bors q.root ≠ none))) ∧
  (∀ δ₁ e₁ δ₂ e₂, W.bors δ₁ = some e₁ → W.bors δ₂ = some e₂ →
    e₁.reclaimed = false → e₂.reclaimed = false → e₁.birth < e₂.birth →
    (∀ k, ReachLocW M (W.killLif e₁.lif) e₁.origMut k →
          ¬ReachLocW M (W.killLif e₁.lif) e₂.origMut k) ∧
    (∀ q q', ReachPathW (W.killLif e₁.lif) e₁.origHist q →
          ReachPathW (W.killLif e₁.lif) e₂.origHist q' → BorPath.Indep q q'))

theorem World.wellFormed_empty : World.WellFormed Heap.empty World.empty :=
  ⟨(fun _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩

/-- Every history entry recorded in a currently live lifetime refers to an existing borrow id. -/
def World.LiveHistValid (W : World) : Prop :=
  ∀ α H k, W.lifs α = .live H k → ∀ e ∈ H, W.bors e.1.root ≠ none

theorem World.liveHistValid_empty : World.LiveHistValid World.empty :=
  fun _ _ _ h => by cases h

/-- Live path lookup whose traversed `mutVal` wrappers all belong to lifetime set `L`. -/
inductive PathAtWL (M : Heap) (W : World) (L : List Lif) : BorPath → Expr → BorPath → Expr → Prop where
  | here (p : BorPath) (v : Expr) : PathAtWL M W L p v p v
  | deref {p q : BorPath} {ℓ : Loc} {w u : Expr} :
      M ℓ = some w → PathAtWL M W L (.step p .deref) w q u → PathAtWL M W L p (.refLoc ℓ) q u
  | fst {p q : BorPath} {a b u : Expr} :
      PathAtWL M W L (.step p .fst) a q u → PathAtWL M W L p (.pair a b) q u
  | snd {p q : BorPath} {a b u : Expr} :
      PathAtWL M W L (.step p .snd) b q u → PathAtWL M W L p (.pair a b) q u
  | mutWrap {p q : BorPath} {L_sub : List Lif} {w u : Expr} :
      W.allLive L_sub → LifSubset L_sub L → PathAtWL M W L p w q u →
      PathAtWL M W L p (.mutVal L_sub w) q u

theorem PathAtWL.toPathAtW {M W L p v q u} (h : PathAtWL M W L p v q u) :
    PathAtW M W p v q u := by
  induction h with
  | here => exact .here _ _
  | deref hm _ ih => exact .deref hm ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | mutWrap hl _ _ ih => exact .mutWrap hl ih

theorem PathAtWL.mono_lifs {M W L₁ L₂ p v q u} (h : PathAtWL M W L₁ p v q u)
    (hsub : LifSubset L₁ L₂) : PathAtWL M W L₂ p v q u := by
  induction h with
  | here => exact .here _ _
  | deref hm _ ih => exact .deref hm ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | mutWrap hl hs _ ih => exact .mutWrap hl (fun α hα => hsub α (hs α hα)) ih

theorem PathAtWL.trans {M W L p q r v u w}
    (h1 : PathAtWL M W L p v q u) (h2 : PathAtWL M W L q u r w) : PathAtWL M W L p v r w := by
  induction h1 with
  | here => exact h2
  | deref hm _ ih => exact .deref hm (ih h2)
  | fst _ ih => exact .fst (ih h2)
  | snd _ ih => exact .snd (ih h2)
  | mutWrap hl hs _ ih => exact .mutWrap hl hs (ih h2)

/-- Path-stack coherence for a live `Mut ps L wm` against the global borrow table `W.bors`. -/
def MutStackValid (M : Heap) (W : World) (ps : List BorPath) (L : List Lif) (wm : Expr) : Prop :=
  ps.length = L.length ∧
  List.Nodup (ps.map BorPath.root) ∧
  ∀ i (h1 : i < ps.length) (h2 : i < L.length),
    let p := ps[i]'h1
    let α := L[i]'h2
    p.root.lif = α ∧
    ∃ entry, W.bors p.root = some entry ∧ entry.lif = α ∧ entry.reclaimed = false ∧
      PathAtWL M W L (.base p.root) entry.origMut p wm

/-- Optional birth upper bound used inside `lendVal` so newly spawned reborrows (whose
birth timestamp strictly exceeds the lender's birth) cannot invalidate older lender views. -/
def BirthOk (bMax : Option Nat) (entry : BorEntry) : Prop :=
  match bMax with
  | none => True
  | some b => entry.birth ≤ b

/-- Exact lender coverage: every unreclaimed borrow live-reaching a location in `S`
must be listed in the ancestor borrow-ID list `anc`. -/
def LenderCovered (M : Heap) (W : World) (anc : List BorId) (S : LocSet) : Prop :=
  ∀ δ entry, W.bors δ = some entry → entry.reclaimed = false →
    ∀ ℓ, S ℓ → ReachLocW M W entry.origMut ℓ → δ ∈ anc

/-- Birth-bounded lender coverage for `BorrowAssoc`. -/
def LenderCoveredK (M : Heap) (W : World) (bMax : Option Nat) (anc : List BorId) (S : LocSet) : Prop :=
  ∀ δ entry, W.bors δ = some entry → entry.reclaimed = false → BirthOk bMax entry →
    ∀ ℓ, S ℓ → ReachLocW M W entry.origMut ℓ → δ ∈ anc

theorem LenderCovered.toK {M W anc S} (h : LenderCovered M W anc S) (bMax : Option Nat) :
    LenderCoveredK M W bMax anc S :=
  fun δ e hb hr _ ℓ hℓ hreach => h δ e hb hr ℓ hℓ hreach

theorem LenderCoveredK.toPlain {M W anc S} (h : LenderCoveredK M W none anc S) :
    LenderCovered M W anc S :=
  fun δ e hb hr ℓ hℓ hreach => h δ e hb hr trivial ℓ hℓ hreach

/-- Birth-bounded path coverage: every unreclaimed borrow (within `bMax`) whose live
history snapshot overlaps a path in `ps` must be listed in `anc`. -/
def PathCoveredK (W : World) (bMax : Option Nat) (anc : List BorId) (ps : List BorPath) : Prop :=
  ∀ δ entry, W.bors δ = some entry → entry.reclaimed = false → BirthOk bMax entry →
    ∀ p ∈ ps, ∀ q, ReachPathW W entry.origHist q → ¬BorPath.Indep p q → δ ∈ anc

/-- Relational association for borrowable data (`BorrowTy T`), parameterized by
optional birth bound `bMax` (`none` at top level, `some b` inside `lendVal`) and
enclosing ancestor lender list `anc : List BorId`.
Tracks BOTH `S_own` (heap cells owned by this value — empty for `Mut`) and
`S_view` (heap cells reachable/writable through this value), plus write-path budget `P`. -/
inductive BorrowAssoc (M : Heap) (W : World) (bMax : Option Nat) :
    List BorId → LocSet → LocSet → PathSet → Expr → Expr → Ty → Prop where
  | unit (anc : List BorId) :
      BorrowAssoc M W bMax anc LocEmpty LocEmpty PathEmpty .unit .unit .unit
  | nat (anc : List BorId) (n : Nat) :
      BorrowAssoc M W bMax anc LocEmpty LocEmpty PathEmpty (.nat n) (.nat n) .nat
  | bool (anc : List BorId) (b : Bool) :
      BorrowAssoc M W bMax anc LocEmpty LocEmpty PathEmpty (.bool b) (.bool b) .bool
  | pair {anc : List BorId} {So1 So2 Sv1 Sv2 : LocSet} {P1 P2 : PathSet}
      {a₁ a₂ b₁ b₂ : Expr} {T₁ T₂ : Ty} :
      LocDisj So1 So2 → LocDisj Sv1 Sv2 → PathDisj P1 P2 →
      BorrowAssoc M W bMax anc So1 Sv1 P1 a₁ b₁ T₁ →
      BorrowAssoc M W bMax anc So2 Sv2 P2 a₂ b₂ T₂ →
      BorrowAssoc M W bMax anc (LocUnion So1 So2) (LocUnion Sv1 Sv2) (PathUnion P1 P2)
        (.pair a₁ a₂) (.pair b₁ b₂) (.pair T₁ T₂)
  | ref {anc : List BorId} {S : LocSet} {ℓ : Loc} {wh : Expr} {U : Ty} :
      CellAssoc M S (.refLoc ℓ) (.refVal wh) (.ref U) →
      LenderCoveredK M W bMax anc S →
      BorrowAssoc M W bMax anc S S PathEmpty (.refLoc ℓ) (.refVal wh) (.ref U)
  | mutLive {anc : List BorId} {ps : List BorPath} {L : List Lif}
      {SoIn SvIn : LocSet} {PIn : PathSet} {wm wh : Expr} {T : Ty} :
      W.allLive L →
      MutStackValid M W ps L wm →
      (∀ p ∈ ps, p.root ∉ anc) →
      PathDisj (fun q => ∃ p ∈ ps, BorPath.Prefix p q) PIn →
      PathCoveredK W bMax (ps.map BorPath.root ++ anc) ps →
      (∀ b, bMax = some b → ∀ p ∈ ps, ∀ e, W.bors p.root = some e → e.birth ≤ b) →
      BorrowAssoc M W bMax (ps.map BorPath.root ++ anc) SoIn SvIn PIn wm wh T →
      BorrowAssoc M W bMax anc LocEmpty SvIn
        (fun q => (∃ p ∈ ps, BorPath.Prefix p q) ∨ PIn q)
        (.mutVal L wm) (.mutValH ps L wh) (.mutL L T)
  | mutDead {anc : List BorId} {ps : List BorPath} {L : List Lif}
      {wm wh : Expr} {T : Ty} :
      W.someDead L →
      BorrowTy T →
      SkelAssoc wm wh T →
      BorrowAssoc M W bMax anc LocEmpty LocEmpty PathEmpty
        (.mutVal L wm) (.mutValH ps L wh) (.mutL L T)

/-- Read-only association for payloads inside `Share L T`: tracks only heap-readable
cells (`CellAssoc` + `LenderCovered`) and skeleton shape for nested `Mut`s. -/
inductive ReadAssoc (M : Heap) (W : World) (anc : List BorId) :
    LocSet → Expr → Expr → Ty → Prop where
  | unit : ReadAssoc M W anc LocEmpty .unit .unit .unit
  | nat (n : Nat) : ReadAssoc M W anc LocEmpty (.nat n) (.nat n) .nat
  | bool (b : Bool) : ReadAssoc M W anc LocEmpty (.bool b) (.bool b) .bool
  | pair {Sv1 Sv2 : LocSet} {a₁ a₂ b₁ b₂ : Expr} {T₁ T₂ : Ty} :
      ReadAssoc M W anc Sv1 a₁ b₁ T₁ → ReadAssoc M W anc Sv2 a₂ b₂ T₂ →
      ReadAssoc M W anc (LocUnion Sv1 Sv2) (.pair a₁ a₂) (.pair b₁ b₂) (.pair T₁ T₂)
  | ref {S : LocSet} {ℓ : Loc} {wh : Expr} {U : Ty} :
      CellAssoc M S (.refLoc ℓ) (.refVal wh) (.ref U) →
      LenderCovered M W anc S →
      ReadAssoc M W anc S (.refLoc ℓ) (.refVal wh) (.ref U)
  | mutSkel {ps : List BorPath} {L : List Lif} {wm wh : Expr} {T : Ty} :
      SkelAssoc wm wh T →
      ReadAssoc M W anc LocEmpty (.mutVal L wm) (.mutValH ps L wh) (.mutL L T)

/-- Relational association for shared views (`Share L T`, read-only). -/
inductive ShareAssoc (M : Heap) (W : World) :
    LocSet → Expr → Expr → Ty → Prop where
  | shareLive {L : List Lif} {SvIn : LocSet} {wm wh : Expr} {T : Ty}
      {anc : List BorId} :
      W.allLive L →
      (∀ δ ∈ anc, δ.lif ∈ L) →
      ReadAssoc M W anc SvIn wm wh T →
      ShareAssoc M W SvIn (.shareVal L wm) (.shareValH L wh) (.shareL L T)
  | shareDead {L : List Lif} {wm wh : Expr} {T : Ty} :
      W.someDead L →
      SkelAssoc wm wh T →
      ShareAssoc M W LocEmpty (.shareVal L wm) (.shareValH L wh) (.shareL L T)

/-- Local resource footprint owned by a subexpression in `ExprAssoc` / `BOAssoc`. -/
structure Res where
  ownedLocs : LocSet
  directLocs : LocSet
  mutLocs : LocSet
  shareLocs : LocSet
  mutPaths : PathSet
  histPaths : PathSet
  liveLifs : Lif → Prop
  futureLifs : Lif → Prop
  lendIds : BorId → Prop
  endLifs : Lif → Prop

namespace Res

def empty : Res :=
  ⟨LocEmpty, LocEmpty, LocEmpty, LocEmpty, PathEmpty, PathEmpty,
   fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩

def union (R₁ R₂ : Res) : Res :=
  ⟨LocUnion R₁.ownedLocs R₂.ownedLocs,
   LocUnion R₁.directLocs R₂.directLocs,
   LocUnion R₁.mutLocs R₂.mutLocs,
   LocUnion R₁.shareLocs R₂.shareLocs,
   PathUnion R₁.mutPaths R₂.mutPaths,
   PathUnion R₁.histPaths R₂.histPaths,
   fun α => R₁.liveLifs α ∨ R₂.liveLifs α,
   fun α => R₁.futureLifs α ∨ R₂.futureLifs α,
   fun δ => R₁.lendIds δ ∨ R₂.lendIds δ,
   fun α => R₁.endLifs α ∨ R₂.endLifs α⟩

/-- Disjointness between two sibling footprints. Notice `shareLocs` and `endLifs` may
overlap themselves (unrestricted concurrent reads / end tokens), and `mutLocs`/`shareLocs`
may overlap a sibling `Lend`'s `ownedLocs` (though NEVER an unborrowed `directLocs`!). -/
structure Disj (R₁ R₂ : Res) : Prop where
  owned : LocDisj R₁.ownedLocs R₂.ownedLocs
  directMutL : LocDisj R₁.directLocs R₂.mutLocs
  directMutR : LocDisj R₂.directLocs R₁.mutLocs
  directShareL : LocDisj R₁.directLocs R₂.shareLocs
  directShareR : LocDisj R₂.directLocs R₁.shareLocs
  mutMut : LocDisj R₁.mutLocs R₂.mutLocs
  mutShareL : LocDisj R₁.mutLocs R₂.shareLocs
  mutShareR : LocDisj R₂.mutLocs R₁.shareLocs
  paths : PathDisj R₁.mutPaths R₂.mutPaths
  histMutL : PathDisj R₁.histPaths R₂.mutPaths
  histMutR : PathDisj R₂.histPaths R₁.mutPaths
  histHist : PathDisj R₁.histPaths R₂.histPaths
  live : ∀ α, ¬(R₁.liveLifs α ∧ R₂.liveLifs α)
  future : ∀ α, ¬(R₁.futureLifs α ∧ R₂.futureLifs α)
  lends : ∀ δ, ¬(R₁.lendIds δ ∧ R₂.lendIds δ)
  liveEndL : ∀ α, ¬(R₁.liveLifs α ∧ R₂.endLifs α)
  liveEndR : ∀ α, ¬(R₂.liveLifs α ∧ R₁.endLifs α)

/-- Monotone weakening of non-ownership upper bounds (`ownedLocs` stays exact!). -/
structure Weak (R₁ R₂ : Res) : Prop where
  owned : ∀ ℓ, R₁.ownedLocs ℓ ↔ R₂.ownedLocs ℓ
  direct : LocSub R₁.directLocs R₂.directLocs
  mutL : LocSub R₁.mutLocs R₂.mutLocs
  shareL : LocSub R₁.shareLocs R₂.shareLocs
  paths : PathSub R₁.mutPaths R₂.mutPaths
  hists : PathSub R₁.histPaths R₂.histPaths
  live : ∀ α, R₁.liveLifs α → R₂.liveLifs α
  future : ∀ α, R₁.futureLifs α → R₂.futureLifs α
  lends : ∀ δ, R₁.lendIds δ → R₂.lendIds δ
  ends : ∀ α, R₁.endLifs α → R₂.endLifs α

theorem Disj.symm {R₁ R₂ : Res} (h : Disj R₁ R₂) : Disj R₂ R₁ where
  owned := h.owned.symm
  directMutL := h.directMutR
  directMutR := h.directMutL
  directShareL := h.directShareR
  directShareR := h.directShareL
  mutMut := h.mutMut.symm
  mutShareL := h.mutShareR
  mutShareR := h.mutShareL
  paths := h.paths.symm
  histMutL := h.histMutR
  histMutR := h.histMutL
  histHist := h.histHist.symm
  live := fun α ⟨a, b⟩ => h.live α ⟨b, a⟩
  future := fun α ⟨a, b⟩ => h.future α ⟨b, a⟩
  lends := fun δ ⟨a, b⟩ => h.lends δ ⟨b, a⟩
  liveEndL := h.liveEndR
  liveEndR := h.liveEndL

theorem Disj.empty_left (R : Res) : Disj empty R where
  owned := LocDisj.empty_left _
  directMutL := LocDisj.empty_left _
  directMutR := LocDisj.empty_right _
  directShareL := LocDisj.empty_left _
  directShareR := LocDisj.empty_right _
  mutMut := LocDisj.empty_left _
  mutShareL := LocDisj.empty_left _
  mutShareR := LocDisj.empty_right _
  paths := PathDisj.empty_left _
  histMutL := PathDisj.empty_left _
  histMutR := PathDisj.empty_right _
  histHist := PathDisj.empty_left _
  live := fun _ ⟨h, _⟩ => h
  future := fun _ ⟨h, _⟩ => h
  lends := fun _ ⟨h, _⟩ => h
  liveEndL := fun _ ⟨h, _⟩ => h
  liveEndR := fun _ ⟨_, h⟩ => h

theorem Disj.empty_right (R : Res) : Disj R empty := (Disj.empty_left R).symm

theorem Weak.refl (R : Res) : Weak R R where
  owned := fun _ => Iff.rfl
  direct := fun _ h => h
  mutL := fun _ h => h
  shareL := fun _ h => h
  paths := fun _ h => h
  hists := fun _ h => h
  live := fun _ h => h
  future := fun _ h => h
  lends := fun _ h => h
  ends := fun _ h => h

theorem Weak.trans {R₁ R₂ R₃ : Res} (h1 : Weak R₁ R₂) (h2 : Weak R₂ R₃) : Weak R₁ R₃ where
  owned := fun ℓ => (h1.owned ℓ).trans (h2.owned ℓ)
  direct := fun ℓ h => h2.direct ℓ (h1.direct ℓ h)
  mutL := fun ℓ h => h2.mutL ℓ (h1.mutL ℓ h)
  shareL := fun ℓ h => h2.shareL ℓ (h1.shareL ℓ h)
  paths := fun p h => h2.paths p (h1.paths p h)
  hists := fun p h => h2.hists p (h1.hists p h)
  live := fun α h => h2.live α (h1.live α h)
  future := fun α h => h2.future α (h1.future α h)
  lends := fun δ h => h2.lends δ (h1.lends δ h)
  ends := fun α h => h2.ends α (h1.ends α h)

theorem Disj.mono {R₁ R₁' R₂ R₂' : Res}
    (hw1 : Weak R₁' R₁) (hw2 : Weak R₂' R₂) (hd : Disj R₁ R₂) : Disj R₁' R₂' where
  owned := fun ℓ ⟨a, b⟩ => hd.owned ℓ ⟨(hw1.owned ℓ).mp a, (hw2.owned ℓ).mp b⟩
  directMutL := LocDisj.mono hw1.direct hw2.mutL hd.directMutL
  directMutR := LocDisj.mono hw2.direct hw1.mutL hd.directMutR
  directShareL := LocDisj.mono hw1.direct hw2.shareL hd.directShareL
  directShareR := LocDisj.mono hw2.direct hw1.shareL hd.directShareR
  mutMut := LocDisj.mono hw1.mutL hw2.mutL hd.mutMut
  mutShareL := LocDisj.mono hw1.mutL hw2.shareL hd.mutShareL
  mutShareR := LocDisj.mono hw2.mutL hw1.shareL hd.mutShareR
  paths := PathDisj.mono hw1.paths hw2.paths hd.paths
  histMutL := PathDisj.mono hw1.hists hw2.paths hd.histMutL
  histMutR := PathDisj.mono hw2.hists hw1.paths hd.histMutR
  histHist := PathDisj.mono hw1.hists hw2.hists hd.histHist
  live := fun α ⟨a, b⟩ => hd.live α ⟨hw1.live α a, hw2.live α b⟩
  future := fun α ⟨a, b⟩ => hd.future α ⟨hw1.future α a, hw2.future α b⟩
  lends := fun δ ⟨a, b⟩ => hd.lends δ ⟨hw1.lends δ a, hw2.lends δ b⟩
  liveEndL := fun α ⟨a, b⟩ => hd.liveEndL α ⟨hw1.live α a, hw2.ends α b⟩
  liveEndR := fun α ⟨a, b⟩ => hd.liveEndR α ⟨hw2.live α a, hw1.ends α b⟩

theorem Disj.union_left {A B C : Res} (hAC : Disj A C) (hBC : Disj B C) :
    Disj (union A B) C where
  owned := LocDisj.union_left hAC.owned hBC.owned
  directMutL := LocDisj.union_left hAC.directMutL hBC.directMutL
  directMutR := LocDisj.union_right hAC.directMutR hBC.directMutR
  directShareL := LocDisj.union_left hAC.directShareL hBC.directShareL
  directShareR := LocDisj.union_right hAC.directShareR hBC.directShareR
  mutMut := LocDisj.union_left hAC.mutMut hBC.mutMut
  mutShareL := LocDisj.union_left hAC.mutShareL hBC.mutShareL
  mutShareR := LocDisj.union_right hAC.mutShareR hBC.mutShareR
  paths := PathDisj.union_left hAC.paths hBC.paths
  histMutL := PathDisj.union_left hAC.histMutL hBC.histMutL
  histMutR := PathDisj.union_right hAC.histMutR hBC.histMutR
  histHist := PathDisj.union_left hAC.histHist hBC.histHist
  live := fun α ⟨hab, hc⟩ => hab.elim (fun ha => hAC.live α ⟨ha, hc⟩) (fun hb => hBC.live α ⟨hb, hc⟩)
  future := fun α ⟨hab, hc⟩ => hab.elim (fun ha => hAC.future α ⟨ha, hc⟩) (fun hb => hBC.future α ⟨hb, hc⟩)
  lends := fun δ ⟨hab, hc⟩ => hab.elim (fun ha => hAC.lends δ ⟨ha, hc⟩) (fun hb => hBC.lends δ ⟨hb, hc⟩)
  liveEndL := fun α ⟨hab, hc⟩ => hab.elim (fun ha => hAC.liveEndL α ⟨ha, hc⟩) (fun hb => hBC.liveEndL α ⟨hb, hc⟩)
  liveEndR := fun α ⟨hc, hab⟩ => hab.elim (fun ha => hAC.liveEndR α ⟨hc, ha⟩) (fun hb => hBC.liveEndR α ⟨hc, hb⟩)

theorem Disj.union_right {A B C : Res} (hAB : Disj A B) (hAC : Disj A C) :
    Disj A (union B C) :=
  (Disj.union_left hAB.symm hAC.symm).symm

theorem Weak.union_mono {A A' B B' : Res} (hA : Weak A' A) (hB : Weak B' B) :
    Weak (union A' B') (union A B) where
  owned := fun ℓ => by simp only [union, LocUnion, hA.owned ℓ, hB.owned ℓ]
  direct := fun ℓ h => h.elim (fun a => Or.inl (hA.direct ℓ a)) (fun b => Or.inr (hB.direct ℓ b))
  mutL := fun ℓ h => h.elim (fun a => Or.inl (hA.mutL ℓ a)) (fun b => Or.inr (hB.mutL ℓ b))
  shareL := fun ℓ h => h.elim (fun a => Or.inl (hA.shareL ℓ a)) (fun b => Or.inr (hB.shareL ℓ b))
  paths := fun p h => h.elim (fun a => Or.inl (hA.paths p a)) (fun b => Or.inr (hB.paths p b))
  hists := fun p h => h.elim (fun a => Or.inl (hA.hists p a)) (fun b => Or.inr (hB.hists p b))
  live := fun α h => h.elim (fun a => Or.inl (hA.live α a)) (fun b => Or.inr (hB.live α b))
  future := fun α h => h.elim (fun a => Or.inl (hA.future α a)) (fun b => Or.inr (hB.future α b))
  lends := fun δ h => h.elim (fun a => Or.inl (hA.lends δ a)) (fun b => Or.inr (hB.lends δ b))
  ends := fun α h => h.elim (fun a => Or.inl (hA.ends α a)) (fun b => Or.inr (hB.ends α b))

def singleRef (S : LocSet) : Res :=
  { empty with ownedLocs := S, directLocs := S }

def singleMut (S : LocSet) (P : PathSet) : Res :=
  { empty with mutLocs := S, mutPaths := P }

def singleShare (S : LocSet) : Res :=
  { empty with shareLocs := S }

def singleNow (α : Lif) : Res :=
  { empty with liveLifs := fun β => β = α }

def singleEnd (α : Lif) : Res :=
  { empty with endLifs := fun β => β = α }

def singleLend (S : LocSet) (δ : BorId) : Res :=
  { empty with ownedLocs := S, lendIds := fun δ' => δ' = δ }

def addFuture (α : Lif) (R : Res) : Res :=
  { R with futureLifs := fun β => β = α ∨ R.futureLifs β }

def addLive (α : Lif) (R : Res) : Res :=
  { R with liveLifs := fun β => β = α ∨ R.liveLifs β }

def addEnd (α : Lif) (R : Res) : Res :=
  { R with endLifs := fun β => β = α ∨ R.endLifs β }

def withOwned (S : LocSet) (R : Res) : Res :=
  { R with ownedLocs := S }

def withPaths (P : PathSet) (R : Res) : Res :=
  { R with mutPaths := P }

end Res

/-- A path written into `Hacc` inside `BOAssoc M W L R`: its root borrow exists in `W`,
and every unreclaimed borrow whose history snapshot live-reaches a path overlapping `p`
must have its lifetime either in `L` or owned in `R.liveLifs`. -/
def WrittenPathOk (W : World) (L : List Lif) (R : Res) (p : BorPath) : Prop :=
  W.bors p.root ≠ none ∧
  ∀ δ entry, W.bors δ = some entry → entry.reclaimed = false →
    ∀ q, ReachPathW W entry.origHist q → ¬BorPath.Indep p q →
      δ.lif ∈ L ∨ R.liveLifs δ.lif

def HistOk (W : World) (L : List Lif) (R : Res) (H : Hist) : Prop :=
  ∀ p cv, (p, cv) ∈ H → WrittenPathOk W L R p

def HistIndepPath (H : Hist) (P : PathSet) : Prop :=
  ∀ p cv, (p, cv) ∈ H → ∀ q, P q → BorPath.Indep p q

/-! ### Mutual Compositional Association Judgments (`ExprAssoc` and `BOAssoc`) -/

mutual

/-- Dynamic compositional relational association `ExprAssoc M W Γ R em eh T` between
mutative expression `em` and history expression `eh` under global heap `M`, world `W`,
linear context `Γ`, and local resource footprint `R`. -/
inductive ExprAssoc (M : Heap) (W : World) :
    Ctx → Res → Expr → Expr → Ty → Prop where
  -- Weakening of non-ownership upper bounds
  | weak {Γ : Ctx} {R R' : Res} {em eh : Expr} {T : Ty} :
      Res.Weak R R' → ExprAssoc M W Γ R em eh T → ExprAssoc M W Γ R' em eh T
  -- Surface expressions (in lockstep on both sides)
  | var {Γ : Ctx} {i : Nat} {T : Ty} :
      CtxLookup Γ i T → ExprAssoc M W Γ Res.empty (.var i) (.var i) T
  | unit {Γ : Ctx} :
      CtxEmpty Γ → ExprAssoc M W Γ Res.empty .unit .unit .unit
  | nat {Γ : Ctx} (n : Nat) :
      CtxEmpty Γ → ExprAssoc M W Γ Res.empty (.nat n) (.nat n) .nat
  | bool {Γ : Ctx} (b : Bool) :
      CtxEmpty Γ → ExprAssoc M W Γ Res.empty (.bool b) (.bool b) .bool
  | add {Γ Γ₁ Γ₂ : Ctx} {R₁ R₂ : Res} {em₁ em₂ eh₁ eh₂ : Expr} :
      CtxSplit Γ Γ₁ Γ₂ → Res.Disj R₁ R₂ →
      ExprAssoc M W Γ₁ R₁ em₁ eh₁ .nat → ExprAssoc M W Γ₂ R₂ em₂ eh₂ .nat →
      ExprAssoc M W Γ (Res.union R₁ R₂) (.add em₁ em₂) (.add eh₁ eh₂) .nat
  | pair {Γ Γ₁ Γ₂ : Ctx} {R₁ R₂ : Res} {em₁ em₂ eh₁ eh₂ : Expr} {T₁ T₂ : Ty} :
      CtxSplit Γ Γ₁ Γ₂ → Res.Disj R₁ R₂ →
      ExprAssoc M W Γ₁ R₁ em₁ eh₁ T₁ → ExprAssoc M W Γ₂ R₂ em₂ eh₂ T₂ →
      ExprAssoc M W Γ (Res.union R₁ R₂) (.pair em₁ em₂) (.pair eh₁ eh₂) (.pair T₁ T₂)
  | letIn {Γ Γ₁ Γ₂ : Ctx} {R₁ R₂ : Res} {em₁ em₂ eh₁ eh₂ : Expr} {T₁ T₂ : Ty} :
      CtxSplit Γ Γ₁ Γ₂ → Res.Disj R₁ R₂ →
      ExprAssoc M W Γ₁ R₁ em₁ eh₁ T₁ → ExprAssoc M W (some T₁ :: Γ₂) R₂ em₂ eh₂ T₂ →
      ExprAssoc M W Γ (Res.union R₁ R₂) (.letIn em₁ em₂) (.letIn eh₁ eh₂) T₂
  | letPair {Γ Γ₁ Γ₂ : Ctx} {R₁ R₂ : Res} {em₁ em₂ eh₁ eh₂ : Expr} {T₁ T₂ U : Ty} :
      CtxSplit Γ Γ₁ Γ₂ → Res.Disj R₁ R₂ →
      ExprAssoc M W Γ₁ R₁ em₁ eh₁ (.pair T₁ T₂) →
      ExprAssoc M W (some T₂ :: some T₁ :: Γ₂) R₂ em₂ eh₂ U →
      ExprAssoc M W Γ (Res.union R₁ R₂) (.letPair em₁ em₂) (.letPair eh₁ eh₂) U
  | par {Γ Γ₁ Γ₂ : Ctx} {R₁ R₂ : Res} {em₁ em₂ eh₁ eh₂ : Expr} {T₁ T₂ : Ty} :
      CtxSplit Γ Γ₁ Γ₂ → Res.Disj R₁ R₂ →
      ExprAssoc M W Γ₁ R₁ em₁ eh₁ T₁ → ExprAssoc M W Γ₂ R₂ em₂ eh₂ T₂ →
      ExprAssoc M W Γ (Res.union R₁ R₂) (.par em₁ em₂) (.par eh₁ eh₂) (.pair T₁ T₂)
  | newRef {Γ : Ctx} {R : Res} {em eh : Expr} {T : Ty} :
      CellTy T → ExprAssoc M W Γ R em eh T →
      ExprAssoc M W Γ R (.newRef em) (.newRef eh) (.ref T)
  | freeRef {Γ : Ctx} {R : Res} {em eh : Expr} {T : Ty} :
      ExprAssoc M W Γ R em eh (.ref T) →
      ExprAssoc M W Γ R (.freeRef em) (.freeRef eh) T
  | withLifetime {Γ : Ctx} {R : Res} (α : Lif) {bm bh : Expr} {T : Ty} :
      W.lifs α = .unused → ¬R.futureLifs α →
      ExprAssoc M W (some (.nowL α) :: Γ) R bm bh T →
      ExprAssoc M W Γ (Res.addFuture α R) (.withLifetime α bm) (.withLifetime α bh) T
  | endLifetime {Γ : Ctx} {R : Res} {em eh : Expr} {α : Lif} :
      ExprAssoc M W Γ R em eh (.nowL α) →
      ExprAssoc M W Γ R (.endLifetime em) (.endLifetime eh) (.endL α)
  | reclaim {Γ Γ₁ Γ₂ : Ctx} {R₁ R₂ : Res} {em₁ em₂ eh₁ eh₂ : Expr} {α : Lif} {T : Ty} :
      CtxSplit Γ Γ₁ Γ₂ → Res.Disj R₁ R₂ →
      ExprAssoc M W Γ₁ R₁ em₁ eh₁ (.lendL α T) →
      ExprAssoc M W Γ₂ R₂ em₂ eh₂ (.endL α) →
      ExprAssoc M W Γ (Res.union R₁ R₂) (.reclaim em₁ em₂) (.reclaim eh₁ eh₂) T
  | borrow {Γ Γ₁ Γ₂ : Ctx} {R₁ R₂ : Res} {em₁ em₂ eh₁ eh₂ : Expr} {α : Lif} {T : Ty} :
      CtxSplit Γ Γ₁ Γ₂ → Res.Disj R₁ R₂ → BorrowTy T →
      ExprAssoc M W Γ₁ R₁ em₁ eh₁ (.nowL α) →
      ExprAssoc M W Γ₂ R₂ em₂ eh₂ T →
      ExprAssoc M W Γ (Res.union R₁ R₂) (.borrow em₁ em₂) (.borrow eh₁ eh₂)
        (.pair (.nowL α) (.pair (.mutL [α] T) (.lendL α T)))
  | joinMut {Γ : Ctx} {R : Res} {em eh : Expr} {L₁ L₂ : List Lif} {T : Ty} :
      ExprAssoc M W Γ R em eh (.mutL L₁ (.mutL L₂ T)) →
      ExprAssoc M W Γ R (.joinMut em) (.joinMut eh) (.mutL (L₁ ++ L₂) T)
  | dropMut {Γ : Ctx} {R : Res} {em eh : Expr} {L : List Lif} {T : Ty} :
      ExprAssoc M W Γ R em eh (.mutL L T) →
      ExprAssoc M W Γ R (.dropMut em) (.dropMut eh) .unit
  | share {Γ : Ctx} {R : Res} {em eh : Expr} {L : List Lif} {T : Ty} :
      ExprAssoc M W Γ R em eh (.mutL L T) →
      ExprAssoc M W Γ R (.share em) (.share eh) (.shareL L T)
  | copyShare {Γ : Ctx} {R : Res} {em eh : Expr} {L : List Lif} {T : Ty} :
      ExprAssoc M W Γ R em eh (.shareL L T) →
      ExprAssoc M W Γ R (.copyShare em) (.copyShare eh) (.pair (.shareL L T) (.shareL L T))
  | dropShare {Γ : Ctx} {R : Res} {em eh : Expr} {L : List Lif} {T : Ty} :
      ExprAssoc M W Γ R em eh (.shareL L T) →
      ExprAssoc M W Γ R (.dropShare em) (.dropShare eh) .unit
  | copyValMut {Γ : Ctx} {R : Res} {em eh : Expr} {L : List Lif} {T : Ty} :
      BaseTy T → ExprAssoc M W Γ R em eh (.mutL L T) →
      ExprAssoc M W Γ R (.copyVal em) (.copyVal eh) T
  | copyValShare {Γ : Ctx} {R : Res} {em eh : Expr} {L : List Lif} {T : Ty} :
      BaseTy T → ExprAssoc M W Γ R em eh (.shareL L T) →
      ExprAssoc M W Γ R (.copyVal em) (.copyVal eh) T
  | splitMut {Γ : Ctx} {R : Res} {em eh : Expr} {L : List Lif} {T₁ T₂ : Ty} :
      ExprAssoc M W Γ R em eh (.mutL L (.pair T₁ T₂)) →
      ExprAssoc M W Γ R (.splitMut em) (.splitMut eh) (.pair (.mutL L T₁) (.mutL L T₂))
  | splitShare {Γ : Ctx} {R : Res} {em eh : Expr} {L : List Lif} {T₁ T₂ : Ty} :
      ExprAssoc M W Γ R em eh (.shareL L (.pair T₁ T₂)) →
      ExprAssoc M W Γ R (.splitShare em) (.splitShare eh) (.pair (.shareL L T₁) (.shareL L T₂))
  | execBO {Γ Γ₁ Γ₂ : Ctx} {R₁ R₂ : Res} {em₁ em₂ eh₁ eh₂ : Expr} {α : Lif} {T : Ty} :
      CtxSplit Γ Γ₁ Γ₂ → Res.Disj R₁ R₂ →
      ExprAssoc M W Γ₁ R₁ em₁ eh₁ (.nowL α) →
      ExprAssoc M W Γ₂ R₂ em₂ eh₂ (.bo [α] T) →
      ExprAssoc M W Γ (Res.union R₁ R₂) (.execBO em₁ em₂) (.execBO eh₁ eh₂) (.pair (.nowL α) T)
  | pureBO {Γ : Ctx} {R : Res} {em eh : Expr} {L : List Lif} {T : Ty} :
      ExprAssoc M W Γ R em eh T →
      ExprAssoc M W Γ R (.pureBO em) (.pureBO eh) (.bo L T)
  | bindBO {Γ Γ₁ Γ₂ : Ctx} {R₁ R₂ : Res} {em₁ em₂ eh₁ eh₂ : Expr} {L : List Lif} {T₁ T₂ : Ty} :
      CtxSplit Γ Γ₁ Γ₂ → Res.Disj R₁ R₂ →
      ExprAssoc M W Γ₁ R₁ em₁ eh₁ (.bo L T₁) →
      ExprAssoc M W (some T₁ :: Γ₂) R₂ em₂ eh₂ (.bo L T₂) →
      ExprAssoc M W Γ (Res.union R₁ R₂) (.bindBO em₁ em₂) (.bindBO eh₁ eh₂) (.bo L T₂)
  | sexecBO {Γ Γ₁ Γ₂ : Ctx} {R₁ R₂ : Res} {em₁ em₂ eh₁ eh₂ : Expr} {β : Lif} {L : List Lif} {T : Ty} :
      CtxSplit Γ Γ₁ Γ₂ → Res.Disj R₁ R₂ →
      ExprAssoc M W Γ₁ R₁ em₁ eh₁ (.nowL β) →
      ExprAssoc M W Γ₂ R₂ em₂ eh₂ (.bo (β :: L) T) →
      ExprAssoc M W Γ (Res.union R₁ R₂) (.sexecBO em₁ em₂) (.sexecBO eh₁ eh₂)
        (.bo L (.pair (.nowL β) T))
  | parBO {Γ Γ₁ Γ₂ : Ctx} {R₁ R₂ : Res} {em₁ em₂ eh₁ eh₂ : Expr} {L : List Lif} {T₁ T₂ : Ty} :
      CtxSplit Γ Γ₁ Γ₂ → Res.Disj R₁ R₂ →
      ExprAssoc M W Γ₁ R₁ em₁ eh₁ (.bo L T₁) →
      ExprAssoc M W Γ₂ R₂ em₂ eh₂ (.bo L T₂) →
      ExprAssoc M W Γ (Res.union R₁ R₂) (.parBO em₁ em₂) (.parBO eh₁ eh₂) (.bo L (.pair T₁ T₂))
  | derefMut {Γ : Ctx} {R : Res} {em eh : Expr} {L L' : List Lif} {T : Ty} :
      LifSubset L L' → ExprAssoc M W Γ R em eh (.mutL L (.ref T)) →
      ExprAssoc M W Γ R (.derefMut em) (.derefMut eh) (.bo L' (.mutL L T))
  | derefShare {Γ : Ctx} {R : Res} {em eh : Expr} {L L' : List Lif} {T : Ty} :
      LifSubset L L' → ExprAssoc M W Γ R em eh (.shareL L (.ref T)) →
      ExprAssoc M W Γ R (.derefShare em) (.derefShare eh) (.bo L' (.shareL L T))
  | readMut {Γ : Ctx} {R : Res} {em eh : Expr} {L L' : List Lif} {T : Ty} :
      BaseTy T → LifSubset L L' → ExprAssoc M W Γ R em eh (.mutL L (.ref T)) →
      ExprAssoc M W Γ R (.readMut em) (.readMut eh) (.bo L' (.pair (.mutL L (.ref T)) T))
  | updateRef {Γ Γ₁ Γ₂ : Ctx} {R₁ R₂ : Res} {em₁ em₂ eh₁ eh₂ : Expr} {L L' : List Lif} {T : Ty} :
      CtxSplit Γ Γ₁ Γ₂ → Res.Disj R₁ R₂ → LifSubset L L' →
      ExprAssoc M W Γ₁ R₁ em₁ eh₁ (.mutL L (.ref T)) →
      ExprAssoc M W Γ₂ R₂ em₂ eh₂ T →
      ExprAssoc M W Γ (Res.union R₁ R₂) (.updateRef em₁ em₂) (.updateRef eh₁ eh₂)
        (.bo L' (.pair (.mutL L (.ref T)) T))
  -- Runtime values & frames
  | refVal {Γ : Ctx} {S : LocSet} {ℓ : Loc} {wh : Expr} {U : Ty} :
      CtxEmpty Γ →
      CellAssoc M S (.refLoc ℓ) (.refVal wh) (.ref U) →
      LenderCovered M W [] S →
      ExprAssoc M W Γ (Res.singleRef S) (.refLoc ℓ) (.refVal wh) (.ref U)
  | nowVal {Γ : Ctx} {α : Lif} {H Htot : Hist} {k : Nat} :
      CtxEmpty Γ →
      W.lifs α = .live Htot k → HistEquiv Htot H →
      ExprAssoc M W Γ (Res.singleNow α) (.nowTok α) (.nowTokH α H k) (.nowL α)
  | endVal {Γ : Ctx} {α : Lif} {H Htot : Hist} :
      CtxEmpty Γ →
      W.lifs α = .dead Htot → HistEquiv Htot H →
      ExprAssoc M W Γ (Res.singleEnd α) (.endTok α) (.endTokH α H) (.endL α)
  | mutVal {Γ : Ctx} {Sv : LocSet} {P : PathSet} {ps : List BorPath} {L : List Lif}
      {wm wh : Expr} {T : Ty} :
      CtxEmpty Γ →
      BorrowAssoc M W none [] LocEmpty Sv P (.mutVal L wm) (.mutValH ps L wh) (.mutL L T) →
      ExprAssoc M W Γ (Res.singleMut Sv P) (.mutVal L wm) (.mutValH ps L wh) (.mutL L T)
  | shareVal {Γ : Ctx} {Sv : LocSet} {L : List Lif} {wm wh : Expr} {T : Ty} :
      CtxEmpty Γ →
      ShareAssoc M W Sv (.shareVal L wm) (.shareValH L wh) (.shareL L T) →
      ExprAssoc M W Γ (Res.singleShare Sv) (.shareVal L wm) (.shareValH L wh) (.shareL L T)
  | lendVal {Γ : Ctx} {So Sv : LocSet} {P : PathSet} {δ : BorId} {α : Lif}
      {origMut origHist : Expr} {T : Ty} {b : Nat} :
      CtxEmpty Γ →
      W.bors δ = some ⟨α, origMut, origHist, T, false, b⟩ →
      W.lifs α ≠ .unused →
      IsVal origMut → IsVal origHist →
      ClosedExpr origMut → ClosedExpr origHist →
      BorrowAssoc M W (some b) [δ] So Sv P origMut (restore (W.histOf α) (.base δ) origHist) T →
      ExprAssoc M W Γ (Res.singleLend So δ) (.lendVal α origMut) (.lendValH δ α origHist) (.lendL α T)
  | execCont {Γ : Ctx} {α : Lif} {Htot Hpre Hacc : Hist} {k : Nat}
      {R : Res} {em eh : Expr} {T : Ty} :
      CtxEmpty Γ →
      W.lifs α = .live Htot k →
      HistEquiv Htot (Hpre ++ Hacc) →
      ¬R.liveLifs α →
      BOAssoc M W [α] R Hpre Hacc em eh T →
      ExprAssoc M W Γ (Res.addLive α R) (.execCont α em) (.execContH α k eh) (.pair (.nowL α) T)

/-- In-flight borrow-monad execution association `BOAssoc M W L R Hpre Hacc em eh T`.
`L` is the stack of active enclosing lifetimes; `Hpre ++ Hacc` is the total history
accumulated in this BO subtree, with every entry in `Hacc` bounded by `R.mutPaths`. -/
inductive BOAssoc (M : Heap) (W : World) :
    List Lif → Res → Hist → Hist → Expr → Expr → Ty → Prop where
  | weak {L : List Lif} {R R' : Res} {Hpre Hacc : Hist} {em eh : Expr} {T : Ty} :
      Res.Weak R R' → BOAssoc M W L R Hpre Hacc em eh T →
      BOAssoc M W L R' Hpre Hacc em eh T
  | done {L : List Lif} {R : Res} {Hpre Hacc : Hist} {vm vh : Expr} {T : Ty} :
      IsVal vm → IsVal vh →
      HistIn Hacc R.histPaths →
      HistOk W L R Hacc →
      ExprAssoc M W [] R vm vh T →
      BOAssoc M W L R Hpre Hacc (.doneVal vm) (.doneValH (Hpre ++ Hacc) vh) T
  | exe {L : List Lif} {R : Res} {Hpre Hacc : Hist} {em eh : Expr} {T : Ty} :
      HistIn Hacc R.histPaths →
      HistOk W L R Hacc →
      ExprAssoc M W [] R em eh (.bo L T) →
      BOAssoc M W L R Hpre Hacc (.exeBO em) (.exeBOH (Hpre ++ Hacc) eh) T
  | bind {L : List Lif} {R₁ R₂ R_out : Res} {Hpre Hmid Hcur : Hist}
      {em₁ eh₁ bm₂ bh₂ : Expr} {T₁ T₂ : Ty} :
      Res.Disj R₁ R₂ →
      Res.Weak (Res.union R₁ R₂) R_out →
      HistIn Hmid R_out.histPaths →
      HistOk W L R_out Hmid →
      BOAssoc M W L R₁ (Hpre ++ Hmid) Hcur em₁ eh₁ T₁ →
      ExprAssoc M W [some T₁] R₂ bm₂ bh₂ (.bo L T₂) →
      BOAssoc M W L R_out Hpre (Hmid ++ Hcur) (.bindCont em₁ bm₂) (.bindContH eh₁ bh₂) T₂
  | sexec {L : List Lif} {β : Lif} {kβ : Nat} {Hβtot Hpre Hmid Hin Hcur : Hist}
      {R R_out : Res} {em eh : Expr} {T : Ty} :
      W.lifs β = .live Hβtot kβ →
      HistEquiv Hβtot (Hin ++ Hcur) →
      ¬R.liveLifs β →
      Res.Weak (Res.addLive β R) R_out →
      HistIn Hmid R_out.histPaths →
      HistOk W L R_out Hmid →
      BOAssoc M W (β :: L) R [] Hcur em eh T →
      BOAssoc M W L R_out Hpre (Hmid ++ Hcur)
        (.sexecCont β em) (.sexecContH β kβ (Hpre ++ Hmid) Hin eh) (.pair (.nowL β) T)
  | par {L : List Lif} {R₁ R₂ R_out : Res} {Hpre Hmid H₁ H₂ : Hist}
      {em₁ em₂ eh₁ eh₂ : Expr} {T₁ T₂ : Ty} :
      Res.Disj R₁ R₂ →
      Res.Weak (Res.union R₁ R₂) R_out →
      HistIn Hmid R_out.histPaths →
      HistOk W L R_out Hmid →
      BOAssoc M W L R₁ [] H₁ em₁ eh₁ T₁ →
      BOAssoc M W L R₂ [] H₂ em₂ eh₂ T₂ →
      BOAssoc M W L R_out Hpre (Hmid ++ (H₁ ++ H₂))
        (.parBOCont em₁ em₂) (.parBOContH (Hpre ++ Hmid) eh₁ eh₂) (.pair T₁ T₂)

end

/-- Top-level relational association `Assoc T Gm Gh` between a mutative configuration
`Gm = (M, em)` and a history configuration `Gh = eh` at type `T`.
Requires finite heap support, well-formed borrow world, valid live-history roots,
exact heap-ownership partition (`M ℓ ≠ none ↔ R.ownedLocs ℓ`), and `ExprAssoc M W [] R em eh T`. -/
def Assoc (T : Ty) (Gm : MutConfig) (Gh : HistConfig) : Prop :=
  ∃ (W : World) (R : Res),
    Heap.FiniteSupport Gm.heap ∧
    World.WellFormed Gm.heap W ∧
    World.LiveHistValid W ∧
    (∀ ℓ, Gm.heap ℓ ≠ none ↔ R.ownedLocs ℓ) ∧
    (∀ α, R.futureLifs α → W.lifs α = .unused) ∧
    ExprAssoc Gm.heap W [] R Gm.expr Gh T

/-! ## Section 8: Metatheory (Theorems 5.2, 5.3, 5.4, 5.5, Corollaries 5.6 & 5.8) -/

/-! ### Section 8.1: Context Operations, Substitution, and Theorem 5.2 & 5.3 -/

/-- Insert an optional type entry at de Bruijn position `k`. -/
def insertAt : Nat → Option Ty → Ctx → Ctx
  | 0, x, Γ => x :: Γ
  | _ + 1, x, [] => x :: []
  | k + 1, x, y :: Γ => y :: insertAt k x Γ

theorem ctxEmpty_insertAt_none {k : Nat} {Γ : Ctx} (hk : k ≤ Γ.length)
    (h : CtxEmpty (insertAt k none Γ)) : CtxEmpty Γ := by
  induction k generalizing Γ with
  | zero => cases h with | consNone h' => exact h'
  | succ k ih =>
    cases Γ with
    | nil => simp at hk
    | cons y Γ' =>
      simp only [List.length_cons] at hk
      simp only [insertAt] at h
      cases h with
      | consNone h' => exact .consNone (ih (by omega) h')
      | consUnr hu h' => exact .consUnr hu (ih (by omega) h')

theorem ctxEmpty_insertAt_some {k : Nat} {S : Ty} {Γ : Ctx} (hk : k ≤ Γ.length)
    (h : CtxEmpty (insertAt k (some S) Γ)) : Unrestricted S ∧ CtxEmpty Γ := by
  induction k generalizing Γ with
  | zero => cases h with | consUnr hu h' => exact ⟨hu, h'⟩
  | succ k ih =>
    cases Γ with
    | nil => simp at hk
    | cons y Γ' =>
      simp only [List.length_cons] at hk
      simp only [insertAt] at h
      cases h with
      | consNone h' =>
        obtain ⟨hu, he⟩ := ih (by omega) h'
        exact ⟨hu, .consNone he⟩
      | consUnr hu' h' =>
        obtain ⟨hu, he⟩ := ih (by omega) h'
        exact ⟨hu, .consUnr hu' he⟩

theorem ctxLookup_insertAt_none {k i : Nat} {Γ : Ctx} {T : Ty} (hk : k ≤ Γ.length)
    (h : CtxLookup (insertAt k none Γ) i T) :
    i ≠ k ∧ CtxLookup Γ (if i > k then i - 1 else i) T := by
  induction k generalizing Γ i with
  | zero =>
    cases h with
    | succNone h' => exact ⟨Nat.succ_ne_zero _, h'⟩
  | succ k ih =>
    cases Γ with
    | nil => simp at hk
    | cons y Γ' =>
      simp only [List.length_cons] at hk
      simp only [insertAt] at h
      cases h with
      | zero he =>
        refine ⟨Nat.zero_ne_add_one k, ?_⟩
        simp only [Nat.not_lt_zero, ↓reduceIte]
        exact .zero (ctxEmpty_insertAt_none (by omega) he)
      | @succNone _ j _ h' =>
        obtain ⟨hne, hl⟩ := ih (by omega) h'
        refine ⟨by omega, ?_⟩
        by_cases hgt : j > k
        · have hgt' : j + 1 > k + 1 := by omega
          simp only [hgt, ↓reduceIte] at hl
          simp only [hgt', ↓reduceIte]
          cases j with
          | zero => omega
          | succ j' => exact .succNone hl
        · have hgt' : ¬(j + 1 > k + 1) := by omega
          simp only [hgt, ↓reduceIte] at hl
          simp only [hgt', ↓reduceIte]
          exact .succNone hl
      | @succUnr _ j _ _ hu h' =>
        obtain ⟨hne, hl⟩ := ih (by omega) h'
        refine ⟨by omega, ?_⟩
        by_cases hgt : j > k
        · have hgt' : j + 1 > k + 1 := by omega
          simp only [hgt, ↓reduceIte] at hl
          simp only [hgt', ↓reduceIte]
          cases j with
          | zero => omega
          | succ j' => exact .succUnr hu hl
        · have hgt' : ¬(j + 1 > k + 1) := by omega
          simp only [hgt, ↓reduceIte] at hl
          simp only [hgt', ↓reduceIte]
          exact .succUnr hu hl

theorem ctxLookup_insertAt_some {k i : Nat} {S : Ty} {Γ : Ctx} {T : Ty} (hk : k ≤ Γ.length)
    (h : CtxLookup (insertAt k (some S) Γ) i T) :
    (i = k ∧ T = S ∧ CtxEmpty Γ) ∨
    (i ≠ k ∧ Unrestricted S ∧ CtxLookup Γ (if i > k then i - 1 else i) T) := by
  induction k generalizing Γ i with
  | zero =>
    cases h with
    | zero he => exact Or.inl ⟨rfl, rfl, he⟩
    | succUnr hu h' => exact Or.inr ⟨Nat.succ_ne_zero _, hu, h'⟩
  | succ k ih =>
    cases Γ with
    | nil => simp at hk
    | cons y Γ' =>
      simp only [List.length_cons] at hk
      simp only [insertAt] at h
      cases h with
      | zero he =>
        obtain ⟨hu, he'⟩ := ctxEmpty_insertAt_some (by omega) he
        refine Or.inr ⟨Nat.zero_ne_add_one k, hu, ?_⟩
        simp only [Nat.not_lt_zero, ↓reduceIte]
        exact .zero he'
      | @succNone _ j _ h' =>
        rcases ih (by omega) h' with ⟨rfl, rfl, he⟩ | ⟨hne, hu, hl⟩
        · exact Or.inl ⟨rfl, rfl, .consNone he⟩
        · refine Or.inr ⟨by omega, hu, ?_⟩
          by_cases hgt : j > k
          · have hgt' : j + 1 > k + 1 := by omega
            simp only [hgt, ↓reduceIte] at hl
            simp only [hgt', ↓reduceIte]
            cases j with
            | zero => omega
            | succ j' => exact .succNone hl
          · have hgt' : ¬(j + 1 > k + 1) := by omega
            simp only [hgt, ↓reduceIte] at hl
            simp only [hgt', ↓reduceIte]
            exact .succNone hl
      | @succUnr _ j _ _ hu0 h' =>
        rcases ih (by omega) h' with ⟨rfl, rfl, he⟩ | ⟨hne, hu, hl⟩
        · exact Or.inl ⟨rfl, rfl, .consUnr hu0 he⟩
        · refine Or.inr ⟨by omega, hu, ?_⟩
          by_cases hgt : j > k
          · have hgt' : j + 1 > k + 1 := by omega
            simp only [hgt, ↓reduceIte] at hl
            simp only [hgt', ↓reduceIte]
            cases j with
            | zero => omega
            | succ j' => exact .succUnr hu0 hl
          · have hgt' : ¬(j + 1 > k + 1) := by omega
            simp only [hgt, ↓reduceIte] at hl
            simp only [hgt', ↓reduceIte]
            exact .succUnr hu0 hl

theorem ctxSplit_length {Γ Γ₁ Γ₂ : Ctx} (h : CtxSplit Γ Γ₁ Γ₂) :
    Γ₁.length = Γ.length ∧ Γ₂.length = Γ.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | consNone _ ih | consLeft _ ih | consRight _ ih | consBoth _ _ ih =>
    simp [ih.1, ih.2]

theorem ctxSplit_insertAt_none {k : Nat} {Γ Γ₁ Γ₂ : Ctx} (hk : k ≤ Γ.length)
    (h : CtxSplit (insertAt k none Γ) Γ₁ Γ₂) :
    ∃ Γ₁' Γ₂', CtxSplit Γ Γ₁' Γ₂' ∧
      Γ₁ = insertAt k none Γ₁' ∧ Γ₂ = insertAt k none Γ₂' ∧
      k ≤ Γ₁'.length ∧ k ≤ Γ₂'.length := by
  induction k generalizing Γ Γ₁ Γ₂ with
  | zero =>
    cases h with
    | consNone hs =>
      exact ⟨_, _, hs, rfl, rfl, Nat.zero_le _, Nat.zero_le _⟩
  | succ k ih =>
    cases Γ with
    | nil => simp at hk
    | cons y Γ' =>
      simp only [List.length_cons] at hk
      simp only [insertAt] at h
      cases h with
      | consNone hs =>
        obtain ⟨a, b, hab, rfl, rfl, ha, hb⟩ := ih (by omega) hs
        exact ⟨none :: a, none :: b, .consNone hab, rfl, rfl, Nat.succ_le_succ ha, Nat.succ_le_succ hb⟩
      | consLeft hs =>
        obtain ⟨a, b, hab, rfl, rfl, ha, hb⟩ := ih (by omega) hs
        exact ⟨some _ :: a, none :: b, .consLeft hab, rfl, rfl, Nat.succ_le_succ ha, Nat.succ_le_succ hb⟩
      | consRight hs =>
        obtain ⟨a, b, hab, rfl, rfl, ha, hb⟩ := ih (by omega) hs
        exact ⟨none :: a, some _ :: b, .consRight hab, rfl, rfl, Nat.succ_le_succ ha, Nat.succ_le_succ hb⟩
      | consBoth hu hs =>
        obtain ⟨a, b, hab, rfl, rfl, ha, hb⟩ := ih (by omega) hs
        exact ⟨some _ :: a, some _ :: b, .consBoth hu hab, rfl, rfl, Nat.succ_le_succ ha, Nat.succ_le_succ hb⟩

theorem ctxSplit_insertAt_some {k : Nat} {S : Ty} {Γ Γ₁ Γ₂ : Ctx} (hk : k ≤ Γ.length)
    (h : CtxSplit (insertAt k (some S) Γ) Γ₁ Γ₂) :
    ∃ Γ₁' Γ₂', CtxSplit Γ Γ₁' Γ₂' ∧ k ≤ Γ₁'.length ∧ k ≤ Γ₂'.length ∧
      ((Γ₁ = insertAt k (some S) Γ₁' ∧ Γ₂ = insertAt k none Γ₂') ∨
       (Γ₁ = insertAt k none Γ₁' ∧ Γ₂ = insertAt k (some S) Γ₂') ∨
       (Unrestricted S ∧ Γ₁ = insertAt k (some S) Γ₁' ∧ Γ₂ = insertAt k (some S) Γ₂')) := by
  induction k generalizing Γ Γ₁ Γ₂ with
  | zero =>
    cases h with
    | consLeft hs => exact ⟨_, _, hs, Nat.zero_le _, Nat.zero_le _, Or.inl ⟨rfl, rfl⟩⟩
    | consRight hs => exact ⟨_, _, hs, Nat.zero_le _, Nat.zero_le _, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    | consBoth hu hs => exact ⟨_, _, hs, Nat.zero_le _, Nat.zero_le _, Or.inr (Or.inr ⟨hu, rfl, rfl⟩)⟩
  | succ k ih =>
    cases Γ with
    | nil => simp at hk
    | cons y Γ' =>
      simp only [List.length_cons] at hk
      simp only [insertAt] at h
      cases h with
      | consNone hs =>
        obtain ⟨a, b, hab, ha, hb, hcase⟩ := ih (by omega) hs
        refine ⟨none :: a, none :: b, .consNone hab, Nat.succ_le_succ ha, Nat.succ_le_succ hb, ?_⟩
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨hu, rfl, rfl⟩)
      | consLeft hs =>
        obtain ⟨a, b, hab, ha, hb, hcase⟩ := ih (by omega) hs
        refine ⟨some _ :: a, none :: b, .consLeft hab, Nat.succ_le_succ ha, Nat.succ_le_succ hb, ?_⟩
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨hu, rfl, rfl⟩)
      | consRight hs =>
        obtain ⟨a, b, hab, ha, hb, hcase⟩ := ih (by omega) hs
        refine ⟨none :: a, some _ :: b, .consRight hab, Nat.succ_le_succ ha, Nat.succ_le_succ hb, ?_⟩
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨hu, rfl, rfl⟩)
      | consBoth hu0 hs =>
        obtain ⟨a, b, hab, ha, hb, hcase⟩ := ih (by omega) hs
        refine ⟨some _ :: a, some _ :: b, .consBoth hu0 hab, Nat.succ_le_succ ha, Nat.succ_le_succ hb, ?_⟩
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨hu, rfl, rfl⟩)

theorem ctxSplit_empty_of_ctxEmpty {Γ : Ctx} (h : CtxEmpty Γ) :
    CtxSplit Γ Γ Γ := by
  induction h with
  | nil => exact .nil
  | consNone _ ih => exact .consNone ih
  | consUnr hu _ ih => exact .consBoth hu ih

/-- A resource footprint containing only read-only `shareLocs` (everything else empty). -/
structure Res.IsUnr (R : Res) : Prop where
  owned : ∀ ℓ, ¬R.ownedLocs ℓ
  direct : ∀ ℓ, ¬R.directLocs ℓ
  mutL : ∀ ℓ, ¬R.mutLocs ℓ
  paths : ∀ p, ¬R.mutPaths p
  hists : ∀ p, ¬R.histPaths p
  live : ∀ α, ¬R.liveLifs α
  future : ∀ α, ¬R.futureLifs α
  lends : ∀ δ, ¬R.lendIds δ

theorem Res.IsUnr.empty : Res.IsUnr Res.empty where
  owned := fun _ h => h
  direct := fun _ h => h
  mutL := fun _ h => h
  paths := fun _ h => h
  hists := fun _ h => h
  live := fun _ h => h
  future := fun _ h => h
  lends := fun _ h => h

theorem Res.IsUnr.singleShare (S : LocSet) : Res.IsUnr (Res.singleShare S) where
  owned := fun _ h => h
  direct := fun _ h => h
  mutL := fun _ h => h
  paths := fun _ h => h
  hists := fun _ h => h
  live := fun _ h => h
  future := fun _ h => h
  lends := fun _ h => h

theorem Res.IsUnr.singleEnd (α : Lif) : Res.IsUnr (Res.singleEnd α) where
  owned := fun _ h => h
  direct := fun _ h => h
  mutL := fun _ h => h
  paths := fun _ h => h
  hists := fun _ h => h
  live := fun _ h => h
  future := fun _ h => h
  lends := fun _ h => h

theorem Res.IsUnr.union {R₁ R₂ : Res} (h1 : R₁.IsUnr) (h2 : R₂.IsUnr) :
    (Res.union R₁ R₂).IsUnr where
  owned := fun ℓ h => h.elim (h1.owned ℓ) (h2.owned ℓ)
  direct := fun ℓ h => h.elim (h1.direct ℓ) (h2.direct ℓ)
  mutL := fun ℓ h => h.elim (h1.mutL ℓ) (h2.mutL ℓ)
  paths := fun p h => h.elim (h1.paths p) (h2.paths p)
  hists := fun p h => h.elim (h1.hists p) (h2.hists p)
  live := fun α h => h.elim (h1.live α) (h2.live α)
  future := fun α h => h.elim (h1.future α) (h2.future α)
  lends := fun δ h => h.elim (h1.lends δ) (h2.lends δ)

theorem Res.IsUnr.disj_self {R : Res} (h : R.IsUnr) : Res.Disj R R where
  owned := fun ℓ ⟨a, _⟩ => h.owned ℓ a
  directMutL := fun ℓ ⟨a, _⟩ => h.direct ℓ a
  directMutR := fun ℓ ⟨a, _⟩ => h.direct ℓ a
  directShareL := fun ℓ ⟨a, _⟩ => h.direct ℓ a
  directShareR := fun ℓ ⟨a, _⟩ => h.direct ℓ a
  mutMut := fun ℓ ⟨a, _⟩ => h.mutL ℓ a
  mutShareL := fun ℓ ⟨a, _⟩ => h.mutL ℓ a
  mutShareR := fun ℓ ⟨a, _⟩ => h.mutL ℓ a
  paths := fun p _ hp _ => False.elim (h.paths p hp)
  histMutL := fun p _ hp _ => False.elim (h.hists p hp)
  histMutR := fun p _ hp _ => False.elim (h.hists p hp)
  histHist := fun p _ hp _ => False.elim (h.hists p hp)
  live := fun α ⟨a, _⟩ => h.live α a
  future := fun α ⟨a, _⟩ => h.future α a
  lends := fun δ ⟨a, _⟩ => h.lends δ a
  liveEndL := fun α ⟨a, _⟩ => h.live α a
  liveEndR := fun α ⟨a, _⟩ => h.live α a

theorem Res.IsUnr.weak_empty_left {R₁ R₂ : Res} (h : R₁.IsUnr) :
    Res.Weak R₂ (Res.union R₁ R₂) where
  owned := fun ℓ => ⟨fun h2 => Or.inr h2, fun h12 => h12.elim (fun h1 => False.elim (h.owned ℓ h1)) id⟩
  direct := fun _ h2 => Or.inr h2
  mutL := fun _ h2 => Or.inr h2
  shareL := fun _ h2 => Or.inr h2
  paths := fun _ h2 => Or.inr h2
  hists := fun _ h2 => Or.inr h2
  live := fun _ h2 => Or.inr h2
  future := fun _ h2 => Or.inr h2
  lends := fun _ h2 => Or.inr h2
  ends := fun _ h2 => Or.inr h2

theorem Res.IsUnr.weak_dup {R₁ R₂L R₂R : Res} (_h : R₁.IsUnr) :
    Res.Weak (Res.union (Res.union R₁ R₂L) (Res.union R₁ R₂R))
             (Res.union R₁ (Res.union R₂L R₂R)) where
  owned := fun ℓ => by
    constructor
    · rintro ((h1 | hL) | (h1 | hR))
      · exact Or.inl h1
      · exact Or.inr (Or.inl hL)
      · exact Or.inl h1
      · exact Or.inr (Or.inr hR)
    · rintro (h1 | (hL | hR))
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr hL)
      · exact Or.inr (Or.inr hR)
  direct := fun _ h => by rcases h with (a | b) | (a | c) <;> simp [Res.union, LocUnion, *]
  mutL := fun _ h => by rcases h with (a | b) | (a | c) <;> simp [Res.union, LocUnion, *]
  shareL := fun _ h => by rcases h with (a | b) | (a | c) <;> simp [Res.union, LocUnion, *]
  paths := fun _ h => by rcases h with (a | b) | (a | c) <;> simp [Res.union, PathUnion, *]
  hists := fun _ h => by rcases h with (a | b) | (a | c) <;> simp [Res.union, PathUnion, *]
  live := fun _ h => by rcases h with (a | b) | (a | c) <;> simp [Res.union, *]
  future := fun _ h => by rcases h with (a | b) | (a | c) <;> simp [Res.union, *]
  lends := fun _ h => by rcases h with (a | b) | (a | c) <;> simp [Res.union, *]
  ends := fun _ h => by rcases h with (a | b) | (a | c) <;> simp [Res.union, *]

private theorem unrestricted_val_shrink_aux {M W Γ R vm vh T}
    (h : ExprAssoc M W Γ R vm vh T) :
    Γ = [] → Unrestricted T → IsVal vm → IsVal vh →
    ∃ R₀, Res.Weak R₀ R ∧ R₀.IsUnr ∧ ExprAssoc M W [] R₀ vm vh T := by
  match h with
  | .weak hw h' =>
    intro hΓ hu hvm hvh
    obtain ⟨R₀, hw0, hu0, he0⟩ := unrestricted_val_shrink_aux h' hΓ hu hvm hvh
    exact ⟨R₀, hw0.trans hw, hu0, he0⟩
  | .var hl => intro hΓ _ _ _; subst hΓ; cases hl
  | .unit _ => intro _ _ _ _; exact ⟨Res.empty, .refl _, .empty, .unit .nil⟩
  | .nat n _ => intro _ _ _ _; exact ⟨Res.empty, .refl _, .empty, .nat n .nil⟩
  | .bool b _ => intro _ _ _ _; exact ⟨Res.empty, .refl _, .empty, .bool b .nil⟩
  | .endVal _ hdead heq =>
    intro _ _ _ _; exact ⟨Res.singleEnd _, .refl _, .singleEnd _, .endVal .nil hdead heq⟩
  | .shareVal _ hsa => intro _ _ _ _; exact ⟨Res.singleShare _, .refl _, .singleShare _, .shareVal .nil hsa⟩
  | .pair hsp hd h1 h2 =>
    have ih1 := unrestricted_val_shrink_aux h1
    have ih2 := unrestricted_val_shrink_aux h2
    intro hΓ hu hvm hvh
    subst hΓ; cases hsp
    cases hu with | pair hu1 hu2 =>
    cases hvm with | pair hvm1 hvm2 =>
    cases hvh with | pair hvh1 hvh2 =>
    obtain ⟨R1, hw1, hu1', he1⟩ := ih1 rfl hu1 hvm1 hvh1
    obtain ⟨R2, hw2, hu2', he2⟩ := ih2 rfl hu2 hvm2 hvh2
    exact ⟨Res.union R1 R2, hw1.union_mono hw2, hu1'.union hu2',
      .pair .nil (hd.mono hw1 hw2) he1 he2⟩
  | .add _ _ _ _ | .letIn _ _ _ _ | .letPair _ _ _ _ | .par _ _ _ _
  | .newRef _ _ | .freeRef _ | .withLifetime _ _ _ _ | .endLifetime _
  | .reclaim _ _ _ _ | .borrow _ _ _ _ _ | .joinMut _ | .dropMut _
  | .share _ | .copyShare _ | .dropShare _ | .copyValMut _ _ | .copyValShare _ _
  | .splitMut _ | .splitShare _ | .execBO _ _ _ _ | .execCont _ _ _ _ _ =>
    intro _ _ hvm _; cases hvm
  | .pureBO _ | .bindBO _ _ _ _ | .sexecBO _ _ _ _ | .parBO _ _ _ _
  | .derefMut _ _ | .derefShare _ _ | .readMut _ _ _ | .updateRef _ _ _ _ _
  | .refVal _ _ _ | .nowVal _ _ _ | .mutVal _ _ | .lendVal _ _ _ _ _ _ _ _ =>
    intro _ hu _ _; cases hu

/-- Every associated value of an `Unrestricted` type can be shrunk to an `IsUnr` footprint. -/
theorem unrestricted_val_shrink {M W R vm vh T}
    (hu : Unrestricted T) (h : ExprAssoc M W [] R vm vh T) (hvm : IsVal vm) (hvh : IsVal vh) :
    ∃ R₀, Res.Weak R₀ R ∧ R₀.IsUnr ∧ ExprAssoc M W [] R₀ vm vh T :=
  unrestricted_val_shrink_aux h rfl hu hvm hvh

theorem ctxEmpty_append {Γ Δ : Ctx} (h1 : CtxEmpty Γ) (h2 : CtxEmpty Δ) :
    CtxEmpty (Γ ++ Δ) := by
  induction h1 with
  | nil => exact h2
  | consNone _ ih => exact .consNone ih
  | consUnr hu _ ih => exact .consUnr hu ih

theorem ctxLookup_append {Γ Δ : Ctx} {i : Nat} {T : Ty}
    (h : CtxLookup Γ i T) (hΔ : CtxEmpty Δ) : CtxLookup (Γ ++ Δ) i T := by
  induction h with
  | zero he => exact .zero (ctxEmpty_append he hΔ)
  | succNone _ ih => exact .succNone ih
  | succUnr hu _ ih => exact .succUnr hu ih

theorem ctxSplit_append {Γ Γ₁ Γ₂ Δ : Ctx}
    (h : CtxSplit Γ Γ₁ Γ₂) (hΔ : CtxEmpty Δ) :
    CtxSplit (Γ ++ Δ) (Γ₁ ++ Δ) (Γ₂ ++ Δ) := by
  induction h with
  | nil => exact ctxSplit_empty_of_ctxEmpty hΔ
  | consNone _ ih => exact .consNone ih
  | consLeft _ ih => exact .consLeft ih
  | consRight _ ih => exact .consRight ih
  | consBoth hu _ ih => exact .consBoth hu ih

/-- Weakening any associated expression by appending an empty/unrestricted context `Δ`. -/
theorem ExprAssoc.weaken_append_ctx {M W Γ Δ R em eh T}
    (hΔ : CtxEmpty Δ) (h : ExprAssoc M W Γ R em eh T) :
    ExprAssoc M W (Γ ++ Δ) R em eh T := by
  match h with
  | .weak hw h' => exact .weak hw (h'.weaken_append_ctx hΔ)
  | .var hl => exact .var (ctxLookup_append hl hΔ)
  | .unit he => exact .unit (ctxEmpty_append he hΔ)
  | .nat n he => exact .nat n (ctxEmpty_append he hΔ)
  | .bool b he => exact .bool b (ctxEmpty_append he hΔ)
  | .add hsp hd h1 h2 => exact .add (ctxSplit_append hsp hΔ) hd (h1.weaken_append_ctx hΔ) (h2.weaken_append_ctx hΔ)
  | .pair hsp hd h1 h2 => exact .pair (ctxSplit_append hsp hΔ) hd (h1.weaken_append_ctx hΔ) (h2.weaken_append_ctx hΔ)
  | .letIn hsp hd h1 h2 => exact .letIn (ctxSplit_append hsp hΔ) hd (h1.weaken_append_ctx hΔ) (h2.weaken_append_ctx hΔ)
  | .letPair hsp hd h1 h2 => exact .letPair (ctxSplit_append hsp hΔ) hd (h1.weaken_append_ctx hΔ) (h2.weaken_append_ctx hΔ)
  | .par hsp hd h1 h2 => exact .par (ctxSplit_append hsp hΔ) hd (h1.weaken_append_ctx hΔ) (h2.weaken_append_ctx hΔ)
  | .newRef hc h1 => exact .newRef hc (h1.weaken_append_ctx hΔ)
  | .freeRef h1 => exact .freeRef (h1.weaken_append_ctx hΔ)
  | .withLifetime α hu hf h1 => exact .withLifetime α hu hf (h1.weaken_append_ctx hΔ)
  | .endLifetime h1 => exact .endLifetime (h1.weaken_append_ctx hΔ)
  | .reclaim hsp hd h1 h2 => exact .reclaim (ctxSplit_append hsp hΔ) hd (h1.weaken_append_ctx hΔ) (h2.weaken_append_ctx hΔ)
  | .borrow hsp hd hb h1 h2 => exact .borrow (ctxSplit_append hsp hΔ) hd hb (h1.weaken_append_ctx hΔ) (h2.weaken_append_ctx hΔ)
  | .joinMut h1 => exact .joinMut (h1.weaken_append_ctx hΔ)
  | .dropMut h1 => exact .dropMut (h1.weaken_append_ctx hΔ)
  | .share h1 => exact .share (h1.weaken_append_ctx hΔ)
  | .copyShare h1 => exact .copyShare (h1.weaken_append_ctx hΔ)
  | .dropShare h1 => exact .dropShare (h1.weaken_append_ctx hΔ)
  | .copyValMut hb h1 => exact .copyValMut hb (h1.weaken_append_ctx hΔ)
  | .copyValShare hb h1 => exact .copyValShare hb (h1.weaken_append_ctx hΔ)
  | .splitMut h1 => exact .splitMut (h1.weaken_append_ctx hΔ)
  | .splitShare h1 => exact .splitShare (h1.weaken_append_ctx hΔ)
  | .execBO hsp hd h1 h2 => exact .execBO (ctxSplit_append hsp hΔ) hd (h1.weaken_append_ctx hΔ) (h2.weaken_append_ctx hΔ)
  | .pureBO h1 => exact .pureBO (h1.weaken_append_ctx hΔ)
  | .bindBO hsp hd h1 h2 => exact .bindBO (ctxSplit_append hsp hΔ) hd (h1.weaken_append_ctx hΔ) (h2.weaken_append_ctx hΔ)
  | .sexecBO hsp hd h1 h2 => exact .sexecBO (ctxSplit_append hsp hΔ) hd (h1.weaken_append_ctx hΔ) (h2.weaken_append_ctx hΔ)
  | .parBO hsp hd h1 h2 => exact .parBO (ctxSplit_append hsp hΔ) hd (h1.weaken_append_ctx hΔ) (h2.weaken_append_ctx hΔ)
  | .derefMut hsub h1 => exact .derefMut hsub (h1.weaken_append_ctx hΔ)
  | .derefShare hsub h1 => exact .derefShare hsub (h1.weaken_append_ctx hΔ)
  | .readMut hb hsub h1 => exact .readMut hb hsub (h1.weaken_append_ctx hΔ)
  | .updateRef hsp hd hsub h1 h2 => exact .updateRef (ctxSplit_append hsp hΔ) hd hsub (h1.weaken_append_ctx hΔ) (h2.weaken_append_ctx hΔ)
  | .refVal he hc hcov => exact .refVal (ctxEmpty_append he hΔ) hc hcov
  | .nowVal he hl heq => exact .nowVal (ctxEmpty_append he hΔ) hl heq
  | .endVal he hd heq => exact .endVal (ctxEmpty_append he hΔ) hd heq
  | .mutVal he hb => exact .mutVal (ctxEmpty_append he hΔ) hb
  | .shareVal he hs => exact .shareVal (ctxEmpty_append he hΔ) hs
  | .lendVal he hbor hne hm hh hcm hch hb => exact .lendVal (ctxEmpty_append he hΔ) hbor hne hm hh hcm hch hb
  | .execCont he hl heq hn hbo => exact .execCont (ctxEmpty_append he hΔ) hl heq hn hbo

theorem ExprAssoc.weaken_empty_ctx {M W Γ R em eh T}
    (he : CtxEmpty Γ) (h : ExprAssoc M W [] R em eh T) :
    ExprAssoc M W Γ R em eh T :=
  h.weaken_append_ctx he

theorem CellAssoc.closed {M S vm vh T} (h : CellAssoc M S vm vh T) :
    ClosedExpr vm ∧ ClosedExpr vh := by
  induction h with
  | unit | nat _ | bool _ => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | pair _ _ _ ih1 ih2 =>
    exact ⟨fun k v => by simp [subst, ih1.1 k v, ih2.1 k v],
           fun k v => by simp [subst, ih1.2 k v, ih2.2 k v]⟩
  | ref _ _ _ ih =>
    exact ⟨fun _ _ => rfl, fun k v => by simp [subst, ih.2 k v]⟩

theorem BorrowAssoc.closed {M W bMax anc So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T) :
    ClosedExpr vm ∧ ClosedExpr vh := by
  induction h with
  | unit _ | nat _ _ | bool _ _ => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | pair _ _ _ _ _ ih1 ih2 =>
    exact ⟨fun k v => by simp [subst, ih1.1 k v, ih2.1 k v],
           fun k v => by simp [subst, ih1.2 k v, ih2.2 k v]⟩
  | ref hc _ => exact hc.closed
  | mutLive _ _ _ _ _ _ _ ih =>
    exact ⟨fun k v => by simp [subst, ih.1 k v], fun k v => by simp [subst, ih.2 k v]⟩
  | mutDead _ _ hsk =>
    exact ⟨fun k v => by simp [subst, hsk.closed.1 k v],
           fun k v => by simp [subst, hsk.closed.2 k v]⟩

theorem ReadAssoc.closed {M W anc Sv vm vh T} (h : ReadAssoc M W anc Sv vm vh T) :
    ClosedExpr vm ∧ ClosedExpr vh := by
  induction h with
  | unit | nat _ | bool _ => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | pair _ _ ih1 ih2 =>
    exact ⟨fun k v => by simp [subst, ih1.1 k v, ih2.1 k v],
           fun k v => by simp [subst, ih1.2 k v, ih2.2 k v]⟩
  | ref hc _ => exact hc.closed
  | mutSkel hsk =>
    exact ⟨fun k v => by simp [subst, hsk.closed.1 k v],
           fun k v => by simp [subst, hsk.closed.2 k v]⟩

theorem ShareAssoc.closed {M W Sv vm vh T} (h : ShareAssoc M W Sv vm vh T) :
    ClosedExpr vm ∧ ClosedExpr vh := by
  cases h with
  | shareLive _ _ hr =>
    exact ⟨fun k v => by simp [subst, hr.closed.1 k v],
           fun k v => by simp [subst, hr.closed.2 k v]⟩
  | shareDead _ hsk =>
    exact ⟨fun k v => by simp [subst, hsk.closed.1 k v],
           fun k v => by simp [subst, hsk.closed.2 k v]⟩

theorem ctxLookup_lt {Γ : Ctx} {i : Nat} {T : Ty} (h : CtxLookup Γ i T) : i < Γ.length := by
  induction h with
  | zero => exact Nat.zero_lt_succ _
  | succNone _ ih => exact Nat.succ_lt_succ ih
  | succUnr _ _ ih => exact Nat.succ_lt_succ ih

mutual

theorem exprAssoc_subst_ge {M W Γ R em eh T} (h : ExprAssoc M W Γ R em eh T) :
    ∀ k, Γ.length ≤ k → ∀ vm vh, subst k vm em = em ∧ subst k vh eh = eh := by
  match h with
  | .weak _ h' => exact exprAssoc_subst_ge h'
  | .var (i := i) hl =>
    intro k hk vm vh
    have hlt := ctxLookup_lt hl
    have hne : i ≠ k := by omega
    have hng : ¬(i > k) := by omega
    simp [subst, hne, hng]
  | .unit _ | .nat _ _ | .bool _ _ | .nowVal _ _ _ | .endVal _ _ _ =>
    intro _ _ _ _; exact ⟨rfl, rfl⟩
  | .add hsp _ h1 h2 =>
    intro k hk vm vh
    obtain ⟨hl1, hl2⟩ := ctxSplit_length hsp
    have i1 := exprAssoc_subst_ge h1 k (by omega) vm vh
    have i2 := exprAssoc_subst_ge h2 k (by omega) vm vh
    simp [subst, i1.1, i1.2, i2.1, i2.2]
  | .pair hsp _ h1 h2 =>
    intro k hk vm vh
    obtain ⟨hl1, hl2⟩ := ctxSplit_length hsp
    have i1 := exprAssoc_subst_ge h1 k (by omega) vm vh
    have i2 := exprAssoc_subst_ge h2 k (by omega) vm vh
    simp [subst, i1.1, i1.2, i2.1, i2.2]
  | .letIn hsp _ h1 h2 =>
    intro k hk vm vh
    obtain ⟨hl1, hl2⟩ := ctxSplit_length hsp
    have i1 := exprAssoc_subst_ge h1 k (by omega) vm vh
    have i2 := exprAssoc_subst_ge h2 (k + 1) (by simp [hl2]; omega) vm vh
    simp [subst, i1.1, i1.2, i2.1, i2.2]
  | .letPair hsp _ h1 h2 =>
    intro k hk vm vh
    obtain ⟨hl1, hl2⟩ := ctxSplit_length hsp
    have i1 := exprAssoc_subst_ge h1 k (by omega) vm vh
    have i2 := exprAssoc_subst_ge h2 (k + 2) (by simp [hl2]; omega) vm vh
    simp [subst, i1.1, i1.2, i2.1, i2.2]
  | .par hsp _ h1 h2 =>
    intro k hk vm vh
    obtain ⟨hl1, hl2⟩ := ctxSplit_length hsp
    have i1 := exprAssoc_subst_ge h1 k (by omega) vm vh
    have i2 := exprAssoc_subst_ge h2 k (by omega) vm vh
    simp [subst, i1.1, i1.2, i2.1, i2.2]
  | .newRef _ h1 | .freeRef h1 | .endLifetime h1 | .joinMut h1 | .dropMut h1
  | .share h1 | .copyShare h1 | .dropShare h1 | .copyValMut _ h1 | .copyValShare _ h1
  | .splitMut h1 | .splitShare h1 | .pureBO h1 | .derefMut _ h1 | .derefShare _ h1
  | .readMut _ _ h1 =>
    intro k hk vm vh
    have i1 := exprAssoc_subst_ge h1 k hk vm vh
    simp [subst, i1.1, i1.2]
  | .withLifetime _ _ _ h1 =>
    intro k hk vm vh
    have i1 := exprAssoc_subst_ge h1 (k + 1) (by simp; omega) vm vh
    simp [subst, i1.1, i1.2]
  | .reclaim hsp _ h1 h2 | .borrow hsp _ _ h1 h2 | .execBO hsp _ h1 h2
  | .sexecBO hsp _ h1 h2 | .parBO hsp _ h1 h2 | .updateRef hsp _ _ h1 h2 =>
    intro k hk vm vh
    obtain ⟨hl1, hl2⟩ := ctxSplit_length hsp
    have i1 := exprAssoc_subst_ge h1 k (by omega) vm vh
    have i2 := exprAssoc_subst_ge h2 k (by omega) vm vh
    simp [subst, i1.1, i1.2, i2.1, i2.2]
  | .bindBO hsp _ h1 h2 =>
    intro k hk vm vh
    obtain ⟨hl1, hl2⟩ := ctxSplit_length hsp
    have i1 := exprAssoc_subst_ge h1 k (by omega) vm vh
    have i2 := exprAssoc_subst_ge h2 (k + 1) (by simp [hl2]; omega) vm vh
    simp [subst, i1.1, i1.2, i2.1, i2.2]
  | .refVal _ hc _ =>
    intro k _ vm vh
    exact ⟨hc.closed.1 k vm, hc.closed.2 k vh⟩
  | .mutVal _ hb =>
    intro k _ vm vh
    exact ⟨hb.closed.1 k vm, hb.closed.2 k vh⟩
  | .shareVal _ hs =>
    intro k _ vm vh
    exact ⟨hs.closed.1 k vm, hs.closed.2 k vh⟩
  | .lendVal _ _ _ _ _ hcm hch _ =>
    intro k _ vm vh
    simp [subst, hcm k vm, hch k vh]
  | .execCont _ _ _ _ hbo =>
    intro k _ vm vh
    have ib := boAssoc_subst_ge hbo k vm vh
    simp [subst, ib.1, ib.2]

theorem boAssoc_subst_ge {M W L R Hpre Hacc em eh T} (h : BOAssoc M W L R Hpre Hacc em eh T) :
    ∀ k vm vh, subst k vm em = em ∧ subst k vh eh = eh := by
  match h with
  | .weak _ h' => exact boAssoc_subst_ge h'
  | .done _ _ _ _ he =>
    intro k vm vh
    have ie := exprAssoc_subst_ge he k (Nat.zero_le _) vm vh
    simp [subst, ie.1, ie.2]
  | .exe _ _ he =>
    intro k vm vh
    have ie := exprAssoc_subst_ge he k (Nat.zero_le _) vm vh
    simp [subst, ie.1, ie.2]
  | .bind _ _ _ _ h1 h2 =>
    intro k vm vh
    have i1 := boAssoc_subst_ge h1 k vm vh
    have i2 := exprAssoc_subst_ge h2 (k + 1) (by simp) vm vh
    simp [subst, i1.1, i1.2, i2.1, i2.2]
  | .sexec _ _ _ _ _ _ h1 =>
    intro k vm vh
    have i1 := boAssoc_subst_ge h1 k vm vh
    simp [subst, i1.1, i1.2]
  | .par _ _ _ _ h1 h2 =>
    intro k vm vh
    have i1 := boAssoc_subst_ge h1 k vm vh
    have i2 := boAssoc_subst_ge h2 k vm vh
    simp [subst, i1.1, i1.2, i2.1, i2.2]

end

private theorem subst_none_aux {M W Γ₀ R em eh T}
    (h : ExprAssoc M W Γ₀ R em eh T) :
    ∀ (Γ : Ctx) (k : Nat), k ≤ Γ.length → Γ₀ = insertAt k none Γ →
    ∀ (vm vh : Expr), ExprAssoc M W Γ R (subst k vm em) (subst k vh eh) T := by
  match h with
  | .weak hw h' => intro Γ k hk hΓ vm vh; exact .weak hw (subst_none_aux h' Γ k hk hΓ vm vh)
  | .var hl =>
    intro Γ k hk hΓ vm vh; subst hΓ
    obtain ⟨hne, hl'⟩ := ctxLookup_insertAt_none hk hl
    simp only [subst, ite_eq_right_iff.mpr (fun heq => absurd heq hne)]
    split
    · next hgt => simp only [hgt, ↓reduceIte] at hl'; exact .var hl'
    · next hgt => simp only [hgt, ↓reduceIte] at hl'; exact .var hl'
  | .unit he => intro Γ k hk hΓ _ _; subst hΓ; exact .unit (ctxEmpty_insertAt_none hk he)
  | .nat n he => intro Γ k hk hΓ _ _; subst hΓ; exact .nat n (ctxEmpty_insertAt_none hk he)
  | .bool b he => intro Γ k hk hΓ _ _; subst hΓ; exact .bool b (ctxEmpty_insertAt_none hk he)
  | .add hsp hd h1 h2 =>
    have ih1 := subst_none_aux h1; have ih2 := subst_none_aux h2
    intro Γ k hk hΓ vm vh; subst hΓ
    obtain ⟨a, b, hab, rfl, rfl, ha, hb⟩ := ctxSplit_insertAt_none hk hsp
    exact .add hab hd (ih1 a k ha rfl vm vh) (ih2 b k hb rfl vm vh)
  | .pair hsp hd h1 h2 =>
    have ih1 := subst_none_aux h1; have ih2 := subst_none_aux h2
    intro Γ k hk hΓ vm vh; subst hΓ
    obtain ⟨a, b, hab, rfl, rfl, ha, hb⟩ := ctxSplit_insertAt_none hk hsp
    exact .pair hab hd (ih1 a k ha rfl vm vh) (ih2 b k hb rfl vm vh)
  | .letIn hsp hd h1 h2 =>
    have ih1 := subst_none_aux h1; have ih2 := subst_none_aux h2
    intro Γ k hk hΓ vm vh; subst hΓ
    obtain ⟨a, b, hab, rfl, rfl, ha, hb⟩ := ctxSplit_insertAt_none hk hsp
    exact .letIn hab hd (ih1 a k ha rfl vm vh) (ih2 (some _ :: b) (k + 1) (Nat.succ_le_succ hb) rfl vm vh)
  | .letPair hsp hd h1 h2 =>
    have ih1 := subst_none_aux h1; have ih2 := subst_none_aux h2
    intro Γ k hk hΓ vm vh; subst hΓ
    obtain ⟨a, b, hab, rfl, rfl, ha, hb⟩ := ctxSplit_insertAt_none hk hsp
    exact .letPair hab hd (ih1 a k ha rfl vm vh)
      (ih2 (some _ :: some _ :: b) (k + 2) (Nat.succ_le_succ (Nat.succ_le_succ hb)) rfl vm vh)
  | .par hsp hd h1 h2 =>
    have ih1 := subst_none_aux h1; have ih2 := subst_none_aux h2
    intro Γ k hk hΓ vm vh; subst hΓ
    obtain ⟨a, b, hab, rfl, rfl, ha, hb⟩ := ctxSplit_insertAt_none hk hsp
    exact .par hab hd (ih1 a k ha rfl vm vh) (ih2 b k hb rfl vm vh)
  | .newRef hc h1 => intro Γ k hk hΓ vm vh; exact .newRef hc (subst_none_aux h1 Γ k hk hΓ vm vh)
  | .freeRef h1 => intro Γ k hk hΓ vm vh; exact .freeRef (subst_none_aux h1 Γ k hk hΓ vm vh)
  | .withLifetime α hu hf h1 =>
    have ih1 := subst_none_aux h1
    intro Γ k hk hΓ vm vh; subst hΓ
    exact .withLifetime α hu hf (ih1 (some (.nowL α) :: Γ) (k + 1) (Nat.succ_le_succ hk) rfl vm vh)
  | .endLifetime h1 => intro Γ k hk hΓ vm vh; exact .endLifetime (subst_none_aux h1 Γ k hk hΓ vm vh)
  | .reclaim hsp hd h1 h2 =>
    have ih1 := subst_none_aux h1; have ih2 := subst_none_aux h2
    intro Γ k hk hΓ vm vh; subst hΓ
    obtain ⟨a, b, hab, rfl, rfl, ha, hb⟩ := ctxSplit_insertAt_none hk hsp
    exact .reclaim hab hd (ih1 a k ha rfl vm vh) (ih2 b k hb rfl vm vh)
  | .borrow hsp hd hb h1 h2 =>
    have ih1 := subst_none_aux h1; have ih2 := subst_none_aux h2
    intro Γ k hk hΓ vm vh; subst hΓ
    obtain ⟨a, b, hab, rfl, rfl, ha, hb'⟩ := ctxSplit_insertAt_none hk hsp
    exact .borrow hab hd hb (ih1 a k ha rfl vm vh) (ih2 b k hb' rfl vm vh)
  | .joinMut h1 => intro Γ k hk hΓ vm vh; exact .joinMut (subst_none_aux h1 Γ k hk hΓ vm vh)
  | .dropMut h1 => intro Γ k hk hΓ vm vh; exact .dropMut (subst_none_aux h1 Γ k hk hΓ vm vh)
  | .share h1 => intro Γ k hk hΓ vm vh; exact .share (subst_none_aux h1 Γ k hk hΓ vm vh)
  | .copyShare h1 => intro Γ k hk hΓ vm vh; exact .copyShare (subst_none_aux h1 Γ k hk hΓ vm vh)
  | .dropShare h1 => intro Γ k hk hΓ vm vh; exact .dropShare (subst_none_aux h1 Γ k hk hΓ vm vh)
  | .copyValMut hb h1 => intro Γ k hk hΓ vm vh; exact .copyValMut hb (subst_none_aux h1 Γ k hk hΓ vm vh)
  | .copyValShare hb h1 => intro Γ k hk hΓ vm vh; exact .copyValShare hb (subst_none_aux h1 Γ k hk hΓ vm vh)
  | .splitMut h1 => intro Γ k hk hΓ vm vh; exact .splitMut (subst_none_aux h1 Γ k hk hΓ vm vh)
  | .splitShare h1 => intro Γ k hk hΓ vm vh; exact .splitShare (subst_none_aux h1 Γ k hk hΓ vm vh)
  | .execBO hsp hd h1 h2 =>
    have ih1 := subst_none_aux h1; have ih2 := subst_none_aux h2
    intro Γ k hk hΓ vm vh; subst hΓ
    obtain ⟨a, b, hab, rfl, rfl, ha, hb⟩ := ctxSplit_insertAt_none hk hsp
    exact .execBO hab hd (ih1 a k ha rfl vm vh) (ih2 b k hb rfl vm vh)
  | .pureBO h1 => intro Γ k hk hΓ vm vh; exact .pureBO (subst_none_aux h1 Γ k hk hΓ vm vh)
  | .bindBO hsp hd h1 h2 =>
    have ih1 := subst_none_aux h1; have ih2 := subst_none_aux h2
    intro Γ k hk hΓ vm vh; subst hΓ
    obtain ⟨a, b, hab, rfl, rfl, ha, hb⟩ := ctxSplit_insertAt_none hk hsp
    exact .bindBO hab hd (ih1 a k ha rfl vm vh) (ih2 (some _ :: b) (k + 1) (Nat.succ_le_succ hb) rfl vm vh)
  | .sexecBO hsp hd h1 h2 =>
    have ih1 := subst_none_aux h1; have ih2 := subst_none_aux h2
    intro Γ k hk hΓ vm vh; subst hΓ
    obtain ⟨a, b, hab, rfl, rfl, ha, hb⟩ := ctxSplit_insertAt_none hk hsp
    exact .sexecBO hab hd (ih1 a k ha rfl vm vh) (ih2 b k hb rfl vm vh)
  | .parBO hsp hd h1 h2 =>
    have ih1 := subst_none_aux h1; have ih2 := subst_none_aux h2
    intro Γ k hk hΓ vm vh; subst hΓ
    obtain ⟨a, b, hab, rfl, rfl, ha, hb⟩ := ctxSplit_insertAt_none hk hsp
    exact .parBO hab hd (ih1 a k ha rfl vm vh) (ih2 b k hb rfl vm vh)
  | .derefMut hsub h1 => intro Γ k hk hΓ vm vh; exact .derefMut hsub (subst_none_aux h1 Γ k hk hΓ vm vh)
  | .derefShare hsub h1 => intro Γ k hk hΓ vm vh; exact .derefShare hsub (subst_none_aux h1 Γ k hk hΓ vm vh)
  | .readMut hb hsub h1 => intro Γ k hk hΓ vm vh; exact .readMut hb hsub (subst_none_aux h1 Γ k hk hΓ vm vh)
  | .updateRef hsp hd hsub h1 h2 =>
    have ih1 := subst_none_aux h1; have ih2 := subst_none_aux h2
    intro Γ k hk hΓ vm vh; subst hΓ
    obtain ⟨a, b, hab, rfl, rfl, ha, hb⟩ := ctxSplit_insertAt_none hk hsp
    exact .updateRef hab hd hsub (ih1 a k ha rfl vm vh) (ih2 b k hb rfl vm vh)
  | .refVal he hc hcov =>
    intro Γ k hk hΓ vm vh; subst hΓ
    rw [hc.closed.1 k vm, hc.closed.2 k vh]
    exact .refVal (ctxEmpty_insertAt_none hk he) hc hcov
  | .nowVal he hl heq => intro Γ k hk hΓ _ _; subst hΓ; exact .nowVal (ctxEmpty_insertAt_none hk he) hl heq
  | .endVal he hd heq => intro Γ k hk hΓ _ _; subst hΓ; exact .endVal (ctxEmpty_insertAt_none hk he) hd heq
  | .mutVal he hb =>
    intro Γ k hk hΓ vm vh; subst hΓ
    rw [hb.closed.1 k vm, hb.closed.2 k vh]
    exact .mutVal (ctxEmpty_insertAt_none hk he) hb
  | .shareVal he hs =>
    intro Γ k hk hΓ vm vh; subst hΓ
    rw [hs.closed.1 k vm, hs.closed.2 k vh]
    exact .shareVal (ctxEmpty_insertAt_none hk he) hs
  | .lendVal he hbor hne hm hh hcm hch hb =>
    intro Γ k hk hΓ vm vh; subst hΓ
    simp only [subst, hcm k vm, hch k vh]
    exact .lendVal (ctxEmpty_insertAt_none hk he) hbor hne hm hh hcm hch hb
  | .execCont he hl heq hn hbo =>
    intro Γ k hk hΓ vm vh; subst hΓ
    have ib := boAssoc_subst_ge hbo k vm vh
    simp only [subst, ib.1, ib.2]
    exact .execCont (ctxEmpty_insertAt_none hk he) hl heq hn hbo

/-- Substituting out a `none` slot leaves `ExprAssoc` unchanged. -/
theorem subst_none_preserves_assoc {M W Γ R em eh T k} (hk : k ≤ Γ.length)
    (vm vh : Expr) (h : ExprAssoc M W (insertAt k none Γ) R em eh T) :
    ExprAssoc M W Γ R (subst k vm em) (subst k vh eh) T :=
  subst_none_aux h Γ k hk rfl vm vh

private theorem res_union_assoc_weak_left {R₁ R₂L R₂R : Res} :
    Res.Weak (Res.union (Res.union R₁ R₂L) R₂R) (Res.union R₁ (Res.union R₂L R₂R)) where
  owned := fun ℓ => by simp [Res.union, LocUnion, or_assoc]
  direct := fun ℓ h => by simp only [Res.union, LocUnion, or_assoc] at h ⊢; exact h
  mutL := fun ℓ h => by simp only [Res.union, LocUnion, or_assoc] at h ⊢; exact h
  shareL := fun ℓ h => by simp only [Res.union, LocUnion, or_assoc] at h ⊢; exact h
  paths := fun p h => by simp only [Res.union, PathUnion, or_assoc] at h ⊢; exact h
  hists := fun p h => by simp only [Res.union, PathUnion, or_assoc] at h ⊢; exact h
  live := fun α h => by simp only [Res.union, or_assoc] at h ⊢; exact h
  future := fun α h => by simp only [Res.union, or_assoc] at h ⊢; exact h
  lends := fun δ h => by simp only [Res.union, or_assoc] at h ⊢; exact h
  ends := fun α h => by simp only [Res.union, or_assoc] at h ⊢; exact h

private theorem res_union_assoc_weak_right {R₁ R₂L R₂R : Res} :
    Res.Weak (Res.union R₂L (Res.union R₁ R₂R)) (Res.union R₁ (Res.union R₂L R₂R)) where
  owned := fun ℓ => by simp only [Res.union, LocUnion]; tauto
  direct := fun ℓ h => by simp only [Res.union, LocUnion] at h ⊢; tauto
  mutL := fun ℓ h => by simp only [Res.union, LocUnion] at h ⊢; tauto
  shareL := fun ℓ h => by simp only [Res.union, LocUnion] at h ⊢; tauto
  paths := fun p h => by simp only [Res.union, PathUnion] at h ⊢; tauto
  hists := fun p h => by simp only [Res.union, PathUnion] at h ⊢; tauto
  live := fun α h => by simp only [Res.union] at h ⊢; tauto
  future := fun α h => by simp only [Res.union] at h ⊢; tauto
  lends := fun δ h => by simp only [Res.union] at h ⊢; tauto
  ends := fun α h => by simp only [Res.union] at h ⊢; tauto

private theorem res_union_empty_right {R : Res} :
    Res.Weak R (Res.union R Res.empty) where
  owned := fun ℓ => by simp [Res.union, Res.empty, LocUnion, LocEmpty]
  direct := fun ℓ h => Or.inl h
  mutL := fun ℓ h => Or.inl h
  shareL := fun ℓ h => Or.inl h
  paths := fun p h => Or.inl h
  hists := fun p h => Or.inl h
  live := fun α h => Or.inl h
  future := fun α h => Or.inl h
  lends := fun δ h => Or.inl h
  ends := fun α h => Or.inl h

theorem Res.Disj.of_union_right_left {A B C : Res} (h : Res.Disj A (Res.union B C)) :
    Res.Disj A B where
  owned := fun ℓ ⟨a, b⟩ => h.owned ℓ ⟨a, Or.inl b⟩
  directMutL := fun ℓ ⟨a, b⟩ => h.directMutL ℓ ⟨a, Or.inl b⟩
  directMutR := fun ℓ ⟨b, a⟩ => h.directMutR ℓ ⟨Or.inl b, a⟩
  directShareL := fun ℓ ⟨a, b⟩ => h.directShareL ℓ ⟨a, Or.inl b⟩
  directShareR := fun ℓ ⟨b, a⟩ => h.directShareR ℓ ⟨Or.inl b, a⟩
  mutMut := fun ℓ ⟨a, b⟩ => h.mutMut ℓ ⟨a, Or.inl b⟩
  mutShareL := fun ℓ ⟨a, b⟩ => h.mutShareL ℓ ⟨a, Or.inl b⟩
  mutShareR := fun ℓ ⟨b, a⟩ => h.mutShareR ℓ ⟨Or.inl b, a⟩
  paths := fun p q hp hq => h.paths p q hp (Or.inl hq)
  histMutL := fun p q hp hq => h.histMutL p q hp (Or.inl hq)
  histMutR := fun p q hp hq => h.histMutR p q (Or.inl hp) hq
  histHist := fun p q hp hq => h.histHist p q hp (Or.inl hq)
  live := fun α ⟨a, b⟩ => h.live α ⟨a, Or.inl b⟩
  future := fun α ⟨a, b⟩ => h.future α ⟨a, Or.inl b⟩
  lends := fun δ ⟨a, b⟩ => h.lends δ ⟨a, Or.inl b⟩
  liveEndL := fun α ⟨a, b⟩ => h.liveEndL α ⟨a, Or.inl b⟩
  liveEndR := fun α ⟨b, a⟩ => h.liveEndR α ⟨Or.inl b, a⟩

theorem Res.Disj.of_union_right_right {A B C : Res} (h : Res.Disj A (Res.union B C)) :
    Res.Disj A C where
  owned := fun ℓ ⟨a, c⟩ => h.owned ℓ ⟨a, Or.inr c⟩
  directMutL := fun ℓ ⟨a, c⟩ => h.directMutL ℓ ⟨a, Or.inr c⟩
  directMutR := fun ℓ ⟨c, a⟩ => h.directMutR ℓ ⟨Or.inr c, a⟩
  directShareL := fun ℓ ⟨a, c⟩ => h.directShareL ℓ ⟨a, Or.inr c⟩
  directShareR := fun ℓ ⟨c, a⟩ => h.directShareR ℓ ⟨Or.inr c, a⟩
  mutMut := fun ℓ ⟨a, c⟩ => h.mutMut ℓ ⟨a, Or.inr c⟩
  mutShareL := fun ℓ ⟨a, c⟩ => h.mutShareL ℓ ⟨a, Or.inr c⟩
  mutShareR := fun ℓ ⟨c, a⟩ => h.mutShareR ℓ ⟨Or.inr c, a⟩
  paths := fun p q hp hq => h.paths p q hp (Or.inr hq)
  histMutL := fun p q hp hq => h.histMutL p q hp (Or.inr hq)
  histMutR := fun p q hp hq => h.histMutR p q (Or.inr hp) hq
  histHist := fun p q hp hq => h.histHist p q hp (Or.inr hq)
  live := fun α ⟨a, c⟩ => h.live α ⟨a, Or.inr c⟩
  future := fun α ⟨a, c⟩ => h.future α ⟨a, Or.inr c⟩
  lends := fun δ ⟨a, c⟩ => h.lends δ ⟨a, Or.inr c⟩
  liveEndL := fun α ⟨a, c⟩ => h.liveEndL α ⟨a, Or.inr c⟩
  liveEndR := fun α ⟨c, a⟩ => h.liveEndR α ⟨Or.inr c, a⟩

private theorem subst_some_aux {M W Γ₀ R₂ em eh T}
    (he : ExprAssoc M W Γ₀ R₂ em eh T) :
    ∀ (Γ : Ctx) (R₁ : Res) (vm vh : Expr) (S : Ty) (k : Nat),
    k ≤ Γ.length → Γ₀ = insertAt k (some S) Γ →
    ExprAssoc M W [] R₁ vm vh S → IsVal vm → IsVal vh → Res.Disj R₁ R₂ →
    ExprAssoc M W Γ (Res.union R₁ R₂) (subst k vm em) (subst k vh eh) T := by
  match he with
  | .weak hw h' =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd
    exact .weak ((Res.Weak.refl R₁).union_mono hw)
      (subst_some_aux h' Γ R₁ vm vh S k hk hΓ hv hvm hvh (hd.mono (.refl _) hw))
  | .var hl =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh _; subst hΓ
    rcases ctxLookup_insertAt_some hk hl with ⟨rfl, rfl, hemp⟩ | ⟨hne, hu, hl'⟩
    · simp only [subst, ↓reduceIte]
      exact .weak res_union_empty_right (hv.weaken_empty_ctx hemp)
    · obtain ⟨R₀, hw0, hu0, _⟩ := unrestricted_val_shrink hu hv hvm hvh
      have hweak : Res.Weak Res.empty (Res.union R₁ Res.empty) :=
        (hu0.weak_empty_left).trans (hw0.union_mono (.refl _))
      simp only [subst, ite_eq_right_iff.mpr (fun heq => absurd heq hne)]
      split
      · next hgt => simp only [hgt, ↓reduceIte] at hl'; exact .weak hweak (.var hl')
      · next hgt => simp only [hgt, ↓reduceIte] at hl'; exact .weak hweak (.var hl')
  | .unit hemp =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh _; subst hΓ
    obtain ⟨hu, hemp'⟩ := ctxEmpty_insertAt_some hk hemp
    obtain ⟨R₀, hw0, hu0, _⟩ := unrestricted_val_shrink hu hv hvm hvh
    exact .weak ((hu0.weak_empty_left).trans (hw0.union_mono (.refl _))) (.unit hemp')
  | .nat n hemp =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh _; subst hΓ
    obtain ⟨hu, hemp'⟩ := ctxEmpty_insertAt_some hk hemp
    obtain ⟨R₀, hw0, hu0, _⟩ := unrestricted_val_shrink hu hv hvm hvh
    exact .weak ((hu0.weak_empty_left).trans (hw0.union_mono (.refl _))) (.nat n hemp')
  | .bool b hemp =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh _; subst hΓ
    obtain ⟨hu, hemp'⟩ := ctxEmpty_insertAt_some hk hemp
    obtain ⟨R₀, hw0, hu0, _⟩ := unrestricted_val_shrink hu hv hvm hvh
    exact .weak ((hu0.weak_empty_left).trans (hw0.union_mono (.refl _))) (.bool b hemp')
  | .refVal hemp hc hcov =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh _; subst hΓ
    obtain ⟨hu, hemp'⟩ := ctxEmpty_insertAt_some hk hemp
    obtain ⟨R₀, hw0, hu0, _⟩ := unrestricted_val_shrink hu hv hvm hvh
    rw [hc.closed.1 k vm, hc.closed.2 k vh]
    exact .weak ((hu0.weak_empty_left).trans (hw0.union_mono (.refl _))) (.refVal hemp' hc hcov)
  | .nowVal hemp hl heq =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh _; subst hΓ
    obtain ⟨hu, hemp'⟩ := ctxEmpty_insertAt_some hk hemp
    obtain ⟨R₀, hw0, hu0, _⟩ := unrestricted_val_shrink hu hv hvm hvh
    exact .weak ((hu0.weak_empty_left).trans (hw0.union_mono (.refl _))) (.nowVal hemp' hl heq)
  | .endVal hemp hdl heq =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh _; subst hΓ
    obtain ⟨hu, hemp'⟩ := ctxEmpty_insertAt_some hk hemp
    obtain ⟨R₀, hw0, hu0, _⟩ := unrestricted_val_shrink hu hv hvm hvh
    exact .weak ((hu0.weak_empty_left).trans (hw0.union_mono (.refl _))) (.endVal hemp' hdl heq)
  | .mutVal hemp hb =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh _; subst hΓ
    obtain ⟨hu, hemp'⟩ := ctxEmpty_insertAt_some hk hemp
    obtain ⟨R₀, hw0, hu0, _⟩ := unrestricted_val_shrink hu hv hvm hvh
    rw [hb.closed.1 k vm, hb.closed.2 k vh]
    exact .weak ((hu0.weak_empty_left).trans (hw0.union_mono (.refl _))) (.mutVal hemp' hb)
  | .shareVal hemp hs =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh _; subst hΓ
    obtain ⟨hu, hemp'⟩ := ctxEmpty_insertAt_some hk hemp
    obtain ⟨R₀, hw0, hu0, _⟩ := unrestricted_val_shrink hu hv hvm hvh
    rw [hs.closed.1 k vm, hs.closed.2 k vh]
    exact .weak ((hu0.weak_empty_left).trans (hw0.union_mono (.refl _))) (.shareVal hemp' hs)
  | .lendVal hemp hbor hne hm hh hcm hch hb =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh _; subst hΓ
    obtain ⟨hu, hemp'⟩ := ctxEmpty_insertAt_some hk hemp
    obtain ⟨R₀, hw0, hu0, _⟩ := unrestricted_val_shrink hu hv hvm hvh
    simp only [subst, hcm k vm, hch k vh]
    exact .weak ((hu0.weak_empty_left).trans (hw0.union_mono (.refl _)))
      (.lendVal hemp' hbor hne hm hh hcm hch hb)
  | .execCont hemp hl heq hn hbo =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh _; subst hΓ
    obtain ⟨hu, hemp'⟩ := ctxEmpty_insertAt_some hk hemp
    obtain ⟨R₀, hw0, hu0, _⟩ := unrestricted_val_shrink hu hv hvm hvh
    have ib := boAssoc_subst_ge hbo k vm vh
    simp only [subst, ib.1, ib.2]
    exact .weak ((hu0.weak_empty_left).trans (hw0.union_mono (.refl _)))
      (.execCont hemp' hl heq hn hbo)
  | .newRef hc h1 =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd
    exact .newRef hc (subst_some_aux h1 Γ R₁ vm vh S k hk hΓ hv hvm hvh hd)
  | .freeRef h1 =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd
    exact .freeRef (subst_some_aux h1 Γ R₁ vm vh S k hk hΓ hv hvm hvh hd)
  | .withLifetime (R := Rbody) α hu hf h1 =>
    have ih1 := subst_some_aux h1
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd; subst hΓ
    have hweakAdd : Res.Weak Rbody (Res.addFuture α Rbody) :=
      ⟨fun _ => Iff.rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
       fun _ h => h, fun _ h => h, fun _ h => Or.inr h, fun _ h => h, fun _ h => h⟩
    have hd' : Res.Disj R₁ Rbody := hd.mono (.refl _) hweakAdd
    have hnot : ¬(Res.union R₁ Rbody).futureLifs α := by
      rintro (h1' | h2')
      · exact hd.future α ⟨h1', Or.inl rfl⟩
      · exact hf h2'
    have hres := ExprAssoc.withLifetime α hu hnot
      (ih1 _ R₁ vm vh S (k + 1) (Nat.succ_le_succ hk) rfl hv hvm hvh hd')
    refine .weak ?_ hres
    exact ⟨fun _ => Iff.rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
      fun _ h => h, fun _ h => h,
      fun _ h => by rcases h with rfl | h1' | h2'; exact Or.inr (Or.inl rfl); exact Or.inl h1'; exact Or.inr (Or.inr h2'),
      fun _ h => h, fun _ h => h⟩
  | .endLifetime h1 =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd
    exact .endLifetime (subst_some_aux h1 Γ R₁ vm vh S k hk hΓ hv hvm hvh hd)
  | .joinMut h1 =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd
    exact .joinMut (subst_some_aux h1 Γ R₁ vm vh S k hk hΓ hv hvm hvh hd)
  | .dropMut h1 =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd
    exact .dropMut (subst_some_aux h1 Γ R₁ vm vh S k hk hΓ hv hvm hvh hd)
  | .share h1 =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd
    exact .share (subst_some_aux h1 Γ R₁ vm vh S k hk hΓ hv hvm hvh hd)
  | .copyShare h1 =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd
    exact .copyShare (subst_some_aux h1 Γ R₁ vm vh S k hk hΓ hv hvm hvh hd)
  | .dropShare h1 =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd
    exact .dropShare (subst_some_aux h1 Γ R₁ vm vh S k hk hΓ hv hvm hvh hd)
  | .copyValMut hb h1 =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd
    exact .copyValMut hb (subst_some_aux h1 Γ R₁ vm vh S k hk hΓ hv hvm hvh hd)
  | .copyValShare hb h1 =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd
    exact .copyValShare hb (subst_some_aux h1 Γ R₁ vm vh S k hk hΓ hv hvm hvh hd)
  | .splitMut h1 =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd
    exact .splitMut (subst_some_aux h1 Γ R₁ vm vh S k hk hΓ hv hvm hvh hd)
  | .splitShare h1 =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd
    exact .splitShare (subst_some_aux h1 Γ R₁ vm vh S k hk hΓ hv hvm hvh hd)
  | .pureBO h1 =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd
    exact .pureBO (subst_some_aux h1 Γ R₁ vm vh S k hk hΓ hv hvm hvh hd)
  | .derefMut hsub h1 =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd
    exact .derefMut hsub (subst_some_aux h1 Γ R₁ vm vh S k hk hΓ hv hvm hvh hd)
  | .derefShare hsub h1 =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd
    exact .derefShare hsub (subst_some_aux h1 Γ R₁ vm vh S k hk hΓ hv hvm hvh hd)
  | .readMut hb hsub h1 =>
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd
    exact .readMut hb hsub (subst_some_aux h1 Γ R₁ vm vh S k hk hΓ hv hvm hvh hd)
  | .add hsp hdisj h1 h2 =>
    have ih1 := subst_some_aux h1; have ih2 := subst_some_aux h2
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd; subst hΓ
    obtain ⟨a, b, hab, ha, hb, hcase⟩ := ctxSplit_insertAt_some hk hsp
    have hdL := hd.of_union_right_left; have hdR := hd.of_union_right_right
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
    · exact .weak res_union_assoc_weak_left
        (.add hab (hdR.union_left hdisj) (ih1 a R₁ vm vh S k ha rfl hv hvm hvh hdL)
          (subst_none_preserves_assoc hb vm vh h2))
    · exact .weak res_union_assoc_weak_right
        (.add hab (hdL.symm.union_right hdisj) (subst_none_preserves_assoc ha vm vh h1)
          (ih2 b R₁ vm vh S k hb rfl hv hvm hvh hdR))
    · obtain ⟨R₀, hw0, hu0, hv0⟩ := unrestricted_val_shrink hu hv hvm hvh
      have hdL0 := hdL.mono hw0 (.refl _); have hdR0 := hdR.mono hw0 (.refl _)
      exact .weak (hu0.weak_dup.trans (hw0.union_mono (.refl _)))
        (.add hab ((hu0.disj_self.union_right hdR0).union_left (hdL0.symm.union_right hdisj))
          (ih1 a R₀ vm vh S k ha rfl hv0 hvm hvh hdL0) (ih2 b R₀ vm vh S k hb rfl hv0 hvm hvh hdR0))
  | .pair hsp hdisj h1 h2 =>
    have ih1 := subst_some_aux h1; have ih2 := subst_some_aux h2
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd; subst hΓ
    obtain ⟨a, b, hab, ha, hb, hcase⟩ := ctxSplit_insertAt_some hk hsp
    have hdL := hd.of_union_right_left; have hdR := hd.of_union_right_right
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
    · exact .weak res_union_assoc_weak_left
        (.pair hab (hdR.union_left hdisj) (ih1 a R₁ vm vh S k ha rfl hv hvm hvh hdL)
          (subst_none_preserves_assoc hb vm vh h2))
    · exact .weak res_union_assoc_weak_right
        (.pair hab (hdL.symm.union_right hdisj) (subst_none_preserves_assoc ha vm vh h1)
          (ih2 b R₁ vm vh S k hb rfl hv hvm hvh hdR))
    · obtain ⟨R₀, hw0, hu0, hv0⟩ := unrestricted_val_shrink hu hv hvm hvh
      have hdL0 := hdL.mono hw0 (.refl _); have hdR0 := hdR.mono hw0 (.refl _)
      exact .weak (hu0.weak_dup.trans (hw0.union_mono (.refl _)))
        (.pair hab ((hu0.disj_self.union_right hdR0).union_left (hdL0.symm.union_right hdisj))
          (ih1 a R₀ vm vh S k ha rfl hv0 hvm hvh hdL0) (ih2 b R₀ vm vh S k hb rfl hv0 hvm hvh hdR0))
  | .letIn hsp hdisj h1 h2 =>
    have ih1 := subst_some_aux h1; have ih2 := subst_some_aux h2
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd; subst hΓ
    obtain ⟨a, b, hab, ha, hb, hcase⟩ := ctxSplit_insertAt_some hk hsp
    have hdL := hd.of_union_right_left; have hdR := hd.of_union_right_right
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
    · exact .weak res_union_assoc_weak_left
        (.letIn hab (hdR.union_left hdisj) (ih1 a R₁ vm vh S k ha rfl hv hvm hvh hdL)
          (subst_none_preserves_assoc (Nat.succ_le_succ hb) vm vh h2))
    · exact .weak res_union_assoc_weak_right
        (.letIn hab (hdL.symm.union_right hdisj) (subst_none_preserves_assoc ha vm vh h1)
          (ih2 _ R₁ vm vh S (k + 1) (Nat.succ_le_succ hb) rfl hv hvm hvh hdR))
    · obtain ⟨R₀, hw0, hu0, hv0⟩ := unrestricted_val_shrink hu hv hvm hvh
      have hdL0 := hdL.mono hw0 (.refl _); have hdR0 := hdR.mono hw0 (.refl _)
      exact .weak (hu0.weak_dup.trans (hw0.union_mono (.refl _)))
        (.letIn hab ((hu0.disj_self.union_right hdR0).union_left (hdL0.symm.union_right hdisj))
          (ih1 a R₀ vm vh S k ha rfl hv0 hvm hvh hdL0)
          (ih2 _ R₀ vm vh S (k + 1) (Nat.succ_le_succ hb) rfl hv0 hvm hvh hdR0))
  | .letPair hsp hdisj h1 h2 =>
    have ih1 := subst_some_aux h1; have ih2 := subst_some_aux h2
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd; subst hΓ
    obtain ⟨a, b, hab, ha, hb, hcase⟩ := ctxSplit_insertAt_some hk hsp
    have hdL := hd.of_union_right_left; have hdR := hd.of_union_right_right
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
    · exact .weak res_union_assoc_weak_left
        (.letPair hab (hdR.union_left hdisj) (ih1 a R₁ vm vh S k ha rfl hv hvm hvh hdL)
          (subst_none_preserves_assoc (Nat.succ_le_succ (Nat.succ_le_succ hb)) vm vh h2))
    · exact .weak res_union_assoc_weak_right
        (.letPair hab (hdL.symm.union_right hdisj) (subst_none_preserves_assoc ha vm vh h1)
          (ih2 _ R₁ vm vh S (k + 2) (Nat.succ_le_succ (Nat.succ_le_succ hb)) rfl hv hvm hvh hdR))
    · obtain ⟨R₀, hw0, hu0, hv0⟩ := unrestricted_val_shrink hu hv hvm hvh
      have hdL0 := hdL.mono hw0 (.refl _); have hdR0 := hdR.mono hw0 (.refl _)
      exact .weak (hu0.weak_dup.trans (hw0.union_mono (.refl _)))
        (.letPair hab ((hu0.disj_self.union_right hdR0).union_left (hdL0.symm.union_right hdisj))
          (ih1 a R₀ vm vh S k ha rfl hv0 hvm hvh hdL0)
          (ih2 _ R₀ vm vh S (k + 2) (Nat.succ_le_succ (Nat.succ_le_succ hb)) rfl hv0 hvm hvh hdR0))
  | .par hsp hdisj h1 h2 =>
    have ih1 := subst_some_aux h1; have ih2 := subst_some_aux h2
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd; subst hΓ
    obtain ⟨a, b, hab, ha, hb, hcase⟩ := ctxSplit_insertAt_some hk hsp
    have hdL := hd.of_union_right_left; have hdR := hd.of_union_right_right
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
    · exact .weak res_union_assoc_weak_left
        (.par hab (hdR.union_left hdisj) (ih1 a R₁ vm vh S k ha rfl hv hvm hvh hdL)
          (subst_none_preserves_assoc hb vm vh h2))
    · exact .weak res_union_assoc_weak_right
        (.par hab (hdL.symm.union_right hdisj) (subst_none_preserves_assoc ha vm vh h1)
          (ih2 b R₁ vm vh S k hb rfl hv hvm hvh hdR))
    · obtain ⟨R₀, hw0, hu0, hv0⟩ := unrestricted_val_shrink hu hv hvm hvh
      have hdL0 := hdL.mono hw0 (.refl _); have hdR0 := hdR.mono hw0 (.refl _)
      exact .weak (hu0.weak_dup.trans (hw0.union_mono (.refl _)))
        (.par hab ((hu0.disj_self.union_right hdR0).union_left (hdL0.symm.union_right hdisj))
          (ih1 a R₀ vm vh S k ha rfl hv0 hvm hvh hdL0) (ih2 b R₀ vm vh S k hb rfl hv0 hvm hvh hdR0))
  | .reclaim hsp hdisj h1 h2 =>
    have ih1 := subst_some_aux h1; have ih2 := subst_some_aux h2
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd; subst hΓ
    obtain ⟨a, b, hab, ha, hb, hcase⟩ := ctxSplit_insertAt_some hk hsp
    have hdL := hd.of_union_right_left; have hdR := hd.of_union_right_right
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
    · exact .weak res_union_assoc_weak_left
        (.reclaim hab (hdR.union_left hdisj) (ih1 a R₁ vm vh S k ha rfl hv hvm hvh hdL)
          (subst_none_preserves_assoc hb vm vh h2))
    · exact .weak res_union_assoc_weak_right
        (.reclaim hab (hdL.symm.union_right hdisj) (subst_none_preserves_assoc ha vm vh h1)
          (ih2 b R₁ vm vh S k hb rfl hv hvm hvh hdR))
    · obtain ⟨R₀, hw0, hu0, hv0⟩ := unrestricted_val_shrink hu hv hvm hvh
      have hdL0 := hdL.mono hw0 (.refl _); have hdR0 := hdR.mono hw0 (.refl _)
      exact .weak (hu0.weak_dup.trans (hw0.union_mono (.refl _)))
        (.reclaim hab ((hu0.disj_self.union_right hdR0).union_left (hdL0.symm.union_right hdisj))
          (ih1 a R₀ vm vh S k ha rfl hv0 hvm hvh hdL0) (ih2 b R₀ vm vh S k hb rfl hv0 hvm hvh hdR0))
  | .borrow hsp hdisj hbt h1 h2 =>
    have ih1 := subst_some_aux h1; have ih2 := subst_some_aux h2
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd; subst hΓ
    obtain ⟨a, b, hab, ha, hb, hcase⟩ := ctxSplit_insertAt_some hk hsp
    have hdL := hd.of_union_right_left; have hdR := hd.of_union_right_right
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
    · exact .weak res_union_assoc_weak_left
        (.borrow hab (hdR.union_left hdisj) hbt (ih1 a R₁ vm vh S k ha rfl hv hvm hvh hdL)
          (subst_none_preserves_assoc hb vm vh h2))
    · exact .weak res_union_assoc_weak_right
        (.borrow hab (hdL.symm.union_right hdisj) hbt (subst_none_preserves_assoc ha vm vh h1)
          (ih2 b R₁ vm vh S k hb rfl hv hvm hvh hdR))
    · obtain ⟨R₀, hw0, hu0, hv0⟩ := unrestricted_val_shrink hu hv hvm hvh
      have hdL0 := hdL.mono hw0 (.refl _); have hdR0 := hdR.mono hw0 (.refl _)
      exact .weak (hu0.weak_dup.trans (hw0.union_mono (.refl _)))
        (.borrow hab ((hu0.disj_self.union_right hdR0).union_left (hdL0.symm.union_right hdisj)) hbt
          (ih1 a R₀ vm vh S k ha rfl hv0 hvm hvh hdL0) (ih2 b R₀ vm vh S k hb rfl hv0 hvm hvh hdR0))
  | .execBO hsp hdisj h1 h2 =>
    have ih1 := subst_some_aux h1; have ih2 := subst_some_aux h2
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd; subst hΓ
    obtain ⟨a, b, hab, ha, hb, hcase⟩ := ctxSplit_insertAt_some hk hsp
    have hdL := hd.of_union_right_left; have hdR := hd.of_union_right_right
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
    · exact .weak res_union_assoc_weak_left
        (.execBO hab (hdR.union_left hdisj) (ih1 a R₁ vm vh S k ha rfl hv hvm hvh hdL)
          (subst_none_preserves_assoc hb vm vh h2))
    · exact .weak res_union_assoc_weak_right
        (.execBO hab (hdL.symm.union_right hdisj) (subst_none_preserves_assoc ha vm vh h1)
          (ih2 b R₁ vm vh S k hb rfl hv hvm hvh hdR))
    · obtain ⟨R₀, hw0, hu0, hv0⟩ := unrestricted_val_shrink hu hv hvm hvh
      have hdL0 := hdL.mono hw0 (.refl _); have hdR0 := hdR.mono hw0 (.refl _)
      exact .weak (hu0.weak_dup.trans (hw0.union_mono (.refl _)))
        (.execBO hab ((hu0.disj_self.union_right hdR0).union_left (hdL0.symm.union_right hdisj))
          (ih1 a R₀ vm vh S k ha rfl hv0 hvm hvh hdL0) (ih2 b R₀ vm vh S k hb rfl hv0 hvm hvh hdR0))
  | .bindBO hsp hdisj h1 h2 =>
    have ih1 := subst_some_aux h1; have ih2 := subst_some_aux h2
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd; subst hΓ
    obtain ⟨a, b, hab, ha, hb, hcase⟩ := ctxSplit_insertAt_some hk hsp
    have hdL := hd.of_union_right_left; have hdR := hd.of_union_right_right
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
    · exact .weak res_union_assoc_weak_left
        (.bindBO hab (hdR.union_left hdisj) (ih1 a R₁ vm vh S k ha rfl hv hvm hvh hdL)
          (subst_none_preserves_assoc (Nat.succ_le_succ hb) vm vh h2))
    · exact .weak res_union_assoc_weak_right
        (.bindBO hab (hdL.symm.union_right hdisj) (subst_none_preserves_assoc ha vm vh h1)
          (ih2 _ R₁ vm vh S (k + 1) (Nat.succ_le_succ hb) rfl hv hvm hvh hdR))
    · obtain ⟨R₀, hw0, hu0, hv0⟩ := unrestricted_val_shrink hu hv hvm hvh
      have hdL0 := hdL.mono hw0 (.refl _); have hdR0 := hdR.mono hw0 (.refl _)
      exact .weak (hu0.weak_dup.trans (hw0.union_mono (.refl _)))
        (.bindBO hab ((hu0.disj_self.union_right hdR0).union_left (hdL0.symm.union_right hdisj))
          (ih1 a R₀ vm vh S k ha rfl hv0 hvm hvh hdL0)
          (ih2 _ R₀ vm vh S (k + 1) (Nat.succ_le_succ hb) rfl hv0 hvm hvh hdR0))
  | .sexecBO hsp hdisj h1 h2 =>
    have ih1 := subst_some_aux h1; have ih2 := subst_some_aux h2
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd; subst hΓ
    obtain ⟨a, b, hab, ha, hb, hcase⟩ := ctxSplit_insertAt_some hk hsp
    have hdL := hd.of_union_right_left; have hdR := hd.of_union_right_right
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
    · exact .weak res_union_assoc_weak_left
        (.sexecBO hab (hdR.union_left hdisj) (ih1 a R₁ vm vh S k ha rfl hv hvm hvh hdL)
          (subst_none_preserves_assoc hb vm vh h2))
    · exact .weak res_union_assoc_weak_right
        (.sexecBO hab (hdL.symm.union_right hdisj) (subst_none_preserves_assoc ha vm vh h1)
          (ih2 b R₁ vm vh S k hb rfl hv hvm hvh hdR))
    · obtain ⟨R₀, hw0, hu0, hv0⟩ := unrestricted_val_shrink hu hv hvm hvh
      have hdL0 := hdL.mono hw0 (.refl _); have hdR0 := hdR.mono hw0 (.refl _)
      exact .weak (hu0.weak_dup.trans (hw0.union_mono (.refl _)))
        (.sexecBO hab ((hu0.disj_self.union_right hdR0).union_left (hdL0.symm.union_right hdisj))
          (ih1 a R₀ vm vh S k ha rfl hv0 hvm hvh hdL0) (ih2 b R₀ vm vh S k hb rfl hv0 hvm hvh hdR0))
  | .parBO hsp hdisj h1 h2 =>
    have ih1 := subst_some_aux h1; have ih2 := subst_some_aux h2
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd; subst hΓ
    obtain ⟨a, b, hab, ha, hb, hcase⟩ := ctxSplit_insertAt_some hk hsp
    have hdL := hd.of_union_right_left; have hdR := hd.of_union_right_right
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
    · exact .weak res_union_assoc_weak_left
        (.parBO hab (hdR.union_left hdisj) (ih1 a R₁ vm vh S k ha rfl hv hvm hvh hdL)
          (subst_none_preserves_assoc hb vm vh h2))
    · exact .weak res_union_assoc_weak_right
        (.parBO hab (hdL.symm.union_right hdisj) (subst_none_preserves_assoc ha vm vh h1)
          (ih2 b R₁ vm vh S k hb rfl hv hvm hvh hdR))
    · obtain ⟨R₀, hw0, hu0, hv0⟩ := unrestricted_val_shrink hu hv hvm hvh
      have hdL0 := hdL.mono hw0 (.refl _); have hdR0 := hdR.mono hw0 (.refl _)
      exact .weak (hu0.weak_dup.trans (hw0.union_mono (.refl _)))
        (.parBO hab ((hu0.disj_self.union_right hdR0).union_left (hdL0.symm.union_right hdisj))
          (ih1 a R₀ vm vh S k ha rfl hv0 hvm hvh hdL0) (ih2 b R₀ vm vh S k hb rfl hv0 hvm hvh hdR0))
  | .updateRef hsp hdisj hsub h1 h2 =>
    have ih1 := subst_some_aux h1; have ih2 := subst_some_aux h2
    intro Γ R₁ vm vh S k hk hΓ hv hvm hvh hd; subst hΓ
    obtain ⟨a, b, hab, ha, hb, hcase⟩ := ctxSplit_insertAt_some hk hsp
    have hdL := hd.of_union_right_left; have hdR := hd.of_union_right_right
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
    · exact .weak res_union_assoc_weak_left
        (.updateRef hab (hdR.union_left hdisj) hsub (ih1 a R₁ vm vh S k ha rfl hv hvm hvh hdL)
          (subst_none_preserves_assoc hb vm vh h2))
    · exact .weak res_union_assoc_weak_right
        (.updateRef hab (hdL.symm.union_right hdisj) hsub (subst_none_preserves_assoc ha vm vh h1)
          (ih2 b R₁ vm vh S k hb rfl hv hvm hvh hdR))
    · obtain ⟨R₀, hw0, hu0, hv0⟩ := unrestricted_val_shrink hu hv hvm hvh
      have hdL0 := hdL.mono hw0 (.refl _); have hdR0 := hdR.mono hw0 (.refl _)
      exact .weak (hu0.weak_dup.trans (hw0.union_mono (.refl _)))
        (.updateRef hab ((hu0.disj_self.union_right hdR0).union_left (hdL0.symm.union_right hdisj)) hsub
          (ih1 a R₀ vm vh S k ha rfl hv0 hvm hvh hdL0) (ih2 b R₀ vm vh S k hb rfl hv0 hvm hvh hdR0))

/-- Substitution of a closed associated value preserves `ExprAssoc` (keeping `ownedLocs` exact).
Handles linear consumption, unrestricted dropping, and unrestricted duplication uniformly. -/
theorem subst_some_preserves_assoc {M W Γ R₁ R₂ em eh vm vh S T k} (hk : k ≤ Γ.length)
    (hv : ExprAssoc M W [] R₁ vm vh S) (hvm : IsVal vm) (hvh : IsVal vh)
    (hd : Res.Disj R₁ R₂)
    (he : ExprAssoc M W (insertAt k (some S) Γ) R₂ em eh T) :
    ExprAssoc M W Γ (Res.union R₁ R₂) (subst k vm em) (subst k vh eh) T :=
  subst_some_aux he Γ R₁ vm vh S k hk rfl hv hvm hvh hd

/-! ### Theorem 5.2 (Well-Typedness Implies Association) & Theorem 5.3 (Leak Freedom) -/

def futureRes (e : Expr) : Res :=
  { Res.empty with futureLifs := fun α => α ∈ introLifs e }

private theorem futureRes_disj {e₁ e₂ : Expr}
    (hd : List.Disjoint (introLifs e₁) (introLifs e₂)) :
    Res.Disj (futureRes e₁) (futureRes e₂) where
  owned := LocDisj.empty_left _
  directMutL := LocDisj.empty_left _
  directMutR := LocDisj.empty_left _
  directShareL := LocDisj.empty_left _
  directShareR := LocDisj.empty_left _
  mutMut := LocDisj.empty_left _
  mutShareL := LocDisj.empty_left _
  mutShareR := LocDisj.empty_left _
  paths := PathDisj.empty_left _
  histMutL := PathDisj.empty_left _
  histMutR := PathDisj.empty_left _
  histHist := PathDisj.empty_left _
  live := fun _ ⟨h, _⟩ => h
  future := fun _ ⟨h1, h2⟩ => hd h1 h2
  lends := fun _ ⟨h, _⟩ => h
  liveEndL := fun _ ⟨h, _⟩ => h
  liveEndR := fun _ ⟨h, _⟩ => h

private theorem futureRes_union {e₁ e₂ e : Expr}
    (heq : introLifs e = introLifs e₁ ++ introLifs e₂) :
    Res.Weak (Res.union (futureRes e₁) (futureRes e₂)) (futureRes e) where
  owned := fun _ => by simp [Res.union, futureRes, Res.empty, LocUnion, LocEmpty]
  direct := fun _ h => h.elim id id
  mutL := fun _ h => h.elim id id
  shareL := fun _ h => h.elim id id
  paths := fun _ h => h.elim id id
  hists := fun _ h => h.elim id id
  live := fun _ h => h.elim id id
  future := fun _ h => by
    simp only [futureRes, heq, List.mem_append]
    exact h
  lends := fun _ h => h.elim id id
  ends := fun _ h => h.elim id id

private theorem futureRes_empty_weak (e : Expr) : Res.Weak Res.empty (futureRes e) where
  owned := fun _ => Iff.rfl
  direct := fun _ h => h
  mutL := fun _ h => h
  shareL := fun _ h => h
  paths := fun _ h => h
  hists := fun _ h => h
  live := fun _ h => h
  future := fun _ h => False.elim h
  lends := fun _ h => h
  ends := fun _ h => h

theorem hasType_implies_exprAssoc {Γ : Ctx} {e : Expr} {T : Ty} (h : HasType Γ e T) :
    ExprAssoc Heap.empty World.empty Γ (futureRes e) e e T := by
  induction h with
  | var hl => exact .weak (futureRes_empty_weak _) (.var hl)
  | unit he => exact .weak (futureRes_empty_weak _) (.unit he)
  | nat n he => exact .weak (futureRes_empty_weak _) (.nat n he)
  | bool b he => exact .weak (futureRes_empty_weak _) (.bool b he)
  | add hsp hd _ _ ih1 ih2 =>
    exact .weak (futureRes_union rfl) (.add hsp (futureRes_disj hd) ih1 ih2)
  | pair hsp hd _ _ ih1 ih2 =>
    exact .weak (futureRes_union rfl) (.pair hsp (futureRes_disj hd) ih1 ih2)
  | letIn hsp hd _ _ ih1 ih2 =>
    exact .weak (futureRes_union rfl) (.letIn hsp (futureRes_disj hd) ih1 ih2)
  | letPair hsp hd _ _ ih1 ih2 =>
    exact .weak (futureRes_union rfl) (.letPair hsp (futureRes_disj hd) ih1 ih2)
  | par hsp hd _ _ ih1 ih2 =>
    exact .weak (futureRes_union rfl) (.par hsp (futureRes_disj hd) ih1 ih2)
  | newRef hc _ ih => exact .newRef hc ih
  | freeRef _ ih => exact .freeRef ih
  | withLifetime α hnot _ ih =>
    refine .weak ?_ (.withLifetime α rfl hnot ih)
    exact ⟨fun _ => Iff.rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
      fun _ h => h, fun _ h => h, fun β h => by simp [futureRes, introLifs]; exact h,
      fun _ h => h, fun _ h => h⟩
  | endLifetime _ ih => exact .endLifetime ih
  | reclaim hsp hd _ _ ih1 ih2 =>
    exact .weak (futureRes_union rfl) (.reclaim hsp (futureRes_disj hd) ih1 ih2)
  | borrow hsp hd hb _ _ ih1 ih2 =>
    exact .weak (futureRes_union rfl) (.borrow hsp (futureRes_disj hd) hb ih1 ih2)
  | joinMut _ ih => exact .joinMut ih
  | dropMut _ ih => exact .dropMut ih
  | share _ ih => exact .share ih
  | copyShare _ ih => exact .copyShare ih
  | dropShare _ ih => exact .dropShare ih
  | copyValMut hb _ ih => exact .copyValMut hb ih
  | copyValShare hb _ ih => exact .copyValShare hb ih
  | splitMut _ ih => exact .splitMut ih
  | splitShare _ ih => exact .splitShare ih
  | execBO hsp hd _ _ ih1 ih2 =>
    exact .weak (futureRes_union rfl) (.execBO hsp (futureRes_disj hd) ih1 ih2)
  | pureBO _ ih => exact .pureBO ih
  | bindBO hsp hd _ _ ih1 ih2 =>
    exact .weak (futureRes_union rfl) (.bindBO hsp (futureRes_disj hd) ih1 ih2)
  | sexecBO hsp hd _ _ ih1 ih2 =>
    exact .weak (futureRes_union rfl) (.sexecBO hsp (futureRes_disj hd) ih1 ih2)
  | parBO hsp hd _ _ ih1 ih2 =>
    exact .weak (futureRes_union rfl) (.parBO hsp (futureRes_disj hd) ih1 ih2)
  | derefMut hsub _ ih => exact .derefMut hsub ih
  | derefShare hsub _ ih => exact .derefShare hsub ih
  | readMut hb hsub _ ih => exact .readMut hb hsub ih
  | updateRef hsp hd hsub _ _ ih1 ih2 =>
    exact .weak (futureRes_union rfl) (.updateRef hsp (futureRes_disj hd) hsub ih1 ih2)

/-- **Theorem 5.2 (Well-Typedness Implies Association)**: every well-typed closed program
starts associated between the mutative and history semantics. -/
theorem typed_implies_assoc {e : Expr} {T : Ty} (h : HasType [] e T) :
    Assoc T (MutConfig.init e) (HistConfig.init e) :=
  ⟨World.empty, futureRes e, Heap.finiteSupport_empty, World.wellFormed_empty,
   World.liveHistValid_empty,
   fun _ => ⟨fun hn => False.elim (hn rfl), fun hf => False.elim hf⟩,
   fun _ _ => rfl, hasType_implies_exprAssoc h⟩

private theorem ownFree_val_empty_owned_aux {M W Γ R vm vh T}
    (h : ExprAssoc M W Γ R vm vh T) :
    Γ = [] → OwnFree T → IsVal vm → ∀ ℓ, ¬R.ownedLocs ℓ := by
  match h with
  | .weak hw h' =>
    intro hΓ hof hvm ℓ hℓ
    exact ownFree_val_empty_owned_aux h' hΓ hof hvm ℓ ((hw.owned ℓ).mpr hℓ)
  | .var hl => intro hΓ _ _ _ _; subst hΓ; cases hl
  | .unit _ | .nat _ _ | .bool _ _ | .endVal _ _ _ | .mutVal _ _ | .shareVal _ _ =>
    intro _ _ _ _ h'; exact h'
  | .pair hsp _ h1 h2 =>
    have ih1 := ownFree_val_empty_owned_aux h1
    have ih2 := ownFree_val_empty_owned_aux h2
    intro hΓ hof hvm ℓ hℓ
    subst hΓ; cases hsp
    cases hof with | pair hof1 hof2 =>
    cases hvm with | pair hvm1 hvm2 =>
    rcases hℓ with h1' | h2'
    · exact ih1 rfl hof1 hvm1 ℓ h1'
    · exact ih2 rfl hof2 hvm2 ℓ h2'
  | .add _ _ _ _ | .letIn _ _ _ _ | .letPair _ _ _ _ | .par _ _ _ _
  | .newRef _ _ | .freeRef _ | .withLifetime _ _ _ _ | .endLifetime _
  | .reclaim _ _ _ _ | .borrow _ _ _ _ _ | .joinMut _ | .dropMut _
  | .share _ | .copyShare _ | .dropShare _ | .copyValMut _ _ | .copyValShare _ _
  | .splitMut _ | .splitShare _ | .execBO _ _ _ _ | .execCont _ _ _ _ _ =>
    intro _ _ hvm _ _; cases hvm
  | .pureBO _ | .bindBO _ _ _ _ | .sexecBO _ _ _ _ | .parBO _ _ _ _
  | .derefMut _ _ | .derefShare _ _ | .readMut _ _ _ | .updateRef _ _ _ _ _
  | .refVal _ _ _ | .nowVal _ _ _ | .lendVal _ _ _ _ _ _ _ _ =>
    intro _ hof _ _ _; cases hof

/-- Every terminal associated value of an `OwnFree` type owns zero heap locations. -/
theorem ownFree_val_empty_owned {M W R vm vh T}
    (hof : OwnFree T) (h : ExprAssoc M W [] R vm vh T) (hvm : IsVal vm) :
    ∀ ℓ, ¬R.ownedLocs ℓ :=
  ownFree_val_empty_owned_aux h rfl hof hvm

/-- **Theorem 5.3 (Safety Ensures Exact Leak Freedom)**: every terminal associated
mutative configuration of an ownership-free type has empty global memory `M = ∅`. -/
theorem assoc_terminal_leak_free {T : Ty} {Gm : MutConfig} {Gh : HistConfig}
    (hof : OwnFree T) (ha : Assoc T Gm Gh) (hval : IsVal Gm.expr) :
    Gm.heap = Heap.empty := by
  obtain ⟨W, R, _, _, _, hpart, _, hea⟩ := ha
  funext ℓ
  cases hℓ : Gm.heap ℓ with
  | none => rfl
  | some v =>
    have hown : R.ownedLocs ℓ := (hpart ℓ).mp (by simp [hℓ])
    exact False.elim (ownFree_val_empty_owned hof hea hval ℓ hown)

/-! ### Section 8.2: Canonical Forms & Theorem 5.4 (Progress for Both Semantics) -/

theorem World.not_live_and_dead {W : World} {L : List Lif}
    (hl : W.allLive L) (hd : W.someDead L) : False := by
  obtain ⟨α, hmem, H, hdead⟩ := hd
  obtain ⟨H', k, hlive⟩ := hl α hmem
  rw [hdead] at hlive
  cases hlive

theorem BorrowAssoc.isVal {M W bMax anc So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T) : IsVal vm ∧ IsVal vh := by
  induction h with
  | unit _ => exact ⟨.unit, .unit⟩
  | nat _ n => exact ⟨.nat n, .nat n⟩
  | bool _ b => exact ⟨.bool b, .bool b⟩
  | pair _ _ _ _ _ ih1 ih2 => exact ⟨.pair ih1.1 ih2.1, .pair ih1.2 ih2.2⟩
  | ref hc _ => exact ⟨hc.isVal_mut, hc.isVal_hist⟩
  | mutLive _ _ _ _ _ _ _ ih => exact ⟨.mutVal _ ih.1, .mutValH _ _ ih.2⟩
  | mutDead _ _ hsk => exact ⟨.mutVal _ hsk.isVal.1, .mutValH _ _ hsk.isVal.2⟩

theorem ReadAssoc.isVal {M W anc Sv vm vh T} (h : ReadAssoc M W anc Sv vm vh T) :
    IsVal vm ∧ IsVal vh := by
  induction h with
  | unit => exact ⟨.unit, .unit⟩
  | nat n => exact ⟨.nat n, .nat n⟩
  | bool b => exact ⟨.bool b, .bool b⟩
  | pair _ _ ih1 ih2 => exact ⟨.pair ih1.1 ih2.1, .pair ih1.2 ih2.2⟩
  | ref hc _ => exact ⟨hc.isVal_mut, hc.isVal_hist⟩
  | mutSkel hsk => exact ⟨.mutVal _ hsk.isVal.1, .mutValH _ _ hsk.isVal.2⟩

theorem ShareAssoc.isVal {M W Sv vm vh T} (h : ShareAssoc M W Sv vm vh T) :
    IsVal vm ∧ IsVal vh := by
  cases h with
  | shareLive _ _ hr => exact ⟨.shareVal _ hr.isVal.1, .shareValH _ hr.isVal.2⟩
  | shareDead _ hsk => exact ⟨.shareVal _ hsk.isVal.1, .shareValH _ hsk.isVal.2⟩

private theorem isVal_iff_aux {M W Γ R em eh T} (h : ExprAssoc M W Γ R em eh T) :
    IsVal em ↔ IsVal eh := by
  match h with
  | .weak _ h' => exact isVal_iff_aux h'
  | .var _ | .add _ _ _ _ | .letIn _ _ _ _ | .letPair _ _ _ _ | .par _ _ _ _
  | .newRef _ _ | .freeRef _ | .withLifetime _ _ _ _ | .endLifetime _
  | .reclaim _ _ _ _ | .borrow _ _ _ _ _ | .joinMut _ | .dropMut _
  | .share _ | .copyShare _ | .dropShare _ | .copyValMut _ _ | .copyValShare _ _
  | .splitMut _ | .splitShare _ | .execBO _ _ _ _ | .execCont _ _ _ _ _ =>
    exact ⟨(fun hm => by cases hm), (fun hh => by cases hh)⟩
  | .unit _ | .nat _ _ | .bool _ _ | .nowVal _ _ _ | .endVal _ _ _ =>
    exact ⟨fun _ => by constructor, fun _ => by constructor⟩
  | .refVal _ hc _ => exact ⟨fun _ => hc.isVal_hist, fun _ => hc.isVal_mut⟩
  | .mutVal _ hb => exact ⟨fun _ => hb.isVal.2, fun _ => hb.isVal.1⟩
  | .shareVal _ hs => exact ⟨fun _ => hs.isVal.2, fun _ => hs.isVal.1⟩
  | .lendVal _ _ _ hm hh _ _ _ => exact ⟨fun _ => .lendValH _ _ hh, fun _ => .lendVal _ hm⟩
  | .pair _ _ h1 h2 =>
    have i1 := isVal_iff_aux h1; have i2 := isVal_iff_aux h2
    exact ⟨fun h => by cases h with | pair a b => exact .pair (i1.mp a) (i2.mp b),
           fun h => by cases h with | pair a b => exact .pair (i1.mpr a) (i2.mpr b)⟩
  | .pureBO h1 =>
    have i1 := isVal_iff_aux h1
    exact ⟨fun h => by cases h with | pureBO a => exact .pureBO (i1.mp a),
           fun h => by cases h with | pureBO a => exact .pureBO (i1.mpr a)⟩
  | .bindBO _ _ h1 _ =>
    have i1 := isVal_iff_aux h1
    exact ⟨fun h => by cases h with | bindBO _ a => exact .bindBO _ (i1.mp a),
           fun h => by cases h with | bindBO _ a => exact .bindBO _ (i1.mpr a)⟩
  | .sexecBO _ _ h1 h2 =>
    have i1 := isVal_iff_aux h1; have i2 := isVal_iff_aux h2
    exact ⟨fun h => by cases h with | sexecBO a b => exact .sexecBO (i1.mp a) (i2.mp b),
           fun h => by cases h with | sexecBO a b => exact .sexecBO (i1.mpr a) (i2.mpr b)⟩
  | .parBO _ _ h1 h2 =>
    have i1 := isVal_iff_aux h1; have i2 := isVal_iff_aux h2
    exact ⟨fun h => by cases h with | parBO a b => exact .parBO (i1.mp a) (i2.mp b),
           fun h => by cases h with | parBO a b => exact .parBO (i1.mpr a) (i2.mpr b)⟩
  | .derefMut _ h1 =>
    have i1 := isVal_iff_aux h1
    exact ⟨fun h => by cases h with | derefMut a => exact .derefMut (i1.mp a),
           fun h => by cases h with | derefMut a => exact .derefMut (i1.mpr a)⟩
  | .derefShare _ h1 =>
    have i1 := isVal_iff_aux h1
    exact ⟨fun h => by cases h with | derefShare a => exact .derefShare (i1.mp a),
           fun h => by cases h with | derefShare a => exact .derefShare (i1.mpr a)⟩
  | .readMut _ _ h1 =>
    have i1 := isVal_iff_aux h1
    exact ⟨fun h => by cases h with | readMut a => exact .readMut (i1.mp a),
           fun h => by cases h with | readMut a => exact .readMut (i1.mpr a)⟩
  | .updateRef _ _ _ h1 h2 =>
    have i1 := isVal_iff_aux h1; have i2 := isVal_iff_aux h2
    exact ⟨fun h => by cases h with | updateRef a b => exact .updateRef (i1.mp a) (i2.mp b),
           fun h => by cases h with | updateRef a b => exact .updateRef (i1.mpr a) (i2.mpr b)⟩

theorem ExprAssoc.isVal_iff {M W Γ R em eh T} (h : ExprAssoc M W Γ R em eh T) :
    IsVal em ↔ IsVal eh := isVal_iff_aux h

private theorem canon_nat_aux {M W Γ R vm vh T} (h : ExprAssoc M W Γ R vm vh T) :
    Γ = [] → T = .nat → IsVal vm → ∃ n, vm = .nat n ∧ vh = .nat n := by
  match h with
  | .weak _ h' => exact canon_nat_aux h'
  | .nat n _ => intro _ _ _; exact ⟨n, rfl, rfl⟩
  | .var hl => intro hΓ _ _; subst hΓ; cases hl
  | .unit _ | .bool _ _ | .pair _ _ _ _ | .pureBO _ | .bindBO _ _ _ _
  | .sexecBO _ _ _ _ | .parBO _ _ _ _ | .derefMut _ _ | .derefShare _ _
  | .readMut _ _ _ | .updateRef _ _ _ _ _ | .refVal _ _ _ | .nowVal _ _ _
  | .endVal _ _ _ | .mutVal _ _ | .shareVal _ _ | .lendVal _ _ _ _ _ _ _ _ =>
    intro _ hT _; cases hT
  | .add _ _ _ _ | .letIn _ _ _ _ | .letPair _ _ _ _ | .par _ _ _ _
  | .newRef _ _ | .freeRef _ | .withLifetime _ _ _ _ | .endLifetime _
  | .reclaim _ _ _ _ | .borrow _ _ _ _ _ | .joinMut _ | .dropMut _
  | .share _ | .copyShare _ | .dropShare _ | .copyValMut _ _ | .copyValShare _ _
  | .splitMut _ | .splitShare _ | .execBO _ _ _ _ | .execCont _ _ _ _ _ =>
    intro _ _ hvm; cases hvm

theorem canon_nat {M W R vm vh} (h : ExprAssoc M W [] R vm vh .nat) (hv : IsVal vm) :
    ∃ n, vm = .nat n ∧ vh = .nat n := canon_nat_aux h rfl rfl hv

private theorem canon_pair_aux {M W Γ R vm vh T} (h : ExprAssoc M W Γ R vm vh T) :
    ∀ T₁ T₂, Γ = [] → T = .pair T₁ T₂ → IsVal vm →
    ∃ a₁ a₂ b₁ b₂ R₁ R₂,
      vm = .pair a₁ a₂ ∧ vh = .pair b₁ b₂ ∧
      IsVal a₁ ∧ IsVal a₂ ∧ IsVal b₁ ∧ IsVal b₂ ∧
      Res.Disj R₁ R₂ ∧ Res.Weak (Res.union R₁ R₂) R ∧
      ExprAssoc M W [] R₁ a₁ b₁ T₁ ∧ ExprAssoc M W [] R₂ a₂ b₂ T₂ := by
  match h with
  | .weak hw h' =>
    intro T₁ T₂ hΓ hT hv
    obtain ⟨a1, a2, b1, b2, R1, R2, rfl, rfl, h1, h2, h3, h4, hd, hw', e1, e2⟩ :=
      canon_pair_aux h' T₁ T₂ hΓ hT hv
    exact ⟨a1, a2, b1, b2, R1, R2, rfl, rfl, h1, h2, h3, h4, hd, hw'.trans hw, e1, e2⟩
  | .pair hsp hd h1 h2 =>
    intro T₁ T₂ hΓ hT hv
    subst hΓ; cases hsp; cases hT
    cases hv with | pair ha1 ha2 =>
    exact ⟨_, _, _, _, _, _, rfl, rfl, ha1, ha2, h1.isVal_iff.mp ha1, h2.isVal_iff.mp ha2,
      hd, .refl _, h1, h2⟩
  | .var hl => intro _ _ hΓ _ _; subst hΓ; cases hl
  | .unit _ | .nat _ _ | .bool _ _ | .pureBO _ | .bindBO _ _ _ _
  | .sexecBO _ _ _ _ | .parBO _ _ _ _ | .derefMut _ _ | .derefShare _ _
  | .readMut _ _ _ | .updateRef _ _ _ _ _ | .refVal _ _ _ | .nowVal _ _ _
  | .endVal _ _ _ | .mutVal _ _ | .shareVal _ _ | .lendVal _ _ _ _ _ _ _ _ =>
    intro _ _ _ hT _; cases hT
  | .add _ _ _ _ | .letIn _ _ _ _ | .letPair _ _ _ _ | .par _ _ _ _
  | .newRef _ _ | .freeRef _ | .withLifetime _ _ _ _ | .endLifetime _
  | .reclaim _ _ _ _ | .borrow _ _ _ _ _ | .joinMut _ | .dropMut _
  | .share _ | .copyShare _ | .dropShare _ | .copyValMut _ _ | .copyValShare _ _
  | .splitMut _ | .splitShare _ | .execBO _ _ _ _ | .execCont _ _ _ _ _ =>
    intro _ _ _ _ hv; cases hv

theorem canon_pair {M W R vm vh T₁ T₂}
    (h : ExprAssoc M W [] R vm vh (.pair T₁ T₂)) (hv : IsVal vm) :
    ∃ a₁ a₂ b₁ b₂ R₁ R₂,
      vm = .pair a₁ a₂ ∧ vh = .pair b₁ b₂ ∧
      IsVal a₁ ∧ IsVal a₂ ∧ IsVal b₁ ∧ IsVal b₂ ∧
      Res.Disj R₁ R₂ ∧ Res.Weak (Res.union R₁ R₂) R ∧
      ExprAssoc M W [] R₁ a₁ b₁ T₁ ∧ ExprAssoc M W [] R₂ a₂ b₂ T₂ :=
  canon_pair_aux h T₁ T₂ rfl rfl hv

private theorem canon_ref_aux {M W Γ R vm vh T} (h : ExprAssoc M W Γ R vm vh T) :
    ∀ U, Γ = [] → T = .ref U → IsVal vm →
    ∃ ℓ wh S, vm = .refLoc ℓ ∧ vh = .refVal wh ∧
      CellAssoc M S (.refLoc ℓ) (.refVal wh) (.ref U) ∧
      LenderCovered M W [] S ∧ Res.Weak (Res.singleRef S) R := by
  match h with
  | .weak hw h' =>
    intro U hΓ hT hv
    obtain ⟨ℓ, wh, S, rfl, rfl, hc, hcov, hw'⟩ := canon_ref_aux h' U hΓ hT hv
    exact ⟨ℓ, wh, S, rfl, rfl, hc, hcov, hw'.trans hw⟩
  | .refVal _ hc hcov =>
    intro U _ hT _; cases hT
    exact ⟨_, _, _, rfl, rfl, hc, hcov, .refl _⟩
  | .var hl => intro _ hΓ _ _; subst hΓ; cases hl
  | .unit _ | .nat _ _ | .bool _ _ | .pair _ _ _ _ | .pureBO _ | .bindBO _ _ _ _
  | .sexecBO _ _ _ _ | .parBO _ _ _ _ | .derefMut _ _ | .derefShare _ _
  | .readMut _ _ _ | .updateRef _ _ _ _ _ | .nowVal _ _ _
  | .endVal _ _ _ | .mutVal _ _ | .shareVal _ _ | .lendVal _ _ _ _ _ _ _ _ =>
    intro _ _ hT _; cases hT
  | .add _ _ _ _ | .letIn _ _ _ _ | .letPair _ _ _ _ | .par _ _ _ _
  | .newRef _ _ | .freeRef _ | .withLifetime _ _ _ _ | .endLifetime _
  | .reclaim _ _ _ _ | .borrow _ _ _ _ _ | .joinMut _ | .dropMut _
  | .share _ | .copyShare _ | .dropShare _ | .copyValMut _ _ | .copyValShare _ _
  | .splitMut _ | .splitShare _ | .execBO _ _ _ _ | .execCont _ _ _ _ _ =>
    intro _ _ _ hv; cases hv

theorem canon_ref {M W R vm vh U}
    (h : ExprAssoc M W [] R vm vh (.ref U)) (hv : IsVal vm) :
    ∃ ℓ wh S, vm = .refLoc ℓ ∧ vh = .refVal wh ∧
      CellAssoc M S (.refLoc ℓ) (.refVal wh) (.ref U) ∧
      LenderCovered M W [] S ∧ Res.Weak (Res.singleRef S) R :=
  canon_ref_aux h U rfl rfl hv

private theorem canon_now_aux {M W Γ R vm vh T} (h : ExprAssoc M W Γ R vm vh T) :
    ∀ α, Γ = [] → T = .nowL α → IsVal vm →
    ∃ H Htot k, vm = .nowTok α ∧ vh = .nowTokH α H k ∧
      W.lifs α = .live Htot k ∧ HistEquiv Htot H ∧ Res.Weak (Res.singleNow α) R := by
  match h with
  | .weak hw h' =>
    intro α hΓ hT hv
    obtain ⟨H, Htot, k, rfl, rfl, hl, heq, hw'⟩ := canon_now_aux h' α hΓ hT hv
    exact ⟨H, Htot, k, rfl, rfl, hl, heq, hw'.trans hw⟩
  | .nowVal _ hl heq =>
    intro α _ hT _; cases hT
    exact ⟨_, _, _, rfl, rfl, hl, heq, .refl _⟩
  | .var hl => intro _ hΓ _ _; subst hΓ; cases hl
  | .unit _ | .nat _ _ | .bool _ _ | .pair _ _ _ _ | .pureBO _ | .bindBO _ _ _ _
  | .sexecBO _ _ _ _ | .parBO _ _ _ _ | .derefMut _ _ | .derefShare _ _
  | .readMut _ _ _ | .updateRef _ _ _ _ _ | .refVal _ _ _
  | .endVal _ _ _ | .mutVal _ _ | .shareVal _ _ | .lendVal _ _ _ _ _ _ _ _ =>
    intro _ _ hT _; cases hT
  | .add _ _ _ _ | .letIn _ _ _ _ | .letPair _ _ _ _ | .par _ _ _ _
  | .newRef _ _ | .freeRef _ | .withLifetime _ _ _ _ | .endLifetime _
  | .reclaim _ _ _ _ | .borrow _ _ _ _ _ | .joinMut _ | .dropMut _
  | .share _ | .copyShare _ | .dropShare _ | .copyValMut _ _ | .copyValShare _ _
  | .splitMut _ | .splitShare _ | .execBO _ _ _ _ | .execCont _ _ _ _ _ =>
    intro _ _ _ hv; cases hv

theorem canon_now {M W R vm vh α}
    (h : ExprAssoc M W [] R vm vh (.nowL α)) (hv : IsVal vm) :
    ∃ H Htot k, vm = .nowTok α ∧ vh = .nowTokH α H k ∧
      W.lifs α = .live Htot k ∧ HistEquiv Htot H ∧ Res.Weak (Res.singleNow α) R :=
  canon_now_aux h α rfl rfl hv

private theorem canon_end_aux {M W Γ R vm vh T} (h : ExprAssoc M W Γ R vm vh T) :
    ∀ α, Γ = [] → T = .endL α → IsVal vm →
    ∃ H Htot, vm = .endTok α ∧ vh = .endTokH α H ∧
      W.lifs α = .dead Htot ∧ HistEquiv Htot H ∧ Res.Weak (Res.singleEnd α) R := by
  match h with
  | .weak hw h' =>
    intro α hΓ hT hv
    obtain ⟨H, Htot, rfl, rfl, hd, heq, hw'⟩ := canon_end_aux h' α hΓ hT hv
    exact ⟨H, Htot, rfl, rfl, hd, heq, hw'.trans hw⟩
  | .endVal _ hd heq =>
    intro α _ hT _; cases hT
    exact ⟨_, _, rfl, rfl, hd, heq, .refl _⟩
  | .var hl => intro _ hΓ _ _; subst hΓ; cases hl
  | .unit _ | .nat _ _ | .bool _ _ | .pair _ _ _ _ | .pureBO _ | .bindBO _ _ _ _
  | .sexecBO _ _ _ _ | .parBO _ _ _ _ | .derefMut _ _ | .derefShare _ _
  | .readMut _ _ _ | .updateRef _ _ _ _ _ | .refVal _ _ _ | .nowVal _ _ _
  | .mutVal _ _ | .shareVal _ _ | .lendVal _ _ _ _ _ _ _ _ =>
    intro _ _ hT _; cases hT
  | .add _ _ _ _ | .letIn _ _ _ _ | .letPair _ _ _ _ | .par _ _ _ _
  | .newRef _ _ | .freeRef _ | .withLifetime _ _ _ _ | .endLifetime _
  | .reclaim _ _ _ _ | .borrow _ _ _ _ _ | .joinMut _ | .dropMut _
  | .share _ | .copyShare _ | .dropShare _ | .copyValMut _ _ | .copyValShare _ _
  | .splitMut _ | .splitShare _ | .execBO _ _ _ _ | .execCont _ _ _ _ _ =>
    intro _ _ _ hv; cases hv

theorem canon_end {M W R vm vh α}
    (h : ExprAssoc M W [] R vm vh (.endL α)) (hv : IsVal vm) :
    ∃ H Htot, vm = .endTok α ∧ vh = .endTokH α H ∧
      W.lifs α = .dead Htot ∧ HistEquiv Htot H ∧ Res.Weak (Res.singleEnd α) R :=
  canon_end_aux h α rfl rfl hv

private theorem canon_mut_aux {M W Γ R vm vh T} (h : ExprAssoc M W Γ R vm vh T) :
    ∀ L U, Γ = [] → T = .mutL L U → IsVal vm →
    ∃ ps wm wh Sv P, vm = .mutVal L wm ∧ vh = .mutValH ps L wh ∧
      BorrowAssoc M W none [] LocEmpty Sv P (.mutVal L wm) (.mutValH ps L wh) (.mutL L U) ∧
      Res.Weak (Res.singleMut Sv P) R := by
  match h with
  | .weak hw h' =>
    intro L U hΓ hT hv
    obtain ⟨ps, wm, wh, Sv, P, rfl, rfl, hb, hw'⟩ := canon_mut_aux h' L U hΓ hT hv
    exact ⟨ps, wm, wh, Sv, P, rfl, rfl, hb, hw'.trans hw⟩
  | .mutVal _ hb =>
    intro L U _ hT _; cases hT
    exact ⟨_, _, _, _, _, rfl, rfl, hb, .refl _⟩
  | .var hl => intro _ _ hΓ _ _; subst hΓ; cases hl
  | .unit _ | .nat _ _ | .bool _ _ | .pair _ _ _ _ | .pureBO _ | .bindBO _ _ _ _
  | .sexecBO _ _ _ _ | .parBO _ _ _ _ | .derefMut _ _ | .derefShare _ _
  | .readMut _ _ _ | .updateRef _ _ _ _ _ | .refVal _ _ _ | .nowVal _ _ _
  | .endVal _ _ _ | .shareVal _ _ | .lendVal _ _ _ _ _ _ _ _ =>
    intro _ _ _ hT _; cases hT
  | .add _ _ _ _ | .letIn _ _ _ _ | .letPair _ _ _ _ | .par _ _ _ _
  | .newRef _ _ | .freeRef _ | .withLifetime _ _ _ _ | .endLifetime _
  | .reclaim _ _ _ _ | .borrow _ _ _ _ _ | .joinMut _ | .dropMut _
  | .share _ | .copyShare _ | .dropShare _ | .copyValMut _ _ | .copyValShare _ _
  | .splitMut _ | .splitShare _ | .execBO _ _ _ _ | .execCont _ _ _ _ _ =>
    intro _ _ _ _ hv; cases hv

theorem canon_mut {M W R vm vh L U}
    (h : ExprAssoc M W [] R vm vh (.mutL L U)) (hv : IsVal vm) :
    ∃ ps wm wh Sv P, vm = .mutVal L wm ∧ vh = .mutValH ps L wh ∧
      BorrowAssoc M W none [] LocEmpty Sv P (.mutVal L wm) (.mutValH ps L wh) (.mutL L U) ∧
      Res.Weak (Res.singleMut Sv P) R :=
  canon_mut_aux h L U rfl rfl hv

private theorem canon_share_aux {M W Γ R vm vh T} (h : ExprAssoc M W Γ R vm vh T) :
    ∀ L U, Γ = [] → T = .shareL L U → IsVal vm →
    ∃ wm wh Sv, vm = .shareVal L wm ∧ vh = .shareValH L wh ∧
      ShareAssoc M W Sv (.shareVal L wm) (.shareValH L wh) (.shareL L U) ∧
      Res.Weak (Res.singleShare Sv) R := by
  match h with
  | .weak hw h' =>
    intro L U hΓ hT hv
    obtain ⟨wm, wh, Sv, rfl, rfl, hs, hw'⟩ := canon_share_aux h' L U hΓ hT hv
    exact ⟨wm, wh, Sv, rfl, rfl, hs, hw'.trans hw⟩
  | .shareVal _ hs =>
    intro L U _ hT _; cases hT
    exact ⟨_, _, _, rfl, rfl, hs, .refl _⟩
  | .var hl => intro _ _ hΓ _ _; subst hΓ; cases hl
  | .unit _ | .nat _ _ | .bool _ _ | .pair _ _ _ _ | .pureBO _ | .bindBO _ _ _ _
  | .sexecBO _ _ _ _ | .parBO _ _ _ _ | .derefMut _ _ | .derefShare _ _
  | .readMut _ _ _ | .updateRef _ _ _ _ _ | .refVal _ _ _ | .nowVal _ _ _
  | .endVal _ _ _ | .mutVal _ _ | .lendVal _ _ _ _ _ _ _ _ =>
    intro _ _ _ hT _; cases hT
  | .add _ _ _ _ | .letIn _ _ _ _ | .letPair _ _ _ _ | .par _ _ _ _
  | .newRef _ _ | .freeRef _ | .withLifetime _ _ _ _ | .endLifetime _
  | .reclaim _ _ _ _ | .borrow _ _ _ _ _ | .joinMut _ | .dropMut _
  | .share _ | .copyShare _ | .dropShare _ | .copyValMut _ _ | .copyValShare _ _
  | .splitMut _ | .splitShare _ | .execBO _ _ _ _ | .execCont _ _ _ _ _ =>
    intro _ _ _ _ hv; cases hv

theorem canon_share {M W R vm vh L U}
    (h : ExprAssoc M W [] R vm vh (.shareL L U)) (hv : IsVal vm) :
    ∃ wm wh Sv, vm = .shareVal L wm ∧ vh = .shareValH L wh ∧
      ShareAssoc M W Sv (.shareVal L wm) (.shareValH L wh) (.shareL L U) ∧
      Res.Weak (Res.singleShare Sv) R :=
  canon_share_aux h L U rfl rfl hv

private theorem canon_lend_aux {M W Γ R vm vh T} (h : ExprAssoc M W Γ R vm vh T) :
    ∀ α U, Γ = [] → T = .lendL α U → IsVal vm →
    ∃ δ om oh b So Sv P, vm = .lendVal α om ∧ vh = .lendValH δ α oh ∧
      W.bors δ = some ⟨α, om, oh, U, false, b⟩ ∧ W.lifs α ≠ .unused ∧
      IsVal om ∧ IsVal oh ∧ ClosedExpr om ∧ ClosedExpr oh ∧
      BorrowAssoc M W (some b) [δ] So Sv P om (restore (W.histOf α) (.base δ) oh) U ∧
      Res.Weak (Res.singleLend So δ) R := by
  match h with
  | .weak hw h' =>
    intro α U hΓ hT hv
    obtain ⟨δ, om, oh, b, So, Sv, P, rfl, rfl, hbor, hne, hm, hh, hcm, hch, hb, hw'⟩ :=
      canon_lend_aux h' α U hΓ hT hv
    exact ⟨δ, om, oh, b, So, Sv, P, rfl, rfl, hbor, hne, hm, hh, hcm, hch, hb, hw'.trans hw⟩
  | .lendVal _ hbor hne hm hh hcm hch hb =>
    intro α U _ hT _; cases hT
    exact ⟨_, _, _, _, _, _, _, rfl, rfl, hbor, hne, hm, hh, hcm, hch, hb, .refl _⟩
  | .var hl => intro _ _ hΓ _ _; subst hΓ; cases hl
  | .unit _ | .nat _ _ | .bool _ _ | .pair _ _ _ _ | .pureBO _ | .bindBO _ _ _ _
  | .sexecBO _ _ _ _ | .parBO _ _ _ _ | .derefMut _ _ | .derefShare _ _
  | .readMut _ _ _ | .updateRef _ _ _ _ _ | .refVal _ _ _ | .nowVal _ _ _
  | .endVal _ _ _ | .mutVal _ _ | .shareVal _ _ =>
    intro _ _ _ hT _; cases hT
  | .add _ _ _ _ | .letIn _ _ _ _ | .letPair _ _ _ _ | .par _ _ _ _
  | .newRef _ _ | .freeRef _ | .withLifetime _ _ _ _ | .endLifetime _
  | .reclaim _ _ _ _ | .borrow _ _ _ _ _ | .joinMut _ | .dropMut _
  | .share _ | .copyShare _ | .dropShare _ | .copyValMut _ _ | .copyValShare _ _
  | .splitMut _ | .splitShare _ | .execBO _ _ _ _ | .execCont _ _ _ _ _ =>
    intro _ _ _ _ hv; cases hv

theorem canon_lend {M W R vm vh α U}
    (h : ExprAssoc M W [] R vm vh (.lendL α U)) (hv : IsVal vm) :
    ∃ δ om oh b So Sv P, vm = .lendVal α om ∧ vh = .lendValH δ α oh ∧
      W.bors δ = some ⟨α, om, oh, U, false, b⟩ ∧ W.lifs α ≠ .unused ∧
      IsVal om ∧ IsVal oh ∧ ClosedExpr om ∧ ClosedExpr oh ∧
      BorrowAssoc M W (some b) [δ] So Sv P om (restore (W.histOf α) (.base δ) oh) U ∧
      Res.Weak (Res.singleLend So δ) R :=
  canon_lend_aux h α U rfl rfl hv

private theorem val_cellAssoc_aux {M W Γ R vm vh T} (h : ExprAssoc M W Γ R vm vh T) :
    Γ = [] → CellTy T → IsVal vm →
    CellAssoc M R.ownedLocs vm vh T ∧ LenderCovered M W [] R.ownedLocs ∧
      LocSub R.ownedLocs R.directLocs := by
  match h with
  | .weak hw h' =>
    intro hΓ hc hv
    obtain ⟨hca, hcov, hdir⟩ := val_cellAssoc_aux h' hΓ hc hv
    refine ⟨hca.eq_set hw.owned, ?_, ?_⟩
    · intro δ entry hb hr ℓ hℓ hreach
      exact hcov δ entry hb hr ℓ ((hw.owned ℓ).mpr hℓ) hreach
    · intro ℓ hℓ
      exact hw.direct ℓ (hdir ℓ ((hw.owned ℓ).mpr hℓ))
  | .unit _ => intro _ _ _; exact ⟨.unit, fun _ _ _ _ _ h _ => False.elim h, fun _ h => h⟩
  | .nat n _ => intro _ _ _; exact ⟨.nat n, fun _ _ _ _ _ h _ => False.elim h, fun _ h => h⟩
  | .bool b _ => intro _ _ _; exact ⟨.bool b, fun _ _ _ _ _ h _ => False.elim h, fun _ h => h⟩
  | .refVal _ hca hcov => intro _ _ _; exact ⟨hca, hcov, fun _ h => h⟩
  | .pair hsp hd h1 h2 =>
    have ih1 := val_cellAssoc_aux h1; have ih2 := val_cellAssoc_aux h2
    intro hΓ hc hv; subst hΓ; cases hsp
    cases hc with | pair hc1 hc2 =>
    cases hv with | pair hv1 hv2 =>
    obtain ⟨hca1, hcov1, hdir1⟩ := ih1 rfl hc1 hv1
    obtain ⟨hca2, hcov2, hdir2⟩ := ih2 rfl hc2 hv2
    refine ⟨.pair hd.owned hca1 hca2, ?_, ?_⟩
    · intro δ entry hb hr ℓ hℓ hreach
      rcases hℓ with h1' | h2'
      · exact hcov1 δ entry hb hr ℓ h1' hreach
      · exact hcov2 δ entry hb hr ℓ h2' hreach
    · intro ℓ hℓ
      rcases hℓ with h1' | h2'
      · exact Or.inl (hdir1 ℓ h1')
      · exact Or.inr (hdir2 ℓ h2')
  | .var hl => intro hΓ _ _; subst hΓ; cases hl
  | .pureBO _ | .bindBO _ _ _ _ | .sexecBO _ _ _ _ | .parBO _ _ _ _
  | .derefMut _ _ | .derefShare _ _ | .readMut _ _ _ | .updateRef _ _ _ _ _
  | .nowVal _ _ _ | .endVal _ _ _ | .mutVal _ _ | .shareVal _ _ | .lendVal _ _ _ _ _ _ _ _ =>
    intro _ hc _; cases hc
  | .add _ _ _ _ | .letIn _ _ _ _ | .letPair _ _ _ _ | .par _ _ _ _
  | .newRef _ _ | .freeRef _ | .withLifetime _ _ _ _ | .endLifetime _
  | .reclaim _ _ _ _ | .borrow _ _ _ _ _ | .joinMut _ | .dropMut _
  | .share _ | .copyShare _ | .dropShare _ | .copyValMut _ _ | .copyValShare _ _
  | .splitMut _ | .splitShare _ | .execBO _ _ _ _ | .execCont _ _ _ _ _ =>
    intro _ _ hv; cases hv

theorem val_cellAssoc {M W R vm vh T}
    (hc : CellTy T) (h : ExprAssoc M W [] R vm vh T) (hv : IsVal vm) :
    CellAssoc M R.ownedLocs vm vh T ∧ LenderCovered M W [] R.ownedLocs ∧
      LocSub R.ownedLocs R.directLocs :=
  val_cellAssoc_aux h rfl hc hv

/-- Canonical-form inversion for a `BO` value expression. -/
inductive BOValShape (M : Heap) (W : World) (L : List Lif) (R : Res) :
    Expr → Expr → Ty → Prop where
  | pure {vm vh T} : IsVal vm → IsVal vh → ExprAssoc M W [] R vm vh T →
      BOValShape M W L R (.pureBO vm) (.pureBO vh) T
  | bind {R₁ R₂ b1m b1h b2m b2h T₁ T₂} :
      Res.Disj R₁ R₂ → Res.Weak (Res.union R₁ R₂) R →
      IsVal b1m → IsVal b1h →
      ExprAssoc M W [] R₁ b1m b1h (.bo L T₁) →
      ExprAssoc M W [some T₁] R₂ b2m b2h (.bo L T₂) →
      BOValShape M W L R (.bindBO b1m b2m) (.bindBO b1h b2h) T₂
  | sexec {R₁ R₂ β Hβ Hβtot kβ bm bh T} :
      Res.Disj R₁ R₂ → Res.Weak (Res.union R₁ R₂) R →
      Res.Weak (Res.singleNow β) R₁ →
      W.lifs β = .live Hβtot kβ → HistEquiv Hβtot Hβ →
      IsVal bm → IsVal bh →
      ExprAssoc M W [] R₂ bm bh (.bo (β :: L) T) →
      BOValShape M W L R (.sexecBO (.nowTok β) bm) (.sexecBO (.nowTokH β Hβ kβ) bh) (.pair (.nowL β) T)
  | par {R₁ R₂ b1m b1h b2m b2h T₁ T₂} :
      Res.Disj R₁ R₂ → Res.Weak (Res.union R₁ R₂) R →
      IsVal b1m → IsVal b1h → IsVal b2m → IsVal b2h →
      ExprAssoc M W [] R₁ b1m b1h (.bo L T₁) →
      ExprAssoc M W [] R₂ b2m b2h (.bo L T₂) →
      BOValShape M W L R (.parBO b1m b2m) (.parBO b1h b2h) (.pair T₁ T₂)
  | derefMut {L0 ps wm wh Sv P U} :
      LifSubset L0 L →
      BorrowAssoc M W none [] LocEmpty Sv P (.mutVal L0 wm) (.mutValH ps L0 wh) (.mutL L0 (.ref U)) →
      Res.Weak (Res.singleMut Sv P) R →
      BOValShape M W L R (.derefMut (.mutVal L0 wm)) (.derefMut (.mutValH ps L0 wh)) (.mutL L0 U)
  | derefShare {L0 wm wh Sv U} :
      LifSubset L0 L →
      ShareAssoc M W Sv (.shareVal L0 wm) (.shareValH L0 wh) (.shareL L0 (.ref U)) →
      Res.Weak (Res.singleShare Sv) R →
      BOValShape M W L R (.derefShare (.shareVal L0 wm)) (.derefShare (.shareValH L0 wh)) (.shareL L0 U)
  | readMut {L0 ps wm wh Sv P U} :
      BaseTy U → LifSubset L0 L →
      BorrowAssoc M W none [] LocEmpty Sv P (.mutVal L0 wm) (.mutValH ps L0 wh) (.mutL L0 (.ref U)) →
      Res.Weak (Res.singleMut Sv P) R →
      BOValShape M W L R (.readMut (.mutVal L0 wm)) (.readMut (.mutValH ps L0 wh)) (.pair (.mutL L0 (.ref U)) U)
  | updateRef {R₁ R₂ L0 ps wm wh Sv P nm nh U} :
      Res.Disj R₁ R₂ → Res.Weak (Res.union R₁ R₂) R → LifSubset L0 L →
      BorrowAssoc M W none [] LocEmpty Sv P (.mutVal L0 wm) (.mutValH ps L0 wh) (.mutL L0 (.ref U)) →
      Res.Weak (Res.singleMut Sv P) R₁ →
      IsVal nm → IsVal nh →
      ExprAssoc M W [] R₂ nm nh U →
      BOValShape M W L R (.updateRef (.mutVal L0 wm) nm) (.updateRef (.mutValH ps L0 wh) nh)
        (.pair (.mutL L0 (.ref U)) U)

private theorem canon_bo_aux {M W Γ R vm vh T} (h : ExprAssoc M W Γ R vm vh T) :
    ∀ L U, Γ = [] → T = .bo L U → IsVal vm → BOValShape M W L R vm vh U := by
  match h with
  | .weak hw h' =>
    intro L U hΓ hT hv
    cases canon_bo_aux h' L U hΓ hT hv with
    | pure h1 h2 he => exact .pure h1 h2 (.weak hw he)
    | bind hd hw' h1 h2 e1 e2 => exact .bind hd (hw'.trans hw) h1 h2 e1 e2
    | sexec hd hw' hnw hl heq h1 h2 e2 => exact .sexec hd (hw'.trans hw) hnw hl heq h1 h2 e2
    | par hd hw' h1 h2 h3 h4 e1 e2 => exact .par hd (hw'.trans hw) h1 h2 h3 h4 e1 e2
    | derefMut hsub hb hw' => exact .derefMut hsub hb (hw'.trans hw)
    | derefShare hsub hs hw' => exact .derefShare hsub hs (hw'.trans hw)
    | readMut hbt hsub hb hw' => exact .readMut hbt hsub hb (hw'.trans hw)
    | updateRef hd hw' hsub hb hw1 h1 h2 e2 =>
      exact .updateRef hd (hw'.trans hw) hsub hb hw1 h1 h2 e2
  | .pureBO h1 =>
    intro L U hΓ hT hv; subst hΓ; cases hT; cases hv with | pureBO hv1 =>
    exact .pure hv1 (h1.isVal_iff.mp hv1) h1
  | .bindBO hsp hd h1 h2 =>
    intro L U hΓ hT hv; subst hΓ; cases hsp; cases hT; cases hv with | bindBO _ hv1 =>
    exact .bind hd (.refl _) hv1 (h1.isVal_iff.mp hv1) h1 h2
  | .sexecBO hsp hd h1 h2 =>
    intro L U hΓ hT hv; subst hΓ; cases hsp; cases hT; cases hv with | sexecBO hv1 hv2 =>
    obtain ⟨H, Htot, k, rfl, rfl, hl, heq, hnw⟩ := canon_now h1 hv1
    exact .sexec hd (.refl _) hnw hl heq hv2 (h2.isVal_iff.mp hv2) h2
  | .parBO hsp hd h1 h2 =>
    intro L U hΓ hT hv; subst hΓ; cases hsp; cases hT; cases hv with | parBO hv1 hv2 =>
    exact .par hd (.refl _) hv1 (h1.isVal_iff.mp hv1) hv2 (h2.isVal_iff.mp hv2) h1 h2
  | .derefMut hsub h1 =>
    intro L U hΓ hT hv; subst hΓ; cases hT; cases hv with | derefMut hv1 =>
    obtain ⟨ps, wm, wh, Sv, P, rfl, rfl, hb, hw1⟩ := canon_mut h1 hv1
    exact .derefMut hsub hb hw1
  | .derefShare hsub h1 =>
    intro L U hΓ hT hv; subst hΓ; cases hT; cases hv with | derefShare hv1 =>
    obtain ⟨wm, wh, Sv, rfl, rfl, hs, hw1⟩ := canon_share h1 hv1
    exact .derefShare hsub hs hw1
  | .readMut hbt hsub h1 =>
    intro L U hΓ hT hv; subst hΓ; cases hT; cases hv with | readMut hv1 =>
    obtain ⟨ps, wm, wh, Sv, P, rfl, rfl, hb, hw1⟩ := canon_mut h1 hv1
    exact .readMut hbt hsub hb hw1
  | .updateRef hsp hd hsub h1 h2 =>
    intro L U hΓ hT hv; subst hΓ; cases hsp; cases hT; cases hv with | updateRef hv1 hv2 =>
    obtain ⟨ps, wm, wh, Sv, P, rfl, rfl, hb, hw1⟩ := canon_mut h1 hv1
    exact .updateRef hd (.refl _) hsub hb hw1 hv2 (h2.isVal_iff.mp hv2) h2
  | .var hl => intro _ _ hΓ _ _; subst hΓ; cases hl
  | .unit _ | .nat _ _ | .bool _ _ | .pair _ _ _ _ | .refVal _ _ _ | .nowVal _ _ _
  | .endVal _ _ _ | .mutVal _ _ | .shareVal _ _ | .lendVal _ _ _ _ _ _ _ _ =>
    intro _ _ _ hT _; cases hT
  | .add _ _ _ _ | .letIn _ _ _ _ | .letPair _ _ _ _ | .par _ _ _ _
  | .newRef _ _ | .freeRef _ | .withLifetime _ _ _ _ | .endLifetime _
  | .reclaim _ _ _ _ | .borrow _ _ _ _ _ | .joinMut _ | .dropMut _
  | .share _ | .copyShare _ | .dropShare _ | .copyValMut _ _ | .copyValShare _ _
  | .splitMut _ | .splitShare _ | .execBO _ _ _ _ | .execCont _ _ _ _ _ =>
    intro _ _ _ _ hv; cases hv

theorem canon_bo {M W R vm vh L U}
    (h : ExprAssoc M W [] R vm vh (.bo L U)) (hv : IsVal vm) :
    BOValShape M W L R vm vh U := canon_bo_aux h L U rfl rfl hv

theorem BorrowAssoc.inv_mutL {M W bMax anc So Sv P vm vh L U}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh (.mutL L U)) :
    ∃ ps wm wh, vm = .mutVal L wm ∧ vh = .mutValH ps L wh ∧
      (∀ ℓ, So ℓ ↔ False) ∧
      ((W.allLive L ∧ MutStackValid M W ps L wm ∧
        (∀ p ∈ ps, p.root ∉ anc) ∧
        PathCoveredK W bMax (ps.map BorPath.root ++ anc) ps ∧
        (∀ b, bMax = some b → ∀ p ∈ ps, ∀ e, W.bors p.root = some e → e.birth ≤ b) ∧
        ∃ SoIn PIn,
          PathDisj (fun q => ∃ p ∈ ps, BorPath.Prefix p q) PIn ∧
          BorrowAssoc M W bMax (ps.map BorPath.root ++ anc) SoIn Sv PIn wm wh U ∧
          (∀ q, P q ↔ (∃ p ∈ ps, BorPath.Prefix p q) ∨ PIn q)) ∨
       (W.someDead L ∧ BorrowTy U ∧ SkelAssoc wm wh U ∧
        (∀ ℓ, Sv ℓ ↔ False) ∧ (∀ q, P q ↔ False))) := by
  generalize hT : Ty.mutL L U = T at h
  cases h with
  | mutLive hl hst hna hpd hpc hbir hbin =>
    cases hT
    exact ⟨_, _, _, rfl, rfl, fun _ => Iff.rfl,
      Or.inl ⟨hl, hst, hna, hpc, hbir, _, _, hpd, hbin, fun _ => Iff.rfl⟩⟩
  | mutDead hd hbt hsk =>
    cases hT
    exact ⟨_, _, _, rfl, rfl, fun _ => Iff.rfl,
      Or.inr ⟨hd, hbt, hsk, fun _ => Iff.rfl, fun _ => Iff.rfl⟩⟩
  | unit _ | nat _ _ | bool _ _ | pair _ _ _ _ _ | ref _ _ => cases hT

theorem BorrowAssoc.inv_pair {M W bMax anc So Sv P vm vh T₁ T₂}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh (.pair T₁ T₂)) :
    ∃ So1 So2 Sv1 Sv2 P1 P2 a₁ a₂ b₁ b₂,
      vm = .pair a₁ a₂ ∧ vh = .pair b₁ b₂ ∧
      (∀ ℓ, So ℓ ↔ So1 ℓ ∨ So2 ℓ) ∧ (∀ ℓ, Sv ℓ ↔ Sv1 ℓ ∨ Sv2 ℓ) ∧
      (∀ q, P q ↔ P1 q ∨ P2 q) ∧
      LocDisj So1 So2 ∧ LocDisj Sv1 Sv2 ∧ PathDisj P1 P2 ∧
      BorrowAssoc M W bMax anc So1 Sv1 P1 a₁ b₁ T₁ ∧
      BorrowAssoc M W bMax anc So2 Sv2 P2 a₂ b₂ T₂ := by
  generalize hT : Ty.pair T₁ T₂ = T at h
  cases h with
  | pair hdo hdv hdp h1 h2 =>
    cases hT
    exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl,
      fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, hdo, hdv, hdp, h1, h2⟩
  | unit _ | nat _ _ | bool _ _ | ref _ _ | mutLive _ _ _ _ _ _ _ | mutDead _ _ _ => cases hT

theorem BorrowAssoc.inv_ref {M W bMax anc So Sv P vm vh U}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh (.ref U)) :
    ∃ ℓ wh, vm = .refLoc ℓ ∧ vh = .refVal wh ∧
      (∀ k, Sv k ↔ So k) ∧ (∀ q, P q ↔ False) ∧
      CellAssoc M So (.refLoc ℓ) (.refVal wh) (.ref U) ∧
      LenderCoveredK M W bMax anc So := by
  generalize hT : Ty.ref U = T at h
  cases h with
  | ref hc hcov =>
    cases hT
    exact ⟨_, _, rfl, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, hc, hcov⟩
  | unit _ | nat _ _ | bool _ _ | pair _ _ _ _ _ | mutLive _ _ _ _ _ _ _ | mutDead _ _ _ => cases hT

mutual

private theorem exprAssoc_progress_aux {M W Γ R em eh T}
    (h : ExprAssoc M W Γ R em eh T) :
    Γ = [] → Heap.FiniteSupport M →
    (IsVal em ∧ IsVal eh) ∨ ((∃ Gm', MutStep ⟨M, em⟩ Gm') ∧ (∃ eh', HistStep eh eh')) := by
  match h with
  | .weak _ h' => exact exprAssoc_progress_aux h'
  | .var hl => intro hΓ _; subst hΓ; cases hl
  | .unit _ => intro _ _; exact Or.inl ⟨.unit, .unit⟩
  | .nat n _ => intro _ _; exact Or.inl ⟨.nat n, .nat n⟩
  | .bool b _ => intro _ _; exact Or.inl ⟨.bool b, .bool b⟩
  | .refVal _ hc _ => intro _ _; exact Or.inl ⟨hc.isVal_mut, hc.isVal_hist⟩
  | .nowVal _ _ _ => intro _ _; exact Or.inl ⟨.nowTok _, .nowTokH _ _ _⟩
  | .endVal _ _ _ => intro _ _; exact Or.inl ⟨.endTok _, .endTokH _ _⟩
  | .mutVal _ hb => intro _ _; exact Or.inl hb.isVal
  | .shareVal _ hs => intro _ _; exact Or.inl hs.isVal
  | .lendVal _ _ _ hm hh _ _ _ => intro _ _; exact Or.inl ⟨.lendVal _ hm, .lendValH _ _ hh⟩
  | .add hsp _ h1 h2 =>
    have ih1 := exprAssoc_progress_aux h1; have ih2 := exprAssoc_progress_aux h2
    intro hΓ hfin; subst hΓ; cases hsp
    rcases ih1 rfl hfin with ⟨hm1, hh1⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · rcases ih2 rfl hfin with ⟨hm2, _⟩ | ⟨⟨⟨M', e2'⟩, sm⟩, ⟨e2h', sh⟩⟩
      · obtain ⟨m, rfl, rfl⟩ := canon_nat h1 hm1
        obtain ⟨n, rfl, rfl⟩ := canon_nat h2 hm2
        exact Or.inr ⟨⟨_, .addVal⟩, ⟨_, .addVal⟩⟩
      · exact Or.inr ⟨⟨_, .addR hm1 sm⟩, ⟨_, .addR hh1 sh⟩⟩
    · exact Or.inr ⟨⟨_, .addL sm⟩, ⟨_, .addL sh⟩⟩
  | .pair hsp _ h1 h2 =>
    have ih1 := exprAssoc_progress_aux h1; have ih2 := exprAssoc_progress_aux h2
    intro hΓ hfin; subst hΓ; cases hsp
    rcases ih1 rfl hfin with ⟨hm1, hh1⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · rcases ih2 rfl hfin with ⟨hm2, hh2⟩ | ⟨⟨⟨M', e2'⟩, sm⟩, ⟨e2h', sh⟩⟩
      · exact Or.inl ⟨.pair hm1 hm2, .pair hh1 hh2⟩
      · exact Or.inr ⟨⟨_, .pairR hm1 sm⟩, ⟨_, .pairR hh1 sh⟩⟩
    · exact Or.inr ⟨⟨_, .pairL sm⟩, ⟨_, .pairL sh⟩⟩
  | .letIn hsp _ h1 _ =>
    have ih1 := exprAssoc_progress_aux h1
    intro hΓ hfin; subst hΓ; cases hsp
    rcases ih1 rfl hfin with ⟨hm1, hh1⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · exact Or.inr ⟨⟨_, .letInVal hm1⟩, ⟨_, .letInVal hh1⟩⟩
    · exact Or.inr ⟨⟨_, .letInStep sm⟩, ⟨_, .letInStep sh⟩⟩
  | .letPair hsp _ h1 _ =>
    have ih1 := exprAssoc_progress_aux h1
    intro hΓ hfin; subst hΓ; cases hsp
    rcases ih1 rfl hfin with ⟨hm1, _⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · obtain ⟨_, _, _, _, _, _, rfl, rfl, ha1, ha2, hb1, hb2, _, _, _, _⟩ := canon_pair h1 hm1
      exact Or.inr ⟨⟨_, .letPairVal ha1 ha2⟩, ⟨_, .letPairVal hb1 hb2⟩⟩
    · exact Or.inr ⟨⟨_, .letPairStep sm⟩, ⟨_, .letPairStep sh⟩⟩
  | .par hsp _ h1 h2 =>
    have ih1 := exprAssoc_progress_aux h1; have ih2 := exprAssoc_progress_aux h2
    intro hΓ hfin; subst hΓ; cases hsp
    rcases ih1 rfl hfin with ⟨hm1, hh1⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · rcases ih2 rfl hfin with ⟨hm2, hh2⟩ | ⟨⟨⟨M', e2'⟩, sm⟩, ⟨e2h', sh⟩⟩
      · exact Or.inr ⟨⟨_, .parVal hm1 hm2⟩, ⟨_, .parVal hh1 hh2⟩⟩
      · exact Or.inr ⟨⟨_, .parR sm⟩, ⟨_, .parR sh⟩⟩
    · exact Or.inr ⟨⟨_, .parL sm⟩, ⟨_, .parL sh⟩⟩
  | .newRef _ h1 =>
    have ih1 := exprAssoc_progress_aux h1
    intro hΓ hfin; subst hΓ
    rcases ih1 rfl hfin with ⟨hm1, hh1⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · obtain ⟨ℓ, hℓ⟩ := Heap.exists_fresh hfin
      exact Or.inr ⟨⟨_, .newRefVal hm1 hℓ⟩, ⟨_, .newRefVal hh1⟩⟩
    · exact Or.inr ⟨⟨_, .newRefStep sm⟩, ⟨_, .newRefStep sh⟩⟩
  | .freeRef h1 =>
    have ih1 := exprAssoc_progress_aux h1
    intro hΓ hfin; subst hΓ
    rcases ih1 rfl hfin with ⟨hm1, _⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · obtain ⟨ℓ, wh, S, rfl, rfl, hc, _, _⟩ := canon_ref h1 hm1
      cases hc with | ref hm _ hin =>
      exact Or.inr ⟨⟨_, .freeRefVal hm⟩, ⟨_, .freeRefVal hin.isVal_hist⟩⟩
    · exact Or.inr ⟨⟨_, .freeRefStep sm⟩, ⟨_, .freeRefStep sh⟩⟩
  | .withLifetime _ _ _ _ =>
    intro _ _; exact Or.inr ⟨⟨_, .withLifetimeStep⟩, ⟨_, .withLifetimeStep⟩⟩
  | .endLifetime h1 =>
    have ih1 := exprAssoc_progress_aux h1
    intro hΓ hfin; subst hΓ
    rcases ih1 rfl hfin with ⟨hm1, _⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · obtain ⟨H, _, k, rfl, rfl, _, _, _⟩ := canon_now h1 hm1
      exact Or.inr ⟨⟨_, .endLifetimeVal⟩, ⟨_, .endLifetimeVal⟩⟩
    · exact Or.inr ⟨⟨_, .endLifetimeStep sm⟩, ⟨_, .endLifetimeStep sh⟩⟩
  | .reclaim hsp _ h1 h2 =>
    have ih1 := exprAssoc_progress_aux h1; have ih2 := exprAssoc_progress_aux h2
    intro hΓ hfin; subst hΓ; cases hsp
    rcases ih1 rfl hfin with ⟨hm1, hh1⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · rcases ih2 rfl hfin with ⟨hm2, _⟩ | ⟨⟨⟨M', e2'⟩, sm⟩, ⟨e2h', sh⟩⟩
      · obtain ⟨δ, om, oh, _, _, _, _, rfl, rfl, _, _, hom, hoh, _, _, _, _⟩ := canon_lend h1 hm1
        obtain ⟨H, _, rfl, rfl, _, _, _⟩ := canon_end h2 hm2
        exact Or.inr ⟨⟨_, .reclaimVal hom⟩, ⟨_, .reclaimVal hoh⟩⟩
      · exact Or.inr ⟨⟨_, .reclaimR hm1 sm⟩, ⟨_, .reclaimR hh1 sh⟩⟩
    · exact Or.inr ⟨⟨_, .reclaimL sm⟩, ⟨_, .reclaimL sh⟩⟩
  | .borrow hsp _ _ h1 h2 =>
    have ih1 := exprAssoc_progress_aux h1; have ih2 := exprAssoc_progress_aux h2
    intro hΓ hfin; subst hΓ; cases hsp
    rcases ih1 rfl hfin with ⟨hm1, hh1⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · rcases ih2 rfl hfin with ⟨hm2, hh2⟩ | ⟨⟨⟨M', e2'⟩, sm⟩, ⟨e2h', sh⟩⟩
      · obtain ⟨H, _, k, rfl, rfl, _, _, _⟩ := canon_now h1 hm1
        exact Or.inr ⟨⟨_, .borrowVal hm2⟩, ⟨_, .borrowVal hh2⟩⟩
      · exact Or.inr ⟨⟨_, .borrowR hm1 sm⟩, ⟨_, .borrowR hh1 sh⟩⟩
    · exact Or.inr ⟨⟨_, .borrowL sm⟩, ⟨_, .borrowL sh⟩⟩
  | .joinMut h1 =>
    have ih1 := exprAssoc_progress_aux h1
    intro hΓ hfin; subst hΓ
    rcases ih1 rfl hfin with ⟨hm1, _⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · obtain ⟨ps, wm, wh, _, _, rfl, rfl, hb, _⟩ := canon_mut h1 hm1
      obtain ⟨_, _, _, hmeq, hheq, _, hlive | hdead⟩ := hb.inv_mutL
      · injection hmeq with _ hwm; injection hheq with _ _ hwh; subst hwm; subst hwh
        rcases hlive with ⟨_, _, _, _, _, _, _, _, hbin, _⟩
        obtain ⟨_, _, _, rfl, rfl, _, hbinL | hbinD⟩ := hbin.inv_mutL
        · rcases hbinL with ⟨_, _, _, _, _, _, _, _, hbin2, _⟩
          exact Or.inr ⟨⟨_, .joinMutVal hbin2.isVal.1⟩, ⟨_, .joinMutVal hbin2.isVal.2⟩⟩
        · rcases hbinD with ⟨_, _, hsk, _, _⟩
          exact Or.inr ⟨⟨_, .joinMutVal hsk.isVal.1⟩, ⟨_, .joinMutVal hsk.isVal.2⟩⟩
      · injection hmeq with _ hwm; injection hheq with _ _ hwh; subst hwm; subst hwh
        rcases hdead with ⟨_, _, hsk, _, _⟩
        cases hsk with
        | mutL hsk2 =>
          exact Or.inr ⟨⟨_, .joinMutVal hsk2.isVal.1⟩, ⟨_, .joinMutVal hsk2.isVal.2⟩⟩
    · exact Or.inr ⟨⟨_, .joinMutStep sm⟩, ⟨_, .joinMutStep sh⟩⟩
  | .dropMut h1 =>
    have ih1 := exprAssoc_progress_aux h1
    intro hΓ hfin; subst hΓ
    rcases ih1 rfl hfin with ⟨hm1, _⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · obtain ⟨ps, wm, wh, _, _, rfl, rfl, hb, _⟩ := canon_mut h1 hm1
      cases hb.isVal.1 with | mutVal _ hwm =>
      cases hb.isVal.2 with | mutValH _ _ hwh =>
      exact Or.inr ⟨⟨_, .dropMutVal hwm⟩, ⟨_, .dropMutVal hwh⟩⟩
    · exact Or.inr ⟨⟨_, .dropMutStep sm⟩, ⟨_, .dropMutStep sh⟩⟩
  | .share h1 =>
    have ih1 := exprAssoc_progress_aux h1
    intro hΓ hfin; subst hΓ
    rcases ih1 rfl hfin with ⟨hm1, _⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · obtain ⟨ps, wm, wh, _, _, rfl, rfl, hb, _⟩ := canon_mut h1 hm1
      cases hb.isVal.1 with | mutVal _ hwm =>
      cases hb.isVal.2 with | mutValH _ _ hwh =>
      exact Or.inr ⟨⟨_, .shareValStep hwm⟩, ⟨_, .shareValStep hwh⟩⟩
    · exact Or.inr ⟨⟨_, .shareStep sm⟩, ⟨_, .shareStep sh⟩⟩
  | .copyShare h1 =>
    have ih1 := exprAssoc_progress_aux h1
    intro hΓ hfin; subst hΓ
    rcases ih1 rfl hfin with ⟨hm1, _⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · obtain ⟨wm, wh, _, rfl, rfl, hs, _⟩ := canon_share h1 hm1
      cases hs.isVal.1 with | shareVal _ hwm =>
      cases hs.isVal.2 with | shareValH _ hwh =>
      exact Or.inr ⟨⟨_, .copyShareVal hwm⟩, ⟨_, .copyShareVal hwh⟩⟩
    · exact Or.inr ⟨⟨_, .copyShareStep sm⟩, ⟨_, .copyShareStep sh⟩⟩
  | .dropShare h1 =>
    have ih1 := exprAssoc_progress_aux h1
    intro hΓ hfin; subst hΓ
    rcases ih1 rfl hfin with ⟨hm1, _⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · obtain ⟨wm, wh, _, rfl, rfl, hs, _⟩ := canon_share h1 hm1
      cases hs.isVal.1 with | shareVal _ hwm =>
      cases hs.isVal.2 with | shareValH _ hwh =>
      exact Or.inr ⟨⟨_, .dropShareVal hwm⟩, ⟨_, .dropShareVal hwh⟩⟩
    · exact Or.inr ⟨⟨_, .dropShareStep sm⟩, ⟨_, .dropShareStep sh⟩⟩
  | .copyValMut _ h1 =>
    have ih1 := exprAssoc_progress_aux h1
    intro hΓ hfin; subst hΓ
    rcases ih1 rfl hfin with ⟨hm1, _⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · obtain ⟨ps, wm, wh, _, _, rfl, rfl, hb, _⟩ := canon_mut h1 hm1
      cases hb.isVal.1 with | mutVal _ hwm =>
      cases hb.isVal.2 with | mutValH _ _ hwh =>
      exact Or.inr ⟨⟨_, .copyValMut hwm⟩, ⟨_, .copyValMut hwh⟩⟩
    · exact Or.inr ⟨⟨_, .copyValStep sm⟩, ⟨_, .copyValStep sh⟩⟩
  | .copyValShare _ h1 =>
    have ih1 := exprAssoc_progress_aux h1
    intro hΓ hfin; subst hΓ
    rcases ih1 rfl hfin with ⟨hm1, _⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · obtain ⟨wm, wh, _, rfl, rfl, hs, _⟩ := canon_share h1 hm1
      cases hs.isVal.1 with | shareVal _ hwm =>
      cases hs.isVal.2 with | shareValH _ hwh =>
      exact Or.inr ⟨⟨_, .copyValShare hwm⟩, ⟨_, .copyValShare hwh⟩⟩
    · exact Or.inr ⟨⟨_, .copyValStep sm⟩, ⟨_, .copyValStep sh⟩⟩
  | .splitMut h1 =>
    have ih1 := exprAssoc_progress_aux h1
    intro hΓ hfin; subst hΓ
    rcases ih1 rfl hfin with ⟨hm1, _⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · obtain ⟨ps, wm, wh, _, _, rfl, rfl, hb, _⟩ := canon_mut h1 hm1
      obtain ⟨_, _, _, hmeq, hheq, _, hlive | hdead⟩ := hb.inv_mutL
      · injection hmeq with _ hwm; injection hheq with _ _ hwh; subst hwm; subst hwh
        rcases hlive with ⟨_, _, _, _, _, _, _, _, hbin, _⟩
        obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, _, _, _, _, _, _, h1', h2'⟩ := hbin.inv_pair
        exact Or.inr ⟨⟨_, .splitMutVal h1'.isVal.1 h2'.isVal.1⟩,
          ⟨_, .splitMutVal h1'.isVal.2 h2'.isVal.2⟩⟩
      · injection hmeq with _ hwm; injection hheq with _ _ hwh; subst hwm; subst hwh
        rcases hdead with ⟨_, _, hsk, _, _⟩
        cases hsk with | pair hs1 hs2 =>
        exact Or.inr ⟨⟨_, .splitMutVal hs1.isVal.1 hs2.isVal.1⟩,
          ⟨_, .splitMutVal hs1.isVal.2 hs2.isVal.2⟩⟩
    · exact Or.inr ⟨⟨_, .splitMutStep sm⟩, ⟨_, .splitMutStep sh⟩⟩
  | .splitShare h1 =>
    have ih1 := exprAssoc_progress_aux h1
    intro hΓ hfin; subst hΓ
    rcases ih1 rfl hfin with ⟨hm1, _⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · obtain ⟨wm, wh, _, rfl, rfl, hs, _⟩ := canon_share h1 hm1
      cases hs with
      | shareLive _ _ hbin =>
        cases hbin with | pair h1' h2' =>
        exact Or.inr ⟨⟨_, .splitShareVal h1'.isVal.1 h2'.isVal.1⟩,
          ⟨_, .splitShareVal h1'.isVal.2 h2'.isVal.2⟩⟩
      | shareDead _ hsk =>
        cases hsk with | pair hs1 hs2 =>
        exact Or.inr ⟨⟨_, .splitShareVal hs1.isVal.1 hs2.isVal.1⟩,
          ⟨_, .splitShareVal hs1.isVal.2 hs2.isVal.2⟩⟩
    · exact Or.inr ⟨⟨_, .splitShareStep sm⟩, ⟨_, .splitShareStep sh⟩⟩
  | .execBO hsp _ h1 h2 =>
    have ih1 := exprAssoc_progress_aux h1; have ih2 := exprAssoc_progress_aux h2
    intro hΓ hfin; subst hΓ; cases hsp
    rcases ih1 rfl hfin with ⟨hm1, hh1⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · rcases ih2 rfl hfin with ⟨hm2, hh2⟩ | ⟨⟨⟨M', e2'⟩, sm⟩, ⟨e2h', sh⟩⟩
      · obtain ⟨H, _, k, rfl, rfl, _, _, _⟩ := canon_now h1 hm1
        exact Or.inr ⟨⟨_, .execBOStart hm2⟩, ⟨_, .execBOStart hh2⟩⟩
      · exact Or.inr ⟨⟨_, .execBOR hm1 sm⟩, ⟨_, .execBOR hh1 sh⟩⟩
    · exact Or.inr ⟨⟨_, .execBOL sm⟩, ⟨_, .execBOL sh⟩⟩
  | .pureBO h1 =>
    have ih1 := exprAssoc_progress_aux h1
    intro hΓ hfin; subst hΓ
    rcases ih1 rfl hfin with ⟨hm1, hh1⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · exact Or.inl ⟨.pureBO hm1, .pureBO hh1⟩
    · exact Or.inr ⟨⟨_, .pureBOStep sm⟩, ⟨_, .pureBOStep sh⟩⟩
  | .bindBO hsp _ h1 _ =>
    have ih1 := exprAssoc_progress_aux h1
    intro hΓ hfin; subst hΓ; cases hsp
    rcases ih1 rfl hfin with ⟨hm1, hh1⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · exact Or.inl ⟨.bindBO _ hm1, .bindBO _ hh1⟩
    · exact Or.inr ⟨⟨_, .bindBOStep sm⟩, ⟨_, .bindBOStep sh⟩⟩
  | .sexecBO hsp _ h1 h2 =>
    have ih1 := exprAssoc_progress_aux h1; have ih2 := exprAssoc_progress_aux h2
    intro hΓ hfin; subst hΓ; cases hsp
    rcases ih1 rfl hfin with ⟨hm1, hh1⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · rcases ih2 rfl hfin with ⟨hm2, hh2⟩ | ⟨⟨⟨M', e2'⟩, sm⟩, ⟨e2h', sh⟩⟩
      · exact Or.inl ⟨.sexecBO hm1 hm2, .sexecBO hh1 hh2⟩
      · exact Or.inr ⟨⟨_, .sexecBOR hm1 sm⟩, ⟨_, .sexecBOR hh1 sh⟩⟩
    · exact Or.inr ⟨⟨_, .sexecBOL sm⟩, ⟨_, .sexecBOL sh⟩⟩
  | .parBO hsp _ h1 h2 =>
    have ih1 := exprAssoc_progress_aux h1; have ih2 := exprAssoc_progress_aux h2
    intro hΓ hfin; subst hΓ; cases hsp
    rcases ih1 rfl hfin with ⟨hm1, hh1⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · rcases ih2 rfl hfin with ⟨hm2, hh2⟩ | ⟨⟨⟨M', e2'⟩, sm⟩, ⟨e2h', sh⟩⟩
      · exact Or.inl ⟨.parBO hm1 hm2, .parBO hh1 hh2⟩
      · exact Or.inr ⟨⟨_, .parBOR hm1 sm⟩, ⟨_, .parBOR hh1 sh⟩⟩
    · exact Or.inr ⟨⟨_, .parBOL sm⟩, ⟨_, .parBOL sh⟩⟩
  | .derefMut _ h1 =>
    have ih1 := exprAssoc_progress_aux h1
    intro hΓ hfin; subst hΓ
    rcases ih1 rfl hfin with ⟨hm1, hh1⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · exact Or.inl ⟨.derefMut hm1, .derefMut hh1⟩
    · exact Or.inr ⟨⟨_, .derefMutStep sm⟩, ⟨_, .derefMutStep sh⟩⟩
  | .derefShare _ h1 =>
    have ih1 := exprAssoc_progress_aux h1
    intro hΓ hfin; subst hΓ
    rcases ih1 rfl hfin with ⟨hm1, hh1⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · exact Or.inl ⟨.derefShare hm1, .derefShare hh1⟩
    · exact Or.inr ⟨⟨_, .derefShareStep sm⟩, ⟨_, .derefShareStep sh⟩⟩
  | .readMut _ _ h1 =>
    have ih1 := exprAssoc_progress_aux h1
    intro hΓ hfin; subst hΓ
    rcases ih1 rfl hfin with ⟨hm1, hh1⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · exact Or.inl ⟨.readMut hm1, .readMut hh1⟩
    · exact Or.inr ⟨⟨_, .readMutStep sm⟩, ⟨_, .readMutStep sh⟩⟩
  | .updateRef hsp _ _ h1 h2 =>
    have ih1 := exprAssoc_progress_aux h1; have ih2 := exprAssoc_progress_aux h2
    intro hΓ hfin; subst hΓ; cases hsp
    rcases ih1 rfl hfin with ⟨hm1, hh1⟩ | ⟨⟨⟨M', e1'⟩, sm⟩, ⟨e1h', sh⟩⟩
    · rcases ih2 rfl hfin with ⟨hm2, hh2⟩ | ⟨⟨⟨M', e2'⟩, sm⟩, ⟨e2h', sh⟩⟩
      · exact Or.inl ⟨.updateRef hm1 hm2, .updateRef hh1 hh2⟩
      · exact Or.inr ⟨⟨_, .updateRefR hm1 sm⟩, ⟨_, .updateRefR hh1 sh⟩⟩
    · exact Or.inr ⟨⟨_, .updateRefL sm⟩, ⟨_, .updateRefL sh⟩⟩
  | .execCont _ hl _ _ hbo =>
    have ihbo := boAssoc_progress_aux hbo
    intro _ hfin
    have hall : W.allLive [_] := fun β hmem => by
      simp only [List.mem_singleton] at hmem; subst hmem; exact ⟨_, _, hl⟩
    rcases ihbo hall hfin with ⟨vm, vh, rfl, rfl, hvm, hvh⟩ | ⟨⟨⟨M', e'⟩, sm⟩, ⟨eh', sh⟩⟩
    · exact Or.inr ⟨⟨_, .execContDone hvm⟩, ⟨_, .execContHDone hvh⟩⟩
    · exact Or.inr ⟨⟨_, .execContStep sm⟩, ⟨_, .execContHStep sh⟩⟩

private theorem boAssoc_progress_aux {M W L R Hpre Hacc em eh T}
    (h : BOAssoc M W L R Hpre Hacc em eh T) :
    W.allLive L → Heap.FiniteSupport M →
    (∃ vm vh, em = .doneVal vm ∧ eh = .doneValH (Hpre ++ Hacc) vh ∧ IsVal vm ∧ IsVal vh) ∨
    ((∃ Gm', MutStep ⟨M, em⟩ Gm') ∧ (∃ eh', HistStep eh eh')) := by
  match h with
  | .weak _ h' => exact boAssoc_progress_aux h'
  | .done hvm hvh _ _ _ => intro _ _; exact Or.inl ⟨_, _, rfl, rfl, hvm, hvh⟩
  | .exe _ _ he =>
    have ihe := exprAssoc_progress_aux he
    intro hall hfin
    rcases ihe rfl hfin with ⟨hvm, _⟩ | ⟨⟨⟨M', e'⟩, sm⟩, ⟨eh', sh⟩⟩
    · cases canon_bo he hvm with
      | pure h1 h2 _ => exact Or.inr ⟨⟨_, .exePure h1⟩, ⟨_, .exePureH h2⟩⟩
      | bind _ _ h1 h2 _ _ => exact Or.inr ⟨⟨_, .exeBind h1⟩, ⟨_, .exeBindH h2⟩⟩
      | sexec _ _ _ _ _ h1 h2 _ => exact Or.inr ⟨⟨_, .exeSexec h1⟩, ⟨_, .exeSexecH h2⟩⟩
      | par _ _ h1 h2 h3 h4 _ _ => exact Or.inr ⟨⟨_, .exePar h1 h3⟩, ⟨_, .exeParH h2 h4⟩⟩
      | derefMut hsub hb _ =>
        have hall0 : W.allLive _ := fun α hmem => hall α (hsub α hmem)
        obtain ⟨_, _, _, hmeq, hheq, _, hlive | hdead⟩ := hb.inv_mutL
        · injection hmeq with _ hwm; injection hheq with _ _ hwh; subst hwm; subst hwh
          rcases hlive with ⟨_, _, _, _, _, _, _, _, hbin, _⟩
          obtain ⟨_, _, rfl, rfl, _, _, hc, _⟩ := hbin.inv_ref
          cases hc with | ref hm _ hin =>
          exact Or.inr ⟨⟨_, .exeDerefMut hm⟩, ⟨_, .exeDerefMutH hin.isVal_hist⟩⟩
        · rcases hdead with ⟨hdead', _, _, _, _⟩
          exact False.elim (World.not_live_and_dead hall0 hdead')
      | derefShare hsub hs _ =>
        have hall0 : W.allLive _ := fun α hmem => hall α (hsub α hmem)
        cases hs with
        | shareDead hdead _ => exact False.elim (World.not_live_and_dead hall0 hdead)
        | shareLive _ _ hbin =>
          cases hbin with | ref hc _ =>
          cases hc with | ref hm _ hin =>
          exact Or.inr ⟨⟨_, .exeDerefShare hm⟩, ⟨_, .exeDerefShareH hin.isVal_hist⟩⟩
      | readMut _ hsub hb _ =>
        have hall0 : W.allLive _ := fun α hmem => hall α (hsub α hmem)
        obtain ⟨_, _, _, hmeq, hheq, _, hlive | hdead⟩ := hb.inv_mutL
        · injection hmeq with _ hwm; injection hheq with _ _ hwh; subst hwm; subst hwh
          rcases hlive with ⟨_, _, _, _, _, _, _, _, hbin, _⟩
          obtain ⟨_, _, rfl, rfl, _, _, hc, _⟩ := hbin.inv_ref
          cases hc with | ref hm _ hin =>
          exact Or.inr ⟨⟨_, .exeReadMut hm⟩, ⟨_, .exeReadMutH hin.isVal_hist⟩⟩
        · rcases hdead with ⟨hdead', _, _, _, _⟩
          exact False.elim (World.not_live_and_dead hall0 hdead')
      | updateRef _ _ hsub hb _ h1 _ e2 =>
        have hall0 : W.allLive _ := fun α hmem => hall α (hsub α hmem)
        obtain ⟨_, _, _, hmeq, hheq, _, hlive | hdead⟩ := hb.inv_mutL
        · injection hmeq with _ hwm; injection hheq with _ _ hwh; subst hwm; subst hwh
          rcases hlive with ⟨_, _, _, _, _, _, _, _, hbin, _⟩
          obtain ⟨_, _, rfl, rfl, _, _, hc, _⟩ := hbin.inv_ref
          cases hc with | ref hm _ hin =>
          have hct : CellTy _ := hin.cellTy
          obtain ⟨hcaNew, _, _⟩ := val_cellAssoc hct e2 h1
          obtain ⟨cv, hcv⟩ := hcaNew.toCellVal
          exact Or.inr ⟨⟨_, .exeUpdateRef h1 hm⟩, ⟨_, .exeUpdateRefH hin.isVal_hist hcv⟩⟩
        · rcases hdead with ⟨hdead', _, _, _, _⟩
          exact False.elim (World.not_live_and_dead hall0 hdead')
    · exact Or.inr ⟨⟨_, .exeBOStep sm⟩, ⟨_, .exeBOHStep sh⟩⟩
  | .bind _ _ _ _ h1 _ =>
    have ih1 := boAssoc_progress_aux h1
    intro hall hfin
    rcases ih1 hall hfin with ⟨vm, vh, rfl, rfl, hvm, hvh⟩ | ⟨⟨⟨M', e'⟩, sm⟩, ⟨eh', sh⟩⟩
    · exact Or.inr ⟨⟨_, .bindContDone hvm⟩, ⟨_, .bindContHDone hvh⟩⟩
    · exact Or.inr ⟨⟨_, .bindContStep sm⟩, ⟨_, .bindContHStep sh⟩⟩
  | .sexec hl _ _ _ _ _ h1 =>
    have ih1 := boAssoc_progress_aux h1
    intro hall hfin
    have hall' : W.allLive (_ :: L) := fun α hmem => by
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact ⟨_, _, hl⟩
      · exact hall α hm
    rcases ih1 hall' hfin with ⟨vm, vh, rfl, rfl, hvm, hvh⟩ | ⟨⟨⟨M', e'⟩, sm⟩, ⟨eh', sh⟩⟩
    · exact Or.inr ⟨⟨_, .sexecContDone hvm⟩, ⟨_, .sexecContHDone hvh⟩⟩
    · exact Or.inr ⟨⟨_, .sexecContStep sm⟩, ⟨_, .sexecContHStep sh⟩⟩
  | .par _ _ _ _ h1 h2 =>
    have ih1 := boAssoc_progress_aux h1; have ih2 := boAssoc_progress_aux h2
    intro hall hfin
    rcases ih1 hall hfin with ⟨vm1, vh1, rfl, rfl, hvm1, hvh1⟩ | ⟨⟨⟨M', e'⟩, sm⟩, ⟨eh', sh⟩⟩
    · rcases ih2 hall hfin with ⟨vm2, vh2, rfl, rfl, hvm2, hvh2⟩ | ⟨⟨⟨M', e'⟩, sm⟩, ⟨eh', sh⟩⟩
      · exact Or.inr ⟨⟨_, .parBOContDone hvm1 hvm2⟩, ⟨_, .parBOContHDone hvh1 hvh2⟩⟩
      · exact Or.inr ⟨⟨_, .parBOContR sm⟩, ⟨_, .parBOContHR sh⟩⟩
    · exact Or.inr ⟨⟨_, .parBOContL sm⟩, ⟨_, .parBOContHL sh⟩⟩

end

/-- **Theorem 5.4a (Safety Ensures Progress — Mutative Semantics)**:
resolves Pure Borrow Conjecture 5.4 for the strict core in `MutStep`. -/
theorem safe_mut_progress {T : Ty} {Gm : MutConfig} {Gh : HistConfig}
    (ha : Assoc T Gm Gh) (hnot : ¬IsVal Gm.expr) :
    ∃ Gm', MutStep Gm Gm' := by
  obtain ⟨W, R, hfin, _, _, _, _, hea⟩ := ha
  rcases exprAssoc_progress_aux hea rfl hfin with ⟨hv, _⟩ | ⟨hstep, _⟩
  · exact absurd hv hnot
  · exact hstep

/-- **Theorem 5.4b (Safety Ensures Progress — History Semantics)**:
resolves Pure Borrow Conjecture 5.4 for the strict core in `HistStep`. -/
theorem safe_hist_progress {T : Ty} {Gm : MutConfig} {Gh : HistConfig}
    (ha : Assoc T Gm Gh) (hnot : ¬IsVal Gh) :
    ∃ Gh', HistStep Gh Gh' := by
  obtain ⟨W, R, hfin, _, _, _, _, hea⟩ := ha
  rcases exprAssoc_progress_aux hea rfl hfin with ⟨_, hv⟩ | ⟨_, hstep⟩
  · exact absurd hv hnot
  · exact hstep

/-! ### Section 8.3: World/Path/Borrow Infrastructure, Frame Lemmas, and Theorem 5.5 (Bisimulation) -/

/-! #### Part 8.3a: Path, World, `MutDecided`, `NoAlias`, and `BorrowAssoc` Infrastructure -/

theorem BorPath.Indep.of_prefix_left {p p' q : BorPath}
    (h : BorPath.Indep p q) (hpre : BorPath.Prefix p p') : BorPath.Indep p' q := by
  induction hpre with
  | refl => exact h
  | step s _ ih => exact ih.extend_left s

theorem BorPath.Indep.of_prefix_right {p q q' : BorPath}
    (h : BorPath.Indep p q) (hpre : BorPath.Prefix q q') : BorPath.Indep p q' :=
  (h.symm.of_prefix_left hpre).symm

theorem BorPath.not_indep_of_prefix_left {p p' q : BorPath}
    (hpre : BorPath.Prefix p p') (hnot : ¬BorPath.Indep p' q) : ¬BorPath.Indep p q :=
  fun hind => hnot (hind.of_prefix_left hpre)

theorem BorPath.not_indep_of_prefix_right {p q q' : BorPath}
    (hpre : BorPath.Prefix q q') (hnot : ¬BorPath.Indep p q') : ¬BorPath.Indep p q :=
  fun hind => hnot (hind.of_prefix_right hpre)

/-- Append a history delta `Δ` to every live lifetime in `L`. -/
def World.appendLifs (W : World) (L : List Lif) (Δ : Hist) : World :=
  ⟨fun γ => if γ ∈ L then
      match W.lifs γ with
      | .live H k => .live (H ++ Δ) k
      | other => other
    else W.lifs γ,
   W.bors,
   W.nextBirth⟩

theorem World.appendLifs_mem_live {W : World} {L : List Lif} {Δ : Hist} {γ : Lif} {H : Hist} {k : Nat}
    (hmem : γ ∈ L) (hl : W.lifs γ = .live H k) :
    (W.appendLifs L Δ).lifs γ = .live (H ++ Δ) k := by
  simp [World.appendLifs, hmem, hl]

theorem World.appendLifs_not_mem {W : World} {L : List Lif} {Δ : Hist} {γ : Lif}
    (hnot : γ ∉ L) : (W.appendLifs L Δ).lifs γ = W.lifs γ := by
  simp [World.appendLifs, hnot]

theorem World.appendLifs_isLive_iff {W : World} {L : List Lif} {Δ : Hist} {γ : Lif} :
    (W.appendLifs L Δ).isLive γ ↔ W.isLive γ := by
  by_cases hm : γ ∈ L
  · constructor
    · rintro ⟨H', k', h⟩
      simp only [World.appendLifs, hm, ↓reduceIte] at h
      cases hW : W.lifs γ <;> rw [hW] at h <;> cases h
      exact ⟨_, _, hW⟩
    · rintro ⟨H, k, hW⟩
      exact ⟨H ++ Δ, k, by simp [World.appendLifs, hm, hW]⟩
  · simp [World.isLive, World.appendLifs, hm]

theorem World.appendLifs_isDead_iff {W : World} {L : List Lif} {Δ : Hist} {γ : Lif} :
    (W.appendLifs L Δ).isDead γ ↔ W.isDead γ := by
  by_cases hm : γ ∈ L
  · constructor
    · rintro ⟨H', h⟩
      simp only [World.appendLifs, hm, ↓reduceIte] at h
      cases hW : W.lifs γ <;> rw [hW] at h <;> cases h
      exact ⟨_, hW⟩
    · rintro ⟨H, hW⟩
      exact ⟨H, by simp [World.appendLifs, hm, hW]⟩
  · simp [World.isDead, World.appendLifs, hm]

theorem World.appendLifs_histOf_live {W : World} {L : List Lif} {Δ : Hist} {γ : Lif} {H : Hist} {k : Nat}
    (hmem : γ ∈ L) (hl : W.lifs γ = .live H k) :
    (W.appendLifs L Δ).histOf γ = W.histOf γ ++ Δ := by
  simp [World.histOf, World.appendLifs, hmem, hl]

theorem World.appendLifs_histOf_of_not_mem {W : World} {L : List Lif} {Δ : Hist} {γ : Lif}
    (hnot : γ ∉ L) : (W.appendLifs L Δ).histOf γ = W.histOf γ := by
  simp [World.histOf, World.appendLifs, hnot]

theorem CellAssoc.mutDecided {M S vm vh T} (h : CellAssoc M S vm vh T) (W : World) :
    MutDecided M W vm := by
  induction h with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair _ _ _ ih1 ih2 => exact .pair ih1 ih2
  | ref hm _ _ ih => exact .ref hm ih

theorem CellAssoc.mutDecidedH {M S vm vh T} (h : CellAssoc M S vm vh T) (W : World) :
    MutDecidedH W vh := by
  induction h with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair _ _ _ ih1 ih2 => exact .pair ih1 ih2
  | ref _ _ _ => exact .refVal

theorem CellAssoc.reachLocW_iff {M S vm vh T} (h : CellAssoc M S vm vh T) (W : World) :
    ∀ k, S k ↔ ReachLocW M W vm k := by
  induction h with
  | unit | nat _ | bool _ =>
    intro k; exact ⟨fun h => False.elim h, fun hr => by cases hr⟩
  | pair _ _ _ ih1 ih2 =>
    intro k; constructor
    · rintro (h1 | h2)
      · exact .pairL ((ih1 k).mp h1)
      · exact .pairR ((ih2 k).mp h2)
    · intro hr; cases hr with
      | pairL h1 => exact Or.inl ((ih1 k).mpr h1)
      | pairR h2 => exact Or.inr ((ih2 k).mpr h2)
  | ref hm _ _ ih =>
    intro k; constructor
    · rintro (rfl | hin)
      · exact .refHere _
      · exact .refStep hm ((ih k).mp hin)
    · intro hr; cases hr with
      | refHere => exact Or.inl rfl
      | refStep hm' hin => rw [hm] at hm'; cases hm'; exact Or.inr ((ih k).mpr hin)

theorem CellAssoc.reachPathW_false {M S vm vh T} (h : CellAssoc M S vm vh T) (W : World) :
    ∀ q, ¬ReachPathW W vh q := by
  induction h with
  | unit | nat _ | bool _ | ref _ _ _ => intro q hr; cases hr
  | pair _ _ _ ih1 ih2 =>
    intro q hr; cases hr with
    | pairL h1 => exact ih1 q h1
    | pairR h2 => exact ih2 q h2

theorem CellAssoc.noAlias {M S vm vh T} (h : CellAssoc M S vm vh T) (W : World) :
    NoAlias M W vm := by
  induction h with
  | unit | nat _ | bool _ =>
    intro p q1 q2 ℓ h1 _; cases h1
  | pair hd h1 h2 ih1 ih2 =>
    intro p q1 q2 ℓ hp1 hp2
    cases hp1 with
    | fst a1 =>
      cases hp2 with
      | fst a2 => exact ih1 _ _ _ _ a1 a2
      | snd b2 =>
        have hl1 : _ := (h1.reachLocW_iff W ℓ).mpr a1.reachLocW
        have hl2 : _ := (h2.reachLocW_iff W ℓ).mpr b2.reachLocW
        exact False.elim (hd ℓ ⟨hl1, hl2⟩)
    | snd b1 =>
      cases hp2 with
      | fst a2 =>
        have hl1 : _ := (h1.reachLocW_iff W ℓ).mpr a2.reachLocW
        have hl2 : _ := (h2.reachLocW_iff W ℓ).mpr b1.reachLocW
        exact False.elim (hd ℓ ⟨hl1, hl2⟩)
      | snd b2 => exact ih2 _ _ _ _ b1 b2
  | ref hm hnot hin ih =>
    intro p q1 q2 ℓ₀ hp1 hp2
    cases hp1 with
    | here =>
      cases hp2 with
      | here => rfl
      | deref hm' h2 =>
        rw [hm] at hm'; cases hm'
        exact False.elim (hnot ((hin.reachLocW_iff W _).mpr h2.reachLocW))
    | deref hm1 h1 =>
      rw [hm] at hm1; cases hm1
      cases hp2 with
      | here => exact False.elim (hnot ((hin.reachLocW_iff W _).mpr h1.reachLocW))
      | deref hm2 h2 =>
        rw [hm] at hm2; cases hm2
        exact ih _ _ _ _ h1 h2

theorem CellAssoc.toExprAssoc {M W S vm vh T}
    (hc : CellAssoc M S vm vh T) (hcov : LenderCovered M W [] S) :
    ExprAssoc M W [] (Res.singleRef S) vm vh T := by
  induction hc with
  | unit =>
    exact .weak ⟨fun _ => Iff.rfl, fun _ h => h, fun _ h => h, fun _ h => h,
      fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩ (.unit .nil)
  | nat n =>
    exact .weak ⟨fun _ => Iff.rfl, fun _ h => h, fun _ h => h, fun _ h => h,
      fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩ (.nat n .nil)
  | bool b =>
    exact .weak ⟨fun _ => Iff.rfl, fun _ h => h, fun _ h => h, fun _ h => h,
      fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩ (.bool b .nil)
  | pair hd _ _ ih1 ih2 =>
    have hc1 : LenderCovered M W [] _ := fun δ e hb hr ℓ h1 hreach => hcov δ e hb hr ℓ (Or.inl h1) hreach
    have hc2 : LenderCovered M W [] _ := fun δ e hb hr ℓ h2 hreach => hcov δ e hb hr ℓ (Or.inr h2) hreach
    have hdisj : Res.Disj (Res.singleRef _) (Res.singleRef _) :=
      ⟨hd, LocDisj.empty_right _, LocDisj.empty_right _, LocDisj.empty_right _, LocDisj.empty_right _,
       LocDisj.empty_left _, LocDisj.empty_left _, LocDisj.empty_left _, PathDisj.empty_left _,
       PathDisj.empty_left _, PathDisj.empty_left _, PathDisj.empty_left _,
       fun _ ⟨h, _⟩ => h, fun _ ⟨h, _⟩ => h, fun _ ⟨h, _⟩ => h,
       fun _ ⟨h, _⟩ => h, fun _ ⟨h, _⟩ => h⟩
    refine .weak ?_ (.pair .nil hdisj (ih1 hc1) (ih2 hc2))
    exact ⟨fun _ => Iff.rfl, fun _ h => h, fun _ h => h.elim id id, fun _ h => h.elim id id,
      fun _ h => h.elim id id, fun _ h => h.elim id id, fun _ h => h.elim id id,
      fun _ h => h.elim id id, fun _ h => h.elim id id, fun _ h => h.elim id id⟩
  | ref hm hnot hin =>
    exact .refVal .nil (.ref hm hnot hin) hcov

/-! #### Frame-agreement and world-monotonicity lemmas for `ReachLocW`, `PathAtW`, `MutDecided`, `NoAlias`, `ReachPathW` -/

theorem ReachLocW.frame_agree {M M' W v k} (h : ReachLocW M W v k)
    (hagree : ∀ ℓ, ReachLocW M W v ℓ → M' ℓ = M ℓ) : ReachLocW M' W v k := by
  induction h with
  | refHere => exact .refHere _
  | refStep hm _ ih =>
    exact .refStep (by rw [hagree _ (.refHere _), hm])
      (ih (fun ℓ hℓ => hagree ℓ (.refStep hm hℓ)))
  | pairL _ ih => exact .pairL (ih (fun ℓ hℓ => hagree ℓ (.pairL hℓ)))
  | pairR _ ih => exact .pairR (ih (fun ℓ hℓ => hagree ℓ (.pairR hℓ)))
  | mutIn hl _ ih => exact .mutIn hl (ih (fun ℓ hℓ => hagree ℓ (.mutIn hl hℓ)))

theorem ReachLocW.frame_agree_iff {M M' W v}
    (hagree : ∀ ℓ, ReachLocW M W v ℓ → M' ℓ = M ℓ) :
    ∀ k, ReachLocW M' W v k ↔ ReachLocW M W v k := by
  intro k
  constructor
  · intro h
    induction h with
    | refHere => exact .refHere _
    | @refStep ℓ₀ _ w hm _ ih =>
      have hm0 : M ℓ₀ = some w := by rw [← hagree ℓ₀ (.refHere ℓ₀)]; exact hm
      exact .refStep hm0 (ih (fun ℓ hℓ => hagree ℓ (.refStep hm0 hℓ)))
    | pairL _ ih => exact .pairL (ih (fun ℓ hℓ => hagree ℓ (.pairL hℓ)))
    | pairR _ ih => exact .pairR (ih (fun ℓ hℓ => hagree ℓ (.pairR hℓ)))
    | mutIn hl _ ih => exact .mutIn hl (ih (fun ℓ hℓ => hagree ℓ (.mutIn hl hℓ)))
  · intro h; exact h.frame_agree hagree

theorem PathAtWL.frame_agree {M M' W L p v q u} (h : PathAtWL M W L p v q u)
    (hagree : ∀ ℓ, ReachLocW M W v ℓ → M' ℓ = M ℓ) : PathAtWL M' W L p v q u := by
  induction h with
  | here => exact .here _ _
  | deref hm _ ih =>
    exact .deref (by rw [hagree _ (.refHere _), hm])
      (ih (fun ℓ hℓ => hagree ℓ (.refStep hm hℓ)))
  | fst _ ih => exact .fst (ih (fun ℓ hℓ => hagree ℓ (.pairL hℓ)))
  | snd _ ih => exact .snd (ih (fun ℓ hℓ => hagree ℓ (.pairR hℓ)))
  | mutWrap hl hs _ ih => exact .mutWrap hl hs (ih (fun ℓ hℓ => hagree ℓ (.mutIn hl hℓ)))

theorem PathAtWL.world_pres {M W W' L p v q u} (h : PathAtWL M W L p v q u)
    (hlive : ∀ α, W.isLive α → W'.isLive α) : PathAtWL M W' L p v q u := by
  induction h with
  | here => exact .here _ _
  | deref hm _ ih => exact .deref hm ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | mutWrap hl hs _ ih => exact .mutWrap (fun α hα => hlive α (hl α hα)) hs ih

theorem PathAtWL.endLif {M W L p v q u α H} (h : PathAtWL M W L p v q u)
    (hnot : α ∉ L) : PathAtWL M (W.setLif α (.dead H)) L p v q u := by
  induction h with
  | here => exact .here _ _
  | deref hm _ ih => exact .deref hm ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | mutWrap hl hs _ ih =>
    refine .mutWrap (fun β hβ => ?_) hs ih
    have hne : β ≠ α := fun heq => hnot (heq ▸ hs β hβ)
    obtain ⟨H', k', h'⟩ := hl β hβ
    exact ⟨H', k', by simp [World.setLif, hne, h']⟩

theorem PathAtWL.update_of_not_strict_prefix {M W L p0 v q u ℓ wNew}
    (h : PathAtWL M W L p0 v q u)
    (hno : ∀ p' s, PathAtW M W p0 v p' (.refLoc ℓ) → ¬BorPath.Prefix (.step p' s) q) :
    PathAtWL (M.update ℓ wNew) W L p0 v q u := by
  induction h with
  | here => exact .here _ _
  | @deref p q ℓ₀ w u hm hrest ih =>
    have hne : ℓ₀ ≠ ℓ := by
      intro heq; subst heq
      exact hno p .deref (.here p (.refLoc ℓ₀)) hrest.toPathAtW.prefix
    have hm' : (M.update ℓ wNew) ℓ₀ = some w := by simp [Heap.update, hne, hm]
    exact .deref hm' (ih (fun p' s hp' => hno p' s (.deref hm hp')))
  | fst _ ih => exact .fst (ih (fun p' s hp' => hno p' s (.fst hp')))
  | snd _ ih => exact .snd (ih (fun p' s hp' => hno p' s (.snd hp')))
  | mutWrap hl hs _ ih => exact .mutWrap hl hs (ih (fun p' s hp' => hno p' s (.mutWrap hl hp')))

theorem PathAtW.frame_agree {M M' W p v q u} (h : PathAtW M W p v q u)
    (hagree : ∀ ℓ, ReachLocW M W v ℓ → M' ℓ = M ℓ) : PathAtW M' W p v q u := by
  induction h with
  | here => exact .here _ _
  | deref hm _ ih =>
    exact .deref (by rw [hagree _ (.refHere _), hm])
      (ih (fun ℓ hℓ => hagree ℓ (.refStep hm hℓ)))
  | fst _ ih => exact .fst (ih (fun ℓ hℓ => hagree ℓ (.pairL hℓ)))
  | snd _ ih => exact .snd (ih (fun ℓ hℓ => hagree ℓ (.pairR hℓ)))
  | mutWrap hl _ ih => exact .mutWrap hl (ih (fun ℓ hℓ => hagree ℓ (.mutIn hl hℓ)))

theorem PathAtW.frame_agree_rev {M M' W p v q u} (h : PathAtW M' W p v q u)
    (hagree : ∀ ℓ, ReachLocW M W v ℓ → M' ℓ = M ℓ) : PathAtW M W p v q u := by
  induction h with
  | here => exact .here _ _
  | @deref _ _ ℓ₀ w _ hm _ ih =>
    have hm0 : M ℓ₀ = some w := by rw [← hagree ℓ₀ (.refHere ℓ₀)]; exact hm
    exact .deref hm0 (ih (fun ℓ hℓ => hagree ℓ (.refStep hm0 hℓ)))
  | fst _ ih => exact .fst (ih (fun ℓ hℓ => hagree ℓ (.pairL hℓ)))
  | snd _ ih => exact .snd (ih (fun ℓ hℓ => hagree ℓ (.pairR hℓ)))
  | mutWrap hl _ ih => exact .mutWrap hl (ih (fun ℓ hℓ => hagree ℓ (.mutIn hl hℓ)))

theorem MutDecided.frame_agree {M M' W v} (h : MutDecided M W v)
    (hagree : ∀ ℓ, ReachLocW M W v ℓ → M' ℓ = M ℓ) : MutDecided M' W v := by
  induction h with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair _ _ ih1 ih2 =>
    exact .pair (ih1 (fun ℓ hℓ => hagree ℓ (.pairL hℓ))) (ih2 (fun ℓ hℓ => hagree ℓ (.pairR hℓ)))
  | ref hm _ ih =>
    exact .ref (by rw [hagree _ (.refHere _), hm]) (ih (fun ℓ hℓ => hagree ℓ (.refStep hm hℓ)))
  | mutLive hl _ ih => exact .mutLive hl (ih (fun ℓ hℓ => hagree ℓ (.mutIn hl hℓ)))
  | mutDead hd => exact .mutDead hd

theorem NoAlias.frame_agree {M M' W v} (h : NoAlias M W v)
    (hagree : ∀ ℓ, ReachLocW M W v ℓ → M' ℓ = M ℓ) : NoAlias M' W v :=
  fun p q1 q2 ℓ h1 h2 => h p q1 q2 ℓ (h1.frame_agree_rev hagree) (h2.frame_agree_rev hagree)

theorem MutDecided.world_pres {M W W' v} (h : MutDecided M W v)
    (hlive : ∀ α, W.isLive α → W'.isLive α) (hdead : ∀ α, W.isDead α → W'.isDead α) :
    MutDecided M W' v := by
  induction h with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2
  | ref hm _ ih => exact .ref hm ih
  | mutLive hl _ ih => exact .mutLive (fun α hm => hlive α (hl α hm)) ih
  | mutDead hd =>
    obtain ⟨α, hm, hda⟩ := hd
    exact .mutDead ⟨α, hm, hdead α hda⟩

theorem MutDecidedH.world_pres {W W' v} (h : MutDecidedH W v)
    (hlive : ∀ α, W.isLive α → W'.isLive α) (hdead : ∀ α, W.isDead α → W'.isDead α) :
    MutDecidedH W' v := by
  induction h with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2
  | refVal => exact .refVal
  | mutLive hl _ ih => exact .mutLive (fun α hm => hlive α (hl α hm)) ih
  | mutDead hd =>
    obtain ⟨α, hm, hda⟩ := hd
    exact .mutDead ⟨α, hm, hdead α hda⟩

theorem ReachLocW.world_iff_of_decided {M W W' v} (hd : MutDecided M W v)
    (hlive : ∀ α, W.isLive α → W'.isLive α) (hdead : ∀ α, W.isDead α → W'.isDead α) :
    ∀ k, ReachLocW M W' v k ↔ ReachLocW M W v k := by
  induction hd with
  | unit | nat _ | bool _ => intro k; exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | pair _ _ ih1 ih2 =>
    intro k; constructor
    · intro h; cases h with
      | pairL h1 => exact .pairL ((ih1 k).mp h1)
      | pairR h2 => exact .pairR ((ih2 k).mp h2)
    · intro h; cases h with
      | pairL h1 => exact .pairL ((ih1 k).mpr h1)
      | pairR h2 => exact .pairR ((ih2 k).mpr h2)
  | ref hm _ ih =>
    intro k; constructor
    · intro h; cases h with
      | refHere => exact .refHere _
      | refStep hm' h' => rw [hm] at hm'; cases hm'; exact .refStep hm ((ih k).mp h')
    · intro h; cases h with
      | refHere => exact .refHere _
      | refStep hm' h' => rw [hm] at hm'; cases hm'; exact .refStep hm ((ih k).mpr h')
  | mutLive hl _ ih =>
    have hl' : W'.allLive _ := fun α hm => hlive α (hl α hm)
    intro k; constructor
    · intro h; cases h with | mutIn _ h' => exact .mutIn hl ((ih k).mp h')
    · intro h; cases h with | mutIn _ h' => exact .mutIn hl' ((ih k).mpr h')
  | mutDead hdeadL =>
    obtain ⟨α, hm, hda⟩ := hdeadL
    have hdeadL' : W'.someDead _ := ⟨α, hm, hdead α hda⟩
    intro k; constructor
    · intro h; cases h with | mutIn hl' _ => exact False.elim (World.not_live_and_dead hl' hdeadL')
    · intro h; cases h with | mutIn hl _ => exact False.elim (World.not_live_and_dead hl ⟨α, hm, hda⟩)

theorem PathAtW.world_iff_of_decided {M W W' v} (hd : MutDecided M W v)
    (hlive : ∀ α, W.isLive α → W'.isLive α) (hdead : ∀ α, W.isDead α → W'.isDead α) :
    ∀ p q u, PathAtW M W' p v q u ↔ PathAtW M W p v q u := by
  induction hd with
  | unit | nat _ | bool _ =>
    intro p q u; constructor
    · intro h; cases h; exact .here _ _
    · intro h; cases h; exact .here _ _
  | pair _ _ ih1 ih2 =>
    intro p q u; constructor
    · intro h; cases h with
      | here => exact .here _ _
      | fst h1 => exact .fst ((ih1 _ _ _).mp h1)
      | snd h2 => exact .snd ((ih2 _ _ _).mp h2)
    · intro h; cases h with
      | here => exact .here _ _
      | fst h1 => exact .fst ((ih1 _ _ _).mpr h1)
      | snd h2 => exact .snd ((ih2 _ _ _).mpr h2)
  | ref hm _ ih =>
    intro p q u; constructor
    · intro h; cases h with
      | here => exact .here _ _
      | deref hm' h' => rw [hm] at hm'; cases hm'; exact .deref hm ((ih _ _ _).mp h')
    · intro h; cases h with
      | here => exact .here _ _
      | deref hm' h' => rw [hm] at hm'; cases hm'; exact .deref hm ((ih _ _ _).mpr h')
  | mutLive hl _ ih =>
    have hl' : W'.allLive _ := fun α hm => hlive α (hl α hm)
    intro p q u; constructor
    · intro h; cases h with
      | here => exact .here _ _
      | mutWrap _ h' => exact .mutWrap hl ((ih _ _ _).mp h')
    · intro h; cases h with
      | here => exact .here _ _
      | mutWrap _ h' => exact .mutWrap hl' ((ih _ _ _).mpr h')
  | mutDead hdeadL =>
    obtain ⟨α, hm, hda⟩ := hdeadL
    have hdeadL' : W'.someDead _ := ⟨α, hm, hdead α hda⟩
    intro p q u; constructor
    · intro h; cases h with
      | here => exact .here _ _
      | mutWrap hl' _ => exact False.elim (World.not_live_and_dead hl' hdeadL')
    · intro h; cases h with
      | here => exact .here _ _
      | mutWrap hl _ => exact False.elim (World.not_live_and_dead hl ⟨α, hm, hda⟩)

theorem NoAlias.world_pres {M W W' v} (h : NoAlias M W v) (hd : MutDecided M W v)
    (hlive : ∀ α, W.isLive α → W'.isLive α) (hdead : ∀ α, W.isDead α → W'.isDead α) :
    NoAlias M W' v :=
  fun p q1 q2 ℓ h1 h2 =>
    h p q1 q2 ℓ ((PathAtW.world_iff_of_decided hd hlive hdead _ _ _).mp h1)
                ((PathAtW.world_iff_of_decided hd hlive hdead _ _ _).mp h2)

theorem ReachPathW.world_iff_of_decided {W W' v} (hd : MutDecidedH W v)
    (hlive : ∀ α, W.isLive α → W'.isLive α) (hdead : ∀ α, W.isDead α → W'.isDead α) :
    ∀ q, ReachPathW W' v q ↔ ReachPathW W v q := by
  induction hd with
  | unit | nat _ | bool _ | refVal =>
    intro q; exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | pair _ _ ih1 ih2 =>
    intro q; constructor
    · intro h; cases h with
      | pairL h1 => exact .pairL ((ih1 q).mp h1)
      | pairR h2 => exact .pairR ((ih2 q).mp h2)
    · intro h; cases h with
      | pairL h1 => exact .pairL ((ih1 q).mpr h1)
      | pairR h2 => exact .pairR ((ih2 q).mpr h2)
  | mutLive hl _ ih =>
    have hl' : W'.allLive _ := fun α hm => hlive α (hl α hm)
    intro q; constructor
    · intro h; cases h with
      | mutHere _ hm hpre => exact .mutHere hl hm hpre
      | mutIn _ h' => exact .mutIn hl ((ih q).mp h')
    · intro h; cases h with
      | mutHere _ hm hpre => exact .mutHere hl' hm hpre
      | mutIn _ h' => exact .mutIn hl' ((ih q).mpr h')
  | mutDead hdeadL =>
    obtain ⟨α, hm, hda⟩ := hdeadL
    have hdeadL' : W'.someDead _ := ⟨α, hm, hdead α hda⟩
    intro q; constructor
    · intro h; cases h with
      | mutHere hl' _ _ => exact False.elim (World.not_live_and_dead hl' hdeadL')
      | mutIn hl' _ => exact False.elim (World.not_live_and_dead hl' hdeadL')
    · intro h; cases h with
      | mutHere hl _ _ => exact False.elim (World.not_live_and_dead hl ⟨α, hm, hda⟩)
      | mutIn hl _ => exact False.elim (World.not_live_and_dead hl ⟨α, hm, hda⟩)

theorem ReachPathW.restoreOne_iff (W : World) (pUpd : BorPath) (vUpd : CellVal) (pCur : BorPath) (v : Expr) :
    ∀ q, ReachPathW W (restoreOne pUpd vUpd pCur v) q ↔ ReachPathW W v q := by
  induction v generalizing pCur with
  | pair a b iha ihb =>
    intro q; unfold restoreOne; constructor
    · intro h; cases h with
      | pairL h1 => exact .pairL ((iha _ q).mp h1)
      | pairR h2 => exact .pairR ((ihb _ q).mp h2)
    · intro h; cases h with
      | pairL h1 => exact .pairL ((iha _ q).mpr h1)
      | pairR h2 => exact .pairR ((ihb _ q).mpr h2)
  | mutValH ps L w ih =>
    intro q; unfold restoreOne; constructor
    · intro h; cases h with
      | mutHere hl hm hp => exact .mutHere hl hm hp
      | mutIn hl h' => exact .mutIn hl ((ih _ q).mp h')
    · intro h; cases h with
      | mutHere hl hm hp => exact .mutHere hl hm hp
      | mutIn hl h' => exact .mutIn hl ((ih _ q).mpr h')
  | refVal w _ =>
    intro q; unfold restoreOne; split <;> exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | _ =>
    intro q; unfold restoreOne; exact Iff.rfl

theorem ReachPathW.restore_iff (W : World) (H : Hist) (pCur : BorPath) (v : Expr) :
    ∀ q, ReachPathW W (restore H pCur v) q ↔ ReachPathW W v q := by
  induction H generalizing v with
  | nil => intro _; exact Iff.rfl
  | cons hd tl ih =>
    intro q
    exact (ih (restoreOne hd.1 hd.2 pCur v) q).trans (ReachPathW.restoreOne_iff W hd.1 hd.2 pCur v q)

theorem MutDecidedH.restoreOne_pres {W v} (h : MutDecidedH W v)
    (pUpd : BorPath) (vUpd : CellVal) (pCur : BorPath) :
    MutDecidedH W (restoreOne pUpd vUpd pCur v) := by
  induction h generalizing pCur with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair _ _ ih1 ih2 => exact .pair (ih1 _) (ih2 _)
  | refVal => unfold restoreOne; split <;> exact .refVal
  | mutLive hl _ ih => exact .mutLive hl (ih pCur)
  | mutDead hd => exact .mutDead hd

theorem MutDecidedH.restore_pres {W v} (h : MutDecidedH W v) (H : Hist) (pCur : BorPath) :
    MutDecidedH W (restore H pCur v) := by
  induction H generalizing v with
  | nil => exact h
  | cons hd tl ih => exact ih (h.restoreOne_pres hd.1 hd.2 pCur)

theorem ReachLocW.mono_world {M W W' v k} (h : ReachLocW M W' v k)
    (hlive : ∀ α, W'.isLive α → W.isLive α) : ReachLocW M W v k := by
  induction h with
  | refHere => exact .refHere _
  | refStep hm _ ih => exact .refStep hm ih
  | pairL _ ih => exact .pairL ih
  | pairR _ ih => exact .pairR ih
  | mutIn hl _ ih => exact .mutIn (fun α hm => hlive α (hl α hm)) ih

theorem PathAtW.mono_world {M W W' p v q u} (h : PathAtW M W' p v q u)
    (hlive : ∀ α, W'.isLive α → W.isLive α) : PathAtW M W p v q u := by
  induction h with
  | here => exact .here _ _
  | deref hm _ ih => exact .deref hm ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | mutWrap hl _ ih => exact .mutWrap (fun α hm => hlive α (hl α hm)) ih

theorem ReachPathW.mono_world {W W' v q} (h : ReachPathW W' v q)
    (hlive : ∀ α, W'.isLive α → W.isLive α) : ReachPathW W v q := by
  induction h with
  | mutHere hl hm hp => exact .mutHere (fun α h' => hlive α (hl α h')) hm hp
  | mutIn hl _ ih => exact .mutIn (fun α h' => hlive α (hl α h')) ih
  | pairL _ ih => exact .pairL ih
  | pairR _ ih => exact .pairR ih

theorem MutDecided.endLif {M W v α H} (h : MutDecided M W v) :
    MutDecided M (W.setLif α (.dead H)) v := by
  induction h with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2
  | ref hm _ ih => exact .ref hm ih
  | @mutLive L w hl _ ih =>
    by_cases hmem : α ∈ L
    · exact .mutDead ⟨α, hmem, H, by simp [World.setLif]⟩
    · refine .mutLive (fun β hβ => ?_) ih
      have hne : β ≠ α := fun heq => hmem (heq ▸ hβ)
      obtain ⟨H', k', hl'⟩ := hl β hβ
      exact ⟨H', k', by simp [World.setLif, hne, hl']⟩
  | @mutDead L w hd =>
    obtain ⟨β, hβ, H', hd'⟩ := hd
    by_cases heq : β = α
    · subst heq; exact .mutDead ⟨β, hβ, H, by simp [World.setLif]⟩
    · exact .mutDead ⟨β, hβ, H', by simp [World.setLif, heq, hd']⟩

theorem MutDecidedH.endLif {W v α H} (h : MutDecidedH W v) :
    MutDecidedH (W.setLif α (.dead H)) v := by
  induction h with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2
  | refVal => exact .refVal
  | @mutLive ps L w hl _ ih =>
    by_cases hmem : α ∈ L
    · exact .mutDead ⟨α, hmem, H, by simp [World.setLif]⟩
    · refine .mutLive (fun β hβ => ?_) ih
      have hne : β ≠ α := fun heq => hmem (heq ▸ hβ)
      obtain ⟨H', k', hl'⟩ := hl β hβ
      exact ⟨H', k', by simp [World.setLif, hne, hl']⟩
  | @mutDead ps L w hd =>
    obtain ⟨β, hβ, H', hd'⟩ := hd
    by_cases heq : β = α
    · subst heq; exact .mutDead ⟨β, hβ, H, by simp [World.setLif]⟩
    · exact .mutDead ⟨β, hβ, H', by simp [World.setLif, heq, hd']⟩

theorem PathAtW.update_of_not_strict_prefix {M W p0 v q u ℓ wNew}
    (h : PathAtW M W p0 v q u)
    (hno : ∀ p' s, PathAtW M W p0 v p' (.refLoc ℓ) → ¬BorPath.Prefix (.step p' s) q) :
    PathAtW (M.update ℓ wNew) W p0 v q u := by
  induction h with
  | here => exact .here _ _
  | @deref p q ℓ₀ w u hm hrest ih =>
    have hne : ℓ₀ ≠ ℓ := by
      intro heq; subst heq
      exact hno p .deref (.here p (.refLoc ℓ₀)) hrest.prefix
    have hm' : (M.update ℓ wNew) ℓ₀ = some w := by simp [Heap.update, hne, hm]
    exact .deref hm' (ih (fun p' s hp' => hno p' s (.deref hm hp')))
  | fst _ ih => exact .fst (ih (fun p' s hp' => hno p' s (.fst hp')))
  | snd _ ih => exact .snd (ih (fun p' s hp' => hno p' s (.snd hp')))
  | mutWrap hl _ ih => exact .mutWrap hl (ih (fun p' s hp' => hno p' s (.mutWrap hl hp')))

theorem PathAtW.shift_base {M W p1 p2 v q1 u} (h : PathAtW M W p1 v q1 u) :
    ∃ q2, PathAtW M W p2 v q2 u := by
  induction h generalizing p2 with
  | here => exact ⟨p2, .here p2 _⟩
  | deref hm _ ih =>
    obtain ⟨q2, h2⟩ := ih (p2 := .step p2 .deref)
    exact ⟨q2, .deref hm h2⟩
  | fst _ ih =>
    obtain ⟨q2, h2⟩ := ih (p2 := .step p2 .fst)
    exact ⟨q2, .fst h2⟩
  | snd _ ih =>
    obtain ⟨q2, h2⟩ := ih (p2 := .step p2 .snd)
    exact ⟨q2, .snd h2⟩
  | mutWrap hl _ ih =>
    obtain ⟨q2, h2⟩ := ih (p2 := p2)
    exact ⟨q2, .mutWrap hl h2⟩

theorem ReachLocW.exists_pathAtW {M W v ℓ} (h : ReachLocW M W v ℓ) (p0 : BorPath) :
    ∃ q, PathAtW M W p0 v q (.refLoc ℓ) := by
  induction h generalizing p0 with
  | refHere => exact ⟨p0, .here _ _⟩
  | refStep hm _ ih =>
    obtain ⟨q, hq⟩ := ih (.step p0 .deref)
    exact ⟨q, .deref hm hq⟩
  | pairL _ ih =>
    obtain ⟨q, hq⟩ := ih (.step p0 .fst)
    exact ⟨q, .fst hq⟩
  | pairR _ ih =>
    obtain ⟨q, hq⟩ := ih (.step p0 .snd)
    exact ⟨q, .snd hq⟩
  | mutIn hl _ ih =>
    obtain ⟨q, hq⟩ := ih p0
    exact ⟨q, .mutWrap hl hq⟩

/-- Any path in `M.update ℓ vmNew` either avoids `ℓ` (hence is a path in `M`) or
splits at the first dereference of `ℓ` (reaching `ℓ` in `M` and continuing in `vmNew`). -/
theorem PathAtW.update_split {M W p0 v q u ℓ vmNew}
    (h : PathAtW (M.update ℓ vmNew) W p0 v q u) :
    PathAtW M W p0 v q u ∨
    ∃ pℓ, PathAtW M W p0 v pℓ (.refLoc ℓ) ∧ PathAtW (M.update ℓ vmNew) W (.step pℓ .deref) vmNew q u := by
  induction h with
  | here => exact Or.inl (.here _ _)
  | @deref p q ℓ₀ w u hm hrest ih =>
    by_cases heq : ℓ₀ = ℓ
    · subst heq
      simp only [Heap.update, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      exact Or.inr ⟨p, .here p (.refLoc ℓ₀), hrest⟩
    · simp only [Heap.update, ite_eq_right_iff.mpr (fun h => absurd h heq)] at hm
      rcases ih with hM | ⟨pℓ, h1, h2⟩
      · exact Or.inl (.deref hm hM)
      · exact Or.inr ⟨pℓ, .deref hm h1, h2⟩
  | fst _ ih =>
    rcases ih with hM | ⟨pℓ, h1, h2⟩
    · exact Or.inl (.fst hM)
    · exact Or.inr ⟨pℓ, .fst h1, h2⟩
  | snd _ ih =>
    rcases ih with hM | ⟨pℓ, h1, h2⟩
    · exact Or.inl (.snd hM)
    · exact Or.inr ⟨pℓ, .snd h1, h2⟩
  | mutWrap hl _ ih =>
    rcases ih with hM | ⟨pℓ, h1, h2⟩
    · exact Or.inl (.mutWrap hl hM)
    · exact Or.inr ⟨pℓ, .mutWrap hl h1, h2⟩

theorem ReachLocW.update_cases {M W v k ℓ vmNew}
    (h : ReachLocW (M.update ℓ vmNew) W v k) :
    ReachLocW M W v k ∨ (ReachLocW M W v ℓ ∧ ReachLocW (M.update ℓ vmNew) W vmNew k) := by
  induction h with
  | refHere => exact Or.inl (.refHere _)
  | @refStep ℓ₀ k w hm hrest ih =>
    by_cases heq : ℓ₀ = ℓ
    · subst heq
      simp only [Heap.update, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      exact Or.inr ⟨.refHere _, hrest⟩
    · simp only [Heap.update, ite_eq_right_iff.mpr (fun h => absurd h heq)] at hm
      rcases ih with h1 | ⟨h1, h2⟩
      · exact Or.inl (.refStep hm h1)
      · exact Or.inr ⟨.refStep hm h1, h2⟩
  | pairL _ ih =>
    rcases ih with h1 | ⟨h1, h2⟩
    · exact Or.inl (.pairL h1)
    · exact Or.inr ⟨.pairL h1, h2⟩
  | pairR _ ih =>
    rcases ih with h1 | ⟨h1, h2⟩
    · exact Or.inl (.pairR h1)
    · exact Or.inr ⟨.pairR h1, h2⟩
  | mutIn hl _ ih =>
    rcases ih with h1 | ⟨h1, h2⟩
    · exact Or.inl (.mutIn hl h1)
    · exact Or.inr ⟨.mutIn hl h1, h2⟩

theorem MutDecided.update_pres {M W v ℓ vmNew} (hv : MutDecided M W v)
    (hnew : MutDecided (M.update ℓ vmNew) W vmNew) :
    MutDecided (M.update ℓ vmNew) W v := by
  induction hv with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2
  | @ref ℓ₀ w hm _ ih =>
    by_cases heq : ℓ₀ = ℓ
    · subst heq; exact .ref (by simp [Heap.update]) hnew
    · exact .ref (by simp [Heap.update, heq, hm]) ih
  | mutLive hl _ ih => exact .mutLive hl ih
  | mutDead hd => exact .mutDead hd

theorem NoAlias.update_pres {M W v ℓ S_new vmNew vhNew U}
    (hna : NoAlias M W v)
    (hNew : CellAssoc M S_new vmNew vhNew U)
    (hnotNew : ¬S_new ℓ)
    (hdisj : ∀ k, S_new k → ¬ReachLocW M W v k) :
    NoAlias (M.update ℓ vmNew) W v := by
  have hNew' : CellAssoc (M.update ℓ vmNew) S_new vmNew vhNew U :=
    hNew.frame_update hnotNew vmNew
  have hnaNew : NoAlias (M.update ℓ vmNew) W vmNew := hNew'.noAlias W
  intro p q1 q2 k hp1 hp2
  rcases hp1.update_split with h1M | ⟨pℓ1, h1a, h1b⟩
  · rcases hp2.update_split with h2M | ⟨pℓ2, _, h2b⟩
    · exact hna p q1 q2 k h1M h2M
    · have hks : S_new k := (hNew'.reachLocW_iff W k).mpr h2b.reachLocW
      exact False.elim (hdisj k hks h1M.reachLocW)
  · rcases hp2.update_split with h2M | ⟨pℓ2, h2a, h2b⟩
    · have hks : S_new k := (hNew'.reachLocW_iff W k).mpr h1b.reachLocW
      exact False.elim (hdisj k hks h2M.reachLocW)
    · have hpℓ : pℓ1 = pℓ2 := hna p pℓ1 pℓ2 ℓ h1a h2a
      subst hpℓ
      exact hnaNew (.step pℓ1 .deref) q1 q2 k h1b h2b

/-! #### Structural properties of `BorrowAssoc` and `BorrowAssoc.update_at_path` -/

theorem BorrowAssoc.borrowTy {M W bMax anc So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T) : BorrowTy T := by
  induction h with
  | unit _ => exact .unit
  | nat _ _ => exact .nat
  | bool _ _ => exact .bool
  | pair _ _ _ _ _ ih1 ih2 => exact .pair ih1 ih2
  | ref hc _ => cases hc.cellTy with | ref hcu => exact .ref hcu
  | mutLive _ _ _ _ _ _ _ ih => exact .mutL ih
  | mutDead _ hbt _ => exact .mutL hbt

theorem BorrowAssoc.toSkel {M W bMax anc So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T) : SkelAssoc vm vh T := by
  induction h with
  | unit _ => exact .unit
  | nat _ n => exact .nat n
  | bool _ b => exact .bool b
  | pair _ _ _ _ _ ih1 ih2 => exact .pair ih1 ih2
  | ref hc _ => exact hc.toSkel
  | mutLive _ _ _ _ _ _ _ ih => exact .mutL ih
  | mutDead _ _ hsk => exact .mutL hsk

theorem BorrowAssoc.mutDecided {M W bMax anc So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T) : MutDecided M W vm := by
  induction h with
  | unit _ => exact .unit
  | nat _ n => exact .nat n
  | bool _ b => exact .bool b
  | pair _ _ _ _ _ ih1 ih2 => exact .pair ih1 ih2
  | ref hc _ => exact hc.mutDecided W
  | mutLive hl _ _ _ _ _ _ ih => exact .mutLive hl ih
  | mutDead hd _ _ => exact .mutDead hd

theorem BorrowAssoc.mutDecidedH {M W bMax anc So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T) : MutDecidedH W vh := by
  induction h with
  | unit _ => exact .unit
  | nat _ n => exact .nat n
  | bool _ b => exact .bool b
  | pair _ _ _ _ _ ih1 ih2 => exact .pair ih1 ih2
  | ref hc _ => exact hc.mutDecidedH W
  | mutLive hl _ _ _ _ _ _ ih => exact .mutLive hl ih
  | mutDead hd _ _ => exact .mutDead hd

theorem BorrowAssoc.so_sub_sv {M W bMax anc So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T) : LocSub So Sv := by
  induction h with
  | unit _ | nat _ _ | bool _ _ | mutLive _ _ _ _ _ _ _ | mutDead _ _ _ =>
    intro _ h'; exact False.elim h'
  | pair _ _ _ _ _ ih1 ih2 =>
    intro k hk; rcases hk with h1 | h2
    · exact Or.inl (ih1 k h1)
    · exact Or.inr (ih2 k h2)
  | ref _ _ => intro _ h'; exact h'

theorem BorrowAssoc.in_dom {M W bMax anc So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T) : ∀ k, Sv k → M k ≠ none := by
  induction h with
  | unit _ | nat _ _ | bool _ _ | mutDead _ _ _ => intro _ h'; exact False.elim h'
  | pair _ _ _ _ _ ih1 ih2 =>
    intro k hk; rcases hk with h1 | h2
    · exact ih1 k h1
    · exact ih2 k h2
  | ref hc _ =>
    intro k hk; obtain ⟨w, hw⟩ := hc.in_dom k hk; simp [hw]
  | mutLive _ _ _ _ _ _ _ ih => exact ih

theorem BorrowAssoc.reachLocW_iff {M W bMax anc So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T) :
    ∀ k, Sv k ↔ ReachLocW M W vm k := by
  induction h with
  | unit _ | nat _ _ | bool _ _ =>
    intro k; exact ⟨fun h => False.elim h, fun hr => by cases hr⟩
  | pair _ _ _ _ _ ih1 ih2 =>
    intro k; constructor
    · rintro (h1 | h2)
      · exact .pairL ((ih1 k).mp h1)
      · exact .pairR ((ih2 k).mp h2)
    · intro hr; cases hr with
      | pairL h1 => exact Or.inl ((ih1 k).mpr h1)
      | pairR h2 => exact Or.inr ((ih2 k).mpr h2)
  | ref hc _ => exact hc.reachLocW_iff W
  | mutLive hl _ _ _ _ _ _ ih =>
    intro k; constructor
    · intro h'; exact .mutIn hl ((ih k).mp h')
    · intro hr; cases hr with | mutIn _ h' => exact (ih k).mpr h'
  | mutDead hd _ _ =>
    intro k; constructor
    · intro h'; exact False.elim h'
    · intro hr; cases hr with | mutIn hl _ => exact False.elim (World.not_live_and_dead hl hd)

theorem BorrowAssoc.reachPathW_iff {M W bMax anc So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T) :
    ∀ q, P q ↔ ReachPathW W vh q := by
  induction h with
  | unit _ | nat _ _ | bool _ _ =>
    intro q; exact ⟨fun h => False.elim h, fun hr => by cases hr⟩
  | pair _ _ _ _ _ ih1 ih2 =>
    intro q; constructor
    · rintro (h1 | h2)
      · exact .pairL ((ih1 q).mp h1)
      · exact .pairR ((ih2 q).mp h2)
    · intro hr; cases hr with
      | pairL h1 => exact Or.inl ((ih1 q).mpr h1)
      | pairR h2 => exact Or.inr ((ih2 q).mpr h2)
  | ref hc _ =>
    intro q; exact ⟨fun h => False.elim h, fun hr => False.elim (hc.reachPathW_false W q hr)⟩
  | mutLive hl _ _ _ _ _ _ ih =>
    intro q; constructor
    · rintro (⟨p, hmem, hpre⟩ | hin)
      · exact .mutHere hl hmem hpre
      · exact .mutIn hl ((ih q).mp hin)
    · intro hr; cases hr with
      | mutHere _ hmem hpre => exact Or.inl ⟨_, hmem, hpre⟩
      | mutIn _ hin => exact Or.inr ((ih q).mpr hin)
  | mutDead hd _ _ =>
    intro q; constructor
    · intro h'; exact False.elim h'
    · intro hr; cases hr with
      | mutHere hl _ _ => exact False.elim (World.not_live_and_dead hl hd)
      | mutIn hl _ => exact False.elim (World.not_live_and_dead hl hd)

theorem BorrowAssoc.paths_in_bors {M W bMax anc So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T) :
    ∀ q, P q → W.bors q.root ≠ none := by
  induction h with
  | unit _ | nat _ _ | bool _ _ | ref _ _ | mutDead _ _ _ => intro _ h'; exact False.elim h'
  | pair _ _ _ _ _ ih1 ih2 =>
    intro q hq; rcases hq with h1 | h2
    · exact ih1 q h1
    · exact ih2 q h2
  | mutLive _ hst _ _ _ _ _ ih =>
    intro q hq; rcases hq with ⟨p, hmem, hpre⟩ | hin
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      have hi2 : i < _ := hst.1 ▸ hi
      obtain ⟨_, entry, hbor, _, _, _⟩ := hst.2.2 i hi hi2
      rw [← hpre.root_eq]; simp [hbor]
    · exact ih q hin

theorem BorrowAssoc.paths_live {M W bMax anc So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T) :
    ∀ q, P q → W.isLive q.root.lif := by
  induction h with
  | unit _ | nat _ _ | bool _ _ | ref _ _ | mutDead _ _ _ => intro _ h'; exact False.elim h'
  | pair _ _ _ _ _ ih1 ih2 =>
    intro q hq; rcases hq with h1 | h2
    · exact ih1 q h1
    · exact ih2 q h2
  | mutLive hl hst _ _ _ _ _ ih =>
    intro q hq; rcases hq with ⟨p, hmem, hpre⟩ | hin
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      have hi2 : i < _ := hst.1 ▸ hi
      obtain ⟨hrot, _, _, _, _, _⟩ := hst.2.2 i hi hi2
      rw [← hpre.root_eq, hrot]
      exact hl _ (List.getElem_mem hi2)
    · exact ih q hin

theorem BorrowAssoc.paths_not_in_anc {M W bMax anc So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T) :
    ∀ q, P q → q.root ∉ anc := by
  induction h with
  | unit _ | nat _ _ | bool _ _ | ref _ _ | mutDead _ _ _ => intro _ h'; exact False.elim h'
  | pair _ _ _ _ _ ih1 ih2 =>
    intro q hq; rcases hq with h1 | h2
    · exact ih1 q h1
    · exact ih2 q h2
  | mutLive _ _ hna _ _ _ _ ih =>
    intro q hq; rcases hq with ⟨p, hmem, hpre⟩ | hin
    · rw [← hpre.root_eq]; exact hna p hmem
    · intro hanc; exact ih q hin (List.mem_append.mpr (Or.inr hanc))

theorem BorrowAssoc.noAlias {M W bMax anc So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T) : NoAlias M W vm := by
  induction h with
  | unit _ | nat _ _ | bool _ _ => intro _ _ _ _ h1 _; cases h1
  | pair _ hdv _ h1 h2 ih1 ih2 =>
    intro p q1 q2 ℓ hp1 hp2
    cases hp1 with
    | fst a1 =>
      cases hp2 with
      | fst a2 => exact ih1 _ _ _ _ a1 a2
      | snd b2 =>
        exact False.elim (hdv ℓ ⟨(h1.reachLocW_iff ℓ).mpr a1.reachLocW,
          (h2.reachLocW_iff ℓ).mpr b2.reachLocW⟩)
    | snd b1 =>
      cases hp2 with
      | fst a2 =>
        exact False.elim (hdv ℓ ⟨(h1.reachLocW_iff ℓ).mpr a2.reachLocW,
          (h2.reachLocW_iff ℓ).mpr b1.reachLocW⟩)
      | snd b2 => exact ih2 _ _ _ _ b1 b2
  | ref hc _ => exact hc.noAlias W
  | mutLive _ _ _ _ _ _ _ ih =>
    intro p q1 q2 ℓ hp1 hp2
    cases hp1 with | mutWrap _ a1 =>
    cases hp2 with | mutWrap _ a2 =>
    exact ih p q1 q2 ℓ a1 a2
  | mutDead hd _ _ =>
    intro p q1 q2 ℓ hp1 _
    cases hp1 with | mutWrap hl _ =>
    exact False.elim (World.not_live_and_dead hl hd)

theorem BorrowAssoc.lenderCovered_so {M W bMax anc So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T) : LenderCoveredK M W bMax anc So := by
  induction h with
  | unit _ | nat _ _ | bool _ _ | mutLive _ _ _ _ _ _ _ | mutDead _ _ _ =>
    intro _ _ _ _ _ _ h'; exact False.elim h'
  | pair _ _ _ _ _ ih1 ih2 =>
    intro δ entry hbor hnr hbir ℓ hℓ hreach
    rcases hℓ with h1 | h2
    · exact ih1 δ entry hbor hnr hbir ℓ h1 hreach
    · exact ih2 δ entry hbor hnr hbir ℓ h2 hreach
  | ref _ hcov => exact hcov

/-- Every unreclaimed borrow (within `bMax`) reaching a `Sv` location of `BorrowAssoc`
is either in `anc` or has a live path in `P` reaching that location (with `PathAtW`). -/
theorem BorrowAssoc.lender_or_path_sv {M W bMax anc So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T) :
    ∀ δ entry, W.bors δ = some entry → entry.reclaimed = false → BirthOk bMax entry →
    ∀ k, Sv k → ReachLocW M W entry.origMut k →
      δ ∈ anc ∨ (∃ p, P p ∧ p.root = δ ∧ PathAtW M W (.base δ) entry.origMut p (.refLoc k)) := by
  induction h with
  | unit _ | nat _ _ | bool _ _ | mutDead _ _ _ =>
    intro _ _ _ _ _ _ hk _; exact False.elim hk
  | pair _ _ _ _ _ ih1 ih2 =>
    intro δ entry hbor hnr hbir k hk hreach
    rcases hk with h1 | h2
    · rcases ih1 δ entry hbor hnr hbir k h1 hreach with ha | ⟨p, hp, hr, hpa⟩
      · exact Or.inl ha
      · exact Or.inr ⟨p, Or.inl hp, hr, hpa⟩
    · rcases ih2 δ entry hbor hnr hbir k h2 hreach with ha | ⟨p, hp, hr, hpa⟩
      · exact Or.inl ha
      · exact Or.inr ⟨p, Or.inr hp, hr, hpa⟩
  | ref _ hcov =>
    intro δ entry hbor hnr hbir k hk hreach
    exact Or.inl (hcov δ entry hbor hnr hbir k hk hreach)
  | @mutLive anc ps L SoIn SvIn PIn wm wh T hl hst hna hpd hpc hbirM hbin ih =>
    intro δ entry hbor hnr hbir k hk hreach
    rcases ih δ entry hbor hnr hbir k hk hreach with hmem | ⟨p, hp, hr, hpa⟩
    · rcases List.mem_append.mp hmem with hps | hanc
      · rcases List.mem_map.mp hps with ⟨p, hpmem, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpmem
        have hi2 : i < L.length := hst.1 ▸ hi
        obtain ⟨_, entry', hbor', _, _, hpath⟩ := hst.2.2 i hi hi2
        rw [hbor] at hbor'; cases hbor'
        obtain ⟨q, hq⟩ := ((hbin.reachLocW_iff k).mp hk).exists_pathAtW (ps[i]'hi)
        have hfull := hpath.toPathAtW.trans hq
        exact Or.inr ⟨q, Or.inl ⟨ps[i]'hi, List.getElem_mem hi, hq.prefix⟩,
          hq.prefix.root_eq.symm, hfull⟩
      · exact Or.inl hanc
    · exact Or.inr ⟨p, Or.inr hp, hr, hpa⟩

/-- Every unreclaimed borrow (within `bMax`) whose live history snapshot overlaps a path in `P`
is either in `anc` or has its lifetime currently live in `W`. -/
theorem BorrowAssoc.lender_or_path_p {M W bMax anc So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T) :
    ∀ δ entry, W.bors δ = some entry → entry.reclaimed = false → BirthOk bMax entry →
    ∀ q q', ReachPathW W entry.origHist q → P q' → ¬BorPath.Indep q q' →
      δ ∈ anc ∨ W.isLive δ.lif := by
  induction h with
  | unit _ | nat _ _ | bool _ _ | ref _ _ | mutDead _ _ _ =>
    intro _ _ _ _ _ _ _ _ hq' _; exact False.elim hq'
  | pair _ _ _ _ _ ih1 ih2 =>
    intro δ entry hbor hnr hbir q q' hreach hq' hni
    rcases hq' with h1 | h2
    · exact ih1 δ entry hbor hnr hbir q q' hreach h1 hni
    · exact ih2 δ entry hbor hnr hbir q q' hreach h2 hni
  | @mutLive anc ps L SoIn SvIn PIn wm wh T hl hst _ _ hpc _ _ ih =>
    intro δ entry hbor hnr hbir q q' hreach hq' hni
    have mem_ps_live : δ ∈ ps.map BorPath.root → W.isLive δ.lif := by
      intro hm
      rcases List.mem_map.mp hm with ⟨p, hpm, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpm
      have hi2 : i < L.length := hst.1 ▸ hi
      obtain ⟨hrot, _, _, _, _, _⟩ := hst.2.2 i hi hi2
      rw [hrot]
      exact hl _ (List.getElem_mem hi2)
    rcases hq' with ⟨p, hpm, hpre⟩ | hin
    · have hni' : ¬BorPath.Indep p q := fun hind =>
        hni (hind.of_prefix_left hpre).symm
      have hmem := hpc δ entry hbor hnr hbir p hpm q hreach hni'
      rcases List.mem_append.mp hmem with hps | hanc
      · exact Or.inr (mem_ps_live hps)
      · exact Or.inl hanc
    · rcases ih δ entry hbor hnr hbir q q' hreach hin hni with hmem | hlive
      · rcases List.mem_append.mp hmem with hps | hanc
        · exact Or.inr (mem_ps_live hps)
        · exact Or.inl hanc
      · exact Or.inr hlive

theorem BorrowAssoc.baseTy_eq {M W bMax anc So Sv P vm vh T}
    (hb : BaseTy T) (h : BorrowAssoc M W bMax anc So Sv P vm vh T) : vm = vh := by
  cases hb <;> cases h <;> rfl

theorem BorrowAssoc.mono_anc {M W bMax anc₁ anc₂ So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc₁ So Sv P vm vh T)
    (hsub : ∀ δ, δ ∈ anc₁ → δ ∈ anc₂)
    (hdisj : ∀ q, P q → q.root ∉ anc₂) :
    BorrowAssoc M W bMax anc₂ So Sv P vm vh T := by
  induction h generalizing anc₂ with
  | unit _ => exact .unit anc₂
  | nat _ n => exact .nat anc₂ n
  | bool _ b => exact .bool anc₂ b
  | pair hdo hdv hdp _ _ ih1 ih2 =>
    exact .pair hdo hdv hdp
      (ih1 hsub (fun q hq => hdisj q (Or.inl hq)))
      (ih2 hsub (fun q hq => hdisj q (Or.inr hq)))
  | ref hc hcov =>
    exact .ref hc (fun δ e hb hr hbir ℓ hℓ hreach => hsub δ (hcov δ e hb hr hbir ℓ hℓ hreach))
  | @mutLive anc ps L SoIn SvIn PIn wm wh T hl hst hna hpd hpc hbirM hbin ih =>
    have hsub' : ∀ δ, δ ∈ ps.map BorPath.root ++ anc → δ ∈ ps.map BorPath.root ++ anc₂ := fun δ hm => by
      rcases List.mem_append.mp hm with h1 | h2
      · exact List.mem_append.mpr (Or.inl h1)
      · exact List.mem_append.mpr (Or.inr (hsub δ h2))
    have hna' : ∀ p ∈ ps, p.root ∉ anc₂ := fun p hp =>
      hdisj p (Or.inl ⟨p, hp, .refl _⟩)
    have hdisjIn : ∀ q, PIn q → q.root ∉ ps.map BorPath.root ++ anc₂ := by
      intro q hq hmem
      rcases List.mem_append.mp hmem with hps | hanc
      · exact hbin.paths_not_in_anc q hq (List.mem_append.mpr (Or.inl hps))
      · exact hdisj q (Or.inr hq) hanc
    exact .mutLive hl hst hna' hpd
      (fun δ e hb hr hbir p hp q hq hni => hsub' δ (hpc δ e hb hr hbir p hp q hq hni))
      hbirM (ih hsub' hdisjIn)
  | mutDead hd hbt hsk => exact .mutDead hd hbt hsk

theorem BorrowAssoc.eq_sets {M W bMax anc So₁ So₂ Sv₁ Sv₂ P₁ P₂ vm vh T}
    (h : BorrowAssoc M W bMax anc So₁ Sv₁ P₁ vm vh T)
    (hSo : ∀ k, So₁ k ↔ So₂ k) (hSv : ∀ k, Sv₁ k ↔ Sv₂ k) (hP : ∀ q, P₁ q ↔ P₂ q) :
    BorrowAssoc M W bMax anc So₂ Sv₂ P₂ vm vh T := by
  have e1 : So₁ = So₂ := funext fun k => propext (hSo k)
  have e2 : Sv₁ = Sv₂ := funext fun k => propext (hSv k)
  have e3 : P₁ = P₂ := funext fun q => propext (hP q)
  subst e1; subst e2; subst e3; exact h

/-- Extract a `BorrowAssoc` directly from a closed `ExprAssoc` value of `BorrowTy T`. -/
private theorem borrowAssoc_val_extract_aux {M W Γ R vm vh T}
    (h : ExprAssoc M W Γ R vm vh T) :
    Γ = [] → BorrowTy T → IsVal vm →
    ∃ Sv P, BorrowAssoc M W none [] R.ownedLocs Sv P vm vh T ∧
      LocSub Sv (LocUnion (fun k => R.ownedLocs k ∧ R.directLocs k) R.mutLocs) ∧
      PathSub P R.mutPaths := by
  match h with
  | .weak hw h' =>
    intro hΓ hbt hv
    obtain ⟨Sv, P, hb, hsv, hp⟩ := borrowAssoc_val_extract_aux h' hΓ hbt hv
    refine ⟨Sv, P, hb.eq_sets hw.owned (fun _ => Iff.rfl) (fun _ => Iff.rfl), ?_, ?_⟩
    · intro k hk
      rcases hsv k hk with ⟨ho, hd⟩ | hm
      · exact Or.inl ⟨(hw.owned k).mp ho, hw.direct k hd⟩
      · exact Or.inr (hw.mutL k hm)
    · exact fun q hq => hw.paths q (hp q hq)
  | .unit _ =>
    intro _ _ _; exact ⟨LocEmpty, PathEmpty, .unit [], fun _ h => False.elim h, fun _ h => False.elim h⟩
  | .nat n _ =>
    intro _ _ _; exact ⟨LocEmpty, PathEmpty, .nat [] n, fun _ h => False.elim h, fun _ h => False.elim h⟩
  | .bool b _ =>
    intro _ _ _; exact ⟨LocEmpty, PathEmpty, .bool [] b, fun _ h => False.elim h, fun _ h => False.elim h⟩
  | .refVal _ hc hcov =>
    intro _ _ _
    exact ⟨_, PathEmpty, .ref hc (hcov.toK none), fun _ h => Or.inl ⟨h, h⟩, fun _ h => False.elim h⟩
  | .mutVal _ hb =>
    intro _ _ _
    exact ⟨_, _, hb, fun _ h => Or.inr h, fun _ h => h⟩
  | .pair hsp hd h1 h2 =>
    have ih1 := borrowAssoc_val_extract_aux h1
    have ih2 := borrowAssoc_val_extract_aux h2
    intro hΓ hbt hv; subst hΓ; cases hsp
    cases hbt with | pair hbt1 hbt2 =>
    cases hv with | pair hv1 hv2 =>
    obtain ⟨Sv1, P1, hb1, hsv1, hp1⟩ := ih1 rfl hbt1 hv1
    obtain ⟨Sv2, P2, hb2, hsv2, hp2⟩ := ih2 rfl hbt2 hv2
    have hdv : LocDisj Sv1 Sv2 := by
      intro k ⟨k1, k2⟩
      rcases hsv1 k k1 with ⟨ho1, hd1⟩ | m1
      · rcases hsv2 k k2 with ⟨ho2, _⟩ | m2
        · exact hd.owned k ⟨ho1, ho2⟩
        · exact hd.directMutL k ⟨hd1, m2⟩
      · rcases hsv2 k k2 with ⟨_, hd2⟩ | m2
        · exact hd.directMutR k ⟨hd2, m1⟩
        · exact hd.mutMut k ⟨m1, m2⟩
    refine ⟨LocUnion Sv1 Sv2, PathUnion P1 P2,
      .pair hd.owned hdv (PathDisj.mono hp1 hp2 hd.paths) hb1 hb2, ?_, ?_⟩
    · intro k hk
      rcases hk with h1' | h2'
      · rcases hsv1 k h1' with ⟨ho1, hd1⟩ | m1
        · exact Or.inl ⟨Or.inl ho1, Or.inl hd1⟩
        · exact Or.inr (Or.inl m1)
      · rcases hsv2 k h2' with ⟨ho2, hd2⟩ | m2
        · exact Or.inl ⟨Or.inr ho2, Or.inr hd2⟩
        · exact Or.inr (Or.inr m2)
    · intro q hq
      rcases hq with h1' | h2'
      · exact Or.inl (hp1 q h1')
      · exact Or.inr (hp2 q h2')
  | .var hl => intro hΓ _ _; subst hΓ; cases hl
  | .pureBO _ | .bindBO _ _ _ _ | .sexecBO _ _ _ _ | .parBO _ _ _ _
  | .derefMut _ _ | .derefShare _ _ | .readMut _ _ _ | .updateRef _ _ _ _ _
  | .nowVal _ _ _ | .endVal _ _ _ | .shareVal _ _ | .lendVal _ _ _ _ _ _ _ _ =>
    intro _ hbt _; cases hbt
  | .add _ _ _ _ | .letIn _ _ _ _ | .letPair _ _ _ _ | .par _ _ _ _
  | .newRef _ _ | .freeRef _ | .withLifetime _ _ _ _ | .endLifetime _
  | .reclaim _ _ _ _ | .borrow _ _ _ _ _ | .joinMut _ | .dropMut _
  | .share _ | .copyShare _ | .dropShare _ | .copyValMut _ _ | .copyValShare _ _
  | .splitMut _ | .splitShare _ | .execBO _ _ _ _ | .execCont _ _ _ _ _ =>
    intro _ _ hv; cases hv

theorem BorrowAssoc.val_extract {M W R vm vh T}
    (hbt : BorrowTy T) (h : ExprAssoc M W [] R vm vh T) (hv : IsVal vm) :
    ∃ Sv P, BorrowAssoc M W none [] R.ownedLocs Sv P vm vh T ∧
      LocSub Sv (LocUnion R.directLocs R.mutLocs) ∧ PathSub P R.mutPaths := by
  obtain ⟨Sv, P, hb, hsv, hp⟩ := borrowAssoc_val_extract_aux h rfl hbt hv
  exact ⟨Sv, P, hb, fun k hk => (hsv k hk).elim (fun ⟨_, hd⟩ => Or.inl hd) Or.inr, hp⟩

/-- Convert a top-level `BorrowAssoc M W none [] So Sv P vm vh T` back into `ExprAssoc` (for `reclaim`). -/
theorem BorrowAssoc.toExprAssoc {M W So Sv P vm vh T}
    (h : BorrowAssoc M W none [] So Sv P vm vh T) :
    ∃ R, ExprAssoc M W [] R vm vh T ∧
      (∀ k, R.ownedLocs k ↔ So k) ∧ LocSub R.directLocs So ∧ LocSub R.mutLocs Sv ∧
      (∀ k, ¬R.shareLocs k) ∧ PathSub R.mutPaths P ∧ (∀ q, ¬R.histPaths q) ∧
      (∀ α, ¬R.liveLifs α) ∧ (∀ α, ¬R.futureLifs α) ∧
      (∀ δ, ¬R.lendIds δ) ∧ (∀ α, ¬R.endLifs α) := by
  generalize hanc : ([] : List BorId) = anc at h
  induction h with
  | unit _ =>
    exact ⟨Res.empty, .unit .nil, fun _ => Iff.rfl, fun _ h => h, fun _ h => h,
      fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  | nat _ n =>
    exact ⟨Res.empty, .nat n .nil, fun _ => Iff.rfl, fun _ h => h, fun _ h => h,
      fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  | bool _ b =>
    exact ⟨Res.empty, .bool b .nil, fun _ => Iff.rfl, fun _ h => h, fun _ h => h,
      fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  | pair hdo hdv hdp h1 h2 ih1 ih2 =>
    obtain ⟨R1, e1, ho1, hd1, hm1, hs1, hp1, hh1, hl1, hf1, hle1, he1⟩ := ih1 hanc
    obtain ⟨R2, e2, ho2, hd2, hm2, hs2, hp2, hh2, hl2, hf2, hle2, he2⟩ := ih2 hanc
    have hdisj : Res.Disj R1 R2 := {
      owned := fun k ⟨a, b⟩ => hdo k ⟨(ho1 k).mp a, (ho2 k).mp b⟩
      directMutL := fun k ⟨a, b⟩ => hdv k ⟨h1.so_sub_sv k (hd1 k a), hm2 k b⟩
      directMutR := fun k ⟨a, b⟩ => hdv k ⟨hm1 k b, h2.so_sub_sv k (hd2 k a)⟩
      directShareL := fun k ⟨_, b⟩ => hs2 k b
      directShareR := fun k ⟨_, b⟩ => hs1 k b
      mutMut := fun k ⟨a, b⟩ => hdv k ⟨hm1 k a, hm2 k b⟩
      mutShareL := fun k ⟨_, b⟩ => hs2 k b
      mutShareR := fun k ⟨_, b⟩ => hs1 k b
      paths := PathDisj.mono hp1 hp2 hdp
      histMutL := fun p _ hp _ => False.elim (hh1 p hp)
      histMutR := fun p _ hp _ => False.elim (hh2 p hp)
      histHist := fun p _ hp _ => False.elim (hh1 p hp)
      live := fun α ⟨a, _⟩ => hl1 α a
      future := fun α ⟨a, _⟩ => hf1 α a
      lends := fun δ ⟨a, _⟩ => hle1 δ a
      liveEndL := fun α ⟨a, _⟩ => hl1 α a
      liveEndR := fun α ⟨a, _⟩ => hl2 α a
    }
    refine ⟨Res.union R1 R2, .pair .nil hdisj e1 e2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k; simp only [Res.union, LocUnion, ho1 k, ho2 k]
    · intro k hk; rcases hk with a | b; exact Or.inl (hd1 k a); exact Or.inr (hd2 k b)
    · intro k hk; rcases hk with a | b; exact Or.inl (hm1 k a); exact Or.inr (hm2 k b)
    · intro k hk; rcases hk with a | b; exact hs1 k a; exact hs2 k b
    · intro q hq; rcases hq with a | b; exact Or.inl (hp1 q a); exact Or.inr (hp2 q b)
    · intro q hq; rcases hq with a | b; exact hh1 q a; exact hh2 q b
    · intro α h; rcases h with a | b; exact hl1 α a; exact hl2 α b
    · intro α h; rcases h with a | b; exact hf1 α a; exact hf2 α b
    · intro δ h; rcases h with a | b; exact hle1 δ a; exact hle2 δ b
    · intro α h; rcases h with a | b; exact he1 α a; exact he2 α b
  | ref hc hcov =>
    subst hanc
    exact ⟨Res.singleRef _, .refVal .nil hc hcov.toPlain, fun _ => Iff.rfl, fun _ h => h,
      fun _ h => False.elim h, fun _ h => h, fun _ h => False.elim h, fun _ h => h,
      fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  | mutLive hl hst hna hpd hpc hbirM hbin _ =>
    subst hanc
    exact ⟨Res.singleMut _ _, .mutVal .nil (.mutLive hl hst hna hpd hpc hbirM hbin),
      fun _ => Iff.rfl, fun _ h => False.elim h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
      fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  | mutDead hd hbt hsk =>
    subst hanc
    exact ⟨Res.singleMut LocEmpty PathEmpty, .mutVal .nil (.mutDead hd hbt hsk),
      fun _ => Iff.rfl, fun _ h => False.elim h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
      fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- Preserve `BorrowAssoc` when `M` is updated at a location `ℓ` outside `Sv`
(with `S_new` disjoint from `Sv` and `ℓ`, and `ℓ` either owned above `anc` or
path-independent from `P` along every unreclaimed borrow within `bMax` reaching `ℓ`). -/
theorem BorrowAssoc.frame_update_other {M W bMax anc So Sv P vm vh T ℓ S_new vmNew vhNew U}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T)
    (hwf : World.WellFormed M W)
    (hnotSv : ¬Sv ℓ)
    (hnotNewℓ : ¬S_new ℓ)
    (hdisjNew : LocDisj S_new Sv)
    (hNew : CellAssoc M S_new vmNew vhNew U)
    (hpathSafe : ∀ δ entry, W.bors δ = some entry → entry.reclaimed = false →
      BirthOk bMax entry → ReachLocW M W entry.origMut ℓ →
      δ ∈ anc ∨ ∃ pAct, PathAtW M W (.base δ) entry.origMut pAct (.refLoc ℓ) ∧
        ∀ q, P q → BorPath.Indep pAct q) :
    BorrowAssoc (M.update ℓ vmNew) W bMax anc So Sv P vm vh T := by
  induction h with
  | unit anc => exact .unit anc
  | nat anc n => exact .nat anc n
  | bool anc b => exact .bool anc b
  | pair hdo hdv hdp _ _ ih1 ih2 =>
    exact .pair hdo hdv hdp
      (ih1 (fun h => hnotSv (Or.inl h))
        (LocDisj.mono (fun _ h => h) (fun _ h => Or.inl h) hdisjNew)
        (fun δ e hb hr hbir hreach => (hpathSafe δ e hb hr hbir hreach).imp_right fun ⟨p, hp, hi⟩ =>
          ⟨p, hp, fun q hq => hi q (Or.inl hq)⟩))
      (ih2 (fun h => hnotSv (Or.inr h))
        (LocDisj.mono (fun _ h => h) (fun _ h => Or.inr h) hdisjNew)
        (fun δ e hb hr hbir hreach => (hpathSafe δ e hb hr hbir hreach).imp_right fun ⟨p, hp, hi⟩ =>
          ⟨p, hp, fun q hq => hi q (Or.inr hq)⟩))
  | ref hc hcov =>
    refine .ref (hc.frame_update hnotSv vmNew) ?_
    intro δ entry hbor hnr hbir k hk hreach'
    rcases hreach'.update_cases with hreachM | ⟨_, hreachNew⟩
    · exact hcov δ entry hbor hnr hbir k hk hreachM
    · have hNew' : CellAssoc (M.update ℓ vmNew) S_new vmNew vhNew U :=
        hNew.frame_update hnotNewℓ vmNew
      have hks : S_new k := (hNew'.reachLocW_iff W k).mpr hreachNew
      exact False.elim (hdisjNew k ⟨hks, hk⟩)
  | @mutLive anc ps L SoIn SvIn PIn wm wh T hl hst hna hpd hpc hbirM _ ih =>
    have hst' : MutStackValid (M.update ℓ vmNew) W ps L wm := by
      refine ⟨hst.1, hst.2.1, fun i hi1 hi2 => ?_⟩
      obtain ⟨hrot, entry, hbor, hlif, hnr, hpath⟩ := hst.2.2 i hi1 hi2
      refine ⟨hrot, entry, hbor, hlif, hnr, ?_⟩
      refine hpath.update_of_not_strict_prefix ?_
      intro p' s hp' hpre
      have hreachℓ : ReachLocW M W entry.origMut ℓ := hp'.reachLocW
      have hbirE : BirthOk bMax entry := by
        cases bMax with
        | none => trivial
        | some b => exact hbirM b rfl (ps[i]'hi1) (List.getElem_mem hi1) entry hbor
      rcases hpathSafe (ps[i]'hi1).root entry hbor hnr hbirE hreachℓ with hanc | ⟨pAct, hpAct, hind⟩
      · exact hna (ps[i]'hi1) (List.getElem_mem hi1) hanc
      · have hnaE : NoAlias M W entry.origMut := ((hwf.1 _ _ hbor).2.2.2.2 hnr).2.1
        have heq : p' = pAct := hnaE _ _ _ _ hp' hpAct
        subst heq
        have hpq : BorPath.Prefix p' (ps[i]'hi1) :=
          BorPath.Prefix.trans (.step s (.refl _)) hpre
        exact (hind (ps[i]'hi1) (Or.inl ⟨ps[i]'hi1, List.getElem_mem hi1, .refl _⟩)).1 hpq
    exact .mutLive hl hst' hna hpd hpc hbirM
      (ih hnotSv hdisjNew (fun δ e hb hr hbir hreach =>
        (hpathSafe δ e hb hr hbir hreach).imp (fun ha => List.mem_append.mpr (Or.inr ha))
          (fun ⟨p, hp, hi⟩ => ⟨p, hp, fun q hq => hi q (Or.inr hq)⟩)))
  | mutDead hd hbt hsk => exact .mutDead hd hbt hsk

/-- Helper: extracting `S_old ⊆ Sv` from `PathAtW` inside `BorrowAssoc`. -/
theorem BorrowAssoc.path_sub_old {M W bMax anc So Sv P vm vh T pCur pTarget ℓ U S_old vmOld vhOld}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T)
    (hp : PathAtW M W pCur vm pTarget (.refLoc ℓ))
    (hmOld : M ℓ = some vmOld)
    (hOld : CellAssoc M S_old vmOld vhOld U) :
    Sv ℓ ∧ LocSub S_old Sv := by
  have hℓ : Sv ℓ := (h.reachLocW_iff ℓ).mpr hp.reachLocW
  refine ⟨hℓ, fun k hk => (h.reachLocW_iff k).mpr ?_⟩
  have hreachK : ReachLocW M W vmOld k := (hOld.reachLocW_iff W k).mp hk
  have hpFull : PathAtW M W pCur vm (.step pTarget .deref) vmOld :=
    hp.trans (.deref hmOld (.here _ _))
  obtain ⟨q, hq⟩ := hreachK.exists_pathAtW (.step pTarget .deref)
  exact (hpFull.trans hq).reachLocW

/-- **Borrow-Level Update Lemma**: updating `M ℓ` from `vmOld` (`S_old`) to `vmNew` (`S_new`, `cvNew`)
along `PathAtW M W pCur vm pTarget (.refLoc ℓ)` matches `restoreOne pTarget cvNew pCur` on `BorrowAssoc`,
transforming both `So` and `Sv` via `updateOwned ℓ S_old S_new`. -/
theorem BorrowAssoc.update_at_path
    {M W bMax anc So Sv P vm vh T pCur pTarget ℓ U S_old S_new vmOld vhOld vmNew cvNew}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T)
    (hwf : World.WellFormed M W)
    (hp : PathAtW M W pCur vm pTarget (.refLoc ℓ))
    (hmOld : M ℓ = some vmOld)
    (hOld : CellAssoc M S_old vmOld vhOld U)
    (hNew : CellAssoc M S_new vmNew cvNew.toExpr U)
    (hcovNew : LenderCovered M W [] S_new)
    (hdisjNew : LocDisj S_new Sv) :
    BorrowAssoc (M.update ℓ vmNew) W bMax anc
      (updateOwned ℓ S_old S_new So) (updateOwned ℓ S_old S_new Sv) P
      vm (restoreOne pTarget cvNew pCur vh) T := by
  have hℓSv : Sv ℓ := (h.reachLocW_iff ℓ).mpr hp.reachLocW
  have hnotNewℓ : ¬S_new ℓ := fun hn => hdisjNew ℓ ⟨hn, hℓSv⟩
  have hNew' : CellAssoc (M.update ℓ vmNew) S_new vmNew cvNew.toExpr U :=
    hNew.frame_update hnotNewℓ vmNew
  generalize hu : Expr.refLoc ℓ = u at hp
  induction h generalizing pCur pTarget with
  | unit _ | nat _ _ | bool _ _ => cases hp; cases hu
  | @pair anc So1 So2 Sv1 Sv2 P1 P2 a₁ a₂ b₁ b₂ T₁ T₂ hdo hdv hdp h1 h2 ih1 ih2 =>
    cases hp with
    | here => cases hu
    | fst hp1 =>
      have hℓ1 : Sv1 ℓ := (h1.reachLocW_iff ℓ).mpr (hu ▸ hp1).reachLocW
      have hnotSv2 : ¬Sv2 ℓ := fun h2' => hdv ℓ ⟨hℓ1, h2'⟩
      have hnotSo2 : ¬So2 ℓ := fun h2' => hnotSv2 (h2.so_sub_sv ℓ h2')
      have hsubOld1 : LocSub S_old Sv1 := (h1.path_sub_old (hu ▸ hp1) hmOld hOld).2
      have hdisjOldSv2 : LocDisj Sv2 S_old := LocDisj.mono (fun _ h => h) hsubOld1 hdv.symm
      have hdisjOldSo2 : LocDisj So2 S_old := LocDisj.mono h2.so_sub_sv (fun _ h => h) hdisjOldSv2
      have hdisjNew1 : LocDisj S_new Sv1 := fun k ⟨hn, h1k⟩ => hdisjNew k ⟨hn, Or.inl h1k⟩
      have hdisjNew2 : LocDisj S_new Sv2 := fun k ⟨hn, h2k⟩ => hdisjNew k ⟨hn, Or.inr h2k⟩
      have hdisjNewSo1 : LocDisj S_new So1 := LocDisj.mono (fun _ h => h) h1.so_sub_sv hdisjNew1
      have hdisjNewSo2 : LocDisj S_new So2 := LocDisj.mono (fun _ h => h) h2.so_sub_sv hdisjNew2
      have hL := ih1 hdisjNew1 hℓ1 hp1
      have hR_raw : BorrowAssoc (M.update ℓ vmNew) W bMax anc So2 Sv2 P2 a₂ b₂ T₂ :=
        h2.frame_update_other hwf hnotSv2 hnotNewℓ hdisjNew2 hNew fun δ entry hbor hnr hbir hreach =>
          (h1.lender_or_path_sv δ entry hbor hnr hbir ℓ hℓ1 hreach).imp_right fun ⟨p, hpP1, _, hpa⟩ =>
            ⟨p, hpa, fun q hq => hdp p q hpP1 hq⟩
      have hR := hR_raw.eq_sets
        (fun k => (updateOwned_of_not_mem (S_new := S_new) hnotSo2 hdisjOldSo2 k).symm)
        (fun k => (updateOwned_of_not_mem (S_new := S_new) hnotSv2 hdisjOldSv2 k).symm)
        (fun _ => Iff.rfl)
      have hnotSnd : ¬BorPath.Prefix (.step pCur .snd) pTarget := fun hsnd =>
        BorPath.Prefix.disjoint_siblings (by decide) hp1.prefix hsnd
      unfold restoreOne
      rw [restoreOne_irrel hnotSnd]
      exact (BorrowAssoc.pair (updateOwned_disj hdo hdisjNewSo1 hdisjNewSo2)
        (updateOwned_disj hdv hdisjNew1 hdisjNew2) hdp hL hR).eq_sets
        (fun k => (updateOwned_union k).symm)
        (fun k => (updateOwned_union k).symm)
        (fun _ => Iff.rfl)
    | snd hp2 =>
      have hℓ2 : Sv2 ℓ := (h2.reachLocW_iff ℓ).mpr (hu ▸ hp2).reachLocW
      have hnotSv1 : ¬Sv1 ℓ := fun h1' => hdv ℓ ⟨h1', hℓ2⟩
      have hnotSo1 : ¬So1 ℓ := fun h1' => hnotSv1 (h1.so_sub_sv ℓ h1')
      have hsubOld2 : LocSub S_old Sv2 := (h2.path_sub_old (hu ▸ hp2) hmOld hOld).2
      have hdisjOldSv1 : LocDisj Sv1 S_old := LocDisj.mono (fun _ h => h) hsubOld2 hdv
      have hdisjOldSo1 : LocDisj So1 S_old := LocDisj.mono h1.so_sub_sv (fun _ h => h) hdisjOldSv1
      have hdisjNew1 : LocDisj S_new Sv1 := fun k ⟨hn, h1k⟩ => hdisjNew k ⟨hn, Or.inl h1k⟩
      have hdisjNew2 : LocDisj S_new Sv2 := fun k ⟨hn, h2k⟩ => hdisjNew k ⟨hn, Or.inr h2k⟩
      have hdisjNewSo1 : LocDisj S_new So1 := LocDisj.mono (fun _ h => h) h1.so_sub_sv hdisjNew1
      have hdisjNewSo2 : LocDisj S_new So2 := LocDisj.mono (fun _ h => h) h2.so_sub_sv hdisjNew2
      have hR := ih2 hdisjNew2 hℓ2 hp2
      have hL_raw : BorrowAssoc (M.update ℓ vmNew) W bMax anc So1 Sv1 P1 a₁ b₁ T₁ :=
        h1.frame_update_other hwf hnotSv1 hnotNewℓ hdisjNew1 hNew fun δ entry hbor hnr hbir hreach =>
          (h2.lender_or_path_sv δ entry hbor hnr hbir ℓ hℓ2 hreach).imp_right fun ⟨p, hpP2, _, hpa⟩ =>
            ⟨p, hpa, fun q hq => (hdp q p hq hpP2).symm⟩
      have hL := hL_raw.eq_sets
        (fun k => (updateOwned_of_not_mem (S_new := S_new) hnotSo1 hdisjOldSo1 k).symm)
        (fun k => (updateOwned_of_not_mem (S_new := S_new) hnotSv1 hdisjOldSv1 k).symm)
        (fun _ => Iff.rfl)
      have hnotFst : ¬BorPath.Prefix (.step pCur .fst) pTarget := fun hfst =>
        BorPath.Prefix.disjoint_siblings (by decide) hfst hp2.prefix
      unfold restoreOne
      rw [restoreOne_irrel hnotFst]
      exact (BorrowAssoc.pair (updateOwned_disj hdo hdisjNewSo1 hdisjNewSo2)
        (updateOwned_disj hdv hdisjNew1 hdisjNew2) hdp hL hR).eq_sets
        (fun k => (updateOwned_union k).symm)
        (fun k => (updateOwned_union k).symm)
        (fun _ => Iff.rfl)
  | @ref anc S ℓ₀ wh U₀ hc hcov =>
    have hpA : PathAt M pCur (.refLoc ℓ₀) pTarget (.refLoc ℓ) := (hu ▸ hp).toPathAt
    have hc' := hc.update_at_path hpA hmOld hOld hNew hdisjNew
    have hcov' : LenderCoveredK (M.update ℓ vmNew) W bMax anc (updateOwned ℓ S_old S_new S) := by
      intro δ entry hbor hnr hbir k hk hreach'
      rcases hk with ⟨hkS, _⟩ | ⟨hℓS, hkNew⟩
      · rcases hreach'.update_cases with hreachM | ⟨_, hreachNew⟩
        · exact hcov δ entry hbor hnr hbir k hkS hreachM
        · exact False.elim (hdisjNew k ⟨(hNew'.reachLocW_iff W k).mpr hreachNew, hkS⟩)
      · rcases hreach'.update_cases with hreachM | ⟨hreachℓ, _⟩
        · cases hcovNew δ entry hbor hnr k hkNew hreachM
        · exact hcov δ entry hbor hnr hbir ℓ hℓS hreachℓ
    unfold restoreOne at hc' ⊢
    by_cases hpeq : pCur = pTarget
    · simp only [hpeq, ↓reduceIte] at hc' ⊢; exact .ref hc' hcov'
    · simp only [hpeq, ↓reduceIte] at hc' ⊢; exact .ref hc' hcov'
  | @mutLive anc ps L SoIn SvIn PIn wm wh T hl hst hna hpd hpc hbirM hbin ih =>
    cases hp with
    | here => cases hu
    | mutWrap _ hpin =>
      have hRec := ih hdisjNew hℓSv hpin
      have hst' : MutStackValid (M.update ℓ vmNew) W ps L wm := by
        refine ⟨hst.1, hst.2.1, fun i hi1 hi2 => ?_⟩
        obtain ⟨hrot, entry, hbor, hlif, hnr, hpath⟩ := hst.2.2 i hi1 hi2
        refine ⟨hrot, entry, hbor, hlif, hnr, ?_⟩
        refine hpath.update_of_not_strict_prefix ?_
        intro p' s hp' hpre
        obtain ⟨q2, hq2⟩ := (hu ▸ hpin).shift_base (p2 := ps[i]'hi1)
        have hfull : PathAtW M W (.base (ps[i]'hi1).root) entry.origMut q2 (.refLoc ℓ) :=
          hpath.toPathAtW.trans hq2
        have hnaE : NoAlias M W entry.origMut := ((hwf.1 _ _ hbor).2.2.2.2 hnr).2.1
        have heq : p' = q2 := hnaE _ _ _ _ hp' hfull
        subst heq
        exact BorPath.Prefix.not_step_left (BorPath.Prefix.trans hpre hq2.prefix)
      unfold restoreOne
      exact (BorrowAssoc.mutLive hl hst' hna hpd hpc hbirM hRec).eq_sets
        (fun k => by simp [updateOwned, LocEmpty])
        (fun _ => Iff.rfl)
        (fun _ => Iff.rfl)
  | mutDead hd _ _ =>
    cases hp with
    | here => cases hu
    | mutWrap hl _ => exact False.elim (World.not_live_and_dead hl hd)

/-- Heap agreement lifting for `BorrowAssoc` (used by `alloc` and `free`). -/
theorem BorrowAssoc.frame_heap_agree {M M' W bMax anc So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T)
    (hSv : ∀ k, Sv k → M' k = M k)
    (hBors : ∀ δ entry, W.bors δ = some entry → entry.reclaimed = false →
      ∀ k, ReachLocW M W entry.origMut k → M' k = M k) :
    BorrowAssoc M' W bMax anc So Sv P vm vh T := by
  induction h with
  | unit anc => exact .unit anc
  | nat anc n => exact .nat anc n
  | bool anc b => exact .bool anc b
  | pair hdo hdv hdp _ _ ih1 ih2 =>
    exact .pair hdo hdv hdp (ih1 (fun k hk => hSv k (Or.inl hk))) (ih2 (fun k hk => hSv k (Or.inr hk)))
  | ref hc hcov =>
    refine .ref (hc.frame_agree hSv) ?_
    intro δ entry hbor hnr hbir k hk hreach'
    have hreachM := (ReachLocW.frame_agree_iff (hBors δ entry hbor hnr) k).mp hreach'
    exact hcov δ entry hbor hnr hbir k hk hreachM
  | @mutLive anc ps L SoIn SvIn PIn wm wh T hl hst hna hpd hpc hbirM _ ih =>
    have hst' : MutStackValid M' W ps L wm := by
      refine ⟨hst.1, hst.2.1, fun i hi1 hi2 => ?_⟩
      obtain ⟨hrot, entry, hbor, hlif, hnr, hpath⟩ := hst.2.2 i hi1 hi2
      exact ⟨hrot, entry, hbor, hlif, hnr, hpath.frame_agree (hBors _ entry hbor hnr)⟩
    exact .mutLive hl hst' hna hpd hpc hbirM (ih hSv)
  | mutDead hd hbt hsk => exact .mutDead hd hbt hsk

/-- World-monotonicity lifting for `BorrowAssoc` (handles `newLif`, `borrow`, `reclaim`, `appendLifs`). -/
theorem BorrowAssoc.world_pres {M W W' bMax anc So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T)
    (hwf : World.WellFormed M W)
    (hlive : ∀ α, W.isLive α → W'.isLive α)
    (hdead : ∀ α, W.isDead α → W'.isDead α)
    (hborPres : ∀ δ entry, W.bors δ = some entry → entry.reclaimed = false →
      W.isLive entry.lif → W'.bors δ = some entry)
    (hborNewLoc : ∀ δ entry, W'.bors δ = some entry → entry.reclaimed = false →
      BirthOk bMax entry → W.bors δ ≠ some entry → ∀ k, Sv k → ¬ReachLocW M W' entry.origMut k)
    (hborNewPath : ∀ δ entry, W'.bors δ = some entry → entry.reclaimed = false →
      BirthOk bMax entry → W.bors δ ≠ some entry →
      ∀ p, P p → ∀ q, ReachPathW W' entry.origHist q → BorPath.Indep p q) :
    BorrowAssoc M W' bMax anc So Sv P vm vh T := by
  induction h with
  | unit anc => exact .unit anc
  | nat anc n => exact .nat anc n
  | bool anc b => exact .bool anc b
  | pair hdo hdv hdp _ _ ih1 ih2 =>
    exact .pair hdo hdv hdp
      (ih1 (fun δ e hb hr hbir hne k hk => hborNewLoc δ e hb hr hbir hne k (Or.inl hk))
           (fun δ e hb hr hbir hne p hp => hborNewPath δ e hb hr hbir hne p (Or.inl hp)))
      (ih2 (fun δ e hb hr hbir hne k hk => hborNewLoc δ e hb hr hbir hne k (Or.inr hk))
           (fun δ e hb hr hbir hne p hp => hborNewPath δ e hb hr hbir hne p (Or.inr hp)))
  | ref hc hcov =>
    refine .ref hc ?_
    intro δ entry hbor' hnr hbir k hk hreach'
    by_cases hwas : W.bors δ = some entry
    · have hdec : MutDecided M W entry.origMut := ((hwf.1 δ entry hwas).2.2.2.2 hnr).2.2.1
      have hreachM := (ReachLocW.world_iff_of_decided hdec hlive hdead k).mp hreach'
      exact hcov δ entry hwas hnr hbir k hk hreachM
    · exact False.elim (hborNewLoc δ entry hbor' hnr hbir hwas k hk hreach')
  | @mutLive anc ps L SoIn SvIn PIn wm wh T hl hst hna hpd hpc hbirM _ ih =>
    have hl' : W'.allLive L := fun α hm => hlive α (hl α hm)
    have hst' : MutStackValid M W' ps L wm := by
      refine ⟨hst.1, hst.2.1, fun i hi1 hi2 => ?_⟩
      obtain ⟨hrot, entry, hbor, hlif, hnr, hpath⟩ := hst.2.2 i hi1 hi2
      have hliveE : W.isLive entry.lif := hlif ▸ hl (L[i]'hi2) (List.getElem_mem hi2)
      have hbor' : W'.bors (ps[i]'hi1).root = some entry := hborPres _ entry hbor hnr hliveE
      exact ⟨hrot, entry, hbor', hlif, hnr, hpath.world_pres hlive⟩
    have hpc' : PathCoveredK W' bMax (ps.map BorPath.root ++ anc) ps := by
      intro δ entry hbor' hnr hbir p hp q hq hni
      by_cases hwas : W.bors δ = some entry
      · have hdecH : MutDecidedH W entry.origHist := ((hwf.1 δ entry hwas).2.2.2.2 hnr).2.2.2.1
        have hqM := (ReachPathW.world_iff_of_decided hdecH hlive hdead q).mp hq
        exact hpc δ entry hwas hnr hbir p hp q hqM hni
      · exact False.elim (hni (hborNewPath δ entry hbor' hnr hbir hwas p (Or.inl ⟨p, hp, .refl _⟩) q hq))
    have hbirM' : ∀ b, bMax = some b → ∀ p ∈ ps, ∀ e, W'.bors p.root = some e → e.birth ≤ b := by
      intro b hbEq p hp e he'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hi2 : i < L.length := hst.1 ▸ hi
      obtain ⟨_, entry, hbor, hlif, hnr, _⟩ := hst.2.2 i hi hi2
      have hliveE : W.isLive entry.lif := hlif ▸ hl (L[i]'hi2) (List.getElem_mem hi2)
      have hbor' := hborPres _ entry hbor hnr hliveE
      rw [hbor'] at he'; cases he'
      exact hbirM b hbEq (ps[i]'hi) hp e hbor
    exact .mutLive hl' hst' hna hpd hpc' hbirM'
      (ih hborNewLoc (fun δ e hb hr hbir hne p hp => hborNewPath δ e hb hr hbir hne p (Or.inr hp)))
  | mutDead hd hbt hsk =>
    obtain ⟨α, hm, hda⟩ := hd
    exact .mutDead ⟨α, hm, hdead α hda⟩ hbt hsk

/-- Ending a lifetime `α` preserves `BorrowAssoc`, degrading any `Mut` mentioning `α`
to `mutDead` and shrinking `Sv` and `P` while keeping `So` exact. -/
theorem BorrowAssoc.endLif {M W bMax anc So Sv P vm vh T α H}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T) :
    ∃ Sv' P', LocSub Sv' Sv ∧ PathSub P' P ∧
      BorrowAssoc M (W.setLif α (.dead H)) bMax anc So Sv' P' vm vh T := by
  have hliveRev : ∀ β, (W.setLif α (.dead H)).isLive β → W.isLive β := by
    intro β ⟨H', k', h'⟩
    by_cases heq : β = α
    · subst heq; simp [World.setLif] at h'
    · simp [World.setLif, heq] at h'; exact ⟨H', k', h'⟩
  induction h with
  | unit anc => exact ⟨LocEmpty, PathEmpty, fun _ h => h, fun _ h => h, .unit anc⟩
  | nat anc n => exact ⟨LocEmpty, PathEmpty, fun _ h => h, fun _ h => h, .nat anc n⟩
  | bool anc b => exact ⟨LocEmpty, PathEmpty, fun _ h => h, fun _ h => h, .bool anc b⟩
  | pair hdo hdv hdp _ _ ih1 ih2 =>
    obtain ⟨Sv1', P1', hs1, hp1, hb1⟩ := ih1
    obtain ⟨Sv2', P2', hs2, hp2, hb2⟩ := ih2
    exact ⟨LocUnion Sv1' Sv2', PathUnion P1' P2',
      fun k hk => hk.elim (fun a => Or.inl (hs1 k a)) (fun b => Or.inr (hs2 k b)),
      fun q hq => hq.elim (fun a => Or.inl (hp1 q a)) (fun b => Or.inr (hp2 q b)),
      .pair hdo (LocDisj.mono hs1 hs2 hdv) (PathDisj.mono hp1 hp2 hdp) hb1 hb2⟩
  | ref hc hcov =>
    refine ⟨_, PathEmpty, fun _ h => h, fun _ h => h, .ref hc ?_⟩
    intro δ entry hbor hnr hbir k hk hreach'
    exact hcov δ entry hbor hnr hbir k hk (hreach'.mono_world hliveRev)
  | @mutLive anc ps L SoIn SvIn PIn wm wh T hl hst hna hpd hpc hbirM hbin ih =>
    by_cases hmem : α ∈ L
    · refine ⟨LocEmpty, PathEmpty, fun _ h => False.elim h, fun _ h => False.elim h, ?_⟩
      exact .mutDead ⟨α, hmem, H, by simp [World.setLif]⟩ hbin.borrowTy hbin.toSkel
    · obtain ⟨Sv', P', hs', hp', hb'⟩ := ih
      have hl' : (W.setLif α (.dead H)).allLive L := by
        intro β hβ
        have hne : β ≠ α := fun heq => hmem (heq ▸ hβ)
        obtain ⟨H', k', h'⟩ := hl β hβ
        exact ⟨H', k', by simp [World.setLif, hne, h']⟩
      have hst' : MutStackValid M (W.setLif α (.dead H)) ps L wm := by
        refine ⟨hst.1, hst.2.1, fun i hi1 hi2 => ?_⟩
        obtain ⟨hrot, entry, hbor, hlif, hnr, hpath⟩ := hst.2.2 i hi1 hi2
        exact ⟨hrot, entry, hbor, hlif, hnr, hpath.endLif hmem⟩
      have hpc' : PathCoveredK (W.setLif α (.dead H)) bMax (ps.map BorPath.root ++ anc) ps := by
        intro δ entry hbor hnr hbir p hp q hq hni
        exact hpc δ entry hbor hnr hbir p hp q (hq.mono_world hliveRev) hni
      exact ⟨Sv', fun q => (∃ p ∈ ps, BorPath.Prefix p q) ∨ P' q, hs',
        fun q hq => hq.imp_right (hp' q),
        .mutLive hl' hst' hna (PathDisj.mono (fun _ h => h) hp' hpd) hpc' hbirM hb'⟩
  | mutDead hd hbt hsk =>
    obtain ⟨β, hβ, H', hd'⟩ := hd
    by_cases heq : β = α
    · subst heq
      exact ⟨LocEmpty, PathEmpty, fun _ h => h, fun _ h => h,
        .mutDead ⟨β, hβ, H, by simp [World.setLif]⟩ hbt hsk⟩
    · exact ⟨LocEmpty, PathEmpty, fun _ h => h, fun _ h => h,
        .mutDead ⟨β, hβ, H', by simp [World.setLif, heq, hd']⟩ hbt hsk⟩

/-- Tighten a top-level `BorrowAssoc M W none []` to a newly allocated lender `δ` at
birth timestamp `W.nextBirth` (used by `borrowVal`). -/
theorem BorrowAssoc.to_lend_birth {M W So Sv P vm vh T}
    (h : BorrowAssoc M W none [] So Sv P vm vh T)
    (hwf : World.WellFormed M W)
    {δ : BorId} {α : Lif} {H : Hist} {k : Nat}
    (hl : W.lifs α = .live H k) (hδ : δ = ⟨α, k⟩) :
    let W' := (W.setLif α (.live H (k + 1))).addBor δ ⟨α, vm, vh, T, false, W.nextBirth⟩
    BorrowAssoc M W' (some W.nextBirth) [δ] So Sv P vm vh T := by
  intro W'
  have hnone : W.bors δ = none := by
    cases hb : W.bors δ with
    | none => rfl
    | some e =>
      have hlt := (hwf.1 δ e hb).2.2.2.1 H k (hδ ▸ hl)
      rw [hδ] at hlt; simp at hlt
  have hlive_iff : ∀ β, W'.isLive β ↔ W.isLive β := by
    intro β; constructor
    · rintro ⟨H', k', h'⟩
      by_cases heq : β = α
      · subst heq; exact ⟨H, k, hl⟩
      · simp [W', World.addBor, World.setLif, heq] at h'; exact ⟨H', k', h'⟩
    · rintro ⟨H', k', h'⟩
      by_cases heq : β = α
      · subst heq; exact ⟨H, k + 1, by simp [W', World.addBor, World.setLif]⟩
      · exact ⟨H', k', by simp [W', World.addBor, World.setLif, heq, h']⟩
  have hdead_iff : ∀ β, W'.isDead β ↔ W.isDead β := by
    intro β; constructor
    · rintro ⟨H', h'⟩
      by_cases heq : β = α
      · subst heq; simp [W', World.addBor, World.setLif] at h'
      · simp [W', World.addBor, World.setLif, heq] at h'; exact ⟨H', h'⟩
    · rintro ⟨H', h'⟩
      by_cases heq : β = α
      · subst heq; rw [hl] at h'; cases h'
      · exact ⟨H', by simp [W', World.addBor, World.setLif, heq, h']⟩
  have haux : ∀ anc So Sv P vm vh T,
      BorrowAssoc M W none anc So Sv P vm vh T →
      (∀ q, P q → q.root ≠ δ) →
      BorrowAssoc M W' (some W.nextBirth) (anc ++ [δ]) So Sv P vm vh T := by
    intro anc So Sv P vm vh T hb
    induction hb with
    | unit anc => intro _; exact .unit (anc ++ [δ])
    | nat anc n => intro _; exact .nat (anc ++ [δ]) n
    | bool anc b => intro _; exact .bool (anc ++ [δ]) b
    | pair hdo hdv hdp _ _ ih1 ih2 =>
      intro hnd
      exact .pair hdo hdv hdp
        (ih1 (fun q hq => hnd q (Or.inl hq)))
        (ih2 (fun q hq => hnd q (Or.inr hq)))
    | ref hc hcov =>
      intro _
      refine .ref hc ?_
      intro δ' e' hbor' hnr _ ℓ hℓ hreach'
      by_cases heq : δ' = δ
      · subst heq; exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
      · simp [W', World.addBor, heq] at hbor'
        have hreachM := hreach'.mono_world (fun β hβ => (hlive_iff β).mp hβ)
        exact List.mem_append.mpr (Or.inl (hcov δ' e' hbor' hnr trivial ℓ hℓ hreachM))
    | @mutLive anc ps L SoIn SvIn PIn wm wh T hlM hst hna hpd hpc _ hbin ih =>
      intro hnd
      have hl' : W'.allLive L := fun β hβ => (hlive_iff β).mpr (hlM β hβ)
      have hst' : MutStackValid M W' ps L wm := by
        refine ⟨hst.1, hst.2.1, fun i hi1 hi2 => ?_⟩
        obtain ⟨hrot, entry, hbor, hlif, hnr, hpath⟩ := hst.2.2 i hi1 hi2
        have hne : (ps[i]'hi1).root ≠ δ := hnd _ (Or.inl ⟨ps[i]'hi1, List.getElem_mem hi1, .refl _⟩)
        exact ⟨hrot, entry, by simp [W', World.addBor, World.setLif, hne, hbor], hlif, hnr,
          hpath.world_pres (fun β hβ => (hlive_iff β).mpr hβ)⟩
      have hna' : ∀ p ∈ ps, p.root ∉ anc ++ [δ] := by
        intro p hp hmem
        rcases List.mem_append.mp hmem with ha | hδm
        · exact hna p hp ha
        · simp only [List.mem_singleton] at hδm
          exact hnd p (Or.inl ⟨p, hp, .refl _⟩) hδm
      have hpc' : PathCoveredK W' (some W.nextBirth) (ps.map BorPath.root ++ (anc ++ [δ])) ps := by
        intro δ' e' hbor' hnr _ p hp q hq hni
        by_cases heq : δ' = δ
        · subst heq
          exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))))
        · simp [W', World.addBor, heq] at hbor'
          have hqM := hq.mono_world (fun β hβ => (hlive_iff β).mp hβ)
          have hmem := hpc δ' e' hbor' hnr trivial p hp q hqM hni
          rcases List.mem_append.mp hmem with h1 | h2
          · exact List.mem_append.mpr (Or.inl h1)
          · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl h2)))
      have hbirM' : ∀ b, some W.nextBirth = some b →
          ∀ p ∈ ps, ∀ e, W'.bors p.root = some e → e.birth ≤ b := by
        intro b hbEq p hp e he'
        injection hbEq with hbEq; subst hbEq
        have hne : p.root ≠ δ := hnd p (Or.inl ⟨p, hp, .refl _⟩)
        simp [W', World.addBor, hne] at he'
        exact Nat.le_of_lt (hwf.1 p.root e he').2.1
      have hrec := ih (fun q hq => hnd q (Or.inr hq))
      rw [List.append_assoc] at hrec
      exact .mutLive hl' hst' hna' hpd hpc' hbirM' hrec
    | mutDead hd hbt hsk =>
      intro _
      obtain ⟨β, hβ, hdβ⟩ := hd
      exact .mutDead ⟨β, hβ, (hdead_iff β).mpr hdβ⟩ hbt hsk
  exact haux [] So Sv P vm vh T h (fun q hq heq => h.paths_in_bors q hq (heq ▸ hnone))

/-- Drop the birth bound and remove `δ` from `anc` upon `reclaimVal` (when `entry.lif` is dead). -/
theorem BorrowAssoc.reclaim_drop {M W So Sv P vm vh T δ entry}
    (hwf : World.WellFormed M W)
    (hbor : W.bors δ = some entry)
    (hnr : entry.reclaimed = false)
    (hdead : W.isDead entry.lif)
    (h : BorrowAssoc M W (some entry.birth) [δ] So Sv P vm vh T)
    (hSv : ∀ k, Sv k → ReachLocW M W entry.origMut k)
    (hP : ∀ q, P q → ReachPathW W entry.origHist q) :
    BorrowAssoc M (W.setBor δ { entry with reclaimed := true }) none [] So Sv P vm vh T := by
  let W' := W.setBor δ { entry with reclaimed := true }
  have hkill_live : ∀ β, (W.killLif entry.lif).isLive β ↔ W.isLive β := by
    intro β; constructor
    · rintro ⟨H', k', h'⟩
      by_cases heq : β = entry.lif
      · subst heq; simp [World.killLif, World.setLif] at h'
      · simp [World.killLif, World.setLif, heq] at h'; exact ⟨H', k', h'⟩
    · rintro ⟨H', k', h'⟩
      by_cases heq : β = entry.lif
      · subst heq; obtain ⟨Hd, hdd⟩ := hdead; rw [hdd] at h'; cases h'
      · exact ⟨H', k', by simp [World.killLif, World.setLif, heq, h']⟩
  have haux : ∀ anc So Sv P vm vh T,
      BorrowAssoc M W (some entry.birth) anc So Sv P vm vh T →
      ∀ anc' : List BorId, (∀ x ∈ anc, x = δ ∨ x ∈ anc') → (∀ x ∈ anc', x ∈ anc) →
      (∀ k, Sv k → ReachLocW M W entry.origMut k) →
      (∀ q, P q → ReachPathW W entry.origHist q) →
      (∀ q, P q → q.root ≠ δ) →
      BorrowAssoc M W' none anc' So Sv P vm vh T := by
    intro anc So Sv P vm vh T hb
    induction hb with
    | unit _ => intro anc' _ _ _ _ _; exact .unit anc'
    | nat _ n => intro anc' _ _ _ _ _; exact .nat anc' n
    | bool _ b => intro anc' _ _ _ _ _; exact .bool anc' b
    | pair hdo hdv hdp _ _ ih1 ih2 =>
      intro anc' h1 h2 hSv' hP' hnd
      exact .pair hdo hdv hdp
        (ih1 anc' h1 h2 (fun k hk => hSv' k (Or.inl hk))
          (fun q hq => hP' q (Or.inl hq)) (fun q hq => hnd q (Or.inl hq)))
        (ih2 anc' h1 h2 (fun k hk => hSv' k (Or.inr hk))
          (fun q hq => hP' q (Or.inr hq)) (fun q hq => hnd q (Or.inr hq)))
    | ref hc hcov =>
      intro anc' h1 _ hSv' _ _
      refine .ref hc ?_
      intro δ' e' hbor' hnr' _ ℓ hℓ hreach'
      have hne : δ' ≠ δ := by
        intro heq; subst heq
        simp [W', World.setBor] at hbor'; subst hbor'; simp at hnr'
      simp [W', World.setBor, hne] at hbor'
      by_cases hle : e'.birth ≤ entry.birth
      · have hreachM : ReachLocW M W e'.origMut ℓ := hreach'.mono_world (fun _ h => h)
        rcases h1 δ' (hcov δ' e' hbor' hnr' hle ℓ hℓ hreachM) with rfl | hin
        · exact absurd rfl hne
        · exact hin
      · have hlt : entry.birth < e'.birth := Nat.lt_of_not_le hle
        have hr1 : ReachLocW M (W.killLif entry.lif) entry.origMut ℓ :=
          (hSv' ℓ hℓ).mono_world (fun β hβ => (hkill_live β).mpr hβ)
        have hr2 : ReachLocW M (W.killLif entry.lif) e'.origMut ℓ :=
          hreach'.mono_world (fun β hβ => (hkill_live β).mpr hβ)
        exact False.elim ((hwf.2 δ entry δ' e' hbor hbor' hnr hnr' hlt).1 ℓ hr1 hr2)
    | @mutLive anc ps L SoIn SvIn PIn wm wh T hl hst hna hpd hpc _ hbin ih =>
      intro anc' h1 h2 hSv' hP' hnd
      have hst' : MutStackValid M W' ps L wm := by
        refine ⟨hst.1, hst.2.1, fun i hi1 hi2 => ?_⟩
        obtain ⟨hrot, e, hbe, hlif, hnre, hpath⟩ := hst.2.2 i hi1 hi2
        have hne : (ps[i]'hi1).root ≠ δ := hnd _ (Or.inl ⟨ps[i]'hi1, List.getElem_mem hi1, .refl _⟩)
        exact ⟨hrot, e, by simp [W', World.setBor, hne, hbe], hlif, hnre, hpath.world_pres (fun _ h => h)⟩
      have hna' : ∀ p ∈ ps, p.root ∉ anc' := fun p hp hmem => hna p hp (h2 _ hmem)
      have hpc' : PathCoveredK W' none (ps.map BorPath.root ++ anc') ps := by
        intro δ' e' hbor' hnr' _ p hp q hq hni
        have hne : δ' ≠ δ := by
          intro heq; subst heq
          simp [W', World.setBor] at hbor'; subst hbor'; simp at hnr'
        simp [W', World.setBor, hne] at hbor'
        by_cases hle : e'.birth ≤ entry.birth
        · have hqM : ReachPathW W e'.origHist q := hq.mono_world (fun _ h => h)
          rcases List.mem_append.mp (hpc δ' e' hbor' hnr' hle p hp q hqM hni) with hps | ha
          · exact List.mem_append.mpr (Or.inl hps)
          · rcases h1 δ' ha with rfl | ha'
            · exact absurd rfl hne
            · exact List.mem_append.mpr (Or.inr ha')
        · have hlt : entry.birth < e'.birth := Nat.lt_of_not_le hle
          have hr1 : ReachPathW (W.killLif entry.lif) entry.origHist p :=
            (hP' p (Or.inl ⟨p, hp, .refl _⟩)).mono_world (fun β hβ => (hkill_live β).mpr hβ)
          have hr2 : ReachPathW (W.killLif entry.lif) e'.origHist q :=
            hq.mono_world (fun β hβ => (hkill_live β).mpr hβ)
          exact False.elim (hni ((hwf.2 δ entry δ' e' hbor hbor' hnr hnr' hlt).2 p q hr1 hr2))
      have h1' : ∀ x ∈ ps.map BorPath.root ++ anc, x = δ ∨ x ∈ ps.map BorPath.root ++ anc' := by
        intro x hx
        rcases List.mem_append.mp hx with hps | ha
        · exact Or.inr (List.mem_append.mpr (Or.inl hps))
        · exact (h1 x ha).imp_right (fun ha' => List.mem_append.mpr (Or.inr ha'))
      have h2' : ∀ x ∈ ps.map BorPath.root ++ anc', x ∈ ps.map BorPath.root ++ anc := by
        intro x hx
        rcases List.mem_append.mp hx with hps | ha'
        · exact List.mem_append.mpr (Or.inl hps)
        · exact List.mem_append.mpr (Or.inr (h2 x ha'))
      exact .mutLive hl hst' hna' hpd hpc' (fun _ hc => by cases hc)
        (ih (ps.map BorPath.root ++ anc') h1' h2' hSv'
          (fun q hq => hP' q (Or.inr hq)) (fun q hq => hnd q (Or.inr hq)))
    | mutDead hd hbt hsk => intro anc' _ _ _ _ _; exact .mutDead hd hbt hsk
  exact haux [δ] So Sv P vm vh T h []
    (fun x hx => Or.inl (List.mem_singleton.mp hx)) (fun _ hx => by cases hx)
    hSv hP (fun q hq heq => h.paths_not_in_anc q hq (heq ▸ List.mem_singleton.mpr rfl))

theorem ReadAssoc.toSkel {M W anc Sv vm vh T} (h : ReadAssoc M W anc Sv vm vh T) :
    SkelAssoc vm vh T := by
  induction h with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2
  | ref hc _ => exact hc.toSkel
  | mutSkel hsk => exact .mutL hsk

theorem ReadAssoc.baseTy_eq {M W anc Sv vm vh T} (hb : BaseTy T)
    (h : ReadAssoc M W anc Sv vm vh T) : vm = vh := by
  cases hb <;> cases h <;> rfl

theorem ReadAssoc.in_dom {M W anc Sv vm vh T} (h : ReadAssoc M W anc Sv vm vh T) :
    ∀ k, Sv k → M k ≠ none := by
  induction h with
  | unit | nat _ | bool _ | mutSkel _ => intro _ hk; exact False.elim hk
  | pair _ _ ih1 ih2 => intro k hk; exact hk.elim (ih1 k) (ih2 k)
  | ref hc _ => intro k hk; obtain ⟨w, hw⟩ := hc.in_dom k hk; simp [hw]

theorem ReadAssoc.lenderCovered {M W anc Sv vm vh T} (h : ReadAssoc M W anc Sv vm vh T) :
    LenderCovered M W anc Sv := by
  induction h with
  | unit | nat _ | bool _ | mutSkel _ => intro _ _ _ _ _ hk _; exact False.elim hk
  | pair _ _ ih1 ih2 =>
    intro δ e hb hr k hk hreach
    exact hk.elim (fun h1 => ih1 δ e hb hr k h1 hreach) (fun h2 => ih2 δ e hb hr k h2 hreach)
  | ref _ hcov => exact hcov

theorem BorrowAssoc.toReadAssoc {M W anc So Sv P vm vh T}
    (h : BorrowAssoc M W none anc So Sv P vm vh T) :
    ∃ Sv', LocSub Sv' Sv ∧ ReadAssoc M W anc Sv' vm vh T := by
  induction h with
  | unit _ => exact ⟨LocEmpty, fun _ h => h, .unit⟩
  | nat _ n => exact ⟨LocEmpty, fun _ h => h, .nat n⟩
  | bool _ b => exact ⟨LocEmpty, fun _ h => h, .bool b⟩
  | pair _ _ _ _ _ ih1 ih2 =>
    obtain ⟨s1, hs1, r1⟩ := ih1
    obtain ⟨s2, hs2, r2⟩ := ih2
    exact ⟨LocUnion s1 s2, fun k hk => hk.elim (fun a => Or.inl (hs1 k a)) (fun b => Or.inr (hs2 k b)),
      .pair r1 r2⟩
  | ref hc hcov =>
    exact ⟨_, fun _ h => h, .ref hc hcov.toPlain⟩
  | mutLive _ _ _ _ _ _ hbin _ =>
    exact ⟨LocEmpty, fun _ h => False.elim h, .mutSkel hbin.toSkel⟩
  | mutDead _ _ hsk =>
    exact ⟨LocEmpty, fun _ h => False.elim h, .mutSkel hsk⟩

theorem ReadAssoc.frame_heap_agree {M M' W anc Sv vm vh T} (h : ReadAssoc M W anc Sv vm vh T)
    (hSv : ∀ k, Sv k → M' k = M k)
    (hBors : ∀ δ entry, W.bors δ = some entry → entry.reclaimed = false →
      ∀ k, ReachLocW M W entry.origMut k → M' k = M k) :
    ReadAssoc M' W anc Sv vm vh T := by
  induction h with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair _ _ ih1 ih2 =>
    exact .pair (ih1 (fun k hk => hSv k (Or.inl hk))) (ih2 (fun k hk => hSv k (Or.inr hk)))
  | ref hc hcov =>
    refine .ref (hc.frame_agree hSv) ?_
    intro δ entry hbor hnr k hk hreach'
    exact hcov δ entry hbor hnr k hk ((ReachLocW.frame_agree_iff (hBors δ entry hbor hnr) k).mp hreach')
  | mutSkel hsk => exact .mutSkel hsk

theorem ReadAssoc.world_pres {M W W' anc Sv vm vh T} (h : ReadAssoc M W anc Sv vm vh T)
    (hwf : World.WellFormed M W)
    (hlive : ∀ α, W.isLive α → W'.isLive α)
    (hdead : ∀ α, W.isDead α → W'.isDead α)
    (hborNewLoc : ∀ δ entry, W'.bors δ = some entry → entry.reclaimed = false →
      W.bors δ ≠ some entry → ∀ k, Sv k → ¬ReachLocW M W' entry.origMut k) :
    ReadAssoc M W' anc Sv vm vh T := by
  induction h with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair _ _ ih1 ih2 =>
    exact .pair (ih1 (fun δ e hb hr hne k hk => hborNewLoc δ e hb hr hne k (Or.inl hk)))
                (ih2 (fun δ e hb hr hne k hk => hborNewLoc δ e hb hr hne k (Or.inr hk)))
  | ref hc hcov =>
    refine .ref hc ?_
    intro δ entry hbor' hnr k hk hreach'
    by_cases hwas : W.bors δ = some entry
    · have hdec : MutDecided M W entry.origMut := ((hwf.1 δ entry hwas).2.2.2.2 hnr).2.2.1
      exact hcov δ entry hwas hnr k hk ((ReachLocW.world_iff_of_decided hdec hlive hdead k).mp hreach')
    · exact False.elim (hborNewLoc δ entry hbor' hnr hwas k hk hreach')
  | mutSkel hsk => exact .mutSkel hsk

theorem ReadAssoc.endLif {M W anc Sv vm vh T α H} (h : ReadAssoc M W anc Sv vm vh T) :
    ReadAssoc M (W.setLif α (.dead H)) anc Sv vm vh T := by
  have hliveRev : ∀ β, (W.setLif α (.dead H)).isLive β → W.isLive β := by
    intro β ⟨H', k', h'⟩
    by_cases heq : β = α
    · subst heq; simp [World.setLif] at h'
    · simp [World.setLif, heq] at h'; exact ⟨H', k', h'⟩
  induction h with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2
  | ref hc hcov =>
    refine .ref hc ?_
    intro δ entry hbor hnr k hk hreach'
    exact hcov δ entry hbor hnr k hk (hreach'.mono_world hliveRev)
  | mutSkel hsk => exact .mutSkel hsk

theorem ReadAssoc.frame_update_other {M W anc Sv vm vh T ℓ S_new vmNew vhNew U}
    (h : ReadAssoc M W anc Sv vm vh T)
    (hnotSv : ¬Sv ℓ)
    (hnotNewℓ : ¬S_new ℓ)
    (hdisjNew : LocDisj S_new Sv)
    (hNew : CellAssoc M S_new vmNew vhNew U) :
    ReadAssoc (M.update ℓ vmNew) W anc Sv vm vh T := by
  induction h with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair _ _ ih1 ih2 =>
    exact .pair (ih1 (fun h => hnotSv (Or.inl h)) (LocDisj.mono (fun _ h => h) (fun _ h => Or.inl h) hdisjNew))
                (ih2 (fun h => hnotSv (Or.inr h)) (LocDisj.mono (fun _ h => h) (fun _ h => Or.inr h) hdisjNew))
  | ref hc hcov =>
    refine .ref (hc.frame_update hnotSv vmNew) ?_
    intro δ entry hbor hnr k hk hreach'
    rcases hreach'.update_cases with hreachM | ⟨_, hreachNew⟩
    · exact hcov δ entry hbor hnr k hk hreachM
    · have hNew' := hNew.frame_update hnotNewℓ vmNew
      exact False.elim (hdisjNew k ⟨(hNew'.reachLocW_iff W k).mpr hreachNew, hk⟩)
  | mutSkel hsk => exact .mutSkel hsk

theorem ShareAssoc.in_dom {M W Sv vm vh T} (h : ShareAssoc M W Sv vm vh T) :
    ∀ k, Sv k → M k ≠ none := by
  cases h with
  | shareLive _ _ hr => exact hr.in_dom
  | shareDead _ _ => intro _ hk; exact False.elim hk

theorem ShareAssoc.frame_heap_agree {M M' W Sv vm vh T} (h : ShareAssoc M W Sv vm vh T)
    (hSv : ∀ k, Sv k → M' k = M k)
    (hBors : ∀ δ entry, W.bors δ = some entry → entry.reclaimed = false →
      ∀ k, ReachLocW M W entry.origMut k → M' k = M k) :
    ShareAssoc M' W Sv vm vh T := by
  cases h with
  | shareLive hl hanc hr => exact .shareLive hl hanc (hr.frame_heap_agree hSv hBors)
  | shareDead hd hsk => exact .shareDead hd hsk

theorem ShareAssoc.world_pres {M W W' Sv vm vh T} (h : ShareAssoc M W Sv vm vh T)
    (hwf : World.WellFormed M W)
    (hlive : ∀ α, W.isLive α → W'.isLive α)
    (hdead : ∀ α, W.isDead α → W'.isDead α)
    (hborNewLoc : ∀ δ entry, W'.bors δ = some entry → entry.reclaimed = false →
      W.bors δ ≠ some entry → ∀ k, Sv k → ¬ReachLocW M W' entry.origMut k) :
    ShareAssoc M W' Sv vm vh T := by
  cases h with
  | shareLive hl hanc hr =>
    exact .shareLive (fun α hα => hlive α (hl α hα)) hanc
      (hr.world_pres hwf hlive hdead hborNewLoc)
  | shareDead hd hsk =>
    obtain ⟨α, hm, hda⟩ := hd
    exact .shareDead ⟨α, hm, hdead α hda⟩ hsk

theorem ShareAssoc.endLif {M W Sv vm vh T α H} (h : ShareAssoc M W Sv vm vh T) :
    ∃ Sv', LocSub Sv' Sv ∧ ShareAssoc M (W.setLif α (.dead H)) Sv' vm vh T := by
  cases h with
  | @shareLive L _ _ _ _ anc hl hanc hr =>
    by_cases hmem : α ∈ L
    · exact ⟨LocEmpty, fun _ h => False.elim h,
        .shareDead ⟨α, hmem, H, by simp [World.setLif]⟩ hr.toSkel⟩
    · have hl' : (W.setLif α (.dead H)).allLive L := by
        intro β hβ
        have hne : β ≠ α := fun heq => hmem (heq ▸ hβ)
        obtain ⟨H', k', h'⟩ := hl β hβ
        exact ⟨H', k', by simp [World.setLif, hne, h']⟩
      exact ⟨_, fun _ h => h, .shareLive hl' hanc (hr.endLif (α := α) (H := H))⟩
  | shareDead hd hsk =>
    obtain ⟨β, hβ, H', hd'⟩ := hd
    by_cases heq : β = α
    · subst heq
      exact ⟨LocEmpty, fun _ h => h, .shareDead ⟨β, hβ, H, by simp [World.setLif]⟩ hsk⟩
    · exact ⟨LocEmpty, fun _ h => h, .shareDead ⟨β, hβ, H', by simp [World.setLif, heq, hd']⟩ hsk⟩

theorem ShareAssoc.frame_update_other {M W Sv vm vh T ℓ S_new vmNew vhNew U}
    (h : ShareAssoc M W Sv vm vh T)
    (hnotSv : ¬Sv ℓ)
    (hnotNewℓ : ¬S_new ℓ)
    (hdisjNew : LocDisj S_new Sv)
    (hNew : CellAssoc M S_new vmNew vhNew U) :
    ShareAssoc (M.update ℓ vmNew) W Sv vm vh T := by
  cases h with
  | shareLive hl hanc hr => exact .shareLive hl hanc (hr.frame_update_other hnotSv hnotNewℓ hdisjNew hNew)
  | shareDead hd hsk => exact .shareDead hd hsk

/-! #### Part 8.3b: `World.WellFormed` Preservation, `FrameMorph`, and All 7 Frame Lemmas -/

theorem World.killLif_live_rev {W : World} {α β : Lif}
    (h : (W.killLif α).isLive β) : W.isLive β := by
  obtain ⟨H', k', hl⟩ := h
  by_cases heq : β = α
  · subst heq; simp [World.killLif, World.setLif] at hl
  · simp [World.killLif, World.setLif, heq] at hl; exact ⟨H', k', hl⟩

/-- Well-formedness preservation for any heap update agreeing on all unreclaimed borrows
(covers both `alloc` and `free`). -/
theorem World.wellFormed_heap_agree {M M' W} (hwf : World.WellFormed M W)
    (hagree : ∀ δ e, W.bors δ = some e → e.reclaimed = false →
      ∀ k, ReachLocW M W e.origMut k → M' k = M k) :
    World.WellFormed M' W := by
  refine ⟨?_, ?_⟩
  · intro δ e hbor
    obtain ⟨hlif, hbir, hnu, hlt, hnr⟩ := hwf.1 δ e hbor
    refine ⟨hlif, hbir, hnu, hlt, fun hr => ?_⟩
    obtain ⟨hdom, hna, hdec, hdecH, hpaths⟩ := hnr hr
    have hag := hagree δ e hbor hr
    refine ⟨?_, hna.frame_agree hag, hdec.frame_agree hag, hdecH, hpaths⟩
    intro k hk
    have hkM := (ReachLocW.frame_agree_iff hag k).mp hk
    rw [hag k hkM]; exact hdom k hkM
  · intro δ1 e1 δ2 e2 hb1 hb2 hr1 hr2 hlt
    obtain ⟨hloc, hpath⟩ := hwf.2 δ1 e1 δ2 e2 hb1 hb2 hr1 hr2 hlt
    refine ⟨fun k hk1 hk2 => ?_, hpath⟩
    have hag1 : ∀ x, ReachLocW M (W.killLif e1.lif) e1.origMut x → M' x = M x :=
      fun x hx => hagree δ1 e1 hb1 hr1 x (hx.mono_world (fun _ => World.killLif_live_rev))
    have hag2 : ∀ x, ReachLocW M (W.killLif e1.lif) e2.origMut x → M' x = M x :=
      fun x hx => hagree δ2 e2 hb2 hr2 x (hx.mono_world (fun _ => World.killLif_live_rev))
    exact hloc k ((ReachLocW.frame_agree_iff hag1 k).mp hk1) ((ReachLocW.frame_agree_iff hag2 k).mp hk2)

theorem World.wellFormed_alloc {M W ℓ vm} (hwf : World.WellFormed M W) (hfresh : M ℓ = none) :
    World.WellFormed (M.update ℓ vm) W :=
  World.wellFormed_heap_agree hwf fun δ e hb hr k hk => by
    have hne : k ≠ ℓ := by
      intro heq; subst heq
      exact ((hwf.1 δ e hb).2.2.2.2 hr).1 k hk hfresh
    simp [Heap.update, hne]

theorem World.wellFormed_free {M W ℓ} (hwf : World.WellFormed M W)
    (hcov : LenderCovered M W [] (LocSingle ℓ)) :
    World.WellFormed (M.erase ℓ) W :=
  World.wellFormed_heap_agree hwf fun δ e hb hr k hk => by
    have hne : k ≠ ℓ := by
      intro heq; subst heq
      cases hcov δ e hb hr k rfl hk
    simp [Heap.erase, hne]

theorem World.wellFormed_newLif {M W α} (hwf : World.WellFormed M W) (hu : W.lifs α = .unused) :
    World.WellFormed M (W.setLif α (.live [] 0)) := by
  let W' := W.setLif α (.live [] 0)
  have hlive : ∀ β, W.isLive β → W'.isLive β := by
    intro β ⟨H, k, h⟩
    have hne : β ≠ α := fun heq => by subst heq; rw [hu] at h; cases h
    exact ⟨H, k, by simp [W', World.setLif, hne, h]⟩
  have hdead : ∀ β, W.isDead β → W'.isDead β := by
    intro β ⟨H, h⟩
    have hne : β ≠ α := fun heq => by subst heq; rw [hu] at h; cases h
    exact ⟨H, by simp [W', World.setLif, hne, h]⟩
  refine ⟨?_, ?_⟩
  · intro δ e hbor
    obtain ⟨hlif, hbir, hnu, hlt, hnr⟩ := hwf.1 δ e hbor
    have hne : δ.lif ≠ α := fun heq => hnu (heq ▸ hu)
    refine ⟨hlif, hbir, by simp [World.setLif, hne, hnu],
      fun H k h => hlt H k (by simpa [World.setLif, hne] using h), fun hr => ?_⟩
    obtain ⟨hdom, hna, hdec, hdecH, hpaths⟩ := hnr hr
    refine ⟨fun k hk => hdom k ((ReachLocW.world_iff_of_decided hdec hlive hdead k).mp hk),
      hna.world_pres hdec hlive hdead, hdec.world_pres hlive hdead,
      hdecH.world_pres hlive hdead,
      fun q hq => hpaths q ((ReachPathW.world_iff_of_decided hdecH hlive hdead q).mp hq)⟩
  · intro δ1 e1 δ2 e2 hb1 hb2 hr1 hr2 hlt
    obtain ⟨hloc, hpath⟩ := hwf.2 δ1 e1 δ2 e2 hb1 hb2 hr1 hr2 hlt
    have hliveK : ∀ β, (W.killLif e1.lif).isLive β → (W'.killLif e1.lif).isLive β := by
      intro β ⟨H, k, h⟩
      by_cases hb1' : β = e1.lif
      · subst hb1'; simp [World.killLif, World.setLif] at h
      · simp [World.killLif, World.setLif, hb1'] at h
        have hba : β ≠ α := fun heq => by subst heq; rw [hu] at h; cases h
        exact ⟨H, k, by simp [W', World.killLif, World.setLif, hb1', hba, h]⟩
    have hdeadK : ∀ β, (W.killLif e1.lif).isDead β → (W'.killLif e1.lif).isDead β := by
      intro β ⟨H, h⟩
      by_cases hb1' : β = e1.lif
      · subst hb1'; exact ⟨W'.histOf e1.lif, by simp [World.killLif, World.setLif]⟩
      · simp [World.killLif, World.setLif, hb1'] at h
        have hba : β ≠ α := fun heq => by subst heq; rw [hu] at h; cases h
        exact ⟨H, by simp [W', World.killLif, World.setLif, hb1', hba, h]⟩
    have hdec1 : MutDecided M (W.killLif e1.lif) e1.origMut :=
      ((hwf.1 δ1 e1 hb1).2.2.2.2 hr1).2.2.1.endLif
    have hdec2 : MutDecided M (W.killLif e1.lif) e2.origMut :=
      ((hwf.1 δ2 e2 hb2).2.2.2.2 hr2).2.2.1.endLif
    have hdecH1 : MutDecidedH (W.killLif e1.lif) e1.origHist :=
      ((hwf.1 δ1 e1 hb1).2.2.2.2 hr1).2.2.2.1.endLif
    have hdecH2 : MutDecidedH (W.killLif e1.lif) e2.origHist :=
      ((hwf.1 δ2 e2 hb2).2.2.2.2 hr2).2.2.2.1.endLif
    refine ⟨fun k hk1 hk2 => hloc k
        ((ReachLocW.world_iff_of_decided hdec1 hliveK hdeadK k).mp hk1)
        ((ReachLocW.world_iff_of_decided hdec2 hliveK hdeadK k).mp hk2),
      fun q q' hq1 hq2 => hpath q q'
        ((ReachPathW.world_iff_of_decided hdecH1 hliveK hdeadK q).mp hq1)
        ((ReachPathW.world_iff_of_decided hdecH2 hliveK hdeadK q').mp hq2)⟩

theorem World.wellFormed_endLif {M W α H} (hwf : World.WellFormed M W) :
    World.WellFormed M (W.setLif α (.dead H)) := by
  let W' := W.setLif α (.dead H)
  have hliveRev : ∀ β, W'.isLive β → W.isLive β := by
    intro β ⟨H', k', h⟩
    by_cases heq : β = α
    · subst heq; simp [W', World.setLif] at h
    · simp [W', World.setLif, heq] at h; exact ⟨H', k', h⟩
  refine ⟨?_, ?_⟩
  · intro δ e hbor
    obtain ⟨hlif, hbir, hnu, hlt, hnr⟩ := hwf.1 δ e hbor
    refine ⟨hlif, hbir, ?_, ?_, fun hr => ?_⟩
    · by_cases heq : δ.lif = α
      · subst heq; simp [World.setLif]
      · simp [World.setLif, heq, hnu]
    · intro H' k' hl'
      by_cases heq : δ.lif = α
      · subst heq; simp [World.setLif] at hl'
      · simp [World.setLif, heq] at hl'; exact hlt H' k' hl'
    · obtain ⟨hdom, hna, hdec, hdecH, hpaths⟩ := hnr hr
      refine ⟨fun k hk => hdom k (hk.mono_world hliveRev),
        fun p q1 q2 ℓ h1 h2 => hna p q1 q2 ℓ (h1.mono_world hliveRev) (h2.mono_world hliveRev),
        hdec.endLif, hdecH.endLif, fun q hq => hpaths q (hq.mono_world hliveRev)⟩
  · intro δ1 e1 δ2 e2 hb1 hb2 hr1 hr2 hlt
    obtain ⟨hloc, hpath⟩ := hwf.2 δ1 e1 δ2 e2 hb1 hb2 hr1 hr2 hlt
    have hliveKRev : ∀ β, (W'.killLif e1.lif).isLive β → (W.killLif e1.lif).isLive β := by
      intro β ⟨H', k', h⟩
      by_cases hb1' : β = e1.lif
      · subst hb1'; simp [World.killLif, World.setLif] at h
      · simp [W', World.killLif, World.setLif, hb1'] at h
        by_cases hba : β = α
        · subst hba; simp at h
        · simp [hba] at h; exact ⟨H', k', by simp [World.killLif, World.setLif, hb1', h]⟩
    exact ⟨fun k hk1 hk2 => hloc k (hk1.mono_world hliveKRev) (hk2.mono_world hliveKRev),
      fun q q' hq1 hq2 => hpath q q' (hq1.mono_world hliveKRev) (hq2.mono_world hliveKRev)⟩

theorem World.wellFormed_borrow {M W α H k So Sv P vm vh T}
    (hwf : World.WellFormed M W) (hl : W.lifs α = .live H k)
    (hb : BorrowAssoc M W none [] So Sv P vm vh T) :
    World.WellFormed M
      ((W.setLif α (.live H (k + 1))).addBor ⟨α, k⟩ ⟨α, vm, vh, T, false, W.nextBirth⟩) := by
  let δ0 : BorId := ⟨α, k⟩
  let e0 : BorEntry := ⟨α, vm, vh, T, false, W.nextBirth⟩
  let W' := (W.setLif α (.live H (k + 1))).addBor δ0 e0
  have hbor_eq : W'.bors δ0 = some e0 := by simp [W', World.addBor]
  have hbor_ne : ∀ d, d ≠ δ0 → W'.bors d = W.bors d := by
    intro d hd; simp [W', δ0, World.addBor, World.setLif, hd]
  have hlive_iff : ∀ β, W'.isLive β ↔ W.isLive β := by
    intro β; constructor
    · rintro ⟨H', k', h⟩
      by_cases heq : β = α
      · subst heq; exact ⟨H, k, hl⟩
      · simp [W', World.addBor, World.setLif, heq] at h; exact ⟨H', k', h⟩
    · rintro ⟨H', k', h⟩
      by_cases heq : β = α
      · subst heq; exact ⟨H, k + 1, by simp [W', World.addBor, World.setLif]⟩
      · exact ⟨H', k', by simp [W', World.addBor, World.setLif, heq, h]⟩
  have hdead_iff : ∀ β, W'.isDead β ↔ W.isDead β := by
    intro β; constructor
    · rintro ⟨H', h⟩
      by_cases heq : β = α
      · subst heq; simp [W', World.addBor, World.setLif] at h
      · simp [W', World.addBor, World.setLif, heq] at h; exact ⟨H', h⟩
    · rintro ⟨H', h⟩
      by_cases heq : β = α
      · subst heq; rw [hl] at h; cases h
      · exact ⟨H', by simp [W', World.addBor, World.setLif, heq, h]⟩
  have hkill_iff : ∀ γ β, (W'.killLif γ).isLive β ↔ (W.killLif γ).isLive β := by
    intro γ β; constructor
    · rintro ⟨H', k', h⟩
      by_cases heq : β = γ
      · subst heq; simp [World.killLif, World.setLif] at h
      · simp [World.killLif, World.setLif, heq] at h
        obtain ⟨H'', k'', h''⟩ := (hlive_iff β).mp ⟨H', k', h⟩
        exact ⟨H'', k'', by simp [World.killLif, World.setLif, heq, h'']⟩
    · rintro ⟨H', k', h⟩
      by_cases heq : β = γ
      · subst heq; simp [World.killLif, World.setLif] at h
      · simp [World.killLif, World.setLif, heq] at h
        obtain ⟨H'', k'', h''⟩ := (hlive_iff β).mpr ⟨H', k', h⟩
        exact ⟨H'', k'', by simp [World.killLif, World.setLif, heq, h'']⟩
  have hbor_ne_none : ∀ d, W.bors d ≠ none → W'.bors d ≠ none := by
    intro d hd; by_cases heq : d = δ0
    · subst heq; rw [hbor_eq]; simp
    · rw [hbor_ne d heq]; exact hd
  refine ⟨?_, ?_⟩
  · intro δ e hbor
    by_cases heq : δ = δ0
    · subst heq
      have hbor' : W'.bors δ0 = some e := hbor
      rw [hbor_eq] at hbor'; injection hbor' with hbor'; subst hbor'
      refine ⟨rfl, Nat.lt_succ_self _, by simp [δ0, World.addBor, World.setLif], ?_, fun _ => ?_⟩
      · intro H' k' hl'
        simp [δ0, World.addBor, World.setLif] at hl'
        obtain ⟨_, rfl⟩ := hl'; exact Nat.lt_succ_self _
      · refine ⟨fun loc hloc => hb.in_dom loc ((hb.reachLocW_iff loc).mpr
            (hloc.mono_world (fun β hβ => (hlive_iff β).mp hβ))),
          fun p q1 q2 loc h1 h2 => hb.noAlias p q1 q2 loc
            (h1.mono_world (fun β hβ => (hlive_iff β).mp hβ))
            (h2.mono_world (fun β hβ => (hlive_iff β).mp hβ)),
          hb.mutDecided.world_pres (fun β => (hlive_iff β).mpr) (fun β => (hdead_iff β).mpr),
          hb.mutDecidedH.world_pres (fun β => (hlive_iff β).mpr) (fun β => (hdead_iff β).mpr),
          fun q hq => hbor_ne_none _ (hb.paths_in_bors q ((hb.reachPathW_iff q).mpr
            (hq.mono_world (fun β hβ => (hlive_iff β).mp hβ))))⟩
    · have hbor' : W.bors δ = some e := (hbor_ne δ heq).symm.trans hbor
      obtain ⟨hlif, hbir, hnu, hlt, hnr⟩ := hwf.1 δ e hbor'
      refine ⟨hlif, Nat.lt_succ_of_lt hbir, ?_, ?_, fun hr => ?_⟩
      · by_cases hα : δ.lif = α
        · subst hα; simp [World.addBor, World.setLif]
        · simp [World.addBor, World.setLif, hα, hnu]
      · intro H' k' hl'
        by_cases hα : δ.lif = α
        · subst hα; simp [World.addBor, World.setLif] at hl'
          obtain ⟨_, rfl⟩ := hl'; exact Nat.lt_succ_of_lt (hlt H k hl)
        · simp [World.addBor, World.setLif, hα] at hl'; exact hlt H' k' hl'
      · obtain ⟨hdom, hna, hdec, hdecH, hpaths⟩ := hnr hr
        refine ⟨fun loc hloc => hdom loc (hloc.mono_world (fun β hβ => (hlive_iff β).mp hβ)),
          fun p q1 q2 loc h1 h2 => hna p q1 q2 loc
            (h1.mono_world (fun β hβ => (hlive_iff β).mp hβ))
            (h2.mono_world (fun β hβ => (hlive_iff β).mp hβ)),
          hdec.world_pres (fun β => (hlive_iff β).mpr) (fun β => (hdead_iff β).mpr),
          hdecH.world_pres (fun β => (hlive_iff β).mpr) (fun β => (hdead_iff β).mpr),
          fun q hq => hbor_ne_none _ (hpaths q (hq.mono_world (fun β hβ => (hlive_iff β).mp hβ)))⟩
  · intro δ1 e1 δ2 e2 hb1 hb2 hr1 hr2 hlt
    by_cases h1 : δ1 = δ0
    · subst h1
      have hb1' : W'.bors δ0 = some e1 := hb1
      rw [hbor_eq] at hb1'; injection hb1' with hb1'; subst hb1'
      by_cases h2 : δ2 = δ0
      · subst h2
        have hb2' : W'.bors δ0 = some e2 := hb2
        rw [hbor_eq] at hb2'; injection hb2' with hb2'; subst hb2'
        exact absurd hlt (Nat.lt_irrefl _)
      · have hb2' : W.bors δ2 = some e2 := (hbor_ne δ2 h2).symm.trans hb2
        have h2lt := (hwf.1 δ2 e2 hb2').2.1
        exact absurd hlt (Nat.not_lt.mpr (Nat.le_of_lt h2lt))
    · have hb1' : W.bors δ1 = some e1 := (hbor_ne δ1 h1).symm.trans hb1
      by_cases h2 : δ2 = δ0
      · subst h2
        have hb2' : W'.bors δ0 = some e2 := hb2
        rw [hbor_eq] at hb2'; injection hb2' with hb2'; subst hb2'
        obtain ⟨Sv', P', _, _, hbKill⟩ := hb.endLif (α := e1.lif) (H := W.histOf e1.lif)
        have hdead1 : (W.killLif e1.lif).lifs e1.lif = .dead (W.histOf e1.lif) := by
          simp [World.killLif, World.setLif]
        have hnotLive1 : ¬(W.killLif e1.lif).isLive e1.lif := by
          rintro ⟨H', k', h'⟩; rw [hdead1] at h'; cases h'
        have hlif1 : δ1.lif = e1.lif := (hwf.1 δ1 e1 hb1').1.symm
        refine ⟨fun loc hloc1 hloc2 => ?_, fun q q' hq1 hq2 => ?_⟩
        · have hl1 := hloc1.mono_world (fun β => (hkill_iff e1.lif β).mp)
          have hl2 := hloc2.mono_world (fun β => (hkill_iff e1.lif β).mp)
          have hsv := (hbKill.reachLocW_iff loc).mpr hl2
          rcases hbKill.lender_or_path_sv δ1 e1 hb1' hr1 trivial loc hsv hl1 with hm | ⟨p, hp, hrp, _⟩
          · cases hm
          · have hliveP := hbKill.paths_live p hp
            rw [hrp, hlif1] at hliveP
            exact hnotLive1 hliveP
        · by_contra hni
          have hq1' := hq1.mono_world (fun β => (hkill_iff e1.lif β).mp)
          have hq2' := hq2.mono_world (fun β => (hkill_iff e1.lif β).mp)
          have hp' := (hbKill.reachPathW_iff q').mpr hq2'
          rcases hbKill.lender_or_path_p δ1 e1 hb1' hr1 trivial q q' hq1' hp' hni with hm | hliveD
          · cases hm
          · rw [hlif1] at hliveD; exact hnotLive1 hliveD
      · have hb2' : W.bors δ2 = some e2 := (hbor_ne δ2 h2).symm.trans hb2
        obtain ⟨hloc, hpath⟩ := hwf.2 δ1 e1 δ2 e2 hb1' hb2' hr1 hr2 hlt
        exact ⟨fun loc hl1 hl2 => hloc loc (hl1.mono_world (fun β => (hkill_iff e1.lif β).mp))
            (hl2.mono_world (fun β => (hkill_iff e1.lif β).mp)),
          fun q q' hq1 hq2 => hpath q q' (hq1.mono_world (fun β => (hkill_iff e1.lif β).mp))
            (hq2.mono_world (fun β => (hkill_iff e1.lif β).mp))⟩

theorem World.wellFormed_reclaim {M W δ entry} (hwf : World.WellFormed M W)
    (hbor : W.bors δ = some entry) :
    World.WellFormed M (W.setBor δ { entry with reclaimed := true }) := by
  let W' := W.setBor δ { entry with reclaimed := true }
  have hbor_eq : W'.bors δ = some { entry with reclaimed := true } := by simp [W', World.setBor]
  have hbor_ne : ∀ d, d ≠ δ → W'.bors d = W.bors d := by
    intro d hd; simp [W', World.setBor, hd]
  have hbor_ne_none : ∀ d, W.bors d ≠ none → W'.bors d ≠ none := by
    intro d hd; by_cases heq : d = δ
    · subst heq; rw [hbor_eq]; simp
    · rw [hbor_ne d heq]; exact hd
  have hlive_eq : ∀ β, W'.isLive β ↔ W.isLive β := fun _ => Iff.rfl
  have hdead_eq : ∀ β, W'.isDead β ↔ W.isDead β := fun _ => Iff.rfl
  have hkill_eq : ∀ γ β, (W'.killLif γ).isLive β ↔ (W.killLif γ).isLive β := fun _ _ => Iff.rfl
  refine ⟨?_, ?_⟩
  · intro δ' e' hbor'
    by_cases heq : δ' = δ
    · subst δ'
      have h' : W'.bors δ = some e' := hbor'
      rw [hbor_eq] at h'; injection h' with h'; subst h'
      obtain ⟨hlif, hbir, hnu, hlt, _⟩ := hwf.1 δ entry hbor
      exact ⟨hlif, hbir, hnu, hlt, fun h => by simp at h⟩
    · have h' : W.bors δ' = some e' := (hbor_ne δ' heq).symm.trans hbor'
      obtain ⟨hlif, hbir, hnu, hlt, hnr⟩ := hwf.1 δ' e' h'
      refine ⟨hlif, hbir, hnu, hlt, fun hr => ?_⟩
      obtain ⟨hdom, hna, hdec, hdecH, hpaths⟩ := hnr hr
      exact ⟨fun k hk => hdom k (hk.mono_world (fun β => (hlive_eq β).mp)),
        hna.world_pres hdec (fun β => (hlive_eq β).mpr) (fun β => (hdead_eq β).mpr),
        hdec.world_pres (fun β => (hlive_eq β).mpr) (fun β => (hdead_eq β).mpr),
        hdecH.world_pres (fun β => (hlive_eq β).mpr) (fun β => (hdead_eq β).mpr),
        fun q hq => hbor_ne_none _ (hpaths q (hq.mono_world (fun β => (hlive_eq β).mp)))⟩
  · intro δ1 e1 δ2 e2 hb1 hb2 hr1 hr2 hlt
    have h1 : δ1 ≠ δ := by
      intro heq; subst δ1; have h' : W'.bors δ = some e1 := hb1
      rw [hbor_eq] at h'; injection h' with h'; subst h'; simp at hr1
    have h2 : δ2 ≠ δ := by
      intro heq; subst δ2; have h' : W'.bors δ = some e2 := hb2
      rw [hbor_eq] at h'; injection h' with h'; subst h'; simp at hr2
    have hb1' : W.bors δ1 = some e1 := (hbor_ne δ1 h1).symm.trans hb1
    have hb2' : W.bors δ2 = some e2 := (hbor_ne δ2 h2).symm.trans hb2
    obtain ⟨hloc, hpath⟩ := hwf.2 δ1 e1 δ2 e2 hb1' hb2' hr1 hr2 hlt
    exact ⟨fun k hk1 hk2 => hloc k (hk1.mono_world (fun β => (hkill_eq e1.lif β).mp))
        (hk2.mono_world (fun β => (hkill_eq e1.lif β).mp)),
      fun q q' hq1 hq2 => hpath q q' (hq1.mono_world (fun β => (hkill_eq e1.lif β).mp))
        (hq2.mono_world (fun β => (hkill_eq e1.lif β).mp))⟩

theorem World.wellFormed_update {M W L Δ ℓ S_new vmNew vhNew U}
    (hwf : World.WellFormed M W)
    (hNew : CellAssoc M S_new vmNew vhNew U)
    (hcovNew : LenderCovered M W [] S_new)
    (hnotNewℓ : ¬S_new ℓ) :
    World.WellFormed (M.update ℓ vmNew) (W.appendLifs L Δ) := by
  let M' := M.update ℓ vmNew
  let W' := W.appendLifs L Δ
  have hNew' : CellAssoc M' S_new vmNew vhNew U := hNew.frame_update hnotNewℓ vmNew
  have hdomNew : ∀ k, S_new k → M' k ≠ none := by
    intro k hk; obtain ⟨w, hw⟩ := hNew'.in_dom k hk; simp [hw]
  have hdomM : ∀ k, M k ≠ none → M' k ≠ none := by
    intro k hk; by_cases heq : k = ℓ
    · subst heq; simp [M', Heap.update]
    · simp [M', Heap.update, heq, hk]
  have hkill_iff : ∀ γ β, (W'.killLif γ).isLive β ↔ (W.killLif γ).isLive β := by
    intro γ β; constructor
    · rintro ⟨H', k', h⟩
      by_cases heq : β = γ
      · subst heq; simp [World.killLif, World.setLif] at h
      · simp [World.killLif, World.setLif, heq] at h
        obtain ⟨H'', k'', h''⟩ := (World.appendLifs_isLive_iff (L := L) (Δ := Δ)).mp ⟨H', k', h⟩
        exact ⟨H'', k'', by simp [World.killLif, World.setLif, heq, h'']⟩
    · rintro ⟨H', k', h⟩
      by_cases heq : β = γ
      · subst heq; simp [World.killLif, World.setLif] at h
      · simp [World.killLif, World.setLif, heq] at h
        obtain ⟨H'', k'', h''⟩ := (World.appendLifs_isLive_iff (L := L) (Δ := Δ)).mpr ⟨H', k', h⟩
        exact ⟨H'', k'', by simp [World.killLif, World.setLif, heq, W', h'']⟩
  refine ⟨?_, ?_⟩
  · intro δ e hbor
    obtain ⟨hlif, hbir, hnu, hlt, hnr⟩ := hwf.1 δ e hbor
    refine ⟨hlif, hbir, ?_, ?_, fun hr => ?_⟩
    · by_cases hm : δ.lif ∈ L
      · simp only [World.appendLifs, hm, ↓reduceIte]
        cases hst : W.lifs δ.lif with
        | unused => exact absurd hst hnu
        | live _ _ => simp
        | dead _ => simp
      · simp [World.appendLifs, hm, hnu]
    · intro H' k' hl'
      by_cases hm : δ.lif ∈ L
      · simp only [World.appendLifs, hm, ↓reduceIte] at hl'
        cases hst : W.lifs δ.lif <;> rw [hst] at hl' <;> cases hl'
        exact hlt _ k' hst
      · simp [World.appendLifs, hm] at hl'; exact hlt H' k' hl'
    · obtain ⟨hdom, hna, hdec, hdecH, hpaths⟩ := hnr hr
      have hdisj : ∀ k, S_new k → ¬ReachLocW M W e.origMut k := fun k hk hreach => by
        cases hcovNew δ e hbor hr k hk hreach
      have hnaM' : NoAlias M' W e.origMut := hna.update_pres hNew hnotNewℓ hdisj
      have hdecM' : MutDecided M' W e.origMut := hdec.update_pres (hNew'.mutDecided W)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro k hk
        have hkW := hk.mono_world (fun _ => World.appendLifs_isLive_iff.mp)
        rcases hkW.update_cases with hkM | ⟨_, hkNew⟩
        · exact hdomM k (hdom k hkM)
        · exact hdomNew k ((hNew'.reachLocW_iff W k).mpr hkNew)
      · intro p q1 q2 loc h1 h2
        exact hnaM' p q1 q2 loc
          (h1.mono_world (fun _ => World.appendLifs_isLive_iff.mp))
          (h2.mono_world (fun _ => World.appendLifs_isLive_iff.mp))
      · exact hdecM'.world_pres (fun _ => World.appendLifs_isLive_iff.mpr)
          (fun _ => World.appendLifs_isDead_iff.mpr)
      · exact hdecH.world_pres (fun _ => World.appendLifs_isLive_iff.mpr)
          (fun _ => World.appendLifs_isDead_iff.mpr)
      · intro q hq
        exact hpaths q (hq.mono_world (fun _ => World.appendLifs_isLive_iff.mp))
  · intro δ1 e1 δ2 e2 hb1 hb2 hr1 hr2 hlt
    obtain ⟨hloc, hpath⟩ := hwf.2 δ1 e1 δ2 e2 hb1 hb2 hr1 hr2 hlt
    refine ⟨fun loc hl1 hl2 => ?_, fun q q' hq1 hq2 =>
      hpath q q' (hq1.mono_world (fun β => (hkill_iff e1.lif β).mp))
        (hq2.mono_world (fun β => (hkill_iff e1.lif β).mp))⟩
    have hl1' := hl1.mono_world (fun β => (hkill_iff e1.lif β).mp)
    have hl2' := hl2.mono_world (fun β => (hkill_iff e1.lif β).mp)
    rcases hl1'.update_cases with h1M | ⟨h1ℓ, h1N⟩
    · rcases hl2'.update_cases with h2M | ⟨_, h2N⟩
      · exact hloc loc h1M h2M
      · have hsn : S_new loc := (hNew'.reachLocW_iff (W.killLif e1.lif) loc).mpr h2N
        cases hcovNew δ1 e1 hb1 hr1 loc hsn (h1M.mono_world (fun _ => World.killLif_live_rev))
    · rcases hl2'.update_cases with h2M | ⟨h2ℓ, _⟩
      · have hsn : S_new loc := (hNew'.reachLocW_iff (W.killLif e1.lif) loc).mpr h1N
        cases hcovNew δ2 e2 hb2 hr2 loc hsn (h2M.mono_world (fun _ => World.killLif_live_rev))
      · exact hloc ℓ h1ℓ h2ℓ

/-! #### Unified `Res.Sub`, `FrameMorph`, and Mutual `ExprAssoc.mapFrame` / `BOAssoc.mapFrame` -/

/-- Componentwise inclusion of resource footprints (`ownedLocs` included, not equal). -/
structure Res.Sub (R₁ R₂ : Res) : Prop where
  owned : LocSub R₁.ownedLocs R₂.ownedLocs
  direct : LocSub R₁.directLocs R₂.directLocs
  mutL : LocSub R₁.mutLocs R₂.mutLocs
  shareL : LocSub R₁.shareLocs R₂.shareLocs
  paths : PathSub R₁.mutPaths R₂.mutPaths
  hists : PathSub R₁.histPaths R₂.histPaths
  live : ∀ α, R₁.liveLifs α → R₂.liveLifs α
  future : ∀ α, R₁.futureLifs α → R₂.futureLifs α
  lends : ∀ δ, R₁.lendIds δ → R₂.lendIds δ
  ends : ∀ α, R₁.endLifs α → R₂.endLifs α

namespace Res.Sub

theorem refl (R : Res) : Res.Sub R R :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
   fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem trans {A B C : Res} (h1 : Res.Sub A B) (h2 : Res.Sub B C) : Res.Sub A C :=
  ⟨fun k h => h2.owned k (h1.owned k h), fun k h => h2.direct k (h1.direct k h),
   fun k h => h2.mutL k (h1.mutL k h), fun k h => h2.shareL k (h1.shareL k h),
   fun p h => h2.paths p (h1.paths p h), fun p h => h2.hists p (h1.hists p h),
   fun α h => h2.live α (h1.live α h), fun α h => h2.future α (h1.future α h),
   fun δ h => h2.lends δ (h1.lends δ h), fun α h => h2.ends α (h1.ends α h)⟩

theorem of_weak {A B : Res} (h : Res.Weak A B) : Res.Sub A B :=
  ⟨fun k hk => (h.owned k).mp hk, h.direct, h.mutL, h.shareL, h.paths,
   h.hists, h.live, h.future, h.lends, h.ends⟩

theorem union_left (A B : Res) : Res.Sub A (Res.union A B) :=
  ⟨fun _ => Or.inl, fun _ => Or.inl, fun _ => Or.inl, fun _ => Or.inl, fun _ => Or.inl,
   fun _ => Or.inl, fun _ => Or.inl, fun _ => Or.inl, fun _ => Or.inl, fun _ => Or.inl⟩

theorem union_right (A B : Res) : Res.Sub B (Res.union A B) :=
  ⟨fun _ => Or.inr, fun _ => Or.inr, fun _ => Or.inr, fun _ => Or.inr, fun _ => Or.inr,
   fun _ => Or.inr, fun _ => Or.inr, fun _ => Or.inr, fun _ => Or.inr, fun _ => Or.inr⟩

theorem addFuture (α : Lif) (R : Res) : Res.Sub R (Res.addFuture α R) :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
   fun _ h => h, fun _ h => h, fun _ => Or.inr, fun _ h => h, fun _ h => h⟩

theorem addLive (α : Lif) (R : Res) : Res.Sub R (Res.addLive α R) :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
   fun _ h => h, fun _ => Or.inr, fun _ h => h, fun _ h => h, fun _ h => h⟩

end Res.Sub

/-- Uniform frame morphism packaging what all 7 step transitions must preserve on a disjoint
sibling frame bounded by `R_top`. -/
structure FrameMorph (M M' : Heap) (W W' : World) (R_top : Res) where
  mapOwned : LocSet → LocSet
  mapOwned_empty : ∀ k, mapOwned LocEmpty k ↔ False
  mapOwned_union : ∀ S₁ S₂ k, mapOwned (LocUnion S₁ S₂) k ↔ LocUnion (mapOwned S₁) (mapOwned S₂) k
  mapOwned_eq : ∀ S₁ S₂, (∀ k, S₁ k ↔ S₂ k) → ∀ k, mapOwned S₁ k ↔ mapOwned S₂ k
  mapOwned_disj : ∀ S₁ S₂, LocSub S₁ R_top.ownedLocs → LocSub S₂ R_top.ownedLocs →
    LocDisj S₁ S₂ → LocDisj (mapOwned S₁) (mapOwned S₂)
  on_ref : ∀ S ℓ wh U, LocSub S R_top.ownedLocs → LocSub S R_top.directLocs →
    CellAssoc M S (.refLoc ℓ) (.refVal wh) (.ref U) → LenderCovered M W [] S →
    (∀ k, mapOwned S k ↔ S k) ∧
    CellAssoc M' S (.refLoc ℓ) (.refVal wh) (.ref U) ∧
    LenderCovered M' W' [] S
  on_live : ∀ α Htot k, R_top.liveLifs α → W.lifs α = .live Htot k → W'.lifs α = .live Htot k
  on_end : ∀ α Htot, R_top.endLifs α → W.lifs α = .dead Htot → W'.lifs α = .dead Htot
  on_withLif : ∀ α, R_top.futureLifs α → W.lifs α = .unused → W'.lifs α = .unused
  on_mut : ∀ Sv P ps L wm wh T, LocSub Sv R_top.mutLocs → PathSub P R_top.mutPaths →
    BorrowAssoc M W none [] LocEmpty Sv P (.mutVal L wm) (.mutValH ps L wh) (.mutL L T) →
    ∃ Sv' P', LocSub Sv' Sv ∧ PathSub P' P ∧
      BorrowAssoc M' W' none [] LocEmpty Sv' P' (.mutVal L wm) (.mutValH ps L wh) (.mutL L T)
  on_share : ∀ Sv L wm wh T, LocSub Sv R_top.shareLocs →
    ShareAssoc M W Sv (.shareVal L wm) (.shareValH L wh) (.shareL L T) →
    ∃ Sv', LocSub Sv' Sv ∧ ShareAssoc M' W' Sv' (.shareVal L wm) (.shareValH L wh) (.shareL L T)
  on_lend : ∀ So Sv P δ α om oh T b,
    LocSub So R_top.ownedLocs → R_top.lendIds δ →
    W.bors δ = some ⟨α, om, oh, T, false, b⟩ → W.lifs α ≠ .unused →
    BorrowAssoc M W (some b) [δ] So Sv P om (restore (W.histOf α) (.base δ) oh) T →
    W'.bors δ = some ⟨α, om, oh, T, false, b⟩ ∧ W'.lifs α ≠ .unused ∧
    ∃ Sv' P', BorrowAssoc M' W' (some b) [δ] (mapOwned So) Sv' P' om
      (restore (W'.histOf α) (.base δ) oh) T
  on_hist : ∀ L R Hacc, Res.Sub R R_top →
    HistIn Hacc R.histPaths → HistOk W L R Hacc →
    HistOk W' L (R.withOwned (mapOwned R.ownedLocs)) Hacc

private theorem FrameMorph.disj_map {M M' W W' R_top} (fm : FrameMorph M M' W W' R_top)
    {R₁ R₂ : Res} (h1 : Res.Sub R₁ R_top) (h2 : Res.Sub R₂ R_top) (hd : Res.Disj R₁ R₂) :
    Res.Disj (R₁.withOwned (fm.mapOwned R₁.ownedLocs)) (R₂.withOwned (fm.mapOwned R₂.ownedLocs)) where
  owned := fm.mapOwned_disj R₁.ownedLocs R₂.ownedLocs h1.owned h2.owned hd.owned
  directMutL := hd.directMutL
  directMutR := hd.directMutR
  directShareL := hd.directShareL
  directShareR := hd.directShareR
  mutMut := hd.mutMut
  mutShareL := hd.mutShareL
  mutShareR := hd.mutShareR
  paths := hd.paths
  histMutL := hd.histMutL
  histMutR := hd.histMutR
  histHist := hd.histHist
  live := hd.live
  future := hd.future
  lends := hd.lends
  liveEndL := hd.liveEndL
  liveEndR := hd.liveEndR

private theorem FrameMorph.weak_union {M M' W W' R_top} (fm : FrameMorph M M' W W' R_top) (R₁ R₂ : Res) :
    Res.Weak (Res.union (R₁.withOwned (fm.mapOwned R₁.ownedLocs))
                        (R₂.withOwned (fm.mapOwned R₂.ownedLocs)))
             ((Res.union R₁ R₂).withOwned (fm.mapOwned (Res.union R₁ R₂).ownedLocs)) where
  owned := fun k => (fm.mapOwned_union R₁.ownedLocs R₂.ownedLocs k).symm
  direct := fun _ h => h
  mutL := fun _ h => h
  shareL := fun _ h => h
  paths := fun _ h => h
  hists := fun _ h => h
  live := fun _ h => h
  future := fun _ h => h
  lends := fun _ h => h
  ends := fun _ h => h

private theorem FrameMorph.weak_empty {M M' W W' R_top} (fm : FrameMorph M M' W W' R_top) :
    Res.Weak Res.empty (Res.empty.withOwned (fm.mapOwned LocEmpty)) where
  owned := fun k => (fm.mapOwned_empty k).symm
  direct := fun _ h => h
  mutL := fun _ h => h
  shareL := fun _ h => h
  paths := fun _ h => h
  hists := fun _ h => h
  live := fun _ h => h
  future := fun _ h => h
  lends := fun _ h => h
  ends := fun _ h => h

private theorem FrameMorph.weak_map {M M' W W' R_top} (fm : FrameMorph M M' W W' R_top)
    {R₁ R₂ : Res} (hw : Res.Weak R₁ R₂) :
    Res.Weak (R₁.withOwned (fm.mapOwned R₁.ownedLocs))
             (R₂.withOwned (fm.mapOwned R₂.ownedLocs)) where
  owned := fm.mapOwned_eq R₁.ownedLocs R₂.ownedLocs hw.owned
  direct := hw.direct
  mutL := hw.mutL
  shareL := hw.shareL
  paths := hw.paths
  hists := hw.hists
  live := hw.live
  future := hw.future
  lends := hw.lends
  ends := hw.ends

mutual

/-- Unified frame preservation for `ExprAssoc` across all 7 operational transitions. -/
theorem exprAssoc_mapFrame {M M' W W' R_top Γ R em eh T}
    (fm : FrameMorph M M' W W' R_top)
    (h : ExprAssoc M W Γ R em eh T) (hsub : Res.Sub R R_top) :
    ExprAssoc M' W' Γ (R.withOwned (fm.mapOwned R.ownedLocs)) em eh T := by
  match h with
  | .weak hw h' =>
    exact .weak (fm.weak_map hw) (exprAssoc_mapFrame fm h' ((Res.Sub.of_weak hw).trans hsub))
  | .var hl => exact .weak fm.weak_empty (.var hl)
  | .unit he => exact .weak fm.weak_empty (.unit he)
  | .nat n he => exact .weak fm.weak_empty (.nat n he)
  | .bool b he => exact .weak fm.weak_empty (.bool b he)
  | .add hsp hd h1 h2 =>
    have hs1 := (Res.Sub.union_left _ _).trans hsub
    have hs2 := (Res.Sub.union_right _ _).trans hsub
    exact .weak (fm.weak_union _ _)
      (.add hsp (fm.disj_map hs1 hs2 hd) (exprAssoc_mapFrame fm h1 hs1) (exprAssoc_mapFrame fm h2 hs2))
  | .pair hsp hd h1 h2 =>
    have hs1 := (Res.Sub.union_left _ _).trans hsub
    have hs2 := (Res.Sub.union_right _ _).trans hsub
    exact .weak (fm.weak_union _ _)
      (.pair hsp (fm.disj_map hs1 hs2 hd) (exprAssoc_mapFrame fm h1 hs1) (exprAssoc_mapFrame fm h2 hs2))
  | .letIn hsp hd h1 h2 =>
    have hs1 := (Res.Sub.union_left _ _).trans hsub
    have hs2 := (Res.Sub.union_right _ _).trans hsub
    exact .weak (fm.weak_union _ _)
      (.letIn hsp (fm.disj_map hs1 hs2 hd) (exprAssoc_mapFrame fm h1 hs1) (exprAssoc_mapFrame fm h2 hs2))
  | .letPair hsp hd h1 h2 =>
    have hs1 := (Res.Sub.union_left _ _).trans hsub
    have hs2 := (Res.Sub.union_right _ _).trans hsub
    exact .weak (fm.weak_union _ _)
      (.letPair hsp (fm.disj_map hs1 hs2 hd) (exprAssoc_mapFrame fm h1 hs1) (exprAssoc_mapFrame fm h2 hs2))
  | .par hsp hd h1 h2 =>
    have hs1 := (Res.Sub.union_left _ _).trans hsub
    have hs2 := (Res.Sub.union_right _ _).trans hsub
    exact .weak (fm.weak_union _ _)
      (.par hsp (fm.disj_map hs1 hs2 hd) (exprAssoc_mapFrame fm h1 hs1) (exprAssoc_mapFrame fm h2 hs2))
  | .newRef hct h1 => exact .newRef hct (exprAssoc_mapFrame fm h1 hsub)
  | .freeRef h1 => exact .freeRef (exprAssoc_mapFrame fm h1 hsub)
  | .withLifetime (R := R₀) α hu hnf hbody =>
    have hα : R_top.futureLifs α := hsub.future α (Or.inl rfl)
    exact .withLifetime (R := R₀.withOwned (fm.mapOwned R₀.ownedLocs)) α
      (fm.on_withLif α hα hu) hnf
      (exprAssoc_mapFrame fm hbody ((Res.Sub.addFuture α _).trans hsub))
  | .endLifetime h1 => exact .endLifetime (exprAssoc_mapFrame fm h1 hsub)
  | .reclaim hsp hd h1 h2 =>
    have hs1 := (Res.Sub.union_left _ _).trans hsub
    have hs2 := (Res.Sub.union_right _ _).trans hsub
    exact .weak (fm.weak_union _ _)
      (.reclaim hsp (fm.disj_map hs1 hs2 hd) (exprAssoc_mapFrame fm h1 hs1) (exprAssoc_mapFrame fm h2 hs2))
  | .borrow hsp hd hbt h1 h2 =>
    have hs1 := (Res.Sub.union_left _ _).trans hsub
    have hs2 := (Res.Sub.union_right _ _).trans hsub
    exact .weak (fm.weak_union _ _)
      (.borrow hsp (fm.disj_map hs1 hs2 hd) hbt (exprAssoc_mapFrame fm h1 hs1) (exprAssoc_mapFrame fm h2 hs2))
  | .joinMut h1 => exact .joinMut (exprAssoc_mapFrame fm h1 hsub)
  | .dropMut h1 => exact .dropMut (exprAssoc_mapFrame fm h1 hsub)
  | .share h1 => exact .share (exprAssoc_mapFrame fm h1 hsub)
  | .copyShare h1 => exact .copyShare (exprAssoc_mapFrame fm h1 hsub)
  | .dropShare h1 => exact .dropShare (exprAssoc_mapFrame fm h1 hsub)
  | .copyValMut hbt h1 => exact .copyValMut hbt (exprAssoc_mapFrame fm h1 hsub)
  | .copyValShare hbt h1 => exact .copyValShare hbt (exprAssoc_mapFrame fm h1 hsub)
  | .splitMut h1 => exact .splitMut (exprAssoc_mapFrame fm h1 hsub)
  | .splitShare h1 => exact .splitShare (exprAssoc_mapFrame fm h1 hsub)
  | .execBO hsp hd h1 h2 =>
    have hs1 := (Res.Sub.union_left _ _).trans hsub
    have hs2 := (Res.Sub.union_right _ _).trans hsub
    exact .weak (fm.weak_union _ _)
      (.execBO hsp (fm.disj_map hs1 hs2 hd) (exprAssoc_mapFrame fm h1 hs1) (exprAssoc_mapFrame fm h2 hs2))
  | .pureBO h1 => exact .pureBO (exprAssoc_mapFrame fm h1 hsub)
  | .bindBO hsp hd h1 h2 =>
    have hs1 := (Res.Sub.union_left _ _).trans hsub
    have hs2 := (Res.Sub.union_right _ _).trans hsub
    exact .weak (fm.weak_union _ _)
      (.bindBO hsp (fm.disj_map hs1 hs2 hd) (exprAssoc_mapFrame fm h1 hs1) (exprAssoc_mapFrame fm h2 hs2))
  | .sexecBO hsp hd h1 h2 =>
    have hs1 := (Res.Sub.union_left _ _).trans hsub
    have hs2 := (Res.Sub.union_right _ _).trans hsub
    exact .weak (fm.weak_union _ _)
      (.sexecBO hsp (fm.disj_map hs1 hs2 hd) (exprAssoc_mapFrame fm h1 hs1) (exprAssoc_mapFrame fm h2 hs2))
  | .parBO hsp hd h1 h2 =>
    have hs1 := (Res.Sub.union_left _ _).trans hsub
    have hs2 := (Res.Sub.union_right _ _).trans hsub
    exact .weak (fm.weak_union _ _)
      (.parBO hsp (fm.disj_map hs1 hs2 hd) (exprAssoc_mapFrame fm h1 hs1) (exprAssoc_mapFrame fm h2 hs2))
  | .derefMut hss h1 => exact .derefMut hss (exprAssoc_mapFrame fm h1 hsub)
  | .derefShare hss h1 => exact .derefShare hss (exprAssoc_mapFrame fm h1 hsub)
  | .readMut hbt hss h1 => exact .readMut hbt hss (exprAssoc_mapFrame fm h1 hsub)
  | .updateRef hsp hd hss h1 h2 =>
    have hs1 := (Res.Sub.union_left _ _).trans hsub
    have hs2 := (Res.Sub.union_right _ _).trans hsub
    exact .weak (fm.weak_union _ _)
      (.updateRef hsp (fm.disj_map hs1 hs2 hd) hss (exprAssoc_mapFrame fm h1 hs1) (exprAssoc_mapFrame fm h2 hs2))
  | .refVal he hc hcov =>
    obtain ⟨heq, hc', hcov'⟩ := fm.on_ref _ _ _ _ hsub.owned hsub.direct hc hcov
    refine .weak ⟨fun k => (heq k).symm, fun _ h => h, fun _ h => h, fun _ h => h,
      fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
      (.refVal he hc' hcov')
  | .nowVal he hl heq =>
    have hl' := fm.on_live _ _ _ (hsub.live _ rfl) hl
    exact .weak (R := Res.singleNow _)
      ⟨fun k => (fm.mapOwned_empty k).symm, fun _ h => h, fun _ h => h, fun _ h => h,
       fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
      (.nowVal he hl' heq)
  | .endVal he hd heq =>
    have hd' := fm.on_end _ _ (hsub.ends _ rfl) hd
    exact .weak (R := Res.singleEnd _)
      ⟨fun k => (fm.mapOwned_empty k).symm, fun _ h => h, fun _ h => h, fun _ h => h,
       fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
      (.endVal he hd' heq)
  | .mutVal he hb =>
    obtain ⟨Sv', P', hs', hp', hb'⟩ := fm.on_mut _ _ _ _ _ _ _ hsub.mutL hsub.paths hb
    exact .weak (R := Res.singleMut Sv' P')
      ⟨fun k => (fm.mapOwned_empty k).symm, fun _ h => h, hs', fun _ h => h,
       hp', fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
      (.mutVal he hb')
  | .shareVal he hs =>
    obtain ⟨Sv', hs', hsh'⟩ := fm.on_share _ _ _ _ _ hsub.shareL hs
    exact .weak (R := Res.singleShare Sv')
      ⟨fun k => (fm.mapOwned_empty k).symm, fun _ h => h, fun _ h => h, hs',
       fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
      (.shareVal he hsh')
  | .lendVal he hbor hnu hm hh hcm hch hb =>
    obtain ⟨hbor', hnu', Sv', P', hb'⟩ :=
      fm.on_lend _ _ _ _ _ _ _ _ _ hsub.owned (hsub.lends _ rfl) hbor hnu hb
    exact .lendVal he hbor' hnu' hm hh hcm hch hb'
  | .execCont (R := R₀) he hl heq hnl hbo =>
    have hl' := fm.on_live _ _ _ (hsub.live _ (Or.inl rfl)) hl
    exact .execCont (R := R₀.withOwned (fm.mapOwned R₀.ownedLocs)) he hl' heq hnl
      (boAssoc_mapFrame fm hbo ((Res.Sub.addLive _ _).trans hsub))

/-- Unified frame preservation for `BOAssoc` across all 7 operational transitions. -/
theorem boAssoc_mapFrame {M M' W W' R_top L R Hpre Hacc em eh T}
    (fm : FrameMorph M M' W W' R_top)
    (h : BOAssoc M W L R Hpre Hacc em eh T) (hsub : Res.Sub R R_top) :
    BOAssoc M' W' L (R.withOwned (fm.mapOwned R.ownedLocs)) Hpre Hacc em eh T := by
  match h with
  | .weak hw h' =>
    exact .weak (fm.weak_map hw) (boAssoc_mapFrame fm h' ((Res.Sub.of_weak hw).trans hsub))
  | .done hvm hvh hin hok he =>
    exact .done hvm hvh hin (fm.on_hist L R Hacc hsub hin hok) (exprAssoc_mapFrame fm he hsub)
  | .exe hin hok he =>
    exact .exe hin (fm.on_hist L R Hacc hsub hin hok) (exprAssoc_mapFrame fm he hsub)
  | .bind hd hw hin hok h1 h2 =>
    have hsu := (Res.Sub.of_weak hw).trans hsub
    have hs1 := (Res.Sub.union_left _ _).trans hsu
    have hs2 := (Res.Sub.union_right _ _).trans hsu
    exact .bind (fm.disj_map hs1 hs2 hd)
      ((fm.weak_union _ _).trans (fm.weak_map hw)) hin
      (fm.on_hist L _ _ hsub hin hok)
      (boAssoc_mapFrame fm h1 hs1) (exprAssoc_mapFrame fm h2 hs2)
  | .sexec (R := R₀) hl heq hnl hw hin hok h1 =>
    have hsu := (Res.Sub.of_weak hw).trans hsub
    have hl' := fm.on_live _ _ _ (hsu.live _ (Or.inl rfl)) hl
    exact .sexec (R := R₀.withOwned (fm.mapOwned R₀.ownedLocs)) hl' heq hnl
      (fm.weak_map hw) hin (fm.on_hist L _ _ hsub hin hok)
      (boAssoc_mapFrame fm h1 ((Res.Sub.addLive _ _).trans hsu))
  | .par hd hw hin hok h1 h2 =>
    have hsu := (Res.Sub.of_weak hw).trans hsub
    have hs1 := (Res.Sub.union_left _ _).trans hsu
    have hs2 := (Res.Sub.union_right _ _).trans hsu
    exact .par (fm.disj_map hs1 hs2 hd)
      ((fm.weak_union _ _).trans (fm.weak_map hw)) hin
      (fm.on_hist L _ _ hsub hin hok)
      (boAssoc_mapFrame fm h1 hs1) (boAssoc_mapFrame fm h2 hs2)

end

/-! #### Instantiating All 7 Concrete Frame Morphisms -/

/-- Helper: `R.withOwned R.ownedLocs = R`. -/
theorem Res.withOwned_self (R : Res) : R.withOwned R.ownedLocs = R := by
  cases R; rfl

/-- 1. Frame morphism for heap allocation (`M.update ℓ vm`, `M ℓ = none`). -/
def frameMorph_alloc {M W R_top ℓ vm}
    (hwf : World.WellFormed M W) (hfresh : M ℓ = none) :
    FrameMorph M (M.update ℓ vm) W W R_top := by
  have hBors : ∀ δ e, W.bors δ = some e → e.reclaimed = false →
      ∀ k, ReachLocW M W e.origMut k → (M.update ℓ vm) k = M k := by
    intro δ e hb hr k hk
    have hne : k ≠ ℓ := fun heq => ((hwf.1 δ e hb).2.2.2.2 hr).1 k (heq ▸ hk) (heq ▸ hfresh)
    simp [Heap.update, hne]
  exact {
    mapOwned := id
    mapOwned_empty := fun _ => Iff.rfl
    mapOwned_union := fun _ _ _ => Iff.rfl
    mapOwned_eq := fun _ _ h => h
    mapOwned_disj := fun _ _ _ _ hd => hd
    on_ref := fun S ℓ₀ wh U _ _ hc hcov => by
      have hnot : ¬S ℓ := fun hℓ => by obtain ⟨w, hw⟩ := hc.in_dom ℓ hℓ; rw [hfresh] at hw; cases hw
      refine ⟨fun _ => Iff.rfl, hc.frame_update hnot vm, ?_⟩
      intro δ e hb hr k hk hreach'
      exact hcov δ e hb hr k hk ((ReachLocW.frame_agree_iff (hBors δ e hb hr) k).mp hreach')
    on_live := fun _ _ _ _ h => h
    on_end := fun _ _ _ h => h
    on_withLif := fun _ _ h => h
    on_mut := fun Sv P _ _ _ _ _ _ _ hb =>
      ⟨Sv, P, fun _ h => h, fun _ h => h, hb.frame_heap_agree (fun k hk => by
        have hne : k ≠ ℓ := fun heq => hb.in_dom k hk (heq ▸ hfresh)
        simp [Heap.update, hne]) hBors⟩
    on_share := fun Sv _ _ _ _ _ hs =>
      ⟨Sv, fun _ h => h, hs.frame_heap_agree (fun k hk => by
        have hne : k ≠ ℓ := fun heq => hs.in_dom k hk (heq ▸ hfresh)
        simp [Heap.update, hne]) hBors⟩
    on_lend := fun So Sv P _ _ _ _ _ _ _ _ hbor hnu hb =>
      ⟨hbor, hnu, Sv, P, hb.frame_heap_agree (fun k hk => by
        have hne : k ≠ ℓ := fun heq => hb.in_dom k hk (heq ▸ hfresh)
        simp [Heap.update, hne]) hBors⟩
    on_hist := fun _ _ _ _ _ hok => hok
  }

/-- 2. Frame morphism for heap deallocation (`M.erase ℓ`). -/
def frameMorph_free {M W R_act R_top ℓ}
    (hdisj : Res.Disj R_act R_top)
    (hactOwn : R_act.ownedLocs ℓ) (hactDir : R_act.directLocs ℓ)
    (hcovℓ : LenderCovered M W [] (LocSingle ℓ)) :
    FrameMorph M (M.erase ℓ) W W R_top := by
  have hBors : ∀ δ e, W.bors δ = some e → e.reclaimed = false →
      ∀ k, ReachLocW M W e.origMut k → (M.erase ℓ) k = M k := by
    intro δ e hb hr k hk
    have hne : k ≠ ℓ := fun heq => by subst heq; cases hcovℓ δ e hb hr k rfl hk
    simp [Heap.erase, hne]
  exact {
    mapOwned := id
    mapOwned_empty := fun _ => Iff.rfl
    mapOwned_union := fun _ _ _ => Iff.rfl
    mapOwned_eq := fun _ _ h => h
    mapOwned_disj := fun _ _ _ _ hd => hd
    on_ref := fun S _ _ _ hSo _ hc hcov => by
      have hnot : ¬S ℓ := fun hℓ => hdisj.owned ℓ ⟨hactOwn, hSo ℓ hℓ⟩
      refine ⟨fun _ => Iff.rfl, hc.frame_erase hnot, ?_⟩
      intro δ e hb hr k hk hreach'
      exact hcov δ e hb hr k hk ((ReachLocW.frame_agree_iff (hBors δ e hb hr) k).mp hreach')
    on_live := fun _ _ _ _ h => h
    on_end := fun _ _ _ h => h
    on_withLif := fun _ _ h => h
    on_mut := fun Sv P _ _ _ _ _ hSv _ hb =>
      ⟨Sv, P, fun _ h => h, fun _ h => h, hb.frame_heap_agree (fun k hk => by
        have hne : k ≠ ℓ := fun heq => hdisj.directMutL ℓ ⟨hactDir, heq ▸ hSv k hk⟩
        simp [Heap.erase, hne]) hBors⟩
    on_share := fun Sv _ _ _ _ hSv hs =>
      ⟨Sv, fun _ h => h, hs.frame_heap_agree (fun k hk => by
        have hne : k ≠ ℓ := fun heq => hdisj.directShareL ℓ ⟨hactDir, heq ▸ hSv k hk⟩
        simp [Heap.erase, hne]) hBors⟩
    on_lend := fun So Sv P δ α om oh T b _ _ hbor hnu hb =>
      ⟨hbor, hnu, Sv, P, hb.frame_heap_agree (fun k hk => by
        have hreach := (hb.reachLocW_iff k).mp hk
        have hne : k ≠ ℓ := fun heq => by subst heq; cases hcovℓ δ _ hbor rfl k rfl hreach
        simp [Heap.erase, hne]) hBors⟩
    on_hist := fun _ _ _ _ _ hok => hok
  }

/-- 3. Frame morphism for lifetime introduction (`W.setLif α (.live [] 0)`). -/
def frameMorph_newLif {M W R_act R_top α}
    (hwf : World.WellFormed M W) (hdisj : Res.Disj R_act R_top)
    (hu : W.lifs α = .unused) (hactFut : R_act.futureLifs α) :
    FrameMorph M M W (W.setLif α (.live [] 0)) R_top := by
  let W' := W.setLif α (.live [] 0)
  have hlive : ∀ β, W.isLive β → W'.isLive β := fun β ⟨H, k, h⟩ => by
    have hne : β ≠ α := fun heq => by subst heq; rw [hu] at h; cases h
    exact ⟨H, k, by simp [W', World.setLif, hne, h]⟩
  have hdead : ∀ β, W.isDead β → W'.isDead β := fun β ⟨H, h⟩ => by
    have hne : β ≠ α := fun heq => by subst heq; rw [hu] at h; cases h
    exact ⟨H, by simp [W', World.setLif, hne, h]⟩
  exact {
    mapOwned := id
    mapOwned_empty := fun _ => Iff.rfl
    mapOwned_union := fun _ _ _ => Iff.rfl
    mapOwned_eq := fun _ _ h => h
    mapOwned_disj := fun _ _ _ _ hd => hd
    on_ref := fun S _ _ _ _ _ hc hcov => by
      refine ⟨fun _ => Iff.rfl, hc, fun δ e hb hr k hk hreach' => ?_⟩
      have hdec := ((hwf.1 δ e hb).2.2.2.2 hr).2.2.1
      exact hcov δ e hb hr k hk ((ReachLocW.world_iff_of_decided hdec hlive hdead k).mp hreach')
    on_live := fun β H k _ hl => by
      have hne : β ≠ α := fun heq => by subst heq; rw [hu] at hl; cases hl
      simp [World.setLif, hne, hl]
    on_end := fun β H _ hd => by
      have hne : β ≠ α := fun heq => by subst heq; rw [hu] at hd; cases hd
      simp [World.setLif, hne, hd]
    on_withLif := fun β hfut huβ => by
      have hne : β ≠ α := fun heq => hdisj.future α ⟨hactFut, heq ▸ hfut⟩
      simp [World.setLif, hne, huβ]
    on_mut := fun Sv P _ _ _ _ _ _ _ hb =>
      ⟨Sv, P, fun _ h => h, fun _ h => h, hb.world_pres hwf hlive hdead
        (fun _ _ h _ _ => h) (fun _ _ h _ _ hne => absurd h hne) (fun _ _ h _ _ hne => absurd h hne)⟩
    on_share := fun Sv _ _ _ _ _ hs =>
      ⟨Sv, fun _ h => h, hs.world_pres hwf hlive hdead (fun _ _ h _ hne => absurd h hne)⟩
    on_lend := fun So Sv P δ β om oh T b _ _ hbor hnu hb => by
      have hne : β ≠ α := fun heq => hnu (heq ▸ hu)
      have hhist : W'.histOf β = W.histOf β := by simp [W', World.histOf, World.setLif, hne]
      refine ⟨hbor, by simp [World.setLif, hne, hnu], Sv, P, ?_⟩
      rw [hhist]
      exact hb.world_pres hwf hlive hdead (fun _ _ h _ _ => h)
        (fun _ _ h _ _ hne' => absurd h hne') (fun _ _ h _ _ hne' => absurd h hne')
    on_hist := fun L R Hacc _ _ hok p cv hmem => by
      obtain ⟨hbn, hokp⟩ := hok p cv hmem
      refine ⟨hbn, fun δ e hb hr q hq hni => ?_⟩
      have hdecH := ((hwf.1 δ e hb).2.2.2.2 hr).2.2.2.1
      exact hokp δ e hb hr q ((ReachPathW.world_iff_of_decided hdecH hlive hdead q).mp hq) hni
  }

/-- 4. Frame morphism for lifetime end (`W.setLif α (.dead H)`). -/
def frameMorph_endLif {M W R_act R_top α H Htot k}
    (hdisj : Res.Disj R_act R_top)
    (hl : W.lifs α = .live Htot k) (heqH : HistEquiv Htot H) (hactLive : R_act.liveLifs α) :
    FrameMorph M M W (W.setLif α (.dead H)) R_top := by
  let W' := W.setLif α (.dead H)
  have hliveRev : ∀ β, W'.isLive β → W.isLive β := by
    intro β ⟨H', k', h⟩
    by_cases heq : β = α
    · subst heq; simp [W', World.setLif] at h
    · simp [W', World.setLif, heq] at h; exact ⟨H', k', h⟩
  exact {
    mapOwned := id
    mapOwned_empty := fun _ => Iff.rfl
    mapOwned_union := fun _ _ _ => Iff.rfl
    mapOwned_eq := fun _ _ h => h
    mapOwned_disj := fun _ _ _ _ hd => hd
    on_ref := fun _ _ _ _ _ _ hc hcov =>
      ⟨fun _ => Iff.rfl, hc, fun δ e hb hr loc hloc hreach' =>
        hcov δ e hb hr loc hloc (hreach'.mono_world hliveRev)⟩
    on_live := fun β H' k' hliveβ hlβ => by
      have hne : β ≠ α := fun heq => hdisj.live α ⟨hactLive, heq ▸ hliveβ⟩
      simp [World.setLif, hne, hlβ]
    on_end := fun β H' hendβ hdβ => by
      have hne : β ≠ α := fun heq => hdisj.liveEndL α ⟨hactLive, heq ▸ hendβ⟩
      simp [World.setLif, hne, hdβ]
    on_withLif := fun β _ huβ => by
      have hne : β ≠ α := fun heq => by subst heq; rw [hl] at huβ; cases huβ
      simp [World.setLif, hne, huβ]
    on_mut := fun _ _ _ _ _ _ _ _ _ hb => hb.endLif
    on_share := fun _ _ _ _ _ _ hs => hs.endLif
    on_lend := fun So Sv P δ β om oh T b _ _ hbor hnu hb => by
      obtain ⟨Sv', P', _, _, hb'⟩ := hb.endLif (α := α) (H := H)
      have hnu' : W'.lifs β ≠ .unused := by
        by_cases heq : β = α
        · subst heq; simp [W', World.setLif]
        · simp [W', World.setLif, heq, hnu]
      have hrest : restore (W'.histOf β) (.base δ) oh = restore (W.histOf β) (.base δ) oh := by
        by_cases heq : β = α
        · subst heq
          simp only [W', World.histOf, World.setLif, ↓reduceIte, hl]
          exact (heqH (.base δ) oh).symm
        · simp [W', World.histOf, World.setLif, heq]
      refine ⟨hbor, hnu', Sv', P', ?_⟩
      rw [hrest]; exact hb'
    on_hist := fun L R Hacc _ _ hok p cv hmem => by
      obtain ⟨hbn, hokp⟩ := hok p cv hmem
      exact ⟨hbn, fun δ e hb hr q hq hni => hokp δ e hb hr q (hq.mono_world hliveRev) hni⟩
  }

/-- 5. Frame morphism for borrow creation (`borrowVal`). -/
def frameMorph_borrow {M W R_act R_top α H k So_new Sv_new P_new vm vh T}
    (hwf : World.WellFormed M W) (hdisj : Res.Disj R_act R_top)
    (hl : W.lifs α = .live H k) (hactLive : R_act.liveLifs α)
    (hbNew : BorrowAssoc M W none [] So_new Sv_new P_new vm vh T)
    (hSvSub : LocSub Sv_new (LocUnion (fun loc => R_act.ownedLocs loc ∧ R_act.directLocs loc) R_act.mutLocs))
    (hPSub : PathSub P_new R_act.mutPaths) :
    FrameMorph M M W
      ((W.setLif α (.live H (k + 1))).addBor ⟨α, k⟩ ⟨α, vm, vh, T, false, W.nextBirth⟩) R_top := by
  let δ0 : BorId := ⟨α, k⟩
  let e0 : BorEntry := ⟨α, vm, vh, T, false, W.nextBirth⟩
  let W' := (W.setLif α (.live H (k + 1))).addBor δ0 e0
  have hlive_iff : ∀ β, W'.isLive β ↔ W.isLive β := by
    intro β; constructor
    · rintro ⟨H', k', h⟩
      by_cases heq : β = α
      · subst heq; exact ⟨H, k, hl⟩
      · simp [W', World.addBor, World.setLif, heq] at h; exact ⟨H', k', h⟩
    · rintro ⟨H', k', h⟩
      by_cases heq : β = α
      · subst heq; exact ⟨H, k + 1, by simp [W', World.addBor, World.setLif]⟩
      · exact ⟨H', k', by simp [W', World.addBor, World.setLif, heq, h]⟩
  have hdead_iff : ∀ β, W'.isDead β ↔ W.isDead β := by
    intro β; constructor
    · rintro ⟨H', h⟩
      by_cases heq : β = α
      · subst heq; simp [W', World.addBor, World.setLif] at h
      · simp [W', World.addBor, World.setLif, heq] at h; exact ⟨H', h⟩
    · rintro ⟨H', h⟩
      by_cases heq : β = α
      · subst heq; rw [hl] at h; cases h
      · exact ⟨H', by simp [W', World.addBor, World.setLif, heq, h]⟩
  have hborPres : ∀ δ e, W.bors δ = some e → e.reclaimed = false → W.isLive e.lif → W'.bors δ = some e := by
    intro δ e hb _ _
    have hne : δ ≠ δ0 := by
      intro heq; subst heq
      have hlt := (hwf.1 δ0 e hb).2.2.2.1 H k hl
      exact Nat.lt_irrefl _ hlt
    simp [W', World.addBor, World.setLif, hne, hb]
  have hnewOnly : ∀ δ e, W'.bors δ = some e → W.bors δ ≠ some e → δ = δ0 ∧ e = e0 := by
    intro δ e hb' hne
    by_cases hδ : δ = δ0
    · subst hδ; simp [W', World.addBor] at hb'; exact ⟨rfl, hb'.symm⟩
    · simp [W', World.addBor, World.setLif, hδ] at hb'; exact absurd hb' hne
  exact {
    mapOwned := id
    mapOwned_empty := fun _ => Iff.rfl
    mapOwned_union := fun _ _ _ => Iff.rfl
    mapOwned_eq := fun _ _ h => h
    mapOwned_disj := fun _ _ _ _ hd => hd
    on_ref := fun S _ _ _ hSo hSd hc hcov => by
      refine ⟨fun _ => Iff.rfl, hc, fun δ e hb' hr loc hloc hreach' => ?_⟩
      by_cases hwas : W.bors δ = some e
      · exact hcov δ e hwas hr loc hloc (hreach'.mono_world (fun β => (hlive_iff β).mp))
      · obtain ⟨rfl, rfl⟩ := hnewOnly δ e hb' hwas
        have hsv : Sv_new loc := (hbNew.reachLocW_iff loc).mpr (hreach'.mono_world (fun β => (hlive_iff β).mp))
        rcases hSvSub loc hsv with ⟨ho, _⟩ | hm
        · exact False.elim (hdisj.owned loc ⟨ho, hSo loc hloc⟩)
        · exact False.elim (hdisj.directMutR loc ⟨hSd loc hloc, hm⟩)
    on_live := fun β H' k' hliveβ hlβ => by
      have hne : β ≠ α := fun heq => hdisj.live α ⟨hactLive, heq ▸ hliveβ⟩
      simp [World.addBor, World.setLif, hne, hlβ]
    on_end := fun β H' _ hdβ => by
      have hne : β ≠ α := fun heq => by subst heq; rw [hl] at hdβ; cases hdβ
      simp [World.addBor, World.setLif, hne, hdβ]
    on_withLif := fun β _ huβ => by
      have hne : β ≠ α := fun heq => by subst heq; rw [hl] at huβ; cases huβ
      simp [World.addBor, World.setLif, hne, huβ]
    on_mut := fun Sv P _ _ _ _ _ hSv hP hb =>
      ⟨Sv, P, fun _ h => h, fun _ h => h, hb.world_pres hwf
        (fun β => (hlive_iff β).mpr) (fun β => (hdead_iff β).mpr) hborPres
        (fun δ e hb' _ _ hwas loc hloc hreach' => by
          obtain ⟨rfl, rfl⟩ := hnewOnly δ e hb' hwas
          have hsv := (hbNew.reachLocW_iff loc).mpr (hreach'.mono_world (fun β => (hlive_iff β).mp))
          rcases hSvSub loc hsv with ⟨_, hd⟩ | hm
          · exact hdisj.directMutL loc ⟨hd, hSv loc hloc⟩
          · exact hdisj.mutMut loc ⟨hm, hSv loc hloc⟩)
        (fun δ e hb' _ _ hwas p hp q hq => by
          obtain ⟨rfl, rfl⟩ := hnewOnly δ e hb' hwas
          have hqn := (hbNew.reachPathW_iff q).mpr (hq.mono_world (fun β => (hlive_iff β).mp))
          exact (hdisj.paths q p (hPSub q hqn) (hP p hp)).symm)⟩
    on_share := fun Sv _ _ _ _ hSv hs =>
      ⟨Sv, fun _ h => h, hs.world_pres hwf
        (fun β => (hlive_iff β).mpr) (fun β => (hdead_iff β).mpr)
        (fun δ e hb' _ hwas loc hloc hreach' => by
          obtain ⟨rfl, rfl⟩ := hnewOnly δ e hb' hwas
          have hsv := (hbNew.reachLocW_iff loc).mpr (hreach'.mono_world (fun β => (hlive_iff β).mp))
          rcases hSvSub loc hsv with ⟨_, hd⟩ | hm
          · exact hdisj.directShareL loc ⟨hd, hSv loc hloc⟩
          · exact hdisj.mutShareL loc ⟨hm, hSv loc hloc⟩)⟩
    on_lend := fun So Sv P δ β om oh T b _ _ hbor hnu hb => by
      have hneδ : δ ≠ δ0 := by
        intro heq; subst heq
        exact Nat.lt_irrefl _ ((hwf.1 δ0 _ hbor).2.2.2.1 H k hl)
      have hbLt : b < W.nextBirth := (hwf.1 δ _ hbor).2.1
      have hnu' : W'.lifs β ≠ .unused := by
        by_cases heq : β = α
        · subst heq; simp [W', World.addBor, World.setLif]
        · simp [W', World.addBor, World.setLif, heq, hnu]
      have hhist : W'.histOf β = W.histOf β := by
        by_cases heq : β = α
        · subst heq; simp [W', World.histOf, World.addBor, World.setLif, hl]
        · simp [W', World.histOf, World.addBor, World.setLif, heq]
      refine ⟨by simp [World.addBor, World.setLif, show δ ≠ ⟨α, k⟩ from hneδ, hbor], hnu', Sv, P, ?_⟩
      rw [hhist]
      exact hb.world_pres hwf (fun γ => (hlive_iff γ).mpr) (fun γ => (hdead_iff γ).mpr) hborPres
        (fun δ' e' hb' _ hbir hwas _ _ _ => by
          obtain ⟨rfl, rfl⟩ := hnewOnly δ' e' hb' hwas
          exact Nat.not_le.mpr hbLt hbir)
        (fun δ' e' hb' _ hbir hwas _ _ _ _ => by
          obtain ⟨rfl, rfl⟩ := hnewOnly δ' e' hb' hwas
          exact False.elim (Nat.not_le.mpr hbLt hbir))
    on_hist := fun L R Hacc hsub hin hok p cv hmem => by
      obtain ⟨hbn, hokp⟩ := hok p cv hmem
      refine ⟨?_, fun δ e hb' hr q hq hni => ?_⟩
      · by_cases heq : p.root = ⟨α, k⟩
        · simp [World.addBor, heq]
        · simp [World.addBor, World.setLif, heq, hbn]
      · by_cases hwas : W.bors δ = some e
        · exact hokp δ e hwas hr q (hq.mono_world (fun β => (hlive_iff β).mp)) hni
        · obtain ⟨rfl, rfl⟩ := hnewOnly δ e hb' hwas
          have hqn := (hbNew.reachPathW_iff q).mpr (hq.mono_world (fun β => (hlive_iff β).mp))
          have hpR : R_top.histPaths p := hsub.hists p (hin (p, cv) hmem)
          exact False.elim (hni (hdisj.histMutR p q hpR (hPSub q hqn)))
  }

/-- 6. Frame morphism for borrow reclaim (`reclaimVal`). -/
def frameMorph_reclaim {M W R_act R_top δ entry}
    (hwf : World.WellFormed M W) (hdisj : Res.Disj R_act R_top)
    (hbor : W.bors δ = some entry) (hdead : W.isDead entry.lif) (hactLend : R_act.lendIds δ) :
    FrameMorph M M W (W.setBor δ { entry with reclaimed := true }) R_top := by
  let W' := W.setBor δ { entry with reclaimed := true }
  have hborPres : ∀ δ' e', W.bors δ' = some e' → e'.reclaimed = false → W.isLive e'.lif →
      W'.bors δ' = some e' := by
    intro δ' e' hb' _ hl'
    have hne : δ' ≠ δ := by
      intro heq; subst heq; rw [hbor] at hb'; cases hb'
      obtain ⟨H, hd⟩ := hdead; obtain ⟨H', k', hl''⟩ := hl'; rw [hd] at hl''; cases hl''
    simp [W', World.setBor, hne, hb']
  have hwasOnly : ∀ δ' e', W'.bors δ' = some e' → e'.reclaimed = false → W.bors δ' = some e' := by
    intro δ' e' hb' hr'
    have hne : δ' ≠ δ := by
      intro heq; subst heq; simp [W', World.setBor] at hb'; subst hb'; simp at hr'
    simpa [W', World.setBor, hne] using hb'
  exact {
    mapOwned := id
    mapOwned_empty := fun _ => Iff.rfl
    mapOwned_union := fun _ _ _ => Iff.rfl
    mapOwned_eq := fun _ _ h => h
    mapOwned_disj := fun _ _ _ _ hd => hd
    on_ref := fun _ _ _ _ _ _ hc hcov =>
      ⟨fun _ => Iff.rfl, hc, fun δ' e' hb' hr' loc hloc hreach' =>
        hcov δ' e' (hwasOnly δ' e' hb' hr') hr' loc hloc (hreach'.mono_world (fun _ h => h))⟩
    on_live := fun _ _ _ _ h => h
    on_end := fun _ _ _ h => h
    on_withLif := fun _ _ h => h
    on_mut := fun Sv P _ _ _ _ _ _ _ hb =>
      ⟨Sv, P, fun _ h => h, fun _ h => h, hb.world_pres hwf (fun _ h => h) (fun _ h => h) hborPres
        (fun δ' e' hb' hr' _ hne => absurd (hwasOnly δ' e' hb' hr') hne)
        (fun δ' e' hb' hr' _ hne => absurd (hwasOnly δ' e' hb' hr') hne)⟩
    on_share := fun Sv _ _ _ _ _ hs =>
      ⟨Sv, fun _ h => h, hs.world_pres hwf (fun _ h => h) (fun _ h => h)
        (fun δ' e' hb' hr' hne => absurd (hwasOnly δ' e' hb' hr') hne)⟩
    on_lend := fun So Sv P δ' β om oh T b _ hlen' hbor' hnu hb => by
      have hne : δ' ≠ δ := fun heq => hdisj.lends δ ⟨hactLend, heq ▸ hlen'⟩
      refine ⟨by simp [World.setBor, hne, hbor'], hnu, Sv, P, ?_⟩
      exact hb.world_pres hwf (fun _ h => h) (fun _ h => h) hborPres
        (fun d e hbd hrd _ hwas => absurd (hwasOnly d e hbd hrd) hwas)
        (fun d e hbd hrd _ hwas => absurd (hwasOnly d e hbd hrd) hwas)
    on_hist := fun L R Hacc _ _ hok p cv hmem => by
      obtain ⟨hbn, hokp⟩ := hok p cv hmem
      refine ⟨?_, fun δ' e' hb' hr' q hq hni =>
        hokp δ' e' (hwasOnly δ' e' hb' hr') hr' q (hq.mono_world (fun _ h => h)) hni⟩
      by_cases heq : p.root = δ
      · simp [World.setBor, heq]
      · simp [World.setBor, heq, hbn]
  }

/-- Helper: replaying `ps.map (fun p => (p, cv))` onto `vh` at `.base δ` when `ps.map root`
is `Nodup` either performs a single `restoreOne p cv (.base δ)` (if `p ∈ ps` has `p.root = δ`)
or leaves `vh` unchanged (if `δ ∉ ps.map root`). -/
theorem restore_map_not_mem {ps : List BorPath} {cv : CellVal} {δ : BorId} {vh : Expr}
    (hnot : δ ∉ ps.map BorPath.root) :
    restore (ps.map (fun p => (p, cv))) (.base δ) vh = vh := by
  induction ps generalizing vh with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hnp : ¬BorPath.Prefix (.base δ) p := fun hpre =>
      hnot.1 hpre.root_eq
    simp only [List.map_cons, restore, List.foldl_cons]
    rw [restoreOne_irrel hnp]
    exact ih hnot.2

theorem restore_map_unique {ps : List BorPath} {cv : CellVal} {δ : BorId} {p : BorPath} {vh : Expr}
    (hnodup : List.Nodup (ps.map BorPath.root)) (hmem : p ∈ ps) (hrot : p.root = δ) :
    restore (ps.map (fun q => (q, cv))) (.base δ) vh = restoreOne p cv (.base δ) vh := by
  induction ps generalizing vh with
  | nil => cases hmem
  | cons q qs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hm
    · simp only [List.map_cons, restore, List.foldl_cons]
      exact restore_map_not_mem (hrot ▸ hnodup.1)
    · have hneq : q.root ≠ δ := fun heq =>
        hnodup.1 (heq.symm ▸ hrot ▸ List.mem_map.mpr ⟨p, hm, rfl⟩)
      have hnp : ¬BorPath.Prefix (.base δ) q := fun hpre => hneq hpre.root_eq.symm
      simp only [List.map_cons, restore, List.foldl_cons]
      rw [restoreOne_irrel hnp]
      exact ih hnodup.2 hm

/-- Transport `BorrowAssoc` across two worlds with identical `isLive`, `isDead`, and `bors`. -/
theorem BorrowAssoc.eq_live_dead_bors {M W W' bMax anc So Sv P vm vh T}
    (h : BorrowAssoc M W bMax anc So Sv P vm vh T)
    (hlive : ∀ β, W'.isLive β ↔ W.isLive β)
    (hdead : ∀ β, W'.isDead β ↔ W.isDead β)
    (hbors : W'.bors = W.bors) :
    BorrowAssoc M W' bMax anc So Sv P vm vh T := by
  induction h with
  | unit anc => exact .unit anc
  | nat anc n => exact .nat anc n
  | bool anc b => exact .bool anc b
  | pair hdo hdv hdp _ _ ih1 ih2 => exact .pair hdo hdv hdp ih1 ih2
  | ref hc hcov =>
    refine .ref hc fun δ e hb hr hbir k hk hreach => ?_
    rw [hbors] at hb
    exact hcov δ e hb hr hbir k hk (hreach.mono_world (fun β => (hlive β).mp))
  | @mutLive anc ps L SoIn SvIn PIn wm wh T hl hst hna hpd hpc hbirM _ ih =>
    have hl' : W'.allLive L := fun β hβ => (hlive β).mpr (hl β hβ)
    have hst' : MutStackValid M W' ps L wm := by
      refine ⟨hst.1, hst.2.1, fun i hi1 hi2 => ?_⟩
      obtain ⟨hrot, e, hbe, hlif, hnr, hpath⟩ := hst.2.2 i hi1 hi2
      exact ⟨hrot, e, hbors ▸ hbe, hlif, hnr, hpath.world_pres (fun β => (hlive β).mpr)⟩
    have hpc' : PathCoveredK W' bMax (ps.map BorPath.root ++ anc) ps := by
      intro δ e hb hr hbir p hp q hq hni
      rw [hbors] at hb
      exact hpc δ e hb hr hbir p hp q (hq.mono_world (fun β => (hlive β).mp)) hni
    have hbirM' : ∀ b, bMax = some b → ∀ p ∈ ps, ∀ e, W'.bors p.root = some e → e.birth ≤ b := by
      intro b hbEq p hp e he; rw [hbors] at he; exact hbirM b hbEq p hp e he
    exact .mutLive hl' hst' hna hpd hpc' hbirM' ih
  | mutDead hd hbt hsk =>
    obtain ⟨β, hβ, hdβ⟩ := hd
    exact .mutDead ⟨β, hβ, (hdead β).mpr hdβ⟩ hbt hsk

theorem ReadAssoc.eq_live_dead_bors {M W W' anc Sv vm vh T}
    (h : ReadAssoc M W anc Sv vm vh T)
    (hlive : ∀ β, W'.isLive β ↔ W.isLive β)
    (hbors : W'.bors = W.bors) :
    ReadAssoc M W' anc Sv vm vh T := by
  induction h with
  | unit => exact .unit
  | nat n => exact .nat n
  | bool b => exact .bool b
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2
  | ref hc hcov =>
    refine .ref hc fun δ e hb hr k hk hreach => ?_
    rw [hbors] at hb
    exact hcov δ e hb hr k hk (hreach.mono_world (fun β => (hlive β).mp))
  | mutSkel hsk => exact .mutSkel hsk

theorem ShareAssoc.eq_live_dead_bors {M W W' Sv vm vh T}
    (h : ShareAssoc M W Sv vm vh T)
    (hlive : ∀ β, W'.isLive β ↔ W.isLive β)
    (hdead : ∀ β, W'.isDead β ↔ W.isDead β)
    (hbors : W'.bors = W.bors) :
    ShareAssoc M W' Sv vm vh T := by
  cases h with
  | shareLive hl hanc hr =>
    exact .shareLive (fun β hβ => (hlive β).mpr (hl β hβ)) hanc (hr.eq_live_dead_bors hlive hbors)
  | shareDead hd hsk =>
    obtain ⟨β, hβ, hdβ⟩ := hd
    exact .shareDead ⟨β, hβ, (hdead β).mpr hdβ⟩ hsk

/-- 7. Frame morphism for in-place mutable update (`exeUpdateRef` / `exeUpdateRefH`). -/
def frameMorph_update {M W R_act R_top L_upd L0 ps ℓ U S_old S_new vmOld vhOld vmNew cvNew wh0}
    (hwf : World.WellFormed M W) (hdisj : Res.Disj R_act R_top)
    (hallL : W.allLive L_upd) (hLsub : LifSubset L0 L_upd)
    (hnoLive : ∀ β ∈ L_upd, ¬R_top.liveLifs β)
    (hmOld : M ℓ = some vmOld)
    (hOld : CellAssoc M S_old vmOld vhOld U)
    (hNew : CellAssoc M S_new vmNew cvNew.toExpr U)
    (hcovNew : LenderCovered M W [] S_new)
    (hnotNewℓ : ¬S_new ℓ)
    (hSnewOwn : LocSub S_new R_act.ownedLocs) (hSnewDir : LocSub S_new R_act.directLocs)
    (hbMut : BorrowAssoc M W none [] LocEmpty (LocUnion (LocSingle ℓ) S_old)
      (fun q => ∃ p ∈ ps, BorPath.Prefix p q) (.mutVal L0 (.refLoc ℓ)) (.mutValH ps L0 (.refVal wh0)) (.mutL L0 (.ref U)))
    (hMutLocs : LocSub (LocUnion (LocSingle ℓ) S_old) R_act.mutLocs)
    (hMutPaths : PathSub (fun q => ∃ p ∈ ps, BorPath.Prefix p q) R_act.mutPaths) :
    FrameMorph M (M.update ℓ vmNew) W (W.appendLifs L_upd (ps.map (fun p => (p, cvNew)))) R_top := by
  let Δ := ps.map (fun p => (p, cvNew))
  let M' := M.update ℓ vmNew
  let W' := W.appendLifs L_upd Δ
  have hℓMut : R_act.mutLocs ℓ := hMutLocs ℓ (Or.inl rfl)
  have hSoldMut : LocSub S_old R_act.mutLocs := fun k hk => hMutLocs k (Or.inr hk)
  have hNew' : CellAssoc M' S_new vmNew cvNew.toExpr U := hNew.frame_update hnotNewℓ vmNew
  have hW'live : ∀ β, W'.isLive β ↔ W.isLive β := fun _ => World.appendLifs_isLive_iff
  have hW'dead : ∀ β, W'.isDead β ↔ W.isDead β := fun _ => World.appendLifs_isDead_iff
  have hW'bors : W'.bors = W.bors := rfl
  have hmut_reach : ∀ δ e, W.bors δ = some e → e.reclaimed = false →
      ∀ k, (LocUnion (LocSingle ℓ) S_old) k → ReachLocW M W e.origMut k →
        ∃ p, (∃ p₀ ∈ ps, BorPath.Prefix p₀ p) ∧ p.root = δ ∧
          PathAtW M W (.base δ) e.origMut p (.refLoc k) := by
    intro δ e hb hr k hk hreach
    rcases hbMut.lender_or_path_sv δ e hb hr trivial k hk hreach with hm | hres
    · cases hm
    · exact hres
  have hmut_live : MutStackValid M W ps L0 (.refLoc ℓ) ∧
      PathCoveredK W none (ps.map BorPath.root ++ []) ps := by
    obtain ⟨_, _, _, hmeq, hheq, _, hlive | hdead⟩ := hbMut.inv_mutL
    · injection hmeq with _ hwm; injection hheq with hps _ _
      subst hwm; subst hps
      exact ⟨hlive.2.1, hlive.2.2.2.1⟩
    · exact False.elim (World.not_live_and_dead (fun α hα => hallL α (hLsub α hα)) hdead.1)
  obtain ⟨hst0, hpc0⟩ := hmut_live
  exact {
      mapOwned := updateOwned ℓ S_old S_new
      mapOwned_empty := fun k => by simp [updateOwned, LocEmpty]
      mapOwned_union := fun S₁ S₂ k => updateOwned_union k
      mapOwned_eq := fun S₁ S₂ h k => by simp only [updateOwned, h k, h ℓ]
      mapOwned_disj := fun S₁ S₂ h1 h2 hd =>
        updateOwned_disj hd (LocDisj.mono hSnewOwn h1 hdisj.owned) (LocDisj.mono hSnewOwn h2 hdisj.owned)
      on_ref := fun S ℓ₀ wh U' hSo hSd hc hcov => by
        have hnotℓ : ¬S ℓ := fun hℓ => hdisj.directMutR ℓ ⟨hSd ℓ hℓ, hℓMut⟩
        have hdisjOld : LocDisj S S_old := LocDisj.mono hSd hSoldMut hdisj.directMutR
        refine ⟨updateOwned_of_not_mem hnotℓ hdisjOld, hc.frame_update hnotℓ vmNew, ?_⟩
        intro δ e hb hr k hk hreach'
        have hreachW := hreach'.mono_world (fun β => (hW'live β).mp)
        rcases hreachW.update_cases with hreachM | ⟨_, hreachNew⟩
        · exact hcov δ e hb hr k hk hreachM
        · have hsn : S_new k := (hNew'.reachLocW_iff W k).mpr hreachNew
          exact False.elim (hdisj.owned k ⟨hSnewOwn k hsn, hSo k hk⟩)
      on_live := fun β H k hliveβ hlβ => by
        have hnm : β ∉ L_upd := fun hm => hnoLive β hm hliveβ
        exact (World.appendLifs_not_mem hnm).trans hlβ
      on_end := fun β H _ hdβ => by
        by_cases hm : β ∈ L_upd
        · simp [World.appendLifs, hm, hdβ]
        · simp [World.appendLifs, hm, hdβ]
      on_withLif := fun β _ huβ => by
        by_cases hm : β ∈ L_upd
        · simp [World.appendLifs, hm, huβ]
        · simp [World.appendLifs, hm, huβ]
      on_mut := fun Sv P _ _ _ _ _ hSv hP hb => by
        have hnotSv : ¬Sv ℓ := fun hℓ => hdisj.mutMut ℓ ⟨hℓMut, hSv ℓ hℓ⟩
        have hdisjNew : LocDisj S_new Sv := LocDisj.mono hSnewDir hSv hdisj.directMutL
        have hup := hb.frame_update_other hwf hnotSv hnotNewℓ hdisjNew hNew
          fun δ e hbor hnr _ hreachℓ => by
            obtain ⟨p, hp, _, hpa⟩ := hmut_reach δ e hbor hnr ℓ (Or.inl rfl) hreachℓ
            exact Or.inr ⟨p, hpa, fun q hq => hdisj.paths p q (hMutPaths p hp) (hP q hq)⟩
        exact ⟨Sv, P, fun _ h => h, fun _ h => h, hup.eq_live_dead_bors hW'live hW'dead hW'bors⟩
      on_share := fun Sv _ _ _ _ hSv hs => by
        have hnotSv : ¬Sv ℓ := fun hℓ => hdisj.mutShareL ℓ ⟨hℓMut, hSv ℓ hℓ⟩
        have hdisjNew : LocDisj S_new Sv := LocDisj.mono hSnewDir hSv hdisj.directShareL
        exact ⟨Sv, fun _ h => h,
          (hs.frame_update_other hnotSv hnotNewℓ hdisjNew hNew).eq_live_dead_bors hW'live hW'dead hW'bors⟩
      on_lend := fun So Sv P δ β om oh T b _ _ hbor hnu hb => by
        have hnu' : W'.lifs β ≠ .unused := by
          by_cases hm : β ∈ L_upd
          · simp only [W', World.appendLifs, hm, ↓reduceIte]
            cases hst : W.lifs β with
            | unused => exact absurd hst hnu
            | live _ _ => simp
            | dead _ => simp
          · simp [W', World.appendLifs, hm, hnu]
        have hdisjNew : LocDisj S_new Sv := fun k ⟨hsn, hvk⟩ => by
          cases hcovNew δ _ hbor rfl k hsn ((hb.reachLocW_iff k).mp hvk)
        refine ⟨hbor, hnu', ?_⟩
        by_cases hmemδ : δ ∈ ps.map BorPath.root
        · rcases List.mem_map.mp hmemδ with ⟨p, hpm, hrot⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpm
          have hi2 : i < L0.length := hst0.1 ▸ hi
          obtain ⟨_, e0, hbor0, hlif0, _, hpath0⟩ := hst0.2.2 i hi hi2
          rw [hrot, hbor] at hbor0; injection hbor0 with hbor0; subst hbor0
          have hβL : β ∈ L_upd := hLsub β ((show β = L0[i] from hlif0) ▸ List.getElem_mem hi2)
          obtain ⟨Hβ, kβ, hlβ⟩ := hallL β hβL
          have hhistEq : W'.histOf β = W.histOf β ++ Δ := World.appendLifs_histOf_live hβL hlβ
          have hpathM : PathAtW M W (.base δ) om (ps[i]'hi) (.refLoc ℓ) := by
            have := hpath0.toPathAtW; rw [hrot] at this; exact this
          have hupd := hb.update_at_path hwf hpathM hmOld hOld hNew hcovNew hdisjNew
          refine ⟨updateOwned ℓ S_old S_new Sv, P, ?_⟩
          rw [hhistEq, restore_append, restore_map_unique hst0.2.1 (List.getElem_mem hi) hrot]
          exact hupd.eq_live_dead_bors hW'live hW'dead hW'bors
        · have hrestEq : restore (W'.histOf β) (.base δ) oh = restore (W.histOf β) (.base δ) oh := by
            by_cases hm : β ∈ L_upd
            · obtain ⟨Hβ, kβ, hlβ⟩ := hallL β hm
              rw [World.appendLifs_histOf_live hm hlβ, restore_append, restore_map_not_mem hmemδ]
            · rw [World.appendLifs_histOf_of_not_mem hm]
          have hnotReach : ∀ k, (LocUnion (LocSingle ℓ) S_old) k → ¬Sv k := by
            intro k hk hvk
            obtain ⟨p, ⟨p₀, hp₀, hpre⟩, hrot, _⟩ := hmut_reach δ _ hbor rfl k hk ((hb.reachLocW_iff k).mp hvk)
            exact hmemδ (List.mem_map.mpr ⟨p₀, hp₀, hpre.root_eq.trans hrot⟩)
          have hnotSv : ¬Sv ℓ := hnotReach ℓ (Or.inl rfl)
          have hnotSo : ¬So ℓ := fun h => hnotSv (hb.so_sub_sv ℓ h)
          have hdisjOldSv : LocDisj Sv S_old := fun k ⟨hvk, hok⟩ => hnotReach k (Or.inr hok) hvk
          have hdisjOldSo : LocDisj So S_old := LocDisj.mono hb.so_sub_sv (fun _ h => h) hdisjOldSv
          have hup := hb.frame_update_other hwf hnotSv hnotNewℓ hdisjNew hNew
            fun δ' e' hbor' hnr' _ hreachℓ => by
              obtain ⟨p, ⟨p₀, hp₀, hpre⟩, _, hpa⟩ := hmut_reach δ' e' hbor' hnr' ℓ (Or.inl rfl) hreachℓ
              refine Or.inr ⟨p, hpa, fun q hq => ?_⟩
              by_contra hni
              have hni0 : ¬BorPath.Indep p₀ q := BorPath.not_indep_of_prefix_left hpre hni
              have hqOrig : ReachPathW W oh q :=
                (ReachPathW.restore_iff W (W.histOf β) (.base δ) oh q).mp ((hb.reachPathW_iff q).mp hq)
              have hm' := hpc0 δ _ hbor rfl trivial p₀ hp₀ q hqOrig hni0
              simp only [List.append_nil] at hm'
              exact hmemδ hm'
          refine ⟨Sv, P, ?_⟩
          rw [hrestEq]
          exact (hup.eq_sets (fun k => (updateOwned_of_not_mem hnotSo hdisjOldSo k).symm)
            (fun _ => Iff.rfl) (fun _ => Iff.rfl)).eq_live_dead_bors hW'live hW'dead hW'bors
      on_hist := fun L R Hacc _ _ hok p cv hmem => by
        obtain ⟨hbn, hokp⟩ := hok p cv hmem
        exact ⟨hbn, fun δ e hb hr q hq hni =>
          hokp δ e hb hr q (hq.mono_world (fun β => (hW'live β).mp)) hni⟩
  }

/-! #### Top-Level Frame Lemmas for `ExprAssoc` and `BOAssoc` -/

theorem ExprAssoc.frame_alloc {M W Γ R em eh T ℓ vm}
    (hwf : World.WellFormed M W) (hfresh : M ℓ = none) (h : ExprAssoc M W Γ R em eh T) :
    ExprAssoc (M.update ℓ vm) W Γ R em eh T := by
  simpa [frameMorph_alloc, Res.withOwned_self] using
    exprAssoc_mapFrame (frameMorph_alloc hwf hfresh) h (Res.Sub.refl R)

theorem BOAssoc.frame_alloc {M W L R Hpre Hacc em eh T ℓ vm}
    (hwf : World.WellFormed M W) (hfresh : M ℓ = none) (h : BOAssoc M W L R Hpre Hacc em eh T) :
    BOAssoc (M.update ℓ vm) W L R Hpre Hacc em eh T := by
  simpa [frameMorph_alloc, Res.withOwned_self] using
    boAssoc_mapFrame (frameMorph_alloc hwf hfresh) h (Res.Sub.refl R)

theorem ExprAssoc.frame_free {M W Γ R_act R em eh T ℓ}
    (hdisj : Res.Disj R_act R) (hactOwn : R_act.ownedLocs ℓ) (hactDir : R_act.directLocs ℓ)
    (hcovℓ : LenderCovered M W [] (LocSingle ℓ)) (h : ExprAssoc M W Γ R em eh T) :
    ExprAssoc (M.erase ℓ) W Γ R em eh T := by
  simpa [frameMorph_free, Res.withOwned_self] using
    exprAssoc_mapFrame (frameMorph_free hdisj hactOwn hactDir hcovℓ) h (Res.Sub.refl R)

theorem BOAssoc.frame_free {M W L R_act R Hpre Hacc em eh T ℓ}
    (hdisj : Res.Disj R_act R) (hactOwn : R_act.ownedLocs ℓ) (hactDir : R_act.directLocs ℓ)
    (hcovℓ : LenderCovered M W [] (LocSingle ℓ)) (h : BOAssoc M W L R Hpre Hacc em eh T) :
    BOAssoc (M.erase ℓ) W L R Hpre Hacc em eh T := by
  simpa [frameMorph_free, Res.withOwned_self] using
    boAssoc_mapFrame (frameMorph_free hdisj hactOwn hactDir hcovℓ) h (Res.Sub.refl R)

theorem ExprAssoc.frame_newLif {M W Γ R_act R em eh T α}
    (hwf : World.WellFormed M W) (hdisj : Res.Disj R_act R)
    (hu : W.lifs α = .unused) (hactFut : R_act.futureLifs α) (h : ExprAssoc M W Γ R em eh T) :
    ExprAssoc M (W.setLif α (.live [] 0)) Γ R em eh T := by
  simpa [frameMorph_newLif, Res.withOwned_self] using
    exprAssoc_mapFrame (frameMorph_newLif hwf hdisj hu hactFut) h (Res.Sub.refl R)

theorem BOAssoc.frame_newLif {M W L R_act R Hpre Hacc em eh T α}
    (hwf : World.WellFormed M W) (hdisj : Res.Disj R_act R)
    (hu : W.lifs α = .unused) (hactFut : R_act.futureLifs α) (h : BOAssoc M W L R Hpre Hacc em eh T) :
    BOAssoc M (W.setLif α (.live [] 0)) L R Hpre Hacc em eh T := by
  simpa [frameMorph_newLif, Res.withOwned_self] using
    boAssoc_mapFrame (frameMorph_newLif hwf hdisj hu hactFut) h (Res.Sub.refl R)

theorem ExprAssoc.frame_endLif {M W Γ R_act R em eh T α H Htot k}
    (hdisj : Res.Disj R_act R) (hl : W.lifs α = .live Htot k) (heqH : HistEquiv Htot H)
    (hactLive : R_act.liveLifs α) (h : ExprAssoc M W Γ R em eh T) :
    ExprAssoc M (W.setLif α (.dead H)) Γ R em eh T := by
  simpa [frameMorph_endLif, Res.withOwned_self] using
    exprAssoc_mapFrame (frameMorph_endLif hdisj hl heqH hactLive) h (Res.Sub.refl R)

theorem BOAssoc.frame_endLif {M W L R_act R Hpre Hacc em eh T α H Htot k}
    (hdisj : Res.Disj R_act R) (hl : W.lifs α = .live Htot k) (heqH : HistEquiv Htot H)
    (hactLive : R_act.liveLifs α) (h : BOAssoc M W L R Hpre Hacc em eh T) :
    BOAssoc M (W.setLif α (.dead H)) L R Hpre Hacc em eh T := by
  simpa [frameMorph_endLif, Res.withOwned_self] using
    boAssoc_mapFrame (frameMorph_endLif hdisj hl heqH hactLive) h (Res.Sub.refl R)

theorem ExprAssoc.frame_borrow {M W Γ R_act R em eh T α H k So_new Sv_new P_new vm vh Tb}
    (hwf : World.WellFormed M W) (hdisj : Res.Disj R_act R)
    (hl : W.lifs α = .live H k) (hactLive : R_act.liveLifs α)
    (hbNew : BorrowAssoc M W none [] So_new Sv_new P_new vm vh Tb)
    (hSvSub : LocSub Sv_new (LocUnion (fun loc => R_act.ownedLocs loc ∧ R_act.directLocs loc) R_act.mutLocs))
    (hPSub : PathSub P_new R_act.mutPaths) (h : ExprAssoc M W Γ R em eh T) :
    ExprAssoc M ((W.setLif α (.live H (k + 1))).addBor ⟨α, k⟩ ⟨α, vm, vh, Tb, false, W.nextBirth⟩)
      Γ R em eh T := by
  simpa [frameMorph_borrow, Res.withOwned_self] using
    exprAssoc_mapFrame (frameMorph_borrow hwf hdisj hl hactLive hbNew hSvSub hPSub) h (Res.Sub.refl R)

theorem BOAssoc.frame_borrow {M W L R_act R Hpre Hacc em eh T α H k So_new Sv_new P_new vm vh Tb}
    (hwf : World.WellFormed M W) (hdisj : Res.Disj R_act R)
    (hl : W.lifs α = .live H k) (hactLive : R_act.liveLifs α)
    (hbNew : BorrowAssoc M W none [] So_new Sv_new P_new vm vh Tb)
    (hSvSub : LocSub Sv_new (LocUnion (fun loc => R_act.ownedLocs loc ∧ R_act.directLocs loc) R_act.mutLocs))
    (hPSub : PathSub P_new R_act.mutPaths) (h : BOAssoc M W L R Hpre Hacc em eh T) :
    BOAssoc M ((W.setLif α (.live H (k + 1))).addBor ⟨α, k⟩ ⟨α, vm, vh, Tb, false, W.nextBirth⟩)
      L R Hpre Hacc em eh T := by
  simpa [frameMorph_borrow, Res.withOwned_self] using
    boAssoc_mapFrame (frameMorph_borrow hwf hdisj hl hactLive hbNew hSvSub hPSub) h (Res.Sub.refl R)

theorem ExprAssoc.frame_reclaim {M W Γ R_act R em eh T δ entry}
    (hwf : World.WellFormed M W) (hdisj : Res.Disj R_act R)
    (hbor : W.bors δ = some entry) (hdead : W.isDead entry.lif) (hactLend : R_act.lendIds δ)
    (h : ExprAssoc M W Γ R em eh T) :
    ExprAssoc M (W.setBor δ { entry with reclaimed := true }) Γ R em eh T := by
  simpa [frameMorph_reclaim, Res.withOwned_self] using
    exprAssoc_mapFrame (frameMorph_reclaim hwf hdisj hbor hdead hactLend) h (Res.Sub.refl R)

theorem BOAssoc.frame_reclaim {M W L R_act R Hpre Hacc em eh T δ entry}
    (hwf : World.WellFormed M W) (hdisj : Res.Disj R_act R)
    (hbor : W.bors δ = some entry) (hdead : W.isDead entry.lif) (hactLend : R_act.lendIds δ)
    (h : BOAssoc M W L R Hpre Hacc em eh T) :
    BOAssoc M (W.setBor δ { entry with reclaimed := true }) L R Hpre Hacc em eh T := by
  simpa [frameMorph_reclaim, Res.withOwned_self] using
    boAssoc_mapFrame (frameMorph_reclaim hwf hdisj hbor hdead hactLend) h (Res.Sub.refl R)

theorem ExprAssoc.frame_update {M W Γ R_act R em eh T L_upd L0 ps ℓ U S_old S_new vmOld vhOld vmNew cvNew wh0}
    (hwf : World.WellFormed M W) (hdisj : Res.Disj R_act R)
    (hallL : W.allLive L_upd) (hLsub : LifSubset L0 L_upd)
    (hnoLive : ∀ β ∈ L_upd, ¬R.liveLifs β)
    (hmOld : M ℓ = some vmOld) (hOld : CellAssoc M S_old vmOld vhOld U)
    (hNew : CellAssoc M S_new vmNew cvNew.toExpr U)
    (hcovNew : LenderCovered M W [] S_new) (hnotNewℓ : ¬S_new ℓ)
    (hSnewOwn : LocSub S_new R_act.ownedLocs) (hSnewDir : LocSub S_new R_act.directLocs)
    (hbMut : BorrowAssoc M W none [] LocEmpty (LocUnion (LocSingle ℓ) S_old)
      (fun q => ∃ p ∈ ps, BorPath.Prefix p q) (.mutVal L0 (.refLoc ℓ)) (.mutValH ps L0 (.refVal wh0)) (.mutL L0 (.ref U)))
    (hMutLocs : LocSub (LocUnion (LocSingle ℓ) S_old) R_act.mutLocs)
    (hMutPaths : PathSub (fun q => ∃ p ∈ ps, BorPath.Prefix p q) R_act.mutPaths)
    (h : ExprAssoc M W Γ R em eh T) :
    ExprAssoc (M.update ℓ vmNew) (W.appendLifs L_upd (ps.map (fun p => (p, cvNew))))
      Γ (R.withOwned (updateOwned ℓ S_old S_new R.ownedLocs)) em eh T := by
  simpa [frameMorph_update] using
    exprAssoc_mapFrame (frameMorph_update hwf hdisj hallL hLsub hnoLive hmOld hOld hNew hcovNew hnotNewℓ
      hSnewOwn hSnewDir hbMut hMutLocs hMutPaths) h (Res.Sub.refl R)

theorem BOAssoc.frame_update {M W L R_act R Hpre Hacc em eh T L_upd L0 ps ℓ U S_old S_new vmOld vhOld vmNew cvNew wh0}
    (hwf : World.WellFormed M W) (hdisj : Res.Disj R_act R)
    (hallL : W.allLive L_upd) (hLsub : LifSubset L0 L_upd)
    (hnoLive : ∀ β ∈ L_upd, ¬R.liveLifs β)
    (hmOld : M ℓ = some vmOld) (hOld : CellAssoc M S_old vmOld vhOld U)
    (hNew : CellAssoc M S_new vmNew cvNew.toExpr U)
    (hcovNew : LenderCovered M W [] S_new) (hnotNewℓ : ¬S_new ℓ)
    (hSnewOwn : LocSub S_new R_act.ownedLocs) (hSnewDir : LocSub S_new R_act.directLocs)
    (hbMut : BorrowAssoc M W none [] LocEmpty (LocUnion (LocSingle ℓ) S_old)
      (fun q => ∃ p ∈ ps, BorPath.Prefix p q) (.mutVal L0 (.refLoc ℓ)) (.mutValH ps L0 (.refVal wh0)) (.mutL L0 (.ref U)))
    (hMutLocs : LocSub (LocUnion (LocSingle ℓ) S_old) R_act.mutLocs)
    (hMutPaths : PathSub (fun q => ∃ p ∈ ps, BorPath.Prefix p q) R_act.mutPaths)
    (h : BOAssoc M W L R Hpre Hacc em eh T) :
    BOAssoc (M.update ℓ vmNew) (W.appendLifs L_upd (ps.map (fun p => (p, cvNew))))
      L (R.withOwned (updateOwned ℓ S_old S_new R.ownedLocs)) Hpre Hacc em eh T := by
  simpa [frameMorph_update] using
    boAssoc_mapFrame (frameMorph_update hwf hdisj hallL hLsub hnoLive hmOld hOld hNew hcovNew hnotNewℓ
      hSnewOwn hSnewDir hbMut hMutLocs hMutPaths) h (Res.Sub.refl R)

/-! #### Part 8.3c: Footprint Clipping, Dead-Borrow Avoidance, Leaf Borrow Lemmas, and `StepEffect` -/

/-- Clip non-ownership resource bounds of `R` to the live support of `(M, W)`. -/
def Res.clip (M : Heap) (W : World) (R : Res) : Res where
  ownedLocs := R.ownedLocs
  directLocs := fun k => R.directLocs k ∧ R.ownedLocs k ∧ M k ≠ none
  mutLocs := fun k => R.mutLocs k ∧ M k ≠ none
  shareLocs := fun k => R.shareLocs k ∧ M k ≠ none
  mutPaths := fun q => R.mutPaths q ∧ W.bors q.root ≠ none
  histPaths := fun q => R.histPaths q ∧ W.bors q.root ≠ none
  liveLifs := fun α => R.liveLifs α ∧ W.lifs α ≠ .unused
  futureLifs := fun α => R.futureLifs α ∧ W.lifs α = .unused
  lendIds := fun δ => R.lendIds δ ∧ W.bors δ ≠ none
  endLifs := fun α => R.endLifs α ∧ W.isDead α

theorem Res.clip_weak (M : Heap) (W : World) (R : Res) : Res.Weak (R.clip M W) R where
  owned := fun _ => Iff.rfl
  direct := fun _ h => h.1
  mutL := fun _ h => h.1
  shareL := fun _ h => h.1
  paths := fun _ h => h.1
  hists := fun _ h => h.1
  live := fun _ h => h.1
  future := fun _ h => h.1
  lends := fun _ h => h.1
  ends := fun _ h => h.1

theorem Res.clip_weak_mono {M W R₁ R₂} (hw : Res.Weak R₁ R₂) :
    Res.Weak (R₁.clip M W) (R₂.clip M W) where
  owned := hw.owned
  direct := fun k ⟨hd, ho, hm⟩ => ⟨hw.direct k hd, (hw.owned k).mp ho, hm⟩
  mutL := fun k ⟨h, hm⟩ => ⟨hw.mutL k h, hm⟩
  shareL := fun k ⟨h, hm⟩ => ⟨hw.shareL k h, hm⟩
  paths := fun q ⟨h, hb⟩ => ⟨hw.paths q h, hb⟩
  hists := fun q ⟨h, hb⟩ => ⟨hw.hists q h, hb⟩
  live := fun α ⟨h, hu⟩ => ⟨hw.live α h, hu⟩
  future := fun α ⟨h, hu⟩ => ⟨hw.future α h, hu⟩
  lends := fun δ ⟨h, hb⟩ => ⟨hw.lends δ h, hb⟩
  ends := fun α ⟨h, hd⟩ => ⟨hw.ends α h, hd⟩

theorem Res.clip_union_weak (M : Heap) (W : World) (R₁ R₂ : Res) :
    Res.Weak (Res.union (R₁.clip M W) (R₂.clip M W)) ((Res.union R₁ R₂).clip M W) where
  owned := fun _ => Iff.rfl
  direct := fun _ h => h.elim (fun ⟨d, o, m⟩ => ⟨Or.inl d, Or.inl o, m⟩)
                              (fun ⟨d, o, m⟩ => ⟨Or.inr d, Or.inr o, m⟩)
  mutL := fun _ h => h.elim (fun ⟨a, m⟩ => ⟨Or.inl a, m⟩) (fun ⟨b, m⟩ => ⟨Or.inr b, m⟩)
  shareL := fun _ h => h.elim (fun ⟨a, m⟩ => ⟨Or.inl a, m⟩) (fun ⟨b, m⟩ => ⟨Or.inr b, m⟩)
  paths := fun _ h => h.elim (fun ⟨a, b⟩ => ⟨Or.inl a, b⟩) (fun ⟨a, b⟩ => ⟨Or.inr a, b⟩)
  hists := fun _ h => h.elim (fun ⟨a, b⟩ => ⟨Or.inl a, b⟩) (fun ⟨a, b⟩ => ⟨Or.inr a, b⟩)
  live := fun _ h => h.elim (fun ⟨a, b⟩ => ⟨Or.inl a, b⟩) (fun ⟨a, b⟩ => ⟨Or.inr a, b⟩)
  future := fun _ h => h.elim (fun ⟨a, b⟩ => ⟨Or.inl a, b⟩) (fun ⟨a, b⟩ => ⟨Or.inr a, b⟩)
  lends := fun _ h => h.elim (fun ⟨a, b⟩ => ⟨Or.inl a, b⟩) (fun ⟨a, b⟩ => ⟨Or.inr a, b⟩)
  ends := fun _ h => h.elim (fun ⟨a, b⟩ => ⟨Or.inl a, b⟩) (fun ⟨a, b⟩ => ⟨Or.inr a, b⟩)

private theorem Res.clip_empty_weak (M : Heap) (W : World) :
    Res.Weak Res.empty (Res.empty.clip M W) where
  owned := fun _ => Iff.rfl
  direct := fun _ h => False.elim h
  mutL := fun _ h => False.elim h
  shareL := fun _ h => False.elim h
  paths := fun _ h => False.elim h
  hists := fun _ h => False.elim h
  live := fun _ h => False.elim h
  future := fun _ h => False.elim h
  lends := fun _ h => False.elim h
  ends := fun _ h => False.elim h

private theorem histOk_clip {M W L R Hacc} (hwf : World.WellFormed M W)
    (hok : HistOk W L R Hacc) : HistOk W L (R.clip M W) Hacc := by
  intro p cv hm
  obtain ⟨hbn, hp⟩ := hok p cv hm
  refine ⟨hbn, fun δ e hbor hr q hq hni => ?_⟩
  rcases hp δ e hbor hr q hq hni with hL | hR
  · exact Or.inl hL
  · exact Or.inr ⟨hR, (hwf.1 δ e hbor).2.2.1⟩

private theorem histIn_clip {M W L R Hacc} (hin : HistIn Hacc R.histPaths)
    (hok : HistOk W L R Hacc) : HistIn Hacc (R.clip M W).histPaths :=
  fun e hm => ⟨hin e hm, (hok e.1 e.2 hm).1⟩

mutual

/-- Tightening any `ExprAssoc` derivation clips all non-ownership bounds to the live support of `(M, W)`. -/
theorem ExprAssoc.clip {M W Γ R em eh T} (hwf : World.WellFormed M W)
    (h : ExprAssoc M W Γ R em eh T) : ExprAssoc M W Γ (R.clip M W) em eh T := by
  match h with
  | .weak hw h' => exact .weak (Res.clip_weak_mono hw) (h'.clip hwf)
  | .var hl => exact .weak (Res.clip_empty_weak M W) (.var hl)
  | .unit he => exact .weak (Res.clip_empty_weak M W) (.unit he)
  | .nat n he => exact .weak (Res.clip_empty_weak M W) (.nat n he)
  | .bool b he => exact .weak (Res.clip_empty_weak M W) (.bool b he)
  | .add hsp hd h1 h2 =>
    exact .weak (Res.clip_union_weak M W _ _)
      (.add hsp (hd.mono (Res.clip_weak M W _) (Res.clip_weak M W _)) (h1.clip hwf) (h2.clip hwf))
  | .pair hsp hd h1 h2 =>
    exact .weak (Res.clip_union_weak M W _ _)
      (.pair hsp (hd.mono (Res.clip_weak M W _) (Res.clip_weak M W _)) (h1.clip hwf) (h2.clip hwf))
  | .letIn hsp hd h1 h2 =>
    exact .weak (Res.clip_union_weak M W _ _)
      (.letIn hsp (hd.mono (Res.clip_weak M W _) (Res.clip_weak M W _)) (h1.clip hwf) (h2.clip hwf))
  | .letPair hsp hd h1 h2 =>
    exact .weak (Res.clip_union_weak M W _ _)
      (.letPair hsp (hd.mono (Res.clip_weak M W _) (Res.clip_weak M W _)) (h1.clip hwf) (h2.clip hwf))
  | .par hsp hd h1 h2 =>
    exact .weak (Res.clip_union_weak M W _ _)
      (.par hsp (hd.mono (Res.clip_weak M W _) (Res.clip_weak M W _)) (h1.clip hwf) (h2.clip hwf))
  | .newRef hct h1 => exact .newRef hct (h1.clip hwf)
  | .freeRef h1 => exact .freeRef (h1.clip hwf)
  | .withLifetime (R := R₀) α hu hnf hbody =>
    refine .weak ?_ (.withLifetime (R := R₀.clip M W) α hu (fun h => hnf h.1) (hbody.clip hwf))
    exact ⟨fun _ => Iff.rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
      fun _ h => h, fun β h => h.elim (fun heq => ⟨Or.inl heq, heq ▸ hu⟩) (fun ⟨hb, hbu⟩ => ⟨Or.inr hb, hbu⟩),
      fun _ h => h, fun _ h => h⟩
  | .endLifetime h1 => exact .endLifetime (h1.clip hwf)
  | .reclaim hsp hd h1 h2 =>
    exact .weak (Res.clip_union_weak M W _ _)
      (.reclaim hsp (hd.mono (Res.clip_weak M W _) (Res.clip_weak M W _)) (h1.clip hwf) (h2.clip hwf))
  | .borrow hsp hd hbt h1 h2 =>
    exact .weak (Res.clip_union_weak M W _ _)
      (.borrow hsp (hd.mono (Res.clip_weak M W _) (Res.clip_weak M W _)) hbt (h1.clip hwf) (h2.clip hwf))
  | .joinMut h1 => exact .joinMut (h1.clip hwf)
  | .dropMut h1 => exact .dropMut (h1.clip hwf)
  | .share h1 => exact .share (h1.clip hwf)
  | .copyShare h1 => exact .copyShare (h1.clip hwf)
  | .dropShare h1 => exact .dropShare (h1.clip hwf)
  | .copyValMut hbt h1 => exact .copyValMut hbt (h1.clip hwf)
  | .copyValShare hbt h1 => exact .copyValShare hbt (h1.clip hwf)
  | .splitMut h1 => exact .splitMut (h1.clip hwf)
  | .splitShare h1 => exact .splitShare (h1.clip hwf)
  | .execBO hsp hd h1 h2 =>
    exact .weak (Res.clip_union_weak M W _ _)
      (.execBO hsp (hd.mono (Res.clip_weak M W _) (Res.clip_weak M W _)) (h1.clip hwf) (h2.clip hwf))
  | .pureBO h1 => exact .pureBO (h1.clip hwf)
  | .bindBO hsp hd h1 h2 =>
    exact .weak (Res.clip_union_weak M W _ _)
      (.bindBO hsp (hd.mono (Res.clip_weak M W _) (Res.clip_weak M W _)) (h1.clip hwf) (h2.clip hwf))
  | .sexecBO hsp hd h1 h2 =>
    exact .weak (Res.clip_union_weak M W _ _)
      (.sexecBO hsp (hd.mono (Res.clip_weak M W _) (Res.clip_weak M W _)) (h1.clip hwf) (h2.clip hwf))
  | .parBO hsp hd h1 h2 =>
    exact .weak (Res.clip_union_weak M W _ _)
      (.parBO hsp (hd.mono (Res.clip_weak M W _) (Res.clip_weak M W _)) (h1.clip hwf) (h2.clip hwf))
  | .derefMut hss h1 => exact .derefMut hss (h1.clip hwf)
  | .derefShare hss h1 => exact .derefShare hss (h1.clip hwf)
  | .readMut hbt hss h1 => exact .readMut hbt hss (h1.clip hwf)
  | .updateRef hsp hd hss h1 h2 =>
    exact .weak (Res.clip_union_weak M W _ _)
      (.updateRef hsp (hd.mono (Res.clip_weak M W _) (Res.clip_weak M W _)) hss (h1.clip hwf) (h2.clip hwf))
  | .refVal he hc hcov =>
    refine .weak ?_ (.refVal he hc hcov)
    exact ⟨fun _ => Iff.rfl, fun k hk => ⟨hk, hk, by obtain ⟨w, hw⟩ := hc.in_dom k hk; simp [hw]⟩,
      fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
      fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
      fun _ h => False.elim h, fun _ h => False.elim h⟩
  | .nowVal he hl heq =>
    refine .weak ?_ (.nowVal he hl heq)
    exact ⟨fun _ => Iff.rfl, fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
      fun _ h => False.elim h, fun _ h => False.elim h,
      fun β h => ⟨h, by subst h; simp [hl]⟩, fun _ h => False.elim h,
      fun _ h => False.elim h, fun _ h => False.elim h⟩
  | .endVal he hd heq =>
    refine .weak ?_ (.endVal he hd heq)
    exact ⟨fun _ => Iff.rfl, fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
      fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
      fun _ h => False.elim h, fun _ h => False.elim h, fun β h => ⟨h, by subst h; exact ⟨_, hd⟩⟩⟩
  | .mutVal he hb =>
    refine .weak ?_ (.mutVal he hb)
    exact ⟨fun _ => Iff.rfl, fun _ h => False.elim h, fun k hk => ⟨hk, hb.in_dom k hk⟩,
      fun _ h => False.elim h, fun q hq => ⟨hq, hb.paths_in_bors q hq⟩,
      fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
      fun _ h => False.elim h, fun _ h => False.elim h⟩
  | .shareVal he hs =>
    refine .weak ?_ (.shareVal he hs)
    exact ⟨fun _ => Iff.rfl, fun _ h => False.elim h, fun _ h => False.elim h,
      fun k hk => ⟨hk, hs.in_dom k hk⟩, fun _ h => False.elim h, fun _ h => False.elim h,
      fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h⟩
  | .lendVal he hbor hnu hm hh hcm hch hb =>
    refine .weak ?_ (.lendVal he hbor hnu hm hh hcm hch hb)
    exact ⟨fun _ => Iff.rfl, fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
      fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
      fun δ' h => ⟨h, by subst h; simp [hbor]⟩, fun _ h => False.elim h⟩
  | .execCont (R := R₀) he hl heq hnl hbo =>
    refine .weak ?_ (.execCont (R := R₀.clip M W) he hl heq (fun h => hnl h.1) (hbo.clip hwf))
    exact ⟨fun _ => Iff.rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
      fun β h => h.elim (fun heq => ⟨Or.inl heq, by subst heq; simp [hl]⟩) (fun ⟨hb, hbu⟩ => ⟨Or.inr hb, hbu⟩),
      fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem BOAssoc.clip {M W L R Hpre Hacc em eh T} (hwf : World.WellFormed M W)
    (h : BOAssoc M W L R Hpre Hacc em eh T) : BOAssoc M W L (R.clip M W) Hpre Hacc em eh T := by
  match h with
  | .weak hw h' => exact .weak (Res.clip_weak_mono hw) (h'.clip hwf)
  | .done hvm hvh hin hok he =>
    exact .done hvm hvh (histIn_clip hin hok) (histOk_clip hwf hok) (he.clip hwf)
  | .exe hin hok he =>
    exact .exe (histIn_clip hin hok) (histOk_clip hwf hok) (he.clip hwf)
  | .bind hd hw hin hok h1 h2 =>
    exact .bind (hd.mono (Res.clip_weak M W _) (Res.clip_weak M W _))
      ((Res.clip_union_weak M W _ _).trans (Res.clip_weak_mono hw))
      (histIn_clip hin hok) (histOk_clip hwf hok) (h1.clip hwf) (h2.clip hwf)
  | .sexec (R := R₀) hl heq hnl hw hin hok h1 =>
    refine .sexec (R := R₀.clip M W) hl heq (fun h => hnl h.1) ?_
      (histIn_clip hin hok) (histOk_clip hwf hok) (h1.clip hwf)
    refine Res.Weak.trans ?_ (Res.clip_weak_mono hw)
    exact ⟨fun _ => Iff.rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
      fun β h => h.elim (fun heq => ⟨Or.inl heq, by subst heq; simp [hl]⟩) (fun ⟨hb, hbu⟩ => ⟨Or.inr hb, hbu⟩),
      fun _ h => h, fun _ h => h, fun _ h => h⟩
  | .par hd hw hin hok h1 h2 =>
    exact .par (hd.mono (Res.clip_weak M W _) (Res.clip_weak M W _))
      ((Res.clip_union_weak M W _ _).trans (Res.clip_weak_mono hw))
      (histIn_clip hin hok) (histOk_clip hwf hok) (h1.clip hwf) (h2.clip hwf)

end

mutual

/-- Every location owned by an `ExprAssoc` derivation is allocated in `M`. -/
theorem ExprAssoc.owned_in_dom {M W Γ R em eh T} (h : ExprAssoc M W Γ R em eh T) :
    ∀ k, R.ownedLocs k → M k ≠ none := by
  match h with
  | .weak hw h' => intro k hk; exact h'.owned_in_dom k ((hw.owned k).mpr hk)
  | .var _ | .unit _ | .nat _ _ | .bool _ _ | .nowVal _ _ _ | .endVal _ _ _
  | .mutVal _ _ | .shareVal _ _ => intro _ hk; exact False.elim hk
  | .add _ _ h1 h2 | .pair _ _ h1 h2 | .letIn _ _ h1 h2 | .letPair _ _ h1 h2
  | .par _ _ h1 h2 | .reclaim _ _ h1 h2 | .borrow _ _ _ h1 h2 | .execBO _ _ h1 h2
  | .bindBO _ _ h1 h2 | .sexecBO _ _ h1 h2 | .parBO _ _ h1 h2 | .updateRef _ _ _ h1 h2 =>
    intro k hk; rcases hk with hk1 | hk2
    · exact h1.owned_in_dom k hk1
    · exact h2.owned_in_dom k hk2
  | .newRef _ h1 | .freeRef h1 | .withLifetime _ _ _ h1 | .endLifetime h1 | .joinMut h1
  | .dropMut h1 | .share h1 | .copyShare h1 | .dropShare h1 | .copyValMut _ h1
  | .copyValShare _ h1 | .splitMut h1 | .splitShare h1 | .pureBO h1 | .derefMut _ h1
  | .derefShare _ h1 | .readMut _ _ h1 => exact h1.owned_in_dom
  | .refVal _ hc _ => intro k hk; obtain ⟨w, hw⟩ := hc.in_dom k hk; simp [hw]
  | .lendVal _ _ _ _ _ _ _ hb => intro k hk; exact hb.in_dom k (hb.so_sub_sv k hk)
  | .execCont _ _ _ _ hbo => exact hbo.owned_in_dom

theorem BOAssoc.owned_in_dom {M W L R Hpre Hacc em eh T} (h : BOAssoc M W L R Hpre Hacc em eh T) :
    ∀ k, R.ownedLocs k → M k ≠ none := by
  match h with
  | .weak hw h' => intro k hk; exact h'.owned_in_dom k ((hw.owned k).mpr hk)
  | .done _ _ _ _ he | .exe _ _ he => exact he.owned_in_dom
  | .bind _ hw _ _ h1 h2 =>
    intro k hk; rcases (hw.owned k).mpr hk with hk1 | hk2
    · exact h1.owned_in_dom k hk1
    · exact h2.owned_in_dom k hk2
  | .sexec _ _ _ hw _ _ h1 => intro k hk; exact h1.owned_in_dom k ((hw.owned k).mpr hk)
  | .par _ hw _ _ h1 h2 =>
    intro k hk; rcases (hw.owned k).mpr hk with hk1 | hk2
    · exact h1.owned_in_dom k hk1
    · exact h2.owned_in_dom k hk2

end

/-- Every entry in `Hacc` of a `BOAssoc` derivation lies in `R.histPaths`. -/
theorem BOAssoc.histIn {M W L R Hpre Hacc em eh T} (h : BOAssoc M W L R Hpre Hacc em eh T) :
    HistIn Hacc R.histPaths := by
  match h with
  | .weak hw h' => exact h'.histIn.mono hw.hists
  | .done _ _ hin _ _ => exact hin
  | .exe hin _ _ => exact hin
  | .bind _ hw hin _ h1 _ => exact HistIn.append hin (h1.histIn.mono (fun p hp => hw.hists p (Or.inl hp)))
  | .sexec _ _ _ hw hin _ h1 => exact HistIn.append hin (h1.histIn.mono hw.hists)
  | .par _ hw hin _ h1 h2 =>
    exact HistIn.append hin (HistIn.append (h1.histIn.mono (fun p hp => hw.hists p (Or.inl hp)))
      (h2.histIn.mono (fun p hp => hw.hists p (Or.inr hp))))

/-- Every entry in `Hacc` of a `BOAssoc` derivation satisfies `WrittenPathOk W L R`. -/
theorem BOAssoc.histOk {M W L R Hpre Hacc em eh T} (h : BOAssoc M W L R Hpre Hacc em eh T) :
    HistOk W L R Hacc := by
  match h with
  | .weak hw h' =>
    intro p cv hm; obtain ⟨hbn, hp⟩ := h'.histOk p cv hm
    exact ⟨hbn, fun δ e hbor hr q hq hni => (hp δ e hbor hr q hq hni).imp_right (hw.live _)⟩
  | .done _ _ _ hok _ => exact hok
  | .exe _ hok _ => exact hok
  | .bind _ hw _ hok h1 _ =>
    intro p cv hm; rcases List.mem_append.mp hm with h1' | h2'
    · exact hok p cv h1'
    · obtain ⟨hbn, hp⟩ := h1.histOk p cv h2'
      exact ⟨hbn, fun δ e hbor hr q hq hni =>
        (hp δ e hbor hr q hq hni).imp_right (fun hR => hw.live _ (Or.inl hR))⟩
  | .sexec _ _ _ hw _ hok h1 =>
    intro p cv hm; rcases List.mem_append.mp hm with h1' | h2'
    · exact hok p cv h1'
    · obtain ⟨hbn, hp⟩ := h1.histOk p cv h2'
      refine ⟨hbn, fun δ e hbor hr q hq hni => ?_⟩
      rcases hp δ e hbor hr q hq hni with hL | hR
      · rcases List.mem_cons.mp hL with heq | hL'
        · exact Or.inr (hw.live _ (Or.inl heq))
        · exact Or.inl hL'
      · exact Or.inr (hw.live _ (Or.inr hR))
  | .par _ hw _ hok h1 h2 =>
    intro p cv hm; rcases List.mem_append.mp hm with h1' | h23
    · exact hok p cv h1'
    · rcases List.mem_append.mp h23 with h2' | h3'
      · obtain ⟨hbn, hp⟩ := h1.histOk p cv h2'
        exact ⟨hbn, fun δ e hbor hr q hq hni =>
          (hp δ e hbor hr q hq hni).imp_right (fun hR => hw.live _ (Or.inl hR))⟩
      · obtain ⟨hbn, hp⟩ := h2.histOk p cv h3'
        exact ⟨hbn, fun δ e hbor hr q hq hni =>
          (hp δ e hbor hr q hq hni).imp_right (fun hR => hw.live _ (Or.inr hR))⟩

private theorem BOAssoc.inv_done_aux {M W L R Hpre Hacc em eh T}
    (h : BOAssoc M W L R Hpre Hacc em eh T) :
    ∀ vm, em = .doneVal vm →
    ∃ vh, eh = .doneValH (Hpre ++ Hacc) vh ∧ IsVal vm ∧ IsVal vh ∧
      HistIn Hacc R.histPaths ∧ HistOk W L R Hacc ∧ ExprAssoc M W [] R vm vh T := by
  match h with
  | .weak hw h' =>
    intro vm hem
    obtain ⟨vh, rfl, hvm, hvh, hin, hok, he⟩ := h'.inv_done_aux vm hem
    exact ⟨vh, rfl, hvm, hvh, hin.mono hw.hists,
      fun p cv hm => let ⟨hbn, hp⟩ := hok p cv hm
        ⟨hbn, fun δ e hbor hr q hq hni => (hp δ e hbor hr q hq hni).imp_right (hw.live _)⟩,
      .weak hw he⟩
  | .done hvm hvh hin hok he =>
    intro vm hem; injection hem with hem; subst hem
    exact ⟨_, rfl, hvm, hvh, hin, hok, he⟩
  | .exe _ _ _ | .bind _ _ _ _ _ _ | .sexec _ _ _ _ _ _ _ | .par _ _ _ _ _ _ =>
    intro _ hem; cases hem

/-- Inversion of `BOAssoc` when the mutative side is `.doneVal vm`. -/
theorem BOAssoc.inv_done {M W L R Hpre Hacc vm eh T}
    (h : BOAssoc M W L R Hpre Hacc (.doneVal vm) eh T) :
    ∃ vh, eh = .doneValH (Hpre ++ Hacc) vh ∧ IsVal vm ∧ IsVal vh ∧
      HistIn Hacc R.histPaths ∧ HistOk W L R Hacc ∧ ExprAssoc M W [] R vm vh T :=
  h.inv_done_aux vm rfl

private theorem BOAssoc.inv_doneH_aux {M W L R Hpre Hacc em eh T}
    (h : BOAssoc M W L R Hpre Hacc em eh T) :
    ∀ H vh, eh = .doneValH H vh →
    ∃ vm, em = .doneVal vm ∧ H = Hpre ++ Hacc ∧ IsVal vm ∧ IsVal vh ∧
      HistIn Hacc R.histPaths ∧ HistOk W L R Hacc ∧ ExprAssoc M W [] R vm vh T := by
  match h with
  | .weak hw h' =>
    intro H vh heh
    obtain ⟨vm, rfl, rfl, hvm, hvh, hin, hok, he⟩ := h'.inv_doneH_aux H vh heh
    exact ⟨vm, rfl, rfl, hvm, hvh, hin.mono hw.hists,
      fun p cv hm => let ⟨hbn, hp⟩ := hok p cv hm
        ⟨hbn, fun δ e hbor hr q hq hni => (hp δ e hbor hr q hq hni).imp_right (hw.live _)⟩,
      .weak hw he⟩
  | .done hvm hvh hin hok he =>
    intro H vh heh; injection heh with hH hvh'; subst hH; subst hvh'
    exact ⟨_, rfl, rfl, hvm, hvh, hin, hok, he⟩
  | .exe _ _ _ | .bind _ _ _ _ _ _ | .sexec _ _ _ _ _ _ _ | .par _ _ _ _ _ _ =>
    intro _ _ heh; cases heh

/-- Inversion of `BOAssoc` when the history side is `.doneValH H vh`. -/
theorem BOAssoc.inv_doneH {M W L R Hpre Hacc em H vh T}
    (h : BOAssoc M W L R Hpre Hacc em (.doneValH H vh) T) :
    ∃ vm, em = .doneVal vm ∧ H = Hpre ++ Hacc ∧ IsVal vm ∧ IsVal vh ∧
      HistIn Hacc R.histPaths ∧ HistOk W L R Hacc ∧ ExprAssoc M W [] R vm vh T :=
  h.inv_doneH_aux H vh rfl

/-! #### Dead-Borrow Avoidance Clipping (`Res.avoidBor`, for `reclaimVal` framing) -/

/-- Exclude all locations reachable by `entry.origMut` and all paths overlapping `entry.origHist`
from the non-ownership bounds of `R`. -/
def Res.avoidBor (M : Heap) (W : World) (entry : BorEntry) (R : Res) : Res where
  ownedLocs := R.ownedLocs
  directLocs := fun k => R.directLocs k ∧ ¬ReachLocW M W entry.origMut k
  mutLocs := fun k => R.mutLocs k ∧ ¬ReachLocW M W entry.origMut k
  shareLocs := fun k => R.shareLocs k ∧ ¬ReachLocW M W entry.origMut k
  mutPaths := fun q => R.mutPaths q ∧ ∀ q', ReachPathW W entry.origHist q' → BorPath.Indep q' q
  histPaths := fun p => R.histPaths p ∧ ∀ q', ReachPathW W entry.origHist q' → BorPath.Indep p q'
  liveLifs := R.liveLifs
  futureLifs := R.futureLifs
  lendIds := R.lendIds
  endLifs := R.endLifs

theorem Res.avoidBor_weak (M : Heap) (W : World) (entry : BorEntry) (R : Res) :
    Res.Weak (R.avoidBor M W entry) R where
  owned := fun _ => Iff.rfl
  direct := fun _ h => h.1
  mutL := fun _ h => h.1
  shareL := fun _ h => h.1
  paths := fun _ h => h.1
  hists := fun _ h => h.1
  live := fun _ h => h
  future := fun _ h => h
  lends := fun _ h => h
  ends := fun _ h => h

private theorem Res.avoidBor_weak_mono {M W entry R₁ R₂} (hw : Res.Weak R₁ R₂) :
    Res.Weak (R₁.avoidBor M W entry) (R₂.avoidBor M W entry) where
  owned := hw.owned
  direct := fun k ⟨h, nr⟩ => ⟨hw.direct k h, nr⟩
  mutL := fun k ⟨h, nr⟩ => ⟨hw.mutL k h, nr⟩
  shareL := fun k ⟨h, nr⟩ => ⟨hw.shareL k h, nr⟩
  paths := fun q ⟨h, hi⟩ => ⟨hw.paths q h, hi⟩
  hists := fun p ⟨h, hi⟩ => ⟨hw.hists p h, hi⟩
  live := hw.live
  future := hw.future
  lends := hw.lends
  ends := hw.ends

private theorem Res.avoidBor_union_weak (M : Heap) (W : World) (entry : BorEntry) (R₁ R₂ : Res) :
    Res.Weak (Res.union (R₁.avoidBor M W entry) (R₂.avoidBor M W entry))
             ((Res.union R₁ R₂).avoidBor M W entry) where
  owned := fun _ => Iff.rfl
  direct := fun _ h => h.elim (fun ⟨a, b⟩ => ⟨Or.inl a, b⟩) (fun ⟨a, b⟩ => ⟨Or.inr a, b⟩)
  mutL := fun _ h => h.elim (fun ⟨a, b⟩ => ⟨Or.inl a, b⟩) (fun ⟨a, b⟩ => ⟨Or.inr a, b⟩)
  shareL := fun _ h => h.elim (fun ⟨a, b⟩ => ⟨Or.inl a, b⟩) (fun ⟨a, b⟩ => ⟨Or.inr a, b⟩)
  paths := fun _ h => h.elim (fun ⟨a, b⟩ => ⟨Or.inl a, b⟩) (fun ⟨a, b⟩ => ⟨Or.inr a, b⟩)
  hists := fun _ h => h.elim (fun ⟨a, b⟩ => ⟨Or.inl a, b⟩) (fun ⟨a, b⟩ => ⟨Or.inr a, b⟩)
  live := fun _ h => h
  future := fun _ h => h
  lends := fun _ h => h
  ends := fun _ h => h

private theorem Res.avoidBor_empty_weak (M : Heap) (W : World) (entry : BorEntry) :
    Res.Weak Res.empty (Res.empty.avoidBor M W entry) where
  owned := fun _ => Iff.rfl
  direct := fun _ h => False.elim h
  mutL := fun _ h => False.elim h
  shareL := fun _ h => False.elim h
  paths := fun _ h => False.elim h
  hists := fun _ h => False.elim h
  live := fun _ h => h
  future := fun _ h => h
  lends := fun _ h => h
  ends := fun _ h => h

private theorem histIn_avoidBor {M W L R Hacc δ entry}
    (hwf : World.WellFormed M W) (hbor : W.bors δ = some entry) (hnr : entry.reclaimed = false)
    (hdead : W.isDead entry.lif) (hall : W.allLive L) (hnl : ¬R.liveLifs entry.lif)
    (hin : HistIn Hacc R.histPaths) (hok : HistOk W L R Hacc) :
    HistIn Hacc (R.avoidBor M W entry).histPaths := by
  intro e hm
  refine ⟨hin e hm, fun q' hq' => ?_⟩
  by_contra hni
  have hlif : δ.lif = entry.lif := (hwf.1 δ entry hbor).1.symm
  rcases (hok e.1 e.2 hm).2 δ entry hbor hnr q' hq' hni with hL | hR
  · rw [hlif] at hL
    obtain ⟨H', k', hl⟩ := hall entry.lif hL
    obtain ⟨Hd, hd⟩ := hdead
    rw [hd] at hl; cases hl
  · exact hnl (hlif ▸ hR)

mutual

/-- Any sibling derivation not owning a dead unreclaimed borrow's lifetime avoids all locations
reachable by `entry.origMut` and all paths overlapping `entry.origHist`. -/
theorem ExprAssoc.avoidBor {M W Γ R em eh T δ entry}
    (hwf : World.WellFormed M W) (hbor : W.bors δ = some entry) (hnr : entry.reclaimed = false)
    (hdead : W.isDead entry.lif) (hnl : ¬R.liveLifs entry.lif)
    (h : ExprAssoc M W Γ R em eh T) : ExprAssoc M W Γ (R.avoidBor M W entry) em eh T := by
  match h with
  | .weak hw h' =>
    exact .weak (Res.avoidBor_weak_mono hw)
      (h'.avoidBor hwf hbor hnr hdead (fun h => hnl (hw.live _ h)))
  | .var hl => exact .weak (Res.avoidBor_empty_weak M W entry) (.var hl)
  | .unit he => exact .weak (Res.avoidBor_empty_weak M W entry) (.unit he)
  | .nat n he => exact .weak (Res.avoidBor_empty_weak M W entry) (.nat n he)
  | .bool b he => exact .weak (Res.avoidBor_empty_weak M W entry) (.bool b he)
  | .add hsp hd h1 h2 =>
    exact .weak (Res.avoidBor_union_weak M W entry _ _)
      (.add hsp (hd.mono (Res.avoidBor_weak M W entry _) (Res.avoidBor_weak M W entry _))
        (h1.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inl h)))
        (h2.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inr h))))
  | .pair hsp hd h1 h2 =>
    exact .weak (Res.avoidBor_union_weak M W entry _ _)
      (.pair hsp (hd.mono (Res.avoidBor_weak M W entry _) (Res.avoidBor_weak M W entry _))
        (h1.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inl h)))
        (h2.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inr h))))
  | .letIn hsp hd h1 h2 =>
    exact .weak (Res.avoidBor_union_weak M W entry _ _)
      (.letIn hsp (hd.mono (Res.avoidBor_weak M W entry _) (Res.avoidBor_weak M W entry _))
        (h1.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inl h)))
        (h2.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inr h))))
  | .letPair hsp hd h1 h2 =>
    exact .weak (Res.avoidBor_union_weak M W entry _ _)
      (.letPair hsp (hd.mono (Res.avoidBor_weak M W entry _) (Res.avoidBor_weak M W entry _))
        (h1.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inl h)))
        (h2.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inr h))))
  | .par hsp hd h1 h2 =>
    exact .weak (Res.avoidBor_union_weak M W entry _ _)
      (.par hsp (hd.mono (Res.avoidBor_weak M W entry _) (Res.avoidBor_weak M W entry _))
        (h1.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inl h)))
        (h2.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inr h))))
  | .newRef hct h1 => exact .newRef hct (h1.avoidBor hwf hbor hnr hdead hnl)
  | .freeRef h1 => exact .freeRef (h1.avoidBor hwf hbor hnr hdead hnl)
  | .withLifetime (R := R₀) α hu hnf hbody =>
    exact .withLifetime (R := R₀.avoidBor M W entry) α hu hnf
      (hbody.avoidBor hwf hbor hnr hdead hnl)
  | .endLifetime h1 => exact .endLifetime (h1.avoidBor hwf hbor hnr hdead hnl)
  | .reclaim hsp hd h1 h2 =>
    exact .weak (Res.avoidBor_union_weak M W entry _ _)
      (.reclaim hsp (hd.mono (Res.avoidBor_weak M W entry _) (Res.avoidBor_weak M W entry _))
        (h1.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inl h)))
        (h2.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inr h))))
  | .borrow hsp hd hbt h1 h2 =>
    exact .weak (Res.avoidBor_union_weak M W entry _ _)
      (.borrow hsp (hd.mono (Res.avoidBor_weak M W entry _) (Res.avoidBor_weak M W entry _)) hbt
        (h1.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inl h)))
        (h2.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inr h))))
  | .joinMut h1 => exact .joinMut (h1.avoidBor hwf hbor hnr hdead hnl)
  | .dropMut h1 => exact .dropMut (h1.avoidBor hwf hbor hnr hdead hnl)
  | .share h1 => exact .share (h1.avoidBor hwf hbor hnr hdead hnl)
  | .copyShare h1 => exact .copyShare (h1.avoidBor hwf hbor hnr hdead hnl)
  | .dropShare h1 => exact .dropShare (h1.avoidBor hwf hbor hnr hdead hnl)
  | .copyValMut hbt h1 => exact .copyValMut hbt (h1.avoidBor hwf hbor hnr hdead hnl)
  | .copyValShare hbt h1 => exact .copyValShare hbt (h1.avoidBor hwf hbor hnr hdead hnl)
  | .splitMut h1 => exact .splitMut (h1.avoidBor hwf hbor hnr hdead hnl)
  | .splitShare h1 => exact .splitShare (h1.avoidBor hwf hbor hnr hdead hnl)
  | .execBO hsp hd h1 h2 =>
    exact .weak (Res.avoidBor_union_weak M W entry _ _)
      (.execBO hsp (hd.mono (Res.avoidBor_weak M W entry _) (Res.avoidBor_weak M W entry _))
        (h1.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inl h)))
        (h2.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inr h))))
  | .pureBO h1 => exact .pureBO (h1.avoidBor hwf hbor hnr hdead hnl)
  | .bindBO hsp hd h1 h2 =>
    exact .weak (Res.avoidBor_union_weak M W entry _ _)
      (.bindBO hsp (hd.mono (Res.avoidBor_weak M W entry _) (Res.avoidBor_weak M W entry _))
        (h1.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inl h)))
        (h2.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inr h))))
  | .sexecBO hsp hd h1 h2 =>
    exact .weak (Res.avoidBor_union_weak M W entry _ _)
      (.sexecBO hsp (hd.mono (Res.avoidBor_weak M W entry _) (Res.avoidBor_weak M W entry _))
        (h1.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inl h)))
        (h2.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inr h))))
  | .parBO hsp hd h1 h2 =>
    exact .weak (Res.avoidBor_union_weak M W entry _ _)
      (.parBO hsp (hd.mono (Res.avoidBor_weak M W entry _) (Res.avoidBor_weak M W entry _))
        (h1.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inl h)))
        (h2.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inr h))))
  | .derefMut hss h1 => exact .derefMut hss (h1.avoidBor hwf hbor hnr hdead hnl)
  | .derefShare hss h1 => exact .derefShare hss (h1.avoidBor hwf hbor hnr hdead hnl)
  | .readMut hbt hss h1 => exact .readMut hbt hss (h1.avoidBor hwf hbor hnr hdead hnl)
  | .updateRef hsp hd hss h1 h2 =>
    exact .weak (Res.avoidBor_union_weak M W entry _ _)
      (.updateRef hsp (hd.mono (Res.avoidBor_weak M W entry _) (Res.avoidBor_weak M W entry _)) hss
        (h1.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inl h)))
        (h2.avoidBor hwf hbor hnr hdead (fun h => hnl (Or.inr h))))
  | .refVal he hc hcov =>
    refine .weak ?_ (.refVal he hc hcov)
    exact ⟨fun _ => Iff.rfl, fun k hk => ⟨hk, fun hr => by cases hcov δ entry hbor hnr k hk hr⟩,
      fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
      fun _ h => False.elim h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  | .nowVal he hl heq =>
    exact .weak (R := Res.singleNow _)
      ⟨fun _ => Iff.rfl, fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
       fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => h, fun _ h => h,
       fun _ h => h, fun _ h => h⟩ (.nowVal he hl heq)
  | .endVal he hd heq =>
    exact .weak (R := Res.singleEnd _)
      ⟨fun _ => Iff.rfl, fun _ h => False.elim h, fun _ h => False.elim h,
       fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
       fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩ (.endVal he hd heq)
  | .mutVal he hb =>
    have hlif : δ.lif = entry.lif := (hwf.1 δ entry hbor).1.symm
    have hnotLive : ¬W.isLive entry.lif := by
      rintro ⟨H', k', hl⟩; obtain ⟨Hd, hd⟩ := hdead; rw [hd] at hl; cases hl
    refine .weak (R := Res.singleMut _ _) ?_ (.mutVal he hb)
    refine ⟨fun _ => Iff.rfl, fun _ h => False.elim h, fun k hk => ⟨hk, fun hr => ?_⟩,
      fun _ h => False.elim h, fun q hq => ⟨hq, fun q' hq' => ?_⟩,
      fun _ h => False.elim h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
    · rcases hb.lender_or_path_sv δ entry hbor hnr trivial k hk hr with hm | ⟨p, hp, hrot, _⟩
      · cases hm
      · have hlp := hb.paths_live p hp; rw [hrot, hlif] at hlp; exact hnotLive hlp
    · by_contra hni
      rcases hb.lender_or_path_p δ entry hbor hnr trivial q' q hq' hq hni with hm | hld
      · cases hm
      · rw [hlif] at hld; exact hnotLive hld
  | .shareVal he hs =>
    have hlif : δ.lif = entry.lif := (hwf.1 δ entry hbor).1.symm
    have hnotLive : ¬W.isLive entry.lif := by
      rintro ⟨H', k', hl⟩; obtain ⟨Hd, hd⟩ := hdead; rw [hd] at hl; cases hl
    refine .weak (R := Res.singleShare _) ?_ (.shareVal he hs)
    refine ⟨fun _ => Iff.rfl, fun _ h => False.elim h, fun _ h => False.elim h,
      fun k hk => ⟨hk, fun hr => ?_⟩, fun _ h => False.elim h, fun _ h => False.elim h,
      fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
    cases hs with
    | shareDead _ _ => exact False.elim hk
    | shareLive hl hanc hread =>
      have hmem := hread.lenderCovered δ entry hbor hnr k hk hr
      exact hnotLive (hlif ▸ hl δ.lif (hanc δ hmem))
  | .lendVal he hbor' hnu hm hh hcm hch hb =>
    exact .weak (R := Res.singleLend _ _)
      ⟨fun _ => Iff.rfl, fun _ h => False.elim h, fun _ h => False.elim h,
       fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
       fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
      (.lendVal he hbor' hnu hm hh hcm hch hb)
  | .execCont (R := R₀) he hl heq hnl' hbo =>
    have hall : W.allLive [_] := fun β hm => by
      simp only [List.mem_singleton] at hm; subst hm; exact ⟨_, _, hl⟩
    exact .execCont (R := R₀.avoidBor M W entry) he hl heq hnl'
      (hbo.avoidBor hwf hbor hnr hdead hall (fun h => hnl (Or.inr h)))

theorem BOAssoc.avoidBor {M W L R Hpre Hacc em eh T δ entry}
    (hwf : World.WellFormed M W) (hbor : W.bors δ = some entry) (hnr : entry.reclaimed = false)
    (hdead : W.isDead entry.lif) (hall : W.allLive L) (hnl : ¬R.liveLifs entry.lif)
    (h : BOAssoc M W L R Hpre Hacc em eh T) : BOAssoc M W L (R.avoidBor M W entry) Hpre Hacc em eh T := by
  match h with
  | .weak hw h' =>
    exact .weak (Res.avoidBor_weak_mono hw)
      (h'.avoidBor hwf hbor hnr hdead hall (fun h => hnl (hw.live _ h)))
  | .done hvm hvh hin hok he =>
    exact .done hvm hvh (histIn_avoidBor hwf hbor hnr hdead hall hnl hin hok) hok
      (he.avoidBor hwf hbor hnr hdead hnl)
  | .exe hin hok he =>
    exact .exe (histIn_avoidBor hwf hbor hnr hdead hall hnl hin hok) hok
      (he.avoidBor hwf hbor hnr hdead hnl)
  | .bind hd hw hin hok h1 h2 =>
    exact .bind (hd.mono (Res.avoidBor_weak M W entry _) (Res.avoidBor_weak M W entry _))
      ((Res.avoidBor_union_weak M W entry _ _).trans (Res.avoidBor_weak_mono hw))
      (histIn_avoidBor hwf hbor hnr hdead hall hnl hin hok) hok
      (h1.avoidBor hwf hbor hnr hdead hall (fun h => hnl (hw.live _ (Or.inl h))))
      (h2.avoidBor hwf hbor hnr hdead (fun h => hnl (hw.live _ (Or.inr h))))
  | .sexec (R := R₀) hl heq hnl' hw hin hok h1 =>
    have hall' : W.allLive (_ :: L) := fun γ hm => by
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨_, _, hl⟩
      · exact hall γ hm'
    exact .sexec (R := R₀.avoidBor M W entry) hl heq hnl' (Res.avoidBor_weak_mono hw)
      (histIn_avoidBor hwf hbor hnr hdead hall hnl hin hok) hok
      (h1.avoidBor hwf hbor hnr hdead hall' (fun h => hnl (hw.live _ (Or.inr h))))
  | .par hd hw hin hok h1 h2 =>
    exact .par (hd.mono (Res.avoidBor_weak M W entry _) (Res.avoidBor_weak M W entry _))
      ((Res.avoidBor_union_weak M W entry _ _).trans (Res.avoidBor_weak_mono hw))
      (histIn_avoidBor hwf hbor hnr hdead hall hnl hin hok) hok
      (h1.avoidBor hwf hbor hnr hdead hall (fun h => hnl (hw.live _ (Or.inl h))))
      (h2.avoidBor hwf hbor hnr hdead hall (fun h => hnl (hw.live _ (Or.inr h))))

end

/-! #### `ownedLocs` Dichotomy for `updateRef` Ownership Transfer -/

private theorem PathAtW.reachLocW_of_target {M W p0 v p u k}
    (hp : PathAtW M W p0 v p u) (hr : ReachLocW M W u k) : ReachLocW M W v k := by
  induction hp with
  | here => exact hr
  | deref hm _ ih => exact .refStep hm (ih hr)
  | fst _ ih => exact .pairL (ih hr)
  | snd _ ih => exact .pairR (ih hr)
  | mutWrap hl _ ih => exact .mutIn hl (ih hr)

theorem BorrowAssoc.path_ref_so_dichotomy {M W bMax anc So Sv P vm vh T p0 p ℓ S_old vmOld vhOld U}
    (hb : BorrowAssoc M W bMax anc So Sv P vm vh T)
    (hp : PathAtW M W p0 vm p (.refLoc ℓ))
    (hm : M ℓ = some vmOld) (hOld : CellAssoc M S_old vmOld vhOld U) :
    (So ℓ ∧ LocSub S_old So) ∨ (¬So ℓ ∧ LocDisj So S_old) := by
  induction hb generalizing p0 with
  | unit _ | nat _ _ | bool _ _ => cases hp
  | @pair _ So1 So2 Sv1 Sv2 _ _ _ _ _ _ _ _ hdo hdv hdp h1 h2 ih1 ih2 =>
    cases hp with
    | fst hp1 =>
      have hℓ1 : Sv1 ℓ := (h1.reachLocW_iff ℓ).mpr hp1.reachLocW
      have hS1 : LocSub S_old Sv1 := fun k hk =>
        (h1.reachLocW_iff k).mpr (hp1.reachLocW_of_target (.refStep hm ((hOld.reachLocW_iff W k).mp hk)))
      have hnℓ2 : ¬So2 ℓ := fun h => hdv ℓ ⟨hℓ1, h2.so_sub_sv ℓ h⟩
      have hd2 : LocDisj So2 S_old := fun k ⟨h2k, hok⟩ => hdv k ⟨hS1 k hok, h2.so_sub_sv k h2k⟩
      rcases ih1 hp1 with ⟨h1ℓ, h1s⟩ | ⟨hn1ℓ, hd1⟩
      · exact Or.inl ⟨Or.inl h1ℓ, fun k hk => Or.inl (h1s k hk)⟩
      · exact Or.inr ⟨fun h => h.elim hn1ℓ hnℓ2, LocDisj.union_left hd1 hd2⟩
    | snd hp2 =>
      have hℓ2 : Sv2 ℓ := (h2.reachLocW_iff ℓ).mpr hp2.reachLocW
      have hS2 : LocSub S_old Sv2 := fun k hk =>
        (h2.reachLocW_iff k).mpr (hp2.reachLocW_of_target (.refStep hm ((hOld.reachLocW_iff W k).mp hk)))
      have hnℓ1 : ¬So1 ℓ := fun h => hdv ℓ ⟨h1.so_sub_sv ℓ h, hℓ2⟩
      have hd1 : LocDisj So1 S_old := fun k ⟨h1k, hok⟩ => hdv k ⟨h1.so_sub_sv k h1k, hS2 k hok⟩
      rcases ih2 hp2 with ⟨h2ℓ, h2s⟩ | ⟨hn2ℓ, hd2⟩
      · exact Or.inl ⟨Or.inr h2ℓ, fun k hk => Or.inr (h2s k hk)⟩
      · exact Or.inr ⟨fun h => h.elim hnℓ1 hn2ℓ, LocDisj.union_left hd1 hd2⟩
  | ref hc _ =>
    obtain ⟨hSℓ, U', S_old', wm', wh', hm', hsub', _, hOld'⟩ := hc.path_sub_ref hp.toPathAt
    rw [hm] at hm'; injection hm' with hm'; subst hm'
    have hUeq : U = U' := CellAssoc.ty_unique hOld hOld'
    subst hUeq
    have heq := (CellAssoc.unique hOld hOld').1
    exact Or.inl ⟨hSℓ, fun k hk => hsub' k ((heq k).mp hk)⟩
  | mutLive _ _ _ _ _ _ _ _ => exact Or.inr ⟨fun h => h, LocDisj.empty_left _⟩
  | mutDead _ _ _ => exact Or.inr ⟨fun h => h, LocDisj.empty_left _⟩

mutual

theorem ExprAssoc.owned_dichotomy {M W Γ R em eh T L0 ps ℓ U S_old vmOld vhOld wh0}
    (hall0 : W.allLive L0)
    (hmOld : M ℓ = some vmOld) (hOld : CellAssoc M S_old vmOld vhOld U)
    (hbMut : BorrowAssoc M W none [] LocEmpty (LocUnion (LocSingle ℓ) S_old)
      (fun q => ∃ p ∈ ps, BorPath.Prefix p q) (.mutVal L0 (.refLoc ℓ)) (.mutValH ps L0 (.refVal wh0)) (.mutL L0 (.ref U)))
    (hdir : LocDisj R.directLocs (LocUnion (LocSingle ℓ) S_old))
    (h : ExprAssoc M W Γ R em eh T) :
    (R.ownedLocs ℓ ∧ LocSub S_old R.ownedLocs) ∨ (¬R.ownedLocs ℓ ∧ LocDisj R.ownedLocs S_old) := by
  match h with
  | .weak hw h' =>
    rcases h'.owned_dichotomy hall0 hmOld hOld hbMut (LocDisj.mono hw.direct (fun _ h => h) hdir) with
      ⟨hℓ, hs⟩ | ⟨hnℓ, hd⟩
    · exact Or.inl ⟨(hw.owned ℓ).mp hℓ, fun k hk => (hw.owned k).mp (hs k hk)⟩
    · exact Or.inr ⟨fun h => hnℓ ((hw.owned ℓ).mpr h), fun k ⟨hk, ho⟩ => hd k ⟨(hw.owned k).mpr hk, ho⟩⟩
  | .var _ | .unit _ | .nat _ _ | .bool _ _ | .nowVal _ _ _ | .endVal _ _ _
  | .mutVal _ _ | .shareVal _ _ => exact Or.inr ⟨fun h => h, LocDisj.empty_left _⟩
  | .refVal _ _ _ =>
    exact Or.inr ⟨fun hℓ => hdir ℓ ⟨hℓ, Or.inl rfl⟩, fun k ⟨hk, ho⟩ => hdir k ⟨hk, Or.inr ho⟩⟩
  | .lendVal (δ := δ) (Sv := Sv) (origMut := om) _ hbor _ _ _ _ _ hb =>
    obtain ⟨_, _, _, hmeq, hheq, _, hlive | hdead⟩ := hbMut.inv_mutL
    · injection hmeq with _ hwm; injection hheq with hps _ _; subst hwm; subst hps
      rcases hlive with ⟨_, hst0, _, _, _, _, _, _, _, _⟩
      by_cases hmem : δ ∈ ps.map BorPath.root
      · rcases List.mem_map.mp hmem with ⟨p, hpm, hrot⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpm
        have hi2 : i < L0.length := hst0.1 ▸ hi
        obtain ⟨_, _, hbor0, _, _, hpath0⟩ := hst0.2.2 i hi hi2
        rw [hrot, hbor] at hbor0; injection hbor0 with hbor0; subst hbor0
        have hpa : PathAtW M W (.base δ) om (ps[i]'hi) (.refLoc ℓ) := by
          have := hpath0.toPathAtW; rw [hrot] at this; exact this
        exact hb.path_ref_so_dichotomy hpa hmOld hOld
      · have hnotReach : ∀ k, (LocUnion (LocSingle ℓ) S_old) k → ¬Sv k := by
          intro k hk hvk
          rcases hbMut.lender_or_path_sv δ _ hbor rfl trivial k hk ((hb.reachLocW_iff k).mp hvk) with
            hm | ⟨p, ⟨p₀, hp₀, hpre⟩, hrot, _⟩
          · cases hm
          · exact hmem (List.mem_map.mpr ⟨p₀, hp₀, hpre.root_eq.trans hrot⟩)
        exact Or.inr ⟨fun hℓ => hnotReach ℓ (Or.inl rfl) (hb.so_sub_sv ℓ hℓ),
          fun k ⟨hk, ho⟩ => hnotReach k (Or.inr ho) (hb.so_sub_sv k hk)⟩
    · exact False.elim (World.not_live_and_dead hall0 hdead.1)
  | .add _ _ h1 h2 | .pair _ _ h1 h2 | .letIn _ _ h1 h2 | .letPair _ _ h1 h2
  | .par _ _ h1 h2 | .reclaim _ _ h1 h2 | .borrow _ _ _ h1 h2 | .execBO _ _ h1 h2
  | .bindBO _ _ h1 h2 | .sexecBO _ _ h1 h2 | .parBO _ _ h1 h2 | .updateRef _ _ _ h1 h2 =>
    have hd1 : LocDisj _ _ := LocDisj.mono (fun _ => Or.inl) (fun _ h => h) hdir
    have hd2 : LocDisj _ _ := LocDisj.mono (fun _ => Or.inr) (fun _ h => h) hdir
    rcases h1.owned_dichotomy hall0 hmOld hOld hbMut hd1 with ⟨hℓ, hs⟩ | ⟨hn1, hd1'⟩
    · exact Or.inl ⟨Or.inl hℓ, fun k hk => Or.inl (hs k hk)⟩
    · rcases h2.owned_dichotomy hall0 hmOld hOld hbMut hd2 with ⟨hℓ, hs⟩ | ⟨hn2, hd2'⟩
      · exact Or.inl ⟨Or.inr hℓ, fun k hk => Or.inr (hs k hk)⟩
      · exact Or.inr ⟨fun h => h.elim hn1 hn2, LocDisj.union_left hd1' hd2'⟩
  | .newRef _ h1 | .freeRef h1 | .endLifetime h1 | .joinMut h1
  | .dropMut h1 | .share h1 | .copyShare h1 | .dropShare h1 | .copyValMut _ h1
  | .copyValShare _ h1 | .splitMut h1 | .splitShare h1 | .pureBO h1 | .derefMut _ h1
  | .derefShare _ h1 | .readMut _ _ h1 => exact h1.owned_dichotomy hall0 hmOld hOld hbMut hdir
  | .withLifetime (R := R₀) _ _ _ h1 =>
    have hdir' : LocDisj R₀.directLocs (LocUnion (LocSingle ℓ) S_old) := hdir
    exact ExprAssoc.owned_dichotomy (R := R₀) hall0 hmOld hOld hbMut hdir' h1
  | .execCont (R := R₀) _ _ _ _ hbo =>
    have hdir' : LocDisj R₀.directLocs (LocUnion (LocSingle ℓ) S_old) := hdir
    exact BOAssoc.owned_dichotomy (R := R₀) hall0 hmOld hOld hbMut hdir' hbo

theorem BOAssoc.owned_dichotomy {M W L R Hpre Hacc em eh T L0 ps ℓ U S_old vmOld vhOld wh0}
    (hall0 : W.allLive L0)
    (hmOld : M ℓ = some vmOld) (hOld : CellAssoc M S_old vmOld vhOld U)
    (hbMut : BorrowAssoc M W none [] LocEmpty (LocUnion (LocSingle ℓ) S_old)
      (fun q => ∃ p ∈ ps, BorPath.Prefix p q) (.mutVal L0 (.refLoc ℓ)) (.mutValH ps L0 (.refVal wh0)) (.mutL L0 (.ref U)))
    (hdir : LocDisj R.directLocs (LocUnion (LocSingle ℓ) S_old))
    (h : BOAssoc M W L R Hpre Hacc em eh T) :
    (R.ownedLocs ℓ ∧ LocSub S_old R.ownedLocs) ∨ (¬R.ownedLocs ℓ ∧ LocDisj R.ownedLocs S_old) := by
  match h with
  | .weak hw h' =>
    rcases h'.owned_dichotomy hall0 hmOld hOld hbMut (LocDisj.mono hw.direct (fun _ h => h) hdir) with
      ⟨hℓ, hs⟩ | ⟨hnℓ, hd⟩
    · exact Or.inl ⟨(hw.owned ℓ).mp hℓ, fun k hk => (hw.owned k).mp (hs k hk)⟩
    · exact Or.inr ⟨fun h => hnℓ ((hw.owned ℓ).mpr h), fun k ⟨hk, ho⟩ => hd k ⟨(hw.owned k).mpr hk, ho⟩⟩
  | .done _ _ _ _ he | .exe _ _ he => exact he.owned_dichotomy hall0 hmOld hOld hbMut hdir
  | .bind _ hw _ _ h1 h2 =>
    have hd1 := LocDisj.mono (fun k hk => hw.direct k (Or.inl hk)) (fun _ h => h) hdir
    have hd2 := LocDisj.mono (fun k hk => hw.direct k (Or.inr hk)) (fun _ h => h) hdir
    rcases h1.owned_dichotomy hall0 hmOld hOld hbMut hd1 with ⟨hℓ, hs⟩ | ⟨hn1, hd1'⟩
    · exact Or.inl ⟨(hw.owned ℓ).mp (Or.inl hℓ), fun k hk => (hw.owned k).mp (Or.inl (hs k hk))⟩
    · rcases h2.owned_dichotomy hall0 hmOld hOld hbMut hd2 with ⟨hℓ, hs⟩ | ⟨hn2, hd2'⟩
      · exact Or.inl ⟨(hw.owned ℓ).mp (Or.inr hℓ), fun k hk => (hw.owned k).mp (Or.inr (hs k hk))⟩
      · exact Or.inr ⟨fun h => ((hw.owned ℓ).mpr h).elim hn1 hn2,
          fun k ⟨hk, ho⟩ => ((hw.owned k).mpr hk).elim (fun a => hd1' k ⟨a, ho⟩) (fun b => hd2' k ⟨b, ho⟩)⟩
  | .sexec (R := R₀) _ _ _ hw _ _ h1 =>
    have hd1 : LocDisj R₀.directLocs _ := LocDisj.mono hw.direct (fun _ h => h) hdir
    rcases h1.owned_dichotomy hall0 hmOld hOld hbMut hd1 with
      ⟨hℓ, hs⟩ | ⟨hnℓ, hd⟩
    · exact Or.inl ⟨(hw.owned ℓ).mp hℓ, fun k hk => (hw.owned k).mp (hs k hk)⟩
    · exact Or.inr ⟨fun h => hnℓ ((hw.owned ℓ).mpr h), fun k ⟨hk, ho⟩ => hd k ⟨(hw.owned k).mpr hk, ho⟩⟩
  | .par _ hw _ _ h1 h2 =>
    have hd1 := LocDisj.mono (fun k hk => hw.direct k (Or.inl hk)) (fun _ h => h) hdir
    have hd2 := LocDisj.mono (fun k hk => hw.direct k (Or.inr hk)) (fun _ h => h) hdir
    rcases h1.owned_dichotomy hall0 hmOld hOld hbMut hd1 with ⟨hℓ, hs⟩ | ⟨hn1, hd1'⟩
    · exact Or.inl ⟨(hw.owned ℓ).mp (Or.inl hℓ), fun k hk => (hw.owned k).mp (Or.inl (hs k hk))⟩
    · rcases h2.owned_dichotomy hall0 hmOld hOld hbMut hd2 with ⟨hℓ, hs⟩ | ⟨hn2, hd2'⟩
      · exact Or.inl ⟨(hw.owned ℓ).mp (Or.inr hℓ), fun k hk => (hw.owned k).mp (Or.inr (hs k hk))⟩
      · exact Or.inr ⟨fun h => ((hw.owned ℓ).mpr h).elim hn1 hn2,
          fun k ⟨hk, ho⟩ => ((hw.owned k).mpr hk).elim (fun a => hd1' k ⟨a, ho⟩) (fun b => hd2' k ⟨b, ho⟩)⟩

end

/-! #### `World.LiveHistValid` Preservation & Leaf Borrow-Operation Lemmas -/

theorem World.liveHistValid_newLif {W α} (h : World.LiveHistValid W) :
    World.LiveHistValid (W.setLif α (.live [] 0)) := by
  intro β H k hl e hm
  by_cases heq : β = α
  · subst heq; simp [World.setLif] at hl; obtain ⟨rfl, _⟩ := hl; cases hm
  · simp [World.setLif, heq] at hl; exact h β H k hl e hm

theorem World.liveHistValid_endLif {W α H'} (h : World.LiveHistValid W) :
    World.LiveHistValid (W.setLif α (.dead H')) := by
  intro β H k hl e hm
  by_cases heq : β = α
  · subst heq; simp [World.setLif] at hl
  · simp [World.setLif, heq] at hl; exact h β H k hl e hm

theorem World.liveHistValid_borrow {W α H k δ e0} (h : World.LiveHistValid W)
    (hl0 : W.lifs α = .live H k) :
    World.LiveHistValid ((W.setLif α (.live H (k + 1))).addBor δ e0) := by
  intro β H' k' hl e hm
  have hprev : W.bors e.1.root ≠ none := by
    by_cases heq : β = α
    · subst heq; simp [World.addBor, World.setLif] at hl
      obtain ⟨rfl, _⟩ := hl; exact h β H k hl0 e hm
    · simp [World.addBor, World.setLif, heq] at hl; exact h β H' k' hl e hm
  by_cases hδ : e.1.root = δ
  · simp [World.addBor, hδ]
  · simp [World.addBor, World.setLif, hδ, hprev]

theorem World.liveHistValid_reclaim {W δ entry} (h : World.LiveHistValid W) :
    World.LiveHistValid (W.setBor δ entry) := by
  intro β H k hl e hm
  have hprev := h β H k hl e hm
  by_cases hδ : e.1.root = δ
  · simp [World.setBor, hδ]
  · simp [World.setBor, hδ, hprev]

theorem World.liveHistValid_appendLifs {W L Δ} (h : World.LiveHistValid W)
    (hΔ : ∀ e ∈ Δ, W.bors e.1.root ≠ none) :
    World.LiveHistValid (W.appendLifs L Δ) := by
  intro β H k hl e hm
  by_cases hmem : β ∈ L
  · simp only [World.appendLifs, hmem, ↓reduceIte] at hl
    cases hW : W.lifs β <;> rw [hW] at hl <;> cases hl
    rcases List.mem_append.mp hm with h1 | h2
    · exact h β _ _ hW e h1
    · exact hΔ e h2
  · simp [World.appendLifs, hmem] at hl; exact h β H k hl e hm

/-- Replaying a history whose roots are all present in `W.bors` does nothing at a fresh borrow `δ`. -/
theorem restore_eq_of_not_in_bors {W : World} {H : Hist} {δ : BorId} {v : Expr}
    (hvalid : ∀ e ∈ H, W.bors e.1.root ≠ none) (hnone : W.bors δ = none) :
    restore H (.base δ) v = v := by
  induction H generalizing v with
  | nil => rfl
  | cons e rest ih =>
    simp only [restore, List.foldl_cons]
    have hnp : ¬BorPath.Prefix (.base δ) e.1 := fun hpre =>
      hvalid e (List.mem_cons_self ..) (hpre.root_eq ▸ hnone)
    rw [restoreOne_irrel hnp]
    exact ih (fun e' hm => hvalid e' (List.mem_cons_of_mem _ hm))

/-- Lift a top-level `BorrowAssoc M W none []` into the inner payload of a newly created
mutable borrow `mutVal [α] vm` with `bMax = none` and `anc = [δ]` (used by `borrowVal`). -/
theorem BorrowAssoc.to_mut_inner {M W So Sv P vm vh T}
    (h : BorrowAssoc M W none [] So Sv P vm vh T)
    (hwf : World.WellFormed M W)
    {δ : BorId} {α : Lif} {H : Hist} {k : Nat}
    (hl : W.lifs α = .live H k) (hδ : δ = ⟨α, k⟩) :
    let W' := (W.setLif α (.live H (k + 1))).addBor δ ⟨α, vm, vh, T, false, W.nextBirth⟩
    BorrowAssoc M W' none [δ] So Sv P vm vh T := by
  intro W'
  have hnone : W.bors δ = none := by
    cases hb : W.bors δ with
    | none => rfl
    | some e =>
      have hlt := (hwf.1 δ e hb).2.2.2.1 H k (hδ ▸ hl)
      rw [hδ] at hlt; simp at hlt
  have hlive_iff : ∀ β, W'.isLive β ↔ W.isLive β := by
    intro β; constructor
    · rintro ⟨H', k', h'⟩
      by_cases heq : β = α
      · subst heq; exact ⟨H, k, hl⟩
      · simp [W', World.addBor, World.setLif, heq] at h'; exact ⟨H', k', h'⟩
    · rintro ⟨H', k', h'⟩
      by_cases heq : β = α
      · subst heq; exact ⟨H, k + 1, by simp [W', World.addBor, World.setLif]⟩
      · exact ⟨H', k', by simp [W', World.addBor, World.setLif, heq, h']⟩
  have hdead_iff : ∀ β, W'.isDead β ↔ W.isDead β := by
    intro β; constructor
    · rintro ⟨H', h'⟩
      by_cases heq : β = α
      · subst heq; simp [W', World.addBor, World.setLif] at h'
      · simp [W', World.addBor, World.setLif, heq] at h'; exact ⟨H', h'⟩
    · rintro ⟨H', h'⟩
      by_cases heq : β = α
      · subst heq; rw [hl] at h'; cases h'
      · exact ⟨H', by simp [W', World.addBor, World.setLif, heq, h']⟩
  have haux : ∀ anc So Sv P vm vh T,
      BorrowAssoc M W none anc So Sv P vm vh T →
      (∀ q, P q → q.root ≠ δ) →
      BorrowAssoc M W' none (anc ++ [δ]) So Sv P vm vh T := by
    intro anc So Sv P vm vh T hb
    induction hb with
    | unit anc => intro _; exact .unit (anc ++ [δ])
    | nat anc n => intro _; exact .nat (anc ++ [δ]) n
    | bool anc b => intro _; exact .bool (anc ++ [δ]) b
    | pair hdo hdv hdp _ _ ih1 ih2 =>
      intro hnd
      exact .pair hdo hdv hdp (ih1 (fun q hq => hnd q (Or.inl hq))) (ih2 (fun q hq => hnd q (Or.inr hq)))
    | ref hc hcov =>
      intro _
      refine .ref hc fun δ' e' hbor' hnr _ ℓ hℓ hreach' => ?_
      by_cases heq : δ' = δ
      · subst heq; exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
      · simp [W', World.addBor, heq] at hbor'
        exact List.mem_append.mpr (Or.inl (hcov δ' e' hbor' hnr trivial ℓ hℓ
          (hreach'.mono_world (fun β hβ => (hlive_iff β).mp hβ))))
    | @mutLive anc ps L SoIn SvIn PIn wm wh T hlM hst hna hpd hpc _ _ ih =>
      intro hnd
      have hl' : W'.allLive L := fun β hβ => (hlive_iff β).mpr (hlM β hβ)
      have hst' : MutStackValid M W' ps L wm := by
        refine ⟨hst.1, hst.2.1, fun i hi1 hi2 => ?_⟩
        obtain ⟨hrot, entry, hbor, hlif, hnr, hpath⟩ := hst.2.2 i hi1 hi2
        have hne : (ps[i]'hi1).root ≠ δ := hnd _ (Or.inl ⟨ps[i]'hi1, List.getElem_mem hi1, .refl _⟩)
        exact ⟨hrot, entry, by simp [W', World.addBor, World.setLif, hne, hbor], hlif, hnr,
          hpath.world_pres (fun β hβ => (hlive_iff β).mpr hβ)⟩
      have hna' : ∀ p ∈ ps, p.root ∉ anc ++ [δ] := by
        intro p hp hm; rcases List.mem_append.mp hm with ha | hδm
        · exact hna p hp ha
        · simp only [List.mem_singleton] at hδm; exact hnd p (Or.inl ⟨p, hp, .refl _⟩) hδm
      have hpc' : PathCoveredK W' none (ps.map BorPath.root ++ (anc ++ [δ])) ps := by
        intro δ' e' hbor' hnr _ p hp q hq hni
        by_cases heq : δ' = δ
        · subst heq
          exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))))
        · simp [W', World.addBor, heq] at hbor'
          have hm := hpc δ' e' hbor' hnr trivial p hp q (hq.mono_world (fun β => (hlive_iff β).mp)) hni
          rcases List.mem_append.mp hm with h1 | h2
          · exact List.mem_append.mpr (Or.inl h1)
          · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl h2)))
      have hrec := ih (fun q hq => hnd q (Or.inr hq))
      rw [List.append_assoc] at hrec
      exact .mutLive hl' hst' hna' hpd hpc' (fun _ h => by cases h) hrec
    | mutDead hd hbt hsk =>
      intro _; obtain ⟨β, hβ, hdβ⟩ := hd
      exact .mutDead ⟨β, hβ, (hdead_iff β).mpr hdβ⟩ hbt hsk
  exact haux [] So Sv P vm vh T h (fun q hq heq => h.paths_in_bors q hq (heq ▸ hnone))

/-- Step lemma for `joinMutVal`. -/
theorem BorrowAssoc.joinMut_step {M W Sv P ps₁ ps₂ L₁ L₂ vm vh U}
    (hb : BorrowAssoc M W none [] LocEmpty Sv P
      (.mutVal L₁ (.mutVal L₂ vm)) (.mutValH ps₁ L₁ (.mutValH ps₂ L₂ vh)) (.mutL L₁ (.mutL L₂ U))) :
    ∃ Sv' P', LocSub Sv' Sv ∧ PathSub P' P ∧
      BorrowAssoc M W none [] LocEmpty Sv' P'
        (.mutVal (L₁ ++ L₂) vm) (.mutValH (ps₁ ++ ps₂) (L₁ ++ L₂) vh) (.mutL (L₁ ++ L₂) U) := by
  obtain ⟨_, _, _, hmeq, hheq, _, hlive1 | hdead1⟩ := hb.inv_mutL
  · injection hmeq with _ hwm; injection hheq with hps1 _ hwh; subst hwm; subst hps1; subst hwh
    rcases hlive1 with ⟨hl1, hst1, _, hpc1, _, So1, P1, hpd1, hbin1, hP1⟩
    obtain ⟨_, _, _, hmeq2, hheq2, _, hlive2 | hdead2⟩ := hbin1.inv_mutL
    · injection hmeq2 with _ hwm2; injection hheq2 with hps2 _ hwh2; subst hwm2; subst hps2; subst hwh2
      rcases hlive2 with ⟨hl2, hst2, hna2, hpd2, _, So2, P2, hpd2', hbin2, hP2⟩
      have hl12 : W.allLive (L₁ ++ L₂) := fun α hm =>
        (List.mem_append.mp hm).elim (hl1 α) (hl2 α)
      have hnodup12 : List.Nodup ((ps₁ ++ ps₂).map BorPath.root) := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hst1.2.1, hst2.2.1, fun δ1 h1 δ2 h2 heq => ?_⟩
        subst heq
        rcases List.mem_map.mp h2 with ⟨p2, hp2, rfl⟩
        exact hna2 p2 hp2 (by simpa using h1)
      have hst12 : MutStackValid M W (ps₁ ++ ps₂) (L₁ ++ L₂) vm := by
        refine ⟨by simp [hst1.1, hst2.1], hnodup12, fun i hi1 hi2 => ?_⟩
        by_cases hlt : i < ps₁.length
        · have hltL : i < L₁.length := hst1.1 ▸ hlt
          obtain ⟨hrot, entry, hbor, hlif, hnr, hpath⟩ := hst1.2.2 i hlt hltL
          have hp_eq : (ps₁ ++ ps₂)[i]'hi1 = ps₁[i]'hlt := List.getElem_append_left hlt
          have hL_eq : (L₁ ++ L₂)[i]'hi2 = L₁[i]'hltL := List.getElem_append_left hltL
          rw [hp_eq, hL_eq]
          refine ⟨hrot, entry, hbor, hlif, hnr, ?_⟩
          exact (hpath.mono_lifs (fun α hm => List.mem_append.mpr (Or.inl hm))).trans
            (.mutWrap hl2 (fun α hm => List.mem_append.mpr (Or.inr hm)) (.here _ _))
        · have hge : ps₁.length ≤ i := Nat.le_of_not_lt hlt
          have h1eq := hst1.1; have h2eq := hst2.1
          have hi2' : i - ps₁.length < ps₂.length := by simp at hi1; omega
          have hL2' : i - L₁.length < L₂.length := by simp at hi2; omega
          have hsub_eq : i - ps₁.length = i - L₁.length := by rw [h1eq]
          obtain ⟨hrot, entry, hbor, hlif, hnr, hpath⟩ := hst2.2.2 (i - ps₁.length) hi2' (hsub_eq ▸ hL2')
          have hp_eq : (ps₁ ++ ps₂)[i]'hi1 = ps₂[i - ps₁.length]'hi2' := List.getElem_append_right hge
          have hL_eq : (L₁ ++ L₂)[i]'hi2 = L₂[i - L₁.length]'hL2' := List.getElem_append_right (h1eq ▸ hge)
          rw [hp_eq, hL_eq]
          refine ⟨by simpa [hsub_eq] using hrot, entry, hbor, by simpa [hsub_eq] using hlif, hnr, ?_⟩
          exact hpath.mono_lifs (fun α hm => List.mem_append.mpr (Or.inr hm))
      have hpd12 : PathDisj (fun q => ∃ p ∈ ps₁ ++ ps₂, BorPath.Prefix p q) P2 := by
        intro q1 q2 ⟨p, hp, hpre⟩ hq2
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hpd1 q1 q2 ⟨p, hp1, hpre⟩ ((hP2 q2).mpr (Or.inr hq2))
        · exact hpd2' q1 q2 ⟨p, hp2, hpre⟩ hq2
      have hpc12 : PathCoveredK W none ((ps₁ ++ ps₂).map BorPath.root ++ []) (ps₁ ++ ps₂) := by
        intro δ e hbor hnr _ p hp q hq hni
        simp only [List.append_nil, List.map_append, List.mem_append]
        rcases List.mem_append.mp hp with hp1 | hp2
        · have := hpc1 δ e hbor hnr trivial p hp1 q hq hni
          simp only [List.append_nil] at this; exact Or.inl this
        · have := hpd2 δ e hbor hnr trivial p hp2 q hq hni
          simp only [List.append_nil, List.mem_append] at this
          exact this.elim Or.inr Or.inl
      have hbin2' : BorrowAssoc M W none ((ps₁ ++ ps₂).map BorPath.root ++ []) So2 Sv P2 vm vh U := by
        refine hbin2.mono_anc (fun δ hm => ?_) (fun q hq hm => ?_)
        · simp only [List.append_nil, List.map_append, List.mem_append] at hm ⊢
          exact hm.elim Or.inr Or.inl
        · simp only [List.append_nil, List.map_append, List.mem_append] at hm
          exact hbin2.paths_not_in_anc q hq (by simp only [List.append_nil, List.mem_append]; exact hm.elim Or.inr Or.inl)
      refine ⟨Sv, fun q => (∃ p ∈ ps₁ ++ ps₂, BorPath.Prefix p q) ∨ P2 q, fun _ h => h, ?_,
        .mutLive hl12 hst12 (fun _ _ h => by cases h) hpd12 hpc12 (fun _ h => by cases h) hbin2'⟩
      intro q hq; rw [hP1 q]
      rcases hq with ⟨p, hp, hpre⟩ | hq2
      · rcases List.mem_append.mp hp with hp1 | hp2
        · exact Or.inl ⟨p, hp1, hpre⟩
        · exact Or.inr ((hP2 q).mpr (Or.inl ⟨p, hp2, hpre⟩))
      · exact Or.inr ((hP2 q).mpr (Or.inr hq2))
    · injection hmeq2 with _ hwm2; injection hheq2 with hps2 _ hwh2; subst hwm2; subst hps2; subst hwh2
      rcases hdead2 with ⟨hd2, hbt, hsk, _, _⟩
      obtain ⟨α, hm, hda⟩ := hd2
      exact ⟨LocEmpty, PathEmpty, fun _ h => False.elim h, fun _ h => False.elim h,
        .mutDead ⟨α, List.mem_append.mpr (Or.inr hm), hda⟩ hbt hsk⟩
  · injection hmeq with _ hwm; injection hheq with hps1 _ hwh; subst hwm; subst hps1; subst hwh
    rcases hdead1 with ⟨hd1, hbt, hsk, _, _⟩
    cases hbt with | mutL hbtU =>
    cases hsk with | mutL hskU =>
    obtain ⟨α, hm, hda⟩ := hd1
    exact ⟨LocEmpty, PathEmpty, fun _ h => False.elim h, fun _ h => False.elim h,
      .mutDead ⟨α, List.mem_append.mpr (Or.inl hm), hda⟩ hbtU hskU⟩

/-- Step lemma for `splitMutVal`. -/
theorem BorrowAssoc.splitMut_step {M W Sv P ps L a₁ a₂ b₁ b₂ T₁ T₂}
    (hb : BorrowAssoc M W none [] LocEmpty Sv P
      (.mutVal L (.pair a₁ a₂)) (.mutValH ps L (.pair b₁ b₂)) (.mutL L (.pair T₁ T₂))) :
    ∃ Sv₁ Sv₂ P₁ P₂, LocDisj Sv₁ Sv₂ ∧ PathDisj P₁ P₂ ∧
      LocSub (LocUnion Sv₁ Sv₂) Sv ∧ PathSub (PathUnion P₁ P₂) P ∧
      BorrowAssoc M W none [] LocEmpty Sv₁ P₁
        (.mutVal L a₁) (.mutValH (ps.map (BorPath.step · .fst)) L b₁) (.mutL L T₁) ∧
      BorrowAssoc M W none [] LocEmpty Sv₂ P₂
        (.mutVal L a₂) (.mutValH (ps.map (BorPath.step · .snd)) L b₂) (.mutL L T₂) := by
  obtain ⟨_, _, _, hmeq, hheq, _, hlive | hdead⟩ := hb.inv_mutL
  · injection hmeq with _ hwm; injection hheq with hps _ hwh; subst hwm; subst hps; subst hwh
    rcases hlive with ⟨hl, hst, _, hpc, _, SoIn, PIn, hpd, hbin, hP⟩
    obtain ⟨So1, So2, Sv1, Sv2, P1, P2, _, _, _, _, hpeq1, hpeq2, _, hSv, hPIn, _, hdv, hdp, h1, h2⟩ :=
      hbin.inv_pair
    injection hpeq1 with ha1 ha2; injection hpeq2 with hb1 hb2
    subst ha1; subst ha2; subst hb1; subst hb2
    have hmapRoot : ∀ s : PathStep, (ps.map (BorPath.step · s)).map BorPath.root = ps.map BorPath.root := by
      intro s; simp [List.map_map, Function.comp_def, BorPath.root]
    have hstStep : ∀ (s : PathStep) (v : Expr),
        (∀ p, PathAtWL M W L p (.pair a₁ a₂) (.step p s) v) →
        MutStackValid M W (ps.map (BorPath.step · s)) L v := by
      intro s v hstep
      refine ⟨by simp [hst.1], by rw [hmapRoot]; exact hst.2.1, fun i hi1 hi2 => ?_⟩
      have hi1' : i < ps.length := by simpa using hi1
      obtain ⟨hrot, entry, hbor, hlif, hnr, hpath⟩ := hst.2.2 i hi1' hi2
      simp only [List.getElem_map]
      exact ⟨hrot, entry, hbor, hlif, hnr, hpath.trans (hstep _)⟩
    have hpcStep : ∀ s : PathStep,
        PathCoveredK W none ((ps.map (BorPath.step · s)).map BorPath.root ++ []) (ps.map (BorPath.step · s)) := by
      intro s δ e hbor hnr _ p' hp' q hq hni
      rw [hmapRoot]
      rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
      exact hpc δ e hbor hnr trivial p hp q hq (BorPath.not_indep_of_prefix_left (.step s (.refl p)) hni)
    have hpd1 : PathDisj (fun q => ∃ p ∈ ps.map (BorPath.step · .fst), BorPath.Prefix p q) P1 := by
      intro q1 q2 ⟨p', hp', hpre⟩ hq2
      rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
      exact hpd q1 q2 ⟨p, hp, BorPath.Prefix.trans (.step .fst (.refl p)) hpre⟩ ((hPIn q2).mpr (Or.inl hq2))
    have hpd2 : PathDisj (fun q => ∃ p ∈ ps.map (BorPath.step · .snd), BorPath.Prefix p q) P2 := by
      intro q1 q2 ⟨p', hp', hpre⟩ hq2
      rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
      exact hpd q1 q2 ⟨p, hp, BorPath.Prefix.trans (.step .snd (.refl p)) hpre⟩ ((hPIn q2).mpr (Or.inr hq2))
    have hfstSnd : PathDisj (fun q => ∃ p ∈ ps.map (BorPath.step · .fst), BorPath.Prefix p q)
                            (fun q => ∃ p ∈ ps.map (BorPath.step · .snd), BorPath.Prefix p q) := by
      intro q1 q2 ⟨p1', hp1', hpre1⟩ ⟨p2', hp2', hpre2⟩
      rcases List.mem_map.mp hp1' with ⟨p1, hp1, rfl⟩
      rcases List.mem_map.mp hp2' with ⟨p2, hp2, rfl⟩
      by_cases heq : p1.root = p2.root
      · obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hp1
        obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hp2
        have hi : i1 = i2 := by
          have hinj := List.nodup_iff_injective_getElem.mp hst.2.1
          have hfin : (⟨i1, by simpa using hi1⟩ : Fin (ps.map BorPath.root).length) =
                      ⟨i2, by simpa using hi2⟩ := hinj (by simpa using heq)
          exact congrArg Fin.val hfin
        subst hi
        exact ((BorPath.Indep.of_step_ne _ (by decide)).of_prefix_left hpre1).of_prefix_right hpre2
      · exact ((BorPath.Indep.of_root_ne heq).of_prefix_left (.trans (.step .fst (.refl _)) hpre1)).of_prefix_right
          (.trans (.step .snd (.refl _)) hpre2)
    have h1' : BorrowAssoc M W none ((ps.map (BorPath.step · .fst)).map BorPath.root ++ []) So1 Sv1 P1 a₁ b₁ T₁ := by
      rw [hmapRoot]; exact h1
    have h2' : BorrowAssoc M W none ((ps.map (BorPath.step · .snd)).map BorPath.root ++ []) So2 Sv2 P2 a₂ b₂ T₂ := by
      rw [hmapRoot]; exact h2
    refine ⟨Sv1, Sv2,
      fun q => (∃ p ∈ ps.map (BorPath.step · .fst), BorPath.Prefix p q) ∨ P1 q,
      fun q => (∃ p ∈ ps.map (BorPath.step · .snd), BorPath.Prefix p q) ∨ P2 q,
      hdv, ?_, fun k hk => (hSv k).mpr hk, ?_,
      .mutLive hl (hstStep .fst a₁ (fun p => .fst (.here _ _))) (fun _ _ h => by cases h) hpd1 (hpcStep .fst) (fun _ h => by cases h) h1',
      .mutLive hl (hstStep .snd a₂ (fun p => .snd (.here _ _))) (fun _ _ h => by cases h) hpd2 (hpcStep .snd) (fun _ h => by cases h) h2'⟩
    · intro q1 q2 hq1 hq2
      rcases hq1 with h1a | h1b <;> rcases hq2 with h2a | h2b
      · exact hfstSnd q1 q2 h1a h2a
      · rcases h1a with ⟨p', hp', hpre⟩; rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
        exact hpd q1 q2 ⟨p, hp, BorPath.Prefix.trans (.step .fst (.refl p)) hpre⟩ ((hPIn q2).mpr (Or.inr h2b))
      · rcases h2a with ⟨p', hp', hpre⟩; rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
        exact (hpd q2 q1 ⟨p, hp, BorPath.Prefix.trans (.step .snd (.refl p)) hpre⟩ ((hPIn q1).mpr (Or.inl h1b))).symm
      · exact hdp q1 q2 h1b h2b
    · intro q hq; rw [hP q]
      rcases hq with (⟨p', hp', hpre⟩ | hq1) | (⟨p', hp', hpre⟩ | hq2)
      · rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
        exact Or.inl ⟨p, hp, BorPath.Prefix.trans (.step .fst (.refl p)) hpre⟩
      · exact Or.inr ((hPIn q).mpr (Or.inl hq1))
      · rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
        exact Or.inl ⟨p, hp, BorPath.Prefix.trans (.step .snd (.refl p)) hpre⟩
      · exact Or.inr ((hPIn q).mpr (Or.inr hq2))
  · injection hmeq with _ hwm; injection hheq with hps _ hwh; subst hwm; subst hps; subst hwh
    rcases hdead with ⟨hd, hbt, hsk, _, _⟩
    cases hbt with | pair hbt1 hbt2 =>
    cases hsk with | pair hsk1 hsk2 =>
    exact ⟨LocEmpty, LocEmpty, PathEmpty, PathEmpty, LocDisj.empty_left _, PathDisj.empty_left _,
      fun _ h => False.elim (h.elim id id), fun _ h => False.elim (h.elim id id),
      .mutDead hd hbt1 hsk1, .mutDead hd hbt2 hsk2⟩

/-- Step lemma for `exeDerefMut`. -/
theorem BorrowAssoc.derefMut_step {M W Sv P ps L ℓ vm vh U}
    (hall : W.allLive L) (hm : M ℓ = some vm)
    (hb : BorrowAssoc M W none [] LocEmpty Sv P
      (.mutVal L (.refLoc ℓ)) (.mutValH ps L (.refVal vh)) (.mutL L (.ref U))) :
    ∃ Sv' P', LocSub Sv' Sv ∧ PathSub P' P ∧
      BorrowAssoc M W none [] LocEmpty Sv' P'
        (.mutVal L vm) (.mutValH (ps.map (BorPath.step · .deref)) L vh) (.mutL L U) := by
  obtain ⟨_, _, _, hmeq, hheq, _, hlive | hdead⟩ := hb.inv_mutL
  · injection hmeq with _ hwm; injection hheq with hps _ hwh; subst hwm; subst hps; subst hwh
    rcases hlive with ⟨hl, hst, _, hpc, _, SoIn, PIn, _, hbin, hP⟩
    obtain ⟨_, _, hre1, hre2, hSvEq, _, hc, hcov⟩ := hbin.inv_ref
    injection hre1 with hℓ; injection hre2 with hvh; subst hℓ; subst hvh
    cases hc with | @ref _ _ v0 _ _ hm0 hnot hin =>
    rw [hm0] at hm; injection hm with hvmEq; subst v0
    have hmapRoot : (ps.map (BorPath.step · .deref)).map BorPath.root = ps.map BorPath.root := by
      simp [List.map_map, Function.comp_def, BorPath.root]
    have hst' : MutStackValid M W (ps.map (BorPath.step · .deref)) L vm := by
      refine ⟨by simp [hst.1], by rw [hmapRoot]; exact hst.2.1, fun i hi1 hi2 => ?_⟩
      have hi1' : i < ps.length := by simpa using hi1
      obtain ⟨hrot, entry, hbor, hlif, hnr, hpath⟩ := hst.2.2 i hi1' hi2
      simp only [List.getElem_map]
      exact ⟨hrot, entry, hbor, hlif, hnr, hpath.trans (.deref hm0 (.here _ _))⟩
    have hpc' : PathCoveredK W none ((ps.map (BorPath.step · .deref)).map BorPath.root ++ [])
        (ps.map (BorPath.step · .deref)) := by
      intro δ e hbor hnr _ p' hp' q hq hni
      rw [hmapRoot]
      rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
      exact hpc δ e hbor hnr trivial p hp q hq (BorPath.not_indep_of_prefix_left (.step .deref (.refl p)) hni)
    have hcov' : LenderCoveredK M W none (ps.map BorPath.root ++ []) _ :=
      fun δ e hbor hnr _ k hk hr => hcov δ e hbor hnr trivial k (Or.inr hk) hr
    have hbin' : ∀ S' vm' vh' U', CellAssoc M S' vm' vh' U' →
        LenderCoveredK M W none (ps.map BorPath.root ++ []) S' →
        BorrowAssoc M W none (ps.map BorPath.root ++ []) S' S' PathEmpty vm' vh' U' := by
      intro S' vm' vh' U' hc'
      induction hc' with
      | unit => intro _; exact .unit _
      | nat n => intro _; exact .nat _ n
      | bool b => intro _; exact .bool _ b
      | pair hd _ _ ih1 ih2 =>
        intro hc0
        exact (BorrowAssoc.pair hd hd (PathDisj.empty_left _)
          (ih1 (fun δ e hb hr _ k hk hreach => hc0 δ e hb hr trivial k (Or.inl hk) hreach))
          (ih2 (fun δ e hb hr _ k hk hreach => hc0 δ e hb hr trivial k (Or.inr hk) hreach))).eq_sets
          (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => by simp [PathUnion, PathEmpty])
      | ref hm' hnot' hin' => intro hc0; exact .ref (.ref hm' hnot' hin') hc0
    have hinner := hbin' _ vm vh U hin hcov'
    rw [← hmapRoot] at hinner
    refine ⟨_, fun q => (∃ p ∈ ps.map (BorPath.step · .deref), BorPath.Prefix p q) ∨ PathEmpty q,
      fun k hk => (hSvEq k).mpr (Or.inr hk), ?_,
      .mutLive hl hst' (fun _ _ h => by cases h) (PathDisj.empty_right _) hpc' (fun _ h => by cases h) hinner⟩
    intro q hq; rw [hP q]
    rcases hq with ⟨p', hp', hpre⟩ | hf
    · rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
      exact Or.inl ⟨p, hp, BorPath.Prefix.trans (.step .deref (.refl p)) hpre⟩
    · exact False.elim hf
  · exact False.elim (World.not_live_and_dead hall hdead.1)

/-- Step lemma for `shareValStep`. -/
theorem ShareAssoc.of_mut {M W Sv P ps L vm vh T}
    (hb : BorrowAssoc M W none [] LocEmpty Sv P (.mutVal L vm) (.mutValH ps L vh) (.mutL L T)) :
    ∃ Sv', LocSub Sv' Sv ∧ ShareAssoc M W Sv' (.shareVal L vm) (.shareValH L vh) (.shareL L T) := by
  obtain ⟨_, _, _, hmeq, hheq, _, hlive | hdead⟩ := hb.inv_mutL
  · injection hmeq with _ hwm; injection hheq with hps _ hwh; subst hwm; subst hps; subst hwh
    rcases hlive with ⟨hl, hst, _, _, _, _, _, _, hbin, _⟩
    have hanc : ∀ δ ∈ ps.map BorPath.root ++ [], δ.lif ∈ L := by
      intro δ hm; simp only [List.append_nil, List.mem_map] at hm
      rcases hm with ⟨p, hp, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hi2 : i < L.length := hst.1 ▸ hi
      rw [(hst.2.2 i hi hi2).1]; exact List.getElem_mem hi2
    obtain ⟨Sv', hsub, hread⟩ := hbin.toReadAssoc
    exact ⟨Sv', hsub, .shareLive hl hanc hread⟩
  · injection hmeq with _ hwm; injection hheq with hps _ hwh; subst hwm; subst hps; subst hwh
    rcases hdead with ⟨hd, _, hsk, _, _⟩
    exact ⟨LocEmpty, fun _ h => False.elim h, .shareDead hd hsk⟩

/-- Step lemma for `splitShareVal`. -/
theorem ShareAssoc.splitShare_step {M W Sv L a₁ a₂ b₁ b₂ T₁ T₂}
    (hs : ShareAssoc M W Sv (.shareVal L (.pair a₁ a₂)) (.shareValH L (.pair b₁ b₂)) (.shareL L (.pair T₁ T₂))) :
    ∃ Sv₁ Sv₂, LocSub (LocUnion Sv₁ Sv₂) Sv ∧
      ShareAssoc M W Sv₁ (.shareVal L a₁) (.shareValH L b₁) (.shareL L T₁) ∧
      ShareAssoc M W Sv₂ (.shareVal L a₂) (.shareValH L b₂) (.shareL L T₂) := by
  cases hs with
  | shareLive hl hanc hr =>
    cases hr with | pair h1 h2 =>
    exact ⟨_, _, fun _ h => h, .shareLive hl hanc h1, .shareLive hl hanc h2⟩
  | shareDead hd hsk =>
    cases hsk with | pair h1 h2 =>
    exact ⟨LocEmpty, LocEmpty, fun _ h => False.elim (h.elim id id), .shareDead hd h1, .shareDead hd h2⟩

/-- Step lemma for `exeDerefShare`. -/
theorem ShareAssoc.derefShare_step {M W Sv L ℓ vm vh U}
    (hall : W.allLive L) (hm : M ℓ = some vm)
    (hs : ShareAssoc M W Sv (.shareVal L (.refLoc ℓ)) (.shareValH L (.refVal vh)) (.shareL L (.ref U))) :
    ∃ Sv', LocSub Sv' Sv ∧ ShareAssoc M W Sv' (.shareVal L vm) (.shareValH L vh) (.shareL L U) := by
  cases hs with
  | shareDead hd _ => exact False.elim (World.not_live_and_dead hall hd)
  | @shareLive _ _ _ _ _ anc hl hanc hr =>
    cases hr with | ref hc hcov =>
    cases hc with | @ref _ _ v0 _ _ hm0 _ hin =>
    rw [hm0] at hm; injection hm with hvmEq; subst v0
    have hcov' : LenderCovered M W anc _ := fun δ e hbor hnr k hk hr => hcov δ e hbor hnr k (Or.inr hk) hr
    have toRead : ∀ S' vm' vh' U', CellAssoc M S' vm' vh' U' → LenderCovered M W anc S' →
        ReadAssoc M W anc S' vm' vh' U' := by
      intro S' vm' vh' U' hc'
      induction hc' with
      | unit => intro _; exact .unit
      | nat n => intro _; exact .nat n
      | bool b => intro _; exact .bool b
      | pair _ _ _ ih1 ih2 =>
        intro hcv
        exact .pair (ih1 (fun δ e hb hr k hk hreach => hcv δ e hb hr k (Or.inl hk) hreach))
                    (ih2 (fun δ e hb hr k hk hreach => hcv δ e hb hr k (Or.inr hk) hreach))
      | ref hm' hnot' hin' => intro hcv; exact .ref (.ref hm' hnot' hin') hcv
    exact ⟨_, fun k hk => Or.inr hk, .shareLive hl hanc (toRead _ vm vh U hin hcov')⟩

/-! #### Unified `StepEffect` & Congruence Lifting Combinators -/

/-- Exact effect of one lockstep simulation step on `(M, W, R)` inside BO lifetime stack `L`,
carrying the precise side conditions needed to frame any disjoint sibling, pop enclosing
`sexec`/`execCont` scopes, and maintain top-level `Assoc`. -/
inductive StepEffect (M : Heap) (W : World) (L : List Lif) (R : Res) :
    Heap → World → Res → Hist → Prop where
  | noop {R' : Res} :
      (∀ k, R'.ownedLocs k ↔ R.ownedLocs k) →
      LocSub R'.directLocs R.directLocs →
      LocSub R'.mutLocs R.mutLocs →
      LocSub R'.shareLocs (LocUnion R.shareLocs R.mutLocs) →
      PathSub R'.mutPaths R.mutPaths →
      PathSub R'.histPaths R.histPaths →
      (∀ α, R'.liveLifs α → R.liveLifs α) →
      (∀ α, R'.futureLifs α → R.futureLifs α) →
      (∀ δ, R'.lendIds δ → R.lendIds δ) →
      (∀ α, R'.endLifs α → R.endLifs α) →
      StepEffect M W L R M W R' []
  | alloc {R' : Res} (ℓ : Loc) (vm : Expr) :
      M ℓ = none →
      (∀ k, R'.ownedLocs k ↔ k = ℓ ∨ R.ownedLocs k) →
      LocSub R'.directLocs (LocUnion (LocSingle ℓ) R.directLocs) →
      LocSub R'.mutLocs R.mutLocs →
      LocSub R'.shareLocs R.shareLocs →
      PathSub R'.mutPaths R.mutPaths →
      PathSub R'.histPaths R.histPaths →
      (∀ α, R'.liveLifs α → R.liveLifs α) →
      (∀ α, R'.futureLifs α → R.futureLifs α) →
      (∀ δ, R'.lendIds δ → R.lendIds δ) →
      (∀ α, R'.endLifs α → R.endLifs α) →
      StepEffect M W L R (M.update ℓ vm) W R' []
  | free {R' : Res} (ℓ : Loc) :
      R.ownedLocs ℓ → R.directLocs ℓ → LenderCovered M W [] (LocSingle ℓ) →
      (∀ k, R'.ownedLocs k ↔ R.ownedLocs k ∧ k ≠ ℓ) →
      LocSub R'.directLocs R.directLocs →
      LocSub R'.mutLocs R.mutLocs →
      LocSub R'.shareLocs R.shareLocs →
      PathSub R'.mutPaths R.mutPaths →
      PathSub R'.histPaths R.histPaths →
      (∀ α, R'.liveLifs α → R.liveLifs α) →
      (∀ α, R'.futureLifs α → R.futureLifs α) →
      (∀ δ, R'.lendIds δ → R.lendIds δ) →
      (∀ α, R'.endLifs α → R.endLifs α) →
      StepEffect M W L R (M.erase ℓ) W R' []
  | newLif {R' : Res} (α : Lif) :
      W.lifs α = .unused → R.futureLifs α →
      (∀ k, R'.ownedLocs k ↔ R.ownedLocs k) →
      LocSub R'.directLocs R.directLocs →
      LocSub R'.mutLocs R.mutLocs →
      LocSub R'.shareLocs R.shareLocs →
      PathSub R'.mutPaths R.mutPaths →
      PathSub R'.histPaths R.histPaths →
      (∀ β, R'.liveLifs β → β = α ∨ R.liveLifs β) →
      (∀ β, R'.futureLifs β → R.futureLifs β ∧ β ≠ α) →
      (∀ δ, R'.lendIds δ → R.lendIds δ) →
      (∀ β, R'.endLifs β → R.endLifs β) →
      StepEffect M W L R M (W.setLif α (.live [] 0)) R' []
  | endLif {R' : Res} (α : Lif) (H Htot : Hist) (k : Nat) :
      W.lifs α = .live Htot k → HistEquiv Htot H → R.liveLifs α →
      (∀ loc, R'.ownedLocs loc ↔ R.ownedLocs loc) →
      LocSub R'.directLocs R.directLocs →
      LocSub R'.mutLocs R.mutLocs →
      LocSub R'.shareLocs R.shareLocs →
      PathSub R'.mutPaths R.mutPaths →
      PathSub R'.histPaths R.histPaths →
      (∀ β, R'.liveLifs β → R.liveLifs β) →
      (∀ β, R'.futureLifs β → R.futureLifs β) →
      (∀ δ, R'.lendIds δ → R.lendIds δ) →
      (∀ β, R'.endLifs β → β = α ∨ R.endLifs β) →
      StepEffect M W L R M (W.setLif α (.dead H)) R' []
  | borrow {R' : Res} (α : Lif) (H : Hist) (k : Nat)
      (So_new Sv_new : LocSet) (P_new : PathSet) (vm vh : Expr) (Tb : Ty) :
      W.lifs α = .live H k → R.liveLifs α →
      BorrowAssoc M W none [] So_new Sv_new P_new vm vh Tb →
      LocSub Sv_new (LocUnion (fun loc => R.ownedLocs loc ∧ R.directLocs loc) R.mutLocs) →
      PathSub P_new R.mutPaths →
      (∀ loc, R'.ownedLocs loc ↔ R.ownedLocs loc) →
      LocSub R'.directLocs R.directLocs →
      LocSub R'.mutLocs (LocUnion (fun loc => R.ownedLocs loc ∧ R.directLocs loc) R.mutLocs) →
      LocSub R'.shareLocs R.shareLocs →
      PathSub R'.mutPaths (fun q => BorPath.Prefix (.base ⟨α, k⟩) q ∨ R.mutPaths q) →
      PathSub R'.histPaths R.histPaths →
      (∀ β, R'.liveLifs β → R.liveLifs β) →
      (∀ β, R'.futureLifs β → R.futureLifs β) →
      (∀ δ, R'.lendIds δ → δ = ⟨α, k⟩ ∨ R.lendIds δ) →
      (∀ β, R'.endLifs β → R.endLifs β) →
      StepEffect M W L R M
        ((W.setLif α (.live H (k + 1))).addBor ⟨α, k⟩ ⟨α, vm, vh, Tb, false, W.nextBirth⟩) R' []
  | reclaim {R' : Res} (δ : BorId) (entry : BorEntry) :
      W.bors δ = some entry → entry.reclaimed = false → W.isDead entry.lif →
      R.lendIds δ → R.endLifs entry.lif →
      (∀ loc, R'.ownedLocs loc ↔ R.ownedLocs loc) →
      LocSub R'.directLocs (LocUnion R.directLocs (ReachLocW M W entry.origMut)) →
      LocSub R'.mutLocs (LocUnion R.mutLocs (ReachLocW M W entry.origMut)) →
      LocSub R'.shareLocs R.shareLocs →
      PathSub R'.mutPaths (fun q => R.mutPaths q ∨ ReachPathW W entry.origHist q) →
      PathSub R'.histPaths R.histPaths →
      (∀ β, R'.liveLifs β → R.liveLifs β) →
      (∀ β, R'.futureLifs β → R.futureLifs β) →
      (∀ δ', R'.lendIds δ' → R.lendIds δ') →
      (∀ β, R'.endLifs β → R.endLifs β) →
      StepEffect M W L R M (W.setBor δ { entry with reclaimed := true }) R' []
  | update {R' : Res} (L_upd L0 : List Lif) (ps : List BorPath) (ℓ : Loc) (U : Ty)
      (S_old S_new : LocSet) (vmOld vhOld vmNew : Expr) (cvNew : CellVal) (wh0 : Expr) {Δ_out : Hist} :
      W.allLive L_upd → LifSubset L0 L_upd →
      ((LifSubset L L_upd ∧ Δ_out = ps.map (fun p => (p, cvNew))) ∨
       ((∀ γ ∈ L, γ ∉ L_upd) ∧ Δ_out = [])) →
      (∀ β ∈ L_upd, β ∈ L ∨ R.liveLifs β) →
      M ℓ = some vmOld → CellAssoc M S_old vmOld vhOld U →
      CellAssoc M S_new vmNew cvNew.toExpr U →
      LenderCovered M W [] S_new → ¬S_new ℓ →
      LocSub S_new R.ownedLocs → LocSub S_new R.directLocs →
      BorrowAssoc M W none [] LocEmpty (LocUnion (LocSingle ℓ) S_old)
        (fun q => ∃ p ∈ ps, BorPath.Prefix p q)
        (.mutVal L0 (.refLoc ℓ)) (.mutValH ps L0 (.refVal wh0)) (.mutL L0 (.ref U)) →
      LocSub (LocUnion (LocSingle ℓ) S_old) R.mutLocs →
      PathSub (fun q => ∃ p ∈ ps, BorPath.Prefix p q) R.mutPaths →
      ((¬R.ownedLocs ℓ ∧ LocDisj R.ownedLocs S_old ∧
          ∀ k, R'.ownedLocs k ↔ (R.ownedLocs k ∧ ¬S_new k) ∨ S_old k) ∨
       (R.ownedLocs ℓ ∧ LocSub S_old R.ownedLocs ∧
          ∀ k, R'.ownedLocs k ↔ R.ownedLocs k)) →
      LocSub R'.directLocs (LocUnion R.directLocs S_old) →
      LocSub R'.mutLocs (LocUnion R.mutLocs S_new) →
      LocSub R'.shareLocs R.shareLocs →
      PathSub R'.mutPaths R.mutPaths →
      PathSub R'.histPaths (PathUnion R.histPaths R.mutPaths) →
      (∀ β, R'.liveLifs β → R.liveLifs β) →
      (∀ β, R'.futureLifs β → R.futureLifs β) →
      (∀ δ, R'.lendIds δ → R.lendIds δ) →
      (∀ β, R'.endLifs β → R.endLifs β) →
      StepEffect M W L R (M.update ℓ vmNew) (W.appendLifs L_upd (ps.map (fun p => (p, cvNew))))
        R' Δ_out

theorem StepEffect.noop_refl (M W L R) : StepEffect M W L R M W R [] :=
  .noop (fun _ => Iff.rfl) (fun _ h => h) (fun _ h => h) (fun _ => Or.inl)
    (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)

theorem StepEffect.noop_weak {M W L R' R} (hw : Res.Weak R' R) : StepEffect M W L R M W R' [] :=
  .noop hw.owned hw.direct hw.mutL (fun k hk => Or.inl (hw.shareL k hk))
    hw.paths hw.hists hw.live hw.future hw.lends hw.ends

/-- `Δ` produced by `StepEffect` is always bounded by `R.mutPaths`. -/
theorem StepEffect.delta_in_mutPaths {M W L R M' W' R' Δ}
    (he : StepEffect M W L R M' W' R' Δ) : HistIn Δ R.mutPaths := by
  cases he with
  | update _ _ _ _ _ _ _ _ _ _ _ _ _ _ hΔ _ _ _ _ _ _ _ _ _ _ hmp _ _ _ _ _ _ _ _ _ _ =>
    rcases hΔ with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · intro e hm; rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
      exact hmp p ⟨p, hp, .refl p⟩
    · exact HistIn.nil _
  | _ => exact HistIn.nil _

/-- `StepEffect` preserves any lifetime `β` owned in `R` (`β ∉ R.liveLifs` cannot appear unless `β = α` in `newLif`)
and updates `W.lifs γ` for any `γ ∈ L` by appending `Δ`. -/
theorem StepEffect.lifs_in_L {M W L R M' W' R' Δ}
    (he : StepEffect M W L R M' W' R' Δ) {γ : Lif} {Htot : Hist} {k : Nat}
    (hγL : γ ∈ L) (hnl : ¬R.liveLifs γ) (hl : W.lifs γ = .live Htot k) :
    W'.lifs γ = .live (Htot ++ Δ) k := by
  cases he with
  | noop => simpa using hl
  | alloc => simpa using hl
  | free => simpa using hl
  | newLif α hu _ _ _ _ _ _ _ _ _ _ _ =>
    have hne : γ ≠ α := fun h => by subst h; rw [hu] at hl; cases hl
    simp [World.setLif, hne, hl]
  | endLif α _ _ _ _ _ hact _ _ _ _ _ _ _ _ _ _ =>
    have hne : γ ≠ α := fun h => hnl (h ▸ hact)
    simp [World.setLif, hne, hl]
  | borrow α _ _ _ _ _ _ _ _ _ hact _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have hne : γ ≠ α := fun h => hnl (h ▸ hact)
    simp [World.addBor, World.setLif, hne, hl]
  | reclaim => simpa [World.setBor] using hl
  | update L_upd _ _ _ _ _ _ _ _ _ _ _ _ _ hΔ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    rcases hΔ with ⟨hLsub, rfl⟩ | ⟨hdisj, rfl⟩
    · exact World.appendLifs_mem_live (hLsub γ hγL) hl
    · rw [World.appendLifs_not_mem (hdisj γ hγL), List.append_nil]; exact hl

/-- Lift a `StepEffect` across weakening `Res.Weak R R_big` (keeping `R'` untouched). -/
theorem StepEffect.weak_in {M W L R R_big M' W' R' Δ}
    (hw : Res.Weak R R_big) (he : StepEffect M W L R M' W' R' Δ) :
    StepEffect M W L R_big M' W' R' Δ := by
  cases he with
  | noop ho hd hm hs hp hh hl hf hle hen =>
    exact .noop (fun k => (ho k).trans (hw.owned k)) (fun k h => hw.direct k (hd k h))
      (fun k h => hw.mutL k (hm k h))
      (fun k h => (hs k h).elim (fun a => Or.inl (hw.shareL k a)) (fun b => Or.inr (hw.mutL k b)))
      (fun q h => hw.paths q (hp q h)) (fun q h => hw.hists q (hh q h))
      (fun α h => hw.live α (hl α h)) (fun α h => hw.future α (hf α h))
      (fun δ h => hw.lends δ (hle δ h)) (fun α h => hw.ends α (hen α h))
  | alloc ℓ vm hfr ho hd hm hs hp hh hl hf hle hen =>
    exact .alloc ℓ vm hfr (fun k => (ho k).trans (by simp [hw.owned k]))
      (fun k h => (hd k h).imp_right (hw.direct k)) (fun k h => hw.mutL k (hm k h))
      (fun k h => hw.shareL k (hs k h)) (fun q h => hw.paths q (hp q h))
      (fun q h => hw.hists q (hh q h)) (fun α h => hw.live α (hl α h))
      (fun α h => hw.future α (hf α h)) (fun δ h => hw.lends δ (hle δ h))
      (fun α h => hw.ends α (hen α h))
  | free ℓ hoℓ hdℓ hcov ho hd hm hs hp hh hl hf hle hen =>
    exact .free ℓ ((hw.owned ℓ).mp hoℓ) (hw.direct ℓ hdℓ) hcov
      (fun k => (ho k).trans (by simp [hw.owned k])) (fun k h => hw.direct k (hd k h))
      (fun k h => hw.mutL k (hm k h)) (fun k h => hw.shareL k (hs k h))
      (fun q h => hw.paths q (hp q h)) (fun q h => hw.hists q (hh q h))
      (fun α h => hw.live α (hl α h)) (fun α h => hw.future α (hf α h))
      (fun δ h => hw.lends δ (hle δ h)) (fun α h => hw.ends α (hen α h))
  | newLif α hu hfut ho hd hm hs hp hh hl hf hle hen =>
    exact .newLif α hu (hw.future α hfut) (fun k => (ho k).trans (hw.owned k))
      (fun k h => hw.direct k (hd k h)) (fun k h => hw.mutL k (hm k h))
      (fun k h => hw.shareL k (hs k h)) (fun q h => hw.paths q (hp q h))
      (fun q h => hw.hists q (hh q h)) (fun β h => (hl β h).imp_right (hw.live β))
      (fun β h => ⟨hw.future β (hf β h).1, (hf β h).2⟩)
      (fun δ h => hw.lends δ (hle δ h)) (fun β h => hw.ends β (hen β h))
  | endLif α H Htot k hl0 heq hlive ho hd hm hs hp hh hl hf hle hen =>
    exact .endLif α H Htot k hl0 heq (hw.live α hlive) (fun loc => (ho loc).trans (hw.owned loc))
      (fun loc h => hw.direct loc (hd loc h)) (fun loc h => hw.mutL loc (hm loc h))
      (fun loc h => hw.shareL loc (hs loc h)) (fun q h => hw.paths q (hp q h))
      (fun q h => hw.hists q (hh q h)) (fun β h => hw.live β (hl β h))
      (fun β h => hw.future β (hf β h)) (fun δ h => hw.lends δ (hle δ h))
      (fun β h => (hen β h).imp_right (hw.ends β))
  | borrow α H k So_n Sv_n P_n vm vh Tb hl0 hlive hb hSv hP ho hd hm hs hp hh hl hf hle hen =>
    exact .borrow α H k So_n Sv_n P_n vm vh Tb hl0 (hw.live α hlive) hb
      (fun loc h => (hSv loc h).elim (fun ⟨a, b⟩ => Or.inl ⟨(hw.owned loc).mp a, hw.direct loc b⟩)
                                     (fun c => Or.inr (hw.mutL loc c)))
      (fun q h => hw.paths q (hP q h)) (fun loc => (ho loc).trans (hw.owned loc))
      (fun loc h => hw.direct loc (hd loc h))
      (fun loc h => (hm loc h).elim (fun ⟨a, b⟩ => Or.inl ⟨(hw.owned loc).mp a, hw.direct loc b⟩)
                                    (fun c => Or.inr (hw.mutL loc c)))
      (fun loc h => hw.shareL loc (hs loc h)) (fun q h => (hp q h).imp_right (hw.paths q))
      (fun q h => hw.hists q (hh q h)) (fun β h => hw.live β (hl β h))
      (fun β h => hw.future β (hf β h)) (fun δ h => (hle δ h).imp_right (hw.lends δ))
      (fun β h => hw.ends β (hen β h))
  | reclaim δ entry hbor hnr hdead hle0 hend0 ho hd hm hs hp hh hl hf hle hen =>
    exact .reclaim δ entry hbor hnr hdead (hw.lends δ hle0) (hw.ends _ hend0)
      (fun loc => (ho loc).trans (hw.owned loc)) (fun loc h => (hd loc h).imp_left (hw.direct loc))
      (fun loc h => (hm loc h).imp_left (hw.mutL loc)) (fun loc h => hw.shareL loc (hs loc h))
      (fun q h => (hp q h).imp_left (hw.paths q)) (fun q h => hw.hists q (hh q h))
      (fun β h => hw.live β (hl β h)) (fun β h => hw.future β (hf β h))
      (fun δ' h => hw.lends δ' (hle δ' h)) (fun β h => hw.ends β (hen β h))
  | update L_upd L0 ps ℓ U S_old S_new vmOld vhOld vmNew cvNew wh0
      hallL hL0 hΔ hactL hmOld hOld hNew hcovNew hnotℓ hSno hSnd hbMut hml hmp
      hown hd hm hs hp hh hl hf hle hen =>
    refine .update L_upd L0 ps ℓ U S_old S_new vmOld vhOld vmNew cvNew wh0
      hallL hL0 hΔ (fun β hβ => (hactL β hβ).imp_right (hw.live β))
      hmOld hOld hNew hcovNew hnotℓ (fun k hk => (hw.owned k).mp (hSno k hk))
      (fun k hk => hw.direct k (hSnd k hk)) hbMut
      (fun k hk => hw.mutL k (hml k hk)) (fun q hq => hw.paths q (hmp q hq)) ?_
      (fun k h => (hd k h).imp_left (hw.direct k)) (fun k h => (hm k h).imp_left (hw.mutL k))
      (fun k h => hw.shareL k (hs k h)) (fun q h => hw.paths q (hp q h))
      (fun q h => (hh q h).elim (fun a => Or.inl (hw.hists q a)) (fun b => Or.inr (hw.paths q b)))
      (fun β h => hw.live β (hl β h)) (fun β h => hw.future β (hf β h))
      (fun δ h => hw.lends δ (hle δ h)) (fun β h => hw.ends β (hen β h))
    rcases hown with ⟨hnℓ, hds, ho⟩ | ⟨hℓ, hss, ho⟩
    · exact Or.inl ⟨fun h => hnℓ ((hw.owned ℓ).mpr h),
        fun k ⟨hk, hso⟩ => hds k ⟨(hw.owned k).mpr hk, hso⟩,
        fun k => (ho k).trans (by simp [hw.owned k])⟩
    · exact Or.inr ⟨(hw.owned ℓ).mp hℓ, fun k hk => (hw.owned k).mp (hss k hk),
        fun k => (ho k).trans (hw.owned k)⟩

/-- Helper: preserve `HistOk W L R_out Hmid` across any `StepEffect` on a sub-footprint `R₁ ≤ R_out`. -/
theorem StepEffect.pres_histOk {M W L R_act R_out M' W' R_act' R_out' Δ Hmid}
    (hwf : World.WellFormed M W) (he : StepEffect M W L R_act M' W' R_act' Δ)
    (hliveSub : ∀ α, R_act.liveLifs α → R_out'.liveLifs α)
    (hlivePres : ∀ α, R_out.liveLifs α → R_out'.liveLifs α)
    (hok : HistOk W L R_out Hmid) : HistOk W' L R_out' Hmid := by
  cases he with
  | noop | alloc | free =>
    intro p cv hm; obtain ⟨hbn, hp⟩ := hok p cv hm
    exact ⟨hbn, fun δ e hbor hr q hq hni => (hp δ e hbor hr q hq hni).imp_right (hlivePres _)⟩
  | newLif α hu _ _ _ _ _ _ _ _ _ _ _ =>
    let W' := W.setLif α (.live [] 0)
    have hlive : ∀ β, W.isLive β → W'.isLive β := fun β hβ => by
      obtain ⟨H, k, h⟩ := hβ
      have hne : β ≠ α := fun heq => by subst heq; rw [hu] at h; cases h
      exact ⟨H, k, by simp [W', World.setLif, hne, h]⟩
    have hdead : ∀ β, W.isDead β → W'.isDead β := fun β hβ => by
      obtain ⟨H, h⟩ := hβ
      have hne : β ≠ α := fun heq => by subst heq; rw [hu] at h; cases h
      exact ⟨H, by simp [W', World.setLif, hne, h]⟩
    intro p cv hm; obtain ⟨hbn, hp⟩ := hok p cv hm
    refine ⟨hbn, fun δ e hbor hr q hq hni => ?_⟩
    have hdecH := ((hwf.1 δ e hbor).2.2.2.2 hr).2.2.2.1
    exact (hp δ e hbor hr q ((ReachPathW.world_iff_of_decided hdecH hlive hdead q).mp hq) hni).imp_right
      (hlivePres _)
  | endLif α H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have hliveRev : ∀ β, (W.setLif α (.dead H)).isLive β → W.isLive β := by
      intro β ⟨H', k', h⟩; by_cases heq : β = α
      · subst heq; simp [World.setLif] at h
      · simp [World.setLif, heq] at h; exact ⟨H', k', h⟩
    intro p cv hm; obtain ⟨hbn, hp⟩ := hok p cv hm
    exact ⟨hbn, fun δ e hbor hr q hq hni =>
      (hp δ e hbor hr q (hq.mono_world hliveRev) hni).imp_right (hlivePres _)⟩
  | borrow α H k _ _ _ vm vh Tb hl0 hactL _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    let δ0 : BorId := ⟨α, k⟩
    let W' := (W.setLif α (.live H (k + 1))).addBor δ0 ⟨α, vm, vh, Tb, false, W.nextBirth⟩
    have hliveRev : ∀ β, W'.isLive β → W.isLive β := by
      intro β ⟨H', k', h⟩; by_cases heq : β = α
      · subst heq; exact ⟨H, k, hl0⟩
      · simp [W', World.addBor, World.setLif, heq] at h; exact ⟨H', k', h⟩
    intro p cv hm; obtain ⟨hbn, hp⟩ := hok p cv hm
    refine ⟨by by_cases heq : p.root = ⟨α, k⟩ <;> simp [World.addBor, World.setLif, heq, hbn],
      fun δ e hbor hr q hq hni => ?_⟩
    by_cases hδ : δ = ⟨α, k⟩
    · subst hδ; exact Or.inr (hliveSub α hactL)
    · have hbor' : W.bors δ = some e := by simpa [World.addBor, World.setLif, hδ] using hbor
      exact (hp δ e hbor' hr q (hq.mono_world hliveRev) hni).imp_right (hlivePres _)
  | reclaim δ entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro p cv hm; obtain ⟨hbn, hp⟩ := hok p cv hm
    refine ⟨by by_cases heq : p.root = δ <;> simp [World.setBor, heq, hbn],
      fun δ' e' hbor' hr' q hq hni => ?_⟩
    have hne : δ' ≠ δ := fun heq => by subst heq; simp [World.setBor] at hbor'; subst hbor'; simp at hr'
    have hborW : W.bors δ' = some e' := by simpa [World.setBor, hne] using hbor'
    exact (hp δ' e' hborW hr' q (hq.mono_world (fun _ h => h)) hni).imp_right (hlivePres _)
  | update =>
    intro p cv hm; obtain ⟨hbn, hp⟩ := hok p cv hm
    exact ⟨hbn, fun δ e hbor hr q hq hni =>
      (hp δ e hbor hr q (hq.mono_world (fun _ => World.appendLifs_isLive_iff.mp)) hni).imp_right
        (hlivePres _)⟩

/-- Polymorphic frame-lifting theorem handling BOTH `ExprAssoc` and `BOAssoc` uniformly
across all 8 `StepEffect` cases with zero duplication. -/
private theorem StepEffect.frame_poly {M W L R₁ R₂ M' W' R₁' Δ}
    {P : Heap → World → Res → Prop}
    (hwf : World.WellFormed M W) (hdisj : Res.Disj R₁ R₂)
    (hnoLiveL : ∀ γ ∈ L, ¬R₂.liveLifs γ)
    (he : StepEffect M W L R₁ M' W' R₁' Δ)
    (hclip : ∀ R, P M W R → P M W (R.clip M W))
    (hown_dom : ∀ R, P M W R → ∀ k, R.ownedLocs k → M k ≠ none)
    (havoid : ∀ R δ entry, W.bors δ = some entry → entry.reclaimed = false →
      W.isDead entry.lif → ¬R.liveLifs entry.lif → P M W R → P M W (R.avoidBor M W entry))
    (hdich : ∀ R L0 ps ℓ U S_old vmOld vhOld wh0, W.allLive L0 → M ℓ = some vmOld →
      CellAssoc M S_old vmOld vhOld U →
      BorrowAssoc M W none [] LocEmpty (LocUnion (LocSingle ℓ) S_old)
        (fun q => ∃ p ∈ ps, BorPath.Prefix p q) (.mutVal L0 (.refLoc ℓ)) (.mutValH ps L0 (.refVal wh0)) (.mutL L0 (.ref U)) →
      LocDisj R.directLocs (LocUnion (LocSingle ℓ) S_old) → P M W R →
      (R.ownedLocs ℓ ∧ LocSub S_old R.ownedLocs) ∨ (¬R.ownedLocs ℓ ∧ LocDisj R.ownedLocs S_old))
    (h_alloc : ∀ R ℓ vm, M ℓ = none → P M W R → P (M.update ℓ vm) W R)
    (h_free : ∀ R ℓ, Res.Disj R₁ R → R₁.ownedLocs ℓ → R₁.directLocs ℓ →
      LenderCovered M W [] (LocSingle ℓ) → P M W R → P (M.erase ℓ) W R)
    (h_newLif : ∀ R α, Res.Disj R₁ R → W.lifs α = .unused → R₁.futureLifs α →
      P M W R → P M (W.setLif α (.live [] 0)) R)
    (h_endLif : ∀ R α H Htot k, Res.Disj R₁ R → W.lifs α = .live Htot k → HistEquiv Htot H →
      R₁.liveLifs α → P M W R → P M (W.setLif α (.dead H)) R)
    (h_borrow : ∀ R α H k So_n Sv_n P_n vm vh Tb, Res.Disj R₁ R → W.lifs α = .live H k →
      R₁.liveLifs α → BorrowAssoc M W none [] So_n Sv_n P_n vm vh Tb →
      LocSub Sv_n (LocUnion (fun loc => R₁.ownedLocs loc ∧ R₁.directLocs loc) R₁.mutLocs) →
      PathSub P_n R₁.mutPaths → P M W R →
      P M ((W.setLif α (.live H (k + 1))).addBor ⟨α, k⟩ ⟨α, vm, vh, Tb, false, W.nextBirth⟩) R)
    (h_reclaim : ∀ R δ entry, Res.Disj R₁ R → W.bors δ = some entry → W.isDead entry.lif →
      R₁.lendIds δ → P M W R → P M (W.setBor δ { entry with reclaimed := true }) R)
    (h_update : ∀ R L_upd L0 ps ℓ U S_old S_new vmOld vhOld vmNew cvNew wh0,
      Res.Disj R₁ R → W.allLive L_upd → LifSubset L0 L_upd → (∀ β ∈ L_upd, ¬R.liveLifs β) →
      M ℓ = some vmOld → CellAssoc M S_old vmOld vhOld U →
      CellAssoc M S_new vmNew cvNew.toExpr U → LenderCovered M W [] S_new → ¬S_new ℓ →
      LocSub S_new R₁.ownedLocs → LocSub S_new R₁.directLocs →
      BorrowAssoc M W none [] LocEmpty (LocUnion (LocSingle ℓ) S_old)
        (fun q => ∃ p ∈ ps, BorPath.Prefix p q) (.mutVal L0 (.refLoc ℓ)) (.mutValH ps L0 (.refVal wh0)) (.mutL L0 (.ref U)) →
      LocSub (LocUnion (LocSingle ℓ) S_old) R₁.mutLocs →
      PathSub (fun q => ∃ p ∈ ps, BorPath.Prefix p q) R₁.mutPaths →
      P M W R →
      P (M.update ℓ vmNew) (W.appendLifs L_upd (ps.map (fun p => (p, cvNew))))
        (R.withOwned (updateOwned ℓ S_old S_new R.ownedLocs)))
    (h2 : P M W R₂) :
    ∃ R₂', Res.Disj R₁' R₂' ∧ P M' W' R₂' ∧
      StepEffect M W L (Res.union R₁ R₂) M' W' (Res.union R₁' R₂') Δ := by
  let Rc := R₂.clip M W
  have h2c : P M W Rc := hclip R₂ h2
  have hwc : Res.Weak Rc R₂ := Res.clip_weak M W R₂
  have hdc : Res.Disj R₁ Rc := hdisj.mono (.refl _) hwc
  have hnlc : ∀ γ ∈ L, ¬Rc.liveLifs γ := fun γ hγ h => hnoLiveL γ hγ h.1
  have hown_c := hown_dom Rc h2c
  cases he with
  | noop ho hd hm hs hp hh hl hf hle hen =>
    refine ⟨Rc, ?_, h2c,
      StepEffect.weak_in ((Res.Weak.refl R₁).union_mono hwc)
        (.noop (fun k => by simp [Res.union, LocUnion, ho k])
          (fun k h => h.elim (fun a => Or.inl (hd k a)) Or.inr)
          (fun k h => h.elim (fun a => Or.inl (hm k a)) Or.inr)
          (fun k h => h.elim (fun a => (hs k a).elim (fun x => Or.inl (Or.inl x)) (fun y => Or.inr (Or.inl y)))
                             (fun b => Or.inl (Or.inr b)))
          (fun q h => h.elim (fun a => Or.inl (hp q a)) Or.inr)
          (fun q h => h.elim (fun a => Or.inl (hh q a)) Or.inr)
          (fun α h => h.elim (fun a => Or.inl (hl α a)) Or.inr)
          (fun α h => h.elim (fun a => Or.inl (hf α a)) Or.inr)
          (fun δ h => h.elim (fun a => Or.inl (hle δ a)) Or.inr)
          (fun α h => h.elim (fun a => Or.inl (hen α a)) Or.inr))⟩
    exact {
      owned := fun k ⟨a, b⟩ => hdc.owned k ⟨(ho k).mp a, b⟩
      directMutL := LocDisj.mono hd (fun _ h => h) hdc.directMutL
      directMutR := LocDisj.mono (fun _ h => h) hm hdc.directMutR
      directShareL := LocDisj.mono hd (fun _ h => h) hdc.directShareL
      directShareR := fun k ⟨a, b⟩ => (hs k b).elim
        (fun b1 => hdc.directShareR k ⟨a, b1⟩) (fun b2 => hdc.directMutR k ⟨a, b2⟩)
      mutMut := LocDisj.mono hm (fun _ h => h) hdc.mutMut
      mutShareL := LocDisj.mono hm (fun _ h => h) hdc.mutShareL
      mutShareR := fun k ⟨a, b⟩ => (hs k b).elim
        (fun b1 => hdc.mutShareR k ⟨a, b1⟩) (fun b2 => hdc.mutMut k ⟨b2, a⟩)
      paths := PathDisj.mono hp (fun _ h => h) hdc.paths
      histMutL := PathDisj.mono hh (fun _ h => h) hdc.histMutL
      histMutR := PathDisj.mono (fun _ h => h) hp hdc.histMutR
      histHist := PathDisj.mono hh (fun _ h => h) hdc.histHist
      live := fun α ⟨a, b⟩ => hdc.live α ⟨hl α a, b⟩
      future := fun α ⟨a, b⟩ => hdc.future α ⟨hf α a, b⟩
      lends := fun δ ⟨a, b⟩ => hdc.lends δ ⟨hle δ a, b⟩
      liveEndL := fun α ⟨a, b⟩ => hdc.liveEndL α ⟨hl α a, b⟩
      liveEndR := fun α ⟨a, b⟩ => hdc.liveEndR α ⟨a, hen α b⟩
    }
  | alloc ℓ vm hfr ho hd hm hs hp hh hl hf hle hen =>
    have hnotOwn : ¬Rc.ownedLocs ℓ := fun h => hown_c ℓ h hfr
    have hnotMut : ¬Rc.mutLocs ℓ := fun h => h.2 hfr
    have hnotSh : ¬Rc.shareLocs ℓ := fun h => h.2 hfr
    refine ⟨Rc, ?_, h_alloc Rc ℓ vm hfr h2c,
      StepEffect.weak_in ((Res.Weak.refl R₁).union_mono hwc)
        (.alloc ℓ vm hfr (fun k => by simp [Res.union, LocUnion, ho k]; tauto)
          (fun k h => h.elim (fun a => (hd k a).imp_right Or.inl) (fun b => Or.inr (Or.inr b)))
          (fun k h => h.elim (fun a => Or.inl (hm k a)) Or.inr)
          (fun k h => h.elim (fun a => Or.inl (hs k a)) Or.inr)
          (fun q h => h.elim (fun a => Or.inl (hp q a)) Or.inr)
          (fun q h => h.elim (fun a => Or.inl (hh q a)) Or.inr)
          (fun α h => h.elim (fun a => Or.inl (hl α a)) Or.inr)
          (fun α h => h.elim (fun a => Or.inl (hf α a)) Or.inr)
          (fun δ h => h.elim (fun a => Or.inl (hle δ a)) Or.inr)
          (fun α h => h.elim (fun a => Or.inl (hen α a)) Or.inr))⟩
    exact {
      owned := fun k ⟨a, b⟩ => ((ho k).mp a).elim (fun heq => hnotOwn (heq ▸ b)) (fun a' => hdc.owned k ⟨a', b⟩)
      directMutL := fun k ⟨a, b⟩ => (hd k a).elim (fun heq => hnotMut (heq ▸ b)) (fun a' => hdc.directMutL k ⟨a', b⟩)
      directMutR := LocDisj.mono (fun _ h => h) hm hdc.directMutR
      directShareL := fun k ⟨a, b⟩ => (hd k a).elim (fun heq => hnotSh (heq ▸ b)) (fun a' => hdc.directShareL k ⟨a', b⟩)
      directShareR := LocDisj.mono (fun _ h => h) hs hdc.directShareR
      mutMut := LocDisj.mono hm (fun _ h => h) hdc.mutMut
      mutShareL := LocDisj.mono hm (fun _ h => h) hdc.mutShareL
      mutShareR := LocDisj.mono (fun _ h => h) hs hdc.mutShareR
      paths := PathDisj.mono hp (fun _ h => h) hdc.paths
      histMutL := PathDisj.mono hh (fun _ h => h) hdc.histMutL
      histMutR := PathDisj.mono (fun _ h => h) hp hdc.histMutR
      histHist := PathDisj.mono hh (fun _ h => h) hdc.histHist
      live := fun α ⟨a, b⟩ => hdc.live α ⟨hl α a, b⟩
      future := fun α ⟨a, b⟩ => hdc.future α ⟨hf α a, b⟩
      lends := fun δ ⟨a, b⟩ => hdc.lends δ ⟨hle δ a, b⟩
      liveEndL := fun α ⟨a, b⟩ => hdc.liveEndL α ⟨hl α a, b⟩
      liveEndR := fun α ⟨a, b⟩ => hdc.liveEndR α ⟨a, hen α b⟩
    }
  | free ℓ hoℓ hdℓ hcov ho hd hm hs hp hh hl hf hle hen =>
    have hnotOwn : ¬Rc.ownedLocs ℓ := fun h => hdc.owned ℓ ⟨hoℓ, h⟩
    refine ⟨Rc, ?_, h_free Rc ℓ hdc hoℓ hdℓ hcov h2c,
      StepEffect.weak_in ((Res.Weak.refl R₁).union_mono hwc)
        (.free ℓ (Or.inl hoℓ) (Or.inl hdℓ) hcov (fun k => by
            simp only [Res.union, LocUnion, ho k]
            exact ⟨fun h => h.elim (fun ⟨a, n⟩ => ⟨Or.inl a, n⟩) (fun b => ⟨Or.inr b, fun e => hnotOwn (e ▸ b)⟩),
                   fun ⟨h, n⟩ => h.elim (fun a => Or.inl ⟨a, n⟩) Or.inr⟩)
          (fun k h => h.elim (fun a => Or.inl (hd k a)) Or.inr)
          (fun k h => h.elim (fun a => Or.inl (hm k a)) Or.inr)
          (fun k h => h.elim (fun a => Or.inl (hs k a)) Or.inr)
          (fun q h => h.elim (fun a => Or.inl (hp q a)) Or.inr)
          (fun q h => h.elim (fun a => Or.inl (hh q a)) Or.inr)
          (fun α h => h.elim (fun a => Or.inl (hl α a)) Or.inr)
          (fun α h => h.elim (fun a => Or.inl (hf α a)) Or.inr)
          (fun δ h => h.elim (fun a => Or.inl (hle δ a)) Or.inr)
          (fun α h => h.elim (fun a => Or.inl (hen α a)) Or.inr))⟩
    exact {
      owned := fun k ⟨a, b⟩ => hdc.owned k ⟨((ho k).mp a).1, b⟩
      directMutL := LocDisj.mono hd (fun _ h => h) hdc.directMutL
      directMutR := LocDisj.mono (fun _ h => h) hm hdc.directMutR
      directShareL := LocDisj.mono hd (fun _ h => h) hdc.directShareL
      directShareR := LocDisj.mono (fun _ h => h) hs hdc.directShareR
      mutMut := LocDisj.mono hm (fun _ h => h) hdc.mutMut
      mutShareL := LocDisj.mono hm (fun _ h => h) hdc.mutShareL
      mutShareR := LocDisj.mono (fun _ h => h) hs hdc.mutShareR
      paths := PathDisj.mono hp (fun _ h => h) hdc.paths
      histMutL := PathDisj.mono hh (fun _ h => h) hdc.histMutL
      histMutR := PathDisj.mono (fun _ h => h) hp hdc.histMutR
      histHist := PathDisj.mono hh (fun _ h => h) hdc.histHist
      live := fun α ⟨a, b⟩ => hdc.live α ⟨hl α a, b⟩
      future := fun α ⟨a, b⟩ => hdc.future α ⟨hf α a, b⟩
      lends := fun δ ⟨a, b⟩ => hdc.lends δ ⟨hle δ a, b⟩
      liveEndL := fun α ⟨a, b⟩ => hdc.liveEndL α ⟨hl α a, b⟩
      liveEndR := fun α ⟨a, b⟩ => hdc.liveEndR α ⟨a, hen α b⟩
    }
  | newLif α hu hfut ho hd hm hs hp hh hl hf hle hen =>
    have hnotLive : ¬Rc.liveLifs α := fun h => h.2 hu
    have hnotEnd : ¬Rc.endLifs α := fun h => by obtain ⟨H, h'⟩ := h.2; rw [hu] at h'; cases h'
    have hnotFut : ¬Rc.futureLifs α := fun h => hdc.future α ⟨hfut, h⟩
    refine ⟨Rc, ?_, h_newLif Rc α hdc hu hfut h2c,
      StepEffect.weak_in ((Res.Weak.refl R₁).union_mono hwc)
        (.newLif α hu (Or.inl hfut) (fun k => by simp [Res.union, LocUnion, ho k])
          (fun k h => h.elim (fun a => Or.inl (hd k a)) Or.inr)
          (fun k h => h.elim (fun a => Or.inl (hm k a)) Or.inr)
          (fun k h => h.elim (fun a => Or.inl (hs k a)) Or.inr)
          (fun q h => h.elim (fun a => Or.inl (hp q a)) Or.inr)
          (fun q h => h.elim (fun a => Or.inl (hh q a)) Or.inr)
          (fun β h => h.elim (fun a => (hl β a).imp_right Or.inl) (fun b => Or.inr (Or.inr b)))
          (fun β h => h.elim (fun a => ⟨Or.inl (hf β a).1, (hf β a).2⟩)
                             (fun b => ⟨Or.inr b, fun heq => hnotFut (heq ▸ b)⟩))
          (fun δ h => h.elim (fun a => Or.inl (hle δ a)) Or.inr)
          (fun β h => h.elim (fun a => Or.inl (hen β a)) Or.inr))⟩
    exact {
      owned := fun k ⟨a, b⟩ => hdc.owned k ⟨(ho k).mp a, b⟩
      directMutL := LocDisj.mono hd (fun _ h => h) hdc.directMutL
      directMutR := LocDisj.mono (fun _ h => h) hm hdc.directMutR
      directShareL := LocDisj.mono hd (fun _ h => h) hdc.directShareL
      directShareR := LocDisj.mono (fun _ h => h) hs hdc.directShareR
      mutMut := LocDisj.mono hm (fun _ h => h) hdc.mutMut
      mutShareL := LocDisj.mono hm (fun _ h => h) hdc.mutShareL
      mutShareR := LocDisj.mono (fun _ h => h) hs hdc.mutShareR
      paths := PathDisj.mono hp (fun _ h => h) hdc.paths
      histMutL := PathDisj.mono hh (fun _ h => h) hdc.histMutL
      histMutR := PathDisj.mono (fun _ h => h) hp hdc.histMutR
      histHist := PathDisj.mono hh (fun _ h => h) hdc.histHist
      live := fun β ⟨a, b⟩ => (hl β a).elim (fun heq => hnotLive (heq ▸ b)) (fun a' => hdc.live β ⟨a', b⟩)
      future := fun β ⟨a, b⟩ => hdc.future β ⟨(hf β a).1, b⟩
      lends := fun δ ⟨a, b⟩ => hdc.lends δ ⟨hle δ a, b⟩
      liveEndL := fun β ⟨a, b⟩ => (hl β a).elim (fun heq => hnotEnd (heq ▸ b)) (fun a' => hdc.liveEndL β ⟨a', b⟩)
      liveEndR := fun β ⟨a, b⟩ => hdc.liveEndR β ⟨a, hen β b⟩
    }
  | endLif α H Htot k hl0 heq hactL ho hd hm hs hp hh hl hf hle hen =>
    have hnotLive : ¬Rc.liveLifs α := fun h => hdc.live α ⟨hactL, h⟩
    refine ⟨Rc, ?_, h_endLif Rc α H Htot k hdc hl0 heq hactL h2c,
      StepEffect.weak_in ((Res.Weak.refl R₁).union_mono hwc)
        (.endLif α H Htot k hl0 heq (Or.inl hactL) (fun loc => by simp [Res.union, LocUnion, ho loc])
          (fun loc h => h.elim (fun a => Or.inl (hd loc a)) Or.inr)
          (fun loc h => h.elim (fun a => Or.inl (hm loc a)) Or.inr)
          (fun loc h => h.elim (fun a => Or.inl (hs loc a)) Or.inr)
          (fun q h => h.elim (fun a => Or.inl (hp q a)) Or.inr)
          (fun q h => h.elim (fun a => Or.inl (hh q a)) Or.inr)
          (fun β h => h.elim (fun a => Or.inl (hl β a)) Or.inr)
          (fun β h => h.elim (fun a => Or.inl (hf β a)) Or.inr)
          (fun δ h => h.elim (fun a => Or.inl (hle δ a)) Or.inr)
          (fun β h => h.elim (fun a => (hen β a).imp_right Or.inl) (fun b => Or.inr (Or.inr b))))⟩
    exact {
      owned := fun loc ⟨a, b⟩ => hdc.owned loc ⟨(ho loc).mp a, b⟩
      directMutL := LocDisj.mono hd (fun _ h => h) hdc.directMutL
      directMutR := LocDisj.mono (fun _ h => h) hm hdc.directMutR
      directShareL := LocDisj.mono hd (fun _ h => h) hdc.directShareL
      directShareR := LocDisj.mono (fun _ h => h) hs hdc.directShareR
      mutMut := LocDisj.mono hm (fun _ h => h) hdc.mutMut
      mutShareL := LocDisj.mono hm (fun _ h => h) hdc.mutShareL
      mutShareR := LocDisj.mono (fun _ h => h) hs hdc.mutShareR
      paths := PathDisj.mono hp (fun _ h => h) hdc.paths
      histMutL := PathDisj.mono hh (fun _ h => h) hdc.histMutL
      histMutR := PathDisj.mono (fun _ h => h) hp hdc.histMutR
      histHist := PathDisj.mono hh (fun _ h => h) hdc.histHist
      live := fun β ⟨a, b⟩ => hdc.live β ⟨hl β a, b⟩
      future := fun β ⟨a, b⟩ => hdc.future β ⟨hf β a, b⟩
      lends := fun δ ⟨a, b⟩ => hdc.lends δ ⟨hle δ a, b⟩
      liveEndL := fun β ⟨a, b⟩ => hdc.liveEndL β ⟨hl β a, b⟩
      liveEndR := fun β ⟨a, b⟩ => (hen β b).elim (fun heq => hnotLive (heq ▸ a)) (fun b' => hdc.liveEndR β ⟨a, b'⟩)
    }
  | borrow α H k So_n Sv_n P_n vm vh Tb hl0 hactL hb hSv hP ho hd hm hs hp hh hl hf hle hen =>
    have hnone0 : W.bors ⟨α, k⟩ = none := by
      cases h : W.bors ⟨α, k⟩ with
      | none => rfl
      | some e => exact False.elim (Nat.lt_irrefl k ((hwf.1 ⟨α, k⟩ e h).2.2.2.1 H k hl0))
    refine ⟨Rc, ?_, h_borrow Rc α H k So_n Sv_n P_n vm vh Tb hdc hl0 hactL hb hSv hP h2c,
      StepEffect.weak_in ((Res.Weak.refl R₁).union_mono hwc)
        (.borrow α H k So_n Sv_n P_n vm vh Tb hl0 (Or.inl hactL) hb
          (fun loc h => (hSv loc h).elim (fun ⟨a, b⟩ => Or.inl ⟨Or.inl a, Or.inl b⟩) (fun c => Or.inr (Or.inl c)))
          (fun q h => Or.inl (hP q h))
          (fun loc => by simp [Res.union, LocUnion, ho loc])
          (fun loc h => h.elim (fun a => Or.inl (hd loc a)) Or.inr)
          (fun loc h => h.elim (fun a => (hm loc a).elim (fun ⟨x, y⟩ => Or.inl ⟨Or.inl x, Or.inl y⟩)
                                                         (fun z => Or.inr (Or.inl z)))
                               (fun b => Or.inr (Or.inr b)))
          (fun loc h => h.elim (fun a => Or.inl (hs loc a)) Or.inr)
          (fun q h => h.elim (fun a => (hp q a).imp_right Or.inl) (fun b => Or.inr (Or.inr b)))
          (fun q h => h.elim (fun a => Or.inl (hh q a)) Or.inr)
          (fun β h => h.elim (fun a => Or.inl (hl β a)) Or.inr)
          (fun β h => h.elim (fun a => Or.inl (hf β a)) Or.inr)
          (fun δ h => h.elim (fun a => (hle δ a).imp_right Or.inl) (fun b => Or.inr (Or.inr b)))
          (fun β h => h.elim (fun a => Or.inl (hen β a)) Or.inr))⟩
    exact {
      owned := fun loc ⟨a, b⟩ => hdc.owned loc ⟨(ho loc).mp a, b⟩
      directMutL := LocDisj.mono hd (fun _ h => h) hdc.directMutL
      directMutR := fun loc ⟨a, b⟩ => (hm loc b).elim
        (fun ⟨bo, _⟩ => hdc.owned loc ⟨bo, a.2.1⟩) (fun bm => hdc.directMutR loc ⟨a, bm⟩)
      directShareL := LocDisj.mono hd (fun _ h => h) hdc.directShareL
      directShareR := LocDisj.mono (fun _ h => h) hs hdc.directShareR
      mutMut := fun loc ⟨a, b⟩ => (hm loc a).elim
        (fun ⟨_, ad⟩ => hdc.directMutL loc ⟨ad, b⟩) (fun am => hdc.mutMut loc ⟨am, b⟩)
      mutShareL := fun loc ⟨a, b⟩ => (hm loc a).elim
        (fun ⟨_, ad⟩ => hdc.directShareL loc ⟨ad, b⟩) (fun am => hdc.mutShareL loc ⟨am, b⟩)
      mutShareR := LocDisj.mono (fun _ h => h) hs hdc.mutShareR
      paths := fun q1 q2 hq1 hq2 => (hp q1 hq1).elim
        (fun hpre => BorPath.Indep.of_root_ne fun hrt => hq2.2 (hrt ▸ hpre.root_eq.symm ▸ hnone0))
        (fun hq1' => hdc.paths q1 q2 hq1' hq2)
      histMutL := PathDisj.mono hh (fun _ h => h) hdc.histMutL
      histMutR := fun q1 q2 hq1 hq2 => (hp q2 hq2).elim
        (fun hpre => BorPath.Indep.of_root_ne fun hrt => hq1.2 (hrt.symm ▸ hpre.root_eq.symm ▸ hnone0))
        (fun hq2' => hdc.histMutR q1 q2 hq1 hq2')
      histHist := PathDisj.mono hh (fun _ h => h) hdc.histHist
      live := fun β ⟨a, b⟩ => hdc.live β ⟨hl β a, b⟩
      future := fun β ⟨a, b⟩ => hdc.future β ⟨hf β a, b⟩
      lends := fun δ ⟨a, b⟩ => (hle δ a).elim
        (fun heq => b.2 (heq ▸ hnone0)) (fun a' => hdc.lends δ ⟨a', b⟩)
      liveEndL := fun β ⟨a, b⟩ => hdc.liveEndL β ⟨hl β a, b⟩
      liveEndR := fun β ⟨a, b⟩ => hdc.liveEndR β ⟨a, hen β b⟩
    }
  | reclaim δ entry hbor hnr hdead hle0 hend0 ho hd hm hs hp hh hl hf hle hen =>
    have hnlE : ¬Rc.liveLifs entry.lif := fun h => hdc.liveEndR entry.lif ⟨h, hend0⟩
    let Ra := Rc.avoidBor M W entry
    have h2a : P M W Ra := havoid Rc δ entry hbor hnr hdead hnlE h2c
    have hwa : Res.Weak Ra R₂ := (Res.avoidBor_weak M W entry Rc).trans hwc
    have hda : Res.Disj R₁ Ra := hdisj.mono (.refl _) hwa
    refine ⟨Ra, ?_, h_reclaim Ra δ entry hda hbor hdead hle0 h2a,
      StepEffect.weak_in ((Res.Weak.refl R₁).union_mono hwa)
        (.reclaim δ entry hbor hnr hdead (Or.inl hle0) (Or.inl hend0)
          (fun loc => by simp [Res.union, LocUnion, ho loc])
          (fun loc h => h.elim (fun a => (hd loc a).imp_left Or.inl) (fun b => Or.inl (Or.inr b)))
          (fun loc h => h.elim (fun a => (hm loc a).imp_left Or.inl) (fun b => Or.inl (Or.inr b)))
          (fun loc h => h.elim (fun a => Or.inl (hs loc a)) Or.inr)
          (fun q h => h.elim (fun a => (hp q a).imp_left Or.inl) (fun b => Or.inl (Or.inr b)))
          (fun q h => h.elim (fun a => Or.inl (hh q a)) Or.inr)
          (fun β h => h.elim (fun a => Or.inl (hl β a)) Or.inr)
          (fun β h => h.elim (fun a => Or.inl (hf β a)) Or.inr)
          (fun δ' h => h.elim (fun a => Or.inl (hle δ' a)) Or.inr)
          (fun β h => h.elim (fun a => Or.inl (hen β a)) Or.inr))⟩
    exact {
      owned := fun loc ⟨a, b⟩ => hda.owned loc ⟨(ho loc).mp a, b⟩
      directMutL := fun loc ⟨a, b⟩ => (hd loc a).elim
        (fun a' => hda.directMutL loc ⟨a', b⟩) (fun hr => b.2 hr)
      directMutR := fun loc ⟨a, b⟩ => (hm loc b).elim
        (fun b' => hda.directMutR loc ⟨a, b'⟩) (fun hr => a.2 hr)
      directShareL := fun loc ⟨a, b⟩ => (hd loc a).elim
        (fun a' => hda.directShareL loc ⟨a', b⟩) (fun hr => b.2 hr)
      directShareR := LocDisj.mono (fun _ h => h) hs hda.directShareR
      mutMut := fun loc ⟨a, b⟩ => (hm loc a).elim
        (fun a' => hda.mutMut loc ⟨a', b⟩) (fun hr => b.2 hr)
      mutShareL := fun loc ⟨a, b⟩ => (hm loc a).elim
        (fun a' => hda.mutShareL loc ⟨a', b⟩) (fun hr => b.2 hr)
      mutShareR := LocDisj.mono (fun _ h => h) hs hda.mutShareR
      paths := fun q1 q2 hq1 hq2 => (hp q1 hq1).elim
        (fun hq1' => hda.paths q1 q2 hq1' hq2) (fun hr => hq2.2 q1 hr)
      histMutL := PathDisj.mono hh (fun _ h => h) hda.histMutL
      histMutR := fun q1 q2 hq1 hq2 => (hp q2 hq2).elim
        (fun hq2' => hda.histMutR q1 q2 hq1 hq2') (fun hr => hq1.2 q2 hr)
      histHist := PathDisj.mono hh (fun _ h => h) hda.histHist
      live := fun β ⟨a, b⟩ => hda.live β ⟨hl β a, b⟩
      future := fun β ⟨a, b⟩ => hda.future β ⟨hf β a, b⟩
      lends := fun δ' ⟨a, b⟩ => hda.lends δ' ⟨hle δ' a, b⟩
      liveEndL := fun β ⟨a, b⟩ => hda.liveEndL β ⟨hl β a, b⟩
      liveEndR := fun β ⟨a, b⟩ => hda.liveEndR β ⟨a, hen β b⟩
    }
  | update L_upd L0 ps ℓ U S_old S_new vmOld vhOld vmNew cvNew wh0
      hallL hL0 hΔ hactL hmOld hOld hNew hcovNew hnotℓ hSno hSnd hbMut hml hmp
      hown hd hm hs hp hh hl hf hle hen =>
    let Rc' := Rc.withOwned (updateOwned ℓ S_old S_new Rc.ownedLocs)
    have hall0 : W.allLive L0 := fun α hα => hallL α (hL0 α hα)
    have hdir_c : LocDisj Rc.directLocs (LocUnion (LocSingle ℓ) S_old) :=
      LocDisj.mono (fun _ h => h) hml hdc.directMutR
    have hdich2 := hdich Rc L0 ps ℓ U S_old vmOld vhOld wh0 hall0 hmOld hOld hbMut hdir_c h2c
    have hSnewNot2 : LocDisj S_new Rc.ownedLocs := LocDisj.mono hSno (fun _ h => h) hdc.owned
    have hnoLiveU : ∀ β ∈ L_upd, ¬Rc.liveLifs β := fun β hβ hR2 =>
      (hactL β hβ).elim (fun hL => hnlc β hL hR2) (fun hR1 => hdc.live β ⟨hR1, hR2⟩)
    have hdisj12 : Res.Disj R₁' Rc' := {
      owned := fun k ⟨a, b⟩ => by
        rcases hown with ⟨hnℓ1, hds1, ho1⟩ | ⟨hℓ1, hss1, ho1⟩
        · rcases (ho1 k).mp a with ⟨a1, hnSnew⟩ | hSold
          · rcases b with ⟨b2, _⟩ | ⟨_, hSnew⟩
            · exact hdc.owned k ⟨a1, b2⟩
            · exact hnSnew hSnew
          · rcases b with ⟨_, hnSold⟩ | ⟨_, hSnew⟩
            · exact hnSold hSold
            · exact hds1 k ⟨hSno k hSnew, hSold⟩
        · have hnℓ2 : ¬Rc.ownedLocs ℓ := fun h => hdc.owned ℓ ⟨hℓ1, h⟩
          rcases b with ⟨b2, _⟩ | ⟨hℓ2, _⟩
          · exact hdc.owned k ⟨(ho1 k).mp a, b2⟩
          · exact hnℓ2 hℓ2
      directMutL := fun k ⟨a, b⟩ => (hd k a).elim
        (fun a' => hdc.directMutL k ⟨a', b⟩) (fun ho => hdc.mutMut k ⟨hml k (Or.inr ho), b⟩)
      directMutR := fun k ⟨a, b⟩ => (hm k b).elim
        (fun b' => hdc.directMutR k ⟨a, b'⟩) (fun hsn => hSnewNot2 k ⟨hsn, a.2.1⟩)
      directShareL := fun k ⟨a, b⟩ => (hd k a).elim
        (fun a' => hdc.directShareL k ⟨a', b⟩) (fun ho => hdc.mutShareL k ⟨hml k (Or.inr ho), b⟩)
      directShareR := LocDisj.mono (fun _ h => h) hs hdc.directShareR
      mutMut := fun k ⟨a, b⟩ => (hm k a).elim
        (fun a' => hdc.mutMut k ⟨a', b⟩) (fun hsn => hdc.directMutL k ⟨hSnd k hsn, b⟩)
      mutShareL := fun k ⟨a, b⟩ => (hm k a).elim
        (fun a' => hdc.mutShareL k ⟨a', b⟩) (fun hsn => hdc.directShareL k ⟨hSnd k hsn, b⟩)
      mutShareR := LocDisj.mono (fun _ h => h) hs hdc.mutShareR
      paths := PathDisj.mono hp (fun _ h => h) hdc.paths
      histMutL := fun p q hp' hq' => (hh p hp').elim
        (fun a => hdc.histMutL p q a hq') (fun b => hdc.paths p q b hq')
      histMutR := PathDisj.mono (fun _ h => h) hp hdc.histMutR
      histHist := fun p q hp' hq' => (hh p hp').elim
        (fun a => hdc.histHist p q a hq') (fun b => (hdc.histMutR q p hq' b).symm)
      live := fun β ⟨a, b⟩ => hdc.live β ⟨hl β a, b⟩
      future := fun β ⟨a, b⟩ => hdc.future β ⟨hf β a, b⟩
      lends := fun δ ⟨a, b⟩ => hdc.lends δ ⟨hle δ a, b⟩
      liveEndL := fun β ⟨a, b⟩ => hdc.liveEndL β ⟨hl β a, b⟩
      liveEndR := fun β ⟨a, b⟩ => hdc.liveEndR β ⟨a, hen β b⟩
    }
    refine ⟨Rc', hdisj12,
      h_update Rc L_upd L0 ps ℓ U S_old S_new vmOld vhOld vmNew cvNew wh0
        hdc hallL hL0 hnoLiveU hmOld hOld hNew hcovNew hnotℓ hSno hSnd hbMut hml hmp h2c,
      StepEffect.weak_in ((Res.Weak.refl R₁).union_mono hwc) ?_⟩
    refine .update L_upd L0 ps ℓ U S_old S_new vmOld vhOld vmNew cvNew wh0
      hallL hL0 hΔ (fun β hβ => (hactL β hβ).imp_right Or.inl)
      hmOld hOld hNew hcovNew hnotℓ (fun k hk => Or.inl (hSno k hk))
      (fun k hk => Or.inl (hSnd k hk)) hbMut
      (fun k hk => Or.inl (hml k hk)) (fun q hq => Or.inl (hmp q hq)) ?_
      (fun k h => h.elim (fun a => (hd k a).imp_left Or.inl) (fun b => Or.inl (Or.inr b)))
      (fun k h => h.elim (fun a => (hm k a).imp_left Or.inl) (fun b => Or.inl (Or.inr b)))
      (fun k h => h.elim (fun a => Or.inl (hs k a)) Or.inr)
      (fun q h => h.elim (fun a => Or.inl (hp q a)) Or.inr)
      (fun q h => h.elim (fun a => (hh q a).elim (fun x => Or.inl (Or.inl x)) (fun y => Or.inr (Or.inl y)))
                         (fun b => Or.inl (Or.inr b)))
      (fun β h => h.elim (fun a => Or.inl (hl β a)) Or.inr)
      (fun β h => h.elim (fun a => Or.inl (hf β a)) Or.inr)
      (fun δ h => h.elim (fun a => Or.inl (hle δ a)) Or.inr)
      (fun β h => h.elim (fun a => Or.inl (hen β a)) Or.inr)
    rcases hown with ⟨hnℓ1, hds1, ho1⟩ | ⟨hℓ1, hss1, ho1⟩
    · rcases hdich2 with ⟨hℓ2, hss2⟩ | ⟨hnℓ2, hds2⟩
      · refine Or.inr ⟨Or.inr hℓ2, fun k hk => Or.inr (hss2 k hk), fun k => ?_⟩
        simp only [Res.union, LocUnion, ho1 k, Rc', Res.withOwned, updateOwned]
        constructor
        · rintro ((⟨h1, _⟩ | hso) | (⟨h2, _⟩ | ⟨_, hsn⟩))
          · exact Or.inl h1
          · exact Or.inr (hss2 k hso)
          · exact Or.inr h2
          · exact Or.inl (hSno k hsn)
        · rintro (h1 | h2)
          · by_cases hsn : S_new k
            · exact Or.inr (Or.inr ⟨hℓ2, hsn⟩)
            · exact Or.inl (Or.inl ⟨h1, hsn⟩)
          · by_cases hso : S_old k
            · exact Or.inl (Or.inr hso)
            · exact Or.inr (Or.inl ⟨h2, hso⟩)
      · refine Or.inl ⟨fun h => h.elim hnℓ1 hnℓ2, LocDisj.union_left hds1 hds2, fun k => ?_⟩
        simp only [Res.union, LocUnion, ho1 k, Rc', Res.withOwned, updateOwned]
        constructor
        · rintro ((⟨h1, hns⟩ | hso) | (⟨h2, _⟩ | ⟨hℓ2, _⟩))
          · exact Or.inl ⟨Or.inl h1, hns⟩
          · exact Or.inr hso
          · exact Or.inl ⟨Or.inr h2, fun hsn => hSnewNot2 k ⟨hsn, h2⟩⟩
          · exact False.elim (hnℓ2 hℓ2)
        · rintro (⟨h1 | h2, hns⟩ | hso)
          · exact Or.inl (Or.inl ⟨h1, hns⟩)
          · exact Or.inr (Or.inl ⟨h2, fun hso => hds2 k ⟨h2, hso⟩⟩)
          · exact Or.inl (Or.inr hso)
    · have hnℓ2 : ¬Rc.ownedLocs ℓ := fun h => hdc.owned ℓ ⟨hℓ1, h⟩
      have hds2 : LocDisj Rc.ownedLocs S_old := fun k ⟨h2, ho⟩ => hdc.owned k ⟨hss1 k ho, h2⟩
      refine Or.inr ⟨Or.inl hℓ1, fun k hk => Or.inl (hss1 k hk), fun k => ?_⟩
      simp only [Res.union, LocUnion, ho1 k, Rc', Res.withOwned, updateOwned]
      constructor
      · rintro (h1 | (⟨h2, _⟩ | ⟨hℓ2, _⟩))
        · exact Or.inl h1
        · exact Or.inr h2
        · exact False.elim (hnℓ2 hℓ2)
      · rintro (h1 | h2)
        · exact Or.inl h1
        · exact Or.inr (Or.inl ⟨h2, fun hso => hds2 k ⟨h2, hso⟩⟩)

/-- Helper: commute `Res.union` in `Res.Weak`. -/
theorem Res.union_comm_weak (A B : Res) : Res.Weak (Res.union A B) (Res.union B A) where
  owned := fun _ => Or.comm
  direct := fun _ => Or.symm
  mutL := fun _ => Or.symm
  shareL := fun _ => Or.symm
  paths := fun _ => Or.symm
  hists := fun _ => Or.symm
  live := fun _ => Or.symm
  future := fun _ => Or.symm
  lends := fun _ => Or.symm
  ends := fun _ => Or.symm

/-- Apply a `StepEffect` to transport a disjoint sibling `ExprAssoc`. -/
theorem StepEffect.frame_expr {M W L R₁ R₂ Γ em₂ eh₂ T₂ M' W' R₁' Δ}
    (hwf : World.WellFormed M W) (hdisj : Res.Disj R₁ R₂)
    (hnoLiveL : ∀ γ ∈ L, ¬R₂.liveLifs γ)
    (he : StepEffect M W L R₁ M' W' R₁' Δ)
    (h2 : ExprAssoc M W Γ R₂ em₂ eh₂ T₂) :
    ∃ R₂', Res.Disj R₁' R₂' ∧
      ExprAssoc M' W' Γ R₂' em₂ eh₂ T₂ ∧
      StepEffect M W L (Res.union R₁ R₂) M' W' (Res.union R₁' R₂') Δ :=
  he.frame_poly (P := fun M0 W0 R0 => ExprAssoc M0 W0 Γ R0 em₂ eh₂ T₂)
    hwf hdisj hnoLiveL
    (fun _ h => h.clip hwf)
    (fun _ h => h.owned_in_dom)
    (fun _ _ _ hb hnr hd hnl h => h.avoidBor hwf hb hnr hd hnl)
    (fun _ _ _ _ _ _ _ _ _ hall0 hmOld hOld hbMut hdir h => h.owned_dichotomy hall0 hmOld hOld hbMut hdir)
    (fun _ _ _ hfr h => h.frame_alloc hwf hfr)
    (fun _ _ hd ho hdi hcov h => h.frame_free hd ho hdi hcov)
    (fun _ _ hd hu hfut h => h.frame_newLif hwf hd hu hfut)
    (fun _ _ _ _ _ hd hl heq hact h => h.frame_endLif hd hl heq hact)
    (fun _ _ _ _ _ _ _ _ _ _ hd hl hact hb hSv hP h => h.frame_borrow hwf hd hl hact hb hSv hP)
    (fun _ _ _ hd hb hdead hact h => h.frame_reclaim hwf hd hb hdead hact)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd hallL hL0 hnlU hmOld hOld hNew hcovNew hnotℓ hSno hSnd hbMut hml hmp h =>
      h.frame_update hwf hd hallL hL0 hnlU hmOld hOld hNew hcovNew hnotℓ hSno hSnd hbMut hml hmp)
    h2

/-- Symmetric right-child version of `StepEffect.frame_expr` (for `R₂` stepping against sibling `R₁`). -/
theorem StepEffect.frame_expr_right {M W L R₁ R₂ Γ em₁ eh₁ T₁ M' W' R₂' Δ}
    (hwf : World.WellFormed M W) (hdisj : Res.Disj R₁ R₂)
    (hnoLiveL : ∀ γ ∈ L, ¬R₁.liveLifs γ)
    (he : StepEffect M W L R₂ M' W' R₂' Δ)
    (h1 : ExprAssoc M W Γ R₁ em₁ eh₁ T₁) :
    ∃ R₁', Res.Disj R₁' R₂' ∧
      ExprAssoc M' W' Γ R₁' em₁ eh₁ T₁ ∧
      StepEffect M W L (Res.union R₁ R₂) M' W' (Res.union R₁' R₂') Δ := by
  obtain ⟨R₁', hd', h1', hs'⟩ := he.frame_expr hwf hdisj.symm hnoLiveL h1
  refine ⟨R₁', hd'.symm, h1', ?_⟩
  have hswap := hs'.weak_in (Res.union_comm_weak R₂ R₁)
  cases hswap with
  | noop ho hd hm hs hp hh hl hf hle hen =>
    exact .noop (fun k => (Or.comm).trans (ho k)) (fun k h => hd k h.symm)
      (fun k h => hm k h.symm) (fun k h => hs k h.symm) (fun q h => hp q h.symm)
      (fun q h => hh q h.symm) (fun α h => hl α h.symm) (fun α h => hf α h.symm)
      (fun δ h => hle δ h.symm) (fun α h => hen α h.symm)
  | alloc ℓ vm hfr ho hd hm hs hp hh hl hf hle hen =>
    exact .alloc ℓ vm hfr (fun k => (Or.comm).trans (ho k)) (fun k h => hd k h.symm)
      (fun k h => hm k h.symm) (fun k h => hs k h.symm) (fun q h => hp q h.symm)
      (fun q h => hh q h.symm) (fun α h => hl α h.symm) (fun α h => hf α h.symm)
      (fun δ h => hle δ h.symm) (fun α h => hen α h.symm)
  | free ℓ hoℓ hdℓ hcov ho hd hm hs hp hh hl hf hle hen =>
    exact .free ℓ hoℓ hdℓ hcov (fun k => (Or.comm).trans (ho k)) (fun k h => hd k h.symm)
      (fun k h => hm k h.symm) (fun k h => hs k h.symm) (fun q h => hp q h.symm)
      (fun q h => hh q h.symm) (fun α h => hl α h.symm) (fun α h => hf α h.symm)
      (fun δ h => hle δ h.symm) (fun α h => hen α h.symm)
  | newLif α hu hfut ho hd hm hs hp hh hl hf hle hen =>
    exact .newLif α hu hfut (fun k => (Or.comm).trans (ho k)) (fun k h => hd k h.symm)
      (fun k h => hm k h.symm) (fun k h => hs k h.symm) (fun q h => hp q h.symm)
      (fun q h => hh q h.symm) (fun α h => hl α h.symm) (fun α h => hf α h.symm)
      (fun δ h => hle δ h.symm) (fun α h => hen α h.symm)
  | endLif α H Htot k hl0 heq hactL ho hd hm hs hp hh hl hf hle hen =>
    exact .endLif α H Htot k hl0 heq hactL (fun k => (Or.comm).trans (ho k)) (fun k h => hd k h.symm)
      (fun k h => hm k h.symm) (fun k h => hs k h.symm) (fun q h => hp q h.symm)
      (fun q h => hh q h.symm) (fun α h => hl α h.symm) (fun α h => hf α h.symm)
      (fun δ h => hle δ h.symm) (fun α h => hen α h.symm)
  | borrow α H k So_n Sv_n P_n vm vh Tb hl0 hactL hb hSv hP ho hd hm hs hp hh hl hf hle hen =>
    exact .borrow α H k So_n Sv_n P_n vm vh Tb hl0 hactL hb hSv hP (fun k => (Or.comm).trans (ho k))
      (fun k h => hd k h.symm) (fun k h => hm k h.symm) (fun k h => hs k h.symm)
      (fun q h => hp q h.symm) (fun q h => hh q h.symm) (fun α h => hl α h.symm)
      (fun α h => hf α h.symm) (fun δ h => hle δ h.symm) (fun α h => hen α h.symm)
  | reclaim δ entry hbor hnr hdead hle0 hend0 ho hd hm hs hp hh hl hf hle hen =>
    exact .reclaim δ entry hbor hnr hdead hle0 hend0 (fun k => (Or.comm).trans (ho k))
      (fun k h => hd k h.symm) (fun k h => hm k h.symm) (fun k h => hs k h.symm)
      (fun q h => hp q h.symm) (fun q h => hh q h.symm) (fun α h => hl α h.symm)
      (fun α h => hf α h.symm) (fun δ h => hle δ h.symm) (fun α h => hen α h.symm)
  | update L_upd L0 ps ℓ U S_old S_new vmOld vhOld vmNew cvNew wh0
      hallL hL0 hΔ hactL hmOld hOld hNew hcovNew hnotℓ hSno hSnd hbMut hml hmp
      hown hd hm hs hp hh hl hf hle hen =>
    refine .update L_upd L0 ps ℓ U S_old S_new vmOld vhOld vmNew cvNew wh0
      hallL hL0 hΔ hactL hmOld hOld hNew hcovNew hnotℓ hSno hSnd hbMut hml hmp ?_
      (fun k h => hd k h.symm) (fun k h => hm k h.symm) (fun k h => hs k h.symm)
      (fun q h => hp q h.symm) (fun q h => hh q h.symm) (fun α h => hl α h.symm)
      (fun α h => hf α h.symm) (fun δ h => hle δ h.symm) (fun α h => hen α h.symm)
    rcases hown with ⟨hnℓ, hds, ho⟩ | ⟨hℓ, hss, ho⟩
    · exact Or.inl ⟨hnℓ, hds, fun k => (Or.comm).trans (ho k)⟩
    · exact Or.inr ⟨hℓ, hss, fun k => (Or.comm).trans (ho k)⟩

/-- Apply a `StepEffect` to transport a disjoint sibling `BOAssoc` (for `BOAssoc.par`). -/
theorem StepEffect.frame_bo {M W L R₁ R₂ Hpre₂ Hacc₂ em₂ eh₂ T₂ M' W' R₁' Δ}
    (hwf : World.WellFormed M W) (hall : W.allLive L) (hdisj : Res.Disj R₁ R₂)
    (hnoLiveL : ∀ γ ∈ L, ¬R₂.liveLifs γ)
    (he : StepEffect M W L R₁ M' W' R₁' Δ)
    (h2 : BOAssoc M W L R₂ Hpre₂ Hacc₂ em₂ eh₂ T₂) :
    ∃ R₂', Res.Disj R₁' R₂' ∧
      BOAssoc M' W' L R₂' Hpre₂ Hacc₂ em₂ eh₂ T₂ ∧
      StepEffect M W L (Res.union R₁ R₂) M' W' (Res.union R₁' R₂') Δ :=
  he.frame_poly (P := fun M0 W0 R0 => BOAssoc M0 W0 L R0 Hpre₂ Hacc₂ em₂ eh₂ T₂)
    hwf hdisj hnoLiveL
    (fun _ h => h.clip hwf)
    (fun _ h => h.owned_in_dom)
    (fun _ _ _ hb hnr hd hnl h => h.avoidBor hwf hb hnr hd hall hnl)
    (fun _ _ _ _ _ _ _ _ _ hall0 hmOld hOld hbMut hdir h => h.owned_dichotomy hall0 hmOld hOld hbMut hdir)
    (fun _ _ _ hfr h => h.frame_alloc hwf hfr)
    (fun _ _ hd ho hdi hcov h => h.frame_free hd ho hdi hcov)
    (fun _ _ hd hu hfut h => h.frame_newLif hwf hd hu hfut)
    (fun _ _ _ _ _ hd hl heq hact h => h.frame_endLif hd hl heq hact)
    (fun _ _ _ _ _ _ _ _ _ _ hd hl hact hb hSv hP h => h.frame_borrow hwf hd hl hact hb hSv hP)
    (fun _ _ _ hd hb hdead hact h => h.frame_reclaim hwf hd hb hdead hact)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hd hallL hL0 hnlU hmOld hOld hNew hcovNew hnotℓ hSno hSnd hbMut hml hmp h =>
      h.frame_update hwf hd hallL hL0 hnlU hmOld hOld hNew hcovNew hnotℓ hSno hSnd hbMut hml hmp)
    h2

/-- Symmetric right-child version of `StepEffect.frame_bo`. -/
theorem StepEffect.frame_bo_right {M W L R₁ R₂ Hpre₁ Hacc₁ em₁ eh₁ T₁ M' W' R₂' Δ}
    (hwf : World.WellFormed M W) (hall : W.allLive L) (hdisj : Res.Disj R₁ R₂)
    (hnoLiveL : ∀ γ ∈ L, ¬R₁.liveLifs γ)
    (he : StepEffect M W L R₂ M' W' R₂' Δ)
    (h1 : BOAssoc M W L R₁ Hpre₁ Hacc₁ em₁ eh₁ T₁) :
    ∃ R₁', Res.Disj R₁' R₂' ∧
      BOAssoc M' W' L R₁' Hpre₁ Hacc₁ em₁ eh₁ T₁ ∧
      StepEffect M W L (Res.union R₁ R₂) M' W' (Res.union R₁' R₂') Δ := by
  obtain ⟨R₁', hd', h1', hs'⟩ := he.frame_bo hwf hall hdisj.symm hnoLiveL h1
  refine ⟨R₁', hd'.symm, h1', ?_⟩
  have hswap := hs'.weak_in (Res.union_comm_weak R₂ R₁)
  cases hswap with
  | noop ho hd hm hs hp hh hl hf hle hen =>
    exact .noop (fun k => (Or.comm).trans (ho k)) (fun k h => hd k h.symm)
      (fun k h => hm k h.symm) (fun k h => hs k h.symm) (fun q h => hp q h.symm)
      (fun q h => hh q h.symm) (fun α h => hl α h.symm) (fun α h => hf α h.symm)
      (fun δ h => hle δ h.symm) (fun α h => hen α h.symm)
  | alloc ℓ vm hfr ho hd hm hs hp hh hl hf hle hen =>
    exact .alloc ℓ vm hfr (fun k => (Or.comm).trans (ho k)) (fun k h => hd k h.symm)
      (fun k h => hm k h.symm) (fun k h => hs k h.symm) (fun q h => hp q h.symm)
      (fun q h => hh q h.symm) (fun α h => hl α h.symm) (fun α h => hf α h.symm)
      (fun δ h => hle δ h.symm) (fun α h => hen α h.symm)
  | free ℓ hoℓ hdℓ hcov ho hd hm hs hp hh hl hf hle hen =>
    exact .free ℓ hoℓ hdℓ hcov (fun k => (Or.comm).trans (ho k)) (fun k h => hd k h.symm)
      (fun k h => hm k h.symm) (fun k h => hs k h.symm) (fun q h => hp q h.symm)
      (fun q h => hh q h.symm) (fun α h => hl α h.symm) (fun α h => hf α h.symm)
      (fun δ h => hle δ h.symm) (fun α h => hen α h.symm)
  | newLif α hu hfut ho hd hm hs hp hh hl hf hle hen =>
    exact .newLif α hu hfut (fun k => (Or.comm).trans (ho k)) (fun k h => hd k h.symm)
      (fun k h => hm k h.symm) (fun k h => hs k h.symm) (fun q h => hp q h.symm)
      (fun q h => hh q h.symm) (fun α h => hl α h.symm) (fun α h => hf α h.symm)
      (fun δ h => hle δ h.symm) (fun α h => hen α h.symm)
  | endLif α H Htot k hl0 heq hactL ho hd hm hs hp hh hl hf hle hen =>
    exact .endLif α H Htot k hl0 heq hactL (fun k => (Or.comm).trans (ho k)) (fun k h => hd k h.symm)
      (fun k h => hm k h.symm) (fun k h => hs k h.symm) (fun q h => hp q h.symm)
      (fun q h => hh q h.symm) (fun α h => hl α h.symm) (fun α h => hf α h.symm)
      (fun δ h => hle δ h.symm) (fun α h => hen α h.symm)
  | borrow α H k So_n Sv_n P_n vm vh Tb hl0 hactL hb hSv hP ho hd hm hs hp hh hl hf hle hen =>
    exact .borrow α H k So_n Sv_n P_n vm vh Tb hl0 hactL hb hSv hP (fun k => (Or.comm).trans (ho k))
      (fun k h => hd k h.symm) (fun k h => hm k h.symm) (fun k h => hs k h.symm)
      (fun q h => hp q h.symm) (fun q h => hh q h.symm) (fun α h => hl α h.symm)
      (fun α h => hf α h.symm) (fun δ h => hle δ h.symm) (fun α h => hen α h.symm)
  | reclaim δ entry hbor hnr hdead hle0 hend0 ho hd hm hs hp hh hl hf hle hen =>
    exact .reclaim δ entry hbor hnr hdead hle0 hend0 (fun k => (Or.comm).trans (ho k))
      (fun k h => hd k h.symm) (fun k h => hm k h.symm) (fun k h => hs k h.symm)
      (fun q h => hp q h.symm) (fun q h => hh q h.symm) (fun α h => hl α h.symm)
      (fun α h => hf α h.symm) (fun δ h => hle δ h.symm) (fun α h => hen α h.symm)
  | update L_upd L0 ps ℓ U S_old S_new vmOld vhOld vmNew cvNew wh0
      hallL hL0 hΔ hactL hmOld hOld hNew hcovNew hnotℓ hSno hSnd hbMut hml hmp
      hown hd hm hs hp hh hl hf hle hen =>
    refine .update L_upd L0 ps ℓ U S_old S_new vmOld vhOld vmNew cvNew wh0
      hallL hL0 hΔ hactL hmOld hOld hNew hcovNew hnotℓ hSno hSnd hbMut hml hmp ?_
      (fun k h => hd k h.symm) (fun k h => hm k h.symm) (fun k h => hs k h.symm)
      (fun q h => hp q h.symm) (fun q h => hh q h.symm) (fun α h => hl α h.symm)
      (fun α h => hf α h.symm) (fun δ h => hle δ h.symm) (fun α h => hen α h.symm)
    rcases hown with ⟨hnℓ, hds, ho⟩ | ⟨hℓ, hss, ho⟩
    · exact Or.inl ⟨hnℓ, hds, fun k => (Or.comm).trans (ho k)⟩
    · exact Or.inr ⟨hℓ, hss, fun k => (Or.comm).trans (ho k)⟩

/-- Enlarge `R'` with `R.histPaths` and `R.liveLifs` (preserving `StepEffect` for `BOAssoc.exe/bind/sexec/par`). -/
theorem StepEffect.add_hist_live {M W L R M' W' R' Δ}
    (he : StepEffect M W L R M' W' R' Δ) :
    StepEffect M W L R M' W'
      { R' with histPaths := PathUnion R.histPaths R'.histPaths
                liveLifs := fun α => R.liveLifs α ∨ R'.liveLifs α } Δ := by
  cases he with
  | noop ho hd hm hs hp hh hl hf hle hen =>
    exact .noop ho hd hm hs hp (fun q h => h.elim id (hh q)) (fun α h => h.elim id (hl α)) hf hle hen
  | alloc ℓ vm hfr ho hd hm hs hp hh hl hf hle hen =>
    exact .alloc ℓ vm hfr ho hd hm hs hp (fun q h => h.elim id (hh q)) (fun α h => h.elim id (hl α)) hf hle hen
  | free ℓ hoℓ hdℓ hcov ho hd hm hs hp hh hl hf hle hen =>
    exact .free ℓ hoℓ hdℓ hcov ho hd hm hs hp (fun q h => h.elim id (hh q)) (fun α h => h.elim id (hl α)) hf hle hen
  | newLif α hu hfut ho hd hm hs hp hh hl hf hle hen =>
    exact .newLif α hu hfut ho hd hm hs hp (fun q h => h.elim id (hh q))
      (fun β h => h.elim Or.inr (hl β)) hf hle hen
  | endLif α H Htot k hl0 heq hactL ho hd hm hs hp hh hl hf hle hen =>
    exact .endLif α H Htot k hl0 heq hactL ho hd hm hs hp (fun q h => h.elim id (hh q))
      (fun β h => h.elim id (hl β)) hf hle hen
  | borrow α H k So_n Sv_n P_n vm vh Tb hl0 hactL hb hSv hP ho hd hm hs hp hh hl hf hle hen =>
    exact .borrow α H k So_n Sv_n P_n vm vh Tb hl0 hactL hb hSv hP ho hd hm hs hp
      (fun q h => h.elim id (hh q)) (fun β h => h.elim id (hl β)) hf hle hen
  | reclaim δ entry hbor hnr hdead hle0 hend0 ho hd hm hs hp hh hl hf hle hen =>
    exact .reclaim δ entry hbor hnr hdead hle0 hend0 ho hd hm hs hp
      (fun q h => h.elim id (hh q)) (fun β h => h.elim id (hl β)) hf hle hen
  | update L_upd L0 ps ℓ U S_old S_new vmOld vhOld vmNew cvNew wh0
      hallL hL0 hΔ hactL hmOld hOld hNew hcovNew hnotℓ hSno hSnd hbMut hml hmp
      hown hd hm hs hp hh hl hf hle hen =>
    exact .update L_upd L0 ps ℓ U S_old S_new vmOld vhOld vmNew cvNew wh0
      hallL hL0 hΔ hactL hmOld hOld hNew hcovNew hnotℓ hSno hSnd hbMut hml hmp
      hown hd hm hs hp (fun q h => h.elim Or.inl (hh q)) (fun β h => h.elim id (hl β)) hf hle hen

/-- Pop an enclosing live lifetime `β` from `β :: L` into `Res.addLive β` (handles both `sexec` and `execCont`). -/
theorem StepEffect.pop_live {M W L β R M' W' R' Δ Htot k}
    (hl : W.lifs β = .live Htot k) (hnl : ¬R.liveLifs β)
    (he : StepEffect M W (β :: L) R M' W' R' Δ) :
    ¬R'.liveLifs β ∧
    W'.lifs β = .live (Htot ++ Δ) k ∧
    StepEffect M W L (Res.addLive β R) M' W' (Res.addLive β R') Δ := by
  have hl' := he.lifs_in_L (List.mem_cons_self ..) hnl hl
  cases he with
  | noop ho hd hm hs hp hh hlR hf hle hen =>
    exact ⟨fun h => hnl (hlR β h), hl', .noop ho hd hm hs hp hh (fun γ h => h.imp_right (hlR γ)) hf hle hen⟩
  | alloc ℓ vm hfr ho hd hm hs hp hh hlR hf hle hen =>
    exact ⟨fun h => hnl (hlR β h), hl', .alloc ℓ vm hfr ho hd hm hs hp hh (fun γ h => h.imp_right (hlR γ)) hf hle hen⟩
  | free ℓ hoℓ hdℓ hcov ho hd hm hs hp hh hlR hf hle hen =>
    exact ⟨fun h => hnl (hlR β h), hl', .free ℓ hoℓ hdℓ hcov ho hd hm hs hp hh (fun γ h => h.imp_right (hlR γ)) hf hle hen⟩
  | newLif α hu hfut ho hd hm hs hp hh hlR hf hle hen =>
    have hne : β ≠ α := fun h => by subst h; rw [hu] at hl; cases hl
    refine ⟨fun h => (hlR β h).elim hne hnl, hl', .newLif α hu hfut ho hd hm hs hp hh ?_ hf hle hen⟩
    intro γ h; rcases h with rfl | h'
    · exact Or.inr (Or.inl rfl)
    · exact (hlR γ h').imp_right Or.inr
  | endLif α H Htot' k' hl0 heq hactL ho hd hm hs hp hh hlR hf hle hen =>
    exact ⟨fun h => hnl (hlR β h), hl',
      .endLif α H Htot' k' hl0 heq (Or.inr hactL) ho hd hm hs hp hh (fun γ h => h.imp_right (hlR γ)) hf hle hen⟩
  | borrow α H k' So_n Sv_n P_n vm vh Tb hl0 hactL hb hSv hP ho hd hm hs hp hh hlR hf hle hen =>
    exact ⟨fun h => hnl (hlR β h), hl',
      .borrow α H k' So_n Sv_n P_n vm vh Tb hl0 (Or.inr hactL) hb hSv hP ho hd hm hs hp hh
        (fun γ h => h.imp_right (hlR γ)) hf hle hen⟩
  | reclaim δ entry hbor hnr hdead hle0 hend0 ho hd hm hs hp hh hlR hf hle hen =>
    exact ⟨fun h => hnl (hlR β h), hl',
      .reclaim δ entry hbor hnr hdead hle0 hend0 ho hd hm hs hp hh (fun γ h => h.imp_right (hlR γ)) hf hle hen⟩
  | update L_upd L0 ps ℓ U S_old S_new vmOld vhOld vmNew cvNew wh0
      hallL hL0 hΔ hactL hmOld hOld hNew hcovNew hnotℓ hSno hSnd hbMut hml hmp
      hown hd hm hs hp hh hlR hf hle hen =>
    refine ⟨fun h => hnl (hlR β h), hl',
      .update L_upd L0 ps ℓ U S_old S_new vmOld vhOld vmNew cvNew wh0
        hallL hL0 ?_ ?_
        hmOld hOld hNew hcovNew hnotℓ hSno hSnd hbMut hml hmp hown hd hm hs hp hh
        (fun γ h => h.imp_right (hlR γ)) hf hle hen⟩
    · rcases hΔ with ⟨hLL, rfl⟩ | ⟨hdisj, rfl⟩
      · exact Or.inl ⟨fun γ hγ => hLL γ (List.mem_cons_of_mem β hγ), rfl⟩
      · exact Or.inr ⟨fun γ hγ => hdisj γ (List.mem_cons_of_mem β hγ), rfl⟩
    · intro γ hγ; rcases hactL γ hγ with hm | hR
      · rcases List.mem_cons.mp hm with rfl | hL
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hL
      · exact Or.inr (Or.inr hR)

/-- Lift a `L = []` `StepEffect` (e.g., from an expression inside `BOAssoc.exe` or `execCont`)
into an arbitrary outer lifetime stack `L` whose lifetimes are disjoint from `R.liveLifs`,
emitting `Δ = []` to the outer `BO` context. -/
theorem StepEffect.lift_L {M W R M' W' R' Δ} (L : List Lif)
    (hnl : ∀ γ ∈ L, ¬R.liveLifs γ)
    (he : StepEffect M W [] R M' W' R' Δ) :
    StepEffect M W L R M' W' R' [] := by
  cases he with
  | noop ho hd hm hs hp hh hl hf hle hen => exact .noop ho hd hm hs hp hh hl hf hle hen
  | alloc ℓ vm hfr ho hd hm hs hp hh hl hf hle hen => exact .alloc ℓ vm hfr ho hd hm hs hp hh hl hf hle hen
  | free ℓ hoℓ hdℓ hcov ho hd hm hs hp hh hl hf hle hen =>
    exact .free ℓ hoℓ hdℓ hcov ho hd hm hs hp hh hl hf hle hen
  | newLif α hu hfut ho hd hm hs hp hh hl hf hle hen =>
    exact .newLif α hu hfut ho hd hm hs hp hh hl hf hle hen
  | endLif α H Htot k hl0 heq hact ho hd hm hs hp hh hl hf hle hen =>
    exact .endLif α H Htot k hl0 heq hact ho hd hm hs hp hh hl hf hle hen
  | borrow α H k So_n Sv_n P_n vm vh Tb hl0 hact hb hSv hP ho hd hm hs hp hh hl hf hle hen =>
    exact .borrow α H k So_n Sv_n P_n vm vh Tb hl0 hact hb hSv hP ho hd hm hs hp hh hl hf hle hen
  | reclaim δ entry hbor hnr hdead hle0 hend0 ho hd hm hs hp hh hl hf hle hen =>
    exact .reclaim δ entry hbor hnr hdead hle0 hend0 ho hd hm hs hp hh hl hf hle hen
  | update L_upd L0 ps ℓ U S_old S_new vmOld vhOld vmNew cvNew wh0
      hallL hL0 _ hactL hmOld hOld hNew hcovNew hnotℓ hSno hSnd hbMut hml hmp
      hown hd hm hs hp hh hl hf hle hen =>
    refine .update L_upd L0 ps ℓ U S_old S_new vmOld vhOld vmNew cvNew wh0
      hallL hL0 (Or.inr ⟨fun γ hγ hm => hnl γ hγ ((hactL γ hm).elim (fun h => by cases h) id), rfl⟩)
      (fun β hβ => Or.inr ((hactL β hβ).elim (fun h => by cases h) id))
      hmOld hOld hNew hcovNew hnotℓ hSno hSnd hbMut hml hmp hown hd hm hs hp hh hl hf hle hen

/-- Extract top-level `Assoc` invariants from a top-level `StepEffect M W [] R M' W' R' Δ`. -/
theorem StepEffect.top_assoc {M W R M' W' R' Δ}
    (hfin : Heap.FiniteSupport M) (hwf : World.WellFormed M W) (hlhv : World.LiveHistValid W)
    (hpart : ∀ ℓ, M ℓ ≠ none ↔ R.ownedLocs ℓ)
    (hfut : ∀ α, R.futureLifs α → W.lifs α = .unused)
    (he : StepEffect M W [] R M' W' R' Δ) :
    Heap.FiniteSupport M' ∧ World.WellFormed M' W' ∧ World.LiveHistValid W' ∧
    (∀ ℓ, M' ℓ ≠ none ↔ R'.ownedLocs ℓ) ∧
    (∀ α, R'.futureLifs α → W'.lifs α = .unused) := by
  cases he with
  | noop ho _ _ _ _ _ _ hf _ _ =>
    exact ⟨hfin, hwf, hlhv, fun k => (hpart k).trans (ho k).symm, fun α h => hfut α (hf α h)⟩
  | alloc ℓ vm hfr ho _ _ _ _ _ _ hf _ _ =>
    refine ⟨Heap.finiteSupport_update hfin ℓ vm, World.wellFormed_alloc hwf hfr, hlhv, fun k => ?_,
      fun α h => hfut α (hf α h)⟩
    rw [ho k, ← hpart k]
    by_cases heq : k = ℓ
    · subst heq; simp [Heap.update]
    · simp [Heap.update, heq]
  | free ℓ _ _ hcov ho _ _ _ _ _ _ hf _ _ =>
    refine ⟨Heap.finiteSupport_erase hfin ℓ, World.wellFormed_free hwf hcov, hlhv, fun k => ?_,
      fun α h => hfut α (hf α h)⟩
    rw [ho k, ← hpart k]
    by_cases heq : k = ℓ
    · subst heq; simp [Heap.erase]
    · simp [Heap.erase, heq]
  | newLif α hu _ ho _ _ _ _ _ _ hf _ _ =>
    refine ⟨hfin, World.wellFormed_newLif hwf hu, World.liveHistValid_newLif hlhv,
      fun k => (hpart k).trans (ho k).symm, fun β h => ?_⟩
    obtain ⟨hfβ, hne⟩ := hf β h
    simp [World.setLif, hne, hfut β hfβ]
  | endLif α H _ _ hl0 _ _ ho _ _ _ _ _ _ hf _ _ =>
    refine ⟨hfin, World.wellFormed_endLif hwf, World.liveHistValid_endLif hlhv,
      fun k => (hpart k).trans (ho k).symm, fun β h => ?_⟩
    have huβ := hfut β (hf β h)
    have hne : β ≠ α := fun heq => by subst heq; rw [hl0] at huβ; cases huβ
    simp [World.setLif, hne, huβ]
  | borrow α H k _ _ _ _ _ _ hl0 _ hb _ _ ho _ _ _ _ _ _ hf _ _ =>
    refine ⟨hfin, World.wellFormed_borrow hwf hl0 hb, World.liveHistValid_borrow hlhv hl0,
      fun loc => (hpart loc).trans (ho loc).symm, fun β h => ?_⟩
    have huβ := hfut β (hf β h)
    have hne : β ≠ α := fun heq => by subst heq; rw [hl0] at huβ; cases huβ
    simp [World.addBor, World.setLif, hne, huβ]
  | reclaim δ entry hbor _ _ _ _ ho _ _ _ _ _ _ hf _ _ =>
    exact ⟨hfin, World.wellFormed_reclaim hwf hbor, World.liveHistValid_reclaim hlhv,
      fun loc => (hpart loc).trans (ho loc).symm, fun β h => hfut β (hf β h)⟩
  | update L_upd _ ps ℓ _ _ _ vmOld _ vmNew cvNew _
      hallL _ _ _ hmOld _ hNew hcovNew hnotℓ _ _ hbMut _ _ hown _ _ _ _ _ _ hf _ _ =>
    have hℓOwn : R.ownedLocs ℓ := (hpart ℓ).mp (by simp [hmOld])
    have ho : ∀ k, R'.ownedLocs k ↔ R.ownedLocs k := by
      rcases hown with ⟨hnℓ, _, _⟩ | ⟨_, _, ho⟩
      · exact False.elim (hnℓ hℓOwn)
      · exact ho
    have hΔ : ∀ e ∈ ps.map (fun p => (p, cvNew)), W.bors e.1.root ≠ none := by
      intro e hm; rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
      exact hbMut.paths_in_bors p ⟨p, hp, .refl p⟩
    refine ⟨Heap.finiteSupport_update hfin ℓ vmNew, World.wellFormed_update hwf hNew hcovNew hnotℓ,
      World.liveHistValid_appendLifs hlhv hΔ, fun k => ?_, fun β h => ?_⟩
    · rw [ho k, ← hpart k]
      by_cases heq : k = ℓ
      · subst heq; simp [Heap.update, hmOld]
      · simp [Heap.update, heq]
    · have huβ := hfut β (hf β h)
      have hnm : β ∉ L_upd := fun hm => by obtain ⟨H', k', hl⟩ := hallL β hm; rw [huβ] at hl; cases hl
      rw [World.appendLifs_not_mem hnm, huβ]

/-! #### Part 8.3d: Shared Base-Reduction Step Lemmas for Bisimulation -/

/-- Strengthened `PathAtW.update_split`: if a path in `M.update ℓ vmNew` never dereferences `ℓ`,
then no `M`-path to `.refLoc ℓ` can have its `.deref` extension as a prefix of `q`. -/
theorem PathAtW.update_split_avoid {M W p0 v q u ℓ vmNew}
    (h : PathAtW (M.update ℓ vmNew) W p0 v q u) :
    (PathAtW M W p0 v q u ∧
      ∀ p', PathAtW M W p0 v p' (.refLoc ℓ) → ¬BorPath.Prefix (.step p' .deref) q) ∨
    ∃ pℓ, PathAtW M W p0 v pℓ (.refLoc ℓ) ∧ PathAtW (M.update ℓ vmNew) W (.step pℓ .deref) vmNew q u := by
  induction h with
  | here =>
    refine Or.inl ⟨.here _ _, fun p' hp' hpre => ?_⟩
    have h1 := hp'.prefix.depth_le
    have h2 := hpre.depth_le
    simp only [BorPath.depth] at h2
    omega
  | @deref p q ℓ₀ w u hm hrest ih =>
    by_cases heq : ℓ₀ = ℓ
    · subst heq
      simp only [Heap.update, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      exact Or.inr ⟨p, .here p (.refLoc ℓ₀), hrest⟩
    · simp only [Heap.update, ite_eq_right_iff.mpr (fun h => absurd h heq)] at hm
      rcases ih with ⟨hM, hav⟩ | ⟨pℓ, h1, h2⟩
      · refine Or.inl ⟨.deref hm hM, fun p' hp' hpre => ?_⟩
        cases hp' with
        | here => exact heq rfl
        | deref hm' hp'' =>
          rw [hm] at hm'; injection hm' with hm'; subst hm'
          exact hav p' hp'' hpre
      · exact Or.inr ⟨pℓ, .deref hm h1, h2⟩
  | fst _ ih =>
    rcases ih with ⟨hM, hav⟩ | ⟨pℓ, h1, h2⟩
    · refine Or.inl ⟨.fst hM, fun p' hp' hpre => ?_⟩
      cases hp' with
      | fst hp'' => exact hav p' hp'' hpre
      | snd hp'' =>
        exact BorPath.Prefix.disjoint_siblings (by decide)
          (hp''.prefix.trans ((BorPath.Prefix.step .deref (.refl _)).trans hpre)) hM.prefix
    · exact Or.inr ⟨pℓ, .fst h1, h2⟩
  | snd _ ih =>
    rcases ih with ⟨hM, hav⟩ | ⟨pℓ, h1, h2⟩
    · refine Or.inl ⟨.snd hM, fun p' hp' hpre => ?_⟩
      cases hp' with
      | snd hp'' => exact hav p' hp'' hpre
      | fst hp'' =>
        exact BorPath.Prefix.disjoint_siblings (by decide)
          (hp''.prefix.trans ((BorPath.Prefix.step .deref (.refl _)).trans hpre)) hM.prefix
    · exact Or.inr ⟨pℓ, .snd h1, h2⟩
  | mutWrap hl _ ih =>
    rcases ih with ⟨hM, hav⟩ | ⟨pℓ, h1, h2⟩
    · refine Or.inl ⟨.mutWrap hl hM, fun p' hp' hpre => ?_⟩
      cases hp' with
      | mutWrap _ hp'' => exact hav p' hp'' hpre
    · exact Or.inr ⟨pℓ, .mutWrap hl h1, h2⟩

private theorem step_addVal {M W R₁ R₂ m n}
    (h1 : ExprAssoc M W [] R₁ (.nat m) (.nat m) .nat)
    (h2 : ExprAssoc M W [] R₂ (.nat n) (.nat n) .nat) :
    ExprAssoc M W [] (Res.union R₁ R₂) (.nat (m + n)) (.nat (m + n)) .nat := by
  have he1 := ownFree_val_empty_owned .nat h1 (.nat m)
  have he2 := ownFree_val_empty_owned .nat h2 (.nat n)
  refine .weak (R := Res.empty) ⟨fun k => ⟨False.elim, fun h => h.elim (he1 k) (he2 k)⟩,
    fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
    fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
    fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h⟩ (.nat (m + n) .nil)

private theorem step_letPairVal {M W R₁ R₂ v1m v2m v1h v2h em₂ eh₂ T₁ T₂ U}
    (hd : Res.Disj R₁ R₂)
    (h1 : ExprAssoc M W [] R₁ (.pair v1m v2m) (.pair v1h v2h) (.pair T₁ T₂))
    (h2 : ExprAssoc M W [some T₂, some T₁] R₂ em₂ eh₂ U)
    (hv1m : IsVal v1m) (hv2m : IsVal v2m) :
    ExprAssoc M W [] (Res.union R₁ R₂) (subst 0 v2m (subst 1 v1m em₂)) (subst 0 v2h (subst 1 v1h eh₂)) U := by
  obtain ⟨a1, a2, b1, b2, Ra, Rb, hpe1, hpe2, ha1, ha2, hb1, hb2, hdab, hwab, ea, eb⟩ :=
    canon_pair h1 (.pair hv1m hv2m)
  injection hpe1 with h1a h2a; injection hpe2 with h1b h2b; subst h1a h2a h1b h2b
  have hd_u : Res.Disj (Res.union Ra Rb) R₂ := hd.mono hwab (.refl _)
  have hda2 : Res.Disj Ra R₂ := {
    owned := fun k ⟨a, b⟩ => hd_u.owned k ⟨Or.inl a, b⟩
    directMutL := fun k ⟨a, b⟩ => hd_u.directMutL k ⟨Or.inl a, b⟩
    directMutR := fun k ⟨a, b⟩ => hd_u.directMutR k ⟨a, Or.inl b⟩
    directShareL := fun k ⟨a, b⟩ => hd_u.directShareL k ⟨Or.inl a, b⟩
    directShareR := fun k ⟨a, b⟩ => hd_u.directShareR k ⟨a, Or.inl b⟩
    mutMut := fun k ⟨a, b⟩ => hd_u.mutMut k ⟨Or.inl a, b⟩
    mutShareL := fun k ⟨a, b⟩ => hd_u.mutShareL k ⟨Or.inl a, b⟩
    mutShareR := fun k ⟨a, b⟩ => hd_u.mutShareR k ⟨a, Or.inl b⟩
    paths := fun p q a b => hd_u.paths p q (Or.inl a) b
    histMutL := fun p q a b => hd_u.histMutL p q (Or.inl a) b
    histMutR := fun p q a b => hd_u.histMutR p q a (Or.inl b)
    histHist := fun p q a b => hd_u.histHist p q (Or.inl a) b
    live := fun α ⟨a, b⟩ => hd_u.live α ⟨Or.inl a, b⟩
    future := fun α ⟨a, b⟩ => hd_u.future α ⟨Or.inl a, b⟩
    lends := fun δ ⟨a, b⟩ => hd_u.lends δ ⟨Or.inl a, b⟩
    liveEndL := fun α ⟨a, b⟩ => hd_u.liveEndL α ⟨Or.inl a, b⟩
    liveEndR := fun α ⟨a, b⟩ => hd_u.liveEndR α ⟨a, Or.inl b⟩
  }
  have hdb2 : Res.Disj Rb R₂ := {
    owned := fun k ⟨a, b⟩ => hd_u.owned k ⟨Or.inr a, b⟩
    directMutL := fun k ⟨a, b⟩ => hd_u.directMutL k ⟨Or.inr a, b⟩
    directMutR := fun k ⟨a, b⟩ => hd_u.directMutR k ⟨a, Or.inr b⟩
    directShareL := fun k ⟨a, b⟩ => hd_u.directShareL k ⟨Or.inr a, b⟩
    directShareR := fun k ⟨a, b⟩ => hd_u.directShareR k ⟨a, Or.inr b⟩
    mutMut := fun k ⟨a, b⟩ => hd_u.mutMut k ⟨Or.inr a, b⟩
    mutShareL := fun k ⟨a, b⟩ => hd_u.mutShareL k ⟨Or.inr a, b⟩
    mutShareR := fun k ⟨a, b⟩ => hd_u.mutShareR k ⟨a, Or.inr b⟩
    paths := fun p q a b => hd_u.paths p q (Or.inr a) b
    histMutL := fun p q a b => hd_u.histMutL p q (Or.inr a) b
    histMutR := fun p q a b => hd_u.histMutR p q a (Or.inr b)
    histHist := fun p q a b => hd_u.histHist p q (Or.inr a) b
    live := fun α ⟨a, b⟩ => hd_u.live α ⟨Or.inr a, b⟩
    future := fun α ⟨a, b⟩ => hd_u.future α ⟨Or.inr a, b⟩
    lends := fun δ ⟨a, b⟩ => hd_u.lends δ ⟨Or.inr a, b⟩
    liveEndL := fun α ⟨a, b⟩ => hd_u.liveEndL α ⟨Or.inr a, b⟩
    liveEndR := fun α ⟨a, b⟩ => hd_u.liveEndR α ⟨a, Or.inr b⟩
  }
  have hsub1 : ExprAssoc M W [some T₂] (Res.union Ra R₂) (subst 1 v1m em₂) (subst 1 v1h eh₂) U :=
    subst_some_preserves_assoc (k := 1) (Γ := [some T₂]) (by simp) ea ha1 hb1 hda2 h2
  have hsub2 : ExprAssoc M W [] (Res.union Rb (Res.union Ra R₂))
      (subst 0 v2m (subst 1 v1m em₂)) (subst 0 v2h (subst 1 v1h eh₂)) U :=
    subst_some_preserves_assoc (k := 0) (Γ := []) (by simp) eb ha2 hb2
      (hdab.symm.union_right hdb2) hsub1
  have hweak : Res.Weak (Res.union Rb (Res.union Ra R₂)) (Res.union (Res.union Ra Rb) R₂) :=
    ⟨fun _ => ⟨fun h => h.elim (fun b => Or.inl (Or.inr b)) (fun h' => h'.elim (fun a => Or.inl (Or.inl a)) Or.inr),
               fun h => h.elim (fun h' => h'.elim (fun a => Or.inr (Or.inl a)) Or.inl) (fun c => Or.inr (Or.inr c))⟩,
     fun _ h => h.elim (fun b => Or.inl (Or.inr b)) (fun h' => h'.elim (fun a => Or.inl (Or.inl a)) Or.inr),
     fun _ h => h.elim (fun b => Or.inl (Or.inr b)) (fun h' => h'.elim (fun a => Or.inl (Or.inl a)) Or.inr),
     fun _ h => h.elim (fun b => Or.inl (Or.inr b)) (fun h' => h'.elim (fun a => Or.inl (Or.inl a)) Or.inr),
     fun _ h => h.elim (fun b => Or.inl (Or.inr b)) (fun h' => h'.elim (fun a => Or.inl (Or.inl a)) Or.inr),
     fun _ h => h.elim (fun b => Or.inl (Or.inr b)) (fun h' => h'.elim (fun a => Or.inl (Or.inl a)) Or.inr),
     fun _ h => h.elim (fun b => Or.inl (Or.inr b)) (fun h' => h'.elim (fun a => Or.inl (Or.inl a)) Or.inr),
     fun _ h => h.elim (fun b => Or.inl (Or.inr b)) (fun h' => h'.elim (fun a => Or.inl (Or.inl a)) Or.inr),
     fun _ h => h.elim (fun b => Or.inl (Or.inr b)) (fun h' => h'.elim (fun a => Or.inl (Or.inl a)) Or.inr),
     fun _ h => h.elim (fun b => Or.inl (Or.inr b)) (fun h' => h'.elim (fun a => Or.inl (Or.inl a)) Or.inr)⟩
  exact .weak (hweak.trans (hwab.union_mono (.refl _))) hsub2

private theorem step_newRefVal {M W R vm vh T ℓ}
    (hwf : World.WellFormed M W) (hct : CellTy T)
    (h1 : ExprAssoc M W [] R vm vh T) (hvm : IsVal vm) (hfresh : M ℓ = none) :
    ∃ R', ExprAssoc (M.update ℓ vm) W [] R' (.refLoc ℓ) (.refVal vh) (.ref T) ∧
      StepEffect M W [] R (M.update ℓ vm) W R' [] := by
  obtain ⟨hc, hcov, hdir⟩ := val_cellAssoc hct h1 hvm
  have hnotℓ : ¬R.ownedLocs ℓ := fun h => by obtain ⟨w, hw⟩ := hc.in_dom ℓ h; rw [hfresh] at hw; cases hw
  have hc' : CellAssoc (M.update ℓ vm) (LocUnion (LocSingle ℓ) R.ownedLocs) (.refLoc ℓ) (.refVal vh) (.ref T) :=
    .ref (by simp [Heap.update]) hnotℓ (hc.frame_update hnotℓ vm)
  have hcov' : LenderCovered (M.update ℓ vm) W [] (LocUnion (LocSingle ℓ) R.ownedLocs) := by
    intro δ e hbor hr k hk hreach'
    have hag : ∀ x, ReachLocW M W e.origMut x → (M.update ℓ vm) x = M x := fun x hx => by
      have hne : x ≠ ℓ := fun heq => ((hwf.1 δ e hbor).2.2.2.2 hr).1 x (heq ▸ hx) (heq ▸ hfresh)
      simp [Heap.update, hne]
    have hreach := (ReachLocW.frame_agree_iff hag k).mp hreach'
    rcases hk with rfl | ho
    · exact False.elim (((hwf.1 δ e hbor).2.2.2.2 hr).1 k hreach hfresh)
    · exact hcov δ e hbor hr k ho hreach
  refine ⟨Res.singleRef (LocUnion (LocSingle ℓ) R.ownedLocs), .refVal .nil hc' hcov', ?_⟩
  exact .alloc ℓ vm hfresh (fun _ => Iff.rfl)
    (fun k h => h.imp_right (hdir k))
    (fun _ h => False.elim h) (fun _ h => False.elim h) (fun _ h => False.elim h)
    (fun _ h => False.elim h) (fun _ h => False.elim h) (fun _ h => False.elim h)
    (fun _ h => False.elim h) (fun _ h => False.elim h)

private theorem step_freeRefVal {M W R ℓ v wh U}
    (h1 : ExprAssoc M W [] R (.refLoc ℓ) (.refVal wh) (.ref U)) (hm : M ℓ = some v) :
    ∃ R', ExprAssoc (M.erase ℓ) W [] R' v wh U ∧
      StepEffect M W [] R (M.erase ℓ) W R' [] := by
  obtain ⟨ℓ', wh', S, hre1, hre2, hc, hcov, hw⟩ := canon_ref h1 (.refLoc ℓ)
  injection hre1 with hℓeq; injection hre2 with hwheq; subst hℓeq hwheq
  cases hc with | @ref S_in _ v0 _ _ hm0 hnotℓ hin =>
  rw [hm0] at hm; injection hm with hveq; subst v0
  have hcovℓ : LenderCovered M W [] (LocSingle ℓ) := fun δ e hb hr k hk hr' =>
    hcov δ e hb hr k (Or.inl hk) hr'
  have hcovIn : LenderCovered (M.erase ℓ) W [] S_in := by
    intro δ e hb hr k hk hreach'
    have hag : ∀ x, ReachLocW M W e.origMut x → (M.erase ℓ) x = M x := fun x hx => by
      have hne : x ≠ ℓ := fun heq => by subst heq; cases hcovℓ δ e hb hr x rfl hx
      simp [Heap.erase, hne]
    exact hcov δ e hb hr k (Or.inr hk) ((ReachLocW.frame_agree_iff hag k).mp hreach')
  have hin' : CellAssoc (M.erase ℓ) S_in v wh U := hin.frame_erase hnotℓ
  refine ⟨Res.singleRef S_in, hin'.toExprAssoc hcovIn, ?_⟩
  refine .free ℓ ((hw.owned ℓ).mp (Or.inl rfl)) (hw.direct ℓ (Or.inl rfl)) hcovℓ (fun k => ?_)
    (fun k hk => hw.direct k (Or.inr hk))
    (fun _ h => False.elim h) (fun _ h => False.elim h) (fun _ h => False.elim h)
    (fun _ h => False.elim h) (fun _ h => False.elim h) (fun _ h => False.elim h)
    (fun _ h => False.elim h) (fun _ h => False.elim h)
  rw [← hw.owned k]; simp only [Res.singleRef, LocUnion, LocSingle]
  exact ⟨fun hk => ⟨Or.inr hk, fun heq => hnotℓ (heq ▸ hk)⟩,
         fun ⟨h, hne⟩ => h.elim (fun heq => False.elim (hne heq)) id⟩

private theorem step_withLifetime {M W R₀ α bm bh T}
    (hwf : World.WellFormed M W) (hu : W.lifs α = .unused) (hnf : ¬R₀.futureLifs α)
    (hbody : ExprAssoc M W [some (.nowL α)] R₀ bm bh T) :
    ∃ R', ExprAssoc M (W.setLif α (.live [] 0)) [] R'
      (subst 0 (.nowTok α) bm) (subst 0 (.nowTokH α [] 0) bh) T ∧
      StepEffect M W [] (Res.addFuture α R₀) M (W.setLif α (.live [] 0)) R' [] := by
  let R_act : Res := { Res.empty with futureLifs := fun β => β = α }
  let Rc := R₀.clip M W
  have hbc : ExprAssoc M W [some (.nowL α)] Rc bm bh T := hbody.clip hwf
  have hd_fut : Res.Disj R_act Rc := {
    owned := LocDisj.empty_left _, directMutL := LocDisj.empty_left _, directMutR := LocDisj.empty_right _
    directShareL := LocDisj.empty_left _, directShareR := LocDisj.empty_right _
    mutMut := LocDisj.empty_left _, mutShareL := LocDisj.empty_left _, mutShareR := LocDisj.empty_right _
    paths := PathDisj.empty_left _, histMutL := PathDisj.empty_left _, histMutR := PathDisj.empty_right _
    histHist := PathDisj.empty_left _, live := fun _ ⟨h, _⟩ => h
    future := fun β ⟨heq, hf⟩ => hnf (heq ▸ hf.1), lends := fun _ ⟨h, _⟩ => h
    liveEndL := fun _ ⟨h, _⟩ => h, liveEndR := fun _ ⟨_, h⟩ => h
  }
  have hbody' : ExprAssoc M (W.setLif α (.live [] 0)) [some (.nowL α)] Rc bm bh T :=
    hbc.frame_newLif hwf hd_fut hu rfl
  have hnow : ExprAssoc M (W.setLif α (.live [] 0)) [] (Res.singleNow α) (.nowTok α) (.nowTokH α [] 0) (.nowL α) :=
    .nowVal .nil (by simp [World.setLif]) (HistEquiv.refl [])
  have hd_now : Res.Disj (Res.singleNow α) Rc := {
    owned := LocDisj.empty_left _, directMutL := LocDisj.empty_left _, directMutR := LocDisj.empty_right _
    directShareL := LocDisj.empty_left _, directShareR := LocDisj.empty_right _
    mutMut := LocDisj.empty_left _, mutShareL := LocDisj.empty_left _, mutShareR := LocDisj.empty_right _
    paths := PathDisj.empty_left _, histMutL := PathDisj.empty_left _, histMutR := PathDisj.empty_right _
    histHist := PathDisj.empty_left _
    live := fun β ⟨heq, hl⟩ => hl.2 (heq ▸ hu)
    future := fun _ ⟨h, _⟩ => h, lends := fun _ ⟨h, _⟩ => h
    liveEndL := fun β ⟨heq, hed⟩ => by subst heq; obtain ⟨H, h⟩ := hed.2; rw [hu] at h; cases h
    liveEndR := fun _ ⟨_, h⟩ => h
  }
  refine ⟨Res.union (Res.singleNow α) Rc,
    subst_some_preserves_assoc (k := 0) (Γ := []) (by simp) hnow (.nowTok α) (.nowTokH α [] 0) hd_now hbody', ?_⟩
  exact .newLif α hu (Or.inl rfl)
    (fun k => by simp [Res.union, Res.singleNow, Res.empty, LocUnion, LocEmpty, Rc, Res.clip, Res.addFuture])
    (fun k h => h.elim False.elim (fun x => x.1))
    (fun k h => h.elim False.elim (fun x => x.1))
    (fun k h => h.elim False.elim (fun x => x.1))
    (fun q h => h.elim False.elim (fun x => x.1))
    (fun q h => h.elim False.elim (fun x => x.1))
    (fun β h => h.elim Or.inl (fun x => Or.inr x.1))
    (fun β h => h.elim False.elim (fun x => ⟨Or.inr x.1, fun heq => hnf (heq ▸ x.1)⟩))
    (fun δ h => h.elim False.elim (fun x => x.1))
    (fun β h => h.elim False.elim (fun x => x.1))

private theorem step_endLifetimeVal {M W R α H k}
    (h1 : ExprAssoc M W [] R (.nowTok α) (.nowTokH α H k) (.nowL α)) :
    ∃ R', ExprAssoc M (W.setLif α (.dead H)) [] R' (.endTok α) (.endTokH α H) (.endL α) ∧
      StepEffect M W [] R M (W.setLif α (.dead H)) R' [] := by
  obtain ⟨H', Htot, k', _, hheq, hl, heqH, hw⟩ := canon_now h1 (.nowTok α)
  injection hheq with _ hH' hk'; subst hH' hk'
  let R' : Res := { R with endLifs := fun β => β = α ∨ R.endLifs β }
  have hweak : Res.Weak (Res.singleEnd α) R' :=
    ⟨fun loc => (hw.owned loc), fun _ h => False.elim h, fun _ h => False.elim h,
     fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
     fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
     fun β h => Or.inl h⟩
  refine ⟨R', .weak hweak (.endVal .nil (by simp [World.setLif]) (HistEquiv.refl H)), ?_⟩
  exact .endLif α H Htot k hl heqH (hw.live α rfl)
    (fun _ => Iff.rfl) (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)

private theorem step_reclaimVal {M W R₁ R₂ δ α om oh H U}
    (hwf : World.WellFormed M W)
    (h1 : ExprAssoc M W [] R₁ (.lendVal α om) (.lendValH δ α oh) (.lendL α U))
    (h2 : ExprAssoc M W [] R₂ (.endTok α) (.endTokH α H) (.endL α))
    (hom : IsVal om) :
    ∃ W' R', ExprAssoc M W' [] R' om (restore H (.base δ) oh) U ∧
      StepEffect M W [] (Res.union R₁ R₂) M W' R' [] := by
  obtain ⟨δ', om', oh', b, So, Sv, P, hle1, hle2, hbor, _, _, _, _, _, hb, hw1⟩ := canon_lend h1 (.lendVal α hom)
  injection hle1 with _ hom'; injection hle2 with hδ' _ hoh'; subst hom' hδ' hoh'
  obtain ⟨H', Htot, _, he2, hdead, heqH, hw2⟩ := canon_end h2 (.endTok α)
  injection he2 with _ hH'; subst hH'
  have hrestEq : restore (W.histOf α) (.base δ) oh = restore H (.base δ) oh := by
    simp only [World.histOf, hdead]; exact heqH (.base δ) oh
  rw [hrestEq] at hb
  let entry : BorEntry := ⟨α, om, oh, U, false, b⟩
  have hSvReach : ∀ k, Sv k → ReachLocW M W entry.origMut k := fun k hk => (hb.reachLocW_iff k).mp hk
  have hPReach : ∀ q, P q → ReachPathW W entry.origHist q := fun q hq =>
    (ReachPathW.restore_iff W H (.base δ) oh q).mp ((hb.reachPathW_iff q).mp hq)
  have hb' := hb.reclaim_drop hwf hbor rfl ⟨Htot, hdead⟩ hSvReach hPReach
  obtain ⟨R', he', ho', hd', hm', hs', hp', hh', hl', hf', hle', hen'⟩ := hb'.toExprAssoc
  have ho2 : ∀ k, ¬R₂.ownedLocs k := fun k hk => (hw2.owned k).mpr hk
  refine ⟨W.setBor δ { entry with reclaimed := true }, R', he', ?_⟩
  refine .reclaim δ entry hbor rfl ⟨Htot, hdead⟩ (Or.inl (hw1.lends δ rfl)) (Or.inr (hw2.ends α rfl))
    (fun k => ?_)
    (fun k hk => Or.inr (hSvReach k (hb.so_sub_sv k (hd' k hk))))
    (fun k hk => Or.inr (hSvReach k (hm' k hk)))
    (fun k hk => False.elim (hs' k hk))
    (fun q hq => Or.inr (hPReach q (hp' q hq)))
    (fun q hq => False.elim (hh' q hq))
    (fun β h => False.elim (hl' β h))
    (fun β h => False.elim (hf' β h))
    (fun δ' h => False.elim (hle' δ' h))
    (fun β h => False.elim (hen' β h))
  rw [ho' k]; simp only [Res.union, LocUnion]
  exact ⟨fun h => Or.inl ((hw1.owned k).mp h),
         fun h => h.elim (fun h1' => (hw1.owned k).mpr h1') (fun h2' => False.elim (ho2 k h2'))⟩

private theorem step_borrowVal {M W R₁ R₂ α H k vm vh T}
    (hwf : World.WellFormed M W) (hlhv : World.LiveHistValid W) (hbt : BorrowTy T)
    (h1 : ExprAssoc M W [] R₁ (.nowTok α) (.nowTokH α H k) (.nowL α))
    (h2 : ExprAssoc M W [] R₂ vm vh T) (hvm : IsVal vm) :
    ∃ W' R', ExprAssoc M W' [] R'
      (.pair (.nowTok α) (.pair (.mutVal [α] vm) (.lendVal α vm)))
      (.pair (.nowTokH α H (k + 1)) (.pair (.mutValH [.base ⟨α, k⟩] [α] vh) (.lendValH ⟨α, k⟩ α vh)))
      (.pair (.nowL α) (.pair (.mutL [α] T) (.lendL α T))) ∧
      StepEffect M W [] (Res.union R₁ R₂) M W' R' [] := by
  obtain ⟨H', Htot, k', _, hne, hl, heqH, hw1⟩ := canon_now h1 (.nowTok α)
  injection hne with _ hH' hk'; subst hH' hk'
  obtain ⟨Sv, P, hb, hSvSub, hPSub⟩ := borrowAssoc_val_extract_aux h2 rfl hbt hvm
  let δ0 : BorId := ⟨α, k⟩
  let e0 : BorEntry := ⟨α, vm, vh, T, false, W.nextBirth⟩
  let W' := (W.setLif α (.live Htot (k + 1))).addBor δ0 e0
  have hnone0 : W.bors δ0 = none := by
    cases h : W.bors δ0 with
    | none => rfl
    | some e => exact False.elim (Nat.lt_irrefl k ((hwf.1 δ0 e h).2.2.2.1 Htot k hl))
  have hlive_iff : ∀ β, W'.isLive β ↔ W.isLive β := by
    intro β; constructor
    · rintro ⟨H1, k1, h⟩; by_cases heq : β = α
      · subst heq; exact ⟨Htot, k, hl⟩
      · simp [W', World.addBor, World.setLif, heq] at h; exact ⟨H1, k1, h⟩
    · rintro ⟨H1, k1, h⟩; by_cases heq : β = α
      · subst heq; exact ⟨Htot, k + 1, by simp [W', World.addBor, World.setLif]⟩
      · exact ⟨H1, k1, by simp [W', World.addBor, World.setLif, heq, h]⟩
  have hnow' : ExprAssoc M W' [] (Res.singleNow α) (.nowTok α) (.nowTokH α H (k + 1)) (.nowL α) :=
    .nowVal (Htot := Htot) .nil (by simp [W', World.addBor, World.setLif]) heqH
  have hst0 : MutStackValid M W' [.base δ0] [α] vm := by
    refine ⟨rfl, List.nodup_singleton _, fun i hi1 hi2 => ?_⟩
    have hi : i = 0 := by simp at hi1; omega
    subst hi; refine ⟨rfl, e0, by simp [W', World.addBor, BorPath.root], rfl, rfl, .here _ _⟩
  have hpd0 : PathDisj (fun q => ∃ p ∈ [BorPath.base δ0], BorPath.Prefix p q) P := by
    intro q1 q2 ⟨p, hp, hpre⟩ hq2
    simp only [List.mem_singleton] at hp; subst hp
    exact BorPath.Indep.of_root_ne fun hrt =>
      hb.paths_in_bors q2 hq2 (hrt ▸ hpre.root_eq.symm ▸ hnone0)
  have hpc0 : PathCoveredK W' none (([BorPath.base δ0]).map BorPath.root ++ []) [.base δ0] := by
    intro δ' e' hbor' hr' _ p hp q hq hni
    simp only [List.mem_singleton] at hp; subst hp
    by_cases hδ : δ' = δ0
    · subst hδ; simp [BorPath.root]
    · have hborW : W.bors δ' = some e' := by simpa [W', World.addBor, World.setLif, hδ] using hbor'
      have hqW : ReachPathW W e'.origHist q := hq.mono_world (fun β => (hlive_iff β).mp)
      have hqne := ((hwf.1 δ' e' hborW).2.2.2.2 hr').2.2.2.2 q hqW
      exact False.elim (hni (BorPath.Indep.of_root_ne fun hrt => hqne (hrt ▸ hnone0)))
  have hbMut : BorrowAssoc M W' none [] LocEmpty Sv
      (fun q => (∃ p ∈ [BorPath.base δ0], BorPath.Prefix p q) ∨ P q)
      (.mutVal [α] vm) (.mutValH [.base δ0] [α] vh) (.mutL [α] T) :=
    .mutLive (fun β hm => by simp only [List.mem_singleton] at hm; subst hm; exact ⟨Htot, k + 1, by simp [W', World.addBor, World.setLif]⟩)
      hst0 (fun _ _ h => by cases h) hpd0 hpc0 (fun _ h => by cases h) (hb.to_mut_inner hwf hl rfl)
  have hrest0 : restore (W'.histOf α) (.base δ0) vh = vh := by
    have hhist : W'.histOf α = Htot := by simp [W', World.histOf, World.addBor, World.setLif]
    rw [hhist]
    exact restore_eq_of_not_in_bors (hlhv α Htot k hl) hnone0
  have hbLend := hb.to_lend_birth hwf hl rfl
  have hcm : ClosedExpr vm := fun n u => (exprAssoc_subst_ge h2 n (Nat.zero_le _) u u).1
  have hch : ClosedExpr vh := fun n u => (exprAssoc_subst_ge h2 n (Nat.zero_le _) u u).2
  have hl_e : ExprAssoc M W' [] (Res.singleLend R₂.ownedLocs δ0) (.lendVal α vm) (.lendValH δ0 α vh) (.lendL α T) :=
    .lendVal (b := W.nextBirth) .nil (by simp [W', World.addBor, e0]) (by simp [W', World.addBor, World.setLif])
      hvm (h2.isVal_iff.mp hvm) hcm hch (by rw [hrest0]; exact hbLend)
  have hd_ml : Res.Disj (Res.singleMut Sv (fun q => (∃ p ∈ [BorPath.base δ0], BorPath.Prefix p q) ∨ P q))
      (Res.singleLend R₂.ownedLocs δ0) := {
    owned := LocDisj.empty_left _, directMutL := LocDisj.empty_left _, directMutR := LocDisj.empty_left _
    directShareL := LocDisj.empty_left _, directShareR := LocDisj.empty_left _
    mutMut := LocDisj.empty_right _, mutShareL := LocDisj.empty_right _, mutShareR := LocDisj.empty_left _
    paths := PathDisj.empty_right _, histMutL := PathDisj.empty_left _, histMutR := PathDisj.empty_left _
    histHist := PathDisj.empty_left _, live := fun _ ⟨h, _⟩ => h, future := fun _ ⟨h, _⟩ => h
    lends := fun _ ⟨h, _⟩ => h, liveEndL := fun _ ⟨h, _⟩ => h, liveEndR := fun _ ⟨h, _⟩ => h
  }
  have hd_nml : Res.Disj (Res.singleNow α)
      (Res.union (Res.singleMut Sv (fun q => (∃ p ∈ [BorPath.base δ0], BorPath.Prefix p q) ∨ P q))
                 (Res.singleLend R₂.ownedLocs δ0)) := {
    owned := LocDisj.empty_left _, directMutL := LocDisj.empty_left _, directMutR := LocDisj.empty_right _
    directShareL := LocDisj.empty_left _, directShareR := LocDisj.empty_right _
    mutMut := LocDisj.empty_left _, mutShareL := LocDisj.empty_left _, mutShareR := LocDisj.empty_right _
    paths := PathDisj.empty_left _, histMutL := PathDisj.empty_left _, histMutR := PathDisj.empty_right _
    histHist := PathDisj.empty_left _, live := fun _ ⟨_, h⟩ => h.elim id id
    future := fun _ ⟨h, _⟩ => h, lends := fun _ ⟨h, _⟩ => h
    liveEndL := fun _ ⟨_, h⟩ => h.elim id id, liveEndR := fun _ ⟨h, _⟩ => h.elim id id
  }
  have ho1 : ∀ loc, ¬R₁.ownedLocs loc := fun loc h => (hw1.owned loc).mpr h
  refine ⟨W', Res.union (Res.singleNow α) (Res.union
      (Res.singleMut Sv (fun q => (∃ p ∈ [BorPath.base δ0], BorPath.Prefix p q) ∨ P q))
      (Res.singleLend R₂.ownedLocs δ0)),
    .pair .nil hd_nml hnow' (.pair .nil hd_ml (.mutVal .nil hbMut) hl_e), ?_⟩
  exact .borrow α Htot k R₂.ownedLocs Sv P vm vh T hl (Or.inl (hw1.live α rfl)) hb
    (fun loc h => (hSvSub loc h).elim (fun ⟨a, b⟩ => Or.inl ⟨Or.inr a, Or.inr b⟩) (fun c => Or.inr (Or.inr c)))
    (fun q h => Or.inr (hPSub q h))
    (fun loc => by
      simp only [Res.union, Res.singleNow, Res.singleMut, Res.singleLend, Res.empty, LocUnion, LocEmpty]
      exact ⟨fun h => h.elim False.elim (fun h' => h'.elim False.elim Or.inr),
             fun h => h.elim (fun a => False.elim (ho1 loc a)) (fun b => Or.inr (Or.inr b))⟩)
    (fun _ h => by simp [Res.union, Res.singleNow, Res.singleMut, Res.singleLend, Res.empty, LocUnion, LocEmpty] at h)
    (fun loc h => by
      simp only [Res.union, Res.singleNow, Res.singleMut, Res.singleLend, Res.empty, LocUnion, LocEmpty] at h
      have hSv : Sv loc := h.elim False.elim (fun h' => h'.elim id False.elim)
      exact (hSvSub loc hSv).elim (fun ⟨a, b⟩ => Or.inl ⟨Or.inr a, Or.inr b⟩) (fun c => Or.inr (Or.inr c)))
    (fun _ h => by simp [Res.union, Res.singleNow, Res.singleMut, Res.singleLend, Res.empty, LocUnion, LocEmpty] at h)
    (fun q h => by
      simp only [Res.union, Res.singleNow, Res.singleMut, Res.singleLend, Res.empty, PathUnion, PathEmpty] at h
      rcases h with h | ((⟨p, hp, hpre⟩ | hP) | h)
      · exact False.elim h
      · simp only [List.mem_singleton] at hp; subst hp; exact Or.inl hpre
      · exact Or.inr (Or.inr (hPSub q hP))
      · exact False.elim h)
    (fun _ h => by simp [Res.union, Res.singleNow, Res.singleMut, Res.singleLend, Res.empty, PathUnion, PathEmpty] at h)
    (fun β h => by
      simp only [Res.union, Res.singleNow, Res.singleMut, Res.singleLend, Res.empty] at h
      rcases h with rfl | h
      · exact Or.inl (hw1.live β rfl)
      · exact False.elim (h.elim id id))
    (fun _ h => by simp [Res.union, Res.singleNow, Res.singleMut, Res.singleLend, Res.empty] at h)
    (fun δ h => by
      simp only [Res.union, Res.singleNow, Res.singleMut, Res.singleLend, Res.empty] at h
      rcases h with h | (h | rfl)
      · exact False.elim h
      · exact False.elim h
      · exact Or.inl rfl)
    (fun _ h => by simp [Res.union, Res.singleNow, Res.singleMut, Res.singleLend, Res.empty] at h)

private theorem baseTy_val_exprAssoc {M W v T} (hbt : BaseTy T)
    (hsk : SkelAssoc v v T) : ExprAssoc M W [] Res.empty v v T := by
  cases hbt with
  | unit => cases hsk; exact .unit .nil
  | nat => cases hsk; exact .nat _ .nil
  | bool => cases hsk; exact .bool _ .nil

private theorem step_joinMutVal {M W R L₁ L₂ ps₁ ps₂ vm vh U}
    (h1 : ExprAssoc M W [] R (.mutVal L₁ (.mutVal L₂ vm)) (.mutValH ps₁ L₁ (.mutValH ps₂ L₂ vh))
      (.mutL L₁ (.mutL L₂ U))) (hvm : IsVal vm) :
    ExprAssoc M W [] R (.mutVal (L₁ ++ L₂) vm) (.mutValH (ps₁ ++ ps₂) (L₁ ++ L₂) vh) (.mutL (L₁ ++ L₂) U) := by
  obtain ⟨ps₁', wm', wh', Sv, P, hm1, hh1, hb, hw⟩ := canon_mut h1 (.mutVal L₁ (.mutVal L₂ hvm))
  injection hm1 with _ hwm'; injection hh1 with hps1' _ hwh'; subst hwm' hps1' hwh'
  obtain ⟨Sv', P', hSv', hP', hb'⟩ := hb.joinMut_step
  have hwm : Res.Weak (Res.singleMut Sv' P') (Res.singleMut Sv P) :=
    ⟨fun _ => Iff.rfl, fun _ h => h, hSv', fun _ h => h, hP',
     fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  exact .weak (hwm.trans hw) (.mutVal .nil hb')

private theorem step_dropMutVal {M W R L ps vm vh T}
    (h1 : ExprAssoc M W [] R (.mutVal L vm) (.mutValH ps L vh) (.mutL L T)) (hvm : IsVal vm) :
    ExprAssoc M W [] R .unit .unit .unit := by
  obtain ⟨_, _, _, Sv, P, _, _, _, hw⟩ := canon_mut h1 (.mutVal L hvm)
  have hwe : Res.Weak Res.empty (Res.singleMut Sv P) :=
    ⟨fun _ => Iff.rfl, fun _ h => False.elim h, fun _ h => False.elim h,
     fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
     fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
     fun _ h => False.elim h⟩
  exact .weak (hwe.trans hw) (.unit .nil)

private theorem step_shareValStep {M W R L ps vm vh T}
    (h1 : ExprAssoc M W [] R (.mutVal L vm) (.mutValH ps L vh) (.mutL L T)) (hvm : IsVal vm) :
    ∃ R', ExprAssoc M W [] R' (.shareVal L vm) (.shareValH L vh) (.shareL L T) ∧
      StepEffect M W [] R M W R' [] := by
  obtain ⟨ps', wm', wh', Sv, P, hm1, hh1, hb, hw⟩ := canon_mut h1 (.mutVal L hvm)
  injection hm1 with _ hwm'; injection hh1 with hps' _ hwh'; subst hwm' hps' hwh'
  obtain ⟨Sv', hSv', hs⟩ := ShareAssoc.of_mut hb
  refine ⟨Res.singleShare Sv', .shareVal .nil hs, ?_⟩
  exact .noop (hw.owned) (fun _ h => False.elim h) (fun _ h => False.elim h)
    (fun k hk => Or.inr (hw.mutL k (hSv' k hk)))
    (fun _ h => False.elim h) (fun _ h => False.elim h) (fun _ h => False.elim h)
    (fun _ h => False.elim h) (fun _ h => False.elim h) (fun _ h => False.elim h)

private theorem step_copyShareVal {M W R L vm vh T}
    (h1 : ExprAssoc M W [] R (.shareVal L vm) (.shareValH L vh) (.shareL L T)) (hvm : IsVal vm) :
    ExprAssoc M W [] R (.pair (.shareVal L vm) (.shareVal L vm))
      (.pair (.shareValH L vh) (.shareValH L vh)) (.pair (.shareL L T) (.shareL L T)) := by
  obtain ⟨wm', wh', Sv, hm1, hh1, hs, hw⟩ := canon_share h1 (.shareVal L hvm)
  injection hm1 with _ hwm'; injection hh1 with _ hwh'; subst hwm' hwh'
  have hds : Res.Disj (Res.singleShare Sv) (Res.singleShare Sv) := {
    owned := LocDisj.empty_left _, directMutL := LocDisj.empty_left _, directMutR := LocDisj.empty_left _
    directShareL := LocDisj.empty_left _, directShareR := LocDisj.empty_left _
    mutMut := LocDisj.empty_left _, mutShareL := LocDisj.empty_left _, mutShareR := LocDisj.empty_left _
    paths := PathDisj.empty_left _, histMutL := PathDisj.empty_left _, histMutR := PathDisj.empty_left _
    histHist := PathDisj.empty_left _, live := fun _ ⟨h, _⟩ => h, future := fun _ ⟨h, _⟩ => h
    lends := fun _ ⟨h, _⟩ => h, liveEndL := fun _ ⟨h, _⟩ => h, liveEndR := fun _ ⟨h, _⟩ => h
  }
  have hwu : Res.Weak (Res.union (Res.singleShare Sv) (Res.singleShare Sv)) (Res.singleShare Sv) :=
    ⟨fun _ => by simp [Res.union, Res.singleShare, Res.empty, LocUnion, LocEmpty],
     fun _ h => h.elim id id, fun _ h => h.elim id id, fun _ h => h.elim id id,
     fun _ h => h.elim id id, fun _ h => h.elim id id, fun _ h => h.elim id id,
     fun _ h => h.elim id id, fun _ h => h.elim id id, fun _ h => h.elim id id⟩
  exact .weak (hwu.trans hw) (.pair .nil hds (.shareVal .nil hs) (.shareVal .nil hs))

private theorem step_dropShareVal {M W R L vm vh T}
    (h1 : ExprAssoc M W [] R (.shareVal L vm) (.shareValH L vh) (.shareL L T)) (hvm : IsVal vm) :
    ExprAssoc M W [] R .unit .unit .unit := by
  obtain ⟨_, _, Sv, _, _, _, hw⟩ := canon_share h1 (.shareVal L hvm)
  have hwe : Res.Weak Res.empty (Res.singleShare Sv) :=
    ⟨fun _ => Iff.rfl, fun _ h => False.elim h, fun _ h => False.elim h,
     fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
     fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
     fun _ h => False.elim h⟩
  exact .weak (hwe.trans hw) (.unit .nil)

private theorem step_copyValMut {M W R L ps vm vh T}
    (hbt : BaseTy T)
    (h1 : ExprAssoc M W [] R (.mutVal L vm) (.mutValH ps L vh) (.mutL L T)) (hvm : IsVal vm) :
    vm = vh ∧ ExprAssoc M W [] R vm vh T := by
  obtain ⟨ps', wm', wh', Sv, P, hm1, hh1, hb, hw⟩ := canon_mut h1 (.mutVal L hvm)
  injection hm1 with _ hwm'; injection hh1 with hps' _ hwh'; subst hwm' hps' hwh'
  have hsk : SkelAssoc vm vh T := by
    obtain ⟨_, _, _, hm2, hh2, _, hlive | hdead⟩ := hb.inv_mutL
    · injection hm2 with _ hwm; injection hh2 with _ _ hwh; subst hwm; subst hwh
      exact hlive.2.2.2.2.2.choose_spec.choose_spec.2.1.toSkel
    · injection hm2 with _ hwm; injection hh2 with _ _ hwh; subst hwm; subst hwh
      exact hdead.2.2.1
  have heq : vm = vh := hsk.baseTy_eq hbt
  subst heq
  have hwe : Res.Weak Res.empty (Res.singleMut Sv P) :=
    ⟨fun _ => Iff.rfl, fun _ h => False.elim h, fun _ h => False.elim h,
     fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
     fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
     fun _ h => False.elim h⟩
  exact ⟨rfl, .weak (hwe.trans hw) (baseTy_val_exprAssoc hbt hsk)⟩

private theorem step_copyValShare {M W R L vm vh T}
    (hbt : BaseTy T)
    (h1 : ExprAssoc M W [] R (.shareVal L vm) (.shareValH L vh) (.shareL L T)) (hvm : IsVal vm) :
    vm = vh ∧ ExprAssoc M W [] R vm vh T := by
  obtain ⟨wm', wh', Sv, hm1, hh1, hs, hw⟩ := canon_share h1 (.shareVal L hvm)
  injection hm1 with _ hwm'; injection hh1 with _ hwh'; subst hwm' hwh'
  have hsk : SkelAssoc vm vh T := by
    cases hs with
    | shareLive _ _ hr => exact hr.toSkel
    | shareDead _ hsk => exact hsk
  have heq : vm = vh := hsk.baseTy_eq hbt
  subst heq
  have hwe : Res.Weak Res.empty (Res.singleShare Sv) :=
    ⟨fun _ => Iff.rfl, fun _ h => False.elim h, fun _ h => False.elim h,
     fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
     fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
     fun _ h => False.elim h⟩
  exact ⟨rfl, .weak (hwe.trans hw) (baseTy_val_exprAssoc hbt hsk)⟩

private theorem step_splitMutVal {M W R L ps a₁ a₂ b₁ b₂ T₁ T₂}
    (h1 : ExprAssoc M W [] R (.mutVal L (.pair a₁ a₂)) (.mutValH ps L (.pair b₁ b₂)) (.mutL L (.pair T₁ T₂)))
    (ha1 : IsVal a₁) (ha2 : IsVal a₂) :
    ExprAssoc M W [] R (.pair (.mutVal L a₁) (.mutVal L a₂))
      (.pair (.mutValH (ps.map (BorPath.step · .fst)) L b₁)
             (.mutValH (ps.map (BorPath.step · .snd)) L b₂))
      (.pair (.mutL L T₁) (.mutL L T₂)) := by
  obtain ⟨ps', wm', wh', Sv, P, hm1, hh1, hb, hw⟩ := canon_mut h1 (.mutVal L (.pair ha1 ha2))
  injection hm1 with _ hwm'; injection hh1 with hps' _ hwh'; subst hwm' hps' hwh'
  obtain ⟨Sv1, Sv2, P1, P2, hdv, hdp, hSv, hP, hb1, hb2⟩ := hb.splitMut_step
  have hdm : Res.Disj (Res.singleMut Sv1 P1) (Res.singleMut Sv2 P2) := {
    owned := LocDisj.empty_left _, directMutL := LocDisj.empty_left _, directMutR := LocDisj.empty_left _
    directShareL := LocDisj.empty_left _, directShareR := LocDisj.empty_left _
    mutMut := hdv, mutShareL := LocDisj.empty_right _, mutShareR := LocDisj.empty_right _
    paths := hdp, histMutL := PathDisj.empty_left _, histMutR := PathDisj.empty_left _
    histHist := PathDisj.empty_left _, live := fun _ ⟨h, _⟩ => h, future := fun _ ⟨h, _⟩ => h
    lends := fun _ ⟨h, _⟩ => h, liveEndL := fun _ ⟨h, _⟩ => h, liveEndR := fun _ ⟨h, _⟩ => h
  }
  have hwu : Res.Weak (Res.union (Res.singleMut Sv1 P1) (Res.singleMut Sv2 P2)) (Res.singleMut Sv P) :=
    ⟨fun _ => by simp [Res.union, Res.singleMut, Res.empty, LocUnion, LocEmpty],
     fun _ h => h.elim id id, hSv, fun _ h => h.elim id id, hP, fun _ h => h.elim id id,
     fun _ h => h.elim id id, fun _ h => h.elim id id, fun _ h => h.elim id id, fun _ h => h.elim id id⟩
  exact .weak (hwu.trans hw) (.pair .nil hdm (.mutVal .nil hb1) (.mutVal .nil hb2))

private theorem step_splitShareVal {M W R L a₁ a₂ b₁ b₂ T₁ T₂}
    (h1 : ExprAssoc M W [] R (.shareVal L (.pair a₁ a₂)) (.shareValH L (.pair b₁ b₂)) (.shareL L (.pair T₁ T₂)))
    (ha1 : IsVal a₁) (ha2 : IsVal a₂) :
    ExprAssoc M W [] R (.pair (.shareVal L a₁) (.shareVal L a₂))
      (.pair (.shareValH L b₁) (.shareValH L b₂)) (.pair (.shareL L T₁) (.shareL L T₂)) := by
  obtain ⟨wm', wh', Sv, hm1, hh1, hs, hw⟩ := canon_share h1 (.shareVal L (.pair ha1 ha2))
  injection hm1 with _ hwm'; injection hh1 with _ hwh'; subst hwm' hwh'
  obtain ⟨Sv1, Sv2, hSv, hs1, hs2⟩ := hs.splitShare_step
  have hds : Res.Disj (Res.singleShare Sv1) (Res.singleShare Sv2) := {
    owned := LocDisj.empty_left _, directMutL := LocDisj.empty_left _, directMutR := LocDisj.empty_left _
    directShareL := LocDisj.empty_left _, directShareR := LocDisj.empty_left _
    mutMut := LocDisj.empty_left _, mutShareL := LocDisj.empty_left _, mutShareR := LocDisj.empty_left _
    paths := PathDisj.empty_left _, histMutL := PathDisj.empty_left _, histMutR := PathDisj.empty_left _
    histHist := PathDisj.empty_left _, live := fun _ ⟨h, _⟩ => h, future := fun _ ⟨h, _⟩ => h
    lends := fun _ ⟨h, _⟩ => h, liveEndL := fun _ ⟨h, _⟩ => h, liveEndR := fun _ ⟨h, _⟩ => h
  }
  have hwu : Res.Weak (Res.union (Res.singleShare Sv1) (Res.singleShare Sv2)) (Res.singleShare Sv) :=
    ⟨fun _ => by simp [Res.union, Res.singleShare, Res.empty, LocUnion, LocEmpty],
     fun _ h => h.elim id id, fun _ h => h.elim id id, hSv, fun _ h => h.elim id id,
     fun _ h => h.elim id id, fun _ h => h.elim id id, fun _ h => h.elim id id,
     fun _ h => h.elim id id, fun _ h => h.elim id id⟩
  exact .weak (hwu.trans hw) (.pair .nil hds (.shareVal .nil hs1) (.shareVal .nil hs2))

private theorem step_execBOStart {M W R₁ R₂ α H k bom boh T}
    (hd : Res.Disj R₁ R₂)
    (h1 : ExprAssoc M W [] R₁ (.nowTok α) (.nowTokH α H k) (.nowL α))
    (h2 : ExprAssoc M W [] R₂ bom boh (.bo [α] T)) :
    ExprAssoc M W [] (Res.union R₁ R₂) (.execCont α (.exeBO bom)) (.execContH α k (.exeBOH H boh))
      (.pair (.nowL α) T) := by
  obtain ⟨H', Htot, k', _, hne, hl, heqH, hw1⟩ := canon_now h1 (.nowTok α)
  injection hne with _ hH' hk'; subst hH' hk'
  have hnl : ¬R₂.liveLifs α := fun h => hd.live α ⟨hw1.live α rfl, h⟩
  have hbo : BOAssoc M W [α] R₂ H [] (.exeBO bom) (.exeBOH (H ++ []) boh) T :=
    .exe (HistIn.nil _) (fun _ _ h => by cases h) h2
  rw [List.append_nil] at hbo
  have ho1 : ∀ loc, ¬R₁.ownedLocs loc := fun loc h => (hw1.owned loc).mpr h
  refine .weak (R := Res.addLive α R₂) ⟨fun loc => ⟨Or.inr, fun h => h.elim (fun a => False.elim (ho1 loc a)) id⟩,
    fun _ => Or.inr, fun _ => Or.inr, fun _ => Or.inr, fun _ => Or.inr, fun _ => Or.inr,
    fun β h => h.elim (fun heq => Or.inl (hw1.live β heq)) Or.inr,
    fun _ => Or.inr, fun _ => Or.inr, fun _ => Or.inr⟩
    (.execCont .nil hl (by simpa using heqH) hnl hbo)

private theorem step_execContDone {M W R₀ α Htot Hpre Hacc k vm vh T}
    (hwf : World.WellFormed M W) (hl : W.lifs α = .live Htot k)
    (heqH : HistEquiv Htot (Hpre ++ Hacc)) (hnl : ¬R₀.liveLifs α)
    (hv : ExprAssoc M W [] R₀ vm vh T) :
    ExprAssoc M W [] (Res.addLive α R₀) (.pair (.nowTok α) vm)
      (.pair (.nowTokH α (Hpre ++ Hacc) k) vh) (.pair (.nowL α) T) := by
  have hvc := hv.clip hwf
  have hd : Res.Disj (Res.singleNow α) (R₀.clip M W) := {
    owned := LocDisj.empty_left _, directMutL := LocDisj.empty_left _, directMutR := LocDisj.empty_right _
    directShareL := LocDisj.empty_left _, directShareR := LocDisj.empty_right _
    mutMut := LocDisj.empty_left _, mutShareL := LocDisj.empty_left _, mutShareR := LocDisj.empty_right _
    paths := PathDisj.empty_left _, histMutL := PathDisj.empty_left _, histMutR := PathDisj.empty_right _
    histHist := PathDisj.empty_left _, live := fun β ⟨heq, h⟩ => hnl (heq ▸ h.1)
    future := fun _ ⟨h, _⟩ => h, lends := fun _ ⟨h, _⟩ => h
    liveEndL := fun β ⟨heq, h⟩ => by subst heq; obtain ⟨Hd, hd'⟩ := h.2; rw [hl] at hd'; cases hd'
    liveEndR := fun _ ⟨_, h⟩ => h
  }
  refine .weak (R := Res.union (Res.singleNow α) (R₀.clip M W))
    ⟨fun loc => by simp [Res.union, Res.singleNow, Res.empty, LocUnion, LocEmpty, Res.clip, Res.addLive],
     fun _ h => h.elim False.elim (fun x => x.1), fun _ h => h.elim False.elim (fun x => x.1),
     fun _ h => h.elim False.elim (fun x => x.1), fun _ h => h.elim False.elim (fun x => x.1),
     fun _ h => h.elim False.elim (fun x => x.1), fun _ h => h.elim Or.inl (fun x => Or.inr x.1),
     fun _ h => h.elim False.elim (fun x => x.1), fun _ h => h.elim False.elim (fun x => x.1),
     fun _ h => h.elim False.elim (fun x => x.1)⟩
    (.pair .nil hd (.nowVal .nil hl heqH) hvc)

private theorem step_sexecContDone {M W L R₀ R_out β kβ Hβtot Hpre Hmid Hin Hcur vm vh T}
    (hwf : World.WellFormed M W) (hl : W.lifs β = .live Hβtot kβ)
    (heq : HistEquiv Hβtot (Hin ++ Hcur)) (hnl : ¬R₀.liveLifs β)
    (hw : Res.Weak (Res.addLive β R₀) R_out)
    (hinM : HistIn Hmid R_out.histPaths) (hokM : HistOk W L R_out Hmid)
    (hvm : IsVal vm) (hvh : IsVal vh) (hinC : HistIn Hcur R₀.histPaths)
    (hokC : HistOk W (β :: L) R₀ Hcur) (hv : ExprAssoc M W [] R₀ vm vh T) :
    BOAssoc M W L R_out Hpre (Hmid ++ Hcur)
      (.doneVal (.pair (.nowTok β) vm))
      (.doneValH ((Hpre ++ Hmid) ++ Hcur) (.pair (.nowTokH β (Hin ++ Hcur) kβ) vh))
      (.pair (.nowL β) T) := by
  have hpair : ExprAssoc M W [] (Res.addLive β R₀) (.pair (.nowTok β) vm)
      (.pair (.nowTokH β (Hin ++ Hcur) kβ) vh) (.pair (.nowL β) T) :=
    step_execContDone hwf hl heq hnl hv
  have hin' : HistIn (Hmid ++ Hcur) R_out.histPaths :=
    HistIn.append hinM (hinC.mono hw.hists)
  have hok' : HistOk W L R_out (Hmid ++ Hcur) := by
    intro p cv hm; rcases List.mem_append.mp hm with h1 | h2
    · exact hokM p cv h1
    · obtain ⟨hbn, hp⟩ := hokC p cv h2
      refine ⟨hbn, fun δ e hbor hr q hq hni => ?_⟩
      rcases hp δ e hbor hr q hq hni with hL | hR
      · rcases List.mem_cons.mp hL with heq' | hL'
        · exact Or.inr (hw.live _ (Or.inl heq'))
        · exact Or.inl hL'
      · exact Or.inr (hw.live _ (Or.inr hR))
  rw [List.append_assoc]
  exact .done (.pair (.nowTok β) hvm) (.pair (.nowTokH β _ kβ) hvh) hin' hok' (.weak hw hpair)

private theorem step_exeUpdateRef {M W L R Hpre Hacc L0 ps ℓ U vmNew vhNew cvNew wh0 vmOld R₁ R₂ Sv P}
    (hwf : World.WellFormed M W) (hall : W.allLive L)
    (hin : HistIn Hacc R.histPaths) (hok : HistOk W L R Hacc)
    (hd : Res.Disj R₁ R₂) (hw : Res.Weak (Res.union R₁ R₂) R)
    (hsub : LifSubset L0 L)
    (hb : BorrowAssoc M W none [] LocEmpty Sv P (.mutVal L0 (.refLoc ℓ)) (.mutValH ps L0 (.refVal wh0)) (.mutL L0 (.ref U)))
    (hw1 : Res.Weak (Res.singleMut Sv P) R₁)
    (hvmNew : IsVal vmNew) (he2 : ExprAssoc M W [] R₂ vmNew vhNew U)
    (hm : M ℓ = some vmOld) (hcv : vhNew.toCellVal? = some cvNew) :
    ∃ W' R',
      W' = W.appendLifs L (ps.map (fun p => (p, cvNew))) ∧
      BOAssoc (M.update ℓ vmNew) W' L R' Hpre (Hacc ++ ps.map (fun p => (p, cvNew)))
        (.doneVal (.pair (.mutVal L0 (.refLoc ℓ)) vmOld))
        (.doneValH ((Hpre ++ Hacc) ++ ps.map (fun p => (p, cvNew)))
          (.pair (.mutValH ps L0 (.refVal vhNew)) wh0))
        (.pair (.mutL L0 (.ref U)) U) ∧
      StepEffect M W L R (M.update ℓ vmNew) W' R' (ps.map (fun p => (p, cvNew))) := by
  have hall0 : W.allLive L0 := fun α hα => hall α (hsub α hα)
  obtain ⟨_, _, _, hmEq, hhEq, _, hlive | hdead⟩ := hb.inv_mutL
  · injection hmEq with _ hwm; injection hhEq with hps _ hwh; subst hwm; subst hps; subst hwh
    rcases hlive with ⟨hl0, hst0, _, hpc0, _, SoIn, PIn, hpd0, hbin, hPeq⟩
    obtain ⟨ℓ', wh', hre1, hre2, hSvEq, hPInEmpty, hcRef, hcovRef⟩ := hbin.inv_ref
    injection hre1 with hℓeq; injection hre2 with hwheq; subst ℓ'; subst wh'
    cases hcRef with | @ref S_old _ v0 _ _ hm0 hnotOldℓ hOld =>
    rw [hm0] at hm; injection hm with hveq; subst v0
    have hvhNewEq : vhNew = cvNew.toExpr := Expr.toCellVal?_eq_some hcv
    obtain ⟨hNew0, hcovNew, hdirNew⟩ := val_cellAssoc hOld.cellTy he2 hvmNew
    have hNew : CellAssoc M R₂.ownedLocs vmNew cvNew.toExpr U := hvhNewEq ▸ hNew0
    have hnotNewℓ : ¬R₂.ownedLocs ℓ := fun h =>
      hd.directMutR ℓ ⟨hdirNew ℓ h, hw1.mutL ℓ ((hSvEq ℓ).mpr (Or.inl rfl))⟩
    have hdisjNewOld : LocDisj R₂.ownedLocs S_old := fun k ⟨h2, ho⟩ =>
      hd.directMutR k ⟨hdirNew k h2, hw1.mutL k ((hSvEq k).mpr (Or.inr ho))⟩
    let Δ := ps.map (fun p => (p, cvNew))
    let M' := M.update ℓ vmNew
    let W' := W.appendLifs L Δ
    have hNew' : CellAssoc M' R₂.ownedLocs vmNew vhNew U := hNew0.frame_update hnotNewℓ vmNew
    have hOld' : CellAssoc M' S_old vmOld wh0 U := hOld.frame_update hnotOldℓ vmNew
    have hW'live : ∀ β, W'.isLive β ↔ W.isLive β := fun _ => World.appendLifs_isLive_iff
    -- 1. Build updated `Mut` BorrowAssoc in (M', W')
    have hst' : MutStackValid M' W' ps L0 (.refLoc ℓ) := by
      refine ⟨hst0.1, hst0.2.1, fun i hi1 hi2 => ?_⟩
      obtain ⟨hrot, entry, hbor, hlif, hnr, hpath⟩ := hst0.2.2 i hi1 hi2
      have hna := ((hwf.1 (ps[i]'hi1).root entry hbor).2.2.2.2 hnr).2.1
      have hpath' : PathAtWL M' W L0 (.base (ps[i]'hi1).root) entry.origMut (ps[i]'hi1) (.refLoc ℓ) :=
        hpath.update_of_not_strict_prefix fun p' s hp' hpre => by
          have heq := hna _ _ _ _ hp' hpath.toPathAtW
          subst heq; exact BorPath.Prefix.not_step_left hpre
      exact ⟨hrot, entry, hbor, hlif, hnr, hpath'.world_pres (fun β => (hW'live β).mpr)⟩
    have hcovRef' : LenderCoveredK M' W' none (ps.map BorPath.root ++ []) (LocUnion (LocSingle ℓ) R₂.ownedLocs) := by
      intro δ e hbor hnr _ k hk hreach'
      have hreachW := hreach'.mono_world (fun β => (hW'live β).mp)
      rcases hreachW.update_cases with hM | ⟨hℓ, _⟩
      · rcases hk with rfl | h2
        · exact hcovRef δ e hbor hnr trivial k (Or.inl rfl) hM
        · cases hcovNew δ e hbor hnr k h2 hM
      · exact hcovRef δ e hbor hnr trivial ℓ (Or.inl rfl) hℓ
    have hpc' : PathCoveredK W' none (ps.map BorPath.root ++ []) ps := fun δ e hb hr _ p hp q hq hni =>
      hpc0 δ e hb hr trivial p hp q (hq.mono_world (fun β => (hW'live β).mp)) hni
    have hbMut' : BorrowAssoc M' W' none [] LocEmpty (LocUnion (LocSingle ℓ) R₂.ownedLocs)
        (fun q => (∃ p ∈ ps, BorPath.Prefix p q) ∨ PathEmpty q)
        (.mutVal L0 (.refLoc ℓ)) (.mutValH ps L0 (.refVal vhNew)) (.mutL L0 (.ref U)) :=
      .mutLive (fun β hβ => (hW'live β).mpr (hl0 β hβ)) hst' (fun _ _ h => by cases h)
        (PathDisj.empty_right _) hpc' (fun _ h => by cases h)
        (.ref (.ref (by simp [M', Heap.update]) hnotNewℓ hNew') hcovRef')
    -- 2. Build `LenderCovered M' W' [] S_old` using `PathAtW.update_split_avoid` + `NoAlias`
    have hcovOld' : LenderCovered M' W' [] S_old := by
      intro δ e hbor hnr k hk hreach'
      have hreachW := hreach'.mono_world (fun β => (hW'live β).mp)
      obtain ⟨q, hq⟩ := hreachW.exists_pathAtW (.base δ)
      rcases hq.update_split_avoid with ⟨hqM, hav⟩ | ⟨_, _, hnewP⟩
      · have hmem := hcovRef δ e hbor hnr trivial k (Or.inr hk) hqM.reachLocW
        simp only [List.append_nil, List.mem_map] at hmem
        rcases hmem with ⟨p, hp, hrot⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        have hi2 : i < L0.length := hst0.1 ▸ hi
        obtain ⟨_, e0, hbor0, _, _, hpath0⟩ := hst0.2.2 i hi hi2
        have hborW : W.bors δ = some e := hbor
        rw [hrot, hborW] at hbor0; injection hbor0 with hbor0; subst hbor0
        have hpℓ : PathAtW M W (.base δ) e.origMut (ps[i]'hi) (.refLoc ℓ) := by
          have := hpath0.toPathAtW; rw [hrot] at this; exact this
        obtain ⟨q', hq'⟩ := ((hOld.reachLocW_iff W k).mp hk).exists_pathAtW (.step (ps[i]'hi) .deref)
        have hqOld : PathAtW M W (.base δ) e.origMut q' (.refLoc k) := hpℓ.trans (.deref hm0 hq')
        have hna := ((hwf.1 δ e hbor).2.2.2.2 hnr).2.1
        have hqq : q = q' := hna _ _ _ _ hqM hqOld
        exact False.elim (hav (ps[i]'hi) hpℓ (hqq ▸ hq'.prefix))
      · exact False.elim (hdisjNewOld k ⟨(hNew'.reachLocW_iff W k).mpr hnewP.reachLocW, hk⟩)
    -- 3. Combine into `ExprAssoc` for the pair and `BOAssoc.done`
    let P_ps : PathSet := fun q => ∃ p ∈ ps, BorPath.Prefix p q
    have hbMutEq : BorrowAssoc M W none [] LocEmpty (LocUnion (LocSingle ℓ) S_old) P_ps
        (.mutVal L0 (.refLoc ℓ)) (.mutValH ps L0 (.refVal wh0)) (.mutL L0 (.ref U)) :=
      hb.eq_sets (fun _ => Iff.rfl) (fun k => hSvEq k)
        (fun q => by rw [hPeq q]; simp [P_ps, hPInEmpty q])
    have hbMut'' : BorrowAssoc M' W' none [] LocEmpty (LocUnion (LocSingle ℓ) R₂.ownedLocs) P_ps
        (.mutVal L0 (.refLoc ℓ)) (.mutValH ps L0 (.refVal vhNew)) (.mutL L0 (.ref U)) :=
      hbMut'.eq_sets (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => by simp [P_ps, PathEmpty])
    have hdPair : Res.Disj (Res.singleMut (LocUnion (LocSingle ℓ) R₂.ownedLocs) P_ps) (Res.singleRef S_old) := {
      owned := LocDisj.empty_left _, directMutL := LocDisj.empty_left _
      directMutR := fun k ⟨ho, hm'⟩ => hm'.elim (fun heq => hnotOldℓ (heq ▸ ho)) (fun h2 => hdisjNewOld k ⟨h2, ho⟩)
      directShareL := LocDisj.empty_left _, directShareR := LocDisj.empty_right _
      mutMut := LocDisj.empty_right _, mutShareL := LocDisj.empty_right _, mutShareR := LocDisj.empty_left _
      paths := PathDisj.empty_right _, histMutL := PathDisj.empty_left _, histMutR := PathDisj.empty_left _
      histHist := PathDisj.empty_left _, live := fun _ ⟨h, _⟩ => h, future := fun _ ⟨h, _⟩ => h
      lends := fun _ ⟨h, _⟩ => h, liveEndL := fun _ ⟨h, _⟩ => h, liveEndR := fun _ ⟨h, _⟩ => h
    }
    let R_base := Res.union (Res.singleMut (LocUnion (LocSingle ℓ) R₂.ownedLocs) P_ps) (Res.singleRef S_old)
    let R' : Res := { R_base with
      histPaths := PathUnion R.histPaths P_ps
      liveLifs := R.liveLifs }
    have hweakR' : Res.Weak R_base R' :=
      ⟨fun _ => Iff.rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
       fun _ h => by simp [R_base, Res.union, Res.singleMut, Res.singleRef, Res.empty, PathUnion, PathEmpty] at h,
       fun _ h => by simp [R_base, Res.union, Res.singleMut, Res.singleRef, Res.empty] at h,
       fun _ h => h, fun _ h => h, fun _ h => h⟩
    have hin' : HistIn (Hacc ++ Δ) R'.histPaths := by
      refine HistIn.append (hin.mono (fun _ => Or.inl)) ?_
      intro e hm; rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
      exact Or.inr ⟨p, hp, .refl p⟩
    have hok' : HistOk W' L R' (Hacc ++ Δ) := by
      intro p cv hm; rcases List.mem_append.mp hm with h1 | h2
      · obtain ⟨hbn, hp⟩ := hok p cv h1
        exact ⟨hbn, fun δ e hb hr q hq hni => hp δ e hb hr q (hq.mono_world (fun β => (hW'live β).mp)) hni⟩
      · rcases List.mem_map.mp h2 with ⟨p', hp', heq⟩; injection heq with hp'eq hcvEq; subst hp'eq hcvEq
        refine ⟨hbMutEq.paths_in_bors p' ⟨p', hp', .refl p'⟩, fun δ e hbor hr q hq hni => ?_⟩
        have hmem := hpc0 δ e hbor hr trivial p' hp' q (hq.mono_world (fun β => (hW'live β).mp)) hni
        simp only [List.append_nil, List.mem_map] at hmem
        rcases hmem with ⟨p0, hp0, hrot⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp0
        have hi2 : i < L0.length := hst0.1 ▸ hi
        obtain ⟨hrotL, _, _, _, _, _⟩ := hst0.2.2 i hi hi2
        exact Or.inl (hsub _ (hrot ▸ hrotL ▸ List.getElem_mem hi2))
    have hpair : ExprAssoc M' W' [] R'
        (.pair (.mutVal L0 (.refLoc ℓ)) vmOld) (.pair (.mutValH ps L0 (.refVal vhNew)) wh0)
        (.pair (.mutL L0 (.ref U)) U) :=
      .weak hweakR' (.pair .nil hdPair (.mutVal .nil hbMut'') (hOld'.toExprAssoc hcovOld'))
    have hR1empty : ∀ k, ¬R₁.ownedLocs k := fun k hk => (hw1.owned k).mpr hk
    have hRown : ∀ k, R.ownedLocs k ↔ R₂.ownedLocs k := fun k => by
      rw [← hw.owned k]; simp only [Res.union, LocUnion]
      exact ⟨fun h => h.elim (fun a => False.elim (hR1empty k a)) id, Or.inr⟩
    have hSnewOwn : LocSub R₂.ownedLocs R.ownedLocs := fun k hk => (hRown k).mpr hk
    have hSnewDir : LocSub R₂.ownedLocs R.directLocs := fun k hk => hw.direct k (Or.inr (hdirNew k hk))
    have hMutL : LocSub (LocUnion (LocSingle ℓ) S_old) R.mutLocs := fun k hk =>
      hw.mutL k (Or.inl (hw1.mutL k ((hSvEq k).mpr hk)))
    have hMutP : PathSub P_ps R.mutPaths := fun q hq =>
      hw.paths q (Or.inl (hw1.paths q ((hPeq q).mpr (Or.inl hq))))
    refine ⟨W', R', rfl, ?_, ?_⟩
    · rw [List.append_assoc]
      exact .done (.pair (.mutVal L0 (.refLoc ℓ)) hOld.isVal_mut)
        (.pair (.mutValH ps L0 (.refVal (hvhNewEq ▸ cvNew.toExpr_isVal))) hOld.isVal_hist)
        hin' hok' hpair
    · refine .update L L0 ps ℓ U S_old R₂.ownedLocs vmOld wh0 vmNew cvNew wh0
        hall hsub (Or.inl ⟨fun _ h => h, rfl⟩) (fun β hβ => Or.inl hβ)
        hm0 hOld hNew hcovNew hnotNewℓ hSnewOwn hSnewDir hbMutEq hMutL hMutP ?_
        (fun k hk => by
          simp only [R', R_base, Res.union, Res.singleMut, Res.singleRef, Res.empty, LocUnion, LocEmpty] at hk
          exact Or.inr (hk.elim False.elim id))
        (fun k hk => by
          simp only [R', R_base, Res.union, Res.singleMut, Res.singleRef, Res.empty, LocUnion, LocEmpty] at hk
          rcases hk with (rfl | h2) | hf
          · exact Or.inl (hMutL k (Or.inl rfl))
          · exact Or.inr h2
          · exact False.elim hf)
        (fun _ h => by simp [R', R_base, Res.union, Res.singleMut, Res.singleRef, Res.empty, LocUnion, LocEmpty] at h)
        (fun q hq => by
          simp only [R', R_base, Res.union, Res.singleMut, Res.singleRef, Res.empty, PathUnion, PathEmpty] at hq
          exact hMutP q (hq.elim id False.elim))
        (fun q hq => hq.imp_right (hMutP q))
        (fun _ h => h)
        (fun _ h => by simp [R', R_base, Res.union, Res.singleMut, Res.singleRef, Res.empty] at h)
        (fun _ h => by simp [R', R_base, Res.union, Res.singleMut, Res.singleRef, Res.empty] at h)
        (fun _ h => by simp [R', R_base, Res.union, Res.singleMut, Res.singleRef, Res.empty] at h)
      refine Or.inl ⟨fun h => hnotNewℓ ((hRown ℓ).mp h),
        fun k ⟨hk, ho⟩ => hdisjNewOld k ⟨(hRown k).mp hk, ho⟩, fun k => ?_⟩
      simp only [R', R_base, Res.union, Res.singleMut, Res.singleRef, Res.empty, LocUnion, LocEmpty, hRown k]
      exact ⟨fun h => Or.inr (h.elim False.elim id),
             fun h => h.elim (fun ⟨a, b⟩ => False.elim (b a)) Or.inr⟩
  · exact False.elim (World.not_live_and_dead hall0 hdead.1)

/-! #### Part 8.3e: BO Step Helpers, Mutual Forward & Backward Simulation, Theorem 5.5, and Corollaries 5.6 & 5.8 -/

private theorem step_exeDerefMut {M W L R Hpre Hacc L0 ps ℓ vm wh U Sv P}
    (hall : W.allLive L) (hin : HistIn Hacc R.histPaths) (hok : HistOk W L R Hacc)
    (hsub : LifSubset L0 L) (hm : M ℓ = some vm)
    (hb : BorrowAssoc M W none [] LocEmpty Sv P
      (.mutVal L0 (.refLoc ℓ)) (.mutValH ps L0 (.refVal wh)) (.mutL L0 (.ref U)))
    (hw : Res.Weak (Res.singleMut Sv P) R) :
    BOAssoc M W L R Hpre Hacc (.doneVal (.mutVal L0 vm))
      (.doneValH (Hpre ++ Hacc) (.mutValH (ps.map (BorPath.step · .deref)) L0 wh)) (.mutL L0 U) := by
  obtain ⟨Sv', P', hSv', hP', hb'⟩ := hb.derefMut_step (fun α hα => hall α (hsub α hα)) hm
  have hwm : Res.Weak (Res.singleMut Sv' P') (Res.singleMut Sv P) :=
    ⟨fun _ => Iff.rfl, fun _ h => h, hSv', fun _ h => h, hP',
     fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  exact .done hb'.isVal.1 hb'.isVal.2 hin hok (.weak (hwm.trans hw) (.mutVal .nil hb'))

private theorem step_exeDerefShare {M W L R Hpre Hacc L0 ℓ vm wh U Sv}
    (hall : W.allLive L) (hin : HistIn Hacc R.histPaths) (hok : HistOk W L R Hacc)
    (hsub : LifSubset L0 L) (hm : M ℓ = some vm)
    (hs : ShareAssoc M W Sv (.shareVal L0 (.refLoc ℓ)) (.shareValH L0 (.refVal wh)) (.shareL L0 (.ref U)))
    (hw : Res.Weak (Res.singleShare Sv) R) :
    BOAssoc M W L R Hpre Hacc (.doneVal (.shareVal L0 vm))
      (.doneValH (Hpre ++ Hacc) (.shareValH L0 wh)) (.shareL L0 U) := by
  obtain ⟨Sv', hSv', hs'⟩ := hs.derefShare_step (fun α hα => hall α (hsub α hα)) hm
  have hws : Res.Weak (Res.singleShare Sv') (Res.singleShare Sv) :=
    ⟨fun _ => Iff.rfl, fun _ h => h, fun _ h => h, hSv', fun _ h => h,
     fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  exact .done hs'.isVal.1 hs'.isVal.2 hin hok (.weak (hws.trans hw) (.shareVal .nil hs'))

private theorem step_exeReadMut {M W L R Hpre Hacc L0 ps ℓ vm wh U Sv P}
    (hall : W.allLive L) (hin : HistIn Hacc R.histPaths) (hok : HistOk W L R Hacc)
    (hbt : BaseTy U) (hsub : LifSubset L0 L) (hm : M ℓ = some vm)
    (hb : BorrowAssoc M W none [] LocEmpty Sv P
      (.mutVal L0 (.refLoc ℓ)) (.mutValH ps L0 (.refVal wh)) (.mutL L0 (.ref U)))
    (hw : Res.Weak (Res.singleMut Sv P) R) :
    vm = wh ∧
    BOAssoc M W L R Hpre Hacc (.doneVal (.pair (.mutVal L0 (.refLoc ℓ)) vm))
      (.doneValH (Hpre ++ Hacc) (.pair (.mutValH ps L0 (.refVal wh)) wh)) (.pair (.mutL L0 (.ref U)) U) := by
  have hall0 : W.allLive L0 := fun α hα => hall α (hsub α hα)
  obtain ⟨_, _, _, hmEq, hhEq, _, hlive | hdead⟩ := hb.inv_mutL
  · injection hmEq with _ hwm; injection hhEq with hps _ hwh; subst hwm; subst hps; subst hwh
    rcases hlive with ⟨_, _, _, _, _, _, _, _, hbin, _⟩
    obtain ⟨ℓ', wh', hre1, hre2, _, _, hcRef, _⟩ := hbin.inv_ref
    injection hre1 with hℓeq; injection hre2 with hwheq; subst ℓ'; subst wh'
    cases hcRef with | @ref _ _ v0 _ _ hm0 _ hIn =>
    rw [hm0] at hm; injection hm with hveq; subst v0
    have hsk : SkelAssoc vm wh U := hIn.toSkel
    have hEq : vm = wh := hsk.baseTy_eq hbt
    subst hEq
    have hwu : Res.Weak (Res.union (Res.singleMut Sv P) Res.empty) (Res.singleMut Sv P) :=
      ⟨fun _ => by simp [Res.union, Res.singleMut, Res.empty, LocUnion, LocEmpty],
       fun _ h => h.elim id False.elim, fun _ h => h.elim id False.elim,
       fun _ h => h.elim id False.elim, fun _ h => h.elim id False.elim,
       fun _ h => h.elim id False.elim, fun _ h => h.elim id False.elim,
       fun _ h => h.elim id False.elim, fun _ h => h.elim id False.elim,
       fun _ h => h.elim id False.elim⟩
    exact ⟨rfl, .done (.pair hb.isVal.1 hIn.isVal_mut) (.pair hb.isVal.2 hIn.isVal_hist) hin hok
      (.weak (hwu.trans hw) (.pair .nil (Res.Disj.empty_right _) (.mutVal .nil hb) (baseTy_val_exprAssoc hbt hsk)))⟩
  · exact False.elim (World.not_live_and_dead hall0 hdead.1)

private theorem canon_mut_nested {M W R L₁ L₂ em eh U}
    (h : ExprAssoc M W [] R em eh (.mutL L₁ (.mutL L₂ U))) (hvm : IsVal em) :
    ∃ ps₁ ps₂ vm vh, em = .mutVal L₁ (.mutVal L₂ vm) ∧ eh = .mutValH ps₁ L₁ (.mutValH ps₂ L₂ vh) ∧
      IsVal vm ∧ IsVal vh := by
  obtain ⟨ps₁, wm, wh, _, _, rfl, rfl, hb, _⟩ := canon_mut h hvm
  obtain ⟨_, _, _, hmEq, hhEq, _, hlive | hdead⟩ := hb.inv_mutL
  · injection hmEq with _ hwm; injection hhEq with hps _ hwh; subst hwm; subst hps; subst hwh
    rcases hlive with ⟨_, _, _, _, _, _, _, _, hbin, _⟩
    obtain ⟨ps₂, vm, vh, rfl, rfl, _, hL2 | hD2⟩ := hbin.inv_mutL
    · rcases hL2 with ⟨_, _, _, _, _, _, _, _, hbin2, _⟩
      exact ⟨ps₁, ps₂, vm, vh, rfl, rfl, hbin2.isVal.1, hbin2.isVal.2⟩
    · rcases hD2 with ⟨_, _, hsk, _, _⟩
      exact ⟨ps₁, ps₂, vm, vh, rfl, rfl, hsk.isVal.1, hsk.isVal.2⟩
  · injection hmEq with _ hwm; injection hhEq with hps _ hwh; subst hwm; subst hps; subst hwh
    rcases hdead with ⟨_, _, hsk, _, _⟩
    cases hsk with | mutL hsk2 =>
    exact ⟨ps₁, _, _, _, rfl, rfl, hsk2.isVal.1, hsk2.isVal.2⟩

private theorem canon_mut_pair {M W R L em eh T₁ T₂}
    (h : ExprAssoc M W [] R em eh (.mutL L (.pair T₁ T₂))) (hvm : IsVal em) :
    ∃ ps a₁ a₂ b₁ b₂, em = .mutVal L (.pair a₁ a₂) ∧ eh = .mutValH ps L (.pair b₁ b₂) ∧
      IsVal a₁ ∧ IsVal a₂ ∧ IsVal b₁ ∧ IsVal b₂ := by
  obtain ⟨ps, wm, wh, _, _, rfl, rfl, hb, _⟩ := canon_mut h hvm
  obtain ⟨_, _, _, hmEq, hhEq, _, hlive | hdead⟩ := hb.inv_mutL
  · injection hmEq with _ hwm; injection hhEq with hps _ hwh; subst hwm; subst hps; subst hwh
    rcases hlive with ⟨_, _, _, _, _, _, _, _, hbin, _⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, _, _, _, _, _, _, h1, h2⟩ := hbin.inv_pair
    exact ⟨ps, _, _, _, _, rfl, rfl, h1.isVal.1, h2.isVal.1, h1.isVal.2, h2.isVal.2⟩
  · injection hmEq with _ hwm; injection hhEq with hps _ hwh; subst hwm; subst hps; subst hwh
    rcases hdead with ⟨_, _, hsk, _, _⟩
    cases hsk with | pair h1 h2 =>
    exact ⟨ps, _, _, _, _, rfl, rfl, h1.isVal.1, h2.isVal.1, h1.isVal.2, h2.isVal.2⟩

private theorem canon_share_pair {M W R L em eh T₁ T₂}
    (h : ExprAssoc M W [] R em eh (.shareL L (.pair T₁ T₂))) (hvm : IsVal em) :
    ∃ a₁ a₂ b₁ b₂, em = .shareVal L (.pair a₁ a₂) ∧ eh = .shareValH L (.pair b₁ b₂) ∧
      IsVal a₁ ∧ IsVal a₂ ∧ IsVal b₁ ∧ IsVal b₂ := by
  obtain ⟨wm, wh, _, rfl, rfl, hs, _⟩ := canon_share h hvm
  cases hs with
  | shareLive _ _ hr =>
    cases hr with | pair h1 h2 =>
    exact ⟨_, _, _, _, rfl, rfl, h1.isVal.1, h2.isVal.1, h1.isVal.2, h2.isVal.2⟩
  | shareDead _ hsk =>
    cases hsk with | pair h1 h2 =>
    exact ⟨_, _, _, _, rfl, rfl, h1.isVal.1, h2.isVal.1, h1.isVal.2, h2.isVal.2⟩

private theorem canon_mut_ref_live {M W Sv P ps L0 wm wh U}
    (hall : W.allLive L0)
    (hb : BorrowAssoc M W none [] LocEmpty Sv P (.mutVal L0 wm) (.mutValH ps L0 wh) (.mutL L0 (.ref U))) :
    ∃ ℓ vm wh0, wm = .refLoc ℓ ∧ wh = .refVal wh0 ∧ M ℓ = some vm ∧
      IsVal vm ∧ IsVal wh0 ∧ CellTy U := by
  obtain ⟨_, _, _, hmEq, hhEq, _, hlive | hdead⟩ := hb.inv_mutL
  · injection hmEq with _ hwm; injection hhEq with hps _ hwh; subst hwm; subst hps; subst hwh
    rcases hlive with ⟨_, _, _, _, _, _, _, _, hbin, _⟩
    obtain ⟨ℓ, wh0, rfl, rfl, _, _, hc, _⟩ := hbin.inv_ref
    cases hc with | ref hm _ hin =>
    exact ⟨ℓ, _, wh0, rfl, rfl, hm, hin.isVal_mut, hin.isVal_hist, hin.cellTy⟩
  · exact False.elim (World.not_live_and_dead hall hdead.1)

private theorem canon_share_ref_live {M W Sv L0 wm wh U}
    (hall : W.allLive L0)
    (hs : ShareAssoc M W Sv (.shareVal L0 wm) (.shareValH L0 wh) (.shareL L0 (.ref U))) :
    ∃ ℓ vm wh0, wm = .refLoc ℓ ∧ wh = .refVal wh0 ∧ M ℓ = some vm ∧
      IsVal vm ∧ IsVal wh0 := by
  cases hs with
  | shareDead hd _ => exact False.elim (World.not_live_and_dead hall hd)
  | shareLive _ _ hr =>
    cases hr with | ref hc _ =>
    cases hc with | ref hm _ hin =>
    exact ⟨_, _, _, rfl, rfl, hm, hin.isVal_mut, hin.isVal_hist⟩

private theorem weak_add_hist_live (R R' : Res) :
    Res.Weak R' { R' with histPaths := PathUnion R.histPaths R'.histPaths
                          liveLifs := fun α => R.liveLifs α ∨ R'.liveLifs α } where
  owned := fun _ => Iff.rfl
  direct := fun _ h => h
  mutL := fun _ h => h
  shareL := fun _ h => h
  paths := fun _ h => h
  hists := fun _ => Or.inr
  live := fun _ => Or.inr
  future := fun _ h => h
  lends := fun _ h => h
  ends := fun _ h => h

private theorem step_bindContDone_helper {M W L R₁ R₂ R_out Hpre Hmid Hcur vm bm₂ eh₁ bh₂ T₁ T₂}
    (hd : Res.Disj R₁ R₂) (hw : Res.Weak (Res.union R₁ R₂) R_out)
    (hinM : HistIn Hmid R_out.histPaths) (hokM : HistOk W L R_out Hmid)
    (h1 : BOAssoc M W L R₁ (Hpre ++ Hmid) Hcur (.doneVal vm) eh₁ T₁)
    (h2 : ExprAssoc M W [some T₁] R₂ bm₂ bh₂ (.bo L T₂)) :
    ∃ vh, eh₁ = .doneValH ((Hpre ++ Hmid) ++ Hcur) vh ∧ IsVal vh ∧
      BOAssoc M W L R_out Hpre (Hmid ++ Hcur)
        (.exeBO (subst 0 vm bm₂)) (.exeBOH (((Hpre ++ Hmid) ++ Hcur)) (subst 0 vh bh₂)) T₂ := by
  obtain ⟨vh, heh1, hvm, hvh, hinC, hokC, hv⟩ := h1.inv_done
  have hsub := subst_some_preserves_assoc (k := 0) (Γ := []) (by simp) hv hvm hvh hd h2
  have hin' : HistIn (Hmid ++ Hcur) R_out.histPaths :=
    HistIn.append hinM (hinC.mono fun q hq => hw.hists q (Or.inl hq))
  have hok' : HistOk W L R_out (Hmid ++ Hcur) := by
    intro p cv hm; rcases List.mem_append.mp hm with h | h
    · exact hokM p cv h
    · obtain ⟨hbn, hp⟩ := hokC p cv h
      exact ⟨hbn, fun δ e hbor hr q hq hni =>
        (hp δ e hbor hr q hq hni).imp_right fun hR => hw.live _ (Or.inl hR)⟩
  refine ⟨vh, heh1, hvh, ?_⟩
  rw [List.append_assoc]
  exact .exe hin' hok' (.weak hw hsub)

private theorem step_parBOContDone_helper {M W L R₁ R₂ R_out Hpre Hmid H₁ H₂ v1m v2m eh₁ eh₂ T₁ T₂}
    (hd : Res.Disj R₁ R₂) (hw : Res.Weak (Res.union R₁ R₂) R_out)
    (hinM : HistIn Hmid R_out.histPaths) (hokM : HistOk W L R_out Hmid)
    (h1 : BOAssoc M W L R₁ [] H₁ (.doneVal v1m) eh₁ T₁)
    (h2 : BOAssoc M W L R₂ [] H₂ (.doneVal v2m) eh₂ T₂) :
    ∃ v1h v2h, eh₁ = .doneValH H₁ v1h ∧ eh₂ = .doneValH H₂ v2h ∧ IsVal v1h ∧ IsVal v2h ∧
      BOAssoc M W L R_out Hpre (Hmid ++ (H₁ ++ H₂))
        (.doneVal (.pair v1m v2m)) (.doneValH (((Hpre ++ Hmid) ++ H₁) ++ H₂) (.pair v1h v2h))
        (.pair T₁ T₂) := by
  obtain ⟨v1h, heh1, hvm1, hvh1, hin1, hok1, hv1⟩ := h1.inv_done
  obtain ⟨v2h, heh2, hvm2, hvh2, hin2, hok2, hv2⟩ := h2.inv_done
  have hin' : HistIn (Hmid ++ (H₁ ++ H₂)) R_out.histPaths :=
    HistIn.append hinM (HistIn.append (hin1.mono fun q hq => hw.hists q (Or.inl hq))
      (hin2.mono fun q hq => hw.hists q (Or.inr hq)))
  have hok' : HistOk W L R_out (Hmid ++ (H₁ ++ H₂)) := by
    intro p cv hm; rcases List.mem_append.mp hm with h | h12
    · exact hokM p cv h
    · rcases List.mem_append.mp h12 with h1' | h2'
      · obtain ⟨hbn, hp⟩ := hok1 p cv h1'
        exact ⟨hbn, fun δ e hbor hr q hq hni =>
          (hp δ e hbor hr q hq hni).imp_right fun hR => hw.live _ (Or.inl hR)⟩
      · obtain ⟨hbn, hp⟩ := hok2 p cv h2'
        exact ⟨hbn, fun δ e hbor hr q hq hni =>
          (hp δ e hbor hr q hq hni).imp_right fun hR => hw.live _ (Or.inr hR)⟩
  refine ⟨v1h, v2h, by simpa using heh1, by simpa using heh2, hvh1, hvh2, ?_⟩
  have hbo : BOAssoc M W L R_out Hpre (Hmid ++ (H₁ ++ H₂))
      (.doneVal (.pair v1m v2m)) (.doneValH (Hpre ++ (Hmid ++ (H₁ ++ H₂))) (.pair v1h v2h)) (.pair T₁ T₂) :=
    .done (.pair hvm1 hvm2) (.pair hvh1 hvh2) hin' hok' (.weak hw (.pair .nil hd hv1 hv2))
  simpa only [List.append_assoc] using hbo

private theorem step_exeSexec_helper {M W L R R₁ R₂ Hpre Hacc β Hβ Hβtot kβ bm bh T}
    (hin : HistIn Hacc R.histPaths) (hok : HistOk W L R Hacc)
    (hd : Res.Disj R₁ R₂) (hw : Res.Weak (Res.union R₁ R₂) R)
    (hnw : Res.Weak (Res.singleNow β) R₁) (hl : W.lifs β = .live Hβtot kβ) (heq : HistEquiv Hβtot Hβ)
    (he2 : ExprAssoc M W [] R₂ bm bh (.bo (β :: L) T)) :
    BOAssoc M W L R Hpre Hacc (.sexecCont β (.exeBO bm))
      (.sexecContH β kβ (Hpre ++ Hacc) Hβ (.exeBOH [] bh)) (.pair (.nowL β) T) := by
  have hnl : ¬R₂.liveLifs β := fun h => hd.live β ⟨hnw.live β rfl, h⟩
  have ho1 : ∀ loc, ¬R₁.ownedLocs loc := fun loc h => (hnw.owned loc).mpr h
  have hw' : Res.Weak (Res.addLive β R₂) R :=
    ⟨fun loc => (hw.owned loc).symm.trans (by
        simp only [Res.union, Res.addLive, LocUnion]
        exact ⟨fun h => h.elim (fun a => False.elim (ho1 loc a)) id, Or.inr⟩) |>.symm,
     fun loc h => hw.direct loc (Or.inr h), fun loc h => hw.mutL loc (Or.inr h),
     fun loc h => hw.shareL loc (Or.inr h), fun q h => hw.paths q (Or.inr h),
     fun q h => hw.hists q (Or.inr h),
     fun γ h => hw.live γ (h.imp_left (hnw.live γ)),
     fun γ h => hw.future γ (Or.inr h), fun δ h => hw.lends δ (Or.inr h),
     fun γ h => hw.ends γ (Or.inr h)⟩
  have hchild : BOAssoc M W (β :: L) R₂ [] [] (.exeBO bm) (.exeBOH [] bh) T :=
    .exe (HistIn.nil _) (fun _ _ h => by cases h) he2
  have hres := BOAssoc.sexec (Hpre := Hpre) hl (by simpa using heq) hnl hw' hin hok hchild
  simpa using hres

/-! #### Mutual Forward Lockstep Simulation (`MutStep` → `HistStep`) -/

mutual

private theorem exprAssoc_sim_mut_aux {M W Γ R em eh T}
    (h : ExprAssoc M W Γ R em eh T) :
    Γ = [] → World.WellFormed M W → World.LiveHistValid W →
    ∀ M' em', MutStep ⟨M, em⟩ ⟨M', em'⟩ →
    ∃ eh' W' R',
      HistStep eh eh' ∧
      StepEffect M W [] R M' W' R' [] ∧
      ExprAssoc M' W' [] R' em' eh' T := by
  match h with
  | .weak hw h' =>
    have ih := exprAssoc_sim_mut_aux h'
    intro hΓ hwf hlhv M' em' hs
    obtain ⟨eh', W', R', hst, he, h'⟩ := ih hΓ hwf hlhv M' em' hs
    exact ⟨eh', W', R', hst, he.weak_in hw, h'⟩
  | .var hl => intro hΓ _ _ _ _ _; subst hΓ; cases hl
  | .unit _ | .nat _ _ | .bool _ _ | .refVal _ _ _ | .nowVal _ _ _
  | .endVal _ _ _ | .mutVal _ _ | .shareVal _ _ | .lendVal _ _ _ _ _ _ _ _ =>
    intro _ _ _ _ _ hs; cases hs
  | .add hsp hd h1 h2 =>
    have ih1 := exprAssoc_sim_mut_aux h1; have ih2 := exprAssoc_sim_mut_aux h2
    intro hΓ hwf hlhv M' em' hs; subst hΓ; cases hsp
    cases hs with
    | addL s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨.add eh1' _, W', Res.union R1' R2', .addL hst, he', .add .nil hd' h1' h2'⟩
    | addR hv1 s =>
      obtain ⟨eh2', W', R2', hst, he, h2'⟩ := ih2 rfl hwf hlhv M' _ s
      obtain ⟨R1', hd', h1', he'⟩ := he.frame_expr_right hwf hd (fun _ h => by cases h) h1
      exact ⟨.add _ eh2', W', Res.union R1' R2', .addR (h1.isVal_iff.mp hv1) hst, he', .add .nil hd' h1' h2'⟩
    | addVal =>
      obtain ⟨m', hm1, hh1⟩ := canon_nat h1 (.nat _)
      injection hm1 with hm1'; subst m'; subst hh1
      obtain ⟨n', hm2, hh2⟩ := canon_nat h2 (.nat _)
      injection hm2 with hm2'; subst n'; subst hh2
      exact ⟨.nat _, W, Res.union _ _, .addVal, .noop_refl .., step_addVal h1 h2⟩
  | .pair hsp hd h1 h2 =>
    have ih1 := exprAssoc_sim_mut_aux h1; have ih2 := exprAssoc_sim_mut_aux h2
    intro hΓ hwf hlhv M' em' hs; subst hΓ; cases hsp
    cases hs with
    | pairL s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨.pair eh1' _, W', Res.union R1' R2', .pairL hst, he', .pair .nil hd' h1' h2'⟩
    | pairR hv1 s =>
      obtain ⟨eh2', W', R2', hst, he, h2'⟩ := ih2 rfl hwf hlhv M' _ s
      obtain ⟨R1', hd', h1', he'⟩ := he.frame_expr_right hwf hd (fun _ h => by cases h) h1
      exact ⟨.pair _ eh2', W', Res.union R1' R2', .pairR (h1.isVal_iff.mp hv1) hst, he', .pair .nil hd' h1' h2'⟩
  | .letIn hsp hd h1 h2 =>
    have ih1 := exprAssoc_sim_mut_aux h1
    intro hΓ hwf hlhv M' em' hs; subst hΓ; cases hsp
    cases hs with
    | letInStep s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨.letIn eh1' _, W', Res.union R1' R2', .letInStep hst, he', .letIn .nil hd' h1' h2'⟩
    | letInVal hv1 =>
      have hvh1 := h1.isVal_iff.mp hv1
      exact ⟨subst 0 _ _, W, Res.union _ _, .letInVal hvh1, .noop_refl ..,
        subst_some_preserves_assoc (k := 0) (Γ := []) (by simp) h1 hv1 hvh1 hd h2⟩
  | .letPair hsp hd h1 h2 =>
    have ih1 := exprAssoc_sim_mut_aux h1
    intro hΓ hwf hlhv M' em' hs; subst hΓ; cases hsp
    cases hs with
    | letPairStep s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨.letPair eh1' _, W', Res.union R1' R2', .letPairStep hst, he', .letPair .nil hd' h1' h2'⟩
    | letPairVal hv1 hv2 =>
      obtain ⟨a1, a2, b1, b2, _, _, hpe1, hpe2, _, _, hb1, hb2, _, _, _, _⟩ := canon_pair h1 (.pair hv1 hv2)
      injection hpe1 with h1a h2a; subst h1a h2a; subst hpe2
      exact ⟨subst 0 b2 (subst 1 b1 _), W, Res.union _ _, .letPairVal hb1 hb2, .noop_refl ..,
        step_letPairVal hd h1 h2 hv1 hv2⟩
  | .par hsp hd h1 h2 =>
    have ih1 := exprAssoc_sim_mut_aux h1; have ih2 := exprAssoc_sim_mut_aux h2
    intro hΓ hwf hlhv M' em' hs; subst hΓ; cases hsp
    cases hs with
    | parL s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨.par eh1' _, W', Res.union R1' R2', .parL hst, he', .par .nil hd' h1' h2'⟩
    | parR s =>
      obtain ⟨eh2', W', R2', hst, he, h2'⟩ := ih2 rfl hwf hlhv M' _ s
      obtain ⟨R1', hd', h1', he'⟩ := he.frame_expr_right hwf hd (fun _ h => by cases h) h1
      exact ⟨.par _ eh2', W', Res.union R1' R2', .parR hst, he', .par .nil hd' h1' h2'⟩
    | parVal hv1 hv2 =>
      exact ⟨.pair _ _, W, Res.union _ _, .parVal (h1.isVal_iff.mp hv1) (h2.isVal_iff.mp hv2),
        .noop_refl .., .pair .nil hd h1 h2⟩
  | .newRef hct h1 =>
    have ih1 := exprAssoc_sim_mut_aux h1
    intro hΓ hwf hlhv M' em' hs; subst hΓ
    cases hs with
    | newRefStep s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      exact ⟨.newRef eh1', W', R1', .newRefStep hst, he, .newRef hct h1'⟩
    | newRefVal hvm hfresh =>
      obtain ⟨R', h', he⟩ := step_newRefVal hwf hct h1 hvm hfresh
      exact ⟨.refVal _, W, R', .newRefVal (h1.isVal_iff.mp hvm), he, h'⟩
  | .freeRef h1 =>
    have ih1 := exprAssoc_sim_mut_aux h1
    intro hΓ hwf hlhv M' em' hs; subst hΓ
    cases hs with
    | freeRefStep s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      exact ⟨.freeRef eh1', W', R1', .freeRefStep hst, he, .freeRef h1'⟩
    | freeRefVal hm =>
      obtain ⟨ℓ', wh', _, hre1, hre2, hc, _, _⟩ := canon_ref h1 (.refLoc _)
      injection hre1 with hℓ; subst ℓ'; subst hre2
      cases hc with | ref _ _ hin =>
      obtain ⟨R', h', he⟩ := step_freeRefVal h1 hm
      exact ⟨wh', W, R', .freeRefVal hin.isVal_hist, he, h'⟩
  | .withLifetime α hu hnf hbody =>
    intro hΓ hwf _ M' em' hs; subst hΓ
    cases hs with
    | withLifetimeStep =>
      obtain ⟨R', h', he⟩ := step_withLifetime hwf hu hnf hbody
      exact ⟨subst 0 (.nowTokH α [] 0) _, W.setLif α (.live [] 0), R', .withLifetimeStep, he, h'⟩
  | .endLifetime h1 =>
    have ih1 := exprAssoc_sim_mut_aux h1
    intro hΓ hwf hlhv M' em' hs; subst hΓ
    cases hs with
    | endLifetimeStep s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      exact ⟨.endLifetime eh1', W', R1', .endLifetimeStep hst, he, .endLifetime h1'⟩
    | endLifetimeVal =>
      obtain ⟨H, _, k, hme, hhe, _, _, _⟩ := canon_now h1 (.nowTok _)
      injection hme with hα; subst hα; subst hhe
      obtain ⟨R', h', he⟩ := step_endLifetimeVal h1
      exact ⟨.endTokH _ H, W.setLif _ (.dead H), R', .endLifetimeVal, he, h'⟩
  | .reclaim hsp hd h1 h2 =>
    have ih1 := exprAssoc_sim_mut_aux h1; have ih2 := exprAssoc_sim_mut_aux h2
    intro hΓ hwf hlhv M' em' hs; subst hΓ; cases hsp
    cases hs with
    | reclaimL s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨.reclaim eh1' _, W', Res.union R1' R2', .reclaimL hst, he', .reclaim .nil hd' h1' h2'⟩
    | reclaimR hv1 s =>
      obtain ⟨eh2', W', R2', hst, he, h2'⟩ := ih2 rfl hwf hlhv M' _ s
      obtain ⟨R1', hd', h1', he'⟩ := he.frame_expr_right hwf hd (fun _ h => by cases h) h1
      exact ⟨.reclaim _ eh2', W', Res.union R1' R2', .reclaimR (h1.isVal_iff.mp hv1) hst, he', .reclaim .nil hd' h1' h2'⟩
    | reclaimVal hom =>
      obtain ⟨δ, om', oh, _, _, _, _, hle1, hle2, _, _, _, hoh, _, _, _, _⟩ := canon_lend h1 (.lendVal _ hom)
      injection hle1 with hα1 hom'; subst hα1; subst om'; subst hle2
      obtain ⟨H, _, _, he2, _, _, _⟩ := canon_end h2 (.endTok _)
      subst he2
      obtain ⟨W', R', h', he⟩ := step_reclaimVal hwf h1 h2 hom
      exact ⟨restore H (.base δ) oh, W', R', .reclaimVal hoh, he, h'⟩
  | .borrow hsp hd hbt h1 h2 =>
    have ih1 := exprAssoc_sim_mut_aux h1; have ih2 := exprAssoc_sim_mut_aux h2
    intro hΓ hwf hlhv M' em' hs; subst hΓ; cases hsp
    cases hs with
    | borrowL s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨.borrow eh1' _, W', Res.union R1' R2', .borrowL hst, he', .borrow .nil hd' hbt h1' h2'⟩
    | borrowR hv1 s =>
      obtain ⟨eh2', W', R2', hst, he, h2'⟩ := ih2 rfl hwf hlhv M' _ s
      obtain ⟨R1', hd', h1', he'⟩ := he.frame_expr_right hwf hd (fun _ h => by cases h) h1
      exact ⟨.borrow _ eh2', W', Res.union R1' R2', .borrowR (h1.isVal_iff.mp hv1) hst, he', .borrow .nil hd' hbt h1' h2'⟩
    | borrowVal hvm =>
      obtain ⟨H, _, k, hme, hne, _, _, _⟩ := canon_now h1 (.nowTok _)
      injection hme with hα; subst hα; subst hne
      obtain ⟨W', R', h', he⟩ := step_borrowVal hwf hlhv hbt h1 h2 hvm
      exact ⟨_, W', R', .borrowVal (h2.isVal_iff.mp hvm), he, h'⟩
  | .joinMut h1 =>
    have ih1 := exprAssoc_sim_mut_aux h1
    intro hΓ hwf hlhv M' em' hs; subst hΓ
    cases hs with
    | joinMutStep s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      exact ⟨.joinMut eh1', W', R1', .joinMutStep hst, he, .joinMut h1'⟩
    | joinMutVal hvm =>
      obtain ⟨ps₁, ps₂, vm', vh, hmEq, hhEq, _, hvh⟩ := canon_mut_nested h1 (.mutVal _ (.mutVal _ hvm))
      injection hmEq with hL1 hmEq'; injection hmEq' with hL2 hvm'; subst hL1 hL2; subst vm'; subst hhEq
      exact ⟨.mutValH (ps₁ ++ ps₂) _ vh, W, _, .joinMutVal hvh, .noop_refl .., step_joinMutVal h1 hvm⟩
  | .dropMut h1 =>
    have ih1 := exprAssoc_sim_mut_aux h1
    intro hΓ hwf hlhv M' em' hs; subst hΓ
    cases hs with
    | dropMutStep s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      exact ⟨.dropMut eh1', W', R1', .dropMutStep hst, he, .dropMut h1'⟩
    | dropMutVal hvm =>
      obtain ⟨ps, wm, wh, _, _, hmEq, hhEq, hb, _⟩ := canon_mut h1 (.mutVal _ hvm)
      injection hmEq with hL hwm; subst hL; subst wm; subst hhEq
      cases hb.isVal.2 with | mutValH _ _ hwh =>
      exact ⟨.unit, W, _, .dropMutVal hwh, .noop_refl .., step_dropMutVal h1 hvm⟩
  | .share h1 =>
    have ih1 := exprAssoc_sim_mut_aux h1
    intro hΓ hwf hlhv M' em' hs; subst hΓ
    cases hs with
    | shareStep s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      exact ⟨.share eh1', W', R1', .shareStep hst, he, .share h1'⟩
    | shareValStep hvm =>
      obtain ⟨ps, wm, wh, _, _, hmEq, hhEq, hb, _⟩ := canon_mut h1 (.mutVal _ hvm)
      injection hmEq with hL hwm; subst hL; subst wm; subst hhEq
      cases hb.isVal.2 with | mutValH _ _ hwh =>
      obtain ⟨R', h', he⟩ := step_shareValStep h1 hvm
      exact ⟨.shareValH _ wh, W, R', .shareValStep hwh, he, h'⟩
  | .copyShare h1 =>
    have ih1 := exprAssoc_sim_mut_aux h1
    intro hΓ hwf hlhv M' em' hs; subst hΓ
    cases hs with
    | copyShareStep s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      exact ⟨.copyShare eh1', W', R1', .copyShareStep hst, he, .copyShare h1'⟩
    | copyShareVal hvm =>
      obtain ⟨wm, wh, _, hmEq, hhEq, hsh, _⟩ := canon_share h1 (.shareVal _ hvm)
      injection hmEq with hL hwm; subst hL; subst wm; subst hhEq
      cases hsh.isVal.2 with | shareValH _ hwh =>
      exact ⟨.pair (.shareValH _ wh) (.shareValH _ wh), W, _, .copyShareVal hwh, .noop_refl ..,
        step_copyShareVal h1 hvm⟩
  | .dropShare h1 =>
    have ih1 := exprAssoc_sim_mut_aux h1
    intro hΓ hwf hlhv M' em' hs; subst hΓ
    cases hs with
    | dropShareStep s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      exact ⟨.dropShare eh1', W', R1', .dropShareStep hst, he, .dropShare h1'⟩
    | dropShareVal hvm =>
      obtain ⟨wm, wh, _, hmEq, hhEq, hsh, _⟩ := canon_share h1 (.shareVal _ hvm)
      injection hmEq with hL hwm; subst hL; subst wm; subst hhEq
      cases hsh.isVal.2 with | shareValH _ hwh =>
      exact ⟨.unit, W, _, .dropShareVal hwh, .noop_refl .., step_dropShareVal h1 hvm⟩
  | .copyValMut hbt h1 =>
    have ih1 := exprAssoc_sim_mut_aux h1
    intro hΓ hwf hlhv M' em' hs; subst hΓ
    cases hs with
    | copyValStep s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      exact ⟨.copyVal eh1', W', R1', .copyValStep hst, he, .copyValMut hbt h1'⟩
    | copyValMut hvm =>
      obtain ⟨ps, wm, wh, _, _, hmEq, hhEq, hb, _⟩ := canon_mut h1 (.mutVal _ hvm)
      injection hmEq with hL hwm; subst hL; subst wm; subst hhEq
      cases hb.isVal.2 with | mutValH _ _ hwh =>
      obtain ⟨_, h'⟩ := step_copyValMut hbt h1 hvm
      exact ⟨wh, W, _, .copyValMut hwh, .noop_refl .., h'⟩
    | copyValShare hvm =>
      obtain ⟨_, _, _, _, _, hmEq, _, _, _⟩ := canon_mut h1 (.shareVal _ hvm)
      cases hmEq
  | .copyValShare hbt h1 =>
    have ih1 := exprAssoc_sim_mut_aux h1
    intro hΓ hwf hlhv M' em' hs; subst hΓ
    cases hs with
    | copyValStep s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      exact ⟨.copyVal eh1', W', R1', .copyValStep hst, he, .copyValShare hbt h1'⟩
    | copyValMut hvm =>
      obtain ⟨_, _, _, hmEq, _, _, _⟩ := canon_share h1 (.mutVal _ hvm)
      cases hmEq
    | copyValShare hvm =>
      obtain ⟨wm, wh, _, hmEq, hhEq, hsh, _⟩ := canon_share h1 (.shareVal _ hvm)
      injection hmEq with hL hwm; subst hL; subst wm; subst hhEq
      cases hsh.isVal.2 with | shareValH _ hwh =>
      obtain ⟨_, h'⟩ := step_copyValShare hbt h1 hvm
      exact ⟨wh, W, _, .copyValShare hwh, .noop_refl .., h'⟩
  | .splitMut h1 =>
    have ih1 := exprAssoc_sim_mut_aux h1
    intro hΓ hwf hlhv M' em' hs; subst hΓ
    cases hs with
    | splitMutStep s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      exact ⟨.splitMut eh1', W', R1', .splitMutStep hst, he, .splitMut h1'⟩
    | splitMutVal ha1 ha2 =>
      obtain ⟨ps, a1', a2', b1, b2, hmEq, hhEq, _, _, hb1, hb2⟩ := canon_mut_pair h1 (.mutVal _ (.pair ha1 ha2))
      injection hmEq with hL hpEq; injection hpEq with h1a h2a; subst hL; subst a1' a2'; subst hhEq
      exact ⟨_, W, _, .splitMutVal hb1 hb2, .noop_refl .., step_splitMutVal h1 ha1 ha2⟩
  | .splitShare h1 =>
    have ih1 := exprAssoc_sim_mut_aux h1
    intro hΓ hwf hlhv M' em' hs; subst hΓ
    cases hs with
    | splitShareStep s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      exact ⟨.splitShare eh1', W', R1', .splitShareStep hst, he, .splitShare h1'⟩
    | splitShareVal ha1 ha2 =>
      obtain ⟨a1', a2', b1, b2, hmEq, hhEq, _, _, hb1, hb2⟩ := canon_share_pair h1 (.shareVal _ (.pair ha1 ha2))
      injection hmEq with hL hpEq; injection hpEq with h1a h2a; subst hL; subst a1' a2'; subst hhEq
      exact ⟨_, W, _, .splitShareVal hb1 hb2, .noop_refl .., step_splitShareVal h1 ha1 ha2⟩
  | .execBO hsp hd h1 h2 =>
    have ih1 := exprAssoc_sim_mut_aux h1; have ih2 := exprAssoc_sim_mut_aux h2
    intro hΓ hwf hlhv M' em' hs; subst hΓ; cases hsp
    cases hs with
    | execBOL s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨.execBO eh1' _, W', Res.union R1' R2', .execBOL hst, he', .execBO .nil hd' h1' h2'⟩
    | execBOR hv1 s =>
      obtain ⟨eh2', W', R2', hst, he, h2'⟩ := ih2 rfl hwf hlhv M' _ s
      obtain ⟨R1', hd', h1', he'⟩ := he.frame_expr_right hwf hd (fun _ h => by cases h) h1
      exact ⟨.execBO _ eh2', W', Res.union R1' R2', .execBOR (h1.isVal_iff.mp hv1) hst, he', .execBO .nil hd' h1' h2'⟩
    | execBOStart hbo =>
      obtain ⟨H, _, k, hme, hne, _, _, _⟩ := canon_now h1 (.nowTok _)
      injection hme with hα; subst hα; subst hne
      exact ⟨.execContH _ k (.exeBOH H _), W, Res.union _ _, .execBOStart (h2.isVal_iff.mp hbo),
        .noop_refl .., step_execBOStart hd h1 h2⟩
  | .pureBO h1 =>
    have ih1 := exprAssoc_sim_mut_aux h1
    intro hΓ hwf hlhv M' em' hs; subst hΓ
    cases hs with
    | pureBOStep s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      exact ⟨.pureBO eh1', W', R1', .pureBOStep hst, he, .pureBO h1'⟩
  | .bindBO hsp hd h1 h2 =>
    have ih1 := exprAssoc_sim_mut_aux h1
    intro hΓ hwf hlhv M' em' hs; subst hΓ; cases hsp
    cases hs with
    | bindBOStep s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨.bindBO eh1' _, W', Res.union R1' R2', .bindBOStep hst, he', .bindBO .nil hd' h1' h2'⟩
  | .sexecBO hsp hd h1 h2 =>
    have ih1 := exprAssoc_sim_mut_aux h1; have ih2 := exprAssoc_sim_mut_aux h2
    intro hΓ hwf hlhv M' em' hs; subst hΓ; cases hsp
    cases hs with
    | sexecBOL s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨.sexecBO eh1' _, W', Res.union R1' R2', .sexecBOL hst, he', .sexecBO .nil hd' h1' h2'⟩
    | sexecBOR hv1 s =>
      obtain ⟨eh2', W', R2', hst, he, h2'⟩ := ih2 rfl hwf hlhv M' _ s
      obtain ⟨R1', hd', h1', he'⟩ := he.frame_expr_right hwf hd (fun _ h => by cases h) h1
      exact ⟨.sexecBO _ eh2', W', Res.union R1' R2', .sexecBOR (h1.isVal_iff.mp hv1) hst, he', .sexecBO .nil hd' h1' h2'⟩
  | .parBO hsp hd h1 h2 =>
    have ih1 := exprAssoc_sim_mut_aux h1; have ih2 := exprAssoc_sim_mut_aux h2
    intro hΓ hwf hlhv M' em' hs; subst hΓ; cases hsp
    cases hs with
    | parBOL s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨.parBO eh1' _, W', Res.union R1' R2', .parBOL hst, he', .parBO .nil hd' h1' h2'⟩
    | parBOR hv1 s =>
      obtain ⟨eh2', W', R2', hst, he, h2'⟩ := ih2 rfl hwf hlhv M' _ s
      obtain ⟨R1', hd', h1', he'⟩ := he.frame_expr_right hwf hd (fun _ h => by cases h) h1
      exact ⟨.parBO _ eh2', W', Res.union R1' R2', .parBOR (h1.isVal_iff.mp hv1) hst, he', .parBO .nil hd' h1' h2'⟩
  | .derefMut hsub h1 =>
    have ih1 := exprAssoc_sim_mut_aux h1
    intro hΓ hwf hlhv M' em' hs; subst hΓ
    cases hs with
    | derefMutStep s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      exact ⟨.derefMut eh1', W', R1', .derefMutStep hst, he, .derefMut hsub h1'⟩
  | .derefShare hsub h1 =>
    have ih1 := exprAssoc_sim_mut_aux h1
    intro hΓ hwf hlhv M' em' hs; subst hΓ
    cases hs with
    | derefShareStep s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      exact ⟨.derefShare eh1', W', R1', .derefShareStep hst, he, .derefShare hsub h1'⟩
  | .readMut hbt hsub h1 =>
    have ih1 := exprAssoc_sim_mut_aux h1
    intro hΓ hwf hlhv M' em' hs; subst hΓ
    cases hs with
    | readMutStep s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      exact ⟨.readMut eh1', W', R1', .readMutStep hst, he, .readMut hbt hsub h1'⟩
  | .updateRef hsp hd hsub h1 h2 =>
    have ih1 := exprAssoc_sim_mut_aux h1; have ih2 := exprAssoc_sim_mut_aux h2
    intro hΓ hwf hlhv M' em' hs; subst hΓ; cases hsp
    cases hs with
    | updateRefL s =>
      obtain ⟨eh1', W', R1', hst, he, h1'⟩ := ih1 rfl hwf hlhv M' _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨.updateRef eh1' _, W', Res.union R1' R2', .updateRefL hst, he', .updateRef .nil hd' hsub h1' h2'⟩
    | updateRefR hv1 s =>
      obtain ⟨eh2', W', R2', hst, he, h2'⟩ := ih2 rfl hwf hlhv M' _ s
      obtain ⟨R1', hd', h1', he'⟩ := he.frame_expr_right hwf hd (fun _ h => by cases h) h1
      exact ⟨.updateRef _ eh2', W', Res.union R1' R2', .updateRefR (h1.isVal_iff.mp hv1) hst, he', .updateRef .nil hd' hsub h1' h2'⟩
  | .execCont (α := α) (R := R₀) _ hl heqH hnl hbo =>
    have ihbo := boAssoc_sim_mut_aux hbo
    intro hΓ hwf hlhv M' em' hs; subst hΓ
    cases hs with
    | execContStep s =>
      have hall1 : W.allLive [α] := fun γ hm => by simp only [List.mem_singleton] at hm; subst hm; exact ⟨_, _, hl⟩
      have hnl1 : ∀ γ ∈ [α], ¬R₀.liveLifs γ := fun γ hm => by simp only [List.mem_singleton] at hm; subst hm; exact hnl
      obtain ⟨eh', W', R', Hacc', Δ, hst, he, heqΔ, hbo'⟩ := ihbo hwf hlhv hall1 hnl1 M' _ s
      obtain ⟨hnl', hl', he_pop⟩ := he.pop_live hl hnl
      have heqH' : HistEquiv (_ ++ Δ) (_ ++ Hacc') :=
        (heqH.append_right Δ).trans (by rw [List.append_assoc]; exact HistEquiv.append_left _ heqΔ)
      exact ⟨.execContH _ _ eh', W', Res.addLive _ R', .execContHStep hst,
        he_pop.lift_L [] (fun _ h => by cases h), .execCont .nil hl' heqH' hnl' hbo'⟩
    | execContDone _ =>
      obtain ⟨vh, hhe, _, hvh, _, _, hv⟩ := hbo.inv_done
      subst hhe
      exact ⟨.pair (.nowTokH _ _ _) vh, W, Res.addLive _ _, .execContHDone hvh, .noop_refl ..,
        step_execContDone hwf hl heqH hnl hv⟩

private theorem boAssoc_sim_mut_aux {M W L R Hpre Hacc em eh T}
    (h : BOAssoc M W L R Hpre Hacc em eh T) :
    World.WellFormed M W → World.LiveHistValid W →
    W.allLive L → (∀ γ ∈ L, ¬R.liveLifs γ) →
    ∀ M' em', MutStep ⟨M, em⟩ ⟨M', em'⟩ →
    ∃ eh' W' R' Hacc' Δ,
      HistStep eh eh' ∧
      StepEffect M W L R M' W' R' Δ ∧
      HistEquiv (Hacc ++ Δ) Hacc' ∧
      BOAssoc M' W' L R' Hpre Hacc' em' eh' T := by
  match h with
  | .weak hw h' =>
    have ih := boAssoc_sim_mut_aux h'
    intro hwf hlhv hall hnlL M' em' hs
    obtain ⟨eh', W', R', Hacc', Δ, hst, he, heq, hbo'⟩ :=
      ih hwf hlhv hall (fun γ hγ hr => hnlL γ hγ (hw.live γ hr)) M' em' hs
    exact ⟨eh', W', R', Hacc', Δ, hst, he.weak_in hw, heq, hbo'⟩
  | .done _ _ _ _ _ => intro _ _ _ _ _ _ hs; cases hs
  | .exe hin hok he =>
    have ihe := exprAssoc_sim_mut_aux he
    intro hwf hlhv hall hnlL M' em' hs
    cases hs with
    | exeBOStep s =>
      obtain ⟨eh', W', R', hst, he1, h'⟩ := ihe rfl hwf hlhv M' _ s
      have heL := he1.lift_L L hnlL
      have heOut := heL.add_hist_live
      exact ⟨.exeBOH _ eh', W', _, Hacc, [], .exeBOHStep hst, heOut, by simpa using HistEquiv.refl Hacc,
        .exe (hin.mono fun _ => Or.inl) (heL.pres_histOk hwf (fun _ => Or.inl) (fun _ => Or.inl) hok)
          (.weak (weak_add_hist_live R R') h')⟩
    | exePure hvm =>
      cases canon_bo he (.pureBO hvm) with
      | pure h1 h2 hv =>
        exact ⟨.doneValH _ _, W, R, Hacc, [], .exePureH h2, .noop_refl .., by simpa using HistEquiv.refl Hacc,
          .done h1 h2 hin hok hv⟩
    | exeBind hb1 =>
      cases canon_bo he (.bindBO _ hb1) with
      | bind hd hw _ h2 e1 e2 =>
        have hchild := BOAssoc.exe (Hpre := Hpre ++ Hacc) (Hacc := []) (HistIn.nil _) (fun _ _ h => by cases h) e1
        rw [List.append_nil] at hchild
        exact ⟨.bindContH (.exeBOH _ _) _, W, R, Hacc, [], .exeBindH h2, .noop_refl ..,
          by simpa using HistEquiv.refl Hacc, by simpa using BOAssoc.bind hd hw hin hok hchild e2⟩
    | exeSexec hbo =>
      cases canon_bo he (.sexecBO (.nowTok _) hbo) with
      | sexec hd hw hnw hl heq _ h2 e2 =>
        exact ⟨.sexecContH _ _ _ _ (.exeBOH [] _), W, R, Hacc, [], .exeSexecH h2, .noop_refl ..,
          by simpa using HistEquiv.refl Hacc, step_exeSexec_helper hin hok hd hw hnw hl heq e2⟩
    | exePar h1 h2 =>
      cases canon_bo he (.parBO h1 h2) with
      | par hd hw _ hh1 _ hh2 e1 e2 =>
        have hc1 : BOAssoc M W L _ [] [] (.exeBO _) (.exeBOH [] _) _ :=
          .exe (HistIn.nil _) (fun _ _ h => by cases h) e1
        have hc2 : BOAssoc M W L _ [] [] (.exeBO _) (.exeBOH [] _) _ :=
          .exe (HistIn.nil _) (fun _ _ h => by cases h) e2
        exact ⟨.parBOContH _ (.exeBOH [] _) (.exeBOH [] _), W, R, Hacc, [], .exeParH hh1 hh2, .noop_refl ..,
          by simpa using HistEquiv.refl Hacc, by simpa using BOAssoc.par hd hw hin hok hc1 hc2⟩
    | exeDerefMut hm =>
      cases canon_bo he (.derefMut (.mutVal _ (.refLoc _))) with
      | derefMut hsub hb hw =>
        obtain ⟨ℓ', vm', wh0, hmEq, hhEq, _, _, hwh0, _⟩ :=
          canon_mut_ref_live (fun α hα => hall α (hsub α hα)) hb
        injection hmEq with hℓ; subst ℓ'; subst hhEq
        exact ⟨_, W, R, Hacc, [], .exeDerefMutH hwh0, .noop_refl .., by simpa using HistEquiv.refl Hacc,
          step_exeDerefMut hall hin hok hsub hm hb hw⟩
    | exeDerefShare hm =>
      cases canon_bo he (.derefShare (.shareVal _ (.refLoc _))) with
      | derefShare hsub hs' hw =>
        obtain ⟨ℓ', vm', wh0, hmEq, hhEq, _, _, hwh0⟩ :=
          canon_share_ref_live (fun α hα => hall α (hsub α hα)) hs'
        injection hmEq with hℓ; subst ℓ'; subst hhEq
        exact ⟨_, W, R, Hacc, [], .exeDerefShareH hwh0, .noop_refl .., by simpa using HistEquiv.refl Hacc,
          step_exeDerefShare hall hin hok hsub hm hs' hw⟩
    | exeReadMut hm =>
      cases canon_bo he (.readMut (.mutVal _ (.refLoc _))) with
      | readMut hbt hsub hb hw =>
        obtain ⟨ℓ', vm', wh0, hmEq, hhEq, _, _, hwh0, _⟩ :=
          canon_mut_ref_live (fun α hα => hall α (hsub α hα)) hb
        injection hmEq with hℓ; subst ℓ'; subst hhEq
        obtain ⟨_, hbo'⟩ := step_exeReadMut hall hin hok hbt hsub hm hb hw
        exact ⟨_, W, R, Hacc, [], .exeReadMutH hwh0, .noop_refl .., by simpa using HistEquiv.refl Hacc, hbo'⟩
    | exeUpdateRef hvmNew hm =>
      cases canon_bo he (.updateRef (.mutVal _ (.refLoc _)) hvmNew) with
      | updateRef hd hw hsub hb hw1 _ _ e2 =>
        obtain ⟨ℓ', vm', wh0, hmEq, hhEq, _, _, hwh0, hct⟩ :=
          canon_mut_ref_live (fun α hα => hall α (hsub α hα)) hb
        injection hmEq with hℓ; subst ℓ'; subst hhEq
        obtain ⟨hcaNew, _, _⟩ := val_cellAssoc hct e2 hvmNew
        obtain ⟨cvNew, hcv⟩ := hcaNew.toCellVal
        obtain ⟨W', R', _, hbo', heStep⟩ :=
          step_exeUpdateRef hwf hall hin hok hd hw hsub hb hw1 hvmNew e2 hm hcv
        exact ⟨_, W', R', _, _, .exeUpdateRefH hwh0 hcv, heStep, HistEquiv.refl _, hbo'⟩
  | .bind (R₁ := R₁) (R₂ := R₂) (R_out := R_out) hd hw hinM hokM h1 h2 =>
    have ih1 := boAssoc_sim_mut_aux h1
    intro hwf hlhv hall hnlL M' em' hs
    cases hs with
    | bindContStep s =>
      have hnl1 : ∀ γ ∈ L, ¬R₁.liveLifs γ := fun γ hγ h => hnlL γ hγ (hw.live γ (Or.inl h))
      have hnl2 : ∀ γ ∈ L, ¬R₂.liveLifs γ := fun γ hγ h => hnlL γ hγ (hw.live γ (Or.inr h))
      obtain ⟨eh1', W', R1', Hcur', Δ, hst, he1, heq1, h1'⟩ := ih1 hwf hlhv hall hnl1 M' _ s
      obtain ⟨R2', hd', h2', heU⟩ := he1.frame_expr hwf hd hnl2 h2
      have heW := heU.weak_in hw
      have heOut := heW.add_hist_live
      exact ⟨.bindContH eh1' _, W', _, _ ++ Hcur', Δ, .bindContHStep hst, heOut,
        by rw [List.append_assoc]; exact HistEquiv.append_left _ heq1,
        .bind hd' (weak_add_hist_live R_out (Res.union R1' R2')) (hinM.mono fun _ => Or.inl)
          (heW.pres_histOk hwf (fun _ => Or.inl) (fun _ => Or.inl) hokM) h1' h2'⟩
    | bindContDone _ =>
      obtain ⟨vh, heh1, hvh, hbo'⟩ := step_bindContDone_helper hd hw hinM hokM h1 h2
      subst heh1
      exact ⟨_, W, R_out, _, [], .bindContHDone hvh, .noop_refl .., by simpa using HistEquiv.refl _, hbo'⟩
  | .sexec (β := β) (R := R₀) (R_out := R_out) hl heq hnl hw hinM hokM h1 =>
    have ih1 := boAssoc_sim_mut_aux h1
    intro hwf hlhv hall hnlL M' em' hs
    cases hs with
    | sexecContStep s =>
      have hall' : W.allLive (β :: L) := fun γ hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨_, _, hl⟩
        · exact hall γ hm'
      have hnl' : ∀ γ ∈ β :: L, ¬R₀.liveLifs γ := fun γ hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hnl
        · exact fun h => hnlL γ hm' (hw.live γ (Or.inr h))
      obtain ⟨eh1', W', R1', Hcur', Δ, hst, he1, heq1, h1'⟩ := ih1 hwf hlhv hall' hnl' M' _ s
      obtain ⟨hnl1', hl', hePop⟩ := he1.pop_live hl hnl
      have heW := hePop.weak_in hw
      have heOut := heW.add_hist_live
      have heq' : HistEquiv (_ ++ Δ) (_ ++ Hcur') :=
        (heq.append_right Δ).trans (by rw [List.append_assoc]; exact HistEquiv.append_left _ heq1)
      exact ⟨.sexecContH _ _ _ _ eh1', W', _, _ ++ Hcur', Δ, .sexecContHStep hst, heOut,
        by rw [List.append_assoc]; exact HistEquiv.append_left _ heq1,
        .sexec hl' heq' hnl1' (weak_add_hist_live R_out (Res.addLive _ R1'))
          (hinM.mono fun _ => Or.inl)
          (heW.pres_histOk hwf (fun _ => Or.inl) (fun _ => Or.inl) hokM) h1'⟩
    | sexecContDone _ =>
      obtain ⟨vh, heh1, hvm, hvh, hinC, hokC, hv⟩ := h1.inv_done
      simp only [List.nil_append] at heh1; subst heh1
      exact ⟨_, W, R_out, _, [], .sexecContHDone hvh, .noop_refl .., by simpa using HistEquiv.refl _,
        step_sexecContDone hwf hl heq hnl hw hinM hokM hvm hvh hinC hokC hv⟩
  | .par (R₁ := R₁) (R₂ := R₂) (R_out := R_out) (Hmid := Hmid) (H₁ := H₁) (H₂ := H₂) hd hw hinM hokM h1 h2 =>
    have ih1 := boAssoc_sim_mut_aux h1; have ih2 := boAssoc_sim_mut_aux h2
    intro hwf hlhv hall hnlL M' em' hs
    have hnl1 : ∀ γ ∈ L, ¬R₁.liveLifs γ := fun γ hγ h => hnlL γ hγ (hw.live γ (Or.inl h))
    have hnl2 : ∀ γ ∈ L, ¬R₂.liveLifs γ := fun γ hγ h => hnlL γ hγ (hw.live γ (Or.inr h))
    cases hs with
    | parBOContL s =>
      obtain ⟨eh1', W', R1', H1', Δ, hst, he1, heq1, h1'⟩ := ih1 hwf hlhv hall hnl1 M' _ s
      obtain ⟨R2', hd', h2', heU⟩ := he1.frame_bo hwf hall hd hnl2 h2
      have hind : IndepHist Δ H₂ := indepHist_of_pathDisj he1.delta_in_mutPaths h2.histIn hd.histMutR.symm
      have heW := heU.weak_in hw
      have heOut := heW.add_hist_live
      have heqAll : HistEquiv ((Hmid ++ (H₁ ++ H₂)) ++ Δ) (Hmid ++ (H1' ++ H₂)) := by
        have hswap := (HistEquiv.par_insert_left Hmid H₁ H₂ Δ hind).symm
        have h1step : HistEquiv (Hmid ++ (H₁ ++ Δ) ++ H₂) (Hmid ++ H1' ++ H₂) :=
          (HistEquiv.append_left Hmid heq1).append_right H₂
        have htr := hswap.trans h1step
        simpa only [List.append_assoc] using htr
      exact ⟨.parBOContH _ eh1' _, W', _, Hmid ++ (H1' ++ H₂), Δ, .parBOContHL hst, heOut, heqAll,
        .par hd' (weak_add_hist_live R_out (Res.union R1' R2')) (hinM.mono fun _ => Or.inl)
          (heW.pres_histOk hwf (fun _ => Or.inl) (fun _ => Or.inl) hokM) h1' h2'⟩
    | parBOContR s =>
      obtain ⟨eh2', W', R2', H2', Δ, hst, he2, heq2, h2'⟩ := ih2 hwf hlhv hall hnl2 M' _ s
      obtain ⟨R1', hd', h1', heU⟩ := he2.frame_bo_right hwf hall hd hnl1 h1
      have heW := heU.weak_in hw
      have heOut := heW.add_hist_live
      have heqAll : HistEquiv ((Hmid ++ (H₁ ++ H₂)) ++ Δ) (Hmid ++ (H₁ ++ H2')) := by
        simp only [List.append_assoc]
        exact HistEquiv.append_left Hmid (HistEquiv.append_left H₁ heq2)
      exact ⟨.parBOContH _ _ eh2', W', _, Hmid ++ (H₁ ++ H2'), Δ, .parBOContHR hst, heOut, heqAll,
        .par hd' (weak_add_hist_live R_out (Res.union R1' R2')) (hinM.mono fun _ => Or.inl)
          (heW.pres_histOk hwf (fun _ => Or.inl) (fun _ => Or.inl) hokM) h1' h2'⟩
    | parBOContDone _ _ =>
      obtain ⟨v1h, v2h, heh1, heh2, hvh1, hvh2, hbo'⟩ := step_parBOContDone_helper hd hw hinM hokM h1 h2
      subst heh1 heh2
      exact ⟨_, W, R_out, _, [], .parBOContHDone hvh1 hvh2, .noop_refl .., by simpa using HistEquiv.refl _, hbo'⟩

end

/-! #### Mutual Backward Lockstep Simulation (`HistStep` → `MutStep`) -/

mutual

private theorem exprAssoc_sim_hist_aux {M W Γ R em eh T}
    (h : ExprAssoc M W Γ R em eh T) :
    Γ = [] → Heap.FiniteSupport M → World.WellFormed M W → World.LiveHistValid W →
    ∀ eh', HistStep eh eh' →
    ∃ M' em' W' R',
      MutStep ⟨M, em⟩ ⟨M', em'⟩ ∧
      StepEffect M W [] R M' W' R' [] ∧
      ExprAssoc M' W' [] R' em' eh' T := by
  match h with
  | .weak hw h' =>
    have ih := exprAssoc_sim_hist_aux h'
    intro hΓ hfin hwf hlhv eh' hs
    obtain ⟨M', em', W', R', hst, he, h'⟩ := ih hΓ hfin hwf hlhv eh' hs
    exact ⟨M', em', W', R', hst, he.weak_in hw, h'⟩
  | .var hl => intro hΓ _ _ _ _ _; subst hΓ; cases hl
  | .unit _ | .nat _ _ | .bool _ _ | .refVal _ _ _ | .nowVal _ _ _
  | .endVal _ _ _ | .mutVal _ _ | .shareVal _ _ | .lendVal _ _ _ _ _ _ _ _ =>
    intro _ _ _ _ _ hs; cases hs
  | .add hsp hd h1 h2 =>
    have ih1 := exprAssoc_sim_hist_aux h1; have ih2 := exprAssoc_sim_hist_aux h2
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ; cases hsp
    cases hs with
    | addL s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨M', .add em1' _, W', Res.union R1' R2', .addL hst, he', .add .nil hd' h1' h2'⟩
    | addR hv1 s =>
      obtain ⟨M', em2', W', R2', hst, he, h2'⟩ := ih2 rfl hfin hwf hlhv _ s
      obtain ⟨R1', hd', h1', he'⟩ := he.frame_expr_right hwf hd (fun _ h => by cases h) h1
      exact ⟨M', .add _ em2', W', Res.union R1' R2', .addR (h1.isVal_iff.mpr hv1) hst, he', .add .nil hd' h1' h2'⟩
    | addVal =>
      obtain ⟨m', hm1, hh1⟩ := canon_nat h1 (h1.isVal_iff.mpr (.nat _))
      injection hh1 with hh1'; subst m'; subst hm1
      obtain ⟨n', hm2, hh2⟩ := canon_nat h2 (h2.isVal_iff.mpr (.nat _))
      injection hh2 with hh2'; subst n'; subst hm2
      exact ⟨M, .nat _, W, Res.union _ _, .addVal, .noop_refl .., step_addVal h1 h2⟩
  | .pair hsp hd h1 h2 =>
    have ih1 := exprAssoc_sim_hist_aux h1; have ih2 := exprAssoc_sim_hist_aux h2
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ; cases hsp
    cases hs with
    | pairL s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨M', .pair em1' _, W', Res.union R1' R2', .pairL hst, he', .pair .nil hd' h1' h2'⟩
    | pairR hv1 s =>
      obtain ⟨M', em2', W', R2', hst, he, h2'⟩ := ih2 rfl hfin hwf hlhv _ s
      obtain ⟨R1', hd', h1', he'⟩ := he.frame_expr_right hwf hd (fun _ h => by cases h) h1
      exact ⟨M', .pair _ em2', W', Res.union R1' R2', .pairR (h1.isVal_iff.mpr hv1) hst, he', .pair .nil hd' h1' h2'⟩
  | .letIn hsp hd h1 h2 =>
    have ih1 := exprAssoc_sim_hist_aux h1
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ; cases hsp
    cases hs with
    | letInStep s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨M', .letIn em1' _, W', Res.union R1' R2', .letInStep hst, he', .letIn .nil hd' h1' h2'⟩
    | letInVal hvh1 =>
      have hvm1 := h1.isVal_iff.mpr hvh1
      exact ⟨M, subst 0 _ _, W, Res.union _ _, .letInVal hvm1, .noop_refl ..,
        subst_some_preserves_assoc (k := 0) (Γ := []) (by simp) h1 hvm1 hvh1 hd h2⟩
  | .letPair hsp hd h1 h2 =>
    have ih1 := exprAssoc_sim_hist_aux h1
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ; cases hsp
    cases hs with
    | letPairStep s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨M', .letPair em1' _, W', Res.union R1' R2', .letPairStep hst, he', .letPair .nil hd' h1' h2'⟩
    | letPairVal hb1 hb2 =>
      obtain ⟨a1, a2, b1, b2, _, _, hpe1, hpe2, ha1, ha2, _, _, _, _, _, _⟩ :=
        canon_pair h1 (h1.isVal_iff.mpr (.pair hb1 hb2))
      injection hpe2 with h1b h2b; subst b1 b2; subst hpe1
      exact ⟨M, subst 0 a2 (subst 1 a1 _), W, Res.union _ _, .letPairVal ha1 ha2, .noop_refl ..,
        step_letPairVal hd h1 h2 ha1 ha2⟩
  | .par hsp hd h1 h2 =>
    have ih1 := exprAssoc_sim_hist_aux h1; have ih2 := exprAssoc_sim_hist_aux h2
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ; cases hsp
    cases hs with
    | parL s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨M', .par em1' _, W', Res.union R1' R2', .parL hst, he', .par .nil hd' h1' h2'⟩
    | parR s =>
      obtain ⟨M', em2', W', R2', hst, he, h2'⟩ := ih2 rfl hfin hwf hlhv _ s
      obtain ⟨R1', hd', h1', he'⟩ := he.frame_expr_right hwf hd (fun _ h => by cases h) h1
      exact ⟨M', .par _ em2', W', Res.union R1' R2', .parR hst, he', .par .nil hd' h1' h2'⟩
    | parVal hv1 hv2 =>
      exact ⟨M, .pair _ _, W, Res.union _ _, .parVal (h1.isVal_iff.mpr hv1) (h2.isVal_iff.mpr hv2),
        .noop_refl .., .pair .nil hd h1 h2⟩
  | .newRef hct h1 =>
    have ih1 := exprAssoc_sim_hist_aux h1
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ
    cases hs with
    | newRefStep s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      exact ⟨M', .newRef em1', W', R1', .newRefStep hst, he, .newRef hct h1'⟩
    | newRefVal hvh =>
      have hvm := h1.isVal_iff.mpr hvh
      obtain ⟨ℓ, hfresh⟩ := Heap.exists_fresh hfin
      obtain ⟨R', h', he⟩ := step_newRefVal hwf hct h1 hvm hfresh
      exact ⟨M.update ℓ _, .refLoc ℓ, W, R', .newRefVal hvm hfresh, he, h'⟩
  | .freeRef h1 =>
    have ih1 := exprAssoc_sim_hist_aux h1
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ
    cases hs with
    | freeRefStep s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      exact ⟨M', .freeRef em1', W', R1', .freeRefStep hst, he, .freeRef h1'⟩
    | freeRefVal hvh =>
      obtain ⟨ℓ, wh', _, hre1, hre2, hc, _, _⟩ := canon_ref h1 (h1.isVal_iff.mpr (.refVal hvh))
      injection hre2 with hwh; subst wh'; subst hre1
      cases hc with | ref hm _ _ =>
      obtain ⟨R', h', he⟩ := step_freeRefVal h1 hm
      exact ⟨M.erase ℓ, _, W, R', .freeRefVal hm, he, h'⟩
  | .withLifetime α hu hnf hbody =>
    intro hΓ _ hwf _ eh' hs; subst hΓ
    cases hs with
    | withLifetimeStep =>
      obtain ⟨R', h', he⟩ := step_withLifetime hwf hu hnf hbody
      exact ⟨M, subst 0 (.nowTok α) _, W.setLif α (.live [] 0), R', .withLifetimeStep, he, h'⟩
  | .endLifetime h1 =>
    have ih1 := exprAssoc_sim_hist_aux h1
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ
    cases hs with
    | endLifetimeStep s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      exact ⟨M', .endLifetime em1', W', R1', .endLifetimeStep hst, he, .endLifetime h1'⟩
    | endLifetimeVal =>
      obtain ⟨H', _, k', hme, hhe, _, _, _⟩ := canon_now h1 (h1.isVal_iff.mpr (.nowTokH _ _ _))
      injection hhe with hα hH hk; subst hα; subst H' k'; subst hme
      obtain ⟨R', h', he⟩ := step_endLifetimeVal h1
      exact ⟨M, .endTok _, W.setLif _ (.dead _), R', .endLifetimeVal, he, h'⟩
  | .reclaim hsp hd h1 h2 =>
    have ih1 := exprAssoc_sim_hist_aux h1; have ih2 := exprAssoc_sim_hist_aux h2
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ; cases hsp
    cases hs with
    | reclaimL s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨M', .reclaim em1' _, W', Res.union R1' R2', .reclaimL hst, he', .reclaim .nil hd' h1' h2'⟩
    | reclaimR hv1 s =>
      obtain ⟨M', em2', W', R2', hst, he, h2'⟩ := ih2 rfl hfin hwf hlhv _ s
      obtain ⟨R1', hd', h1', he'⟩ := he.frame_expr_right hwf hd (fun _ h => by cases h) h1
      exact ⟨M', .reclaim _ em2', W', Res.union R1' R2', .reclaimR (h1.isVal_iff.mpr hv1) hst, he', .reclaim .nil hd' h1' h2'⟩
    | reclaimVal hoh =>
      obtain ⟨δ', om, oh', _, _, _, _, hle1, hle2, _, _, hom, _, _, _, _, _⟩ :=
        canon_lend h1 (h1.isVal_iff.mpr (.lendValH _ _ hoh))
      injection hle2 with hδ hα hoh'; subst hα; subst δ' oh'; subst hle1
      obtain ⟨H', _, he1, he2, _, _, _⟩ := canon_end h2 (h2.isVal_iff.mpr (.endTokH _ _))
      injection he2 with _ hH; subst H'; subst he1
      obtain ⟨W', R', h', he⟩ := step_reclaimVal hwf h1 h2 hom
      exact ⟨M, om, W', R', .reclaimVal hom, he, h'⟩
  | .borrow hsp hd hbt h1 h2 =>
    have ih1 := exprAssoc_sim_hist_aux h1; have ih2 := exprAssoc_sim_hist_aux h2
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ; cases hsp
    cases hs with
    | borrowL s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨M', .borrow em1' _, W', Res.union R1' R2', .borrowL hst, he', .borrow .nil hd' hbt h1' h2'⟩
    | borrowR hv1 s =>
      obtain ⟨M', em2', W', R2', hst, he, h2'⟩ := ih2 rfl hfin hwf hlhv _ s
      obtain ⟨R1', hd', h1', he'⟩ := he.frame_expr_right hwf hd (fun _ h => by cases h) h1
      exact ⟨M', .borrow _ em2', W', Res.union R1' R2', .borrowR (h1.isVal_iff.mpr hv1) hst, he', .borrow .nil hd' hbt h1' h2'⟩
    | borrowVal hvh =>
      obtain ⟨H', _, k', hme, hhe, _, _, _⟩ := canon_now h1 (h1.isVal_iff.mpr (.nowTokH _ _ _))
      injection hhe with hα hH hk; subst hα; subst H' k'; subst hme
      have hvm := h2.isVal_iff.mpr hvh
      obtain ⟨W', R', h', he⟩ := step_borrowVal hwf hlhv hbt h1 h2 hvm
      exact ⟨M, _, W', R', .borrowVal hvm, he, h'⟩
  | .joinMut h1 =>
    have ih1 := exprAssoc_sim_hist_aux h1
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ
    cases hs with
    | joinMutStep s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      exact ⟨M', .joinMut em1', W', R1', .joinMutStep hst, he, .joinMut h1'⟩
    | joinMutVal hvh =>
      obtain ⟨ps₁', ps₂', vm, vh', hmEq, hhEq, hvm, _⟩ :=
        canon_mut_nested h1 (h1.isVal_iff.mpr (.mutValH _ _ (.mutValH _ _ hvh)))
      injection hhEq with hps1 hL1 hhEq'; injection hhEq' with hps2 hL2 hvh'; subst hL1 hL2; subst ps₁' ps₂' vh'; subst hmEq
      exact ⟨M, .mutVal (_ ++ _) vm, W, _, .joinMutVal hvm, .noop_refl .., step_joinMutVal h1 hvm⟩
  | .dropMut h1 =>
    have ih1 := exprAssoc_sim_hist_aux h1
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ
    cases hs with
    | dropMutStep s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      exact ⟨M', .dropMut em1', W', R1', .dropMutStep hst, he, .dropMut h1'⟩
    | dropMutVal hvh =>
      obtain ⟨ps', wm, wh', _, _, hmEq, hhEq, hb, _⟩ := canon_mut h1 (h1.isVal_iff.mpr (.mutValH _ _ hvh))
      injection hhEq with hps hL hwh; subst hL; subst ps' wh'; subst hmEq
      cases hb.isVal.1 with | mutVal _ hwm =>
      exact ⟨M, .unit, W, _, .dropMutVal hwm, .noop_refl .., step_dropMutVal h1 hwm⟩
  | .share h1 =>
    have ih1 := exprAssoc_sim_hist_aux h1
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ
    cases hs with
    | shareStep s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      exact ⟨M', .share em1', W', R1', .shareStep hst, he, .share h1'⟩
    | shareValStep hvh =>
      obtain ⟨ps', wm, wh', _, _, hmEq, hhEq, hb, _⟩ := canon_mut h1 (h1.isVal_iff.mpr (.mutValH _ _ hvh))
      injection hhEq with hps hL hwh; subst hL; subst ps' wh'; subst hmEq
      cases hb.isVal.1 with | mutVal _ hwm =>
      obtain ⟨R', h', he⟩ := step_shareValStep h1 hwm
      exact ⟨M, .shareVal _ wm, W, R', .shareValStep hwm, he, h'⟩
  | .copyShare h1 =>
    have ih1 := exprAssoc_sim_hist_aux h1
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ
    cases hs with
    | copyShareStep s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      exact ⟨M', .copyShare em1', W', R1', .copyShareStep hst, he, .copyShare h1'⟩
    | copyShareVal hvh =>
      obtain ⟨wm, wh', _, hmEq, hhEq, hsh, _⟩ := canon_share h1 (h1.isVal_iff.mpr (.shareValH _ hvh))
      injection hhEq with hL hwh; subst hL; subst wh'; subst hmEq
      cases hsh.isVal.1 with | shareVal _ hwm =>
      exact ⟨M, .pair (.shareVal _ wm) (.shareVal _ wm), W, _, .copyShareVal hwm, .noop_refl ..,
        step_copyShareVal h1 hwm⟩
  | .dropShare h1 =>
    have ih1 := exprAssoc_sim_hist_aux h1
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ
    cases hs with
    | dropShareStep s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      exact ⟨M', .dropShare em1', W', R1', .dropShareStep hst, he, .dropShare h1'⟩
    | dropShareVal hvh =>
      obtain ⟨wm, wh', _, hmEq, hhEq, hsh, _⟩ := canon_share h1 (h1.isVal_iff.mpr (.shareValH _ hvh))
      injection hhEq with hL hwh; subst hL; subst wh'; subst hmEq
      cases hsh.isVal.1 with | shareVal _ hwm =>
      exact ⟨M, .unit, W, _, .dropShareVal hwm, .noop_refl .., step_dropShareVal h1 hwm⟩
  | .copyValMut hbt h1 =>
    have ih1 := exprAssoc_sim_hist_aux h1
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ
    cases hs with
    | copyValStep s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      exact ⟨M', .copyVal em1', W', R1', .copyValStep hst, he, .copyValMut hbt h1'⟩
    | copyValMut hvh =>
      obtain ⟨ps', wm, wh', _, _, hmEq, hhEq, hb, _⟩ := canon_mut h1 (h1.isVal_iff.mpr (.mutValH _ _ hvh))
      injection hhEq with hps hL hwh; subst hL; subst ps' wh'; subst hmEq
      cases hb.isVal.1 with | mutVal _ hwm =>
      obtain ⟨_, h'⟩ := step_copyValMut hbt h1 hwm
      exact ⟨M, wm, W, _, .copyValMut hwm, .noop_refl .., h'⟩
    | copyValShare hvh =>
      obtain ⟨_, _, _, _, _, _, hhEq, _, _⟩ := canon_mut h1 (h1.isVal_iff.mpr (.shareValH _ hvh))
      cases hhEq
  | .copyValShare hbt h1 =>
    have ih1 := exprAssoc_sim_hist_aux h1
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ
    cases hs with
    | copyValStep s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      exact ⟨M', .copyVal em1', W', R1', .copyValStep hst, he, .copyValShare hbt h1'⟩
    | copyValMut hvh =>
      obtain ⟨_, _, _, _, hhEq, _, _⟩ := canon_share h1 (h1.isVal_iff.mpr (.mutValH _ _ hvh))
      cases hhEq
    | copyValShare hvh =>
      obtain ⟨wm, wh', _, hmEq, hhEq, hsh, _⟩ := canon_share h1 (h1.isVal_iff.mpr (.shareValH _ hvh))
      injection hhEq with hL hwh; subst hL; subst wh'; subst hmEq
      cases hsh.isVal.1 with | shareVal _ hwm =>
      obtain ⟨_, h'⟩ := step_copyValShare hbt h1 hwm
      exact ⟨M, wm, W, _, .copyValShare hwm, .noop_refl .., h'⟩
  | .splitMut h1 =>
    have ih1 := exprAssoc_sim_hist_aux h1
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ
    cases hs with
    | splitMutStep s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      exact ⟨M', .splitMut em1', W', R1', .splitMutStep hst, he, .splitMut h1'⟩
    | splitMutVal hb1 hb2 =>
      obtain ⟨ps', a1, a2, b1', b2', hmEq, hhEq, ha1, ha2, _, _⟩ :=
        canon_mut_pair h1 (h1.isVal_iff.mpr (.mutValH _ _ (.pair hb1 hb2)))
      injection hhEq with hps hL hpEq; injection hpEq with h1b h2b; subst hL; subst ps' b1' b2'; subst hmEq
      exact ⟨M, _, W, _, .splitMutVal ha1 ha2, .noop_refl .., step_splitMutVal h1 ha1 ha2⟩
  | .splitShare h1 =>
    have ih1 := exprAssoc_sim_hist_aux h1
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ
    cases hs with
    | splitShareStep s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      exact ⟨M', .splitShare em1', W', R1', .splitShareStep hst, he, .splitShare h1'⟩
    | splitShareVal hb1 hb2 =>
      obtain ⟨a1, a2, b1', b2', hmEq, hhEq, ha1, ha2, _, _⟩ :=
        canon_share_pair h1 (h1.isVal_iff.mpr (.shareValH _ (.pair hb1 hb2)))
      injection hhEq with hL hpEq; injection hpEq with h1b h2b; subst hL; subst b1' b2'; subst hmEq
      exact ⟨M, _, W, _, .splitShareVal ha1 ha2, .noop_refl .., step_splitShareVal h1 ha1 ha2⟩
  | .execBO hsp hd h1 h2 =>
    have ih1 := exprAssoc_sim_hist_aux h1; have ih2 := exprAssoc_sim_hist_aux h2
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ; cases hsp
    cases hs with
    | execBOL s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨M', .execBO em1' _, W', Res.union R1' R2', .execBOL hst, he', .execBO .nil hd' h1' h2'⟩
    | execBOR hv1 s =>
      obtain ⟨M', em2', W', R2', hst, he, h2'⟩ := ih2 rfl hfin hwf hlhv _ s
      obtain ⟨R1', hd', h1', he'⟩ := he.frame_expr_right hwf hd (fun _ h => by cases h) h1
      exact ⟨M', .execBO _ em2', W', Res.union R1' R2', .execBOR (h1.isVal_iff.mpr hv1) hst, he', .execBO .nil hd' h1' h2'⟩
    | execBOStart hbo =>
      obtain ⟨H', _, k', hme, hhe, _, _, _⟩ := canon_now h1 (h1.isVal_iff.mpr (.nowTokH _ _ _))
      injection hhe with hα hH hk; subst hα; subst H' k'; subst hme
      exact ⟨M, .execCont _ (.exeBO _), W, Res.union _ _, .execBOStart (h2.isVal_iff.mpr hbo),
        .noop_refl .., step_execBOStart hd h1 h2⟩
  | .pureBO h1 =>
    have ih1 := exprAssoc_sim_hist_aux h1
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ
    cases hs with
    | pureBOStep s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      exact ⟨M', .pureBO em1', W', R1', .pureBOStep hst, he, .pureBO h1'⟩
  | .bindBO hsp hd h1 h2 =>
    have ih1 := exprAssoc_sim_hist_aux h1
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ; cases hsp
    cases hs with
    | bindBOStep s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨M', .bindBO em1' _, W', Res.union R1' R2', .bindBOStep hst, he', .bindBO .nil hd' h1' h2'⟩
  | .sexecBO hsp hd h1 h2 =>
    have ih1 := exprAssoc_sim_hist_aux h1; have ih2 := exprAssoc_sim_hist_aux h2
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ; cases hsp
    cases hs with
    | sexecBOL s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨M', .sexecBO em1' _, W', Res.union R1' R2', .sexecBOL hst, he', .sexecBO .nil hd' h1' h2'⟩
    | sexecBOR hv1 s =>
      obtain ⟨M', em2', W', R2', hst, he, h2'⟩ := ih2 rfl hfin hwf hlhv _ s
      obtain ⟨R1', hd', h1', he'⟩ := he.frame_expr_right hwf hd (fun _ h => by cases h) h1
      exact ⟨M', .sexecBO _ em2', W', Res.union R1' R2', .sexecBOR (h1.isVal_iff.mpr hv1) hst, he', .sexecBO .nil hd' h1' h2'⟩
  | .parBO hsp hd h1 h2 =>
    have ih1 := exprAssoc_sim_hist_aux h1; have ih2 := exprAssoc_sim_hist_aux h2
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ; cases hsp
    cases hs with
    | parBOL s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨M', .parBO em1' _, W', Res.union R1' R2', .parBOL hst, he', .parBO .nil hd' h1' h2'⟩
    | parBOR hv1 s =>
      obtain ⟨M', em2', W', R2', hst, he, h2'⟩ := ih2 rfl hfin hwf hlhv _ s
      obtain ⟨R1', hd', h1', he'⟩ := he.frame_expr_right hwf hd (fun _ h => by cases h) h1
      exact ⟨M', .parBO _ em2', W', Res.union R1' R2', .parBOR (h1.isVal_iff.mpr hv1) hst, he', .parBO .nil hd' h1' h2'⟩
  | .derefMut hsub h1 =>
    have ih1 := exprAssoc_sim_hist_aux h1
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ
    cases hs with
    | derefMutStep s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      exact ⟨M', .derefMut em1', W', R1', .derefMutStep hst, he, .derefMut hsub h1'⟩
  | .derefShare hsub h1 =>
    have ih1 := exprAssoc_sim_hist_aux h1
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ
    cases hs with
    | derefShareStep s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      exact ⟨M', .derefShare em1', W', R1', .derefShareStep hst, he, .derefShare hsub h1'⟩
  | .readMut hbt hsub h1 =>
    have ih1 := exprAssoc_sim_hist_aux h1
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ
    cases hs with
    | readMutStep s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      exact ⟨M', .readMut em1', W', R1', .readMutStep hst, he, .readMut hbt hsub h1'⟩
  | .updateRef hsp hd hsub h1 h2 =>
    have ih1 := exprAssoc_sim_hist_aux h1; have ih2 := exprAssoc_sim_hist_aux h2
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ; cases hsp
    cases hs with
    | updateRefL s =>
      obtain ⟨M', em1', W', R1', hst, he, h1'⟩ := ih1 rfl hfin hwf hlhv _ s
      obtain ⟨R2', hd', h2', he'⟩ := he.frame_expr hwf hd (fun _ h => by cases h) h2
      exact ⟨M', .updateRef em1' _, W', Res.union R1' R2', .updateRefL hst, he', .updateRef .nil hd' hsub h1' h2'⟩
    | updateRefR hv1 s =>
      obtain ⟨M', em2', W', R2', hst, he, h2'⟩ := ih2 rfl hfin hwf hlhv _ s
      obtain ⟨R1', hd', h1', he'⟩ := he.frame_expr_right hwf hd (fun _ h => by cases h) h1
      exact ⟨M', .updateRef _ em2', W', Res.union R1' R2', .updateRefR (h1.isVal_iff.mpr hv1) hst, he', .updateRef .nil hd' hsub h1' h2'⟩
  | .execCont (α := α) (R := R₀) _ hl heqH hnl hbo =>
    have ihbo := boAssoc_sim_hist_aux hbo
    intro hΓ hfin hwf hlhv eh' hs; subst hΓ
    cases hs with
    | execContHStep s =>
      have hall1 : W.allLive [α] := fun γ hm => by simp only [List.mem_singleton] at hm; subst hm; exact ⟨_, _, hl⟩
      have hnl1 : ∀ γ ∈ [α], ¬R₀.liveLifs γ := fun γ hm => by simp only [List.mem_singleton] at hm; subst hm; exact hnl
      obtain ⟨M', em', W', R', Hacc', Δ, hst, he, heqΔ, hbo'⟩ := ihbo hfin hwf hlhv hall1 hnl1 _ s
      obtain ⟨hnl', hl', he_pop⟩ := he.pop_live hl hnl
      have heqH' : HistEquiv (_ ++ Δ) (_ ++ Hacc') :=
        (heqH.append_right Δ).trans (by rw [List.append_assoc]; exact HistEquiv.append_left _ heqΔ)
      exact ⟨M', .execCont _ em', W', Res.addLive _ R', .execContStep hst,
        he_pop.lift_L [] (fun _ h => by cases h), .execCont .nil hl' heqH' hnl' hbo'⟩
    | execContHDone _ =>
      obtain ⟨vm, hme, hHeq, hvm, _, _, _, hv⟩ := hbo.inv_doneH
      subst hme; subst hHeq
      exact ⟨M, .pair (.nowTok _) vm, W, Res.addLive _ _, .execContDone hvm, .noop_refl ..,
        step_execContDone hwf hl heqH hnl hv⟩

private theorem boAssoc_sim_hist_aux {M W L R Hpre Hacc em eh T}
    (h : BOAssoc M W L R Hpre Hacc em eh T) :
    Heap.FiniteSupport M → World.WellFormed M W → World.LiveHistValid W →
    W.allLive L → (∀ γ ∈ L, ¬R.liveLifs γ) →
    ∀ eh', HistStep eh eh' →
    ∃ M' em' W' R' Hacc' Δ,
      MutStep ⟨M, em⟩ ⟨M', em'⟩ ∧
      StepEffect M W L R M' W' R' Δ ∧
      HistEquiv (Hacc ++ Δ) Hacc' ∧
      BOAssoc M' W' L R' Hpre Hacc' em' eh' T := by
  match h with
  | .weak hw h' =>
    have ih := boAssoc_sim_hist_aux h'
    intro hfin hwf hlhv hall hnlL eh' hs
    obtain ⟨M', em', W', R', Hacc', Δ, hst, he, heq, hbo'⟩ :=
      ih hfin hwf hlhv hall (fun γ hγ hr => hnlL γ hγ (hw.live γ hr)) eh' hs
    exact ⟨M', em', W', R', Hacc', Δ, hst, he.weak_in hw, heq, hbo'⟩
  | .done _ _ _ _ _ => intro _ _ _ _ _ _ hs; cases hs
  | .exe hin hok he =>
    have ihe := exprAssoc_sim_hist_aux he
    intro hfin hwf hlhv hall hnlL eh' hs
    cases hs with
    | exeBOHStep s =>
      obtain ⟨M', em', W', R', hst, he1, h'⟩ := ihe rfl hfin hwf hlhv _ s
      have heL := he1.lift_L L hnlL
      have heOut := heL.add_hist_live
      exact ⟨M', .exeBO em', W', _, Hacc, [], .exeBOStep hst, heOut, by simpa using HistEquiv.refl Hacc,
        .exe (hin.mono fun _ => Or.inl) (heL.pres_histOk hwf (fun _ => Or.inl) (fun _ => Or.inl) hok)
          (.weak (weak_add_hist_live R R') h')⟩
    | exePureH hvh =>
      cases canon_bo he (he.isVal_iff.mpr (.pureBO hvh)) with
      | pure h1 h2 hv =>
        exact ⟨M, .doneVal _, W, R, Hacc, [], .exePure h1, .noop_refl .., by simpa using HistEquiv.refl Hacc,
          .done h1 h2 hin hok hv⟩
    | exeBindH hb1 =>
      cases canon_bo he (he.isVal_iff.mpr (.bindBO _ hb1)) with
      | bind hd hw h1 _ e1 e2 =>
        have hchild := BOAssoc.exe (Hpre := Hpre ++ Hacc) (Hacc := []) (HistIn.nil _) (fun _ _ h => by cases h) e1
        rw [List.append_nil] at hchild
        exact ⟨M, .bindCont (.exeBO _) _, W, R, Hacc, [], .exeBind h1, .noop_refl ..,
          by simpa using HistEquiv.refl Hacc, by simpa using BOAssoc.bind hd hw hin hok hchild e2⟩
    | exeSexecH hbo =>
      cases canon_bo he (he.isVal_iff.mpr (.sexecBO (.nowTokH _ _ _) hbo)) with
      | sexec hd hw hnw hl heq h1 _ e2 =>
        exact ⟨M, .sexecCont _ (.exeBO _), W, R, Hacc, [], .exeSexec h1, .noop_refl ..,
          by simpa using HistEquiv.refl Hacc, step_exeSexec_helper hin hok hd hw hnw hl heq e2⟩
    | exeParH h1 h2 =>
      cases canon_bo he (he.isVal_iff.mpr (.parBO h1 h2)) with
      | par hd hw hm1 _ hm2 _ e1 e2 =>
        have hc1 : BOAssoc M W L _ [] [] (.exeBO _) (.exeBOH [] _) _ :=
          .exe (HistIn.nil _) (fun _ _ h => by cases h) e1
        have hc2 : BOAssoc M W L _ [] [] (.exeBO _) (.exeBOH [] _) _ :=
          .exe (HistIn.nil _) (fun _ _ h => by cases h) e2
        exact ⟨M, .parBOCont (.exeBO _) (.exeBO _), W, R, Hacc, [], .exePar hm1 hm2, .noop_refl ..,
          by simpa using HistEquiv.refl Hacc, by simpa using BOAssoc.par hd hw hin hok hc1 hc2⟩
    | exeDerefMutH hwh0 =>
      cases canon_bo he (he.isVal_iff.mpr (.derefMut (.mutValH _ _ (.refVal hwh0)))) with
      | derefMut hsub hb hw =>
        obtain ⟨ℓ, vm, wh0', hmEq, hhEq, hm, _, _, _⟩ :=
          canon_mut_ref_live (fun α hα => hall α (hsub α hα)) hb
        injection hhEq with hwh; subst wh0'; subst hmEq
        exact ⟨M, _, W, R, Hacc, [], .exeDerefMut hm, .noop_refl .., by simpa using HistEquiv.refl Hacc,
          step_exeDerefMut hall hin hok hsub hm hb hw⟩
    | exeDerefShareH hwh0 =>
      cases canon_bo he (he.isVal_iff.mpr (.derefShare (.shareValH _ (.refVal hwh0)))) with
      | derefShare hsub hs' hw =>
        obtain ⟨ℓ, vm, wh0', hmEq, hhEq, hm, _, _⟩ :=
          canon_share_ref_live (fun α hα => hall α (hsub α hα)) hs'
        injection hhEq with hwh; subst wh0'; subst hmEq
        exact ⟨M, _, W, R, Hacc, [], .exeDerefShare hm, .noop_refl .., by simpa using HistEquiv.refl Hacc,
          step_exeDerefShare hall hin hok hsub hm hs' hw⟩
    | exeReadMutH hwh0 =>
      cases canon_bo he (he.isVal_iff.mpr (.readMut (.mutValH _ _ (.refVal hwh0)))) with
      | readMut hbt hsub hb hw =>
        obtain ⟨ℓ, vm, wh0', hmEq, hhEq, hm, _, _, _⟩ :=
          canon_mut_ref_live (fun α hα => hall α (hsub α hα)) hb
        injection hhEq with hwh; subst wh0'; subst hmEq
        obtain ⟨_, hbo'⟩ := step_exeReadMut hall hin hok hbt hsub hm hb hw
        exact ⟨M, _, W, R, Hacc, [], .exeReadMut hm, .noop_refl .., by simpa using HistEquiv.refl Hacc, hbo'⟩
    | exeUpdateRefH hwh0 hcv =>
      have hvhNew : IsVal _ := Expr.toCellVal?_eq_some hcv ▸ CellVal.toExpr_isVal _
      cases canon_bo he (he.isVal_iff.mpr (.updateRef (.mutValH _ _ (.refVal hwh0)) hvhNew)) with
      | updateRef hd hw hsub hb hw1 hvmNew _ e2 =>
        obtain ⟨ℓ, vmOld, wh0', hmEq, hhEq, hm, _, _, _⟩ :=
          canon_mut_ref_live (fun α hα => hall α (hsub α hα)) hb
        injection hhEq with hwh; subst wh0'; subst hmEq
        obtain ⟨W', R', _, hbo', heStep⟩ :=
          step_exeUpdateRef hwf hall hin hok hd hw hsub hb hw1 hvmNew e2 hm hcv
        exact ⟨M.update ℓ _, _, W', R', _, _, .exeUpdateRef hvmNew hm, heStep, HistEquiv.refl _, hbo'⟩
  | .bind (R₁ := R₁) (R₂ := R₂) (R_out := R_out) hd hw hinM hokM h1 h2 =>
    have ih1 := boAssoc_sim_hist_aux h1
    intro hfin hwf hlhv hall hnlL eh' hs
    cases hs with
    | bindContHStep s =>
      have hnl1 : ∀ γ ∈ L, ¬R₁.liveLifs γ := fun γ hγ h => hnlL γ hγ (hw.live γ (Or.inl h))
      have hnl2 : ∀ γ ∈ L, ¬R₂.liveLifs γ := fun γ hγ h => hnlL γ hγ (hw.live γ (Or.inr h))
      obtain ⟨M', em1', W', R1', Hcur', Δ, hst, he1, heq1, h1'⟩ := ih1 hfin hwf hlhv hall hnl1 _ s
      obtain ⟨R2', hd', h2', heU⟩ := he1.frame_expr hwf hd hnl2 h2
      have heW := heU.weak_in hw
      have heOut := heW.add_hist_live
      exact ⟨M', .bindCont em1' _, W', _, _ ++ Hcur', Δ, .bindContStep hst, heOut,
        by rw [List.append_assoc]; exact HistEquiv.append_left _ heq1,
        .bind hd' (weak_add_hist_live R_out (Res.union R1' R2')) (hinM.mono fun _ => Or.inl)
          (heW.pres_histOk hwf (fun _ => Or.inl) (fun _ => Or.inl) hokM) h1' h2'⟩
    | bindContHDone _ =>
      obtain ⟨vm, hme1, hHeq, hvm, _, _, _, _⟩ := h1.inv_doneH
      subst hme1; subst hHeq
      obtain ⟨vh', heh1, _, hbo'⟩ := step_bindContDone_helper hd hw hinM hokM h1 h2
      injection heh1 with _ hvhEq; subst vh'
      exact ⟨M, _, W, R_out, _, [], .bindContDone hvm, .noop_refl .., by simpa using HistEquiv.refl _, hbo'⟩
  | .sexec (β := β) (R := R₀) (R_out := R_out) hl heq hnl hw hinM hokM h1 =>
    have ih1 := boAssoc_sim_hist_aux h1
    intro hfin hwf hlhv hall hnlL eh' hs
    cases hs with
    | sexecContHStep s =>
      have hall' : W.allLive (β :: L) := fun γ hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨_, _, hl⟩
        · exact hall γ hm'
      have hnl' : ∀ γ ∈ β :: L, ¬R₀.liveLifs γ := fun γ hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hnl
        · exact fun h => hnlL γ hm' (hw.live γ (Or.inr h))
      obtain ⟨M', em1', W', R1', Hcur', Δ, hst, he1, heq1, h1'⟩ := ih1 hfin hwf hlhv hall' hnl' _ s
      obtain ⟨hnl1', hl', hePop⟩ := he1.pop_live hl hnl
      have heW := hePop.weak_in hw
      have heOut := heW.add_hist_live
      have heq' : HistEquiv (_ ++ Δ) (_ ++ Hcur') :=
        (heq.append_right Δ).trans (by rw [List.append_assoc]; exact HistEquiv.append_left _ heq1)
      exact ⟨M', .sexecCont _ em1', W', _, _ ++ Hcur', Δ, .sexecContStep hst, heOut,
        by rw [List.append_assoc]; exact HistEquiv.append_left _ heq1,
        .sexec hl' heq' hnl1' (weak_add_hist_live R_out (Res.addLive _ R1'))
          (hinM.mono fun _ => Or.inl)
          (heW.pres_histOk hwf (fun _ => Or.inl) (fun _ => Or.inl) hokM) h1'⟩
    | sexecContHDone _ =>
      obtain ⟨vm, hme1, hHeq, hvm, hvh, hinC, hokC, hv⟩ := h1.inv_doneH
      simp only [List.nil_append] at hHeq; subst hme1; subst hHeq
      exact ⟨M, _, W, R_out, _, [], .sexecContDone hvm, .noop_refl .., by simpa using HistEquiv.refl _,
        step_sexecContDone hwf hl heq hnl hw hinM hokM hvm hvh hinC hokC hv⟩
  | .par (R₁ := R₁) (R₂ := R₂) (R_out := R_out) (Hmid := Hmid) (H₁ := H₁) (H₂ := H₂) hd hw hinM hokM h1 h2 =>
    have ih1 := boAssoc_sim_hist_aux h1; have ih2 := boAssoc_sim_hist_aux h2
    intro hfin hwf hlhv hall hnlL eh' hs
    have hnl1 : ∀ γ ∈ L, ¬R₁.liveLifs γ := fun γ hγ h => hnlL γ hγ (hw.live γ (Or.inl h))
    have hnl2 : ∀ γ ∈ L, ¬R₂.liveLifs γ := fun γ hγ h => hnlL γ hγ (hw.live γ (Or.inr h))
    cases hs with
    | parBOContHL s =>
      obtain ⟨M', em1', W', R1', H1', Δ, hst, he1, heq1, h1'⟩ := ih1 hfin hwf hlhv hall hnl1 _ s
      obtain ⟨R2', hd', h2', heU⟩ := he1.frame_bo hwf hall hd hnl2 h2
      have hind : IndepHist Δ H₂ := indepHist_of_pathDisj he1.delta_in_mutPaths h2.histIn hd.histMutR.symm
      have heW := heU.weak_in hw
      have heOut := heW.add_hist_live
      have heqAll : HistEquiv ((Hmid ++ (H₁ ++ H₂)) ++ Δ) (Hmid ++ (H1' ++ H₂)) := by
        have hswap := (HistEquiv.par_insert_left Hmid H₁ H₂ Δ hind).symm
        have h1step : HistEquiv (Hmid ++ (H₁ ++ Δ) ++ H₂) (Hmid ++ H1' ++ H₂) :=
          (HistEquiv.append_left Hmid heq1).append_right H₂
        have htr := hswap.trans h1step
        simpa only [List.append_assoc] using htr
      exact ⟨M', .parBOCont em1' _, W', _, Hmid ++ (H1' ++ H₂), Δ, .parBOContL hst, heOut, heqAll,
        .par hd' (weak_add_hist_live R_out (Res.union R1' R2')) (hinM.mono fun _ => Or.inl)
          (heW.pres_histOk hwf (fun _ => Or.inl) (fun _ => Or.inl) hokM) h1' h2'⟩
    | parBOContHR s =>
      obtain ⟨M', em2', W', R2', H2', Δ, hst, he2, heq2, h2'⟩ := ih2 hfin hwf hlhv hall hnl2 _ s
      obtain ⟨R1', hd', h1', heU⟩ := he2.frame_bo_right hwf hall hd hnl1 h1
      have heW := heU.weak_in hw
      have heOut := heW.add_hist_live
      have heqAll : HistEquiv ((Hmid ++ (H₁ ++ H₂)) ++ Δ) (Hmid ++ (H₁ ++ H2')) := by
        simp only [List.append_assoc]
        exact HistEquiv.append_left Hmid (HistEquiv.append_left H₁ heq2)
      exact ⟨M', .parBOCont _ em2', W', _, Hmid ++ (H₁ ++ H2'), Δ, .parBOContR hst, heOut, heqAll,
        .par hd' (weak_add_hist_live R_out (Res.union R1' R2')) (hinM.mono fun _ => Or.inl)
          (heW.pres_histOk hwf (fun _ => Or.inl) (fun _ => Or.inl) hokM) h1' h2'⟩
    | parBOContHDone _ _ =>
      obtain ⟨v1m, hme1, hH1, hvm1, _, _, _, _⟩ := h1.inv_doneH
      obtain ⟨v2m, hme2, hH2, hvm2, _, _, _, _⟩ := h2.inv_doneH
      simp only [List.nil_append] at hH1 hH2; subst hme1 hme2 hH1 hH2
      obtain ⟨v1h', v2h', heh1, heh2, _, _, hbo'⟩ := step_parBOContDone_helper hd hw hinM hokM h1 h2
      injection heh1 with _ hv1; injection heh2 with _ hv2; subst v1h' v2h'
      exact ⟨M, _, W, R_out, _, [], .parBOContDone hvm1 hvm2, .noop_refl .., by simpa using HistEquiv.refl _, hbo'⟩

end

/-! ### Theorem 5.5 (Bisimulation) and Corollaries 5.6 & 5.8 (Behavioral Equivalence & Uniqueness) -/

/-- **Theorem 5.5 (Safety Ensures Bisimulation)**: every associated pair of mutative
and history configurations simulates every single step in BOTH directions while preserving `Assoc`. -/
theorem assoc_bisimulation {T : Ty} {Gm : MutConfig} {Gh : HistConfig}
    (ha : Assoc T Gm Gh) :
    (∀ Gm', MutStep Gm Gm' → ∃ Gh', HistStep Gh Gh' ∧ Assoc T Gm' Gh') ∧
    (∀ Gh', HistStep Gh Gh' → ∃ Gm', MutStep Gm Gm' ∧ Assoc T Gm' Gh') := by
  obtain ⟨W, R, hfin, hwf, hlhv, hpart, hfut, hea⟩ := ha
  constructor
  · intro ⟨M', em'⟩ hs
    obtain ⟨eh', W', R', hst, he, hea'⟩ := exprAssoc_sim_mut_aux hea rfl hwf hlhv M' em' hs
    obtain ⟨hfin', hwf', hlhv', hpart', hfut'⟩ := he.top_assoc hfin hwf hlhv hpart hfut
    exact ⟨eh', hst, W', R', hfin', hwf', hlhv', hpart', hfut', hea'⟩
  · intro eh' hs
    obtain ⟨M', em', W', R', hst, he, hea'⟩ := exprAssoc_sim_hist_aux hea rfl hfin hwf hlhv eh' hs
    obtain ⟨hfin', hwf', hlhv', hpart', hfut'⟩ := he.top_assoc hfin hwf hlhv hpart hfut
    exact ⟨⟨M', em'⟩, hst, W', R', hfin', hwf', hlhv', hpart', hfut', hea'⟩

/-- Multi-step forward preservation of `Assoc` along `MutSteps`. -/
theorem assoc_preservation_mut {T : Ty} {Gm Gm' : MutConfig} {Gh : HistConfig}
    (ha : Assoc T Gm Gh) (hsteps : MutSteps Gm Gm') :
    ∃ Gh', HistSteps Gh Gh' ∧ Assoc T Gm' Gh' := by
  induction hsteps generalizing Gh with
  | refl => exact ⟨Gh, .refl _, ha⟩
  | step s _ ih =>
    obtain ⟨Gh1, hs1, ha1⟩ := (assoc_bisimulation ha).1 _ s
    obtain ⟨Gh', hrest, ha'⟩ := ih ha1
    exact ⟨Gh', .step hs1 hrest, ha'⟩

/-- Multi-step backward preservation of `Assoc` along `HistSteps`. -/
theorem assoc_preservation_hist {T : Ty} {Gm : MutConfig} {Gh Gh' : HistConfig}
    (ha : Assoc T Gm Gh) (hsteps : HistSteps Gh Gh') :
    ∃ Gm', MutSteps Gm Gm' ∧ Assoc T Gm' Gh' := by
  induction hsteps generalizing Gm with
  | refl => exact ⟨Gm, .refl _, ha⟩
  | step s _ ih =>
    obtain ⟨Gm1, hs1, ha1⟩ := (assoc_bisimulation ha).2 _ s
    obtain ⟨Gm', hrest, ha'⟩ := ih ha1
    exact ⟨Gm', .step hs1 hrest, ha'⟩

/-- Associated terminal values at any `BaseTy` are syntactically identical. -/
theorem assoc_baseTy_val_eq {T : Ty} {Gm : MutConfig} {Gh : HistConfig}
    (hbt : BaseTy T) (ha : Assoc T Gm Gh) (hv : IsVal Gm.expr) :
    Gm.expr = Gh ∧ IsVal Gh := by
  obtain ⟨W, R, _, _, _, _, _, hea⟩ := ha
  have hct : CellTy T := by cases hbt with | unit => exact .unit | nat => exact .nat | bool => exact .bool
  obtain ⟨hca, _, _⟩ := val_cellAssoc hct hea hv
  exact ⟨hca.toSkel.baseTy_eq hbt, hea.isVal_iff.mp hv⟩

/-- Associated terminal values at any `CellTy` without `Ref` (i.e., `BaseTy` or nested pairs of `BaseTy`)
are syntactically identical. -/
inductive PureDataTy : Ty → Prop where
  | unit : PureDataTy .unit
  | nat : PureDataTy .nat
  | bool : PureDataTy .bool
  | pair {T₁ T₂ : Ty} : PureDataTy T₁ → PureDataTy T₂ → PureDataTy (.pair T₁ T₂)

theorem PureDataTy.toCellTy {T : Ty} (h : PureDataTy T) : CellTy T := by
  induction h with
  | unit => exact .unit
  | nat => exact .nat
  | bool => exact .bool
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2

theorem PureDataTy.toOwnFree {T : Ty} (h : PureDataTy T) : OwnFree T := by
  induction h with
  | unit => exact .unit
  | nat => exact .nat
  | bool => exact .bool
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2

theorem SkelAssoc.pureData_eq {vm vh T} (hp : PureDataTy T) (h : SkelAssoc vm vh T) : vm = vh := by
  induction hp generalizing vm vh with
  | unit | nat | bool => cases h; rfl
  | pair _ _ ih1 ih2 => cases h with | pair h1 h2 => rw [ih1 h1, ih2 h2]

theorem assoc_pureData_val_eq {T : Ty} {Gm : MutConfig} {Gh : HistConfig}
    (hp : PureDataTy T) (ha : Assoc T Gm Gh) (hv : IsVal Gm.expr) :
    Gm.expr = Gh ∧ IsVal Gh := by
  obtain ⟨W, R, _, _, _, _, _, hea⟩ := ha
  obtain ⟨hca, _, _⟩ := val_cellAssoc hp.toCellTy hea hv
  exact ⟨hca.toSkel.pureData_eq hp, hea.isVal_iff.mp hv⟩

/-- **Corollary 5.6 (Equivalence of Mutative and Pure History Evaluation)**:
for every closed well-typed program of pure data type (`Unit`, `Nat`, `Bool`, or nested pairs thereof),
mutative execution reaches a value `v` (necessarily with empty heap) if and only if
pure history execution reaches the exact same value `v`. -/
theorem mut_iff_hist_value {e v : Expr} {T : Ty}
    (ht : HasType [] e T) (hp : PureDataTy T) (hv : IsVal v) :
    (∃ M, MutSteps (MutConfig.init e) ⟨M, v⟩) ↔ HistSteps (HistConfig.init e) v := by
  have ha0 := typed_implies_assoc ht
  constructor
  · rintro ⟨M, hmut⟩
    obtain ⟨Gh', hhist, ha'⟩ := assoc_preservation_mut ha0 hmut
    obtain ⟨heq, _⟩ := assoc_pureData_val_eq hp ha' hv
    dsimp only at heq
    exact heq ▸ hhist
  · intro hhist
    obtain ⟨⟨M, vm⟩, hmut, ha'⟩ := assoc_preservation_hist ha0 hhist
    obtain ⟨W, R, hfin, hwf, hlhv, hpart, hfut, hea'⟩ := ha'
    have hvm : IsVal vm := hea'.isVal_iff.mpr hv
    obtain ⟨heq, _⟩ := assoc_pureData_val_eq hp ⟨W, R, hfin, hwf, hlhv, hpart, hfut, hea'⟩ hvm
    dsimp only at heq
    exact ⟨M, heq ▸ hmut⟩

private noncomputable def liftMutSeq {T : Ty} {e : Expr} {seq : Nat → MutConfig}
    (ha0 : Assoc T (MutConfig.init e) (HistConfig.init e))
    (h0 : seq 0 = MutConfig.init e)
    (hstep : ∀ i, MutStep (seq i) (seq (i + 1))) :
    (i : Nat) → { g : HistConfig // Assoc T (seq i) g }
  | 0 => ⟨HistConfig.init e, h0 ▸ ha0⟩
  | i + 1 =>
    let prev := liftMutSeq ha0 h0 hstep i
    let hnext := (assoc_bisimulation prev.2).1 _ (hstep i)
    ⟨Classical.choose hnext, (Classical.choose_spec hnext).2⟩

/-- **Corollary 5.8 (Behavioral Uniqueness & Leak Freedom of Mutative Execution)**:
despite nondeterministic parallel scheduling (`par`, `parBO`) and arbitrary fresh-address allocation
(`newRef`), every closed well-typed program of pure data type has:
1. a unique terminal value across all mutative schedules,
2. exact empty heap (`M = Heap.empty`) upon every termination, and
3. no infinite mutative execution whenever any schedule terminates. -/
theorem mut_behavior_unique {e : Expr} {T : Ty}
    (ht : HasType [] e T) (hp : PureDataTy T) :
    (∀ Gm₁ Gm₂, MutSteps (MutConfig.init e) Gm₁ → MutSteps (MutConfig.init e) Gm₂ →
      IsVal Gm₁.expr → IsVal Gm₂.expr →
      Gm₁.expr = Gm₂.expr ∧ Gm₁.heap = Heap.empty ∧ Gm₂.heap = Heap.empty) ∧
    (∀ Gm, MutSteps (MutConfig.init e) Gm → IsVal Gm.expr →
      ∀ seq : Nat → MutConfig, seq 0 = MutConfig.init e →
      (∀ i, MutStep (seq i) (seq (i + 1))) → False) := by
  have ha0 := typed_implies_assoc ht
  constructor
  · intro Gm₁ Gm₂ h1 h2 hv1 hv2
    obtain ⟨Gh₁, hh1, ha1⟩ := assoc_preservation_mut ha0 h1
    obtain ⟨Gh₂, hh2, ha2⟩ := assoc_preservation_mut ha0 h2
    obtain ⟨heq1, hvh1⟩ := assoc_pureData_val_eq hp ha1 hv1
    obtain ⟨heq2, hvh2⟩ := assoc_pureData_val_eq hp ha2 hv2
    have hGhEq : Gh₁ = Gh₂ := hist_normal_form_unique hh1 hh2 hvh1 hvh2
    exact ⟨by rw [heq1, hGhEq, ← heq2],
      assoc_terminal_leak_free hp.toOwnFree ha1 hv1,
      assoc_terminal_leak_free hp.toOwnFree ha2 hv2⟩
  · intro Gm hterm hv seq h0 hstep
    obtain ⟨Gh, hhist, ha'⟩ := assoc_preservation_mut ha0 hterm
    obtain ⟨_, hvh⟩ := assoc_pureData_val_eq hp ha' hv
    let hseq : Nat → HistConfig := fun i => (liftMutSeq ha0 h0 hstep i).1
    have hseq0 : hseq 0 = HistConfig.init e := rfl
    have hseqStep : ∀ i, HistStep (hseq i) (hseq (i + 1)) := fun i =>
      (Classical.choose_spec ((assoc_bisimulation (liftMutSeq ha0 h0 hstep i).2).1 _ (hstep i))).1
    exact hist_no_term_and_div hhist hvh hseq hseq0 hseqStep

/-! ## Section 9: Native `SpatialLoans` Bridge (`Borrowing.Geometry BorPath`) -/

/-- Exact path-tree footprint geometry instantiating `Mettapedia.Machines.CMemory.Borrowing.Geometry`
directly on `BorPath` (with zero depth bound): containment is `BorPath.Prefix` and
separation is `BorPath.Indep`. -/
def borPathGeometry : Borrowing.Geometry BorPath where
  contains := BorPath.Prefix
  disjoint := BorPath.Indep
  contains_refl := BorPath.Prefix.refl
  contains_trans := BorPath.Prefix.trans
  disjoint_symm := BorPath.Indep.symm
  disjoint_subregions := fun apart ax by' => (apart.of_prefix_left ax).of_prefix_right by'

instance : DecidableRel borPathGeometry.contains :=
  fun a b => inferInstanceAs (Decidable (BorPath.Prefix a b))

instance : DecidableRel borPathGeometry.disjoint :=
  fun a b => inferInstanceAs (Decidable (BorPath.Indep a b))

/-- Translate a Pure Borrow loan directly into a `CMemory.Borrowing.LoanOf BorPath`. -/
def BorrowLoan.toSpatial (bl : BorrowLoan) : Borrowing.LoanOf BorPath :=
  ⟨bl.loanId, bl.path, bl.mode, bl.ancestors⟩

theorem borrowLoans_toSpatial_ordered {ls : List BorrowLoan} (h : BorrowLoansOrdered ls) :
    Borrowing.OrderedIn (ls.map BorrowLoan.toSpatial) := by
  intro l hmem parent hanc
  rcases List.mem_map.mp hmem with ⟨bl, hbl, rfl⟩
  exact h bl hbl parent hanc

/-- Direct bridge to `CMemory.Borrowing.exclusive_access_disjoint_in`: any two distinct
usable loans in an ordered `BorPath` table where at least one writes must act on
independent borrow paths (`BorPath.Indep x y`). -/
theorem pureBorrow_spatial_exclusive_disjoint {ls : List BorrowLoan}
    (hord : BorrowLoansOrdered ls) {a b : Nat} {x y : BorPath} {writeB : Bool}
    (hne : a ≠ b)
    (ha : Borrowing.AccessIn borPathGeometry (ls.map BorrowLoan.toSpatial) a x true)
    (hb : Borrowing.AccessIn borPathGeometry (ls.map BorrowLoan.toSpatial) b y writeB) :
    BorPath.Indep x y :=
  Borrowing.exclusive_access_disjoint_in borPathGeometry
    (borrowLoans_toSpatial_ordered hord) hne ha hb

/-- Splitting an exclusive parent loan on path `p` into child loans on `p.fst` and `p.snd`
grants simultaneous exclusive write `AccessIn borPathGeometry` to both children. -/
theorem pureBorrow_spatial_split_writable (p : BorPath)
    {idP idL idR : Nat} (hPL : idP < idL) (hPR : idP < idR) :
    let blP : BorrowLoan := ⟨idP, p, .exclusive, []⟩
    let blL : BorrowLoan := ⟨idL, .step p .fst, .exclusive, [idP]⟩
    let blR : BorrowLoan := ⟨idR, .step p .snd, .exclusive, [idP]⟩
    let loans := [blP, blL, blR].map BorrowLoan.toSpatial
    Borrowing.OrderedIn loans ∧
    Borrowing.AccessIn borPathGeometry loans idL (.step p .fst) true ∧
    Borrowing.AccessIn borPathGeometry loans idR (.step p .snd) true := by
  intro blP blL blR loans
  have hdisj : BorPath.Indep (.step p .fst) (.step p .snd) :=
    BorPath.Indep.of_step_ne p (by decide)
  have hord : BorrowLoansOrdered [blP, blL, blR] := by
    intro l hmem anc hanc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · cases hanc
    · simp only [blL, List.mem_singleton] at hanc; subst hanc; exact hPL
    · simp only [blR, List.mem_singleton] at hanc; subst hanc; exact hPR
  refine ⟨borrowLoans_toSpatial_ordered hord, ?_, ?_⟩
  · refine ⟨blL.toSpatial, by simp [loans], rfl, BorPath.Prefix.refl _, fun _ => rfl, ?_⟩
    intro other hmem hne hoverlap
    simp only [loans, List.map, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact Or.inl (by simp [blL, blP, BorrowLoan.toSpatial])
    · exact absurd rfl hne
    · exact absurd hdisj hoverlap
  · refine ⟨blR.toSpatial, by simp [loans], rfl, BorPath.Prefix.refl _, fun _ => rfl, ?_⟩
    intro other hmem hne hoverlap
    simp only [loans, List.map, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact Or.inl (by simp [blR, blP, BorrowLoan.toSpatial])
    · exact absurd hdisj.symm hoverlap
    · exact absurd rfl hne

/-- Two distinct ordered exclusive loans on overlapping paths `p` and `p.fst` cannot
simultaneously hold write `AccessIn borPathGeometry`. -/
theorem pureBorrow_spatial_overlap_refused {ls : List BorrowLoan}
    (hord : BorrowLoansOrdered ls) (p : BorPath) {a b : Nat} (hne : a ≠ b)
    (ha : Borrowing.AccessIn borPathGeometry (ls.map BorrowLoan.toSpatial) a p true)
    (hb : Borrowing.AccessIn borPathGeometry (ls.map BorrowLoan.toSpatial) b (.step p .fst) true) :
    False := by
  have hind : BorPath.Indep p (.step p .fst) :=
    pureBorrow_spatial_exclusive_disjoint hord hne ha hb
  exact hind.1 (.step .fst (.refl p))

/-! ## Section 10: Constructive Positive Controls (4) & Negative Controls (5) -/

namespace Controls

/-! ### Positive Control 1: Pure Borrow Fig. 23
`newRef 3 → borrow → readMut → updateRef (+4) → derefMut → copyVal → endLifetime → reclaim → freeRef → 7`, empty heap. -/

def fig23Prog : Expr :=
  .letIn (.newRef (.nat 3))
    (.withLifetime 0
      (.letPair (.borrow (.var 0) (.var 1))
        (.letPair (.var 0)
          (.letPair
            (.execBO (.var 3)
              (.bindBO (.readMut (.var 1))
                (.letPair (.var 0)
                  (.bindBO (.updateRef (.var 1) (.add (.var 0) (.nat 4)))
                    (.letPair (.var 0) (.derefMut (.var 1)))))))
            (.letIn (.copyVal (.var 0))
              (.letIn (.endLifetime (.var 2))
                (.letIn (.reclaim (.var 4) (.var 0))
                  (.freeRef (.var 0)))))))))

theorem fig23_wellTyped : HasType [] fig23Prog .nat := by
  unfold fig23Prog
  apply HasType.letIn .nil (by simp [introLifs, List.Disjoint])
  · exact .newRef .nat (.nat 3 .nil)
  · apply HasType.withLifetime 0 (by simp [introLifs])
    apply HasType.letPair (.consLeft (.consLeft .nil)) (by simp [introLifs, List.Disjoint])
    · exact .borrow (.consLeft (.consRight .nil)) (by simp [introLifs, List.Disjoint]) (.ref .nat)
        (.var (.zero (.consNone .nil))) (.var (.succNone (.zero .nil)))
    · apply HasType.letPair (.consLeft (.consRight (.consNone (.consNone .nil)))) (by simp [introLifs, List.Disjoint])
      · exact .var (.zero (.consNone (.consNone (.consNone .nil))))
      · apply HasType.letPair
            (.consRight (.consLeft (.consNone (.consLeft (.consNone (.consNone .nil)))))) (by simp [introLifs, List.Disjoint])
        · apply HasType.execBO
              (.consNone (.consRight (.consNone (.consLeft (.consNone (.consNone .nil)))))) (by simp [introLifs, List.Disjoint])
          · exact .var (.succNone (.succNone (.succNone (.zero (.consNone (.consNone .nil))))))
          · apply HasType.bindBO
                (.consNone (.consLeft (.consNone (.consNone (.consNone (.consNone .nil)))))) (by simp [introLifs, List.Disjoint])
            · exact .readMut .nat (fun _ h => h)
                (.var (.succNone (.zero (.consNone (.consNone (.consNone (.consNone .nil)))))))
            · apply HasType.letPair
                  (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))) (by simp [introLifs, List.Disjoint])
              · exact .var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))
              · apply HasType.bindBO
                    (.consLeft (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))) (by simp [introLifs, List.Disjoint])
                · apply HasType.updateRef
                      (.consRight (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))) (by simp [introLifs, List.Disjoint]) (fun _ h => h)
                  · exact .var (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))
                  · apply HasType.add
                        (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))) (by simp [introLifs, List.Disjoint])
                    · exact .var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))
                    · exact .nat 4 (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))
                · apply HasType.letPair
                      (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))) (by simp [introLifs, List.Disjoint])
                  · exact .var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))
                  · exact .derefMut (fun _ h => h)
                      (.var (.succUnr .nat (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))
        · apply HasType.letIn
              (.consLeft (.consRight (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))) (by simp [introLifs, List.Disjoint])
          · exact .copyValMut .nat (.var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))
          · apply HasType.letIn
                (.consRight (.consNone (.consLeft (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))) (by simp [introLifs, List.Disjoint])
            · exact .endLifetime (.var (.succNone (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))
            · apply HasType.letIn
                  (.consLeft (.consRight (.consNone (.consNone (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))) (by simp [introLifs, List.Disjoint])
              · exact .reclaim
                    (.consRight (.consNone (.consNone (.consNone (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))) (by simp [introLifs, List.Disjoint])
                  (.var (.succNone (.succNone (.succNone (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))
                  (.var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))
              · exact .freeRef (.var (.zero (.consNone (.consUnr .nat (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))

theorem fig23_hist_steps : HistSteps (HistConfig.init fig23Prog) (.nat 7) := by
  unfold HistConfig.init fig23Prog
  apply HistSteps.step (.letInStep (.newRefVal (.nat 3)))
  apply HistSteps.step (.letInVal (.refVal (.nat 3))); dsimp only [subst]
  apply HistSteps.step .withLifetimeStep; dsimp only [subst]
  apply HistSteps.step (.letPairStep (.borrowVal (.refVal (.nat 3))))
  apply HistSteps.step (.letPairVal (.nowTokH 0 [] 1) (.pair (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 3))) (.lendValH ⟨0, 0⟩ 0 (.refVal (.nat 3))))); dsimp only [subst]
  apply HistSteps.step (.letPairVal (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 3))) (.lendValH ⟨0, 0⟩ 0 (.refVal (.nat 3)))); dsimp only [subst]
  apply HistSteps.step (.letPairStep (.execBOStart (.bindBO _ (.readMut (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 3)))))))
  apply HistSteps.step (.letPairStep (.execContHStep (.exeBindH (.readMut (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 3)))))))
  apply HistSteps.step (.letPairStep (.execContHStep (.bindContHStep (.exeReadMutH (.nat 3)))))
  apply HistSteps.step (.letPairStep (.execContHStep (.bindContHDone (.pair (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 3))) (.nat 3))))); dsimp only [subst]
  apply HistSteps.step (.letPairStep (.execContHStep (.exeBOHStep (.letPairVal (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 3))) (.nat 3))))); dsimp only [subst]
  apply HistSteps.step (.letPairStep (.execContHStep (.exeBOHStep (.bindBOStep (.updateRefR (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 3))) .addVal)))))
  apply HistSteps.step (.letPairStep (.execContHStep (.exeBindH (.updateRef (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 3))) (.nat 7)))))
  apply HistSteps.step (.letPairStep (.execContHStep (.bindContHStep (.exeUpdateRefH (.nat 3) (cvNew := .nat 7) rfl))))
  apply HistSteps.step (.letPairStep (.execContHStep (.bindContHDone (.pair (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 7))) (.nat 3))))); dsimp only [subst]
  apply HistSteps.step (.letPairStep (.execContHStep (.exeBOHStep (.letPairVal (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 7))) (.nat 3))))); dsimp only [subst]
  apply HistSteps.step (.letPairStep (.execContHStep (.exeDerefMutH (.nat 7))))
  apply HistSteps.step (.letPairStep (.execContHDone (.mutValH [.step (.base ⟨0, 0⟩) .deref] [0] (.nat 7))))
  apply HistSteps.step (.letPairVal (.nowTokH 0 [(.base ⟨0, 0⟩, .nat 7)] 1) (.mutValH [.step (.base ⟨0, 0⟩) .deref] [0] (.nat 7))); dsimp only [subst]
  apply HistSteps.step (.letInStep (.copyValMut (.nat 7)))
  apply HistSteps.step (.letInVal (.nat 7)); dsimp only [subst]
  apply HistSteps.step (.letInStep .endLifetimeVal)
  apply HistSteps.step (.letInVal (.endTokH 0 [(.base ⟨0, 0⟩, .nat 7)])); dsimp only [subst]
  apply HistSteps.step (.letInStep (.reclaimVal (.refVal (.nat 3))))
  change HistSteps (.letIn (.refVal (.nat 7)) (.freeRef (.var 0))) (.nat 7)
  apply HistSteps.step (.letInVal (.refVal (.nat 7))); dsimp only [subst]
  exact HistSteps.single (.freeRefVal (.nat 7))

theorem fig23_mut_converges_leak_free :
    MutSteps (MutConfig.init fig23Prog) ⟨Heap.empty, .nat 7⟩ ∧
    (∀ Gm, MutSteps (MutConfig.init fig23Prog) Gm → IsVal Gm.expr →
      Gm.expr = .nat 7 ∧ Gm.heap = Heap.empty) := by
  obtain ⟨M, hmut⟩ := (mut_iff_hist_value fig23_wellTyped .nat (.nat 7)).mpr fig23_hist_steps
  have huniq := (mut_behavior_unique fig23_wellTyped .nat).1
  have hM : M = Heap.empty := (huniq ⟨M, .nat 7⟩ ⟨M, .nat 7⟩ hmut hmut (.nat 7) (.nat 7)).2.1
  subst hM
  refine ⟨hmut, fun Gm hGm hv => ?_⟩
  have h := huniq Gm ⟨Heap.empty, .nat 7⟩ hGm hmut hv (.nat 7)
  exact ⟨h.1, h.2.1⟩

/-! ### Positive Control 2: Parallel Split-Borrow Non-Trivial Diamond
`(10, 20)` split into `p.0` and `p.1`, mutated in parallel in BOTH orders through distinct
intermediate states `G₁ ≠ G₂` rejoining at `G₊`, converging to `(11, 22)` + empty heap. -/

def parSplitProg : Expr :=
  .letIn (.pair (.newRef (.nat 10)) (.newRef (.nat 20)))
    (.withLifetime 0
      (.letPair (.borrow (.var 0) (.var 1))
        (.letPair (.var 0)
          (.letPair (.splitMut (.var 1))
            (.letPair
              (.execBO (.var 5)
                (.parBO (.updateRef (.var 1) (.nat 11)) (.updateRef (.var 0) (.nat 22))))
              (.letPair (.var 0)
                (.letPair (.var 1)
                  (.letIn (.dropMut (.var 1))
                    (.letPair (.var 3)
                      (.letIn (.dropMut (.var 1))
                        (.letIn (.endLifetime (.var 9))
                          (.letPair (.reclaim (.var 13) (.var 0))
                            (.pair (.freeRef (.var 1)) (.freeRef (.var 0)))))))))))))))

theorem parSplit_wellTyped : HasType [] parSplitProg (.pair .nat .nat) := by
  unfold parSplitProg
  apply HasType.letIn .nil (by simp [introLifs, List.Disjoint])
  · apply HasType.pair .nil (by simp [introLifs, List.Disjoint])
    · exact .newRef .nat (.nat 10 .nil)
    · exact .newRef .nat (.nat 20 .nil)
  · apply HasType.withLifetime 0 (by simp [introLifs])
    apply HasType.letPair (.consLeft (.consLeft .nil)) (by simp [introLifs, List.Disjoint])
    · exact .borrow (.consLeft (.consRight .nil)) (by simp [introLifs, List.Disjoint]) (.pair (.ref .nat) (.ref .nat))
        (.var (.zero (.consNone .nil))) (.var (.succNone (.zero .nil)))
    · apply HasType.letPair (.consLeft (.consRight (.consNone (.consNone .nil)))) (by simp [introLifs, List.Disjoint])
      · exact .var (.zero (.consNone (.consNone (.consNone .nil))))
      · apply HasType.letPair
            (.consRight (.consLeft (.consNone (.consRight (.consNone (.consNone .nil)))))) (by simp [introLifs, List.Disjoint])
        · exact .splitMut (.var (.succNone (.zero (.consNone (.consNone (.consNone (.consNone .nil)))))))
        · apply HasType.letPair
              (.consLeft (.consLeft (.consRight (.consNone (.consNone (.consLeft (.consNone (.consNone .nil)))))))) (by simp [introLifs, List.Disjoint])
          · apply HasType.execBO
                (.consRight (.consRight (.consNone (.consNone (.consNone (.consLeft (.consNone (.consNone .nil)))))))) (by simp [introLifs, List.Disjoint])
            · exact .var (.succNone (.succNone (.succNone (.succNone (.succNone (.zero (.consNone (.consNone .nil))))))))
            · apply HasType.parBO
                  (.consRight (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))) (by simp [introLifs, List.Disjoint])
              · apply HasType.updateRef
                    (.consNone (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))) (by simp [introLifs, List.Disjoint]) (fun _ h => h)
                · exact .var (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))
                · exact .nat 11 (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))
              · apply HasType.updateRef
                    (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))) (by simp [introLifs, List.Disjoint]) (fun _ h => h)
                · exact .var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))
                · exact .nat 22 (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))
          · apply HasType.letPair
                (.consLeft (.consRight (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))) (by simp [introLifs, List.Disjoint])
            · exact .var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))
            · apply HasType.letPair
                  (.consRight (.consLeft (.consNone (.consRight (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))) (by simp [introLifs, List.Disjoint])
              · exact .var (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))
              · apply HasType.letIn
                    (.consRight (.consLeft (.consRight (.consNone (.consNone (.consRight (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))) (by simp [introLifs, List.Disjoint])
                · exact .dropMut (.var (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))
                · apply HasType.letPair
                      (.consRight (.consRight (.consNone (.consLeft (.consNone (.consNone (.consRight (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))) (by simp [introLifs, List.Disjoint])
                  · exact .var (.succNone (.succNone (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))
                  · apply HasType.letIn
                        (.consRight (.consLeft (.consRight (.consRight (.consNone (.consNone (.consNone (.consNone (.consRight (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))) (by simp [introLifs, List.Disjoint])
                    · exact .dropMut (.var (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))
                    · apply HasType.letIn
                          (.consRight (.consRight (.consNone (.consRight (.consRight (.consNone (.consNone (.consNone (.consNone (.consLeft (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))))) (by simp [introLifs, List.Disjoint])
                      · exact .endLifetime (.var (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))))))
                      · apply HasType.letPair
                            (.consLeft (.consRight (.consRight (.consNone (.consRight (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))) (by simp [introLifs, List.Disjoint])
                        · exact .reclaim
                              (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))) (by simp [introLifs, List.Disjoint])
                            (.var (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))
                            (.var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))
                        · apply HasType.pair
                              (.consRight (.consLeft (.consNone (.consRight (.consRight (.consNone (.consRight (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))) (by simp [introLifs, List.Disjoint])
                          · exact .freeRef (.var (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))))
                          · exact .freeRef (.var (.zero (.consNone (.consNone (.consUnr .unit (.consUnr .nat (.consNone (.consUnr .unit (.consUnr .nat (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))))

/-- Explicit non-trivial parallel diamond witness in `HistStep`:
two distinct single-step branches (`G₁ ≠ G₂`) executing `p.0 := 11` vs `p.1 := 22`
in opposite orders and rejoining in one step at `G₊`, plus order-invariant history `restore`. -/
theorem parSplit_hist_diamond :
    let δ : BorId := ⟨0, 0⟩
    let p0 : BorPath := .step (.base δ) .fst
    let p1 : BorPath := .step (.base δ) .snd
    let G : HistConfig :=
      .parBOContH []
        (.exeBOH [] (.updateRef (.mutValH [p0] [0] (.refVal (.nat 10))) (.nat 11)))
        (.exeBOH [] (.updateRef (.mutValH [p1] [0] (.refVal (.nat 20))) (.nat 22)))
    let G₁ : HistConfig :=
      .parBOContH []
        (.doneValH [(p0, .nat 11)] (.pair (.mutValH [p0] [0] (.refVal (.nat 11))) (.nat 10)))
        (.exeBOH [] (.updateRef (.mutValH [p1] [0] (.refVal (.nat 20))) (.nat 22)))
    let G₂ : HistConfig :=
      .parBOContH []
        (.exeBOH [] (.updateRef (.mutValH [p0] [0] (.refVal (.nat 10))) (.nat 11)))
        (.doneValH [(p1, .nat 22)] (.pair (.mutValH [p1] [0] (.refVal (.nat 22))) (.nat 20)))
    let Gjoin : HistConfig :=
      .parBOContH []
        (.doneValH [(p0, .nat 11)] (.pair (.mutValH [p0] [0] (.refVal (.nat 11))) (.nat 10)))
        (.doneValH [(p1, .nat 22)] (.pair (.mutValH [p1] [0] (.refVal (.nat 22))) (.nat 20)))
    HistStep G G₁ ∧ HistStep G G₂ ∧ G₁ ≠ G₂ ∧ HistStep G₁ Gjoin ∧ HistStep G₂ Gjoin ∧
    restore [(p0, .nat 11), (p1, .nat 22)] (.base δ) (.pair (.refVal (.nat 10)) (.refVal (.nat 20))) =
      .pair (.refVal (.nat 11)) (.refVal (.nat 22)) ∧
    restore [(p1, .nat 22), (p0, .nat 11)] (.base δ) (.pair (.refVal (.nat 10)) (.refVal (.nat 20))) =
      .pair (.refVal (.nat 11)) (.refVal (.nat 22)) := by
  refine ⟨.parBOContHL (.exeUpdateRefH (.nat 10) (cvNew := .nat 11) rfl),
    .parBOContHR (.exeUpdateRefH (.nat 20) (cvNew := .nat 22) rfl),
    (fun h => by cases h),
    .parBOContHR (.exeUpdateRefH (.nat 20) (cvNew := .nat 22) rfl),
    .parBOContHL (.exeUpdateRefH (.nat 10) (cvNew := .nat 11) rfl),
    rfl, rfl⟩

/-- Explicit non-trivial parallel diamond in `MutStep`: mutating `ℓ₀ := 11` and `ℓ₁ := 22`
in BOTH orders passes through distinct intermediate configurations `Gm₁ ≠ Gm₂` and rejoins
at identical expression and pointwise identical heap (`11` at `0`, `22` at `1`). -/
theorem parSplit_mut_both_orders :
    let M₀ : Heap := (Heap.empty.update 0 (.nat 10)).update 1 (.nat 20)
    let eMid : Expr :=
      .parBOCont
        (.exeBO (.updateRef (.mutVal [0] (.refLoc 0)) (.nat 11)))
        (.exeBO (.updateRef (.mutVal [0] (.refLoc 1)) (.nat 22)))
    let eLeft : Expr :=
      .parBOCont
        (.doneVal (.pair (.mutVal [0] (.refLoc 0)) (.nat 10)))
        (.exeBO (.updateRef (.mutVal [0] (.refLoc 1)) (.nat 22)))
    let eRight : Expr :=
      .parBOCont
        (.exeBO (.updateRef (.mutVal [0] (.refLoc 0)) (.nat 11)))
        (.doneVal (.pair (.mutVal [0] (.refLoc 1)) (.nat 20)))
    let eJoin : Expr :=
      .parBOCont
        (.doneVal (.pair (.mutVal [0] (.refLoc 0)) (.nat 10)))
        (.doneVal (.pair (.mutVal [0] (.refLoc 1)) (.nat 20)))
    let M_L : Heap := M₀.update 0 (.nat 11)
    let M_R : Heap := M₀.update 1 (.nat 22)
    let M_LR : Heap := M_L.update 1 (.nat 22)
    let M_RL : Heap := M_R.update 0 (.nat 11)
    MutStep ⟨M₀, eMid⟩ ⟨M_L, eLeft⟩ ∧
    MutStep ⟨M₀, eMid⟩ ⟨M_R, eRight⟩ ∧
    eLeft ≠ eRight ∧
    MutStep ⟨M_L, eLeft⟩ ⟨M_LR, eJoin⟩ ∧
    MutStep ⟨M_R, eRight⟩ ⟨M_RL, eJoin⟩ ∧
    (∀ k, M_LR k = M_RL k) ∧
    M_LR 0 = some (.nat 11) ∧ M_LR 1 = some (.nat 22) := by
  refine ⟨.parBOContL (.exeUpdateRef (.nat 11) (by simp [Heap.update])),
    .parBOContR (.exeUpdateRef (.nat 22) (by simp [Heap.update])),
    (fun h => by cases h),
    .parBOContR (.exeUpdateRef (.nat 22) (by simp [Heap.update])),
    .parBOContL (.exeUpdateRef (.nat 11) (by simp [Heap.update])),
    (fun k => by
      by_cases h0 : k = 0
      · subst h0; simp [Heap.update]
      · by_cases h1 : k = 1
        · subst h1; simp [Heap.update]
        · simp [Heap.update, h0, h1]),
    (by simp [Heap.update]), (by simp [Heap.update])⟩

theorem parSplit_hist_steps :
    HistSteps (HistConfig.init parSplitProg) (.pair (.nat 11) (.nat 22)) := by
  unfold HistConfig.init parSplitProg
  apply HistSteps.step (.letInStep (.pairL (.newRefVal (.nat 10))))
  apply HistSteps.step (.letInStep (.pairR (.refVal (.nat 10)) (.newRefVal (.nat 20))))
  apply HistSteps.step (.letInVal (.pair (.refVal (.nat 10)) (.refVal (.nat 20)))); dsimp only [subst]
  apply HistSteps.step .withLifetimeStep; dsimp only [subst]
  apply HistSteps.step (.letPairStep (.borrowVal (.pair (.refVal (.nat 10)) (.refVal (.nat 20)))))
  apply HistSteps.step (.letPairVal (.nowTokH 0 [] 1) (.pair (.mutValH [.base ⟨0, 0⟩] [0] (.pair (.refVal (.nat 10)) (.refVal (.nat 20)))) (.lendValH ⟨0, 0⟩ 0 (.pair (.refVal (.nat 10)) (.refVal (.nat 20)))))); dsimp only [subst]
  apply HistSteps.step (.letPairVal (.mutValH [.base ⟨0, 0⟩] [0] (.pair (.refVal (.nat 10)) (.refVal (.nat 20)))) (.lendValH ⟨0, 0⟩ 0 (.pair (.refVal (.nat 10)) (.refVal (.nat 20))))); dsimp only [subst]
  apply HistSteps.step (.letPairStep (.splitMutVal (.refVal (.nat 10)) (.refVal (.nat 20))))
  apply HistSteps.step (.letPairVal (.mutValH [.step (.base ⟨0, 0⟩) .fst] [0] (.refVal (.nat 10))) (.mutValH [.step (.base ⟨0, 0⟩) .snd] [0] (.refVal (.nat 20)))); dsimp only [subst]
  apply HistSteps.step (.letPairStep (.execBOStart (.parBO (.updateRef (.mutValH [.step (.base ⟨0, 0⟩) .fst] [0] (.refVal (.nat 10))) (.nat 11)) (.updateRef (.mutValH [.step (.base ⟨0, 0⟩) .snd] [0] (.refVal (.nat 20))) (.nat 22)))))
  apply HistSteps.step (.letPairStep (.execContHStep (.exeParH (.updateRef (.mutValH [.step (.base ⟨0, 0⟩) .fst] [0] (.refVal (.nat 10))) (.nat 11)) (.updateRef (.mutValH [.step (.base ⟨0, 0⟩) .snd] [0] (.refVal (.nat 20))) (.nat 22)))))
  apply HistSteps.step (.letPairStep (.execContHStep (.parBOContHL (.exeUpdateRefH (.nat 10) (cvNew := .nat 11) rfl))))
  apply HistSteps.step (.letPairStep (.execContHStep (.parBOContHR (.exeUpdateRefH (.nat 20) (cvNew := .nat 22) rfl))))
  apply HistSteps.step (.letPairStep (.execContHStep (.parBOContHDone (.pair (.mutValH [.step (.base ⟨0, 0⟩) .fst] [0] (.refVal (.nat 11))) (.nat 10)) (.pair (.mutValH [.step (.base ⟨0, 0⟩) .snd] [0] (.refVal (.nat 22))) (.nat 20)))))
  apply HistSteps.step (.letPairStep (.execContHDone (.pair (.pair (.mutValH [.step (.base ⟨0, 0⟩) .fst] [0] (.refVal (.nat 11))) (.nat 10)) (.pair (.mutValH [.step (.base ⟨0, 0⟩) .snd] [0] (.refVal (.nat 22))) (.nat 20)))))
  apply HistSteps.step (.letPairVal (.nowTokH 0 [(.step (.base ⟨0, 0⟩) .fst, .nat 11), (.step (.base ⟨0, 0⟩) .snd, .nat 22)] 1) (.pair (.pair (.mutValH [.step (.base ⟨0, 0⟩) .fst] [0] (.refVal (.nat 11))) (.nat 10)) (.pair (.mutValH [.step (.base ⟨0, 0⟩) .snd] [0] (.refVal (.nat 22))) (.nat 20)))); dsimp only [subst]
  apply HistSteps.step (.letPairVal (.pair (.mutValH [.step (.base ⟨0, 0⟩) .fst] [0] (.refVal (.nat 11))) (.nat 10)) (.pair (.mutValH [.step (.base ⟨0, 0⟩) .snd] [0] (.refVal (.nat 22))) (.nat 20))); dsimp only [subst]
  apply HistSteps.step (.letPairVal (.mutValH [.step (.base ⟨0, 0⟩) .fst] [0] (.refVal (.nat 11))) (.nat 10)); dsimp only [subst]
  apply HistSteps.step (.letInStep (.dropMutVal (.refVal (.nat 11))))
  apply HistSteps.step (.letInVal .unit); dsimp only [subst]
  apply HistSteps.step (.letPairVal (.mutValH [.step (.base ⟨0, 0⟩) .snd] [0] (.refVal (.nat 22))) (.nat 20)); dsimp only [subst]
  apply HistSteps.step (.letInStep (.dropMutVal (.refVal (.nat 22))))
  apply HistSteps.step (.letInVal .unit); dsimp only [subst]
  apply HistSteps.step (.letInStep .endLifetimeVal)
  apply HistSteps.step (.letInVal (.endTokH 0 [(.step (.base ⟨0, 0⟩) .fst, .nat 11), (.step (.base ⟨0, 0⟩) .snd, .nat 22)])); dsimp only [subst]
  apply HistSteps.step (.letPairStep (.reclaimVal (.pair (.refVal (.nat 10)) (.refVal (.nat 20)))))
  change HistSteps (.letPair (.pair (.refVal (.nat 11)) (.refVal (.nat 22))) (.pair (.freeRef (.var 1)) (.freeRef (.var 0)))) (.pair (.nat 11) (.nat 22))
  apply HistSteps.step (.letPairVal (.refVal (.nat 11)) (.refVal (.nat 22))); dsimp only [subst]
  apply HistSteps.step (.pairL (.freeRefVal (.nat 11)))
  exact HistSteps.single (.pairR (.nat 11) (.freeRefVal (.nat 22)))

theorem parSplit_mut_converges_leak_free :
    MutSteps (MutConfig.init parSplitProg) ⟨Heap.empty, .pair (.nat 11) (.nat 22)⟩ ∧
    (∀ Gm, MutSteps (MutConfig.init parSplitProg) Gm → IsVal Gm.expr →
      Gm.expr = .pair (.nat 11) (.nat 22) ∧ Gm.heap = Heap.empty) := by
  obtain ⟨M, hmut⟩ := (mut_iff_hist_value parSplit_wellTyped (.pair .nat .nat) (.pair (.nat 11) (.nat 22))).mpr parSplit_hist_steps
  have huniq := (mut_behavior_unique parSplit_wellTyped (.pair .nat .nat)).1
  have hM : M = Heap.empty :=
    (huniq ⟨M, .pair (.nat 11) (.nat 22)⟩ ⟨M, .pair (.nat 11) (.nat 22)⟩ hmut hmut (.pair (.nat 11) (.nat 22)) (.pair (.nat 11) (.nat 22))).2.1
  subst hM
  refine ⟨hmut, fun Gm hGm hv => ?_⟩
  have h := huniq Gm ⟨Heap.empty, .pair (.nat 11) (.nat 22)⟩ hGm hmut hv (.pair (.nat 11) (.nat 22))
  exact ⟨h.1, h.2.1⟩

/-! ### Positive Control 3: Shared Borrow + `copyShare` + Parallel `derefShare`s + Reclaim + Write + Free -/

def shareParProg : Expr :=
  .letIn (.newRef (.nat 5))
    (.withLifetime 0
      (.letPair (.borrow (.var 0) (.var 1))
        (.letPair (.var 0)
          (.letIn (.share (.var 1))
            (.letPair (.copyShare (.var 0))
              (.letPair (.execBO (.var 6) (.parBO (.derefShare (.var 1)) (.derefShare (.var 0))))
                (.letPair (.var 0)
                  (.letIn (.add (.copyVal (.var 1)) (.copyVal (.var 0)))
                    (.letIn (.endLifetime (.var 4))
                      (.letIn (.reclaim (.var 9) (.var 0))
                        (.withLifetime 1
                          (.letPair (.borrow (.var 0) (.var 1))
                            (.letPair (.var 0)
                              (.letPair (.execBO (.var 3) (.updateRef (.var 1) (.add (.var 7) (.nat 3))))
                                (.letPair (.var 0)
                                  (.letIn (.dropMut (.var 1))
                                    (.letIn (.endLifetime (.var 4))
                                      (.letIn (.reclaim (.var 6) (.var 0))
                                        (.freeRef (.var 0))))))))))))))))))))

theorem sharePar_wellTyped : HasType [] shareParProg .nat := by
  unfold shareParProg
  apply HasType.letIn .nil (by simp [introLifs, List.Disjoint])
  · exact .newRef .nat (.nat 5 .nil)
  · apply HasType.withLifetime 0 (by simp [introLifs])
    apply HasType.letPair (.consLeft (.consLeft .nil)) (by simp [introLifs, List.Disjoint])
    · exact .borrow (.consLeft (.consRight .nil)) (by simp [introLifs, List.Disjoint]) (.ref .nat)
        (.var (.zero (.consNone .nil))) (.var (.succNone (.zero .nil)))
    · apply HasType.letPair (.consLeft (.consRight (.consNone (.consNone .nil)))) (by simp [introLifs, List.Disjoint])
      · exact .var (.zero (.consNone (.consNone (.consNone .nil))))
      · apply HasType.letIn (.consRight (.consLeft (.consNone (.consRight (.consNone (.consNone .nil)))))) (by simp [introLifs, List.Disjoint])
        · exact .share (.var (.succNone (.zero (.consNone (.consNone (.consNone (.consNone .nil)))))))
        · apply HasType.letPair (.consLeft (.consRight (.consNone (.consNone (.consRight (.consNone (.consNone .nil))))))) (by simp [introLifs, List.Disjoint])
          · exact .copyShare (.var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))
          · apply HasType.letPair
                (.consLeft (.consLeft (.consNone (.consRight (.consNone (.consNone (.consLeft (.consNone (.consNone .nil))))))))) (by simp [introLifs, List.Disjoint])
            · apply HasType.execBO
                  (.consRight (.consRight (.consNone (.consNone (.consNone (.consNone (.consLeft (.consNone (.consNone .nil))))))))) (by simp [introLifs, List.Disjoint])
              · exact .var (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.zero (.consNone (.consNone .nil)))))))))
              · apply HasType.parBO
                    (.consRight (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))) (by simp [introLifs, List.Disjoint])
                · exact .derefShare (fun _ h => h)
                    (.var (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))
                · exact .derefShare (fun _ h => h)
                    (.var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))
            · apply HasType.letPair
                  (.consLeft (.consRight (.consNone (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))) (by simp [introLifs, List.Disjoint])
              · exact .var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))
              · apply HasType.letIn
                    (.consLeft (.consLeft (.consNone (.consRight (.consNone (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))) (by simp [introLifs, List.Disjoint])
                · apply HasType.add
                      (.consRight (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))) (by simp [introLifs, List.Disjoint])
                  · exact .copyValShare .nat (.var (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))
                  · exact .copyValShare .nat (.var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))
                · apply HasType.letIn
                      (.consRight (.consNone (.consNone (.consNone (.consLeft (.consNone (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))) (by simp [introLifs, List.Disjoint])
                  · exact .endLifetime (.var (.succNone (.succNone (.succNone (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))
                  · apply HasType.letIn
                        (.consLeft (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))) (by simp [introLifs, List.Disjoint])
                    · exact .reclaim
                          (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))) (by simp [introLifs, List.Disjoint])
                        (.var (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))
                        (.var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))
                    · apply HasType.withLifetime 1 (by simp [introLifs])
                      apply HasType.letPair
                          (.consLeft (.consLeft (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))) (by simp [introLifs, List.Disjoint])
                      · exact .borrow
                            (.consLeft (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))) (by simp [introLifs, List.Disjoint]) (.ref .nat)
                            (.var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))
                            (.var (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))
                      · apply HasType.letPair
                            (.consLeft (.consRight (.consNone (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))) (by simp [introLifs, List.Disjoint])
                        · exact .var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))))))
                        · apply HasType.letPair
                              (.consRight (.consLeft (.consNone (.consLeft (.consNone (.consNone (.consNone (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))) (by simp [introLifs, List.Disjoint])
                          · apply HasType.execBO
                                (.consNone (.consRight (.consNone (.consLeft (.consNone (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))) (by simp [introLifs, List.Disjoint])
                            · exact .var (.succNone (.succNone (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))))))))
                            · apply HasType.updateRef
                                  (.consNone (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))) (by simp [introLifs, List.Disjoint]) (fun _ h => h)
                              · exact .var (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))))))))
                              · apply HasType.add
                                    (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))) (by simp [introLifs, List.Disjoint])
                                · exact .var (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))))))))
                                · exact .nat 3 (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))))))))
                          · apply HasType.letPair
                                (.consLeft (.consRight (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))))) (by simp [introLifs, List.Disjoint])
                            · exact .var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))))))))))
                            · apply HasType.letIn
                                  (.consRight (.consLeft (.consNone (.consRight (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))))))) (by simp [introLifs, List.Disjoint])
                              · exact .dropMut (.var (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))))))))
                              · apply HasType.letIn
                                    (.consRight (.consRight (.consNone (.consNone (.consLeft (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))))))))))))) (by simp [introLifs, List.Disjoint])
                                · exact .endLifetime (.var (.succNone (.succNone (.succNone (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))))))))))))))
                                · apply HasType.letIn
                                      (.consLeft (.consRight (.consRight (.consNone (.consNone (.consNone (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))))))))) (by simp [introLifs, List.Disjoint])
                                  · exact .reclaim
                                        (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))))))))) (by simp [introLifs, List.Disjoint])
                                      (.var (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))))))))))
                                      (.var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))))))))))
                                  · exact .freeRef (.var (.zero (.consNone (.consUnr .unit (.consUnr .nat (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))))))))))))))))

theorem sharePar_hist_steps : HistSteps (HistConfig.init shareParProg) (.nat 13) := by
  unfold HistConfig.init shareParProg
  apply HistSteps.step (.letInStep (.newRefVal (.nat 5)))
  apply HistSteps.step (.letInVal (.refVal (.nat 5))); dsimp only [subst]
  apply HistSteps.step .withLifetimeStep; dsimp only [subst]
  apply HistSteps.step (.letPairStep (.borrowVal (.refVal (.nat 5))))
  apply HistSteps.step (.letPairVal (.nowTokH 0 [] 1) (.pair (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 5))) (.lendValH ⟨0, 0⟩ 0 (.refVal (.nat 5))))); dsimp only [subst]
  apply HistSteps.step (.letPairVal (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 5))) (.lendValH ⟨0, 0⟩ 0 (.refVal (.nat 5)))); dsimp only [subst]
  apply HistSteps.step (.letInStep (.shareValStep (.refVal (.nat 5))))
  apply HistSteps.step (.letInVal (.shareValH [0] (.refVal (.nat 5)))); dsimp only [subst]
  apply HistSteps.step (.letPairStep (.copyShareVal (.refVal (.nat 5))))
  apply HistSteps.step (.letPairVal (.shareValH [0] (.refVal (.nat 5))) (.shareValH [0] (.refVal (.nat 5)))); dsimp only [subst]
  apply HistSteps.step (.letPairStep (.execBOStart (.parBO (.derefShare (.shareValH [0] (.refVal (.nat 5)))) (.derefShare (.shareValH [0] (.refVal (.nat 5)))))))
  apply HistSteps.step (.letPairStep (.execContHStep (.exeParH (.derefShare (.shareValH [0] (.refVal (.nat 5)))) (.derefShare (.shareValH [0] (.refVal (.nat 5)))))))
  apply HistSteps.step (.letPairStep (.execContHStep (.parBOContHL (.exeDerefShareH (.nat 5)))))
  apply HistSteps.step (.letPairStep (.execContHStep (.parBOContHR (.exeDerefShareH (.nat 5)))))
  apply HistSteps.step (.letPairStep (.execContHStep (.parBOContHDone (.shareValH [0] (.nat 5)) (.shareValH [0] (.nat 5)))))
  apply HistSteps.step (.letPairStep (.execContHDone (.pair (.shareValH [0] (.nat 5)) (.shareValH [0] (.nat 5)))))
  apply HistSteps.step (.letPairVal (.nowTokH 0 [] 1) (.pair (.shareValH [0] (.nat 5)) (.shareValH [0] (.nat 5)))); dsimp only [subst]
  apply HistSteps.step (.letPairVal (.shareValH [0] (.nat 5)) (.shareValH [0] (.nat 5))); dsimp only [subst]
  apply HistSteps.step (.letInStep (.addL (.copyValShare (.nat 5))))
  apply HistSteps.step (.letInStep (.addR (.nat 5) (.copyValShare (.nat 5))))
  apply HistSteps.step (.letInStep .addVal)
  apply HistSteps.step (.letInVal (.nat 10)); dsimp only [subst]
  apply HistSteps.step (.letInStep .endLifetimeVal)
  apply HistSteps.step (.letInVal (.endTokH 0 [])); dsimp only [subst]
  apply HistSteps.step (.letInStep (.reclaimVal (.refVal (.nat 5))))
  change HistSteps (.letIn (.refVal (.nat 5)) _) (.nat 13)
  apply HistSteps.step (.letInVal (.refVal (.nat 5))); dsimp only [subst]
  apply HistSteps.step .withLifetimeStep; dsimp only [subst]
  apply HistSteps.step (.letPairStep (.borrowVal (.refVal (.nat 5))))
  apply HistSteps.step (.letPairVal (.nowTokH 1 [] 1) (.pair (.mutValH [.base ⟨1, 0⟩] [1] (.refVal (.nat 5))) (.lendValH ⟨1, 0⟩ 1 (.refVal (.nat 5))))); dsimp only [subst]
  apply HistSteps.step (.letPairVal (.mutValH [.base ⟨1, 0⟩] [1] (.refVal (.nat 5))) (.lendValH ⟨1, 0⟩ 1 (.refVal (.nat 5)))); dsimp only [subst]
  apply HistSteps.step (.letPairStep (.execBOR (.nowTokH 1 [] 1) (.updateRefR (.mutValH [.base ⟨1, 0⟩] [1] (.refVal (.nat 5))) .addVal)))
  apply HistSteps.step (.letPairStep (.execBOStart (.updateRef (.mutValH [.base ⟨1, 0⟩] [1] (.refVal (.nat 5))) (.nat 13))))
  apply HistSteps.step (.letPairStep (.execContHStep (.exeUpdateRefH (.nat 5) (cvNew := .nat 13) rfl)))
  apply HistSteps.step (.letPairStep (.execContHDone (.pair (.mutValH [.base ⟨1, 0⟩] [1] (.refVal (.nat 13))) (.nat 5))))
  apply HistSteps.step (.letPairVal (.nowTokH 1 [(.base ⟨1, 0⟩, .nat 13)] 1) (.pair (.mutValH [.base ⟨1, 0⟩] [1] (.refVal (.nat 13))) (.nat 5))); dsimp only [subst]
  apply HistSteps.step (.letPairVal (.mutValH [.base ⟨1, 0⟩] [1] (.refVal (.nat 13))) (.nat 5)); dsimp only [subst]
  apply HistSteps.step (.letInStep (.dropMutVal (.refVal (.nat 13))))
  apply HistSteps.step (.letInVal .unit); dsimp only [subst]
  apply HistSteps.step (.letInStep .endLifetimeVal)
  apply HistSteps.step (.letInVal (.endTokH 1 [(.base ⟨1, 0⟩, .nat 13)])); dsimp only [subst]
  apply HistSteps.step (.letInStep (.reclaimVal (.refVal (.nat 5))))
  change HistSteps (.letIn (.refVal (.nat 13)) (.freeRef (.var 0))) (.nat 13)
  apply HistSteps.step (.letInVal (.refVal (.nat 13))); dsimp only [subst]
  exact HistSteps.single (.freeRefVal (.nat 13))

theorem sharePar_mut_converges_leak_free :
    MutSteps (MutConfig.init shareParProg) ⟨Heap.empty, .nat 13⟩ ∧
    (∀ Gm, MutSteps (MutConfig.init shareParProg) Gm → IsVal Gm.expr →
      Gm.expr = .nat 13 ∧ Gm.heap = Heap.empty) := by
  obtain ⟨M, hmut⟩ := (mut_iff_hist_value sharePar_wellTyped .nat (.nat 13)).mpr sharePar_hist_steps
  have huniq := (mut_behavior_unique sharePar_wellTyped .nat).1
  have hM : M = Heap.empty := (huniq ⟨M, .nat 13⟩ ⟨M, .nat 13⟩ hmut hmut (.nat 13) (.nat 13)).2.1
  subst hM
  refine ⟨hmut, fun Gm hGm hv => ?_⟩
  have h := huniq Gm ⟨Heap.empty, .nat 13⟩ hGm hmut hv (.nat 13)
  exact ⟨h.1, h.2.1⟩

/-! ### Positive Control 4: Nested Reborrow (`Mut [p₂, p₁]`) Propagating Through Both Levels -/

def nestedReborrowProg : Expr :=
  .letIn (.newRef (.nat 10))
    (.withLifetime 0
      (.letPair (.borrow (.var 0) (.var 1))
        (.letPair (.var 0)
          (.withLifetime 1
            (.letPair (.borrow (.var 0) (.var 2))
              (.letPair (.var 0)
                (.letIn (.joinMut (.var 1))
                  (.letPair (.execBO (.var 9) (.sexecBO (.var 4) (.updateRef (.var 0) (.nat 42))))
                    (.letPair (.var 0)
                      (.letPair (.var 0)
                        (.letIn (.dropMut (.var 1))
                          (.letIn (.endLifetime (.var 4))
                            (.letIn (.reclaim (.var 9) (.var 0))
                              (.letIn (.dropMut (.var 0))
                                (.letIn (.endLifetime (.var 9))
                                  (.letIn (.reclaim (.var 17) (.var 0))
                                    (.freeRef (.var 0))))))))))))))))))

theorem nestedReborrow_wellTyped : HasType [] nestedReborrowProg .nat := by
  unfold nestedReborrowProg
  apply HasType.letIn .nil (by simp [introLifs, List.Disjoint])
  · exact .newRef .nat (.nat 10 .nil)
  · apply HasType.withLifetime 0 (by simp [introLifs])
    apply HasType.letPair (.consLeft (.consLeft .nil)) (by simp [introLifs, List.Disjoint])
    · exact .borrow (.consLeft (.consRight .nil)) (by simp [introLifs, List.Disjoint]) (.ref .nat)
        (.var (.zero (.consNone .nil))) (.var (.succNone (.zero .nil)))
    · apply HasType.letPair (.consLeft (.consRight (.consNone (.consNone .nil)))) (by simp [introLifs, List.Disjoint])
      · exact .var (.zero (.consNone (.consNone (.consNone .nil))))
      · apply HasType.withLifetime 1 (by simp [introLifs])
        apply HasType.letPair
            (.consLeft (.consRight (.consLeft (.consNone (.consRight (.consNone (.consNone .nil))))))) (by simp [introLifs, List.Disjoint])
        · exact .borrow
              (.consLeft (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone .nil))))))) (by simp [introLifs, List.Disjoint])
              (.mutL (.ref .nat))
            (.var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))
            (.var (.succNone (.succNone (.zero (.consNone (.consNone (.consNone (.consNone .nil))))))))
        · apply HasType.letPair
              (.consLeft (.consRight (.consNone (.consRight (.consNone (.consNone (.consRight (.consNone (.consNone .nil))))))))) (by simp [introLifs, List.Disjoint])
          · exact .var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))
          · apply HasType.letIn
                (.consRight (.consLeft (.consNone (.consRight (.consNone (.consRight (.consNone (.consNone (.consRight (.consNone (.consNone .nil))))))))))) (by simp [introLifs, List.Disjoint])
            · exact .joinMut (.var (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))
            · apply HasType.letPair
                  (.consLeft (.consRight (.consNone (.consNone (.consLeft (.consNone (.consRight (.consNone (.consNone (.consLeft (.consNone (.consNone .nil)))))))))))) (by simp [introLifs, List.Disjoint])
              · apply HasType.execBO
                    (.consRight (.consNone (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consLeft (.consNone (.consNone .nil)))))))))))) (by simp [introLifs, List.Disjoint])
                · exact .var (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.zero (.consNone (.consNone .nil))))))))))))
                · apply HasType.sexecBO
                      (.consRight (.consNone (.consNone (.consNone (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))) (by simp [introLifs, List.Disjoint])
                  · exact .var (.succNone (.succNone (.succNone (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))
                  · apply HasType.updateRef
                        (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))) (by simp [introLifs, List.Disjoint]) (fun _ h => h)
                    · exact .var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))
                    · exact .nat 42 (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))
              · apply HasType.letPair
                    (.consLeft (.consRight (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))) (by simp [introLifs, List.Disjoint])
                · exact .var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))
                · apply HasType.letPair
                      (.consLeft (.consRight (.consNone (.consRight (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))) (by simp [introLifs, List.Disjoint])
                  · exact .var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))
                  · apply HasType.letIn
                        (.consRight (.consLeft (.consNone (.consRight (.consNone (.consRight (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))))) (by simp [introLifs, List.Disjoint])
                    · exact .dropMut (.var (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))))))
                    · apply HasType.letIn
                          (.consRight (.consRight (.consNone (.consNone (.consLeft (.consNone (.consRight (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))) (by simp [introLifs, List.Disjoint])
                      · exact .endLifetime (.var (.succNone (.succNone (.succNone (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))
                      · apply HasType.letIn
                            (.consLeft (.consRight (.consRight (.consNone (.consNone (.consNone (.consNone (.consRight (.consNone (.consLeft (.consNone (.consNone (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))))))) (by simp [introLifs, List.Disjoint])
                        · exact .reclaim
                              (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))))))) (by simp [introLifs, List.Disjoint])
                            (.var (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))))))))
                            (.var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))))))))
                        · apply HasType.letIn
                              (.consLeft (.consNone (.consRight (.consRight (.consNone (.consNone (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))) (by simp [introLifs, List.Disjoint])
                          · exact .dropMut (.var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))))
                          · apply HasType.letIn
                                (.consRight (.consNone (.consNone (.consRight (.consRight (.consNone (.consNone (.consNone (.consNone (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))))))))) (by simp [introLifs, List.Disjoint])
                            · exact .endLifetime (.var (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))))))))))
                            · apply HasType.letIn
                                  (.consLeft (.consRight (.consNone (.consNone (.consRight (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))))) (by simp [introLifs, List.Disjoint])
                              · exact .reclaim
                                    (.consRight (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consLeft (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))))) (by simp [introLifs, List.Disjoint])
                                  (.var (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.succNone (.zero (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))))))
                                  (.var (.zero (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil))))))))))))))))))))))))
                              · exact .freeRef (.var (.zero (.consNone (.consUnr .unit (.consNone (.consNone (.consUnr .unit (.consUnr .nat (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone (.consNone .nil)))))))))))))))))))))))))

theorem nestedReborrow_hist_steps : HistSteps (HistConfig.init nestedReborrowProg) (.nat 42) := by
  unfold HistConfig.init nestedReborrowProg
  apply HistSteps.step (.letInStep (.newRefVal (.nat 10)))
  apply HistSteps.step (.letInVal (.refVal (.nat 10))); dsimp only [subst]
  apply HistSteps.step .withLifetimeStep; dsimp only [subst]
  apply HistSteps.step (.letPairStep (.borrowVal (.refVal (.nat 10))))
  apply HistSteps.step (.letPairVal (.nowTokH 0 [] 1) (.pair (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 10))) (.lendValH ⟨0, 0⟩ 0 (.refVal (.nat 10))))); dsimp only [subst]
  apply HistSteps.step (.letPairVal (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 10))) (.lendValH ⟨0, 0⟩ 0 (.refVal (.nat 10)))); dsimp only [subst]
  apply HistSteps.step .withLifetimeStep; dsimp only [subst]
  apply HistSteps.step (.letPairStep (.borrowVal (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 10)))))
  apply HistSteps.step (.letPairVal (.nowTokH 1 [] 1) (.pair (.mutValH [.base ⟨1, 0⟩] [1] (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 10)))) (.lendValH ⟨1, 0⟩ 1 (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 10)))))); dsimp only [subst]
  apply HistSteps.step (.letPairVal (.mutValH [.base ⟨1, 0⟩] [1] (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 10)))) (.lendValH ⟨1, 0⟩ 1 (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 10))))); dsimp only [subst]
  apply HistSteps.step (.letInStep (.joinMutVal (.refVal (.nat 10))))
  apply HistSteps.step (.letInVal (.mutValH [.base ⟨1, 0⟩, .base ⟨0, 0⟩] [1, 0] (.refVal (.nat 10)))); dsimp only [subst]
  apply HistSteps.step (.letPairStep (.execBOStart (.sexecBO (.nowTokH 1 [] 1) (.updateRef (.mutValH [.base ⟨1, 0⟩, .base ⟨0, 0⟩] [1, 0] (.refVal (.nat 10))) (.nat 42)))))
  apply HistSteps.step (.letPairStep (.execContHStep (.exeSexecH (.updateRef (.mutValH [.base ⟨1, 0⟩, .base ⟨0, 0⟩] [1, 0] (.refVal (.nat 10))) (.nat 42)))))
  apply HistSteps.step (.letPairStep (.execContHStep (.sexecContHStep (.exeUpdateRefH (.nat 10) (cvNew := .nat 42) rfl))))
  apply HistSteps.step (.letPairStep (.execContHStep (.sexecContHDone (.pair (.mutValH [.base ⟨1, 0⟩, .base ⟨0, 0⟩] [1, 0] (.refVal (.nat 42))) (.nat 10)))))
  apply HistSteps.step (.letPairStep (.execContHDone (.pair (.nowTokH 1 [(.base ⟨1, 0⟩, .nat 42), (.base ⟨0, 0⟩, .nat 42)] 1) (.pair (.mutValH [.base ⟨1, 0⟩, .base ⟨0, 0⟩] [1, 0] (.refVal (.nat 42))) (.nat 10)))))
  apply HistSteps.step (.letPairVal (.nowTokH 0 [(.base ⟨1, 0⟩, .nat 42), (.base ⟨0, 0⟩, .nat 42)] 1) (.pair (.nowTokH 1 [(.base ⟨1, 0⟩, .nat 42), (.base ⟨0, 0⟩, .nat 42)] 1) (.pair (.mutValH [.base ⟨1, 0⟩, .base ⟨0, 0⟩] [1, 0] (.refVal (.nat 42))) (.nat 10)))); dsimp only [subst]
  apply HistSteps.step (.letPairVal (.nowTokH 1 [(.base ⟨1, 0⟩, .nat 42), (.base ⟨0, 0⟩, .nat 42)] 1) (.pair (.mutValH [.base ⟨1, 0⟩, .base ⟨0, 0⟩] [1, 0] (.refVal (.nat 42))) (.nat 10))); dsimp only [subst]
  apply HistSteps.step (.letPairVal (.mutValH [.base ⟨1, 0⟩, .base ⟨0, 0⟩] [1, 0] (.refVal (.nat 42))) (.nat 10)); dsimp only [subst]
  apply HistSteps.step (.letInStep (.dropMutVal (.refVal (.nat 42))))
  apply HistSteps.step (.letInVal .unit); dsimp only [subst]
  apply HistSteps.step (.letInStep .endLifetimeVal)
  apply HistSteps.step (.letInVal (.endTokH 1 [(.base ⟨1, 0⟩, .nat 42), (.base ⟨0, 0⟩, .nat 42)])); dsimp only [subst]
  apply HistSteps.step (.letInStep (.reclaimVal (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 10)))))
  -- Inner reclaim restores the outer `Mut [0] (Ref Nat)` to contain `42`!
  change HistSteps (.letIn (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 42))) _) (.nat 42)
  apply HistSteps.step (.letInVal (.mutValH [.base ⟨0, 0⟩] [0] (.refVal (.nat 42)))); dsimp only [subst]
  apply HistSteps.step (.letInStep (.dropMutVal (.refVal (.nat 42))))
  apply HistSteps.step (.letInVal .unit); dsimp only [subst]
  apply HistSteps.step (.letInStep .endLifetimeVal)
  apply HistSteps.step (.letInVal (.endTokH 0 [(.base ⟨1, 0⟩, .nat 42), (.base ⟨0, 0⟩, .nat 42)])); dsimp only [subst]
  apply HistSteps.step (.letInStep (.reclaimVal (.refVal (.nat 10))))
  -- Outer reclaim restores the original `Ref Nat` to contain `42`!
  change HistSteps (.letIn (.refVal (.nat 42)) (.freeRef (.var 0))) (.nat 42)
  apply HistSteps.step (.letInVal (.refVal (.nat 42))); dsimp only [subst]
  exact HistSteps.single (.freeRefVal (.nat 42))

theorem nestedReborrow_mut_converges_leak_free :
    MutSteps (MutConfig.init nestedReborrowProg) ⟨Heap.empty, .nat 42⟩ ∧
    (∀ Gm, MutSteps (MutConfig.init nestedReborrowProg) Gm → IsVal Gm.expr →
      Gm.expr = .nat 42 ∧ Gm.heap = Heap.empty) := by
  obtain ⟨M, hmut⟩ := (mut_iff_hist_value nestedReborrow_wellTyped .nat (.nat 42)).mpr nestedReborrow_hist_steps
  have huniq := (mut_behavior_unique nestedReborrow_wellTyped .nat).1
  have hM : M = Heap.empty := (huniq ⟨M, .nat 42⟩ ⟨M, .nat 42⟩ hmut hmut (.nat 42) (.nat 42)).2.1
  subst hM
  refine ⟨hmut, fun Gm hGm hv => ?_⟩
  have h := huniq Gm ⟨Heap.empty, .nat 42⟩ hGm hmut hv (.nat 42)
  exact ⟨h.1, h.2.1⟩

/-! ### Negative Controls: Context-Lookup Helpers & All 5 Negative Controls -/

private theorem ctxLookup_getElem? {Γ : Ctx} {i : Nat} {T : Ty}
    (h : CtxLookup Γ i T) : Γ[i]? = some (some T) := by
  induction h with
  | zero _ => rfl
  | succNone _ ih => exact ih
  | succUnr _ _ ih => exact ih

private theorem ctxSplit_getElem? {Γ Γ₁ Γ₂ : Ctx} (h : CtxSplit Γ Γ₁ Γ₂) :
    ∀ (i : Nat), (∀ T, Γ₁[i]? = some (some T) → Γ[i]? = some (some T)) ∧
         (∀ T, Γ₂[i]? = some (some T) → Γ[i]? = some (some T)) ∧
         (∀ T₁ T₂, Γ₁[i]? = some (some T₁) → Γ₂[i]? = some (some T₂) → T₁ = T₂ ∧ Unrestricted T₁) := by
  induction h with
  | nil => intro i; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ h _ => by cases h)⟩
  | consNone _ ih =>
    intro i; cases i with
    | zero => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ h _ => by cases h)⟩
    | succ k => exact ih k
  | consLeft _ ih =>
    intro i; cases i with
    | zero => exact ⟨(fun _ h => h), (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    | succ k => exact ih k
  | consRight _ ih =>
    intro i; cases i with
    | zero => exact ⟨(fun _ h => by cases h), (fun _ h => h), (fun _ _ h _ => by cases h)⟩
    | succ k => exact ih k
  | consBoth hu _ ih =>
    intro i; cases i with
    | zero =>
      refine ⟨fun _ h => h, fun _ h => h, fun T₁ T₂ h1 h2 => ?_⟩
      injection h1 with h1'; injection h1' with h1''; subst h1''
      injection h2 with h2'; injection h2' with h2''; subst h2''
      exact ⟨rfl, hu⟩
    | succ k => exact ih k

/-! ### Negative Control 1: Early Free While Borrowed (Untypable, Stuck, & Blocked by `CMemory.Borrowing.MayRelease`) -/

def earlyFreeProg : Expr :=
  .letIn (.newRef (.nat 3))
    (.withLifetime 0
      (.letIn (.borrow (.var 0) (.var 1))
        (.freeRef (.var 2))))

theorem earlyFree_untypable : ¬∃ T, HasType [] earlyFreeProg T := by
  rintro ⟨T, ht⟩
  cases ht with | letIn hsp _ h1 h2 =>
  cases hsp
  cases h1 with | newRef _ h1' =>
  cases h1' with | nat _ =>
  cases h2 with | withLifetime _ _ hbody =>
  cases hbody with | letIn hsp2 _ hb hf =>
  cases hb with | borrow hspB _ _ _ hv1 =>
  cases hv1 with | var hlk1 =>
  cases hf with | freeRef hfv =>
  cases hfv with | var hlk2 =>
  have h1s := (ctxSplit_getElem? hspB 1).2.1 _ (ctxLookup_getElem? hlk1)
  have h2s : _ = some (some _) := ctxLookup_getElem? hlk2
  simp only [List.getElem?_cons_succ] at h2s
  have ⟨_, hu⟩ := (ctxSplit_getElem? hsp2 1).2.2 _ _ h1s h2s
  have hΓ := (ctxSplit_getElem? hsp2 1).1 _ h1s
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hΓ
  subst hΓ
  cases hu

theorem earlyFree_stuck_mut (M : Heap) :
    ∀ Gm', ¬MutStep ⟨M, .freeRef (.lendVal 0 (.refLoc 0))⟩ Gm' := by
  intro Gm' hs
  cases hs with
  | freeRefStep s => exact val_no_mutStep (.lendVal 0 (.refLoc 0)) s

theorem earlyFree_blocked_by_borrowing (auth : Borrowing.ReleaseAuthority)
    (hroot : auth.root = borRootKey ⟨0, 0⟩) (actor family : Nat) :
    let bl : BorrowLoan := ⟨1, .base ⟨0, 0⟩, .exclusive, []⟩
    ¬Borrowing.MayRelease ([bl].map (BorrowLoan.toCMemory 2)) auth actor family :=
  live_borrow_prevents_release 2 [⟨1, .base ⟨0, 0⟩, .exclusive, []⟩]
    ⟨1, .base ⟨0, 0⟩, .exclusive, []⟩ (List.mem_cons_self ..) auth hroot actor family

/-! ### Negative Control 2: Write While Shared (Untypable, Stuck, & Blocked by `CMemory.Borrowing.Access`) -/

def writeSharedProg : Expr :=
  .letIn (.newRef (.nat 3))
    (.withLifetime 0
      (.letPair (.borrow (.var 0) (.var 1))
        (.letPair (.var 0)
          (.execBO (.var 3) (.updateRef (.share (.var 1)) (.nat 4))))))

theorem writeShared_untypable : ¬∃ T, HasType [] writeSharedProg T := by
  rintro ⟨T, ht⟩
  cases ht with | letIn _ _ _ h2 =>
  cases h2 with | withLifetime _ _ hb =>
  cases hb with | letPair _ _ _ hlp1 =>
  cases hlp1 with | letPair _ _ _ hlp2 =>
  cases hlp2 with | execBO _ _ _ hupd =>
  cases hupd with | updateRef _ _ _ hsh _ =>
  cases hsh

theorem writeShared_stuck_mut (M : Heap) :
    ∀ Gm', ¬MutStep ⟨M, .exeBO (.updateRef (.shareVal [0] (.refLoc 0)) (.nat 4))⟩ Gm' := by
  intro Gm' hs
  cases hs with
  | exeBOStep s => exact val_no_mutStep (.updateRef (.shareVal [0] (.refLoc 0)) (.nat 4)) s

theorem writeShared_blocked_by_borrowing :
    let p : BorPath := .base ⟨0, 0⟩
    let bl₁ : BorrowLoan := ⟨1, p, .shared, []⟩
    let bl₂ : BorrowLoan := ⟨2, p, .shared, []⟩
    let loans := [bl₁, bl₂].map (BorrowLoan.toCMemory 2)
    Borrowing.Access loans 1 (bl₁.toCMemory 2).region false ∧
    Borrowing.Access loans 2 (bl₂.toCMemory 2).region false ∧
    ¬Borrowing.Access loans 1 (bl₁.toCMemory 2).region true :=
  shared_loans_read_only 2 (.base ⟨0, 0⟩) (by decide)

/-! ### Negative Control 3: Memory Leak / Forgotten `Ref` (Rejected by Linear Typing) -/

def leakRefProg : Expr :=
  .letIn (.newRef (.nat 5)) .unit

theorem leakRef_untypable : ¬∃ T, HasType [] leakRefProg T := by
  rintro ⟨T, ht⟩
  cases ht with | letIn hsp _ h1 h2 =>
  cases hsp
  cases h1 with | newRef _ h1' =>
  cases h1' with | nat _ =>
  cases h2 with | unit hemp =>
  cases hemp with | consUnr hu _ =>
  cases hu

/-! ### Negative Control 4: Reclaim Before `endLifetime` (Untypable & Stuck) -/

def earlyReclaimProg : Expr :=
  .letIn (.newRef (.nat 3))
    (.withLifetime 0
      (.letPair (.borrow (.var 0) (.var 1))
        (.letPair (.var 0)
          (.reclaim (.var 0) (.var 3)))))

theorem earlyReclaim_untypable : ¬∃ T, HasType [] earlyReclaimProg T := by
  rintro ⟨T, ht⟩
  cases ht with | letIn hsp _ h1 h2 =>
  cases hsp
  cases h1 with | newRef _ h1' =>
  cases h1' with | nat _ =>
  cases h2 with | withLifetime _ _ hb =>
  cases hb with | letPair _ _ hbor hlp1 =>
  cases hbor with | borrow _ _ _ _ _ =>
  cases hlp1 with | letPair hsp2 _ _ hrec =>
  cases hrec with | reclaim hspR _ _ hend =>
  cases hend with | var hlkE =>
  have hE1 := (ctxSplit_getElem? hspR 3).2.1 _ (ctxLookup_getElem? hlkE)
  simp only [List.getElem?_cons_succ] at hE1
  have hE2 := (ctxSplit_getElem? hsp2 1).2.1 _ hE1
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hE2
  cases hE2

theorem earlyReclaim_stuck_mut (M : Heap) :
    ∀ Gm', ¬MutStep ⟨M, .reclaim (.lendVal 0 (.refLoc 0)) (.nowTok 0)⟩ Gm' := by
  intro Gm' hs
  cases hs with
  | reclaimL s => exact val_no_mutStep (.lendVal 0 (.refLoc 0)) s
  | reclaimR _ s => exact val_no_mutStep (.nowTok 0) s

/-! ### Negative Control 5: Overlapping Mutable Split (Blocked by `CMemory.Borrowing.exclusive_access_disjoint` & `SpatialLoans`) -/

theorem overlappingMutSplit_blocked_region {ls : List BorrowLoan}
    (hord : BorrowLoansOrdered ls) {a b : Nat} (hne : a ≠ b) :
    let p : BorPath := .base ⟨0, 0⟩
    let pFst : BorPath := .step p .fst
    let loans := ls.map (BorrowLoan.toCMemory 2)
    ¬(Borrowing.Access loans a (regionOf (borRootKey p.root) 2 p) true ∧
      Borrowing.Access loans b (regionOf (borRootKey pFst.root) 2 pFst) true) := by
  intro p pFst loans ⟨ha, hb⟩
  have hdisj := pureBorrow_exclusive_access_disjoint 2 hord hne ha hb
  dsimp [p, pFst, regionOf, BorPath.root, Borrowing.Region.Disjoint] at hdisj
  rcases hdisj with hneRoot | hle | hle
  · exact hneRoot rfl
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)

theorem overlappingMutSplit_blocked_spatial {ls : List BorrowLoan}
    (hord : BorrowLoansOrdered ls) {a b : Nat} (hne : a ≠ b) :
    let p : BorPath := .base ⟨0, 0⟩
    let pFst : BorPath := .step p .fst
    let loans := ls.map BorrowLoan.toSpatial
    ¬(Borrowing.AccessIn borPathGeometry loans a p true ∧
      Borrowing.AccessIn borPathGeometry loans b pFst true) :=
  fun ⟨ha, hb⟩ => pureBorrow_spatial_overlap_refused hord (.base ⟨0, 0⟩) hne ha hb

end Controls

end Mettapedia.Machines.CMemory.PureBorrow
