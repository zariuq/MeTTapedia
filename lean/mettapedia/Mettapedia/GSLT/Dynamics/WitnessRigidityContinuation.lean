module

public import Mettapedia.GSLT.Dynamics.AdaptiveContinuationPlanning
public import Mettapedia.GSLT.Dynamics.EditableContinuation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Sort
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Witness rigidity, observation-change survival, and query-interface separation

This module develops a self-contained theory of lossless witness retention under
continuation-dependent preorder costs, survival of compressions across changing
observations and branching histories, and exact query-interface complexity
separations, connected to `AdaptiveContinuationPlanning` and
`EditableContinuation`.

## Contents

1. **Priced representatives, private continuations, and parallel peeling.**
   For arbitrary witness and continuation types `W`, `X` and any `[Preorder P]`,
   a subset `D` represents a pool `S` iff it preserves every budgeted
   continuation answer (`represents_iff_every_budget`). Inclusion-minimal
   representatives are characterized exactly by every retained witness owning a
   private continuation (`isMinRep_iff_all_private`), and always exist for
   finite pools (`exists_isMinRep`). Simultaneous peeling computes the exact
   minimum number of static tiers (`staticTiering_iff_peel_empty`,
   `fin_tiering_iff_peel_empty`), and any nonempty peeling-fixed subset
   precludes every static linear cost (`no_linear_cost_of_fixed_subset`).

2. **Survival under change of observation and branching pullback.**
   Over a finite witness universe, every compression preserving an old test
   family `Old` survives a new test `B` iff `B` is covered by subsets in `Old`
   (`all_compressions_survive_iff_union`), proved via an explicit separating
   offer. Relational pullback composes functorially (`pullback_comp`) and
   transports test preservation across branching transitions
   (`preservesTest_postImage_iff_pullback`).

3. **Exact query-interface cost separation.**
   For subset-budget feasibility on `Fin n`, there are `2^n - n - 1` nontrivial
   subsets (`card_nontrivialSubsets`), each admitting a unique-failure rational
   profile (`exists_unique_failure_profile`). Consequently, every adaptive
   pass/fail decision tree requires depth at least `2^n - n - 1`
   (`adaptive_passFail_depth_ge`), which is attained
   (`adaptive_passFail_depth_eq_attainable`). Under a known weak order
   (`Monotone b`), feasibility collapses to exactly `n - 1` prefix queries
   (`sorted_feasible_iff_prefixes`, `prefixQueryTree_depth`,
   `adaptive_monotone_depth_ge`). Reading the `n` coordinates once suffices both
   for exact subset margins (`subsetMarginFromReads_eq`) and computable
   feasibility (`decideFeasibleFromReads_iff`).

4. **Continuation-planning bridges and concrete positive/negative controls.**
   The retention theorems instantiate on `AdaptiveContinuationPlanning.Proposal`
   and `EditableContinuation.Cut`, followed by six concrete positive and
   negative controls.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.WitnessRigidityContinuation

open scoped BigOperators
open Mettapedia.GSLT.Dynamics.AdaptiveContinuationPlanning
open Mettapedia.GSLT.Dynamics.CertifiedRepresentationPlanning
open Mettapedia.GSLT.Dynamics.EditableContinuation
open Mettapedia.GSLT.Dynamics.RegionHolePlan
open Mettapedia.GSLT.Dynamics.RepresentationSwitching
open Mettapedia.GSLT.Dynamics.OrderedOccurrenceBodyAlgebra (functionCategory)

/-! ## Section 1: Priced representatives, private continuations, and parallel peeling -/

section PricedRepresentatives

variable {W X P : Type*} [Preorder P]

/-- `D` represents `S` under compatibility relation `R` and continuation-dependent
preorder price `p` when every witness in `S` compatible with a continuation `x`
is matched by some witness in `D` compatible with `x` at no greater price. -/
def Represents (R : W → X → Prop) (p : W → X → P) (D S : Finset W) : Prop :=
  ∀ w ∈ S, ∀ x, R w x → ∃ v ∈ D, R v x ∧ p v x ≤ p w x

/-- Exact budget-threshold equivalence: representing `S` is equivalent to
preserving the existence of an affordable compatible witness at every
continuation `x` and every budget threshold `b` in the preorder `P`. -/
theorem represents_iff_every_budget (R : W → X → Prop) (p : W → X → P) (D S : Finset W) :
    Represents R p D S ↔
      ∀ (x : X) (b : P), (∃ w ∈ S, R w x ∧ p w x ≤ b) → (∃ v ∈ D, R v x ∧ p v x ≤ b) := by
  constructor
  · intro hRep x b ⟨w, hw, hRx, hle⟩
    obtain ⟨v, hv, hRvx, hp⟩ := hRep w hw x hRx
    exact ⟨v, hv, hRvx, le_trans hp hle⟩
  · intro hBud w hw x hRx
    exact hBud x (p w x) ⟨w, hw, hRx, le_rfl⟩

theorem represents_refl (R : W → X → Prop) (p : W → X → P) (S : Finset W) :
    Represents R p S S :=
  fun w hw _ hRx => ⟨w, hw, hRx, le_rfl⟩

theorem represents_trans (R : W → X → Prop) (p : W → X → P) {E D S : Finset W}
    (hED : Represents R p E D) (hDS : Represents R p D S) :
    Represents R p E S := by
  intro w hw x hRx
  obtain ⟨v, hv, hRvx, hpv⟩ := hDS w hw x hRx
  obtain ⟨u, hu, hRux, hpu⟩ := hED v hv x hRvx
  exact ⟨u, hu, hRux, le_trans hpu hpv⟩

theorem represents_mono_left (R : W → X → Prop) (p : W → X → P) {D₁ D₂ S : Finset W}
    (hsub : D₁ ⊆ D₂) (hRep : Represents R p D₁ S) :
    Represents R p D₂ S := by
  intro w hw x hRx
  obtain ⟨v, hv, hRvx, hp⟩ := hRep w hw x hRx
  exact ⟨v, hsub hv, hRvx, hp⟩

theorem represents_mono_right (R : W → X → Prop) (p : W → X → P) {D S₁ S₂ : Finset W}
    (hsub : S₁ ⊆ S₂) (hRep : Represents R p D S₂) :
    Represents R p D S₁ :=
  fun w hw x hRx => hRep w (hsub hw) x hRx

/-- Witness `w` has a private continuation in `D` when some continuation `x`
compatible with `w` cannot be handled by any other witness in `D` at price
`≤ p w x`. -/
def HasPrivateCont (R : W → X → Prop) (p : W → X → P) (D : Finset W) (w : W) : Prop :=
  ∃ x : X, R w x ∧ ∀ v ∈ D, v ≠ w → R v x → ¬ (p v x ≤ p w x)

theorem hasPrivateCont_of_subset (R : W → X → Prop) (p : W → X → P) {D' D : Finset W}
    {w : W} (hsub : D' ⊆ D) (hPriv : HasPrivateCont R p D w) :
    HasPrivateCont R p D' w := by
  obtain ⟨x, hRx, hdom⟩ := hPriv
  exact ⟨x, hRx, fun v hv => hdom v (hsub hv)⟩

/-- `D` is an inclusion-minimal representative of `S` when `D ⊆ S`, `D`
represents `S`, and no proper subset of `D` represents `S`. -/
def IsMinRep (R : W → X → Prop) (p : W → X → P) (D S : Finset W) : Prop :=
  D ⊆ S ∧ Represents R p D S ∧ ∀ D', D' ⊂ D → ¬ Represents R p D' S

/-- Exact characterization of inclusion-minimal representatives: a subset
`D ⊆ S` representing `S` is inclusion-minimal iff every witness in `D` owns a
private continuation in `D`. -/
theorem isMinRep_iff_all_private [DecidableEq W]
    (R : W → X → Prop) (p : W → X → P) {D S : Finset W}
    (hDS : D ⊆ S) (hRep : Represents R p D S) :
    IsMinRep R p D S ↔ ∀ w ∈ D, HasPrivateCont R p D w := by
  constructor
  · intro ⟨_, _, hMin⟩ w hw
    by_contra hNotPriv
    have hDom : ∀ x : X, R w x → ∃ v ∈ D, v ≠ w ∧ R v x ∧ p v x ≤ p w x := by
      intro x hRx
      by_contra hNo
      apply hNotPriv
      refine ⟨x, hRx, fun v hv hne hRvx hp => hNo ⟨v, hv, hne, hRvx, hp⟩⟩
    have hEraseSub : D.erase w ⊂ D := Finset.erase_ssubset hw
    apply hMin (D.erase w) hEraseSub
    intro u hu x hRux
    obtain ⟨y, hyD, hRyx, hpy⟩ := hRep u hu x hRux
    by_cases hyw : y = w
    · subst hyw
      obtain ⟨v, hvD, hne, hRvx, hpv⟩ := hDom x hRyx
      exact ⟨v, Finset.mem_erase.mpr ⟨hne, hvD⟩, hRvx, le_trans hpv hpy⟩
    · exact ⟨y, Finset.mem_erase.mpr ⟨hyw, hyD⟩, hRyx, hpy⟩
  · intro hPriv
    refine ⟨hDS, hRep, ?_⟩
    intro D' hSSub hRep'
    obtain ⟨w, hwD, hwNotD'⟩ := Finset.exists_of_ssubset hSSub
    obtain ⟨x, hRwx, hNotBeat⟩ := hPriv w hwD
    obtain ⟨v, hvD', hRvx, hpv⟩ := hRep' w (hDS hwD) x hRwx
    have hvD : v ∈ D := hSSub.subset hvD'
    have hne : v ≠ w := fun heq => hwNotD' (heq ▸ hvD')
    exact hNotBeat v hvD hne hRvx hpv

/-- Every finite pool `S` admits an inclusion-minimal representative `D ⊆ S`. -/
theorem exists_isMinRep (R : W → X → Prop) (p : W → X → P) (S : Finset W) :
    ∃ D : Finset W, IsMinRep R p D S := by
  suffices h : ∀ n (D : Finset W), D.card = n → D ⊆ S → Represents R p D S →
      ∃ D₀ : Finset W, IsMinRep R p D₀ S from
    h S.card S rfl Finset.Subset.rfl (represents_refl R p S)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hcard hDS hRep
    by_cases hProper : ∃ D' : Finset W, D' ⊂ D ∧ Represents R p D' S
    · obtain ⟨D', hSSub, hRep'⟩ := hProper
      have hlt : D'.card < n := hcard ▸ Finset.card_lt_card hSSub
      exact ih D'.card hlt D' rfl (Finset.Subset.trans hSSub.subset hDS) hRep'
    · refine ⟨D, hDS, hRep, ?_⟩
      intro D' hSSub hRep'
      exact hProper ⟨D', hSSub, hRep'⟩

end PricedRepresentatives

section ParallelPeeling

variable {W X : Type*}

/-- Witness `w` has a strictly private continuation in `D` when some
continuation `x` is compatible with `w` and incompatible with every other
witness in `D`. -/
def HasStrictlyPrivateCont (R : W → X → Prop) (D : Finset W) (w : W) : Prop :=
  ∃ x : X, R w x ∧ ∀ v ∈ D, v ≠ w → ¬ R v x

/-- One simultaneous peeling round removes every witness in `D` that owns a
strictly private continuation in `D`. -/
noncomputable def peelStep (R : W → X → Prop) (D : Finset W) : Finset W :=
  @Finset.filter W (fun w => ¬ HasStrictlyPrivateCont R D w) (Classical.decPred _) D

@[simp] theorem mem_peelStep (R : W → X → Prop) (D : Finset W) (w : W) :
    w ∈ peelStep R D ↔ w ∈ D ∧ ¬ HasStrictlyPrivateCont R D w := by
  simp [peelStep]

theorem peelStep_subset (R : W → X → Prop) (D : Finset W) :
    peelStep R D ⊆ D := by
  intro w hw
  exact (mem_peelStep R D w).mp hw |>.1

theorem peelStep_mono (R : W → X → Prop) {F D : Finset W} (hsub : F ⊆ D) :
    peelStep R F ⊆ peelStep R D := by
  intro w hw
  rw [mem_peelStep] at hw ⊢
  refine ⟨hsub hw.1, ?_⟩
  intro ⟨x, hRx, hExcl⟩
  exact hw.2 ⟨x, hRx, fun v hv => hExcl v (hsub hv)⟩

/-- A `k`-tier static assignment on `D` assigns each `w ∈ D` a tier `< k` so
that `w` has a private continuation among `{v ∈ D | tier v ≤ tier w}`. -/
def StaticTiering (R : W → X → Prop) (D : Finset W) (k : ℕ) : Prop :=
  ∃ tier : W → ℕ, (∀ w ∈ D, tier w < k) ∧
    ∀ w ∈ D, HasPrivateCont R (fun u _ => tier u) D w

/-- If `D` admits a `k`-tier static assignment, then `k` simultaneous rounds of
`peelStep` empty `D`. -/
theorem peel_empty_of_staticTiering (R : W → X → Prop) {D : Finset W} {k : ℕ}
    (hTier : StaticTiering R D k) :
    (peelStep R)^[k] D = ∅ := by
  obtain ⟨tier, hlt, hPriv⟩ := hTier
  induction k generalizing D with
  | zero =>
    have hEmpty : D = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      exact Nat.not_lt_zero _ (hlt w hw)
    simpa using hEmpty
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    · intro w hw
      rw [mem_peelStep] at hw
      have hwlt : tier w < k + 1 := hlt w hw.1
      by_contra hNotLt
      have hEq : tier w = k := by omega
      apply hw.2
      obtain ⟨x, hRx, hNotBeat⟩ := hPriv w hw.1
      refine ⟨x, hRx, fun v hv hne hRvx => ?_⟩
      have hvle : tier v ≤ tier w := by
        have hvlt := hlt v hv
        omega
      exact hNotBeat v hv hne hRvx hvle
    · intro w hw
      exact hasPrivateCont_of_subset R (fun u _ => tier u) (peelStep_subset R D)
        (hPriv w (peelStep_subset R D hw))

/-- Conversely, if `k` simultaneous rounds of `peelStep` empty `D`, then `D`
admits a `k`-tier static assignment. -/
theorem staticTiering_of_peel_empty (R : W → X → Prop) {D : Finset W} {k : ℕ}
    (hEmpty : (peelStep R)^[k] D = ∅) :
    StaticTiering R D k := by
  induction k generalizing D with
  | zero =>
    have hD : D = ∅ := by simpa using hEmpty
    refine ⟨fun _ => 0, ?_, ?_⟩ <;> simp [hD]
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hEmpty
    obtain ⟨tier', hlt', hPriv'⟩ := ih hEmpty
    let _ : DecidablePred (· ∈ peelStep R D) := Classical.decPred _
    refine ⟨fun w => if w ∈ peelStep R D then tier' w else k, ?_, ?_⟩
    · intro w _
      by_cases hw' : w ∈ peelStep R D
      · simp only [hw', ↓reduceIte]
        exact Nat.lt_succ_of_lt (hlt' w hw')
      · simp only [hw', ↓reduceIte]
        exact Nat.lt_succ_self k
    · intro w hw
      by_cases hw' : w ∈ peelStep R D
      · obtain ⟨x, hRx, hNotBeat⟩ := hPriv' w hw'
        refine ⟨x, hRx, fun v _ hne hRvx hle => ?_⟩
        by_cases hv' : v ∈ peelStep R D
        · simp only [hw', hv', ↓reduceIte] at hle
          exact hNotBeat v hv' hne hRvx hle
        · simp only [hw', hv', ↓reduceIte] at hle
          have := hlt' w hw'
          omega
      · have hStrict : HasStrictlyPrivateCont R D w := by
          by_contra hNotStrict
          exact hw' ((mem_peelStep R D w).mpr ⟨hw, hNotStrict⟩)
        obtain ⟨x, hRx, hExcl⟩ := hStrict
        exact ⟨x, hRx, fun v hv hne hRvx _ => hExcl v hv hne hRvx⟩

/-- Simultaneous peeling characterizes the exact minimum number of static tiers:
`D` admits a `k`-tier static assignment iff `k` peeling rounds empty `D`. -/
theorem staticTiering_iff_peel_empty (R : W → X → Prop) (D : Finset W) (k : ℕ) :
    StaticTiering R D k ↔ (peelStep R)^[k] D = ∅ :=
  ⟨peel_empty_of_staticTiering R, staticTiering_of_peel_empty R⟩

/-- `Fin k`-valued forward peeling theorem: any `tier : W → Fin k` making every
`w ∈ D` private among `{v ∈ D | tier v ≤ tier w}` ensures `k` peeling rounds
empty `D`. -/
theorem peel_empty_of_fin_tiering (R : W → X → Prop) {D : Finset W} {k : ℕ}
    (tier : W → Fin k)
    (hPriv : ∀ w ∈ D, HasPrivateCont R (fun u _ => tier u) D w) :
    (peelStep R)^[k] D = ∅ := by
  apply peel_empty_of_staticTiering R
  refine ⟨fun w => (tier w).val, fun w _ => (tier w).isLt, ?_⟩
  intro w hw
  obtain ⟨x, hRx, hNotBeat⟩ := hPriv w hw
  exact ⟨x, hRx, fun v hv hne hRvx hle => hNotBeat v hv hne hRvx hle⟩

/-- `Fin k`-valued converse peeling theorem: for `0 < k`, if `k` peeling rounds
empty `D`, there exists an exact `k`-tier assignment `tier : W → Fin k`. -/
theorem exists_fin_tiering_of_peel_empty (R : W → X → Prop) {D : Finset W} {k : ℕ}
    (hk : 0 < k) (hEmpty : (peelStep R)^[k] D = ∅) :
    ∃ tier : W → Fin k, ∀ w ∈ D, HasPrivateCont R (fun u _ => tier u) D w := by
  obtain ⟨tier, hlt, hPriv⟩ := staticTiering_of_peel_empty R hEmpty
  let _ : DecidablePred (· ∈ D) := Classical.decPred _
  refine ⟨fun w => if hw : w ∈ D then ⟨tier w, hlt w hw⟩ else ⟨0, hk⟩, ?_⟩
  intro w hw
  obtain ⟨x, hRx, hNotBeat⟩ := hPriv w hw
  refine ⟨x, hRx, fun v hv hne hRvx hle => ?_⟩
  have hle' : tier v ≤ tier w := by
    simpa [hv, hw, Fin.le_def] using hle
  exact hNotBeat v hv hne hRvx hle'

/-- For any positive `k`, a `Fin k` static tiering exists iff `k` rounds of
`peelStep` reduce `D` to `∅`. -/
theorem fin_tiering_iff_peel_empty (R : W → X → Prop) (D : Finset W) {k : ℕ} (hk : 0 < k) :
    (∃ tier : W → Fin k, ∀ w ∈ D, HasPrivateCont R (fun u _ => tier u) D w) ↔
      (peelStep R)^[k] D = ∅ :=
  ⟨fun ⟨tier, hPriv⟩ => peel_empty_of_fin_tiering R tier hPriv,
   exists_fin_tiering_of_peel_empty R hk⟩

/-- Any peeling-fixed subset `F ⊆ D` survives arbitrarily many peeling rounds. -/
theorem subset_iterate_peelStep_of_fixed (R : W → X → Prop) {F D : Finset W}
    (hFD : F ⊆ D) (hFixed : peelStep R F = F) (k : ℕ) :
    F ⊆ (peelStep R)^[k] D := by
  induction k generalizing D with
  | zero => simpa using hFD
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    calc
      F = peelStep R F := hFixed.symm
      _ ⊆ peelStep R D := peelStep_mono R hFD

/-- A nonempty peeling-fixed subset precludes any static tiering of any finite
number of tiers. -/
theorem no_staticTiering_of_fixed_subset (R : W → X → Prop) {F D : Finset W}
    (hFD : F ⊆ D) (hFixed : peelStep R F = F) (hNonempty : F.Nonempty) (k : ℕ) :
    ¬ StaticTiering R D k := by
  intro hTier
  have hEmpty := peel_empty_of_staticTiering R hTier
  have hSub := subset_iterate_peelStep_of_fixed R hFD hFixed k
  rw [hEmpty] at hSub
  obtain ⟨w, hw⟩ := hNonempty
  exact Finset.notMem_empty w (hSub hw)

theorem no_fin_tiering_of_fixed_subset (R : W → X → Prop) {F D : Finset W}
    (hFD : F ⊆ D) (hFixed : peelStep R F = F) (hNonempty : F.Nonempty)
    (k : ℕ) (tier : W → Fin k) :
    ¬ (∀ w ∈ D, HasPrivateCont R (fun u _ => tier u) D w) := by
  intro hPriv
  have hEmpty := peel_empty_of_fin_tiering R tier hPriv
  have hSub := subset_iterate_peelStep_of_fixed R hFD hFixed k
  rw [hEmpty] at hSub
  obtain ⟨w, hw⟩ := hNonempty
  exact Finset.notMem_empty w (hSub hw)

/-- Stronger obstruction: a nonempty peeling-fixed subset precludes EVERY
static witness-only linearly ordered cost `cost : W → P`. -/
theorem no_linear_cost_of_fixed_subset {P : Type*} [LinearOrder P]
    (R : W → X → Prop) {F D : Finset W}
    (hFD : F ⊆ D) (hFixed : peelStep R F = F) (hNonempty : F.Nonempty)
    (cost : W → P) :
    ¬ (∀ w ∈ D, HasPrivateCont R (fun u _ => cost u) D w) := by
  intro hPriv
  obtain ⟨wMax, hwMaxF, hMax⟩ := Finset.exists_max_image F cost hNonempty
  obtain ⟨x, hRx, hNotBeat⟩ := hPriv wMax (hFD hwMaxF)
  have hStrict : HasStrictlyPrivateCont R F wMax :=
    ⟨x, hRx, fun v hvF hne hRvx => hNotBeat v (hFD hvF) hne hRvx (hMax v hvF)⟩
  have hInPeel : wMax ∈ peelStep R F := hFixed.symm ▸ hwMaxF
  exact (mem_peelStep R F wMax).mp hInPeel |>.2 hStrict

end ParallelPeeling

/-! ## Section 2: Survival under change of observation and branching pullback -/

section ObservationChange

variable {W W' W'' : Type*}

/-- Retained subset `D` preserves observation test `A` on pool `S` when `S`
hitting `A` implies `D` hits `A`. -/
def PreservesTest (D S A : Finset W) : Prop :=
  (∃ w ∈ S, w ∈ A) → (∃ v ∈ D, v ∈ A)

theorem preservesTest_refl (S A : Finset W) : PreservesTest S S A := id

theorem preservesTest_trans {E D S A : Finset W}
    (hED : PreservesTest E D A) (hDS : PreservesTest D S A) :
    PreservesTest E S A :=
  fun h => hED (hDS h)

theorem preservesTest_mono_left {D₁ D₂ S A : Finset W}
    (hsub : D₁ ⊆ D₂) (hP : PreservesTest D₁ S A) :
    PreservesTest D₂ S A := by
  intro h
  obtain ⟨v, hv, hvA⟩ := hP h
  exact ⟨v, hsub hv, hvA⟩

/-- Constructive separating pool for a witness `w ∈ B`: all elements outside `B`
together with `w`. -/
def separatingPool [Fintype W] [DecidableEq W] (B : Finset W) (w : W) : Finset W :=
  insert w (Finset.univ \ B)

/-- Constructive separating retained subset: all elements outside `B`. -/
def separatingRetained [Fintype W] [DecidableEq W] (B : Finset W) : Finset W :=
  Finset.univ \ B

/-- If `w ∈ B` belongs to no old test `A ∈ Old` contained in `B`, then the
explicit pair `(separatingRetained B, separatingPool B w)` preserves every old
test in `Old` while breaking `B`. -/
theorem separatingOffer_breaks_new_test [Fintype W] [DecidableEq W]
    (Old : Set (Finset W)) (B : Finset W) {w : W}
    (hwB : w ∈ B) (hNotCovered : ∀ A ∈ Old, w ∈ A → ¬ (A ⊆ B)) :
    separatingRetained B ⊆ separatingPool B w ∧
    (∀ A ∈ Old, PreservesTest (separatingRetained B) (separatingPool B w) A) ∧
    ¬ PreservesTest (separatingRetained B) (separatingPool B w) B := by
  refine ⟨Finset.subset_insert w (Finset.univ \ B), ?_, ?_⟩
  · intro A hAOld ⟨u, huS, huA⟩
    rw [separatingPool, Finset.mem_insert] at huS
    rcases huS with rfl | huDiff
    · have hNotSub : ¬ (A ⊆ B) := hNotCovered A hAOld huA
      rw [Finset.not_subset] at hNotSub
      obtain ⟨v, hvA, hvNotB⟩ := hNotSub
      exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvNotB⟩, hvA⟩
    · exact ⟨u, huDiff, huA⟩
  · intro hPresB
    have hHitS : ∃ u ∈ separatingPool B w, u ∈ B :=
      ⟨w, Finset.mem_insert_self w _, hwB⟩
    obtain ⟨v, hvD, hvB⟩ := hPresB hHitS
    exact (Finset.mem_sdiff.mp hvD).2 hvB

/-- Exact observation-change survival theorem: every compression `D ⊆ S`
preserving all old tests `Old` also preserves a new test `B` iff every witness
in `B` is covered by some old test `A ∈ Old` contained in `B`. -/
theorem all_compressions_survive_iff_union [Fintype W] [DecidableEq W]
    (Old : Set (Finset W)) (B : Finset W) :
    (∀ S D : Finset W, D ⊆ S → (∀ A ∈ Old, PreservesTest D S A) → PreservesTest D S B) ↔
      (∀ w ∈ B, ∃ A ∈ Old, w ∈ A ∧ A ⊆ B) := by
  constructor
  · intro hSurv w hwB
    by_contra hNo
    have hNotCov : ∀ A ∈ Old, w ∈ A → ¬ (A ⊆ B) :=
      fun A hAOld hwA hSub => hNo ⟨A, hAOld, hwA, hSub⟩
    obtain ⟨hSub, hPresOld, hNotPresB⟩ := separatingOffer_breaks_new_test Old B hwB hNotCov
    exact hNotPresB (hSurv _ _ hSub hPresOld)
  · intro hCov S D _ hPresOld ⟨w, hwS, hwB⟩
    obtain ⟨A, hAOld, hwA, hAB⟩ := hCov w hwB
    obtain ⟨v, hvD, hvA⟩ := hPresOld A hAOld ⟨w, hwS, hwA⟩
    exact ⟨v, hvD, hAB hvA⟩

/-- Equivalent finitary union form: the pointwise covering condition holds iff
`B` is literally the finite union (`Finset.biUnion`) of a finite subfamily of
`Old`. -/
theorem union_characterization_iff_biUnion [DecidableEq W]
    (Old : Set (Finset W)) (B : Finset W) :
    (∀ w ∈ B, ∃ A ∈ Old, w ∈ A ∧ A ⊆ B) ↔
      ∃ F : Finset (Finset W), (∀ A ∈ F, A ∈ Old) ∧ F.biUnion id = B := by
  constructor
  · intro hCov
    choose pick hPick using fun w : {w // w ∈ B} => hCov w.1 w.2
    refine ⟨B.attach.image pick, ?_, ?_⟩
    · intro A hA
      rw [Finset.mem_image] at hA
      obtain ⟨w, _, rfl⟩ := hA
      exact (hPick w).1
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, id_eq]
      constructor
      · rintro ⟨A, ⟨w, hwB, rfl⟩, hxA⟩
        exact (hPick ⟨w, hwB⟩).2.2 hxA
      · intro hxB
        exact ⟨pick ⟨x, hxB⟩, ⟨x, hxB, rfl⟩, (hPick ⟨x, hxB⟩).2.1⟩
  · rintro ⟨F, hFOld, rfl⟩ w hw
    rw [Finset.mem_biUnion] at hw
    obtain ⟨A, hAF, hwA⟩ := hw
    refine ⟨A, hFOld A hAF, hwA, ?_⟩
    intro u huA
    exact Finset.mem_biUnion.mpr ⟨A, hAF, huA⟩

/-- Relational pullback of a future observation test `B` across a branching
transition relation `Step`. -/
noncomputable def pullback [Fintype W] (Step : W → W' → Prop) (B : Finset W') : Finset W :=
  @Finset.filter W (fun w => ∃ w' ∈ B, Step w w') (Classical.decPred _) Finset.univ

@[simp] theorem mem_pullback [Fintype W] (Step : W → W' → Prop) (B : Finset W') (w : W) :
    w ∈ pullback Step B ↔ ∃ w' ∈ B, Step w w' := by
  simp [pullback]

/-- Relational composition of two branching transition steps. -/
def relComp (Step₁ : W → W' → Prop) (Step₂ : W' → W'' → Prop) : W → W'' → Prop :=
  fun w w'' => ∃ w', Step₁ w w' ∧ Step₂ w' w''

/-- Pullback commutes contravariantly with relational composition. -/
theorem pullback_comp [Fintype W] [Fintype W']
    (Step₁ : W → W' → Prop) (Step₂ : W' → W'' → Prop) (B : Finset W'') :
    pullback (relComp Step₁ Step₂) B = pullback Step₁ (pullback Step₂ B) := by
  ext w
  simp only [mem_pullback, relComp]
  constructor
  · rintro ⟨w'', hw'', w', h1, h2⟩
    exact ⟨w', ⟨w'', hw'', h2⟩, h1⟩
  · rintro ⟨w', ⟨w'', hw'', h2⟩, h1⟩
    exact ⟨w'', hw'', w', h1, h2⟩

/-- Reachable post-image of a witness pool `S` under a branching transition
relation `Step`. -/
noncomputable def postImage [Fintype W'] (Step : W → W' → Prop) (S : Finset W) : Finset W' :=
  @Finset.filter W' (fun w' => ∃ w ∈ S, Step w w') (Classical.decPred _) Finset.univ

@[simp] theorem mem_postImage [Fintype W'] (Step : W → W' → Prop) (S : Finset W) (w' : W') :
    w' ∈ postImage Step S ↔ ∃ w ∈ S, Step w w' := by
  simp [postImage]

/-- Preserving the pulled-back test is equivalent to preserving the existence of
a transition into `B`. -/
theorem preservesTest_pullback [Fintype W]
    (Step : W → W' → Prop) (D S : Finset W) (B : Finset W') :
    PreservesTest D S (pullback Step B) ↔
      ((∃ w ∈ S, ∃ w' ∈ B, Step w w') → (∃ v ∈ D, ∃ w' ∈ B, Step v w')) := by
  simp [PreservesTest, mem_pullback]

/-- Preserving future observation `B` on the post-image after a branching
transition `Step` is equivalent to preserving `pullback Step B` before the
transition. -/
theorem preservesTest_postImage_iff_pullback [Fintype W] [Fintype W']
    (Step : W → W' → Prop) (D S : Finset W) (B : Finset W') :
    PreservesTest (postImage Step D) (postImage Step S) B ↔
      PreservesTest D S (pullback Step B) := by
  simp only [PreservesTest, mem_postImage, mem_pullback]
  constructor
  · intro h ⟨w, hwS, w', hw'B, hStep⟩
    obtain ⟨v', ⟨v, hvD, hvStep⟩, hv'B⟩ := h ⟨w', ⟨w, hwS, hStep⟩, hw'B⟩
    exact ⟨v, hvD, v', hv'B, hvStep⟩
  · intro h ⟨w', ⟨w, hwS, hStep⟩, hw'B⟩
    obtain ⟨v, hvD, v', hv'B, hvStep⟩ := h ⟨w, hwS, w', hw'B, hStep⟩
    exact ⟨v', ⟨v, hvD, hvStep⟩, hv'B⟩

/-- Combined observation-change and branching-transition survival criterion:
every compression preserving `Old` survives observation `B` after `Step` iff
`pullback Step B` is covered by old tests in `Old`. -/
theorem all_compressions_survive_postImage_iff_pullback_union
    [Fintype W] [DecidableEq W] [Fintype W']
    (Step : W → W' → Prop) (Old : Set (Finset W)) (B : Finset W') :
    (∀ S D : Finset W, D ⊆ S → (∀ A ∈ Old, PreservesTest D S A) →
        PreservesTest (postImage Step D) (postImage Step S) B) ↔
      (∀ w ∈ pullback Step B, ∃ A ∈ Old, w ∈ A ∧ A ⊆ pullback Step B) := by
  simp_rw [preservesTest_postImage_iff_pullback]
  exact all_compressions_survive_iff_union Old (pullback Step B)

end ObservationChange

/-! ## Section 3: Exact query-interface cost separation (`2^n - n - 1` vs `n - 1` vs `n`) -/

section QuerySeparation

/-- All subsets of `Fin n` of cardinality at least `2`. -/
def nontrivialSubsets (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card)

@[simp] theorem mem_nontrivialSubsets {n : ℕ} (S : Finset (Fin n)) :
    S ∈ nontrivialSubsets n ↔ 2 ≤ S.card := by
  simp [nontrivialSubsets]

/-- Exact cardinality of the family of nontrivial subsets: `2^n - n - 1`. -/
theorem card_nontrivialSubsets (n : ℕ) :
    (nontrivialSubsets n).card = 2 ^ n - n - 1 := by
  let zeros : Finset (Finset (Fin n)) := {∅}
  let ones : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).image (fun i => ({i} : Finset (Fin n)))
  have hZerosCard : zeros.card = 1 := Finset.card_singleton ∅
  have hOnesCard : ones.card = n := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
      Fintype.card_fin]
  have hDisj01 : Disjoint zeros ones := by
    rw [Finset.disjoint_left]
    intro S hS0 hS1
    have hEq : S = ∅ := Finset.mem_singleton.mp hS0
    rw [Finset.mem_image] at hS1
    obtain ⟨i, _, hi⟩ := hS1
    exact Finset.singleton_ne_empty i (hi.trans hEq)
  have hDisj012 : Disjoint (zeros ∪ ones) (nontrivialSubsets n) := by
    rw [Finset.disjoint_left]
    intro S hS01 hS2
    rw [mem_nontrivialSubsets] at hS2
    rw [Finset.mem_union] at hS01
    rcases hS01 with hS0 | hS1
    · have hEq : S = ∅ := Finset.mem_singleton.mp hS0
      subst hEq
      simp at hS2
    · rw [Finset.mem_image] at hS1
      obtain ⟨i, _, rfl⟩ := hS1
      simp at hS2
  have hUnion : (zeros ∪ ones) ∪ nontrivialSubsets n = Finset.univ := by
    ext S
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, mem_nontrivialSubsets, zeros, ones,
      Finset.mem_singleton, Finset.mem_image, true_and]
    rcases Nat.lt_trichotomy S.card 1 with hlt | heq | hgt
    · left; left
      exact Finset.card_eq_zero.mp (by omega)
    · left; right
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp heq
      exact ⟨i, hi.symm⟩
    · right
      omega
  have hTotal : ((zeros ∪ ones) ∪ nontrivialSubsets n).card = 2 ^ n := by
    rw [hUnion, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hDisj012, Finset.card_union_of_disjoint hDisj01,
    hZerosCard, hOnesCard] at hTotal
  omega

/-- Subset-budget inequality for a single subset `S ⊆ Fin n`. -/
def SubsetFeasible {n : ℕ} (S : Finset (Fin n)) (b : Fin n → ℚ) : Prop :=
  ((S.card : ℚ) * ((S.card : ℚ) - 1)) ≤ ∑ i ∈ S, b i

instance {n : ℕ} (S : Finset (Fin n)) (b : Fin n → ℚ) :
    Decidable (SubsetFeasible S b) :=
  inferInstanceAs (Decidable (((S.card : ℚ) * ((S.card : ℚ) - 1)) ≤ ∑ i ∈ S, b i))

/-- Global subset-budget feasibility across all nontrivial subsets of `Fin n`. -/
def Feasible (n : ℕ) (b : Fin n → ℚ) : Prop :=
  ∀ S : Finset (Fin n), 2 ≤ S.card → SubsetFeasible S b

/-- Uniformly feasible profile `b i = n`, passing every subset inequality. -/
def allPassProfile (n : ℕ) : Fin n → ℚ := fun _ => (n : ℚ)

theorem allPassProfile_feasible (n : ℕ) : Feasible n (allPassProfile n) := by
  intro S _
  simp only [SubsetFeasible, allPassProfile, Finset.sum_const, nsmul_eq_mul]
  have hCardLe : (S.card : ℚ) ≤ (n : ℚ) := by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hCardNonneg : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
  nlinarith

/-- Explicit rational profile designed to fail ONLY the inequality for `S`
among all nontrivial subsets of `Fin n`. -/
def uniqueFailureProfile {n : ℕ} (S : Finset (Fin n)) : Fin n → ℚ :=
  fun i => if i ∈ S then (S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ)) else (2 * (n : ℚ))

theorem uniqueFailureProfile_fails_self {n : ℕ} {S : Finset (Fin n)} (hS : 2 ≤ S.card) :
    ¬ SubsetFeasible S (uniqueFailureProfile S) := by
  simp only [SubsetFeasible, uniqueFailureProfile, not_le]
  have hSum : ∑ i ∈ S, (if i ∈ S then (S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ))
      else (2 * (n : ℚ))) =
      (S.card : ℚ) * ((S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ))) := by
    calc
      ∑ i ∈ S, (if i ∈ S then (S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ)) else (2 * (n : ℚ)))
          = ∑ _i ∈ S, ((S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ))) :=
            Finset.sum_congr rfl (fun i hi => by simp only [hi, ↓reduceIte])
      _ = (S.card : ℚ) * ((S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  rw [hSum]
  have hsPos : (0 : ℚ) < (S.card : ℚ) := by exact_mod_cast (by omega : 0 < S.card)
  have hsNe : (S.card : ℚ) ≠ 0 := ne_of_gt hsPos
  have hCancel : (S.card : ℚ) * (1 / (2 * (S.card : ℚ))) = 1 / 2 := by
    field_simp [hsNe]
  nlinarith

theorem uniqueFailureProfile_passes_other {n : ℕ} {S T : Finset (Fin n)}
    (hS : 2 ≤ S.card) (hT : 2 ≤ T.card) (hNe : T ≠ S) :
    SubsetFeasible T (uniqueFailureProfile S) := by
  simp only [SubsetFeasible, uniqueFailureProfile]
  have hsPos : (0 : ℚ) < (S.card : ℚ) := by exact_mod_cast (by omega : 0 < S.card)
  have hsGe2 : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hS
  have htGe2 : (2 : ℚ) ≤ (T.card : ℚ) := by exact_mod_cast hT
  have htLeN : (T.card : ℚ) ≤ (n : ℚ) := by
    exact_mod_cast (Finset.card_le_univ T).trans_eq (Fintype.card_fin n)
  by_cases hSub : T ⊆ S
  · have hSum : ∑ i ∈ T, (if i ∈ S then (S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ))
        else (2 * (n : ℚ))) =
        (T.card : ℚ) * ((S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ))) := by
      calc
        ∑ i ∈ T, (if i ∈ S then (S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ)) else (2 * (n : ℚ)))
            = ∑ _i ∈ T, ((S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ))) :=
              Finset.sum_congr rfl (fun i hi => by simp only [hSub hi, ↓reduceIte])
        _ = (T.card : ℚ) * ((S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    rw [hSum]
    have hSSub : T ⊂ S := lt_of_le_of_ne hSub hNe
    have htLtS : T.card + 1 ≤ S.card := Finset.card_lt_card hSSub
    have htLeS1 : (T.card : ℚ) + 1 ≤ (S.card : ℚ) := by exact_mod_cast htLtS
    have hFrac : (T.card : ℚ) * (1 / (2 * (S.card : ℚ))) ≤ 1 / 2 := by
      have hTwoS : (0 : ℚ) < 2 * (S.card : ℚ) := by linarith
      rw [mul_one_div, div_le_div_iff₀ hTwoS (by norm_num : (0 : ℚ) < 2)]
      linarith
    nlinarith
  · have hSplit : ∑ i ∈ T, (if i ∈ S then (S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ))
        else (2 * (n : ℚ))) =
        ((T ∩ S).card : ℚ) * ((S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ))) +
        ((T \ S).card : ℚ) * (2 * (n : ℚ)) := by
      have hDisj : Disjoint (T ∩ S) (T \ S) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
      have hUnion : (T ∩ S) ∪ (T \ S) = T := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have h1 : ∑ i ∈ T ∩ S, (if i ∈ S then (S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ))
          else (2 * (n : ℚ))) =
          ((T ∩ S).card : ℚ) * ((S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ))) := by
        calc
          ∑ i ∈ T ∩ S, (if i ∈ S then (S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ))
              else (2 * (n : ℚ)))
              = ∑ _i ∈ T ∩ S, ((S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ))) :=
                Finset.sum_congr rfl (fun i hi => by simp only [(Finset.mem_inter.mp hi).2, ↓reduceIte])
          _ = ((T ∩ S).card : ℚ) * ((S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ i ∈ T \ S, (if i ∈ S then (S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ))
          else (2 * (n : ℚ))) =
          ((T \ S).card : ℚ) * (2 * (n : ℚ)) := by
        calc
          ∑ i ∈ T \ S, (if i ∈ S then (S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ))
              else (2 * (n : ℚ)))
              = ∑ _i ∈ T \ S, (2 * (n : ℚ)) :=
                Finset.sum_congr rfl (fun i hi => by simp only [(Finset.mem_sdiff.mp hi).2, ↓reduceIte])
          _ = ((T \ S).card : ℚ) * (2 * (n : ℚ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      calc
        ∑ i ∈ T, (if i ∈ S then (S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ)) else (2 * (n : ℚ)))
            = ∑ i ∈ (T ∩ S) ∪ (T \ S),
                (if i ∈ S then (S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ)) else (2 * (n : ℚ))) := by
                rw [hUnion]
        _ = (∑ i ∈ T ∩ S, (if i ∈ S then (S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ))
              else (2 * (n : ℚ)))) +
            (∑ i ∈ T \ S, (if i ∈ S then (S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ))
              else (2 * (n : ℚ)))) := Finset.sum_union hDisj
        _ = ((T ∩ S).card : ℚ) * ((S.card : ℚ) - 1 - 1 / (2 * (S.card : ℚ))) +
            ((T \ S).card : ℚ) * (2 * (n : ℚ)) := by rw [h1, h2]
    rw [hSplit]
    set a : ℚ := ((T ∩ S).card : ℚ)
    set c : ℚ := ((T \ S).card : ℚ)
    have hCardSumNat : (T ∩ S).card + (T \ S).card = T.card :=
      Finset.card_inter_add_card_sdiff T S
    have hCardSum : a + c = (T.card : ℚ) := by
      dsimp [a, c]
      exact_mod_cast hCardSumNat
    have haNonneg : (0 : ℚ) ≤ a := Nat.cast_nonneg _
    have haLeS : a ≤ (S.card : ℚ) := by
      dsimp [a]
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have hcPosNat : 1 ≤ (T \ S).card := by
      rw [Finset.not_subset] at hSub
      obtain ⟨j, hjT, hjNotS⟩ := hSub
      exact Finset.one_le_card.mpr ⟨j, Finset.mem_sdiff.mpr ⟨hjT, hjNotS⟩⟩
    have hcGe1 : (1 : ℚ) ≤ c := by
      dsimp [c]
      exact_mod_cast hcPosNat
    have hFrac : a * (1 / (2 * (S.card : ℚ))) ≤ 1 / 2 := by
      have hTwoS : (0 : ℚ) < 2 * (S.card : ℚ) := by linarith
      rw [mul_one_div, div_le_div_iff₀ hTwoS (by norm_num : (0 : ℚ) < 2)]
      linarith
    have hQuad : a * ((a : ℚ) - 1) ≤ a * ((S.card : ℚ) - 1) := by nlinarith
    have hGap : (T.card : ℚ) * ((T.card : ℚ) - 1) + 1 / 2 ≤
        a * (a - 1) + c * (2 * (n : ℚ)) := by
      rw [← hCardSum] at htLeN ⊢
      nlinarith
    nlinarith

/-- Unique-failure witness theorem: every nontrivial subset `S` has an explicit
rational profile failing ONLY `S` and passing every other nontrivial subset. -/
theorem exists_unique_failure_profile {n : ℕ} {S : Finset (Fin n)} (hS : S ∈ nontrivialSubsets n) :
    ∃ b : Fin n → ℚ,
      ¬ SubsetFeasible S b ∧
      ∀ T ∈ nontrivialSubsets n, T ≠ S → SubsetFeasible T b := by
  rw [mem_nontrivialSubsets] at hS
  refine ⟨uniqueFailureProfile S, uniqueFailureProfile_fails_self hS, ?_⟩
  intro T hT hNe
  rw [mem_nontrivialSubsets] at hT
  exact uniqueFailureProfile_passes_other hS hT hNe

/-- Adaptive deterministic pass/fail decision tree querying nontrivial subset
inequalities on `Fin n`. -/
inductive QueryTree (n : ℕ) where
  | leaf (result : Bool) : QueryTree n
  | branch (query : Finset (Fin n)) (hquery : 2 ≤ query.card)
      (onPass onFail : QueryTree n) : QueryTree n

namespace QueryTree

/-- Worst-case query depth of a pass/fail decision tree. -/
def depth {n : ℕ} : QueryTree n → ℕ
  | .leaf _ => 0
  | .branch _ _ onPass onFail => 1 + max onPass.depth onFail.depth

/-- Evaluation of a pass/fail decision tree on a budget profile `b`. -/
def eval {n : ℕ} (b : Fin n → ℚ) : QueryTree n → Bool
  | .leaf r => r
  | .branch S _ onPass onFail =>
      if ((S.card : ℚ) * ((S.card : ℚ) - 1)) ≤ ∑ i ∈ S, b i then
        onPass.eval b
      else
        onFail.eval b

/-- A decision tree decides `Feasible n` globally on all rational profiles. -/
def DecidesFeasible {n : ℕ} (t : QueryTree n) : Prop :=
  ∀ b : Fin n → ℚ, t.eval b = true ↔ Feasible n b

/-- Set of queries inspected along the all-pass branch of `t`. -/
def passPathQueries {n : ℕ} : QueryTree n → Finset (Finset (Fin n))
  | .leaf _ => ∅
  | .branch S _ onPass _ => insert S onPass.passPathQueries

theorem card_passPathQueries_le_depth {n : ℕ} (t : QueryTree n) :
    t.passPathQueries.card ≤ t.depth := by
  induction t with
  | leaf _ => simp [passPathQueries, depth]
  | branch S _ onPass onFail ihPass _ =>
    simp only [passPathQueries, depth]
    have hCard := Finset.card_insert_le S onPass.passPathQueries
    have hMax : onPass.depth ≤ max onPass.depth onFail.depth := le_max_left _ _
    omega

theorem mem_passPathQueries_card_ge_two {n : ℕ} (t : QueryTree n) {S : Finset (Fin n)}
    (hS : S ∈ t.passPathQueries) : 2 ≤ S.card := by
  induction t with
  | leaf _ => simp [passPathQueries] at hS
  | branch Q hQ onPass _ ihPass _ =>
    simp only [passPathQueries, Finset.mem_insert] at hS
    rcases hS with rfl | hRest
    · exact hQ
    · exact ihPass hRest

theorem eval_eq_of_pass_on_passPath {n : ℕ} (t : QueryTree n) {b₁ b₂ : Fin n → ℚ}
    (h₁ : ∀ S ∈ t.passPathQueries, SubsetFeasible S b₁)
    (h₂ : ∀ S ∈ t.passPathQueries, SubsetFeasible S b₂) :
    t.eval b₁ = t.eval b₂ := by
  induction t with
  | leaf _ => rfl
  | branch S _ onPass _ ihPass _ =>
    have hS1 : SubsetFeasible S b₁ := h₁ S (by simp [passPathQueries])
    have hS2 : SubsetFeasible S b₂ := h₂ S (by simp [passPathQueries])
    simp only [eval, SubsetFeasible] at hS1 hS2 ⊢
    simp only [hS1, hS2, ↓reduceIte]
    exact ihPass
      (fun Q hQ => h₁ Q (by simp [passPathQueries, hQ]))
      (fun Q hQ => h₂ Q (by simp [passPathQueries, hQ]))

/-- Sequential conjunction tree testing a finite list of nontrivial subsets. -/
def conjunction {n : ℕ} : List {S : Finset (Fin n) // 2 ≤ S.card} → QueryTree n
  | [] => .leaf true
  | ⟨S, hS⟩ :: rest => .branch S hS (conjunction rest) (.leaf false)

theorem depth_conjunction {n : ℕ} (qs : List {S : Finset (Fin n) // 2 ≤ S.card}) :
    (conjunction qs).depth = qs.length := by
  induction qs with
  | nil => rfl
  | cons q rest ih =>
    simp [conjunction, depth, ih]
    omega

theorem eval_conjunction {n : ℕ} (qs : List {S : Finset (Fin n) // 2 ≤ S.card})
    (b : Fin n → ℚ) :
    (conjunction qs).eval b = true ↔ ∀ q ∈ qs, SubsetFeasible q.1 b := by
  induction qs with
  | nil => simp [conjunction, eval]
  | cons q rest ih =>
    simp only [conjunction, eval, List.mem_cons, forall_eq_or_imp]
    by_cases hq : SubsetFeasible q.1 b
    · have hq' : ((q.1.card : ℚ) * ((q.1.card : ℚ) - 1)) ≤ ∑ i ∈ q.1, b i := hq
      simp only [hq', ↓reduceIte, ih]
      simp [hq]
    · have hq' : ¬ (((q.1.card : ℚ) * ((q.1.card : ℚ) - 1)) ≤ ∑ i ∈ q.1, b i) := hq
      simp only [hq', ↓reduceIte]
      simp [hq]

end QueryTree

/-- Exact adaptive lower bound: every deterministic pass/fail decision tree
deciding `Feasible n` requires depth at least `2^n - n - 1`. -/
theorem adaptive_passFail_depth_ge {n : ℕ} (t : QueryTree n)
    (hDec : t.DecidesFeasible) :
    2 ^ n - n - 1 ≤ t.depth := by
  rw [← card_nontrivialSubsets n]
  refine le_trans (Finset.card_le_card ?_) (t.card_passPathQueries_le_depth)
  intro S hS
  by_contra hNotQueried
  rw [mem_nontrivialSubsets] at hS
  have hEq : t.eval (allPassProfile n) = t.eval (uniqueFailureProfile S) := by
    apply QueryTree.eval_eq_of_pass_on_passPath
    · intro T hT
      exact allPassProfile_feasible n T (t.mem_passPathQueries_card_ge_two hT)
    · intro T hT
      have hNe : T ≠ S := fun heq => hNotQueried (heq ▸ hT)
      exact uniqueFailureProfile_passes_other hS (t.mem_passPathQueries_card_ge_two hT) hNe
  have hPassAll : t.eval (allPassProfile n) = true :=
    (hDec (allPassProfile n)).mpr (allPassProfile_feasible n)
  have hPassS : t.eval (uniqueFailureProfile S) = true := hEq.symm.trans hPassAll
  have hFeasS : Feasible n (uniqueFailureProfile S) := (hDec (uniqueFailureProfile S)).mp hPassS
  exact uniqueFailureProfile_fails_self hS (hFeasS S hS)

/-- Exact adaptive upper bound: depth `2^n - n - 1` is attained by an adaptive
pass/fail decision tree deciding `Feasible n`. -/
theorem adaptive_passFail_depth_eq_attainable (n : ℕ) :
    ∃ t : QueryTree n, t.DecidesFeasible ∧ t.depth = 2 ^ n - n - 1 := by
  let qs : List {S : Finset (Fin n) // 2 ≤ S.card} :=
    ((nontrivialSubsets n).attach.toList).map fun s => ⟨s.1, (mem_nontrivialSubsets s.1).mp s.2⟩
  refine ⟨QueryTree.conjunction qs, ?_, ?_⟩
  · intro b
    rw [QueryTree.eval_conjunction]
    constructor
    · intro hAll S hS
      have hMem : S ∈ nontrivialSubsets n := (mem_nontrivialSubsets S).mpr hS
      have hAttach : ⟨S, hMem⟩ ∈ (nontrivialSubsets n).attach.toList := by
        rw [Finset.mem_toList]
        exact Finset.mem_attach _ ⟨S, hMem⟩
      have hInQs : (⟨S, hS⟩ : {S : Finset (Fin n) // 2 ≤ S.card}) ∈ qs :=
        List.mem_map.mpr ⟨⟨S, hMem⟩, hAttach, rfl⟩
      exact hAll ⟨S, hS⟩ hInQs
    · intro hFeas q _
      exact hFeas q.1 q.2
  · rw [QueryTree.depth_conjunction, List.length_map, Finset.length_toList,
      Finset.card_attach, card_nontrivialSubsets]

/-! ### Exponential collapse under a known weak order (`n - 1` prefix queries) -/

/-- The prefix subset `{0, ..., k - 1}` inside `Fin n`. -/
def prefixSet (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.val < k)

theorem prefixSet_eq_map {n k : ℕ} (hk : k ≤ n) :
    prefixSet n k = (Finset.univ : Finset (Fin k)).map
      ⟨fun j : Fin k => ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩,
       fun _ _ h => Fin.ext (Fin.mk.inj h)⟩ := by
  ext i
  simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro hi
    exact ⟨⟨i.val, hi⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    exact j.isLt

theorem card_prefixSet {n k : ℕ} (hk : k ≤ n) :
    (prefixSet n k).card = k := by
  rw [prefixSet_eq_map hk, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem strictMono_fin_le {k n : ℕ} (f : Fin k → Fin n) (hf : StrictMono f) :
    ∀ j : Fin k, j.val ≤ (f j).val := by
  intro ⟨m, hm⟩
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hm' : m < k := Nat.lt_of_succ_lt hm
    have hPrev : m ≤ (f ⟨m, hm'⟩).val := ih hm'
    have hStep : (f ⟨m, hm'⟩).val < (f ⟨m + 1, hm⟩).val :=
      hf (show (⟨m, hm'⟩ : Fin k) < ⟨m + 1, hm⟩ by simp [Fin.lt_def])
    dsimp only
    omega

/-- Under a weakly sorted budget vector `b`, every subset `S` has sum at least
that of the prefix of the same cardinality `S.card`. -/
theorem sum_prefixSet_le_of_monotone {n : ℕ} {b : Fin n → ℚ} (hb : Monotone b)
    (S : Finset (Fin n)) :
    ∑ i ∈ prefixSet n S.card, b i ≤ ∑ i ∈ S, b i := by
  have hk : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  let e : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
  let ι : Fin S.card ↪ Fin n :=
    ⟨fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩,
     fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  have hPrefixSum : ∑ i ∈ prefixSet n S.card, b i = ∑ j : Fin S.card, b (ι j) := by
    rw [prefixSet_eq_map hk, Finset.sum_map]
  have hSSum : ∑ i ∈ S, b i = ∑ j : Fin S.card, b (e j) := by
    have hMap : (Finset.univ : Finset (Fin S.card)).map e.toEmbedding = S := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨j, rfl⟩
        exact Finset.orderEmbOfFin_mem S rfl j
      · intro hi
        have hRange : i ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin S rfl]
          exact hi
        exact hRange
    conv_lhs => rw [← hMap]
    rw [Finset.sum_map]
    rfl
  rw [hPrefixSum, hSSum]
  refine Finset.sum_le_sum fun j _ => hb ?_
  exact strictMono_fin_le e e.strictMono j

/-- Exponential collapse under weak order: for monotone `b`, all `2^n - n - 1`
nontrivial subset inequalities are equivalent to the `n - 1` prefix
inequalities `k = 2, ..., n`. -/
theorem sorted_feasible_iff_prefixes {n : ℕ} {b : Fin n → ℚ} (hb : Monotone b) :
    Feasible n b ↔
      ∀ k : ℕ, 2 ≤ k → k ≤ n →
        ((k : ℚ) * ((k : ℚ) - 1)) ≤ ∑ i ∈ prefixSet n k, b i := by
  constructor
  · intro hFeas k hk2 hkn
    have hCard : (prefixSet n k).card = k := card_prefixSet hkn
    have hSub := hFeas (prefixSet n k) (by omega)
    simpa [SubsetFeasible, hCard] using hSub
  · intro hPref S hS
    have hSn : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
    exact le_trans (hPref S.card hS hSn) (sum_prefixSet_le_of_monotone hb S)

/-- Computable prefix query list of length `n - 1` covering `k = 2, ..., n`. -/
def prefixQueries (n : ℕ) : List {S : Finset (Fin n) // 2 ≤ S.card} :=
  (List.range (n - 1)).attach.map fun ⟨j, hj⟩ =>
    ⟨prefixSet n (j + 2), by
      have hjlt : j < n - 1 := List.mem_range.mp hj
      have hle : j + 2 ≤ n := by omega
      rw [card_prefixSet hle]
      omega⟩

theorem length_prefixQueries (n : ℕ) : (prefixQueries n).length = n - 1 := by
  simp [prefixQueries]

/-- Computable pass/fail decision tree of exact depth `n - 1` deciding
feasibility on all weakly sorted budget profiles. -/
def prefixQueryTree (n : ℕ) : QueryTree n :=
  QueryTree.conjunction (prefixQueries n)

theorem prefixQueryTree_depth (n : ℕ) : (prefixQueryTree n).depth = n - 1 := by
  rw [prefixQueryTree, QueryTree.depth_conjunction, length_prefixQueries]

theorem prefixQueryTree_decides_monotone {n : ℕ} {b : Fin n → ℚ} (hb : Monotone b) :
    (prefixQueryTree n).eval b = true ↔ Feasible n b := by
  rw [prefixQueryTree, QueryTree.eval_conjunction, sorted_feasible_iff_prefixes hb]
  constructor
  · intro hAll k hk2 hkn
    have hjlt : k - 2 < n - 1 := by omega
    have hMemRange : k - 2 ∈ List.range (n - 1) := List.mem_range.mpr hjlt
    have hIn : (⟨prefixSet n ((k - 2) + 2), by
        rw [card_prefixSet (by omega : (k - 2) + 2 ≤ n)]
        omega⟩ : {S : Finset (Fin n) // 2 ≤ S.card}) ∈ prefixQueries n := by
      unfold prefixQueries
      exact List.mem_map.mpr ⟨⟨k - 2, hMemRange⟩, List.mem_attach _ _, rfl⟩
    have hSub := hAll _ hIn
    have hEq : (k - 2) + 2 = k := by omega
    simp only [SubsetFeasible, hEq, card_prefixSet hkn] at hSub
    exact hSub
  · intro hPref q hq
    unfold prefixQueries at hq
    rw [List.mem_map] at hq
    obtain ⟨⟨j, hj⟩, _, rfl⟩ := hq
    have hjlt : j < n - 1 := List.mem_range.mp hj
    have hkn : j + 2 ≤ n := by omega
    simpa [SubsetFeasible, card_prefixSet hkn] using hPref (j + 2) (by omega) hkn

/-- Every unique-failure profile for a prefix `prefixSet n k` is itself
monotone, showing that `n - 1` is also the exact lower bound on monotone
inputs. -/
theorem uniqueFailureProfile_prefixSet_monotone {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    Monotone (uniqueFailureProfile (prefixSet n k)) := by
  intro i j hij
  have hCard : (prefixSet n k).card = k := card_prefixSet hkn
  simp only [uniqueFailureProfile, hCard]
  simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i.val < k
  · by_cases hj : j.val < k
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceIte]
      have hkPos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
      have hknQ : (k : ℚ) ≤ (n : ℚ) := by exact_mod_cast hkn
      have hInvNonneg : (0 : ℚ) ≤ 1 / (2 * (k : ℚ)) :=
        div_nonneg (by norm_num) (by linarith)
      linarith
  · have hj : ¬ j.val < k := fun hlt => hi (lt_of_le_of_lt hij hlt)
    simp [hi, hj]

/-- Exact lower bound on weakly sorted profiles: any decision tree deciding
`Feasible n` on all monotone inputs has depth at least `n - 1`. -/
theorem adaptive_monotone_depth_ge {n : ℕ} (t : QueryTree n)
    (hDec : ∀ b : Fin n → ℚ, Monotone b → (t.eval b = true ↔ Feasible n b)) :
    n - 1 ≤ t.depth := by
  let prefixes : Finset (Finset (Fin n)) :=
    (Finset.range (n - 1)).image (fun j => prefixSet n (j + 2))
  have hPrefCard : prefixes.card = n - 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hEq
    have ha' : a + 2 ≤ n := by have := Finset.mem_range.mp ha; omega
    have hb' : b + 2 ≤ n := by have := Finset.mem_range.mp hb; omega
    have hCardEq := congrArg Finset.card hEq
    rw [card_prefixSet ha', card_prefixSet hb'] at hCardEq
    omega
  rw [← hPrefCard]
  refine le_trans (Finset.card_le_card ?_) t.card_passPathQueries_le_depth
  intro S hS
  rw [Finset.mem_image] at hS
  obtain ⟨j, hj, rfl⟩ := hS
  have hjlt : j < n - 1 := Finset.mem_range.mp hj
  have hkn : j + 2 ≤ n := by omega
  have hSCard : 2 ≤ (prefixSet n (j + 2)).card := by rw [card_prefixSet hkn]; omega
  by_contra hNotQueried
  have hMonoAll : Monotone (allPassProfile n) := fun _ _ _ => le_rfl
  have hMonoS : Monotone (uniqueFailureProfile (prefixSet n (j + 2))) :=
    uniqueFailureProfile_prefixSet_monotone (by omega) hkn
  have hEq : t.eval (allPassProfile n) = t.eval (uniqueFailureProfile (prefixSet n (j + 2))) := by
    apply QueryTree.eval_eq_of_pass_on_passPath
    · intro T hT
      exact allPassProfile_feasible n T (t.mem_passPathQueries_card_ge_two hT)
    · intro T hT
      have hNe : T ≠ prefixSet n (j + 2) := fun heq => hNotQueried (heq ▸ hT)
      exact uniqueFailureProfile_passes_other hSCard (t.mem_passPathQueries_card_ge_two hT) hNe
  have hPassAll : t.eval (allPassProfile n) = true :=
    (hDec _ hMonoAll).mpr (allPassProfile_feasible n)
  have hFeasS : Feasible n (uniqueFailureProfile (prefixSet n (j + 2))) :=
    (hDec _ hMonoS).mp (hEq.symm.trans hPassAll)
  exact uniqueFailureProfile_fails_self hSCard (hFeasS _ hSCard)

/-! ### Exact numeric read sufficiency (`n` coordinate reads) -/

/-- Read each coordinate of `b : Fin n → ℚ` exactly once into a list of length
`n`. -/
def readBudgets {n : ℕ} (b : Fin n → ℚ) : List ℚ :=
  (List.finRange n).map b

theorem readBudgets_length {n : ℕ} (b : Fin n → ℚ) :
    (readBudgets b).length = n := by
  simp [readBudgets]

/-- Subset sum reconstructed purely from the `n` coordinate reads. -/
def subsetSumFromReads {n : ℕ} (vals : List ℚ) (S : Finset (Fin n)) : ℚ :=
  ∑ i ∈ S, vals.getD i.val 0

/-- Exact subset margin reconstructed purely from the `n` coordinate reads. -/
def subsetMarginFromReads {n : ℕ} (vals : List ℚ) (S : Finset (Fin n)) : ℚ :=
  subsetSumFromReads vals S - ((S.card : ℚ) * ((S.card : ℚ) - 1))

theorem subsetMarginFromReads_eq {n : ℕ} (b : Fin n → ℚ) (S : Finset (Fin n)) :
    subsetMarginFromReads (readBudgets b) S =
      (∑ i ∈ S, b i) - ((S.card : ℚ) * ((S.card : ℚ) - 1)) := by
  unfold subsetMarginFromReads subsetSumFromReads readBudgets
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlt : i.val < ((List.finRange n).map b).length := by simp [i.isLt]
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_finRange]
  simp

theorem feasible_iff_all_margins_nonneg {n : ℕ} (b : Fin n → ℚ) :
    Feasible n b ↔ ∀ S ∈ nontrivialSubsets n, 0 ≤ subsetMarginFromReads (readBudgets b) S := by
  simp only [Feasible, SubsetFeasible, mem_nontrivialSubsets, subsetMarginFromReads_eq, sub_nonneg]

/-- Computable feasibility decision from the `n` coordinate reads alone:
sort the `n` values and verify the `n - 1` prefix thresholds. -/
def decideFeasibleFromReads (vals : List ℚ) : Bool :=
  let sorted := vals.mergeSort (· ≤ ·)
  (List.range (vals.length - 1)).all fun j =>
    let k := j + 2
    decide (((k : ℚ) * ((k : ℚ) - 1)) ≤ (sorted.take k).sum)

theorem feasible_comp_perm {n : ℕ} (b : Fin n → ℚ) (σ : Equiv.Perm (Fin n)) :
    Feasible n (b ∘ σ) ↔ Feasible n b := by
  constructor
  · intro h S hS
    let T : Finset (Fin n) := S.map σ.symm.toEmbedding
    have hTCard : T.card = S.card := Finset.card_map _
    have hT := h T (by omega)
    simp only [SubsetFeasible, hTCard, T, Finset.sum_map, Equiv.coe_toEmbedding,
      Function.comp_apply, Equiv.apply_symm_apply] at hT
    exact hT
  · intro h S hS
    let T : Finset (Fin n) := S.map σ.toEmbedding
    have hTCard : T.card = S.card := Finset.card_map _
    have hT := h T (by omega)
    simp only [SubsetFeasible, hTCard, T, Finset.sum_map, Equiv.coe_toEmbedding] at hT
    exact hT

theorem readBudgets_perm_comp {n : ℕ} (b : Fin n → ℚ) (σ : Equiv.Perm (Fin n)) :
    (readBudgets (b ∘ σ)).Perm (readBudgets b) := by
  unfold readBudgets
  have hFinPerm : ((List.finRange n).map σ).Perm (List.finRange n) := by
    refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange n)).mpr ?_
    · exact (List.nodup_finRange n).map σ.injective
    · intro x
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨σ.symm x, σ.apply_symm_apply x⟩
  simpa [List.map_map] using hFinPerm.map b

theorem take_readBudgets_sum {n : ℕ} (f : Fin n → ℚ) (k : ℕ) :
    ((readBudgets f).take k).sum = ∑ i ∈ prefixSet n k, f i := by
  unfold readBudgets
  rw [← List.map_take]
  have hNodup : ((List.finRange n).take k).Nodup :=
    (List.nodup_finRange n).sublist (List.take_sublist k _)
  have hToFinset : ((List.finRange n).take k).toFinset = prefixSet n k := by
    ext i
    simp only [List.mem_toFinset, prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      rw [List.mem_iff_getElem] at hi
      obtain ⟨idx, hidx, hEq⟩ := hi
      have hidxK : idx < k := by
        have := hidx
        simp only [List.length_take, List.length_finRange, lt_min_iff] at this
        exact this.1
      rw [List.getElem_take, List.getElem_finRange] at hEq
      rw [← hEq]
      exact hidxK
    · intro hi
      rw [List.mem_iff_getElem]
      refine ⟨i.val, ?_, ?_⟩
      · simp only [List.length_take, List.length_finRange, lt_min_iff]
        exact ⟨hi, i.isLt⟩
      · simp [List.getElem_take, List.getElem_finRange]
  rw [← hToFinset, List.sum_toFinset f hNodup]

/-- Exact sufficiency of `n` numeric reads: `decideFeasibleFromReads (readBudgets b)`
is exact for every budget vector `b : Fin n → ℚ`. -/
theorem decideFeasibleFromReads_iff {n : ℕ} (b : Fin n → ℚ) :
    decideFeasibleFromReads (readBudgets b) = true ↔ Feasible n b := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort b
  let b' : Fin n → ℚ := b ∘ σ
  have hb' : Monotone b' := Tuple.monotone_sort b
  have hMergeSorted : ((readBudgets b).mergeSort (· ≤ ·)).SortedLE :=
    List.sortedLE_mergeSort
  have hB'Sorted : (readBudgets b').SortedLE := by
    rw [List.sortedLE_iff_pairwise]
    exact (List.sortedLT_finRange n).pairwise.map b' (fun _ _ h => hb' (le_of_lt h))
  have hPerm : ((readBudgets b).mergeSort (· ≤ ·)).Perm (readBudgets b') :=
    (List.mergeSort_perm (readBudgets b) (· ≤ ·)).trans (readBudgets_perm_comp b σ).symm
  have hEqSorted : (readBudgets b).mergeSort (· ≤ ·) = readBudgets b' :=
    hPerm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
      (List.sortedLE_iff_pairwise.mp hMergeSorted)
      (List.sortedLE_iff_pairwise.mp hB'Sorted)
  rw [decideFeasibleFromReads]
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, readBudgets_length, hEqSorted]
  rw [← feasible_comp_perm b σ, sorted_feasible_iff_prefixes hb']
  constructor
  · intro h k hk2 hkn
    have hStep := h (k - 2) (by omega)
    have hEq : k - 2 + 2 = k := by omega
    rw [hEq, take_readBudgets_sum b' k] at hStep
    exact hStep
  · intro h j hj
    have hkn : j + 2 ≤ n := by omega
    rw [take_readBudgets_sum b' (j + 2)]
    exact h (j + 2) (by omega) hkn

end QuerySeparation

/-! ## Section 4: Continuation-planning bridges and concrete controls -/

section ContinuationBridges

/-! ### 4A. Bridge to `AdaptiveContinuationPlanning` -/

section AdaptiveBridge

universe uObj uRegion uHole uEngine uState

variable {Obj : Type uObj} {Region : Obj → Obj → Type uRegion}
  {Hole : Obj → Obj → Type uHole} {Engine : Type uEngine}
  {source : IndexedCategory Obj Region}
  {family : Family source Hole functionCategory.{uState} Engine}
  {X : Obj}

/-- A proposal is compatible with a live residual when its checked converter
accepts that residual rather than refusing. -/
def proposalAccepts (proposal : Proposal family X) (live : Result family X) : Prop :=
  ((proposal.converter live.1).attempt live.2).isSome

/-- Stronger target-aware proposal compatibility: the proposal accepts `live`
and installs a result meeting a caller-specified target property. -/
def proposalMeets (proposal : Proposal family X)
    (req : Result family X × (Result family X → Prop)) : Prop :=
  proposalAccepts proposal req.1 ∧ req.2 (proposal.install req.1)

/-- Every finite pool of candidate `AdaptiveContinuationPlanning.Proposal`s
admits an inclusion-minimal representative under any continuation-dependent
cost preorder. -/
theorem proposal_minRep_exists {P : Type*} [Preorder P]
    (cost : Proposal family X → Result family X → P)
    (S : Finset (Proposal family X)) :
    ∃ D : Finset (Proposal family X), IsMinRep proposalAccepts cost D S :=
  exists_isMinRep proposalAccepts cost S

/-- Trimming a proposal pool `S` down to an inclusion-minimal representative `D`
preserves every budgeted live installation and every future continuation
observation (`Proposal.continue_install`). -/
theorem proposal_minRep_preserves_budgeted_install {P : Type*} [Preorder P]
    {Observation : Type*}
    (cost : Proposal family X → Result family X → P)
    {D S : Finset (Proposal family X)}
    (hMin : IsMinRep proposalAccepts cost D S)
    (live : Result family X) (budget : P)
    (continuation : family.reference.objectMap X → Observation) :
    (∃ w ∈ S, proposalAccepts w live ∧ cost w live ≤ budget) →
    ∃ v ∈ D, proposalAccepts v live ∧ cost v live ≤ budget ∧
      continuation (observeResult (v.install live)) = continuation (observeResult live) := by
  intro hExist
  have hBud := (represents_iff_every_budget proposalAccepts cost D S).mp hMin.2.1 live budget hExist
  obtain ⟨v, hvD, hAcc, hCost⟩ := hBud
  exact ⟨v, hvD, hAcc, hCost, Proposal.continue_install v live continuation⟩

/-- Replacing an accepted proposal `w ∈ S` with its retained representative
`v ∈ D` inside any `Schedule.offer` preserves the decoded final residual
(`Schedule.same_plan_same_residual`). -/
theorem proposal_minRep_preserves_offer_schedule {P : Type*} [Preorder P] {Y : Obj}
    (cost : Proposal family X → Result family X → P)
    {D S : Finset (Proposal family X)}
    (hMin : IsMinRep proposalAccepts cost D S)
    (live : Result family X) (work₁ work₂ : ℕ) (rest : Schedule family X Y)
    {w : Proposal family X} (hwS : w ∈ S) (hAcc : proposalAccepts w live) :
    ∃ v ∈ D, proposalAccepts v live ∧ cost v live ≤ cost w live ∧
      observeResult ((Schedule.offer v work₂ rest).run live) =
        observeResult ((Schedule.offer w work₁ rest).run live) := by
  obtain ⟨v, hvD, hAccV, hCost⟩ := hMin.2.1 w hwS live hAcc
  refine ⟨v, hvD, hAccV, hCost, ?_⟩
  apply Schedule.same_plan_same_residual
  rfl

/-- Inclusion-minimality of a retained proposal pool `D ⊆ S` holds iff every
retained proposal owns a private live residual. -/
theorem proposal_isMinRep_iff_all_private {P : Type*} [Preorder P]
    (cost : Proposal family X → Result family X → P)
    {D S : Finset (Proposal family X)}
    (hDS : D ⊆ S) (hRep : Represents proposalAccepts cost D S) :
    IsMinRep proposalAccepts cost D S ↔
      ∀ w ∈ D, HasPrivateCont proposalAccepts cost D w := by
  let _ : DecidableEq (Proposal family X) := Classical.decEq _
  exact isMinRep_iff_all_private proposalAccepts cost hDS hRep

end AdaptiveBridge

/-! ### 4B. Bridge to `EditableContinuation` -/

section EditableBridge

variable {Packet Code World Event : Type}

/-- Candidate replacement code `c` is admitted at cut `s`. -/
def cutAdmits (admit : World → Packet → Code → Bool)
    (c : Code) (s : Cut Packet Code World Event) : Prop :=
  admit s.world s.current.packet c = true

/-- Candidate replacement code `c` is admitted at cut `s` and yields an edited
execution satisfying observation predicate `obs`. -/
def cutAdmitsObserving (admit : World → Packet → Code → Bool)
    (step : EditableContinuation.Step Code Packet World Event)
    (c : Code) (req : Cut Packet Code World Event × (List Event × World → Prop)) : Prop :=
  admit req.1.world req.1.current.packet c = true ∧
    req.2 (EditableContinuation.run
      (EditableContinuation.replace req.1 admit (EditableContinuation.view req.1).1 c) step)

/-- Every finite pool of candidate replacement continuations for
`EditableContinuation.Cut` admits an inclusion-minimal representative. -/
theorem editableCut_minRep_exists {P : Type*} [Preorder P]
    (admit : World → Packet → Code → Bool)
    (step : EditableContinuation.Step Code Packet World Event)
    (cost : Code → Cut Packet Code World Event × (List Event × World → Prop) → P)
    (S : Finset Code) :
    ∃ D : Finset Code, IsMinRep (cutAdmitsObserving admit step) cost D S :=
  exists_isMinRep (cutAdmitsObserving admit step) cost S

/-- Trimming a pool of candidate replacement codes `S` to an inclusion-minimal
representative `D` preserves every budgeted admitted edit and its exact suffix
execution (`EditableContinuation.edit_suffix`). -/
theorem editableCut_minRep_preserves_budgeted_edit {P : Type*} [Preorder P]
    (admit : World → Packet → Code → Bool)
    (step : EditableContinuation.Step Code Packet World Event)
    (cost : Code → Cut Packet Code World Event × (List Event × World → Prop) → P)
    {D S : Finset Code}
    (hMin : IsMinRep (cutAdmitsObserving admit step) cost D S)
    (s : Cut Packet Code World Event) (obs : List Event × World → Prop) (budget : P) :
    (∃ w ∈ S, cutAdmitsObserving admit step w (s, obs) ∧ cost w (s, obs) ≤ budget) →
    ∃ v ∈ D,
      admit s.world s.current.packet v = true ∧
      cost v (s, obs) ≤ budget ∧
      obs (EditableContinuation.run
        (EditableContinuation.replace s admit (EditableContinuation.view s).1 v) step) ∧
      EditableContinuation.run
        (EditableContinuation.replace s admit (EditableContinuation.view s).1 v) step =
        let (a, world₁) := step v s.current.packet s.world
        let (b, world₂) := EditableContinuation.drain step s.later world₁
        (s.accepted ++ a ++ b, world₂) := by
  intro hExist
  have hBud :=
    (represents_iff_every_budget (cutAdmitsObserving admit step) cost D S).mp
      hMin.2.1 (s, obs) budget hExist
  obtain ⟨v, hvD, ⟨hAdm, hObs⟩, hCost⟩ := hBud
  exact ⟨v, hvD, hAdm, hCost, hObs, EditableContinuation.edit_suffix s admit v hAdm step⟩

/-- Observation-change survival for finite candidate-code universes: every
compression preserving old admission tests `Old` survives a new cut test `B`
iff `B` is covered by subsets in `Old`. -/
theorem editableCut_observation_survival_iff_union [Fintype Code] [DecidableEq Code]
    (Old : Set (Finset Code)) (B : Finset Code) :
    (∀ S D : Finset Code, D ⊆ S → (∀ A ∈ Old, PreservesTest D S A) → PreservesTest D S B) ↔
      (∀ c ∈ B, ∃ A ∈ Old, c ∈ A ∧ A ⊆ B) :=
  all_compressions_survive_iff_union Old B

end EditableBridge

end ContinuationBridges

/-! ## Concrete positive and negative controls -/

section Controls

/-! ### Control 1: 4-request concrete witness `(9/10, 9/10, 6, 6)` -/

/-- The concrete 4-request budget profile `(9/10, 9/10, 6, 6)`. -/
def witness4 : Fin 4 → ℚ
  | ⟨0, _⟩ => 9 / 10
  | ⟨1, _⟩ => 9 / 10
  | ⟨2, _⟩ => 6
  | ⟨3, _⟩ => 6

theorem witness4_monotone : Monotone witness4 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [witness4] <;> norm_num

theorem witness4_fails_pair01 :
    ¬ SubsetFeasible ({0, 1} : Finset (Fin 4)) witness4 := by
  simp only [SubsetFeasible]
  have hCard : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have hSum : ∑ i ∈ ({0, 1} : Finset (Fin 4)), witness4 i = 9 / 10 + 9 / 10 := by
    rw [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
    rfl
  rw [hCard, hSum]
  norm_num

theorem witness4_passes_other_ten (S : Finset (Fin 4))
    (hS : S ∈ nontrivialSubsets 4) (hNe : S ≠ ({0, 1} : Finset (Fin 4))) :
    SubsetFeasible S witness4 := by
  rw [mem_nontrivialSubsets] at hS
  have hSumDecomp : ∑ i ∈ S, witness4 i =
      (if (0 : Fin 4) ∈ S then (9 / 10 : ℚ) else 0) +
      (if (1 : Fin 4) ∈ S then (9 / 10 : ℚ) else 0) +
      (if (2 : Fin 4) ∈ S then (6 : ℚ) else 0) +
      (if (3 : Fin 4) ∈ S then (6 : ℚ) else 0) := by
    have hUniv : ∑ i : Fin 4, (if i ∈ S then witness4 i else 0) = ∑ i ∈ S, witness4 i := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← hUniv, Fin.sum_univ_four]
    simp only [witness4]
  have hCardDecomp : S.card =
      (if (0 : Fin 4) ∈ S then 1 else 0) +
      (if (1 : Fin 4) ∈ S then 1 else 0) +
      (if (2 : Fin 4) ∈ S then 1 else 0) +
      (if (3 : Fin 4) ∈ S then 1 else 0) := by
    have hUniv : ∑ i : Fin 4, (if i ∈ S then (1 : ℕ) else 0) = S.card := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, smul_eq_mul, mul_one]
    rw [← hUniv, Fin.sum_univ_four]
  have hNotBoth01Only : ¬ ((0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S ∧ (2 : Fin 4) ∉ S ∧ (3 : Fin 4) ∉ S) := by
    rintro ⟨h0, h1, h2, h3⟩
    apply hNe
    ext i
    fin_cases i <;> simp [h0, h1, h2, h3]
  simp only [SubsetFeasible]
  by_cases h0 : (0 : Fin 4) ∈ S <;>
  by_cases h1 : (1 : Fin 4) ∈ S <;>
  by_cases h2 : (2 : Fin 4) ∈ S <;>
  by_cases h3 : (3 : Fin 4) ∈ S <;>
  simp only [h0, h1, h2, h3, ↓reduceIte] at hSumDecomp hCardDecomp hS hNotBoth01Only <;>
  rw [hSumDecomp, hCardDecomp] <;>
  first
  | omega
  | (exfalso; exact hNotBoth01Only ⟨trivial, trivial, not_false, not_false⟩)
  | norm_num

/-- Control 1 summary: on `Fin 4`, `(9/10, 9/10, 6, 6)` passes exactly 10 of
the 11 nontrivial inequalities, fails ONLY `{0, 1}`, and is rejected by both
the 3-query prefix tree and the 4-read numeric decider. -/
theorem control1_witness4_exact :
    (nontrivialSubsets 4).card = 11 ∧
    ((nontrivialSubsets 4).filter (fun S => SubsetFeasible S witness4)).card = 10 ∧
    ¬ Feasible 4 witness4 ∧
    (prefixQueryTree 4).eval witness4 = false ∧
    decideFeasibleFromReads (readBudgets witness4) = false := by
  have h11 : (nontrivialSubsets 4).card = 11 := by
    rw [card_nontrivialSubsets]
    decide
  have hFilterEq : (nontrivialSubsets 4).filter (fun S => SubsetFeasible S witness4) =
      (nontrivialSubsets 4).erase ({0, 1} : Finset (Fin 4)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hS, hFeas⟩
      refine ⟨?_, hS⟩
      intro hEq
      subst hEq
      exact witness4_fails_pair01 hFeas
    · rintro ⟨hNe, hS⟩
      exact ⟨hS, witness4_passes_other_ten S hS hNe⟩
  have hMem01 : ({0, 1} : Finset (Fin 4)) ∈ nontrivialSubsets 4 := by
    rw [mem_nontrivialSubsets]
    decide
  have h10 : ((nontrivialSubsets 4).filter (fun S => SubsetFeasible S witness4)).card = 10 := by
    rw [hFilterEq, Finset.card_erase_of_mem hMem01, h11]
  have hNotFeas : ¬ Feasible 4 witness4 := fun h =>
    witness4_fails_pair01 (h {0, 1} (by decide))
  have hPrefFalse : (prefixQueryTree 4).eval witness4 = false := by
    cases h : (prefixQueryTree 4).eval witness4 with
    | false => rfl
    | true => exact absurd ((prefixQueryTree_decides_monotone witness4_monotone).mp h) hNotFeas
  have hReadsFalse : decideFeasibleFromReads (readBudgets witness4) = false := by
    cases h : decideFeasibleFromReads (readBudgets witness4) with
    | false => rfl
    | true => exact absurd ((decideFeasibleFromReads_iff witness4).mp h) hNotFeas
  exact ⟨h11, h10, hNotFeas, hPrefFalse, hReadsFalse⟩

/-! ### Control 2: Exponential collapse on `n = 4` (`11` vs `3` vs `4`) and `n = 6` (`57` vs `5` vs `6`) -/

theorem control2_collapse_n4 :
    (nontrivialSubsets 4).card = 11 ∧
    (∀ t : QueryTree 4, t.DecidesFeasible → 11 ≤ t.depth) ∧
    (∃ t : QueryTree 4, t.DecidesFeasible ∧ t.depth = 11) ∧
    (prefixQueryTree 4).depth = 3 ∧
    (∀ b : Fin 4 → ℚ, (readBudgets b).length = 4) := by
  refine ⟨by rw [card_nontrivialSubsets]; decide, ?_, ?_, ?_, ?_⟩
  · intro t hDec
    simpa using adaptive_passFail_depth_ge t hDec
  · simpa using adaptive_passFail_depth_eq_attainable 4
  · exact prefixQueryTree_depth 4
  · intro b
    exact readBudgets_length b

theorem control2_collapse_n6 :
    (nontrivialSubsets 6).card = 57 ∧
    (∀ t : QueryTree 6, t.DecidesFeasible → 57 ≤ t.depth) ∧
    (∃ t : QueryTree 6, t.DecidesFeasible ∧ t.depth = 57) ∧
    (prefixQueryTree 6).depth = 5 ∧
    (∀ b : Fin 6 → ℚ, (readBudgets b).length = 6) := by
  refine ⟨by rw [card_nontrivialSubsets]; decide, ?_, ?_, ?_, ?_⟩
  · intro t hDec
    simpa using adaptive_passFail_depth_ge t hDec
  · simpa using adaptive_passFail_depth_eq_attainable 6
  · exact prefixQueryTree_depth 6
  · intro b
    exact readBudgets_length b

/-! ### Control 3: Universal row trap — specialist pool (`n`) vs universal witness (`1`) -/

/-- Compatibility relation on `Option (Fin n)`: `some i` handles only request
`i`, while `none` is a universal witness handling every request `x : Fin n`. -/
def univTrapRel (n : ℕ) : Option (Fin n) → Fin n → Prop
  | none, _ => True
  | some i, x => x = i

/-- Pool of `n` specialist witnesses without the universal witness. -/
def specialistPool (n : ℕ) : Finset (Option (Fin n)) :=
  (Finset.univ : Finset (Fin n)).image Option.some

/-- Pool of `n` specialists augmented with one universal witness `none`. -/
def augmentedPool (n : ℕ) : Finset (Option (Fin n)) :=
  insert none (specialistPool n)

theorem card_specialistPool (n : ℕ) : (specialistPool n).card = n := by
  rw [specialistPool, Finset.card_image_of_injective _ (Option.some_injective _),
    Finset.card_univ, Fintype.card_fin]

/-- Positive & negative universal-row trap contrast:
1. Without the universal witness, the specialist pool of size `n` is itself
   inclusion-minimal (`card = n`).
2. Adding one equal-cost universal witness collapses the minimum representative
   cardinality from `n` down to `1` (`{none}` is inclusion-minimal), while the
   full augmented pool fails minimality (`n ≥ 1`).
3. If the universal witness is strictly more expensive (`cost 1` vs `cost 0`),
   every specialist retains its private request and `specialistPool n` stays
   inclusion-minimal inside `augmentedPool n`. -/
theorem control3_universal_row_trap {n : ℕ} (hn : 1 ≤ n) :
    let uniformCost : Option (Fin n) → Fin n → ℕ := fun _ _ => 0
    let priceyUnivCost : Option (Fin n) → Fin n → ℕ :=
      fun w _ => match w with | none => 1 | some _ => 0
    IsMinRep (univTrapRel n) uniformCost (specialistPool n) (specialistPool n) ∧
    (specialistPool n).card = n ∧
    IsMinRep (univTrapRel n) uniformCost ({none} : Finset (Option (Fin n))) (augmentedPool n) ∧
    ({none} : Finset (Option (Fin n))).card = 1 ∧
    ¬ IsMinRep (univTrapRel n) uniformCost (augmentedPool n) (augmentedPool n) ∧
    IsMinRep (univTrapRel n) priceyUnivCost (specialistPool n) (augmentedPool n) := by
  intro uniformCost priceyUnivCost
  refine ⟨?_, card_specialistPool n, ?_, Finset.card_singleton none, ?_, ?_⟩
  · rw [isMinRep_iff_all_private (univTrapRel n) uniformCost Finset.Subset.rfl
      (represents_refl _ _ _)]
    intro w hw
    rw [specialistPool, Finset.mem_image] at hw
    obtain ⟨i, _, rfl⟩ := hw
    refine ⟨i, rfl, ?_⟩
    intro v hv hne hRvx _
    rw [specialistPool, Finset.mem_image] at hv
    obtain ⟨j, _, rfl⟩ := hv
    exact hne (congrArg Option.some hRvx.symm)
  · have hSub : ({none} : Finset (Option (Fin n))) ⊆ augmentedPool n := by
      intro w hw
      rw [Finset.mem_singleton] at hw
      subst hw
      exact Finset.mem_insert_self none _
    have hRep : Represents (univTrapRel n) uniformCost {none} (augmentedPool n) := by
      intro w _ x _
      exact ⟨none, Finset.mem_singleton_self none, trivial, le_rfl⟩
    rw [isMinRep_iff_all_private (univTrapRel n) uniformCost hSub hRep]
    intro w hw
    rw [Finset.mem_singleton] at hw
    subst hw
    refine ⟨⟨0, hn⟩, trivial, ?_⟩
    intro v hv hne _ _
    exact hne (Finset.mem_singleton.mp hv)
  · intro hMin
    have hPriv := (isMinRep_iff_all_private (univTrapRel n) uniformCost Finset.Subset.rfl
      (represents_refl _ _ _)).mp hMin
    have hMem0 : some ⟨0, hn⟩ ∈ augmentedPool n :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩)
    obtain ⟨x, hRx, hNotBeat⟩ := hPriv (some ⟨0, hn⟩) hMem0
    exact hNotBeat none (Finset.mem_insert_self none _) (by simp) trivial le_rfl
  · have hSub : specialistPool n ⊆ augmentedPool n := Finset.subset_insert none _
    have hRep : Represents (univTrapRel n) priceyUnivCost (specialistPool n) (augmentedPool n) := by
      intro w _ x _
      refine ⟨some x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, rfl, ?_⟩
      cases w <;> simp [priceyUnivCost]
    rw [isMinRep_iff_all_private (univTrapRel n) priceyUnivCost hSub hRep]
    intro w hw
    rw [specialistPool, Finset.mem_image] at hw
    obtain ⟨i, _, rfl⟩ := hw
    refine ⟨i, rfl, ?_⟩
    intro v hv hne hRvx _
    rw [specialistPool, Finset.mem_image] at hv
    obtain ⟨j, _, rfl⟩ := hv
    exact hne (congrArg Option.some hRvx.symm)

/-! ### Control 4: Nonempty peeling cycle precludes static tiering, yet continuation-dependent pricing succeeds -/

/-- Three-witness cyclic overlap on `Fin 3`: witness `w` handles every request
`x ≠ w`. -/
abbrev cycle3Rel : Fin 3 → Fin 3 → Prop := fun w x => w ≠ x

/-- Continuation-dependent pricing on `cycle3Rel`: witness `w` is cheap (`0`)
on its designated cyclic successor and expensive (`1`) elsewhere. -/
def cycle3ContPrice : Fin 3 → Fin 3 → ℕ :=
  fun w x => if x = ⟨(w.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ then 0 else 1

theorem cycle3_peel_fixed :
    peelStep cycle3Rel (Finset.univ : Finset (Fin 3)) = Finset.univ := by
  ext w
  simp only [mem_peelStep, Finset.mem_univ, true_and, iff_true]
  intro ⟨x, hRwx, hExcl⟩
  fin_cases w <;> fin_cases x
  · exact hRwx rfl
  · exact hExcl 2 (Finset.mem_univ _) (by decide) (by decide)
  · exact hExcl 1 (Finset.mem_univ _) (by decide) (by decide)
  · exact hExcl 2 (Finset.mem_univ _) (by decide) (by decide)
  · exact hRwx rfl
  · exact hExcl 0 (Finset.mem_univ _) (by decide) (by decide)
  · exact hExcl 1 (Finset.mem_univ _) (by decide) (by decide)
  · exact hExcl 0 (Finset.mem_univ _) (by decide) (by decide)
  · exact hRwx rfl

/-- Control 4: `cycle3Rel` on `Fin 3` is fixed by `peelStep`, so NO static
tiering and NO linearly ordered static witness-only cost exists. By contrast,
dropping one witness peels to `∅` in 1 round, and continuation-dependent
pricing `cycle3ContPrice` makes all three witnesses inclusion-minimal. -/
theorem control4_peeling_cycle_obstruction :
    peelStep cycle3Rel (Finset.univ : Finset (Fin 3)) = Finset.univ ∧
    (∀ (k : ℕ) (tier : Fin 3 → Fin k),
      ¬ ∀ w ∈ (Finset.univ : Finset (Fin 3)),
        HasPrivateCont cycle3Rel (fun u _ => tier u) Finset.univ w) ∧
    (∀ cost : Fin 3 → ℚ,
      ¬ ∀ w ∈ (Finset.univ : Finset (Fin 3)),
        HasPrivateCont cycle3Rel (fun u _ => cost u) Finset.univ w) ∧
    peelStep cycle3Rel ({0, 1} : Finset (Fin 3)) = ∅ ∧
    IsMinRep cycle3Rel cycle3ContPrice (Finset.univ : Finset (Fin 3)) Finset.univ := by
  have hNonempty : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ _⟩
  refine ⟨cycle3_peel_fixed, ?_, ?_, ?_, ?_⟩
  · intro k tier
    exact no_fin_tiering_of_fixed_subset cycle3Rel Finset.Subset.rfl
      cycle3_peel_fixed hNonempty k tier
  · intro cost
    exact no_linear_cost_of_fixed_subset cycle3Rel Finset.Subset.rfl
      cycle3_peel_fixed hNonempty cost
  · ext w
    simp only [mem_peelStep, Finset.notMem_empty, iff_false, not_and, not_not]
    intro hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · refine ⟨1, by simp [cycle3Rel], ?_⟩
      intro v hv hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact absurd rfl hne
      · simp [cycle3Rel]
    · refine ⟨0, by simp [cycle3Rel], ?_⟩
      intro v hv hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · simp [cycle3Rel]
      · exact absurd rfl hne
  · rw [isMinRep_iff_all_private cycle3Rel cycle3ContPrice Finset.Subset.rfl
      (represents_refl _ _ _)]
    intro w _
    fin_cases w
    · refine ⟨1, by simp [cycle3Rel], ?_⟩
      intro v _ hne hRv
      fin_cases v
      · exact absurd rfl hne
      · exact absurd rfl hRv
      · simp [cycle3ContPrice]
    · refine ⟨2, by simp [cycle3Rel], ?_⟩
      intro v _ hne hRv
      fin_cases v
      · simp [cycle3ContPrice]
      · exact absurd rfl hne
      · exact absurd rfl hRv
    · refine ⟨0, by simp [cycle3Rel], ?_⟩
      intro v _ hne hRv
      fin_cases v
      · exact absurd rfl hRv
      · simp [cycle3ContPrice]
      · exact absurd rfl hne

/-! ### Control 5: Observation-change separating offer -/

/-- Old observation tests on `Fin 3`: `{0, 1}` and `{1, 2}`. -/
def oldTests3 : Set (Finset (Fin 3)) := { ({0, 1} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3)) }

/-- Control 5: under `oldTests3 = {{0, 1}, {1, 2}}`, the new test `{0, 2}` fails
the union condition and is broken by the explicit separating offer
`S = {0, 1}, D = {1}`, whereas the union `{0, 1, 2}` survives every
compression preserving `oldTests3`. -/
theorem control5_observation_change_separating_offer :
    let B_bad : Finset (Fin 3) := {0, 2}
    let B_good : Finset (Fin 3) := {0, 1, 2}
    separatingPool B_bad 0 = ({0, 1} : Finset (Fin 3)) ∧
    separatingRetained B_bad = ({1} : Finset (Fin 3)) ∧
    (∀ A ∈ oldTests3, PreservesTest ({1} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) A) ∧
    ¬ PreservesTest ({1} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) B_bad ∧
    (∀ S D : Finset (Fin 3), D ⊆ S →
      (∀ A ∈ oldTests3, PreservesTest D S A) → PreservesTest D S B_good) := by
  intro B_bad B_good
  have hPool : separatingPool B_bad 0 = ({0, 1} : Finset (Fin 3)) := by decide
  have hRet : separatingRetained B_bad = ({1} : Finset (Fin 3)) := by decide
  have hNotCov : ∀ A ∈ oldTests3, (0 : Fin 3) ∈ A → ¬ (A ⊆ B_bad) := by
    intro A hAOld h0A
    simp only [oldTests3, Set.mem_insert_iff, Set.mem_singleton_iff] at hAOld
    rcases hAOld with rfl | rfl
    · decide
    · decide
  obtain ⟨_, hPresOld, hBreaks⟩ :=
    separatingOffer_breaks_new_test oldTests3 B_bad (by decide : (0 : Fin 3) ∈ B_bad) hNotCov
  rw [hPool, hRet] at hPresOld hBreaks
  refine ⟨hPool, hRet, hPresOld, hBreaks, ?_⟩
  rw [all_compressions_survive_iff_union]
  intro w _
  fin_cases w
  · exact ⟨{0, 1}, by simp [oldTests3], by decide, by decide⟩
  · exact ⟨{0, 1}, by simp [oldTests3], by decide, by decide⟩
  · exact ⟨{1, 2}, by simp [oldTests3], by decide, by decide⟩

/-! ### Control 6: Concrete continuation-planning retention controls -/

/-- Three candidate replacement continuations for `EditableContinuation`:
`0` = fast even handler (cost 1), `1` = dominated slow even handler (cost 5),
`2` = odd handler (cost 2). -/
def editCtrlAdmit : Unit → ℕ → Fin 3 → Bool
  | _, p, ⟨0, _⟩ => p % 2 == 0
  | _, p, ⟨1, _⟩ => p % 2 == 0
  | _, p, ⟨2, _⟩ => p % 2 == 1

def editCtrlStep : EditableContinuation.Step (Fin 3) ℕ Unit ℕ :=
  fun _ p w => ([p], w)

def editCtrlCost : Fin 3 → Cut ℕ (Fin 3) Unit ℕ × (List ℕ × Unit → Prop) → ℕ
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, _ => 5
  | ⟨2, _⟩, _ => 2

/-- Control 6A (`EditableContinuation` retention): trimming `{0, 1, 2}` to
`{0, 2}` drops the dominated continuation `1`, achieves inclusion-minimality,
and preserves every budgeted admitted edit and its `run` output, whereas the
untrimmed pool `{0, 1, 2}` is not minimal. -/
theorem control6a_editable_continuation_retention :
    let pool : Finset (Fin 3) := {0, 1, 2}
    let trimmed : Finset (Fin 3) := {0, 2}
    IsMinRep (cutAdmitsObserving editCtrlAdmit editCtrlStep) editCtrlCost trimmed pool ∧
    ¬ IsMinRep (cutAdmitsObserving editCtrlAdmit editCtrlStep) editCtrlCost pool pool ∧
    (∀ (s : Cut ℕ (Fin 3) Unit ℕ) (obs : List ℕ × Unit → Prop) (budget : ℕ),
      (∃ w ∈ pool, cutAdmitsObserving editCtrlAdmit editCtrlStep w (s, obs) ∧
          editCtrlCost w (s, obs) ≤ budget) →
      ∃ v ∈ trimmed,
        editCtrlAdmit s.world s.current.packet v = true ∧
        editCtrlCost v (s, obs) ≤ budget ∧
        obs (EditableContinuation.run
          (EditableContinuation.replace s editCtrlAdmit (EditableContinuation.view s).1 v)
          editCtrlStep)) := by
  intro pool trimmed
  have hSub : trimmed ⊆ pool := by decide
  have hRep : Represents (cutAdmitsObserving editCtrlAdmit editCtrlStep) editCtrlCost trimmed pool := by
    intro w _ ⟨s, obs⟩ ⟨hAdm, hObs⟩
    fin_cases w
    · exact ⟨0, by decide, ⟨hAdm, hObs⟩, le_rfl⟩
    · refine ⟨0, by decide, ⟨?_, ?_⟩, by simp [editCtrlCost]⟩
      · simpa [editCtrlAdmit] using hAdm
      · have hEq : EditableContinuation.run
            (EditableContinuation.replace s editCtrlAdmit (EditableContinuation.view s).1 0)
            editCtrlStep =
            EditableContinuation.run
            (EditableContinuation.replace s editCtrlAdmit (EditableContinuation.view s).1 1)
            editCtrlStep := by
          have hAdm0 : editCtrlAdmit s.world s.current.packet 0 = true := by
            simpa [editCtrlAdmit] using hAdm
          rw [EditableContinuation.edit_suffix s editCtrlAdmit 0 hAdm0 editCtrlStep,
            EditableContinuation.edit_suffix s editCtrlAdmit 1 hAdm editCtrlStep]
          rfl
        rwa [hEq]
    · exact ⟨2, by decide, ⟨hAdm, hObs⟩, le_rfl⟩
  have hMin : IsMinRep (cutAdmitsObserving editCtrlAdmit editCtrlStep) editCtrlCost trimmed pool := by
    rw [isMinRep_iff_all_private _ _ hSub hRep]
    intro w hw
    have hwCases : w = 0 ∨ w = 2 := by simpa [trimmed] using hw
    rcases hwCases with rfl | rfl
    · let sEven : Cut ℕ (Fin 3) Unit ℕ := ⟨0, 0, 0, [], (), ⟨0, 0, 0⟩, []⟩
      refine ⟨(sEven, fun _ => True), ⟨by decide, trivial⟩, ?_⟩
      intro v hv hne ⟨hAdmV, _⟩ _
      have hvCases : v = 0 ∨ v = 2 := by simpa [trimmed] using hv
      rcases hvCases with rfl | rfl
      · exact hne rfl
      · exact absurd hAdmV (by decide)
    · let sOdd : Cut ℕ (Fin 3) Unit ℕ := ⟨0, 0, 0, [], (), ⟨0, 1, 2⟩, []⟩
      refine ⟨(sOdd, fun _ => True), ⟨by decide, trivial⟩, ?_⟩
      intro v hv hne ⟨hAdmV, _⟩ _
      have hvCases : v = 0 ∨ v = 2 := by simpa [trimmed] using hv
      rcases hvCases with rfl | rfl
      · exact absurd hAdmV (by decide)
      · exact hne rfl
  have hNotMin : ¬ IsMinRep (cutAdmitsObserving editCtrlAdmit editCtrlStep) editCtrlCost pool pool := by
    intro hPoolMin
    exact hPoolMin.2.2 trimmed (by decide) hRep
  refine ⟨hMin, hNotMin, ?_⟩
  intro s obs budget hExist
  obtain ⟨v, hv, hAdm, hCost, hObs, _⟩ :=
    editableCut_minRep_preserves_budgeted_edit editCtrlAdmit editCtrlStep editCtrlCost
      hMin s obs budget hExist
  exact ⟨v, hv, hAdm, hCost, hObs⟩

/-- Minimal 1-object source category for the `AdaptiveContinuationPlanning` control. -/
def unitSource : IndexedCategory Unit (fun _ _ => Unit) where
  identity _ := ()
  compose _ _ := ()
  identity_compose _ := rfl
  compose_identity _ := rfl
  compose_assoc _ _ _ := rfl

/-- Constant realization over `ℕ` states. -/
def natRealization : RegionHolePlan.Realization unitSource (fun _ _ => Unit) functionCategory.{0} where
  objectMap _ := ℕ
  mapRegion _ := id
  mapHole _ := id
  map_identity _ := rfl
  map_compose _ _ := rfl

/-- Two-engine (`Bool`) realization family whose engines decode identically to `ℕ`. -/
def twoEngineFamily : Family unitSource (fun _ _ => Unit) functionCategory.{0} Bool where
  reference := natRealization
  engine _ := natRealization
  decode _ := RealizationTransformation.identity natRealization

/-- Guarded proposal that accepts states satisfying predicate `pred` and
switches to `dest` without changing the decoded `ℕ` state. -/
def guardedNatProposal (dest : Bool) (pred : ℕ → Bool) :
    Proposal twoEngineFamily () where
  destination := dest
  converter _ := {
    attempt := fun n => if pred n then some n else none
    correct := by
      intro n m h
      by_cases hp : pred n = true
      · simp only [hp, ↓reduceIte] at h
        have hEq : n = m := Option.some.inj h
        subst hEq
        rfl
      · simp [hp] at h }

/-- Fast even-state proposal targeting engine `true`. -/
def fastEvenProposal : Proposal twoEngineFamily () :=
  guardedNatProposal true (fun n => n % 2 == 0)

/-- Slow even-state proposal targeting engine `false` (same coverage as
`fastEvenProposal`, strictly higher cost). -/
def slowEvenProposal : Proposal twoEngineFamily () :=
  guardedNatProposal false (fun n => n % 2 == 0)

/-- Odd-state proposal targeting engine `true`. -/
def oddProposal : Proposal twoEngineFamily () :=
  guardedNatProposal true (fun n => n % 2 == 1)

theorem fastEven_ne_slowEven : fastEvenProposal ≠ slowEvenProposal := by
  intro h
  have := congrArg Proposal.destination h
  simp [fastEvenProposal, slowEvenProposal, guardedNatProposal] at this

theorem fastEven_ne_odd : fastEvenProposal ≠ oddProposal := by
  intro h
  have h1 := congrArg (fun p : Proposal twoEngineFamily () =>
    ((p.converter false).attempt (0 : ℕ)).isSome) h
  simp [fastEvenProposal, oddProposal, guardedNatProposal] at h1

theorem slowEven_ne_odd : slowEvenProposal ≠ oddProposal := by
  intro h
  have := congrArg Proposal.destination h
  simp [slowEvenProposal, oddProposal, guardedNatProposal] at this

section AdaptiveCtrl

open Classical

/-- Cost function assigning `1` to `fastEvenProposal`, `2` to `oddProposal`, and
`5` to `slowEvenProposal` (and any other proposal). -/
noncomputable def adaptiveCtrlCost : Proposal twoEngineFamily () → Result twoEngineFamily () → ℕ :=
  fun p _ =>
    if p = fastEvenProposal then 1
    else if p = oddProposal then 2
    else 5

/-- Control 6B (`AdaptiveContinuationPlanning` retention): trimming a 3-proposal
pool `{fastEven, slowEven, odd}` to `{fastEven, odd}` drops the dominated
`slowEven` proposal, achieves `IsMinRep`, and preserves every budgeted live
`Proposal.install` and decoded `observeResult`. -/
theorem control6b_adaptive_proposal_retention :
    let pool : Finset (Proposal twoEngineFamily ()) :=
      {fastEvenProposal, slowEvenProposal, oddProposal}
    let trimmed : Finset (Proposal twoEngineFamily ()) :=
      {fastEvenProposal, oddProposal}
    IsMinRep proposalAccepts adaptiveCtrlCost trimmed pool ∧
    ¬ IsMinRep proposalAccepts adaptiveCtrlCost pool pool ∧
    (∀ (live : Result twoEngineFamily ()) (budget : ℕ),
      (∃ w ∈ pool, proposalAccepts w live ∧ adaptiveCtrlCost w live ≤ budget) →
      ∃ v ∈ trimmed, proposalAccepts v live ∧ adaptiveCtrlCost v live ≤ budget ∧
        observeResult (v.install live) = observeResult live) := by
  intro pool trimmed
  have hCostFast : ∀ live, adaptiveCtrlCost fastEvenProposal live = 1 := fun live => by
    simp [adaptiveCtrlCost]
  have hCostOdd : ∀ live, adaptiveCtrlCost oddProposal live = 2 := fun live => by
    simp [adaptiveCtrlCost, fastEven_ne_odd.symm]
  have hCostSlow : ∀ live, adaptiveCtrlCost slowEvenProposal live = 5 := fun live => by
    simp [adaptiveCtrlCost, fastEven_ne_slowEven.symm, slowEven_ne_odd]
  have hSub : trimmed ⊆ pool := by
    intro w hw
    simp only [trimmed, pool, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  have hRep : Represents proposalAccepts adaptiveCtrlCost trimmed pool := by
    intro w hw live hAcc
    simp only [pool, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨fastEvenProposal, by simp [trimmed], hAcc, le_rfl⟩
    · refine ⟨fastEvenProposal, by simp [trimmed], hAcc, ?_⟩
      rw [hCostFast, hCostSlow]
      decide
    · exact ⟨oddProposal, by simp [trimmed], hAcc, le_rfl⟩
  have hMin : IsMinRep proposalAccepts adaptiveCtrlCost trimmed pool := by
    rw [proposal_isMinRep_iff_all_private adaptiveCtrlCost hSub hRep]
    intro w hw
    simp only [trimmed, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · refine ⟨⟨false, (0 : ℕ)⟩, rfl, ?_⟩
      intro v hv hne hAccV _
      simp only [trimmed, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hne rfl
      · simp [proposalAccepts, oddProposal, guardedNatProposal] at hAccV
    · refine ⟨⟨false, (1 : ℕ)⟩, rfl, ?_⟩
      intro v hv hne hAccV _
      simp only [trimmed, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · simp [proposalAccepts, fastEvenProposal, guardedNatProposal] at hAccV
      · exact hne rfl
  have hSSub : trimmed ⊂ pool := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hSub, ?_⟩
    intro hEq
    have hMem : slowEvenProposal ∈ trimmed := hEq ▸ by simp [pool]
    simp only [trimmed, Finset.mem_insert, Finset.mem_singleton] at hMem
    rcases hMem with h1 | h2
    · exact fastEven_ne_slowEven h1.symm
    · exact slowEven_ne_odd h2
  have hNotMin : ¬ IsMinRep proposalAccepts adaptiveCtrlCost pool pool := fun hPoolMin =>
    hPoolMin.2.2 trimmed hSSub hRep
  refine ⟨hMin, hNotMin, ?_⟩
  intro live budget hExist
  exact proposal_minRep_preserves_budgeted_install adaptiveCtrlCost hMin live budget id hExist

end AdaptiveCtrl

end Controls

end Mettapedia.GSLT.Dynamics.WitnessRigidityContinuation
