module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTypedSpec

/-!
# Structural metatheory of `TypedDefEq`

Weakening, universe-level instantiation and substitution for the typed specification
`LeanKernelTypedSpec.TypedDefEq`, for both values of `ext`, by induction on derivations, following
lean4lean's `IsDefEq.weakN`, `IsDefEq.instL` and `IsDefEq.instN` (`Theory/Typing/Lemmas.lean`).
All 23 constructors are covered, including `let` (`letDF`, `zeta`, `bvarZeta`), literals, the
quotient rule, projections and structure eta.

* **Weakening** (`TypedDefEq.weakN`; `weak`, `weak0`): inserting declarations below the first
  `k` entries of the context (`LiftCtx`), with the de Bruijn lift.
* **Level instantiation** (`TypedDefEq.instL`): substituting the universe parameters
  (`substLevelsRaw`), under the scope premises the constructors already carry. `projDF`'s guard
  must be preserved (`ProjGuardStable`). It always is under `strictNeverZero` (`instL_strict`),
  and the core judgment has no projections (`instL_core`). Under `semEqZero` it is not
  (`Control.projGuardStable_semEqZero_fails`, `Control.proj_poly`).
* **Substitution** (`TypedDefEq.instN`; `inst_cdecl`, `inst_ldecl`): a term `e₀ : A` for a
  hypothesis `cdecl A`, and a term `e₀ ≡ v : A` for a `let` variable `ldecl A v`, at any depth
  (`InstCtx`).
* **Environment hypothesis** (`EnvClosed`): stored signatures, values and equations are closed.
  Weakening and substitution need it. `TypedDefEq.closedN` (every derivable judgment is closed
  over its context) and `EnvClosed.extend` discharge it at admission.
* **Projections** (`projDF_transport`): one lemma rebuilds a `projDF` derivation after any
  operation that commutes with the term constructors and with instantiation, leaves the
  dependence test unchanged and preserves the guard; the three theorems instantiate it. The
  test (the step body mentions the bound variable `0`) is exactly stable: lifts and
  instantiations above the field binder (`hasLooseBVar_lift_lt`, `hasLooseBVar_inst1_lt`) and
  level instantiation (`hasLooseBVar_substLevelsRaw`) never change it.
* **Structure eta** (`structEta_transport`): the three operations commute with constants,
  applications and projections, so they carry the constructor applied to the parameters and to
  the projections of `e` to the same form at the transported `e`; one lemma rebuilds `structEta`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTypedMetatheory

open TCalcSpec.LeanKernel
open TCalcSpec.LeanKernel.Level
open TCalcSpec.LeanKernel.Spec
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTypedSpec

/-! ## 1. De Bruijn algebra on `RawExpr` -/

/-- `ClosedN e k`: every loose bound variable of `e` is below `k`. -/
def ClosedN : RawExpr → Nat → Prop
  | .bvar i, k => i < k
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .natLit _, _ | .strLit _, _ => True
  | .app f a, k => ClosedN f k ∧ ClosedN a k
  | .lam _ t b _, k | .forallE _ t b _, k => ClosedN t k ∧ ClosedN b (k + 1)
  | .letE _ t v b _, k => ClosedN t k ∧ ClosedN v k ∧ ClosedN b (k + 1)
  | .proj _ _ s, k => ClosedN s k

theorem ClosedN.mono {e : RawExpr} {k k' : Nat} (h : ClosedN e k) (hk : k ≤ k') : ClosedN e k' := by
  induction e generalizing k k' with
  | bvar i => exact Nat.lt_of_lt_of_le h hk
  | app f a ihf iha => exact ⟨ihf h.1 hk, iha h.2 hk⟩
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    exact ⟨iht h.1 hk, ihb h.2 (Nat.succ_le_succ hk)⟩
  | letE _ t v b _ iht ihv ihb =>
    exact ⟨iht h.1 hk, ihv h.2.1 hk, ihb h.2.2 (Nat.succ_le_succ hk)⟩
  | proj _ _ s ihs => exact ihs h hk
  | fvar | sort | const | natLit | strLit => trivial

theorem lift_bvar (n i k : Nat) :
    (RawExpr.bvar i).lift n k = .bvar (if i < k then i else i + n) := by
  simp only [RawExpr.lift]
  by_cases h : i < k
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_lt h]

theorem lift_zero (e : RawExpr) (k : Nat) : e.lift 0 k = e := by
  induction e generalizing k with
  | bvar i => rw [lift_bvar]; split <;> rfl
  | app f a ihf iha => simp only [RawExpr.lift, ihf, iha]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb => simp only [RawExpr.lift, iht, ihb]
  | letE _ t v b _ iht ihv ihb => simp only [RawExpr.lift, iht, ihv, ihb]
  | proj _ _ s ihs => simp only [RawExpr.lift, ihs]
  | fvar | sort | const | natLit | strLit => rfl

/-- Two lifts whose ranges meet merge into one. -/
theorem lift_lift_merge (e : RawExpr) (m n c k : Nat) (h1 : c ≤ k) (h2 : k ≤ c + m) :
    (e.lift m c).lift n k = e.lift (m + n) c := by
  induction e generalizing c k with
  | bvar i =>
    rw [lift_bvar, lift_bvar, lift_bvar]
    congr 1
    by_cases hi : i < c
    · have : i < k := by omega
      simp [hi, this]
    · have : ¬ i + m < k := by omega
      simp [hi, this]; omega
  | app f a ihf iha => simp only [RawExpr.lift, ihf c k h1 h2, iha c k h1 h2]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    simp only [RawExpr.lift, iht c k h1 h2, ihb (c + 1) (k + 1) (by omega) (by omega)]
  | letE _ t v b _ iht ihv ihb =>
    simp only [RawExpr.lift, iht c k h1 h2, ihv c k h1 h2, ihb (c + 1) (k + 1) (by omega) (by omega)]
  | proj _ _ s ihs => simp only [RawExpr.lift, ihs c k h1 h2]
  | fvar | sort | const | natLit | strLit => rfl

/-- Lifts at separated cutoffs commute. -/
theorem lift_lift_comm (e : RawExpr) (m n j k : Nat) (h : j ≤ k) :
    (e.lift m j).lift n (k + m) = (e.lift n k).lift m j := by
  induction e generalizing j k with
  | bvar i =>
    rw [lift_bvar, lift_bvar, lift_bvar, lift_bvar]
    congr 1
    by_cases hij : i < j
    · have hik : i < k := by omega
      have : i < k + m := by omega
      simp [hij, hik, this]
    · by_cases hik : i < k
      · have : i + m < k + m := by omega
        simp [hij, hik, this]
      · have h3 : ¬ i + m < k + m := by omega
        have h4 : ¬ i + n < j := by omega
        simp [hij, hik, h3, h4]; omega
  | app f a ihf iha => simp only [RawExpr.lift, ihf j k h, iha j k h]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    have hb := ihb (j + 1) (k + 1) (by omega)
    rw [show k + 1 + m = k + m + 1 by omega] at hb
    simp only [RawExpr.lift, iht j k h, hb]
  | letE _ t v b _ iht ihv ihb =>
    have hb := ihb (j + 1) (k + 1) (by omega)
    rw [show k + 1 + m = k + m + 1 by omega] at hb
    simp only [RawExpr.lift, iht j k h, ihv j k h, hb]
  | proj _ _ s ihs => simp only [RawExpr.lift, ihs j k h]
  | fvar | sort | const | natLit | strLit => rfl

/-- Single instantiation at a bound variable. -/
theorem inst1_bvar (r : RawExpr) (i k : Nat) :
    (RawExpr.bvar i).instRev [r] k =
      if i < k then .bvar i else if i = k then r.lift k 0 else .bvar (i - 1) := by
  simp only [RawExpr.instRev, List.length_singleton]
  by_cases hik : i < k
  · simp [hik]
  · by_cases heq : i = k
    · subst heq
      simp only [Nat.lt_irrefl, ite_false, Nat.sub_self, Nat.zero_lt_one, ite_true, ite_true]
      by_cases hi0 : i > 0
      · simp [hi0]
      · have : i = 0 := by omega
        subst this
        simp [lift_zero]
    · have h1 : ¬ i - k < 1 := by omega
      simp [hik, heq, h1]

theorem ClosedN.lift_eq {e : RawExpr} {k : Nat} (h : ClosedN e k) {n c : Nat} (hc : k ≤ c) :
    e.lift n c = e := by
  induction e generalizing k c with
  | bvar i =>
    rw [lift_bvar]
    have : i < c := Nat.lt_of_lt_of_le h hc
    simp [this]
  | app f a ihf iha => simp only [RawExpr.lift, ihf h.1 hc, iha h.2 hc]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    simp only [RawExpr.lift, iht h.1 hc, ihb h.2 (Nat.succ_le_succ hc)]
  | letE _ t v b _ iht ihv ihb =>
    simp only [RawExpr.lift, iht h.1 hc, ihv h.2.1 hc, ihb h.2.2 (Nat.succ_le_succ hc)]
  | proj _ _ s ihs => simp only [RawExpr.lift, ihs h hc]
  | fvar | sort | const | natLit | strLit => rfl

theorem ClosedN.inst1_eq {e : RawExpr} {k : Nat} (h : ClosedN e k) {x : RawExpr} {j : Nat}
    (hj : k ≤ j) : e.instRev [x] j = e := by
  induction e generalizing k j with
  | bvar i =>
    rw [inst1_bvar]
    have : i < j := Nat.lt_of_lt_of_le h hj
    simp [this]
  | app f a ihf iha => simp only [RawExpr.instRev, ihf h.1 hj, iha h.2 hj]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    simp only [RawExpr.instRev, iht h.1 hj, ihb h.2 (Nat.succ_le_succ hj)]
  | letE _ t v b _ iht ihv ihb =>
    simp only [RawExpr.instRev, iht h.1 hj, ihv h.2.1 hj, ihb h.2.2 (Nat.succ_le_succ hj)]
  | proj _ _ s ihs => simp only [RawExpr.instRev, ihs h hj]
  | fvar | sort | const | natLit | strLit => rfl

theorem ClosedN.lift {e : RawExpr} {k : Nat} (h : ClosedN e k) (n c : Nat) :
    ClosedN (e.lift n c) (k + n) := by
  induction e generalizing k c with
  | bvar i =>
    have hi : i < k := h
    rw [lift_bvar]
    show (if i < c then i else i + n) < k + n
    split <;> omega
  | app f a ihf iha => exact ⟨ihf h.1 c, iha h.2 c⟩
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    refine ⟨iht h.1 c, ?_⟩
    have := ihb h.2 (c + 1)
    rwa [show k + 1 + n = k + n + 1 by omega] at this
  | letE _ t v b _ iht ihv ihb =>
    refine ⟨iht h.1 c, ihv h.2.1 c, ?_⟩
    have := ihb h.2.2 (c + 1)
    rwa [show k + 1 + n = k + n + 1 by omega] at this
  | proj _ _ s ihs => exact ihs h c
  | fvar | sort | const | natLit | strLit => trivial

theorem ClosedN.inst1 {B : RawExpr} {n k : Nat} (hB : ClosedN B (n + k + 1)) {a : RawExpr}
    (ha : ClosedN a n) : ClosedN (B.instRev [a] k) (n + k) := by
  induction B generalizing k with
  | bvar i =>
    rw [inst1_bvar]
    have hi : i < n + k + 1 := hB
    by_cases h1 : i < k
    · rw [ite_eq_left h1]; show i < n + k; omega
    · rw [ite_eq_right h1]
      by_cases h2 : i = k
      · rw [ite_eq_left h2]
        exact ha.lift k 0
      · rw [ite_eq_right h2]; show i - 1 < n + k; omega
  | app f a' ihf iha => exact ⟨ihf hB.1, iha hB.2⟩
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    refine ⟨iht hB.1, ?_⟩
    have := ihb (k := k + 1) (by rw [show n + (k + 1) + 1 = n + k + 1 + 1 by omega]; exact hB.2)
    rwa [show n + (k + 1) = n + k + 1 by omega] at this
  | letE _ t v b _ iht ihv ihb =>
    refine ⟨iht hB.1, ihv hB.2.1, ?_⟩
    have := ihb (k := k + 1) (by rw [show n + (k + 1) + 1 = n + k + 1 + 1 by omega]; exact hB.2.2)
    rwa [show n + (k + 1) = n + k + 1 by omega] at this
  | proj _ _ s ihs => exact ihs hB
  | fvar | sort | const | natLit | strLit => trivial

/-- Instantiating inside the gap of a lift removes one lifted index. -/
theorem inst1_lift_gap (e x : RawExpr) (n c j : Nat) (h1 : c ≤ j) (h2 : j ≤ c + n) :
    (e.lift (n + 1) c).instRev [x] j = e.lift n c := by
  induction e generalizing c j with
  | bvar i =>
    rw [lift_bvar, lift_bvar, inst1_bvar]
    by_cases hi : i < c
    · have : i < j := by omega
      simp [hi, this]
    · have h3 : ¬ i + (n + 1) < j := by omega
      have h4 : ¬ i + (n + 1) = j := by omega
      rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right h3, ite_eq_right h4]
      congr 1
  | app f a ihf iha => simp only [RawExpr.lift, RawExpr.instRev, ihf c j h1 h2, iha c j h1 h2]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    simp only [RawExpr.lift, RawExpr.instRev, iht c j h1 h2,
      ihb (c + 1) (j + 1) (by omega) (by omega)]
  | letE _ t v b _ iht ihv ihb =>
    simp only [RawExpr.lift, RawExpr.instRev, iht c j h1 h2, ihv c j h1 h2,
      ihb (c + 1) (j + 1) (by omega) (by omega)]
  | proj _ _ s ihs => simp only [RawExpr.lift, RawExpr.instRev, ihs c j h1 h2]
  | fvar | sort | const | natLit | strLit => rfl

theorem inst1_lift_self (e x : RawExpr) (k : Nat) : (e.lift 1 k).instRev [x] k = e := by
  have := inst1_lift_gap e x 0 k k (Nat.le_refl _) (by omega)
  rwa [lift_zero] at this

/-- Lifting above an instantiation (`liftN_inst_hi` in lean4lean). -/
theorem lift_inst1_hi (B a : RawExpr) (n c k : Nat) :
    (B.instRev [a] k).lift n (c + k) = (B.lift n (c + k + 1)).instRev [a.lift n c] k := by
  induction B generalizing k with
  | bvar i =>
    rw [inst1_bvar]
    by_cases h1 : i < k
    · rw [ite_eq_left h1, lift_bvar, lift_bvar, ite_eq_left (by omega : i < c + k),
        ite_eq_left (by omega : i < c + k + 1), inst1_bvar, ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : i = k
      · subst h2
        rw [ite_eq_left rfl, lift_bvar, ite_eq_left (by omega : i < c + i + 1), inst1_bvar,
          ite_eq_right (Nat.lt_irrefl i), ite_eq_left rfl]
        exact lift_lift_comm a i n 0 c (Nat.zero_le _)
      · rw [ite_eq_right h2, lift_bvar, lift_bvar]
        by_cases h3 : i < c + k + 1
        · rw [ite_eq_left (by omega : i - 1 < c + k), ite_eq_left h3, inst1_bvar, ite_eq_right h1, ite_eq_right h2]
        · rw [ite_eq_right (by omega : ¬ i - 1 < c + k), ite_eq_right h3, inst1_bvar,
            ite_eq_right (by omega : ¬ i + n < k), ite_eq_right (by omega : ¬ i + n = k)]
          congr 1; omega
  | app f a' ihf iha => simp only [RawExpr.lift, RawExpr.instRev, ihf k, iha k]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    have hb := ihb (k + 1)
    rw [show c + (k + 1) = c + k + 1 by omega] at hb
    simp only [RawExpr.lift, RawExpr.instRev, iht k, hb]
  | letE _ t v b _ iht ihv ihb =>
    have hb := ihb (k + 1)
    rw [show c + (k + 1) = c + k + 1 by omega] at hb
    simp only [RawExpr.lift, RawExpr.instRev, iht k, ihv k, hb]
  | proj _ _ s ihs => simp only [RawExpr.lift, RawExpr.instRev, ihs k]
  | fvar | sort | const | natLit | strLit => rfl

/-- Lifting below an instantiation (`liftN_instN_lo` in lean4lean). -/
theorem lift_inst1_lo (e x : RawExpr) (n k j : Nat) (h : k ≤ j) :
    (e.instRev [x] j).lift n k = (e.lift n k).instRev [x] (j + n) := by
  induction e generalizing k j with
  | bvar i =>
    rw [inst1_bvar]
    by_cases h1 : i < j
    · rw [ite_eq_left h1, lift_bvar]
      by_cases h2 : i < k
      · rw [ite_eq_left h2, inst1_bvar, ite_eq_left (by omega : i < j + n)]
      · rw [ite_eq_right h2, inst1_bvar, ite_eq_left (by omega : i + n < j + n)]
    · rw [ite_eq_right h1]
      by_cases h2 : i = j
      · subst h2
        rw [ite_eq_left rfl, lift_bvar, ite_eq_right (by omega : ¬ i < k), inst1_bvar,
          ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
        exact lift_lift_merge x i n 0 k (Nat.zero_le _) (by omega)
      · rw [ite_eq_right h2, lift_bvar, lift_bvar, ite_eq_right (by omega : ¬ i - 1 < k),
          ite_eq_right (by omega : ¬ i < k), inst1_bvar, ite_eq_right (by omega : ¬ i + n < j + n),
          ite_eq_right (by omega : ¬ i + n = j + n)]
        congr 1; omega
  | app f a ihf iha => simp only [RawExpr.lift, RawExpr.instRev, ihf k j h, iha k j h]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    have hb := ihb (k + 1) (j + 1) (by omega)
    rw [show j + 1 + n = j + n + 1 by omega] at hb
    simp only [RawExpr.lift, RawExpr.instRev, iht k j h, hb]
  | letE _ t v b _ iht ihv ihb =>
    have hb := ihb (k + 1) (j + 1) (by omega)
    rw [show j + 1 + n = j + n + 1 by omega] at hb
    simp only [RawExpr.lift, RawExpr.instRev, iht k j h, ihv k j h, hb]
  | proj _ _ s ihs => simp only [RawExpr.lift, RawExpr.instRev, ihs k j h]
  | fvar | sort | const | natLit | strLit => rfl

/-- Two instantiations commute (`inst_inst_hi` in lean4lean). -/
theorem inst1_inst1_hi (B a e₀ : RawExpr) (j k : Nat) :
    (B.instRev [a] k).instRev [e₀] (j + k) =
      (B.instRev [e₀] (j + k + 1)).instRev [a.instRev [e₀] j] k := by
  induction B generalizing k with
  | bvar i =>
    rw [inst1_bvar]
    by_cases h1 : i < k
    · rw [ite_eq_left h1, inst1_bvar, inst1_bvar, ite_eq_left (by omega : i < j + k),
        ite_eq_left (by omega : i < j + k + 1), inst1_bvar, ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : i = k
      · subst h2
        rw [ite_eq_left rfl, inst1_bvar, ite_eq_left (by omega : i < j + i + 1), inst1_bvar,
          ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
        exact (lift_inst1_lo a e₀ i 0 j (Nat.zero_le _)).symm
      · rw [ite_eq_right h2, inst1_bvar, inst1_bvar]
        by_cases h3 : i < j + k + 1
        · rw [ite_eq_left (by omega : i - 1 < j + k), ite_eq_left h3, inst1_bvar, ite_eq_right h1, ite_eq_right h2]
        · rw [ite_eq_right (by omega : ¬ i - 1 < j + k), ite_eq_right h3]
          by_cases h4 : i = j + k + 1
          · subst h4
            rw [ite_eq_left (by omega : j + k + 1 - 1 = j + k), ite_eq_left rfl]
            exact (inst1_lift_gap e₀ _ (j + k) 0 k (Nat.zero_le _) (by omega)).symm
          · rw [ite_eq_right (by omega : ¬ i - 1 = j + k), ite_eq_right h4, inst1_bvar,
              ite_eq_right (by omega : ¬ i - 1 < k), ite_eq_right (by omega : ¬ i - 1 = k)]
  | app f a' ihf iha => simp only [RawExpr.instRev, ihf k, iha k]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    have hb := ihb (k + 1)
    rw [show j + (k + 1) = j + k + 1 by omega] at hb
    simp only [RawExpr.instRev, iht k, hb]
  | letE _ t v b _ iht ihv ihb =>
    have hb := ihb (k + 1)
    rw [show j + (k + 1) = j + k + 1 by omega] at hb
    simp only [RawExpr.instRev, iht k, ihv k, hb]
  | proj _ _ s ihs => simp only [RawExpr.instRev, ihs k]
  | fvar | sort | const | natLit | strLit => rfl


theorem lift_inst1_zero (B a : RawExpr) (n k : Nat) :
    (B.inst1 a 0).lift n k = (B.lift n (k + 1)).inst1 (a.lift n k) 0 :=
  lift_inst1_hi B a n k 0

theorem inst1_inst1_zero (B a e₀ : RawExpr) (k : Nat) :
    (B.inst1 a 0).inst1 e₀ k = (B.inst1 e₀ (k + 1)).inst1 (a.inst1 e₀ k) 0 :=
  inst1_inst1_hi B a e₀ k 0

theorem lift_bvar_lt {i k : Nat} (h : i < k) (n : Nat) : (RawExpr.bvar i).lift n k = .bvar i := by
  rw [lift_bvar, ite_eq_left h]

theorem inst1_bvar_lt {i k : Nat} (h : i < k) (r : RawExpr) : (RawExpr.bvar i).inst1 r k = .bvar i := by
  show (RawExpr.bvar i).instRev [r] k = _
  rw [inst1_bvar, ite_eq_left h]

theorem ClosedN.inst1_eq' {e : RawExpr} (h : ClosedN e 0) (x : RawExpr) (j : Nat) :
    e.inst1 x j = e :=
  h.inst1_eq (Nat.zero_le j)

/-! ## 2. `projDF`'s dependence test

`projDF` asks a field's domain to be a proposition when the step body mentions the bound variable
`0`, the field (`hasLooseBVar 0`). The test is exactly stable: a lift or an instantiation that
acts above the field binder never changes it, and universe-level instantiation does not touch
bound variables. -/

/-- No index of a lift's gap occurs in it. -/
theorem hasLooseBVar_lift_gap (e : RawExpr) {n c i : Nat} (h1 : c ≤ i) (h2 : i < c + n) :
    (e.lift n c).hasLooseBVar i = false := by
  induction e generalizing c i with
  | bvar m =>
    rw [lift_bvar]
    simp only [RawExpr.hasLooseBVar, beq_eq_false_iff_ne, ne_eq]
    split <;> omega
  | app f a ihf iha => simp only [RawExpr.lift, RawExpr.hasLooseBVar, ihf h1 h2, iha h1 h2,
      Bool.or_self]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    simp only [RawExpr.lift, RawExpr.hasLooseBVar, iht h1 h2,
      ihb (Nat.succ_le_succ h1) (by omega : i + 1 < c + 1 + n), Bool.or_self]
  | letE _ t v b _ iht ihv ihb =>
    simp only [RawExpr.lift, RawExpr.hasLooseBVar, iht h1 h2, ihv h1 h2,
      ihb (Nat.succ_le_succ h1) (by omega : i + 1 < c + 1 + n), Bool.or_self]
  | proj _ _ s ihs => simp only [RawExpr.lift, RawExpr.hasLooseBVar, ihs h1 h2]
  | fvar | sort | const | natLit | strLit => rfl

/-- A lift above the index leaves the test unchanged. -/
theorem hasLooseBVar_lift_lt (e : RawExpr) {i c : Nat} (h : i < c) (n : Nat) :
    (e.lift n c).hasLooseBVar i = e.hasLooseBVar i := by
  induction e generalizing i c with
  | bvar m =>
    rw [lift_bvar]
    by_cases hm : m < c
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm]
      have e1 : (m + n == i) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
      have e2 : (m == i) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
      simp only [RawExpr.hasLooseBVar, e1, e2]
  | app f a ihf iha => simp only [RawExpr.lift, RawExpr.hasLooseBVar, ihf h, iha h]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    simp only [RawExpr.lift, RawExpr.hasLooseBVar, iht h, ihb (Nat.succ_lt_succ h)]
  | letE _ t v b _ iht ihv ihb =>
    simp only [RawExpr.lift, RawExpr.hasLooseBVar, iht h, ihv h, ihb (Nat.succ_lt_succ h)]
  | proj _ _ s ihs => simp only [RawExpr.lift, RawExpr.hasLooseBVar, ihs h]
  | fvar | sort | const | natLit | strLit => rfl

/-- An instantiation above the index leaves the test unchanged: the substituted term is lifted
past the index, and the indices it lowers stay above it. -/
theorem hasLooseBVar_inst1_lt (e x : RawExpr) {i j : Nat} (h : i < j) :
    (e.instRev [x] j).hasLooseBVar i = e.hasLooseBVar i := by
  induction e generalizing i j with
  | bvar m =>
    rw [inst1_bvar]
    by_cases h1 : m < j
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      have e2 : (m == i) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
      by_cases h2 : m = j
      · rw [ite_eq_left h2, hasLooseBVar_lift_gap x (Nat.zero_le i) (by omega)]
        simp only [RawExpr.hasLooseBVar, e2]
      · rw [ite_eq_right h2]
        have e1 : (m - 1 == i) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
        simp only [RawExpr.hasLooseBVar, e1, e2]
  | app f a ihf iha => simp only [RawExpr.instRev, RawExpr.hasLooseBVar, ihf h, iha h]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    simp only [RawExpr.instRev, RawExpr.hasLooseBVar, iht h, ihb (Nat.succ_lt_succ h)]
  | letE _ t v b _ iht ihv ihb =>
    simp only [RawExpr.instRev, RawExpr.hasLooseBVar, iht h, ihv h, ihb (Nat.succ_lt_succ h)]
  | proj _ _ s ihs => simp only [RawExpr.instRev, RawExpr.hasLooseBVar, ihs h]
  | fvar | sort | const | natLit | strLit => rfl

/-! ## 3. Universe-level instantiation on levels and terms -/

theorem lookupParam_map (f : KLevel → KLevel) (n : KName) :
    ∀ (ps : List KName) (us : List KLevel),
      Level.lookupParam n ps (us.map f) = (Level.lookupParam n ps us).map f
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, u :: us => by
    simp only [Level.lookupParam, List.map_cons]
    split
    · rfl
    · exact lookupParam_map f n ps us

theorem lookupParam_of_mem {n : KName} :
    ∀ {ps : List KName} {us : List KLevel}, n ∈ ps → us.length = ps.length →
      ∃ u ∈ us, Level.lookupParam n ps us = some u
  | [], _, h, _ => absurd h List.not_mem_nil
  | _ :: _, [], _, h => by simp at h
  | p :: ps, u :: us, h, hlen => by
    simp only [Level.lookupParam]
    by_cases hnp : (n == p) = true
    · exact ⟨u, List.mem_cons_self, by simp [hnp]⟩
    · have hne : n ≠ p := fun e => hnp (beq_iff_eq.mpr e)
      have hmem : n ∈ ps := by
        rcases List.mem_cons.mp h with e | e
        · exact absurd e hne
        · exact e
      obtain ⟨v, hv, hlk⟩ := lookupParam_of_mem hmem (by simpa using hlen)
      exact ⟨v, List.mem_cons_of_mem u hv, by simp [hnp, hlk]⟩

/-- The assignment that `substLevelRaw ps us` induces from `ρ`. -/
def substAssign (ps : List KName) (us : List KLevel) (ρ : KName → Nat) (n : KName) : Nat :=
  ((Level.lookupParam n ps us).map (Level.eval ρ)).getD (ρ n)

theorem eval_substLevelRaw (ps : List KName) (us : List KLevel) (ρ : KName → Nat) :
    ∀ l, Level.eval ρ (substLevelRaw ps us l) = Level.eval (substAssign ps us ρ) l
  | .zero => rfl
  | .succ l => by simp only [substLevelRaw, Level.eval, eval_substLevelRaw ps us ρ l]
  | .max a b => by
    simp only [substLevelRaw, Level.eval, eval_substLevelRaw ps us ρ a, eval_substLevelRaw ps us ρ b]
  | .imax a b => by
    simp only [substLevelRaw, Level.eval, eval_substLevelRaw ps us ρ a, eval_substLevelRaw ps us ρ b]
  | .param n => by
    simp only [substLevelRaw, Level.eval, substAssign]
    cases Level.lookupParam n ps us <;> rfl

theorem semEq_substLevelRaw {l l' : KLevel} (h : Level.SemEq l l') (ps : List KName)
    (us : List KLevel) : Level.SemEq (substLevelRaw ps us l) (substLevelRaw ps us l') := by
  intro ρ
  rw [eval_substLevelRaw, eval_substLevelRaw]
  exact h _

theorem levelListSemEq_map {ls ls' : List KLevel} (h : LevelListSemEq ls ls') (ps : List KName)
    (us : List KLevel) :
    LevelListSemEq (ls.map (substLevelRaw ps us)) (ls'.map (substLevelRaw ps us)) := by
  induction h with
  | nil => exact .nil
  | cons huv _ ih => exact .cons (semEq_substLevelRaw huv ps us) ih

theorem paramsInScope_substLevelRaw {ps ps' : List KName} {us : List KLevel}
    (hlen : us.length = ps.length) (hus : ∀ u ∈ us, Level.paramsInScope ps' u = true) :
    ∀ {l : KLevel}, Level.paramsInScope ps l = true →
      Level.paramsInScope ps' (substLevelRaw ps us l) = true
  | .zero, _ => rfl
  | .succ l, h => paramsInScope_substLevelRaw hlen hus (l := l) h
  | .max a b, h => by
    simp only [Level.paramsInScope, Bool.and_eq_true] at h
    simp only [substLevelRaw, Level.paramsInScope, Bool.and_eq_true]
    exact ⟨paramsInScope_substLevelRaw hlen hus h.1, paramsInScope_substLevelRaw hlen hus h.2⟩
  | .imax a b, h => by
    simp only [Level.paramsInScope, Bool.and_eq_true] at h
    simp only [substLevelRaw, Level.paramsInScope, Bool.and_eq_true]
    exact ⟨paramsInScope_substLevelRaw hlen hus h.1, paramsInScope_substLevelRaw hlen hus h.2⟩
  | .param n, h => by
    simp only [Level.paramsInScope, List.contains_eq_mem, decide_eq_true_eq] at h
    obtain ⟨u, hu, hlk⟩ := lookupParam_of_mem h hlen
    simp only [substLevelRaw, hlk, Option.getD_some]
    exact hus u hu

theorem isNeverZero_substLevelRaw (ps : List KName) (us : List KLevel) :
    ∀ {l : KLevel}, Level.isNeverZero l = true → Level.isNeverZero (substLevelRaw ps us l) = true
  | .zero, h => by cases h
  | .succ _, _ => rfl
  | .max a b, h => by
    simp only [Level.isNeverZero, Bool.or_eq_true] at h
    simp only [substLevelRaw, Level.isNeverZero, Bool.or_eq_true]
    exact h.imp (isNeverZero_substLevelRaw ps us) (isNeverZero_substLevelRaw ps us)
  | .imax _ b, h => by
    simp only [Level.isNeverZero] at h
    simp only [substLevelRaw, Level.isNeverZero]
    exact isNeverZero_substLevelRaw ps us h
  | .param _, h => by cases h

theorem substLevelRaw_comp {qs : List KName} {ls : List KLevel} (hlen : ls.length = qs.length)
    (ps : List KName) (us : List KLevel) :
    ∀ {l : KLevel}, Level.paramsInScope qs l = true →
      substLevelRaw ps us (substLevelRaw qs ls l) =
        substLevelRaw qs (ls.map (substLevelRaw ps us)) l
  | .zero, _ => rfl
  | .succ l, h => by
    simp only [substLevelRaw, substLevelRaw_comp hlen ps us (l := l) h]
  | .max a b, h => by
    simp only [Level.paramsInScope, Bool.and_eq_true] at h
    simp only [substLevelRaw, substLevelRaw_comp hlen ps us h.1, substLevelRaw_comp hlen ps us h.2]
  | .imax a b, h => by
    simp only [Level.paramsInScope, Bool.and_eq_true] at h
    simp only [substLevelRaw, substLevelRaw_comp hlen ps us h.1, substLevelRaw_comp hlen ps us h.2]
  | .param n, h => by
    simp only [Level.paramsInScope, List.contains_eq_mem, decide_eq_true_eq] at h
    obtain ⟨u, _, hlk⟩ := lookupParam_of_mem h hlen
    simp only [substLevelRaw, hlk, lookupParam_map, Option.map_some, Option.getD_some]

theorem substLevelsRaw_lift (ps : List KName) (us : List KLevel) (e : RawExpr) (n k : Nat) :
    substLevelsRaw ps us (e.lift n k) = (substLevelsRaw ps us e).lift n k := by
  induction e generalizing k with
  | bvar i =>
    show substLevelsRaw ps us ((RawExpr.bvar i).lift n k) = (RawExpr.bvar i).lift n k
    rw [lift_bvar]; rfl
  | app f a ihf iha => simp only [RawExpr.lift, substLevelsRaw, ihf, iha]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    simp only [RawExpr.lift, substLevelsRaw, iht, ihb]
  | letE _ t v b _ iht ihv ihb => simp only [RawExpr.lift, substLevelsRaw, iht, ihv, ihb]
  | proj _ _ s ihs => simp only [RawExpr.lift, substLevelsRaw, ihs]
  | fvar | sort | const | natLit | strLit => rfl

theorem substLevelsRaw_instRev1 (ps : List KName) (us : List KLevel) (B a : RawExpr) (k : Nat) :
    substLevelsRaw ps us (B.instRev [a] k) =
      (substLevelsRaw ps us B).instRev [substLevelsRaw ps us a] k := by
  induction B generalizing k with
  | bvar i =>
    show substLevelsRaw ps us ((RawExpr.bvar i).instRev [a] k) =
      (RawExpr.bvar i).instRev [substLevelsRaw ps us a] k
    rw [inst1_bvar, inst1_bvar]
    split
    · rfl
    · split
      · exact substLevelsRaw_lift ps us a k 0
      · rfl
  | app f a' ihf iha => simp only [RawExpr.instRev, substLevelsRaw, ihf, iha]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    simp only [RawExpr.instRev, substLevelsRaw, iht, ihb]
  | letE _ t v b _ iht ihv ihb => simp only [RawExpr.instRev, substLevelsRaw, iht, ihv, ihb]
  | proj _ _ s ihs => simp only [RawExpr.instRev, substLevelsRaw, ihs]
  | fvar | sort | const | natLit | strLit => rfl

theorem substLevelsRaw_inst1 (ps : List KName) (us : List KLevel) (B a : RawExpr) (k : Nat) :
    substLevelsRaw ps us (B.inst1 a k) = (substLevelsRaw ps us B).inst1 (substLevelsRaw ps us a) k :=
  substLevelsRaw_instRev1 ps us B a k

theorem substLevelsRaw_comp {qs : List KName} {ls : List KLevel} (hlen : ls.length = qs.length)
    (ps : List KName) (us : List KLevel) :
    ∀ {e : RawExpr}, exprLevelsInScope qs e = true →
      substLevelsRaw ps us (substLevelsRaw qs ls e) =
        substLevelsRaw qs (ls.map (substLevelRaw ps us)) e
  | .bvar _, _ | .fvar _, _ | .natLit _, _ | .strLit _, _ => rfl
  | .sort l, h => by
    simp only [exprLevelsInScope] at h
    simp only [substLevelsRaw, substLevelRaw_comp hlen ps us h]
  | .const c lvls, h => by
    simp only [exprLevelsInScope, List.all_eq_true] at h
    simp only [substLevelsRaw, List.map_map, RawExpr.const.injEq, true_and]
    apply List.map_congr_left
    intro l hl
    exact substLevelRaw_comp hlen ps us (h l hl)
  | .app f a, h | .lam _ f a _, h | .forallE _ f a _, h => by
    simp only [exprLevelsInScope, Bool.and_eq_true] at h
    simp only [substLevelsRaw, substLevelsRaw_comp hlen ps us h.1, substLevelsRaw_comp hlen ps us h.2]
  | .letE _ t v b _, h => by
    simp only [exprLevelsInScope, Bool.and_eq_true] at h
    simp only [substLevelsRaw, substLevelsRaw_comp hlen ps us h.1.1,
      substLevelsRaw_comp hlen ps us h.1.2, substLevelsRaw_comp hlen ps us h.2]
  | .proj _ _ s, h => by
    simp only [exprLevelsInScope] at h
    simp only [substLevelsRaw, substLevelsRaw_comp hlen ps us h]

theorem ClosedN.substLevels {e : RawExpr} {k : Nat} (h : ClosedN e k) (ps : List KName)
    (us : List KLevel) : ClosedN (substLevelsRaw ps us e) k := by
  induction e generalizing k with
  | bvar i => exact h
  | app f a ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb => exact ⟨iht h.1, ihb h.2⟩
  | letE _ t v b _ iht ihv ihb => exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj _ _ s ihs => exact ihs h
  | fvar | sort | const | natLit | strLit => trivial

/-- Universe-level instantiation leaves the dependence test unchanged. -/
theorem hasLooseBVar_substLevelsRaw (ps : List KName) (us : List KLevel) (e : RawExpr) (i : Nat) :
    (substLevelsRaw ps us e).hasLooseBVar i = e.hasLooseBVar i := by
  induction e generalizing i with
  | app f a ihf iha => simp only [substLevelsRaw, RawExpr.hasLooseBVar, ihf, iha]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    simp only [substLevelsRaw, RawExpr.hasLooseBVar, iht, ihb]
  | letE _ t v b _ iht ihv ihb => simp only [substLevelsRaw, RawExpr.hasLooseBVar, iht, ihv, ihb]
  | proj _ _ s ihs => simp only [substLevelsRaw, RawExpr.hasLooseBVar, ihs]
  | bvar | fvar | sort | const | natLit | strLit => rfl

/-! ## 4. Application spines, projection arguments, literals -/

theorem mkAppList_hom (f : RawExpr → RawExpr) (hf : ∀ x y, f (.app x y) = .app (f x) (f y)) :
    ∀ (h : RawExpr) (args : List RawExpr),
      f (RawExpr.mkAppList h args) = RawExpr.mkAppList (f h) (args.map f)
  | _, [] => rfl
  | h, a :: as => by
    have ih := mkAppList_hom f hf (.app h a) as
    simp only [RawExpr.mkAppList, List.foldl_cons, List.map_cons] at ih ⊢
    rw [ih, hf]

theorem getD_map_fix {α : Type} (f : α → α) (l : List α) (d : α) (hd : f d = d) (k : Nat) :
    (l.map f).getD k d = f (l.getD k d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> simp [hd]

theorem projArgs_map (f : RawExpr → RawExpr) (tn : KName) (params : List RawExpr) (i : Nat)
    (s : RawExpr) (hf : ∀ j, f (.proj tn j s) = .proj tn j (f s)) :
    (params ++ (List.range i).map (fun j => RawExpr.proj tn j s)).map f =
      params.map f ++ (List.range i).map (fun j => RawExpr.proj tn j (f s)) := by
  rw [List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  exact hf j

theorem natLitToRaw_closed (n k : Nat) : ClosedN (natLitToRaw n) k := by
  cases n with
  | zero => trivial
  | succ m => exact ⟨trivial, trivial⟩

theorem strLitToRaw_closed (s : String) (k : Nat) : ClosedN (strLitToRaw s) k := by
  unfold strLitToRaw
  refine ⟨trivial, ?_⟩
  induction s.toList with
  | nil => exact ⟨trivial, trivial⟩
  | cons c cs ih => exact ⟨⟨⟨trivial, trivial⟩, trivial, trivial⟩, ih⟩

theorem substLevelsRaw_natLitToRaw (ps : List KName) (us : List KLevel) (n : Nat) :
    substLevelsRaw ps us (natLitToRaw n) = natLitToRaw n := by
  cases n <;> rfl

theorem substLevelsRaw_strLitToRaw (ps : List KName) (us : List KLevel) (s : String) :
    substLevelsRaw ps us (strLitToRaw s) = strLitToRaw s := by
  unfold strLitToRaw
  simp only [substLevelsRaw, List.map_nil]
  congr 1
  induction s.toList with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldr_cons, substLevelsRaw, List.map_cons, List.map_nil, substLevelRaw, ih]

/-! ## 5. Local contexts and their lookups -/

/-- Lift of a local declaration. -/
def declLift (n k : Nat) : RawLocalDecl → RawLocalDecl
  | .cdecl A => .cdecl (A.lift n k)
  | .ldecl A v => .ldecl (A.lift n k) (v.lift n k)

/-- Instantiation of a local declaration. -/
def declInst (e₀ : RawExpr) (k : Nat) : RawLocalDecl → RawLocalDecl
  | .cdecl A => .cdecl (A.inst1 e₀ k)
  | .ldecl A v => .ldecl (A.inst1 e₀ k) (v.inst1 e₀ k)

/-- Universe-level instantiation of a local declaration. -/
def declSubstLevels (ps : List KName) (us : List KLevel) : RawLocalDecl → RawLocalDecl
  | .cdecl A => .cdecl (substLevelsRaw ps us A)
  | .ldecl A v => .ldecl (substLevelsRaw ps us A) (substLevelsRaw ps us v)

/-- `LiftCtx n k Γ Γ'`: `Γ'` is `Γ` with `n` declarations inserted below its first `k` entries,
which are lifted accordingly (lean4lean's `Ctx.LiftN`). The inserted declarations are arbitrary. -/
inductive LiftCtx (n : Nat) : Nat → List RawLocalDecl → List RawLocalDecl → Prop where
  | zero {Γ : List RawLocalDecl} (As : List RawLocalDecl) (h : As.length = n) :
      LiftCtx n 0 Γ (As ++ Γ)
  | succ {k : Nat} {Γ Γ' : List RawLocalDecl} {d : RawLocalDecl} :
      LiftCtx n k Γ Γ' → LiftCtx n (k + 1) (d :: Γ) (declLift n k d :: Γ')

theorem LiftCtx.one {Γ : List RawLocalDecl} {d : RawLocalDecl} : LiftCtx 1 0 Γ (d :: Γ) :=
  .zero [d] rfl

/-- `InstCtx Γ₀ d₀ e₀ k Γ₁ Γ`: `Γ₁` has the declaration `d₀` at depth `k` above `Γ₀`, and `Γ` is
`Γ₁` with that declaration removed and `e₀` substituted for it in the `k` entries above
(lean4lean's `Ctx.InstN`). -/
inductive InstCtx (Γ₀ : List RawLocalDecl) (d₀ : RawLocalDecl) (e₀ : RawExpr) :
    Nat → List RawLocalDecl → List RawLocalDecl → Prop where
  | zero : InstCtx Γ₀ d₀ e₀ 0 (d₀ :: Γ₀) Γ₀
  | succ {k : Nat} {Γ₁ Γ : List RawLocalDecl} {d : RawLocalDecl} :
      InstCtx Γ₀ d₀ e₀ k Γ₁ Γ → InstCtx Γ₀ d₀ e₀ (k + 1) (d :: Γ₁) (declInst e₀ k d :: Γ)

/-- Index map of `RawExpr.lift n k` on bound variables. -/
def liftIdx (n k i : Nat) : Nat := if i < k then i else i + n

theorem lift_bvar' (n k i : Nat) : (RawExpr.bvar i).lift n k = .bvar (liftIdx n k i) :=
  lift_bvar n i k

theorem LocalTyLookup.append {Γ : List RawLocalDecl} {i : Nat} {A : RawExpr}
    (H : LocalTyLookup Γ i A) :
    ∀ As : List RawLocalDecl, LocalTyLookup (As ++ Γ) (i + As.length) (A.lift As.length 0)
  | [] => by simpa [lift_zero] using H
  | d :: As => by
    have := (LocalTyLookup.append H As).succ (d := d)
    rw [lift_lift_merge A As.length 1 0 0 (Nat.le_refl _) (Nat.zero_le _)] at this
    simpa [Nat.add_assoc] using this

theorem LocalValLookup.append {Γ : List RawLocalDecl} {i : Nat} {val A : RawExpr}
    (H : LocalValLookup Γ i val A) :
    ∀ As : List RawLocalDecl,
      LocalValLookup (As ++ Γ) (i + As.length) (val.lift As.length 0) (A.lift As.length 0)
  | [] => by simpa [lift_zero] using H
  | d :: As => by
    have := (LocalValLookup.append H As).succ (d := d)
    rw [lift_lift_merge A As.length 1 0 0 (Nat.le_refl _) (Nat.zero_le _),
      lift_lift_merge val As.length 1 0 0 (Nat.le_refl _) (Nat.zero_le _)] at this
    simpa [Nat.add_assoc] using this

theorem liftIdx_succ (n k i : Nat) : liftIdx n (k + 1) (i + 1) = liftIdx n k i + 1 := by
  unfold liftIdx
  by_cases h : i < k
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]; omega

theorem LocalTyLookup.weakN {n k : Nat} {Γ Γ' : List RawLocalDecl} (W : LiftCtx n k Γ Γ') :
    ∀ {i : Nat} {A : RawExpr}, LocalTyLookup Γ i A → LocalTyLookup Γ' (liftIdx n k i) (A.lift n k) := by
  induction W with
  | zero As h =>
    intro i A H
    subst h
    have : liftIdx As.length 0 i = i + As.length := by simp [liftIdx]
    rw [this]
    exact LocalTyLookup.append H As
  | @succ k Γ Γ' d W ih =>
    intro i A H
    cases H with
    | @zeroC ty _ =>
      rw [lift_lift_comm ty 1 n 0 k (Nat.zero_le _)]
      exact .zeroC
    | @zeroL ty val _ =>
      rw [lift_lift_comm ty 1 n 0 k (Nat.zero_le _)]
      exact .zeroL
    | @succ _ _ i ty H =>
      rw [lift_lift_comm ty 1 n 0 k (Nat.zero_le _), liftIdx_succ]
      exact (ih H).succ

theorem LocalValLookup.weakN {n k : Nat} {Γ Γ' : List RawLocalDecl} (W : LiftCtx n k Γ Γ') :
    ∀ {i : Nat} {val A : RawExpr}, LocalValLookup Γ i val A →
      LocalValLookup Γ' (liftIdx n k i) (val.lift n k) (A.lift n k) := by
  induction W with
  | zero As h =>
    intro i val A H
    subst h
    have : liftIdx As.length 0 i = i + As.length := by simp [liftIdx]
    rw [this]
    exact LocalValLookup.append H As
  | @succ k Γ Γ' d W ih =>
    intro i val A H
    cases H with
    | @zero ty v _ =>
      rw [lift_lift_comm ty 1 n 0 k (Nat.zero_le _), lift_lift_comm v 1 n 0 k (Nat.zero_le _)]
      exact .zero
    | @succ _ _ i v ty H =>
      rw [lift_lift_comm ty 1 n 0 k (Nat.zero_le _), lift_lift_comm v 1 n 0 k (Nat.zero_le _),
        liftIdx_succ]
      exact (ih H).succ

theorem LocalTyLookup.substLevels (ps : List KName) (us : List KLevel) {Γ : List RawLocalDecl}
    {i : Nat} {A : RawExpr} (H : LocalTyLookup Γ i A) :
    LocalTyLookup (Γ.map (declSubstLevels ps us)) i (substLevelsRaw ps us A) := by
  induction H with
  | zeroC => rw [substLevelsRaw_lift]; exact .zeroC
  | zeroL => rw [substLevelsRaw_lift]; exact .zeroL
  | succ _ ih => rw [substLevelsRaw_lift]; exact ih.succ

theorem LocalValLookup.substLevels (ps : List KName) (us : List KLevel) {Γ : List RawLocalDecl}
    {i : Nat} {val A : RawExpr} (H : LocalValLookup Γ i val A) :
    LocalValLookup (Γ.map (declSubstLevels ps us)) i (substLevelsRaw ps us val)
      (substLevelsRaw ps us A) := by
  induction H with
  | zero => rw [substLevelsRaw_lift, substLevelsRaw_lift]; exact .zero
  | succ _ ih => rw [substLevelsRaw_lift, substLevelsRaw_lift]; exact ih.succ

/-! ## 6. Environment hypotheses -/

/-- Stored signatures, values and equations have no loose bound variables. Weakening and
substitution need this; level instantiation needs nothing beyond the scope premises that the
constructors already carry. Admission discharges it from `TypedDefEq.closedN` below, since every
admitted declaration is typed in the empty context. -/
structure EnvClosed (E : RawEnv) (eqs : RawDefEq → Prop) : Prop where
  type_closed : ∀ {c : KName} {ci : RawConstInfo}, E.lookup c = some ci → ClosedN ci.type 0
  value_closed : ∀ {c : KName} {ci : RawConstInfo} {val : RawExpr},
    E.lookup c = some ci → ci.deltaValue? = some val → ClosedN val 0
  eqn_closed : ∀ {df : RawDefEq}, eqs df →
    ClosedN df.lhs 0 ∧ ClosedN df.rhs 0 ∧ ClosedN df.type 0

/-! ## 7. `projDF` under a structural operation

`projDF_transport` rebuilds a `projDF` derivation after an operation `f` on terms (`fb` under the
field binder) and `g` on levels, from the transported recursive premises. Its hypotheses are
exactly what the constructor's premises need to be stable: `f` commutes with the term
constructors and with instantiation, `fb` leaves the dependence test unchanged, and `g` keeps
levels in scope, keeps `0` semantically `0`, and preserves `projStructNeverProp pg` (the
projection guard). -/

theorem projDF_transport {ext : Bool} {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {ps ps' : List KName} {safety : Safety} {Γ' : List RawLocalDecl}
    (f fb : RawExpr → RawExpr) (g : KLevel → KLevel)
    (hf_sort : ∀ l, f (.sort l) = .sort (g l))
    (hf_const : ∀ c ls, f (.const c ls) = .const c (ls.map g))
    (hf_app : ∀ x y, f (.app x y) = .app (f x) (f y))
    (hf_forallE : ∀ nm A B bi, f (.forallE nm A B bi) = .forallE nm (f A) (fb B) bi)
    (hf_proj : ∀ tn j s, f (.proj tn j s) = .proj tn j (f s))
    (hf_inst : ∀ B a, f (B.inst1 a 0) = (fb B).inst1 (f a) 0)
    (hfb_dep : ∀ B, (fb B).hasLooseBVar 0 = B.hasLooseBVar 0)
    (hfbz : fb (.sort .zero) = .sort .zero)
    (hg_zero : g .zero = .zero)
    (hg_scope : ∀ l, Level.paramsInScope ps l = true → Level.paramsInScope ps' (g l) = true)
    (hg_guard : ∀ l, projStructNeverProp pg l → projStructNeverProp pg (g l))
    (hg_semZero : ∀ l, Level.SemEq l .zero → Level.SemEq (g l) .zero)
    {tn : KName} {indLps : List KName} {indTy : RawExpr} {nP nI nN : Nat} {allNms : List KName}
    {isRec isRefl uInd : Bool}
    {ctorNm : KName} {ctorLps : List KName} {ctorTy : RawExpr} {nF : Nat} {uCtor : Bool} {i : Nat}
    {ls : List KLevel} {params indices : List RawExpr} {s₁ s₂ : RawExpr} {structLvl fieldLvl : KLevel}
    {fieldTy : RawExpr} {rTys stepDoms stepBodies : List RawExpr} {stepLvls : List KLevel}
    {stepNms : List KName} {stepBis : List BinderInfo} {finalLvl : KLevel} {finalNm : KName}
    {finalBody : RawExpr} {finalBi : BinderInfo}
    (hctor : f (substLevelsRaw ctorLps ls ctorTy) = substLevelsRaw ctorLps (ls.map g) ctorTy)
    (hext : ext = true)
    (hlk : E.lookup tn =
      some (.inductInfo tn indLps indTy nP nI nN allNms [ctorNm] isRec isRefl uInd))
    (hlkc : E.lookup ctorNm = some (.ctorInfo ctorNm ctorLps ctorTy tn 0 nP nF uCtor))
    (hi : i < nF) (hparams : params.length = nP) (hindices : indices.length = nI)
    (hls1 : ls.length = indLps.length)
    (hls2 : ls.length = ctorLps.length) (hlsScope : ∀ l ∈ ls, Level.paramsInScope ps l = true)
    (hctorScope : exprLevelsInScope ctorLps ctorTy = true)
    (hsort : TypedDefEq ext pg E eqs ps' safety Γ'
      (f (RawExpr.mkAppList (.const tn ls) (params ++ indices)))
      (f (RawExpr.mkAppList (.const tn ls) (params ++ indices))) (f (.sort structLvl)))
    (hs : TypedDefEq ext pg E eqs ps' safety Γ' (f s₁) (f s₂)
      (f (RawExpr.mkAppList (.const tn ls) (params ++ indices))))
    (hrTys : rTys.length = nP + i + 1) (hstepLvls : stepLvls.length = nP + i)
    (hstepNms : stepNms.length = nP + i) (hstepDoms : stepDoms.length = nP + i)
    (hstepBodies : stepBodies.length = nP + i) (hstepBis : stepBis.length = nP + i)
    (hr0 : rTys[0]? = some (substLevelsRaw ctorLps ls ctorTy))
    (hsteps : ∀ k : Fin (nP + i),
      TypedDefEq ext pg E eqs ps' safety Γ'
        (f (rTys.getD k.val (.sort .zero)))
        (f (.forallE (stepNms.getD k.val an) (stepDoms.getD k.val (.sort .zero))
          (stepBodies.getD k.val (.sort .zero)) (stepBis.getD k.val biD)))
        (f (.sort (stepLvls.getD k.val .zero))))
    (hrnext : ∀ k : Fin (nP + i),
      rTys[k.val + 1]? = some ((stepBodies.getD k.val (.sort .zero)).inst1
        ((params ++ (List.range i).map (fun j => RawExpr.proj tn j s₁)).getD k.val (.sort .zero)) 0))
    (hdep : ∀ k : Fin (nP + i),
      nP ≤ k.val → ¬ projStructNeverProp pg structLvl →
      (stepBodies.getD k.val (.sort .zero)).hasLooseBVar 0 = true →
      TypedDefEq ext pg E eqs ps' safety Γ'
        (f (stepDoms.getD k.val (.sort .zero))) (f (stepDoms.getD k.val (.sort .zero)))
        (f (.sort .zero)))
    (hfinal : TypedDefEq ext pg E eqs ps' safety Γ'
      (f (rTys.getD (nP + i) (.sort .zero))) (f (.forallE finalNm fieldTy finalBody finalBi))
      (f (.sort finalLvl)))
    (hfield : TypedDefEq ext pg E eqs ps' safety Γ' (f fieldTy) (f fieldTy) (f (.sort fieldLvl)))
    (hallowed : projFieldAllowed pg structLvl fieldLvl) :
    TypedDefEq ext pg E eqs ps' safety Γ' (.proj tn i (f s₁)) (.proj tn i (f s₂)) (f fieldTy) := by
  have hfz : f (.sort .zero) = .sort .zero := by rw [hf_sort, hg_zero]
  have hmk : f (RawExpr.mkAppList (.const tn ls) (params ++ indices)) =
      RawExpr.mkAppList (.const tn (ls.map g)) (params.map f ++ indices.map f) := by
    rw [mkAppList_hom f hf_app, hf_const, List.map_append]
  rw [hmk, hf_sort] at hsort
  rw [hmk] at hs
  rw [hf_forallE, hf_sort] at hfinal
  rw [hf_sort] at hfield
  refine TypedDefEq.projDF (ls := ls.map g) (params := params.map f) (indices := indices.map f)
    (rTys := rTys.map f)
    (stepDoms := stepDoms.map f) (stepBodies := stepBodies.map fb) (stepLvls := stepLvls.map g)
    (stepNms := stepNms) (stepBis := stepBis) (structLvl := g structLvl) (fieldLvl := g fieldLvl)
    (finalLvl := g finalLvl) (finalNm := finalNm) (finalBody := fb finalBody) (finalBi := finalBi)
    hext hlk hlkc hi (by simpa using hparams) (by simpa using hindices)
    (by simpa using hls1)
    (by simpa using hls2) ?_ hctorScope hsort hs (by simpa using hrTys) (by simpa using hstepLvls)
    hstepNms (by simpa using hstepDoms) (by simpa using hstepBodies) hstepBis ?_ ?_ ?_ ?_ ?_
    hfield ?_
  · intro l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    exact hg_scope l' (hlsScope l' hl')
  · rw [List.getElem?_map, hr0, Option.map_some, hctor]
  · intro k
    have := hsteps k
    rw [hf_forallE, hf_sort] at this
    rw [getD_map_fix f rTys _ hfz, getD_map_fix f stepDoms _ hfz,
      getD_map_fix fb stepBodies _ hfbz, getD_map_fix g stepLvls _ hg_zero]
    exact this
  · intro k
    rw [List.getElem?_map, hrnext k, Option.map_some, hf_inst, getD_map_fix fb stepBodies _ hfbz,
      ← projArgs_map f tn params i s₁ (fun j => hf_proj tn j s₁), getD_map_fix f _ _ hfz]
  · intro k hk hnp htest
    rw [getD_map_fix fb stepBodies _ hfbz, hfb_dep] at htest
    rw [getD_map_fix f stepDoms _ hfz]
    have := hdep k hk (fun h => hnp (hg_guard _ h)) htest
    rwa [hfz] at this
  · rw [getD_map_fix f rTys _ hfz]
    exact hfinal
  · rcases hallowed with h | h
    · exact Or.inl (hg_guard _ h)
    · exact Or.inr (hg_semZero _ h)

theorem mkAppList_lift (h : RawExpr) (args : List RawExpr) (n k : Nat) :
    (RawExpr.mkAppList h args).lift n k = RawExpr.mkAppList (h.lift n k) (args.map (·.lift n k)) :=
  mkAppList_hom (fun e => e.lift n k) (fun _ _ => rfl) h args

theorem mkAppList_inst1 (h : RawExpr) (args : List RawExpr) (e₀ : RawExpr) (k : Nat) :
    (RawExpr.mkAppList h args).inst1 e₀ k =
      RawExpr.mkAppList (h.inst1 e₀ k) (args.map (·.inst1 e₀ k)) :=
  mkAppList_hom (fun e => e.inst1 e₀ k) (fun _ _ => rfl) h args

theorem mkAppList_substLevels (h : RawExpr) (args : List RawExpr) (ps : List KName)
    (us : List KLevel) :
    substLevelsRaw ps us (RawExpr.mkAppList h args) =
      RawExpr.mkAppList (substLevelsRaw ps us h) (args.map (substLevelsRaw ps us)) :=
  mkAppList_hom (substLevelsRaw ps us) (fun _ _ => rfl) h args

/-! ## 7b. `structEta` under a structural operation

`structEta_transport` rebuilds a `structEta` derivation after an operation `f` on terms and `g` on
levels that commutes with constants, applications and projections: the type applied to the
parameters and the constructor applied to the parameters and to the projections of `e` go to the
same forms at `ls.map g`, `params.map f` and `f e`. -/

theorem structEta_transport {ext : Bool} {pg : ProjGuardPolicy} {E : RawEnv}
    {eqs : RawDefEq → Prop} {ps' : List KName} {safety : Safety} {Γ' : List RawLocalDecl}
    (f : RawExpr → RawExpr) (g : KLevel → KLevel)
    (hf_const : ∀ c ls, f (.const c ls) = .const c (ls.map g))
    (hf_app : ∀ x y, f (.app x y) = .app (f x) (f y))
    (hf_proj : ∀ tn j s, f (.proj tn j s) = .proj tn j (f s))
    {tn : KName} {indLps : List KName} {indTy : RawExpr} {nP nN : Nat} {allNms : List KName}
    {isRefl uInd : Bool} {ctorNm : KName} {ctorLps : List KName} {ctorTy : RawExpr} {nF : Nat}
    {uCtor : Bool} {ls : List KLevel} {params : List RawExpr} {e : RawExpr}
    (hext : ext = true)
    (hlk : E.lookup tn =
      some (.inductInfo tn indLps indTy nP 0 nN allNms [ctorNm] false isRefl uInd))
    (hlkc : E.lookup ctorNm = some (.ctorInfo ctorNm ctorLps ctorTy tn 0 nP nF uCtor))
    (hparams : params.length = nP)
    (he : TypedDefEq ext pg E eqs ps' safety Γ' (f e) (f e)
      (f (RawExpr.mkAppList (.const tn ls) params)))
    (hs : TypedDefEq ext pg E eqs ps' safety Γ'
      (f (RawExpr.mkAppList (.const ctorNm ls)
        (params ++ (List.range nF).map (fun j => RawExpr.proj tn j e))))
      (f (RawExpr.mkAppList (.const ctorNm ls)
        (params ++ (List.range nF).map (fun j => RawExpr.proj tn j e))))
      (f (RawExpr.mkAppList (.const tn ls) params))) :
    TypedDefEq ext pg E eqs ps' safety Γ' (f e)
      (f (RawExpr.mkAppList (.const ctorNm ls)
        (params ++ (List.range nF).map (fun j => RawExpr.proj tn j e))))
      (f (RawExpr.mkAppList (.const tn ls) params)) := by
  have hT : f (RawExpr.mkAppList (.const tn ls) params) =
      RawExpr.mkAppList (.const tn (ls.map g)) (params.map f) := by
    rw [mkAppList_hom f hf_app, hf_const]
  have hR : f (RawExpr.mkAppList (.const ctorNm ls)
        (params ++ (List.range nF).map (fun j => RawExpr.proj tn j e))) =
      RawExpr.mkAppList (.const ctorNm (ls.map g))
        (params.map f ++ (List.range nF).map (fun j => RawExpr.proj tn j (f e))) := by
    rw [mkAppList_hom f hf_app, hf_const, projArgs_map f tn params nF e (fun j => hf_proj tn j e)]
  rw [hT, hR] at hs ⊢
  rw [hT] at he
  exact TypedDefEq.structEta hext hlk hlkc (by rw [List.length_map]; exact hparams) he hs

/-! ## 8. Weakening -/

/-- **Weakening.** Inserting declarations into the context, with the de Bruijn lift, preserves
derivations, for both values of `ext` and every projection policy. -/
theorem TypedDefEq.weakN {ext : Bool} {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {ps : List KName} {safety : Safety} (henv : EnvClosed E eqs) {n : Nat}
    {Γ : List RawLocalDecl} {e₁ e₂ A : RawExpr} (H : TypedDefEq ext pg E eqs ps safety Γ e₁ e₂ A) :
    ∀ {k : Nat} {Γ' : List RawLocalDecl}, LiftCtx n k Γ Γ' →
      TypedDefEq ext pg E eqs ps safety Γ' (e₁.lift n k) (e₂.lift n k) (A.lift n k) := by
  induction H with
  | bvar hl =>
    intro k Γ' W
    rw [lift_bvar']
    exact .bvar (LocalTyLookup.weakN W hl)
  | symm _ ih => intro k Γ' W; exact .symm (ih W)
  | trans _ _ ih1 ih2 => intro k Γ' W; exact .trans (ih1 W) (ih2 W)
  | sortDF h1 h2 h3 => intro k Γ' W; exact .sortDF h1 h2 h3
  | constDF hc hall hsc hls hls' hlen hsem =>
    intro k Γ' W
    rw [((henv.type_closed hc).substLevels _ _).lift_eq (Nat.zero_le k)]
    exact .constDF hc hall hsc hls hls' hlen hsem
  | appDF _ _ ihf iha =>
    intro k Γ' W
    rw [lift_inst1_zero]
    exact .appDF (ihf W) (iha W)
  | lamDF _ _ ihA ihb => intro k Γ' W; exact .lamDF (ihA W) (ihb W.succ)
  | forallEDF _ _ ihA ihb => intro k Γ' W; exact .forallEDF (ihA W) (ihb W.succ)
  | defeqDF _ _ ih1 ih2 => intro k Γ' W; exact .defeqDF (ih1 W) (ih2 W)
  | beta _ _ ihe iha =>
    intro k Γ' W
    rw [lift_inst1_zero, lift_inst1_zero]
    exact .beta (ihe W.succ) (iha W)
  | @eta Γ nm bi A B e _ ih =>
    intro k Γ' W
    have h := TypedDefEq.eta (ih W)
    have hbody : (RawExpr.lam nm A (.app (e.lift 1 0) (.bvar 0)) bi).lift n k =
        .lam nm (A.lift n k) (.app ((e.lift n k).lift 1 0) (.bvar 0)) bi := by
      show RawExpr.lam nm (A.lift n k)
        (.app ((e.lift 1 0).lift n (k + 1)) ((RawExpr.bvar 0).lift n (k + 1))) bi = _
      rw [lift_bvar_lt (Nat.succ_pos k), lift_lift_comm e 1 n 0 k (Nat.zero_le _)]
    rw [hbody]
    exact h
  | proofIrrel _ _ _ ih1 ih2 ih3 => intro k Γ' W; exact .proofIrrel (ih1 W) (ih2 W) (ih3 W)
  | delta hc hall hdv hst hsv hls hlen =>
    intro k Γ' W
    rw [((henv.type_closed hc).substLevels _ _).lift_eq (Nat.zero_le k),
      ((henv.value_closed hc hdv).substLevels _ _).lift_eq (Nat.zero_le k)]
    exact .delta hc hall hdv hst hsv hls hlen
  | extra hdf hsl hsr hst hls hlen =>
    intro k Γ' W
    obtain ⟨h1, h2, h3⟩ := henv.eqn_closed hdf
    rw [(h1.substLevels _ _).lift_eq (Nat.zero_le k), (h2.substLevels _ _).lift_eq (Nat.zero_le k),
      (h3.substLevels _ _).lift_eq (Nat.zero_le k)]
    exact .extra hdf hsl hsr hst hls hlen
  | bvarZeta hext hl =>
    intro k Γ' W
    rw [lift_bvar']
    exact .bvarZeta hext (LocalValLookup.weakN W hl)
  | letDF hext _ _ _ ihA ihv ihb =>
    intro k Γ' W
    rw [lift_inst1_zero]
    exact .letDF hext (ihA W) (ihv W) (ihb W.succ)
  | zeta hext _ _ ihv ihb =>
    intro k Γ' W
    rw [lift_inst1_zero, lift_inst1_zero]
    exact .zeta hext (ihv W) (ihb W.succ)
  | natLitDF hext hnat _ ih =>
    intro k Γ' W
    have h := ih W
    rw [(natLitToRaw_closed _ 0).lift_eq (Nat.zero_le k)] at h ⊢
    exact .natLitDF hext hnat h
  | strLitDF hext hstr _ ih =>
    intro k Γ' W
    have h := ih W
    rw [(strLitToRaw_closed _ 0).lift_eq (Nat.zero_le k)] at h ⊢
    exact .strLitDF hext hstr h
  | quotLiftBeta hext hq hu hv _ _ ih1 ih2 =>
    intro k Γ' W
    exact .quotLiftBeta hext hq hu hv (ih1 W) (ih2 W)
  | projDF hext hlk hlkc hi hparams hindices hls1 hls2 hlsScope hctorScope _ _
      hrTys hstepLvls hstepNms hstepDoms hstepBodies hstepBis hr0 _ hrnext _ _ _ hallowed
      ihsort ihs ihsteps ihdep ihfinal ihfield =>
    intro k Γ' W
    exact projDF_transport (fun e => e.lift n k) (fun e => e.lift n (k + 1)) id
      (fun _ => rfl) (fun _ _ => by simp [RawExpr.lift]) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun B a => lift_inst1_zero B a n k)
      (fun B => hasLooseBVar_lift_lt B (Nat.succ_pos k) n)
      rfl rfl (fun _ h => h) (fun _ h => h) (fun _ h => h)
      (by rw [List.map_id]; exact ((henv.type_closed hlkc).substLevels _ _).lift_eq (Nat.zero_le k))
      hext hlk hlkc hi hparams hindices hls1 hls2 hlsScope hctorScope (ihsort W)
      (ihs W)
      hrTys hstepLvls hstepNms hstepDoms hstepBodies hstepBis hr0 (fun j => ihsteps j W) hrnext
      (fun j hj hnp htest => ihdep j hj hnp htest W) (ihfinal W) (ihfield W) hallowed
  | projBeta hext hlk hlkc hi hargs hval _ _ ih1 ih2 =>
    intro k Γ' W
    have h1 := ih1 W
    simp only [RawExpr.lift, mkAppList_lift] at h1 ⊢
    exact .projBeta hext hlk hlkc hi (by simpa using hargs)
      (by rw [List.getElem?_map, hval]; rfl) h1 (ih2 W)
  | structEta hext hlk hlkc hparams _ _ ihe ihs =>
    intro k Γ' W
    exact structEta_transport (fun e => e.lift n k) id (fun _ _ => by simp [RawExpr.lift])
      (fun _ _ => rfl) (fun _ _ _ => rfl) hext hlk hlkc hparams (ihe W) (ihs W)

/-- Weakening by one declaration. -/
theorem TypedDefEq.weak {ext : Bool} {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {ps : List KName} {safety : Safety} (henv : EnvClosed E eqs) {Γ : List RawLocalDecl}
    {e₁ e₂ A : RawExpr} (d : RawLocalDecl) (H : TypedDefEq ext pg E eqs ps safety Γ e₁ e₂ A) :
    TypedDefEq ext pg E eqs ps safety (d :: Γ) (e₁.lift 1 0) (e₂.lift 1 0) (A.lift 1 0) :=
  TypedDefEq.weakN henv H LiftCtx.one

/-! ## 9. Universe-level instantiation -/

/-- `projDF`'s guard `projStructNeverProp pg` is preserved by the level substitution. -/
def ProjGuardStable (pg : ProjGuardPolicy) (ps : List KName) (us : List KLevel) : Prop :=
  ∀ l, projStructNeverProp pg l → projStructNeverProp pg (substLevelRaw ps us l)

/-- Under `strictNeverZero` (the policy of Lean 4.36's `inferProj`: `!isNeverZero`), the guard
is preserved by every level substitution. -/
theorem projGuardStable_strict (ps : List KName) (us : List KLevel) :
    ProjGuardStable .strictNeverZero ps us :=
  fun _ h => isNeverZero_substLevelRaw ps us h

/-- **Level instantiation.** Substituting universe parameters `ps := us` preserves derivations.
`projDF` needs its guard preserved (`ProjGuardStable`); every other constructor is stable
outright. See `TypedDefEq.instL_core` and `TypedDefEq.instL_strict` for the unconditional cases,
and `Control.projGuardStable_semEqZero_fails` for the failure under `semEqZero`. -/
theorem TypedDefEq.instL {ext : Bool} {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {ps : List KName} {safety : Safety} {ps' : List KName} {us : List KLevel}
    (hlen : us.length = ps.length) (hus : ∀ u ∈ us, Level.paramsInScope ps' u = true)
    (hpg : ext = true → ProjGuardStable pg ps us)
    {Γ : List RawLocalDecl} {e₁ e₂ A : RawExpr} (H : TypedDefEq ext pg E eqs ps safety Γ e₁ e₂ A) :
    TypedDefEq ext pg E eqs ps' safety (Γ.map (declSubstLevels ps us))
      (substLevelsRaw ps us e₁) (substLevelsRaw ps us e₂) (substLevelsRaw ps us A) := by
  have hsc : ∀ {ls : List KLevel}, (∀ l ∈ ls, Level.paramsInScope ps l = true) →
      ∀ l ∈ ls.map (substLevelRaw ps us), Level.paramsInScope ps' l = true := by
    intro ls hls l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    exact paramsInScope_substLevelRaw hlen hus (hls l' hl')
  induction H with
  | bvar hl => exact .bvar (LocalTyLookup.substLevels ps us hl)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 h3 =>
    exact .sortDF (paramsInScope_substLevelRaw hlen hus h1) (paramsInScope_substLevelRaw hlen hus h2)
      (semEq_substLevelRaw h3 ps us)
  | constDF hc hall hscope hls hls' hlen' hsem =>
    rw [substLevelsRaw_comp hlen' ps us hscope]
    exact .constDF hc hall hscope (hsc hls) (hsc hls') (by simpa using hlen')
      (levelListSemEq_map hsem ps us)
  | appDF _ _ ihf iha =>
    rw [substLevelsRaw_inst1]
    exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
  | forallEDF _ _ ihA ihb => exact .forallEDF ihA ihb
  | defeqDF _ _ ih1 ih2 => exact .defeqDF ih1 ih2
  | beta _ _ ihe iha =>
    rw [substLevelsRaw_inst1, substLevelsRaw_inst1]
    exact .beta ihe iha
  | @eta Γ nm bi A B e _ ih =>
    have h := TypedDefEq.eta ih
    have hbody : substLevelsRaw ps us (RawExpr.lam nm A (.app (e.lift 1 0) (.bvar 0)) bi) =
        .lam nm (substLevelsRaw ps us A) (.app ((substLevelsRaw ps us e).lift 1 0) (.bvar 0)) bi := by
      show RawExpr.lam nm (substLevelsRaw ps us A)
        (.app (substLevelsRaw ps us (e.lift 1 0)) (.bvar 0)) bi = _
      rw [substLevelsRaw_lift]
    rw [hbody]
    exact h
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | delta hc hall hdv hst hsv hls hlen' =>
    rw [substLevelsRaw_comp hlen' ps us hst, substLevelsRaw_comp hlen' ps us hsv]
    exact .delta hc hall hdv hst hsv (hsc hls) (by simpa using hlen')
  | extra hdf hsl hsr hst hls hlen' =>
    rw [substLevelsRaw_comp hlen' ps us hsl, substLevelsRaw_comp hlen' ps us hsr,
      substLevelsRaw_comp hlen' ps us hst]
    exact .extra hdf hsl hsr hst (hsc hls) (by simpa using hlen')
  | bvarZeta hext hl => exact .bvarZeta hext (LocalValLookup.substLevels ps us hl)
  | letDF hext _ _ _ ihA ihv ihb =>
    rw [substLevelsRaw_inst1]
    exact .letDF hext ihA ihv ihb
  | zeta hext _ _ ihv ihb =>
    rw [substLevelsRaw_inst1, substLevelsRaw_inst1]
    exact .zeta hext ihv ihb
  | natLitDF hext hnat _ ih =>
    rw [substLevelsRaw_natLitToRaw] at ih ⊢
    exact .natLitDF hext hnat ih
  | strLitDF hext hstr _ ih =>
    rw [substLevelsRaw_strLitToRaw] at ih ⊢
    exact .strLitDF hext hstr ih
  | quotLiftBeta hext hq hu hv _ _ ih1 ih2 =>
    exact .quotLiftBeta hext hq (paramsInScope_substLevelRaw hlen hus hu)
      (paramsInScope_substLevelRaw hlen hus hv) ih1 ih2
  | projDF hext hlk hlkc hi hparams hindices hls1 hls2 hlsScope hctorScope _ _
      hrTys hstepLvls hstepNms hstepDoms hstepBodies hstepBis hr0 _ hrnext _ _ _ hallowed
      ihsort ihs ihsteps ihdep ihfinal ihfield =>
    exact projDF_transport (substLevelsRaw ps us) (substLevelsRaw ps us) (substLevelRaw ps us)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun B a => substLevelsRaw_inst1 ps us B a 0) (fun B => hasLooseBVar_substLevelsRaw ps us B 0)
      rfl rfl
      (fun _ h => paramsInScope_substLevelRaw hlen hus h) (hpg hext)
      (fun _ h => semEq_substLevelRaw h ps us) (substLevelsRaw_comp hls2 ps us hctorScope)
      hext hlk hlkc hi hparams hindices hls1 hls2 hlsScope hctorScope ihsort ihs
      hrTys hstepLvls hstepNms hstepDoms hstepBodies hstepBis hr0 ihsteps hrnext
      ihdep ihfinal ihfield hallowed
  | projBeta hext hlk hlkc hi hargs hval _ _ ih1 ih2 =>
    simp only [substLevelsRaw, mkAppList_substLevels] at ih1 ⊢
    exact .projBeta hext hlk hlkc hi (by simpa using hargs)
      (by rw [List.getElem?_map, hval]; rfl) ih1 ih2
  | structEta hext hlk hlkc hparams _ _ ihe ihs =>
    exact structEta_transport (substLevelsRaw ps us) (substLevelRaw ps us) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl) hext hlk hlkc hparams ihe ihs

/-- Level instantiation for the core judgment (`ext = false`), which has no projections. -/
theorem TypedDefEq.instL_core {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {ps : List KName} {safety : Safety} {ps' : List KName} {us : List KLevel}
    (hlen : us.length = ps.length) (hus : ∀ u ∈ us, Level.paramsInScope ps' u = true)
    {Γ : List RawLocalDecl} {e₁ e₂ A : RawExpr} (H : TypedDefEq false pg E eqs ps safety Γ e₁ e₂ A) :
    TypedDefEq false pg E eqs ps' safety (Γ.map (declSubstLevels ps us))
      (substLevelsRaw ps us e₁) (substLevelsRaw ps us e₂) (substLevelsRaw ps us A) :=
  TypedDefEq.instL hlen hus (fun h => absurd h (by decide)) H

/-- Level instantiation under the `strictNeverZero` projection policy, for both values of
`ext`. -/
theorem TypedDefEq.instL_strict {ext : Bool} {E : RawEnv} {eqs : RawDefEq → Prop}
    {ps : List KName} {safety : Safety} {ps' : List KName} {us : List KLevel}
    (hlen : us.length = ps.length) (hus : ∀ u ∈ us, Level.paramsInScope ps' u = true)
    {Γ : List RawLocalDecl} {e₁ e₂ A : RawExpr}
    (H : TypedDefEq ext .strictNeverZero E eqs ps safety Γ e₁ e₂ A) :
    TypedDefEq ext .strictNeverZero E eqs ps' safety (Γ.map (declSubstLevels ps us))
      (substLevelsRaw ps us e₁) (substLevelsRaw ps us e₂) (substLevelsRaw ps us A) :=
  TypedDefEq.instL hlen hus (fun _ => projGuardStable_strict ps us) H

/-! ## 10. Substitution -/

/-- What the substituted term must satisfy: for `cdecl A`, `e₀ : A`; for `ldecl A v`,
`e₀ ≡ v : A` (in particular `e₀ = v` with `v : A`). -/
def SubstFits (ext : Bool) (pg : ProjGuardPolicy) (E : RawEnv) (eqs : RawDefEq → Prop)
    (ps : List KName) (safety : Safety) (Γ₀ : List RawLocalDecl) (e₀ : RawExpr) :
    RawLocalDecl → Prop
  | .cdecl A => TypedDefEq ext pg E eqs ps safety Γ₀ e₀ e₀ A
  | .ldecl A v => TypedDefEq ext pg E eqs ps safety Γ₀ e₀ v A

theorem SubstFits.hasType {ext : Bool} {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {ps : List KName} {safety : Safety} {Γ₀ : List RawLocalDecl} {e₀ : RawExpr} :
    ∀ {d₀ : RawLocalDecl}, SubstFits ext pg E eqs ps safety Γ₀ e₀ d₀ →
      TypedDefEq ext pg E eqs ps safety Γ₀ e₀ e₀ d₀.type
  | .cdecl _, h => h
  | .ldecl _ _, h => .trans h (.symm h)

theorem inst1_lift_self' (e x : RawExpr) (k : Nat) : (e.lift 1 k).inst1 x k = e :=
  inst1_lift_self e x k

theorem lift_inst1_lo' (e x : RawExpr) (n k j : Nat) (h : k ≤ j) :
    (e.inst1 x j).lift n k = (e.lift n k).inst1 x (j + n) :=
  lift_inst1_lo e x n k j h

theorem inst1_bvar_self (r : RawExpr) (k : Nat) : (RawExpr.bvar k).inst1 r k = r.lift k 0 := by
  show (RawExpr.bvar k).instRev [r] k = _
  rw [inst1_bvar, ite_eq_right (Nat.lt_irrefl k), ite_eq_left rfl]

theorem inst1_bvar_succ (r : RawExpr) (i : Nat) : (RawExpr.bvar (i + 1)).inst1 r 0 = .bvar i := by
  show (RawExpr.bvar (i + 1)).instRev [r] 0 = _
  rw [inst1_bvar, ite_eq_right (Nat.not_lt_zero _), ite_eq_right (Nat.succ_ne_zero i)]
  rfl

theorem lift_one_bvar (i : Nat) : (RawExpr.bvar i).lift 1 0 = .bvar (i + 1) := by
  rw [lift_bvar, ite_eq_right (Nat.not_lt_zero _)]

theorem inst1_proj (tn : KName) (i : Nat) (s e₀ : RawExpr) (k : Nat) :
    (RawExpr.proj tn i s).inst1 e₀ k = .proj tn i (s.inst1 e₀ k) := rfl

theorem inst1_const (c : KName) (ls : List KLevel) (e₀ : RawExpr) (k : Nat) :
    (RawExpr.const c ls).inst1 e₀ k = .const c ls := rfl

theorem instN_bvar {ext : Bool} {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {ps : List KName} {safety : Safety} (henv : EnvClosed E eqs) {Γ₀ : List RawLocalDecl}
    {d₀ : RawLocalDecl} {e₀ : RawExpr} (h₀ : SubstFits ext pg E eqs ps safety Γ₀ e₀ d₀)
    {k : Nat} {Γ₁ Γ : List RawLocalDecl} (W : InstCtx Γ₀ d₀ e₀ k Γ₁ Γ) :
    ∀ {i : Nat} {A : RawExpr}, LocalTyLookup Γ₁ i A →
      TypedDefEq ext pg E eqs ps safety Γ ((RawExpr.bvar i).inst1 e₀ k)
        ((RawExpr.bvar i).inst1 e₀ k) (A.inst1 e₀ k) := by
  induction W with
  | zero =>
    intro i A H
    cases H with
    | zeroC =>
      rw [inst1_bvar_self, lift_zero, inst1_lift_self']
      exact h₀
    | zeroL =>
      rw [inst1_bvar_self, lift_zero, inst1_lift_self']
      exact SubstFits.hasType h₀
    | succ H =>
      rw [inst1_bvar_succ, inst1_lift_self']
      exact .bvar H
  | @succ k Γ₁ Γ d W ih =>
    intro i A H
    cases H with
    | @zeroC ty _ =>
      rw [inst1_bvar_lt (Nat.succ_pos k), ← lift_inst1_lo' ty e₀ 1 0 k (Nat.zero_le _)]
      exact .bvar .zeroC
    | @zeroL ty v _ =>
      rw [inst1_bvar_lt (Nat.succ_pos k), ← lift_inst1_lo' ty e₀ 1 0 k (Nat.zero_le _)]
      exact .bvar .zeroL
    | @succ _ _ i ty H =>
      have h := TypedDefEq.weak henv (declInst e₀ k d) (ih H)
      rw [lift_inst1_lo' _ e₀ 1 0 k (Nat.zero_le _), lift_inst1_lo' ty e₀ 1 0 k (Nat.zero_le _),
        lift_one_bvar] at h
      exact h

theorem instN_bvarZeta {ext : Bool} {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {ps : List KName} {safety : Safety} (henv : EnvClosed E eqs) {Γ₀ : List RawLocalDecl}
    {d₀ : RawLocalDecl} {e₀ : RawExpr} (h₀ : SubstFits ext pg E eqs ps safety Γ₀ e₀ d₀)
    (hext : ext = true) {k : Nat} {Γ₁ Γ : List RawLocalDecl} (W : InstCtx Γ₀ d₀ e₀ k Γ₁ Γ) :
    ∀ {i : Nat} {val A : RawExpr}, LocalValLookup Γ₁ i val A →
      TypedDefEq ext pg E eqs ps safety Γ ((RawExpr.bvar i).inst1 e₀ k) (val.inst1 e₀ k)
        (A.inst1 e₀ k) := by
  induction W with
  | zero =>
    intro i val A H
    cases H with
    | zero =>
      rw [inst1_bvar_self, lift_zero, inst1_lift_self', inst1_lift_self']
      exact h₀
    | succ H =>
      rw [inst1_bvar_succ, inst1_lift_self', inst1_lift_self']
      exact .bvarZeta hext H
  | @succ k Γ₁ Γ d W ih =>
    intro i val A H
    cases H with
    | @zero ty v _ =>
      rw [inst1_bvar_lt (Nat.succ_pos k), ← lift_inst1_lo' ty e₀ 1 0 k (Nat.zero_le _),
        ← lift_inst1_lo' v e₀ 1 0 k (Nat.zero_le _)]
      exact .bvarZeta hext .zero
    | @succ _ _ i v ty H =>
      have h := TypedDefEq.weak henv (declInst e₀ k d) (ih H)
      rw [lift_inst1_lo' _ e₀ 1 0 k (Nat.zero_le _), lift_inst1_lo' v e₀ 1 0 k (Nat.zero_le _),
        lift_inst1_lo' ty e₀ 1 0 k (Nat.zero_le _), lift_one_bvar] at h
      exact h

/-- **Substitution.** Substituting `e₀` for the declaration `d₀` at depth `k` preserves
derivations: for a `cdecl A` any `e₀ : A`, for a `let` declaration `ldecl A v` any
`e₀ ≡ v : A`. For both values of `ext` and every projection policy. -/
theorem TypedDefEq.instN {ext : Bool} {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {ps : List KName} {safety : Safety} (henv : EnvClosed E eqs) {Γ₀ : List RawLocalDecl}
    {d₀ : RawLocalDecl} {e₀ : RawExpr} (h₀ : SubstFits ext pg E eqs ps safety Γ₀ e₀ d₀)
    {Γ₁ : List RawLocalDecl} {e₁ e₂ A : RawExpr} (H : TypedDefEq ext pg E eqs ps safety Γ₁ e₁ e₂ A) :
    ∀ {k : Nat} {Γ : List RawLocalDecl}, InstCtx Γ₀ d₀ e₀ k Γ₁ Γ →
      TypedDefEq ext pg E eqs ps safety Γ (e₁.inst1 e₀ k) (e₂.inst1 e₀ k) (A.inst1 e₀ k) := by
  induction H with
  | bvar hl => intro k Γ W; exact instN_bvar henv h₀ W hl
  | symm _ ih => intro k Γ W; exact .symm (ih W)
  | trans _ _ ih1 ih2 => intro k Γ W; exact .trans (ih1 W) (ih2 W)
  | sortDF h1 h2 h3 => intro k Γ W; exact .sortDF h1 h2 h3
  | constDF hc hall hscope hls hls' hlen hsem =>
    intro k Γ W
    rw [((henv.type_closed hc).substLevels _ _).inst1_eq' e₀ k]
    exact .constDF hc hall hscope hls hls' hlen hsem
  | appDF _ _ ihf iha =>
    intro k Γ W
    rw [inst1_inst1_zero]
    exact .appDF (ihf W) (iha W)
  | lamDF _ _ ihA ihb => intro k Γ W; exact .lamDF (ihA W) (ihb W.succ)
  | forallEDF _ _ ihA ihb => intro k Γ W; exact .forallEDF (ihA W) (ihb W.succ)
  | defeqDF _ _ ih1 ih2 => intro k Γ W; exact .defeqDF (ih1 W) (ih2 W)
  | beta _ _ ihe iha =>
    intro k Γ W
    rw [inst1_inst1_zero, inst1_inst1_zero]
    exact .beta (ihe W.succ) (iha W)
  | @eta Γ₁ nm bi A B e _ ih =>
    intro k Γ W
    have h := TypedDefEq.eta (ih W)
    have hbody : (RawExpr.lam nm A (.app (e.lift 1 0) (.bvar 0)) bi).inst1 e₀ k =
        .lam nm (A.inst1 e₀ k) (.app ((e.inst1 e₀ k).lift 1 0) (.bvar 0)) bi := by
      show RawExpr.lam nm (A.inst1 e₀ k)
        (.app ((e.lift 1 0).inst1 e₀ (k + 1)) ((RawExpr.bvar 0).inst1 e₀ (k + 1))) bi = _
      rw [inst1_bvar_lt (Nat.succ_pos k), ← lift_inst1_lo' e e₀ 1 0 k (Nat.zero_le _)]
    rw [hbody]
    exact h
  | proofIrrel _ _ _ ih1 ih2 ih3 => intro k Γ W; exact .proofIrrel (ih1 W) (ih2 W) (ih3 W)
  | delta hc hall hdv hst hsv hls hlen =>
    intro k Γ W
    rw [((henv.type_closed hc).substLevels _ _).inst1_eq' e₀ k,
      ((henv.value_closed hc hdv).substLevels _ _).inst1_eq' e₀ k]
    exact .delta hc hall hdv hst hsv hls hlen
  | extra hdf hsl hsr hst hls hlen =>
    intro k Γ W
    obtain ⟨h1, h2, h3⟩ := henv.eqn_closed hdf
    rw [(h1.substLevels _ _).inst1_eq' e₀ k, (h2.substLevels _ _).inst1_eq' e₀ k,
      (h3.substLevels _ _).inst1_eq' e₀ k]
    exact .extra hdf hsl hsr hst hls hlen
  | bvarZeta hext hl => intro k Γ W; exact instN_bvarZeta henv h₀ hext W hl
  | letDF hext _ _ _ ihA ihv ihb =>
    intro k Γ W
    rw [inst1_inst1_zero]
    exact .letDF hext (ihA W) (ihv W) (ihb W.succ)
  | zeta hext _ _ ihv ihb =>
    intro k Γ W
    rw [inst1_inst1_zero, inst1_inst1_zero]
    exact .zeta hext (ihv W) (ihb W.succ)
  | natLitDF hext hnat _ ih =>
    intro k Γ W
    have h := ih W
    rw [(natLitToRaw_closed _ 0).inst1_eq' e₀ k] at h ⊢
    exact .natLitDF hext hnat h
  | strLitDF hext hstr _ ih =>
    intro k Γ W
    have h := ih W
    rw [(strLitToRaw_closed _ 0).inst1_eq' e₀ k] at h ⊢
    exact .strLitDF hext hstr h
  | quotLiftBeta hext hq hu hv _ _ ih1 ih2 =>
    intro k Γ W
    exact .quotLiftBeta hext hq hu hv (ih1 W) (ih2 W)
  | projDF hext hlk hlkc hi hparams hindices hls1 hls2 hlsScope hctorScope _ _
      hrTys hstepLvls hstepNms hstepDoms hstepBodies hstepBis hr0 _ hrnext _ _ _ hallowed
      ihsort ihs ihsteps ihdep ihfinal ihfield =>
    intro k Γ W
    exact projDF_transport (fun e => e.inst1 e₀ k) (fun e => e.inst1 e₀ (k + 1)) id
      (fun _ => rfl) (fun _ _ => by rw [List.map_id]; rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun B a => inst1_inst1_zero B a e₀ k)
      (fun B => hasLooseBVar_inst1_lt B e₀ (Nat.succ_pos k))
      rfl rfl (fun _ h => h) (fun _ h => h) (fun _ h => h)
      (by rw [List.map_id]; exact ((henv.type_closed hlkc).substLevels _ _).inst1_eq' e₀ k)
      hext hlk hlkc hi hparams hindices hls1 hls2 hlsScope hctorScope (ihsort W)
      (ihs W)
      hrTys hstepLvls hstepNms hstepDoms hstepBodies hstepBis hr0 (fun j => ihsteps j W) hrnext
      (fun j hj hnp htest => ihdep j hj hnp htest W) (ihfinal W) (ihfield W) hallowed
  | projBeta hext hlk hlkc hi hargs hval _ _ ih1 ih2 =>
    intro k Γ W
    have h1 := ih1 W
    rw [inst1_proj, mkAppList_inst1, inst1_const] at h1 ⊢
    exact .projBeta hext hlk hlkc hi (by simpa using hargs)
      (by rw [List.getElem?_map, hval]; rfl) h1 (ih2 W)
  | structEta hext hlk hlkc hparams _ _ ihe ihs =>
    intro k Γ W
    exact structEta_transport (fun e => e.inst1 e₀ k) id (fun _ _ => by rw [List.map_id]; rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl) hext hlk hlkc hparams (ihe W) (ihs W)

/-- Substitution for the outermost hypothesis. -/
theorem TypedDefEq.inst_cdecl {ext : Bool} {pg : ProjGuardPolicy} {E : RawEnv}
    {eqs : RawDefEq → Prop} {ps : List KName} {safety : Safety} (henv : EnvClosed E eqs)
    {Γ : List RawLocalDecl} {A₀ a e₁ e₂ B : RawExpr}
    (H : TypedDefEq ext pg E eqs ps safety (.cdecl A₀ :: Γ) e₁ e₂ B)
    (ha : TypedDefEq ext pg E eqs ps safety Γ a a A₀) :
    TypedDefEq ext pg E eqs ps safety Γ (e₁.inst1 a 0) (e₂.inst1 a 0) (B.inst1 a 0) :=
  TypedDefEq.instN henv (d₀ := .cdecl A₀) ha H .zero

/-- Substitution of the outermost `let` variable by its value (`zeta` inside a derivation). -/
theorem TypedDefEq.inst_ldecl {ext : Bool} {pg : ProjGuardPolicy} {E : RawEnv}
    {eqs : RawDefEq → Prop} {ps : List KName} {safety : Safety} (henv : EnvClosed E eqs)
    {Γ : List RawLocalDecl} {A₀ v e₁ e₂ B : RawExpr}
    (H : TypedDefEq ext pg E eqs ps safety (.ldecl A₀ v :: Γ) e₁ e₂ B)
    (hv : TypedDefEq ext pg E eqs ps safety Γ v v A₀) :
    TypedDefEq ext pg E eqs ps safety Γ (e₁.inst1 v 0) (e₂.inst1 v 0) (B.inst1 v 0) :=
  TypedDefEq.instN henv (d₀ := .ldecl A₀ v) hv H .zero

/-! ## 11. Closedness of derivable judgments

The tool that discharges `EnvClosed` at admission: a declaration typed in the empty context is
closed. lean4lean's `IsDefEq.closedN'`. -/

/-- The type (and value) of a declaration have no loose bound variable beyond the context
below it. -/
def DeclClosed : RawLocalDecl → Nat → Prop
  | .cdecl A, n => ClosedN A n
  | .ldecl A v, n => ClosedN A n ∧ ClosedN v n

def CtxClosed : List RawLocalDecl → Prop
  | [] => True
  | d :: Γ => CtxClosed Γ ∧ DeclClosed d Γ.length

theorem LocalTyLookup.closed {Γ : List RawLocalDecl} {i : Nat} {A : RawExpr}
    (H : LocalTyLookup Γ i A) (hΓ : CtxClosed Γ) : i < Γ.length ∧ ClosedN A Γ.length := by
  induction H with
  | zeroC => exact ⟨Nat.succ_pos _, hΓ.2.lift 1 0⟩
  | zeroL => exact ⟨Nat.succ_pos _, hΓ.2.1.lift 1 0⟩
  | succ _ ih =>
    obtain ⟨h1, h2⟩ := ih hΓ.1
    exact ⟨Nat.succ_lt_succ h1, h2.lift 1 0⟩

theorem LocalValLookup.closed {Γ : List RawLocalDecl} {i : Nat} {val A : RawExpr}
    (H : LocalValLookup Γ i val A) (hΓ : CtxClosed Γ) :
    i < Γ.length ∧ ClosedN val Γ.length ∧ ClosedN A Γ.length := by
  induction H with
  | zero => exact ⟨Nat.succ_pos _, hΓ.2.2.lift 1 0, hΓ.2.1.lift 1 0⟩
  | succ _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih hΓ.1
    exact ⟨Nat.succ_lt_succ h1, h2.lift 1 0, h3.lift 1 0⟩

/-- **Closedness.** Both sides and the type of a derivable judgment are closed over its
context. -/
theorem TypedDefEq.closedN {ext : Bool} {pg : ProjGuardPolicy} {E : RawEnv}
    {eqs : RawDefEq → Prop} {ps : List KName} {safety : Safety} (henv : EnvClosed E eqs)
    {Γ : List RawLocalDecl} {e₁ e₂ A : RawExpr} (H : TypedDefEq ext pg E eqs ps safety Γ e₁ e₂ A) :
    CtxClosed Γ → ClosedN e₁ Γ.length ∧ ClosedN e₂ Γ.length ∧ ClosedN A Γ.length := by
  induction H with
  | bvar hl =>
    intro hΓ
    obtain ⟨h1, h2⟩ := LocalTyLookup.closed hl hΓ
    exact ⟨h1, h1, h2⟩
  | symm _ ih => intro hΓ; obtain ⟨h1, h2, h3⟩ := ih hΓ; exact ⟨h2, h1, h3⟩
  | trans _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).2.1, (ih1 hΓ).2.2⟩
  | sortDF => intro _; exact ⟨trivial, trivial, trivial⟩
  | constDF hc =>
    intro _
    exact ⟨trivial, trivial, ((henv.type_closed hc).substLevels _ _).mono (Nat.zero_le _)⟩
  | appDF _ _ ihf iha =>
    intro hΓ
    obtain ⟨hf, hf', _, hB⟩ := ihf hΓ
    obtain ⟨ha, ha', _⟩ := iha hΓ
    exact ⟨⟨hf, ha⟩, ⟨hf', ha'⟩, ClosedN.inst1 (k := 0) hB ha⟩
  | lamDF _ _ ihA ihb =>
    intro hΓ
    obtain ⟨hA, hA', _⟩ := ihA hΓ
    obtain ⟨hb, hb', hB⟩ := ihb ⟨hΓ, hA⟩
    exact ⟨⟨hA, hb⟩, ⟨hA', hb'⟩, ⟨hA, hB⟩⟩
  | forallEDF _ _ ihA ihb =>
    intro hΓ
    obtain ⟨hA, hA', _⟩ := ihA hΓ
    obtain ⟨hb, hb', _⟩ := ihb ⟨hΓ, hA⟩
    exact ⟨⟨hA, hb⟩, ⟨hA', hb'⟩, trivial⟩
  | defeqDF _ _ ih1 ih2 => intro hΓ; exact ⟨(ih2 hΓ).1, (ih2 hΓ).2.1, (ih1 hΓ).2.1⟩
  | beta _ _ ihe iha =>
    intro hΓ
    obtain ⟨ha, _, hA⟩ := iha hΓ
    obtain ⟨he, _, hB⟩ := ihe ⟨hΓ, hA⟩
    exact ⟨⟨⟨hA, he⟩, ha⟩, ClosedN.inst1 (k := 0) he ha, ClosedN.inst1 (k := 0) hB ha⟩
  | eta _ ih =>
    intro hΓ
    obtain ⟨he, _, hA, hB⟩ := ih hΓ
    exact ⟨⟨hA, he.lift 1 0, Nat.succ_pos _⟩, he, hA, hB⟩
  | proofIrrel _ _ _ _ ih2 ih3 => intro hΓ; exact ⟨(ih2 hΓ).1, (ih3 hΓ).1, (ih2 hΓ).2.2⟩
  | delta hc _ hdv =>
    intro _
    exact ⟨trivial, ((henv.value_closed hc hdv).substLevels _ _).mono (Nat.zero_le _),
      ((henv.type_closed hc).substLevels _ _).mono (Nat.zero_le _)⟩
  | extra hdf =>
    intro _
    obtain ⟨h1, h2, h3⟩ := henv.eqn_closed hdf
    exact ⟨(h1.substLevels _ _).mono (Nat.zero_le _), (h2.substLevels _ _).mono (Nat.zero_le _),
      (h3.substLevels _ _).mono (Nat.zero_le _)⟩
  | bvarZeta _ hl =>
    intro hΓ
    obtain ⟨h1, h2, h3⟩ := LocalValLookup.closed hl hΓ
    exact ⟨h1, h2, h3⟩
  | letDF _ _ _ _ ihA ihv ihb =>
    intro hΓ
    obtain ⟨hA, hA', _⟩ := ihA hΓ
    obtain ⟨hv, hv', _⟩ := ihv hΓ
    obtain ⟨hb, hb', hB⟩ := ihb ⟨hΓ, hA, hv⟩
    exact ⟨⟨hA, hv, hb⟩, ⟨hA', hv', hb'⟩, ClosedN.inst1 (k := 0) hB hv⟩
  | zeta _ _ _ ihv ihb =>
    intro hΓ
    obtain ⟨hv, _, hA⟩ := ihv hΓ
    obtain ⟨hb, _, hB⟩ := ihb ⟨hΓ, hA, hv⟩
    exact ⟨⟨hA, hv, hb⟩, ClosedN.inst1 (k := 0) hb hv, ClosedN.inst1 (k := 0) hB hv⟩
  | natLitDF => intro _; exact ⟨trivial, natLitToRaw_closed _ _, trivial⟩
  | strLitDF => intro _; exact ⟨trivial, strLitToRaw_closed _ _, trivial⟩
  | quotLiftBeta _ _ _ _ _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).1, (ih1 hΓ).2.2⟩
  | projDF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihs _ _ _ ihfield =>
    intro hΓ
    exact ⟨(ihs hΓ).1, (ihs hΓ).2.1, (ihfield hΓ).1⟩
  | projBeta _ _ _ _ _ _ _ _ ih1 ih2 =>
    intro hΓ
    exact ⟨(ih1 hΓ).1, (ih2 hΓ).1, (ih2 hΓ).2.2⟩
  | structEta _ _ _ _ _ _ ihe ihs =>
    intro hΓ
    exact ⟨(ihe hΓ).1, (ihs hΓ).1, (ihe hΓ).2.2⟩

/-- Weakening from the empty context (lean4lean's `IsDefEq.weak0`). -/
theorem TypedDefEq.weak0 {ext : Bool} {pg : ProjGuardPolicy} {E : RawEnv}
    {eqs : RawDefEq → Prop} {ps : List KName} {safety : Safety} (henv : EnvClosed E eqs)
    {e₁ e₂ A : RawExpr} (H : TypedDefEq ext pg E eqs ps safety [] e₁ e₂ A)
    (Γ : List RawLocalDecl) : TypedDefEq ext pg E eqs ps safety Γ e₁ e₂ A := by
  have h := TypedDefEq.weakN henv H (LiftCtx.zero Γ rfl)
  obtain ⟨h1, h2, h3⟩ := TypedDefEq.closedN henv H trivial
  rwa [List.append_nil, h1.lift_eq (Nat.le_refl 0), h2.lift_eq (Nat.le_refl 0),
    h3.lift_eq (Nat.le_refl 0)] at h

theorem lookup_extend_cases {E : RawEnv} {a ci : RawConstInfo} {nm : KName}
    (h : (E.extend a).lookup nm = some ci) : ci = a ∨ E.lookup nm = some ci := by
  change (if (nm == a.name) = true then some a else E.lookup nm) = some ci at h
  by_cases he : (nm == a.name) = true
  · rw [ite_eq_left he] at h; exact Or.inl (Option.some.inj h).symm
  · rw [ite_eq_right he] at h; exact Or.inr h

/-- Adding a declaration with closed signature and value keeps the environment closed. -/
theorem EnvClosed.extend {E : RawEnv} {eqs : RawDefEq → Prop} (h : EnvClosed E eqs)
    {ci : RawConstInfo} (hty : ClosedN ci.type 0)
    (hval : ∀ v, ci.deltaValue? = some v → ClosedN v 0) : EnvClosed (E.extend ci) eqs where
  type_closed := by
    intro c ci' hc
    rcases lookup_extend_cases hc with rfl | hc
    · exact hty
    · exact h.type_closed hc
  value_closed := by
    intro c ci' val hc hv
    rcases lookup_extend_cases hc with rfl | hc
    · exact hval val hv
    · exact h.value_closed hc hv
  eqn_closed := h.eqn_closed

theorem envClosed_empty : EnvClosed RawEnv.empty (fun _ => False) where
  type_closed := fun h => by cases h
  value_closed := fun h => by cases h
  eqn_closed := fun h => h.elim

/-! ## 12. Controls -/

namespace Control

/-! ### Positive: the three operations on concrete derivations -/

def kU : KName := KName.mkSimple "u"

/-- `fun (α : Sort l) (x : α) => x`. -/
def idVal (l : KLevel) : RawExpr := .lam an (.sort l) (.lam an (.bvar 0) (.bvar 0) biD) biD

/-- `(α : Sort l) → α → α`. -/
def idTy (l : KLevel) : RawExpr := .forallE an (.sort l) (.forallE an (.bvar 0) (.bvar 1) biD) biD

theorem id_poly (pg : ProjGuardPolicy) :
    TypedHasType false pg RawEnv.empty (fun _ => False) [kU] .safe [] (idVal (.param kU))
      (idTy (.param kU)) :=
  .lamDF (.sortDF (by decide) (by decide) (fun _ => rfl)) (.lamDF (.bvar .zeroC) (.bvar .zeroC))

/-- Level instantiation `u := 0` of the polymorphic identity is the specification's own
`positive_control_prop_id`. -/
theorem id_instL (pg : ProjGuardPolicy) :
    TypedHasType false pg RawEnv.empty (fun _ => False) [] .safe [] (idVal .zero) (idTy .zero) :=
  TypedDefEq.instL_core (ps' := []) (us := [.zero]) rfl (by decide) (id_poly pg)

/-- The inner identity `[α : Prop] ⊢ fun (x : α) => x : α → α`. -/
theorem id_inner (pg : ProjGuardPolicy) :
    TypedHasType false pg RawEnv.empty (fun _ => False) [] .safe [.cdecl (.sort .zero)]
      (.lam an (.bvar 0) (.bvar 0) biD) (.forallE an (.bvar 0) (.bvar 1) biD) :=
  .lamDF (.bvar .zeroC) (.bvar .zeroC)

/-- Weakening it below a new top declaration shifts `α` to index 1. -/
theorem id_inner_weak (pg : ProjGuardPolicy) (d : RawLocalDecl) :
    TypedHasType false pg RawEnv.empty (fun _ => False) [] .safe [d, .cdecl (.sort .zero)]
      (.lam an (.bvar 1) (.bvar 0) biD) (.forallE an (.bvar 1) (.bvar 2) biD) :=
  TypedDefEq.weak envClosed_empty d (id_inner pg)

/-- `(p : Prop) → p` is a proposition. -/
theorem rawFalse_prop (pg : ProjGuardPolicy) :
    TypedHasType false pg RawEnv.empty (fun _ => False) [] .safe [] rawFalse (.sort .zero) :=
  .defeqDF (A := .sort (.imax (.succ .zero) .zero)) (.sortDF rfl rfl (fun _ => rfl))
    (.forallEDF (.sortDF rfl rfl (fun _ => rfl)) (.bvar .zeroC))

/-- Substituting it for `α`. -/
theorem id_inst_cdecl (pg : ProjGuardPolicy) :
    TypedHasType false pg RawEnv.empty (fun _ => False) [] .safe []
      (.lam an rawFalse (.bvar 0) biD) (.forallE an rawFalse rawFalse biD) :=
  TypedDefEq.inst_cdecl envClosed_empty (id_inner pg) (rawFalse_prop pg)

/-- The same identity under `let α : Prop := (p : Prop) → p`. -/
theorem id_inner_let (pg : ProjGuardPolicy) :
    TypedHasType false pg RawEnv.empty (fun _ => False) [] .safe [.ldecl (.sort .zero) rawFalse]
      (.lam an (.bvar 0) (.bvar 0) biD) (.forallE an (.bvar 0) (.bvar 1) biD) :=
  .lamDF (.bvar .zeroL) (.bvar .zeroC)

/-- Substituting the `let` value for its variable. -/
theorem id_inst_ldecl (pg : ProjGuardPolicy) :
    TypedHasType false pg RawEnv.empty (fun _ => False) [] .safe []
      (.lam an rawFalse (.bvar 0) biD) (.forallE an rawFalse rawFalse biD) :=
  TypedDefEq.inst_ldecl envClosed_empty (id_inner_let pg) (rawFalse_prop pg)

/-- The `let` variable unfolds to its value (`bvarZeta`); substituting the value turns the
unfolding into reflexivity. -/
theorem zeta_inst_ldecl (pg : ProjGuardPolicy) :
    TypedDefEq true pg RawEnv.empty (fun _ => False) [] .safe [] rawFalse rawFalse (.sort .zero) :=
  TypedDefEq.inst_ldecl envClosed_empty (.bvarZeta rfl .zero) (TypedDefEq.toExt (rawFalse_prop pg))

/-! ### Negative: `projDF` under `semEqZero` is not stable under level instantiation

`S.{u} : Sort u` is a one-field structure `S.mk.{u} : Prop → S.{u}`, and `c.{u} : S.{u}`. Under
`semEqZero` the guard holds for `S.{u}`, since `Sort u` is not always `Prop`, so `c.{u}.1 : Prop`
is derivable. At `u := 0` the structure is a proposition and its field type `Prop` lives in
`Sort 1`, so the guard fails for the instance. Under `strictNeverZero` (Lean 4.36's
`inferProj`) `c.{u}.1` is rejected already, and the guard is stable. The environment is
closed, so it satisfies every hypothesis of `TypedDefEq.instL` except `ProjGuardStable`. -/

def kS : KName := KName.mkSimple "S"
def kMk : KName := KName.mkSimple "S.mk"
def kC : KName := KName.mkSimple "c"

/-- `S.mk.{u} : Prop → S.{u}`. -/
def mkTy : RawExpr := .forallE an (.sort .zero) (.const kS [.param kU]) biD
def sInfo : RawConstInfo :=
  .inductInfo kS [kU] (.sort (.param kU)) 0 0 0 [kS] [kMk] false false false
def mkInfo : RawConstInfo := .ctorInfo kMk [kU] mkTy kS 0 0 1 false
def cInfo : RawConstInfo := .axiomInfo kC [kU] (.const kS [.param kU]) false
def wEnv : RawEnv := ((RawEnv.empty.extend sInfo).extend mkInfo).extend cInfo

theorem wEnv_lookup_S : wEnv.lookup kS = some sInfo := by
  simp [wEnv, RawEnv.extend, RawEnv.empty, sInfo, mkInfo, cInfo, RawConstInfo.name, kS, kMk, kC,
    KName.mkSimple]

theorem wEnv_lookup_mk : wEnv.lookup kMk = some mkInfo := by
  simp [wEnv, RawEnv.extend, RawEnv.empty, sInfo, mkInfo, cInfo, RawConstInfo.name, kS, kMk, kC,
    KName.mkSimple]

theorem wEnv_lookup_c : wEnv.lookup kC = some cInfo := by
  simp [wEnv, RawEnv.extend, RawEnv.empty, sInfo, mkInfo, cInfo, RawConstInfo.name, kS, kMk, kC,
    KName.mkSimple]

theorem wEnv_closed : EnvClosed wEnv (fun _ => False) :=
  ((envClosed_empty.extend (ci := sInfo) trivial (fun _ h => by cases h)).extend
    (ci := mkInfo) ⟨trivial, trivial⟩ (fun _ h => by cases h)).extend
    (ci := cInfo) trivial (fun _ h => by cases h)

theorem projGuardStable_semEqZero_fails : ¬ ProjGuardStable .semEqZero [kU] [.zero] := by
  intro h
  have h1 : projStructNeverProp .semEqZero (.param kU) := by
    intro hsem
    have := hsem (fun _ => 1)
    simp [Level.eval] at this
  exact h _ h1 (fun _ => rfl)

theorem const_S_sort (Γ : List RawLocalDecl) :
    TypedDefEq true .semEqZero wEnv (fun _ => False) [kU] .safe Γ
      (.const kS [.param kU]) (.const kS [.param kU]) (.sort (.param kU)) :=
  TypedDefEq.constDF wEnv_lookup_S ⟨fun h => (by cases h), fun h => (by cases h)⟩ (by decide)
    (by decide) (by decide) rfl (LevelListSemEq.refl _)

/-- `c.{u}.1 : Prop` under `semEqZero`. -/
theorem proj_poly :
    TypedDefEq true .semEqZero wEnv (fun _ => False) [kU] .safe []
      (.proj kS 0 (.const kC [.param kU])) (.proj kS 0 (.const kC [.param kU])) (.sort .zero) :=
  TypedDefEq.projDF (ls := [.param kU]) (params := []) (indices := []) (structLvl := .param kU)
    (fieldLvl := .succ .zero) (rTys := [mkTy]) (stepDoms := []) (stepBodies := [])
    (stepLvls := []) (stepNms := []) (stepBis := []) (finalLvl := .imax (.succ .zero) (.param kU))
    (finalNm := an) (finalBody := .const kS [.param kU]) (finalBi := biD)
    rfl wEnv_lookup_S wEnv_lookup_mk (by decide) rfl rfl rfl rfl (by decide)
    (by decide) (const_S_sort [])
    (TypedDefEq.constDF wEnv_lookup_c ⟨fun h => (by cases h), fun h => (by cases h)⟩ (by decide)
      (by decide) (by decide) rfl (LevelListSemEq.refl _))
    rfl rfl rfl rfl rfl rfl (by decide) (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0)
    (.forallEDF (.sortDF rfl rfl (fun _ => rfl)) (const_S_sort _))
    (.sortDF rfl rfl (fun _ => rfl))
    (Or.inl fun h => by have := h (fun _ => 1); simp [Level.eval] at this)

/-- At `u := 0`, `projDF`'s guard fails for the instance's levels: the structure's sort is
`Sort 0` and its field's sort `Sort 1`. -/
theorem proj_inst_guard_fails :
    ¬ projFieldAllowed .semEqZero (substLevelRaw [kU] [.zero] (.param kU)) (.succ .zero) := by
  rintro (h | h)
  · exact h (fun _ => rfl)
  · have := h (fun _ => 0); simp [Level.eval] at this

/-- Under `strictNeverZero` the same guard rejects `c.{u}.1` before any instantiation. -/
theorem proj_poly_guard_strict : ¬ projFieldAllowed .strictNeverZero (.param kU) (.succ .zero) := by
  rintro (h | h)
  · cases h
  · have := h (fun _ => 0); simp [Level.eval] at this

/-! ### The dependence test is stable only above the field binder

The three operations act on a step body above its field binder (cutoff `k + 1 ≥ 1`), where
`hasLooseBVar_lift_lt` and `hasLooseBVar_inst1_lt` apply. At the field binder itself the test
does change, so the cutoff condition is needed. -/

/-- A lift at cutoff `0` moves the field variable away: the body `x` depends on the field `x`,
its lift does not. -/
theorem hasLooseBVar_lift_at_field :
    (RawExpr.bvar 0).hasLooseBVar 0 = true ∧ ((RawExpr.bvar 0).lift 1 0).hasLooseBVar 0 = false :=
  ⟨rfl, rfl⟩

/-- Instantiating the field variable itself removes the dependence. -/
theorem hasLooseBVar_inst1_at_field :
    (RawExpr.bvar 0).hasLooseBVar 0 = true ∧
      ((RawExpr.bvar 0).inst1 (.sort .zero) 0).hasLooseBVar 0 = false :=
  ⟨rfl, rfl⟩

end Control

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTypedMetatheory
