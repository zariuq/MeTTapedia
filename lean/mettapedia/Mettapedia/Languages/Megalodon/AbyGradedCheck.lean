import Mettapedia.TypeTheory.GradedCheck
import Mettapedia.Languages.Megalodon.TheoryAdmissionSoundness

/-!
# Bounded `aby` Proof Search as a Graded Check over `MegalodonKernel.module`

This module formalizes the kernel-gated semantics and iterative-deepening monotonicity
lifting of Megalodon's bounded `aby` proof search over `MegalodonKernel.module`:

1. **Kernel-backed theorem authority (`megalodonThmAuthority`, `reachableThmAuthority`)**:
   - Positive evidence for a proposition `P` is a closed proof term `pf : Pf` accepted
     by the compiled lazy kernel (`ThmCheckLazy env kt P pf`).
   - Derivability (`MegDerives env kt P`) comes directly from the kernel's soundness
     theorem (`RuleModuleLazyConv.thmCheckLazy_refines_thmCheck`, and for reachable
     theories with zero undischarged invariant premises via
     `TheoryAdmissionSoundness.reachableThy_invariants`).
   - `Obstruction` is `PEmpty`: bounded incomplete higher-order search never emits
     checked logical refutations.
2. **Unconditional kernel-gated soundness (`AbyProver`, `runAbyRaw_sound`, `reachable_runAbyRaw_sound`)**:
   - `AbyProver` models an arbitrary, **untrusted** single-depth search procedure
     `runDepth : ℕ → ℕ → Tm → DepthStepResult` paired with a `ThmCheckLazy` kernel gate
     `kernelCheck`, with **no** monotonicity assumptions.
   - `runAbyRaw` returns a raw `RawAbyOutcome` carrying a plain untrusted `pf : Pf`
     (not a pre-certified subtype). `runAbyRaw_sound` and `reachable_runAbyRaw_sound`
     prove by induction on the iterative-deepening loop that whenever
     `dp.runAbyRaw b P = .proved pf`, `pf` passed through `kernelCheck` and therefore
     satisfies `ThmCheckLazy`, `ThmCheckIdx`, and `MegDerives`.
3. **Conditional 2D monotonicity lifting (`StepFuelMonotone`, `idLoop_mono`, `abyCheck_mono`, `abyGradedCheck`)**:
   - `StepFuelMonotone runDepth` is an **explicit assumption** stating that a single-depth
     pass is deterministic under increasing step fuel. It is **not** yet proved from the
     578-rule `MegalodonAbySearch.module` in Lean.
   - Assuming `StepFuelMonotone dp.runDepth`, `idLoop_mono` and `abyCheck_mono` prove that
     the iterative-deepening wrapper (modeling `aby.id` in `MegalodonAbySearch.module` and
     `search_body` in `mg_aby.c`) lifts 1D single-depth step monotonicity to 2D
     `(maxSteps, maxDepth)` `Outcome.BudgetRefines` monotonicity and constructs a concrete
     `GradedCheck` along any monotone budget schedule `ℕ → AbyBudget`.
4. **Positive and negative controls + axiom audit**:
   - Demonstrates `reachable_runAbyRaw_sound` on a theory built from empty, proves
     `StepFuelMonotone` for a concrete toy prover, and proves via
     `no_refutation_reading_of_flip` that depth-exhausted and step-exhausted failures
     flipping to `.established` at larger budgets cannot read `.refuted` of any `GradedCheck`.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.AbyGradedCheck

open Mettapedia.TypeTheory.AuthorityTheory
open Mettapedia.TypeTheory.GradedChecking
open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness
open Mettapedia.Languages.Megalodon.TheoryAdmissionSoundness

/-! ## Section 1: Kernel-Backed Theorem Authority & `aby` Outcome Vocabulary -/

/-- **Megalodon theorem authority** backed directly by `ThmCheckLazy` and
`RuleModuleLazyConv.thmCheckLazy_refines_thmCheck`.
An `.established` answer carries a closed `Pf` accepted by the compiled kernel;
`Obstruction` is empty because bounded search never refutes provability. -/
def megalodonThmAuthority (env : TermEnv) (kt : KnownTrie)
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt)
    (hacyc : RankedAcyclic env.tt) : Authority Tm where
  Holds P := MegDerives env kt P
  Evidence P := { pf : Pf // ThmCheckLazy env kt P pf }
  Obstruction _ := PEmpty.{1}
  evidenceSound _ ev := ⟨ev.1, thmCheckLazy_refines_thmCheck henv hkt hacyc ev.2⟩
  obstructionSound _ obs := obs.elim

/-- **Closed reachable-theory theorem authority** discharging `WellTypedEnv`,
`WellFormedKnowns`, and `RankedAcyclic` directly from `ReachableThy` via
`TheoryAdmissionSoundness.reachableThy_invariants`. -/
def reachableThmAuthority {ps : Prims} {rs : Names} (T : IdxThy)
    (hprims : PrimsClosed ps) (hreach : ReachableThy ps rs T) : Authority Tm :=
  let hinv := reachableThy_invariants hprims hreach
  megalodonThmAuthority T.te T.kt hinv.wellTyped hinv.knownsWF hinv.acyclic

/-- Stable budget-independent boundary reasons for `aby`. -/
inductive AbyBoundary where
  | disabled
  deriving DecidableEq, Repr

/-- Resource-exhaustion / incomplete receipts for `aby` (never logical refutations). -/
inductive AbyIncomplete where
  | exhaustedSteps
  | exhaustedDepth
  | error
  deriving DecidableEq, Repr

/-- Deterministic budget for `aby`: step count and iterative-deepening depth only
(never wall-clock time). -/
structure AbyBudget where
  maxSteps : ℕ
  maxDepth : ℕ
  deriving DecidableEq, Repr

/-- Componentwise budget order: both step and depth budgets grow monotonically. -/
def AbyBudget.le (b₁ b₂ : AbyBudget) : Prop :=
  b₁.maxSteps ≤ b₂.maxSteps ∧ b₁.maxDepth ≤ b₂.maxDepth

theorem AbyBudget.le_refl (b : AbyBudget) : b.le b :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem AbyBudget.le_trans {b₁ b₂ b₃ : AbyBudget} (h₁ : b₁.le b₂) (h₂ : b₂.le b₃) : b₁.le b₃ :=
  ⟨Nat.le_trans h₁.1 h₂.1, Nat.le_trans h₁.2 h₂.2⟩

/-- Raw, uncertified outcome returned by the kernel-gated `aby` runner:
`.proved pf` carries a plain `Pf` (not a proof subtype), so soundness must be proved by
tracing execution through the kernel check gate. -/
inductive RawAbyOutcome where
  | proved (pf : Pf)
  | disabled
  | exhaustedSteps
  | exhaustedDepth
  | error
  deriving DecidableEq, Repr

/-! ## Section 2: Untrusted Search + Kernel Gate (Zero Monotonicity Assumptions) -/

/-- Result of one depth-bounded search pass (matching `StepRes` in `MegalodonAbySearch.module`). -/
inductive DepthStepResult where
  | proved (pf : Pf) (remSteps : ℕ)
  | failed (remSteps : ℕ)
  | outOfSteps
  | error
  deriving DecidableEq, Repr

/-- An arbitrary, untrusted single-depth `aby` search procedure paired with a sound
`ThmCheckLazy` kernel gate (modeling `mg_proof.c` checking every candidate proof returned
by `MegalodonAbySearch.module` or `mg_aby.c`). Carries **no** monotonicity assumptions. -/
structure AbyProver (env : TermEnv) (kt : KnownTrie) where
  enabled : Bool
  /-- Sound kernel check gate modeling compiled `MegalodonKernel.module` (`thm.check.lazy`). -/
  kernelCheck : (P : Tm) → (pf : Pf) → Option (PLift (ThmCheckLazy env kt P pf))
  /-- Untrusted single-depth search pass returning a raw `DepthStepResult`. -/
  runDepth : ℕ → ℕ → Tm → DepthStepResult

/-- Raw iterative-deepening loop returning an uncertified `RawAbyOutcome` (plain `Pf` on
`.proved`), gated by `dp.kernelCheck` before accepting any candidate proof. -/
def AbyProver.idLoopRaw {env : TermEnv} {kt : KnownTrie}
    (dp : AbyProver env kt) (P : Tm) :
    (extraDepths curDepth remSteps : ℕ) → RawAbyOutcome
  | 0, curDepth, remSteps =>
    match dp.runDepth remSteps curDepth P with
    | .proved pf _ =>
      match dp.kernelCheck P pf with
      | some _ => .proved pf
      | none => .error
    | .failed _ => .exhaustedDepth
    | .outOfSteps => .exhaustedSteps
    | .error => .error
  | extra + 1, curDepth, remSteps =>
    match dp.runDepth remSteps curDepth P with
    | .proved pf _ =>
      match dp.kernelCheck P pf with
      | some _ => .proved pf
      | none => .error
    | .failed nextRem => dp.idLoopRaw P extra (curDepth + 1) nextRem
    | .outOfSteps => .exhaustedSteps
    | .error => .error

/-- Top-level raw `aby` runner returning an uncertified `RawAbyOutcome`. -/
def AbyProver.runAbyRaw {env : TermEnv} {kt : KnownTrie}
    (dp : AbyProver env kt) (b : AbyBudget) (P : Tm) : RawAbyOutcome :=
  if dp.enabled then
    match b.maxDepth with
    | 0 => .exhaustedDepth
    | d + 1 => dp.idLoopRaw P d 1 b.maxSteps
  else
    .disabled

/-- Authorized iterative-deepening loop producing `AuthorizedOutcome` over
`megalodonThmAuthority`. -/
def AbyProver.idLoop {env : TermEnv} {kt : KnownTrie}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt) (hacyc : RankedAcyclic env.tt)
    (dp : AbyProver env kt) (P : Tm) :
    (extraDepths curDepth remSteps : ℕ) →
    AuthorizedOutcome (megalodonThmAuthority env kt henv hkt hacyc) AbyBoundary AbyIncomplete P
  | 0, curDepth, remSteps =>
    match dp.runDepth remSteps curDepth P with
    | .proved pf _ =>
      match dp.kernelCheck P pf with
      | some h => .established ⟨pf, h.down⟩
      | none => .incomplete .error
    | .failed _ => .incomplete .exhaustedDepth
    | .outOfSteps => .incomplete .exhaustedSteps
    | .error => .incomplete .error
  | extra + 1, curDepth, remSteps =>
    match dp.runDepth remSteps curDepth P with
    | .proved pf _ =>
      match dp.kernelCheck P pf with
      | some h => .established ⟨pf, h.down⟩
      | none => .incomplete .error
    | .failed nextRem => dp.idLoop henv hkt hacyc P extra (curDepth + 1) nextRem
    | .outOfSteps => .incomplete .exhaustedSteps
    | .error => .incomplete .error

/-- Top-level authorized `aby` runner for deterministic budget `b = (maxSteps, maxDepth)`. -/
def AbyProver.runAby {env : TermEnv} {kt : KnownTrie}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt) (hacyc : RankedAcyclic env.tt)
    (dp : AbyProver env kt) (b : AbyBudget) (P : Tm) :
    AuthorizedOutcome (megalodonThmAuthority env kt henv hkt hacyc) AbyBoundary AbyIncomplete P :=
  if dp.enabled then
    match b.maxDepth with
    | 0 => .incomplete .exhaustedDepth
    | d + 1 => dp.idLoop henv hkt hacyc P d 1 b.maxSteps
  else
    .outsideFragment .disabled

/-! ## Section 3: Unconditional Kernel-Gated Soundness & Never-Refutes -/

/-- Every `.proved pf` returned by `idLoopRaw` passed through `dp.kernelCheck P pf` and
therefore satisfies `ThmCheckLazy env kt P pf`, with zero trust in `dp.runDepth` and
zero monotonicity assumptions. -/
theorem idLoopRaw_sound {env : TermEnv} {kt : KnownTrie}
    (dp : AbyProver env kt) {P : Tm} {pf : Pf} :
    ∀ {extra cur rem : ℕ},
      dp.idLoopRaw P extra cur rem = .proved pf →
      ThmCheckLazy env kt P pf
  | 0, cur, rem, h => by
    simp only [AbyProver.idLoopRaw] at h
    cases hr : dp.runDepth rem cur P with
    | proved pf' _ =>
      simp only [hr] at h
      cases hk : dp.kernelCheck P pf' with
      | some hcheck =>
        simp only [hk, RawAbyOutcome.proved.injEq] at h
        subst h
        exact hcheck.down
      | none => simp [hk] at h
    | failed _ | outOfSteps | error => simp [hr] at h
  | extra + 1, cur, rem, h => by
    simp only [AbyProver.idLoopRaw] at h
    cases hr : dp.runDepth rem cur P with
    | proved pf' _ =>
      simp only [hr] at h
      cases hk : dp.kernelCheck P pf' with
      | some hcheck =>
        simp only [hk, RawAbyOutcome.proved.injEq] at h
        subst h
        exact hcheck.down
      | none => simp [hk] at h
    | failed nextRem =>
      simp only [hr] at h
      exact idLoopRaw_sound dp h
    | outOfSteps | error => simp [hr] at h

/-- **Kernel-gated soundness of `runAbyRaw` (open-theory version):**
From `dp.runAbyRaw b P = .proved pf` for an untrusted `pf : Pf`, derives
`ThmCheckLazy`, `ThmCheckIdx`, and `MegDerives` with zero monotonicity assumptions. -/
theorem runAbyRaw_sound {env : TermEnv} {kt : KnownTrie}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt) (hacyc : RankedAcyclic env.tt)
    (dp : AbyProver env kt) {b : AbyBudget} {P : Tm} {pf : Pf}
    (h : dp.runAbyRaw b P = .proved pf) :
    ThmCheckLazy env kt P pf ∧ ThmCheckIdx env kt P pf ∧ MegDerives env kt P := by
  unfold AbyProver.runAbyRaw at h
  cases hEn : dp.enabled with
  | false => simp [hEn] at h
  | true =>
    simp only [hEn, ↓reduceIte] at h
    cases hd : b.maxDepth with
    | zero => rw [hd] at h; cases h
    | succ d =>
      rw [hd] at h
      have hlazy : ThmCheckLazy env kt P pf := idLoopRaw_sound dp h
      have hidx := thmCheckLazy_refines_thmCheck henv hkt hacyc hlazy
      exact ⟨hlazy, hidx, ⟨pf, hidx⟩⟩

/-- **Closed reachable-theory soundness of `runAbyRaw` (`reachable_runAbyRaw_sound`):**
With **zero** undischarged `WellTypedEnv`, `WellFormedKnowns`, or `RankedAcyclic` premises
and **zero** monotonicity assumptions, any plain `pf : Pf` returned by `dp.runAbyRaw b P = .proved pf`
in a reachable theory satisfies `ThmCheckLazy`, `ThmCheckIdx`, and `MegDerives`. -/
theorem reachable_runAbyRaw_sound {ps : Prims} {rs : Names} {T : IdxThy}
    (hprims : PrimsClosed ps) (hreach : ReachableThy ps rs T)
    (dp : AbyProver T.te T.kt) {b : AbyBudget} {P : Tm} {pf : Pf}
    (h : dp.runAbyRaw b P = .proved pf) :
    ThmCheckLazy T.te T.kt P pf ∧ ThmCheckIdx T.te T.kt P pf ∧ MegDerives T.te T.kt P :=
  let hinv := reachableThy_invariants hprims hreach
  runAbyRaw_sound hinv.wellTyped hinv.knownsWF hinv.acyclic dp h

/-- Exact correspondence between raw `.proved pf` and authorized `.established ⟨pf, _⟩`. -/
theorem idLoopRaw_proved_iff_idLoop_established {env : TermEnv} {kt : KnownTrie}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt) (hacyc : RankedAcyclic env.tt)
    (dp : AbyProver env kt) {P : Tm} {pf : Pf} :
    ∀ {extra cur rem : ℕ},
      dp.idLoopRaw P extra cur rem = .proved pf ↔
        ∃ hcheck : ThmCheckLazy env kt P pf,
          dp.idLoop henv hkt hacyc P extra cur rem = .established ⟨pf, hcheck⟩
  | 0, cur, rem => by
    simp only [AbyProver.idLoopRaw, AbyProver.idLoop]
    cases dp.runDepth rem cur P with
    | proved pf' _ =>
      dsimp only
      cases hk : dp.kernelCheck P pf' with
      | some hcheck =>
        constructor
        · intro h; cases h; exact ⟨hcheck.down, rfl⟩
        · rintro ⟨_, h⟩
          have heq : (⟨pf', hcheck.down⟩ : { x : Pf // ThmCheckLazy env kt P x }) = ⟨pf, _⟩ :=
            Outcome.established.inj h
          have : pf' = pf := congrArg Subtype.val heq
          subst this; rfl
      | none =>
        constructor
        · intro h; cases h
        · rintro ⟨_, h⟩; cases h
    | failed _ | outOfSteps | error =>
      constructor
      · intro h; cases h
      · rintro ⟨_, h⟩; cases h
  | extra + 1, cur, rem => by
    simp only [AbyProver.idLoopRaw, AbyProver.idLoop]
    cases dp.runDepth rem cur P with
    | proved pf' _ =>
      dsimp only
      cases hk : dp.kernelCheck P pf' with
      | some hcheck =>
        constructor
        · intro h; cases h; exact ⟨hcheck.down, rfl⟩
        · rintro ⟨_, h⟩
          have heq : (⟨pf', hcheck.down⟩ : { x : Pf // ThmCheckLazy env kt P x }) = ⟨pf, _⟩ :=
            Outcome.established.inj h
          have : pf' = pf := congrArg Subtype.val heq
          subst this; rfl
      | none =>
        constructor
        · intro h; cases h
        · rintro ⟨_, h⟩; cases h
    | failed nextRem =>
      exact idLoopRaw_proved_iff_idLoop_established henv hkt hacyc dp
    | outOfSteps | error =>
      constructor
      · intro h; cases h
      · rintro ⟨_, h⟩; cases h

theorem runAbyRaw_proved_iff_runAby_established {env : TermEnv} {kt : KnownTrie}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt) (hacyc : RankedAcyclic env.tt)
    (dp : AbyProver env kt) {b : AbyBudget} {P : Tm} {pf : Pf} :
    dp.runAbyRaw b P = .proved pf ↔
      ∃ hcheck : ThmCheckLazy env kt P pf,
        dp.runAby henv hkt hacyc b P = .established ⟨pf, hcheck⟩ := by
  unfold AbyProver.runAbyRaw AbyProver.runAby
  cases hEn : dp.enabled with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h; cases h
    · rintro ⟨_, h⟩; cases h
  | true =>
    simp only [↓reduceIte]
    cases b.maxDepth with
    | zero =>
      constructor
      · intro h; cases h
      · rintro ⟨_, h⟩; cases h
    | succ d =>
      exact idLoopRaw_proved_iff_idLoop_established henv hkt hacyc dp

/-- **Never refutes (`abyCheck_never_refutes`):**
Bounded `aby` search NEVER returns `.refuted` for any budget or proposition. -/
theorem abyCheck_never_refutes {env : TermEnv} {kt : KnownTrie}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt) (hacyc : RankedAcyclic env.tt)
    (dp : AbyProver env kt) (b : AbyBudget) (P : Tm) (obs : PEmpty.{1}) :
    dp.runAby henv hkt hacyc b P ≠ .refuted obs :=
  obs.elim

/-! ## Section 4: Explicit Single-Depth Monotonicity Assumption & 2D Lifting -/

/-- **Explicit single-depth step-fuel monotonicity assumption (`StepFuelMonotone`):**
Assumes that once a single-depth pass `runDepth s d P` completes without running out of
step fuel (`proved` or `failed`), increasing step fuel preserves that completed outcome
with at least as much fuel remaining.

**Scope note:** This is an explicit assumption on `runDepth`, **not** yet proved from the
578-rule `MegalodonAbySearch.module` in Lean. The theorems below (`idLoop_mono`,
`abyCheck_mono`, `abyGradedCheck`) prove the conditional lifting result: given
`StepFuelMonotone dp.runDepth`, iterative deepening lifts it to 2D `(maxSteps, maxDepth)`
`Outcome.BudgetRefines` monotonicity. -/
structure StepFuelMonotone (runDepth : ℕ → ℕ → Tm → DepthStepResult) : Prop where
  step_mono_proved : ∀ d {s₁ s₂ : ℕ} {P : Tm} {pf : Pf} {r₁ : ℕ},
    s₁ ≤ s₂ →
    runDepth s₁ d P = .proved pf r₁ →
    ∃ r₂, runDepth s₂ d P = .proved pf r₂ ∧ r₁ ≤ r₂
  step_mono_failed : ∀ d {s₁ s₂ : ℕ} {P : Tm} {r₁ : ℕ},
    s₁ ≤ s₂ →
    runDepth s₁ d P = .failed r₁ →
    ∃ r₂, runDepth s₂ d P = .failed r₂ ∧ r₁ ≤ r₂

/-- Helper: `idLoop` never returns `.outsideFragment`. -/
private theorem idLoop_not_outside {env : TermEnv} {kt : KnownTrie}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt) (hacyc : RankedAcyclic env.tt)
    (dp : AbyProver env kt) (P : Tm) :
    ∀ extra cur rem reason,
      dp.idLoop henv hkt hacyc P extra cur rem ≠ .outsideFragment reason
  | 0, cur, rem, reason => by
    simp only [AbyProver.idLoop]
    cases dp.runDepth rem cur P with
    | proved pf _ =>
      dsimp only
      split <;> simp
    | failed _ => simp
    | outOfSteps => simp
    | error => simp
  | extra + 1, cur, rem, reason => by
    simp only [AbyProver.idLoop]
    cases dp.runDepth rem cur P with
    | proved pf _ =>
      dsimp only
      split <;> simp
    | failed nextRem => exact idLoop_not_outside henv hkt hacyc dp P extra (cur + 1) nextRem reason
    | outOfSteps => simp
    | error => simp

/-- Helper: from any `.incomplete` outcome, `BudgetRefines` holds to any `idLoop` outcome. -/
private theorem budgetRefines_incomplete_idLoop {env : TermEnv} {kt : KnownTrie}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt) (hacyc : RankedAcyclic env.tt)
    (dp : AbyProver env kt) (P : Tm) (inc : AbyIncomplete) (extra cur rem : ℕ) :
    Outcome.BudgetRefines (.incomplete inc) (dp.idLoop henv hkt hacyc P extra cur rem) := by
  cases h : dp.idLoop henv hkt hacyc P extra cur rem with
  | established ev => exact .incompleteEstablished inc ev
  | refuted obs => exact obs.elim
  | outsideFragment r => exact absurd h (idLoop_not_outside henv hkt hacyc dp P extra cur rem r)
  | incomplete r => exact .incomplete inc r

/-- **Iterative-deepening 2D monotonicity lifting (`idLoop_mono`):**
Assuming `StepFuelMonotone dp.runDepth`, increasing `extraDepths` and/or `remSteps`
refines the `idLoop` outcome in `Outcome.BudgetRefines`. -/
theorem idLoop_mono {env : TermEnv} {kt : KnownTrie}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt) (hacyc : RankedAcyclic env.tt)
    (dp : AbyProver env kt) (hmono : StepFuelMonotone dp.runDepth) (P : Tm) :
    ∀ {e₁ e₂ : ℕ} (cur : ℕ) {s₁ s₂ : ℕ},
      e₁ ≤ e₂ → s₁ ≤ s₂ →
      Outcome.BudgetRefines
        (dp.idLoop henv hkt hacyc P e₁ cur s₁)
        (dp.idLoop henv hkt hacyc P e₂ cur s₂)
  | 0, e₂, cur, s₁, s₂, _, hs => by
    cases hr₁ : dp.runDepth s₁ cur P with
    | proved pf r₁ =>
      cases hk₁ : dp.kernelCheck P pf with
      | none =>
        have hL : dp.idLoop henv hkt hacyc P 0 cur s₁ = .incomplete .error := by
          simp [AbyProver.idLoop, hr₁, hk₁]
        rw [hL]
        exact budgetRefines_incomplete_idLoop henv hkt hacyc dp P .error e₂ cur s₂
      | some h₁ =>
        obtain ⟨r₂, hr₂, _⟩ := hmono.step_mono_proved cur hs hr₁
        have hL : dp.idLoop henv hkt hacyc P 0 cur s₁ = .established ⟨pf, h₁.down⟩ := by
          simp [AbyProver.idLoop, hr₁, hk₁]
        have hR : dp.idLoop henv hkt hacyc P e₂ cur s₂ = .established ⟨pf, h₁.down⟩ := by
          cases e₂ <;> simp [AbyProver.idLoop, hr₂, hk₁]
        rw [hL, hR]
        exact .established _ _
    | failed r₁ =>
      have hL : dp.idLoop henv hkt hacyc P 0 cur s₁ = .incomplete .exhaustedDepth := by
        simp [AbyProver.idLoop, hr₁]
      rw [hL]
      exact budgetRefines_incomplete_idLoop henv hkt hacyc dp P .exhaustedDepth e₂ cur s₂
    | outOfSteps =>
      have hL : dp.idLoop henv hkt hacyc P 0 cur s₁ = .incomplete .exhaustedSteps := by
        simp [AbyProver.idLoop, hr₁]
      rw [hL]
      exact budgetRefines_incomplete_idLoop henv hkt hacyc dp P .exhaustedSteps e₂ cur s₂
    | error =>
      have hL : dp.idLoop henv hkt hacyc P 0 cur s₁ = .incomplete .error := by
        simp [AbyProver.idLoop, hr₁]
      rw [hL]
      exact budgetRefines_incomplete_idLoop henv hkt hacyc dp P .error e₂ cur s₂
  | e₁ + 1, 0, _, _, _, he, _ => by omega
  | e₁ + 1, e₂ + 1, cur, s₁, s₂, he, hs => by
    have he' : e₁ ≤ e₂ := Nat.le_of_succ_le_succ he
    cases hr₁ : dp.runDepth s₁ cur P with
    | proved pf r₁ =>
      cases hk₁ : dp.kernelCheck P pf with
      | none =>
        have hL : dp.idLoop henv hkt hacyc P (e₁ + 1) cur s₁ = .incomplete .error := by
          simp [AbyProver.idLoop, hr₁, hk₁]
        rw [hL]
        exact budgetRefines_incomplete_idLoop henv hkt hacyc dp P .error (e₂ + 1) cur s₂
      | some h₁ =>
        obtain ⟨r₂, hr₂, _⟩ := hmono.step_mono_proved cur hs hr₁
        have hL : dp.idLoop henv hkt hacyc P (e₁ + 1) cur s₁ = .established ⟨pf, h₁.down⟩ := by
          simp [AbyProver.idLoop, hr₁, hk₁]
        have hR : dp.idLoop henv hkt hacyc P (e₂ + 1) cur s₂ = .established ⟨pf, h₁.down⟩ := by
          simp [AbyProver.idLoop, hr₂, hk₁]
        rw [hL, hR]
        exact .established _ _
    | failed r₁ =>
      obtain ⟨r₂, hr₂, hrem⟩ := hmono.step_mono_failed cur hs hr₁
      simp only [AbyProver.idLoop, hr₁, hr₂]
      exact idLoop_mono henv hkt hacyc dp hmono P (cur + 1) he' hrem
    | outOfSteps =>
      have hL : dp.idLoop henv hkt hacyc P (e₁ + 1) cur s₁ = .incomplete .exhaustedSteps := by
        simp [AbyProver.idLoop, hr₁]
      rw [hL]
      exact budgetRefines_incomplete_idLoop henv hkt hacyc dp P .exhaustedSteps (e₂ + 1) cur s₂
    | error =>
      have hL : dp.idLoop henv hkt hacyc P (e₁ + 1) cur s₁ = .incomplete .error := by
        simp [AbyProver.idLoop, hr₁]
      rw [hL]
      exact budgetRefines_incomplete_idLoop henv hkt hacyc dp P .error (e₂ + 1) cur s₂

/-- **2D Budget Monotonicity Lifting (`abyCheck_mono`):**
Assuming `StepFuelMonotone dp.runDepth`, increasing `maxSteps` and/or `maxDepth` refines
`runAby` under `Outcome.BudgetRefines`. -/
theorem abyCheck_mono {env : TermEnv} {kt : KnownTrie}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt) (hacyc : RankedAcyclic env.tt)
    (dp : AbyProver env kt) (hmono : StepFuelMonotone dp.runDepth)
    (P : Tm) {b₁ b₂ : AbyBudget} (hle : b₁.le b₂) :
    Outcome.BudgetRefines (dp.runAby henv hkt hacyc b₁ P) (dp.runAby henv hkt hacyc b₂ P) := by
  unfold AbyProver.runAby
  cases hEn : dp.enabled with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact .outsideFragment AbyBoundary.disabled
  | true =>
    simp only [↓reduceIte]
    cases hd₁ : b₁.maxDepth with
    | zero =>
      cases hd₂ : b₂.maxDepth with
      | zero => exact .incomplete AbyIncomplete.exhaustedDepth AbyIncomplete.exhaustedDepth
      | succ d₂ =>
        exact budgetRefines_incomplete_idLoop henv hkt hacyc dp P .exhaustedDepth d₂ 1 b₂.maxSteps
    | succ d₁ =>
      cases hd₂ : b₂.maxDepth with
      | zero =>
        have h2 := hle.2
        rw [hd₁, hd₂] at h2
        omega
      | succ d₂ =>
        have hd : d₁ ≤ d₂ := by
          have h2 := hle.2
          rw [hd₁, hd₂] at h2
          exact Nat.le_of_succ_le_succ h2
        exact idLoop_mono henv hkt hacyc dp hmono P 1 hd hle.1

/-- **Concrete `GradedCheck` instance along any monotone budget schedule `sched : ℕ → AbyBudget`**
(conditional on `StepFuelMonotone dp.runDepth`). -/
def abyGradedCheck {env : TermEnv} {kt : KnownTrie}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt) (hacyc : RankedAcyclic env.tt)
    (dp : AbyProver env kt) (hmono : StepFuelMonotone dp.runDepth)
    (sched : ℕ → AbyBudget)
    (hsched : ∀ {m n : ℕ}, m ≤ n → (sched m).le (sched n)) :
    GradedCheck (megalodonThmAuthority env kt henv hkt hacyc) AbyBoundary AbyIncomplete where
  run n P := dp.runAby henv hkt hacyc (sched n) P
  mono P _ _ hle := abyCheck_mono henv hkt hacyc dp hmono P (hsched hle)

/-- Closed reachable-theory `GradedCheck` instance (zero undischarged invariant premises;
still conditional on `StepFuelMonotone dp.runDepth`). -/
def reachableAbyGradedCheck {ps : Prims} {rs : Names} (T : IdxThy)
    (hprims : PrimsClosed ps) (hreach : ReachableThy ps rs T)
    (dp : AbyProver T.te T.kt) (hmono : StepFuelMonotone dp.runDepth)
    (sched : ℕ → AbyBudget)
    (hsched : ∀ {m n : ℕ}, m ≤ n → (sched m).le (sched n)) :
    GradedCheck (reachableThmAuthority T hprims hreach) AbyBoundary AbyIncomplete :=
  let hinv := reachableThy_invariants hprims hreach
  abyGradedCheck hinv.wellTyped hinv.knownsWF hinv.acyclic dp hmono sched hsched

/-- Schedule that fixes `maxSteps` and grows `maxDepth = n`. -/
def depthSchedule (fixedSteps : ℕ) : ℕ → AbyBudget :=
  fun n => { maxSteps := fixedSteps, maxDepth := n }

theorem depthSchedule_mono (fixedSteps : ℕ) {m n : ℕ} (h : m ≤ n) :
    (depthSchedule fixedSteps m).le (depthSchedule fixedSteps n) :=
  ⟨Nat.le_refl _, h⟩

/-- Schedule that fixes `maxDepth` and grows `maxSteps = n`. -/
def stepSchedule (fixedDepth : ℕ) : ℕ → AbyBudget :=
  fun n => { maxSteps := n, maxDepth := fixedDepth }

theorem stepSchedule_mono (fixedDepth : ℕ) {m n : ℕ} (h : m ≤ n) :
    (stepSchedule fixedDepth m).le (stepSchedule fixedDepth n) :=
  ⟨h, Nat.le_refl _⟩

/-! ## Section 5: Positive and Negative Controls + Axiom Audit -/

namespace Controls

private def propA : Name := .o .nil
private def propB : Name := .i .nil
private def tmA : Tm := .named propA
private def tmB : Tm := .named propB
private def idProp : Tm := .imp tmA tmA
private def idPf : Pf := .proofLam tmA (.hyp .z)
private def peirceProp : Tm := .imp (.imp (.imp tmA tmB) tmA) tmA

/-- Reachable theory built from empty by admitting parameters `propA : prop` and `propB : prop`. -/
private def ctrlT0 : IdxThy := IdxThy.empty .nil .nil
private def ctrlT1 : IdxThy := { ctrlT0 with sp := stPutFn ctrlT0.sp propA (.param .prop) }
private def ctrlT2 : IdxThy := { ctrlT1 with sp := stPutFn ctrlT1.sp propB (.param .prop) }
private def ctrlT3 : IdxThy :=
  { ctrlT2 with
    te := { ctrlT2.te with tt := ttPutFn ctrlT2.te.tt propA (.param .prop) ctrlT2.nseq }
    nseq := .s ctrlT2.nseq }
private def ctrlT : IdxThy :=
  { ctrlT3 with
    te := { ctrlT3.te with tt := ttPutFn ctrlT3.te.tt propB (.param .prop) ctrlT3.nseq }
    nseq := .s ctrlT3.nseq }

private theorem ctrlT_reachable : ReachableThy .nil .nil ctrlT := by
  have h1 : ThyAdmitStep ctrlT0 ctrlT1 := .selectParamNew .prop rfl
  have h2 : ThyAdmitStep ctrlT1 ctrlT2 := .selectParamNew .prop (by decide)
  have h3 : ThyAdmitStep ctrlT2 ctrlT3 := .admitParam ⟨rfl, rfl⟩ .prop (by decide)
  have h4 : ThyAdmitStep ctrlT3 ctrlT := .admitParam ⟨rfl, by decide⟩ .prop (by decide)
  exact .step (.step (.step (.step .empty h1) h2) h3) h4

private theorem idProp_lazy : ThmCheckLazy ctrlT.te ctrlT.kt idProp idPf := by
  have hgetA : ttGetFn ctrlT.te.tt propA = .param .prop := by decide
  have hA : TmInferEnv ctrlT.te .z .nil tmA .prop := .named (ttGet_iff.mpr hgetA.symm) .param
  have hImp : TmIsPropEnv ctrlT.te .z .nil idProp := .imp (.imp hA hA)
  exact ⟨rfl, rfl, hImp, idProp, .proofLam hA (.hyp .z), .mk (tmEq_iff.mpr rfl) .eq⟩

/-- Concrete toy prover: proves `A -> A` once `depth ≥ 2` and `steps ≥ 2`; never proves `peirce`. -/
private def sampleProver (enabled : Bool) : AbyProver ctrlT.te ctrlT.kt where
  enabled := enabled
  kernelCheck P pf :=
    if hP : P = idProp then
      if hpf : pf = idPf then
        some ⟨by subst hP; subst hpf; exact idProp_lazy⟩
      else none
    else none
  runDepth steps depth P :=
    if steps < 2 then .outOfSteps
    else if P = idProp ∧ depth ≥ 2 then .proved idPf (steps - 2)
    else .failed (steps - 2)

private theorem sampleProver_stepMono (enabled : Bool) :
    StepFuelMonotone (sampleProver enabled).runDepth where
  step_mono_proved d {s₁ s₂ P pf r₁} hs h := by
    dsimp only [sampleProver] at h ⊢
    by_cases hlt₁ : s₁ < 2
    · simp [hlt₁] at h
    · have hlt₂ : ¬ s₂ < 2 := by omega
      simp only [hlt₁, ↓reduceIte] at h
      split at h
      · next hcond =>
        cases h
        refine ⟨s₂ - 2, ?_, by omega⟩
        simp [hlt₂, hcond]
      · cases h
  step_mono_failed d {s₁ s₂ P r₁} hs h := by
    dsimp only [sampleProver] at h ⊢
    by_cases hlt₁ : s₁ < 2
    · simp [hlt₁] at h
    · have hlt₂ : ¬ s₂ < 2 := by omega
      simp only [hlt₁, ↓reduceIte] at h
      split at h
      · cases h
      · next hcond =>
        cases h
        refine ⟨s₂ - 2, ?_, by omega⟩
        simp [hlt₂, hcond]

/-- **Positive control 1 (closed reachable-theory soundness):**
At budget `(steps = 10, depth = 2)`, `sampleProver true` returns raw `.proved idPf`, and
`reachable_runAbyRaw_sound` yields `MegDerives ctrlT.te ctrlT.kt idProp` with zero manual
`WellTypedEnv` / `WellFormedKnowns` / `RankedAcyclic` proofs and zero monotonicity assumptions. -/
theorem pos_id_established :
    (sampleProver true).runAbyRaw ⟨10, 2⟩ idProp = .proved idPf ∧
      MegDerives ctrlT.te ctrlT.kt idProp := by
  have hraw : (sampleProver true).runAbyRaw ⟨10, 2⟩ idProp = .proved idPf := by
    simp [AbyProver.runAbyRaw, AbyProver.idLoopRaw, sampleProver]
  exact ⟨hraw, (reachable_runAbyRaw_sound primsClosed_nil ctrlT_reachable (sampleProver true) hraw).2.2⟩

/-- **Positive control 2:** When `enabled = false` (`--prove-aby` off), `runAbyRaw` returns
`.disabled` and `runAby` returns `.outsideFragment .disabled` at every budget. -/
theorem pos_disabled_outside (b : AbyBudget) (P : Tm) :
    (sampleProver false).runAbyRaw b P = .disabled :=
  rfl

/-- **Negative control 1 (depth exhaustion is not refutation):**
`A -> A` returns `.incomplete .exhaustedDepth` at `depth = 1` and `.established` at `depth = 2`;
therefore no `GradedCheck` of `reachableThmAuthority` can read its Boolean false as `.refuted`. -/
theorem neg_depth_exhausted_not_refutation :
    let hinv := reachableThy_invariants primsClosed_nil ctrlT_reachable
    (sampleProver true).runAby hinv.wellTyped hinv.knownsWF hinv.acyclic ⟨10, 1⟩ idProp =
      .incomplete .exhaustedDepth ∧
    ¬ ∃ check : GradedCheck (reachableThmAuthority ctrlT primsClosed_nil ctrlT_reachable)
        AbyBoundary AbyIncomplete,
      ∀ d P,
        ((sampleProver true).runAby hinv.wellTyped hinv.knownsWF hinv.acyclic ⟨10, d⟩ P).executable = false ↔
          ∃ obs, check.run d P = .refuted obs := by
  intro hinv
  have h1 : (sampleProver true).runAby hinv.wellTyped hinv.knownsWF hinv.acyclic ⟨10, 1⟩ idProp =
      .incomplete .exhaustedDepth := by
    simp [AbyProver.runAby, AbyProver.idLoop, sampleProver]
  have h2 : ((sampleProver true).runAby hinv.wellTyped hinv.knownsWF hinv.acyclic ⟨10, 2⟩ idProp).executable =
      true := by
    simp [AbyProver.runAby, AbyProver.idLoop, sampleProver, Outcome.executable]
  have h1b : ((sampleProver true).runAby hinv.wellTyped hinv.knownsWF hinv.acyclic ⟨10, 1⟩ idProp).executable =
      false := by
    rw [h1]; rfl
  exact ⟨h1, no_refutation_reading_of_flip
    (fun d P => ((sampleProver true).runAby hinv.wellTyped hinv.knownsWF hinv.acyclic ⟨10, d⟩ P).executable)
    (judgment := idProp) (small := 1) (large := 2) (by decide) h1b h2⟩

/-- **Negative control 2 (step exhaustion is not refutation):**
`A -> A` returns `.incomplete .exhaustedSteps` at `steps = 1` and `.established` at `steps = 10`. -/
theorem neg_steps_exhausted_not_refutation :
    let hinv := reachableThy_invariants primsClosed_nil ctrlT_reachable
    (sampleProver true).runAby hinv.wellTyped hinv.knownsWF hinv.acyclic ⟨1, 2⟩ idProp =
      .incomplete .exhaustedSteps ∧
    ¬ ∃ check : GradedCheck (reachableThmAuthority ctrlT primsClosed_nil ctrlT_reachable)
        AbyBoundary AbyIncomplete,
      ∀ s P,
        ((sampleProver true).runAby hinv.wellTyped hinv.knownsWF hinv.acyclic ⟨s, 2⟩ P).executable = false ↔
          ∃ obs, check.run s P = .refuted obs := by
  intro hinv
  have h1 : (sampleProver true).runAby hinv.wellTyped hinv.knownsWF hinv.acyclic ⟨1, 2⟩ idProp =
      .incomplete .exhaustedSteps := by
    simp [AbyProver.runAby, AbyProver.idLoop, sampleProver]
  have h2 : ((sampleProver true).runAby hinv.wellTyped hinv.knownsWF hinv.acyclic ⟨10, 2⟩ idProp).executable =
      true := by
    simp [AbyProver.runAby, AbyProver.idLoop, sampleProver, Outcome.executable]
  have h1b : ((sampleProver true).runAby hinv.wellTyped hinv.knownsWF hinv.acyclic ⟨1, 2⟩ idProp).executable =
      false := by
    rw [h1]; rfl
  exact ⟨h1, no_refutation_reading_of_flip
    (fun s P => ((sampleProver true).runAby hinv.wellTyped hinv.knownsWF hinv.acyclic ⟨s, 2⟩ P).executable)
    (judgment := idProp) (small := 1) (large := 10) (by decide) h1b h2⟩

/-- **Negative control 3 (`peirce` unproved is `.incomplete .exhaustedDepth`, never `.refuted`):** -/
theorem neg_peirce_exhausted_depth_not_refuted :
    let hinv := reachableThy_invariants primsClosed_nil ctrlT_reachable
    (sampleProver true).runAby hinv.wellTyped hinv.knownsWF hinv.acyclic ⟨10, 2⟩ peirceProp =
      .incomplete .exhaustedDepth := by
  intro hinv
  have hne : peirceProp ≠ idProp := by decide
  simp [AbyProver.runAby, AbyProver.idLoop, sampleProver, hne]

end Controls

/-! ## Axiom audit -/

#print axioms idLoopRaw_sound
#print axioms runAbyRaw_sound
#print axioms reachable_runAbyRaw_sound
#print axioms abyCheck_never_refutes
#print axioms idLoop_mono
#print axioms abyCheck_mono
#print axioms abyGradedCheck
#print axioms reachableAbyGradedCheck
#print axioms Controls.pos_id_established
#print axioms Controls.neg_depth_exhausted_not_refutation
#print axioms Controls.neg_steps_exhausted_not_refutation
#print axioms Controls.neg_peirce_exhausted_depth_not_refuted

end Mettapedia.Languages.Megalodon.AbyGradedCheck
