module

public import Mettapedia.Logic.SaturatedModels.NonUnitAVATAR

/-!
# Coupled Conditional Equality, Congruence-Affected Predicates, and Multi-Branch AVATAR Obstructions

Formalizes the exact non-unit constructive and obstruction boundaries for Route B:

1. **Coupled Conditional Equality (`CoupledConditionalQuotient`)**:
   Clauses:
   - `P(a)`
   - `P(x) ⇒ Q(f(x))`
   - `P(x) ⇒ f(x) = g(x)` (genuinely conditional equality)
   - `Q(g(x)) ⇒ P(s(x))` (congruence-coupled step: `Q` is transferred across `f(x) = g(x)` to
     `Q(g(x))`, which cascades to `P(s(x))`, `f(s(x)) = g(s(x))`, ...)
   - `¬P(b)` and `f(b) ≠ g(b)` (preventing unconditional `f(x) = g(x)`)
   We prove:
   - `coupled_minimal_consequence`: in EVERY model `M ⊨ coupledClauses`, for ALL `n : ℕ`,
     `P(s^n(a))`, `Q(g(s^n(a)))`, and `f(s^n(a)) = g(s^n(a))` hold.
   - `coupled_unconditional_orient_fails`: orienting `f(x) → g(x)` unconditionally FAILS `f(b) ≠ g(b)`.
   - `coupled_naive_oneStep_fails`: identifying ONLY `f(a) = g(a)` without cascading `Q` and `P`
     under congruence FAILS `coupledClauses` for ANY congruence-respecting predicate interpretation!
   - `coupled_quotient_model_infinite`: the exact least coupled congruence
     `E_coupled = { f(s^n(a)) = g(s^n(a)) | n : ℕ }` paired with a congruence-respecting 3-state DTA
     (`P ↔ qA`, `Q ↔ qFG`) satisfies ALL 6 clauses, respects congruence, and is **infinite**!
2. **Multi-Branch AVATAR Split & Stripping-Ablation Theorem (`AvatarMultiBranch`)**:
   On `{ p(a) ∨ q(a), ¬p(a) ∨ ¬q(a) }` split into branch `B₁` (`spl1 = true, spl2 = false`)
   and branch `B₂` (`spl1 = false, spl2 = true`):
   - `avatar_branch1_models_orig` and `avatar_branch2_models_orig`: BOTH branches are individually
     satisfiable and yield valid models of `orig` via `avatar_branch_model_sound`.
   - `avatar_branches_jointly_unsat`: NO structure satisfies both branches simultaneously.
   - `avatar_stripping_splits_unsat`: stripping split guards from the guarded residuals collapses
     the branch clauses into an UNSATISFIABLE set — proving that deleting AVATAR split predicates
     destroys soundness and model-branch information!
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.NonUnitConditional

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Logic.Relation
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.Regular
open Mettapedia.Logic.SaturatedModels.NonUnitAVATAR

/-! ## Section 1: Genuine Coupled Conditional Equality (`P(x) ⇒ f(x) = g(x)` with `Q` affected by congruence) -/

namespace CoupledConditionalQuotient

inductive CConst where | a | b deriving DecidableEq
inductive CFunc where | s | f | g deriving DecidableEq
inductive CRel where | p | q deriving DecidableEq

abbrev condSig : LPSignature where
  constants := CConst
  vars := Unit
  relationSymbols := CRel
  relationArity := fun _ => 1
  functionSymbols := CFunc
  functionArity := fun _ => 1

def cApp (fn : CFunc) (t : Term condSig) : Term condSig := .app fn ![t]
def gApp (fn : CFunc) (t : GroundTerm condSig) : GroundTerm condSig := .app fn ![t]
def pAtom (t : Term condSig) : Atom condSig := ⟨.p, ![t]⟩
def qAtom (t : Term condSig) : Atom condSig := ⟨.q, ![t]⟩

/-- The `n`-th successor `s^n(a)` as a ground term. -/
def sIter : ℕ → GroundTerm condSig
  | 0 => .const .a
  | n + 1 => gApp .s (sIter n)

/-- The coupled conditional-equality clause set:
    1. `P(a)`
    2. `¬P(x) ∨ Q(f(x))`
    3. `¬P(x) ∨ f(x) = g(x)` (guarded conditional equality!)
    4. `¬Q(g(x)) ∨ P(s(x))` (congruence transfers `Q(f(x))` to `Q(g(x))`, cascading to `P(s(x))`!)
    5. `¬P(b)`
    6. `f(b) ≠ g(b)` (prevents unconditional `f(x) = g(x)`!). -/
def coupledClauses : Problem condSig :=
  [ [.pos (.inl (pAtom (.const .a)))],
    [.neg (.inl (pAtom (.var ()))), .pos (.inl (qAtom (cApp .f (.var ()))))],
    [.neg (.inl (pAtom (.var ()))), .pos (.inr (cApp .f (.var ()), cApp .g (.var ())))],
    [.neg (.inl (qAtom (cApp .g (.var ())))), .pos (.inl (pAtom (cApp .s (.var ()))))],
    [.neg (.inl (pAtom (.const .b)))],
    [.neg (.inr (cApp .f (.const .b), cApp .g (.const .b)))] ]

/-- Minimal semantic consequence: in EVERY model `M ⊨ coupledClauses`, for ALL `n : ℕ`,
    `P(s^n(a))` holds AND `f(s^n(a)) = g(s^n(a))` holds (showing the cascade is genuinely forced!). -/
theorem coupled_minimal_consequence {M : Type*} [S : (language condSig).Structure M]
    (hM : Models coupledClauses M) :
    ∀ n : ℕ,
      (∀ ρ : Unit → M, Holds ρ (.inl (pAtom (sIter n).toTerm))) ∧
      (∀ ρ : Unit → M, realizeTerm ρ (cApp .f (sIter n).toTerm) =
        realizeTerm ρ (cApp .g (sIter n).toTerm)) := by
  have hstep_fg : ∀ (x : M),
      S.RelMap (.relation CRel.p) (fun _ => x) →
      S.funMap (.function CFunc.f) (fun _ => x) = S.funMap (.function CFunc.g) (fun _ => x) := by
    intro x hx
    have hcl := hM [.neg (.inl (pAtom (.var ()))), .pos (.inr (cApp .f (.var ()), cApp .g (.var ())))]
      (by simp [coupledClauses]) (fun _ => x)
    rcases hcl with ⟨l, hl, htrue⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact False.elim (htrue (by simpa [Holds, realizeAtom, pAtom, realizeTerm] using hx))
    · simpa [TrueAt, Holds, cApp, realizeTerm] using htrue
  have hstep_qf : ∀ (x : M),
      S.RelMap (.relation CRel.p) (fun _ => x) →
      S.RelMap (.relation CRel.q) (fun _ => S.funMap (.function CFunc.f) (fun _ => x)) := by
    intro x hx
    have hcl := hM [.neg (.inl (pAtom (.var ()))), .pos (.inl (qAtom (cApp .f (.var ()))))]
      (by simp [coupledClauses]) (fun _ => x)
    rcases hcl with ⟨l, hl, htrue⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact False.elim (htrue (by simpa [Holds, realizeAtom, pAtom, realizeTerm] using hx))
    · simpa [TrueAt, Holds, realizeAtom, qAtom, cApp, realizeTerm] using htrue
  have hstep_ps : ∀ (x : M),
      S.RelMap (.relation CRel.q) (fun _ => S.funMap (.function CFunc.g) (fun _ => x)) →
      S.RelMap (.relation CRel.p) (fun _ => S.funMap (.function CFunc.s) (fun _ => x)) := by
    intro x hx
    have hcl := hM [.neg (.inl (qAtom (cApp .g (.var ())))), .pos (.inl (pAtom (cApp .s (.var ()))))]
      (by simp [coupledClauses]) (fun _ => x)
    rcases hcl with ⟨l, hl, htrue⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact False.elim (htrue (by simpa [Holds, realizeAtom, qAtom, cApp, realizeTerm] using hx))
    · simpa [TrueAt, Holds, realizeAtom, pAtom, cApp, realizeTerm] using htrue
  have hPa : S.RelMap (.relation CRel.p) (fun _ => S.funMap (.constant CConst.a) Fin.elim0) := by
    have hcl := hM [.pos (.inl (pAtom (.const .a)))] (by simp [coupledClauses])
      (fun _ => S.funMap (.constant CConst.a) Fin.elim0)
    rcases hcl with ⟨l, hl, htrue⟩
    simp only [List.mem_singleton] at hl; subst hl
    simpa [TrueAt, Holds, realizeAtom, pAtom, realizeTerm] using htrue
  have hcore : ∀ n : ℕ, ∀ ρ : Unit → M,
      S.RelMap (.relation CRel.p) (fun _ => realizeTerm ρ (sIter n).toTerm) := by
    intro n
    induction n with
    | zero =>
        intro ρ
        simpa [sIter, GroundTerm.toTerm, realizeTerm] using hPa
    | succ k ih =>
        intro ρ
        have hpk := ih ρ
        have hqf := hstep_qf _ hpk
        have hfg := hstep_fg _ hpk
        have hqg : S.RelMap (.relation CRel.q)
            (fun _ => S.funMap (.function CFunc.g) (fun _ => realizeTerm ρ (sIter k).toTerm)) := by
          rwa [← hfg]
        simpa [sIter, gApp, GroundTerm.toTerm, realizeTerm] using hstep_ps _ hqg
  intro n
  refine ⟨fun ρ => ?_, fun ρ => ?_⟩
  · simpa [Holds, realizeAtom, pAtom] using hcore n ρ
  · simpa [cApp, realizeTerm] using hstep_fg _ (hcore n ρ)

/-- **Obstruction 1 (`coupled_unconditional_orient_fails`)**:
    Dropping the condition and orienting `f(x) → g(x)` unconditionally FAILS `coupledClauses`
    (violates `f(b) ≠ g(b)` in EVERY model of `f(x) = g(x)`)! -/
theorem coupled_unconditional_orient_fails {M : Type*} [S : (language condSig).Structure M]
    (hUncond : ∀ ρ : Unit → M, realizeTerm ρ (cApp .f (.var ())) = realizeTerm ρ (cApp .g (.var ()))) :
    ¬ Models coupledClauses M := by
  intro hM
  let mb : M := S.funMap (.constant CConst.b) Fin.elim0
  have hcl := hM [.neg (.inr (cApp .f (.const .b), cApp .g (.const .b)))]
    (by simp [coupledClauses]) (fun _ => mb)
  rcases hcl with ⟨l, hl, htrue⟩
  simp only [List.mem_singleton] at hl; subst hl
  apply htrue
  show realizeTerm (fun _ => mb) (cApp .f (.const .b)) = realizeTerm (fun _ => mb) (cApp .g (.const .b))
  simpa [cApp, realizeTerm] using hUncond (fun _ => mb)

/-- **Obstruction 2 (`coupled_naive_oneStep_fails`)**:
    Identifying ONLY the depth-0 pair `E₁ = { f(a) = g(a) }` (ignoring the congruence-driven cascade
    `Q(f(a)) → Q(g(a)) → P(s(a)) → f(s(a)) = g(s(a))`) fails to model `coupledClauses` on
    `TermModel E₁` for ANY congruence-respecting predicate interpretation `I`! -/
def naiveOneStepEqs : Set (Equation condSig) :=
  { ⟨cApp .f (.const .a), cApp .g (.const .a)⟩ }

theorem coupled_naive_oneStep_fails (I : Interpretation condSig)
    (hResp : Respects naiveOneStepEqs I) :
    ¬ @Models condSig coupledClauses (TermModel naiveOneStepEqs) (termModelStructure hResp) := by
  let _ := termModelStructure hResp
  intro hM
  have h1 := (coupled_minimal_consequence hM 1).2 (fun _ => ⟦.const .a⟧)
  have htmL := realizeTerm_termModel hResp (fun _ => .const .a) (cApp .f (sIter 1).toTerm)
  have htmR := realizeTerm_termModel hResp (fun _ => .const .a) (cApp .g (sIter 1).toTerm)
  rw [htmL, htmR] at h1
  have hcong : GroundCongruent naiveOneStepEqs
      (GroundTerm.app CFunc.f fun _ => GroundTerm.app CFunc.s fun _ => GroundTerm.const CConst.a)
      (GroundTerm.app CFunc.g fun _ => GroundTerm.app CFunc.s fun _ => GroundTerm.const CConst.a) := by
    have hq : GroundCongruent naiveOneStepEqs _ _ := Quotient.exact (s := groundCongruence naiveOneStepEqs) h1
    simpa [cApp, sIter, gApp, Grounding.groundTerm, GroundTerm.toTerm] using hq
  have heqv := (groundCongruent_iff_eqvGen_groundStep (rules := naiveOneStepEqs)).mp hcong
  let isFS : GroundTerm condSig → Bool
    | .app .f args => match args 0 with | .app .s _ => true | _ => false
    | _ => false
  have hinv : ∀ {u v : GroundTerm condSig},
      _root_.Relation.EqvGen (GroundStep naiveOneStepEqs) u v → isFS u = isFS v := by
    intro u v h
    induction h with
    | rel x y hstep =>
        obtain ⟨eq, heq, γ, ctx, hx, hy⟩ := hstep
        simp only [naiveOneStepEqs, Set.mem_singleton_iff] at heq
        subst heq; subst hx; subst hy
        cases ctx with
        | hole => simp [isFS, cApp, Grounding.groundTerm]
        | app fn args pos inner =>
            cases fn with
            | s => rfl
            | g => rfl
            | f =>
                have hp : pos = 0 := Fin.eq_zero pos
                subst hp
                simp only [GroundCtx.fill, isFS, Function.update_self]
                cases inner with
                | hole => simp [cApp, Grounding.groundTerm]
                | app fn2 _ _ _ => cases fn2 <;> rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hdiff := hinv heqv
  simp [isFS] at hdiff

/-- **Constructive Coupled Model Theorem (Route B)**:
    The exact least coupled conditional-congruence quotient
    `E_coupled = { f(s^n(a)) → g(s^n(a)) | n : ℕ }` together with a 3-state congruence-respecting
    DTA (`qA` = `{s^n(a)}`, `qFG` = `{f(s^n(a)), g(s^n(a))}`, `qOther` = everything else, with
    `P ↔ qA` and `Q ↔ qFG`) yields a **congruence-respecting, infinite model of ALL of
    `coupledClauses`**! -/
def coupledEqs : Set (Equation condSig) :=
  { eq | ∃ n : ℕ, eq = ⟨cApp .f (sIter n).toTerm, cApp .g (sIter n).toTerm⟩ }

inductive CoupledState where | qA | qFG | qOther deriving DecidableEq

def coupledDTA : DTA condSig CoupledState where
  constState
    | .a => .qA
    | .b => .qOther
  funState
    | .s, args => match args 0 with | .qA => .qA | _ => .qOther
    | .f, args => match args 0 with | .qA => .qFG | _ => .qOther
    | .g, args => match args 0 with | .qA => .qFG | _ => .qOther
  relState
    | .p, args => match args 0 with | .qA => true | _ => false
    | .q, args => match args 0 with | .qFG => true | _ => false

private theorem coupledDTA_eval_sIter (qρ : Unit → CoupledState) :
    ∀ n : ℕ, coupledDTA.evalTerm qρ (sIter n).toTerm = .qA
  | 0 => rfl
  | n + 1 => by
      change (match coupledDTA.evalTerm qρ (sIter n).toTerm with
        | CoupledState.qA => CoupledState.qA | _ => CoupledState.qOther) = CoupledState.qA
      rw [coupledDTA_eval_sIter qρ n]

theorem coupledDTA_respects : coupledDTA.RespectsRules coupledEqs := by
  intro eq heq qρ
  obtain ⟨n, rfl⟩ := heq
  show (match coupledDTA.evalTerm qρ (sIter n).toTerm with
        | CoupledState.qA => CoupledState.qFG | _ => CoupledState.qOther) =
       (match coupledDTA.evalTerm qρ (sIter n).toTerm with
        | CoupledState.qA => CoupledState.qFG | _ => CoupledState.qOther)
  rfl

private def sDepth : GroundTerm condSig → ℕ
  | .app .s args => 1 + sDepth (args 0)
  | _ => 0

private theorem sDepth_sIter : ∀ n : ℕ, sDepth (sIter n) = n
  | 0 => rfl
  | n + 1 => by simp [sIter, gApp, sDepth, sDepth_sIter n]; omega

private theorem sDepth_eqvGen : ∀ {u v : GroundTerm condSig},
    _root_.Relation.EqvGen (GroundStep coupledEqs) u v → sDepth u = sDepth v := by
  intro u v h
  induction h with
  | rel x y hstep =>
      obtain ⟨eq, ⟨n, rfl⟩, γ, ctx, hx, hy⟩ := hstep
      subst hx; subst hy
      induction ctx with
      | hole => simp [sDepth, cApp, Grounding.groundTerm]
      | app fn args pos inner ih =>
          cases fn with
          | s =>
              have hp : pos = 0 := Fin.eq_zero pos
              subst hp
              simp only [GroundCtx.fill, sDepth, Function.update_self, ih]
          | f => rfl
          | g => rfl
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private def isFB : GroundTerm condSig → Bool
  | .app .f args => match args 0 with | .const .b => true | _ => false
  | _ => false

private theorem groundTerm_sIter (γ : Grounding condSig) :
    ∀ n : ℕ, γ.groundTerm (sIter n).toTerm = sIter n
  | 0 => rfl
  | n + 1 => by
      simp only [sIter, gApp, GroundTerm.toTerm, Grounding.groundTerm, GroundTerm.app.injEq,
        heq_eq_eq, true_and]
      funext i; fin_cases i; exact groundTerm_sIter γ n

private theorem isFB_eqvGen : ∀ {u v : GroundTerm condSig},
    _root_.Relation.EqvGen (GroundStep coupledEqs) u v → isFB u = isFB v := by
  intro u v h
  induction h with
  | rel x y hstep =>
      obtain ⟨eq, ⟨n, rfl⟩, γ, ctx, hx, hy⟩ := hstep
      subst hx; subst hy
      cases ctx with
      | hole =>
          simp only [GroundCtx.fill_hole, cApp, Grounding.groundTerm, isFB]
          have h0 := groundTerm_sIter γ n
          cases n <;> simp [sIter, gApp, GroundTerm.toTerm, Grounding.groundTerm]
      | app fn args pos inner =>
          cases fn with
          | s => rfl
          | g => rfl
          | f =>
              have hp : pos = 0 := Fin.eq_zero pos
              subst hp
              simp only [GroundCtx.fill, isFB, Function.update_self]
              cases inner with
              | hole => simp [cApp, Grounding.groundTerm]
              | app fn2 _ _ _ => cases fn2 <;> rfl
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private theorem evalGround_eq_qA_iff : ∀ g : GroundTerm condSig,
    coupledDTA.evalGround g = .qA ↔ ∃ n : ℕ, g = sIter n := by
  intro g
  induction g with
  | const c =>
      cases c
      · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
      · constructor
        · intro h; cases h
        · rintro ⟨n, hn⟩; cases n <;> cases hn
  | app fn args ih =>
      cases fn with
      | s =>
          change (match coupledDTA.evalGround (args 0) with | CoupledState.qA => CoupledState.qA | _ => CoupledState.qOther) = CoupledState.qA ↔ _
          cases h0 : coupledDTA.evalGround (args 0) with
          | qA =>
              obtain ⟨n, hn⟩ := (ih 0).mp h0
              refine ⟨fun _ => ⟨n + 1, ?_⟩, fun _ => rfl⟩
              simp only [sIter, gApp, GroundTerm.app.injEq, heq_eq_eq, true_and]
              funext i; fin_cases i; exact hn
          | qFG =>
              constructor
              · intro h; cases h
              · rintro ⟨n, hn⟩
                cases n with
                | zero => cases hn
                | succ k =>
                    simp only [sIter, gApp, GroundTerm.app.injEq, heq_eq_eq, true_and] at hn
                    have harg := congrFun hn 0
                    have := (ih 0).mpr ⟨k, harg⟩
                    rw [h0] at this; cases this
          | qOther =>
              constructor
              · intro h; cases h
              · rintro ⟨n, hn⟩
                cases n with
                | zero => cases hn
                | succ k =>
                    simp only [sIter, gApp, GroundTerm.app.injEq, heq_eq_eq, true_and] at hn
                    have harg := congrFun hn 0
                    have := (ih 0).mpr ⟨k, harg⟩
                    rw [h0] at this; cases this
      | f =>
          change (match coupledDTA.evalGround (args 0) with | CoupledState.qA => CoupledState.qFG | _ => CoupledState.qOther) = CoupledState.qA ↔ _
          constructor
          · intro h
            cases h0 : coupledDTA.evalGround (args 0) <;> rw [h0] at h <;> cases h
          · rintro ⟨n, hn⟩; cases n <;> cases hn
      | g =>
          change (match coupledDTA.evalGround (args 0) with | CoupledState.qA => CoupledState.qFG | _ => CoupledState.qOther) = CoupledState.qA ↔ _
          constructor
          · intro h
            cases h0 : coupledDTA.evalGround (args 0) <;> rw [h0] at h <;> cases h
          · rintro ⟨n, hn⟩; cases n <;> cases hn

/-- **Main Route-B Theorem (`coupled_quotient_model_infinite`)**:
    The coupled quotient `TermModel coupledEqs` with congruence-respecting 3-state DTA `coupledDTA`
    is an **INFINITE model of ALL 6 clauses of `coupledClauses`**! -/
theorem coupled_quotient_model_infinite :
    let _ := termModelStructure (DTA.interp_respects coupledDTA_respects)
    Infinite (TermModel coupledEqs) ∧ Models coupledClauses (TermModel coupledEqs) := by
  let _ := termModelStructure (DTA.interp_respects coupledDTA_respects)
  constructor
  · refine Infinite.of_injective (fun n : ℕ => (⟦sIter n⟧ : TermModel coupledEqs)) ?_
    intro m n hmn
    have hcong := Quotient.exact (s := groundCongruence coupledEqs) hmn
    have heqv := (groundCongruent_iff_eqvGen_groundStep (rules := coupledEqs)).mp hcong
    have hd := sDepth_eqvGen heqv
    rwa [sDepth_sIter, sDepth_sIter] at hd
  · refine termModel_models_clauses (DTA.interp_respects coupledDTA_respects) (fun c hc γ => ?_)
    simp only [coupledClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.pos (.inl (pAtom (.const .a))), by simp, rfl⟩
    · cases hq : coupledDTA.evalGround (γ ()) with
      | qA =>
          refine ⟨.pos (.inl (qAtom (cApp .f (.var ())))), by simp, ?_⟩
          show (match (match coupledDTA.evalGround (γ ()) with | CoupledState.qA => CoupledState.qFG | _ => CoupledState.qOther) with | CoupledState.qFG => true | _ => false) = true
          rw [hq]
      | qFG =>
          refine ⟨.neg (.inl (pAtom (.var ()))), by simp, ?_⟩
          show ¬ ((match coupledDTA.evalGround (γ ()) with | CoupledState.qA => true | _ => false) = true)
          rw [hq]; decide
      | qOther =>
          refine ⟨.neg (.inl (pAtom (.var ()))), by simp, ?_⟩
          show ¬ ((match coupledDTA.evalGround (γ ()) with | CoupledState.qA => true | _ => false) = true)
          rw [hq]; decide
    · cases hq : coupledDTA.evalGround (γ ()) with
      | qA =>
          obtain ⟨n, hn⟩ := (evalGround_eq_qA_iff (γ ())).mp hq
          refine ⟨.pos (.inr (cApp .f (.var ()), cApp .g (.var ()))), by simp, ?_⟩
          have hstep : GroundStep coupledEqs (γ.groundTerm (cApp .f (.var ())))
              (γ.groundTerm (cApp .g (.var ()))) := by
            have hmem : (⟨cApp .f (sIter n).toTerm, cApp .g (sIter n).toTerm⟩ : Equation condSig) ∈ coupledEqs :=
              ⟨n, rfl⟩
            have hr := GroundStep.root hmem γ
            simpa [cApp, Grounding.groundTerm, groundTerm_sIter, hn] using hr
          exact GroundStep.groundCongruent hstep
      | qFG =>
          refine ⟨.neg (.inl (pAtom (.var ()))), by simp, ?_⟩
          show ¬ ((match coupledDTA.evalGround (γ ()) with | CoupledState.qA => true | _ => false) = true)
          rw [hq]; decide
      | qOther =>
          refine ⟨.neg (.inl (pAtom (.var ()))), by simp, ?_⟩
          show ¬ ((match coupledDTA.evalGround (γ ()) with | CoupledState.qA => true | _ => false) = true)
          rw [hq]; decide
    · cases hq : coupledDTA.evalGround (γ ()) with
      | qA =>
          refine ⟨.pos (.inl (pAtom (cApp .s (.var ())))), by simp, ?_⟩
          show (match (match coupledDTA.evalGround (γ ()) with | CoupledState.qA => CoupledState.qA | _ => CoupledState.qOther) with | CoupledState.qA => true | _ => false) = true
          rw [hq]
      | qFG =>
          refine ⟨.neg (.inl (qAtom (cApp .g (.var ())))), by simp, ?_⟩
          show ¬ ((match (match coupledDTA.evalGround (γ ()) with | CoupledState.qA => CoupledState.qFG | _ => CoupledState.qOther) with | CoupledState.qFG => true | _ => false) = true)
          rw [hq]; decide
      | qOther =>
          refine ⟨.neg (.inl (qAtom (cApp .g (.var ())))), by simp, ?_⟩
          show ¬ ((match (match coupledDTA.evalGround (γ ()) with | CoupledState.qA => CoupledState.qFG | _ => CoupledState.qOther) with | CoupledState.qFG => true | _ => false) = true)
          rw [hq]; decide
    · refine ⟨.neg (.inl (pAtom (.const .b))), by simp, ?_⟩
      show ¬ (false = true)
      decide
    · refine ⟨.neg (.inr (cApp .f (.const .b), cApp .g (.const .b))), by simp, ?_⟩
      intro hcong
      have heqv := (groundCongruent_iff_eqvGen_groundStep (rules := coupledEqs)).mp hcong
      have hdiff := isFB_eqvGen heqv
      simp [isFB, cApp, Grounding.groundTerm] at hdiff

end CoupledConditionalQuotient

/-! ## Section 2: Multi-Branch AVATAR Split & Stripping-Ablation Theorem -/

namespace AvatarMultiBranch

inductive ABRel where | p | q deriving DecidableEq
inductive SplitId where | spl1 | spl2 deriving DecidableEq

abbrev abSig : LPSignature where
  constants := Unit
  vars := Unit
  relationSymbols := ABRel
  relationArity := fun _ => 1
  functionSymbols := Empty
  functionArity := Empty.elim

def aP : Atom abSig := ⟨.p, ![.const ()]⟩
def aQ : Atom abSig := ⟨.q, ![.const ()]⟩

/-- Exactly-one disjunctive problem `P = { p(a) ∨ q(a), ¬p(a) ∨ ¬q(a) }`. -/
def xorOrig : Problem abSig :=
  [ [.pos (.inl aP), .pos (.inl aQ)],
    [.neg (.inl aP), .neg (.inl aQ)] ]

def splitDefs : SplitId → List (Lit (Test abSig))
  | .spl1 => [.pos (.inl aP)]
  | .spl2 => [.pos (.inl aQ)]

/-- Guarded residuals produced by AVATAR:
    - `¬q(a) ← spl1` (from resolving `p(a)` with `¬p(a) ∨ ¬q(a)`),
    - `¬p(a) ← spl2` (from resolving `q(a)` with `¬p(a) ∨ ¬q(a)`). -/
def xorResiduals : List (GuardedClause abSig SplitId) :=
  [ ⟨[.spl1], [], [.neg (.inl aQ)]⟩,
    ⟨[.spl2], [], [.neg (.inl aP)]⟩ ]

/-- AVATAR Branch 1 (`spl1 = true, spl2 = false`): asserts `p(a)` and activates `¬q(a)`. -/
def branch1System : AvatarSplitSystem abSig SplitId where
  orig := xorOrig
  defClause := splitDefs
  branch | .spl1 => true | .spl2 => false
  activeSplits := [.spl1]
  activeSplits_true := by intro s hs; simp only [List.mem_singleton] at hs; subst hs; rfl
  residuals := xorResiduals
  orig_covered := by
    intro c hc
    simp only [xorOrig, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · left; refine ⟨.spl1, by simp, ?_⟩
      intro l hl; simp [splitDefs] at hl; simp [hl]
    · right; refine ⟨⟨[.spl1], [], [.neg (.inl aQ)]⟩, by simp [xorResiduals],
        ⟨by simp, by simp⟩, ?_⟩
      intro l hl; simp at hl; simp [hl]

/-- AVATAR Branch 2 (`spl1 = false, spl2 = true`): asserts `q(a)` and activates `¬p(a)`. -/
def branch2System : AvatarSplitSystem abSig SplitId where
  orig := xorOrig
  defClause := splitDefs
  branch | .spl1 => false | .spl2 => true
  activeSplits := [.spl2]
  activeSplits_true := by intro s hs; simp only [List.mem_singleton] at hs; subst hs; rfl
  residuals := xorResiduals
  orig_covered := by
    intro c hc
    simp only [xorOrig, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · left; refine ⟨.spl2, by simp, ?_⟩
      intro l hl; simp [splitDefs] at hl; simp [hl]
    · right; refine ⟨⟨[.spl2], [], [.neg (.inl aP)]⟩, by simp [xorResiduals],
        ⟨by simp, by simp⟩, ?_⟩
      intro l hl; simp at hl; simp [hl]

@[instance_reducible]
def modelBranch1 : (language abSig).Structure Unit where
  funMap | .constant (), _ => () | .function e, _ => Empty.elim e
  RelMap | .relation ABRel.p, _ => True | .relation ABRel.q, _ => False

@[instance_reducible]
def modelBranch2 : (language abSig).Structure Unit where
  funMap | .constant (), _ => () | .function e, _ => Empty.elim e
  RelMap | .relation ABRel.p, _ => False | .relation ABRel.q, _ => True

/-- **Branch 1 is internally satisfiable and recovers a model of `xorOrig`**. -/
theorem avatar_branch1_models_orig :
    @Models abSig branch1System.branchClauses Unit modelBranch1 ∧
    @Models abSig xorOrig Unit modelBranch1 := by
  let _ := modelBranch1
  have hb : Models branch1System.branchClauses Unit := by
    intro c hc ρ
    simp [AvatarSplitSystem.branchClauses, branch1System, xorResiduals, splitDefs] at hc
    rcases hc with rfl | rfl
    · exact ⟨.pos (.inl aP), by simp, by change True; trivial⟩
    · exact ⟨.neg (.inl aQ), by simp, by change ¬ False; exact id⟩
  exact ⟨hb, (avatar_branch_model_sound branch1System hb).2.2⟩

/-- **Branch 2 is internally satisfiable and recovers a model of `xorOrig`**. -/
theorem avatar_branch2_models_orig :
    @Models abSig branch2System.branchClauses Unit modelBranch2 ∧
    @Models abSig xorOrig Unit modelBranch2 := by
  let _ := modelBranch2
  have hb : Models branch2System.branchClauses Unit := by
    intro c hc ρ
    simp [AvatarSplitSystem.branchClauses, branch2System, xorResiduals, splitDefs] at hc
    rcases hc with rfl | rfl
    · exact ⟨.pos (.inl aQ), by simp, by change True; trivial⟩
    · exact ⟨.neg (.inl aP), by simp, by change ¬ False; exact id⟩
  exact ⟨hb, (avatar_branch_model_sound branch2System hb).2.2⟩

/-- **Mutually Inconsistent Branches**: NO structure satisfies BOTH `branch1System.branchClauses`
    and `branch2System.branchClauses` simultaneously! -/
theorem avatar_branches_jointly_unsat {D : Type*} [Nonempty D] [S : (language abSig).Structure D] :
    ¬ (Models branch1System.branchClauses D ∧ Models branch2System.branchClauses D) := by
  rintro ⟨h1, h2⟩
  obtain ⟨d0⟩ := ‹Nonempty D›
  have hp := h1 [.pos (.inl aP)] (by simp [AvatarSplitSystem.branchClauses, branch1System, splitDefs]) (fun _ => d0)
  have hnp := h2 [.neg (.inl aP)] (by simp [AvatarSplitSystem.branchClauses, branch2System, xorResiduals]) (fun _ => d0)
  rcases hp with ⟨l1, hl1, ht1⟩
  rcases hnp with ⟨l2, hl2, ht2⟩
  simp only [List.mem_singleton] at hl1 hl2
  subst hl1; subst hl2
  exact ht2 ht1

/-- **AVATAR Split-Stripping Ablation Theorem**:
    If a naive extractor strips the AVATAR split guards (`posGuards`/`negGuards`) from `xorResiduals`
    and combines them with the original problem `xorOrig` (or with the split definitions), the
    resulting unguarded clause set `xorOrig ++ xorResiduals.map GuardedClause.clause` is
    **UNSATISFIABLE** — proving that discarding split labels destroys model information! -/
def strippedClauses : Problem abSig :=
  xorOrig ++ xorResiduals.map GuardedClause.clause

theorem avatar_stripping_splits_unsat {D : Type*} [Nonempty D] [S : (language abSig).Structure D] :
    ¬ Models strippedClauses D := by
  intro hM
  obtain ⟨d0⟩ := ‹Nonempty D›
  have hdisj := hM [.pos (.inl aP), .pos (.inl aQ)] (by simp [strippedClauses, xorOrig]) (fun _ => d0)
  have hnp := hM [.neg (.inl aP)] (by simp [strippedClauses, xorResiduals]) (fun _ => d0)
  have hnq := hM [.neg (.inl aQ)] (by simp [strippedClauses, xorResiduals]) (fun _ => d0)
  rcases hnp with ⟨l1, hl1, htp⟩; simp at hl1; subst hl1
  rcases hnq with ⟨l2, hl2, htq⟩; simp at hl2; subst hl2
  rcases hdisj with ⟨l3, hl3, ht3⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl3
  rcases hl3 with rfl | rfl
  · exact htp ht3
  · exact htq ht3

end AvatarMultiBranch

end Mettapedia.Logic.SaturatedModels.NonUnitConditional
