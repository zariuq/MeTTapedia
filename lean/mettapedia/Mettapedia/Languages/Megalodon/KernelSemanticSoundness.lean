module

public import Mettapedia.Languages.Megalodon.KernelModel

/-!
# Semantic Soundness and Consistency of the Megalodon Kernel

This module proves the two headline semantic theorems for every theory reachable from an
empty theory by the exact admission rules of `MegalodonKernel.module` (with the repaired
transitive-reachability realization rule modeled in `KernelExactAdmission.lean`):

1. **Semantic Soundness (`kernel_semantic_soundness`, `kernel_semantic_soundness_idx`,
   `kernel_semantic_soundness_known`)**:
   - Given ANY theory `T` reachable by `FullReachableThy ps rs T` (with `PrimsClosed ps`),
     and ANY interpretation `I : EnvInterpretation T.te` choosing nonempty carriers for base
     types and arbitrary values of the right types for primitives and unrealized parameters:
   - In the **constructed** standard HOL model `M := buildModel henv hdef I` (never assumed —
     built by well-founded recursion over `DefAcyclic T.te.tt` so every definition has the
     exact value of its body):
   - If every admitted `ka.axiom` and every currently-open `ka.hole` in `T.kt` holds in `M`,
     then EVERY proposition accepted by `ThmCheckLazy T.te T.kt.erase p e`, EVERY proposition
     accepted by `ThmCheckIdx T.te T.kt.erase p e`, and EVERY known proposition in `T.kt`
     (including admitted theorems and filled holes) holds in `M` for all type instantiations.
2. **Consistency (`kernel_not_provable_falsity`, `kernel_not_provable_falsity_idx`)**:
   - For EVERY theory `T` reachable by `FullReachableThy ps rs T` (with `PrimsClosed ps`)
     having no admitted axioms and no open holes (`NoAxiomsOrOpenHoles T.kt`):
   - No proof `e` of `False = ∀ p : prop, p` (`Tm.all .prop (.db .z)`) is accepted by
     `ThmCheckLazy` or `ThmCheckIdx`.
3. **Positive and negative controls + axiom audit**:
   - Positive: end-to-end semantic soundness on a theory combining parameter admission,
     out-of-order acyclic realization of a parameter already mentioned by an earlier definition,
     hole admission, dependent theorem admission, and acyclic hole filling — discharging all
     open holes and concluding truth in every constructed model + non-provability of `False`.
   - Negative: refusal of the 2-definition cyclic realization and indirect circular hole fill,
     plus `not_closedPropHolds_falseProp`.
   - `#print axioms` confirms every headline theorem uses only `propext`, `Classical.choice`,
     and `Quot.sound`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.KernelSemanticSoundness

open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness
open Mettapedia.Languages.Megalodon.TheoryAdmissionSoundness
open Mettapedia.Languages.Megalodon.KernelExactAdmission
open Mettapedia.Languages.Megalodon.KernelModel
open Mettapedia.Logic.HOL hiding Ctx

universe w

/-! ## Section 1: Denotational Invariance of `TmDeltaTT` and `TmNf` -/

section DeltaAndNfDenote

variable {env : TermEnv} (henv : WellTypedEnv env)
variable (M : HenkinModel.{0, 0, w} UNat RawMegConst)

private theorem denote_app_congr {Γ : Mettapedia.Logic.HOL.Ctx UNat} {σ τ : Ty UNat}
    {f₁ f₂ : Term RawMegConst Γ (σ ⇒ τ)} {x₁ x₂ : Term RawMegConst Γ σ}
    {ρ : M.Valuation Γ}
    (hf : M.denote f₁ ρ = M.denote f₂ ρ) (hx : M.denote x₁ ρ = M.denote x₂ ρ) :
    M.denote (.app f₁ x₁) ρ = M.denote (.app f₂ x₂) ρ :=
  congrArg₂ (fun (F : Ty.denote M.Carrier σ → Ty.denote M.Carrier τ) X => F X) hf hx

private theorem denote_imp_congr {Γ : Mettapedia.Logic.HOL.Ctx UNat}
    {p₁ p₂ q₁ q₂ : Formula RawMegConst Γ} {ρ : M.Valuation Γ}
    (hp : M.denote p₁ ρ = M.denote p₂ ρ) (hq : M.denote q₁ ρ = M.denote q₂ ρ) :
    M.denote (.imp p₁ q₁) ρ = M.denote (.imp p₂ q₂) ρ :=
  congrArg ULift.up (congrArg₂ (fun (P Q : Prop) => P → Q)
    (congrArg ULift.down hp) (congrArg ULift.down hq))

private theorem denote_all_congr {Γ : Mettapedia.Logic.HOL.Ctx UNat} {σ : Ty UNat}
    {b₁ b₂ : Formula RawMegConst (σ :: Γ)} {ρ : M.Valuation Γ}
    (hb : ∀ x, M.adm σ x → M.denote b₁ (M.extend ρ x) = M.denote b₂ (M.extend ρ x)) :
    M.denote (.all b₁) ρ = M.denote (.all b₂) ρ := by
  simp only [HenkinModel.denote, PreModel.denote]
  apply congrArg ULift.up; apply propext
  constructor <;> intro h x hx
  · exact (congrArg ULift.down (hb x hx)).mp (h x hx)
  · exact (congrArg ULift.down (hb x hx)).mpr (h x hx)

-- `TmDeltaTT` preserves denotation in any model satisfying all definition equations of `env`.
mutual
  theorem tmDeltaTT_denote (hM : ModelSatisfiesDefs env henv M) :
      ∀ (θ α : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts) {m d : Tm} {ty : Tp},
      TmDeltaTT env.tt m d →
      (hbc : tmBindClosed m = true) → (hi : TmPlainInfer env ts m ty) →
      (hbc' : tmBindClosed d = true) → (hi' : TmPlainInfer env ts d ty) →
      (ρ : M.Valuation (toHolCtx θ ts)) →
      M.denote (toHolTmSem env henv θ α ts hctx m ty hbc hi) ρ =
        M.denote (toHolTmSem env henv θ α ts hctx d ty hbc' hi') ρ
    | _, _, _, _, _, _, _, .db, _, _, _, _, _ => rfl
    | _, _, _, _, _, _, _, .prim, _, _, _, _, _ => rfl
    | θ, α, _, hctx, _, _, _, .named hget hdn, _, hi, hbc', hi', ρ =>
      deltaTTNamed_denote hM θ α hctx (ttGet_iff.mp hget).symm hdn hi hbc' hi' ρ
    | θ, α, _, hctx, _, _, _, .app hdf hdx, hbc, .app hf hx, hbc', hi', ρ => by
      simp only [tmBindClosed, Bool.and_eq_true] at hbc hbc'
      have hf' := tmDeltaTT_preserves_plainInfer henv hdf hf
      have hx' := tmDeltaTT_preserves_plainInfer henv hdx hx
      rw [toHolTmSem_app henv θ α hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.app hf hx) hf hx,
          toHolTmSem_app henv θ α hctx (by simp [tmBindClosed, hbc'.1, hbc'.2]) hbc'.1 hbc'.2 hi' hf' hx']
      exact denote_app_congr M
        (tmDeltaTT_denote hM θ α hctx hdf hbc.1 hf hbc'.1 hf' ρ)
        (tmDeltaTT_denote hM θ defaultArgs hctx hdx hbc.2 hx hbc'.2 hx' ρ)
    | θ, α, _, hctx, _, _, _, .lam hdb, hbc, .lam hp hb, hbc', hi', ρ => by
      have hb' := tmDeltaTT_preserves_plainInfer henv hdb hb
      rw [toHolTmSem_lam henv θ α hctx hp hbc (.lam hp hb) hb,
          toHolTmSem_lam henv θ α hctx hp hbc' hi' hb']
      funext x
      exact tmDeltaTT_denote hM θ α (plainCtx_cons hp hctx) hdb hbc hb hbc' hb' (M.extend ρ x)
    | θ, α, _, hctx, _, _, _, .imp hdp hdq, hbc, .imp hp hq, hbc', hi', ρ => by
      simp only [tmBindClosed, Bool.and_eq_true] at hbc hbc'
      have hp' := tmDeltaTT_preserves_plainInfer henv hdp hp
      have hq' := tmDeltaTT_preserves_plainInfer henv hdq hq
      rw [toHolTmSem_imp henv θ α hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.imp hp hq) hp hq,
          toHolTmSem_imp henv θ α hctx (by simp [tmBindClosed, hbc'.1, hbc'.2]) hbc'.1 hbc'.2 hi' hp' hq']
      exact denote_imp_congr M
        (tmDeltaTT_denote hM θ defaultArgs hctx hdp hbc.1 hp hbc'.1 hp' ρ)
        (tmDeltaTT_denote hM θ defaultArgs hctx hdq hbc.2 hq hbc'.2 hq' ρ)
    | θ, α, _, hctx, _, _, _, .all hdb, hbc, .all hp hb, hbc', hi', ρ => by
      have hb' := tmDeltaTT_preserves_plainInfer henv hdb hb
      rw [toHolTmSem_all henv θ α hctx hp hbc (.all hp hb) hb,
          toHolTmSem_all henv θ α hctx hp hbc' hi' hb']
      exact denote_all_congr M (fun x _ =>
        tmDeltaTT_denote hM θ defaultArgs (plainCtx_cons hp hctx) hdb hbc hb hbc' hb' (M.extend ρ x))
    | θ, α, _, hctx, _, _, _, .typeApp hdf, hbc, .typeApp ha hf, hbc', hi', ρ => by
      have hf' := tmDeltaTT_preserves_plainInfer henv hdf hf
      rw [toHolTmSem_typeApp henv θ α hctx hbc ha (.typeApp ha hf) hf,
          toHolTmSem_typeApp henv θ α hctx hbc' ha hi' hf']
      have hgen : ∀ {τ₁ τ₂ : Ty UNat} (h : τ₁ = τ₂) {t₁ t₂ : Term RawMegConst (toHolCtx θ _) τ₁},
          M.denote t₁ ρ = M.denote t₂ ρ →
          M.denote (castTySem h t₁) ρ = M.denote (castTySem h t₂) ρ := fun h _ _ heq => by
        cases h; exact heq
      exact hgen _ (tmDeltaTT_denote hM θ (tCons (toHolTp θ defaultArgs _) α) hctx hdf hbc hf hbc' hf' ρ)
    | θ, α, ts, hctx, .typeLam b, .typeLam b2, .all c, .typeLam hdb, hbc, .typeLam hb, hbc', hi', ρ => by
      have hbc_parts : tmFv b = 0 ∧ tmBindClosed b = true := by
        simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
      have hbc'_parts : tmFv b2 = 0 ∧ tmBindClosed b2 = true := by
        simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc'
      have hb0 : TmPlainInfer env .nil b c := tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
      have hb0' := tmDeltaTT_preserves_plainInfer henv hdb hb0
      rw [toHolTmSem_typeLam henv θ α hctx hbc hbc_parts.2 (.typeLam hb) hb0,
          toHolTmSem_typeLam henv θ α hctx hbc' hbc'_parts.2 hi' hb0']
      exact (denote_weakenNilSem M _ ρ).trans
        ((tmDeltaTT_denote hM (tCons (α 0) θ) (tTail α) plainCtx_nil hdb
          hbc_parts.2 hb0 hbc'_parts.2 hb0' (emptyVal M.Carrier)).trans
          (denote_weakenNilSem M _ ρ).symm)
    | _, _, _, _, _, _, _, .typeAll _, _, hi, _, _, _ => by cases hi

  theorem deltaTTNamed_denote (hM : ModelSatisfiesDefs env henv M) :
      ∀ (θ α : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts) {n : Name} {e : TermEntry}
      {r : Tm} {ty : Tp},
      ttGetFn env.tt n = e → DeltaTTNamed env.tt n e r →
      (hi : TmPlainInfer env ts (.named n) ty) →
      (hbc' : tmBindClosed r = true) → (hi' : TmPlainInfer env ts r ty) →
      (ρ : M.Valuation (toHolCtx θ ts)) →
      M.denote (toHolTmSem env henv θ α ts hctx (.named n) ty rfl hi) ρ =
        M.denote (toHolTmSem env henv θ α ts hctx r ty hbc' hi') ρ
    | _, _, _, _, _, _, _, _, _, .param, _, _, _, _ => rfl
    | _, _, _, _, _, _, _, _, _, .absent, _, _, _, _ => rfl
    | θ, α, ts, hctx, n, .defn a b, r, ty, hget, .unfold hdb, hi, hbc', hi', ρ => by
      have hty_eq : ty = a := by
        cases hi with
        | named hg hinf =>
          rw [hget] at hg; cases hg; cases hinf; rfl
      subst hty_eq
      have hok := henv.defs_ok n ty b hget
      have hb_bc : tmBindClosed b = true := tmBindClosed_of_prot hok.2.2.2.2.1
      have hb_inf : TmPlainInfer env ts b ty :=
        tmPlainInfer_append (ts1 := .nil) (ts2 := ts) (tmPlainInfer_of_inferEnv hok.2.2.2.2.2)
      rw [denote_named_defn_eq henv hM θ α hctx hget hi hb_bc hb_inf ρ]
      exact tmDeltaTT_denote hM θ α hctx hdb hb_bc hb_inf hbc' hi' ρ
end

theorem nfEta_denote (θ α : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts)
    {a c : Tp} {f x r : Tm} (heta : NfEta a f x r)
    (ha : tpPlainShape a = true)
    (hbc_fx : tmBindClosed (.app f x) = true) (hfx : TmPlainInfer env (.cons a ts) (.app f x) c)
    (hbc' : tmBindClosed r = true) (hi' : TmPlainInfer env ts r (.arr a c))
    (ρ : M.Valuation (toHolCtx θ ts)) :
    M.denote (.lam (toHolTmSem env henv θ α (.cons a ts) (plainCtx_cons ha hctx) (.app f x) c hbc_fx hfx)) ρ =
      M.denote (toHolTmSem env henv θ α ts hctx r (.arr a c) hbc' hi') ρ := by
  cases heta with
  | eta _ hdown =>
    cases hfx with
    | @app _ _ _ a' _ hf hx =>
      have ha_eq : a' = a := by cases hx with | db h => simp [tpsNthFn] at h; exact h.symm
      rcases ha_eq.symm with rfl
      have hbc_f : tmBindClosed f = true := by simpa [tmBindClosed] using hbc_fx
      have hsh : tmShift 0 1 r = f := tmDown_sound hdown
      rw [toHolTmSem_app henv θ α (plainCtx_cons ha hctx) hbc_fx hbc_f rfl (.app hf hx) hf hx]
      have hf_weak : toHolTmSem env henv θ α (.cons a ts) (plainCtx_cons ha hctx) f (.arr a c) hbc_f hf =
          weaken (toHolTmSem env henv θ α ts hctx r (.arr a c) hbc' hi') := by
        subst hsh
        exact toHolTmSem_tmShift01 henv θ α ha hctx r (.arr a c) hbc' hi' hbc_f hf
      have hx_var : toHolTmSem env henv θ defaultArgs (.cons a ts) (plainCtx_cons ha hctx) (.db .z) a rfl hx =
          .var .vz := by
        cases hx; rfl
      rw [hf_weak, hx_var]
      exact EtaConversion.denote_of_etaStep M (.eta _) ρ
  | etaFree _ | noDb | noNamed | noPrim | noApp | noLam | noImp | noAll | noTApp | noTLam | noTAll =>
    rw [toHolTmSem_lam henv θ α hctx ha hbc' hi' hfx]
    rfl

theorem nfLam_denote (θ α : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts)
    {a c : Tp} {b r : Tm} (hlam : NfLam a b r)
    (ha : tpPlainShape a = true)
    (hbc_b : tmBindClosed b = true) (hb : TmPlainInfer env (.cons a ts) b c)
    (hbc' : tmBindClosed r = true) (hi' : TmPlainInfer env ts r (.arr a c))
    (ρ : M.Valuation (toHolCtx θ ts)) :
    M.denote (.lam (toHolTmSem env henv θ α (.cons a ts) (plainCtx_cons ha hctx) b c hbc_b hb)) ρ =
      M.denote (toHolTmSem env henv θ α ts hctx r (.arr a c) hbc' hi') ρ := by
  cases hlam with
  | app heta => exact nfEta_denote henv M θ α hctx heta ha hbc_b hb hbc' hi' ρ
  | db | named | prim | lam | imp | all | typeApp | typeLam | typeAll =>
    rw [toHolTmSem_lam henv θ α hctx ha hbc' hi' hb]
    rfl

theorem nfTEta_denote (θ α : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts)
    {f r : Tm} {a c : Tp} (hteta : NfTEta f a r)
    (hbc_lam : tmBindClosed (.typeLam (.typeApp f a)) = true)
    (hlam : TmPlainInfer env ts (.typeLam (.typeApp f a)) (.all c))
    (hbc' : tmBindClosed r = true) (hi' : TmPlainInfer env ts r (.all c))
    (ρ : M.Valuation (toHolCtx θ ts)) :
    M.denote (toHolTmSem env henv θ α ts hctx (.typeLam (.typeApp f a)) (.all c) hbc_lam hlam) ρ =
      M.denote (toHolTmSem env henv θ α ts hctx r (.all c) hbc' hi') ρ := by
  cases hteta with
  | teta _ htdown =>
    rw [toHolTmSem_teta henv θ α hctx (tmTDown_sound htdown) hbc_lam hlam hbc' hi']
  | tetaFree _ | noVar | noProp | noBase | noArr | noAll => rfl

theorem nfTLam_denote (θ α : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts)
    {b r : Tm} {c : Tp} (htlam : NfTLam b r)
    (hbc_lam : tmBindClosed (.typeLam b) = true) (hlam : TmPlainInfer env ts (.typeLam b) (.all c))
    (hbc' : tmBindClosed r = true) (hi' : TmPlainInfer env ts r (.all c))
    (ρ : M.Valuation (toHolCtx θ ts)) :
    M.denote (toHolTmSem env henv θ α ts hctx (.typeLam b) (.all c) hbc_lam hlam) ρ =
      M.denote (toHolTmSem env henv θ α ts hctx r (.all c) hbc' hi') ρ := by
  cases htlam with
  | typeApp hteta => exact nfTEta_denote henv M θ α hctx hteta hbc_lam hlam hbc' hi' ρ
  | db | named | prim | app | lam | imp | all | typeLam | typeAll => rfl

-- `TmNf` (beta, eta, type-beta, type-eta normalization) preserves denotation in ANY
-- Henkin model `M`, reusing `Logic/HOL/Soundness.lean` (`denote_instantiate_term`) and
-- `Logic/HOL/EtaConversion.lean` (`denote_of_etaStep`).
mutual
  theorem tmNf_denote :
      ∀ (θ α : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts) {m r : Tm} {ty : Tp},
      TmNf m r →
      (hbc : tmBindClosed m = true) → (hi : TmPlainInfer env ts m ty) →
      (hbc' : tmBindClosed r = true) → (hi' : TmPlainInfer env ts r ty) →
      (ρ : M.Valuation (toHolCtx θ ts)) →
      M.denote (toHolTmSem env henv θ α ts hctx m ty hbc hi) ρ =
        M.denote (toHolTmSem env henv θ α ts hctx r ty hbc' hi') ρ
    | _, _, _, _, _, _, _, .db, _, _, _, _, _ => rfl
    | _, _, _, _, _, _, _, .named, _, _, _, _, _ => rfl
    | _, _, _, _, _, _, _, .prim, _, _, _, _, _ => rfl
    | θ, α, ts, hctx, _, _, ty, .app hf_nf hx_nf happ, hbc, .app hf hx, hbc', hi', ρ => by
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      have hf2_bc := (tmNf_props hf_nf hbc.1).1
      have hx2_bc := (tmNf_props hx_nf hbc.2).1
      have hf2_inf := tmNf_preserves_plainInfer henv hf_nf hbc.1 hf
      have hx2_inf := tmNf_preserves_plainInfer henv hx_nf hbc.2 hx
      rw [toHolTmSem_app henv θ α hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.app hf hx) hf hx]
      have hstep1 := denote_app_congr M
        (tmNf_denote θ α hctx hf_nf hbc.1 hf hf2_bc hf2_inf ρ)
        (tmNf_denote θ defaultArgs hctx hx_nf hbc.2 hx hx2_bc hx2_inf ρ)
      exact hstep1.trans (nfApp_denote θ α hctx happ hf2_bc hx2_bc hf2_inf hx2_inf hbc' hi' ρ)
    | θ, α, ts, hctx, .lam a b, _, .arr _ c, .lam hb_nf hlam, hbc, .lam hp hb, hbc', hi', ρ => by
      have hbc_b : tmBindClosed b = true := hbc
      have hb2_bc := (tmNf_props hb_nf hbc_b).1
      have hb2_inf := tmNf_preserves_plainInfer henv hb_nf hbc_b hb
      rw [toHolTmSem_lam henv θ α hctx hp hbc (.lam hp hb) hb]
      have hstep1 : M.denote (.lam (toHolTmSem env henv θ α (.cons a ts) (plainCtx_cons hp hctx) b c hbc_b hb)) ρ =
                    M.denote (.lam (toHolTmSem env henv θ α (.cons a ts) (plainCtx_cons hp hctx) _ c hb2_bc hb2_inf)) ρ := by
        funext x
        exact tmNf_denote θ α (plainCtx_cons hp hctx) hb_nf hbc_b hb hb2_bc hb2_inf (M.extend ρ x)
      exact hstep1.trans (nfLam_denote henv M θ α hctx hlam hp hb2_bc hb2_inf hbc' hi' ρ)
    | θ, α, _, hctx, _, _, _, .imp hp_nf hq_nf, hbc, .imp hp hq, hbc', hi', ρ => by
      simp only [tmBindClosed, Bool.and_eq_true] at hbc hbc'
      have hp2 := tmNf_preserves_plainInfer henv hp_nf hbc.1 hp
      have hq2 := tmNf_preserves_plainInfer henv hq_nf hbc.2 hq
      rw [toHolTmSem_imp henv θ α hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.imp hp hq) hp hq,
          toHolTmSem_imp henv θ α hctx (by simp [tmBindClosed, hbc'.1, hbc'.2]) hbc'.1 hbc'.2 hi' hp2 hq2]
      exact denote_imp_congr M
        (tmNf_denote θ defaultArgs hctx hp_nf hbc.1 hp hbc'.1 hp2 ρ)
        (tmNf_denote θ defaultArgs hctx hq_nf hbc.2 hq hbc'.2 hq2 ρ)
    | θ, α, _, hctx, _, _, _, .all hb_nf, hbc, .all hp hb, hbc', hi', ρ => by
      have hb2 := tmNf_preserves_plainInfer henv hb_nf hbc hb
      rw [toHolTmSem_all henv θ α hctx hp hbc (.all hp hb) hb,
          toHolTmSem_all henv θ α hctx hp hbc' hi' hb2]
      exact denote_all_congr M (fun x _ =>
        tmNf_denote θ defaultArgs (plainCtx_cons hp hctx) hb_nf hbc hb hbc' hb2 (M.extend ρ x))
    | θ, α, ts, hctx, .typeApp f a, _, _, .typeApp hf_nf htapp, hbc, @TmPlainInfer.typeApp _ _ _ _ b ha hf, hbc', hi', ρ => by
      have hbc_f : tmBindClosed f = true := hbc
      have hf2_bc := (tmNf_props hf_nf hbc_f).1
      have hf2_inf := tmNf_preserves_plainInfer henv hf_nf hbc_f hf
      rw [toHolTmSem_typeApp henv θ α hctx hbc ha (.typeApp ha hf) hf]
      have hcast_eq : toHolTp θ (tCons (toHolTp θ defaultArgs a) α) (.all b) =
          toHolTp θ α (tpInst 0 a b) := by
        rw [toHolTp_tpInst0 ha]; rfl
      have hstep1 : M.denote (castTySem hcast_eq
                      (toHolTmSem env henv θ (tCons (toHolTp θ defaultArgs a) α) ts hctx f (.all b) hbc_f hf)) ρ =
                    M.denote (castTySem hcast_eq
                      (toHolTmSem env henv θ (tCons (toHolTp θ defaultArgs a) α) ts hctx _ (.all b) hf2_bc hf2_inf)) ρ := by
        have hgen : ∀ {τ₁ τ₂ : Ty UNat} (h : τ₁ = τ₂) {t₁ t₂ : Term RawMegConst (toHolCtx θ ts) τ₁},
            M.denote t₁ ρ = M.denote t₂ ρ →
            M.denote (castTySem h t₁) ρ = M.denote (castTySem h t₂) ρ := fun h _ _ heq => by
          cases h; exact heq
        exact hgen hcast_eq (tmNf_denote θ (tCons (toHolTp θ defaultArgs a) α) hctx hf_nf hbc_f hf hf2_bc hf2_inf ρ)
      exact hstep1.trans (nfTApp_denote θ α hctx htapp ha hf2_bc hf2_inf hbc' hi' ρ)
    | θ, α, ts, hctx, .typeLam b, _, .all c, .typeLam (b2 := b2) hb_nf htlam, hbc, .typeLam hb, hbc', hi', ρ => by
      have hbc_parts : tmFv b = 0 ∧ tmBindClosed b = true := by
        simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
      have hb0 : TmPlainInfer env .nil b c := tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
      have hb2_props := tmNf_props hb_nf hbc_parts.2
      have hb2_inf0 := tmNf_preserves_plainInfer henv hb_nf hbc_parts.2 hb0
      have hb2_fv0 : tmFv b2 = 0 := by have := tmPlainInfer_fv_le hb2_inf0; simp [tpsLenFn] at this; omega
      have hb2_inf : TmPlainInfer env (tpsShift1Fn ts) b2 c :=
        tmPlainInfer_ctx_agree (fun i hlt => by omega) hb2_inf0
      have hbc_tlam2 : tmBindClosed (.typeLam b2) = true := by
        simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq]; exact ⟨hb2_fv0, hb2_props.1⟩
      rw [toHolTmSem_typeLam henv θ α hctx hbc hbc_parts.2 (.typeLam hb) hb0]
      have hstep1 : M.denote (weakenNilSem (toHolTmSem env henv (tCons (α 0) θ) (tTail α) .nil plainCtx_nil b c hbc_parts.2 hb0)) ρ =
                    M.denote (toHolTmSem env henv θ α ts hctx (.typeLam b2) (.all c) hbc_tlam2 (.typeLam hb2_inf)) ρ := by
        rw [toHolTmSem_typeLam henv θ α hctx hbc_tlam2 hb2_props.1 (.typeLam hb2_inf) hb2_inf0]
        exact (denote_weakenNilSem M _ ρ).trans
          ((tmNf_denote (tCons (α 0) θ) (tTail α) plainCtx_nil hb_nf hbc_parts.2 hb0 hb2_props.1 hb2_inf0 (emptyVal M.Carrier)).trans
            (denote_weakenNilSem M _ ρ).symm)
      exact hstep1.trans (nfTLam_denote henv M θ α hctx htlam hbc_tlam2 (.typeLam hb2_inf) hbc' hi' ρ)
    | _, _, _, _, _, _, _, .typeAll _, _, hi, _, _, _ => by cases hi

  theorem nfApp_denote :
      ∀ (θ α : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts) {f x r : Tm} {a ty : Tp},
      NfApp f x r →
      (hbc_f : tmBindClosed f = true) → (hbc_x : tmBindClosed x = true) →
      (hf : TmPlainInfer env ts f (.arr a ty)) → (hx : TmPlainInfer env ts x a) →
      (hbc' : tmBindClosed r = true) → (hi' : TmPlainInfer env ts r ty) →
      (ρ : M.Valuation (toHolCtx θ ts)) →
      M.denote (.app (toHolTmSem env henv θ α ts hctx f (.arr a ty) hbc_f hf)
                     (toHolTmSem env henv θ defaultArgs ts hctx x a hbc_x hx)) ρ =
        M.denote (toHolTmSem env henv θ α ts hctx r ty hbc' hi') ρ
    | θ, α, ts, hctx, .lam a b, x, r, _, ty, .beta (t := t) hinst hnf, hbc_f, hbc_x, .lam ha hb, hx, hbc', hi', ρ => by
      have ht_eq : t = tmInst 0 x b := tmInst_iff.mp hinst
      have hbc_b : tmBindClosed b = true := hbc_f
      have ht_bc : tmBindClosed t = true := ht_eq ▸ tmBindClosed_inst hbc_x hbc_b
      have ht_inf : TmPlainInfer env ts t ty :=
        ht_eq ▸ tmPlainInfer_inst_pre (pre := .nil) (rest := ts) hx hbc_b hb
      have hstep : M.denote (.app (toHolTmSem env henv θ α ts hctx (.lam a b) (.arr a ty) hbc_f (.lam ha hb))
                                  (toHolTmSem env henv θ defaultArgs ts hctx x a hbc_x hx)) ρ =
                   M.denote (toHolTmSem env henv θ α ts hctx t ty ht_bc ht_inf) ρ := by
        cases ht_eq
        rw [toHolTmSem_lam henv θ α hctx ha hbc_f (.lam ha hb) hb]
        have hbeta : M.denote (.app (.lam (toHolTmSem env henv θ α (.cons a ts) (plainCtx_cons ha hctx) b ty hbc_b hb))
                                    (toHolTmSem env henv θ defaultArgs ts hctx x a hbc_x hx)) ρ =
                     M.denote (instantiate (toHolTmSem env henv θ defaultArgs ts hctx x a hbc_x hx)
                                           (toHolTmSem env henv θ α (.cons a ts) (plainCtx_cons ha hctx) b ty hbc_b hb)) ρ :=
          (Soundness.denote_instantiate_term M _ _ ρ).symm
        have hinst_eq := toHolTmSem_tmInst0 henv θ α hctx ha x b ty hbc_x hx hbc_b hb ht_bc ht_inf
        exact hbeta.trans (congrArg (fun u => M.denote u ρ) hinst_eq).symm
      exact hstep.trans (tmNf_denote θ α hctx hnf ht_bc ht_inf hbc' hi' ρ)
    | θ, α, _, hctx, _, _, _, _, _, .db, hbc_f, hbc_x, hf, hx, hbc', hi', _ => by
      rw [toHolTmSem_app henv θ α hctx hbc' hbc_f hbc_x hi' hf hx]
    | θ, α, _, hctx, _, _, _, _, _, .named, hbc_f, hbc_x, hf, hx, hbc', hi', _ => by
      rw [toHolTmSem_app henv θ α hctx hbc' hbc_f hbc_x hi' hf hx]
    | θ, α, _, hctx, _, _, _, _, _, .prim, hbc_f, hbc_x, hf, hx, hbc', hi', _ => by
      rw [toHolTmSem_app henv θ α hctx hbc' hbc_f hbc_x hi' hf hx]
    | θ, α, _, hctx, _, _, _, _, _, .app, hbc_f, hbc_x, hf, hx, hbc', hi', _ => by
      rw [toHolTmSem_app henv θ α hctx hbc' hbc_f hbc_x hi' hf hx]
    | θ, α, _, hctx, _, _, _, _, _, .imp, hbc_f, hbc_x, hf, hx, hbc', hi', _ => by
      rw [toHolTmSem_app henv θ α hctx hbc' hbc_f hbc_x hi' hf hx]
    | θ, α, _, hctx, _, _, _, _, _, .all, hbc_f, hbc_x, hf, hx, hbc', hi', _ => by
      rw [toHolTmSem_app henv θ α hctx hbc' hbc_f hbc_x hi' hf hx]
    | θ, α, _, hctx, _, _, _, _, _, .typeApp, hbc_f, hbc_x, hf, hx, hbc', hi', _ => by
      rw [toHolTmSem_app henv θ α hctx hbc' hbc_f hbc_x hi' hf hx]
    | θ, α, _, hctx, _, _, _, _, _, .typeLam, hbc_f, hbc_x, hf, hx, hbc', hi', _ => by
      rw [toHolTmSem_app henv θ α hctx hbc' hbc_f hbc_x hi' hf hx]
    | θ, α, _, hctx, _, _, _, _, _, .typeAll, hbc_f, hbc_x, hf, hx, hbc', hi', _ => by
      rw [toHolTmSem_app henv θ α hctx hbc' hbc_f hbc_x hi' hf hx]

  theorem nfTApp_denote :
      ∀ (θ α : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts) {f r : Tm} {a b : Tp},
      NfTApp f a r →
      (ha : tpPlainShape a = true) →
      (hbc_f : tmBindClosed f = true) → (hf : TmPlainInfer env ts f (.all b)) →
      (hbc' : tmBindClosed r = true) → (hi' : TmPlainInfer env ts r (tpInst 0 a b)) →
      (ρ : M.Valuation (toHolCtx θ ts)) →
      M.denote (castTySem (by rw [toHolTp_tpInst0 ha]; rfl)
        (toHolTmSem env henv θ (tCons (toHolTp θ defaultArgs a) α) ts hctx f (.all b) hbc_f hf)) ρ =
        M.denote (toHolTmSem env henv θ α ts hctx r (tpInst 0 a b) hbc' hi') ρ
    | θ, α, ts, hctx, .typeLam body, r, a, b, .tbeta (t := t) htinst hnf, ha, hbc_f, hf, hbc', hi', ρ => by
      have ht_eq : t = tmTInst 0 a body := tmTInst_iff.mp htinst
      have hbc_parts : tmFv body = 0 ∧ tmBindClosed body = true := by
        simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc_f
      have ht_bc : tmBindClosed t = true := by
        rw [ht_eq, tmBindClosed_tinst]; exact hbc_parts.2
      have ht_inf : TmPlainInfer env ts t (tpInst 0 a b) := by
        rw [ht_eq]
        cases hf with
        | typeLam hb =>
          have hb0 : TmPlainInfer env .nil body b := tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
          exact tmPlainInfer_append (ts1 := .nil) (ts2 := ts) (tmPlainInfer_tinst henv (d := 0) ha hb0)
      have hstep : M.denote (castTySem (by rw [toHolTp_tpInst0 ha]; rfl)
          (toHolTmSem env henv θ (tCons (toHolTp θ defaultArgs a) α) ts hctx (.typeLam body) (.all b) hbc_f hf)) ρ =
          M.denote (toHolTmSem env henv θ α ts hctx t (tpInst 0 a b) ht_bc ht_inf) ρ := by
        cases ht_eq
        have hbc_ta : tmBindClosed (.typeApp (.typeLam body) a) = true := hbc_f
        have hta_eq : toHolTmSem env henv θ α ts hctx (.typeApp (.typeLam body) a) (tpInst 0 a b)
              hbc_ta (.typeApp ha hf) =
            castTySem (by rw [toHolTp_tpInst0 ha]; rfl)
              (toHolTmSem env henv θ (tCons (toHolTp θ defaultArgs a) α) ts hctx (.typeLam body) (.all b) hbc_f hf) :=
          toHolTmSem_typeApp henv θ α hctx hbc_ta ha (.typeApp ha hf) hf
        rw [← hta_eq, toHolTmSem_tbeta henv θ α hctx ha hbc_f hf (.typeApp ha hf) ht_bc ht_inf]
      exact hstep.trans (tmNf_denote θ α hctx hnf ht_bc ht_inf hbc' hi' ρ)
    | θ, α, _, hctx, _, _, _, _, .db, ha, _, hf, hbc', hi', _ => by
      rw [toHolTmSem_typeApp henv θ α hctx hbc' ha hi' hf]
    | θ, α, _, hctx, _, _, _, _, .named, ha, _, hf, hbc', hi', _ => by
      rw [toHolTmSem_typeApp henv θ α hctx hbc' ha hi' hf]
    | θ, α, _, hctx, _, _, _, _, .prim, ha, _, hf, hbc', hi', _ => by
      rw [toHolTmSem_typeApp henv θ α hctx hbc' ha hi' hf]
    | θ, α, _, hctx, _, _, _, _, .app, ha, _, hf, hbc', hi', _ => by
      rw [toHolTmSem_typeApp henv θ α hctx hbc' ha hi' hf]
    | θ, α, _, hctx, _, _, _, _, .lam, ha, _, hf, hbc', hi', _ => by
      rw [toHolTmSem_typeApp henv θ α hctx hbc' ha hi' hf]
    | θ, α, _, hctx, _, _, _, _, .imp, ha, _, hf, hbc', hi', _ => by
      rw [toHolTmSem_typeApp henv θ α hctx hbc' ha hi' hf]
    | θ, α, _, hctx, _, _, _, _, .all, ha, _, hf, hbc', hi', _ => by
      rw [toHolTmSem_typeApp henv θ α hctx hbc' ha hi' hf]
    | θ, α, _, hctx, _, _, _, _, .typeApp, ha, _, hf, hbc', hi', _ => by
      rw [toHolTmSem_typeApp henv θ α hctx hbc' ha hi' hf]
    | θ, α, _, hctx, _, _, _, _, .typeAll, ha, _, hf, hbc', hi', _ => by
      rw [toHolTmSem_typeApp henv θ α hctx hbc' ha hi' hf]
end

end DeltaAndNfDenote

/-! ## Section 2: Semantic Truth of Polymorphic / Generalized Propositions (`genPropSem`) -/

/-- Semantic truth of a `tmBindClosed` generalized proposition `m` under type valuation `θ`
and term valuation `ρ` in a Henkin model `M`.
Matches `(M.denote (toHolTmSem ...) ρ).down` on base propositions and interprets `Tm.typeAll`
by universal quantification over all monomorphic HOL types (`∀ τ : Ty UNat, ...`). -/
def genPropSem (env : TermEnv) (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst) :
    (m : Tm) → (θ : Nat → Ty UNat) → (ts : TpList) → PlainCtx ts →
    tmBindClosed m = true → TmGenProp env ts m →
    M.Valuation (toHolCtx θ ts) → Prop
  | .typeAll b, θ, _, _, hbc, hgp, _ =>
    have hbc' : tmFv b = 0 ∧ tmBindClosed b = true := by
      simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
    have hb : TmGenProp env .nil b := tmGenProp_inv_typeAll hgp
    ∀ τ : Ty UNat,
      genPropSem env henv M b (tCons τ θ) .nil plainCtx_nil hbc'.2 hb (emptyVal M.Carrier)
  | .imp p q, θ, ts, hctx, hbc, hgp, ρ =>
    have hbc' : tmBindClosed p = true ∧ tmBindClosed q = true := by
      simpa [tmBindClosed, Bool.and_eq_true] using hbc
    have hpq := tmGenProp_inv_imp hgp
    genPropSem env henv M p θ ts hctx hbc'.1 hpq.1 ρ →
      genPropSem env henv M q θ ts hctx hbc'.2 hpq.2 ρ
  | .all a b, θ, ts, hctx, hbc, hgp, ρ =>
    have hab := tmGenProp_inv_all hgp
    ∀ x : Ty.denote M.Carrier (toHolTp θ defaultArgs a),
      M.adm (toHolTp θ defaultArgs a) x →
        genPropSem env henv M b θ (.cons a ts) (plainCtx_cons hab.1 hctx) hbc hab.2 (M.extend ρ x)
  | .db i, θ, ts, hctx, hbc, hgp, ρ =>
    have hi : TmPlainInfer env ts (.db i) .prop := by cases hgp with | ofInfer hi => exact hi
    (M.denote (toHolTmSem env henv θ defaultArgs ts hctx (.db i) .prop hbc hi) ρ).down
  | .prim i, θ, ts, hctx, hbc, hgp, ρ =>
    have hi : TmPlainInfer env ts (.prim i) .prop := by cases hgp with | ofInfer hi => exact hi
    (M.denote (toHolTmSem env henv θ defaultArgs ts hctx (.prim i) .prop hbc hi) ρ).down
  | .named n, θ, ts, hctx, hbc, hgp, ρ =>
    have hi : TmPlainInfer env ts (.named n) .prop := by cases hgp with | ofInfer hi => exact hi
    (M.denote (toHolTmSem env henv θ defaultArgs ts hctx (.named n) .prop hbc hi) ρ).down
  | .app f x, θ, ts, hctx, hbc, hgp, ρ =>
    have hi : TmPlainInfer env ts (.app f x) .prop := by cases hgp with | ofInfer hi => exact hi
    (M.denote (toHolTmSem env henv θ defaultArgs ts hctx (.app f x) .prop hbc hi) ρ).down
  | .lam _ _, _, _, _, _, hgp, _ =>
    False.elim (by cases hgp with | ofInfer hi => cases hi)
  | .typeApp f a, θ, ts, hctx, hbc, hgp, ρ =>
    have hi : TmPlainInfer env ts (.typeApp f a) .prop := by cases hgp with | ofInfer hi => exact hi
    (M.denote (toHolTmSem env henv θ defaultArgs ts hctx (.typeApp f a) .prop hbc hi) ρ).down
  | .typeLam _, _, _, _, _, hgp, _ =>
    False.elim (by cases hgp with | ofInfer hi => cases hi)

theorem genPropSem_ofInfer {env : TermEnv} (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    (m : Tm) (θ : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts)
    (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m .prop)
    (hgp : TmGenProp env ts m)
    (ρ : M.Valuation (toHolCtx θ ts)) :
    genPropSem env henv M m θ ts hctx hbc hgp ρ ↔
      (M.denote (toHolTmSem env henv θ defaultArgs ts hctx m .prop hbc hi) ρ).down := by
  induction m generalizing ts with
  | typeAll _ => cases hi
  | lam _ _ | typeLam _ => cases hi
  | imp p q ihp ihq =>
    cases hi with
    | imp hp hq =>
      simp only [genPropSem]
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      rw [toHolTmSem_imp henv θ defaultArgs hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.imp hp hq) hp hq]
      simp only [HenkinModel.denote, PreModel.denote]
      exact imp_congr (ihp hctx hbc.1 hp _ ρ) (ihq hctx hbc.2 hq _ ρ)
  | all a b ihb =>
    cases hi with
    | all hp hb =>
      simp only [genPropSem]
      rw [toHolTmSem_all henv θ defaultArgs hctx hp hbc (.all hp hb) hb]
      exact forall_congr' (fun x => imp_congr Iff.rfl (ihb (plainCtx_cons hp hctx) hbc hb _ (M.extend ρ x)))
  | db _ | prim _ | named _ | app _ _ | typeApp _ _ =>
    simp only [genPropSem]

/-- A closed proposition `p` holds in `M` when it holds under every type instantiation `θ`. -/
def closedPropHolds (env : TermEnv) (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    (p : Tm) (hbc : tmBindClosed p = true) (hgp : TmGenProp env .nil p) : Prop :=
  ∀ θ : Nat → Ty UNat, genPropSem env henv M p θ .nil plainCtx_nil hbc hgp (emptyVal M.Carrier)

/-- Closed kernel proposition truth (`tmProt p = true ∧ TmIsPropEnv env .z .nil p`). -/
def PropHolds (env : TermEnv) (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    (p : Tm) (hprot : tmProt p = true) (hprop : TmIsPropEnv env .z .nil p) : Prop :=
  closedPropHolds env henv M p (tmBindClosed_of_prot hprot) (tmGenProp_of_isPropEnv hprop)

/-- `False = ∀ p : prop, p` is false in EVERY Henkin model `M`! -/
theorem not_closedPropHolds_falseProp (env : TermEnv) (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    (hbc : tmBindClosed (.all .prop (.db .z)) = true)
    (hgp : TmGenProp env .nil (.all .prop (.db .z))) :
    ¬ closedPropHolds env henv M (.all .prop (.db .z)) hbc hgp := by
  intro h
  exact (h defaultArgs) (ULift.up False) (M.prop_mem (ULift.up False))

theorem genPropSem_envExtends {env₁ env₂ : TermEnv} (hext : EnvExtends env₁ env₂)
    (henv₁ : WellTypedEnv env₁) (henv₂ : WellTypedEnv env₂)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    (m : Tm) (θ : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts)
    (hbc : tmBindClosed m = true)
    (hgp₁ : TmGenProp env₁ ts m) (hgp₂ : TmGenProp env₂ ts m)
    (ρ : M.Valuation (toHolCtx θ ts)) :
    genPropSem env₁ henv₁ M m θ ts hctx hbc hgp₁ ρ ↔
      genPropSem env₂ henv₂ M m θ ts hctx hbc hgp₂ ρ := by
  induction m generalizing θ ts with
  | typeAll b ih =>
    simp only [genPropSem]
    exact forall_congr' (fun τ => ih (tCons τ θ) plainCtx_nil _ _ _ (emptyVal M.Carrier))
  | imp p q ihp ihq =>
    simp only [genPropSem]
    exact imp_congr (ihp θ hctx _ _ _ ρ) (ihq θ hctx _ _ _ ρ)
  | all a b ihb =>
    simp only [genPropSem]
    have ha := (tmGenProp_inv_all hgp₁).1
    exact forall_congr' (fun x => imp_congr Iff.rfl (ihb θ (plainCtx_cons ha hctx) _ _ _ (M.extend ρ x)))
  | db _ | prim _ | named _ | app _ _ | typeApp _ _ =>
    cases hgp₁ with
    | ofInfer hi₁ =>
      cases hgp₂ with
      | ofInfer hi₂ =>
        change (M.denote (toHolTmSem env₁ henv₁ θ defaultArgs ts hctx _ .prop hbc hi₁) ρ).down ↔
               (M.denote (toHolTmSem env₂ henv₂ θ defaultArgs ts hctx _ .prop hbc hi₂) ρ).down
        rw [toHolTmSem_envExtends hext henv₁ henv₂ θ defaultArgs hctx hbc hi₁ hi₂]
  | lam _ _ | typeLam _ => cases hgp₁ with | ofInfer hi => cases hi

theorem propHolds_envExtends {env₁ env₂ : TermEnv} (hext : EnvExtends env₁ env₂)
    (henv₁ : WellTypedEnv env₁) (henv₂ : WellTypedEnv env₂)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    {p : Tm} (hprot : tmProt p = true)
    (hp₁ : TmIsPropEnv env₁ .z .nil p) (hp₂ : TmIsPropEnv env₂ .z .nil p) :
    PropHolds env₁ henv₁ M p hprot hp₁ ↔ PropHolds env₂ henv₂ M p hprot hp₂ :=
  forall_congr' (fun θ =>
    genPropSem_envExtends hext henv₁ henv₂ M p θ plainCtx_nil
      (tmBindClosed_of_prot hprot) (tmGenProp_of_isPropEnv hp₁) (tmGenProp_of_isPropEnv hp₂)
      (emptyVal M.Carrier))

theorem genPropSem_tmShift_pre {env : TermEnv} (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    (m : Tm) (θ : Nat → Ty UNat) (pre mid rest : TpList)
    (hctx : PlainCtx (tpsAppendFn pre rest))
    (hctx' : PlainCtx (tpsAppendFn pre (tpsAppendFn mid rest)))
    (hbc : tmBindClosed m = true) (hgp : TmGenProp env (tpsAppendFn pre rest) m)
    (hbc' : tmBindClosed (tmShift (tpsLenFn pre) (tpsLenFn mid) m) = true)
    (hgp' : TmGenProp env (tpsAppendFn pre (tpsAppendFn mid rest)) (tmShift (tpsLenFn pre) (tpsLenFn mid) m))
    (ρ : M.Valuation (toHolCtx θ (tpsAppendFn pre (tpsAppendFn mid rest)))) :
    genPropSem env henv M (tmShift (tpsLenFn pre) (tpsLenFn mid) m) θ
        (tpsAppendFn pre (tpsAppendFn mid rest)) hctx' hbc' hgp' ρ ↔
      genPropSem env henv M m θ (tpsAppendFn pre rest) hctx hbc hgp
        (Soundness.renameVal M (shiftRename θ pre mid rest) ρ) := by
  induction m generalizing pre with
  | typeAll b =>
    have hbc_parts : tmFv b = 0 ∧ tmBindClosed b = true := by
      simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
    have hnoop : tmShift (tpsLenFn pre) (tpsLenFn mid) b = b := tmShift_fv_noop (by omega)
    simp only [tmShift, hnoop] at hbc' hgp' ⊢
    exact Iff.rfl
  | imp p q ihp ihq =>
    simp only [tmShift] at hbc' hgp' ⊢
    simp only [genPropSem]
    exact imp_congr (ihp pre hctx hctx' _ _ _ _ ρ) (ihq pre hctx hctx' _ _ _ _ ρ)
  | all a b ihb =>
    simp only [tmShift] at hbc' hgp' ⊢
    simp only [genPropSem]
    have ha := (tmGenProp_inv_all hgp).1
    refine forall_congr' (fun x => imp_congr Iff.rfl ?_)
    have hstep := ihb (.cons a pre) (plainCtx_cons ha hctx) (plainCtx_cons ha hctx')
      hbc (tmGenProp_inv_all hgp).2 hbc' (tmGenProp_inv_all hgp').2 (M.extend ρ x)
    have hval : @Eq (M.Valuation (toHolCtx θ (.cons a (tpsAppendFn pre rest))))
        (Soundness.renameVal M (shiftRename θ (.cons a pre) mid rest) (M.extend ρ x))
        (M.extend (Soundness.renameVal M (shiftRename θ pre mid rest) ρ) x) := by
      funext τ v; cases v <;> rfl
    rw [hval] at hstep
    exact hstep
  | db _ | prim _ | named _ | app _ _ | typeApp _ _ =>
    cases hgp with
    | ofInfer hi =>
      cases hgp' with
      | ofInfer hi' =>
        have htr := toHolTmSem_tmShift_pre henv θ defaultArgs pre mid rest hctx hctx' _ .prop hbc hi hbc' hi'
        change (M.denote (toHolTmSem env henv θ defaultArgs _ hctx' _ .prop hbc' hi') ρ).down ↔
               (M.denote (toHolTmSem env henv θ defaultArgs _ hctx _ .prop hbc hi)
                 (Soundness.renameVal M (shiftRename θ pre mid rest) ρ)).down
        rw [htr, Soundness.denote_rename]
  | lam _ _ | typeLam _ => cases hgp with | ofInfer hi => cases hi

theorem genPropSem_tmShift01 {env : TermEnv} (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    (m : Tm) (θ : Nat → Ty UNat) {a : Tp} (ha : tpPlainShape a = true)
    {ts : TpList} (hctx : PlainCtx ts)
    (hbc : tmBindClosed m = true) (hgp : TmGenProp env ts m)
    (hbc' : tmBindClosed (tmShift 0 1 m) = true) (hgp' : TmGenProp env (.cons a ts) (tmShift 0 1 m))
    (ρ : M.Valuation (toHolCtx θ ts)) (x : Ty.denote M.Carrier (toHolTp θ defaultArgs a)) :
    genPropSem env henv M (tmShift 0 1 m) θ (.cons a ts) (plainCtx_cons ha hctx) hbc' hgp' (M.extend ρ x) ↔
      genPropSem env henv M m θ ts hctx hbc hgp ρ := by
  have h := genPropSem_tmShift_pre henv M m θ .nil (.cons a .nil) ts hctx (plainCtx_cons ha hctx)
    hbc hgp hbc' hgp' (M.extend ρ x)
  have hval : @Eq (M.Valuation (toHolCtx θ ts))
      (Soundness.renameVal M (shiftRename θ .nil (.cons a .nil) ts) (M.extend ρ x)) ρ := by
    funext τ v; rfl
  rw [hval] at h
  exact h

theorem genPropSem_weakenNil {env : TermEnv} (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    (m : Tm) (θ : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts)
    (hfv : tmFv m = 0) (hbc : tmBindClosed m = true)
    (hgp : TmGenProp env ts m) (hgp0 : TmGenProp env .nil m)
    (ρ : M.Valuation (toHolCtx θ ts)) :
    genPropSem env henv M m θ ts hctx hbc hgp ρ ↔
      genPropSem env henv M m θ .nil plainCtx_nil hbc hgp0 (emptyVal M.Carrier) := by
  have hnoop : tmShift 0 (tpsLenFn ts) m = m := tmShift_fv_noop (by omega)
  have haux : ∀ (ts' : TpList) (hts : ts' = tpsAppendFn ts .nil) (hctx' : PlainCtx ts')
      (hgp' : TmGenProp env ts' m) (ρ' : M.Valuation (toHolCtx θ ts')),
      genPropSem env henv M m θ ts' hctx' hbc hgp' ρ' ↔
        genPropSem env henv M m θ .nil plainCtx_nil hbc hgp0 (emptyVal M.Carrier) := by
    intro ts' hts hctx' hgp' ρ'
    subst hts
    have hsh := genPropSem_tmShift_pre henv M m θ .nil ts .nil plainCtx_nil hctx'
      hbc hgp0 (by simpa [tpsLenFn, hnoop] using hbc)
      (by simpa [tpsLenFn, tpsAppendFn, hnoop] using hgp') ρ'
    have hval : @Eq (M.Valuation (toHolCtx θ .nil))
        (Soundness.renameVal M (shiftRename θ .nil ts .nil) ρ') (emptyVal M.Carrier) := by
      funext τ v; cases v
    rw [hval] at hsh
    simpa [tpsLenFn, tpsAppendFn, hnoop] using hsh
  exact haux ts (tpsAppend_nil ts).symm hctx hgp ρ

theorem genPropSem_tmInst_pre {env : TermEnv} (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    (m n : Tm) (θ : Nat → Ty UNat) (pre rest : TpList) {u : Tp} (hu : tpPlainShape u = true)
    (hctx_rest : PlainCtx rest)
    (hctx_m : PlainCtx (tpsAppendFn pre (.cons u rest)))
    (hctx' : PlainCtx (tpsAppendFn pre rest))
    (hbc_n : tmBindClosed n = true) (hn : TmPlainInfer env rest n u)
    (hbc_m : tmBindClosed m = true) (hgp_m : TmGenProp env (tpsAppendFn pre (.cons u rest)) m)
    (hbc' : tmBindClosed (tmInst (tpsLenFn pre) n m) = true)
    (hgp' : TmGenProp env (tpsAppendFn pre rest) (tmInst (tpsLenFn pre) n m))
    (ρ : M.Valuation (toHolCtx θ (tpsAppendFn pre rest))) :
    genPropSem env henv M (tmInst (tpsLenFn pre) n m) θ (tpsAppendFn pre rest) hctx' hbc' hgp' ρ ↔
      genPropSem env henv M m θ (tpsAppendFn pre (.cons u rest)) hctx_m hbc_m hgp_m
        (Soundness.substVal M
          (instSubstSem θ u rest (toHolTmSem env henv θ defaultArgs rest hctx_rest n u hbc_n hn) pre) ρ) := by
  induction m generalizing pre with
  | typeAll b =>
    have hbc_parts : tmFv b = 0 ∧ tmBindClosed b = true := by
      simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc_m
    have hnoop : tmInst (tpsLenFn pre) n b = b := tmInst_fv_noop (by omega)
    simp only [tmInst, hnoop] at hbc' hgp' ⊢
    exact Iff.rfl
  | imp p q ihp ihq =>
    simp only [tmInst] at hbc' hgp' ⊢
    simp only [genPropSem]
    exact imp_congr (ihp pre hctx_m hctx' _ _ _ _ ρ) (ihq pre hctx_m hctx' _ _ _ _ ρ)
  | all a b ihb =>
    simp only [tmInst] at hbc' hgp' ⊢
    simp only [genPropSem]
    have ha := (tmGenProp_inv_all hgp_m).1
    refine forall_congr' (fun x => imp_congr Iff.rfl ?_)
    have hstep := ihb (.cons a pre) (plainCtx_cons ha hctx_m) (plainCtx_cons ha hctx')
      hbc_m (tmGenProp_inv_all hgp_m).2 hbc' (tmGenProp_inv_all hgp').2 (M.extend ρ x)
    have hval : @Eq (M.Valuation (toHolCtx θ (.cons a (tpsAppendFn pre (.cons u rest)))))
        (Soundness.substVal M
          (instSubstSem θ u rest (toHolTmSem env henv θ defaultArgs rest hctx_rest n u hbc_n hn) (.cons a pre))
          (M.extend ρ x))
        (M.extend (Soundness.substVal M
          (instSubstSem θ u rest (toHolTmSem env henv θ defaultArgs rest hctx_rest n u hbc_n hn) pre) ρ) x) :=
      Soundness.substVal_lift M
        (instSubstSem θ u rest (toHolTmSem env henv θ defaultArgs rest hctx_rest n u hbc_n hn) pre) ρ x
    rw [hval] at hstep
    exact hstep
  | db _ | prim _ | named _ | app _ _ | typeApp _ _ =>
    cases hgp_m with
    | ofInfer hi =>
      have hi' : TmPlainInfer env (tpsAppendFn pre rest) (tmInst (tpsLenFn pre) n _) .prop :=
        tmPlainInfer_inst_pre (pre := pre) (rest := rest) hn hbc_m hi
      have htr := toHolTmSem_tmInst_pre henv θ defaultArgs pre rest hu hctx_rest hctx_m hctx' n _ .prop
        hbc_n hn hbc_m hi hbc' hi'
      rw [genPropSem_ofInfer henv M _ θ hctx' hbc' hi' hgp' ρ,
          genPropSem_ofInfer henv M _ θ hctx_m hbc_m hi (.ofInfer hi) _,
          htr, Soundness.denote_subst]
  | lam _ _ | typeLam _ => cases hgp_m with | ofInfer hi => cases hi

theorem genPropSem_tmInst0 {env : TermEnv} (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    (m n : Tm) (θ : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts)
    {u : Tp} (hu : tpPlainShape u = true)
    (hbc_n : tmBindClosed n = true) (hn : TmPlainInfer env ts n u)
    (hbc_m : tmBindClosed m = true) (hgp_m : TmGenProp env (.cons u ts) m)
    (hbc' : tmBindClosed (tmInst 0 n m) = true) (hgp' : TmGenProp env ts (tmInst 0 n m))
    (ρ : M.Valuation (toHolCtx θ ts)) :
    genPropSem env henv M (tmInst 0 n m) θ ts hctx hbc' hgp' ρ ↔
      genPropSem env henv M m θ (.cons u ts) (plainCtx_cons hu hctx) hbc_m hgp_m
        (M.extend ρ (M.denote (toHolTmSem env henv θ defaultArgs ts hctx n u hbc_n hn) ρ)) := by
  have h := genPropSem_tmInst_pre henv M m n θ .nil ts hu hctx (plainCtx_cons hu hctx) hctx
    hbc_n hn hbc_m hgp_m hbc' hgp' ρ
  have hval : @Eq (M.Valuation (toHolCtx θ (.cons u ts)))
      (Soundness.substVal M
        (instSubstSem θ u ts (toHolTmSem env henv θ defaultArgs ts hctx n u hbc_n hn) .nil) ρ)
      (M.extend ρ (M.denote (toHolTmSem env henv θ defaultArgs ts hctx n u hbc_n hn) ρ)) := by
    funext τ v; cases v <;> rfl
  rw [hval] at h
  exact h

private theorem denote_prop_heq (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} (hΓ : Γ₁ = Γ₂)
    {t₁ : Formula RawMegConst Γ₁} {t₂ : Formula RawMegConst Γ₂} (ht : HEq t₁ t₂)
    {ρ₁ : M.Valuation Γ₁} {ρ₂ : M.Valuation Γ₂}
    (hρ : @HEq (M.Valuation Γ₁) ρ₁ (M.Valuation Γ₂) ρ₂) :
    (M.denote t₁ ρ₁).down ↔ (M.denote t₂ ρ₂).down := by
  subst hΓ
  have ht' : t₁ = t₂ := eq_of_heq ht
  have hρ' : @Eq (M.Valuation Γ₁) ρ₁ ρ₂ := eq_of_heq hρ
  rw [ht', hρ']

private theorem extend_heq (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {σ₁ σ₂ : Ty UNat} (hΓ : Γ₁ = Γ₂) (hσ : σ₁ = σ₂)
    {ρ₁ : M.Valuation Γ₁} {ρ₂ : M.Valuation Γ₂}
    (hρ : @HEq (M.Valuation Γ₁) ρ₁ (M.Valuation Γ₂) ρ₂)
    {x₁ : Ty.denote M.Carrier σ₁} {x₂ : Ty.denote M.Carrier σ₂} (hx : HEq x₁ x₂) :
    @HEq (M.Valuation (σ₁ :: Γ₁)) (M.extend ρ₁ x₁) (M.Valuation (σ₂ :: Γ₂)) (M.extend ρ₂ x₂) := by
  subst hΓ; subst hσ
  have hρ' : @Eq (M.Valuation Γ₁) ρ₁ ρ₂ := eq_of_heq hρ
  have hx' : x₁ = x₂ := eq_of_heq hx
  rw [hρ', hx']

private theorem cast_adm_heq (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    {σ₁ σ₂ : Ty UNat} (hσ : σ₁ = σ₂) (x : Ty.denote M.Carrier σ₁) :
    M.adm σ₂ (hσ ▸ x) ↔ M.adm σ₁ x := by
  cases hσ; exact Iff.rfl

private theorem cast_val_heq (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    {σ₁ σ₂ : Ty UNat} (hσ : σ₁ = σ₂) (x : Ty.denote M.Carrier σ₁) :
    HEq (hσ ▸ x) x := by
  cases hσ; rfl

theorem genPropSem_tmTInst {env : TermEnv} (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    (d : Nat) {u : Tp} (hu : tpPlainShape u = true)
    (m : Tm) (θ : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts)
    (hbc : tmBindClosed m = true) (hgp : TmGenProp env ts m)
    (hbc' : tmBindClosed (tmTInst d u m) = true)
    (hgp' : TmGenProp env (tpsTInstFn d u ts) (tmTInst d u m))
    (ρ₁ : M.Valuation (toHolCtx θ (tpsTInstFn d u ts)))
    (ρ₂ : M.Valuation (toHolCtx (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) ts))
    (hρ : @HEq (M.Valuation (toHolCtx θ (tpsTInstFn d u ts))) ρ₁
               (M.Valuation (toHolCtx (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) ts)) ρ₂) :
    genPropSem env henv M (tmTInst d u m) θ (tpsTInstFn d u ts) (plainCtx_tinst hu hctx) hbc' hgp' ρ₁ ↔
      genPropSem env henv M m (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) ts hctx hbc hgp ρ₂ := by
  induction m generalizing d θ ts with
  | typeAll b ih =>
    simp only [tmTInst] at hbc' hgp' ⊢
    simp only [genPropSem]
    have hbc_parts : tmFv b = 0 ∧ tmBindClosed b = true := by
      simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
    have hbc'_parts : tmFv (tmTInst (d + 1) u b) = 0 ∧ tmBindClosed (tmTInst (d + 1) u b) = true := by
      simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc'
    refine forall_congr' (fun τ => ?_)
    have hdrop : tDrop 0 (d + 1) (tCons τ θ) = tDrop 0 d θ := by
      funext k; simp [tDrop, tCons]
    have hstep := ih (d + 1) (tCons τ θ) plainCtx_nil hbc_parts.2 (tmGenProp_inv_typeAll hgp)
      hbc'_parts.2 (tmGenProp_inv_typeAll hgp') (emptyVal M.Carrier) (emptyVal M.Carrier) HEq.rfl
    rw [hdrop, tInsert_succ_tCons] at hstep
    exact hstep
  | imp p q ihp ihq =>
    simp only [tmTInst] at hbc' hgp' ⊢
    simp only [genPropSem]
    exact imp_congr (ihp d θ hctx _ _ _ _ ρ₁ ρ₂ hρ) (ihq d θ hctx _ _ _ _ ρ₁ ρ₂ hρ)
  | all a b ihb =>
    simp only [tmTInst] at hbc' hgp' ⊢
    simp only [genPropSem]
    have ha := (tmGenProp_inv_all hgp).1
    have hσ : toHolTp θ defaultArgs (tpInst d u a) =
        toHolTp (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) defaultArgs a :=
      toHolTp_tpInst d hu θ defaultArgs a
    have hΓ := toHolCtx_tinst d hu θ ts
    constructor <;> intro h x hx
    · let x' : Ty.denote M.Carrier (toHolTp θ defaultArgs (tpInst d u a)) := hσ.symm ▸ x
      have hx' : M.adm _ x' := (cast_adm_heq M hσ.symm x).mpr hx
      have hheq : HEq x' x := cast_val_heq M hσ.symm x
      exact (ihb d θ (plainCtx_cons ha hctx) hbc (tmGenProp_inv_all hgp).2 hbc' (tmGenProp_inv_all hgp').2
        (M.extend ρ₁ x') (M.extend ρ₂ x) (extend_heq M hΓ hσ hρ hheq)).mp (h x' hx')
    · let x' : Ty.denote M.Carrier (toHolTp (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) defaultArgs a) := hσ ▸ x
      have hx' : M.adm _ x' := (cast_adm_heq M hσ x).mpr hx
      have hheq : HEq x x' := (cast_val_heq M hσ x).symm
      exact (ihb d θ (plainCtx_cons ha hctx) hbc (tmGenProp_inv_all hgp).2 hbc' (tmGenProp_inv_all hgp').2
        (M.extend ρ₁ x) (M.extend ρ₂ x') (extend_heq M hΓ hσ hρ hheq)).mpr (h x' hx')
  | db _ | prim _ | named _ | app _ _ | typeApp _ _ =>
    cases hgp with
    | ofInfer hi =>
      cases hgp' with
      | ofInfer hi' =>
        have htr := toHolTmSem_tmTInst henv d hu θ defaultArgs hctx _ .prop hbc hi hbc' hi'
        exact denote_prop_heq M (toHolCtx_tinst d hu θ ts) htr hρ
  | lam _ _ | typeLam _ => cases hgp with | ofInfer hi => cases hi

theorem genPropSem_tmTInst0 {env : TermEnv} (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    {u : Tp} (hu : tpPlainShape u = true)
    (b : Tm) (θ : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts)
    (hbc_b : tmBindClosed b = true) (hgp_b : TmGenProp env .nil b)
    (hbc' : tmBindClosed (tmTInst 0 u b) = true) (hgp' : TmGenProp env ts (tmTInst 0 u b))
    (ρ : M.Valuation (toHolCtx θ ts)) :
    genPropSem env henv M (tmTInst 0 u b) θ ts hctx hbc' hgp' ρ ↔
      genPropSem env henv M b (tCons (toHolTp θ defaultArgs u) θ) .nil plainCtx_nil
        hbc_b hgp_b (emptyVal M.Carrier) := by
  have hfv_b : tmFv b = 0 := by have := tmGenProp_fv_le hgp_b; simp [tpsLenFn] at this; omega
  have hfv_r : tmFv (tmTInst 0 u b) = 0 := by simp [hfv_b]
  have hgp0' : TmGenProp env .nil (tmTInst 0 u b) := tmGenProp_tinst henv hu hgp_b
  rw [genPropSem_weakenNil henv M (tmTInst 0 u b) θ hctx hfv_r hbc' hgp' hgp0' ρ]
  have h := genPropSem_tmTInst henv M 0 hu b θ plainCtx_nil hbc_b hgp_b hbc' hgp0'
    (emptyVal M.Carrier) (emptyVal M.Carrier) HEq.rfl
  rw [tDrop_zero_zero, tInsert_zero] at h
  exact h

/-- `TmDeltaTT` preserves `genPropSem` in any model satisfying all definition equations. -/
theorem tmDeltaTT_genPropSem {env : TermEnv} (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst) (hM : ModelSatisfiesDefs env henv M)
    (θ : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts) {m d : Tm}
    (hd : TmDeltaTT env.tt m d)
    (hbc : tmBindClosed m = true) (hgp : TmGenProp env ts m)
    (hbc' : tmBindClosed d = true) (hgp' : TmGenProp env ts d)
    (ρ : M.Valuation (toHolCtx θ ts)) :
    genPropSem env henv M m θ ts hctx hbc hgp ρ ↔
      genPropSem env henv M d θ ts hctx hbc' hgp' ρ := by
  induction m generalizing θ ts d with
  | typeAll b ih =>
    cases hd with
    | typeAll hdb =>
      simp only [genPropSem]
      exact forall_congr' (fun τ => ih (tCons τ θ) plainCtx_nil hdb _ _ _ _ (emptyVal M.Carrier))
  | imp p q ihp ihq =>
    cases hd with
    | imp hdp hdq =>
      simp only [genPropSem]
      exact imp_congr (ihp θ hctx hdp _ _ _ _ ρ) (ihq θ hctx hdq _ _ _ _ ρ)
  | all a b ihb =>
    cases hd with
    | all hdb =>
      simp only [genPropSem]
      have ha := (tmGenProp_inv_all hgp).1
      exact forall_congr' (fun x => imp_congr Iff.rfl (ihb θ (plainCtx_cons ha hctx) hdb _ _ _ _ (M.extend ρ x)))
  | db _ | prim _ | named _ | app _ _ | typeApp _ _ =>
    cases hgp with
    | ofInfer hi =>
      have hi' := tmDeltaTT_preserves_plainInfer henv hd hi
      have heq_rhs : genPropSem env henv M d θ ts hctx hbc' hgp' ρ ↔
          (M.denote (toHolTmSem env henv θ defaultArgs ts hctx d .prop hbc' hi') ρ).down :=
        genPropSem_ofInfer henv M d θ hctx hbc' hi' hgp' ρ
      rw [heq_rhs]
      exact Iff.of_eq (congrArg ULift.down (tmDeltaTT_denote henv M hM θ defaultArgs hctx hd hbc hi hbc' hi' ρ))
  | lam _ _ | typeLam _ => cases hgp with | ofInfer hi => cases hi

/-- `TmNf` preserves `genPropSem` in ANY Henkin model `M`. -/
theorem tmNf_genPropSem {env : TermEnv} (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    (θ : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts) {m r : Tm}
    (hnf : TmNf m r)
    (hbc : tmBindClosed m = true) (hgp : TmGenProp env ts m)
    (hbc' : tmBindClosed r = true) (hgp' : TmGenProp env ts r)
    (ρ : M.Valuation (toHolCtx θ ts)) :
    genPropSem env henv M m θ ts hctx hbc hgp ρ ↔
      genPropSem env henv M r θ ts hctx hbc' hgp' ρ := by
  induction m generalizing θ ts r with
  | typeAll b ih =>
    cases hnf with
    | typeAll hnb =>
      simp only [genPropSem]
      exact forall_congr' (fun τ => ih (tCons τ θ) plainCtx_nil hnb _ _ _ _ (emptyVal M.Carrier))
  | imp p q ihp ihq =>
    cases hnf with
    | imp hnp hnq =>
      simp only [genPropSem]
      exact imp_congr (ihp θ hctx hnp _ _ _ _ ρ) (ihq θ hctx hnq _ _ _ _ ρ)
  | all a b ihb =>
    cases hnf with
    | all hnb =>
      simp only [genPropSem]
      have ha := (tmGenProp_inv_all hgp).1
      exact forall_congr' (fun x => imp_congr Iff.rfl (ihb θ (plainCtx_cons ha hctx) hnb _ _ _ _ (M.extend ρ x)))
  | db _ | prim _ | named _ | app _ _ | typeApp _ _ =>
    cases hgp with
    | ofInfer hi =>
      have hi' := tmNf_preserves_plainInfer henv hnf hbc hi
      have heq_rhs : genPropSem env henv M r θ ts hctx hbc' hgp' ρ ↔
          (M.denote (toHolTmSem env henv θ defaultArgs ts hctx r .prop hbc' hi') ρ).down :=
        genPropSem_ofInfer henv M r θ hctx hbc' hi' hgp' ρ
      rw [heq_rhs]
      exact Iff.of_eq (congrArg ULift.down (tmNf_denote henv M θ defaultArgs hctx hnf hbc hi hbc' hi' ρ))
  | lam _ _ | typeLam _ => cases hgp with | ofInfer hi => cases hi

/-- `TmNormTT` (delta expansion followed by beta-eta normalization) preserves `genPropSem`. -/
theorem tmNormTT_genPropSem {env : TermEnv} (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst) (hM : ModelSatisfiesDefs env henv M)
    (θ : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts) {m r : Tm}
    (hnorm : TmNormTT env.tt m r)
    (hbc : tmBindClosed m = true) (hgp : TmGenProp env ts m)
    (hbc' : tmBindClosed r = true) (hgp' : TmGenProp env ts r)
    (ρ : M.Valuation (toHolCtx θ ts)) :
    genPropSem env henv M m θ ts hctx hbc hgp ρ ↔
      genPropSem env henv M r θ ts hctx hbc' hgp' ρ := by
  cases hnorm with
  | mk hd hnf =>
    have hd_bc := tmDeltaTT_bindClosed henv.closedProtDefs hd hbc
    have hd_gp := tmDeltaTT_preserves_genProp henv hd hgp
    exact (tmDeltaTT_genPropSem henv M hM θ hctx hd hbc hgp hd_bc hd_gp ρ).trans
      (tmNf_genPropSem henv M θ hctx hnf hd_bc hd_gp hbc' hgp' ρ)

/-! ## Section 3: Proof Soundness Restricted to Actually Cited Knowns -/

/-- Satisfaction of a context hypothesis list `hs : TmList` at valuation `ρ`. -/
def SatisfiesTmList (env : TermEnv) (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    (θ : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts)
    (hs : TmList) (hhs_bc : tmsBindClosed hs = true) (hhs_gp : TmsGenProps env ts hs)
    (ρ : M.Valuation (toHolCtx θ ts)) : Prop :=
  ∀ (i : Nat) (h : Tm) (hnth : tmsNthFn hs i = some h),
    genPropSem env henv M h θ ts hctx (tmsBindClosed_nth hhs_bc hnth) (tmsGenProps_nth hhs_gp hnth) ρ

/-- **Proof Soundness (`PfRefIdx`) restricted to `pfKnowns e`:**
Every proposition `q` derived by `PfRefIdx env kt (.ctx d ts hs) e q` is true in any
full-domain model `M` satisfying `env`'s definition equations and every known cited in `pfKnowns e`,
at every valuation satisfying `hs`. -/
theorem pfRefIdx_sem_sound_used {env : TermEnv} (henv : WellTypedEnv env)
    {kt : KnownTrie} (hkt : WellFormedKnowns env kt)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    (hfull : ∀ τ x, M.adm τ x) (hdefs : ModelSatisfiesDefs env henv M)
    {d : UNat} {ts : TpList} {hs : TmList} {e : Pf} {q : Tm}
    (hctx : PlainCtx ts)
    (hhs_bc : tmsBindClosed hs = true) (hhs_gp : TmsGenProps env ts hs)
    (he_prot : pfProt e = true)
    (hknowns : ∀ n p (hprot : tmProt p = true) (hprop : TmIsPropEnv env .z .nil p),
      n ∈ pfKnowns e → ktGetFn kt n = .known p → PropHolds env henv M p hprot hprop)
    (href : PfRefIdx env kt (.ctx d ts hs) e q) :
    ∃ (hq_bc : tmBindClosed q = true) (hq_gp : TmGenProp env ts q),
      ∀ (θ : Nat → Ty UNat) (ρ : M.Valuation (toHolCtx θ ts)),
        SatisfiesTmList env henv M θ hctx hs hhs_bc hhs_gp ρ →
        genPropSem env henv M q θ ts hctx hq_bc hq_gp ρ := by
  generalize hc : Ctx.ctx d ts hs = c at href
  induction href generalizing d ts hs with
  | hyp hnth =>
    cases hc
    have hfn := tmsNth_iff.mp hnth
    refine ⟨tmsBindClosed_nth hhs_bc hfn, tmsGenProps_nth hhs_gp hfn, fun θ ρ hsat => ?_⟩
    exact hsat _ _ hfn
  | @known _ n p q0 hget hnorm =>
    cases hc
    have hgetFn : ktGetFn kt n = .known p := (ktGet_iff.mp hget).symm
    obtain ⟨hp_prot, hp_prop⟩ := hkt n p hgetFn
    have hp_bc := tmBindClosed_of_prot hp_prot
    have hp_gp0 := tmGenProp_of_isPropEnv hp_prop
    have hp_gp : TmGenProp env ts p := tmGenProp_append (ts1 := .nil) (ts2 := ts) hp_gp0
    have hp_fv0 : tmFv p = 0 := by have := tmGenProp_fv_le hp_gp0; simp [tpsLenFn] at this; omega
    have hq_bc : tmBindClosed q0 = true := by
      cases hnorm with | mk hd hnf => exact (tmNf_props hnf (tmDeltaTT_bindClosed henv.closedProtDefs hd hp_bc)).1
    have hq_gp : TmGenProp env ts q0 := by
      cases hnorm with
      | mk hd hnf =>
        exact tmNf_preserves_genProp henv hnf (tmDeltaTT_bindClosed henv.closedProtDefs hd hp_bc)
          (tmDeltaTT_preserves_genProp henv hd hp_gp)
    refine ⟨hq_bc, hq_gp, fun θ ρ _ => ?_⟩
    have hp_holds : genPropSem env henv M p θ .nil plainCtx_nil hp_bc hp_gp0 (emptyVal M.Carrier) :=
      hknowns n p hp_prot hp_prop (by simp [pfKnowns]) hgetFn θ
    have hp_ts : genPropSem env henv M p θ ts hctx hp_bc hp_gp ρ :=
      (genPropSem_weakenNil henv M p θ hctx hp_fv0 hp_bc hp_gp hp_gp0 ρ).mpr hp_holds
    exact (tmNormTT_genPropSem henv M hdefs θ hctx hnorm hp_bc hp_gp hq_bc hq_gp ρ).mp hp_ts
  | @termApp d0 ts0 hs0 e0 m a b m2 i r _ hm hdm hinst hnorm ih =>
    cases hc
    simp only [pfProt, Bool.and_eq_true] at he_prot
    obtain ⟨hall_bc, hall_gp, he_sem⟩ := ih hctx hhs_bc hhs_gp he_prot.1 hknowns rfl
    have hab := tmGenProp_inv_all hall_gp
    have hm_bc := tmBindClosed_of_prot he_prot.2
    have hm_inf := tmPlainInfer_of_inferEnv hm
    have hm2_bc := tmDeltaTT_bindClosed henv.closedProtDefs hdm hm_bc
    have hm2_inf := tmDeltaTT_preserves_plainInfer henv hdm hm_inf
    have hi_eq : i = tmInst 0 m2 b := tmInst_iff.mp hinst
    subst hi_eq
    have hi_bc : tmBindClosed (tmInst 0 m2 b) = true := tmBindClosed_inst hm2_bc hall_bc
    have hi_gp : TmGenProp env ts0 (tmInst 0 m2 b) := tmGenProp_inst0 hm2_inf hall_bc hab.2
    have hr_bc : tmBindClosed r = true := by
      cases hnorm with | mk hd hnf => exact (tmNf_props hnf (tmDeltaTT_bindClosed henv.closedProtDefs hd hi_bc)).1
    have hr_gp : TmGenProp env ts0 r := by
      cases hnorm with
      | mk hd hnf =>
        exact tmNf_preserves_genProp henv hnf (tmDeltaTT_bindClosed henv.closedProtDefs hd hi_bc)
          (tmDeltaTT_preserves_genProp henv hd hi_gp)
    refine ⟨hr_bc, hr_gp, fun θ ρ hsat => ?_⟩
    have hall_holds := he_sem θ ρ hsat
    have hb_holds := hall_holds
      (M.denote (toHolTmSem env henv θ defaultArgs ts0 hctx m2 a hm2_bc hm2_inf) ρ)
      (hfull _ _)
    have hi_holds : genPropSem env henv M (tmInst 0 m2 b) θ ts0 hctx hi_bc hi_gp ρ :=
      (genPropSem_tmInst0 henv M b m2 θ hctx hab.1 hm2_bc hm2_inf hall_bc hab.2 hi_bc hi_gp ρ).mpr hb_holds
    exact (tmNormTT_genPropSem henv M hdefs θ hctx hnorm hi_bc hi_gp hr_bc hr_gp ρ).mp hi_holds
  | @proofApp c0 e0 f0 p q0 _ _ ihe ihf =>
    cases hc
    simp only [pfProt, Bool.and_eq_true] at he_prot
    have hk_e : ∀ n pn (hprot : tmProt pn = true) (hprop : TmIsPropEnv env .z .nil pn),
        n ∈ pfKnowns e0 → ktGetFn kt n = .known pn → PropHolds env henv M pn hprot hprop :=
      fun n pn hpr hpp hmem => hknowns n pn hpr hpp (by simp [pfKnowns, hmem])
    have hk_f : ∀ n pn (hprot : tmProt pn = true) (hprop : TmIsPropEnv env .z .nil pn),
        n ∈ pfKnowns f0 → ktGetFn kt n = .known pn → PropHolds env henv M pn hprot hprop :=
      fun n pn hpr hpp hmem => hknowns n pn hpr hpp (by simp [pfKnowns, hmem])
    obtain ⟨himp_bc, himp_gp, he_sem⟩ := ihe hctx hhs_bc hhs_gp he_prot.1 hk_e rfl
    obtain ⟨hp_bc, hp_gp, hf_sem⟩ := ihf hctx hhs_bc hhs_gp he_prot.2 hk_f rfl
    have hpq := tmGenProp_inv_imp himp_gp
    simp only [tmBindClosed, Bool.and_eq_true] at himp_bc
    refine ⟨himp_bc.2, hpq.2, fun θ ρ hsat => ?_⟩
    exact (he_sem θ ρ hsat) (hf_sem θ ρ hsat)
  | @termLam d0 ts0 hs0 hs2 a e0 b hp hsh _ ih =>
    cases hc
    have ha := tpPlainShape_of_TpPlain hp
    have hhs2_eq := tmsShift1_iff.mp hsh
    subst hhs2_eq
    obtain ⟨hb_bc, hb_gp, he_sem⟩ := ih (plainCtx_cons ha hctx)
      (tmsBindClosed_shift1 hhs_bc) (tmsGenProps_shift1 hhs_gp) he_prot hknowns rfl
    refine ⟨hb_bc, .all ha hb_gp, fun θ ρ hsat x _ => ?_⟩
    apply he_sem θ (M.extend ρ x)
    intro i h hnth
    obtain ⟨h_orig, h0, heq⟩ := tmsNthFn_shift1_iff.mp hnth
    subst heq
    exact (genPropSem_tmShift01 henv M h_orig θ ha hctx
      (tmsBindClosed_nth hhs_bc h0) (tmsGenProps_nth hhs_gp h0) _ _ ρ x).mpr (hsat i h_orig h0)
  | @proofLam d0 ts0 hs0 p p2 q0 e0 hp hnorm _ ih =>
    cases hc
    simp only [pfProt, Bool.and_eq_true] at he_prot
    have hp_bc := tmBindClosed_of_prot he_prot.1
    have hp_gp : TmGenProp env ts0 p := .ofInfer (tmPlainInfer_of_inferEnv hp)
    have hp2_bc : tmBindClosed p2 = true := by
      cases hnorm with | mk hd hnf => exact (tmNf_props hnf (tmDeltaTT_bindClosed henv.closedProtDefs hd hp_bc)).1
    have hp2_gp : TmGenProp env ts0 p2 := by
      cases hnorm with
      | mk hd hnf =>
        exact tmNf_preserves_genProp henv hnf (tmDeltaTT_bindClosed henv.closedProtDefs hd hp_bc)
          (tmDeltaTT_preserves_genProp henv hd hp_gp)
    have hhs'_bc : tmsBindClosed (.cons p2 hs0) = true := by
      simp only [tmsBindClosed, Bool.and_eq_true]; exact ⟨hp2_bc, hhs_bc⟩
    obtain ⟨hq_bc, hq_gp, he_sem⟩ := ih hctx hhs'_bc ⟨hp2_gp, hhs_gp⟩ he_prot.2 hknowns rfl
    refine ⟨by simp [tmBindClosed, hp2_bc, hq_bc], .imp hp2_gp hq_gp, fun θ ρ hsat hp2_holds => ?_⟩
    apply he_sem θ ρ
    intro i h hnth
    cases i with
    | zero =>
      simp only [tmsNthFn, Option.some.injEq] at hnth
      subst hnth; exact hp2_holds
    | succ j => exact hsat j h hnth
  | @typeApp d0 ts0 hs0 e0 a b r hpl _ htinst ih =>
    cases hc
    have ha := tpPlainShape_of_TpPlain hpl
    obtain ⟨htall_bc, htall_gp, he_sem⟩ := ih hctx hhs_bc hhs_gp he_prot hknowns rfl
    have hbc_parts : tmFv b = 0 ∧ tmBindClosed b = true := by
      simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using htall_bc
    have hb_gp := tmGenProp_inv_typeAll htall_gp
    have hr_eq : r = tmTInst 0 a b := tmTInst_iff.mp htinst
    subst hr_eq
    have hr_bc : tmBindClosed (tmTInst 0 a b) = true := by rw [tmBindClosed_tinst]; exact hbc_parts.2
    have hr_gp : TmGenProp env ts0 (tmTInst 0 a b) :=
      tmGenProp_append (ts1 := .nil) (ts2 := ts0) (tmGenProp_tinst henv ha hb_gp)
    refine ⟨hr_bc, hr_gp, fun θ ρ hsat => ?_⟩
    have hall_holds := he_sem θ ρ hsat (toHolTp θ defaultArgs a)
    exact (genPropSem_tmTInst0 henv M ha b θ hctx hbc_parts.2 hb_gp hr_bc hr_gp ρ).mpr hall_holds
  | @typeLam d0 e0 q0 _ ih =>
    cases hc
    obtain ⟨hq_bc, hq_gp, he_sem⟩ := ih plainCtx_nil rfl (by simp [TmsGenProps]) he_prot hknowns rfl
    have hfv0 : tmFv q0 = 0 := by have := tmGenProp_fv_le hq_gp; simp [tpsLenFn] at this; omega
    refine ⟨by simp [tmBindClosed, hfv0, hq_bc], .typeAll hq_gp, fun θ _ _ τ => ?_⟩
    exact he_sem (tCons τ θ) (emptyVal M.Carrier) (fun i h hnth => by cases i <;> simp [tmsNthFn] at hnth)

/-- Soundness of `ThmCheckIdx` restricted to `pfKnowns e`. -/
theorem thmCheckIdx_sem_sound_used {env : TermEnv} (henv : WellTypedEnv env)
    {kt : KnownTrie} (hkt : WellFormedKnowns env kt)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    (hfull : ∀ τ x, M.adm τ x) (hdefs : ModelSatisfiesDefs env henv M)
    {p : Tm} {e : Pf}
    (hknowns : ∀ n pn (hprot : tmProt pn = true) (hprop : TmIsPropEnv env .z .nil pn),
      n ∈ pfKnowns e → ktGetFn kt n = .known pn → PropHolds env henv M pn hprot hprop)
    (hchk : ThmCheckIdx env kt p e) :
    PropHolds env henv M p hchk.1 hchk.2.2.1 := by
  obtain ⟨hp_prot, he_prot, hp_isprop, q, hnorm, href⟩ := hchk
  obtain ⟨hq_bc, hq_gp, hq_sem⟩ :=
    pfRefIdx_sem_sound_used henv hkt M hfull hdefs plainCtx_nil rfl (by simp [TmsGenProps]) he_prot hknowns href
  intro θ
  have hq_holds := hq_sem θ (emptyVal M.Carrier) (fun i h hnth => by cases i <;> simp [tmsNthFn] at hnth)
  exact (tmNormTT_genPropSem henv M hdefs θ plainCtx_nil hnorm
    (tmBindClosed_of_prot hp_prot) (tmGenProp_of_isPropEnv hp_isprop) hq_bc hq_gp (emptyVal M.Carrier)).mpr hq_holds

/-- Soundness of `ThmCheckLazy` (for any `DefAcyclic` environment!) restricted to `pfKnowns e`. -/
theorem thmCheckLazy_sem_sound_used {env : TermEnv} (henv : WellTypedEnv env)
    {kt : KnownTrie} (hkt : WellFormedKnowns env kt) (hacyc : DefAcyclic env.tt)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    (hfull : ∀ τ x, M.adm τ x) (hdefs : ModelSatisfiesDefs env henv M)
    {p : Tm} {e : Pf}
    (hknowns : ∀ n pn (hprot : tmProt pn = true) (hprop : TmIsPropEnv env .z .nil pn),
      n ∈ pfKnowns e → ktGetFn kt n = .known pn → PropHolds env henv M pn hprot hprop)
    (hlazy : ThmCheckLazy env kt p e) :
    PropHolds env henv M p hlazy.1 hlazy.2.2.1 :=
  thmCheckIdx_sem_sound_used henv hkt M hfull hdefs hknowns
    (thmCheckLazy_refines_thmCheck_of_defAcyclic henv hkt hacyc hlazy)

/-! ## Section 4: Dependency-Relative Semantic Soundness (`EntrySoundRel`, `DepsResolve`) -/

/-- Truth of a named entry `n` in `kt` (if present). -/
def KnownEntryHolds (env : TermEnv) (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst) (kt : KnownTrieMeta) (n : Name) : Prop :=
  ∀ p (hprot : tmProt p = true) (hprop : TmIsPropEnv env .z .nil p),
    ktGetEntryFn kt n = .known p → PropHolds env henv M p hprot hprop

/-- Every admitted `ka.axiom` and every currently-open `ka.hole` of `kt` is true in `M`. -/
def AxiomsAndOpenHolesHold (env : TermEnv) (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst) (kt : KnownTrieMeta) : Prop :=
  ∀ n p d (hprot : tmProt p = true) (hprop : TmIsPropEnv env .z .nil p),
    (ktGetMetaFn kt n = .entry p .axiom_ d ∨ ktGetMetaFn kt n = .entry p .hole d) →
    PropHolds env henv M p hprot hprop

/-- A theory has no admitted axioms and no currently-open holes. -/
def NoAxiomsOrOpenHoles (kt : KnownTrieMeta) : Prop :=
  ∀ n p d, ktGetMetaFn kt n ≠ .entry p .axiom_ d ∧ ktGetMetaFn kt n ≠ .entry p .hole d

theorem axiomsAndOpenHolesHold_of_none {env : TermEnv} (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst) {kt : KnownTrieMeta}
    (hnone : NoAxiomsOrOpenHoles kt) :
    AxiomsAndOpenHolesHold env henv M kt := by
  intro n p d _ _ h
  rcases h with h | h
  · exact absurd h (hnone n p d).1
  · exact absurd h (hnone n p d).2

/-- All axioms and holes recorded in `d : Deps` hold in `M`. -/
def DepsHold (env : TermEnv) (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst) (kt : KnownTrieMeta) (d : Deps) : Prop :=
  (∀ a, nsHasFn d.axioms a = true → KnownEntryHolds env henv M kt a) ∧
  (∀ h, nsHasFn d.holes h = true → KnownEntryHolds env henv M kt h)

/-- Dependency-conditional soundness invariant on `kt`: for every entry `(n, p, auth, d)`,
if all axioms and holes listed in `d` hold in `M`, then `n` holds in `M`. -/
def EntrySoundRel (env : TermEnv) (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst) (kt : KnownTrieMeta) : Prop :=
  ∀ n p auth d, ktGetMetaFn kt n = .entry p auth d →
    DepsHold env henv M kt d → KnownEntryHolds env henv M kt n

theorem entrySoundRel_nil (env : TermEnv) (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst) :
    EntrySoundRel env henv M .nil := fun _ _ _ _ h => by cases h

-- Mutual semantic soundness of `NsResolve` / `NsResolveHere` / `DepsResolve`:
-- if all resolved axioms and holes in `res` hold in `M`, then all unresolved entries
-- in the input `hs` / `d` also hold in `M`!
mutual
  theorem nsResolve_sem_sound {env : TermEnv} (henv : WellTypedEnv env)
      (M : HenkinModel.{0, 0, w} UNat RawMegConst) {root : KnownTrieMeta}
      (hwf : KnownMetaWF root) (hsound : EntrySoundRel env henv M root)
      {cur : KnownTrieMeta} {hs : NameSet} {res : Deps}
      (hres : NsResolve root cur hs res)
      (pfx : Name → Name)
      (hsub : ∀ k, ktGetMetaFn cur k = ktGetMetaFn root (pfx k))
      (hhold : DepsHold env henv M root res) :
      ∀ k, nsHasFn hs k = true → KnownEntryHolds env henv M root (pfx k) := by
    match hres with
    | .nil => intro k hk; simp [nsHasFn] at hk
    | .ktNil =>
      intro k hk
      have hcur : ktGetMetaFn .nil k = ktGetMetaFn root (pfx k) := hsub k
      intro p hprot hprop he
      have hmeta := ktGetMetaFn_of_getEntry_known he
      rcases hmeta with ⟨_, _, hm⟩
      rw [hm] at hcur; cases hcur
    | .node (b := b) (d0 := d0) (dl := dl) (dr := dr) hhere hl hr =>
      have hhold0 : DepsHold env henv M root d0 :=
        ⟨fun a ha => hhold.1 a (by simp [depsUnionFn, nsHasFn_union, ha]),
         fun h hh => hhold.2 h (by simp [depsUnionFn, nsHasFn_union, hh])⟩
      have hhold_l : DepsHold env henv M root dl :=
        ⟨fun a ha => hhold.1 a (by simp [depsUnionFn, nsHasFn_union, ha]),
         fun h hh => hhold.2 h (by simp [depsUnionFn, nsHasFn_union, hh])⟩
      have hhold_r : DepsHold env henv M root dr :=
        ⟨fun a ha => hhold.1 a (by simp [depsUnionFn, nsHasFn_union, ha]),
         fun h hh => hhold.2 h (by simp [depsUnionFn, nsHasFn_union, hh])⟩
      intro k hk
      cases k with
      | nil =>
        have hb : b = .t := by cases b <;> simp [nsHasFn] at hk ⊢
        exact nsResolveHere_sem_sound henv M hwf hsound hhere hb (pfx .nil) (hsub .nil) hhold0
      | o k' =>
        exact nsResolve_sem_sound henv M hwf hsound hl (fun x => pfx (.o x))
          (fun x => hsub (.o x)) hhold_l k' (by cases b <;> exact hk)
      | i k' =>
        exact nsResolve_sem_sound henv M hwf hsound hr (fun x => pfx (.i x))
          (fun x => hsub (.i x)) hhold_r k' (by cases b <;> exact hk)

  theorem nsResolveHere_sem_sound {env : TermEnv} (henv : WellTypedEnv env)
      (M : HenkinModel.{0, 0, w} UNat RawMegConst) {root : KnownTrieMeta}
      (hwf : KnownMetaWF root) (hsound : EntrySoundRel env henv M root)
      {b : MBool} {e : KnownEntry} {auth : KnownAuth} {d res : Deps}
      (hhere : NsResolveHere root b e auth d res) (hb : b = .t)
      (name : Name) (hroot : ktEntryMetaFn e auth d = ktGetMetaFn root name)
      (hhold : DepsHold env henv M root res) :
      KnownEntryHolds env henv M root name := by
    match hhere with
    | .f => cases hb
    | .absent =>
      intro p _ _ he
      obtain ⟨_, _, hm⟩ := ktGetMetaFn_of_getEntry_known he
      rw [hm] at hroot; cases hroot
    | .axiom_ (p := p) =>
      have hget : ktGetMetaFn root name = .entry p .axiom_ d := hroot.symm
      have hd := hwf.axiom_deps name p d hget
      subst hd
      exact hhold.1 name (by simp [nsHasFn_single])
    | .hole (p := p) =>
      have hget : ktGetMetaFn root name = .entry p .hole d := hroot.symm
      have hd := hwf.hole_deps name p d hget
      subst hd
      exact hhold.2 name (by simp [nsHasFn_single])
    | .thm (p := p) hdep =>
      have hget : ktGetMetaFn root name = .entry p .thm d := hroot.symm
      have hd_hold := depsResolve_sem_sound henv M hwf hsound hdep hhold
      exact hsound name p .thm d hget hd_hold

  theorem depsResolve_sem_sound {env : TermEnv} (henv : WellTypedEnv env)
      (M : HenkinModel.{0, 0, w} UNat RawMegConst) {root : KnownTrieMeta}
      (hwf : KnownMetaWF root) (hsound : EntrySoundRel env henv M root)
      {d res : Deps} (hdep : DepsResolve root d res)
      (hhold : DepsHold env henv M root res) :
      DepsHold env henv M root d := by
    match hdep with
    | .empty => exact hhold
    | @DepsResolve.node _ axs _ _ _ axs2 hs2 hns =>
      have hhold_ns : DepsHold env henv M root ⟨axs2, hs2⟩ :=
        ⟨fun a ha => hhold.1 a (by simp [nsHasFn_union, ha]), hhold.2⟩
      exact ⟨fun a ha => hhold.1 a (by simp [nsHasFn_union, ha]),
             fun h hh => nsResolve_sem_sound henv M hwf hsound hns id (fun _ => rfl) hhold_ns h hh⟩
end

/-- **Unwinding `EntrySoundRel` via `ThmDepAcyclic`:**
If `KnownMetaWF kt`, `ThmDepAcyclic kt`, `EntrySoundRel env henv M kt`, and every
admitted `ka.axiom` and open `ka.hole` holds in `M`, then EVERY known entry in `kt`
(including all admitted theorems and filled holes!) holds in `M`! -/
theorem known_holds_of_axiomsAndOpenHoles {env : TermEnv} (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst) {kt : KnownTrieMeta}
    (hwf : KnownMetaWF kt) (hacyc : ThmDepAcyclic kt)
    (hsound : EntrySoundRel env henv M kt)
    (haxh : AxiomsAndOpenHolesHold env henv M kt) :
    ∀ n, KnownEntryHolds env henv M kt n := by
  intro n
  induction hacyc n with
  | intro n _ ih =>
    intro p hprot hprop he
    obtain ⟨auth, d, hget⟩ := ktGetMetaFn_of_getEntry_known he
    cases auth with
    | axiom_ => exact haxh n p d hprot hprop (Or.inl hget)
    | hole => exact haxh n p d hprot hprop (Or.inr hget)
    | thm =>
      refine hsound n p .thm d hget ⟨?_, ?_⟩ p hprot hprop he
      · intro a ha p_a hpr_a hpp_a he_a
        obtain ⟨pa, da, hga⟩ := hwf.thm_axioms n p d a hget ha
        have hpeq : pa = p_a := by
          have := ktGetEntryFn_of_getMeta_entry hga; rw [he_a] at this; cases this; rfl
        subst hpeq
        exact haxh a pa da hpr_a hpp_a (Or.inl hga)
      · intro h hh
        exact ih h ⟨p, d, hget, hh⟩

/-- **Reachability Induction for `EntrySoundRel`:**
Every reachable theory `T` satisfies `EntrySoundRel T.te henv M T.kt` in EVERY full-domain
model `M` satisfying the definition equations of `T.te`! -/
theorem fullReachableThy_entrySoundRel {ps : Prims} {rs : Names} {T : FullIdxThy}
    (hps : PrimsClosed ps) (hreach : FullReachableThy ps rs T) :
    ∀ (henv : WellTypedEnv T.te) (M : HenkinModel.{0, 0, w} UNat RawMegConst),
      (∀ τ x, M.adm τ x) → ModelSatisfiesDefs T.te henv M →
      EntrySoundRel T.te henv M T.kt := by
  induction hreach with
  | empty =>
    intro henv M _ _; exact entrySoundRel_nil _ henv M
  | @step T₁ T₂ hreach₁ hstep ih =>
    have hinv₁ := fullReachableThy_invariants hps hreach₁
    obtain ⟨henv₁, hkt₁, hdef₁, hmwf₁, hdep₁⟩ := hinv₁
    intro henv₂ M hfull hM₂
    cases hstep with
    | selectParamNew _ _ | selectParamSame _ _ | selectKnownNew _ | selectKnownSame _ =>
      exact ih henv₁ M hfull hM₂
    | @admitParam n a hfresh _ _ =>
      let te₂ : TermEnv := { T₁.te with tt := ttPutFn T₁.te.tt n (.param a) T₁.nseq }
      have habs : ttGetFn T₁.te.tt n = .absent := hfresh.2
      have hext : EnvExtends T₁.te te₂ :=
        { ps_eq := rfl
          named_preserved := fun k e₁ ty hg hi => by
            have hne : n ≠ k := fun heq => by subst heq; rw [habs] at hg; cases hg; cases hi
            exact ⟨e₁, by rw [ttGetFn_ttPutFn_ne _ hne]; exact hg, hi⟩ }
      have hdefs_pres : ∀ k ty b, ttGetFn T₁.te.tt k = .defn ty b → ttGetFn te₂.tt k = .defn ty b := by
        intro k ty b hg
        have hne : n ≠ k := fun heq => by subst heq; rw [habs] at hg; cases hg
        rw [ttGetFn_ttPutFn_ne _ hne]; exact hg
      have hM₁ : ModelSatisfiesDefs T₁.te henv₁ M :=
        modelSatisfiesDefs_mono hext hdefs_pres henv₁ henv₂ hM₂
      have hs₁ := ih henv₁ M hfull hM₁
      have hmono : ∀ k e, ttGetFn T₁.te.tt k = e → e ≠ .absent →
          ttGetFn te₂.tt k = e := fun k e hg hne => by
        have hkn : n ≠ k := fun heq => by subst heq; rw [habs] at hg; exact hne hg.symm
        rw [ttGetFn_ttPutFn_ne _ hkn]; exact hg
      intro k p auth d hget hdhold p' hprot hprop he
      have hpeq : p' = p := by
        have := ktGetEntryFn_of_getMeta_entry hget; rw [he] at this; cases this; rfl
      subst hpeq
      have hprop₁ : TmIsPropEnv T₁.te .z .nil p' := (hkt₁ k p' (by rw [← ktGetEntryFn_eq_erase]; exact he)).2
      have hdhold₁ : DepsHold T₁.te henv₁ M T₁.kt d :=
        ⟨fun a ha pa hpr hpp hea =>
           (propHolds_envExtends hext henv₁ henv₂ M hpr hpp (tmIsPropEnv_mono_tt hmono hpp)).mpr
             (hdhold.1 a ha pa hpr (tmIsPropEnv_mono_tt hmono hpp) hea),
         fun h hh ph hpr hpp heh =>
           (propHolds_envExtends hext henv₁ henv₂ M hpr hpp (tmIsPropEnv_mono_tt hmono hpp)).mpr
             (hdhold.2 h hh ph hpr (tmIsPropEnv_mono_tt hmono hpp) heh)⟩
      exact (propHolds_envExtends hext henv₁ henv₂ M hprot hprop₁ hprop).mp
        (hs₁ k p' auth d hget hdhold₁ p' hprot hprop₁ he)
    | @admitDef n a b hfresh _ _ _ _ =>
      let te₂ : TermEnv := { T₁.te with tt := ttPutFn T₁.te.tt n (.defn a b) T₁.nseq }
      have habs : ttGetFn T₁.te.tt n = .absent := hfresh.2
      have hext : EnvExtends T₁.te te₂ :=
        { ps_eq := rfl
          named_preserved := fun k e₁ ty hg hi => by
            have hne : n ≠ k := fun heq => by subst heq; rw [habs] at hg; cases hg; cases hi
            exact ⟨e₁, by rw [ttGetFn_ttPutFn_ne _ hne]; exact hg, hi⟩ }
      have hdefs_pres : ∀ k ty body, ttGetFn T₁.te.tt k = .defn ty body → ttGetFn te₂.tt k = .defn ty body := by
        intro k ty body hg
        have hne : n ≠ k := fun heq => by subst heq; rw [habs] at hg; cases hg
        rw [ttGetFn_ttPutFn_ne _ hne]; exact hg
      have hM₁ : ModelSatisfiesDefs T₁.te henv₁ M :=
        modelSatisfiesDefs_mono hext hdefs_pres henv₁ henv₂ hM₂
      have hs₁ := ih henv₁ M hfull hM₁
      have hmono : ∀ k e, ttGetFn T₁.te.tt k = e → e ≠ .absent →
          ttGetFn te₂.tt k = e := fun k e hg hne => by
        have hkn : n ≠ k := fun heq => by subst heq; rw [habs] at hg; exact hne hg.symm
        rw [ttGetFn_ttPutFn_ne _ hkn]; exact hg
      intro k p auth d hget hdhold p' hprot hprop he
      have hpeq : p' = p := by
        have := ktGetEntryFn_of_getMeta_entry hget; rw [he] at this; cases this; rfl
      subst hpeq
      have hprop₁ : TmIsPropEnv T₁.te .z .nil p' := (hkt₁ k p' (by rw [← ktGetEntryFn_eq_erase]; exact he)).2
      have hdhold₁ : DepsHold T₁.te henv₁ M T₁.kt d :=
        ⟨fun a ha pa hpr hpp hea =>
           (propHolds_envExtends hext henv₁ henv₂ M hpr hpp (tmIsPropEnv_mono_tt hmono hpp)).mpr
             (hdhold.1 a ha pa hpr (tmIsPropEnv_mono_tt hmono hpp) hea),
         fun h hh ph hpr hpp heh =>
           (propHolds_envExtends hext henv₁ henv₂ M hpr hpp (tmIsPropEnv_mono_tt hmono hpp)).mpr
             (hdhold.2 h hh ph hpr (tmIsPropEnv_mono_tt hmono hpp) heh)⟩
      exact (propHolds_envExtends hext henv₁ henv₂ M hprot hprop₁ hprop).mp
        (hs₁ k p' auth d hget hdhold₁ p' hprot hprop₁ he)
    | @admitDefRealizeAcyclic n a b _ hparam _ _ _ _ _ =>
      -- Crucial: every model of `T₂` (where `n := b`) is ALREADY a valid model of `T₁`
      -- (where `n` was `.param a`)!
      let te₂ : TermEnv := { T₁.te with tt := ttPutFn T₁.te.tt n (.defn a b) T₁.nseq }
      have hext : EnvExtends T₁.te te₂ :=
        { ps_eq := rfl
          named_preserved := fun k e₁ ty hg hi => by
            by_cases hk : k = n
            · subst hk
              rw [hparam] at hg; cases hg; cases hi
              exact ⟨.defn a b, ttGetFn_ttPutFn_eq _ k (.defn a b) _, .defn⟩
            · exact ⟨e₁, by rw [ttGetFn_ttPutFn_ne _ (Ne.symm hk)]; exact hg, hi⟩ }
      have hdefs_pres : ∀ k ty body, ttGetFn T₁.te.tt k = .defn ty body → ttGetFn te₂.tt k = .defn ty body := by
        intro k ty body hg
        have hne : n ≠ k := fun heq => by subst heq; rw [hparam] at hg; cases hg
        rw [ttGetFn_ttPutFn_ne _ hne]; exact hg
      have hM₁ : ModelSatisfiesDefs T₁.te henv₁ M :=
        modelSatisfiesDefs_mono hext hdefs_pres henv₁ henv₂ hM₂
      have hs₁ := ih henv₁ M hfull hM₁
      intro k p auth d hget hdhold p' hprot hprop he
      have hpeq : p' = p := by
        have := ktGetEntryFn_of_getMeta_entry hget; rw [he] at this; cases this; rfl
      subst hpeq
      have hprop₁ : TmIsPropEnv T₁.te .z .nil p' := (hkt₁ k p' (by rw [← ktGetEntryFn_eq_erase]; exact he)).2
      have hdhold₁ : DepsHold T₁.te henv₁ M T₁.kt d :=
        ⟨fun a' ha pa hpr hpp hea =>
           (propHolds_envExtends hext henv₁ henv₂ M hpr hpp (tmIsPropEnv_realize hparam hpp)).mpr
             (hdhold.1 a' ha pa hpr (tmIsPropEnv_realize hparam hpp) hea),
         fun h hh ph hpr hpp heh =>
           (propHolds_envExtends hext henv₁ henv₂ M hpr hpp (tmIsPropEnv_realize hparam hpp)).mpr
             (hdhold.2 h hh ph hpr (tmIsPropEnv_realize hparam hpp) heh)⟩
      exact (propHolds_envExtends hext henv₁ henv₂ M hprot hprop₁ hprop).mp
        (hs₁ k p' auth d hget hdhold₁ p' hprot hprop₁ he)
    | @admitAxiom n p hfresh _ _ _ =>
      have hs₁ := ih henv₁ M hfull hM₂
      intro k pk auth d hget hdhold p' hprot hprop he
      by_cases hk : k = n
      · subst hk
        rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
        exact hdhold.1 k (by simp [nsHasFn_single]) p' hprot hprop he
      · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hk)] at hget
        rw [ktGetEntryFn_ktPutMetaFn_ne _ (Ne.symm hk)] at he
        have hdhold₁ : DepsHold T₁.te henv₁ M T₁.kt d :=
          ⟨fun a ha pa hpr hpp hea => by
             have hne : n ≠ a := fun heq => by subst heq; rw [hfresh.2] at hea; cases hea
             exact hdhold.1 a ha pa hpr hpp (by rw [ktGetEntryFn_ktPutMetaFn_ne _ hne]; exact hea),
           fun h hh ph hpr hpp heh => by
             have hne : n ≠ h := fun heq => by subst heq; rw [hfresh.2] at heh; cases heh
             exact hdhold.2 h hh ph hpr hpp (by rw [ktGetEntryFn_ktPutMetaFn_ne _ hne]; exact heh)⟩
        exact hs₁ k pk auth d hget hdhold₁ p' hprot hprop he
    | @admitHole n p hfresh _ _ =>
      have hs₁ := ih henv₁ M hfull hM₂
      intro k pk auth d hget hdhold p' hprot hprop he
      by_cases hk : k = n
      · subst hk
        rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
        exact hdhold.2 k (by simp [nsHasFn_single]) p' hprot hprop he
      · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hk)] at hget
        rw [ktGetEntryFn_ktPutMetaFn_ne _ (Ne.symm hk)] at he
        have hdhold₁ : DepsHold T₁.te henv₁ M T₁.kt d :=
          ⟨fun a ha pa hpr hpp hea => by
             have hne : n ≠ a := fun heq => by subst heq; rw [hfresh.2] at hea; cases hea
             exact hdhold.1 a ha pa hpr hpp (by rw [ktGetEntryFn_ktPutMetaFn_ne _ hne]; exact hea),
           fun h hh ph hpr hpp heh => by
             have hne : n ≠ h := fun heq => by subst heq; rw [hfresh.2] at heh; cases heh
             exact hdhold.2 h hh ph hpr hpp (by rw [ktGetEntryFn_ktPutMetaFn_ne _ hne]; exact heh)⟩
        exact hs₁ k pk auth d hget hdhold₁ p' hprot hprop he
    | @fillHole n p e d0 d1 axs hs hhole hlazy hpfdeps hresolve _ =>
      have hs₁ := ih henv₁ M hfull hM₂
      -- Notice: `fillHole` does NOT change `ktGetEntryFn` at ANY name!
      have hentry_eq : ∀ x, ktGetEntryFn (ktPutMetaFn T₁.kt n (.known p) .thm ⟨axs, hs⟩) x = ktGetEntryFn T₁.kt x := by
        intro x
        by_cases hx : x = n
        · subst hx
          rw [ktGetEntryFn_ktPutMetaFn_eq, ktGetEntryFn_of_getMeta_entry hhole]
        · rw [ktGetEntryFn_ktPutMetaFn_ne _ (Ne.symm hx)]
      intro k pk auth d hget hdhold p' hprot hprop he
      have hdhold₁ : DepsHold T₁.te henv₁ M T₁.kt d :=
        ⟨fun a ha pa hpr hpp hea => hdhold.1 a ha pa hpr hpp (by rw [hentry_eq]; exact hea),
         fun h hh ph hpr hpp heh => hdhold.2 h hh ph hpr hpp (by rw [hentry_eq]; exact heh)⟩
      by_cases hk : k = n
      · subst hk
        rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
        rw [ktGetEntryFn_ktPutMetaFn_eq] at he; cases he
        have hd1_hold : DepsHold T₁.te henv₁ M T₁.kt d1 :=
          depsResolve_sem_sound henv₁ M hmwf₁ hs₁ hresolve hdhold₁
        have hknowns : ∀ m pm (hpr : tmProt pm = true) (hpp : TmIsPropEnv T₁.te .z .nil pm),
            m ∈ pfKnowns e → ktGetFn T₁.kt.erase m = .known pm → PropHolds T₁.te henv₁ M pm hpr hpp := by
          intro m pm hpr hpp hmem hgetm
          obtain ⟨pm', authm, dm, hgm, ha_sub, hh_sub⟩ := pfDeps_contains_known hpfdeps m hmem
          have hdm_hold : DepsHold T₁.te henv₁ M T₁.kt dm :=
            ⟨fun a ha => hd1_hold.1 a (ha_sub a ha), fun h hh => hd1_hold.2 h (hh_sub h hh)⟩
          exact hs₁ m pm' authm dm hgm hdm_hold pm hpr hpp (by rw [ktGetEntryFn_eq_erase]; exact hgetm)
        exact thmCheckLazy_sem_sound_used henv₁ hkt₁ hdef₁ M hfull hM₂ hknowns hlazy
      · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hk)] at hget
        rw [hentry_eq] at he
        exact hs₁ k pk auth d hget hdhold₁ p' hprot hprop he
    | @admitThm n p e d1 d2 hfresh hlazy hpfdeps hresolve =>
      have hs₁ := ih henv₁ M hfull hM₂
      intro k pk auth d hget hdhold p' hprot hprop he
      have hdhold₁ : DepsHold T₁.te henv₁ M T₁.kt d :=
        ⟨fun a ha pa hpr hpp hea => by
           have hne : n ≠ a := fun heq => by subst heq; rw [hfresh.2] at hea; cases hea
           exact hdhold.1 a ha pa hpr hpp (by rw [ktGetEntryFn_ktPutMetaFn_ne _ hne]; exact hea),
         fun h hh ph hpr hpp heh => by
           have hne : n ≠ h := fun heq => by subst heq; rw [hfresh.2] at heh; cases heh
           exact hdhold.2 h hh ph hpr hpp (by rw [ktGetEntryFn_ktPutMetaFn_ne _ hne]; exact heh)⟩
      by_cases hk : k = n
      · subst hk
        rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
        rw [ktGetEntryFn_ktPutMetaFn_eq] at he; cases he
        have hd1_hold : DepsHold T₁.te henv₁ M T₁.kt d1 :=
          depsResolve_sem_sound henv₁ M hmwf₁ hs₁ hresolve hdhold₁
        have hknowns : ∀ m pm (hpr : tmProt pm = true) (hpp : TmIsPropEnv T₁.te .z .nil pm),
            m ∈ pfKnowns e → ktGetFn T₁.kt.erase m = .known pm → PropHolds T₁.te henv₁ M pm hpr hpp := by
          intro m pm hpr hpp hmem hgetm
          obtain ⟨pm', authm, dm, hgm, ha_sub, hh_sub⟩ := pfDeps_contains_known hpfdeps m hmem
          have hdm_hold : DepsHold T₁.te henv₁ M T₁.kt dm :=
            ⟨fun a ha => hd1_hold.1 a (ha_sub a ha), fun h hh => hd1_hold.2 h (hh_sub h hh)⟩
          exact hs₁ m pm' authm dm hgm hdm_hold pm hpr hpp (by rw [ktGetEntryFn_eq_erase]; exact hgetm)
        exact thmCheckLazy_sem_sound_used henv₁ hkt₁ hdef₁ M hfull hM₂ hknowns hlazy
      · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hk)] at hget
        rw [ktGetEntryFn_ktPutMetaFn_ne _ (Ne.symm hk)] at he
        exact hs₁ k pk auth d hget hdhold₁ p' hprot hprop he

/-! ## Section 5: Headline Kernel Soundness & Consistency Theorems -/

/-- **Headline Theorem 1A (Semantic Soundness of `ThmCheckLazy` in the Constructed Model):**
For EVERY theory `T` reachable from `FullIdxThy.empty ps rs` (with `PrimsClosed ps`) by any
sequence of exact kernel admission steps (including acyclic realizations and hole fills), and
ANY interpretation `I : EnvInterpretation T.te` assigning nonempty carriers to base types and
values of the right types to primitives and unrealized parameters:

In the **constructed** standard HOL model `M := buildModel henv hdef I` (where every definition
automatically has the denotation of its body), if every admitted `ka.axiom` and every open
`ka.hole` of `T.kt` holds in `M`, then every proposition `p` accepted by `ThmCheckLazy` holds
in `M` (for all type instantiations). -/
theorem kernel_semantic_soundness {ps : Prims} {rs : Names} {T : FullIdxThy}
    (hps : PrimsClosed ps) (hreach : FullReachableThy ps rs T)
    (I : EnvInterpretation.{w} T.te)
    {p : Tm} {e : Pf} (hlazy : ThmCheckLazy T.te T.kt.erase p e) :
    let hinv := fullReachableThy_invariants hps hreach
    let M := buildModel hinv.1 hinv.2.2.1 I
    AxiomsAndOpenHolesHold T.te hinv.1 M T.kt →
      PropHolds T.te hinv.1 M p hlazy.1 hlazy.2.2.1 := by
  intro hinv M haxh
  have hfull := buildModel_fullDomains hinv.1 hinv.2.2.1 I
  have hdefs := buildModel_satisfiesDefs hinv.1 hinv.2.2.1 I
  have hsound := fullReachableThy_entrySoundRel hps hreach hinv.1 M hfull hdefs
  have hall := known_holds_of_axiomsAndOpenHoles hinv.1 M hinv.2.2.2.1 hinv.2.2.2.2 hsound haxh
  exact thmCheckLazy_sem_sound_used hinv.1 hinv.2.1 hinv.2.2.1 M hfull hdefs
    (fun n pn hpr hpp _ hget => hall n pn hpr hpp (by rw [ktGetEntryFn_eq_erase]; exact hget))
    hlazy

/-- **Headline Theorem 1B (Semantic Soundness of `ThmCheckIdx` in the Constructed Model):**
Same guarantee for the reference theorem checker `ThmCheckIdx`. -/
theorem kernel_semantic_soundness_idx {ps : Prims} {rs : Names} {T : FullIdxThy}
    (hps : PrimsClosed ps) (hreach : FullReachableThy ps rs T)
    (I : EnvInterpretation.{w} T.te)
    {p : Tm} {e : Pf} (hidx : ThmCheckIdx T.te T.kt.erase p e) :
    let hinv := fullReachableThy_invariants hps hreach
    let M := buildModel hinv.1 hinv.2.2.1 I
    AxiomsAndOpenHolesHold T.te hinv.1 M T.kt →
      PropHolds T.te hinv.1 M p hidx.1 hidx.2.2.1 := by
  intro hinv M haxh
  have hfull := buildModel_fullDomains hinv.1 hinv.2.2.1 I
  have hdefs := buildModel_satisfiesDefs hinv.1 hinv.2.2.1 I
  have hsound := fullReachableThy_entrySoundRel hps hreach hinv.1 M hfull hdefs
  have hall := known_holds_of_axiomsAndOpenHoles hinv.1 M hinv.2.2.2.1 hinv.2.2.2.2 hsound haxh
  exact thmCheckIdx_sem_sound_used hinv.1 hinv.2.1 M hfull hdefs
    (fun n pn hpr hpp _ hget => hall n pn hpr hpp (by rw [ktGetEntryFn_eq_erase]; exact hget))
    hidx

/-- **Headline Theorem 1C (Semantic Soundness of Every Admitted Known in `T.kt`):**
Every theorem and every filled hole stored in `T.kt` holds in the constructed model `M`
whenever all admitted axioms and currently-open holes hold in `M`. -/
theorem kernel_semantic_soundness_known {ps : Prims} {rs : Names} {T : FullIdxThy}
    (hps : PrimsClosed ps) (hreach : FullReachableThy ps rs T)
    (I : EnvInterpretation.{w} T.te) :
    let hinv := fullReachableThy_invariants hps hreach
    let M := buildModel hinv.1 hinv.2.2.1 I
    AxiomsAndOpenHolesHold T.te hinv.1 M T.kt →
      ∀ n, KnownEntryHolds T.te hinv.1 M T.kt n := by
  intro hinv M haxh
  have hfull := buildModel_fullDomains hinv.1 hinv.2.2.1 I
  have hdefs := buildModel_satisfiesDefs hinv.1 hinv.2.2.1 I
  have hsound := fullReachableThy_entrySoundRel hps hreach hinv.1 M hfull hdefs
  exact known_holds_of_axiomsAndOpenHoles hinv.1 M hinv.2.2.2.1 hinv.2.2.2.2 hsound haxh

/-- Canonical encoding of falsity `∀ p : prop, p` in Megalodon syntax. -/
def falseStmt : Tm := .all .prop (.db .z)

/-- **Headline Theorem 2A (Consistency of the Lazy Megalodon Kernel — No Proof of `False`):**
For EVERY theory `T` reachable from `FullIdxThy.empty ps rs` (with `PrimsClosed ps`) that
contains no admitted axioms and no open holes (`NoAxiomsOrOpenHoles T.kt`), NO proof `e` of
`∀ p : prop, p` is accepted by `ThmCheckLazy`. -/
theorem kernel_not_provable_falsity {ps : Prims} {rs : Names} {T : FullIdxThy}
    (hps : PrimsClosed ps) (hreach : FullReachableThy ps rs T)
    (hnone : NoAxiomsOrOpenHoles T.kt) :
    ¬ ∃ e : Pf, ThmCheckLazy T.te T.kt.erase falseStmt e := by
  rintro ⟨e, hlazy⟩
  have hinv := fullReachableThy_invariants hps hreach
  let M := buildModel hinv.1 hinv.2.2.1 (canonicalInterp T.te)
  have hholds := kernel_semantic_soundness hps hreach (canonicalInterp T.te) hlazy
    (axiomsAndOpenHolesHold_of_none hinv.1 M hnone)
  exact not_closedPropHolds_falseProp T.te hinv.1 M _ _ hholds

/-- **Headline Theorem 2B (Consistency of the Reference Megalodon Kernel — No Proof of `False`):**
Same consistency guarantee for the reference checker `ThmCheckIdx`. -/
theorem kernel_not_provable_falsity_idx {ps : Prims} {rs : Names} {T : FullIdxThy}
    (hps : PrimsClosed ps) (hreach : FullReachableThy ps rs T)
    (hnone : NoAxiomsOrOpenHoles T.kt) :
    ¬ ∃ e : Pf, ThmCheckIdx T.te T.kt.erase falseStmt e := by
  rintro ⟨e, hidx⟩
  have hinv := fullReachableThy_invariants hps hreach
  let M := buildModel hinv.1 hinv.2.2.1 (canonicalInterp T.te)
  have hholds := kernel_semantic_soundness_idx hps hreach (canonicalInterp T.te) hidx
    (axiomsAndOpenHolesHold_of_none hinv.1 M hnone)
  exact not_closedPropHolds_falseProp T.te hinv.1 M _ _ hholds

/-! ## Section 6: Positive & Negative End-to-End Controls -/

namespace Controls

private def nY : Name := .o .nil
private def nX : Name := .i .nil
private def nD : Name := .o (.o .nil)
private def nH : Name := .i (.o .nil)
def nT : Name := .i (.i .nil)

/-- **Positive End-to-End Control:**
Construct a reachable theory exercising:
1. `selectParamNew` + `admitParam` (`Y : prop`, `X : prop`);
2. `admitDef` (`D : prop := X`);
3. `admitDefRealizeAcyclic` (`X := Y` — out-of-order acyclic realization of a parameter
   already mentioned by earlier definition `D`);
4. `admitHole` (`H : D -> Y`);
5. `admitThm` (`T : D -> Y` proved from `H`);
6. `fillHole` (fills `H` with `fun h : D => h`, using `D ≡ X ≡ Y`, zero remaining open holes!).

Then `kernel_semantic_soundness_known` establishes truth of `T` in every constructed model
`buildModel ... I`, AND `kernel_not_provable_falsity` proves `False` is unprovable in the
resulting theory! -/
theorem full_pipeline_sound_and_consistent :
    ∃ (T : FullIdxThy) (hreach : FullReachableThy .nil .nil T),
      NoAxiomsOrOpenHoles T.kt ∧
      (¬ ∃ e : Pf, ThmCheckLazy T.te T.kt.erase falseStmt e) ∧
      (∀ (I : EnvInterpretation.{0} T.te),
        let hinv := fullReachableThy_invariants primsClosed_nil hreach
        let M := buildModel hinv.1 hinv.2.2.1 I
        KnownEntryHolds T.te hinv.1 M T.kt nT) := by
  let T0 := FullIdxThy.empty .nil .nil
  let T0a := { T0 with sp := stPutFn T0.sp nY (.param .prop) }
  let T0b := { T0a with sp := stPutFn T0a.sp nX (.param .prop) }
  let T1 : FullIdxThy :=
    { T0b with
      te := { T0b.te with tt := ttPutFn T0b.te.tt nY (.param .prop) T0b.nseq }
      nseq := .s T0b.nseq }
  let T2 : FullIdxThy :=
    { T1 with
      te := { T1.te with tt := ttPutFn T1.te.tt nX (.param .prop) T1.nseq }
      nseq := .s T1.nseq }
  let T3 : FullIdxThy :=
    { T2 with
      te := { T2.te with tt := ttPutFn T2.te.tt nD (.defn .prop (.named nX)) T2.nseq }
      nseq := .s T2.nseq }
  let T4 : FullIdxThy :=
    { T3 with
      te := { T3.te with tt := ttPutFn T3.te.tt nX (.defn .prop (.named nY)) T3.nseq }
      nseq := .s T3.nseq }
  let stmt : Tm := .imp (.named nD) (.named nY)
  let T5 : FullIdxThy :=
    { T4 with
      nseq := .s T4.nseq
      kt := ktPutMetaFn T4.kt nH (.known stmt) .hole ⟨.nil, nsSingleFn nH⟩ }
  let T6 : FullIdxThy :=
    { T5 with
      nseq := .s T5.nseq
      kt := ktPutMetaFn T5.kt nT (.known stmt) .thm ⟨.nil, nsSingleFn nH⟩ }
  let T7 : FullIdxThy :=
    { T6 with
      nseq := .s T6.nseq
      kt := ktPutMetaFn T6.kt nH (.known stmt) .thm depsEmpty }
  -- Steps 1–3: params, def D := X, acyclic realization X := Y
  have hS1 : FullAdmitStep T0 T0a := .selectParamNew .prop rfl
  have hS2 : FullAdmitStep T0a T0b := .selectParamNew .prop (by decide)
  have hPY : FullAdmitStep T0b T1 := .admitParam ⟨rfl, rfl⟩ .prop (by decide)
  have hPX : FullAdmitStep T1 T2 := .admitParam ⟨rfl, by decide⟩ .prop (by decide)
  have hgetX2 : ttGetFn T2.te.tt nX = .param .prop := by decide
  have hD : FullAdmitStep T2 T3 :=
    .admitDef ⟨rfl, by decide⟩ .prop rfl .named (.named (ttGet_iff.mpr hgetX2.symm) .param)
  have hgetX3 : ttGetFn T3.te.tt nX = .param .prop := by decide
  have hgetY3 : ttGetFn T3.te.tt nY = .param .prop := by decide
  have hnoReach : ¬ DefReachesTm T3.te.tt nX (.named nY) := by
    rintro ⟨k, hk, hrt⟩
    have hkeq : k = nY := by simp only [tmMentions, beq_iff_eq] at hk; exact hk.symm
    subst hkeq
    cases hrt with
    | tail _ hstep =>
      rcases hstep with ⟨a, b, hget, _⟩
      rw [hgetY3] at hget; cases hget
  have hReal : FullAdmitStep T3 T4 :=
    .admitDefRealizeAcyclic
      (fun h => by have := h.2; rw [hgetX3] at this; cases this)
      hgetX3 .prop rfl .named (.named (ttGet_iff.mpr hgetY3.symm) .param) hnoReach
  -- Step 4: admit hole H : D -> Y
  have hgetD4 : ttGetFn T4.te.tt nD = .defn .prop (.named nX) := by decide
  have hgetY4 : ttGetFn T4.te.tt nY = .param .prop := by decide
  have hInfD4 : TmInferEnv T4.te .z .nil (.named nD) .prop :=
    .named (ttGet_iff.mpr hgetD4.symm) .defn
  have hInfY4 : TmInferEnv T4.te .z .nil (.named nY) .prop :=
    .named (ttGet_iff.mpr hgetY4.symm) .param
  have hStmt4 : TmIsPropEnv T4.te .z .nil stmt := .imp (.imp hInfD4 hInfY4)
  have hHole : FullAdmitStep T4 T5 := .admitHole ⟨rfl, rfl⟩ rfl hStmt4
  -- Step 5: admit theorem T : D -> Y proved by `Pf.known nH`
  have hgetH5 : ktGetMetaFn T5.kt nH = .entry stmt .hole ⟨.nil, nsSingleFn nH⟩ := by decide
  have hLazyT : ThmCheckLazy T5.te T5.kt.erase stmt (.known nH) :=
    ⟨rfl, rfl, hStmt4, stmt,
     .known (ktGet_iff.mpr (by rw [← ktGetEntryFn_eq_erase]; exact (ktGetEntryFn_of_getMeta_entry hgetH5).symm)),
     .mk (tmEq_iff.mpr rfl) .eq⟩
  have hPfDepsT : PfDeps T5.kt (.known nH) ⟨.nil, nsSingleFn nH⟩ := .known hgetH5
  have hResT : DepsResolve T5.kt ⟨.nil, nsSingleFn nH⟩ ⟨.nil, nsSingleFn nH⟩ := by
    refine .node ?_
    -- `nH = .i (.o .nil)`, `T5.kt` has `.node .absent ... .nil (.node .absent ... (.node (.known stmt) .hole ... .nil .nil) .nil)`
    exact .node .f .nil (.node .f (.node .hole .nil .nil) .nil)
  have hThm : FullAdmitStep T5 T6 := .admitThm ⟨rfl, by decide⟩ hLazyT hPfDepsT hResT
  -- Step 6: fill hole H with `fun h : D => h`, using `conv.lazy(D, Y) = bool.t` via `D -> X -> Y`!
  have hgetH6 : ktGetMetaFn T6.kt nH = .entry stmt .hole ⟨.nil, nsSingleFn nH⟩ := by decide
  have hrankD6 : ttGetRankedFn T6.te.tt nD = .defn (.s (.s .z)) .prop (.named nX) := by decide
  have hrankX6 : ttGetRankedFn T6.te.tt nX = .defn (.s (.s (.s .z))) .prop (.named nY) := by decide
  have hrankY6 : ttGetRankedFn T6.te.tt nY = .param .prop := by decide
  have hConvDY : ConvLazy T6.te.tt (.named nD) (.named nY) .t := by
    refine .mk (tmEq_iff.mpr (by decide)) (.ne (.mk .named) (.mk .named) .named .named (.neuNeu ?_))
    refine .mk (tmEq_iff.mpr (by decide)) (.f (.named (ttGetRanked_iff.mpr hrankD6.symm))
      (.named (ttGetRanked_iff.mpr hrankY6.symm)) ?_)
    refine .dp .named .named (.neuNeu (.mk (tmEq_iff.mpr (by decide))
      (.f (.named (ttGetRanked_iff.mpr hrankX6.symm)) (.named (ttGetRanked_iff.mpr hrankY6.symm))
        (.dp .named .named (.neuNeu (.mk (tmEq_iff.mpr rfl) (.t (.mk (spEq_iff.mpr rfl) .eq) .t)))))))
  have hConvStmt : ConvLazy T6.te.tt (.imp (.named nD) (.named nD)) stmt .t :=
    .mk (tmEq_iff.mpr (by decide)) (.ne (.mk .imp) (.mk .imp) .imp .imp
      (.impImp (.mk (tmEq_iff.mpr rfl) .eq) (.t hConvDY)))
  let hFillPf : Pf := .proofLam (.named nD) (.hyp .z)
  have hLazyFill : ThmCheckLazy T6.te T6.kt.erase stmt hFillPf :=
    ⟨rfl, rfl, hStmt4, .imp (.named nD) (.named nD), .proofLam hInfD4 (.hyp .z), hConvStmt⟩
  have hFill : FullAdmitStep T6 T7 :=
    .fillHole hgetH6 hLazyFill (.proofLam .hyp) .empty rfl
  have hReach7 : FullReachableThy .nil .nil T7 :=
    .step (.step (.step (.step (.step (.step (.step (.step (.step .empty hS1) hS2) hPY) hPX) hD) hReal) hHole) hThm) hFill
  have hNoAxH : NoAxiomsOrOpenHoles T7.kt := by
    have hkt4 : T4.kt = .nil := rfl
    have hkt7 : T7.kt = ktPutMetaFn (ktPutMetaFn (ktPutMetaFn .nil nH (.known stmt) .hole ⟨.nil, nsSingleFn nH⟩)
        nT (.known stmt) .thm ⟨.nil, nsSingleFn nH⟩) nH (.known stmt) .thm depsEmpty := by
      simp [T7, T6, T5, hkt4]
    intro k pk dk
    rw [hkt7]
    cases k with
    | nil => simp [nH, nT, ktPutMetaFn, ktGetMetaFn, ktEntryMetaFn]
    | o _ => simp [nH, nT, ktPutMetaFn, ktGetMetaFn]
    | i k1 =>
      cases k1 with
      | nil => simp [nH, nT, ktPutMetaFn, ktGetMetaFn, ktEntryMetaFn]
      | o k2 =>
        cases k2 with
        | nil => simp [nH, nT, ktPutMetaFn, ktGetMetaFn, ktEntryMetaFn]
        | o _ => simp [nH, nT, ktPutMetaFn, ktGetMetaFn]
        | i _ => simp [nH, nT, ktPutMetaFn, ktGetMetaFn]
      | i k2 =>
        cases k2 with
        | nil => simp [nH, nT, ktPutMetaFn, ktGetMetaFn, ktEntryMetaFn]
        | o _ => simp [nH, nT, ktPutMetaFn, ktGetMetaFn]
        | i _ => simp [nH, nT, ktPutMetaFn, ktGetMetaFn]
  refine ⟨T7, hReach7, hNoAxH, kernel_not_provable_falsity primsClosed_nil hReach7 hNoAxH, ?_⟩
  intro I
  exact kernel_semantic_soundness_known primsClosed_nil hReach7 I
    (axiomsAndOpenHolesHold_of_none _ _ hNoAxH) nT

end Controls

/-! ## Axiom Audit on Every Headline Theorem -/

#print axioms tmDeltaTT_denote
#print axioms tmNf_denote
#print axioms tmNormTT_genPropSem
#print axioms pfRefIdx_sem_sound_used
#print axioms thmCheckLazy_sem_sound_used
#print axioms depsResolve_sem_sound
#print axioms fullReachableThy_entrySoundRel
#print axioms kernel_semantic_soundness
#print axioms kernel_semantic_soundness_idx
#print axioms kernel_semantic_soundness_known
#print axioms kernel_not_provable_falsity
#print axioms kernel_not_provable_falsity_idx
#print axioms Controls.full_pipeline_sound_and_consistent
#print axioms KernelExactAdmission.Controls.two_def_realization_cycle_refused

end Mettapedia.Languages.Megalodon.KernelSemanticSoundness
