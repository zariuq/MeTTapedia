module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelConversion

/-!
# Typing and Rewrite-Rule Checking Soundness for `DeduktiKernel.tcalc`

Proves soundness of Parts 2 and 3 of `DeduktiKernel.tcalc`:

* **Part 2a (`13` rules):** `sort-axiom`, `prod-rule`, `visible`, `head-inj`, `head-definable`.
* **Part 2b (`12` rules):** unconditional syntactic elaboration (`typing_elab_sound`) and
  Church-style typing soundness (`typing_sound_inst`) parameterized by a conversion lifting
  callback, specialized to:
  1. empty equation context (`typing_sound_noE`, zero `BetaNormalizing`, zero `SortDisjoint`),
  2. first-order open equation context (`typing_sound_open_noLam`, zero `BetaNormalizing`), and
  3. general domain-free / higher-order equation context (`typing_sound_betaWN`).
* **Part 3 (`36` rules):** `pat-ok` / `pats-ok`, `infer-lhs-sp` / `check-pat`, `solve-eqs` /
  `solve-one` (collecting exact per-rule `cancelledStaticHeads`, `cancelledInjHeads`,
  `usedPiInj`, `hasCrossSortAssign`, `emptySub`), and `check-pctx` / `in-rule-scope` /
  `check-rule` / `check-rule-group`.

All proofs are sorry-free and axiom-free (only standard Lean axioms).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelTyping

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Theory
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelRules
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelHelpers
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelStruct
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelConversion
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFTyping
  (Sig Decl sigT lookupType lookupBody lift subst subst0 Ctx ctxLookup)
open Mettapedia.GSLT.LanguageDef.LFProfile (Profile ProductRule Subsumed)
open Mettapedia.GSLT.LanguageDef.LFContextualBetaEta (Context)
open Mettapedia.GSLT.Dedukti
open Mettapedia.Logic.Relation (Confluent IsNormal)

/-! ## Section 1: Elementary LF/PTS utilities (`toSrt?`, `noKind`, `termNoLam`, sort separation) -/

/-- Translate a Dedukti sort token (`type` / `kind`). -/
def toSrt? : TTerm → Option Srt
  | .app "type" [] => some .type
  | .app "kind" [] => some .kind
  | _ => none

theorem toSrt?_elab {d gs s rs} (h : toSrt? s = some rs) :
    Elab d gs (.app "Srt" [s]) (.srt rs) := by
  unfold toSrt? at h
  split at h <;> cases h
  · exact .srtType
  · exact .srtKind

theorem toSrt?_toLFTerm? {d gs s rs} (h : toSrt? s = some rs) :
    toLFTerm? d gs (.app "Srt" [s]) = some (.srt rs) := by
  unfold toSrt? at h
  split at h <;> cases h <;> rfl

theorem toSrt?_of_elab_srt {d gs s e} (h : Elab d gs (.app "Srt" [s]) e) :
    ∃ rs, toSrt? s = some rs ∧ e = .srt rs := by
  rcases h.inv_srt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨.type, rfl, rfl⟩
  · exact ⟨.kind, rfl, rfl⟩

theorem toSrt?_noULam {s rs} (h : toSrt? s = some rs) :
    noULam (.app "Srt" [s]) = true := by
  unfold toSrt? at h; split at h <;> cases h <;> rfl

theorem toSrt?_noPVar {s rs} (h : toSrt? s = some rs) :
    noPVar (.app "Srt" [s]) = true := by
  unfold toSrt? at h; split at h <;> cases h <;> rfl

theorem WellFormedCtx.mono {p₁ p₂ : Profile} {θ₁ θ₂ : Theory}
    (hp : p₁ ⊑ p₂) (hθ : θ₁.Extends θ₂) {Γ : Ctx}
    (hwf : WellFormedCtx p₁ θ₁ Γ) : WellFormedCtx p₂ θ₂ Γ := by
  induction hwf with
  | nil => exact .nil
  | cons _ hty ih => exact .cons ih (hty.mono hp hθ)

theorem Theory.Extends.refl (θ : Theory) : θ.Extends θ where
  constType _ _ h := h
  body _ _ h := h
  rule _ h := h

theorem Theory.Extends.trans {θ₁ θ₂ θ₃ : Theory}
    (h1 : θ₁.Extends θ₂) (h2 : θ₂.Extends θ₃) : θ₁.Extends θ₃ where
  constType c t h := h2.constType c t (h1.constType c t h)
  body c b h := h2.body c b (h1.body c b h)
  rule r h := h2.rule r (h1.rule r h)

theorem Conv.mono {θ₁ θ₂ : Theory} (hext : θ₁.Extends θ₂) {a b : LF.Term}
    (h : Conv θ₁ a b) : Conv θ₂ a b := by
  induction h with
  | rel _ _ st =>
      cases st with
      | inContext ctx rs =>
          refine .rel _ _ (.inContext ctx ?_)
          cases rs with
          | beta d body arg => exact .beta d body arg
          | delta hd => exact .delta (hext.body _ _ hd)
          | rule σ hr => exact .rule σ (hext.rule _ hr)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem Reduces.mono {θ₁ θ₂ : Theory} (hext : θ₁.Extends θ₂) {a b : LF.Term}
    (h : Reduces θ₁ a b) : Reduces θ₂ a b := by
  induction h with
  | refl => exact .refl
  | tail _ st ih =>
      refine ih.tail ?_
      cases st with
      | inContext ctx rs =>
          refine .inContext ctx ?_
          cases rs with
          | beta d body arg => exact .beta d body arg
          | delta hd => exact .delta (hext.body _ _ hd)
          | rule σ hr => exact .rule σ (hext.rule _ hr)

/-- Check that `.srt .kind` does not occur anywhere inside an `LF.Term`. -/
def noKind : LF.Term → Bool
  | .srt .kind => false
  | .srt .type => true
  | .var _ | .con _ => true
  | .app f u => noKind f && noKind u
  | .pi a b | .lam a b => noKind a && noKind b

/-- Theory-level `noKind` invariant on transparent bodies and rule RHSs
    (plus RHS variable bounding so pattern matching preserves `noKind`). -/
def TheoryNoKind (θ : Theory) : Prop :=
  (∀ c b, θ.body c = some b → noKind b = true) ∧
  (∀ r, θ.rule r → noKind r.rhs = true ∧ usesOnly (patternVars r.lhs) 0 r.rhs = true)

theorem hasType_noKind {p : Profile} {θ : Theory}
    (hkind : p.sortAxiom .kind = none) {Γ t T} (ht : HasType p θ Γ t T) :
    DeduktiKernelTyping.noKind t = true := by
  induction ht with
  | @sort _ s _ ax =>
      cases s with
      | type => rfl
      | kind => rw [hkind] at ax; cases ax
  | var _ | con _ => rfl
  | pi _ _ _ iha ihb => simp [DeduktiKernelTyping.noKind, iha, ihb]
  | lam _ _ _ _ iha _ ihb => simp [DeduktiKernelTyping.noKind, iha, ihb]
  | app _ _ ihf ihu => simp [DeduktiKernelTyping.noKind, ihf, ihu]
  | conv _ _ _ iht _ => exact iht

theorem noKind_lift (d c : Nat) : ∀ t, noKind (lift d c t) = noKind t
  | .var i => by unfold lift; split <;> rfl
  | .srt .type | .srt .kind | .con _ => rfl
  | .app f u => by simp [lift, noKind, noKind_lift d c f, noKind_lift d c u]
  | .pi a b => by simp [lift, noKind, noKind_lift d c a, noKind_lift d (c + 1) b]
  | .lam a b => by simp [lift, noKind, noKind_lift d c a, noKind_lift d (c + 1) b]

theorem noKind_subst : ∀ t j u, noKind t = true → noKind u = true → noKind (subst j u t) = true
  | .var i, j, u, _, hu => by
      unfold subst
      split
      · exact hu
      · split <;> rfl
  | .srt .type, _, _, _, _ => rfl
  | .srt .kind, _, _, ht, _ => by simp [noKind] at ht
  | .con _, _, _, _, _ => rfl
  | .app f a, j, u, ht, hu => by
      simp only [noKind, Bool.and_eq_true] at ht
      simp [subst, noKind, noKind_subst f j u ht.1 hu, noKind_subst a j u ht.2 hu]
  | .pi a b, j, u, ht, hu => by
      simp only [noKind, Bool.and_eq_true] at ht
      simp [subst, noKind, noKind_subst a j u ht.1 hu,
        noKind_subst b (j + 1) (lift 1 0 u) ht.2 (by rwa [noKind_lift])]
  | .lam a b, j, u, ht, hu => by
      simp only [noKind, Bool.and_eq_true] at ht
      simp [subst, noKind, noKind_subst a j u ht.1 hu,
        noKind_subst b (j + 1) (lift 1 0 u) ht.2 (by rwa [noKind_lift])]

theorem noKind_instantiate_on {allowed : List Nat} {σ : Nat → LF.Term}
    (hσ : ∀ k ∈ allowed, noKind (σ k) = true) :
    ∀ t d, noKind t = true → usesOnly allowed d t = true →
      noKind (instantiate σ d t) = true
  | .var i, d, _, hu => by
      by_cases hi : i < d
      · simp [instantiate, hi, noKind]
      · simp only [usesOnly, hi, decide_false, Bool.false_or, decide_eq_true_eq] at hu
        simp [instantiate, hi, noKind_lift, hσ _ hu]
  | .srt .type, _, _, _ => rfl
  | .srt .kind, _, ht, _ => by simp [noKind] at ht
  | .con _, _, _, _ => rfl
  | .app f a, d, ht, hu => by
      simp only [noKind, usesOnly, Bool.and_eq_true] at ht hu
      simp [instantiate, noKind, noKind_instantiate_on hσ f d ht.1 hu.1,
        noKind_instantiate_on hσ a d ht.2 hu.2]
  | .pi a b, d, ht, hu => by
      simp only [noKind, usesOnly, Bool.and_eq_true] at ht hu
      simp [instantiate, noKind, noKind_instantiate_on hσ a d ht.1 hu.1,
        noKind_instantiate_on hσ b (d + 1) ht.2 hu.2]
  | .lam a b, d, ht, hu => by
      simp only [noKind, usesOnly, Bool.and_eq_true] at ht hu
      simp [instantiate, noKind, noKind_instantiate_on hσ a d ht.1 hu.1,
        noKind_instantiate_on hσ b (d + 1) ht.2 hu.2]

theorem noKind_of_inst_algebraic {σ : Nat → LF.Term} :
    ∀ {p : LF.Term} {b : Bool}, algebraic b p = true → noKind (inst σ p) = true →
      ∀ k ∈ patternVars p, noKind (σ k) = true
  | .var i, _, _, hn, k, hk => by
      simp only [patternVars, List.mem_singleton] at hk; subst hk
      simpa [inst_var] using hn
  | .srt _, _, _, _, _, hk => by simp [patternVars] at hk
  | .con _, _, _, _, _, hk => by simp [patternVars] at hk
  | .pi _ _, _, ha, _, _, _ => by simp [algebraic] at ha
  | .lam _ _, _, ha, _, _, _ => by simp [algebraic] at ha
  | .app f a, _, ha, hn, k, hk => by
      simp only [algebraic, Bool.and_eq_true] at ha
      rw [inst_app] at hn; simp only [noKind, Bool.and_eq_true] at hn
      simp only [patternVars, List.mem_append] at hk
      rcases hk with h1 | h2
      · exact noKind_of_inst_algebraic ha.1 hn.1 k h1
      · exact noKind_of_inst_algebraic ha.2 hn.2 k h2

theorem noKind_reduces {θ : Theory} (halg : θ.LeftAlgebraic) (hnk : TheoryNoKind θ)
    {s t : LF.Term} (hs : noKind s = true) (hr : Reduces θ s t) : noKind t = true := by
  have hroot : ∀ {a b}, noKind a = true → RootStep θ a b → noKind b = true := by
    intro a b ha r
    cases r with
    | beta dom body arg =>
        simp only [noKind, Bool.and_eq_true] at ha
        exact noKind_subst body 0 arg ha.1.2 ha.2
    | delta hd => exact hnk.1 _ _ hd
    | @rule rr σ hrm =>
        have hrr := hnk.2 rr hrm
        exact noKind_instantiate_on (noKind_of_inst_algebraic (halg rr hrm) ha)
          rr.rhs 0 hrr.1 hrr.2
  have hplug : ∀ (ctx : Context) {a b},
      (noKind a = true → noKind b = true) →
      noKind (ctx.plug a) = true → noKind (ctx.plug b) = true := by
    intro ctx; induction ctx with
    | hole => intro _ _ f h; exact f h
    | appFunction c x ih =>
        intro _ _ f h; simp only [Context.plug, noKind, Bool.and_eq_true] at h ⊢
        exact ⟨ih f h.1, h.2⟩
    | appArgument x c ih =>
        intro _ _ f h; simp only [Context.plug, noKind, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, ih f h.2⟩
    | piDomain c x ih =>
        intro _ _ f h; simp only [Context.plug, noKind, Bool.and_eq_true] at h ⊢
        exact ⟨ih f h.1, h.2⟩
    | piBody x c ih =>
        intro _ _ f h; simp only [Context.plug, noKind, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, ih f h.2⟩
    | lamDomain c x ih =>
        intro _ _ f h; simp only [Context.plug, noKind, Bool.and_eq_true] at h ⊢
        exact ⟨ih f h.1, h.2⟩
    | lamBody x c ih =>
        intro _ _ f h; simp only [Context.plug, noKind, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, ih f h.2⟩
  induction hr with
  | refl => exact hs
  | tail _ st ih =>
      cases st with
      | inContext ctx r => exact hplug ctx (fun h => hroot h r) ih

/-- **Zero-SR top-sort non-convertibility**: in any confluent, left-algebraic theory whose
    transparent bodies and rule RHSs never contain `Kind`, no `noKind` term (in particular,
    no typable term under `standardLF` or `cocProfile`!) is convertible to `Kind`. -/
theorem not_conv_kind_of_noKind {θ : Theory}
    (hcr : Confluent (Step θ)) (halg : θ.LeftAlgebraic) (hnk : TheoryNoKind θ)
    {t : LF.Term} (ht : noKind t = true) (hcv : Conv θ t (.srt .kind)) : False := by
  obtain ⟨w, h1, h2⟩ := (conv_iff_joinable hcr).mp hcv
  have hw : w = .srt .kind := (srt_normal halg.headed .kind).reflTransGen_eq h2
  have := noKind_reduces halg hnk ht (hw ▸ h1)
  simp [noKind] at this

/-- **Zero-SR variable replacement for `HasType.inst_conv_gen`**: whenever `s : As` and `t : At`
    have convertible types `Conv θ As At`, `s` may be replaced by `t` at any deeper type `U`
    without assuming `SubjectReduction` (using `not_conv_kind_of_noKind` for top sort `Kind`). -/
theorem inst_conv_var_of_convTy {p : Profile} {θ : Theory}
    (hkind : p.sortAxiom .kind = none) (hsort : ∀ top, p.sortAxiom top = none → top = .kind)
    (hfun : Functional p) (hcr : Confluent (Step θ)) (halg : θ.LeftAlgebraic)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hform : θ.FormedSignature p)
    (hnk : TheoryNoKind θ)
    {Γ Δ : Ctx} {s t As At U : LF.Term}
    (hwf : WellFormedCtx p θ (Δ ++ Γ))
    (hs : HasType p θ Γ s As) (ht : HasType p θ Γ t At)
    (hAsAt : Conv θ As At)
    (hsu : HasType p θ (Δ ++ Γ) (lift Δ.length 0 s) U) :
    HasType p θ (Δ ++ Γ) (lift Δ.length 0 t) U := by
  have hs' := hs.weaken_many hcb hct Δ
  have ht' := ht.weaken_many hcb hct Δ
  have hcv : Conv θ (lift Δ.length 0 As) U :=
    HasType.unique hfun hcr halg.headed hcb _ hs' hsu
  have hAtU : Conv θ (lift Δ.length 0 At) U :=
    .trans _ _ _ (.symm _ _ (hAsAt.lift hcb Δ.length 0)) hcv
  rcases hsu.correct hcb hct hform hwf with ⟨top, rfl, htop⟩ | ⟨su, hsu'⟩
  · have := hsort top htop; subst this
    rcases ht'.correct hcb hct hform hwf with ⟨top', htopEq, htop'⟩ | ⟨sAt, hsAt⟩
    · have := hsort top' htop'; subst this; rwa [htopEq] at ht'
    · exact (not_conv_kind_of_noKind hcr halg hnk (hasType_noKind hkind hsAt) hAtU).elim
  · exact .conv ht' hAtU hsu'

/-- Check whether an `LF.Term` contains no `.lam` subterm. -/
def termNoLam : LF.Term → Bool
  | .lam _ _ => false
  | .app f u => termNoLam f && termNoLam u
  | .pi a b => termNoLam a && termNoLam b
  | _ => true

theorem eq_of_erase_eq_noLam : ∀ {a b : LF.Term},
    termNoLam a = true → erase a = erase b → a = b
  | .var i, .var j, _, h => by cases h; rfl
  | .srt s, .srt t, _, h => by cases h; rfl
  | .con c, .con d, _, h => by cases h; rfl
  | .app f u, .app f' u', hn, h => by
      simp only [termNoLam, Bool.and_eq_true] at hn
      simp only [erase, ETerm.app.injEq] at h
      rw [eq_of_erase_eq_noLam hn.1 h.1, eq_of_erase_eq_noLam hn.2 h.2]
  | .pi a b, .pi a' b', hn, h => by
      simp only [termNoLam, Bool.and_eq_true] at hn
      simp only [erase, ETerm.pi.injEq] at h
      rw [eq_of_erase_eq_noLam hn.1 h.1, eq_of_erase_eq_noLam hn.2 h.2]
  | .lam _ _, _, hn, _ => by simp [termNoLam] at hn
  | .var _, .srt _, _, h | .var _, .con _, _, h | .var _, .app _ _, _, h
  | .var _, .pi _ _, _, h | .var _, .lam _ _, _, h
  | .srt _, .var _, _, h | .srt _, .con _, _, h | .srt _, .app _ _, _, h
  | .srt _, .pi _ _, _, h | .srt _, .lam _ _, _, h
  | .con _, .var _, _, h | .con _, .srt _, _, h | .con _, .app _ _, _, h
  | .con _, .pi _ _, _, h | .con _, .lam _ _, _, h
  | .app _ _, .var _, _, h | .app _ _, .srt _, _, h | .app _ _, .con _, _, h
  | .app _ _, .pi _ _, _, h | .app _ _, .lam _ _, _, h
  | .pi _ _, .var _, _, h | .pi _ _, .srt _, _, h | .pi _ _, .con _, _, h
  | .pi _ _, .app _ _, _, h | .pi _ _, .lam _ _, _, h => by simp [erase] at h

/-- **Zero-SR sort separation for erasure-equal terms in `standardLF`**:
    in `standardLF`, no term of sort `Kind` can have the same domain-erasure as a term of sort `Type`. -/
theorem erase_eq_not_kind_type {θ : Theory}
    (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hform : θ.FormedSignature LFProfile.standardLF) :
    ∀ {wa wb : LF.Term} {Γ₁ Γ₂ : Ctx},
      WellFormedCtx LFProfile.standardLF θ Γ₁ →
      WellFormedCtx LFProfile.standardLF θ Γ₂ →
      HasType LFProfile.standardLF θ Γ₁ wa (.srt .kind) →
      HasType LFProfile.standardLF θ Γ₂ wb (.srt .type) →
      erase wa = erase wb → False := by
  intro wa
  induction wa with
  | srt s =>
      intro wb Γ₁ Γ₂ _ _ hwa hwb heq
      cases wb with
      | srt s' =>
          cases heq
          obtain ⟨t1, ht1, hc1⟩ := hwa.sort_inv
          obtain ⟨t2, ht2, hc2⟩ := hwb.sort_inv
          have e1 := Conv.srt_injective hcr hhead hc1
          have e2 := Conv.srt_injective hcr hhead hc2
          rw [ht1] at ht2; cases Option.some.inj ht2; rw [e1] at e2; cases e2
      | _ => simp [erase] at heq
  | pi d1 b1 _ ihb =>
      intro wb Γ₁ Γ₂ hwf1 hwf2 hwa hwb heq
      cases wb with
      | pi d2 b2 =>
          simp only [erase, ETerm.pi.injEq] at heq
          obtain ⟨s1, s2, s3, hd1, hb1, hp1, hc1⟩ := hwa.pi_inv
          obtain ⟨s1', s2', s3', hd2, hb2, hp2, hc2⟩ := hwb.pi_inv
          have hs3 := Conv.srt_injective hcr hhead hc1
          have hs3' := Conv.srt_injective hcr hhead hc2
          subst hs3; subst hs3'
          have hs2 : s2 = .kind := by
            simp only [LFProfile.standardLF, LFProfile.typeTypeType, LFProfile.typeKindKind,
              List.mem_cons, List.not_mem_nil, or_false, ProductRule.mk.injEq] at hp1
            rcases hp1 with ⟨_, _, h⟩ | ⟨_, h, _⟩
            · cases h
            · exact h
          have hs2' : s2' = .type := by
            simp only [LFProfile.standardLF, LFProfile.typeTypeType, LFProfile.typeKindKind,
              List.mem_cons, List.not_mem_nil, or_false, ProductRule.mk.injEq] at hp2
            rcases hp2 with ⟨_, h, _⟩ | ⟨_, _, h⟩
            · exact h
            · cases h
          subst hs2; subst hs2'
          exact ihb (.cons hwf1 hd1) (.cons hwf2 hd2) hb1 hb2 heq.2
      | _ => simp [erase] at heq
  | var _ | con _ | lam _ _ | app _ _ =>
      intro _ _ _ hwf1 _ hwa _ _
      rcases DeduktiKernelHelpers.HasType.top_sort_shape hcb hct hform hwf1 rfl hwa with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

theorem joinable_of_confluent {α : Type} {r : α → α → Prop} (hcr : Confluent r)
    {a b : α} (h : Relation.EqvGen r a b) :
    ∃ w, Relation.ReflTransGen r a w ∧ Relation.ReflTransGen r b w := by
  induction h with
  | rel x y hxy => exact ⟨y, .single hxy, .refl⟩
  | refl x => exact ⟨x, .refl, .refl⟩
  | symm _ _ _ ih => obtain ⟨w, h1, h2⟩ := ih; exact ⟨w, h2, h1⟩
  | trans _ _ _ _ _ ih1 ih2 =>
      obtain ⟨w1, h1a, h1b⟩ := ih1
      obtain ⟨w2, h2b, h2c⟩ := ih2
      obtain ⟨w, hw1, hw2⟩ := hcr _ _ _ h1b h2b
      exact ⟨w, h1a.trans hw1, h2c.trans hw2⟩

/-- Under stage-indexed `SubjectReductionSub`, a left-linear confluent stage `env` cannot equate
    a `Kind`-sorted type with a `Type`-sorted type in `standardLF` via `conv-b`. -/
theorem standardLF_not_kind_of_erasedConv {env : DeduktiEnv} {θ : Theory} {P : RewriteRule → Prop}
    (hcrE : Confluent (Step env.toTheory)) (hll : env.allLeftLinear)
    (hext : env.toTheory.Extends θ) (hP : ∀ r, env.toTheory.rule r → P r)
    (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hform : θ.FormedSignature LFProfile.standardLF)
    (hsr : SubjectReductionSub LFProfile.standardLF θ P)
    {Γ a b} (hwf : WellFormedCtx LFProfile.standardLF θ Γ)
    (ha : HasType LFProfile.standardLF θ Γ a (.srt .kind))
    (hb : HasType LFProfile.standardLF θ Γ b (.srt .type))
    (hec : ErasedConv env.toTheory (erase a) (erase b)) : False := by
  have hllE : ∀ r, env.toTheory.rule r → (patternVars r.lhs).Nodup := by
    intro r hr; obtain ⟨rr, hrr, rfl⟩ := List.mem_map.mp hr
    exact of_decide_eq_true (hll rr hrr)
  have hcrEs := confluent_estep_of_confluent hcrE env.leftAlgebraic hllE
  obtain ⟨ew, h1, h2⟩ := joinable_of_confluent hcrEs hec
  obtain ⟨wa, hra, hea⟩ := ereduces_lift_of_leftLinear env.leftAlgebraic hllE h1
  obtain ⟨wb, hrb, heb⟩ := ereduces_lift_of_leftLinear env.leftAlgebraic hllE h2
  have hwa := hsr.reduces hwf ha (reduces_to_reducesSub hext hP hra)
  have hwb := hsr.reduces hwf hb (reduces_to_reducesSub hext hP hrb)
  exact erase_eq_not_kind_type hcr hhead hcb hct hform hwf hwf hwa hwb (hea.trans heb.symm)

/-- Constant-headed spines with pairwise convertible arguments have pairwise convertible argument
    types and convertible result types (**zero `SubjectReduction`**!). -/
theorem hasType_mkAppSpine_con_arg_types {p : Profile} {θ : Theory}
    (hfun : Functional p) (hcr : Confluent (Step θ)) (hhead : θ.Headed) (hcb : θ.ClosedBodies)
    {Γ : Ctx} {c : String} {xs ys : List LF.Term} {Tx Ty : LF.Term}
    (hx : HasType p θ Γ (mkAppSpine (.con c) xs) Tx)
    (hy : HasType p θ Γ (mkAppSpine (.con c) ys) Ty)
    (hxy : List.Forall₂ (Conv θ) xs ys) :
    List.Forall₂ (fun x y => ∃ Ux Uy, HasType p θ Γ x Ux ∧ HasType p θ Γ y Uy ∧ Conv θ Ux Uy) xs ys ∧
      Conv θ Tx Ty := by
  induction xs using List.reverseRecOn generalizing ys Tx Ty with
  | nil =>
      cases hxy
      exact ⟨.nil, HasType.unique hfun hcr hhead hcb _ hx hy⟩
  | append_singleton xs' x ih =>
      obtain ⟨ys', ys1, rfl, h1, h2⟩ := forall2_split_append hxy
      cases h2 with
      | cons hlast hnil =>
          cases hnil
          rw [mkAppSpine_app_last] at hx hy
          obtain ⟨dx, bx, hfx, hax, hcx⟩ := hx.app_inv
          obtain ⟨dy, by_, hfy, hay, hcy⟩ := hy.app_inv
          obtain ⟨hfa, hcpi⟩ := ih hfx hfy h1
          obtain ⟨hcd, hcb'⟩ := Conv.pi_injective hcr hhead hcpi
          exact ⟨forall2_append_conv hfa (.cons ⟨dx, dy, hax, hay, hcd⟩ .nil),
            .trans _ _ _ (.symm _ _ hcx)
              (.trans _ _ _ (Conv.subst0_both hcb hlast hcb') hcy)⟩

theorem elab_noFv_of_nil {t e} (h : Elab 0 [] t e) : noFv t = true := by
  unfold noFv
  cases hn : namesOf t with
  | nil => rfl
  | cons x _ => exact (List.not_mem_nil (elab_namesOf_subset h x (hn ▸ List.mem_cons_self))).elim

/-- Re-elaborate any `noPVar` term with `Closed` (`.srt .type`) annotations on `ULam`, preserving erasure. -/
theorem elab_wellScoped_of_noPVar :
    ∀ {d gs t e}, Elab d gs t e → noPVar t = true →
      ∃ e', Elab d gs t e' ∧ erase e' = erase e ∧ WellScoped (d + gs.length) e'
  | _, _, _, _, .bvar h, _ => ⟨_, .bvar h, rfl, .var (by omega)⟩
  | _, _, _, _, .srtType, _ => ⟨_, .srtType, rfl, .srt⟩
  | _, _, _, _, .srtKind, _ => ⟨_, .srtKind, rfl, .srt⟩
  | _, _, _, _, .const hm hc, _ => ⟨_, .const hm hc, rfl, .con⟩
  | _, _, _, _, .fv h, _ => ⟨_, .fv h, rfl, .var (by have := idxOf?_lt h; omega)⟩
  | _, _, _, _, .pvar _, hnp => by simp [noPVar] at hnp
  | _, _, _, _, .app hf hu, hnp => by
      simp only [noPVar, Bool.and_eq_true] at hnp
      obtain ⟨ef', h1, he1, hw1⟩ := elab_wellScoped_of_noPVar hf hnp.1
      obtain ⟨eu', h2, he2, hw2⟩ := elab_wellScoped_of_noPVar hu hnp.2
      exact ⟨.app ef' eu', .app h1 h2, by simp [erase, he1, he2], .app hw1 hw2⟩
  | d, gs, _, _, .pi ha hb, hnp => by
      simp only [noPVar, Bool.and_eq_true] at hnp
      obtain ⟨ea', h1, he1, hw1⟩ := elab_wellScoped_of_noPVar ha hnp.1
      obtain ⟨eb', h2, he2, hw2⟩ := elab_wellScoped_of_noPVar hb hnp.2
      exact ⟨.pi ea' eb', .pi h1 h2, by simp [erase, he1, he2],
        .pi hw1 (by simpa [Nat.add_right_comm] using hw2)⟩
  | d, gs, _, _, .lam ha hb, hnp => by
      simp only [noPVar, Bool.and_eq_true] at hnp
      obtain ⟨ea', h1, he1, hw1⟩ := elab_wellScoped_of_noPVar ha hnp.1
      obtain ⟨eb', h2, he2, hw2⟩ := elab_wellScoped_of_noPVar hb hnp.2
      exact ⟨.lam ea' eb', .lam h1 h2, by simp [erase, he2],
        .lam hw1 (by simpa [Nat.add_right_comm] using hw2)⟩
  | d, gs, _, _, .ulam hb, hnp => by
      simp only [noPVar] at hnp
      obtain ⟨eb', h2, he2, hw2⟩ := elab_wellScoped_of_noPVar hb hnp
      exact ⟨.lam (.srt .type) eb', .ulam h2, by simp [erase, he2],
        .lam .srt (by simpa [Nat.add_right_comm] using hw2)⟩

/-- Check that `.app "Srt" [.app "kind" []]` does not appear in a `TCalcSpec.Term`. -/
def ttNoKind : TTerm → Bool
  | .app "Srt" [.app "kind" []] => false
  | .app "App" [f, u] => ttNoKind f && ttNoKind u
  | .app "Pi" [a, .lam b] => ttNoKind a && ttNoKind b
  | .app "Lam" [a, .lam b] => ttNoKind a && ttNoKind b
  | .app "ULam" [.lam b] => ttNoKind b
  | _ => true

theorem noKind_of_toLFTerm?_ttNoKind :
    ∀ {d gs t e}, toLFTerm? d gs t = some e → ttNoKind t = true → noKind e = true := by
  intro d gs t e h ht
  have hel := elab_of_toLFTerm? h
  have hnu := toLFTerm?_noULam h
  clear h
  induction hel with
  | bvar _ | srtType | const _ _ | fv _ | pvar _ => rfl
  | srtKind => simp [ttNoKind] at ht
  | app _ _ ihf ihu =>
      simp only [ttNoKind, noULam, Bool.and_eq_true] at ht hnu
      simp [noKind, ihf ht.1 hnu.1, ihu ht.2 hnu.2]
  | pi _ _ iha ihb | lam _ _ iha ihb =>
      simp only [ttNoKind, noULam, Bool.and_eq_true] at ht hnu
      simp [noKind, iha ht.1 hnu.1, ihb ht.2 hnu.2]
  | ulam _ => simp [noULam] at hnu

theorem ttNoKind_of_elab_open :
    ∀ {d gs k t e}, Elab (d + 1) gs t e →
      ttNoKind (hoSubst (openAt d k) t) = true → ttNoKind t = true := by
  intro d gs k t e he h
  have go : ∀ {d' gs t e}, Elab d' gs t e → ∀ d, d' = d + 1 →
      ttNoKind (hoSubst (openAt d k) t) = true → ttNoKind t = true := by
    intro d' gs t e hel
    induction hel with
    | bvar _ | srtType | const _ _ | fv _ | pvar _ => intros; rfl
    | srtKind => intro _ _ h; simp [hoSubst, hoSubstList, ttNoKind] at h
    | app _ _ ihf ihu =>
        intro d hd h; simp only [hoSubst, hoSubstList, ttNoKind, Bool.and_eq_true] at h ⊢
        exact ⟨ihf d hd h.1, ihu d hd h.2⟩
    | pi _ _ iha ihb | lam _ _ iha ihb =>
        intro d hd h
        simp only [hoSubst, hoSubstList, hoUpS_openAt, ttNoKind, Bool.and_eq_true] at h ⊢
        exact ⟨iha d hd h.1, ihb (d + 1) (by omega) h.2⟩
    | ulam _ ihb =>
        intro d hd h; simp only [hoSubst, hoSubstList, hoUpS_openAt, ttNoKind] at h ⊢
        exact ihb (d + 1) (by omega) h
  exact go he d rfl h

theorem ttNoKind_elab_open_fwd :
    ∀ {d gs k t e}, Elab (d + 1) gs t e →
      ttNoKind t = true → ttNoKind (hoSubst (openAt d k) t) = true := by
  intro d gs k t e he h
  have go : ∀ {d' gs t e}, Elab d' gs t e → ∀ d, d' = d + 1 →
      ttNoKind t = true → ttNoKind (hoSubst (openAt d k) t) = true := by
    intro d' gs t e hel
    induction hel with
    | @bvar _ _ i _ =>
        intro d _ _; simp only [hoSubst, openAt]; split <;> [rfl; (split <;> [simp [freshAtom, ttNoKind]; rfl])]
    | srtType | const _ _ | fv _ | pvar _ => intros; rfl
    | srtKind => intro _ _ h; simp [ttNoKind] at h
    | app _ _ ihf ihu =>
        intro d hd h; simp only [ttNoKind, Bool.and_eq_true] at h
        simp [hoSubst, hoSubstList, ttNoKind, ihf d hd h.1, ihu d hd h.2]
    | pi _ _ iha ihb | lam _ _ iha ihb =>
        intro d hd h; simp only [ttNoKind, Bool.and_eq_true] at h
        simp [hoSubst, hoSubstList, hoUpS_openAt, ttNoKind, iha d hd h.1, ihb (d + 1) (by omega) h.2]
    | ulam _ ihb =>
        intro d hd h; simp only [ttNoKind] at h
        simp [hoSubst, hoSubstList, hoUpS_openAt, ttNoKind, ihb (d + 1) (by omega) h]
  exact go he d rfl h

theorem noPVar_elab_substAt {d gs t e u} (he : Elab (d + 1) gs t e)
    (ht : noPVar t = true) (hu : noPVar u = true) (hulc : locallyClosed 0 u = true) :
    noPVar (hoSubst (substAt d u) t) = true := by
  have go : ∀ {d' gs t e}, Elab d' gs t e → ∀ d, d' = d + 1 →
      noPVar t = true → noPVar (hoSubst (substAt d u) t) = true := by
    intro d' gs t e hel
    induction hel with
    | @bvar _ _ i _ =>
        intro d _ _; simp only [hoSubst, substAt]
        by_cases h1 : i < d
        · simp [h1, noPVar]
        · by_cases h2 : i = d
          · subst h2; simp [hoRen_of_locallyClosed _ (fun _ hi => by omega) hulc, hu]
          · simp [h1, h2, noPVar]
    | srtType | srtKind | const _ _ | fv _ => intros; rfl
    | pvar _ => intro _ _ h; simp [noPVar] at h
    | app _ _ ihf ihu =>
        intro d hd h; simp only [noPVar, Bool.and_eq_true] at h
        simp [hoSubst, hoSubstList, noPVar, ihf d hd h.1, ihu d hd h.2]
    | pi _ _ iha ihb | lam _ _ iha ihb =>
        intro d hd h; simp only [noPVar, Bool.and_eq_true] at h
        simp [hoSubst, hoSubstList, hoUpS_substAt, noPVar, iha d hd h.1, ihb (d + 1) (by omega) h.2]
    | ulam _ ihb =>
        intro d hd h; simp only [noPVar] at h
        simp [hoSubst, hoSubstList, hoUpS_substAt, noPVar, ihb (d + 1) (by omega) h]
  exact go he d rfl ht

theorem noULam_open0_bwd {gs k t e} (he : Elab 1 gs t e)
    (h : noULam (hoSubst (hoBetaMap 0 [freshAtom k]) t) = true) : noULam t = true :=
  noULam_of_elab_open he (openAt_zero_eq_hoBetaMap k ▸ h)

theorem noULam_open0_fwd {gs k t e} (he : Elab 1 gs t e) (h : noULam t = true) :
    noULam (hoSubst (hoBetaMap 0 [freshAtom k]) t) = true :=
  openAt_zero_eq_hoBetaMap k ▸ noULam_elab_open_fwd he h

theorem noPVar_open0_bwd {gs k t e} (he : Elab 1 gs t e)
    (h : noPVar (hoSubst (hoBetaMap 0 [freshAtom k]) t) = true) : noPVar t = true :=
  noPVar_of_elab_open he (openAt_zero_eq_hoBetaMap k ▸ h)

theorem ttNoKind_open0_bwd {gs k t e} (he : Elab 1 gs t e)
    (h : ttNoKind (hoSubst (hoBetaMap 0 [freshAtom k]) t) = true) : ttNoKind t = true :=
  ttNoKind_of_elab_open he (openAt_zero_eq_hoBetaMap k ▸ h)

theorem ttNoKind_open0_fwd {gs k t e} (he : Elab 1 gs t e) (h : ttNoKind t = true) :
    ttNoKind (hoSubst (hoBetaMap 0 [freshAtom k]) t) = true :=
  openAt_zero_eq_hoBetaMap k ▸ ttNoKind_elab_open_fwd he h

theorem noULam_subst0 {gs b u eb eu} (hb : Elab 1 gs b eb) (hu : Elab 0 gs u eu)
    (hnb : noULam b = true) (hnu : noULam u = true) :
    noULam (hoSubst (hoBetaMap 0 [u]) b) = true :=
  substAt_zero_eq_hoBetaMap u ▸ noULam_elab_substAt hb hnb hnu (elab_locallyClosed hu)

theorem noPVar_subst0 {gs b u eb eu} (hb : Elab 1 gs b eb) (hu : Elab 0 gs u eu)
    (hnb : noPVar b = true) (hnu : noPVar u = true) :
    noPVar (hoSubst (hoBetaMap 0 [u]) b) = true :=
  substAt_zero_eq_hoBetaMap u ▸ noPVar_elab_substAt hb hnb hnu (elab_locallyClosed hu)

theorem noPVar_mkTAppSpine {h : TTerm} {args : List TTerm} :
    noPVar (mkTAppSpine h args) = true ↔ noPVar h = true ∧ ∀ a ∈ args, noPVar a = true := by
  induction args generalizing h with
  | nil => simp
  | cons u us ih =>
      simp only [mkTAppSpine_cons, ih, noPVar, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp,
        and_assoc]

/-! ## Section 2: Unconditional `whnf` elaboration, `noPVar`, and `noULam` preservation -/

private def whnfWhenMOk (res : TTerm) (P : TTerm → Prop) : Prop :=
  match res with | .app "m-ok" [s'] => P s' | _ => True

private def whnfWhenRwHit (res : TTerm) (P : TTerm → Prop) : Prop :=
  match res with | .app "rw-hit" [u] => P u | _ => True

private def BindElabOk (env : DeduktiEnv) (gs : List Nat) (bs : List (TTerm × TTerm))
    (chkNP chkNU : Bool) : Prop :=
  ∀ k v, lookupBind bs k = some v → closedAtom k = true →
    (∃ ev, Elab 0 gs v ev) ∧ (chkNP = true → noPVar v = true) ∧
    (chkNU = true → env.allTransparentNoULam → noULam v = true)

private theorem bindElabOk_cons {env gs bs k v chkNP chkNU}
    (hok : BindElabOk env gs bs chkNP chkNU)
    (hv : ∃ ev, Elab 0 gs v ev) (hnp : chkNP = true → noPVar v = true)
    (hnu : chkNU = true → env.allTransparentNoULam → noULam v = true) :
    BindElabOk env gs ((k, v) :: bs) chkNP chkNU := by
  intro k' v' hlk hkc
  simp only [lookupBind] at hlk
  split at hlk
  · cases hlk; exact ⟨hv, hnp, hnu⟩
  · exact hok k' v' hlk hkc


/-- Extract `.lam body` for a local HO variable applied to an opened fresh local variable. -/
theorem lam_of_apply_updLoc {τ : HOSolution} {i x : Nat} {v : TTerm}
    {gs : List Nat} {e : LF.Term} (hne : i ≠ x)
    (he : Elab 0 gs (hoSW (updLoc τ x v) 0 (.app "@apply" [.loc i, .loc x])) e) :
    ∃ body, τ (.vLocal i) = some (.lam body) := by
  obtain ⟨b, hb⟩ := lam_of_hoSW_apply_ne (τ := updLoc τ x v) (i := i) (u := .loc x) rfl
    (fun args h => elab_ne_apply (h ▸ he))
  rw [updLoc_vLocal_ne hne] at hb; exact ⟨b, hb⟩

/-- Canonical `SymKind` tags (satisfied whenever every entry's `kind` is built via `SymKind.ofTerm`). -/
def EnvKindsCanonical (env : DeduktiEnv) : Prop :=
  ∀ e ∈ env.syms, SymKind.ofTerm e.kind.toTerm = e.kind

/-- Direct unconditional `subst-pv` preservation of `Elab`, `noPVar`, `noULam`, and backward `Elab`. -/
def SpvExtraCore (_Γ : List (String × TTerm)) : TTerm → Prop
  | .app "subst-pv" [sig, t, t'] =>
      (∀ bs gs e allowed, toTBinds? sig = some bs → Elab 0 gs t e →
        (∀ k v, lookupBind bs k = some v → closedAtom k = true → ∃ ev, Elab 0 gs v ev) →
        (∃ e', Elab 0 gs t' e') ∧
        (usesOnly allowed gs.length e = true →
          (∀ m ∈ allowed, ∃ k v, closedAtom k = true ∧ encTermNat k = m ∧
            lookupBind bs k = some v ∧ noPVar v = true) →
          noPVar t' = true) ∧
        (noULam t = true →
          (∀ k v, lookupBind bs k = some v → closedAtom k = true → noULam v = true) →
          noULam t' = true)) ∧
      (∀ bs gs e', toTBinds? sig = some bs → Elab 0 gs t' e' →
        (∀ k v, lookupBind bs k = some v → closedAtom k = true) →
        (∃ e, Elab 0 gs t e) ∧ (ttNoKind t' = true → ttNoKind t = true))
  | _ => True

private theorem spv_only_part5 :
    (dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++
      dkRulesPart5.take 33 ++ dkRulesPart5.drop 43 ++
      dkRulesPart6a ++ dkRulesPart6b).all (fun r => r.kind != .infer ||
        match r.concls with | [.app h _] => h != "subst-pv" && h != "@apply" | _ => false) = true := by
  decide +kernel

theorem substPv_extra_sound {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) {Γ sig t t'} (hΓ : CtxOnlyFamHeads Γ)
    (hd : SDerivable (DeduktiTheory store) Γ (.app "subst-pv" [sig, t, t'])) :
    SpvExtraCore Γ (.app "subst-pv" [sig, t, t']) := by
  refine dk_strong_ind SpvExtraCore
    (fun _ _ _ hc hm => by
      rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial)
    (fun _ _ _ ha => by
      obtain ⟨p, _, _, rfl, hm⟩ := hS.only_tables ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
    (fun Γ' r inst hc hrm hi hprems => ?_) hΓ hd
  cases inst with
  | mk prems concl =>
    by_cases hmem : r ∈ (dkRulesPart5.drop 33).take 10
    · obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
      simp only [dkRulesPart5, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
        List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        cases hconcls; dsimp only [PaperRule.nlocals, List.length] at hsol hpi hceq; rw [hceq]
        simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
        dsimp only [SpvExtraCore]
      · -- spv/srt
        refine ⟨fun _ _ e _ _ he _ => ⟨⟨e, he⟩, fun _ _ => rfl, fun hn _ => hn⟩,
          fun _ _ e' _ he' _ => ⟨⟨e', he'⟩, fun h => h⟩⟩
      · -- spv/const
        refine ⟨fun _ _ e _ _ he _ => ⟨⟨e, he⟩, fun _ _ => rfl, fun hn _ => hn⟩,
          fun _ _ e' _ he' _ => ⟨⟨e', he'⟩, fun h => h⟩⟩
      · -- spv/fv
        refine ⟨fun _ _ e _ _ he _ => ⟨⟨e, he⟩, fun _ _ => rfl, fun hn _ => hn⟩,
          fun _ _ e' _ he' _ => ⟨⟨e', he'⟩, fun h => h⟩⟩
      · -- spv/pv-hit
        obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
        have hlk := struct_sound hS hc (hprems _ List.mem_cons_self).1
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          StructCore] at hlk
        constructor
        · intro bs gs e allowed hbs he hok
          obtain ⟨hkc, rfl⟩ := he.inv_pvar
          rcases hlk bs hbs with ⟨hbad, _⟩ | ⟨v, hveq, hsome⟩
          · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
          · have hv' : hoSW τ 0 (.loc 2) = v := (List.cons.inj (TCalcSpec.Term.app.inj hveq).2).1
            subst hv'
            refine ⟨hok _ _ hsome hkc, fun hu hcov => ?_, fun _ hnu => hnu _ _ hsome hkc⟩
            have hnl : ¬ (gs.length + encTermNat (hoSW τ 0 (.loc 1)) < gs.length) := by omega
            simp only [usesOnly, Nat.zero_add, hnl, decide_false, Bool.false_or, Nat.add_sub_cancel_left, decide_eq_true_eq] at hu
            obtain ⟨k0, v0, _, henc, hlk0, hnp0⟩ := hcov _ hu
            have := encTermNat_inj henc; subst this
            rw [hsome] at hlk0; cases Option.some.inj hlk0; exact hnp0
        · intro bs gs _ hbs _ hkcAll
          rcases hlk bs hbs with ⟨hbad, _⟩ | ⟨v, _, hsome⟩
          · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
          · exact ⟨⟨_, .pvar (hkcAll _ _ hsome)⟩, fun _ => rfl⟩
      · -- spv/pv-miss
        obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
        have hlk := struct_sound hS hc (hprems _ List.mem_cons_self).1
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          StructCore] at hlk
        constructor
        · intro bs gs e allowed hbs he _
          obtain ⟨hkc, rfl⟩ := he.inv_pvar
          rcases hlk bs hbs with ⟨_, hnone⟩ | ⟨_, hbad, _⟩
          · refine ⟨⟨_, he⟩, fun hu hcov => ?_, fun _ _ => rfl⟩
            have hnl : ¬ (gs.length + encTermNat (hoSW τ 0 (.loc 1)) < gs.length) := by omega
            simp only [usesOnly, Nat.zero_add, hnl, decide_false, Bool.false_or, Nat.add_sub_cancel_left, decide_eq_true_eq] at hu
            obtain ⟨k0, v0, _, henc, hlk0, _⟩ := hcov _ hu
            have := encTermNat_inj henc; subst this
            rw [hnone] at hlk0; cases hlk0
          · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
        · intro _ _ e' _ he' _
          exact ⟨⟨e', he'⟩, fun _ => rfl⟩
      · -- spv/app
        obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
        have ihf := (hprems _ List.mem_cons_self).2
        have ihu := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        simp only [List.map, 
          SpvExtraCore] at ihf ihu
        constructor
        · intro bs gs e allowed hbs he hok
          obtain ⟨ef, eu, hf, hu, rfl⟩ := he.inv_app
          obtain ⟨⟨ef', hef'⟩, hnpf, hnuf⟩ := ihf.1 bs gs ef allowed hbs hf hok
          obtain ⟨⟨eu', heu'⟩, hnpu, hnuu⟩ := ihu.1 bs gs eu allowed hbs hu hok
          refine ⟨⟨.app ef' eu', .app hef' heu'⟩, fun huse hcov => ?_, fun hnu hoknu => ?_⟩
          · simp only [usesOnly, Bool.and_eq_true] at huse
            simp [noPVar, hnpf huse.1 hcov, hnpu huse.2 hcov]
          · simp only [noULam, Bool.and_eq_true] at hnu
            simp [noULam, hnuf hnu.1 hoknu, hnuu hnu.2 hoknu]
        · intro bs gs e' hbs he' h2
          obtain ⟨ef', eu', hf', hu', rfl⟩ := he'.inv_app
          obtain ⟨⟨ef, hef⟩, hkf⟩ := ihf.2 bs gs ef' hbs hf' h2
          obtain ⟨⟨eu, heu⟩, hku⟩ := ihu.2 bs gs eu' hbs hu' h2
          exact ⟨⟨.app ef eu, .app hef heu⟩, fun hk => by
            simp only [ttNoKind, Bool.and_eq_true] at hk ⊢; exact ⟨hkf hk.1, hku hk.2⟩⟩
      · -- spv/pi
        obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        have iha := (hprems _ List.mem_cons_self).2
        obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi1 (fun q hq => hprems q (List.mem_cons_of_mem _ hq))
        simp only [List.map, 
          SpvExtraCore] at iha
        constructor
        · intro bs gs e allowed hbs he hok
          obtain ⟨bb, ea, eb, hbeq, ha, hb, rfl⟩ := he.inv_pi
          obtain ⟨⟨ea', hea'⟩, hnpa, hnua⟩ := iha.1 bs gs ea allowed hbs ha hok
          have hτb := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
          let k := freshAbove bound (gs ++ L)
          have hbk : bound ≤ k := le_freshAbove _ _
          have hkgs : k ∉ gs := fun hm => not_mem_freshAbove _ _ (List.mem_append_left _ hm)
          have hkL : k ∉ L := fun hm => not_mem_freshAbove _ _ (List.mem_append_right _ hm)
          have hkbb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
          have ihb := (hL k hbk hkL).2
          simp only [List.map, 
            hoSW_updLoc_ne (by decide : (0 : Nat) ≠ 3), hoSW_beta1_updLoc (x := 3) hτb (by decide),
            SpvExtraCore] at ihb
          have hbo : Elab 0 (k :: gs) (hoSubst (hoBetaMap 0 [freshAtom k]) bb) eb :=
            (elab_open_zero_iff hkgs hkbb).mpr hb
          have hok' : ∀ k0 v, lookupBind bs k0 = some v → closedAtom k0 = true →
              ∃ ev, Elab 0 (k :: gs) v ev := fun k0 v hl hc0 =>
            let ⟨ev, hev⟩ := hok k0 v hl hc0; ⟨lift 1 0 ev, hev.cons_gs hkgs⟩
          obtain ⟨⟨eb', heb'⟩, hnpb, hnub⟩ := ihb.1 bs (k :: gs) eb allowed hbs hbo hok'
          obtain ⟨bb', hτb'⟩ := lam_of_apply_updLoc (by decide : (5 : Nat) ≠ 3) heb'
          rw [hoSW_beta1_updLoc (x := 3) hτb' (by decide)] at heb' hnpb hnub
          have hkbb' : k ∉ namesOf bb' := solWf_namesOf_lam hsol (by decide) hτb' hbk
          have hb' : Elab 1 gs bb' eb' := (elab_open_zero_iff hkgs hkbb').mp heb'
          have hlam_eq : hoSW τ 0 (.lam (.app "@apply" [.loc 5, .bvar 0])) = .lam bb' := by
            exact hoSW_eta_lam hτb'
          rw [hlam_eq]
          refine ⟨⟨.pi ea' eb', .pi hea' hb'⟩, fun huse hcov => ?_, fun hnu hoknu => ?_⟩
          · simp only [usesOnly, Bool.and_eq_true] at huse
            have hnpb' := hnpb (by simpa [List.length_cons] using huse.2) hcov
            simp [noPVar, hnpa huse.1 hcov, noPVar_open0_bwd hb' hnpb']
          · rw [hbeq] at hnu; simp only [noULam, Bool.and_eq_true] at hnu
            have hnub' := hnub (noULam_open0_fwd hb hnu.2) hoknu
            simp [noULam, hnua hnu.1 hoknu, noULam_open0_bwd hb' hnub']
        · intro bs gs e' hbs he' h2
          obtain ⟨bb', ea', eb', hbeq', ha', hb', rfl⟩ := he'.inv_pi
          obtain ⟨⟨ea, hea⟩, hka⟩ := iha.2 bs gs ea' hbs ha' h2
          have hτb' := hoSW_lam_eta_inv hbeq' (fun args h => elab_ne_apply (h ▸ hb'))
          let k := freshAbove bound (gs ++ L)
          have hbk : bound ≤ k := le_freshAbove _ _
          have hkgs : k ∉ gs := fun hm => not_mem_freshAbove _ _ (List.mem_append_left _ hm)
          have hkL : k ∉ L := fun hm => not_mem_freshAbove _ _ (List.mem_append_right _ hm)
          have hkbb' : k ∉ namesOf bb' := solWf_namesOf_lam hsol (by decide) hτb' hbk
          have ihb := (hL k hbk hkL).2
          simp only [List.map, 
            hoSW_updLoc_ne (by decide : (0 : Nat) ≠ 3), hoSW_beta1_updLoc (x := 3) hτb' (by decide),
            SpvExtraCore] at ihb
          obtain ⟨⟨eb, heb⟩, hkb⟩ := ihb.2 bs (k :: gs) eb' hbs ((elab_open_zero_iff hkgs hkbb').mpr hb') h2
          obtain ⟨bb, hτb⟩ := lam_of_apply_updLoc (by decide : (4 : Nat) ≠ 3) heb
          rw [hoSW_beta1_updLoc (x := 3) hτb (by decide)] at heb hkb
          have hkbb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
          have hb : Elab 1 gs bb eb := (elab_open_zero_iff hkgs hkbb).mp heb
          have hlam_eq : hoSW τ 0 (.lam (.app "@apply" [.loc 4, .bvar 0])) = .lam bb := by
            exact hoSW_eta_lam hτb
          rw [hlam_eq]
          refine ⟨⟨.pi ea eb, .pi hea hb⟩, fun hk => ?_⟩
          rw [hbeq'] at hk; simp only [ttNoKind, Bool.and_eq_true] at hk ⊢
          refine ⟨hka hk.1, ttNoKind_open0_bwd hb (hkb ?_)⟩
          exact ttNoKind_open0_fwd hb' hk.2
      · -- spv/lam
        obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        have iha := (hprems _ List.mem_cons_self).2
        obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi1 (fun q hq => hprems q (List.mem_cons_of_mem _ hq))
        simp only [List.map, 
          SpvExtraCore] at iha
        constructor
        · intro bs gs e allowed hbs he hok
          obtain ⟨bb, ea, eb, hbeq, ha, hb, rfl⟩ := he.inv_lam
          obtain ⟨⟨ea', hea'⟩, hnpa, hnua⟩ := iha.1 bs gs ea allowed hbs ha hok
          have hτb := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
          let k := freshAbove bound (gs ++ L)
          have hbk : bound ≤ k := le_freshAbove _ _
          have hkgs : k ∉ gs := fun hm => not_mem_freshAbove _ _ (List.mem_append_left _ hm)
          have hkL : k ∉ L := fun hm => not_mem_freshAbove _ _ (List.mem_append_right _ hm)
          have hkbb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
          have ihb := (hL k hbk hkL).2
          simp only [List.map, 
            hoSW_updLoc_ne (by decide : (0 : Nat) ≠ 3), hoSW_beta1_updLoc (x := 3) hτb (by decide),
            SpvExtraCore] at ihb
          have hok' : ∀ k0 v, lookupBind bs k0 = some v → closedAtom k0 = true →
              ∃ ev, Elab 0 (k :: gs) v ev := fun k0 v hl hc0 =>
            let ⟨ev, hev⟩ := hok k0 v hl hc0; ⟨lift 1 0 ev, hev.cons_gs hkgs⟩
          obtain ⟨⟨eb', heb'⟩, hnpb, hnub⟩ :=
            ihb.1 bs (k :: gs) eb allowed hbs ((elab_open_zero_iff hkgs hkbb).mpr hb) hok'
          obtain ⟨bb', hτb'⟩ := lam_of_apply_updLoc (by decide : (5 : Nat) ≠ 3) heb'
          rw [hoSW_beta1_updLoc (x := 3) hτb' (by decide)] at heb' hnpb hnub
          have hkbb' : k ∉ namesOf bb' := solWf_namesOf_lam hsol (by decide) hτb' hbk
          have hb' : Elab 1 gs bb' eb' := (elab_open_zero_iff hkgs hkbb').mp heb'
          have hlam_eq : hoSW τ 0 (.lam (.app "@apply" [.loc 5, .bvar 0])) = .lam bb' := by
            exact hoSW_eta_lam hτb'
          rw [hlam_eq]
          refine ⟨⟨.lam ea' eb', .lam hea' hb'⟩, fun huse hcov => ?_, fun hnu hoknu => ?_⟩
          · simp only [usesOnly, Bool.and_eq_true] at huse
            have hnpb' := hnpb (by simpa [List.length_cons] using huse.2) hcov
            simp [noPVar, hnpa huse.1 hcov, noPVar_open0_bwd hb' hnpb']
          · rw [hbeq] at hnu; simp only [noULam, Bool.and_eq_true] at hnu
            have hnub' := hnub (noULam_open0_fwd hb hnu.2) hoknu
            simp [noULam, hnua hnu.1 hoknu, noULam_open0_bwd hb' hnub']
        · intro bs gs e' hbs he' h2
          obtain ⟨bb', ea', eb', hbeq', ha', hb', rfl⟩ := he'.inv_lam
          obtain ⟨⟨ea, hea⟩, hka⟩ := iha.2 bs gs ea' hbs ha' h2
          have hτb' := hoSW_lam_eta_inv hbeq' (fun args h => elab_ne_apply (h ▸ hb'))
          let k := freshAbove bound (gs ++ L)
          have hbk : bound ≤ k := le_freshAbove _ _
          have hkgs : k ∉ gs := fun hm => not_mem_freshAbove _ _ (List.mem_append_left _ hm)
          have hkL : k ∉ L := fun hm => not_mem_freshAbove _ _ (List.mem_append_right _ hm)
          have hkbb' : k ∉ namesOf bb' := solWf_namesOf_lam hsol (by decide) hτb' hbk
          have ihb := (hL k hbk hkL).2
          simp only [List.map, 
            hoSW_updLoc_ne (by decide : (0 : Nat) ≠ 3), hoSW_beta1_updLoc (x := 3) hτb' (by decide),
            SpvExtraCore] at ihb
          obtain ⟨⟨eb, heb⟩, hkb⟩ := ihb.2 bs (k :: gs) eb' hbs ((elab_open_zero_iff hkgs hkbb').mpr hb') h2
          obtain ⟨bb, hτb⟩ := lam_of_apply_updLoc (by decide : (4 : Nat) ≠ 3) heb
          rw [hoSW_beta1_updLoc (x := 3) hτb (by decide)] at heb hkb
          have hkbb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
          have hb : Elab 1 gs bb eb := (elab_open_zero_iff hkgs hkbb).mp heb
          have hlam_eq : hoSW τ 0 (.lam (.app "@apply" [.loc 4, .bvar 0])) = .lam bb := by
            exact hoSW_eta_lam hτb
          rw [hlam_eq]
          refine ⟨⟨.lam ea eb, .lam hea hb⟩, fun hk => ?_⟩
          rw [hbeq'] at hk; simp only [ttNoKind, Bool.and_eq_true] at hk ⊢
          refine ⟨hka hk.1, ttNoKind_open0_bwd hb (hkb ?_)⟩
          exact ttNoKind_open0_fwd hb' hk.2
      · -- spv/ulam
        obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi (fun q hq => hprems q hq)
        constructor
        · intro bs gs e allowed hbs he hok
          obtain ⟨bb, ea, eb, hbeq, hb, rfl⟩ := he.inv_ulam
          have hτb := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
          let k := freshAbove bound (gs ++ L)
          have hbk : bound ≤ k := le_freshAbove _ _
          have hkgs : k ∉ gs := fun hm => not_mem_freshAbove _ _ (List.mem_append_left _ hm)
          have hkL : k ∉ L := fun hm => not_mem_freshAbove _ _ (List.mem_append_right _ hm)
          have hkbb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
          have ihb := (hL k hbk hkL).2
          simp only [List.map, 
            hoSW_updLoc_ne (by decide : (1 : Nat) ≠ 0), hoSW_beta1_updLoc (x := 0) hτb (by decide),
            SpvExtraCore] at ihb
          have hok' : ∀ k0 v, lookupBind bs k0 = some v → closedAtom k0 = true →
              ∃ ev, Elab 0 (k :: gs) v ev := fun k0 v hl hc0 =>
            let ⟨ev, hev⟩ := hok k0 v hl hc0; ⟨lift 1 0 ev, hev.cons_gs hkgs⟩
          obtain ⟨⟨eb', heb'⟩, hnpb, _⟩ :=
            ihb.1 bs (k :: gs) eb allowed hbs ((elab_open_zero_iff hkgs hkbb).mpr hb) hok'
          obtain ⟨bb', hτb'⟩ := lam_of_apply_updLoc (by decide : (3 : Nat) ≠ 0) heb'
          rw [hoSW_beta1_updLoc (x := 0) hτb' (by decide)] at heb' hnpb
          have hkbb' : k ∉ namesOf bb' := solWf_namesOf_lam hsol (by decide) hτb' hbk
          have hb' : Elab 1 gs bb' eb' := (elab_open_zero_iff hkgs hkbb').mp heb'
          have hlam_eq : hoSW τ 0 (.lam (.app "@apply" [.loc 3, .bvar 0])) = .lam bb' := by
            exact hoSW_eta_lam hτb'
          rw [hlam_eq]
          exact ⟨⟨.lam ea eb', .ulam hb'⟩, fun huse hcov => by
            simp only [usesOnly, Bool.and_eq_true] at huse
            simp only [noPVar]
            exact noPVar_open0_bwd hb' (hnpb (by simpa [List.length_cons] using huse.2) hcov),
            fun hnu _ => by simp [noULam] at hnu⟩
        · intro bs gs e' hbs he' h2
          obtain ⟨bb', ea', eb', hbeq', hb', rfl⟩ := he'.inv_ulam
          have hτb' := hoSW_lam_eta_inv hbeq' (fun args h => elab_ne_apply (h ▸ hb'))
          let k := freshAbove bound (gs ++ L)
          have hbk : bound ≤ k := le_freshAbove _ _
          have hkgs : k ∉ gs := fun hm => not_mem_freshAbove _ _ (List.mem_append_left _ hm)
          have hkL : k ∉ L := fun hm => not_mem_freshAbove _ _ (List.mem_append_right _ hm)
          have hkbb' : k ∉ namesOf bb' := solWf_namesOf_lam hsol (by decide) hτb' hbk
          have ihb := (hL k hbk hkL).2
          simp only [List.map, 
            hoSW_updLoc_ne (by decide : (1 : Nat) ≠ 0), hoSW_beta1_updLoc (x := 0) hτb' (by decide),
            SpvExtraCore] at ihb
          obtain ⟨⟨eb, heb⟩, hkb⟩ := ihb.2 bs (k :: gs) eb' hbs ((elab_open_zero_iff hkgs hkbb').mpr hb') h2
          obtain ⟨bb, hτb⟩ := lam_of_apply_updLoc (by decide : (2 : Nat) ≠ 0) heb
          rw [hoSW_beta1_updLoc (x := 0) hτb (by decide)] at heb hkb
          have hkbb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
          have hb : Elab 1 gs bb eb := (elab_open_zero_iff hkgs hkbb).mp heb
          have hlam_eq : hoSW τ 0 (.lam (.app "@apply" [.loc 2, .bvar 0])) = .lam bb := by
            exact hoSW_eta_lam hτb
          rw [hlam_eq]
          refine ⟨⟨.lam ea' eb, .ulam hb⟩, fun hk => ?_⟩
          rw [hbeq'] at hk; simp only [ttNoKind] at hk ⊢
          refine ttNoKind_open0_bwd hb (hkb ?_)
          exact ttNoKind_open0_fwd hb' hk
      · -- spv/plam (unreachable for `Elab`)
        have hno : ∀ {gs e t}, Elab 0 gs t e → ∀ b, t = .app "PatLam" [b] → False := by
          intro gs e t ht b heq
          cases ht <;> first | cases heq | exact absurd (TCalcSpec.Term.app.inj heq).1 (by decide)
        exact ⟨fun _ _ _ _ _ he _ => (hno he _ rfl).elim,
               fun _ _ _ _ he' _ => (hno he' _ rfl).elim⟩
    · have hother : r ∈ dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++
          dkRulesPart5.take 33 ++ dkRulesPart5.drop 43 ++
          dkRulesPart6a ++ dkRulesPart6b := by
        simp only [dkRules, List.mem_append] at hrm ⊢
        rcases hrm with ((((h2 | h3) | h4) | h5) | h6a) | h6b
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h4))))
        · rcases List.mem_append.mp ((List.take_append_drop 33 dkRulesPart5).symm ▸ h5) with h5a | h5b
          · exact Or.inl (Or.inl (Or.inl (Or.inr h5a)))
          · rcases List.mem_append.mp ((List.take_append_drop 10 (dkRulesPart5.drop 33)).symm ▸ h5b) with h5m | h5c
            · exact (hmem h5m).elim
            · rw [List.drop_drop] at h5c; exact Or.inl (Or.inl (Or.inr h5c))
        · exact Or.inl (Or.inr h6a)
        · exact Or.inr h6b
      have hall := List.all_eq_true.mp spv_only_part5 r hother
      obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
      simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall
      cases c with
      | app ch _ =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hall
          rw [hceq, hoSW_app_of_ne hall.2]; dsimp only [SpvExtraCore]; split
          · rename_i heq; exact (hall.1 (TCalcSpec.Term.app.inj heq).1).elim
          · trivial
      | _ => simp at hall


def AsubExtraCore : TTerm → Prop
  | .app "apply-sub" [sub, t, out] | .app "asub-fuel" [_, sub, t, out] =>
      (∀ bs gs e', toTBinds? sub = some bs → Elab 0 gs out e' →
        (∀ k v, lookupBind bs k = some v → closedAtom k = true) →
        (∃ e, Elab 0 gs t e) ∧ (ttNoKind out = true → ttNoKind t = true)) ∧
      (∀ bs gs e, toTBinds? sub = some bs → Elab 0 gs t e →
        (∀ k v, lookupBind bs k = some v → closedAtom k = true → ∃ ev, Elab 0 gs v ev) →
        (∃ e', Elab 0 gs out e') ∧
        (noULam t = true →
          (∀ k v, lookupBind bs k = some v → closedAtom k = true → noULam v = true) →
          noULam out = true))
  | _ => True

private theorem asub_only_part5 :
    (dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++
      dkRulesPart5.take 43 ++ dkRulesPart5.drop 47 ++
      dkRulesPart6a ++ dkRulesPart6b).all (fun r => r.kind != .infer ||
        match r.concls with
        | [.app h _] => h != "apply-sub" && h != "asub-fuel" && h != "@apply"
        | _ => false) = true := by
  decide +kernel

theorem applySub_extra_sound {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) {Γ sub t out} (hΓ : CtxOnlyFamHeads Γ)
    (hd : SDerivable (DeduktiTheory store) Γ (.app "apply-sub" [sub, t, out])) :
    AsubExtraCore (.app "apply-sub" [sub, t, out]) := by
  refine dk_strong_ind (fun _ j => AsubExtraCore j)
    (fun _ _ _ hc hm => by
      rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial)
    (fun _ _ _ ha => by
      obtain ⟨p, _, _, rfl, hm⟩ := hS.only_tables ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
    (fun Γ' r inst hc hrm hi hprems => ?_) hΓ hd
  cases inst with
  | mk prems concl =>
    by_cases hmem : r ∈ (dkRulesPart5.drop 43).take 4
    · obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
      simp only [dkRulesPart5, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
        List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      all_goals
        cases hconcls; dsimp only [PaperRule.nlocals, List.length] at hsol hpi hceq; rw [hceq]
        simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
        dsimp only [AsubExtraCore]
      · -- asub/nil
        exact ⟨fun _ _ e' _ he' _ => ⟨⟨e', he'⟩, fun h => h⟩,
          fun _ _ e _ he _ => ⟨⟨e, he⟩, fun h _ => h⟩⟩
      · -- asub/go
        obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
        have ih := (hprems _ List.mem_cons_self).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          AsubExtraCore] at ih
        exact ih
      · -- asub/same
        exact ⟨fun _ _ e' _ he' _ => ⟨⟨e', he'⟩, fun h => h⟩,
          fun _ _ e _ he _ => ⟨⟨e, he⟩, fun h _ => h⟩⟩
      · -- asub/step
        obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨_, hpi2⟩ := inv_prem_neq hpi1
        obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
        have hsp := substPv_extra_sound hS hc (hprems _ List.mem_cons_self).1
        have ih := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        dsimp only [List.map, SpvExtraCore, AsubExtraCore] at hsp ih
        constructor
        · intro bs gs e' hbs he' hkc
          obtain ⟨⟨em, hem⟩, hkm⟩ := ih.1 bs gs e' hbs he' hkc
          obtain ⟨⟨et, het⟩, hkt⟩ := hsp.2 bs gs em hbs hem hkc
          exact ⟨⟨et, het⟩, fun hk => hkt (hkm hk)⟩
        · intro bs gs e hbs he hok
          obtain ⟨⟨em, hem⟩, _, hnum⟩ := hsp.1 bs gs e [] hbs he hok
          obtain ⟨⟨eo, heo⟩, hnuo⟩ := ih.2 bs gs em hbs hem hok
          exact ⟨⟨eo, heo⟩, fun hn hokn => hnuo (hnum hn hokn) hokn⟩
    · have hother : r ∈ dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++
          dkRulesPart5.take 43 ++ dkRulesPart5.drop 47 ++
          dkRulesPart6a ++ dkRulesPart6b := by
        simp only [dkRules, List.mem_append] at hrm ⊢
        rcases hrm with ((((h2 | h3) | h4) | h5) | h6a) | h6b
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h4))))
        · rcases List.mem_append.mp ((List.take_append_drop 43 dkRulesPart5).symm ▸ h5) with h5a | h5b
          · exact Or.inl (Or.inl (Or.inl (Or.inr h5a)))
          · rcases List.mem_append.mp ((List.take_append_drop 4 (dkRulesPart5.drop 43)).symm ▸ h5b) with h5m | h5c
            · exact (hmem h5m).elim
            · rw [List.drop_drop] at h5c; exact Or.inl (Or.inl (Or.inr h5c))
        · exact Or.inl (Or.inr h6a)
        · exact Or.inr h6b
      have hall := List.all_eq_true.mp asub_only_part5 r hother
      obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
      simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall
      cases c with
      | app ch _ =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hall
          rw [hceq, hoSW_app_of_ne hall.2]; dsimp only [AsubExtraCore]; split
          · rename_i heq; exact (hall.1.1 (TCalcSpec.Term.app.inj heq).1).elim
          · rename_i heq; exact (hall.1.2 (TCalcSpec.Term.app.inj heq).1).elim
          · trivial
      | _ => simp at hall

theorem usesOnly_lift (allowed : List Nat) (g : Nat) :
    ∀ (t : LF.Term) (d : Nat), usesOnly allowed d t = true →
      usesOnly allowed (d + g) (lift g d t) = true
  | .var i, d, h => by
      by_cases hi : i < d
      · have h2 : i < d + g := by omega
        simp [lift, hi, usesOnly, h2]
      · simp only [usesOnly, hi, decide_false, Bool.false_or, decide_eq_true_eq] at h
        have h2 : ¬ i + g < d + g := by omega
        simp only [lift, hi, ↓reduceIte, usesOnly, h2, decide_false, Bool.false_or, decide_eq_true_eq]
        have : i + g - (d + g) = i - d := by omega
        rwa [this]
  | .srt _, _, _ | .con _, _, _ => rfl
  | .app f u, d, h => by
      simp only [usesOnly, Bool.and_eq_true] at h
      simp [lift, usesOnly, usesOnly_lift allowed g f d h.1, usesOnly_lift allowed g u d h.2]
  | .pi a b, d, h => by
      simp only [usesOnly, Bool.and_eq_true] at h
      simp only [lift, usesOnly, Bool.and_eq_true, usesOnly_lift allowed g a d h.1, true_and]
      have : d + g + 1 = d + 1 + g := by omega
      rw [this]; exact usesOnly_lift allowed g b (d + 1) h.2
  | .lam a b, d, h => by
      simp only [usesOnly, Bool.and_eq_true] at h
      simp only [lift, usesOnly, Bool.and_eq_true, usesOnly_lift allowed g a d h.1, true_and]
      have : d + g + 1 = d + 1 + g := by omega
      rw [this]; exact usesOnly_lift allowed g b (d + 1) h.2

private def whenMOkElab (res : TTerm) (P : TTerm → Prop) : Prop :=
  match res with | .app "m-ok" [s'] => P s' | _ => True

private def whenRwHitElab (res : TTerm) (P : TTerm → TTerm → Prop) : Prop :=
  match res with | .app "rw-hit" [u, tail] => P u tail | _ => True

/-- Unconditional elaboration + `noPVar` + `noULam` motive for `whnf` (zero left-linearity,
    zero `allTransparentNoULam`, zero confluence, zero SR!). -/
private def WhnfElabCore (env : DeduktiEnv) : TTerm → Prop
  | .app "match-pat" [sig, p, t, res] =>
      whenMOkElab res (fun sig' =>
        ∀ bs gs ep et chkNP chkNU,
          toTBinds? sig = some bs → BindElabOk env gs bs chkNP chkNU →
          toLFTerm? 0 [] p = some ep → Elab 0 gs t et →
          (chkNP = true → noPVar t = true) →
          (chkNU = true → env.allTransparentNoULam → noULam t = true) →
          ∃ bs', toTBinds? sig' = some bs' ∧ ExtendsBind bs bs' ∧
            BindElabOk env gs bs' chkNP chkNU ∧ CoversPVars bs' (patternVars ep))
  | .app "match-pats" [sig, ps, xs, res] =>
      whenMOkElab res (fun sig' =>
        ∀ bs gs lps lxs eps exs chkNP chkNU,
          toTBinds? sig = some bs → BindElabOk env gs bs chkNP chkNU →
          toTList? ps = some lps → toTList? xs = some lxs →
          List.Forall₂ (fun p ep => toLFTerm? 0 [] p = some ep) lps eps →
          List.Forall₂ (fun x ex => Elab 0 gs x ex) lxs exs →
          (chkNP = true → ∀ x ∈ lxs, noPVar x = true) →
          (chkNU = true → env.allTransparentNoULam → ∀ x ∈ lxs, noULam x = true) →
          ∃ bs', toTBinds? sig' = some bs' ∧ ExtendsBind bs bs' ∧
            BindElabOk env gs bs' chkNP chkNU ∧ CoversPVars bs' (eps.map patternVars).flatten)
  | .app "try-rules" [rs, args, res] =>
      whenRwHitElab res (fun rhs2 tail =>
        ∀ (rrs : List RuleRecord) gs largs eargs,
          (∀ rr ∈ rrs, rr ∈ env.allRules) →
          rs = mkTList (rrs.map RuleRecord.raw) →
          toTList? args = some largs →
          List.Forall₂ (fun a ea => Elab 0 gs a ea) largs eargs →
          ∃ ltail etail erhs2,
            tail = mkTList ltail ∧ Elab 0 gs rhs2 erhs2 ∧
            List.Forall₂ (fun a ea => Elab 0 gs a ea) ltail etail ∧
            ((∀ a ∈ largs, noPVar a = true) → noPVar rhs2 = true ∧ ∀ a ∈ ltail, noPVar a = true) ∧
            (env.allTransparentNoULam → (∀ a ∈ largs, noULam a = true) →
              noULam rhs2 = true ∧ ∀ a ∈ ltail, noULam a = true))
  | .app "whnf" [t, out] =>
      ∀ gs et, Elab 0 gs t et →
        ∃ eout, Elab 0 gs out eout ∧ isWhnfTTerm out ∧
          (noPVar t = true → noPVar out = true) ∧
          (env.allTransparentNoULam → noULam t = true → noULam out = true)
  | .app "whnf-sp" [h, args, out] =>
      ∀ gs largs eh eargs,
        toTList? args = some largs → Elab 0 gs h eh →
        List.Forall₂ (fun a ea => Elab 0 gs a ea) largs eargs →
        ∃ eout, Elab 0 gs out eout ∧ isWhnfTTerm out ∧
          (noPVar h = true → (∀ a ∈ largs, noPVar a = true) → noPVar out = true) ∧
          (env.allTransparentNoULam → noULam h = true → (∀ a ∈ largs, noULam a = true) →
            noULam out = true)
  | _ => True

private theorem whnfElab_non_whnf_all :
    (dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++ dkRulesPart5 ++
      dkRulesPart6a.take 15 ++ dkRulesPart6b).all (fun r => r.kind != .infer ||
        match r.concls with
        | [.app h _] =>
            h != "match-pat" && h != "match-pats" && h != "try-rules" &&
            h != "whnf" && h != "whnf-sp" && h != "@apply"
        | _ => false) = true := by
  decide +kernel

private theorem whnf_elab_mp {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) {Γ r prems concl} (hctx : CtxOnlyFamHeads Γ)
    (hr : r ∈ (dkRulesPart6a.drop 15).take 17)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ p ∈ prems,
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ WhnfElabCore env j') Γ p) :
    WhnfElabCore env concl := by
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart6a, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls; dsimp only [PaperRule.nlocals, List.length] at hsol hpi hceq; rw [hceq]
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    simp only [WhnfElabCore]
  -- 1. mp/pv-new
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hlk := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hlk
    intro bs gs ep et chkNP chkNU hbs hok hep het hnp hnu
    obtain ⟨hkc, rfl⟩ := (elab_of_toLFTerm? hep).inv_pvar
    rcases hlk bs hbs with ⟨_, hnone⟩ | ⟨_, hbad, _⟩
    · refine ⟨(hoSW τ 0 (.loc 1), hoSW τ 0 (.loc 2)) :: bs, by simp [toTBinds?, hbs],
        extendsBind_cons_none hnone, bindElabOk_cons hok ⟨et, het⟩ hnp hnu, ?_⟩
      intro m hm; simp only [patternVars, List.mem_singleton, Nat.zero_add, List.length_nil] at hm
      subst hm
      exact ⟨hoSW τ 0 (.loc 1), hoSW τ 0 (.loc 2), hkc, rfl, by simp [lookupBind, termEqB_iff]⟩
    · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
  -- 2. mp/pv-eq
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hlk := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hlk
    intro bs gs ep _ chkNP chkNU hbs hok hep _ _ _
    obtain ⟨hkc, rfl⟩ := (elab_of_toLFTerm? hep).inv_pvar
    rcases hlk bs hbs with ⟨hbad, _⟩ | ⟨v, _, hsome⟩
    · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
    · refine ⟨bs, hbs, extendsBind_refl bs, hok, ?_⟩
      intro m hm; simp only [patternVars, List.mem_singleton, Nat.zero_add, List.length_nil] at hm
      subst hm; exact ⟨hoSW τ 0 (.loc 1), v, hkc, rfl, hsome⟩
  -- 3. mp/pv-neq
  · trivial
  -- 4. mp/const-hit
  · intro bs _ ep _ _ _ hbs hok hep _ _ _
    obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? hep).inv_const
    exact ⟨bs, hbs, extendsBind_refl bs, hok, fun _ h => by simp [patternVars] at h⟩
  -- 5..6. mp/const-ar, mp/const-hd
  · trivial
  · trivial
  -- 7. mp/app-ok
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
    obtain ⟨ps4, rfl, _⟩ := inv_prem_atom hpi3
    have hsp1 := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have hw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have hsp2 := struct_sound hS hctx (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
    have hmps := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, WhnfElabCore] at hsp1 hw hsp2 hmps
    dsimp only [whenMOkElab]
    split
    · rename_i sig' hres
      rw [hres] at hmps; dsimp only [whenMOkElab] at hmps
      intro bs gs ep et chkNP chkNU hbs hok hep het hnp hnu
      obtain ⟨h1, lps, hsp1eq, _, hp_eq⟩ := hsp1 [] rfl
      have h1a := (TCalcSpec.Term.app.inj hsp1eq).2
      have hh1 : h1 = .app "Const" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 3)] := (List.cons.inj h1a).1.symm
      have hlps : hoSW τ 0 (.loc 4) = mkTList lps := (List.cons.inj (List.cons.inj h1a).2).1
      subst hh1; dsimp only [mkTAppSpine] at hp_eq; rw [hp_eq] at hep
      obtain ⟨ehp, eps, hehp, hpsEl, rfl⟩ := toLFTerm?_mkTAppSpine_iff.mp hep
      obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? hehp).inv_const
      obtain ⟨etw, hetw, _, hnpw, hnuw⟩ := hw gs et het
      obtain ⟨h2, largs, hsp2eq, _, htw_eq⟩ := hsp2 [] rfl
      have h2a := (TCalcSpec.Term.app.inj hsp2eq).2
      have hlargs : hoSW τ 0 (.loc 7) = mkTList largs := (List.cons.inj (List.cons.inj h2a).2).1
      dsimp only [mkTAppSpine] at htw_eq; rw [htw_eq] at hetw
      obtain ⟨_, eargs, _, heargs, _⟩ := elab_mkTAppSpine_iff.mp hetw
      have hnpArgs : chkNP = true → ∀ a ∈ largs, noPVar a = true := fun hc =>
        (noPVar_mkTAppSpine.mp (htw_eq ▸ hnpw (hnp hc))).2
      have hnuArgs : chkNU = true → env.allTransparentNoULam → ∀ a ∈ largs, noULam a = true := fun hc hanu =>
        (noULam_mkTAppSpine.mp (htw_eq ▸ hnuw hanu (hnu hc hanu))).2
      obtain ⟨bs', hbs', hext, hok', hcov⟩ :=
        hmps bs gs lps largs eps eargs chkNP chkNU hbs hok (hlps ▸ toTList?_mkTList lps)
          (hlargs ▸ toTList?_mkTList largs) hpsEl heargs hnpArgs hnuArgs
      exact ⟨bs', hbs', hext, hok', by simpa [patternVars_mkAppSpine, patternVars] using hcov⟩
    · trivial
  -- 8. mp/app-hd
  · trivial
  -- 9. mps/nil
  · intro bs _ lps lxs eps exs _ _ hbs hok hps hxs hpe hxe _ _
    cases hps; cases hxs; cases hpe; cases hxe
    exact ⟨bs, hbs, extendsBind_refl bs, hok, fun _ h => by simp at h⟩
  -- 10..11. mps/len1, mps/len2
  · trivial
  · trivial
  -- 12. mps/step-ok
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have ih1 := (hprems _ List.mem_cons_self).2
    have ih2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      WhnfElabCore, whenMOkElab] at ih1 ih2
    dsimp only [whenMOkElab]
    split
    · rename_i sig' hres
      rw [hres] at ih2
      intro bs gs lps lxs eps exs chkNP chkNU hbs hok hps hxs hpe hxe hnp hnu
      simp only [toTList?, Option.map_eq_some_iff] at hps hxs
      obtain ⟨rp, hrp, rfl⟩ := hps; obtain ⟨rx, hrx, rfl⟩ := hxs
      cases hpe with | cons hp hpr =>
      cases hxe with | cons hx hxr =>
      obtain ⟨bs1, hbs1, he1, hok1, hc1⟩ :=
        ih1 bs gs _ _ chkNP chkNU hbs hok hp hx (fun c => hnp c _ List.mem_cons_self)
          (fun c h => hnu c h _ List.mem_cons_self)
      obtain ⟨bs2, hbs2, he2, hok2, hc2⟩ :=
        ih2 bs1 gs rp rx _ _ chkNP chkNU hbs1 hok1 hrp hrx hpr hxr
          (fun c a ha => hnp c a (List.mem_cons_of_mem _ ha))
          (fun c h a ha => hnu c h a (List.mem_cons_of_mem _ ha))
      refine ⟨bs2, hbs2, extendsBind_trans he1 he2, hok2, fun m hm => ?_⟩
      simp only [List.map_cons, List.flatten_cons, List.mem_append] at hm
      rcases hm with h1 | h2
      · exact coversPVars_mono he2 hc1 m h1
      · exact hc2 m h2
    · trivial
  -- 13..14. mps/step-no, tr/nil
  · trivial
  · trivial
  -- 15. tr/short
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have ih := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    dsimp only [List.map, WhnfElabCore] at ih
    dsimp only [whenRwHitElab]
    split
    · rename_i u tail hres
      rw [hres] at ih; dsimp only [whenRwHitElab] at ih
      intro rrs gs largs eargs hmem hrs hargs heargs
      cases rrs with
      | nil => exact absurd (TCalcSpec.Term.app.inj hrs).1 (by decide)
      | cons _ rest =>
          have htl := (List.cons.inj (List.cons.inj (TCalcSpec.Term.app.inj hrs).2).2).1
          exact ih rest gs largs eargs (fun r hr => hmem r (List.mem_cons_of_mem _ hr))
            htl hargs heargs
    · trivial
  -- 16. tr/hit
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have hpf := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have imp := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have hsp := substPv_extra_sound hS hctx
      (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, WhnfElabCore, whenMOkElab, SpvExtraCore] at hpf imp hsp
    intro rrs gs largs eargs hmem hrs hargs heargs
    cases rrs with
    | nil => exact absurd (TCalcSpec.Term.app.inj hrs).1 (by decide)
    | cons rr rest =>
        have hhd := (List.cons.inj (TCalcSpec.Term.app.inj hrs).2).1
        rw [rr.rawEq] at hhd
        have hra := (TCalcSpec.Term.app.inj hhd).2
        have hspa := (TCalcSpec.Term.app.inj (List.cons.inj (List.cons.inj hra).2).1).2
        have hps_eq : hoSW τ 0 (.loc 0) = mkTList rr.ps := (List.cons.inj (List.cons.inj hspa).2).1
        have hrhs_eq : hoSW τ 0 (.loc 5) = rr.rhs :=
          (List.cons.inj (List.cons.inj (List.cons.inj hra).2).2).1
        rcases hpf rr.ps largs (hps_eq ▸ toTList?_mkTList rr.ps) hargs with
          ⟨hbad, _⟩ | ⟨lpre, ltail, hok_eq, _, hlargs_eq⟩
        · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
        · have hoa := (TCalcSpec.Term.app.inj hok_eq).2
          have hpre_eq : hoSW τ 0 (.loc 2) = mkTList lpre := (List.cons.inj hoa).1
          have htail_eq : hoSW τ 0 (.loc 3) = mkTList ltail := (List.cons.inj (List.cons.inj hoa).2).1
          rw [hlargs_eq] at heargs
          obtain ⟨epre, etail, _, hpreEl, htailEl⟩ := forall2_split_append heargs
          obtain ⟨bs0, hbs0, _, hok0, _⟩ :=
            imp [] gs rr.ps lpre rr.eps epre false false rfl
              (fun _ _ h => by cases h) (hps_eq ▸ toTList?_mkTList rr.ps)
              (hpre_eq ▸ toTList?_mkTList lpre) rr.psElab hpreEl
              (fun h => by cases h) (fun h => by cases h)
          have hwk := rr.rhsElab.weaken_nil gs
          rw [← hrhs_eq] at hwk
          obtain ⟨⟨erhs2, herhs2⟩, _, _⟩ :=
            hsp.1 bs0 gs (lift gs.length 0 rr.erhs) [] hbs0 hwk
              (fun k v hl hc => (hok0 k v hl hc).1)
          refine ⟨ltail, etail, erhs2, htail_eq, herhs2, htailEl, fun hnp => ?_, fun hanu hnu => ?_⟩
          · obtain ⟨bs', hbs', _, hok', hcov⟩ :=
              imp [] gs rr.ps lpre rr.eps epre true false rfl
                (fun _ _ h => by cases h) (hps_eq ▸ toTList?_mkTList rr.ps)
                (hpre_eq ▸ toTList?_mkTList lpre) rr.psElab hpreEl
                (fun _ a ha => hnp a (hlargs_eq ▸ List.mem_append_left _ ha))
                (fun h => by cases h)
            have ⟨_, hnpr, _⟩ :=
              hsp.1 bs' gs (lift gs.length 0 rr.erhs) (rr.eps.map patternVars).flatten hbs' hwk
                (fun k v hl hc => (hok' k v hl hc).1)
            refine ⟨hnpr ?_ ?_, fun a ha => hnp a (hlargs_eq ▸ List.mem_append_right _ ha)⟩
            · have := usesOnly_lift (patternVars rr.lhsLF) gs.length rr.erhs 0 rr.rhsVarsBound
              simpa [RuleRecord.lhsLF, patternVars_mkAppSpine, patternVars] using this
            · intro m hm
              obtain ⟨k0, v0, hkc, henc, hlk0⟩ := hcov m hm
              exact ⟨k0, v0, hkc, henc, hlk0, (hok' k0 v0 hlk0 hkc).2.1 rfl⟩
          · obtain ⟨bsU, hbsU, _, hokU, _⟩ :=
              imp [] gs rr.ps lpre rr.eps epre false true rfl
                (fun _ _ h => by cases h) (hps_eq ▸ toTList?_mkTList rr.ps)
                (hpre_eq ▸ toTList?_mkTList lpre) rr.psElab hpreEl
                (fun h => by cases h)
                (fun _ _ a ha => hnu a (hlargs_eq ▸ List.mem_append_left _ ha))
            have ⟨_, _, hnur⟩ := hsp.1 bsU gs (lift gs.length 0 rr.erhs) [] hbsU hwk
              (fun k v hl hc => (hokU k v hl hc).1)
            exact ⟨hnur (hrhs_eq ▸ hanu.2 rr (hmem rr List.mem_cons_self))
                (fun k v hl hc => (hokU k v hl hc).2.2 rfl hanu),
              fun a ha => hnu a (hlargs_eq ▸ List.mem_append_right _ ha)⟩
  -- 17. tr/miss
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have ih := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    dsimp only [List.map, WhnfElabCore] at ih
    dsimp only [whenRwHitElab]
    split
    · rename_i u tail hres
      rw [hres] at ih; dsimp only [whenRwHitElab] at ih
      intro rrs gs largs eargs hmem hrs hargs heargs
      cases rrs with
      | nil => exact absurd (TCalcSpec.Term.app.inj hrs).1 (by decide)
      | cons _ rest =>
          have htl := (List.cons.inj (List.cons.inj (TCalcSpec.Term.app.inj hrs).2).2).1
          exact ih rest gs largs eargs (fun r hr => hmem r (List.mem_cons_of_mem _ hr))
            htl hargs heargs
    · trivial

private theorem whnf_elab_wsp {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) {Γ r prems concl} (hctx : CtxOnlyFamHeads Γ)
    (hr : r ∈ dkRulesPart6a.drop 32)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ p ∈ prems,
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ WhnfElabCore env j') Γ p) :
    WhnfElabCore env concl := by
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart6a, List.drop_succ_cons, List.drop_zero, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls; dsimp only [PaperRule.nlocals, List.length] at hsol hpi hceq; rw [hceq]
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    simp only [WhnfElabCore]
  -- 1. whnf/root
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have hsp := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have iw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, WhnfElabCore] at hsp iw
    intro gs et het
    obtain ⟨hh, lall, hspeq, _, hteq⟩ := hsp [] rfl
    have hsa := (TCalcSpec.Term.app.inj hspeq).2
    have hh' : hoSW τ 0 (.loc 1) = hh := (List.cons.inj hsa).1
    have ha' : hoSW τ 0 (.loc 2) = mkTList lall := (List.cons.inj (List.cons.inj hsa).2).1
    dsimp only [mkTAppSpine] at hteq
    obtain ⟨eh, eall, heh, heall, _⟩ := elab_mkTAppSpine_iff.mp (hteq ▸ het)
    obtain ⟨eo, heo, hwo, hnp, hnu⟩ := iw gs lall eh eall (ha' ▸ toTList?_mkTList lall) (hh' ▸ heh) heall
    exact ⟨eo, heo, hwo,
      fun h => let p := noPVar_mkTAppSpine.mp (hteq ▸ h); hnp (hh' ▸ p.1) p.2,
      fun hanu h => let p := noULam_mkTAppSpine.mp (hteq ▸ h); hnu hanu (hh' ▸ p.1) p.2⟩
  -- 2. wsp/app
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have hsp := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have iw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, WhnfElabCore] at hsp iw
    intro gs largs eh eargs hargs heh heargs
    obtain ⟨hh, lall, hspeq, _, hteq⟩ := hsp largs hargs
    have hsa := (TCalcSpec.Term.app.inj hspeq).2
    have hh' : hoSW τ 0 (.loc 3) = hh := (List.cons.inj hsa).1
    have ha' : hoSW τ 0 (.loc 4) = mkTList lall := (List.cons.inj (List.cons.inj hsa).2).1
    have hcomb := elab_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩
    obtain ⟨eh', eall, heh', heall, _⟩ := elab_mkTAppSpine_iff.mp (hteq ▸ hcomb)
    obtain ⟨eo, heo, hwo, hnp, hnu⟩ := iw gs lall eh' eall (ha' ▸ toTList?_mkTList lall) (hh' ▸ heh') heall
    exact ⟨eo, heo, hwo,
      fun h1 h2 => let p := noPVar_mkTAppSpine.mp (hteq ▸ noPVar_mkTAppSpine.mpr ⟨h1, h2⟩); hnp (hh' ▸ p.1) p.2,
      fun hanu h1 h2 => let p := noULam_mkTAppSpine.mp (hteq ▸ noULam_mkTAppSpine.mpr ⟨h1, h2⟩); hnu hanu (hh' ▸ p.1) p.2⟩
  -- 3. wsp/beta-l
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have iw := (hprems _ List.mem_cons_self).2; dsimp only [List.map, WhnfElabCore] at iw
    intro gs largs eh eargs hargs heh heargs
    simp only [toTList?, Option.map_eq_some_iff] at hargs
    obtain ⟨rest, hrest, rfl⟩ := hargs
    cases heargs with | cons hu hrestE =>
    obtain ⟨bb, _, eb, hbeq, _, hb, _⟩ := heh.inv_lam
    have hτb := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
    rw [hoSW_beta1 hτb] at iw
    obtain ⟨eo, heo, hwo, hnp, hnu⟩ := iw gs rest _ _ hrest (elab_subst0 hb hu) hrestE
    refine ⟨eo, heo, hwo, fun h1 h2 => ?_, fun hanu h1 h2 => ?_⟩
    · rw [hbeq] at h1; simp only [noPVar, Bool.and_eq_true] at h1
      exact hnp (noPVar_subst0 hb hu h1.2 (h2 _ List.mem_cons_self))
        (fun a ha => h2 a (List.mem_cons_of_mem _ ha))
    · rw [hbeq] at h1; simp only [noULam, Bool.and_eq_true] at h1
      exact hnu hanu (noULam_subst0 hb hu h1.2 (h2 _ List.mem_cons_self))
        (fun a ha => h2 a (List.mem_cons_of_mem _ ha))
  -- 4. wsp/beta-u
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have iw := (hprems _ List.mem_cons_self).2; dsimp only [List.map, WhnfElabCore] at iw
    intro gs largs eh eargs hargs heh heargs
    simp only [toTList?, Option.map_eq_some_iff] at hargs
    obtain ⟨rest, hrest, rfl⟩ := hargs
    cases heargs with | cons hu hrestE =>
    obtain ⟨bb, _, eb, hbeq, hb, _⟩ := heh.inv_ulam
    have hτb := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
    rw [hoSW_beta1 hτb] at iw
    obtain ⟨eo, heo, hwo, hnp, _⟩ := iw gs rest _ _ hrest (elab_subst0 hb hu) hrestE
    refine ⟨eo, heo, hwo, fun h1 h2 => ?_, fun _ h1 _ => by simp [noULam] at h1⟩
    rw [hbeq] at h1; simp only [noPVar] at h1
    exact hnp (noPVar_subst0 hb hu h1 (h2 _ List.mem_cons_self))
      (fun a ha => h2 a (List.mem_cons_of_mem _ ha))
  -- 5..6. wsp/lam-v, wsp/ulam-v
  · intro _ _ eh _ _ heh _; exact ⟨eh, heh, trivial, fun h _ => h, fun _ h _ => h⟩
  · intro _ _ eh _ _ heh _; exact ⟨eh, heh, trivial, fun h _ => h, fun _ h _ => h⟩
  -- 7..10. wsp/srt, wsp/pi, wsp/fv, wsp/pvar
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hrb := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs; rw [hrb largs hargs]
    exact ⟨_, elab_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs,
      fun h1 h2 => noPVar_mkTAppSpine.mpr ⟨h1, h2⟩, fun _ h1 h2 => noULam_mkTAppSpine.mpr ⟨h1, h2⟩⟩
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hrb := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs; rw [hrb largs hargs]
    exact ⟨_, elab_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs,
      fun h1 h2 => noPVar_mkTAppSpine.mpr ⟨h1, h2⟩, fun _ h1 h2 => noULam_mkTAppSpine.mpr ⟨h1, h2⟩⟩
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hrb := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs; rw [hrb largs hargs]
    exact ⟨_, elab_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs,
      fun h1 h2 => noPVar_mkTAppSpine.mpr ⟨h1, h2⟩, fun _ h1 h2 => noULam_mkTAppSpine.mpr ⟨h1, h2⟩⟩
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hrb := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs; rw [hrb largs hargs]
    exact ⟨_, elab_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs,
      fun h1 h2 => noPVar_mkTAppSpine.mpr ⟨h1, h2⟩, fun _ h1 h2 => noULam_mkTAppSpine.mpr ⟨h1, h2⟩⟩
  -- 11. wsp/plam
  · intro gs _ eh _ _ heh _
    have go : ∀ t b, Elab 0 gs t eh → t = .app "PatLam" [b] → False := by
      intro t b ht heq
      cases ht <;> first | cases heq | exact absurd (TCalcSpec.Term.app.inj heq).1 (by decide)
    exact (go _ _ heh rfl).elim
  -- 12. wsp/delta
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have hsd := derivable_store_head hctx (by decide) (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hsd
    obtain ⟨sym, hsym, _, hdeq⟩ := hS.symDef_iff.mp hsd
    have iw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    dsimp only [List.map, WhnfElabCore] at iw
    intro gs largs _ eargs hargs _ heargs
    cases hdr : sym.defRaw with
    | none => rw [hdr] at hdeq; exact absurd (TCalcSpec.Term.app.inj hdeq).1 (by decide)
    | some body =>
        rw [hdr] at hdeq
        have hbody : hoSW τ 0 (.loc 2) = body := (List.cons.inj (TCalcSpec.Term.app.inj hdeq).2).1
        have hdm := sym.defMatch; rw [hdr] at hdm
        cases hdl : sym.defLF with
        | none => rw [hdl] at hdm; cases hdm
        | some bLF =>
            rw [hdl] at hdm
            obtain ⟨eo, heo, hwo, hnp, hnu⟩ :=
              iw gs largs _ eargs hargs (hbody ▸ hdm.1.weaken_nil gs) heargs
            exact ⟨eo, heo, hwo, fun _ h2 => hnp (hbody ▸ hdm.2.1) h2,
              fun hanu _ h2 => hnu hanu (hbody ▸ (hanu.1 sym hsym).2 body hdr) h2⟩
  -- 13. wsp/rw-nil
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have hrb := struct_sound hS hctx (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs; rw [hrb largs hargs]
    exact ⟨_, elab_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs,
      fun h1 h2 => noPVar_mkTAppSpine.mpr ⟨h1, h2⟩, fun _ h1 h2 => noULam_mkTAppSpine.mpr ⟨h1, h2⟩⟩
  -- 14. wsp/rw-hit
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
    obtain ⟨ps4, rfl, _⟩ := inv_prem_atom hpi3
    have hsr := derivable_store_head hctx (by decide) (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have itr := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    have iw := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      WhnfElabCore, whenRwHitElab] at hsr itr iw
    obtain ⟨sym, hsym, _, hrseq⟩ := hS.symRules_iff.mp hsr
    intro gs largs _ eargs hargs _ heargs
    obtain ⟨ltail, etail, erhs2, htail_eq, herhs2, htailEl, hnp1, hnu1⟩ :=
      itr sym.rules gs largs eargs (fun rr hr => env.rulesSynced sym hsym rr hr)
        hrseq hargs heargs
    obtain ⟨eo, heo, hwo, hnp2, hnu2⟩ :=
      iw gs ltail erhs2 etail (htail_eq ▸ toTList?_mkTList ltail) herhs2 htailEl
    exact ⟨eo, heo, hwo,
      fun _ ha => let p := hnp1 ha; hnp2 p.1 p.2,
      fun hanu _ ha => let p := hnu1 hanu ha; hnu2 hanu p.1 p.2⟩
  -- 15. wsp/rw-miss
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
    obtain ⟨ps4, rfl, _⟩ := inv_prem_atom hpi3
    have hrb := struct_sound hS hctx
      (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs; rw [hrb largs hargs]
    exact ⟨_, elab_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs,
      fun h1 h2 => noPVar_mkTAppSpine.mpr ⟨h1, h2⟩, fun _ h1 h2 => noULam_mkTAppSpine.mpr ⟨h1, h2⟩⟩

/-- **Unconditional weak-head elaboration soundness** (**zero** left-linearity, **zero** `noULam`,
    **zero** confluence, **zero** subject reduction). -/
theorem whnf_elab_sound {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) {Γ} (hΓ : CtxOnlyFamHeads Γ) {t out gs et}
    (hd : SDerivable (DeduktiTheory store) Γ (.app "whnf" [t, out]))
    (het : Elab 0 gs t et) :
    ∃ eout, Elab 0 gs out eout ∧ isWhnfTTerm out ∧
      (noPVar t = true → noPVar out = true) ∧
      (env.allTransparentNoULam → noULam t = true → noULam out = true) := by
  have hall : WhnfElabCore env (.app "whnf" [t, out]) := by
    refine dk_strong_ind (fun _ j => WhnfElabCore env j)
      (fun _ _ _ hc hm => by
        rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial)
      (fun _ _ _ ha => by
        obtain ⟨p, _, _, rfl, hm⟩ := hS.only_tables ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
      (fun Γ' r inst hc hr hi hprems => ?_) hΓ hd
    cases inst with
    | mk prems concl =>
      by_cases hmem : r ∈ dkRulesPart6a.drop 15
      · rcases List.mem_append.mp ((List.take_append_drop 17 (dkRulesPart6a.drop 15)).symm ▸ hmem) with
          hmp | hw
        · exact whnf_elab_mp hS hc hmp hi hprems
        · rw [List.drop_drop] at hw; exact whnf_elab_wsp hS hc hw hi hprems
      · have hother : r ∈ dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++ dkRulesPart5 ++
            dkRulesPart6a.take 15 ++ dkRulesPart6b := by
          simp only [dkRules, List.mem_append] at hr ⊢
          rcases hr with ((((h2 | h3) | h4) | h5) | h6a) | h6b
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
          · exact Or.inl (Or.inl (Or.inr h5))
          · rcases List.mem_append.mp ((List.take_append_drop 15 dkRulesPart6a).symm ▸ h6a) with h | h
            · exact Or.inl (Or.inr h)
            · exact (hmem h).elim
          · exact Or.inr h6b
        have hall' := List.all_eq_true.mp whnfElab_non_whnf_all r hother
        obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
        simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall'
        cases c with
        | app ch _ =>
            simp only [Bool.and_eq_true, bne_iff_ne] at hall'
            rw [hceq, hoSW_app_of_ne hall'.2]; dsimp only [WhnfElabCore]; split
            · rename_i heq; exact (hall'.1.1.1.1.1 (TCalcSpec.Term.app.inj heq).1).elim
            · rename_i heq; exact (hall'.1.1.1.1.2 (TCalcSpec.Term.app.inj heq).1).elim
            · rename_i heq; exact (hall'.1.1.1.2 (TCalcSpec.Term.app.inj heq).1).elim
            · rename_i heq; exact (hall'.1.1.2 (TCalcSpec.Term.app.inj heq).1).elim
            · rename_i heq; exact (hall'.1.2 (TCalcSpec.Term.app.inj heq).1).elim
            · trivial
        | _ => simp at hall'
  exact hall gs et het

/-! ## Section 3: Part 2a (`13` leaf rules: PTS tables, visibility, injectivity, definability) -/

private def Part2AuxCore (env : DeduktiEnv) (Γ : List (String × TTerm)) : TTerm → Prop
  | .app "sort-axiom" [s, t] => s = .app "type" [] ∧ t = .app "kind" []
  | .app "prod-rule" [prof, s1, s2, s3] =>
      ∃ r1 r2 r3, toSrt? s1 = some r1 ∧ toSrt? s2 = some r2 ∧ toSrt? s3 = some r3 ∧
        ⟨r1, r2, r3⟩ ∈ (toProfile (some prof)).products
  | .app "visible" [h] =>
      ∃ cur m c, h = .app "Const" [m, c] ∧
        ("M", .app "cur-mod" [.app "unit" [], cur]) ∈ Γ ∧
        (cur = m ∨ (cur ≠ m ∧ ∃ e ∈ env.syms, e.modTok = m ∧ e.nameTok = c ∧
          e.visRaw = .app "v-pub" []))
  | .app "head-inj" [h, r] =>
      EnvKindsCanonical env →
      ∃ e ∈ env.syms, h = .app "Const" [e.modTok, e.nameTok] ∧
        ((r = .app "tt" [] ∧ (e.kind = .static ∨ e.kind = .injKind)) ∨
         (r = .app "ff" [] ∧ (e.kind = .defKind ∨ e.kind = .thmKind)))
  | .app "head-definable" [h] =>
      EnvKindsCanonical env →
      ∃ e ∈ env.syms, h = .app "Const" [e.modTok, e.nameTok] ∧
        (e.kind = .defKind ∨ e.kind = .injKind)
  | _ => True

private theorem part2_aux_only_take13 :
    (dkRulesPart2.drop 13 ++ dkRulesPart3 ++ dkRulesPart4 ++ dkRulesPart5 ++
      dkRulesPart6a ++ dkRulesPart6b).all (fun r => r.kind != .infer ||
        match r.concls with
        | [.app h _] =>
            h != "sort-axiom" && h != "prod-rule" && h != "visible" &&
            h != "head-inj" && h != "head-definable" && h != "@apply"
        | _ => false) = true := by
  decide +kernel

private theorem part2_aux_sound {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) {Γ j} (hΓ : CtxOnlyFamHeads Γ)
    (hd : SDerivable (DeduktiTheory store) Γ j) : Part2AuxCore env Γ j := by
  cases hd with
  | assumption hm =>
      rcases hΓ _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
  | rule hr hsp =>
      cases hr with
      | storeFact ha =>
          obtain ⟨p, _, _, rfl, hm⟩ := hS.only_tables ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
      | inferRule hrm hi =>
          rename_i r
          by_cases hmem : r ∈ dkRulesPart2.take 13
          · obtain ⟨c, τ, _, _, hconcls, hsol, hpi, hceq⟩ := hi
            simp only [dkRulesPart2, List.take_succ_cons, List.take_zero, List.mem_cons,
              List.not_mem_nil, or_false] at hmem
            rcases hmem with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals
              cases hconcls; dsimp only [List.length] at hpi hceq; rw [hceq]
              simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
              dsimp only [Part2AuxCore]
            -- 1. pts/sort-lf
            · exact ⟨rfl, rfl⟩
            -- 2. pts/prod-tt
            · refine ⟨.type, .type, .type, rfl, rfl, rfl, ?_⟩
              unfold toProfile; split <;> simp [cocProfile, LFProfile.standardLF, LFProfile.typeTypeType]
            -- 3. pts/prod-tk
            · refine ⟨.type, .kind, .kind, rfl, rfl, rfl, ?_⟩
              unfold toProfile; split <;> simp [cocProfile, LFProfile.standardLF, LFProfile.typeKindKind]
            -- 4. pts/prod-kt
            · exact ⟨.kind, .type, .type, rfl, rfl, rfl, by simp [toProfile, cocProfile]⟩
            -- 5. pts/prod-kk
            · exact ⟨.kind, .kind, .kind, rfl, rfl, rfl,
                by simp [toProfile, cocProfile, LFProfile.kindKindKind]⟩
            -- 6. vis/same
            · obtain ⟨ps1, hps1, _⟩ := inv_prem_atom hpi
              have hpr := hsp _ (hps1 ▸ List.mem_cons_self)
              cases hpr with | req hcm =>
              simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hcm
              obtain ⟨f, hf⟩ := derivable_fam_head hS (by decide) hcm
              have hfeq : f = "M" := by
                rcases hΓ _ hf with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨rfl, _, _, _⟩
                · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
                · rfl
              subst hfeq; exact ⟨_, _, _, rfl, hf, Or.inl rfl⟩
            -- 7. vis/pub
            · obtain ⟨ps1, hps1, hpi1⟩ := inv_prem_atom hpi
              obtain ⟨hned, hpi2⟩ := inv_prem_neq hpi1
              have hne := hoDiffers_neq_loc_loc hsol (by decide) (by decide) (by decide) (by decide) hned
              obtain ⟨ps3, hps3, _⟩ := inv_prem_atom hpi2
              have hpr1 := hsp _ (hps1 ▸ List.mem_cons_self)
              have hpr2 := hsp _ (hps1 ▸ List.mem_cons_of_mem _ (hps3 ▸ List.mem_cons_self))
              cases hpr1 with | req hcm =>
              cases hpr2 with | req hsv =>
              simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hcm hsv hne
              obtain ⟨f, hf⟩ := derivable_fam_head hS (by decide) hcm
              have hfeq : f = "M" := by
                rcases hΓ _ hf with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨rfl, _, _, _⟩
                · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
                · exact absurd (TCalcSpec.Term.app.inj h).1 (by decide)
                · rfl
              subst hfeq
              obtain ⟨e, he, hce, hve⟩ := hS.symVis_iff.mp (derivable_store_head hΓ (by decide) hsv)
              have hca := (TCalcSpec.Term.app.inj hce).2
              exact ⟨_, _, _, rfl, hf, Or.inr ⟨hne, e, he, (List.cons.inj hca).1.symm,
                (List.cons.inj (List.cons.inj hca).2).1.symm, hve.symm⟩⟩
            -- 8. inj/static
            · obtain ⟨ps1, hps1, _⟩ := inv_prem_atom hpi
              cases hsp _ (hps1 ▸ List.mem_cons_self) with | req hsk =>
              simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hsk
              obtain ⟨e, he, hce, hke⟩ := hS.symKind_iff.mp (derivable_store_head hΓ (by decide) hsk)
              intro hcan
              have hk : e.kind = .static := by
                have := congrArg SymKind.ofTerm hke; rw [hcan e he] at this; exact this.symm
              exact ⟨e, he, hce, Or.inl ⟨rfl, Or.inl hk⟩⟩
            -- 9. inj/inj
            · obtain ⟨ps1, hps1, _⟩ := inv_prem_atom hpi
              cases hsp _ (hps1 ▸ List.mem_cons_self) with | req hsk =>
              simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hsk
              obtain ⟨e, he, hce, hke⟩ := hS.symKind_iff.mp (derivable_store_head hΓ (by decide) hsk)
              intro hcan
              have hk : e.kind = .injKind := by
                have := congrArg SymKind.ofTerm hke; rw [hcan e he] at this; exact this.symm
              exact ⟨e, he, hce, Or.inl ⟨rfl, Or.inr hk⟩⟩
            -- 10. inj/def
            · obtain ⟨ps1, hps1, _⟩ := inv_prem_atom hpi
              cases hsp _ (hps1 ▸ List.mem_cons_self) with | req hsk =>
              simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hsk
              obtain ⟨e, he, hce, hke⟩ := hS.symKind_iff.mp (derivable_store_head hΓ (by decide) hsk)
              intro hcan
              have hk : e.kind = .defKind := by
                have := congrArg SymKind.ofTerm hke; rw [hcan e he] at this; exact this.symm
              exact ⟨e, he, hce, Or.inr ⟨rfl, Or.inl hk⟩⟩
            -- 11. inj/thm
            · obtain ⟨ps1, hps1, _⟩ := inv_prem_atom hpi
              cases hsp _ (hps1 ▸ List.mem_cons_self) with | req hsk =>
              simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hsk
              obtain ⟨e, he, hce, hke⟩ := hS.symKind_iff.mp (derivable_store_head hΓ (by decide) hsk)
              intro hcan
              have hk : e.kind = .thmKind := by
                have := congrArg SymKind.ofTerm hke; rw [hcan e he] at this; exact this.symm
              exact ⟨e, he, hce, Or.inr ⟨rfl, Or.inr hk⟩⟩
            -- 12. def/ok-def
            · obtain ⟨ps1, hps1, _⟩ := inv_prem_atom hpi
              cases hsp _ (hps1 ▸ List.mem_cons_self) with | req hsk =>
              simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hsk
              obtain ⟨e, he, hce, hke⟩ := hS.symKind_iff.mp (derivable_store_head hΓ (by decide) hsk)
              intro hcan
              have hk : e.kind = .defKind := by
                have := congrArg SymKind.ofTerm hke; rw [hcan e he] at this; exact this.symm
              exact ⟨e, he, hce, Or.inl hk⟩
            -- 13. def/ok-inj
            · obtain ⟨ps1, hps1, _⟩ := inv_prem_atom hpi
              cases hsp _ (hps1 ▸ List.mem_cons_self) with | req hsk =>
              simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hsk
              obtain ⟨e, he, hce, hke⟩ := hS.symKind_iff.mp (derivable_store_head hΓ (by decide) hsk)
              intro hcan
              have hk : e.kind = .injKind := by
                have := congrArg SymKind.ofTerm hke; rw [hcan e he] at this; exact this.symm
              exact ⟨e, he, hce, Or.inr hk⟩
          · have hother : r ∈ dkRulesPart2.drop 13 ++ dkRulesPart3 ++ dkRulesPart4 ++ dkRulesPart5 ++
                dkRulesPart6a ++ dkRulesPart6b := by
              simp only [dkRules, List.mem_append] at hrm ⊢
              rcases hrm with ((((h2 | h3) | h4) | h5) | h6a) | h6b
              · rcases List.mem_append.mp ((List.take_append_drop 13 dkRulesPart2).symm ▸ h2) with h | h
                · exact (hmem h).elim
                · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))
              · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
              · exact Or.inl (Or.inl (Or.inr h5))
              · exact Or.inl (Or.inr h6a)
              · exact Or.inr h6b
            have hall := List.all_eq_true.mp part2_aux_only_take13 r hother
            obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
            simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall
            cases c with
            | app ch _ =>
                simp only [Bool.and_eq_true, bne_iff_ne] at hall
                rw [hceq, hoSW_app_of_ne hall.2]; dsimp only [Part2AuxCore]; split
                · rename_i heq; exact (hall.1.1.1.1.1 (TCalcSpec.Term.app.inj heq).1).elim
                · rename_i heq; exact (hall.1.1.1.1.2 (TCalcSpec.Term.app.inj heq).1).elim
                · rename_i heq; exact (hall.1.1.1.2 (TCalcSpec.Term.app.inj heq).1).elim
                · rename_i heq; exact (hall.1.1.2 (TCalcSpec.Term.app.inj heq).1).elim
                · rename_i heq; exact (hall.1.2 (TCalcSpec.Term.app.inj heq).1).elim
                · trivial
            | _ => simp at hall

theorem sort_axiom_sound {env store Γ s t} (hS : StoreOk env store) (hΓ : CtxOnlyFamHeads Γ)
    (hd : SDerivable (DeduktiTheory store) Γ (.app "sort-axiom" [s, t])) :
    s = .app "type" [] ∧ t = .app "kind" [] :=
  part2_aux_sound hS hΓ hd

theorem prod_rule_sound {env store Γ prof s1 s2 s3} (hS : StoreOk env store) (hΓ : CtxOnlyFamHeads Γ)
    (hd : SDerivable (DeduktiTheory store) Γ (.app "prod-rule" [prof, s1, s2, s3])) :
    ∃ r1 r2 r3, toSrt? s1 = some r1 ∧ toSrt? s2 = some r2 ∧ toSrt? s3 = some r3 ∧
      ⟨r1, r2, r3⟩ ∈ (toProfile (some prof)).products :=
  part2_aux_sound hS hΓ hd

theorem head_inj_sound {env store Γ h r} (hS : StoreOk env store)
    (hcan : EnvKindsCanonical env) (hΓ : CtxOnlyFamHeads Γ)
    (hd : SDerivable (DeduktiTheory store) Γ (.app "head-inj" [h, r])) :
    ∃ e ∈ env.syms, h = .app "Const" [e.modTok, e.nameTok] ∧
      ((r = .app "tt" [] ∧ (e.kind = .static ∨ e.kind = .injKind)) ∨
       (r = .app "ff" [] ∧ (e.kind = .defKind ∨ e.kind = .thmKind))) :=
  part2_aux_sound hS hΓ hd hcan

theorem head_definable_sound {env store Γ h} (hS : StoreOk env store)
    (hcan : EnvKindsCanonical env) (hΓ : CtxOnlyFamHeads Γ)
    (hd : SDerivable (DeduktiTheory store) Γ (.app "head-definable" [h])) :
    ∃ e ∈ env.syms, h = .app "Const" [e.modTok, e.nameTok] ∧
      (e.kind = .defKind ∨ e.kind = .injKind) :=
  part2_aux_sound hS hΓ hd hcan

/-! ## Section 4: Part 2b (`12` typing rules: unconditional `Elab` + generic Church-style `HasType`) -/

/-- Context elaboration invariant for `G` assumptions in `Γctx`. -/
def CtxElabOk (gs : List Nat) (Γctx : List (String × TTerm)) : Prop :=
  (∀ x T, ("G", .app "var-ty" [.app "fv" [x], T]) ∈ Γctx →
    (∃ k, x = .app "lv" [.name k] ∧ k ∈ gs) ∧ ∃ eT, Elab 0 gs T eT) ∧
  (∀ k T, ("G", .app "var-ty" [.app "PVar" [k], T]) ∈ Γctx →
    closedAtom k = true ∧ ∃ eT, Elab 0 gs T eT)

def CtxNoPVar (Γctx : List (String × TTerm)) : Prop :=
  (∀ k T, ("G", .app "var-ty" [.app "PVar" [k], T]) ∉ Γctx) ∧
  (∀ x T, ("G", .app "var-ty" [x, T]) ∈ Γctx → noPVar T = true)

def CtxNoULam (Γctx : List (String × TTerm)) : Prop :=
  ∀ x T, ("G", .app "var-ty" [x, T]) ∈ Γctx → noULam T = true

theorem ctxElabOk_cons_fv {gs Γctx k A eA} (h : CtxElabOk gs Γctx) (hk : k ∉ gs)
    (hA : Elab 0 gs A eA) :
    CtxElabOk (k :: gs) (("G", .app "var-ty" [freshAtom k, A]) :: Γctx) := by
  constructor
  · intro x T hm
    rcases List.mem_cons.mp hm with heq | hm'
    · have ha := (TCalcSpec.Term.app.inj (Prod.mk.inj heq).2).2
      have hx : x = .app "lv" [.name k] := (List.cons.inj (TCalcSpec.Term.app.inj (List.cons.inj ha).1).2).1
      have hT : T = A := (List.cons.inj (List.cons.inj ha).2).1
      exact ⟨⟨k, hx, List.mem_cons_self⟩, _, hT ▸ hA.cons_gs hk⟩
    · obtain ⟨⟨k', hx, hkg⟩, eT, heT⟩ := h.1 x T hm'
      exact ⟨⟨k', hx, List.mem_cons_of_mem _ hkg⟩, _, heT.cons_gs hk⟩
  · intro p T hm
    rcases List.mem_cons.mp hm with heq | hm'
    · have h1 := (List.cons.inj (TCalcSpec.Term.app.inj (Prod.mk.inj heq).2).2).1
      exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
    · obtain ⟨hpc, eT, heT⟩ := h.2 p T hm'
      exact ⟨hpc, _, heT.cons_gs hk⟩

theorem ctxNoPVar_cons_fv {Γctx k A} (h : CtxNoPVar Γctx) (hA : noPVar A = true) :
    CtxNoPVar (("G", .app "var-ty" [freshAtom k, A]) :: Γctx) := by
  constructor
  · intro p T hm
    rcases List.mem_cons.mp hm with heq | hm'
    · have h1 := (List.cons.inj (TCalcSpec.Term.app.inj (Prod.mk.inj heq).2).2).1
      exact absurd (TCalcSpec.Term.app.inj h1).1 (by decide)
    · exact h.1 p T hm'
  · intro x T hm
    rcases List.mem_cons.mp hm with heq | hm'
    · have hT := (List.cons.inj (List.cons.inj (TCalcSpec.Term.app.inj (Prod.mk.inj heq).2).2).2).1
      exact hT ▸ hA
    · exact h.2 x T hm'

theorem ctxNoULam_cons_fv {Γctx k A} (h : CtxNoULam Γctx) (hA : noULam A = true) :
    CtxNoULam (("G", .app "var-ty" [freshAtom k, A]) :: Γctx) := by
  intro x T hm
  rcases List.mem_cons.mp hm with heq | hm'
  · have hT := (List.cons.inj (List.cons.inj (TCalcSpec.Term.app.inj (Prod.mk.inj heq).2).2).2).1
    exact hT ▸ hA
  · exact h x T hm'

theorem idxOf?_of_mem : ∀ {k : Nat} {gs : List Nat}, k ∈ gs → ∃ p, idxOf? k gs = some p
  | _, [], h => nomatch h
  | k, g :: rest, h => by
      by_cases hkg : k = g
      · subst hkg; exact ⟨0, by simp [idxOf?]⟩
      · rcases List.mem_cons.mp h with rfl | hr
        · exact (hkg rfl).elim
        · obtain ⟨p, hp⟩ := idxOf?_of_mem hr
          exact ⟨p + 1, by simp [idxOf?, hkg, hp]⟩

def TypingElabCore (env : DeduktiEnv) (Γctx : List (String × TTerm)) : TTerm → Prop
  | .app "infer-ty" [t, T] =>
      ∀ gs, CtxElabOk gs Γctx →
        (∃ et eT, Elab 0 gs t et ∧ Elab 0 gs T eT) ∧ ttNoKind t = true ∧
        (CtxNoPVar Γctx → noPVar t = true ∧ noPVar T = true) ∧
        (env.allTransparentNoULam → CtxNoULam Γctx → noULam t = true → noULam T = true)
  | .app "infer-sort" [A, s] =>
      ∀ gs, CtxElabOk gs Γctx →
        (∃ eA rs, Elab 0 gs A eA ∧ toSrt? s = some rs) ∧ ttNoKind A = true ∧
        (CtxNoPVar Γctx → noPVar A = true)
  | .app "infer-lam-body" [_, _, t, T] =>
      ∀ gs, CtxElabOk gs Γctx →
        (∃ et eT, Elab 0 gs t et ∧ Elab 0 gs T eT) ∧ ttNoKind t = true ∧
        (CtxNoPVar Γctx → noPVar t = true ∧ noPVar T = true) ∧
        (env.allTransparentNoULam → CtxNoULam Γctx → noULam t = true → noULam T = true)
  | .app "check-ty" [t, T] =>
      ∀ gs eT, CtxElabOk gs Γctx → Elab 0 gs T eT →
        (∃ et, Elab 0 gs t et) ∧ ttNoKind t = true ∧
        (CtxNoPVar Γctx → noPVar T = true → noPVar t = true)
  | _ => True

private theorem typing_only_part2_drop13 :
    (dkRulesPart2.take 13 ++ dkRulesPart3 ++ dkRulesPart4 ++ dkRulesPart5 ++
      dkRulesPart6a ++ dkRulesPart6b).all (fun r => r.kind != .infer ||
        match r.concls with
        | [.app h _] =>
            h != "infer-ty" && h != "infer-sort" && h != "infer-lam-body" &&
            h != "check-ty" && h != "@apply"
        | _ => false) = true := by
  decide +kernel

/-- **Unconditional syntactic elaboration** of all 4 Dedukti typing judgments
    (**zero** confluence, **zero** SR, **zero** left-linearity, **zero** `noULam`). -/
theorem typing_elab_sound {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) {Γctx j} (hΓ : CtxOnlyFamHeads Γctx)
    (hd : SDerivable (DeduktiTheory store) Γctx j) : TypingElabCore env Γctx j := by
  refine dk_strong_ind (TypingElabCore env)
    (fun _ _ _ hc hm => by
      rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial)
    (fun _ _ _ ha => by
      obtain ⟨p, _, _, rfl, hm⟩ := hS.only_tables ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
    (fun Γ' r inst hc hrm hi hprems => ?_) hΓ hd
  cases inst with
  | mk prems concl =>
    by_cases hmem : r ∈ dkRulesPart2.drop 13
    · obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
      simp only [dkRulesPart2, List.drop_succ_cons, List.drop_zero, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        cases hconcls; dsimp only [PaperRule.nlocals, List.length] at hsol hpi hceq; rw [hceq]
        simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
        dsimp only [TypingElabCore]
      -- 1. sort/of
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, _⟩ := inv_prem_reset1 hpi1
        have ih := (hprems _ List.mem_cons_self).2
        have hw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          TypingElabCore] at ih hw
        intro gs hok
        obtain ⟨⟨eA, eT, heA, heT⟩, hnk, hnp, _⟩ := ih gs hok
        obtain ⟨es, hes, _, _, _⟩ := whnf_elab_sound hS (ctxOnlyFamHeads_reset hc) hw heT
        obtain ⟨rs, hrs, _⟩ := toSrt?_of_elab_srt hes
        exact ⟨⟨eA, rs, heA, hrs⟩, hnk, fun h => (hnp h).1⟩
      -- 2. ty/sort
      · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
        have hsa := sort_axiom_sound hS hc (by simpa [List.map] using (hprems _ List.mem_cons_self).1)
        obtain ⟨hs, ht⟩ := hsa; rw [hs, ht]
        intro _ _; exact ⟨⟨.srt .type, .srt .kind, .srtType, .srtKind⟩, rfl,
          fun _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩
      -- 3. ty/var
      · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
        have hvt := struct_sound hS hc (hprems _ List.mem_cons_self).1
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          StructCore] at hvt
        intro gs hok
        obtain ⟨⟨k, hxk, hkg⟩, eT, heT⟩ := hok.1 _ _ hvt
        obtain ⟨p, hp⟩ := idxOf?_of_mem hkg
        exact ⟨⟨.var (0 + p), eT, hxk ▸ .fv hp, heT⟩, rfl,
          fun h => ⟨rfl, h.2 _ _ hvt⟩, fun _ h _ => h _ _ hvt⟩
      -- 4. ty/pvar
      · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
        have hvt := struct_sound hS hc (hprems _ List.mem_cons_self).1
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          StructCore] at hvt
        intro gs hok
        obtain ⟨hkc, eT, heT⟩ := hok.2 _ _ hvt
        exact ⟨⟨_, eT, .pvar hkc, heT⟩, rfl,
          fun h => (h.1 _ _ hvt).elim, fun _ h _ => h _ _ hvt⟩
      -- 5. ty/const
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
        have hst := derivable_store_head hc (by decide)
          (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hst
        obtain ⟨e, he, hce, hte⟩ := hS.symTy_iff.mp hst
        have hca := (TCalcSpec.Term.app.inj hce).2
        have hm : hoSW τ 0 (.loc 0) = e.modTok := (List.cons.inj hca).1
        have hcn : hoSW τ 0 (.loc 1) = e.nameTok := (List.cons.inj (List.cons.inj hca).2).1
        intro gs _
        exact ⟨⟨_, _, .const (hm ▸ e.mClosed) (hcn ▸ e.cClosed), hte ▸ e.tyElab.weaken_nil gs⟩,
          rfl, fun _ => ⟨rfl, hte ▸ e.tyNoPVar⟩, fun hanu _ _ => hte ▸ (hanu.1 e he).1⟩
      -- 6. ty/pi
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨⟨L, hL⟩, ps3, hpi3, hhold3⟩ := inv_prem_fresh_with_atom hpi2
          (fun q hq => hprems q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))
        obtain ⟨ps4, rfl, _⟩ := inv_prem_atom hpi3
        have ihA := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        have hpr := prod_rule_sound hS hc (hhold3 _ List.mem_cons_self).1
        simp only [List.map, 
          TypingElabCore] at ihA hpr
        obtain ⟨_, _, r3, _, _, hr3, _⟩ := hpr
        intro gs hok
        obtain ⟨⟨eA, _, heA, _⟩, hnkA, hnpA⟩ := ihA gs hok
        let k := freshAbove bound (gs ++ L)
        have hbk : bound ≤ k := le_freshAbove _ _
        have hkgs : k ∉ gs := fun hm => not_mem_freshAbove _ _ (List.mem_append_left _ hm)
        have hkL : k ∉ L := fun hm => not_mem_freshAbove _ _ (List.mem_append_right _ hm)
        have ihB := (hL k hbk hkL).2
        simp only [List.map, 
          hoSW_updLoc_ne (by decide : (1 : Nat) ≠ 3), hoSW_updLoc_ne (by decide : (5 : Nat) ≠ 3),
          hoSW_updLoc_eq, TypingElabCore] at ihB
        obtain ⟨⟨eB, _, heB, _⟩, hnkB, hnpB⟩ := ihB (k :: gs) (ctxElabOk_cons_fv hok hkgs heA)
        obtain ⟨bb, hτb⟩ := lam_of_apply_updLoc (by decide : (4 : Nat) ≠ 3) heB
        rw [hoSW_beta1_updLoc (x := 3) hτb (by decide)] at heB hnkB hnpB
        have hkbb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
        have hb : Elab 1 gs bb eB := (elab_open_zero_iff hkgs hkbb).mp heB
        have hlam : hoSW τ 0 (.lam (.app "@apply" [.loc 4, .bvar 0])) = .lam bb := by
          exact hoSW_eta_lam hτb
        rw [hlam]
        exact ⟨⟨.pi eA eB, .srt r3, .pi heA hb, toSrt?_elab hr3⟩,
          by simp [ttNoKind, hnkA, ttNoKind_open0_bwd hb hnkB],
          fun h => ⟨by simp [noPVar, hnpA h, noPVar_open0_bwd hb (hnpB (ctxNoPVar_cons_fv h (hnpA h)))],
            toSrt?_noPVar hr3⟩,
          fun _ _ _ => toSrt?_noULam hr3⟩
      -- 7. tlb/ok
      · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
        have ih := (hprems _ List.mem_cons_self).2
        simp only [List.map, 
          TypingElabCore] at ih
        exact ih
      -- 8. ty/lam
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_with_atom hpi2
          (fun q hq => hprems q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))
        have ihA := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        simp only [List.map, 
          TypingElabCore] at ihA
        intro gs hok
        obtain ⟨⟨eA, _, heA, _⟩, hnkA, hnpA⟩ := ihA gs hok
        let k := freshAbove bound (gs ++ L)
        have hbk : bound ≤ k := le_freshAbove _ _
        have hkgs : k ∉ gs := fun hm => not_mem_freshAbove _ _ (List.mem_append_left _ hm)
        have hkL : k ∉ L := fun hm => not_mem_freshAbove _ _ (List.mem_append_right _ hm)
        have ihb := (hL k hbk hkL).2
        simp only [List.map, 
          hoSW_updLoc_ne (by decide : (0 : Nat) ≠ 3), hoSW_updLoc_ne (by decide : (1 : Nat) ≠ 3),
          hoSW_updLoc_ne (by decide : (2 : Nat) ≠ 3), hoSW_updLoc_eq, TypingElabCore] at ihb
        obtain ⟨⟨eb, eB, heb, heB⟩, hnkb, hnpb, hnub⟩ := ihb (k :: gs) (ctxElabOk_cons_fv hok hkgs heA)
        obtain ⟨bb, hτb⟩ := lam_of_apply_updLoc (by decide : (4 : Nat) ≠ 3) heb
        obtain ⟨bB, hτB⟩ := lam_of_apply_updLoc (by decide : (5 : Nat) ≠ 3) heB
        rw [hoSW_beta1_updLoc (x := 3) hτb (by decide)] at heb hnkb hnpb hnub
        rw [hoSW_beta1_updLoc (x := 3) hτB (by decide)] at heB hnpb hnub
        have hkbb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
        have hkbB : k ∉ namesOf bB := solWf_namesOf_lam hsol (by decide) hτB hbk
        have hb : Elab 1 gs bb eb := (elab_open_zero_iff hkgs hkbb).mp heb
        have hB : Elab 1 gs bB eB := (elab_open_zero_iff hkgs hkbB).mp heB
        have hlamb : hoSW τ 0 (.lam (.app "@apply" [.loc 4, .bvar 0])) = .lam bb := by
          exact hoSW_eta_lam hτb
        have hlamB : hoSW τ 0 (.lam (.app "@apply" [.loc 5, .bvar 0])) = .lam bB := by
          exact hoSW_eta_lam hτB
        rw [hlamb, hlamB]
        refine ⟨⟨.lam eA eb, .pi eA eB, .lam heA hb, .pi heA hB⟩,
          by simp [ttNoKind, hnkA, ttNoKind_open0_bwd hb hnkb],
          fun h => let p := hnpb (ctxNoPVar_cons_fv h (hnpA h));
            ⟨by simp [noPVar, hnpA h, noPVar_open0_bwd hb p.1],
             by simp [noPVar, hnpA h, noPVar_open0_bwd hB p.2]⟩,
          fun hanu hnuG hnul => ?_⟩
        simp only [noULam, Bool.and_eq_true] at hnul ⊢
        exact ⟨hnul.1, noULam_open0_bwd hB
          (hnub hanu (ctxNoULam_cons_fv hnuG hnul.1) (noULam_open0_fwd hb hnul.2))⟩
      -- 9. ty/app
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_reset1 hpi1
        obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
        have ihf := (hprems _ List.mem_cons_self).2
        have hw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
        have ihu := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          TypingElabCore] at ihf hw ihu
        intro gs hok
        obtain ⟨⟨ef, eTf, hef, heTf⟩, hnkf, hnpf, hnuf⟩ := ihf gs hok
        obtain ⟨epi, hepi, _, hnpw, hnuw⟩ := whnf_elab_sound hS (ctxOnlyFamHeads_reset hc) hw heTf
        obtain ⟨bB, eA, eB, hbeq, hA, hB, _⟩ := hepi.inv_pi
        obtain ⟨⟨eu, heu⟩, hnku, hnpu⟩ := ihu gs eA hok hA
        have hτB := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hB))
        rw [hoSW_beta1 hτB]
        refine ⟨⟨.app ef eu, subst0 eu eB, .app hef heu, elab_subst0 hB heu⟩,
          by simp [ttNoKind, hnkf, hnku],
          fun h => ?_, fun hanu hnuG hnul => ?_⟩
        · have hpw := hnpw (hnpf h).2; rw [hbeq] at hpw; simp only [noPVar, Bool.and_eq_true] at hpw
          exact ⟨by simp [noPVar, (hnpf h).1, hnpu h hpw.1], noPVar_subst0 hB heu hpw.2 (hnpu h hpw.1)⟩
        · simp only [noULam, Bool.and_eq_true] at hnul
          have huw := hnuw hanu (hnuf hanu hnuG hnul.1); rw [hbeq] at huw
          simp only [noULam, Bool.and_eq_true] at huw
          exact noULam_subst0 hB heu huw.2 hnul.2
      -- 10. chk/ulam
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_reset1 hpi
        obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_with_atom hpi1
          (fun q hq => hprems q (List.mem_cons_of_mem _ hq))
        have hw := (hprems _ List.mem_cons_self).1
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hw
        intro gs eT hok heT
        obtain ⟨epi, hepi, _, hnpw, _⟩ := whnf_elab_sound hS (ctxOnlyFamHeads_reset hc) hw heT
        obtain ⟨bB, eA, eB, hbeq, hA, hB, _⟩ := hepi.inv_pi
        have hτB := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hB))
        let k := freshAbove bound (gs ++ L)
        have hbk : bound ≤ k := le_freshAbove _ _
        have hkgs : k ∉ gs := fun hm => not_mem_freshAbove _ _ (List.mem_append_left _ hm)
        have hkL : k ∉ L := fun hm => not_mem_freshAbove _ _ (List.mem_append_right _ hm)
        have hkbB : k ∉ namesOf bB := solWf_namesOf_lam hsol (by decide) hτB hbk
        have ihb := (hL k hbk hkL).2
        simp only [List.map, 
          hoSW_updLoc_ne (by decide : (1 : Nat) ≠ 3), hoSW_updLoc_eq,
          hoSW_beta1_updLoc (x := 3) hτB (by decide), TypingElabCore] at ihb
        obtain ⟨⟨eb, heb⟩, hnkb, hnpb⟩ :=
          ihb (k :: gs) eB (ctxElabOk_cons_fv hok hkgs hA) ((elab_open_zero_iff hkgs hkbB).mpr hB)
        obtain ⟨bb, hτb⟩ := lam_of_apply_updLoc (by decide : (4 : Nat) ≠ 3) heb
        rw [hoSW_beta1_updLoc (x := 3) hτb (by decide)] at heb hnkb hnpb
        have hkbb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
        have hb : Elab 1 gs bb eb := (elab_open_zero_iff hkgs hkbb).mp heb
        have hlam : hoSW τ 0 (.lam (.app "@apply" [.loc 4, .bvar 0])) = .lam bb := by
          exact hoSW_eta_lam hτb
        rw [hlam]
        refine ⟨⟨.lam eA eb, .ulam hb⟩, ?_, fun h hnpT => ?_⟩
        · simp only [ttNoKind]; exact ttNoKind_open0_bwd hb hnkb
        have hpw := hnpw hnpT; rw [hbeq] at hpw; simp only [noPVar, Bool.and_eq_true] at hpw ⊢
        exact noPVar_open0_bwd hb (hnpb (ctxNoPVar_cons_fv h hpw.1)
          ((substAt_zero_eq_hoBetaMap (freshAtom k) ▸ noPVar_elab_substAt hB hpw.2 rfl rfl)))
      -- 11. chk/lam
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_reset1 hpi
        obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
        obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_with_atom hpi3
          (fun q hq => hprems q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))))
        have hw := (hprems _ List.mem_cons_self).1
        have ihA := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          TypingElabCore] at hw ihA
        intro gs eT hok heT
        obtain ⟨epi, hepi, _, hnpw, _⟩ := whnf_elab_sound hS (ctxOnlyFamHeads_reset hc) hw heT
        obtain ⟨bB, _, eB, hbeq, _, hB, _⟩ := hepi.inv_pi
        obtain ⟨⟨eA, _, heA, _⟩, hnkA, hnpA⟩ := ihA gs hok
        have hτB := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hB))
        let k := freshAbove bound (gs ++ L)
        have hbk : bound ≤ k := le_freshAbove _ _
        have hkgs : k ∉ gs := fun hm => not_mem_freshAbove _ _ (List.mem_append_left _ hm)
        have hkL : k ∉ L := fun hm => not_mem_freshAbove _ _ (List.mem_append_right _ hm)
        have hkbB : k ∉ namesOf bB := solWf_namesOf_lam hsol (by decide) hτB hbk
        have ihb := (hL k hbk hkL).2
        simp only [List.map, 
          hoSW_updLoc_ne (by decide : (3 : Nat) ≠ 5), hoSW_updLoc_eq,
          hoSW_beta1_updLoc (x := 5) hτB (by decide), TypingElabCore] at ihb
        obtain ⟨⟨eb, heb⟩, hnkb, hnpb⟩ :=
          ihb (k :: gs) eB (ctxElabOk_cons_fv hok hkgs heA) ((elab_open_zero_iff hkgs hkbB).mpr hB)
        obtain ⟨bb, hτb⟩ := lam_of_apply_updLoc (by decide : (6 : Nat) ≠ 5) heb
        rw [hoSW_beta1_updLoc (x := 5) hτb (by decide)] at heb hnkb hnpb
        have hkbb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
        have hb : Elab 1 gs bb eb := (elab_open_zero_iff hkgs hkbb).mp heb
        have hlam : hoSW τ 0 (.lam (.app "@apply" [.loc 6, .bvar 0])) = .lam bb := by
          exact hoSW_eta_lam hτb
        rw [hlam]
        refine ⟨⟨.lam eA eb, .lam heA hb⟩,
          by simp [ttNoKind, hnkA, ttNoKind_open0_bwd hb hnkb],
          fun h hnpT => ?_⟩
        have hpw := hnpw hnpT; rw [hbeq] at hpw; simp only [noPVar, Bool.and_eq_true] at hpw
        simp [noPVar, hnpA h, noPVar_open0_bwd hb (hnpb (ctxNoPVar_cons_fv h (hnpA h))
          ((substAt_zero_eq_hoBetaMap (freshAtom k) ▸ noPVar_elab_substAt hB hpw.2 rfl rfl)))]
      -- 12. chk/conv
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
        have ih := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        simp only [List.map, 
          TypingElabCore] at ih
        intro gs _ hok _
        obtain ⟨⟨et, _, het, _⟩, hnk, hnp, _⟩ := ih gs hok
        exact ⟨⟨et, het⟩, hnk, fun h _ => (hnp h).1⟩
    · have hother : r ∈ dkRulesPart2.take 13 ++ dkRulesPart3 ++ dkRulesPart4 ++ dkRulesPart5 ++
          dkRulesPart6a ++ dkRulesPart6b := by
        simp only [dkRules, List.mem_append] at hrm ⊢
        rcases hrm with ((((h2 | h3) | h4) | h5) | h6a) | h6b
        · rcases List.mem_append.mp ((List.take_append_drop 13 dkRulesPart2).symm ▸ h2) with h | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
          · exact (hmem h).elim
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
        · exact Or.inl (Or.inl (Or.inr h5))
        · exact Or.inl (Or.inr h6a)
        · exact Or.inr h6b
      have hall := List.all_eq_true.mp typing_only_part2_drop13 r hother
      obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
      simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall
      cases c with
      | app ch _ =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hall
          rw [hceq, hoSW_app_of_ne hall.2]; dsimp only [TypingElabCore]; split
          · rename_i heq; exact (hall.1.1.1.1 (TCalcSpec.Term.app.inj heq).1).elim
          · rename_i heq; exact (hall.1.1.1.2 (TCalcSpec.Term.app.inj heq).1).elim
          · rename_i heq; exact (hall.1.1.2 (TCalcSpec.Term.app.inj heq).1).elim
          · rename_i heq; exact (hall.1.2 (TCalcSpec.Term.app.inj heq).1).elim
          · trivial
      | _ => simp at hall

/-- Semantic typing invariant relating scoped `G` assumptions in `Γctx` to an LF context `Δ ++ Γbase`
    (with `Δ.length = gs.length`) under pattern-variable assignment `σ : Nat → LF.Term`. -/
def CtxTyped (p : Profile) (θ : Theory) (gs : List Nat) (Δ Γbase : Ctx)
    (σ : Nat → LF.Term) (Γctx : List (String × TTerm)) : Prop :=
  Δ.length = gs.length ∧
  (∀ x T, ("G", .app "var-ty" [.app "fv" [x], T]) ∈ Γctx →
    ∃ k idx eT, x = .app "lv" [.name k] ∧ idxOf? k gs = some idx ∧
      Elab 0 gs T eT ∧
      (∀ eT', toLFTerm? 0 gs T = some eT' → eT' = eT) ∧
      ctxLookup (Δ ++ Γbase) idx = some (instantiate σ gs.length eT)) ∧
  (∀ k T, ("G", .app "var-ty" [.app "PVar" [k], T]) ∈ Γctx →
    closedAtom k = true ∧
    ∃ eT, Elab 0 gs T eT ∧
      (∀ eT', toLFTerm? 0 gs T = some eT' → eT' = eT) ∧
      HasType p θ (Δ ++ Γbase) (lift gs.length 0 (σ (encTermNat k)))
        (instantiate σ gs.length eT))

theorem ctxTyped_to_ctxElabOk {p θ gs Δ Γbase σ Γctx}
    (h : CtxTyped p θ gs Δ Γbase σ Γctx) : CtxElabOk gs Γctx := by
  constructor
  · intro x T hm
    obtain ⟨k, idx, eT, hx, hidx, heT, _, _⟩ := h.2.1 x T hm
    exact ⟨⟨k, hx, idxOf?_mem hidx⟩, eT, heT⟩
  · intro k T hm
    obtain ⟨hkc, eT, heT, _, _⟩ := h.2.2 k T hm
    exact ⟨hkc, eT, heT⟩

theorem ctxTyped_cons_fv {p : Profile} {θ : Theory} (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes)
    {gs Δ Γbase σ Γctx k A eA}
    (h : CtxTyped p θ gs Δ Γbase σ Γctx) (hk : k ∉ gs)
    (hA : Elab 0 gs A eA) :
    CtxTyped p θ (k :: gs) (instantiate σ gs.length eA :: Δ) Γbase σ
      (("G", .app "var-ty" [freshAtom k, A]) :: Γctx) := by
  have hlen : (instantiate σ gs.length eA :: Δ).length = (k :: gs).length := by
    simp [h.1]
  refine ⟨hlen, ?_, ?_⟩
  · intro x T hm
    rcases List.mem_cons.mp hm with heq | hm'
    · have ha := (TCalcSpec.Term.app.inj (Prod.mk.inj heq).2).2
      have hx : x = .app "lv" [.name k] :=
        (List.cons.inj (TCalcSpec.Term.app.inj (List.cons.inj ha).1).2).1
      have hT : T = A := (List.cons.inj (List.cons.inj ha).2).1
      subst hT
      refine ⟨k, 0, lift 1 0 eA, hx, by simp [idxOf?], hA.cons_gs hk, ?_, ?_⟩
      · intro eT' hlf
        have hnu := toLFTerm?_noULam hlf
        have hlf2 := toLFTerm?_of_elab_noULam (hA.cons_gs hk) hnu
        rw [hlf] at hlf2; exact Option.some.inj hlf2
      · simp only [List.cons_append, ctxLookup, LFTyping.ctxLookupAux, List.length_cons]
        congr 1
        simpa [Nat.add_comm] using (instantiate_lift_le σ eA 1 0 gs.length (Nat.zero_le _)).symm
    · obtain ⟨k', idx, eT, hx, hidx, heT, hdet, hlk⟩ := h.2.1 x T hm'
      have hne : k' ≠ k := fun heq => hk (heq ▸ idxOf?_mem hidx)
      refine ⟨k', idx + 1, lift 1 0 eT, hx, by simp [idxOf?, hne, hidx], heT.cons_gs hk, ?_, ?_⟩
      · intro eT' hlf
        have hnu := toLFTerm?_noULam hlf
        have hlf2 := toLFTerm?_of_elab_noULam (heT.cons_gs hk) hnu
        rw [hlf] at hlf2; exact Option.some.inj hlf2
      · rw [List.cons_append, ctxLookup_cons_succ, hlk]
        simp only [Option.map_some, List.length_cons]
        congr 1
        simpa [Nat.add_comm] using (instantiate_lift_le σ eT 1 0 gs.length (Nat.zero_le _)).symm
  · intro pv T hm
    rcases List.mem_cons.mp hm with heq | hm'
    · exact absurd (TCalcSpec.Term.app.inj (List.cons.inj (TCalcSpec.Term.app.inj (Prod.mk.inj heq).2).2).1).1 (by decide)
    · obtain ⟨hkc, eT, heT, _, hty⟩ := h.2.2 pv T hm'
      refine ⟨hkc, lift 1 0 eT, heT.cons_gs hk, ?_, ?_⟩
      · intro eT' hlf
        have hnu := toLFTerm?_noULam hlf
        have hlf2 := toLFTerm?_of_elab_noULam (heT.cons_gs hk) hnu
        rw [hlf] at hlf2; exact Option.some.inj hlf2
      · have hwk := hty.weaken_many hcb hct [instantiate σ gs.length eA]
        simp only [List.length_singleton, List.cons_append] at hwk
        simp only [List.length_cons]
        have h1 : lift 1 0 (lift gs.length 0 (σ (encTermNat pv))) =
            lift (gs.length + 1) 0 (σ (encTermNat pv)) := by
          simpa [Nat.add_comm] using lift_lift_merge (σ (encTermNat pv)) 1 gs.length 0 0 (Nat.zero_le _)
        have h2 : lift 1 0 (instantiate σ gs.length eT) =
            instantiate σ (gs.length + 1) (lift 1 0 eT) := by
          simpa [Nat.add_comm] using (instantiate_lift_le σ eT 1 0 gs.length (Nat.zero_le _)).symm
        rwa [h1, h2] at hwk

/-- **Abstract typing-judgment callbacks** so one proof of the 12 Part 2b typing rules covers:
    1. empty `E` context (zero `BetaNormalizing`, zero `SortDisjoint`),
    2. open first-order `E` context (zero `BetaNormalizing`), and
    3. general `ULam` / higher-order `E` context (under `BetaNormalizing`). -/
structure TypingCallbacks (env : DeduktiEnv) (store : TTerm → Prop)
    (p : Profile) (θ : Theory) (σ : Nat → LF.Term) (Γbase : Ctx) where
  subProf : env.toProfile ⊑ p
  ext : env.toTheory.Extends θ
  guard : List (String × TTerm) → Prop
  tyOk : TTerm → Prop
  tyOk_srt : ∀ {s rs}, toSrt? s = some rs → tyOk (.app "Srt" [s])
  tyOk_symTy : ∀ {e}, e ∈ env.syms → tyOk e.tyRaw
  tyOk_pi : ∀ {a b}, tyOk a → tyOk b → tyOk (.app "Pi" [a, .lam b])
  tyOk_open : ∀ {k b e gs}, Elab 1 gs b e → tyOk b → tyOk (hoSubst (hoBetaMap 0 [freshAtom k]) b)
  tyOk_close : ∀ {k b e gs}, Elab 1 gs b e → tyOk (hoSubst (hoBetaMap 0 [freshAtom k]) b) → tyOk b
  tyOk_subst : ∀ {b u e eu gs}, Elab 1 gs b e → Elab 0 gs u eu → tyOk b → tyOk u → tyOk (hoSubst (hoBetaMap 0 [u]) b)
  tyOk_whnf : ∀ {Γctx t out gs et}, CtxOnlyFamHeads Γctx →
    SDerivable (DeduktiTheory store) Γctx (.app "whnf" [t, out]) →
    Elab 0 gs t et → tyOk t → tyOk out
  tyOk_pi_inv : ∀ {a b}, tyOk (.app "Pi" [a, .lam b]) → tyOk a ∧ tyOk b
  tyOk_lam_inv : ∀ {a b}, tyOk (.app "Lam" [a, .lam b]) → tyOk a ∧ tyOk b
  tyOk_ulam_inv : ∀ {b}, tyOk (.app "ULam" [.lam b]) → tyOk b
  tyOk_app_inv : ∀ {f u}, tyOk (.app "App" [f, u]) → tyOk f ∧ tyOk u
  whnfSort : ∀ {Γctx t s gs Δ et}, CtxOnlyFamHeads Γctx →
    SDerivable (DeduktiTheory store) Γctx (.app "whnf" [t, .app "Srt" [s]]) →
    WellFormedCtx p θ (Δ ++ Γbase) → Δ.length = gs.length →
    Elab 0 gs t et → tyOk t → (∀ e', toLFTerm? 0 gs t = some e' → e' = et) →
    (∃ st, HasType p θ (Δ ++ Γbase) (instantiate σ gs.length et) (.srt st)) →
    toSrt? s = some .type ∧ Conv θ (instantiate σ gs.length et) (.srt .type)
  whnfKindSort : ∀ {Γctx t s gs Δ et}, CtxOnlyFamHeads Γctx →
    SDerivable (DeduktiTheory store) Γctx (.app "whnf" [t, .app "Srt" [s]]) →
    WellFormedCtx p θ (Δ ++ Γbase) → Δ.length = gs.length →
    Elab 0 gs t et → tyOk t → instantiate σ gs.length et = .srt .kind →
    toSrt? s = some .kind
  whnfKindNotPi : ∀ {Γctx t A bB gs Δ et}, CtxOnlyFamHeads Γctx →
    SDerivable (DeduktiTheory store) Γctx (.app "whnf" [t, .app "Pi" [A, .lam bB]]) →
    WellFormedCtx p θ (Δ ++ Γbase) → Δ.length = gs.length →
    Elab 0 gs t et → tyOk t → instantiate σ gs.length et = .srt .kind → False
  notEconvKind : ∀ {Γctx a b gs Δ ea eb sb}, CtxOnlyFamHeads Γctx → guard Γctx →
    SDerivable (DeduktiTheory store) Γctx (.app "econv" [a, b]) →
    WellFormedCtx p θ (Δ ++ Γbase) → Δ.length = gs.length →
    Elab 0 gs a ea → Elab 0 gs b eb → tyOk a → tyOk b →
    instantiate σ gs.length ea = .srt .kind →
    HasType p θ (Δ ++ Γbase) (instantiate σ gs.length eb) (.srt sb) → False
  whnfPi : ∀ {Γctx t A bB gs Δ et}, CtxOnlyFamHeads Γctx →
    SDerivable (DeduktiTheory store) Γctx (.app "whnf" [t, .app "Pi" [A, .lam bB]]) →
    WellFormedCtx p θ (Δ ++ Γbase) → Δ.length = gs.length →
    Elab 0 gs t et → tyOk t → (∀ e', toLFTerm? 0 gs t = some e' → e' = et) →
    (∃ st, HasType p θ (Δ ++ Γbase) (instantiate σ gs.length et) (.srt st)) →
    ∃ eA eB sT, Elab 0 gs A eA ∧ Elab 1 gs bB eB ∧
      (∀ e', toLFTerm? 0 gs A = some e' → e' = eA) ∧
      (∀ e', toLFTerm? 1 gs bB = some e' → e' = eB) ∧
      Conv θ (instantiate σ gs.length et)
        (.pi (instantiate σ gs.length eA) (instantiate σ (gs.length + 1) eB)) ∧
      HasType p θ (Δ ++ Γbase)
        (.pi (instantiate σ gs.length eA) (instantiate σ (gs.length + 1) eB)) (.srt sT)
  econvTy : ∀ {Γctx a b gs Δ ea eb sa sb}, CtxOnlyFamHeads Γctx → guard Γctx →
    SDerivable (DeduktiTheory store) Γctx (.app "econv" [a, b]) →
    WellFormedCtx p θ (Δ ++ Γbase) → Δ.length = gs.length →
    Elab 0 gs a ea → Elab 0 gs b eb → tyOk a → tyOk b →
    HasType p θ (Δ ++ Γbase) (instantiate σ gs.length ea) (.srt sa) →
    HasType p θ (Δ ++ Γbase) (instantiate σ gs.length eb) (.srt sb) →
    Conv θ (instantiate σ gs.length ea) (instantiate σ gs.length eb)
  chkLamProd : ∀ {Γctx a b gs Δ ea eb s1 d c r}, CtxOnlyFamHeads Γctx → guard Γctx →
    SDerivable (DeduktiTheory store) Γctx (.app "econv" [a, b]) →
    WellFormedCtx p θ (Δ ++ Γbase) → Δ.length = gs.length →
    Elab 0 gs a ea → Elab 0 gs b eb → tyOk a → tyOk b →
    HasType p θ (Δ ++ Γbase) (instantiate σ gs.length ea) (.srt s1) →
    HasType p θ (Δ ++ Γbase) (instantiate σ gs.length eb) (.srt d) →
    ⟨d, c, r⟩ ∈ p.products →
    Conv θ (instantiate σ gs.length ea) (instantiate σ gs.length eb) →
    (∃ b', tyOk (.app "Lam" [a, .lam b'])) →
    ∃ r', ⟨s1, c, r'⟩ ∈ p.products
  guard_tyOk : ∀ {Γctx x T}, guard Γctx → ("G", .app "var-ty" [x, T]) ∈ Γctx → tyOk T
  guard_cons_G : ∀ {Γctx x T}, guard Γctx → tyOk T → guard (("G", .app "var-ty" [x, T]) :: Γctx)
  profStdOrCoc : p = LFProfile.standardLF ∨ p = cocProfile

def TypingSemCore (env : DeduktiEnv) (store : TTerm → Prop)
    (p : Profile) (θ : Theory) (σ : Nat → LF.Term) (Γbase : Ctx)
    (cb : TypingCallbacks env store p θ σ Γbase)
    (Γctx : List (String × TTerm)) : TTerm → Prop
  | .app "infer-ty" [t, T] =>
      cb.guard Γctx → cb.tyOk t →
      ∀ gs Δ, WellFormedCtx p θ (Δ ++ Γbase) → CtxTyped p θ gs Δ Γbase σ Γctx →
        ∃ et eT, Elab 0 gs t et ∧ Elab 0 gs T eT ∧ cb.tyOk T ∧
          (∀ e', toLFTerm? 0 gs t = some e' → e' = et) ∧
          (∀ e', toLFTerm? 0 gs T = some e' → e' = eT) ∧
          HasType p θ (Δ ++ Γbase) (instantiate σ gs.length et) (instantiate σ gs.length eT)
  | .app "infer-sort" [A, s] =>
      cb.guard Γctx → cb.tyOk A →
      ∀ gs Δ, WellFormedCtx p θ (Δ ++ Γbase) → CtxTyped p θ gs Δ Γbase σ Γctx →
        ∃ eA rs, Elab 0 gs A eA ∧ toSrt? s = some rs ∧
          (∀ e', toLFTerm? 0 gs A = some e' → e' = eA) ∧
          HasType p θ (Δ ++ Γbase) (instantiate σ gs.length eA) (.srt rs)
  | .app "infer-lam-body" [prof, s1, t, T] =>
      cb.guard Γctx → cb.tyOk t → env.profile = some prof →
      ∀ gs Δ r1, toSrt? s1 = some r1 →
        WellFormedCtx p θ (Δ ++ Γbase) → CtxTyped p θ gs Δ Γbase σ Γctx →
        ∃ et eT r2 r3, Elab 0 gs t et ∧ Elab 0 gs T eT ∧ cb.tyOk T ∧
          (∀ e', toLFTerm? 0 gs t = some e' → e' = et) ∧
          (∀ e', toLFTerm? 0 gs T = some e' → e' = eT) ∧
          HasType p θ (Δ ++ Γbase) (instantiate σ gs.length et) (instantiate σ gs.length eT) ∧
          HasType p θ (Δ ++ Γbase) (instantiate σ gs.length eT) (.srt r2) ∧
          ⟨r1, r2, r3⟩ ∈ p.products
  | .app "check-ty" [t, T] =>
      cb.guard Γctx → cb.tyOk t → cb.tyOk T →
      ∀ gs Δ eT sT, WellFormedCtx p θ (Δ ++ Γbase) → CtxTyped p θ gs Δ Γbase σ Γctx →
        Elab 0 gs T eT → (∀ e', toLFTerm? 0 gs T = some e' → e' = eT) →
        HasType p θ (Δ ++ Γbase) (instantiate σ gs.length eT) (.srt sT) →
        ∃ et, Elab 0 gs t et ∧ (∀ e', toLFTerm? 0 gs t = some e' → e' = et) ∧
          HasType p θ (Δ ++ Γbase) (instantiate σ gs.length et) (instantiate σ gs.length eT)
  | _ => True

theorem elab_det_toLFTerm? {d gs t e} (he : Elab d gs t e) :
    ∀ e', toLFTerm? d gs t = some e' → e' = e := by
  intro e' hlf
  have h2 := toLFTerm?_of_elab_noULam he (toLFTerm?_noULam hlf)
  rw [hlf] at h2; exact Option.some.inj h2

theorem instantiate_closed (σ : Nat → LF.Term) :
    ∀ {d : Nat} {t : LF.Term}, WellScoped d t → instantiate σ d t = t
  | _, _, .var h => by simp [instantiate, h]
  | _, _, .srt | _, _, .con => rfl
  | _, _, .app hf hu => by simp [instantiate, instantiate_closed σ hf, instantiate_closed σ hu]
  | _, _, .pi ha hb => by simp [instantiate, instantiate_closed σ ha, instantiate_closed σ hb]
  | _, _, .lam ha hb => by simp [instantiate, instantiate_closed σ ha, instantiate_closed σ hb]

/-- **Unified Church-style typing soundness** for all 12 rules of Part 2b (`dkRulesPart2.drop 13`). -/
theorem typing_sound_inst {env : DeduktiEnv} {store : TTerm → Prop}
    {p : Profile} {θ : Theory} {σ : Nat → LF.Term} {Γbase : Ctx}
    (hS : StoreOk env store)
    (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hform : θ.FormedSignature p)
    (hkind : p.sortAxiom .kind = none)
    (hsortTop : ∀ top, p.sortAxiom top = none → top = .kind)
    (cb : TypingCallbacks env store p θ σ Γbase)
    {Γctx j} (hΓ : CtxOnlyFamHeads Γctx)
    (hd : SDerivable (DeduktiTheory store) Γctx j) :
    TypingSemCore env store p θ σ Γbase cb Γctx j := by
  refine dk_strong_ind (TypingSemCore env store p θ σ Γbase cb)
    (fun _ _ _ hc hm => by
      rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial)
    (fun _ _ _ ha => by
      obtain ⟨q, _, _, rfl, hm⟩ := hS.only_tables ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
    (fun Γ' r inst hc hrm hi hprems => ?_) hΓ hd
  cases inst with
  | mk prems concl =>
    by_cases hmem : r ∈ dkRulesPart2.drop 13
    · obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
      simp only [dkRulesPart2, List.drop_succ_cons, List.drop_zero, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        cases hconcls; dsimp only [PaperRule.nlocals, List.length] at hsol hpi hceq; rw [hceq]
        simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
        dsimp only [TypingSemCore]
      -- 1. sort/of
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, _⟩ := inv_prem_reset1 hpi1
        have ih := (hprems _ List.mem_cons_self).2
        have hw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          TypingSemCore] at ih hw
        intro hg hokA gs Δ hwf hcty
        obtain ⟨eA, eT, heA, heT, hokT, hdetA, hdetT, htA⟩ := ih hg hokA gs Δ hwf hcty
        rcases htA.correct hcb hct hform hwf with ⟨top, htopEq, htop⟩ | ⟨st, hst⟩
        · have := hsortTop top htop; subst this
          have hrs := cb.whnfKindSort (ctxOnlyFamHeads_reset hc) hw hwf hcty.1 heT hokT htopEq
          exact ⟨eA, .kind, heA, hrs, hdetA, htopEq ▸ htA⟩
        · obtain ⟨hrs, hcv⟩ := cb.whnfSort (ctxOnlyFamHeads_reset hc) hw hwf hcty.1 heT hokT hdetT ⟨st, hst⟩
          have hax : p.sortAxiom .type = some .kind :=
            cb.subProf.1 .type .kind (by unfold DeduktiEnv.toProfile; rw [toProfile_sortAxiom]; rfl)
          exact ⟨eA, .type, heA, hrs, hdetA, .conv htA hcv (.sort hax)⟩
      -- 2. ty/sort
      · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
        have hsp := (hprems _ List.mem_cons_self).1
        dsimp only [List.map] at hsp
        obtain ⟨hs, ht⟩ := sort_axiom_sound hS hc hsp
        rw [hs, ht]
        intro _ _ gs Δ _ _
        have hax : p.sortAxiom .type = some .kind :=
          cb.subProf.1 .type .kind (by unfold DeduktiEnv.toProfile; rw [toProfile_sortAxiom]; rfl)
        exact ⟨.srt .type, .srt .kind, .srtType, .srtKind, cb.tyOk_srt (rs := .kind) rfl,
          elab_det_toLFTerm? .srtType, elab_det_toLFTerm? .srtKind, .sort hax⟩
      -- 3. ty/var
      · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
        have hvt := struct_sound hS hc (hprems _ List.mem_cons_self).1
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          StructCore] at hvt
        intro hg _ gs Δ _ hcty
        obtain ⟨k, idx, eT, hxk, hidx, heT, hdetT, hlk⟩ := hcty.2.1 _ _ hvt
        have hlt : idx < gs.length := idxOf?_lt hidx
        refine ⟨.var (0 + idx), eT, hxk ▸ .fv hidx, heT, cb.guard_tyOk hg hvt,
          elab_det_toLFTerm? (hxk ▸ .fv hidx), hdetT, ?_⟩
        simpa [instantiate, hlt] using HasType.var hlk
      -- 4. ty/pvar
      · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
        have hvt := struct_sound hS hc (hprems _ List.mem_cons_self).1
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          StructCore] at hvt
        intro hg _ gs Δ _ hcty
        obtain ⟨hkc, eT, heT, hdetT, hty⟩ := hcty.2.2 _ _ hvt
        refine ⟨.var (0 + gs.length + encTermNat _), eT, .pvar hkc, heT, cb.guard_tyOk hg hvt,
          elab_det_toLFTerm? (.pvar hkc), hdetT, ?_⟩
        simpa [instantiate, Nat.zero_add, show ¬ (gs.length + encTermNat _ < gs.length) by omega] using hty
      -- 5. ty/const
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
        have hst := derivable_store_head hc (by decide)
          (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hst
        obtain ⟨e, he, hce, hte⟩ := hS.symTy_iff.mp hst
        have hca := (TCalcSpec.Term.app.inj hce).2
        have hm : hoSW τ 0 (.loc 0) = e.modTok := (List.cons.inj hca).1
        have hcn : hoSW τ 0 (.loc 1) = e.nameTok := (List.cons.inj (List.cons.inj hca).2).1
        intro _ _ gs Δ _ _
        have htyθ : θ.constType e.constName = some e.tyLF := cb.ext.constType _ _ (env.lookupType_of_mem he)
        have hlift : lift gs.length 0 e.tyLF = e.tyLF := e.tyClosed.lift gs.length 0
        have hinst : instantiate σ gs.length e.tyLF = e.tyLF := by
          have : instantiate σ gs.length (lift gs.length 0 e.tyLF) = lift gs.length 0 (inst σ e.tyLF) :=
            instantiate_lift_ge σ e.tyLF gs.length 0
          have hc2 : inst σ e.tyLF = e.tyLF := instantiate_closed σ e.tyClosed
          rw [hlift] at this; rw [this, hc2, hlift]
        refine ⟨.con (encConst (hoSW τ 0 (.loc 0)) (hoSW τ 0 (.loc 1))), lift gs.length 0 e.tyLF,
          .const (hm ▸ e.mClosed) (hcn ▸ e.cClosed), hte ▸ e.tyElab.weaken_nil gs,
          hte ▸ cb.tyOk_symTy he,
          elab_det_toLFTerm? (.const (hm ▸ e.mClosed) (hcn ▸ e.cClosed)),
          elab_det_toLFTerm? (hte ▸ e.tyElab.weaken_nil gs), ?_⟩
        rw [hlift, hinst, hm, hcn]; exact .con htyθ
      -- 6. ty/pi
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨⟨L, hL⟩, ps3, hpi3, hhold3⟩ := inv_prem_fresh_with_atom hpi2
          (fun q hq => hprems q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))
        obtain ⟨ps4, rfl, _⟩ := inv_prem_atom hpi3
        have hprof := derivable_store_head hc (by decide) (hprems _ List.mem_cons_self).1
        have ihA := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        have hpr := prod_rule_sound hS hc (hhold3 _ List.mem_cons_self).1
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          TypingSemCore] at hprof ihA hpr
        have hpeq := (hS.profile_iff.mp hprof).2
        obtain ⟨r1, r2, r3, hr1, hr2, hr3, hrmem⟩ := hpr
        intro hg hokPi gs Δ hwf hcty
        let k := freshAbove bound (gs ++ L)
        have hbk : bound ≤ k := le_freshAbove _ _
        have hkgs : k ∉ gs := fun hm => not_mem_freshAbove _ _ (List.mem_append_left _ hm)
        have hkL : k ∉ L := fun hm => not_mem_freshAbove _ _ (List.mem_append_right _ hm)
        have heA0 := (typing_elab_sound hS hc (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
          gs (ctxTyped_to_ctxElabOk hcty)).1
        obtain ⟨eA0, _, hA0, _⟩ := heA0
        have heB0 := typing_elab_sound hS (ctxOnlyFamHeads_cons_G hc) (hL k hbk hkL).1
        simp only [List.map, 
          hoSW_updLoc_ne (by decide : (1 : Nat) ≠ 3), hoSW_updLoc_ne (by decide : (5 : Nat) ≠ 3),
          hoSW_updLoc_eq, TypingElabCore] at heB0
        obtain ⟨⟨eB0, _, hB0, _⟩, _, _⟩ := heB0 (k :: gs) (ctxElabOk_cons_fv (ctxTyped_to_ctxElabOk hcty) hkgs hA0)
        obtain ⟨bb, hτb⟩ := lam_of_apply_updLoc (by decide : (4 : Nat) ≠ 3) hB0
        have hlam : hoSW τ 0 (.lam (.app "@apply" [.loc 4, .bvar 0])) = .lam bb := by
          exact hoSW_eta_lam hτb
        rw [hlam] at hokPi ⊢
        obtain ⟨hokA, hokB⟩ := cb.tyOk_pi_inv hokPi
        have hkbb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
        rw [hoSW_beta1_updLoc (x := 3) hτb (by decide)] at hB0
        have hb0 : Elab 1 gs bb eB0 := (elab_open_zero_iff hkgs hkbb).mp hB0
        obtain ⟨eA, rs1, heA, hrs1, _, htA⟩ := ihA hg hokA gs Δ hwf hcty
        rw [hr1] at hrs1; cases Option.some.inj hrs1
        have ihB := (hL k hbk hkL).2
        simp only [List.map, 
          hoSW_updLoc_ne (by decide : (1 : Nat) ≠ 3), hoSW_updLoc_ne (by decide : (5 : Nat) ≠ 3),
          hoSW_updLoc_eq, hoSW_beta1_updLoc (x := 3) hτb (by decide), TypingSemCore] at ihB
        obtain ⟨eB, rs2, heB, hrs2, _, htB⟩ :=
          ihB (cb.guard_cons_G hg hokA) (cb.tyOk_open hb0 hokB)
            (k :: gs) (instantiate σ gs.length eA :: Δ)
            (.cons hwf htA) (ctxTyped_cons_fv hcb hct hcty hkgs heA)
        rw [hr2] at hrs2; cases Option.some.inj hrs2
        have hb : Elab 1 gs bb eB := (elab_open_zero_iff hkgs hkbb).mp heB
        have hpmem : ⟨r1, r2, r3⟩ ∈ p.products :=
          cb.subProf.2 _ (by unfold DeduktiEnv.toProfile; rw [hpeq]; exact hrmem)
        refine ⟨.pi eA eB, .srt r3, .pi heA hb, toSrt?_elab hr3, cb.tyOk_srt hr3,
          elab_det_toLFTerm? (.pi heA hb), elab_det_toLFTerm? (toSrt?_elab hr3), ?_⟩
        exact .pi htA (by simpa [List.length_cons, List.cons_append] using htB) hpmem
      -- 7. tlb/ok
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
        have iht := (hprems _ List.mem_cons_self).2
        have ihs := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        have hpr := prod_rule_sound hS hc
          (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
        simp only [List.map, 
          TypingSemCore] at iht ihs hpr
        obtain ⟨r1, r2, r3, hr1, hr2, _, hrmem⟩ := hpr
        intro hg hokt hpeq gs Δ r1' hr1' hwf hcty
        rw [hr1] at hr1'; cases Option.some.inj hr1'
        obtain ⟨et, eT, het, heT, hokT, hdett, hdetT, htt⟩ := iht hg hokt gs Δ hwf hcty
        obtain ⟨eT2, rs2, heT2, hrs2, _, htT2⟩ := ihs hg hokT gs Δ hwf hcty
        rw [hr2] at hrs2; cases Option.some.inj hrs2
        have hpmem : ⟨r1, r2, r3⟩ ∈ p.products :=
          cb.subProf.2 _ (by unfold DeduktiEnv.toProfile; rw [hpeq]; exact hrmem)
        rcases htt.correct hcb hct hform hwf with ⟨top, htopEq, htop⟩ | ⟨st, hst⟩
        · have := hsortTop top htop; subst this
          have her := Elab.erase_eq heT heT2
          have he2 : erase (instantiate σ gs.length eT2) = .srt .kind := by
            rw [erase_instantiate, ← her, ← erase_instantiate, htopEq]; rfl
          cases h2 : instantiate σ gs.length eT2 <;> simp [h2, erase] at he2
          subst he2; rw [h2] at htT2
          obtain ⟨t', ht', _⟩ := htT2.sort_inv; rw [hkind] at ht'; cases ht'
        · rcases cb.profStdOrCoc with rfl | rfl
          · have heqS : st = r2 := by
              have her : erase (instantiate σ gs.length eT) = erase (instantiate σ gs.length eT2) := by
                rw [erase_instantiate, erase_instantiate, Elab.erase_eq heT heT2]
              cases st <;> cases r2
              · rfl
              · exact (erase_eq_not_kind_type hcr hhead hcb hct hform hwf hwf htT2 hst her.symm).elim
              · exact (erase_eq_not_kind_type hcr hhead hcb hct hform hwf hwf hst htT2 her).elim
              · rfl
            subst heqS
            exact ⟨et, eT, st, r3, het, heT, hokT, hdett, hdetT, htt, hst, hpmem⟩
          · have hcocMem : ⟨r1, st, st⟩ ∈ cocProfile.products := by
              cases r1 <;> cases st <;> simp [cocProfile, LFProfile.typeTypeType,
                LFProfile.typeKindKind, LFProfile.kindKindKind]
            exact ⟨et, eT, st, st, het, heT, hokT, hdett, hdetT, htt, hst, hcocMem⟩
      -- 8. ty/lam
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_with_atom hpi2
          (fun q hq => hprems q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))
        have hprof := derivable_store_head hc (by decide) (hprems _ List.mem_cons_self).1
        have ihA := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          TypingSemCore] at hprof ihA
        have hpeq := (hS.profile_iff.mp hprof).2
        intro hg hokLam gs Δ hwf hcty
        let k := freshAbove bound (gs ++ L)
        have hbk : bound ≤ k := le_freshAbove _ _
        have hkgs : k ∉ gs := fun hm => not_mem_freshAbove _ _ (List.mem_append_left _ hm)
        have hkL : k ∉ L := fun hm => not_mem_freshAbove _ _ (List.mem_append_right _ hm)
        obtain ⟨eA0, _, hA0, _⟩ := (typing_elab_sound hS hc
          (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1 gs (ctxTyped_to_ctxElabOk hcty)).1
        have heb0 := typing_elab_sound hS (ctxOnlyFamHeads_cons_G hc) (hL k hbk hkL).1
        simp only [List.map, 
          hoSW_updLoc_ne (by decide : (0 : Nat) ≠ 3), hoSW_updLoc_ne (by decide : (1 : Nat) ≠ 3),
          hoSW_updLoc_ne (by decide : (2 : Nat) ≠ 3), hoSW_updLoc_eq, TypingElabCore] at heb0
        obtain ⟨⟨eb0, _, hb0o, _⟩, _, _, _⟩ := heb0 (k :: gs)
          (ctxElabOk_cons_fv (ctxTyped_to_ctxElabOk hcty) hkgs hA0)
        obtain ⟨bb, hτb⟩ := lam_of_apply_updLoc (by decide : (4 : Nat) ≠ 3) hb0o
        have hlamb : hoSW τ 0 (.lam (.app "@apply" [.loc 4, .bvar 0])) = .lam bb := by
          exact hoSW_eta_lam hτb
        rw [hlamb] at hokLam ⊢
        obtain ⟨hokA, hokb⟩ := cb.tyOk_lam_inv hokLam
        have hkbb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
        rw [hoSW_beta1_updLoc (x := 3) hτb (by decide)] at hb0o
        have hb0 : Elab 1 gs bb eb0 := (elab_open_zero_iff hkgs hkbb).mp hb0o
        obtain ⟨eA, r1, heA, hr1, _, htA⟩ := ihA hg hokA gs Δ hwf hcty
        have ihb := (hL k hbk hkL).2
        simp only [List.map, 
          hoSW_updLoc_ne (by decide : (0 : Nat) ≠ 3), hoSW_updLoc_ne (by decide : (1 : Nat) ≠ 3),
          hoSW_updLoc_ne (by decide : (2 : Nat) ≠ 3), hoSW_updLoc_eq,
          hoSW_beta1_updLoc (x := 3) hτb (by decide), TypingSemCore] at ihb
        obtain ⟨eb, eB, r2, r3, heb, heB, hokBo, _, _, htb, htB, hpmem⟩ :=
          ihb (cb.guard_cons_G hg hokA) (cb.tyOk_open hb0 hokb) hpeq
            (k :: gs) (instantiate σ gs.length eA :: Δ) r1 hr1
            (.cons hwf htA) (ctxTyped_cons_fv hcb hct hcty hkgs heA)
        obtain ⟨bB, hτB⟩ := lam_of_apply_updLoc (by decide : (5 : Nat) ≠ 3) heB
        rw [hoSW_beta1_updLoc (x := 3) hτB (by decide)] at heB hokBo
        have hkbB : k ∉ namesOf bB := solWf_namesOf_lam hsol (by decide) hτB hbk
        have hb : Elab 1 gs bb eb := (elab_open_zero_iff hkgs hkbb).mp heb
        have hB : Elab 1 gs bB eB := (elab_open_zero_iff hkgs hkbB).mp heB
        have hlamB : hoSW τ 0 (.lam (.app "@apply" [.loc 5, .bvar 0])) = .lam bB := by
          exact hoSW_eta_lam hτB
        rw [hlamB]
        refine ⟨.lam eA eb, .pi eA eB, .lam heA hb, .pi heA hB,
          cb.tyOk_pi hokA (cb.tyOk_close hB hokBo),
          elab_det_toLFTerm? (.lam heA hb), elab_det_toLFTerm? (.pi heA hB), ?_⟩
        exact .lam htA (by simpa [List.length_cons, List.cons_append] using htB) hpmem
          (by simpa [List.length_cons, List.cons_append] using htb)
      -- 9. ty/app
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_reset1 hpi1
        obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
        have ihf := (hprems _ List.mem_cons_self).2
        have hw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
        have ihu := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          TypingSemCore] at ihf hw ihu
        intro hg hokApp gs Δ hwf hcty
        obtain ⟨hokf, hoku⟩ := cb.tyOk_app_inv hokApp
        obtain ⟨ef, eTf, hef, heTf, hokTf, _, hdetTf, htf⟩ := ihf hg hokf gs Δ hwf hcty
        obtain ⟨epi0, hepi0, _, _, _⟩ := whnf_elab_sound hS (ctxOnlyFamHeads_reset hc) hw heTf
        obtain ⟨bB, _, _, hbeq, _, hB0, _⟩ := hepi0.inv_pi
        rw [hbeq] at hw
        have hokPi := cb.tyOk_whnf (ctxOnlyFamHeads_reset hc) hw heTf hokTf
        obtain ⟨hokA, hokB⟩ := cb.tyOk_pi_inv hokPi
        rcases htf.correct hcb hct hform hwf with ⟨top, htopEq, htop⟩ | ⟨st, hst⟩
        · have := hsortTop top htop; subst this
          exact (cb.whnfKindNotPi (ctxOnlyFamHeads_reset hc) hw hwf hcty.1 heTf hokTf htopEq).elim
        · obtain ⟨eA, eB, sPi, heA, heB, hdetA, _, hcvPi, htPi⟩ :=
            cb.whnfPi (ctxOnlyFamHeads_reset hc) hw hwf hcty.1 heTf hokTf hdetTf ⟨st, hst⟩
          obtain ⟨sA, _, _, htA, _, _, _⟩ := htPi.pi_inv
          obtain ⟨eu, heu, _, htu⟩ := ihu hg hoku hokA gs Δ eA sA hwf hcty heA hdetA htA
          have hτB := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hB0))
          rw [hoSW_beta1 hτB]
          refine ⟨.app ef eu, subst0 eu eB, .app hef heu, elab_subst0 heB heu,
            cb.tyOk_subst heB heu hokB hoku,
            elab_det_toLFTerm? (.app hef heu), elab_det_toLFTerm? (elab_subst0 heB heu), ?_⟩
          rw [instantiate_subst0]
          exact .app (.conv htf hcvPi htPi) htu
      -- 10. chk/ulam
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_reset1 hpi
        obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_with_atom hpi1
          (fun q hq => hprems q (List.mem_cons_of_mem _ hq))
        have hw := (hprems _ List.mem_cons_self).1
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hw
        intro hg hokU hokT gs Δ eT sT hwf hcty heT hdetT htT
        obtain ⟨epi0, hepi0, _, _, _⟩ := whnf_elab_sound hS (ctxOnlyFamHeads_reset hc) hw heT
        obtain ⟨bB, _, _, hbeq, _, hB0, _⟩ := hepi0.inv_pi
        rw [hbeq] at hw
        have hokPi := cb.tyOk_whnf (ctxOnlyFamHeads_reset hc) hw heT hokT
        obtain ⟨hokA, hokB⟩ := cb.tyOk_pi_inv hokPi
        obtain ⟨eA, eB, sPi, heA, heB, _, _, hcvPi, htPi⟩ :=
          cb.whnfPi (ctxOnlyFamHeads_reset hc) hw hwf hcty.1 heT hokT hdetT ⟨sT, htT⟩
        obtain ⟨s1, s2, s3, htA, htB, hpmem, _⟩ := htPi.pi_inv
        have hτB := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hB0))
        let k := freshAbove bound (gs ++ L)
        have hbk : bound ≤ k := le_freshAbove _ _
        have hkgs : k ∉ gs := fun hm => not_mem_freshAbove _ _ (List.mem_append_left _ hm)
        have hkL : k ∉ L := fun hm => not_mem_freshAbove _ _ (List.mem_append_right _ hm)
        have hkbB : k ∉ namesOf bB := solWf_namesOf_lam hsol (by decide) hτB hbk
        have hBo : Elab 0 (k :: gs) (hoSubst (hoBetaMap 0 [freshAtom k]) bB) eB :=
          (elab_open_zero_iff hkgs hkbB).mpr heB
        have heb0 := typing_elab_sound hS (ctxOnlyFamHeads_cons_G hc) (hL k hbk hkL).1
        simp only [List.map, 
          hoSW_updLoc_ne (by decide : (1 : Nat) ≠ 3), hoSW_updLoc_eq,
          hoSW_beta1_updLoc (x := 3) hτB (by decide), TypingElabCore] at heb0
        obtain ⟨⟨eb0, hb0o⟩, _, _⟩ := heb0 (k :: gs) eB
          (ctxElabOk_cons_fv (ctxTyped_to_ctxElabOk hcty) hkgs heA) hBo
        obtain ⟨bb, hτb⟩ := lam_of_apply_updLoc (by decide : (4 : Nat) ≠ 3) hb0o
        have hlam : hoSW τ 0 (.lam (.app "@apply" [.loc 4, .bvar 0])) = .lam bb := by
          exact hoSW_eta_lam hτb
        rw [hlam] at hokU ⊢
        have hokb := cb.tyOk_ulam_inv hokU
        have hkbb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
        rw [hoSW_beta1_updLoc (x := 3) hτb (by decide)] at hb0o
        have hb0 : Elab 1 gs bb eb0 := (elab_open_zero_iff hkgs hkbb).mp hb0o
        have ihb := (hL k hbk hkL).2
        simp only [List.map, 
          hoSW_updLoc_ne (by decide : (1 : Nat) ≠ 3), hoSW_updLoc_eq,
          hoSW_beta1_updLoc (x := 3) hτB (by decide), hoSW_beta1_updLoc (x := 3) hτb (by decide), TypingSemCore] at ihb
        obtain ⟨eb, heb, _, htb⟩ :=
          ihb (cb.guard_cons_G hg hokA) (cb.tyOk_open hb0 hokb) (cb.tyOk_open heB hokB)
            (k :: gs) (instantiate σ gs.length eA :: Δ) eB s2
            (.cons hwf htA) (ctxTyped_cons_fv hcb hct hcty hkgs heA) hBo
            (elab_det_toLFTerm? hBo) (by simpa [List.length_cons, List.cons_append] using htB)
        have hb : Elab 1 gs bb eb := (elab_open_zero_iff hkgs hkbb).mp heb
        refine ⟨.lam eA eb, .ulam hb, elab_det_toLFTerm? (.ulam hb), ?_⟩
        exact .conv (.lam htA htB hpmem (by simpa [List.length_cons, List.cons_append] using htb))
          (.symm _ _ hcvPi) htT
      -- 11. chk/lam
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_reset1 hpi
        obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
        obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_with_atom hpi3
          (fun q hq => hprems q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))))
        have hw := (hprems _ List.mem_cons_self).1
        have ihA := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        have hec := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          TypingSemCore] at hw ihA hec
        intro hg hokLam hokT gs Δ eT sT hwf hcty heT hdetT htT
        obtain ⟨epi0, hepi0, _, _, _⟩ := whnf_elab_sound hS (ctxOnlyFamHeads_reset hc) hw heT
        obtain ⟨bB, _, _, hbeq, _, hB0, _⟩ := hepi0.inv_pi
        rw [hbeq] at hw
        have hokPi := cb.tyOk_whnf (ctxOnlyFamHeads_reset hc) hw heT hokT
        obtain ⟨hokA2, hokB⟩ := cb.tyOk_pi_inv hokPi
        obtain ⟨eA2, eB, sPi, heA2, heB, _, _, hcvPi, htPi⟩ :=
          cb.whnfPi (ctxOnlyFamHeads_reset hc) hw hwf hcty.1 heT hokT hdetT ⟨sT, htT⟩
        obtain ⟨d, c, r', htA2, htB, hpmem, _⟩ := htPi.pi_inv
        have hτB := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hB0))
        let k := freshAbove bound (gs ++ L)
        have hbk : bound ≤ k := le_freshAbove _ _
        have hkgs : k ∉ gs := fun hm => not_mem_freshAbove _ _ (List.mem_append_left _ hm)
        have hkL : k ∉ L := fun hm => not_mem_freshAbove _ _ (List.mem_append_right _ hm)
        have hkbB : k ∉ namesOf bB := solWf_namesOf_lam hsol (by decide) hτB hbk
        have hBo : Elab 0 (k :: gs) (hoSubst (hoBetaMap 0 [freshAtom k]) bB) eB :=
          (elab_open_zero_iff hkgs hkbB).mpr heB
        obtain ⟨eA0, _, hA0, _⟩ := (typing_elab_sound hS hc
          (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1 gs (ctxTyped_to_ctxElabOk hcty)).1
        have heb0 := typing_elab_sound hS (ctxOnlyFamHeads_cons_G hc) (hL k hbk hkL).1
        simp only [List.map, 
          hoSW_updLoc_ne (by decide : (3 : Nat) ≠ 5), hoSW_updLoc_eq,
          hoSW_beta1_updLoc (x := 5) hτB (by decide), TypingElabCore] at heb0
        obtain ⟨⟨eb0, hb0o⟩, _, _⟩ := heb0 (k :: gs) eB
          (ctxElabOk_cons_fv (ctxTyped_to_ctxElabOk hcty) hkgs hA0) hBo
        obtain ⟨bb, hτb⟩ := lam_of_apply_updLoc (by decide : (6 : Nat) ≠ 5) hb0o
        have hlam : hoSW τ 0 (.lam (.app "@apply" [.loc 6, .bvar 0])) = .lam bb := by
          exact hoSW_eta_lam hτb
        rw [hlam] at hokLam ⊢
        obtain ⟨hokA, hokb⟩ := cb.tyOk_lam_inv hokLam
        have hkbb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
        rw [hoSW_beta1_updLoc (x := 5) hτb (by decide)] at hb0o
        have hb0 : Elab 1 gs bb eb0 := (elab_open_zero_iff hkgs hkbb).mp hb0o
        obtain ⟨eA, s1, heA, _, _, htA⟩ := ihA hg hokA gs Δ hwf hcty
        have hcvA : Conv θ (instantiate σ gs.length eA) (instantiate σ gs.length eA2) :=
          cb.econvTy hc hg hec hwf hcty.1 heA heA2 hokA hokA2 htA htA2
        obtain ⟨r'', hpmem'⟩ := cb.chkLamProd hc hg hec hwf hcty.1 heA heA2 hokA hokA2 htA htA2 hpmem hcvA ⟨bb, hokLam⟩
        have htB' : HasType p θ (instantiate σ gs.length eA :: (Δ ++ Γbase))
            (instantiate σ (gs.length + 1) eB) (.srt c) :=
          htB.convertHead hcb hct (.symm _ _ hcvA) htA2
        have ihb := (hL k hbk hkL).2
        simp only [List.map, 
          hoSW_updLoc_ne (by decide : (3 : Nat) ≠ 5), hoSW_updLoc_eq,
          hoSW_beta1_updLoc (x := 5) hτB (by decide), hoSW_beta1_updLoc (x := 5) hτb (by decide), TypingSemCore] at ihb
        obtain ⟨eb, heb, _, htb⟩ :=
          ihb (cb.guard_cons_G hg hokA) (cb.tyOk_open hb0 hokb) (cb.tyOk_open heB hokB)
            (k :: gs) (instantiate σ gs.length eA :: Δ) eB c
            (.cons hwf htA) (ctxTyped_cons_fv hcb hct hcty hkgs heA) hBo
            (elab_det_toLFTerm? hBo) (by simpa [List.length_cons, List.cons_append] using htB')
        have hb : Elab 1 gs bb eb := (elab_open_zero_iff hkgs hkbb).mp heb
        refine ⟨.lam eA eb, .lam heA hb, elab_det_toLFTerm? (.lam heA hb), ?_⟩
        exact .conv (.lam htA htB' hpmem' (by simpa [List.length_cons, List.cons_append] using htb))
          (.trans _ _ _ (Conv.pi hcvA (.refl _)) (.symm _ _ hcvPi)) htT
      -- 12. chk/conv
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
        have iht := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        have hec := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
        simp only [List.map, 
          TypingSemCore] at iht hec
        intro hg hokt hokT gs Δ eT sT hwf hcty heT _ htT
        obtain ⟨et, eT2, het, heT2, hokT2, hdett, _, htt⟩ := iht hg hokt gs Δ hwf hcty
        rcases htt.correct hcb hct hform hwf with ⟨top, htopEq, htop⟩ | ⟨s2, hs2⟩
        · have := hsortTop top htop; subst this
          exact (cb.notEconvKind hc hg hec hwf hcty.1 heT2 heT hokT2 hokT htopEq htT).elim
        · have hcv := cb.econvTy hc hg hec hwf hcty.1 heT2 heT hokT2 hokT hs2 htT
          exact ⟨et, het, hdett, .conv htt hcv htT⟩
    · have hother : r ∈ dkRulesPart2.take 13 ++ dkRulesPart3 ++ dkRulesPart4 ++ dkRulesPart5 ++
          dkRulesPart6a ++ dkRulesPart6b := by
        simp only [dkRules, List.mem_append] at hrm ⊢
        rcases hrm with ((((h2 | h3) | h4) | h5) | h6a) | h6b
        · rcases List.mem_append.mp ((List.take_append_drop 13 dkRulesPart2).symm ▸ h2) with h | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
          · exact (hmem h).elim
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
        · exact Or.inl (Or.inl (Or.inr h5))
        · exact Or.inl (Or.inr h6a)
        · exact Or.inr h6b
      have hall := List.all_eq_true.mp typing_only_part2_drop13 r hother
      obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
      simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall
      cases c with
      | app ch _ =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hall
          rw [hceq, hoSW_app_of_ne hall.2]; dsimp only [TypingSemCore]; split
          · rename_i heq; exact (hall.1.1.1.1 (TCalcSpec.Term.app.inj heq).1).elim
          · rename_i heq; exact (hall.1.1.1.2 (TCalcSpec.Term.app.inj heq).1).elim
          · rename_i heq; exact (hall.1.1.2 (TCalcSpec.Term.app.inj heq).1).elim
          · rename_i heq; exact (hall.1.2 (TCalcSpec.Term.app.inj heq).1).elim
          · trivial
      | _ => simp at hall

/-! ## Section 4b: Concrete `TypingCallbacks` specializations -/

/-- Explicit sort-disjointness predicate (`Type` vs `Kind` separation). -/
def SortDisjoint (p : Profile) (θ : Theory) : Prop :=
  ∀ Γ a b s₁ s₂, WellFormedCtx p θ Γ →
    HasType p θ Γ a (.srt s₁) → HasType p θ Γ b (.srt s₂) →
    Conv θ a b → s₁ = s₂

theorem sortDisjoint_of_sr {p : Profile} {θ : Theory} (hfun : Functional p)
    (hcr : Confluent (Step θ)) (hhead : θ.Headed) (hcb : θ.ClosedBodies)
    (hsr : SubjectReductionSub p θ (fun _ => True)) : SortDisjoint p θ :=
  fun _ _ _ _ _ hwf ha hb hcv => hasType_sort_disjoint hfun hcr hhead hcb hsr hwf ha hb hcv

private theorem erasedConv_einstantiate_term' {θ : Theory} (hcb : θ.ClosedBodies)
    (σ : Nat → ETerm) (d : Nat) {a b : ETerm} (h : ErasedConv θ a b) :
    ErasedConv θ (einstantiate σ d a) (einstantiate σ d b) := by
  have stepI : ∀ {x y : ETerm} (c : Nat), EStep θ x y →
      EStep θ (einstantiate σ c x) (einstantiate σ c y) := by
    intro x y c st
    induction st generalizing c with
    | beta body arg =>
        have hb := congrArg erase (instantiate_subst0 (fun k => fillDummy (σ k)) c
          (fillDummy arg) (fillDummy body))
        simp only [subst0, erase_instantiate, erase_subst, erase_fillDummy] at hb
        change EStep θ (.app (.lam (einstantiate σ (c + 1) body)) (einstantiate σ c arg))
          (einstantiate σ c (esubst 0 arg body))
        rw [hb]; exact .beta _ _
    | delta hd =>
        have hcl := congrArg erase (instantiate_of_wellScoped (hcb _ _ hd)
          (fun k => fillDummy (σ k)) (Nat.zero_le c))
        simp only [erase_instantiate, erase_fillDummy] at hcl
        change EStep θ (.con _) (einstantiate σ c (erase _))
        rw [hcl]; exact .delta hd
    | @rule r τ hr =>
        have hl := congrArg erase (instantiate_inst_above (fun k => fillDummy (σ k))
          (fun k => fillDummy (τ k)) c r.lhs)
        have hr' := congrArg erase (instantiate_inst_above (fun k => fillDummy (σ k))
          (fun k => fillDummy (τ k)) c r.rhs)
        simp only [inst, erase_instantiate, erase_fillDummy] at hl hr'
        change EStep θ (einstantiate σ c (einstantiate τ 0 (erase r.lhs)))
          (einstantiate σ c (einstantiate τ 0 (erase r.rhs)))
        rw [hl, hr']
        exact .rule (fun k => einstantiate σ c (τ k)) hr
    | appL _ ih => exact .appL (ih c)
    | appR _ ih => exact .appR (ih c)
    | piL _ ih => exact .piL (ih c)
    | piR _ ih => exact .piR (ih (c + 1))
    | lamB _ ih => exact .lamB (ih (c + 1))
  induction h with
  | rel _ _ st => exact .rel _ _ (stepI d st)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem not_erasedConv_kind_of_noKind {θ : Theory}
    (hcr : Confluent (Step θ)) (halg : θ.LeftAlgebraic)
    (hll : ∀ r, θ.rule r → (patternVars r.lhs).Nodup) (hnk : TheoryNoKind θ)
    {b : LF.Term} (hb : noKind b = true) (hec : ErasedConv θ (.srt .kind) (erase b)) : False := by
  have hcrE := confluent_estep_of_confluent hcr halg hll
  obtain ⟨ew, h1, h2⟩ := joinable_of_confluent hcrE hec
  obtain ⟨wa, hra, hea⟩ := ereduces_lift_of_leftLinear halg hll (t := .srt .kind) h1
  obtain ⟨wb, hrb, heb⟩ := ereduces_lift_of_leftLinear halg hll h2
  have hwa : wa = .srt .kind := (srt_normal halg.headed .kind).reflTransGen_eq hra
  rw [hwa] at hea; rw [← hea] at heb
  cases wb <;> simp [erase] at heb
  subst heb; exact not_conv_kind_of_noKind hcr halg hnk hb (Reduces.conv hrb)

theorem toProfile_eq_std_or_coc (op : Option TTerm) :
    toProfile op = LFProfile.standardLF ∨ toProfile op = cocProfile := by
  unfold toProfile; split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem toProfile_sortAxiom_top (op : Option TTerm) (top : Srt)
    (h : (toProfile op).sortAxiom top = none) : top = .kind := by
  rw [toProfile_sortAxiom] at h; cases top <;> simp [LFProfile.typeAxiom] at h; rfl

/-- Shared helper extracting `conv-b` when `has-e unit` is absent from `Γctx`. -/
private theorem econv_to_conv_b_of_noE {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) {Γctx a b} (hΓ : CtxOnlyFamHeads Γctx)
    (hnoE : ∀ f, (f, .app "has-e" [.app "unit" []]) ∉ Γctx)
    (hd : SDerivable (DeduktiTheory store) Γctx (.app "econv" [a, b])) :
    SDerivable (DeduktiTheory store) (resetFams ["G", "E", "HasE", "M"] Γctx)
      (.app "conv-b" [a, b, .app "tt" []]) := by
  have honly : (dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++ dkRulesPart5 ++ dkRulesPart6a ++
      dkRulesPart6b.take 61).all (fun r => r.kind != .infer ||
        match r.concls with | [.app h _] => h != "econv" && h != "@apply" | _ => false) = true := by
    decide +kernel
  generalize hj : TCalcSpec.Term.app "econv" [a, b] = j at hd
  cases hd with
  | assumption hm => subst hj; exact (hΓ.not_mem_other (by decide) hm).elim
  | rule hr hsp =>
      cases hr with
      | storeFact hs => subst hj; exact (hS.not_mem_other (by decide) hs).elim
      | inferRule hrm hi =>
          rename_i r
          have hmem : r ∈ dkRulesPart6b.drop 61 := by
            by_contra hnot
            have hprefix : r ∈ dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++ dkRulesPart5 ++
                dkRulesPart6a ++ dkRulesPart6b.take 61 := by
              simp only [dkRules, List.mem_append] at hrm ⊢
              rcases hrm with ((((h2 | h3) | h4) | h5) | h6a) | h6b
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))
              · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
              · exact Or.inl (Or.inl (Or.inr h5))
              · exact Or.inl (Or.inr h6a)
              · rcases List.mem_append.mp ((List.take_append_drop 61 dkRulesPart6b).symm ▸ h6b) with h | h
                · exact Or.inr h
                · exact (hnot h).elim
            have hall := List.all_eq_true.mp honly r hprefix
            obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
            rw [← hj] at hceq
            simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall
            cases c with
            | app ch _ =>
                simp only [Bool.and_eq_true, bne_iff_ne] at hall
                rw [hoSW_app_of_ne hall.2] at hceq
                exact hall.1 (TCalcSpec.Term.app.inj hceq).1.symm
            | _ => simp at hall
          obtain ⟨c, τ, _, _, hconcls, _, hpi, hceq⟩ := hi
          rw [← hj] at hceq
          simp only [dkRulesPart6b, List.drop_succ_cons, List.drop_zero, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl
          · cases hconcls; dsimp only at hpi hceq
            simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map] at hceq
            have haa := (TCalcSpec.Term.app.inj hceq).2
            have ha_eq : a = hoSW τ 0 (.loc 0) := (List.cons.inj haa).1
            have hb_eq : b = hoSW τ 0 (.loc 1) := (List.cons.inj (List.cons.inj haa).2).1
            obtain ⟨ps', hps', _⟩ := inv_prem_reset1 hpi
            cases hsp _ (hps' ▸ List.mem_cons_self) with | reset hreq =>
            cases hreq with | req hcb_d =>
            simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hcb_d
            exact ha_eq ▸ hb_eq ▸ hcb_d
          all_goals
            cases hconcls; dsimp only at hpi
            obtain ⟨ps', hps', _⟩ := inv_prem_atom hpi
            cases hsp _ (hps' ▸ List.mem_cons_self) with | req hhe =>
            simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hhe
            obtain ⟨f, hf⟩ := derivable_fam_head hS (by decide) hhe
            exact (hnoE f hf).elim

private theorem noE_notEconvKind {env : DeduktiEnv} {store : TTerm → Prop}
    {p : Profile} {θ : Theory}
    (hS : StoreOk env store) (hll : env.allLeftLinear) (hcrE : Confluent (Step env.toTheory))
    (hkind : p.sortAxiom .kind = none) (hext : env.toTheory.Extends θ)
    (hcr : Confluent (Step θ)) (halg : θ.LeftAlgebraic) (hnk : TheoryNoKind θ)
    {σ : Nat → LF.Term} {Γctx a b gs Δ Γbase ea eb sb}
    (hc : CtxOnlyFamHeads Γctx)
    (hnoE : ∀ f, (f, .app "has-e" [.app "unit" []]) ∉ Γctx)
    (hec : SDerivable (DeduktiTheory store) Γctx (.app "econv" [a, b]))
    (hea : Elab 0 gs a ea) (heb : Elab 0 gs b eb)
    (heq : instantiate σ gs.length ea = .srt .kind)
    (htb : HasType p θ (Δ ++ Γbase) (instantiate σ gs.length eb) (.srt sb)) : False := by
  have hcbD := econv_to_conv_b_of_noE hS hc hnoE hec
  have hecE := conv_b_erased_sound hS (ctxOnlyFamHeads_reset hc) hcbD hea heb
  have hllE : ∀ r, env.toTheory.rule r → (patternVars r.lhs).Nodup := fun r hr => by
    obtain ⟨rr, hrr, rfl⟩ := List.mem_map.mp hr; exact of_decide_eq_true (hll rr hrr)
  have hcrEs := confluent_estep_of_confluent hcrE env.leftAlgebraic hllE
  have hinst := erasedConv_einstantiate_term' env.closedBodies (fun k => erase (σ k)) gs.length hecE
  rw [← erase_instantiate, ← erase_instantiate, heq] at hinst
  obtain ⟨ew, h1, h2⟩ := joinable_of_confluent hcrEs hinst
  obtain ⟨wa, hra, hea'⟩ := ereduces_lift_of_leftLinear env.leftAlgebraic hllE (t := .srt .kind) h1
  obtain ⟨wb, hrb, heb'⟩ := ereduces_lift_of_leftLinear env.leftAlgebraic hllE h2
  have hwa : wa = .srt .kind := (srt_normal env.headed .kind).reflTransGen_eq hra
  rw [hwa] at hea'; rw [← hea'] at heb'
  cases wb <;> simp [erase] at heb'
  subst heb'
  exact not_conv_kind_of_noKind hcr halg hnk (hasType_noKind hkind htb) (Reduces.conv (Reduces.mono hext hrb))

private theorem noE_chkLamProd {env : DeduktiEnv} {store : TTerm → Prop}
    {p : Profile} {θ : Theory} {P : RewriteRule → Prop}
    (hS : StoreOk env store) (hll : env.allLeftLinear) (hcrE : Confluent (Step env.toTheory))
    (hp : p = LFProfile.standardLF ∨ p = cocProfile)
    (hext : env.toTheory.Extends θ) (hP : ∀ r, env.toTheory.rule r → P r)
    (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hform : θ.FormedSignature p)
    (hsr : SubjectReductionSub p θ P)
    {σ : Nat → LF.Term} {Γctx a b gs Δ Γbase ea eb s1 d c r}
    (hc : CtxOnlyFamHeads Γctx)
    (hnoE : ∀ f, (f, .app "has-e" [.app "unit" []]) ∉ Γctx)
    (hec : SDerivable (DeduktiTheory store) Γctx (.app "econv" [a, b]))
    (hwf : WellFormedCtx p θ (Δ ++ Γbase))
    (hea : Elab 0 gs a ea) (heb : Elab 0 gs b eb)
    (hta : HasType p θ (Δ ++ Γbase) (instantiate σ gs.length ea) (.srt s1))
    (htb : HasType p θ (Δ ++ Γbase) (instantiate σ gs.length eb) (.srt d))
    (hpmem : ⟨d, c, r⟩ ∈ p.products) : ∃ r', ⟨s1, c, r'⟩ ∈ p.products := by
  rcases hp with rfl | rfl
  · have hd := standardLF_prod_domain hpmem; dsimp only at hd; subst hd
    cases s1 with
    | type => exact ⟨_, hpmem⟩
    | kind =>
        have hcbD := econv_to_conv_b_of_noE hS hc hnoE hec
        have hecE := conv_b_erased_sound hS (ctxOnlyFamHeads_reset hc) hcbD hea heb
        have hinst := erasedConv_einstantiate_term' env.closedBodies (fun k => erase (σ k)) gs.length hecE
        rw [← erase_instantiate, ← erase_instantiate] at hinst
        exact (standardLF_not_kind_of_erasedConv hcrE hll hext hP hcr hhead hcb hct hform hsr
          hwf hta htb hinst).elim
  · exact ⟨c, by cases s1 <;> cases c <;> decide⟩

/-- **Callback 1: Empty equation context (`noE`)** — **ZERO `BetaNormalizing`**,
    **ZERO `SortDisjoint`**, works under stage-indexed `SubjectReductionSub p θ P`! -/
def typingCallbacks_noE {env : DeduktiEnv} {store : TTerm → Prop}
    {p : Profile} {θ : Theory} {P : RewriteRule → Prop}
    (hS : StoreOk env store) (hll : env.allLeftLinear) (hnu : env.allTransparentNoULam)
    (hcrE : Confluent (Step env.toTheory))
    (hsub : env.toProfile ⊑ p) (hp : p = LFProfile.standardLF ∨ p = cocProfile)
    (hfun : Functional p) (hkind : p.sortAxiom .kind = none)
    (hext : env.toTheory.Extends θ) (hP : ∀ r, env.toTheory.rule r → P r)
    (hcr : Confluent (Step θ)) (halg : θ.LeftAlgebraic)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hform : θ.FormedSignature p)
    (hnk : TheoryNoKind θ) (hsr : SubjectReductionSub p θ P)
    (σ : Nat → LF.Term) (Γbase : Ctx) :
    TypingCallbacks env store p θ σ Γbase where
  subProf := hsub
  ext := hext
  guard Γctx := (∀ f, (f, .app "has-e" [.app "unit" []]) ∉ Γctx) ∧ CtxNoULam Γctx
  tyOk t := noULam t = true
  tyOk_srt h := toSrt?_noULam h
  tyOk_symTy he := (hnu.1 _ he).1
  tyOk_pi ha hb := by simp [noULam, ha, hb]
  tyOk_open hb h := noULam_open0_fwd hb h
  tyOk_close hb h := noULam_open0_bwd hb h
  tyOk_subst hb hu h1 h2 := noULam_subst0 hb hu h1 h2
  tyOk_whnf hc hd he h := by
    obtain ⟨_, _, _, _, hnuw⟩ := whnf_elab_sound hS hc hd he
    exact hnuw hnu h
  tyOk_pi_inv h := by simp only [noULam, Bool.and_eq_true] at h; exact h
  tyOk_lam_inv h := by simp only [noULam, Bool.and_eq_true] at h; exact h
  tyOk_ulam_inv h := by simp [noULam] at h
  tyOk_app_inv h := by simp only [noULam, Bool.and_eq_true] at h; exact h
  guard_tyOk hg hm := And.right hg _ _ hm
  guard_cons_G hg hT :=
    ⟨fun f hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · injection heq with _ h2; injection h2 with hn _; exact absurd hn (by decide)
      · exact And.left hg f hm',
     fun x T' hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · injection heq with _ h2; injection h2 with _ hargs; injection hargs with _ htl; injection htl with hTeq _
        exact hTeq ▸ hT
      · exact And.right hg x T' hm'⟩
  profStdOrCoc := hp
  whnfSort := fun {Γctx t s gs Δ et} hc hw _ _ heT hnuT _ hst => by
    have hlf := toLFTerm?_of_elab_noULam heT hnuT
    obtain ⟨eo, heo, _, hred⟩ := whnf_reduces_sound hS hll hnu hc hw hlf
    obtain ⟨rs, hrs, rfl⟩ := toSrt?_of_elab_srt (elab_of_toLFTerm? heo)
    have hcv : Conv θ (instantiate σ gs.length et) (.srt rs) :=
      Reduces.conv (Reduces.instantiate_term hcb σ gs.length (Reduces.mono hext hred))
    cases rs with
    | type => exact ⟨hrs, hcv⟩
    | kind =>
        obtain ⟨_, hty⟩ := hst
        exact (not_conv_kind_of_noKind hcr halg hnk (hasType_noKind hkind hty) hcv).elim
  whnfKindSort := fun {Γctx t s gs Δ et} hc hw _ _ heT hnuT heq => by
    have hlf := toLFTerm?_of_elab_noULam heT hnuT
    obtain ⟨eo, heo, _, hred⟩ := whnf_reduces_sound hS hll hnu hc hw hlf
    obtain ⟨rs, hrs, rfl⟩ := toSrt?_of_elab_srt (elab_of_toLFTerm? heo)
    have hred' := Reduces.instantiate_term hcb σ gs.length (Reduces.mono hext hred)
    rw [heq] at hred'
    have := (srt_normal halg.headed .kind).reflTransGen_eq hred'
    cases this; exact hrs
  whnfKindNotPi := fun {Γctx t A bB gs Δ et} hc hw _ _ heT hnuT heq => by
    have hlf := toLFTerm?_of_elab_noULam heT hnuT
    obtain ⟨eo, heo, _, hred⟩ := whnf_reduces_sound hS hll hnu hc hw hlf
    obtain ⟨_, _, _, _, _, _, rfl⟩ := (elab_of_toLFTerm? heo).inv_pi
    have hred' := Reduces.instantiate_term hcb σ gs.length (Reduces.mono hext hred)
    rw [heq] at hred'
    cases (srt_normal halg.headed .kind).reflTransGen_eq hred'
  notEconvKind hc hg hec _ _ hea heb _ _ heq htb := by
    cases hg with | intro h1 _ =>
    exact noE_notEconvKind hS hll hcrE hkind hext hcr halg hnk hc h1 hec hea heb heq htb
  whnfPi := fun {Γctx t A bB gs Δ et} hc hw hwf _ heT hnuT _ hst => by
    obtain ⟨st, hty⟩ := hst
    have hlf := toLFTerm?_of_elab_noULam heT hnuT
    obtain ⟨eo, heo, _, hred⟩ := whnf_reduces_sound hS hll hnu hc hw hlf
    obtain ⟨_, eA, eB, hbeq, hA, hB, rfl⟩ := (elab_of_toLFTerm? heo).inv_pi
    cases hbeq
    have hredθ : ReducesSub θ P (instantiate σ gs.length et)
        (.pi (instantiate σ gs.length eA) (instantiate σ (gs.length + 1) eB)) := by
      have h1 := Reduces.instantiate_term env.closedBodies σ gs.length hred
      simpa [instantiate] using reduces_to_reducesSub hext hP h1
    exact ⟨eA, eB, st, hA, hB, elab_det_toLFTerm? hA, elab_det_toLFTerm? hB,
      Reduces.conv (by simpa [instantiate] using Reduces.instantiate_term hcb σ gs.length (Reduces.mono hext hred)),
      hsr.reduces hwf hty hredθ⟩
  econvTy hc hg hec hwf _ hea heb hnua hnub hta htb := by
    cases hg with | intro h1 _ =>
    exact econv_tt_sound_empty hS hll hnu hext hP hfun hcr halg.headed hcb hct hsr hc h1 hec
      hwf (toLFTerm?_of_elab_noULam hea hnua) (toLFTerm?_of_elab_noULam heb hnub)
      hta htb (Or.inr ⟨_, _, rfl, rfl⟩)
  chkLamProd hc hg hec hwf _ hea heb _ _ hta htb hpmem _ _ := by
    cases hg with | intro h1 _ =>
    exact noE_chkLamProd hS hll hcrE hp hext hP hcr halg.headed hcb hct hform hsr hc h1 hec hwf
      hea heb hta htb hpmem

/-- Every reduct of `t` in `θ` is lambda-free (`termNoLam = true`).
    Local to `t`: completely unaffected by unrelated lambda definitions elsewhere in `θ`! -/
def NoLamReducts (θ : Theory) (t : LF.Term) : Prop :=
  ∀ w, Reduces θ t w → termNoLam w = true

theorem noLamReducts_of_reduces {θ : Theory} {t u : LF.Term}
    (ht : NoLamReducts θ t) (hr : Reduces θ t u) : NoLamReducts θ u :=
  fun w hw => ht w (Relation.ReflTransGen.trans hr hw)

private theorem plug_comp_eq (c₁ c₂ : Context) (t : LF.Term) :
    (c₁.comp c₂).plug t = c₁.plug (c₂.plug t) := by
  induction c₁ with
  | hole => rfl
  | appFunction c x ih => simp [Context.comp, Context.plug, ih]
  | appArgument x c ih => simp [Context.comp, Context.plug, ih]
  | piDomain c x ih => simp [Context.comp, Context.plug, ih]
  | piBody x c ih => simp [Context.comp, Context.plug, ih]
  | lamDomain c x ih => simp [Context.comp, Context.plug, ih]
  | lamBody x c ih => simp [Context.comp, Context.plug, ih]

private theorem reduces_inContext {θ : Theory} (ctx : Context) {a b : LF.Term}
    (h : Reduces θ a b) : Reduces θ (ctx.plug a) (ctx.plug b) := by
  induction h with
  | refl => exact .refl
  | tail _ st ih =>
      cases st with
      | inContext c' r =>
          exact ih.tail (by rw [← plug_comp_eq, ← plug_comp_eq]; exact Step.inContext (ctx.comp c') r)

theorem noLamReducts_app_inv {θ : Theory} {f u : LF.Term}
    (h : NoLamReducts θ (.app f u)) : NoLamReducts θ f ∧ NoLamReducts θ u :=
  ⟨fun wf hf => by
      have := h (.app wf u) (reduces_inContext (.appFunction .hole u) hf)
      exact (Bool.and_eq_true _ _).mp this |>.1,
   fun wu hu => by
      have := h (.app f wu) (reduces_inContext (.appArgument f .hole) hu)
      exact (Bool.and_eq_true _ _).mp this |>.2⟩

theorem noLamReducts_pi_inv {θ : Theory} {A B : LF.Term}
    (h : NoLamReducts θ (.pi A B)) : NoLamReducts θ A ∧ NoLamReducts θ B :=
  ⟨fun wA hA => by
      have := h (.pi wA B) (reduces_inContext (.piDomain .hole B) hA)
      exact (Bool.and_eq_true _ _).mp this |>.1,
   fun wB hB => by
      have := h (.pi A wB) (reduces_inContext (.piBody A .hole) hB)
      exact (Bool.and_eq_true _ _).mp this |>.2⟩

theorem noLamReducts_not_lam {θ : Theory} {A b : LF.Term}
    (h : NoLamReducts θ (.lam A b)) : False := by
  have := h (.lam A b) .refl; simp [termNoLam] at this

theorem conv_of_conv_b_noLamReducts {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) (hcrE : Confluent (Step env.toTheory)) (hll : env.allLeftLinear)
    {Γctx a b gs ea eb} (hΓ : CtxOnlyFamHeads Γctx)
    (hd : SDerivable (DeduktiTheory store) Γctx (.app "conv-b" [a, b, .app "tt" []]))
    (ha : toLFTerm? 0 gs a = some ea) (hb : toLFTerm? 0 gs b = some eb)
    (hnl : NoLamReducts env.toTheory ea) :
    Conv env.toTheory ea eb := by
  have hec := conv_b_erased_sound hS hΓ hd (elab_of_toLFTerm? ha) (elab_of_toLFTerm? hb)
  have hllE : ∀ r, env.toTheory.rule r → (patternVars r.lhs).Nodup := fun r hr => by
    obtain ⟨rr, hrr, rfl⟩ := List.mem_map.mp hr; exact of_decide_eq_true (hll rr hrr)
  have hcrEs := confluent_estep_of_confluent hcrE env.leftAlgebraic hllE
  obtain ⟨ew, h1, h2⟩ := joinable_of_confluent hcrEs hec
  obtain ⟨wa, hra, hea⟩ := ereduces_lift_of_leftLinear env.leftAlgebraic hllE h1
  obtain ⟨wb, hrb, heb⟩ := ereduces_lift_of_leftLinear env.leftAlgebraic hllE h2
  have heq := eq_of_erase_eq_noLam (hnl wa hra) (hea.trans heb.symm)
  exact .trans _ _ _ (Reduces.conv hra) (.symm _ _ (heq ▸ Reduces.conv hrb))

/-- **Open first-order `econv` soundness** (**ZERO `BetaNormalizing`**, **ZERO full `SR` on `θ`**!).
    Works locally on any `ea, eb` whose reducts in `env.toTheory` are lambda-free (`NoLamReducts`),
    even when unrelated lambda definitions exist in the same document, and lifts to **arbitrary
    higher-order instantiations `σ`** (discharging `keep`, `via`, GADT/vector rules!). -/
theorem econv_open_noLam_sound {env : DeduktiEnv} {store : TTerm → Prop} {θ : Theory}
    (hS : StoreOk env store) (hll : env.allLeftLinear) (hnu : env.allTransparentNoULam)
    (hcrE : Confluent (Step env.toTheory))
    (hext : env.toTheory.Extends θ) (hcbθ : θ.ClosedBodies)
    {Γctx a b} (hΓ : CtxOnlyFamHeads Γctx)
    (hd : SDerivable (DeduktiTheory store) Γctx (.app "econv" [a, b]))
    {gs σ ea eb} (ha : toLFTerm? 0 gs a = some ea) (hb : toLFTerm? 0 gs b = some eb)
    (hnla : NoLamReducts env.toTheory ea) (hnlb : NoLamReducts env.toTheory eb)
    (heqs : ∀ l r, ("E", .app "eq-hyp" [.app "unit" [], .app "eqn" [l, r]]) ∈ Γctx →
      ∃ el er, toLFTerm? 0 [] l = some el ∧ toLFTerm? 0 [] r = some er ∧
        Conv θ (inst σ el) (inst σ er)) :
    Conv θ (instantiate σ gs.length ea) (instantiate σ gs.length eb) := by
  have honly : (dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++ dkRulesPart5 ++ dkRulesPart6a ++
      dkRulesPart6b.take 61).all (fun r => r.kind != .infer ||
        match r.concls with | [.app h _] => h != "econv" && h != "@apply" | _ => false) = true := by
    decide +kernel
  let M : List (String × TTerm) → TTerm → Prop := fun Γ' j =>
    match j with
    | .app "econv" [x, y] =>
        ∀ gs ex ey, toLFTerm? 0 gs x = some ex → toLFTerm? 0 gs y = some ey →
          NoLamReducts env.toTheory ex → NoLamReducts env.toTheory ey →
          (∀ l r, ("E", .app "eq-hyp" [.app "unit" [], .app "eqn" [l, r]]) ∈ Γ' →
            ∃ el er, toLFTerm? 0 [] l = some el ∧ toLFTerm? 0 [] r = some er ∧
              Conv θ (inst σ el) (inst σ er)) →
          Conv θ (instantiate σ gs.length ex) (instantiate σ gs.length ey)
    | _ => True
  have hall : M Γctx (.app "econv" [a, b]) := by
    refine dk_strong_ind M
      (fun _ _ _ hc hm => by
        rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial)
      (fun _ _ _ hsa => by
        obtain ⟨q, _, _, rfl, hmem⟩ := hS.only_tables hsa
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
      (fun Γ' r inst hc hrm hi hprems => ?_) hΓ hd
    cases inst with
    | mk prems concl =>
      by_cases hmem : r ∈ dkRulesPart6b.drop 61
      · obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
        simp only [dkRulesPart6b, List.drop_succ_cons, List.drop_zero, List.mem_cons,
          List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl
        all_goals
          cases hconcls; dsimp only [PaperRule.nlocals, List.length] at hsol hpi hceq; rw [hceq]
          simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
          dsimp only [M]
        -- ec/conv
        · obtain ⟨ps1, rfl, _⟩ := inv_prem_reset1 hpi
          have hdc := (hprems _ List.mem_cons_self).1
          simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hdc
          intro gs ex ey hx hy hnx _ _
          exact Conv.instantiate_term hcbθ σ gs.length
            (Conv.mono hext (conv_of_conv_b_noLamReducts hS hcrE hll (ctxOnlyFamHeads_reset hc) hdc hx hy hnx))
        -- ec/hyp
        · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
          obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_reset1 hpi1
          obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
          obtain ⟨ps4, rfl, hpi4⟩ := inv_prem_reset1 hpi3
          obtain ⟨ps5, rfl, _⟩ := inv_prem_reset1 hpi4
          have hmemE := struct_sound hS hc
            (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
          have hdca := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1
          have hdcb := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).1
          simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
            StructCore] at hmemE hdca hdcb
          intro gs ex ey hx hy hnx hny heqs'
          obtain ⟨el0, er0, hel0, her0, hlr⟩ := heqs' _ _ hmemE
          have hca := Conv.instantiate_term hcbθ σ gs.length
            (Conv.mono hext (conv_of_conv_b_noLamReducts hS hcrE hll (ctxOnlyFamHeads_reset hc) hdca hx (toLFTerm?_weaken_nil hel0 gs) hnx))
          have hcb := Conv.instantiate_term hcbθ σ gs.length
            (Conv.mono hext (conv_of_conv_b_noLamReducts hS hcrE hll (ctxOnlyFamHeads_reset hc) hdcb hy (toLFTerm?_weaken_nil her0 gs) hny))
          have hl1 : instantiate σ gs.length (lift gs.length 0 el0) = lift gs.length 0 (inst σ el0) := by
            simpa [inst] using instantiate_lift_ge σ el0 gs.length 0
          have hr1 : instantiate σ gs.length (lift gs.length 0 er0) = lift gs.length 0 (inst σ er0) := by
            simpa [inst] using instantiate_lift_ge σ er0 gs.length 0
          rw [hl1] at hca; rw [hr1] at hcb
          exact .trans _ _ _ hca (.trans _ _ _ (hlr.lift hcbθ gs.length 0) (.symm _ _ hcb))
        -- ec/app
        · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
          obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_reset1 hpi1
          obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_reset1 hpi2
          obtain ⟨ps4, rfl, hpi4⟩ := inv_prem_reset1 hpi3
          obtain ⟨ps5, rfl, hpi5⟩ := inv_prem_atom hpi4
          obtain ⟨ps6, rfl, _⟩ := inv_prem_atom hpi5
          have hwa := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
          have hwb := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1
          have ief := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).2
          have ieu := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))).2
          simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, M] at hwa hwb ief ieu
          intro gs ex ey hx hy hnx hny heqs'
          obtain ⟨ew1, hew1, _, hra⟩ := whnf_reduces_sound hS hll hnu (ctxOnlyFamHeads_reset hc) hwa hx
          obtain ⟨ew2, hew2, _, hrb⟩ := whnf_reduces_sound hS hll hnu (ctxOnlyFamHeads_reset hc) hwb hy
          obtain ⟨ef1, eu1, hf1, hu1, rfl⟩ := (elab_of_toLFTerm? hew1).inv_app
          obtain ⟨ef2, eu2, hf2, hu2, rfl⟩ := (elab_of_toLFTerm? hew2).inv_app
          have ⟨hnf1, hnu1⟩ := noLamReducts_app_inv (noLamReducts_of_reduces hnx hra)
          have ⟨hnf2, hnu2⟩ := noLamReducts_app_inv (noLamReducts_of_reduces hny hrb)
          have hn1 := toLFTerm?_noULam hew1; simp only [noULam, Bool.and_eq_true] at hn1
          have hn2 := toLFTerm?_noULam hew2; simp only [noULam, Bool.and_eq_true] at hn2
          have hca := Reduces.conv (Reduces.instantiate_term hcbθ σ gs.length (Reduces.mono hext hra))
          have hcb := Reduces.conv (Reduces.instantiate_term hcbθ σ gs.length (Reduces.mono hext hrb))
          exact .trans _ _ _ hca
            (.trans _ _ _ (Conv.app (ief gs ef1 ef2 (toLFTerm?_of_elab_noULam hf1 hn1.1)
                (toLFTerm?_of_elab_noULam hf2 hn2.1) hnf1 hnf2 heqs')
              (ieu gs eu1 eu2 (toLFTerm?_of_elab_noULam hu1 hn1.2)
                (toLFTerm?_of_elab_noULam hu2 hn2.2) hnu1 hnu2 heqs')) (.symm _ _ hcb))
        -- ec/pi
        · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
          obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_reset1 hpi1
          obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_reset1 hpi2
          obtain ⟨ps4, rfl, hpi4⟩ := inv_prem_reset1 hpi3
          obtain ⟨ps5, rfl, hpi5⟩ := inv_prem_atom hpi4
          have hwa := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
          have hwb := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1
          have iea := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).2
          obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi5 (fun q hq =>
            hprems q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))))))
          simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, M] at hwa hwb iea
          intro gs ex ey hx hy hnx hny heqs'
          obtain ⟨ew1, hew1, _, hra⟩ := whnf_reduces_sound hS hll hnu (ctxOnlyFamHeads_reset hc) hwa hx
          obtain ⟨ew2, hew2, _, hrb⟩ := whnf_reduces_sound hS hll hnu (ctxOnlyFamHeads_reset hc) hwb hy
          obtain ⟨b1, eA1, eB1, hbe1, hA1, hB1, rfl⟩ := (elab_of_toLFTerm? hew1).inv_pi
          obtain ⟨b2, eA2, eB2, hbe2, hA2, hB2, rfl⟩ := (elab_of_toLFTerm? hew2).inv_pi
          have ⟨hnA1, hnB1⟩ := noLamReducts_pi_inv (noLamReducts_of_reduces hnx hra)
          have ⟨hnA2, hnB2⟩ := noLamReducts_pi_inv (noLamReducts_of_reduces hny hrb)
          have hn1 := toLFTerm?_noULam hew1; rw [hbe1] at hn1; simp only [noULam, Bool.and_eq_true] at hn1
          have hn2 := toLFTerm?_noULam hew2; rw [hbe2] at hn2; simp only [noULam, Bool.and_eq_true] at hn2
          have ht1 := hoSW_lam_eta_inv hbe1 (fun args h => elab_ne_apply (h ▸ hB1))
          have ht2 := hoSW_lam_eta_inv hbe2 (fun args h => elab_ne_apply (h ▸ hB2))
          let k := freshAbove bound (gs ++ L)
          have hbk : bound ≤ k := le_freshAbove _ _
          have hkgs : k ∉ gs := fun hm => not_mem_freshAbove _ _ (List.mem_append_left _ hm)
          have hkL : k ∉ L := fun hm => not_mem_freshAbove _ _ (List.mem_append_right _ hm)
          have hkb1 : k ∉ namesOf b1 := solWf_namesOf_lam hsol (by decide) ht1 hbk
          have hkb2 : k ∉ namesOf b2 := solWf_namesOf_lam hsol (by decide) ht2 hbk
          have ieb := (hL k hbk hkL).2
          simp only [List.map, hoSW_beta1_updLoc (x := 6) ht1 (by decide),
            hoSW_beta1_updLoc (x := 6) ht2 (by decide), M] at ieb
          have hcb_b := ieb (k :: gs) eB1 eB2
            ((toLFTerm?_open_zero_iff hkgs hkb1).mpr (toLFTerm?_of_elab_noULam hB1 hn1.2))
            ((toLFTerm?_open_zero_iff hkgs hkb2).mpr (toLFTerm?_of_elab_noULam hB2 hn2.2))
            hnB1 hnB2 heqs'
          have hca := Reduces.conv (Reduces.instantiate_term hcbθ σ gs.length (Reduces.mono hext hra))
          have hcb := Reduces.conv (Reduces.instantiate_term hcbθ σ gs.length (Reduces.mono hext hrb))
          exact .trans _ _ _ hca
            (.trans _ _ _ (Conv.pi (iea gs eA1 eA2 (toLFTerm?_of_elab_noULam hA1 hn1.1)
                (toLFTerm?_of_elab_noULam hA2 hn2.1) hnA1 hnA2 heqs')
              (by simpa [List.length_cons] using hcb_b)) (.symm _ _ hcb))
        -- ec/lam (impossible since `NoLamReducts env.toTheory ex` rules out reducing to `Lam`!)
        · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
          obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_reset1 hpi1
          obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_reset1 hpi2
          obtain ⟨ps4, rfl, _⟩ := inv_prem_reset1 hpi3
          have hwa := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
          simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hwa
          intro gs ex _ hx _ hnx _ _
          obtain ⟨ew1, hew1, _, hra⟩ := whnf_reduces_sound hS hll hnu (ctxOnlyFamHeads_reset hc) hwa hx
          obtain ⟨_, _, _, _, _, _, rfl⟩ := (elab_of_toLFTerm? hew1).inv_lam
          exact (noLamReducts_not_lam (noLamReducts_of_reduces hnx hra)).elim
      · have hprefix : r ∈ dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++ dkRulesPart5 ++
            dkRulesPart6a ++ dkRulesPart6b.take 61 := by
          simp only [dkRules, List.mem_append] at hrm ⊢
          rcases hrm with ((((h2 | h3) | h4) | h5) | h6a) | h6b
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
          · exact Or.inl (Or.inl (Or.inr h5))
          · exact Or.inl (Or.inr h6a)
          · rcases List.mem_append.mp ((List.take_append_drop 61 dkRulesPart6b).symm ▸ h6b) with h | h
            · exact Or.inr h
            · exact (hmem h).elim
        have hall' := List.all_eq_true.mp honly r hprefix
        obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
        simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall'
        cases c with
        | app ch _ =>
            simp only [Bool.and_eq_true, bne_iff_ne] at hall'
            rw [hceq, hoSW_app_of_ne hall'.2]; dsimp only [M]; split
            · rename_i heq; exact (hall'.1 (TCalcSpec.Term.app.inj heq).1).elim
            · trivial
        | _ => simp at hall'
  exact hall gs ea eb ha hb hnla hnlb heqs

/-- When every transparent definition body and rule RHS in `θ` is lambda-free, every lambda-free
    term satisfies `NoLamReducts θ t` automatically (zero extra obligations!). -/
theorem termNoLam_lift : ∀ (t : LF.Term) (d k : Nat),
    termNoLam t = true → termNoLam (lift d k t) = true
  | .var _, _, _, _ => by unfold lift; split <;> rfl
  | .srt _, _, _, _ => rfl
  | .con _, _, _, _ => rfl
  | .app f u, d, k, h => by
      simp only [termNoLam, Bool.and_eq_true] at h
      simp [lift, termNoLam, termNoLam_lift f d k h.1, termNoLam_lift u d k h.2]
  | .pi f u, d, k, h => by
      simp only [termNoLam, Bool.and_eq_true] at h
      simp [lift, termNoLam, termNoLam_lift f d k h.1, termNoLam_lift u d (k + 1) h.2]
  | .lam _ _, _, _, h => by simp [termNoLam] at h

theorem termNoLam_instantiate_on {allowed : List Nat} {σ : Nat → LF.Term}
    (hσ : ∀ k ∈ allowed, termNoLam (σ k) = true) :
    ∀ (t : LF.Term) (d : Nat), termNoLam t = true → usesOnly allowed d t = true →
      termNoLam (instantiate σ d t) = true
  | .var i, d, _, hu => by
      by_cases hi : i < d
      · simp [instantiate, hi, termNoLam]
      · simp only [usesOnly, hi, decide_false, Bool.false_or, decide_eq_true_eq] at hu
        simp [instantiate, hi, termNoLam_lift _ d 0 (hσ _ hu)]
  | .srt _, _, _, _ => rfl
  | .con _, _, _, _ => rfl
  | .app f u, d, h, hu => by
      simp only [termNoLam, usesOnly, Bool.and_eq_true] at h hu
      simp [instantiate, termNoLam, termNoLam_instantiate_on hσ f d h.1 hu.1,
        termNoLam_instantiate_on hσ u d h.2 hu.2]
  | .pi f u, d, h, hu => by
      simp only [termNoLam, usesOnly, Bool.and_eq_true] at h hu
      simp [instantiate, termNoLam, termNoLam_instantiate_on hσ f d h.1 hu.1,
        termNoLam_instantiate_on hσ u (d + 1) h.2 hu.2]
  | .lam _ _, _, h, _ => by simp [termNoLam] at h

theorem termNoLam_of_inst_algebraic {σ : Nat → LF.Term} :
    ∀ {p : LF.Term} {isApp : Bool}, algebraic isApp p = true →
      termNoLam (inst σ p) = true → ∀ k ∈ patternVars p, termNoLam (σ k) = true
  | .var i, _, _, h, k, hm => by
      simp only [patternVars, List.mem_singleton] at hm; subst hm
      simpa [inst_var] using h
  | .srt _, _, _, _, _, hm => by simp [patternVars] at hm
  | .con _, _, _, _, _, hm => by simp [patternVars] at hm
  | .app f u, _, ha, h, k, hm => by
      simp only [algebraic, Bool.and_eq_true] at ha
      rw [inst_app] at h; simp only [termNoLam, Bool.and_eq_true] at h
      simp only [patternVars, List.mem_append] at hm
      rcases hm with h1 | h2
      · exact termNoLam_of_inst_algebraic ha.1 h.1 k h1
      · exact termNoLam_of_inst_algebraic ha.2 h.2 k h2
  | .pi _ _, _, ha, _, _, _ => by simp [algebraic] at ha
  | .lam _ _, _, ha, _, _, _ => by simp [algebraic] at ha

theorem noLamReducts_of_theory_noLam {θ : Theory} (halg : θ.LeftAlgebraic)
    (hbod : ∀ c b, θ.body c = some b → termNoLam b = true)
    (hrul : ∀ r, θ.rule r → termNoLam r.rhs = true ∧ usesOnly (patternVars r.lhs) 0 r.rhs = true) :
    ∀ {t}, termNoLam t = true → NoLamReducts θ t := by
  have hroot : ∀ {a b}, termNoLam a = true → RootStep θ a b → termNoLam b = true := by
    intro a b ha r
    cases r with
    | beta _ _ _ => simp [termNoLam] at ha
    | delta hd => exact hbod _ _ hd
    | @rule rr σ hrm =>
        have hrr := hrul rr hrm
        exact termNoLam_instantiate_on (termNoLam_of_inst_algebraic (halg rr hrm) ha)
          rr.rhs 0 hrr.1 hrr.2
  have hplug : ∀ (ctx : Context) {a b},
      (termNoLam a = true → termNoLam b = true) →
      termNoLam (ctx.plug a) = true → termNoLam (ctx.plug b) = true := by
    intro ctx; induction ctx with
    | hole => intro _ _ f h; exact f h
    | appFunction c x ih =>
        intro _ _ f h; simp only [Context.plug, termNoLam, Bool.and_eq_true] at h ⊢
        exact ⟨ih f h.1, h.2⟩
    | appArgument x c ih =>
        intro _ _ f h; simp only [Context.plug, termNoLam, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, ih f h.2⟩
    | piDomain c x ih =>
        intro _ _ f h; simp only [Context.plug, termNoLam, Bool.and_eq_true] at h ⊢
        exact ⟨ih f h.1, h.2⟩
    | piBody x c ih =>
        intro _ _ f h; simp only [Context.plug, termNoLam, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, ih f h.2⟩
    | lamDomain _ _ _ | lamBody _ _ _ =>
        intro _ _ _ h; simp [Context.plug, termNoLam] at h
  intro t ht w hw
  induction hw with
  | refl => exact ht
  | tail _ st ih =>
      cases st with
      | inContext ctx r => exact hplug ctx (fun h => hroot h r) ih

/-- Syntactic lambda-free predicate on kernel `TTerm`s (rules out both `Lam` and `ULam`). -/
def ttNoLam : TTerm → Bool
  | .app "App" [f, u] => ttNoLam f && ttNoLam u
  | .app "Pi" [a, .lam b] => ttNoLam a && ttNoLam b
  | .app "Lam" _ => false
  | .app "ULam" _ => false
  | _ => true

theorem noULam_of_ttNoLam : ∀ {t : TTerm}, ttNoLam t = true → noULam t = true := by
  intro t
  match t with
  | .app "App" [f, u] =>
      intro h; simp only [ttNoLam, Bool.and_eq_true] at h
      simp [noULam, noULam_of_ttNoLam h.1, noULam_of_ttNoLam h.2]
  | .app "Pi" [a, .lam b] =>
      intro h; simp only [ttNoLam, Bool.and_eq_true] at h
      simp [noULam, noULam_of_ttNoLam h.1, noULam_of_ttNoLam h.2]
  | .app "Lam" _ => intro h; simp [ttNoLam] at h
  | .app "ULam" _ => intro h; simp [ttNoLam] at h
  | .app hd args =>
      intro h; unfold noULam
      split
      · rename_i f u heq; cases heq; simp only [ttNoLam, Bool.and_eq_true] at h
        simp [noULam_of_ttNoLam h.1, noULam_of_ttNoLam h.2]
      · rename_i a b heq; cases heq; simp only [ttNoLam, Bool.and_eq_true] at h
        simp [noULam_of_ttNoLam h.1, noULam_of_ttNoLam h.2]
      · rename_i a b heq; cases heq; simp [ttNoLam] at h
      · rename_i xs heq; cases heq; simp [ttNoLam] at h
      · rfl
  | .code _ | .str _ | .name _ | .var _ | .loc _ | .fresh _ | .bvar _ | .lam _ =>
      intro _; rfl

theorem termNoLam_iff_ttNoLam_of_elab {d gs t e} (he : Elab d gs t e) :
    noULam t = true → (termNoLam e = true ↔ ttNoLam t = true) := by
  induction he with
  | srtType | srtKind | const _ _ | pvar _ | bvar _ =>
      intro _; simp [termNoLam, ttNoLam]
  | fv _ => intro _; rfl
  | app _ _ ihf ihu =>
      intro hnu; simp only [noULam, Bool.and_eq_true] at hnu
      simp [termNoLam, ttNoLam, ihf hnu.1, ihu hnu.2]
  | pi _ _ iha ihb =>
      intro hnu; simp only [noULam, Bool.and_eq_true] at hnu
      simp [termNoLam, ttNoLam, iha hnu.1, ihb hnu.2]
  | lam _ _ _ _ => intro _; simp [termNoLam, ttNoLam]
  | ulam _ _ => intro hnu; simp [noULam] at hnu

theorem ttNoLam_open0_fwd {gs b eb k} (hb : Elab 1 gs b eb) (h : ttNoLam b = true) :
    ttNoLam (hoSubst (hoBetaMap 0 [freshAtom k]) b) = true := by
  have go : ∀ {d' gs' t e}, Elab d' gs' t e → ∀ d, d' = d + 1 →
      ttNoLam t = true → ttNoLam (hoSubst (openAt d k) t) = true := by
    intro d' gs' t e hel
    induction hel with
    | bvar _ =>
        intro d _ _; simp only [hoSubst, openAt]
        split; rfl; split <;> rfl
    | srtType | srtKind | const _ _ | pvar _ | fv _ => intros; rfl
    | app _ _ ihf ihu =>
        intro d hd h'; simp only [ttNoLam, Bool.and_eq_true] at h'
        simp [hoSubst, hoSubstList, ttNoLam, ihf d hd h'.1, ihu d hd h'.2]
    | pi _ _ iha ihb =>
        intro d hd h'; simp only [ttNoLam, Bool.and_eq_true] at h'
        simp [hoSubst, hoSubstList, hoUpS_openAt, ttNoLam, iha d hd h'.1, ihb (d + 1) (by omega) h'.2]
    | lam _ _ _ _ => intro _ _ h'; simp [ttNoLam] at h'
    | ulam _ _ => intro _ _ h'; simp [ttNoLam] at h'
  rw [← openAt_zero_eq_hoBetaMap]; exact go hb 0 rfl h

theorem ttNoLam_open0_bwd {gs b eb k} (hb : Elab 1 gs b eb)
    (h : ttNoLam (hoSubst (hoBetaMap 0 [freshAtom k]) b) = true) : ttNoLam b = true := by
  have go : ∀ {d' gs' t e}, Elab d' gs' t e → ∀ d, d' = d + 1 →
      ttNoLam (hoSubst (openAt d k) t) = true → ttNoLam t = true := by
    intro d' gs' t e hel
    induction hel with
    | bvar _ | srtType | srtKind | const _ _ | pvar _ | fv _ => intros; rfl
    | app _ _ ihf ihu =>
        intro d hd h'; simp only [hoSubst, hoSubstList, ttNoLam, Bool.and_eq_true] at h' ⊢
        exact ⟨ihf d hd h'.1, ihu d hd h'.2⟩
    | pi _ _ iha ihb =>
        intro d hd h'; simp only [hoSubst, hoSubstList, hoUpS_openAt, ttNoLam, Bool.and_eq_true] at h' ⊢
        exact ⟨iha d hd h'.1, ihb (d + 1) (by omega) h'.2⟩
    | lam _ _ _ _ => intro _ _ h'; simp [hoSubst, hoSubstList, ttNoLam] at h'
    | ulam _ _ => intro _ _ h'; simp [hoSubst, hoSubstList, ttNoLam] at h'
  rw [← openAt_zero_eq_hoBetaMap] at h; exact go hb 0 rfl h

theorem ttNoLam_subst0 {gs b eb u eu} (hb : Elab 1 gs b eb) (hu : Elab 0 gs u eu)
    (h1 : ttNoLam b = true) (h2 : ttNoLam u = true) :
    ttNoLam (hoSubst (hoBetaMap 0 [u]) b) = true := by
  have hulc : locallyClosed 0 u = true := elab_locallyClosed hu
  have go : ∀ {d' gs' t e}, Elab d' gs' t e → ∀ d, d' = d + 1 →
      ttNoLam t = true → ttNoLam (hoSubst (substAt d u) t) = true := by
    intro d' gs' t e hel
    induction hel with
    | @bvar _ _ i _ =>
        intro d _ _; simp only [hoSubst, substAt]
        by_cases ha : i < d
        · simp [ha, ttNoLam]
        · by_cases hb' : i = d
          · subst hb'; simp [hoRen_of_locallyClosed _ (fun _ hi => by omega) hulc, h2]
          · simp [ha, hb', ttNoLam]
    | srtType | srtKind | const _ _ | pvar _ | fv _ => intros; rfl
    | app _ _ ihf ihu =>
        intro d hd h'; simp only [ttNoLam, Bool.and_eq_true] at h'
        simp [hoSubst, hoSubstList, ttNoLam, ihf d hd h'.1, ihu d hd h'.2]
    | pi _ _ iha ihb =>
        intro d hd h'; simp only [ttNoLam, Bool.and_eq_true] at h'
        simp [hoSubst, hoSubstList, hoUpS_substAt, ttNoLam, iha d hd h'.1, ihb (d + 1) (by omega) h'.2]
    | lam _ _ _ _ => intro _ _ h'; simp [ttNoLam] at h'
    | ulam _ _ => intro _ _ h'; simp [ttNoLam] at h'
  rw [← substAt_zero_eq_hoBetaMap]; exact go hb 0 rfl h1

/-- **Callback 2: Open first-order residual `E` equations** — **ZERO `BetaNormalizing`**,
    works under stage-indexed `SubjectReductionSub p θ P` (discharges `keep`, `via`, and
    first-order/dependent-family rules with residual `E` equations!). -/
def typingCallbacks_openNoLam {env : DeduktiEnv} {store : TTerm → Prop}
    {p : Profile} {θ : Theory} {P : RewriteRule → Prop}
    (hS : StoreOk env store) (hll : env.allLeftLinear) (hnu : env.allTransparentNoULam)
    (hcrE : Confluent (Step env.toTheory))
    (hsub : env.toProfile ⊑ p) (hp : p = LFProfile.standardLF ∨ p = cocProfile)
    (hkind : p.sortAxiom .kind = none)
    (hext : env.toTheory.Extends θ) (hP : ∀ r, env.toTheory.rule r → P r)
    (hcr : Confluent (Step θ)) (halg : θ.LeftAlgebraic)
    (hcb : θ.ClosedBodies) (_hct : θ.ClosedTypes)
    (hnk : TheoryNoKind θ) (hsr : SubjectReductionSub p θ P)
    (henvNoLam : ∀ e ∈ env.syms, termNoLam e.tyLF = true ∧
      ∀ b, e.defLF = some b → termNoLam b = true)
    (hrulNoLam : ∀ r ∈ env.allRules, termNoLam r.erhs = true)
    (σ : Nat → LF.Term) (Γbase : Ctx) :
    TypingCallbacks env store p θ σ Γbase where
  subProf := hsub
  ext := hext
  guard Γctx :=
    (∀ l r, ("E", .app "eq-hyp" [.app "unit" [], .app "eqn" [l, r]]) ∈ Γctx →
      ∃ el er, toLFTerm? 0 [] l = some el ∧ toLFTerm? 0 [] r = some er ∧
        Conv θ (inst σ el) (inst σ er)) ∧
    (∀ x T, ("G", .app "var-ty" [x, T]) ∈ Γctx → ttNoLam T = true)
  tyOk t := ttNoLam t = true
  tyOk_srt := fun {s rs} h => by
    unfold toSrt? at h
    split at h
    · cases h; rfl
    · cases h; rfl
    · cases h
  tyOk_symTy := fun {e} he =>
    (termNoLam_iff_ttNoLam_of_elab e.tyElab (hnu.1 e he).1).mp (henvNoLam e he).1
  tyOk_pi ha hb := by simp [ttNoLam, ha, hb]
  tyOk_open hb h := ttNoLam_open0_fwd hb h
  tyOk_close hb h := ttNoLam_open0_bwd hb h
  tyOk_subst hb hu h1 h2 := ttNoLam_subst0 hb hu h1 h2
  tyOk_whnf := fun {Γctx t out gs et} hc hw he ht => by
    have hlf := toLFTerm?_of_elab_noULam he (noULam_of_ttNoLam ht)
    obtain ⟨eo, heo, _, hred⟩ := whnf_reduces_sound hS hll hnu hc hw hlf
    have hnlE : NoLamReducts env.toTheory et := noLamReducts_of_theory_noLam env.leftAlgebraic
      (fun c b hb => by
        obtain ⟨e', he', _, hbe⟩ := env.mem_of_lookupBody hb
        exact (henvNoLam e' he').2 b hbe)
      (fun r hr => by
        obtain ⟨rr, hrr, rfl⟩ := List.mem_map.mp hr
        exact ⟨hrulNoLam rr hrr, rr.rhsVarsBound⟩)
      ((termNoLam_iff_ttNoLam_of_elab he (noULam_of_ttNoLam ht)).mpr ht)
    exact (termNoLam_iff_ttNoLam_of_elab (elab_of_toLFTerm? heo) (toLFTerm?_noULam heo)).mp (hnlE eo hred)
  tyOk_pi_inv h := by simp only [ttNoLam, Bool.and_eq_true] at h; exact h
  tyOk_lam_inv h := by simp [ttNoLam] at h
  tyOk_ulam_inv h := by simp [ttNoLam] at h
  tyOk_app_inv h := by simp only [ttNoLam, Bool.and_eq_true] at h; exact h
  guard_tyOk hg hm := (And.right hg) _ _ hm
  guard_cons_G hg hT := ⟨fun l r hm => by
    rcases List.mem_cons.mp hm with heq | hm'
    · exact absurd (Prod.mk.inj heq).1 (by decide)
    · exact (And.left hg) l r hm',
    fun x T' hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · exact (List.cons.inj (List.cons.inj (TCalcSpec.Term.app.inj (Prod.mk.inj heq).2).2).2).1 ▸ hT
      · exact (And.right hg) x T' hm'⟩
  profStdOrCoc := hp
  whnfSort := fun {Γctx t s gs Δ et} hc hw _ _ heT hnlT _ hst => by
    have hlf := toLFTerm?_of_elab_noULam heT (noULam_of_ttNoLam hnlT)
    obtain ⟨eo, heo, _, hred⟩ := whnf_reduces_sound hS hll hnu hc hw hlf
    obtain ⟨rs, hrs, rfl⟩ := toSrt?_of_elab_srt (elab_of_toLFTerm? heo)
    have hcv : Conv θ (instantiate σ gs.length et) (.srt rs) :=
      Reduces.conv (Reduces.instantiate_term hcb σ gs.length (Reduces.mono hext hred))
    cases rs with
    | type => exact ⟨hrs, hcv⟩
    | kind =>
        obtain ⟨_, hty⟩ := hst
        exact (not_conv_kind_of_noKind hcr halg hnk (hasType_noKind hkind hty) hcv).elim
  whnfKindSort := fun {Γctx t s gs Δ et} hc hw _ _ heT hnlT heq => by
    have hlf := toLFTerm?_of_elab_noULam heT (noULam_of_ttNoLam hnlT)
    obtain ⟨eo, heo, _, hred⟩ := whnf_reduces_sound hS hll hnu hc hw hlf
    obtain ⟨rs, hrs, rfl⟩ := toSrt?_of_elab_srt (elab_of_toLFTerm? heo)
    have hred' := Reduces.instantiate_term hcb σ gs.length (Reduces.mono hext hred)
    rw [heq] at hred'
    cases (srt_normal halg.headed .kind).reflTransGen_eq hred'; exact hrs
  whnfKindNotPi := fun {Γctx t A bB gs Δ et} hc hw _ _ heT hnlT heq => by
    have hlf := toLFTerm?_of_elab_noULam heT (noULam_of_ttNoLam hnlT)
    obtain ⟨eo, heo, _, hred⟩ := whnf_reduces_sound hS hll hnu hc hw hlf
    obtain ⟨_, _, _, _, _, _, rfl⟩ := (elab_of_toLFTerm? heo).inv_pi
    have hred' := Reduces.instantiate_term hcb σ gs.length (Reduces.mono hext hred)
    rw [heq] at hred'
    cases (srt_normal halg.headed .kind).reflTransGen_eq hred'
  notEconvKind := fun {Γctx a b gs Δ ea eb sb} hc hg hec _ _ hea heb hnla hnlb heq htb => by
    have hth : ∀ {t}, termNoLam t = true → NoLamReducts env.toTheory t :=
      noLamReducts_of_theory_noLam env.leftAlgebraic
      (fun c b' hb => by
        obtain ⟨e', he', _, hbe⟩ := env.mem_of_lookupBody hb
        exact (henvNoLam e' he').2 b' hbe)
      (fun r hr => by
        obtain ⟨rr, hrr, rfl⟩ := List.mem_map.mp hr
        exact ⟨hrulNoLam rr hrr, rr.rhsVarsBound⟩)
    have hcv := econv_open_noLam_sound hS hll hnu hcrE hext hcb hc hec
      (toLFTerm?_of_elab_noULam hea (noULam_of_ttNoLam hnla))
      (toLFTerm?_of_elab_noULam heb (noULam_of_ttNoLam hnlb))
      (hth ((termNoLam_iff_ttNoLam_of_elab hea (noULam_of_ttNoLam hnla)).mpr hnla))
      (hth ((termNoLam_iff_ttNoLam_of_elab heb (noULam_of_ttNoLam hnlb)).mpr hnlb))
      (And.left hg)
    rw [heq] at hcv
    exact not_conv_kind_of_noKind hcr halg hnk (hasType_noKind hkind htb) (.symm _ _ hcv)
  whnfPi := fun {Γctx t A bB gs Δ et} hc hw hwf _ heT hnlT _ hst => by
    obtain ⟨st, hty⟩ := hst
    have hlf := toLFTerm?_of_elab_noULam heT (noULam_of_ttNoLam hnlT)
    obtain ⟨eo, heo, _, hred⟩ := whnf_reduces_sound hS hll hnu hc hw hlf
    obtain ⟨_, eA, eB, hbeq, hA, hB, rfl⟩ := (elab_of_toLFTerm? heo).inv_pi
    cases hbeq
    have hredθ : ReducesSub θ P (instantiate σ gs.length et)
        (.pi (instantiate σ gs.length eA) (instantiate σ (gs.length + 1) eB)) := by
      have h1 := Reduces.instantiate_term env.closedBodies σ gs.length hred
      simpa [instantiate] using reduces_to_reducesSub hext hP h1
    exact ⟨eA, eB, st, hA, hB, elab_det_toLFTerm? hA, elab_det_toLFTerm? hB,
      Reduces.conv (by simpa [instantiate] using Reduces.instantiate_term hcb σ gs.length (Reduces.mono hext hred)),
      hsr.reduces hwf hty hredθ⟩
  econvTy := fun {Γctx a b gs Δ ea eb sa sb} hc hg hec _ _ hea heb hnla hnlb _ _ =>
    let hth : ∀ {t}, termNoLam t = true → NoLamReducts env.toTheory t :=
      noLamReducts_of_theory_noLam env.leftAlgebraic
      (fun c b' hb => by
        obtain ⟨e', he', _, hbe⟩ := env.mem_of_lookupBody hb
        exact (henvNoLam e' he').2 b' hbe)
      (fun r hr => by
        obtain ⟨rr, hrr, rfl⟩ := List.mem_map.mp hr
        exact ⟨hrulNoLam rr hrr, rr.rhsVarsBound⟩)
    econv_open_noLam_sound hS hll hnu hcrE hext hcb hc hec
      (toLFTerm?_of_elab_noULam hea (noULam_of_ttNoLam hnla))
      (toLFTerm?_of_elab_noULam heb (noULam_of_ttNoLam hnlb))
      (hth ((termNoLam_iff_ttNoLam_of_elab hea (noULam_of_ttNoLam hnla)).mpr hnla))
      (hth ((termNoLam_iff_ttNoLam_of_elab heb (noULam_of_ttNoLam hnlb)).mpr hnlb))
      (And.left hg)
  chkLamProd := fun _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, hl⟩ => by simp [ttNoLam] at hl

/-- **Callback 3: General `BetaNormalizing` callback** — handles arbitrary higher-order
    lambda `E` equations (`hasFunEqHyp = true`)! -/
def typingCallbacks_betaWN {env : DeduktiEnv} {store : TTerm → Prop}
    {p : Profile} {θ : Theory}
    (hS : StoreOk env store) (hll : env.allLeftLinear) (hnu : env.allTransparentNoULam)
    (hsub : env.toProfile ⊑ p) (hp : p = LFProfile.standardLF ∨ p = cocProfile)
    (hfun : Functional p) (hkind : p.sortAxiom .kind = none)
    (hext : env.toTheory.Extends θ)
    (hcr : Confluent (Step θ)) (halg : θ.LeftAlgebraic)
    (hllθ : ∀ r, θ.rule r → (patternVars r.lhs).Nodup)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes)
    (hnk : TheoryNoKind θ)
    (hsr : SubjectReductionSub p θ (fun _ => True)) (hbn : BetaNormalizing p θ)
    (σ : Nat → LF.Term) (Γbase : Ctx) :
    TypingCallbacks env store p θ σ Γbase where
  subProf := hsub
  ext := hext
  guard Γctx :=
    (∀ l r, ("E", .app "eq-hyp" [.app "unit" [], .app "eqn" [l, r]]) ∈ Γctx →
      ∃ el er, Elab 0 [] l el ∧ Elab 0 [] r er ∧ Conv θ (inst σ el) (inst σ er)) ∧
    CtxNoULam Γctx
  tyOk t := noULam t = true
  tyOk_srt h := toSrt?_noULam h
  tyOk_symTy he := (hnu.1 _ he).1
  tyOk_pi ha hb := by simp [noULam, ha, hb]
  tyOk_open hb h := noULam_open0_fwd hb h
  tyOk_close hb h := noULam_open0_bwd hb h
  tyOk_subst hb hu h1 h2 := noULam_subst0 hb hu h1 h2
  tyOk_whnf hc hd he h := by
    obtain ⟨_, _, _, _, hnuw⟩ := whnf_elab_sound hS hc hd he
    exact hnuw hnu h
  tyOk_pi_inv h := by simp only [noULam, Bool.and_eq_true] at h; exact h
  tyOk_lam_inv h := by simp only [noULam, Bool.and_eq_true] at h; exact h
  tyOk_ulam_inv h := by simp [noULam] at h
  tyOk_app_inv h := by simp only [noULam, Bool.and_eq_true] at h; exact h
  guard_tyOk hg hm := hg.2 _ _ hm
  guard_cons_G hg hT := ⟨fun l r hm => by
    rcases List.mem_cons.mp hm with heq | hm'
    · exact absurd (Prod.mk.inj heq).1 (by decide)
    · exact hg.1 l r hm',
    fun x T' hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · exact (List.cons.inj (List.cons.inj (TCalcSpec.Term.app.inj (Prod.mk.inj heq).2).2).2).1 ▸ hT
      · exact hg.2 x T' hm'⟩
  profStdOrCoc := hp
  whnfSort := fun {Γctx t s gs Δ et} hc hw _ _ heT hnuT _ hst => by
    have hlf := toLFTerm?_of_elab_noULam heT hnuT
    obtain ⟨eo, heo, _, hred⟩ := whnf_reduces_sound hS hll hnu hc hw hlf
    obtain ⟨rs, hrs, rfl⟩ := toSrt?_of_elab_srt (elab_of_toLFTerm? heo)
    have hcv : Conv θ (instantiate σ gs.length et) (.srt rs) :=
      Reduces.conv (Reduces.instantiate_term hcb σ gs.length (Reduces.mono hext hred))
    cases rs with
    | type => exact ⟨hrs, hcv⟩
    | kind =>
        obtain ⟨_, hty⟩ := hst
        exact (not_conv_kind_of_noKind hcr halg hnk (hasType_noKind hkind hty) hcv).elim
  whnfKindSort := fun {Γctx t s gs Δ et} hc hw _ _ heT hnuT heq => by
    have hlf := toLFTerm?_of_elab_noULam heT hnuT
    obtain ⟨eo, heo, _, hred⟩ := whnf_reduces_sound hS hll hnu hc hw hlf
    obtain ⟨rs, hrs, rfl⟩ := toSrt?_of_elab_srt (elab_of_toLFTerm? heo)
    have hred' := Reduces.instantiate_term hcb σ gs.length (Reduces.mono hext hred)
    rw [heq] at hred'
    cases (srt_normal halg.headed .kind).reflTransGen_eq hred'; exact hrs
  whnfKindNotPi := fun {Γctx t A bB gs Δ et} hc hw _ _ heT hnuT heq => by
    have hlf := toLFTerm?_of_elab_noULam heT hnuT
    obtain ⟨eo, heo, _, hred⟩ := whnf_reduces_sound hS hll hnu hc hw hlf
    obtain ⟨_, _, _, _, _, _, rfl⟩ := (elab_of_toLFTerm? heo).inv_pi
    have hred' := Reduces.instantiate_term hcb σ gs.length (Reduces.mono hext hred)
    rw [heq] at hred'
    cases (srt_normal halg.headed .kind).reflTransGen_eq hred'
  notEconvKind hc hg hec _ _ hea heb _ _ heq htb := by
    have hecE := econv_erased_sound_ext hS hext hcb hc hec (σ := fun k => erase (σ k)) hea heb
      (fun l r hm => by
        obtain ⟨el, er, hel, her, hcv⟩ := hg.1 l r hm
        exact ⟨el, er, hel, her, by simpa [inst, erase_instantiate] using conv_to_erasedConv hcv⟩)
    rw [← erase_instantiate, ← erase_instantiate, heq] at hecE
    exact not_erasedConv_kind_of_noKind hcr halg hllθ hnk (hasType_noKind hkind htb) hecE
  whnfPi := fun {Γctx t A bB gs Δ et} hc hw hwf _ heT hnuT _ hst => by
    obtain ⟨st, hty⟩ := hst
    have hlf := toLFTerm?_of_elab_noULam heT hnuT
    obtain ⟨eo, heo, _, hred⟩ := whnf_reduces_sound hS hll hnu hc hw hlf
    obtain ⟨_, eA, eB, hbeq, hA, hB, rfl⟩ := (elab_of_toLFTerm? heo).inv_pi
    cases hbeq
    have hredθ : ReducesSub θ (fun _ => True) (instantiate σ gs.length et)
        (.pi (instantiate σ gs.length eA) (instantiate σ (gs.length + 1) eB)) := by
      have h1 := Reduces.instantiate_term env.closedBodies σ gs.length hred
      simpa [instantiate] using reduces_to_reducesSub hext (fun _ _ => trivial) h1
    exact ⟨eA, eB, st, hA, hB, elab_det_toLFTerm? hA, elab_det_toLFTerm? hB,
      Reduces.conv (by simpa [instantiate] using Reduces.instantiate_term hcb σ gs.length (Reduces.mono hext hred)),
      hsr.reduces hwf hty hredθ⟩
  econvTy hc hg hec hwf _ hea heb _ _ hta htb :=
    econv_tt_sound_betaWN hS hext hfun hcr halg.headed hcb hct halg hllθ hsr hbn hc hec
      hwf hea heb hta htb (Or.inr ⟨_, _, rfl, rfl⟩) hg.1
  chkLamProd _ _ _ hwf _ _ _ _ _ hta htb hpmem hcv _ := by
    have := hasType_sort_disjoint hfun hcr halg.headed hcb hsr hwf hta htb hcv
    subst this; exact ⟨_, hpmem⟩

/-- Clean top-level `infer-ty` soundness (zero `BetaNormalizing`, zero `SortDisjoint`). -/
theorem infer_ty_sound_noE {env : DeduktiEnv} {store : TTerm → Prop}
    {p : Profile} {θ : Theory} {P : RewriteRule → Prop}
    (hS : StoreOk env store) (hll : env.allLeftLinear) (hnu : env.allTransparentNoULam)
    (hcrE : Confluent (Step env.toTheory))
    (hsub : env.toProfile ⊑ p) (hp : p = LFProfile.standardLF ∨ p = cocProfile)
    (hfun : Functional p) (hkind : p.sortAxiom .kind = none)
    (hsortTop : ∀ top, p.sortAxiom top = none → top = .kind)
    (hext : env.toTheory.Extends θ) (hP : ∀ r, env.toTheory.rule r → P r)
    (hcr : Confluent (Step θ)) (halg : θ.LeftAlgebraic)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hform : θ.FormedSignature p)
    (hnk : TheoryNoKind θ) (hsr : SubjectReductionSub p θ P)
    {m t T} (hnut : noULam t = true)
    (hd : SDerivable (DeduktiTheory store) [("M", .app "cur-mod" [.app "unit" [], m])]
      (.app "infer-ty" [t, T])) :
    ∃ et eT, toLFTerm? 0 [] t = some et ∧ toLFTerm? 0 [] T = some eT ∧
      noPVar t = true ∧ noPVar T = true ∧ HasType p θ [] et eT := by
  have hΓ : CtxOnlyFamHeads [("M", .app "cur-mod" [.app "unit" [], m])] :=
    ctxOnlyFamHeads_cons_M ctxOnlyFamHeads_nil
  let hcbObj := typingCallbacks_noE hS hll hnu hcrE hsub hp hfun hkind hext hP hcr halg hcb hct
    hform hnk hsr LF.Term.var []
  have hsem := typing_sound_inst hS hcr halg.headed hcb hct hform hkind hsortTop hcbObj hΓ hd
  have hguard : hcbObj.guard [("M", .app "cur-mod" [.app "unit" [], m])] := by
    refine ⟨fun f hm => ?_, fun x T' hm => ?_⟩
    · rcases List.mem_cons.mp hm with h | h
      · exact absurd (TCalcSpec.Term.app.inj (Prod.mk.inj h).2).1 (by decide)
      · cases h
    · rcases List.mem_cons.mp hm with h | h
      · exact absurd (Prod.mk.inj h).1 (by decide)
      · cases h
  have hcty : CtxTyped p θ [] [] [] LF.Term.var [("M", .app "cur-mod" [.app "unit" [], m])] := by
    refine ⟨rfl, fun _ _ hm => ?_, fun _ _ hm => ?_⟩
    · rcases List.mem_cons.mp hm with h | h
      · exact absurd (Prod.mk.inj h).1 (by decide)
      · cases h
    · rcases List.mem_cons.mp hm with h | h
      · exact absurd (Prod.mk.inj h).1 (by decide)
      · cases h
  obtain ⟨et, eT, het, heT, hnuT, _, _, hty⟩ := hsem hguard hnut [] [] .nil hcty
  have hel := typing_elab_sound hS hΓ hd [] (ctxTyped_to_ctxElabOk hcty)
  have hnpG : CtxNoPVar [("M", .app "cur-mod" [.app "unit" [], m])] := by
    refine ⟨fun _ _ hm => ?_, fun _ _ hm => ?_⟩
    · rcases List.mem_cons.mp hm with h | h
      · exact absurd (Prod.mk.inj h).1 (by decide)
      · cases h
    · rcases List.mem_cons.mp hm with h | h
      · exact absurd (Prod.mk.inj h).1 (by decide)
      · cases h
  obtain ⟨hnpt, hnpT⟩ := hel.2.2.1 hnpG
  rw [instantiate_var_id, instantiate_var_id] at hty
  exact ⟨et, eT, toLFTerm?_of_elab_noULam het hnut, toLFTerm?_of_elab_noULam heT hnuT,
    hnpt, hnpT, hty⟩

/-- Clean top-level `infer-sort` soundness (zero `BetaNormalizing`, zero `SortDisjoint`). -/
theorem infer_sort_sound_noE {env : DeduktiEnv} {store : TTerm → Prop}
    {p : Profile} {θ : Theory} {P : RewriteRule → Prop}
    (hS : StoreOk env store) (hll : env.allLeftLinear) (hnu : env.allTransparentNoULam)
    (hcrE : Confluent (Step env.toTheory))
    (hsub : env.toProfile ⊑ p) (hp : p = LFProfile.standardLF ∨ p = cocProfile)
    (hfun : Functional p) (hkind : p.sortAxiom .kind = none)
    (hsortTop : ∀ top, p.sortAxiom top = none → top = .kind)
    (hext : env.toTheory.Extends θ) (hP : ∀ r, env.toTheory.rule r → P r)
    (hcr : Confluent (Step θ)) (halg : θ.LeftAlgebraic)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hform : θ.FormedSignature p)
    (hnk : TheoryNoKind θ) (hsr : SubjectReductionSub p θ P)
    {m A s} (hnuA : noULam A = true)
    (hd : SDerivable (DeduktiTheory store) [("M", .app "cur-mod" [.app "unit" [], m])]
      (.app "infer-sort" [A, s])) :
    ∃ eA rs, toLFTerm? 0 [] A = some eA ∧ toSrt? s = some rs ∧
      noPVar A = true ∧ HasType p θ [] eA (.srt rs) := by
  have hΓ : CtxOnlyFamHeads [("M", .app "cur-mod" [.app "unit" [], m])] :=
    ctxOnlyFamHeads_cons_M ctxOnlyFamHeads_nil
  let hcbObj := typingCallbacks_noE hS hll hnu hcrE hsub hp hfun hkind hext hP hcr halg hcb hct
    hform hnk hsr LF.Term.var []
  have hsem := typing_sound_inst hS hcr halg.headed hcb hct hform hkind hsortTop hcbObj hΓ hd
  have hguard : hcbObj.guard [("M", .app "cur-mod" [.app "unit" [], m])] := by
    refine ⟨fun f hm => ?_, fun x T' hm => ?_⟩
    · rcases List.mem_cons.mp hm with h | h
      · exact absurd (TCalcSpec.Term.app.inj (Prod.mk.inj h).2).1 (by decide)
      · cases h
    · rcases List.mem_cons.mp hm with h | h
      · exact absurd (Prod.mk.inj h).1 (by decide)
      · cases h
  have hcty : CtxTyped p θ [] [] [] LF.Term.var [("M", .app "cur-mod" [.app "unit" [], m])] := by
    refine ⟨rfl, fun _ _ hm => ?_, fun _ _ hm => ?_⟩
    · rcases List.mem_cons.mp hm with h | h
      · exact absurd (Prod.mk.inj h).1 (by decide)
      · cases h
    · rcases List.mem_cons.mp hm with h | h
      · exact absurd (Prod.mk.inj h).1 (by decide)
      · cases h
  obtain ⟨eA, rs, heA, hrs, _, hty⟩ := hsem hguard hnuA [] [] .nil hcty
  have hel := typing_elab_sound hS hΓ hd [] (ctxTyped_to_ctxElabOk hcty)
  have hnpG : CtxNoPVar [("M", .app "cur-mod" [.app "unit" [], m])] := by
    refine ⟨fun _ _ hm => ?_, fun _ _ hm => ?_⟩
    · rcases List.mem_cons.mp hm with h | h
      · exact absurd (Prod.mk.inj h).1 (by decide)
      · cases h
    · rcases List.mem_cons.mp hm with h | h
      · exact absurd (Prod.mk.inj h).1 (by decide)
      · cases h
  rw [instantiate_var_id] at hty
  exact ⟨eA, rs, toLFTerm?_of_elab_noULam heA hnuA, hrs, hel.2.2 hnpG, hty⟩

/-- Clean top-level `check-ty` soundness (zero `BetaNormalizing`, zero `SortDisjoint`). -/
theorem check_ty_sound_noE {env : DeduktiEnv} {store : TTerm → Prop}
    {p : Profile} {θ : Theory} {P : RewriteRule → Prop}
    (hS : StoreOk env store) (hll : env.allLeftLinear) (hnu : env.allTransparentNoULam)
    (hcrE : Confluent (Step env.toTheory))
    (hsub : env.toProfile ⊑ p) (hp : p = LFProfile.standardLF ∨ p = cocProfile)
    (hfun : Functional p) (hkind : p.sortAxiom .kind = none)
    (hsortTop : ∀ top, p.sortAxiom top = none → top = .kind)
    (hext : env.toTheory.Extends θ) (hP : ∀ r, env.toTheory.rule r → P r)
    (hcr : Confluent (Step θ)) (halg : θ.LeftAlgebraic)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hform : θ.FormedSignature p)
    (hnk : TheoryNoKind θ) (hsr : SubjectReductionSub p θ P)
    {m t T eT sT} (hnut : noULam t = true) (hT : toLFTerm? 0 [] T = some eT)
    (hnpT : noPVar T = true) (htT : HasType p θ [] eT (.srt sT))
    (hd : SDerivable (DeduktiTheory store) [("M", .app "cur-mod" [.app "unit" [], m])]
      (.app "check-ty" [t, T])) :
    ∃ et, toLFTerm? 0 [] t = some et ∧ noPVar t = true ∧ HasType p θ [] et eT := by
  have hΓ : CtxOnlyFamHeads [("M", .app "cur-mod" [.app "unit" [], m])] :=
    ctxOnlyFamHeads_cons_M ctxOnlyFamHeads_nil
  let hcbObj := typingCallbacks_noE hS hll hnu hcrE hsub hp hfun hkind hext hP hcr halg hcb hct
    hform hnk hsr LF.Term.var []
  have hsem := typing_sound_inst hS hcr halg.headed hcb hct hform hkind hsortTop hcbObj hΓ hd
  have hguard : hcbObj.guard [("M", .app "cur-mod" [.app "unit" [], m])] := by
    refine ⟨fun f hm => ?_, fun x T' hm => ?_⟩
    · rcases List.mem_cons.mp hm with h | h
      · exact absurd (TCalcSpec.Term.app.inj (Prod.mk.inj h).2).1 (by decide)
      · cases h
    · rcases List.mem_cons.mp hm with h | h
      · exact absurd (Prod.mk.inj h).1 (by decide)
      · cases h
  have hcty : CtxTyped p θ [] [] [] LF.Term.var [("M", .app "cur-mod" [.app "unit" [], m])] := by
    refine ⟨rfl, fun _ _ hm => ?_, fun _ _ hm => ?_⟩
    · rcases List.mem_cons.mp hm with h | h
      · exact absurd (Prod.mk.inj h).1 (by decide)
      · cases h
    · rcases List.mem_cons.mp hm with h | h
      · exact absurd (Prod.mk.inj h).1 (by decide)
      · cases h
  obtain ⟨et, het, _, hty⟩ := hsem hguard hnut (toLFTerm?_noULam hT) [] [] eT sT .nil hcty
    (elab_of_toLFTerm? hT) (elab_det_toLFTerm? (elab_of_toLFTerm? hT)) (by rwa [instantiate_var_id])
  have hel := typing_elab_sound hS hΓ hd [] eT (ctxTyped_to_ctxElabOk hcty) (elab_of_toLFTerm? hT)
  have hnpG : CtxNoPVar [("M", .app "cur-mod" [.app "unit" [], m])] := by
    refine ⟨fun _ _ hm => ?_, fun _ _ hm => ?_⟩
    · rcases List.mem_cons.mp hm with h | h
      · exact absurd (Prod.mk.inj h).1 (by decide)
      · cases h
    · rcases List.mem_cons.mp hm with h | h
      · exact absurd (Prod.mk.inj h).1 (by decide)
      · cases h
  rw [instantiate_var_id, instantiate_var_id] at hty
  exact ⟨et, toLFTerm?_of_elab_noULam het hnut, hel.2.2 hnpG hnpT, hty⟩

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelTyping
