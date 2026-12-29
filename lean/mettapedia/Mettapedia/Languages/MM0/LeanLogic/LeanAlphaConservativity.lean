module

meta import Lean
import all Lean.Level
public import Mettapedia.Languages.MM0.LeanLogic.LeanAlphaAxiomSoundness
public import Mettapedia.Languages.MM0.LeanLogic.LeanToMM0TMap
public import Mettapedia.Languages.MM0.LeanLogic.ScopeRebase
public import Mettapedia.Languages.MM0.LeanLogic.BinderConversion
public import Lean4Lean.Theory.Typing.EnvLemmas
public import Lean4Lean.Theory.Typing.Strong
public import Mettapedia.Languages.MM0.LeanLogic.ArenaReplay
public import Mettapedia.Languages.MM0.LeanLogic.BoundedReconstruct
public meta import Mettapedia.Languages.MM0.LeanLogic.SpecTables
-- `import all` enables kernel reduction of `specVerifyBytes?` on the in-memory mutated spec in Control N3.
import all Init.Data.ByteArray.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Basic
import all Init.Data.String.Legacy
import all Init.Data.UInt.Basic
import all Mettapedia.Languages.MM0.SpecParserSoundness.Composition
import all Mettapedia.Languages.MM0.SpecParserSoundness.Statements

/-!
# Conservativity and End-to-End Trust Theorems for Lean via Byte-Certified MM0

Closes the reflection direction from byte-certified `core.mm0 + alpha.mm0`
(`SpecTables.leanAlphaTheory`) back to authored `LeanLogic` (`LeanLogicSource`) and
`Lean4Lean.VEnv.IsDefEq`, completing the bidirectional conservativity equivalence.

## Structure

* **Layer A (`g_leanAlpha_eq_sound`)**: any `G_LeanAlpha hypsJ` derivation of an `AllExpr`
  reading of `judgmentApart U l r A` under licensed world hypotheses yields both
  `env.IsDefEq U [] l r A` and `LeanLogicSource.derives env U LeanLogicSource.source ⟨0, [], eqJ l r A⟩`.
* **Layer B (`mm0_derivesAlpha_judgmentApart_sound`, `mm0_derives_judgmentApart_sound`,
  `mm0_checks_judgmentApart_sound`, `mm0_literal_judgmentApart_sound`,
  `mm0_modulo_judgmentApart_sound`)**: reflection from `DerivesAlpha`, `Kernel.Derives` with
  allowed dummies, executable `ProofWitness.check = true`, `GSLTQuotient.Literal`, and
  `GSLTQuotient.Modulo`.
* **Layer C (`lean_mm0_conservativity_iff`)**: 5-way equivalence between
  `GSLTQuotient.Literal`, `GSLTQuotient.Modulo`, `G_LeanAlpha.Holds`,
  `(envCited env hs).IsDefEq`, and `LeanLogicSource.derives (envCited env hs)`.
* **Layer D (`shipped_proofWitness_trust_theorem`, `shipped_mmb_replay_trust_theorem`,
  `shipped_mmb_replay_history_wf`)**:
  direct composition with the shipped `SpecTables.leanAlphaTheory_verified`,
  `ArenaReconstruct.checkWorldFacts`, `ProofWitness.check`, and
  `ArenaReplay.replay_at_with_formation` (via `ProofEncoding.readExport?` and
  `ProofEncoding.readExport_derives_with_sorts`), concluding both theorem-type-in-`Prop`
  formation (`T : Prop`), value typing (`v : T`), and full `VEnv.WF'` of the admitted
  opaque-theorem history directly from a verified `.mmb` export.
* **Positive & Negative Controls (P1–P3, N1–N6)**:
  - P1–P3: `013_thmProof` (`pImpliesP`, `pImpliesP__prop`, `thmProof`), universe `byCases`/`fork`/`leaf`,
    higher-order `beta`, and `lean_mm0_conservativity_iff` instantiation.
  - N1–N2: forged `has` and forged `equation` refused unconditionally via `empty_isDefEq_noConst`.
  - N3: in-memory byte-certified unsound `.mm0` mutation (`badConst`) literally derives an
    invalid equality while unconditionally violating `VEnv.empty.IsDefEq` soundness.
  - N4: unprovable Lean equalities and `equiv 0 base (succ base)` refused across all MM0 witnesses,
    dummies, and alpha conversions; `Prop ≡ Type` conservativity equivalence.
  - N5: `ctrl2` boundary showing `semClaim` holds on both `ctrl2SubstX1` and `ctrl2SubstX0`
    while literal MM0 accepts `ctrl2SubstX1` and refuses `ctrl2SubstX0`.
  - N6: `sortAsTheorem` (`theorem t : Type := Prop`) formation control — producer declines with
    `Decline.formationNotEstablished "2" (some [])`, and `Literal`/`Modulo`/`ProofWitness.check`
    on `statementFormation sortAsTheorem` add no universe collapse over `VEnv.empty.IsDefEq`.

## Explicit Trust Boundaries

1. **Machine-level stock `mm0-c` boundary**: the Lean theorems below prove soundness of the
   formalized MM0 kernel (`Kernel.Derives`, `ProofWitness.check`) and the formalized MMB proof
   machine (`ProofEncoding.readExport?`). They do not verify stock `mm0-c`'s C implementation.
2. **Model boundary**: replaying a declaration's paired formation and value statements
   (`publicTheoremDecls`) certifies both theorem-type-in-`Prop` formation and value typing
   (yielding `VEnv.WF'`), without establishing set-theoretic model existence.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity

open Lean4Lean Kernel
open Mettapedia.OSLF.Binding (Ctx Var Term Args Ren)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Judgment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Correctness (Presentation)
open Mettapedia.Logic.TierZero.Adequacy
open Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical (leanRows eqJ)
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
  (ArenaExpr ZetaEntry ZetaCtx ZetaCtxClosed zetaEnv zeta LetObligation collectLetObligations
   ArenaRawExpr ArenaTheorem ArenaDef ArenaAxiom ArenaDecl
   lookupZeta lookupZeta_eq_find? zetaEnv_closedN zeta_ofVExpr collectLetObligations_ofVExpr)
open Mettapedia.Languages.MM0.SpecGrammarStage1
open Mettapedia.Languages.MM0.SpecGrammarStage2
open Mettapedia.Languages.MM0.SpecParserSoundness (specVerifyBytes? specVerifyBytes?_sound)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness
open Mettapedia.Languages.MM0.GSLTQuotient
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.AlphaSoundness
open Mettapedia.Languages.MM0.LeanLogic.ApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ScopeEncoding
open Mettapedia.Languages.MM0.LeanLogic.ScopeRebase
open Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge
open Mettapedia.Languages.MM0.LeanLogic.ArenaStatement
open Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct
open Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission
open Mettapedia.Languages.MM0.LeanLogic.GSLTEquivalence
open Mettapedia.Languages.MM0.LeanLogic.GSLTControls
open Mettapedia.Languages.MM0.LeanLogic.LeanAlphaSemantics
open Mettapedia.Languages.MM0.LeanLogic.LeanAlphaAxiomSoundness
open scoped Mettapedia.Languages.MM0.LeanLogic.SpecTables

/-! ## Local in-memory mutation elaborator for Control N3 (disk files untouched) -/

@[expose] public section

scoped syntax (name := mm0MutatedUnsoundBundleCmd) "#mm0_mutated_unsound_bundle " str str : command

end

public meta section

open _root_.Lean Elab Command

@[command_elab mm0MutatedUnsoundBundleCmd]
def elabMM0MutatedUnsoundBundle : CommandElab := fun stx => do
  let `(#mm0_mutated_unsound_bundle $coreRel:str $alphaRel:str) := stx | throwUnsupportedSyntax
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let coreText ← IO.FS.readFile (dir / coreRel.getString)
  let alphaText ← IO.FS.readFile (dir / alphaRel.getString)
  let joinedText ← match joinCoreAndAlphaText coreText alphaText with
    | .ok s => pure s
    | .error err => throwError err
  let mutatedText :=
    joinedText ++
    "\naxiom badConst (E: world) (G: scope): $ eq E zero G (constant anon nil) (constant anon nil) (univ base) $;\n"
  elabMM0SpecDefs `mutatedUnsound mutatedText

end

@[expose] public section

/-! ## Section 1: Helpers (`AllExpr`, `envCited`, `judgmentApart` decoding, and `AllCitedInFacts`) -/

theorem allExpr_exprCtx (k : Nat) : AllExpr (LeanToMM0TMap.exprCtx k) :=
  fun _ hs => (List.mem_replicate.mp hs).2

theorem envCited_closed {env : VEnv} (hclosed : LeanCore.EnvClosed env) (hs : List Preterm) :
    LeanCore.EnvClosed (LeanToMM0TMap.envCited env hs) where
  constants c ci hc := by
    simp only [LeanToMM0TMap.envCited] at hc
    cases he : env.constants c with
    | none => simp [he] at hc
    | some ci' =>
        simp only [he] at hc
        split at hc
        · cases hc; exact hclosed.constants c ci he
        · cases hc
  defeqs df hdf := hclosed.defeqs df hdf.1

theorem licensedApart_envCited {env : VEnv} {hs : List Preterm}
    (hlic : LicensedApart env hs) :
    LicensedApart (LeanToMM0TMap.envCited env hs) hs := by
  intro h hmem
  rcases hlic h hmem with ⟨c, ci, hc, rfl⟩ | ⟨df, hdf, rfl⟩
  · refine .inl ⟨c, ci, ?_, rfl⟩
    simp only [LeanToMM0TMap.envCited, hc, hmem, ↓reduceIte]
  · exact .inr ⟨df, ⟨hdf, hmem⟩, rfl⟩

/-- Every constant or equation invoked by a derivation in `envCited env hs` is necessarily in `hs`. -/
theorem allCited_of_envCited {env : VEnv} {U : Nat} {hs : List Preterm} :
    ∀ {p} (d : LeanHypothetical.Derives (LeanToMM0TMap.envCited env hs) U p),
      AllCitedInFacts hs d
  | _, .node (.inl _) _ => trivial
  | _, .node (.inr ⟨.inl _, _⟩) prems => fun s => allCited_of_envCited (prems s)
  | _, .node (.inr ⟨.inr (.const c _), ⟨(ci, _, _), hv⟩⟩) _ => by
      have hc := hv.1
      simp only [LeanToMM0TMap.envCited] at hc
      cases he : env.constants c with
      | none => simp [he] at hc
      | some ci' =>
          simp only [he] at hc
          split at hc
          · rename_i hmem; cases hc; exact hmem
          · cases hc
  | _, .node (.inr ⟨.inr (.defeq _), ⟨(df, _), hv⟩⟩) _ => hv.1.2
  | _, .node (.inr ⟨.inr .level, _⟩) _ => trivial

/-- Decoding `semClaimTerm env (freezeTerm tC)` for any `ReadsTerm` reading of `judgmentApart U l r A`. -/
theorem isDefEq_of_semClaimTerm_judgmentApart {env : VEnv}
    {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {rm_w : RegMap leanAlphaTheory B_world} {env_w : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {U : Nat} {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    {tC : GTerm Γ claimSort}
    (hread : ReadsTerm rm_w env_w (judgmentApart U l r A) claimSort tC)
    (hsem : semClaimTerm env (freezeTerm tC)) :
    env.IsDefEq U [] l r A := by
  have hread' : ReadsTerm rm_w env_w
      (.app (.app (.app (.app (.app (.app (.term 43) world) (num U)) (.term 15))
        (exprApart l)) (exprApart r)) (exprApart A)) claimSort tC := hread
  obtain ⟨tw, tn, tG, ta, tb, tA, _, hn, hG, ha, hb, hAt, hEq⟩ := reads_eq σ_world env hread'
  rw [instF_world_eq_freeze tC] at hEq
  have hsem' := hEq.mp hsem
  rw [reads_num_den σ_world hn, reads_empty σ_world hG] at hsem'
  obtain ⟨ea, eb, eA, hea, heb, heA, hdef⟩ := hsem' [] (fun _ => none) .empty
  have haEq : ea = l := hea.unique (readsTerm_exprApart_eval σ_world hl ha _)
  have hbEq : eb = r := heb.unique (readsTerm_exprApart_eval σ_world hr hb _)
  have hAEq : eA = A := heA.unique (readsTerm_exprApart_eval σ_world hA hAt _)
  subst haEq; subst hbEq; subst hAEq
  exact hdef

theorem judgmentApart_hasType (base U : Nat) {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base) :
    LHasType (pubCtx base) (judgmentApart U l r A) claimSortIdx :=
  hasType_applyArgs_of_fits td_eq
    (.cons (.regular (pubCtx_world_typed base))
      (.cons (.regular (hasType_num U))
        (.cons (.regular hasType_mkEmpty)
          (.cons (.regular (exprApart_instReady hl hbl).hasType)
            (.cons (.regular (exprApart_instReady hr hbr).hasType)
              (.cons (.regular (exprApart_instReady hA hbA).hasType) .nil))))))

/-! ### Scoped binder-apart reading and reflection (`judgmentApartInScope`) -/

theorem allExpr_append {Γ₁ Γ₂ : Ctx (mm0Sig leanAlphaTheory)}
    (h₁ : AllExpr Γ₁) (h₂ : AllExpr Γ₂) : AllExpr (Γ₁ ++ Γ₂) := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact h₁ s h
  · exact h₂ s h

theorem readsTerm_scopeApartAux_readsScope
    {F : Frame (mm0Sig leanAlphaTheory)} {rm : RegMap leanAlphaTheory F}
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame S_world).arity)
    {H : Nat} {Δ : Ctx (mm0Sig leanAlphaTheory)}
    {env_v : VarEnv (mm0Sig leanAlphaTheory) Δ} :
    ∀ {Γ : List VExpr} {next : Nat},
      H + Γ.length + 1 ≤ next →
      Mettapedia.Tools.Formats.Lean.ArenaNDJSON.CtxClosed Γ →
      (∀ j, 1 ≤ j → j ≤ H + Γ.length → ∃ w : Var Δ exprSort, env_v j = some ⟨exprSort, w⟩) →
      (∀ j₁ j₂ (w₁ w₂ : Var Δ exprSort),
        env_v j₁ = some ⟨exprSort, w₁⟩ → env_v j₂ = some ⟨exprSort, w₂⟩ →
        OSLF.Binding.sameVar (S := mm0Sig leanAlphaTheory) w₁ w₂ = true → j₁ = j₂) →
      ∀ {tG : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) F.arity) Δ scopeSort},
        ReadsTerm rm env_v (scopeApartAux H next Γ).1 scopeSort tG →
        ∃ ρ : GScope Δ,
          ReadsScope (instF σ' tG) Γ ρ ∧
          (∀ (i : Nat) (_ : i < Γ.length) (w : Var Δ exprSort),
            env_v (H + Γ.length - i) = some ⟨exprSort, w⟩ → ρ w = some i) ∧
          (∀ (j : Nat) (w : Var Δ exprSort),
            H + Γ.length < j → env_v j = some ⟨exprSort, w⟩ → ρ w = none)
  | [], _, _, _, _, _, _, hr => by
      have hempty := reads_empty σ' hr
      refine ⟨fun _ => none, ?_, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
      rw [hempty]
      exact .empty
  | A :: Γ, next, hnext, hΓ, henv, hinj, tG, hr => by
      have hΓ' : A.ClosedN Γ.length ∧ Mettapedia.Tools.Formats.Lean.ArenaNDJSON.CtxClosed Γ := hΓ
      simp only [List.length_cons] at hnext
      have hr' : ReadsTerm rm env_v
          (.app (.app (.app (.term 16) (scopeApartAux H next Γ).1) (.var (H + Γ.length + 1)))
            (apartTerm (scopeVarSubst H Γ.length) next A).1) scopeSort tG := hr
      obtain ⟨tG', tx, tA, hrG, hrx, hrA, hInst⟩ := reads_push σ' hr'
      obtain ⟨ρ', hSc', hDom', hOut'⟩ :=
        readsTerm_scopeApartAux_readsScope σ' (Γ := Γ) (next := next)
          (by omega) hΓ'.2 (fun j h1 h2 => henv j h1 (by simp; omega)) hinj hrG
      obtain ⟨wx, hwx⟩ := henv (H + Γ.length + 1) (by omega) (by simp)
      obtain ⟨_, htx⟩ := inst_reads_bvar hrx hwx σ'
      have hρ'wx : ρ' wx = none := hOut' (H + Γ.length + 1) wx (by omega) hwx
      have hEvalA : EvalExpr ρ' (instF σ' tA) A := by
        refine readsTerm_apartTerm_eval σ' hΓ'.1 (fun i hi => ?_) hrA
        obtain ⟨wi, hwi⟩ := henv (H + Γ.length - i) (by omega) (by simp; omega)
        exact ⟨H + Γ.length - i, wi, by omega, rfl, hwi, hDom' i hi wi hwi⟩
      refine ⟨pushVar wx ρ', ?_, ?_, ?_⟩
      · rw [hInst, show instF σ' tx = .var wx from htx]
        exact .push hSc' hρ'wx hEvalA
      · intro i hi w hw
        cases i with
        | zero =>
            simp only [List.length_cons, Nat.sub_zero, ← Nat.add_assoc] at hw
            have hEqW : w = wx := by
              rw [hwx] at hw
              cases hw; rfl
            subst hEqW
            simp [pushVar, (sameVar_fsig_eq w w).trans (OSLF.Binding.sameVar_self w)]
        | succ i =>
            have hi' : i < Γ.length := Nat.lt_of_succ_lt_succ hi
            have hsub : H + (A :: Γ).length - (i + 1) = H + Γ.length - i := by simp
            rw [hsub] at hw
            have hne : OSLF.Binding.sameVar (S := mm0Sig leanAlphaTheory) w wx = false := by
              cases hsv : OSLF.Binding.sameVar (S := mm0Sig leanAlphaTheory) w wx with
              | false => rfl
              | true =>
                  have heqIdx := hinj _ _ _ _ hw hwx hsv
                  omega
            unfold pushVar
            rw [sameVar_fsig_eq w wx, hne]
            simp [hDom' i hi' w hw]
      · intro j w hgt hw
        simp only [List.length_cons] at hgt
        have hne : OSLF.Binding.sameVar (S := mm0Sig leanAlphaTheory) w wx = false := by
          cases hsv : OSLF.Binding.sameVar (S := mm0Sig leanAlphaTheory) w wx with
          | false => rfl
          | true =>
              have heqIdx := hinj _ _ _ _ hw hwx hsv
              omega
        unfold pushVar
        rw [sameVar_fsig_eq w wx, hne]
        simp [hOut' j w (by omega) hw]

/-- Decoding `semClaimTerm env (freezeTerm tC)` for any `ReadsTerm` reading of
`judgmentApartInScope U H Γ l r A`. -/
theorem isDefEq_of_semClaimTerm_judgmentApartInScope {env : VEnv}
    {Δ : Ctx (mm0Sig leanAlphaTheory)}
    {rm_w : RegMap leanAlphaTheory B_world} {env_w : VarEnv (mm0Sig leanAlphaTheory) Δ}
    {U H : Nat} {Γ : List VExpr} {l r A : VExpr}
    (hΓ : Mettapedia.Tools.Formats.Lean.ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (henv : ∀ j, 1 ≤ j → j ≤ H + Γ.length → ∃ w : Var Δ exprSort, env_w j = some ⟨exprSort, w⟩)
    (hinj : ∀ j₁ j₂ (w₁ w₂ : Var Δ exprSort),
      env_w j₁ = some ⟨exprSort, w₁⟩ → env_w j₂ = some ⟨exprSort, w₂⟩ →
      OSLF.Binding.sameVar (S := mm0Sig leanAlphaTheory) w₁ w₂ = true → j₁ = j₂)
    {tC : GTerm Δ claimSort}
    (hread : ReadsTerm rm_w env_w (judgmentApartInScope U H Γ l r A) claimSort tC)
    (hsem : semClaimTerm env (freezeTerm tC)) :
    env.IsDefEq U Γ l r A := by
  have hread' : ReadsTerm rm_w env_w
      (.app (.app (.app (.app (.app (.app (.term 43) world) (num U)) (scopeApart H Γ))
        (exprApartInScope H Γ l)) (exprApartInScope H Γ r)) (exprApartInScope H Γ A)) claimSort tC :=
    hread
  obtain ⟨tw, tn, tG, ta, tb, tA, _, hn, hG, ha, hb, hAt, hEq⟩ := reads_eq σ_world env hread'
  rw [instF_world_eq_freeze tC] at hEq
  have hsem' := hEq.mp hsem
  rw [reads_num_den σ_world hn] at hsem'
  obtain ⟨ρ, hSc, hDom, _⟩ :=
    readsTerm_scopeApartAux_readsScope σ_world (H := H) (Γ := Γ) (next := H + Γ.length + 1)
      le_rfl hΓ henv hinj hG
  obtain ⟨ea, eb, eA, hea, heb, heA, hdef⟩ := hsem' Γ ρ hSc
  have hθ : ∀ i < Γ.length, ∃ (vi : Nat) (wi : Var Δ exprSort),
      vi < H + Γ.length + 1 ∧
      scopeVarSubst H Γ.length i = .var vi ∧
      env_w vi = some ⟨exprSort, wi⟩ ∧ ρ wi = some i := fun i hi => by
    obtain ⟨wi, hwi⟩ := henv (H + Γ.length - i) (by omega) (by omega)
    exact ⟨H + Γ.length - i, wi, by omega, rfl, hwi, hDom i hi wi hwi⟩
  unfold exprApartInScope at ha hb hAt
  have haEq : ea = l := hea.unique (readsTerm_apartTerm_eval σ_world hl hθ ha)
  have hbEq : eb = r := heb.unique (readsTerm_apartTerm_eval σ_world hr hθ hb)
  have hAEq : eA = A := heA.unique (readsTerm_apartTerm_eval σ_world hA hθ hAt)
  subst haEq; subst hbEq; subst hAEq
  exact hdef

theorem judgmentApartInScope_hasType {base U H : Nat} {Γ : List VExpr} {l r A : VExpr}
    (hΓ : Mettapedia.Tools.Formats.Lean.ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbound : scopeJudgmentBound H Γ l r A ≤ base) :
    LHasType (pubCtx base) (judgmentApartInScope U H Γ l r A) claimSortIdx :=
  hasType_applyArgs_of_fits td_eq
    (.cons (.regular (pubCtx_world_typed base))
      (.cons (.regular (hasType_num U))
        (.cons (.regular (ScopeRebase.scopeApart_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hΓ))
          (.cons (.regular (ScopeRebase.exprApartInScope_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hl))
            (.cons (.regular (ScopeRebase.exprApartInScope_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hr))
              (.cons (.regular (ScopeRebase.exprApartInScope_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hA)) .nil))))))

/-- **Layer B.1-scoped (`DerivesAlpha` Soundness for `judgmentApartInScope`)**:
any `DerivesAlpha` proof of `judgmentApartInScope U H Γ l r A` in `leanAlphaTheory` under
licensed `WorldHypReady (pubCtx H)` hypotheses reflects back to `env.IsDefEq U Γ l r A`
and authored `LeanLogicSource.derives env U ... (leanSeq Γ (eqJ l r A))`. -/
theorem mm0_derivesAlpha_judgmentApartInScope_sound {env : VEnv} {U H base : Nat}
    {hs : List Preterm} {Γ : List VExpr} {l r A : VExpr}
    (hclosed : LeanCore.EnvClosed env)
    (hlic : LicensedApart env hs)
    (hreadyH : ∀ f ∈ hs, WorldHypReady (pubCtx H) f)
    (hΓ : Mettapedia.Tools.Formats.Lean.ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbound : scopeJudgmentBound H Γ l r A ≤ base)
    (hder : DerivesAlpha leanAlphaTheory (pubCtx base) hs (judgmentApartInScope U H Γ l r A)) :
    env.IsDefEq U Γ l r A ∧
    LeanLogicSource.derives env U LeanLogicSource.source (leanSeq Γ (eqJ l r A)) := by
  let D := base - (H + Γ.length)
  have hBaseEq : H + Γ.length + D = base := by simp only [scopeJudgmentBound] at hbound; omega
  let Γ_ext := LeanToMM0TMap.exprCtx D ++ (LeanToMM0TMap.exprCtx Γ.length ++ LeanToMM0TMap.exprCtx H)
  have hAllExt : AllExpr Γ_ext :=
    allExpr_append (allExpr_exprCtx D) (allExpr_append (allExpr_exprCtx Γ.length) (allExpr_exprCtx H))
  have hfa0 := LeanToMM0TMap.hypsJOfFacts_forall2 H hs hreadyH
  have hfaExtAux : ∀ {ls : List Preterm} {js : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)},
      (∀ h ∈ ls, Preterm.VarsBelow (pubCtx H).length h) →
      List.Forall₂
        (fun (h : Preterm) (j : Judgment (mm0JudgeArity leanAlphaTheory) B_world) =>
          ∃ t, j = ⟨j.head, LeanToMM0TMap.exprCtx H, .cons t .nil⟩ ∧
            ReadsTerm LeanToMM0TMap.regMap_world (LeanToMM0TMap.envPub H) h j.head.val t)
        ls js →
      ∃ hypsJExt : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world),
        List.Forall₂
          (fun (h : Preterm) (j : Judgment (mm0JudgeArity leanAlphaTheory) B_world) =>
            ∃ t, j = ⟨j.head, Γ_ext, .cons t .nil⟩ ∧
              ReadsTerm LeanToMM0TMap.regMap_world (ScopeRebase.envPubScope H Γ.length D) h j.head.val t)
          ls hypsJExt := by
    intro ls js hvb hfa
    induction hfa with
    | nil => exact ⟨[], .nil⟩
    | @cons h j ls' js' hhead _ ih =>
        obtain ⟨t, _, hrt⟩ := hhead
        have hrt' := ScopeRebase.readsTerm_envPub_to_envPubScope H Γ.length D h j.head.val t
          (hvb h List.mem_cons_self) hrt
        obtain ⟨rest, hrest⟩ := ih (fun h' hh' => hvb h' (List.mem_cons_of_mem _ hh'))
        exact ⟨⟨j.head, Γ_ext, .cons _ .nil⟩ :: rest, .cons ⟨_, rfl, hrt'⟩ hrest⟩
  obtain ⟨hypsJExt, hfaExt⟩ := hfaExtAux
    (fun h hm => (derives_hasType_claim_of_worldHyp (hreadyH h hm)).varsBelow) hfa0
  have hhypsBelow : ∀ f ∈ hs, Preterm.VarsBelow (pubCtx base).length f := fun f hf =>
    (derives_hasType_claim_of_worldHyp
      (ScopeRebase.worldHypReady_pubCtx_mono (by simp [scopeJudgmentBound] at hbound; omega) (hreadyH f hf))).varsBelow
  have hcr : CtxReading leanAlphaTheory (pubCtx base) Γ_ext
      (ScopeRebase.envPubScope H Γ.length D) B_world LeanToMM0TMap.regMap_world :=
    hBaseEq ▸ ScopeRebase.pubCtxScopeReading H Γ.length D
  have hread := ScopeRebase.readsTerm_judgmentApartInScope U H D hΓ hl hr hA
  have hholds := derivesAlpha_sound leanAlphaTheory_tableWF (LeanToMM0TMap.pubCtx_wf base)
    hcr hhypsBelow hfaExt (hd := claimHead) hread hder
  have hsem := g_leanAlpha_holds_semJudgment env hAllExt hclosed hlic hfaExt hAllExt hholds
  have henv : ∀ j, 1 ≤ j → j ≤ H + Γ.length →
      ∃ w : Var Γ_ext exprSort, ScopeRebase.envPubScope H Γ.length D j = some ⟨exprSort, w⟩ := by
    intro j h1 h2
    have hbd : (pubCtx base)[j]? = some (.bound exprSortIdx) :=
      pubCtx_bound h1 (by omega)
    obtain ⟨s, w, hsEq, hw⟩ := hcr.bound_some j exprSortIdx hbd
    have hs : s = exprSort := Subtype.ext hsEq
    subst hs
    exact ⟨w, hw⟩
  have hinj : ∀ j₁ j₂ (w₁ w₂ : Var Γ_ext exprSort),
      ScopeRebase.envPubScope H Γ.length D j₁ = some ⟨exprSort, w₁⟩ →
      ScopeRebase.envPubScope H Γ.length D j₂ = some ⟨exprSort, w₂⟩ →
      OSLF.Binding.sameVar (S := mm0Sig leanAlphaTheory) w₁ w₂ = true → j₁ = j₂ :=
    fun j₁ j₂ w₁ w₂ h1 h2 hs => hcr.env_inj j₁ j₂ exprSort exprSort w₁ w₂ h1 h2 hs
  have hdef : env.IsDefEq U Γ l r A :=
    isDefEq_of_semClaimTerm_judgmentApartInScope hΓ hl hr hA henv hinj hread hsem
  exact ⟨hdef, (LeanLogicSource.derivable_iff env U hclosed Γ l r A).mpr hdef⟩

/-- **Layer B.2-scoped (`Kernel.Derives` Soundness for `judgmentApartInScope`)**:
any literal `Kernel.Derives` proof of `judgmentApartInScope U H Γ l r A` in `leanAlphaTheory`
with allowed dummy sorts reflects back to `env.IsDefEq U Γ l r A` and authored
`LeanLogicSource.derives`. -/
theorem mm0_derives_judgmentApartInScope_sound {env : VEnv} {U H base : Nat} {ds : List Nat}
    {hs : List Preterm} {Γ : List VExpr} {l r A : VExpr}
    (hclosed : LeanCore.EnvClosed env)
    (hlic : LicensedApart env hs)
    (hreadyH : ∀ f ∈ hs, WorldHypReady (pubCtx H) f)
    (hallow : ∀ s ∈ ds, DummyAllowedVal leanAlphaTheory s)
    (hΓ : Mettapedia.Tools.Formats.Lean.ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbound : scopeJudgmentBound H Γ l r A ≤ base)
    (hder : Kernel.Derives leanAlphaTheory.termSignature (fun _ => none)
      leanAlphaTheory.theoremSignature (pubCtx base ++ ds.map Binder.bound) hs
      (judgmentApartInScope U H Γ l r A)) :
    env.IsDefEq U Γ l r A ∧
    LeanLogicSource.derives env U LeanLogicSource.source (leanSeq Γ (eqJ l r A)) := by
  have hdefFree : leanAlphaTheory.definitionSignature = fun _ => none := by
    funext i; exact tableWF_defFree leanAlphaTheory_tableWF i
  have hder' : LDerives (pubCtx base ++ ds.map Binder.bound) hs (judgmentApartInScope U H Γ l r A) := by
    unfold LDerives; rw [hdefFree]; exact hder
  have hvb : Preterm.VarsBelow (pubCtx base).length (judgmentApartInScope U H Γ l r A) :=
    (judgmentApartInScope_hasType hΓ hl hr hA hbound).varsBelow
  exact mm0_derivesAlpha_judgmentApartInScope_sound hclosed hlic hreadyH hΓ hl hr hA hbound
    (DerivesAlpha.of_derives_with_dummies leanAlphaTheory_tableWF hallow hvb hder')

/-- **Layer B.3-scoped (`ProofWitness.check` Soundness for `judgmentApartInScope`)**. -/
theorem mm0_checks_judgmentApartInScope_sound {env : VEnv} {U H base numDummies : Nat}
    {hs : List Preterm} {Γ : List VExpr} {l r A : VExpr} {pf : Kernel.ProofWitness}
    (hclosed : LeanCore.EnvClosed env)
    (hlic : LicensedApart env hs)
    (hreadyH : ∀ f ∈ hs, WorldHypReady (pubCtx H) f)
    (hΓ : Mettapedia.Tools.Formats.Lean.ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbound : scopeJudgmentBound H Γ l r A ≤ base)
    (hcheck : Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
      leanAlphaTheory.theoremSignature (pubCtx (base + numDummies)) hs pf
      (judgmentApartInScope U H Γ l r A) = true) :
    env.IsDefEq U Γ l r A ∧
    LeanLogicSource.derives env U LeanLogicSource.source (leanSeq Γ (eqJ l r A)) := by
  have hder := ((Kernel.ProofWitness.check_iff _ _ _ _ _ _ _).mp hcheck).derives
  have hctx : pubCtx (base + numDummies) =
      pubCtx base ++ (List.replicate numDummies exprSortIdx).map Binder.bound := by
    simpa [List.map_replicate] using (pubCtx_append_dummies base numDummies).symm
  rw [hctx] at hder
  exact mm0_derives_judgmentApartInScope_sound hclosed hlic hreadyH
    (fun s hs => by
      rw [(List.mem_replicate.mp hs).2]
      exact (leanAlpha_dummyAllowed_iff exprSortIdx).mpr rfl)
    hΓ hl hr hA hbound hder

/-! ### `CoreTrExprS`: Exact mirror of `Lean4Lean.TrExprS` on core + `letE` -/

/-- Exact constructor-for-constructor mirror of `Lean4Lean.TrExprS` on the core + `letE`
surface AST (`ArenaExpr`, `ZetaCtx`, well-scoped resolved `VLevel`s).
Every `letE` constructor requires `env.HasType U Δ.toCtx val' ty'`, matching
`Lean4Lean.TrExprS.letE` so an ill-typed unused `let` cannot satisfy `CoreTrExprS`. -/
inductive CoreTrExprS (env : VEnv) (U : Nat) : ZetaCtx → ArenaExpr → VExpr → Prop where
  | bvar {Δ : ZetaCtx} {i : Nat} {e A : VExpr} :
      Δ.find? i = some (e, A) →
      CoreTrExprS env U Δ (.bvar i) e
  | sort {Δ : ZetaCtx} {l : VLevel} :
      l.WF U →
      CoreTrExprS env U Δ (.sort l) (.sort l)
  | const {Δ : ZetaCtx} {c : Lean.Name} {ls : List VLevel} {ci : VConstant} :
      env.constants c = some ci →
      (∀ l ∈ ls, l.WF U) →
      ls.length = ci.uvars →
      CoreTrExprS env U Δ (.const c ls) (.const c ls)
  | app {Δ : ZetaCtx} {f a : ArenaExpr} {f' a' A B : VExpr} :
      env.HasType U Δ.toCtx f' (.forallE A B) →
      env.HasType U Δ.toCtx a' A →
      CoreTrExprS env U Δ f f' →
      CoreTrExprS env U Δ a a' →
      CoreTrExprS env U Δ (.app f a) (.app f' a')
  | lam {Δ : ZetaCtx} {ty body : ArenaExpr} {ty' body' : VExpr} :
      env.IsType U Δ.toCtx ty' →
      CoreTrExprS env U Δ ty ty' →
      CoreTrExprS env U (.vlam ty' :: Δ) body body' →
      CoreTrExprS env U Δ (.lam ty body) (.lam ty' body')
  | forallE {Δ : ZetaCtx} {ty body : ArenaExpr} {ty' body' : VExpr} :
      env.IsType U Δ.toCtx ty' →
      env.IsType U (ty' :: Δ.toCtx) body' →
      CoreTrExprS env U Δ ty ty' →
      CoreTrExprS env U (.vlam ty' :: Δ) body body' →
      CoreTrExprS env U Δ (.forallE ty body) (.forallE ty' body')
  | letE {Δ : ZetaCtx} {ty val body : ArenaExpr} {ty' val' body' : VExpr} :
      env.HasType U Δ.toCtx val' ty' →
      CoreTrExprS env U Δ ty ty' →
      CoreTrExprS env U Δ val val' →
      CoreTrExprS env U (.vlet ty' val' :: Δ) body body' →
      CoreTrExprS env U Δ (.letE ty val body) body'

/-- **Bridge Theorem (`HasType` + certified `collectLetObligations` ⇒ `CoreTrExprS`)**:
in any ordered environment `env`, a well-typed zeta-expanded term `zetaEnv Δ e` together with
typing certificates for every `LetObligation ∈ collectLetObligations Δ hΔ e hcl` constructs a
full `CoreTrExprS env U Δ e (zetaEnv Δ e)` derivation. -/
theorem coreTrExprS_of_hasType_and_letObligations
    {env : VEnv} (henv : env.Ordered) {U : Nat} :
    ∀ {Δ : ZetaCtx} (hΔ : ZetaCtxClosed Δ),
      OnCtx Δ.toCtx (env.IsType U) →
      ∀ {e : ArenaExpr} (hcl : e.ClosedN Δ.length)
      {T : VExpr},
      env.HasType U Δ.toCtx (zetaEnv Δ e) T →
      (∀ ob ∈ collectLetObligations Δ hΔ e hcl, env.HasType U ob.ctx ob.val ob.type) →
      CoreTrExprS env U Δ e (zetaEnv Δ e)
  | Δ, _, _, .bvar i, hcl, _, _, _ =>
      let ⟨_, hfind⟩ := lookupZeta_eq_find? hcl
      .bvar hfind
  | _, _, _, .sort _, _, _, ht, _ =>
      .sort (ht.sort_inv henv)
  | _, _, hΓ, .const _ _, _, _, ht, _ =>
      let ⟨_, hconst, hwf, hlen⟩ := ht.const_inv henv hΓ
      .const hconst hwf hlen
  | Δ, hΔ, hΓ, .app f a, hcl, _, ht, hlets =>
      let ⟨_, _, hf, ha⟩ := ht.app_inv henv hΓ
      .app hf ha
        (coreTrExprS_of_hasType_and_letObligations henv hΔ hΓ hcl.1 hf fun ob hob =>
          hlets ob (List.mem_append_left _ hob))
        (coreTrExprS_of_hasType_and_letObligations henv hΔ hΓ hcl.2 ha fun ob hob =>
          hlets ob (List.mem_append_right _ hob))
  | Δ, hΔ, hΓ, .lam A b, hcl, _, ht, hlets =>
      let ⟨⟨uA, hA⟩, ⟨_, hb⟩⟩ := ht.lam_inv henv hΓ
      let hA' : (zetaEnv Δ A).ClosedN Δ.toCtx.length := zetaEnv_closedN hΔ hcl.1
      .lam ⟨uA, hA⟩
        (coreTrExprS_of_hasType_and_letObligations henv hΔ hΓ hcl.1 hA fun ob hob =>
          hlets ob (List.mem_append_left _ hob))
        (coreTrExprS_of_hasType_and_letObligations henv (Δ := .vlam (zetaEnv Δ A) :: Δ)
          ⟨hA', hΔ⟩ ⟨hΓ, uA, hA⟩ hcl.2 hb fun ob hob =>
          hlets ob (List.mem_append_right _ hob))
  | Δ, hΔ, hΓ, .forallE A B, hcl, _, ht, hlets =>
      let ⟨⟨uA, hA⟩, ⟨uB, hB⟩⟩ := ht.forallE_inv henv
      let hA' : (zetaEnv Δ A).ClosedN Δ.toCtx.length := zetaEnv_closedN hΔ hcl.1
      .forallE ⟨uA, hA⟩ ⟨uB, hB⟩
        (coreTrExprS_of_hasType_and_letObligations henv hΔ hΓ hcl.1 hA fun ob hob =>
          hlets ob (List.mem_append_left _ hob))
        (coreTrExprS_of_hasType_and_letObligations henv (Δ := .vlam (zetaEnv Δ A) :: Δ)
          ⟨hA', hΔ⟩ ⟨hΓ, uA, hA⟩ hcl.2 hB fun ob hob =>
          hlets ob (List.mem_append_right _ hob))
  | Δ, hΔ, hΓ, .letE ty val body, hcl, _, ht, hlets =>
      let ty' := zetaEnv Δ ty
      let val' := zetaEnv Δ val
      let hty' : ty'.ClosedN Δ.toCtx.length := zetaEnv_closedN hΔ hcl.1
      let hval' : val'.ClosedN Δ.toCtx.length := zetaEnv_closedN hΔ hcl.2.1
      let ob : LetObligation := ⟨Δ.toCtx, val', ty', hΔ.toCtxClosed, hval', hty'⟩
      have hobMem : ob ∈ collectLetObligations Δ hΔ (.letE ty val body) hcl := by
        simp only [collectLetObligations, List.mem_append, List.mem_singleton]
        exact .inl (.inr rfl)
      have hvalT : env.HasType U Δ.toCtx val' ty' := hlets ob hobMem
      let ⟨_, hTy⟩ := hvalT.isType henv hΓ
      .letE hvalT
        (coreTrExprS_of_hasType_and_letObligations henv hΔ hΓ hcl.1 hTy fun ob' hob' =>
          hlets ob' (by simp only [collectLetObligations, List.mem_append]; exact .inl (.inl (.inl hob'))))
        (coreTrExprS_of_hasType_and_letObligations henv hΔ hΓ hcl.2.1 hvalT fun ob' hob' =>
          hlets ob' (by simp only [collectLetObligations, List.mem_append]; exact .inl (.inl (.inr hob'))))
        (coreTrExprS_of_hasType_and_letObligations henv (Δ := .vlet ty' val' :: Δ)
          ⟨hty', hval', hΔ⟩ hΓ hcl.2.2 ht fun ob' hob' =>
          hlets ob' (by simp only [collectLetObligations, List.mem_append]; exact .inr hob'))

/-! ## Section 2: Layer A — GSLT Presentation Soundness -/

/-- **Layer A (GSLT Soundness)**: any `G_LeanAlpha hypsJ` derivation of a reading of
`judgmentApart U l r A` in an `AllExpr` context under licensed world hypotheses reflects back
to both `env.IsDefEq U [] l r A` and authored `LeanLogicSource.derives`. -/
theorem g_leanAlpha_eq_sound {env : VEnv}
    {Γ : Ctx (mm0Sig leanAlphaTheory)} (hΓ : AllExpr Γ)
    {rm_w : RegMap leanAlphaTheory B_world} {env_w : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {hs : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)}
    (hclosed : LeanCore.EnvClosed env)
    (hlic : LicensedApart env hs)
    (hfa : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity leanAlphaTheory) B_world) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm rm_w env_w h j.head.val t)
      hs hypsJ)
    {U : Nat} {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    {tC : GTerm Γ claimSort}
    (hread : ReadsTerm rm_w env_w (judgmentApart U l r A) claimSort tC)
    (hholds : (G_LeanAlpha hypsJ).Holds (B := emptyFrame S_world)
      (freezeJudgment ⟨claimHead, Γ, .cons tC .nil⟩)) :
    env.IsDefEq U [] l r A ∧
    LeanLogicSource.derives env U LeanLogicSource.source (leanSeq [] (eqJ l r A)) := by
  have hsem : semClaimTerm env (freezeTerm tC) :=
    g_leanAlpha_holds_semJudgment env hΓ hclosed hlic hfa hΓ hholds
  have hdef : env.IsDefEq U [] l r A :=
    isDefEq_of_semClaimTerm_judgmentApart hl hr hA hread hsem
  exact ⟨hdef, (LeanLogicSource.derivable_iff env U hclosed [] l r A).mpr hdef⟩

/-! ## Section 3: Layer B — MM0 Kernel, Quotient, and `ProofWitness` Soundness -/

/-- **Layer B.1 (`DerivesAlpha` Soundness)**: any `DerivesAlpha` proof of `judgmentApart U l r A`
in `leanAlphaTheory` under licensed `WorldHypReady` hypotheses reflects back to `VEnv.IsDefEq`
and authored `LeanLogicSource.derives`. -/
theorem mm0_derivesAlpha_judgmentApart_sound {env : VEnv} {U base : Nat} {hs : List Preterm}
    (hclosed : LeanCore.EnvClosed env)
    (hlic : LicensedApart env hs)
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hder : DerivesAlpha leanAlphaTheory (pubCtx base) hs (judgmentApart U l r A)) :
    env.IsDefEq U [] l r A ∧
    LeanLogicSource.derives env U LeanLogicSource.source (leanSeq [] (eqJ l r A)) := by
  have hread := LeanToMM0TMap.readsTerm_judgmentApart
    (Γ := LeanToMM0TMap.exprCtx base) (env := LeanToMM0TMap.envPub base) (U := U) rfl hl hr hA
  have hhypsBelow : ∀ f ∈ hs, Preterm.VarsBelow (pubCtx base).length f :=
    fun f hf => (derives_hasType_claim_of_worldHyp (hready f hf)).varsBelow
  have hholds := derivesAlpha_sound leanAlphaTheory_tableWF (LeanToMM0TMap.pubCtx_wf base)
    (LeanToMM0TMap.pubCtxReading base) hhypsBelow (LeanToMM0TMap.hypsJOfFacts_forall2 base hs hready)
    (hd := claimHead) hread hder
  exact g_leanAlpha_eq_sound (allExpr_exprCtx base) hclosed hlic
    (LeanToMM0TMap.hypsJOfFacts_forall2 base hs hready) hl hr hA hread hholds

/-- **Layer B.2 (`Kernel.Derives` Soundness)**: any literal `Kernel.Derives` proof of
`judgmentApart U l r A` in `leanAlphaTheory` with allowed dummy sorts reflects back to
`VEnv.IsDefEq` and authored `LeanLogicSource.derives`. -/
theorem mm0_derives_judgmentApart_sound {env : VEnv} {U base : Nat} {ds : List Nat}
    {hs : List Preterm}
    (hclosed : LeanCore.EnvClosed env)
    (hlic : LicensedApart env hs)
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    (hallow : ∀ s ∈ ds, DummyAllowedVal leanAlphaTheory s)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (hder : Kernel.Derives leanAlphaTheory.termSignature (fun _ => none)
      leanAlphaTheory.theoremSignature (pubCtx base ++ ds.map Binder.bound) hs
      (judgmentApart U l r A)) :
    env.IsDefEq U [] l r A ∧
    LeanLogicSource.derives env U LeanLogicSource.source (leanSeq [] (eqJ l r A)) := by
  have hdefFree : leanAlphaTheory.definitionSignature = fun _ => none := by
    funext i; exact tableWF_defFree leanAlphaTheory_tableWF i
  have hder' : LDerives (pubCtx base ++ ds.map Binder.bound) hs (judgmentApart U l r A) := by
    unfold LDerives; rw [hdefFree]; exact hder
  have hvb : Preterm.VarsBelow (pubCtx base).length (judgmentApart U l r A) :=
    (judgmentApart_hasType base U hl hr hA hbl hbr hbA).varsBelow
  exact mm0_derivesAlpha_judgmentApart_sound hclosed hlic hready hl hr hA
    (DerivesAlpha.of_derives_with_dummies leanAlphaTheory_tableWF hallow hvb hder')

/-- **Layer B.3 (`ProofWitness.check` Soundness)**: any proof witness accepted by the executable
kernel checker `ProofWitness.check` at `pubCtx (base + numDummies)` reflects back to `VEnv.IsDefEq`
and authored `LeanLogicSource.derives`. -/
theorem mm0_checks_judgmentApart_sound {env : VEnv} {U base numDummies : Nat}
    {hs : List Preterm} {pf : Kernel.ProofWitness}
    (hclosed : LeanCore.EnvClosed env)
    (hlic : LicensedApart env hs)
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (hcheck : Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
      leanAlphaTheory.theoremSignature (pubCtx (base + numDummies)) hs pf
      (judgmentApart U l r A) = true) :
    env.IsDefEq U [] l r A ∧
    LeanLogicSource.derives env U LeanLogicSource.source (leanSeq [] (eqJ l r A)) := by
  have hder := ((Kernel.ProofWitness.check_iff _ _ _ _ _ _ _).mp hcheck).derives
  have hctx : pubCtx (base + numDummies) =
      pubCtx base ++ (List.replicate numDummies exprSortIdx).map Binder.bound := by
    simpa [List.map_replicate] using (pubCtx_append_dummies base numDummies).symm
  rw [hctx] at hder
  refine mm0_derives_judgmentApart_sound hclosed hlic hready ?_ hl hr hA hbl hbr hbA hder
  intro s hsMem
  rw [(List.mem_replicate.mp hsMem).2]
  exact (leanAlpha_dummyAllowed_iff exprSortIdx).mpr rfl

/-- **Layer B.4 (`GSLTQuotient.Modulo` Soundness)**. -/
theorem mm0_modulo_judgmentApart_sound {env : VEnv} {U base : Nat} {hs : List Preterm}
    (hclosed : LeanCore.EnvClosed env)
    (hlic : LicensedApart env hs)
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hmod : GSLTQuotient.Modulo leanAlphaTheory (pubCtx base) hs (judgmentApart U l r A)) :
    env.IsDefEq U [] l r A ∧
    LeanLogicSource.derives env U LeanLogicSource.source (leanSeq [] (eqJ l r A)) :=
  mm0_derivesAlpha_judgmentApart_sound hclosed hlic hready hl hr hA (modulo_iff.mp hmod)

/-- **Layer B.5 (`GSLTQuotient.Literal` Soundness)**. -/
theorem mm0_literal_judgmentApart_sound {env : VEnv} {U base : Nat} {hs : List Preterm}
    (hclosed : LeanCore.EnvClosed env)
    (hlic : LicensedApart env hs)
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (hlit : GSLTQuotient.Literal leanAlphaTheory (pubCtx base) hs (judgmentApart U l r A)) :
    env.IsDefEq U [] l r A ∧
    LeanLogicSource.derives env U LeanLogicSource.source (leanSeq [] (eqJ l r A)) := by
  have hhypsBelow : ∀ f ∈ hs, Preterm.VarsBelow (pubCtx base).length f :=
    fun f hf => (derives_hasType_claim_of_worldHyp (hready f hf)).varsBelow
  obtain ⟨ds, hallow, hder⟩ :=
    literal_sound leanAlphaTheory_tableWF (LeanToMM0TMap.pubCtx_wf base) hhypsBelow hlit
  have hdefFree : leanAlphaTheory.definitionSignature = fun _ => none := by
    funext i; exact tableWF_defFree leanAlphaTheory_tableWF i
  have hder' : Kernel.Derives leanAlphaTheory.termSignature (fun _ => none)
      leanAlphaTheory.theoremSignature (pubCtx base ++ ds.map Binder.bound) hs
      (judgmentApart U l r A) := by
    rw [← hdefFree]; exact hder
  exact mm0_derives_judgmentApart_sound hclosed hlic hready hallow hl hr hA hbl hbr hbA hder'

/-! ## Section 4: Layer C — Full 5-Way Conservativity Equivalence -/

/-- **Layer C (Full Conservativity Equivalence)**: for any closed Lean environment `env`,
licensed `WorldHypReady` world facts `hs`, and closed `l, r, A` fitting in `pubCtx base`,
all five notions of derivability coincide exactly over the cited sub-environment `envCited env hs`:
1. Literal MM0 derivability (`GSLTQuotient.Literal`),
2. Modulo-alpha MM0 derivability (`GSLTQuotient.Modulo`),
3. Native-binder GSLT presentation derivability (`G_LeanAlpha.Holds`),
4. `Lean4Lean`'s declarative typed equality (`(envCited env hs).IsDefEq`), and
5. Authored `LeanLogic.module` derivability (`LeanLogicSource.derives (envCited env hs)`). -/
theorem lean_mm0_conservativity_iff
    {env : VEnv} {U base : Nat} {hs : List Preterm}
    (hclosed : LeanCore.EnvClosed env)
    (hlic : LicensedApart env hs)
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base) :
    let tC := LeanToMM0TMap.tEq (LeanToMM0TMap.tNum U) LeanToMM0TMap.tEmpty
      (LeanToMM0TMap.encExprClosed (LeanToMM0TMap.exprCtx base) l)
      (LeanToMM0TMap.encExprClosed (LeanToMM0TMap.exprCtx base) r)
      (LeanToMM0TMap.encExprClosed (LeanToMM0TMap.exprCtx base) A)
    (GSLTQuotient.Literal leanAlphaTheory (pubCtx base) hs (judgmentApart U l r A) ↔
      GSLTQuotient.Modulo leanAlphaTheory (pubCtx base) hs (judgmentApart U l r A)) ∧
    (GSLTQuotient.Modulo leanAlphaTheory (pubCtx base) hs (judgmentApart U l r A) ↔
      (G_LeanAlpha (LeanToMM0TMap.hypsJOfFacts base hs hready)).Holds (B := emptyFrame S_world)
        (freezeJudgment ⟨claimHead, LeanToMM0TMap.exprCtx base, .cons tC .nil⟩)) ∧
    ((G_LeanAlpha (LeanToMM0TMap.hypsJOfFacts base hs hready)).Holds (B := emptyFrame S_world)
        (freezeJudgment ⟨claimHead, LeanToMM0TMap.exprCtx base, .cons tC .nil⟩) ↔
      (LeanToMM0TMap.envCited env hs).IsDefEq U [] l r A) ∧
    ((LeanToMM0TMap.envCited env hs).IsDefEq U [] l r A ↔
      LeanLogicSource.derives (LeanToMM0TMap.envCited env hs) U LeanLogicSource.source
        (leanSeq [] (eqJ l r A))) := by
  dsimp only
  have hModLit :
      GSLTQuotient.Modulo leanAlphaTheory (pubCtx base) hs (judgmentApart U l r A) ↔
        GSLTQuotient.Literal leanAlphaTheory (pubCtx base) hs (judgmentApart U l r A) :=
    BinderConversion.equality_iff
      (LeanToMM0TMap.pubCtx_wf base) (pubCtx_ground base) hready
      (pubCtx_world_typed base) (hasType_num U)
      (exprApart_instReady hl hbl).hasType
      (exprApart_instReady hr hbr).hasType
      (exprApart_instReady hA hbA).hasType
  have hhypsBelow : ∀ f ∈ hs, Preterm.VarsBelow (pubCtx base).length f :=
    fun f hf => (derives_hasType_claim_of_worldHyp (hready f hf)).varsBelow
  have hhypsTyped : ∀ f ∈ hs, ∃ s, Preterm.HasType leanAlphaTheory.termSignature (pubCtx base) f [] s :=
    fun f hf => ⟨claimSortIdx, derives_hasType_claim_of_worldHyp (hready f hf)⟩
  have hread := LeanToMM0TMap.readsTerm_judgmentApart
    (Γ := LeanToMM0TMap.exprCtx base) (env := LeanToMM0TMap.envPub base) (U := U) rfl hl hr hA
  have hModHolds :
      GSLTQuotient.Modulo leanAlphaTheory (pubCtx base) hs (judgmentApart U l r A) ↔
        (G_LeanAlpha (LeanToMM0TMap.hypsJOfFacts base hs hready)).Holds (B := emptyFrame S_world)
          (freezeJudgment ⟨claimHead, LeanToMM0TMap.exprCtx base,
            .cons (LeanToMM0TMap.tEq (LeanToMM0TMap.tNum U) LeanToMM0TMap.tEmpty
              (LeanToMM0TMap.encExprClosed (LeanToMM0TMap.exprCtx base) l)
              (LeanToMM0TMap.encExprClosed (LeanToMM0TMap.exprCtx base) r)
              (LeanToMM0TMap.encExprClosed (LeanToMM0TMap.exprCtx base) A)) .nil⟩) :=
    modulo_iff_holds leanAlphaTheory_tableWF leanAlphaTheory_binderSortsNonFree
      (LeanToMM0TMap.pubCtx_wf base) (pubCtx_ground base)
      (LeanToMM0TMap.pubCtxReading base) LeanToMM0TMap.regBijective_world
      hhypsBelow hhypsTyped (LeanToMM0TMap.hypsJOfFacts_forall2 base hs hready)
      (hd := claimHead) (judgmentApart_hasType base U hl hr hA hbl hbr hbA) hread
  have hDefSrc :
      (LeanToMM0TMap.envCited env hs).IsDefEq U [] l r A ↔
        LeanLogicSource.derives (LeanToMM0TMap.envCited env hs) U LeanLogicSource.source
          (leanSeq [] (eqJ l r A)) :=
    (LeanLogicSource.derivable_iff (LeanToMM0TMap.envCited env hs) U
      (envCited_closed hclosed hs) [] l r A).symm
  have hHoldsDef :
      (G_LeanAlpha (LeanToMM0TMap.hypsJOfFacts base hs hready)).Holds (B := emptyFrame S_world)
          (freezeJudgment ⟨claimHead, LeanToMM0TMap.exprCtx base,
            .cons (LeanToMM0TMap.tEq (LeanToMM0TMap.tNum U) LeanToMM0TMap.tEmpty
              (LeanToMM0TMap.encExprClosed (LeanToMM0TMap.exprCtx base) l)
              (LeanToMM0TMap.encExprClosed (LeanToMM0TMap.exprCtx base) r)
              (LeanToMM0TMap.encExprClosed (LeanToMM0TMap.exprCtx base) A)) .nil⟩) ↔
        (LeanToMM0TMap.envCited env hs).IsDefEq U [] l r A := by
    constructor
    · intro hholds
      exact (g_leanAlpha_eq_sound (allExpr_exprCtx base)
        (envCited_closed hclosed hs) (licensedApart_envCited hlic)
        (LeanToMM0TMap.hypsJOfFacts_forall2 base hs hready) hl hr hA hread hholds).1
    · intro hdef
      obtain ⟨rules, hrules, ⟨deriv⟩⟩ := hDefSrc.mp hdef
      rw [LeanLogicSource.rules_read, Option.some.injEq] at hrules
      subst hrules
      have hlit : GSLTQuotient.Literal leanAlphaTheory (pubCtx base) hs (judgmentApart U l r A) :=
        LeanToMM0TMap.compileViaTMap_derives hready hl hr hA hbl hbr hbA deriv
          (allCited_of_envCited deriv)
      exact hModHolds.mp (hModLit.mpr hlit)
  exact ⟨hModLit.symm, hModHolds, hHoldsDef, hDefSrc⟩

/-! ## Section 5: Layer D — Composition with Shipped Verification Artifacts -/

/-- **Layer D1 (Shipped `ProofWitness` + `checkWorldFacts` Trust Theorem)**:
composes the byte-certified `leanAlphaTheory` (`SpecTables.leanAlphaTheory_verified`),
the runtime admission-license checker (`ArenaReconstruct.checkWorldFacts`), and the
executable kernel proof-witness checker (`ProofWitness.check`). -/
theorem shipped_proofWitness_trust_theorem
    {hist : List (Lean.Name × VConstant)}
    (hcl : ∀ p ∈ hist, p.2.type.ClosedN 0)
    {facts : List Preterm} {U base numDummies : Nat} {pf : Kernel.ProofWitness}
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (hready : ∀ f ∈ facts, WorldHypReady (pubCtx base) f)
    (hlicCheck : ArenaReconstruct.checkWorldFacts hist facts = true)
    (hproofCheck : Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
      leanAlphaTheory.theoremSignature (pubCtx (base + numDummies)) facts pf
      (judgmentApart U l r A) = true) :
    specVerifyBytes? leanAlphaBytes leanAlphaDecls = some leanAlphaTheory ∧
    (envOfHistory hist).IsDefEq U [] l r A ∧
    LeanLogicSource.derives (envOfHistory hist) U LeanLogicSource.source (leanSeq [] (eqJ l r A)) := by
  obtain ⟨hdef, hsrc⟩ := mm0_checks_judgmentApart_sound
    (envClosed_of_history hcl) (checkWorldFacts_licensed_apart hlicCheck)
    hready hl hr hA hbl hbr hbA hproofCheck
  exact ⟨leanAlphaTheory_verified, hdef, hsrc⟩

/-- **Layer D2 (Shipped `.mmb` Replay Trust Theorem — Formation + Value)**:
composes `ArenaReplay.replay_at_with_formation` directly with Layer B
(`mm0_derives_judgmentApart_sound`) and `SpecTables.leanAlphaTheory_verified`.

For every declaration `d` at any position `earlier ++ d :: later` accepted by
`ArenaStatement.buildStatements` and `ProofEncoding.readExport?` over `publicTheoremDecls ss`
(the exact executable reader called by `arena_mm0 --verify-mmb` and `--replay-claims`),
the preceding declarations determine `envOfHistory`, and BOTH:
- theorem-type formation `d.type ≡ d.type : Prop` (`Sort 0`), and
- value typing `d.value ≡ d.value : d.type`
hold in both `Lean4Lean.VEnv.IsDefEq` and authored `LeanLogicSource.derives`.

Machine-level boundary: stock `mm0-c`'s C code is outside this Lean proof chain.
Model boundary: set-theoretic model existence is a separate obligation. -/
theorem shipped_mmb_replay_trust_theorem
    {earlier later : List ArenaTheorem} {d : ArenaTheorem}
    {ss : List PublicStatement} {file : ByteArray}
    {result : Tables × List Decode.DecodedStatement}
    (built : buildStatements (earlier ++ d :: later) = .ok ss)
    (checked : ProofEncoding.readExport? leanAlphaTheory allRuleNames.size file
      (publicTheoremDecls ss) = some result) :
    let prior := ArenaReplay.history earlier
    specVerifyBytes? leanAlphaBytes leanAlphaDecls = some leanAlphaTheory ∧
    (envOfHistory prior).IsDefEq d.levelParams.length [] d.type d.type (.sort .zero) ∧
    LeanLogicSource.derives (envOfHistory prior) d.levelParams.length LeanLogicSource.source
      (leanSeq [] (eqJ d.type d.type (.sort .zero))) ∧
    (envOfHistory prior).IsDefEq d.levelParams.length [] d.value d.value d.type ∧
    LeanLogicSource.derives (envOfHistory prior) d.levelParams.length LeanLogicSource.source
      (leanSeq [] (eqJ d.value d.value d.type)) := by
  dsimp only
  obtain ⟨hclosed, hformLic, hformReady, hformBt, ⟨dsForm, hformAllow, hformDer⟩,
    hlic, hready, hbv, hbt, ⟨ds, hallow, hder⟩⟩ :=
    ArenaReplay.replay_at_with_formation built checked
  obtain ⟨hformDef, hformSrc⟩ := mm0_derives_judgmentApart_sound hclosed hformLic hformReady
    hformAllow d.typeClosed d.typeClosed (show (VExpr.sort .zero).ClosedN 0 from trivial)
    hformBt hformBt (Nat.zero_le _) hformDer
  obtain ⟨hdef, hsrc⟩ := mm0_derives_judgmentApart_sound hclosed hlic hready hallow
    d.valueClosed d.valueClosed d.typeClosed hbv hbv hbt hder
  exact ⟨leanAlphaTheory_verified, hformDef, hformSrc, hdef, hsrc⟩

private theorem history_wf_of_isDefEq {ds : List ArenaTheorem}
    (distinct : (ds.map (·.name)).Nodup)
    (checks : ∀ earlier d later, ds = earlier ++ d :: later →
      (envOfHistory (ArenaReplay.history earlier)).IsDefEq d.levelParams.length []
        d.value d.value d.type) :
    (envOfHistory (ArenaReplay.history ds)).WF'
      (ds.reverse.map fun d => .opaque (ArenaReplay.opaqueTheorem d)) := by
  induction ds using List.reverseRecOn with
  | nil => exact .empty
  | append_singleton ds d ih =>
    rw [List.map_append, List.nodup_append] at distinct
    have fresh : d.name ∉ ds.map (·.name) :=
      fun h => distinct.2.2 _ h _ List.mem_cons_self rfl
    have wf : (ArenaReplay.opaqueTheorem d).WF (envOfHistory (ArenaReplay.history ds)) :=
      checks ds d [] rfl
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
    refine .decl (.opaque wf (ArenaReplay.install_opaque fresh)) (ih distinct.1 ?_)
    intro earlier a later hsplit
    apply checks earlier a (later ++ [d])
    rw [hsplit, List.append_assoc, List.cons_append]

/-- **Layer D3 (Shipped `.mmb` Replay `VEnv.WF'` + Formation Corollary)**:
directly from a single verified `.mmb` export accepted by `ProofEncoding.readExport?`
over `publicTheoremDecls ss` (with zero trust in `ArenaReconstruct`), the entire
exported opaque-theorem history satisfies `lean4lean`'s `VEnv.WF'` AND every theorem
type in the history is well-formed in `Prop` (`Sort 0`). -/
theorem shipped_mmb_replay_history_wf
    {ds : List ArenaTheorem} {ss : List PublicStatement}
    {file : ByteArray} {result : Tables × List Decode.DecodedStatement}
    (built : buildStatements ds = .ok ss)
    (checked : ProofEncoding.readExport? leanAlphaTheory allRuleNames.size file
      (publicTheoremDecls ss) = some result) :
    (envOfHistory (ArenaReplay.history ds)).WF'
      (ds.reverse.map fun d => .opaque (ArenaReplay.opaqueTheorem d)) ∧
    ∀ earlier d later, ds = earlier ++ d :: later →
      (envOfHistory (ArenaReplay.history earlier)).IsDefEq d.levelParams.length []
        d.type d.type (.sort .zero) := by
  have hnd : (ds.map (·.name)).Nodup := (ArenaReplay.names_nodup built).1
  refine ⟨history_wf_of_isDefEq hnd ?_, ?_⟩
  · intro earlier d later hsplit
    subst hsplit
    exact (shipped_mmb_replay_trust_theorem built checked).2.2.2.1
  · intro earlier d later hsplit
    subst hsplit
    exact (shipped_mmb_replay_trust_theorem built checked).2.1

/-- **Extra Licensed World Hypotheses Are Harmless**:
soundness (`mm0_derives_judgmentApart_sound`) requires only that every hypothesis in `hs`
be licensed in `env` (`LicensedApart env hs`), NOT that `hs` be minimal. In particular,
including an unused licensed `equation` or `has` hypothesis for a transitively cited
definition leaves the reflected `VEnv.IsDefEq` and `LeanLogicSource.derives` conclusions
completely unchanged. -/
theorem extra_licensed_hyps_harmless
    {env : VEnv} (hClosed : LeanCore.EnvClosed env)
    {base U : Nat} {hs extra : List Preterm} {ds : List Nat} {l r A : VExpr}
    (hlic : LicensedApart env hs)
    (hlicExtra : LicensedApart env extra)
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    (hreadyExtra : ∀ f ∈ extra, WorldHypReady (pubCtx base) f)
    (hallow : ∀ s ∈ ds, GSLTCompleteness.DummyAllowedVal leanAlphaTheory s)
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (hder : Kernel.Derives leanAlphaTheory.termSignature (fun _ => none)
      leanAlphaTheory.theoremSignature (pubCtx base ++ ds.map Binder.bound)
      (hs ++ extra) (judgmentApart U l r A)) :
    env.IsDefEq U [] l r A ∧
    LeanLogicSource.derives env U LeanLogicSource.source (leanSeq [] (eqJ l r A)) := by
  have hlicAll : LicensedApart env (hs ++ extra) := fun f hf =>
    (List.mem_append.mp hf).elim (hlic f) (hlicExtra f)
  have hreadyAll : ∀ f ∈ hs ++ extra, WorldHypReady (pubCtx base) f := fun f hf =>
    (List.mem_append.mp hf).elim (hready f) (hreadyExtra f)
  exact mm0_derives_judgmentApart_sound hClosed hlicAll hreadyAll hallow hl hr hA hbl hbr hbA hder

private theorem envOfDeclHistory_addConst_singleton {prior : List AdmittedEntry}
    {name : Lean.Name} {ci : VConstant}
    (fresh : name ∉ prior.flatMap AdmittedEntry.names) :
    (envOfDeclHistory prior).addConst name ci =
      some (envOfDeclHistory (prior ++ [⟨[(name, ci)], []⟩])) := by
  rw [ArenaReplay.addConst_envOfDeclHistory fresh]
  congr 1
  apply VEnv.ext
  · funext c
    simp [envOfDeclHistory]
  · funext df
    apply propext
    simp only [envOfDeclHistory, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨e, he, hdf⟩
      exact ⟨e, .inl he, hdf⟩
    · rintro ⟨e, he | rfl, hdf⟩
      · exact ⟨e, he, hdf⟩
      · cases hdf

private theorem envOfDeclHistory_addDefEq_singleton {prior : List AdmittedEntry}
    {dfn : ArenaDef} (hOpq : dfn.isOpaque = false) :
    (envOfDeclHistory (prior ++ [⟨[(dfn.name, dfn.constantInfo)], []⟩])).addDefEq dfn.defEq =
      envOfDeclHistory (prior ++ [AdmittedEntry.ofDecl (.defn dfn)]) := by
  apply VEnv.ext
  · funext c
    simp [VEnv.addDefEq, envOfDeclHistory, AdmittedEntry.ofDecl]
  · funext df
    apply propext
    simp only [VEnv.addDefEq, envOfDeclHistory, AdmittedEntry.ofDecl, hOpq, Bool.false_eq_true,
      ↓reduceIte, List.mem_append, List.mem_singleton]
    constructor
    · rintro (rfl | ⟨e, he | rfl, hdf⟩)
      · exact ⟨⟨[(dfn.name, dfn.constantInfo)], [dfn.defEq]⟩, .inr rfl, List.mem_singleton.mpr rfl⟩
      · exact ⟨e, .inl he, hdf⟩
      · cases hdf
    · rintro ⟨e, he | rfl, hdf⟩
      · exact .inr ⟨e, .inl he, hdf⟩
      · simp only [List.mem_singleton] at hdf
        exact .inl hdf

private theorem specEnv_lookup_none_of_isErasure_fresh
    {rcis : List Mettapedia.Languages.Lean.Spec.ConstInfo}
    {eqL : List Mettapedia.Languages.Lean.Spec.Equation}
    {quotInit : Bool}
    {prior : List AdmittedEntry} {nm : Lean.Name}
    (hAllow : ∀ ci ∈ rcis, Mettapedia.Languages.Lean.Spec.constAllowed .safe ci)
    (he : Mettapedia.Languages.Lean.Spec.IsErasure
      (Mettapedia.Languages.Lean.Spec.Check.envOf rcis quotInit)
      (fun df => df ∈ eqL) .safe (envOfDeclHistory prior))
    (hfresh : nm ∉ prior.flatMap AdmittedEntry.names) :
    (Mettapedia.Languages.Lean.Spec.Check.envOf rcis quotInit).lookup nm = none := by
  cases hlk : (Mettapedia.Languages.Lean.Spec.Check.envOf rcis quotInit).lookup nm with
  | none => rfl
  | some ci =>
    have hmem : ci ∈ rcis :=
      List.mem_of_find?_eq_some
        (p := fun (c : Mettapedia.Languages.Lean.Spec.ConstInfo) =>
          Mettapedia.Languages.Lean.Spec.nameEqB c.name nm) hlk
    obtain ⟨vty, _, hconst⟩ := he.2.1.const_sim hlk (hAllow ci hmem)
    have hnone : (envOfDeclHistory prior).constants nm = none := by
      change (((prior.flatMap (·.consts)).find? fun p => p.1 == nm).map Prod.snd) = none
      have hfn : (prior.flatMap (·.consts)).find? (fun p => p.1 == nm) = none := by
        apply List.find?_eq_none.mpr
        intro p hp eq
        obtain ⟨e, he', hpm⟩ := List.mem_flatMap.mp hp
        exact hfresh (List.mem_flatMap.mpr ⟨e, he', List.mem_map.mpr ⟨p, hpm, eq_of_beq eq⟩⟩)
      simp [hfn]
    rw [hnone] at hconst
    cases hconst

private theorem specEnv_noUnsafe_of_allowed
    {rcis : List Mettapedia.Languages.Lean.Spec.ConstInfo} {quotInit : Bool}
    (hAllow : ∀ ci ∈ rcis, Mettapedia.Languages.Lean.Spec.constAllowed .safe ci) :
    (Mettapedia.Languages.Lean.Spec.Check.envOf rcis quotInit).NoUnsafe := by
  intro c ci hlk
  have hmem : ci ∈ rcis :=
    List.mem_of_find?_eq_some
      (p := fun (x : Mettapedia.Languages.Lean.Spec.ConstInfo) =>
        Mettapedia.Languages.Lean.Spec.nameEqB x.name c) hlk
  have ha := hAllow ci hmem
  cases hu : ci.isUnsafe with
  | false => rfl
  | true => exact absurd (ha.1 hu) (by decide)

private theorem shipped_mmb_replay_decl_single_withBlocks
    {vOf : BlockMap} {earlier later : List ArenaDecl} {d : ArenaDecl}
    {prior : List AdmittedEntry}
    {ss : List PublicDeclStatement} {file : ByteArray}
    {result : Tables × List Decode.DecodedStatement}
    (axLevels : Lean.Name → VLevel)
    (built : buildDeclStatementsWithBlocks vOf (earlier ++ d :: later) = .ok ss)
    (hPrior : ArenaReplay.declHistoryWithBlocks vOf earlier = some prior)
    (hclPrior : ∀ e ∈ prior, AdmittedEntryClosed e)
    (checked : ProofEncoding.readExport? leanAlphaTheory allRuleNames.size file
      (publicDeclTheoremDeclsWithLevels ss axLevels) = some result) :
    (match d with
      | .thm t =>
        (envOfDeclHistory prior).IsDefEq t.levelParams.length [] t.value t.value t.type ∧
        LeanLogicSource.derives (envOfDeclHistory prior) t.levelParams.length LeanLogicSource.source
          (leanSeq [] (eqJ t.value t.value t.type)) ∧
        (envOfDeclHistory prior).IsDefEq t.levelParams.length [] t.type t.type (.sort .zero) ∧
        LeanLogicSource.derives (envOfDeclHistory prior) t.levelParams.length LeanLogicSource.source
          (leanSeq [] (eqJ t.type t.type (.sort .zero)))
      | .defn dfn =>
        (envOfDeclHistory prior).IsDefEq dfn.levelParams.length [] dfn.value dfn.value dfn.type ∧
        LeanLogicSource.derives (envOfDeclHistory prior) dfn.levelParams.length LeanLogicSource.source
          (leanSeq [] (eqJ dfn.value dfn.value dfn.type))
      | .axm a =>
        (envOfDeclHistory prior).IsDefEq a.levelParams.length [] a.type a.type (.sort (axLevels a.name)) ∧
        LeanLogicSource.derives (envOfDeclHistory prior) a.levelParams.length LeanLogicSource.source
          (leanSeq [] (eqJ a.type a.type (.sort (axLevels a.name))))
      | .induct b =>
        ∃ v : VInductDecl, vOf b.primaryName = some v ∧ exportMatchesVInduct b v = true
      | .quot q =>
        exportMatchesQuot q = true) ∧
    (∀ ob ∈ d.letObligations,
      (envOfDeclHistory prior).IsDefEq d.levelParams.length ob.ctx ob.val ob.val ob.type ∧
      LeanLogicSource.derives (envOfDeclHistory prior) d.levelParams.length LeanLogicSource.source
        (leanSeq ob.ctx (eqJ ob.val ob.val ob.type))) := by
  obtain ⟨hclosed, _, hrest⟩ :=
    ArenaReplay.replay_decl_at_withBlocks axLevels built hPrior hclPrior checked
  cases d with
  | induct b =>
    exact ⟨hrest, fun _ h => nomatch h⟩
  | quot q =>
    exact ⟨hrest, fun _ h => nomatch h⟩
  | thm t =>
    obtain ⟨hlic, hready, hbd, ⟨ds, hallow, hder⟩, hform, hlets⟩ := hrest
    have hbv : binderCount t.value ≤ declStatementBound (citedDeclAdmitted prior (.thm t)) (.thm t) :=
      Nat.le_trans (Nat.le_max_left _ _) hbd
    have hbt : binderCount t.type ≤ declStatementBound (citedDeclAdmitted prior (.thm t)) (.thm t) :=
      Nat.le_trans (Nat.le_max_right _ _) hbd
    obtain ⟨hdef, hsrc⟩ := mm0_derives_judgmentApart_sound hclosed hlic hready hallow
      t.valueClosed t.valueClosed t.typeClosed hbv hbv hbt hder
    obtain ⟨hformLic, hformReady, hformBt, ⟨dsForm, hformAllow, hformDer⟩⟩ := hform t rfl
    obtain ⟨hformDef, hformSrc⟩ := mm0_derives_judgmentApart_sound hclosed hformLic hformReady hformAllow
      t.typeClosed t.typeClosed (show (VExpr.sort .zero).ClosedN 0 from trivial)
      hformBt hformBt (Nat.zero_le _) hformDer
    refine ⟨⟨hdef, hsrc, hformDef, hformSrc⟩, fun ob hob => ?_⟩
    obtain ⟨hletLic, hletReady, ⟨dsLet, hletAllow, hletDer⟩⟩ := hlets ob hob
    exact mm0_derives_judgmentApartInScope_sound hclosed hletLic hletReady hletAllow
      ob.ctxClosed ob.valClosed ob.valClosed ob.typeClosed le_rfl hletDer
  | defn dfn =>
    obtain ⟨hlic, hready, hbd, ⟨ds, hallow, hder⟩, _, hlets⟩ := hrest
    have hbv : binderCount dfn.value ≤ declStatementBound (citedDeclAdmitted prior (.defn dfn)) (.defn dfn) :=
      Nat.le_trans (Nat.le_max_left _ _) hbd
    have hbt : binderCount dfn.type ≤ declStatementBound (citedDeclAdmitted prior (.defn dfn)) (.defn dfn) :=
      Nat.le_trans (Nat.le_max_right _ _) hbd
    refine ⟨mm0_derives_judgmentApart_sound hclosed hlic hready hallow
      dfn.valueClosed dfn.valueClosed dfn.typeClosed hbv hbv hbt hder, fun ob hob => ?_⟩
    obtain ⟨hletLic, hletReady, ⟨dsLet, hletAllow, hletDer⟩⟩ := hlets ob hob
    exact mm0_derives_judgmentApartInScope_sound hclosed hletLic hletReady hletAllow
      ob.ctxClosed ob.valClosed ob.valClosed ob.typeClosed le_rfl hletDer
  | axm a =>
    obtain ⟨hlic, hready, hbd, ⟨ds, hallow, hder⟩, _, hlets⟩ := hrest
    refine ⟨mm0_derives_judgmentApart_sound hclosed hlic hready hallow
      a.typeClosed a.typeClosed (show (VExpr.sort (axLevels a.name)).ClosedN 0 from trivial)
      hbd hbd (Nat.zero_le _) hder, fun ob hob => ?_⟩
    obtain ⟨hletLic, hletReady, ⟨dsLet, hletAllow, hletDer⟩⟩ := hlets ob hob
    exact mm0_derives_judgmentApartInScope_sound hclosed hletLic hletReady hletAllow
      ob.ctxClosed ob.valClosed ob.valClosed ob.typeClosed le_rfl hletDer

/-- Prefix induction invariant establishing exact `Spec.IsErasure` parity alongside `VEnv.WF'`
across every prefix `ds` of a mixed `thm` + `def` + `axiom` + `induct` export:
- `.thm`/`.axm` advance `IsErasure` via `Spec.IsErasure.extend_const` from MMB-certified formation;
- `.defn` advances `IsErasure` via `Spec.IsErasure.extend_delta` from MMB-certified value typing
  (deriving `IsType` via `VEnv.Ordered`);
- `.induct` advances `IsErasure` and `VEnv.WF'` via `InductiveAdmission.checkInductStep_sound`
  (`Spec.Check.checkDecl_sound` → `TypedDeclStep.addInductive` → `VInductDecl.WF` + `VEnv.addInduct`). -/
theorem shipped_mmb_replay_decl_prefix_isErasure
    {vOf : BlockMap} {fuel : Nat} {ds later : List ArenaDecl}
    {ss : List PublicDeclStatement} {file : ByteArray}
    {result : Tables × List Decode.DecodedStatement}
    (axLevels : Lean.Name → VLevel)
    (built : buildDeclStatementsWithBlocks vOf (ds ++ later) = .ok ss)
    (admitted : AllInductsAdmitted vOf fuel (ds ++ later))
    (checked : ProofEncoding.readExport? leanAlphaTheory allRuleNames.size file
      (publicDeclTheoremDeclsWithLevels ss axLevels) = some result) :
    ∃ (prior : List AdmittedEntry) (vdecls : List VDecl)
      (rcis : List Mettapedia.Languages.Lean.Spec.ConstInfo)
      (eqL : List Mettapedia.Languages.Lean.Spec.Equation)
      (quotInit : Bool),
      ArenaReplay.declHistoryWithBlocks vOf ds = some prior ∧
      ArenaReplay.toVDeclsWithBlocks vOf ds = some vdecls ∧
      InductiveAdmission.specStateOfDecls vOf ds = some (rcis, eqL, quotInit) ∧
      (∀ e ∈ prior, AdmittedEntryClosed e) ∧
      (∀ ci ∈ rcis, Mettapedia.Languages.Lean.Spec.constAllowed .safe ci) ∧
      (envOfDeclHistory prior).WF' vdecls.reverse ∧
      Mettapedia.Languages.Lean.Spec.IsErasure
        (Mettapedia.Languages.Lean.Spec.Check.envOf rcis quotInit)
        (fun df => df ∈ eqL) .safe (envOfDeclHistory prior) := by
  induction ds using List.reverseRecOn generalizing later with
  | nil =>
    refine ⟨[], [], [], [], false, rfl, rfl, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_, ?_⟩
    · rw [ArenaReplay.envOfDeclHistory_nil]; exact .empty
    · rw [ArenaReplay.envOfDeclHistory_nil]
      have hEnvEq : Mettapedia.Languages.Lean.Spec.Check.envOf [] false =
          Mettapedia.Languages.Lean.Spec.Env.empty := rfl
      have hEqsEq : (fun df : Mettapedia.Languages.Lean.Spec.Equation =>
          df ∈ ([] : List Mettapedia.Languages.Lean.Spec.Equation)) =
          (fun _ => False) := by funext df; exact propext (by simp)
      rw [hEnvEq, hEqsEq]
      exact Mettapedia.Languages.Lean.Spec.IsErasure.empty .safe
  | append_singleton ds d ih =>
    have built' : buildDeclStatementsWithBlocks vOf (ds ++ d :: later) = .ok ss := by
      simpa [List.append_assoc] using built
    have admitted' : AllInductsAdmitted vOf fuel (ds ++ d :: later) := by
      simpa [List.append_assoc] using admitted
    obtain ⟨prior, vdecls, rcis, eqL, quotInit, hPrior, hVDecls, hSpec, hclPrior, hAllow, hWF, hErasure⟩ :=
      ih built' admitted'
    obtain ⟨allEntries, hAllHist, hndAll⟩ := ArenaReplay.decl_history_and_nodup built
    have hndPre : ∀ entry, AdmittedEntry.ofDeclWithBlocks vOf d = some entry →
        entry.names.Nodup ∧ ∀ c ∈ entry.names, c ∉ prior.flatMap AdmittedEntry.names := by
      intro entry hent
      rw [ArenaReplay.declHistoryWithBlocks_append,
        ArenaReplay.declHistoryWithBlocks_append, hPrior] at hAllHist
      have hSing : ArenaReplay.declHistoryWithBlocks vOf [d] = some [entry] := by
        simp [ArenaReplay.declHistoryWithBlocks, hent]
      rw [hSing] at hAllHist
      cases hLat : ArenaReplay.declHistoryWithBlocks vOf later with
      | none => simp [hLat] at hAllHist
      | some latEntries =>
        simp only [hLat, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hAllHist
        subst hAllHist
        rw [List.flatMap_append, List.nodup_append, List.flatMap_append,
          List.flatMap_singleton, List.nodup_append] at hndAll
        exact ⟨hndAll.1.2.1, fun c hc hmem => hndAll.1.2.2 c hmem c hc rfl⟩
    cases d with
    | thm t =>
      have hSingle := (shipped_mmb_replay_decl_single_withBlocks axLevels built' hPrior hclPrior checked).1
      have hVal : (envOfDeclHistory prior).IsDefEq t.levelParams.length [] t.value t.value t.type := hSingle.1
      have hProp : (envOfDeclHistory prior).IsDefEq t.levelParams.length [] t.type t.type (.sort .zero) := hSingle.2.2.1
      let entry := AdmittedEntry.ofDecl (.thm t)
      have hent : AdmittedEntry.ofDeclWithBlocks vOf (.thm t) = some entry := rfl
      have hfrT : t.name ∉ prior.flatMap AdmittedEntry.names :=
        (hndPre entry hent).2 t.name List.mem_cons_self
      let ci : Mettapedia.Languages.Lean.Spec.ConstInfo :=
        .opaqueInfo t.name t.levelParams.length
          (Mettapedia.Languages.Lean.Spec.ofV t.type) (Mettapedia.Languages.Lean.Spec.ofV t.value) false
      have hfreshE : (Mettapedia.Languages.Lean.Spec.Check.envOf rcis quotInit).lookup ci.name = none :=
        specEnv_lookup_none_of_isErasure_fresh hAllow hErasure hfrT
      have hAllowCi : Mettapedia.Languages.Lean.Spec.constAllowed .safe ci :=
        ⟨(fun h => by cases h), (fun h => by cases h)⟩
      obtain ⟨venv', hadd, hEr'⟩ := Mettapedia.Languages.Lean.Spec.IsErasure.extend_const
        hErasure hfreshE hAllowCi rfl (Mettapedia.Languages.Lean.Spec.toV_ofV t.type) ⟨.zero, hProp⟩
      have haddEq := envOfDeclHistory_addConst_singleton (prior := prior)
        (name := t.name) (ci := t.constantInfo) hfrT
      change (envOfDeclHistory prior).addConst t.name t.constantInfo = some venv' at hadd
      rw [haddEq, Option.some.injEq] at hadd
      subst venv'
      have hExtEq : (Mettapedia.Languages.Lean.Spec.Check.envOf rcis quotInit).extend ci =
          Mettapedia.Languages.Lean.Spec.Check.envOf (ci :: rcis) quotInit := by
        simpa using Mettapedia.Languages.Lean.Spec.Check.foldl_extend_envOf [ci] rcis quotInit
      rw [hExtEq] at hEr'
      refine ⟨prior ++ [entry], vdecls ++ [.opaque (ArenaReplay.opaqueTheorem t)],
        ci :: rcis, eqL, quotInit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ArenaReplay.declHistoryWithBlocks_append, hPrior]
        simp [ArenaReplay.declHistoryWithBlocks, hent]
      · rw [ArenaReplay.toVDeclsWithBlocks_append, hVDecls]
        simp [ArenaReplay.toVDeclsWithBlocks, ArenaReplay.toVDeclWithBlocks]
      · rw [InductiveAdmission.specStateOfDecls_append_singleton, hSpec]
        simp [InductiveAdmission.specInfosOfDecl, InductiveAdmission.specEqnsOfDecl,
          ArenaDecl.isQuot, ci]
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hclPrior e h1
        · rw [List.mem_singleton] at h2; subst h2; exact admittedEntryClosed_ofDecl (.thm t)
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | htl
        · exact hAllowCi
        · exact hAllow c htl
      · rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        exact .decl (.opaque hVal haddEq) hWF
      · exact hEr'
    | defn dfn =>
      have hSingle := (shipped_mmb_replay_decl_single_withBlocks axLevels built' hPrior hclPrior checked).1
      have hVal : (envOfDeclHistory prior).IsDefEq dfn.levelParams.length [] dfn.value dfn.value dfn.type := hSingle.1
      have hIsTy : (envOfDeclHistory prior).IsType dfn.levelParams.length [] dfn.type :=
        hVal.isType hErasure.1 ⟨⟩
      let entry := AdmittedEntry.ofDecl (.defn dfn)
      have hent : AdmittedEntry.ofDeclWithBlocks vOf (.defn dfn) = some entry := rfl
      have hfrD : dfn.name ∉ prior.flatMap AdmittedEntry.names :=
        (hndPre entry hent).2 dfn.name List.mem_cons_self
      cases hOpq : dfn.isOpaque with
      | false =>
        let ci : Mettapedia.Languages.Lean.Spec.ConstInfo :=
          .defnInfo dfn.name dfn.levelParams.length
            (Mettapedia.Languages.Lean.Spec.ofV dfn.type) (Mettapedia.Languages.Lean.Spec.ofV dfn.value) .safe
        have hfreshE : (Mettapedia.Languages.Lean.Spec.Check.envOf rcis quotInit).lookup ci.name = none :=
          specEnv_lookup_none_of_isErasure_fresh hAllow hErasure hfrD
        have hAllowCi : Mettapedia.Languages.Lean.Spec.constAllowed .safe ci :=
          ⟨(fun h => by cases h), (fun h => by cases h)⟩
        obtain ⟨venv1, hadd, hEr'⟩ := Mettapedia.Languages.Lean.Spec.IsErasure.extend_delta
          hErasure hfreshE hAllowCi rfl
          (Mettapedia.Languages.Lean.Spec.toV_ofV dfn.type)
          (Mettapedia.Languages.Lean.Spec.toV_ofV dfn.value) hIsTy hVal
        have haddEq := envOfDeclHistory_addConst_singleton (prior := prior)
          (name := dfn.name) (ci := dfn.constantInfo) hfrD
        change (envOfDeclHistory prior).addConst dfn.name dfn.constantInfo = some venv1 at hadd
        rw [haddEq, Option.some.injEq] at hadd
        subst venv1
        have hDefEqEnv : (envOfDeclHistory (prior ++ [⟨[(dfn.name, dfn.constantInfo)], []⟩])).addDefEq dfn.defEq =
            envOfDeclHistory (prior ++ [entry]) := envOfDeclHistory_addDefEq_singleton hOpq
        change Mettapedia.Languages.Lean.Spec.IsErasure
          ((Mettapedia.Languages.Lean.Spec.Check.envOf rcis quotInit).extend ci)
          (fun df => df ∈ eqL) .safe
          ((envOfDeclHistory (prior ++ [⟨[(dfn.name, dfn.constantInfo)], []⟩])).addDefEq dfn.defEq) at hEr'
        rw [hDefEqEnv] at hEr'
        have hExtEq : (Mettapedia.Languages.Lean.Spec.Check.envOf rcis quotInit).extend ci =
            Mettapedia.Languages.Lean.Spec.Check.envOf (ci :: rcis) quotInit := by
          simpa using Mettapedia.Languages.Lean.Spec.Check.foldl_extend_envOf [ci] rcis quotInit
        rw [hExtEq] at hEr'
        have hDeclWF : VDecl.WF (envOfDeclHistory prior) (.def ⟨⟨dfn.constantInfo, dfn.name⟩, dfn.value⟩)
            (envOfDeclHistory (prior ++ [entry])) := by
          rw [← hDefEqEnv]
          exact .def hVal haddEq
        refine ⟨prior ++ [entry], vdecls ++ [.def ⟨⟨dfn.constantInfo, dfn.name⟩, dfn.value⟩],
          ci :: rcis, eqL, quotInit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ArenaReplay.declHistoryWithBlocks_append, hPrior]
          simp [ArenaReplay.declHistoryWithBlocks, hent]
        · rw [ArenaReplay.toVDeclsWithBlocks_append, hVDecls]
          simp [ArenaReplay.toVDeclsWithBlocks, ArenaReplay.toVDeclWithBlocks, hOpq]
        · rw [InductiveAdmission.specStateOfDecls_append_singleton, hSpec]
          simp [InductiveAdmission.specInfosOfDecl, InductiveAdmission.specEqnsOfDecl,
            ArenaDecl.isQuot, ci, hOpq]
        · intro e he
          rcases List.mem_append.mp he with h1 | h2
          · exact hclPrior e h1
          · rw [List.mem_singleton] at h2; subst h2; exact admittedEntryClosed_ofDecl (.defn dfn)
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | htl
          · exact hAllowCi
          · exact hAllow c htl
        · rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
          exact .decl hDeclWF hWF
        · exact hEr'
      | true =>
        let ci : Mettapedia.Languages.Lean.Spec.ConstInfo :=
          .opaqueInfo dfn.name dfn.levelParams.length
            (Mettapedia.Languages.Lean.Spec.ofV dfn.type) (Mettapedia.Languages.Lean.Spec.ofV dfn.value) false
        have hfreshE : (Mettapedia.Languages.Lean.Spec.Check.envOf rcis quotInit).lookup ci.name = none :=
          specEnv_lookup_none_of_isErasure_fresh hAllow hErasure hfrD
        have hAllowCi : Mettapedia.Languages.Lean.Spec.constAllowed .safe ci :=
          ⟨(fun h => by cases h), (fun h => by cases h)⟩
        obtain ⟨venv', hadd, hEr'⟩ := Mettapedia.Languages.Lean.Spec.IsErasure.extend_const
          hErasure hfreshE hAllowCi rfl (Mettapedia.Languages.Lean.Spec.toV_ofV dfn.type) hIsTy
        have hEntryEq : entry = ⟨[(dfn.name, dfn.constantInfo)], []⟩ := by
          simp [entry, AdmittedEntry.ofDecl, hOpq]
        have haddEq : (envOfDeclHistory prior).addConst dfn.name dfn.constantInfo =
            some (envOfDeclHistory (prior ++ [entry])) := by
          rw [hEntryEq]
          exact envOfDeclHistory_addConst_singleton (prior := prior)
            (name := dfn.name) (ci := dfn.constantInfo) hfrD
        change (envOfDeclHistory prior).addConst dfn.name dfn.constantInfo = some venv' at hadd
        rw [haddEq, Option.some.injEq] at hadd
        subst venv'
        have hExtEq : (Mettapedia.Languages.Lean.Spec.Check.envOf rcis quotInit).extend ci =
            Mettapedia.Languages.Lean.Spec.Check.envOf (ci :: rcis) quotInit := by
          simpa using Mettapedia.Languages.Lean.Spec.Check.foldl_extend_envOf [ci] rcis quotInit
        rw [hExtEq] at hEr'
        refine ⟨prior ++ [entry], vdecls ++ [.opaque ⟨⟨dfn.constantInfo, dfn.name⟩, dfn.value⟩],
          ci :: rcis, eqL, quotInit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ArenaReplay.declHistoryWithBlocks_append, hPrior]
          simp [ArenaReplay.declHistoryWithBlocks, hent]
        · rw [ArenaReplay.toVDeclsWithBlocks_append, hVDecls]
          simp [ArenaReplay.toVDeclsWithBlocks, ArenaReplay.toVDeclWithBlocks, hOpq]
        · rw [InductiveAdmission.specStateOfDecls_append_singleton, hSpec]
          simp [InductiveAdmission.specInfosOfDecl, InductiveAdmission.specEqnsOfDecl,
            ArenaDecl.isQuot, ci, hOpq]
        · intro e he
          rcases List.mem_append.mp he with h1 | h2
          · exact hclPrior e h1
          · rw [List.mem_singleton] at h2; subst h2; exact admittedEntryClosed_ofDecl (.defn dfn)
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | htl
          · exact hAllowCi
          · exact hAllow c htl
        · rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
          exact .decl (.opaque hVal haddEq) hWF
        · exact hEr'
    | axm a =>
      have hSingle := (shipped_mmb_replay_decl_single_withBlocks axLevels built' hPrior hclPrior checked).1
      have hForm : (envOfDeclHistory prior).IsDefEq a.levelParams.length [] a.type a.type (.sort (axLevels a.name)) :=
        hSingle.1
      let entry := AdmittedEntry.ofDecl (.axm a)
      have hent : AdmittedEntry.ofDeclWithBlocks vOf (.axm a) = some entry := rfl
      have hfrA : a.name ∉ prior.flatMap AdmittedEntry.names :=
        (hndPre entry hent).2 a.name List.mem_cons_self
      let ci : Mettapedia.Languages.Lean.Spec.ConstInfo :=
        .axiomInfo a.name a.levelParams.length (Mettapedia.Languages.Lean.Spec.ofV a.type) false
      have hfreshE : (Mettapedia.Languages.Lean.Spec.Check.envOf rcis quotInit).lookup ci.name = none :=
        specEnv_lookup_none_of_isErasure_fresh hAllow hErasure hfrA
      have hAllowCi : Mettapedia.Languages.Lean.Spec.constAllowed .safe ci :=
        ⟨(fun h => by cases h), (fun h => by cases h)⟩
      obtain ⟨venv', hadd, hEr'⟩ := Mettapedia.Languages.Lean.Spec.IsErasure.extend_const
        hErasure hfreshE hAllowCi rfl (Mettapedia.Languages.Lean.Spec.toV_ofV a.type) ⟨axLevels a.name, hForm⟩
      have haddEq := envOfDeclHistory_addConst_singleton (prior := prior)
        (name := a.name) (ci := a.constantInfo) hfrA
      change (envOfDeclHistory prior).addConst a.name a.constantInfo = some venv' at hadd
      rw [haddEq, Option.some.injEq] at hadd
      subst venv'
      have hExtEq : (Mettapedia.Languages.Lean.Spec.Check.envOf rcis quotInit).extend ci =
          Mettapedia.Languages.Lean.Spec.Check.envOf (ci :: rcis) quotInit := by
        simpa using Mettapedia.Languages.Lean.Spec.Check.foldl_extend_envOf [ci] rcis quotInit
      rw [hExtEq] at hEr'
      refine ⟨prior ++ [entry], vdecls ++ [.axiom ⟨a.constantInfo, a.name⟩],
        ci :: rcis, eqL, quotInit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ArenaReplay.declHistoryWithBlocks_append, hPrior]
        simp [ArenaReplay.declHistoryWithBlocks, hent]
      · rw [ArenaReplay.toVDeclsWithBlocks_append, hVDecls]
        simp [ArenaReplay.toVDeclsWithBlocks, ArenaReplay.toVDeclWithBlocks]
      · rw [InductiveAdmission.specStateOfDecls_append_singleton, hSpec]
        simp [InductiveAdmission.specInfosOfDecl, InductiveAdmission.specEqnsOfDecl,
          ArenaDecl.isQuot, ci]
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hclPrior e h1
        · rw [List.mem_singleton] at h2; subst h2; exact admittedEntryClosed_ofDecl (.axm a)
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | htl
        · exact hAllowCi
        · exact hAllow c htl
      · rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        exact .decl (.axiom ⟨axLevels a.name, hForm⟩ haddEq) hWF
      · exact hEr'
    | induct b =>
      obtain ⟨v, hv, _, hchk⟩ := admitted'.1 ds b later rfl
      unfold checkInductStep at hchk
      rw [hSpec] at hchk
      obtain ⟨hchk, written⟩ := Bool.and_eq_true_iff.mp hchk
      obtain ⟨_, _, venv', hadd, hDeclWF, hEr', hClosed'⟩ :=
        InductiveAdmission.checkInductStep_sound hErasure hchk written
      let entry := AdmittedEntry.ofVInduct v
      have hent : AdmittedEntry.ofDeclWithBlocks vOf (.induct b) = some entry := by
        simp [AdmittedEntry.ofDeclWithBlocks, hv, entry]
      obtain ⟨hndE, hfrE⟩ := hndPre entry hent
      have haddHist := ArenaReplay.addInduct_envOfDeclHistory (prior := prior) (v := v)
        hndE (fun p hp => hfrE p.1 (List.mem_map_of_mem hp))
      rw [haddHist, Option.some.injEq] at hadd
      subst venv'
      have hndNext : ((prior ++ [entry]).flatMap AdmittedEntry.names).Nodup := by
        rw [ArenaReplay.declHistoryWithBlocks_append,
          ArenaReplay.declHistoryWithBlocks_append, hPrior] at hAllHist
        have hSing : ArenaReplay.declHistoryWithBlocks vOf [.induct b] = some [entry] := by
          simp [ArenaReplay.declHistoryWithBlocks, hent]
        rw [hSing] at hAllHist
        cases hLat : ArenaReplay.declHistoryWithBlocks vOf later with
        | none => simp [hLat] at hAllHist
        | some latEntries =>
          simp only [hLat, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hAllHist
          subst hAllHist
          rw [List.flatMap_append, List.nodup_append] at hndAll
          exact hndAll.1
      have hclEntry : AdmittedEntryClosed entry := by
        refine ⟨?_, ?_⟩
        · intro ⟨c, ci⟩ hcMem
          have hlk : (envOfDeclHistory (prior ++ [entry])).constants c = some ci := by
            change (((((prior ++ [entry]).flatMap (·.consts)).find? fun p => p.1 == c).map Prod.snd)) = some ci
            have hndC : (((prior ++ [entry]).flatMap (·.consts)).map Prod.fst).Nodup := by
              have hm : ((prior ++ [entry]).flatMap (·.consts)).map Prod.fst =
                  (prior ++ [entry]).flatMap AdmittedEntry.names := by
                rw [List.map_flatMap]; rfl
              rw [hm]; exact hndNext
            rw [find?_pair_eq_some_of_mem_nodup hndC
              (List.mem_flatMap.mpr ⟨entry, List.mem_append_right _ List.mem_cons_self, hcMem⟩)]
            rfl
          exact hClosed'.constants c ci hlk
        · intro df hdfMem
          exact hClosed'.defeqs df ⟨entry, List.mem_append_right _ List.mem_cons_self, hdfMem⟩
      refine ⟨prior ++ [entry], vdecls ++ [.induct v],
        (Mettapedia.Languages.Lean.Spec.Block.blockInfos (.ofV v) false).reverse ++ rcis,
        eqL ++ Mettapedia.Languages.Lean.Spec.Block.blockEqns (.ofV v) false,
        quotInit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ArenaReplay.declHistoryWithBlocks_append, hPrior]
        simp [ArenaReplay.declHistoryWithBlocks, hent]
      · rw [ArenaReplay.toVDeclsWithBlocks_append, hVDecls]
        simp [ArenaReplay.toVDeclsWithBlocks, ArenaReplay.toVDeclWithBlocks, hv]
      · rw [InductiveAdmission.specStateOfDecls_append_singleton, hSpec]
        simp [InductiveAdmission.specInfosOfDecl, InductiveAdmission.specEqnsOfDecl,
          ArenaDecl.isQuot, hv]
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hclPrior e h1
        · rw [List.mem_singleton] at h2; subst h2; exact hclEntry
      · intro ci hci
        rcases List.mem_append.mp hci with h1 | h2
        · exact Mettapedia.Languages.Lean.Spec.Block.blockInfos_allowed (.ofV v) false ci
            (List.mem_reverse.mp h1)
        · exact hAllow ci h2
      · rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        exact .decl hDeclWF hWF
      · exact hEr'
    | quot q =>
      obtain ⟨_, hchk⟩ := admitted'.2 ds q later rfl
      unfold checkQuotStep at hchk
      rw [hSpec] at hchk
      have hnu := specEnv_noUnsafe_of_allowed (quotInit := quotInit) hAllow
      obtain ⟨_, _, venv', hadd, hDeclWF, hEr', _⟩ :=
        InductiveAdmission.checkQuotStep_sound hErasure hnu hchk
      let entry := AdmittedEntry.ofQuot
      have hent : AdmittedEntry.ofDeclWithBlocks vOf (.quot q) = some entry := rfl
      obtain ⟨_, hfrE⟩ := hndPre entry hent
      have haddHist := ArenaReplay.addQuot_envOfDeclHistory (prior := prior)
        (fun p hp => hfrE p.1 (List.mem_map_of_mem hp))
      rw [haddHist, Option.some.injEq] at hadd
      subst venv'
      refine ⟨prior ++ [entry], vdecls ++ [.quot],
        Mettapedia.Languages.Lean.Spec.quotInfos.reverse ++ rcis,
        eqL ++ [Mettapedia.Languages.Lean.Spec.quotEqn],
        true, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ArenaReplay.declHistoryWithBlocks_append, hPrior]
        simp [ArenaReplay.declHistoryWithBlocks, hent]
      · rw [ArenaReplay.toVDeclsWithBlocks_append, hVDecls]
        simp [ArenaReplay.toVDeclsWithBlocks, ArenaReplay.toVDeclWithBlocks]
      · rw [InductiveAdmission.specStateOfDecls_append_singleton, hSpec]
        simp [InductiveAdmission.specInfosOfDecl, InductiveAdmission.specEqnsOfDecl,
          ArenaDecl.isQuot]
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hclPrior e h1
        · rw [List.mem_singleton] at h2; subst h2; exact admittedEntryClosed_ofQuot
      · intro ci hci
        rcases List.mem_append.mp hci with h1 | h2
        · have hq := List.mem_reverse.mp h1
          exact ⟨fun h => absurd (Mettapedia.Languages.Lean.Spec.quotInfos_safe _ hq) (by rw [h]; decide),
            fun h => by
              simp only [Mettapedia.Languages.Lean.Spec.quotInfos, List.mem_cons,
                List.mem_nil_iff, or_false] at hq
              rcases hq with rfl | rfl | rfl | rfl <;> cases h⟩
        · exact hAllow ci h2
      · rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        exact .decl hDeclWF hWF
      · exact hEr'

theorem shipped_mmb_replay_decl_history_isErasure
    {vOf : BlockMap} {fuel : Nat} {ds : List ArenaDecl}
    {ss : List PublicDeclStatement} {file : ByteArray}
    {result : Tables × List Decode.DecodedStatement}
    (axLevels : Lean.Name → VLevel)
    (built : buildDeclStatementsWithBlocks vOf ds = .ok ss)
    (admitted : AllInductsAdmitted vOf fuel ds)
    (checked : ProofEncoding.readExport? leanAlphaTheory allRuleNames.size file
      (publicDeclTheoremDeclsWithLevels ss axLevels) = some result) :
    ∃ (prior : List AdmittedEntry) (vdecls : List VDecl)
      (rcis : List Mettapedia.Languages.Lean.Spec.ConstInfo)
      (eqL : List Mettapedia.Languages.Lean.Spec.Equation)
      (quotInit : Bool),
      ArenaReplay.declHistoryWithBlocks vOf ds = some prior ∧
      ArenaReplay.toVDeclsWithBlocks vOf ds = some vdecls ∧
      InductiveAdmission.specStateOfDecls vOf ds = some (rcis, eqL, quotInit) ∧
      (∀ e ∈ prior, AdmittedEntryClosed e) ∧
      (envOfDeclHistory prior).WF' vdecls.reverse ∧
      Mettapedia.Languages.Lean.Spec.IsErasure
        (Mettapedia.Languages.Lean.Spec.Check.envOf rcis quotInit)
        (fun df => df ∈ eqL) .safe (envOfDeclHistory prior) := by
  have built' : buildDeclStatementsWithBlocks vOf (ds ++ []) = .ok ss := by simpa using built
  have admitted' : AllInductsAdmitted vOf fuel (ds ++ []) := by simpa using admitted
  obtain ⟨prior, vdecls, rcis, eqL, quotInit, h1, h2, h3, h4, _, h6, h7⟩ :=
    shipped_mmb_replay_decl_prefix_isErasure axLevels built' admitted' checked
  exact ⟨prior, vdecls, rcis, eqL, quotInit, h1, h2, h3, h4, h6, h7⟩

theorem shipped_mmb_replay_decl_history_wf
    {vOf : BlockMap} {fuel : Nat} {ds : List ArenaDecl}
    {ss : List PublicDeclStatement}
    {file : ByteArray} {result : Tables × List Decode.DecodedStatement}
    (axLevels : Lean.Name → VLevel)
    (built : buildDeclStatementsWithBlocks vOf ds = .ok ss)
    (admitted : AllInductsAdmitted vOf fuel ds)
    (checked : ProofEncoding.readExport? leanAlphaTheory allRuleNames.size file
      (publicDeclTheoremDeclsWithLevels ss axLevels) = some result) :
    (∃ prior vdecls rcis eqL quotInit,
      ArenaReplay.declHistoryWithBlocks vOf ds = some prior ∧
      ArenaReplay.toVDeclsWithBlocks vOf ds = some vdecls ∧
      InductiveAdmission.specStateOfDecls vOf ds = some (rcis, eqL, quotInit) ∧
      (envOfDeclHistory prior).WF' vdecls.reverse ∧
      Mettapedia.Languages.Lean.Spec.IsErasure
        (Mettapedia.Languages.Lean.Spec.Check.envOf rcis quotInit)
        (fun df => df ∈ eqL) .safe (envOfDeclHistory prior)) ∧
    (∀ earlier t later, ds = earlier ++ .thm t :: later →
      ∃ prior, ArenaReplay.declHistoryWithBlocks vOf earlier = some prior ∧
        (envOfDeclHistory prior).IsDefEq t.levelParams.length [] t.type t.type (.sort .zero)) ∧
    (∀ earlier dfn later, ds = earlier ++ .defn dfn :: later →
      ∃ prior, ArenaReplay.declHistoryWithBlocks vOf earlier = some prior ∧
        (envOfDeclHistory prior).IsType dfn.levelParams.length [] dfn.type) ∧
    (∀ earlier a later, ds = earlier ++ .axm a :: later →
      ∃ prior, ArenaReplay.declHistoryWithBlocks vOf earlier = some prior ∧
        (envOfDeclHistory prior).IsDefEq a.levelParams.length [] a.type a.type (.sort (axLevels a.name))) ∧
    (∀ earlier b later, ds = earlier ++ .induct b :: later →
      ∃ prior v, ArenaReplay.declHistoryWithBlocks vOf earlier = some prior ∧
        vOf b.primaryName = some v ∧
        exportMatchesVInduct b v = true ∧
        v.WF (envOfDeclHistory prior) ∧
        (envOfDeclHistory prior).addInduct v =
          some (envOfDeclHistory (prior ++ [AdmittedEntry.ofVInduct v]))) ∧
    (∀ earlier q later, ds = earlier ++ .quot q :: later →
      ∃ prior, ArenaReplay.declHistoryWithBlocks vOf earlier = some prior ∧
        exportMatchesQuot q = true ∧
        (envOfDeclHistory prior).QuotReady ∧
        (envOfDeclHistory prior).addQuot =
          some (envOfDeclHistory (prior ++ [AdmittedEntry.ofQuot]))) := by
  obtain ⟨priorAll, vdeclsAll, rcisAll, eqLAll, quotInitAll, hPAll, hVAll, hSAll, _, hWFAll, hErAll⟩ :=
    shipped_mmb_replay_decl_history_isErasure axLevels built admitted checked
  refine ⟨⟨priorAll, vdeclsAll, rcisAll, eqLAll, quotInitAll, hPAll, hVAll, hSAll, hWFAll, hErAll⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro earlier t later hsplit
    subst hsplit
    obtain ⟨prior, _, _, _, _, hPrior, _, _, hclPrior, _, _, _⟩ :=
      shipped_mmb_replay_decl_prefix_isErasure axLevels built admitted checked
    exact ⟨prior, hPrior, (shipped_mmb_replay_decl_single_withBlocks axLevels built hPrior hclPrior checked).1.2.2.1⟩
  · intro earlier dfn later hsplit
    subst hsplit
    obtain ⟨prior, _, _, _, _, hPrior, _, _, hclPrior, _, _, hEr⟩ :=
      shipped_mmb_replay_decl_prefix_isErasure axLevels built admitted checked
    have hVal := (shipped_mmb_replay_decl_single_withBlocks axLevels built hPrior hclPrior checked).1.1
    exact ⟨prior, hPrior, hVal.isType hEr.1 ⟨⟩⟩
  · intro earlier a later hsplit
    subst hsplit
    obtain ⟨prior, _, _, _, _, hPrior, _, _, hclPrior, _, _, _⟩ :=
      shipped_mmb_replay_decl_prefix_isErasure axLevels built admitted checked
    exact ⟨prior, hPrior, (shipped_mmb_replay_decl_single_withBlocks axLevels built hPrior hclPrior checked).1.1⟩
  · intro earlier b later hsplit
    subst hsplit
    obtain ⟨prior, _, rcis, eqL, quotInit, hPrior, _, hSpec, _, _, _, hEr⟩ :=
      shipped_mmb_replay_decl_prefix_isErasure axLevels built admitted checked
    obtain ⟨v, hv, hmatch, hchk⟩ := admitted.1 earlier b later rfl
    unfold checkInductStep at hchk
    rw [hSpec] at hchk
    obtain ⟨hchk, written⟩ := Bool.and_eq_true_iff.mp hchk
    obtain ⟨_, hvwf, _, _, _, _, _⟩ := InductiveAdmission.checkInductStep_sound hEr hchk written
    obtain ⟨allEntries, hAllHist, hndAll⟩ := ArenaReplay.decl_history_and_nodup built
    rw [ArenaReplay.declHistoryWithBlocks_append, hPrior] at hAllHist
    have hCons : ArenaReplay.declHistoryWithBlocks vOf (.induct b :: later) =
        (ArenaReplay.declHistoryWithBlocks vOf later).map (AdmittedEntry.ofVInduct v :: ·) := by
      unfold ArenaReplay.declHistoryWithBlocks
      rw [List.mapM_cons]
      simp only [AdmittedEntry.ofDeclWithBlocks, hv, Option.bind_eq_bind, Option.pure_def]
      cases List.mapM (AdmittedEntry.ofDeclWithBlocks vOf) later <;> rfl
    rw [hCons] at hAllHist
    cases hLat : ArenaReplay.declHistoryWithBlocks vOf later with
    | none => simp [hLat] at hAllHist
    | some latEntries =>
      simp only [hLat, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at hAllHist
      subst hAllHist
      rw [List.flatMap_append, List.nodup_append, List.flatMap_cons, List.nodup_append] at hndAll
      have hndE : ((Mettapedia.Languages.Lean.Spec.allConsts v).map Prod.fst).Nodup := hndAll.2.1.1
      have hfrE : ∀ p ∈ Mettapedia.Languages.Lean.Spec.allConsts v,
          p.1 ∉ prior.flatMap AdmittedEntry.names := fun p hp hm =>
        hndAll.2.2 p.1 hm p.1 (List.mem_append_left _ (List.mem_map_of_mem hp)) rfl
      exact ⟨prior, v, hPrior, hv, hmatch, hvwf, ArenaReplay.addInduct_envOfDeclHistory hndE hfrE⟩
  · intro earlier q later hsplit
    subst hsplit
    obtain ⟨prior, _, rcis, eqL, quotInit, hPrior, _, hSpec, _, hAllow, _, hEr⟩ :=
      shipped_mmb_replay_decl_prefix_isErasure axLevels built admitted checked
    obtain ⟨hmatch, hchk⟩ := admitted.2 earlier q later rfl
    unfold checkQuotStep at hchk
    rw [hSpec] at hchk
    have hnu := specEnv_noUnsafe_of_allowed (quotInit := quotInit) hAllow
    obtain ⟨_, hready, _, _, _, _, _⟩ := InductiveAdmission.checkQuotStep_sound hEr hnu hchk
    obtain ⟨allEntries, hAllHist, hndAll⟩ := ArenaReplay.decl_history_and_nodup built
    rw [ArenaReplay.declHistoryWithBlocks_append, hPrior] at hAllHist
    have hCons : ArenaReplay.declHistoryWithBlocks vOf (.quot q :: later) =
        (ArenaReplay.declHistoryWithBlocks vOf later).map (AdmittedEntry.ofQuot :: ·) := by
      unfold ArenaReplay.declHistoryWithBlocks
      rw [List.mapM_cons]
      simp only [AdmittedEntry.ofDeclWithBlocks, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      cases List.mapM (AdmittedEntry.ofDeclWithBlocks vOf) later <;> rfl
    rw [hCons] at hAllHist
    cases hLat : ArenaReplay.declHistoryWithBlocks vOf later with
    | none => simp [hLat] at hAllHist
    | some latEntries =>
      simp only [hLat, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at hAllHist
      subst hAllHist
      rw [List.flatMap_append, List.nodup_append, List.flatMap_cons, List.nodup_append] at hndAll
      have hfrE : ∀ p ∈ AdmittedEntry.ofQuot.consts,
          p.1 ∉ prior.flatMap AdmittedEntry.names := fun p hp hm =>
        hndAll.2.2 p.1 hm p.1 (List.mem_append_left _ (List.mem_map_of_mem hp)) rfl
      exact ⟨prior, hPrior, hmatch, hready, ArenaReplay.addQuot_envOfDeclHistory hfrE⟩

theorem shipped_mmb_replay_decl_trust_theorem
    {vOf : BlockMap} {fuel : Nat}
    {earlier later : List ArenaDecl} {d : ArenaDecl}
    {ss : List PublicDeclStatement} {file : ByteArray}
    {result : Tables × List Decode.DecodedStatement}
    (axLevels : Lean.Name → VLevel)
    (built : buildDeclStatementsWithBlocks vOf (earlier ++ d :: later) = .ok ss)
    (admitted : AllInductsAdmitted vOf fuel (earlier ++ d :: later))
    (checked : ProofEncoding.readExport? leanAlphaTheory allRuleNames.size file
      (publicDeclTheoremDeclsWithLevels ss axLevels) = some result) :
    specVerifyBytes? leanAlphaBytes leanAlphaDecls = some leanAlphaTheory ∧
    (∃ priorAll vdeclsAll rcisAll eqLAll quotInitAll,
      ArenaReplay.declHistoryWithBlocks vOf (earlier ++ d :: later) = some priorAll ∧
      ArenaReplay.toVDeclsWithBlocks vOf (earlier ++ d :: later) = some vdeclsAll ∧
      InductiveAdmission.specStateOfDecls vOf (earlier ++ d :: later) = some (rcisAll, eqLAll, quotInitAll) ∧
      (envOfDeclHistory priorAll).WF' vdeclsAll.reverse ∧
      Mettapedia.Languages.Lean.Spec.IsErasure
        (Mettapedia.Languages.Lean.Spec.Check.envOf rcisAll quotInitAll)
        (fun df => df ∈ eqLAll) .safe (envOfDeclHistory priorAll)) ∧
    ∃ (prior : List AdmittedEntry) (vdecls : List VDecl)
      (rcis : List Mettapedia.Languages.Lean.Spec.ConstInfo)
      (eqL : List Mettapedia.Languages.Lean.Spec.Equation)
      (quotInit : Bool),
      ArenaReplay.declHistoryWithBlocks vOf earlier = some prior ∧
      ArenaReplay.toVDeclsWithBlocks vOf earlier = some vdecls ∧
      InductiveAdmission.specStateOfDecls vOf earlier = some (rcis, eqL, quotInit) ∧
      (envOfDeclHistory prior).WF' vdecls.reverse ∧
      Mettapedia.Languages.Lean.Spec.IsErasure
        (Mettapedia.Languages.Lean.Spec.Check.envOf rcis quotInit)
        (fun df => df ∈ eqL) .safe (envOfDeclHistory prior) ∧
      (∀ ob ∈ d.letObligations,
        (envOfDeclHistory prior).IsDefEq d.levelParams.length ob.ctx ob.val ob.val ob.type ∧
        LeanLogicSource.derives (envOfDeclHistory prior) d.levelParams.length LeanLogicSource.source
          (leanSeq ob.ctx (eqJ ob.val ob.val ob.type))) ∧
      (match d with
        | .thm t =>
          (envOfDeclHistory prior).IsDefEq t.levelParams.length [] t.value t.value t.type ∧
          LeanLogicSource.derives (envOfDeclHistory prior) t.levelParams.length LeanLogicSource.source
            (leanSeq [] (eqJ t.value t.value t.type)) ∧
          (envOfDeclHistory prior).IsDefEq t.levelParams.length [] t.type t.type (.sort .zero) ∧
          LeanLogicSource.derives (envOfDeclHistory prior) t.levelParams.length LeanLogicSource.source
            (leanSeq [] (eqJ t.type t.type (.sort .zero))) ∧
          CoreTrExprS (envOfDeclHistory prior) t.levelParams.length [] t.rawType.expr t.type ∧
          CoreTrExprS (envOfDeclHistory prior) t.levelParams.length [] t.rawValue.expr t.value
        | .defn dfn =>
          (envOfDeclHistory prior).IsType dfn.levelParams.length [] dfn.type ∧
          (envOfDeclHistory prior).IsDefEq dfn.levelParams.length [] dfn.value dfn.value dfn.type ∧
          LeanLogicSource.derives (envOfDeclHistory prior) dfn.levelParams.length LeanLogicSource.source
            (leanSeq [] (eqJ dfn.value dfn.value dfn.type)) ∧
          CoreTrExprS (envOfDeclHistory prior) dfn.levelParams.length [] dfn.rawType.expr dfn.type ∧
          CoreTrExprS (envOfDeclHistory prior) dfn.levelParams.length [] dfn.rawValue.expr dfn.value
        | .axm a =>
          (envOfDeclHistory prior).IsDefEq a.levelParams.length [] a.type a.type (.sort (axLevels a.name)) ∧
          LeanLogicSource.derives (envOfDeclHistory prior) a.levelParams.length LeanLogicSource.source
            (leanSeq [] (eqJ a.type a.type (.sort (axLevels a.name)))) ∧
          CoreTrExprS (envOfDeclHistory prior) a.levelParams.length [] a.rawType.expr a.type
        | .induct b =>
          ∃ v : VInductDecl, vOf b.primaryName = some v ∧
            exportMatchesVInduct b v = true ∧
            v.WF (envOfDeclHistory prior) ∧
            (envOfDeclHistory prior).addInduct v =
              some (envOfDeclHistory (prior ++ [AdmittedEntry.ofVInduct v]))
        | .quot q =>
          exportMatchesQuot q = true ∧
          (envOfDeclHistory prior).QuotReady ∧
          (envOfDeclHistory prior).addQuot =
            some (envOfDeclHistory (prior ++ [AdmittedEntry.ofQuot]))) := by
  obtain ⟨priorAll, vdeclsAll, rcisAll, eqLAll, quotInitAll, hPAll, hVAll, hSAll, _, hWFAll, hErAll⟩ :=
    shipped_mmb_replay_decl_history_isErasure axLevels built admitted checked
  obtain ⟨prior, vdecls, rcis, eqL, quotInit, hPrior, hVDecls, hSpec, hclPrior, _, hPreWF, hPreEr⟩ :=
    shipped_mmb_replay_decl_prefix_isErasure axLevels built admitted checked
  have hOrd : (envOfDeclHistory prior).Ordered := hPreEr.1
  obtain ⟨hcur, hLets⟩ :=
    shipped_mmb_replay_decl_single_withBlocks axLevels built hPrior hclPrior checked
  refine ⟨leanAlphaTheory_verified,
    ⟨priorAll, vdeclsAll, rcisAll, eqLAll, quotInitAll, hPAll, hVAll, hSAll, hWFAll, hErAll⟩,
    prior, vdecls, rcis, eqL, quotInit, hPrior, hVDecls, hSpec, hPreWF, hPreEr, hLets, ?_⟩
  cases d with
  | thm t =>
    have hTrTy : CoreTrExprS (envOfDeclHistory prior) t.levelParams.length [] t.rawType.expr t.type := by
      have h := coreTrExprS_of_hasType_and_letObligations hOrd (Δ := []) trivial trivial t.rawType.closed
        (t.rawType.zeta_eq.symm ▸ hcur.2.2.1)
        (fun ob hob => (hLets ob (List.mem_append_left _ hob)).1)
      simpa [ArenaDecl.levelParams, t.rawType.zeta_eq] using h
    have hTrVal : CoreTrExprS (envOfDeclHistory prior) t.levelParams.length [] t.rawValue.expr t.value := by
      have h := coreTrExprS_of_hasType_and_letObligations hOrd (Δ := []) trivial trivial t.rawValue.closed
        (t.rawValue.zeta_eq.symm ▸ hcur.1)
        (fun ob hob => (hLets ob (List.mem_append_right _ hob)).1)
      simpa [ArenaDecl.levelParams, t.rawValue.zeta_eq] using h
    exact ⟨hcur.1, hcur.2.1, hcur.2.2.1, hcur.2.2.2, hTrTy, hTrVal⟩
  | defn dfn =>
    obtain ⟨uTy, hTy⟩ := hcur.1.isType hOrd (Γ := []) trivial
    have hTrTy : CoreTrExprS (envOfDeclHistory prior) dfn.levelParams.length [] dfn.rawType.expr dfn.type := by
      have h := coreTrExprS_of_hasType_and_letObligations hOrd (Δ := []) trivial trivial dfn.rawType.closed
        (dfn.rawType.zeta_eq.symm ▸ hTy)
        (fun ob hob => (hLets ob (List.mem_append_left _ hob)).1)
      simpa [ArenaDecl.levelParams, dfn.rawType.zeta_eq] using h
    have hTrVal : CoreTrExprS (envOfDeclHistory prior) dfn.levelParams.length [] dfn.rawValue.expr dfn.value := by
      have h := coreTrExprS_of_hasType_and_letObligations hOrd (Δ := []) trivial trivial dfn.rawValue.closed
        (dfn.rawValue.zeta_eq.symm ▸ hcur.1)
        (fun ob hob => (hLets ob (List.mem_append_right _ hob)).1)
      simpa [ArenaDecl.levelParams, dfn.rawValue.zeta_eq] using h
    exact ⟨⟨uTy, hTy⟩, hcur.1, hcur.2, hTrTy, hTrVal⟩
  | axm a =>
    have hTrTy : CoreTrExprS (envOfDeclHistory prior) a.levelParams.length [] a.rawType.expr a.type := by
      have h := coreTrExprS_of_hasType_and_letObligations hOrd (Δ := []) trivial trivial a.rawType.closed
        (a.rawType.zeta_eq.symm ▸ hcur.1)
        (fun ob hob => (hLets ob hob).1)
      simpa [ArenaDecl.levelParams, a.rawType.zeta_eq] using h
    exact ⟨hcur.1, hcur.2, hTrTy⟩
  | induct b =>
    obtain ⟨_, _, _, _, hInd, _⟩ := shipped_mmb_replay_decl_history_wf axLevels built admitted checked
    obtain ⟨prior', v, hP', hv, hmatch, hvwf, hadd⟩ := hInd earlier b later rfl
    rw [hPrior, Option.some.injEq] at hP'
    subst prior'
    exact ⟨v, hv, hmatch, hvwf, hadd⟩
  | quot q =>
    obtain ⟨_, _, _, _, _, hQuot⟩ := shipped_mmb_replay_decl_history_wf axLevels built admitted checked
    obtain ⟨prior', hP', hmatch, hready, hadd⟩ := hQuot earlier q later rfl
    rw [hPrior, Option.some.injEq] at hP'
    subst prior'
    exact ⟨hmatch, hready, hadd⟩

/-! ## Section 6: Unconditional Syntactic Invariant (`NoConst`) for `VEnv.empty.IsDefEq` -/

/-- An expression contains no `.const` constructors. -/
def NoConst : VExpr → Prop
  | .bvar _ | .sort _ => True
  | .const _ _ => False
  | .app f a | .lam f a | .forallE f a => NoConst f ∧ NoConst a

theorem NoConst.liftN : ∀ {e : VExpr} {n k : Nat}, NoConst e → NoConst (e.liftN n k)
  | .bvar _, _, _, _ => trivial
  | .sort _, _, _, _ => trivial
  | .const _ _, _, _, h => False.elim h
  | .app _ _, _, _, ⟨h1, h2⟩ => ⟨h1.liftN, h2.liftN⟩
  | .lam _ _, _, _, ⟨h1, h2⟩ => ⟨h1.liftN, h2.liftN⟩
  | .forallE _ _, _, _, ⟨h1, h2⟩ => ⟨h1.liftN, h2.liftN⟩

theorem NoConst.inst : ∀ {e a : VExpr} {k : Nat}, NoConst e → NoConst a → NoConst (e.inst a k)
  | .bvar i, a, k, _, ha => by
      unfold VExpr.inst VExpr.instVar
      split
      · trivial
      · split
        · exact ha.liftN
        · trivial
  | .sort _, _, _, _, _ => trivial
  | .const _ _, _, _, h, _ => False.elim h
  | .app _ _, _, _, ⟨h1, h2⟩, ha => ⟨h1.inst ha, h2.inst ha⟩
  | .lam _ _, _, _, ⟨h1, h2⟩, ha => ⟨h1.inst ha, h2.inst ha⟩
  | .forallE _ _, _, _, ⟨h1, h2⟩, ha => ⟨h1.inst ha, h2.inst ha⟩

theorem NoConst.lookup : ∀ {Γ : List VExpr} {i : Nat} {A : VExpr},
    (∀ T ∈ Γ, NoConst T) → Lookup Γ i A → NoConst A
  | _ :: _, _, _, hΓ, .zero => (hΓ _ List.mem_cons_self).liftN
  | _ :: _, _, _, hΓ, .succ hlk =>
      (NoConst.lookup (fun T hT => hΓ T (List.mem_cons_of_mem _ hT)) hlk).liftN

/-- **Unconditional syntactic invariant**: in the empty environment `VEnv.empty`, every
`IsDefEq` judgment from a constant-free context has constant-free `e₁`, `e₂`, and `A`.
Requires zero model-theoretic assumptions beyond standard Lean axioms. -/
theorem empty_isDefEq_noConst {U : Nat} {Γ : List VExpr} {e₁ e₂ A : VExpr}
    (h : VEnv.empty.IsDefEq U Γ e₁ e₂ A) (hΓ : ∀ T ∈ Γ, NoConst T) :
    NoConst e₁ ∧ NoConst e₂ ∧ NoConst A := by
  induction h with
  | bvar hlk => exact ⟨trivial, trivial, NoConst.lookup hΓ hlk⟩
  | symm _ ih =>
      obtain ⟨h1, h2, hA⟩ := ih hΓ
      exact ⟨h2, h1, hA⟩
  | trans _ _ ih1 ih2 =>
      obtain ⟨h1, _, hA⟩ := ih1 hΓ
      obtain ⟨_, h3, _⟩ := ih2 hΓ
      exact ⟨h1, h3, hA⟩
  | sortDF _ _ _ => exact ⟨trivial, trivial, trivial⟩
  | constDF hc _ _ _ _ => cases hc
  | appDF _ _ ih1 ih2 =>
      obtain ⟨hf1, hf2, ⟨_, hB⟩⟩ := ih1 hΓ
      obtain ⟨ha1, ha2, _⟩ := ih2 hΓ
      exact ⟨⟨hf1, ha1⟩, ⟨hf2, ha2⟩, hB.inst ha1⟩
  | lamDF _ _ ih1 ih2 =>
      obtain ⟨hA1, hA2, _⟩ := ih1 hΓ
      obtain ⟨hb1, hb2, hB⟩ := ih2 fun T hT =>
        (List.mem_cons.mp hT).elim (fun hEq => hEq ▸ hA1) (hΓ T)
      exact ⟨⟨hA1, hb1⟩, ⟨hA2, hb2⟩, ⟨hA1, hB⟩⟩
  | forallEDF _ _ ih1 ih2 =>
      obtain ⟨hA1, hA2, _⟩ := ih1 hΓ
      obtain ⟨hB1, hB2, _⟩ := ih2 fun T hT =>
        (List.mem_cons.mp hT).elim (fun hEq => hEq ▸ hA1) (hΓ T)
      exact ⟨⟨hA1, hB1⟩, ⟨hA2, hB2⟩, trivial⟩
  | defeqDF _ _ ih1 ih2 =>
      obtain ⟨_, hB, _⟩ := ih1 hΓ
      obtain ⟨h1, h2, _⟩ := ih2 hΓ
      exact ⟨h1, h2, hB⟩
  | beta _ _ ih1 ih2 =>
      obtain ⟨ha, _, hA⟩ := ih2 hΓ
      obtain ⟨he, _, hB⟩ := ih1 fun T hT =>
        (List.mem_cons.mp hT).elim (fun hEq => hEq ▸ hA) (hΓ T)
      exact ⟨⟨⟨hA, he⟩, ha⟩, he.inst ha, hB.inst ha⟩
  | eta _ ih =>
      obtain ⟨he, _, ⟨hA, hB⟩⟩ := ih hΓ
      exact ⟨⟨hA, ⟨he.liftN, trivial⟩⟩, he, ⟨hA, hB⟩⟩
  | proofIrrel _ _ _ ih1 ih2 ih3 =>
      obtain ⟨hp, _, _⟩ := ih1 hΓ
      obtain ⟨hh, _, _⟩ := ih2 hΓ
      obtain ⟨hk, _, _⟩ := ih3 hΓ
      exact ⟨hh, hk, hp⟩
  | extra hdf _ _ => exact False.elim hdf

theorem empty_const_unprovable (U : Nat) (c : Lean.Name) (ls : List VLevel) (r A : VExpr) :
    ¬ VEnv.empty.IsDefEq U [] (.const c ls) r A := by
  intro h
  exact (empty_isDefEq_noConst h (fun _ hm => False.elim (List.not_mem_nil hm))).1

private theorem empty_envClosed : LeanCore.EnvClosed VEnv.empty :=
  ⟨fun _ _ h => (nomatch h), fun _ h => False.elim h⟩

theorem mem_nil_elim {α : Type} {P : Prop} {x : α} (h : x ∈ ([] : List α)) : P :=
  False.elim (List.not_mem_nil h)

/-! ## Section 7: Positive Controls (P1–P3) -/

/-- Exact `pImpliesP` declaration from Arena tutorial `013_thmProof`. -/
def pImpliesPType : VExpr := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))
def pImpliesPVal : VExpr := .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))
def pImpliesPName : Lean.Name := .str .anonymous "pImpliesP"
def pImpliesPCI : VConstant := ⟨0, pImpliesPType⟩

theorem pImpliesPType_closed : pImpliesPType.ClosedN 0 := by simp [pImpliesPType, VExpr.ClosedN]
theorem pImpliesPVal_closed : pImpliesPVal.ClosedN 0 := by simp [pImpliesPVal, VExpr.ClosedN]

/-- Exact `thmProof` declaration from Arena tutorial `013_thmProof`. -/
def thmProofName : Lean.Name := .str .anonymous "thmProof"
def thmProofVal : VExpr := .const pImpliesPName []
def thmProofType : VExpr := pImpliesPType

theorem thmProofVal_closed : thmProofVal.ClosedN 0 := by simp [thmProofVal, VExpr.ClosedN]

def pImpliesPDeriv :
    LeanHypothetical.Derives (envOfHistory []) 0 (leanSeq [] (eqJ pImpliesPVal pImpliesPVal pImpliesPType)) :=
  LeanHypothetical.lamD
    (LeanHypothetical.sortEqD
      (LeanHypothetical.levelD (l := .zero) (l' := .zero) (show VLevel.WF 0 .zero from trivial)
        (show VLevel.WF 0 .zero from trivial) rfl))
    (LeanHypothetical.lamD
      (LeanHypothetical.varD (Γ := [.sort .zero]) (i := 0) (A := .sort .zero) .here)
      (LeanHypothetical.varD (Γ := [.bvar 0, .sort .zero]) (i := 0) (A := .bvar 1) .here))

def thmProofHist : List (Lean.Name × VConstant) := [(pImpliesPName, pImpliesPCI)]
def thmProofFacts : List Preterm := [declarationApart pImpliesPName pImpliesPCI]

theorem thmProofHist_closed : ∀ p ∈ thmProofHist, p.2.type.ClosedN 0 := by
  intro p hp
  simp only [thmProofHist, List.mem_singleton] at hp
  subst hp
  exact pImpliesPType_closed

theorem thmProofFacts_worldHypReady : ∀ f ∈ thmProofFacts, WorldHypReady (pubCtx 2) f := by
  intro f hf
  simp only [thmProofFacts, List.mem_singleton] at hf
  subst hf
  exact worldHypReady_013_pImpliesP (pubCtx_world_typed 2)
    (hasType_encodeName pImpliesPName) (hasType_num 0) rfl rfl (by decide)

theorem thmProof_checkWorldFacts :
    ArenaReconstruct.checkWorldFacts thmProofHist thmProofFacts = true := by
  simp [checkWorldFacts, checkWorldFact, thmProofHist, thmProofFacts, envOfHistory,
    pImpliesPName, pImpliesPCI, pImpliesPType]

def thmProofDeriv :
    LeanHypothetical.Derives (envOfHistory thmProofHist) 0
      (leanSeq [] (eqJ thmProofVal thmProofVal thmProofType)) := by
  have hconst : (envOfHistory thmProofHist).constants pImpliesPName = some pImpliesPCI := by
    simp [envOfHistory, thmProofHist, pImpliesPName]
  have hcl : LeanCore.EnvClosed (envOfHistory thmProofHist) := envClosed_of_history thmProofHist_closed
  exact LeanHypothetical.constD (U := 0) (n := 0) (H := LeanHypothetical.hyps []) hcl hconst
    (ls := []) (ls' := []) (fun _ => mem_nil_elim) (fun _ => mem_nil_elim) rfl .nil

theorem pImpliesPDeriv_allCited : AllCitedInFacts [] pImpliesPDeriv :=
  allCited_lamD
    (allCited_sortEqD (allCited_levelD (l := .zero) (l' := .zero)
      (show VLevel.WF 0 .zero from trivial) (show VLevel.WF 0 .zero from trivial) rfl))
    (allCited_lamD (allCited_varD _) (allCited_varD _))

theorem thmProofDeriv_allCited : AllCitedInFacts thmProofFacts thmProofDeriv := by
  unfold thmProofDeriv; exact List.mem_cons_self

private theorem exists_compiled_check_eq_true
    {env : VEnv} {U base : Nat} {hs : List Preterm}
    (hready : ∀ f ∈ hs, WorldHypReady (pubCtx base) f)
    {l r A : VExpr}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : binderCount l ≤ base) (hbr : binderCount r ≤ base) (hbA : binderCount A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq [] (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    ∃ pf numDummies,
      Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature (pubCtx (base + numDummies)) hs pf
        (judgmentApart U l r A) = true := by
  have hchk := LeanToMM0TMap.compileViaTMap_check_eq_true hready hl hr hA hbl hbr hbA deriv hAll
  generalize LeanToMM0TMap.compileViaTMapDummies hready hl hr hA hbl hbr hbA deriv hAll = res at hchk
  rcases res with ⟨pf, numDummies⟩
  exact ⟨pf, numDummies, hchk⟩

/-- **Control P1a (`013_thmProof`, `pImpliesP`)**: compiles `pImpliesP` via `compileViaTMapDummies`
and reflects the kernel-checked `ProofWitness` back through `shipped_proofWitness_trust_theorem`
to `VEnv.empty.IsDefEq` and authored `LeanLogicSource.derives`. -/
theorem ctrlP1_013_pImpliesP_roundtrip :
    ∃ pf numDummies,
      Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature (pubCtx (2 + numDummies)) [] pf
        (judgmentApart 0 pImpliesPVal pImpliesPVal pImpliesPType) = true ∧
      (envOfHistory []).IsDefEq 0 [] pImpliesPVal pImpliesPVal pImpliesPType ∧
      LeanLogicSource.derives (envOfHistory []) 0 LeanLogicSource.source
        (leanSeq [] (eqJ pImpliesPVal pImpliesPVal pImpliesPType)) := by
  obtain ⟨pf, numDummies, hchk⟩ := exists_compiled_check_eq_true
    (env := envOfHistory []) (U := 0) (base := 2) (hs := [])
    (fun _ => mem_nil_elim)
    pImpliesPVal_closed pImpliesPVal_closed pImpliesPType_closed
    (by decide) (by decide) (by decide) pImpliesPDeriv pImpliesPDeriv_allCited
  obtain ⟨_, hdef, hsrc⟩ := shipped_proofWitness_trust_theorem (hist := []) (fun _ => mem_nil_elim)
    pImpliesPVal_closed pImpliesPVal_closed pImpliesPType_closed
    (by decide) (by decide) (by decide) (fun _ => mem_nil_elim) rfl hchk
  exact ⟨pf, numDummies, hchk, hdef, hsrc⟩

/-- **Control P1b (`013_thmProof`, `thmProof`)**: compiles `thmProof` citing `pImpliesP` via
`compileViaTMapDummies`, verifies `checkWorldFacts thmProofHist thmProofFacts = true`, and
reflects back through `shipped_proofWitness_trust_theorem`. -/
theorem ctrlP1_013_thmProof_roundtrip :
    ∃ pf numDummies,
      ArenaReconstruct.checkWorldFacts thmProofHist thmProofFacts = true ∧
      Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature (pubCtx (2 + numDummies)) thmProofFacts pf
        (judgmentApart 0 thmProofVal thmProofVal thmProofType) = true ∧
      (envOfHistory thmProofHist).IsDefEq 0 [] thmProofVal thmProofVal thmProofType ∧
      LeanLogicSource.derives (envOfHistory thmProofHist) 0 LeanLogicSource.source
        (leanSeq [] (eqJ thmProofVal thmProofVal thmProofType)) := by
  obtain ⟨pf, numDummies, hchk⟩ := exists_compiled_check_eq_true
    (env := envOfHistory thmProofHist) (U := 0) (base := 2) (hs := thmProofFacts)
    thmProofFacts_worldHypReady
    thmProofVal_closed thmProofVal_closed pImpliesPType_closed
    (by decide) (by decide) (by decide) thmProofDeriv thmProofDeriv_allCited
  obtain ⟨_, hdef, hsrc⟩ := shipped_proofWitness_trust_theorem thmProofHist_closed
    thmProofVal_closed thmProofVal_closed pImpliesPType_closed
    (by decide) (by decide) (by decide) thmProofFacts_worldHypReady thmProof_checkWorldFacts hchk
  exact ⟨pf, numDummies, thmProof_checkWorldFacts, hchk, hdef, hsrc⟩

/-- **Control P1c (`013_thmProof`, `pImpliesP__prop` formation round-trip)**:
compiles the Prop-formation derivation `pImpliesPType : Prop` via `compileViaTMapDummies`
and reflects the kernel-checked `ProofWitness` back through `shipped_proofWitness_trust_theorem`
to `(envOfHistory []).IsDefEq` and authored `LeanLogicSource.derives`. -/
theorem ctrlP1_013_formation_roundtrip :
    ∃ pf numDummies,
      Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature (pubCtx (2 + numDummies)) [] pf
        (judgmentApart 0 pImpliesPType pImpliesPType (.sort .zero)) = true ∧
      (envOfHistory []).IsDefEq 0 [] pImpliesPType pImpliesPType (.sort .zero) ∧
      LeanLogicSource.derives (envOfHistory []) 0 LeanLogicSource.source
        (leanSeq [] (eqJ pImpliesPType pImpliesPType (.sort .zero))) := by
  let dProp : LeanHypothetical.Derives (envOfHistory []) 0
      (leanSeq [] (eqJ (.sort .zero) (.sort .zero) (.sort (.succ .zero)))) :=
    LeanHypothetical.sortEqD (LeanHypothetical.levelD
      (l := .zero) (l' := .zero) (show VLevel.WF 0 .zero from trivial)
      (show VLevel.WF 0 .zero from trivial) rfl)
  let hvarP1 : Mettapedia.TypeTheory.TelescopeJudgment.Var
      (LeanHypothetical.hyps [.bvar 0, .sort .zero])
      (LeanHypothetical.lookupJ (.bvar 1) (.sort .zero)) :=
    .there (Mettapedia.TypeTheory.TelescopeJudgment.Var.transport rfl
      (by rw [LeanHypothetical.act_lookupJ, LeanHypothetical.lift_eq]; rfl)
      ((Mettapedia.TypeTheory.TelescopeJudgment.Var.here).map
        (Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.actJ
          LeanHypothetical.model LeanHypothetical.leanDecls (· + 1))))
  have heqvImax : VLevel.imax (.succ .zero) (VLevel.imax .zero .zero) ≈ .zero := by
    rw [VLevel.equiv_def]
    intro ls
    simp [VLevel.eval, Lean.Nat.imax]
  let dForm : LeanHypothetical.Derives (envOfHistory []) 0
      (leanSeq [] (eqJ pImpliesPType pImpliesPType (.sort .zero))) :=
    LeanHypothetical.convD
      (LeanHypothetical.sortEqD (LeanHypothetical.levelD
        (l := VLevel.imax (.succ .zero) (VLevel.imax .zero .zero)) (l' := .zero)
        (show (VLevel.imax (.succ .zero) (VLevel.imax .zero .zero)).WF 0 from ⟨trivial, ⟨trivial, trivial⟩⟩)
        (show VLevel.WF 0 .zero from trivial) heqvImax))
      (LeanHypothetical.piD dProp
        (LeanHypothetical.piD
          (LeanHypothetical.varD (Γ := [.sort .zero]) (i := 0) (A := .sort .zero) .here)
          (LeanHypothetical.varD (Γ := [.bvar 0, .sort .zero]) (i := 1) (A := .sort .zero) hvarP1)))
  have hAll : AllCitedInFacts [] dForm :=
    allCited_convD (allCited_sortEqD (allCited_levelD _ _ _))
      (allCited_piD (allCited_sortEqD (allCited_levelD _ _ _))
        (allCited_piD (allCited_varD _) (allCited_varD _)))
  obtain ⟨pf, numDummies, hchk⟩ := exists_compiled_check_eq_true
    (env := envOfHistory []) (U := 0) (base := 2) (hs := [])
    (fun _ => mem_nil_elim)
    pImpliesPType_closed pImpliesPType_closed (show (VExpr.sort .zero).ClosedN 0 from trivial)
    (by decide) (by decide) (Nat.zero_le _) dForm hAll
  obtain ⟨_, hdef, hsrc⟩ := shipped_proofWitness_trust_theorem (hist := []) (fun _ => mem_nil_elim)
    pImpliesPType_closed pImpliesPType_closed (show (VExpr.sort .zero).ClosedN 0 from trivial)
    (by decide) (by decide) (Nat.zero_le _) (fun _ => mem_nil_elim) rfl hchk
  exact ⟨pf, numDummies, hchk, hdef, hsrc⟩

/-- **Control P2a (Universe `byCases`/`fork`/`leaf` round-trip)**:
`Sort (max 1 u) ≡ Sort (max u 1) : Sort (succ (max 1 u))` at `U = 1` compiles through
`compileViaTMap` (exercising `byCases`/`fork`/`leaf` on parameter `0`) and reflects back to
`VEnv.empty.IsDefEq`. -/
theorem ctrlP2_universe_byCases_roundtrip :
    let l1 : VLevel := .max (.succ .zero) (.param 0)
    let l2 : VLevel := .max (.param 0) (.succ .zero)
    ∃ pf numDummies,
      Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature (pubCtx numDummies) [] pf
        (judgmentApart 1 (.sort l1) (.sort l2) (.sort (.succ l1))) = true ∧
      VEnv.empty.IsDefEq 1 [] (.sort l1) (.sort l2) (.sort (.succ l1)) := by
  let l1 : VLevel := .max (.succ .zero) (.param 0)
  let l2 : VLevel := .max (.param 0) (.succ .zero)
  have heqv : l1 ≈ l2 := by
    rw [VLevel.equiv_def]
    intro ls
    simp [l1, l2, VLevel.eval, Nat.max_comm]
  let d : LeanHypothetical.Derives VEnv.empty 1
      (leanSeq [] (eqJ (.sort l1) (.sort l2) (.sort (.succ l1)))) :=
    LeanHypothetical.sortEqD (LeanHypothetical.levelD
      (show l1.WF 1 from ⟨trivial, Nat.zero_lt_one⟩)
      (show l2.WF 1 from ⟨Nat.zero_lt_one, trivial⟩) heqv)
  have hAll : AllCitedInFacts [] d := allCited_sortEqD (allCited_levelD _ _ heqv)
  obtain ⟨pf, numDummies, hchk⟩ := exists_compiled_check_eq_true
    (env := VEnv.empty) (U := 1) (base := 0) (hs := []) (fun _ => mem_nil_elim)
    (show (VExpr.sort l1).ClosedN 0 from trivial)
    (show (VExpr.sort l2).ClosedN 0 from trivial)
    (show (VExpr.sort (.succ l1)).ClosedN 0 from trivial)
    (by decide) (by decide) (by decide) d hAll
  obtain ⟨hdef, _⟩ := mm0_checks_judgmentApart_sound empty_envClosed (fun _ => mem_nil_elim)
    (fun _ => mem_nil_elim)
    (show (VExpr.sort l1).ClosedN 0 from trivial)
    (show (VExpr.sort l2).ClosedN 0 from trivial)
    (show (VExpr.sort (.succ l1)).ClosedN 0 from trivial)
    (by decide) (by decide) (by decide) hchk
  exact ⟨pf, numDummies, by simpa using hchk, hdef⟩

/-- **Control P2b (Higher-order `beta` reduction round-trip)**:
`(fun (p : Prop) => p) (∀ q : Prop, q → q) ≡ (∀ q : Prop, q → q) : Prop` compiles via
`compileViaTMap` (exercising `lamEq`, `piEq`, `beta`, `subst`) and reflects back to
`VEnv.empty.IsDefEq`. -/
theorem ctrlP2_ho_beta_roundtrip :
    let idProp : VExpr := .lam (.sort .zero) (.bvar 0)
    let lhs : VExpr := .app idProp pImpliesPType
    ∃ pf numDummies,
      Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature (pubCtx (3 + numDummies)) [] pf
        (judgmentApart 0 lhs pImpliesPType (.sort .zero)) = true ∧
      VEnv.empty.IsDefEq 0 [] lhs pImpliesPType (.sort .zero) := by
  let idProp : VExpr := .lam (.sort .zero) (.bvar 0)
  let lhs : VExpr := .app idProp pImpliesPType
  let dProp : LeanHypothetical.Derives VEnv.empty 0
      (leanSeq [] (eqJ (.sort .zero) (.sort .zero) (.sort (.succ .zero)))) :=
    LeanHypothetical.sortEqD (LeanHypothetical.levelD
      (l := .zero) (l' := .zero) (show VLevel.WF 0 .zero from trivial)
      (show VLevel.WF 0 .zero from trivial) rfl)
  let hvarP1 : Mettapedia.TypeTheory.TelescopeJudgment.Var
      (LeanHypothetical.hyps [.bvar 0, .sort .zero])
      (LeanHypothetical.lookupJ (.bvar 1) (.sort .zero)) :=
    .there (Mettapedia.TypeTheory.TelescopeJudgment.Var.transport rfl
      (by rw [LeanHypothetical.act_lookupJ, LeanHypothetical.lift_eq]; rfl)
      ((Mettapedia.TypeTheory.TelescopeJudgment.Var.here).map
        (Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.actJ
          LeanHypothetical.model LeanHypothetical.leanDecls (· + 1))))
  have heqvImax : VLevel.imax (.succ .zero) (VLevel.imax .zero .zero) ≈ .zero := by
    rw [VLevel.equiv_def]
    intro ls
    simp [VLevel.eval, Lean.Nat.imax]
  let dPImpliesP : LeanHypothetical.Derives VEnv.empty 0
      (leanSeq [] (eqJ pImpliesPType pImpliesPType (.sort .zero))) :=
    LeanHypothetical.convD
      (LeanHypothetical.sortEqD (LeanHypothetical.levelD
        (l := VLevel.imax (.succ .zero) (VLevel.imax .zero .zero)) (l' := .zero)
        (show (VLevel.imax (.succ .zero) (VLevel.imax .zero .zero)).WF 0 from ⟨trivial, ⟨trivial, trivial⟩⟩)
        (show VLevel.WF 0 .zero from trivial) heqvImax))
      (LeanHypothetical.piD dProp
        (LeanHypothetical.piD
          (LeanHypothetical.varD (Γ := [.sort .zero]) (i := 0) (A := .sort .zero) .here)
          (LeanHypothetical.varD (Γ := [.bvar 0, .sort .zero]) (i := 1) (A := .sort .zero) hvarP1)))
  let dBeta : LeanHypothetical.Derives VEnv.empty 0
      (leanSeq [] (eqJ lhs pImpliesPType (.sort .zero))) :=
    LeanHypothetical.betaD
      (LeanHypothetical.varD (Γ := [.sort .zero]) (i := 0) (A := .sort .zero) .here)
      dPImpliesP
  have hAll : AllCitedInFacts [] dBeta :=
    allCited_betaD (allCited_varD _)
      (allCited_convD (allCited_sortEqD (allCited_levelD _ _ _))
        (allCited_piD (allCited_sortEqD (allCited_levelD _ _ _))
          (allCited_piD (allCited_varD _) (allCited_varD _))))
  have hclLhs : lhs.ClosedN 0 := by simp [lhs, idProp, pImpliesPType, VExpr.ClosedN]
  have hclZero : (VExpr.sort .zero).ClosedN 0 := trivial
  obtain ⟨pf, numDummies, hchk⟩ := exists_compiled_check_eq_true
    (env := VEnv.empty) (U := 0) (base := 3) (hs := []) (fun _ => mem_nil_elim)
    hclLhs pImpliesPType_closed hclZero (by decide) (by decide) (by decide) dBeta hAll
  obtain ⟨hdef, _⟩ := mm0_checks_judgmentApart_sound empty_envClosed (fun _ => mem_nil_elim)
    (fun _ => mem_nil_elim) hclLhs pImpliesPType_closed hclZero
    (by decide) (by decide) (by decide) hchk
  exact ⟨pf, numDummies, hchk, hdef⟩

/-- **Control P3 (Conservativity IFF instantiated on `013_thmProof`)**:
both `pImpliesP` (empty facts) and `thmProof` (citing `pImpliesP`) instantiate the full 5-way
`lean_mm0_conservativity_iff`. -/
theorem ctrlP3_013_conservativity_iff :
    (GSLTQuotient.Literal leanAlphaTheory (pubCtx 2) []
        (judgmentApart 0 pImpliesPVal pImpliesPVal pImpliesPType) ↔
      LeanLogicSource.derives (LeanToMM0TMap.envCited (envOfHistory []) []) 0
        LeanLogicSource.source (leanSeq [] (eqJ pImpliesPVal pImpliesPVal pImpliesPType))) ∧
    (GSLTQuotient.Literal leanAlphaTheory (pubCtx 2) thmProofFacts
        (judgmentApart 0 thmProofVal thmProofVal thmProofType) ↔
      LeanLogicSource.derives (LeanToMM0TMap.envCited (envOfHistory thmProofHist) thmProofFacts) 0
        LeanLogicSource.source (leanSeq [] (eqJ thmProofVal thmProofVal thmProofType))) := by
  have h1 := lean_mm0_conservativity_iff
    (env := envOfHistory []) (U := 0) (base := 2) (hs := [])
    (envClosed_of_history (fun _ hm => nomatch hm)) (fun _ hm => nomatch hm) (fun _ hm => nomatch hm)
    pImpliesPVal_closed pImpliesPVal_closed pImpliesPType_closed
    (by decide) (by decide) (by decide)
  have h2 := lean_mm0_conservativity_iff
    (env := envOfHistory thmProofHist) (U := 0) (base := 2) (hs := thmProofFacts)
    (envClosed_of_history thmProofHist_closed)
    (checkWorldFacts_licensed_apart thmProof_checkWorldFacts)
    thmProofFacts_worldHypReady
    thmProofVal_closed thmProofVal_closed pImpliesPType_closed
    (by decide) (by decide) (by decide)
  exact ⟨h1.1.trans (h1.2.1.trans (h1.2.2.1.trans h1.2.2.2)),
         h2.1.trans (h2.2.1.trans (h2.2.2.1.trans h2.2.2.2))⟩

/-! ## Section 8: Negative Controls (N1–N5) -/

def forgedConstName : Lean.Name := .str .anonymous "forgedConst"
def forgedConstCI : VConstant := ⟨0, .sort .zero⟩
def forgedConstExpr : VExpr := .const forgedConstName []
def forgedConstFact : Preterm := declarationApart forgedConstName forgedConstCI

/-- **Control N1 (Forged `has` refused unconditionally)**:
1. `forgedConstFact` is neither licensed in `VEnv.empty` nor accepted by `checkWorldFacts []`.
2. In `VEnv.empty`, `forgedConst : Prop` is unconditionally unprovable (`empty_const_unprovable`).
3. Consequently, no `Literal`, `Modulo`, or `ProofWitness` derivation in `leanAlphaTheory` under
   empty world facts can prove `judgmentApart 0 forgedConstExpr forgedConstExpr (.sort .zero)`. -/
theorem ctrlN1_forged_has_refused :
    ¬ LicensedApart VEnv.empty [forgedConstFact] ∧
    ArenaReconstruct.checkWorldFacts [] [forgedConstFact] = false ∧
    ¬ VEnv.empty.IsDefEq 0 [] forgedConstExpr forgedConstExpr (.sort .zero) ∧
    ¬ GSLTQuotient.Literal leanAlphaTheory (pubCtx 0) []
        (judgmentApart 0 forgedConstExpr forgedConstExpr (.sort .zero)) ∧
    ¬ GSLTQuotient.Modulo leanAlphaTheory (pubCtx 0) []
        (judgmentApart 0 forgedConstExpr forgedConstExpr (.sort .zero)) ∧
    ∀ numDummies pf,
      Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature (pubCtx numDummies) [] pf
        (judgmentApart 0 forgedConstExpr forgedConstExpr (.sort .zero)) = false := by
  have hnoDef : ¬ VEnv.empty.IsDefEq 0 [] forgedConstExpr forgedConstExpr (.sort .zero) :=
    empty_const_unprovable 0 forgedConstName [] forgedConstExpr (.sort .zero)
  have hclC : forgedConstExpr.ClosedN 0 := by simp [forgedConstExpr, VExpr.ClosedN]
  have hclZ : (VExpr.sort .zero).ClosedN 0 := by simp [VExpr.ClosedN]
  refine ⟨?_, rfl, hnoDef, ?_, ?_, ?_⟩
  · intro hlic
    rcases hlic forgedConstFact List.mem_cons_self with ⟨_, _, hc, _⟩ | ⟨_, hdf, _⟩
    · cases hc
    · exact False.elim hdf
  · intro hlit
    exact hnoDef (mm0_literal_judgmentApart_sound empty_envClosed (fun _ => mem_nil_elim)
      (fun _ => mem_nil_elim) hclC hclC hclZ (by decide) (by decide) (by decide) hlit).1
  · intro hmod
    exact hnoDef (mm0_modulo_judgmentApart_sound empty_envClosed (fun _ => mem_nil_elim)
      (fun _ => mem_nil_elim) hclC hclC hclZ hmod).1
  · intro numDummies pf
    cases hchk : Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature (pubCtx numDummies) [] pf
        (judgmentApart 0 forgedConstExpr forgedConstExpr (.sort .zero)) with
    | false => rfl
    | true =>
        have hchk' : Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
            leanAlphaTheory.theoremSignature (pubCtx (0 + numDummies)) [] pf
            (judgmentApart 0 forgedConstExpr forgedConstExpr (.sort .zero)) = true := by
          simpa using hchk
        exact False.elim (hnoDef (mm0_checks_judgmentApart_sound empty_envClosed
          (fun _ => mem_nil_elim) (fun _ => mem_nil_elim)
          hclC hclC hclZ (by decide) (by decide) (by decide) hchk').1)

def forgedDefEq : VDefEq := ⟨0, forgedConstExpr, .sort .zero, .sort (.succ .zero)⟩
def forgedSortDefEq : VDefEq := ⟨0, .sort .zero, .sort (.succ .zero), .sort (.succ .zero)⟩

/-- **Control N2 (Forged `equation` refused unconditionally)**:
neither `equationApart forgedDefEq` nor `equationApart forgedSortDefEq` is licensed in
`VEnv.empty`, and `forgedDefEq` is unconditionally unprovable in `VEnv.empty` and across
`Literal`, `Modulo`, and every `ProofWitness`. -/
theorem ctrlN2_forged_equation_refused :
    ¬ LicensedApart VEnv.empty [equationApart forgedDefEq] ∧
    ¬ LicensedApart VEnv.empty [equationApart forgedSortDefEq] ∧
    ¬ VEnv.empty.IsDefEq 0 [] forgedDefEq.lhs forgedDefEq.rhs forgedDefEq.type ∧
    ¬ GSLTQuotient.Modulo leanAlphaTheory (pubCtx 0) []
        (judgmentApart 0 forgedDefEq.lhs forgedDefEq.rhs forgedDefEq.type) ∧
    ∀ numDummies pf,
      Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature (pubCtx numDummies) [] pf
        (judgmentApart 0 forgedDefEq.lhs forgedDefEq.rhs forgedDefEq.type) = false := by
  have hnoDef : ¬ VEnv.empty.IsDefEq 0 [] forgedDefEq.lhs forgedDefEq.rhs forgedDefEq.type :=
    empty_const_unprovable 0 forgedConstName [] (.sort .zero) (.sort (.succ .zero))
  have hclL : forgedDefEq.lhs.ClosedN 0 := by simp [forgedDefEq, forgedConstExpr, VExpr.ClosedN]
  have hclR : forgedDefEq.rhs.ClosedN 0 := by simp [forgedDefEq, VExpr.ClosedN]
  have hclT : forgedDefEq.type.ClosedN 0 := by simp [forgedDefEq, VExpr.ClosedN]
  refine ⟨?_, ?_, hnoDef, ?_, ?_⟩
  · intro hlic
    rcases hlic _ List.mem_cons_self with ⟨_, _, hc, _⟩ | ⟨_, hdf, _⟩
    · cases hc
    · exact False.elim hdf
  · intro hlic
    rcases hlic _ List.mem_cons_self with ⟨_, _, hc, _⟩ | ⟨_, hdf, _⟩
    · cases hc
    · exact False.elim hdf
  · intro hmod
    exact hnoDef (mm0_modulo_judgmentApart_sound empty_envClosed (fun _ => mem_nil_elim)
      (fun _ => mem_nil_elim) hclL hclR hclT hmod).1
  · intro numDummies pf
    cases hchk : Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature (pubCtx numDummies) [] pf
        (judgmentApart 0 forgedDefEq.lhs forgedDefEq.rhs forgedDefEq.type) with
    | false => rfl
    | true =>
        have hchk' : Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
            leanAlphaTheory.theoremSignature (pubCtx (0 + numDummies)) [] pf
            (judgmentApart 0 forgedDefEq.lhs forgedDefEq.rhs forgedDefEq.type) = true := by
          simpa using hchk
        exact False.elim (hnoDef (mm0_checks_judgmentApart_sound empty_envClosed
          (fun _ => mem_nil_elim) (fun _ => mem_nil_elim)
          hclL hclR hclT (by decide) (by decide) (by decide) hchk').1)

/-! ### Control N3: Mutated byte-certified `.mm0` table breaks soundness unconditionally -/

set_option maxRecDepth 200000 in
#mm0_mutated_unsound_bundle "../../../../../../metta/mm0/lean/core.mm0" "../../../../../../metta/mm0/lean/alpha.mm0"

set_option maxRecDepth 200000 in
theorem mutatedUnsoundTheory_verified_isSome :
    (specVerifyBytes? mutatedUnsoundBytes mutatedUnsoundDecls).isSome = true := by
  decide +kernel

theorem mutatedUnsoundTheory_verified :
    specVerifyBytes? mutatedUnsoundBytes mutatedUnsoundDecls = some mutatedUnsoundTheory :=
  specVerifyBytes?_eq_applyDecls mutatedUnsoundTheory_verified_isSome

theorem mutatedUnsoundTheory_meaning :
    ∃ entries,
      SpecFileMeaning mutatedUnsoundBytes entries ∧
      (∀ entries', SpecFileMeaning mutatedUnsoundBytes entries' → entries' = entries) ∧
      Kernel.SpecificationAdmission.verify? entries mutatedUnsoundDecls = some mutatedUnsoundTheory ∧
      Kernel.Theory.WellFormed mutatedUnsoundTheory := by
  obtain ⟨entries, hmean, huniq, hver, _, hwf, _⟩ :=
    specVerifyBytes?_sound mutatedUnsoundTheory_verified
  exact ⟨entries, hmean, huniq, hver, hwf⟩

private theorem mutatedUnsound_bytes_ne : mutatedUnsoundBytes ≠ leanAlphaBytes := by
  intro h
  have hlen : mutatedUnsoundBytes.length = leanAlphaBytes.length := congrArg List.length h
  have hne : mutatedUnsoundBytes.length ≠ leanAlphaBytes.length := by decide +kernel
  exact hne hlen

set_option maxRecDepth 200000 in
private theorem mutatedUnsound_sigs :
    (mutatedUnsoundTheory.theoremSignature 82 = some
      ⟨[.regular worldSortIdx ∅, .regular scopeSortIdx ∅], [],
        mkEq (.var 0) (.term 0) (.var 1)
          (mkConst (.term 5) (.term 13))
          (mkConst (.term 5) (.term 13))
          (mkUniv (.term 8))⟩) ∧
    (leanAlphaTheory.theoremSignature 82 = none) ∧
    (mutatedUnsoundTheory.termSignature 15 = some ⟨[], scopeSortIdx, ∅⟩) := by
  decide +kernel

private theorem mutatedUnsound_theories_ne : mutatedUnsoundTheory ≠ leanAlphaTheory := by
  intro h
  have h82 : mutatedUnsoundTheory.theoremSignature 82 = leanAlphaTheory.theoremSignature 82 :=
    congrArg (fun T => T.theoremSignature 82) h
  rw [mutatedUnsound_sigs.1, mutatedUnsound_sigs.2.1] at h82
  cases h82

/-- **Control N3 (Mutated byte-certified `.mm0` axiom breaks soundness unconditionally)**:
appending `axiom badConst (E: world) (G: scope): $ eq E zero G (constant anon nil) (constant anon nil) (univ base) $;`
in memory yields a distinct byte-certified `mutatedUnsoundTheory` that literally derives
`judgmentApart 0 (.const .anonymous []) (.const .anonymous []) (.sort .zero)` under empty
hypotheses, whereas `VEnv.empty.IsDefEq` unconditionally refuses it — confirming that the
soundness theorem is genuinely sensitive to the exact byte-certified axiom table. -/
theorem ctrlN3_mutated_mm0_axiom_breaks_soundness :
    mutatedUnsoundBytes ≠ leanAlphaBytes ∧
    mutatedUnsoundTheory ≠ leanAlphaTheory ∧
    Kernel.Derives mutatedUnsoundTheory.termSignature mutatedUnsoundTheory.definitionSignature
      mutatedUnsoundTheory.theoremSignature (pubCtx 0) []
      (judgmentApart 0 (.const .anonymous []) (.const .anonymous []) (.sort .zero)) ∧
    ¬ VEnv.empty.IsDefEq 0 [] (.const .anonymous []) (.const .anonymous []) (.sort .zero) ∧
    ¬ GSLTQuotient.Modulo leanAlphaTheory (pubCtx 0) []
        (judgmentApart 0 (.const .anonymous []) (.const .anonymous []) (.sort .zero)) := by
  have hnoDef : ¬ VEnv.empty.IsDefEq 0 [] (.const .anonymous []) (.const .anonymous []) (.sort .zero) :=
    empty_const_unprovable 0 .anonymous [] (.const .anonymous []) (.sort .zero)
  have hderMut :
      Kernel.Derives mutatedUnsoundTheory.termSignature mutatedUnsoundTheory.definitionSignature
        mutatedUnsoundTheory.theoremSignature (pubCtx 0) []
        (judgmentApart 0 (.const .anonymous []) (.const .anonymous []) (.sort .zero)) := by
    have hE : Preterm.HasType mutatedUnsoundTheory.termSignature (pubCtx 0) (.var 0) [] worldSortIdx :=
      .var (binder := .regular worldSortIdx ∅) rfl
    have hEmpty : Preterm.HasType mutatedUnsoundTheory.termSignature (pubCtx 0) (.term 15) [] scopeSortIdx :=
      .term mutatedUnsound_sigs.2.2
    have hadm : Substitution.Admissible mutatedUnsoundTheory.termSignature
        [.regular worldSortIdx ∅, .regular scopeSortIdx ∅] (pubCtx 0) [.var 0, .term 15] := by
      refine ⟨.cons (.regular hE) (.cons (.regular hEmpty) .nil), ?_⟩
      intro entry hmem _ _ heq
      change entry ∈ [((Binder.regular worldSortIdx ∅, Preterm.var 0), 0),
        ((Binder.regular scopeSortIdx ∅, Preterm.term 15), 1)] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> cases heq
    exact .theoremApp (instantiation := ⟨[], judgmentApart 0 (.const .anonymous []) (.const .anonymous []) (.sort .zero)⟩)
      mutatedUnsound_sigs.1
      ⟨hadm, .nil, (Preterm.substitute_eq_some_iff _ _ _).mp rfl⟩ .nil
  refine ⟨mutatedUnsound_bytes_ne, mutatedUnsound_theories_ne, hderMut, hnoDef, ?_⟩
  intro hmod
  exact hnoDef (mm0_modulo_judgmentApart_sound empty_envClosed (fun _ => mem_nil_elim)
    (fun _ => mem_nil_elim)
    (show (VExpr.const .anonymous []).ClosedN 0 from trivial)
    (show (VExpr.const .anonymous []).ClosedN 0 from trivial)
    (show (VExpr.sort .zero).ClosedN 0 from trivial) hmod).1

/-! ### Control N4: Unprovable Lean judgments & `equiv 0 base (succ base)` refused across all MM0 -/

/-- **Control N4a (Unconditional `equiv 0 base (succ base)` refusal)**:
no `G_LeanAlpha []` or `DerivesAlpha` or `Literal` or `Modulo` proof can equate level `0` with
level `1`. -/
theorem ctrlN4_equiv_zero_succ_refused :
    let claim := Preterm.applyArgs (.term 32) [num 0, level .zero, level (.succ .zero)]
    ¬ GSLTQuotient.Modulo leanAlphaTheory (pubCtx 0) [] claim ∧
    ¬ GSLTQuotient.Literal leanAlphaTheory (pubCtx 0) [] claim := by
  let claim := Preterm.applyArgs (.term 32) [num 0, level .zero, level (.succ .zero)]
  have hread : ReadsTerm LeanToMM0TMap.regMap_world (LeanToMM0TMap.envPub 0) claim claimSort
      (LeanToMM0TMap.tEquiv (LeanToMM0TMap.tNum 0) (LeanToMM0TMap.tLevel .zero)
        (LeanToMM0TMap.tLevel (.succ .zero))) := by
    exact ReadsTerm.term (args := [num 0, level .zero, level (.succ .zero)])
      LeanToMM0TMap.opEquiv rfl rfl
      (ReadsArgs.cons (xs := []) (by decide) (LeanToMM0TMap.readsTerm_num _ 0)
        (ReadsArgs.cons (xs := []) (by decide) (LeanToMM0TMap.readsTerm_level _ .zero)
          (ReadsArgs.cons (xs := []) (by decide) (LeanToMM0TMap.readsTerm_level _ (.succ .zero))
            ReadsArgs.nil)))
  have hnoMod : ¬ GSLTQuotient.Modulo leanAlphaTheory (pubCtx 0) [] claim := by
    intro hmod
    have hda := modulo_iff.mp hmod
    have hholds := derivesAlpha_sound leanAlphaTheory_tableWF (LeanToMM0TMap.pubCtx_wf 0)
      (LeanToMM0TMap.pubCtxReading 0) (fun _ => mem_nil_elim) .nil (hd := claimHead) hread hda
    have hsemJ := g_leanAlpha_holds_semJudgment VEnv.empty (allExpr_exprCtx 0)
        (rm_w := LeanToMM0TMap.regMap_world) (env_w := LeanToMM0TMap.envPub 0)
        empty_envClosed (fun _ => mem_nil_elim) .nil (allExpr_exprCtx 0) hholds
    let tEquivTerm : GTerm (LeanToMM0TMap.exprCtx 0) claimSort :=
      LeanToMM0TMap.tEquiv (LeanToMM0TMap.tNum 0)
        (LeanToMM0TMap.tLevel .zero) (LeanToMM0TMap.tLevel (.succ .zero))
    have hsem : semClaimTerm VEnv.empty (freezeTerm tEquivTerm) := hsemJ
    obtain ⟨_, ta, tb, _, ha, hb, hEq⟩ := reads_equiv σ_world VEnv.empty hread
    rw [instF_world_eq_freeze tEquivTerm] at hEq
    have hsem' := hEq.mp hsem
    have heqv01 := hsem'.2.2
    rw [reads_level_den σ_world ha, reads_level_den σ_world hb] at heqv01
    have h01 := VLevel.equiv_def.mp heqv01 []
    simp [VLevel.eval] at h01
  refine ⟨hnoMod, ?_⟩
  intro hlit
  have hty : LHasType (pubCtx 0) claim claimSortIdx :=
    hasType_applyArgs_of_fits (by decide : leanAlphaTheory.termSignature 32 =
        some ⟨[.regular numSortIdx ∅, .regular levelSortIdx ∅, .regular levelSortIdx ∅], claimSortIdx, ∅⟩)
      (.cons (.regular (hasType_num 0))
        (.cons (.regular (.term (by decide : leanAlphaTheory.termSignature 8 = some ⟨[], levelSortIdx, ∅⟩)))
          (.cons (.regular (hasType_applyArgs_of_fits
            (by decide : leanAlphaTheory.termSignature 10 = some ⟨[.regular levelSortIdx ∅], levelSortIdx, ∅⟩)
            (.cons (.regular (.term (by decide : leanAlphaTheory.termSignature 8 = some ⟨[], levelSortIdx, ∅⟩))) .nil)))
            .nil)))
  obtain ⟨ds, hallow, hder⟩ :=
    literal_sound leanAlphaTheory_tableWF (LeanToMM0TMap.pubCtx_wf 0) (fun _ => mem_nil_elim) hlit
  exact hnoMod (modulo_iff.mpr
    (DerivesAlpha.of_derives_with_dummies leanAlphaTheory_tableWF hallow hty.varsBelow hder))

/-- **Control N4b (`Prop ≡ Type` conservativity)**: MM0 adds zero new universe collapses over
`VEnv.empty`: `Literal` and `Modulo` derivability of `judgmentApart 0 (.sort .zero) (.sort (.succ .zero)) A`
are both exactly equivalent to `VEnv.empty.IsDefEq 0 [] (.sort .zero) (.sort (.succ .zero)) A`.
(Its negation requires a universe-rich model of Lean's typing.) -/
theorem ctrlN4_prop_type_conservativity {base : Nat} {A : VExpr}
    (hA : A.ClosedN 0) (hbA : binderCount A ≤ base) :
    (GSLTQuotient.Literal leanAlphaTheory (pubCtx base) []
        (judgmentApart 0 (.sort .zero) (.sort (.succ .zero)) A) ↔
      VEnv.empty.IsDefEq 0 [] (.sort .zero) (.sort (.succ .zero)) A) ∧
    (GSLTQuotient.Modulo leanAlphaTheory (pubCtx base) []
        (judgmentApart 0 (.sort .zero) (.sort (.succ .zero)) A) ↔
      VEnv.empty.IsDefEq 0 [] (.sort .zero) (.sort (.succ .zero)) A) := by
  have hEqEnv : LeanToMM0TMap.envCited VEnv.empty [] = VEnv.empty := by
    change VEnv.mk _ _ = VEnv.mk _ _
    congr 1
    funext df
    exact propext ⟨fun h => h.1, False.elim⟩
  have hc := lean_mm0_conservativity_iff (env := VEnv.empty) (U := 0) (base := base) (hs := [])
    empty_envClosed (fun _ => mem_nil_elim) (fun _ => mem_nil_elim)
    (show (VExpr.sort .zero).ClosedN 0 from trivial)
    (show (VExpr.sort (.succ .zero)).ClosedN 0 from trivial)
    hA (Nat.zero_le _) (Nat.zero_le _) hbA
  rw [hEqEnv] at hc
  exact ⟨hc.1.trans (hc.2.1.trans hc.2.2.1), hc.2.1.trans hc.2.2.1⟩

/-! ### Control N5: `ctrl2` boundary (`semClaim` vs literal MM0 on `subst`) -/

/-- **Control N5 (`ctrl2` semantic vs literal MM0 boundary)**:
both `ctrl2SubstX1` and `ctrl2SubstX0` read to the exact same native-binder GSLT term in
`G_LeanAlpha []` (`exprCtx 2`), so `semClaimTerm env` holds on that shared reading for every
`env : VEnv`, while literal MM0 (`GSLTQuotient.Literal`) accepts `ctrl2SubstX1` and refuses
`ctrl2SubstX0` (`BinderConversion.subst_separation`). -/
theorem ctrlN5_ctrl2_semClaim_vs_literal (env : VEnv) :
    let env2 : VarEnv (mm0Sig leanAlphaTheory) (LeanToMM0TMap.exprCtx 2) := fun
      | 0 => some ⟨exprSort, .zero⟩
      | 1 => some ⟨exprSort, .succ .zero⟩
      | _ + 2 => none
    let tShared : GTerm (LeanToMM0TMap.exprCtx 2) claimSort :=
      LeanToMM0TMap.tSubst (LeanToMM0TMap.tUniv LeanToMM0TMap.tBase)
        (LeanToMM0TMap.tLam (LeanToMM0TMap.tUniv LeanToMM0TMap.tBase) (.var .zero))
        (LeanToMM0TMap.tLam (LeanToMM0TMap.tUniv LeanToMM0TMap.tBase) (.var .zero))
    ReadsTerm LeanToMM0TMap.regMap_world env2 ctrl2SubstX1 claimSort tShared ∧
    ReadsTerm LeanToMM0TMap.regMap_world env2 ctrl2SubstX0 claimSort tShared ∧
    semClaimTerm env (freezeTerm tShared) ∧
    GSLTQuotient.Literal leanAlphaTheory ctrl2Ctx [] ctrl2SubstX1 ∧
    ¬ GSLTQuotient.Literal leanAlphaTheory ctrl2Ctx [] ctrl2SubstX0 := by
  dsimp only
  let env2 : VarEnv (mm0Sig leanAlphaTheory) (LeanToMM0TMap.exprCtx 2) := fun
    | 0 => some ⟨exprSort, .zero⟩
    | 1 => some ⟨exprSort, .succ .zero⟩
    | _ + 2 => none
  have hbase : ∀ {Γ : Ctx (mm0Sig leanAlphaTheory)} {ev : VarEnv (mm0Sig leanAlphaTheory) Γ},
      ReadsTerm LeanToMM0TMap.regMap_world ev (.term baseTermIdx) levelSort LeanToMM0TMap.tBase :=
    ReadsTerm.term (args := []) LeanToMM0TMap.opBase rfl rfl ReadsArgs.nil
  have huniv : ∀ {Γ : Ctx (mm0Sig leanAlphaTheory)} {ev : VarEnv (mm0Sig leanAlphaTheory) Γ},
      ReadsTerm LeanToMM0TMap.regMap_world ev ctrl2UnivBase exprSort (LeanToMM0TMap.tUniv LeanToMM0TMap.tBase) :=
    ReadsTerm.term (args := [.term baseTermIdx]) LeanToMM0TMap.opUniv rfl rfl
      (ReadsArgs.cons (xs := []) (by decide) hbase ReadsArgs.nil)
  have hlam : ∀ {Γ : Ctx (mm0Sig leanAlphaTheory)} {ev : VarEnv (mm0Sig leanAlphaTheory) Γ} (x : Nat),
      ReadsTerm LeanToMM0TMap.regMap_world ev (ctrl2IdLam x) exprSort
        (LeanToMM0TMap.tLam (LeanToMM0TMap.tUniv LeanToMM0TMap.tBase) (.var .zero)) := fun x =>
    ReadsTerm.term (args := [.var x, ctrl2UnivBase, .var x]) LeanToMM0TMap.opLam rfl rfl
      (ReadsArgs.cons (xs := []) (by rfl) huniv
        (ReadsArgs.cons (xs := [(x, exprSort)]) (by rfl)
          (ReadsTerm.bvar (by simp [VarEnv.extend, VarEnv.cons]; rfl)) ReadsArgs.nil))
  have hr1 : ReadsTerm LeanToMM0TMap.regMap_world env2 ctrl2SubstX1 claimSort
      (LeanToMM0TMap.tSubst (LeanToMM0TMap.tUniv LeanToMM0TMap.tBase)
        (LeanToMM0TMap.tLam (LeanToMM0TMap.tUniv LeanToMM0TMap.tBase) (.var .zero))
        (LeanToMM0TMap.tLam (LeanToMM0TMap.tUniv LeanToMM0TMap.tBase) (.var .zero))) :=
    ReadsTerm.term (args := [.var 0, ctrl2UnivBase, ctrl2IdLam 1, ctrl2IdLam 1])
      LeanToMM0TMap.opSubst rfl rfl
      (ReadsArgs.cons (xs := []) (by rfl) huniv
        (ReadsArgs.cons (xs := [(0, exprSort)]) (by rfl) (hlam 1)
          (ReadsArgs.cons (xs := []) (by rfl) (hlam 1) ReadsArgs.nil)))
  have hr0 : ReadsTerm LeanToMM0TMap.regMap_world env2 ctrl2SubstX0 claimSort
      (LeanToMM0TMap.tSubst (LeanToMM0TMap.tUniv LeanToMM0TMap.tBase)
        (LeanToMM0TMap.tLam (LeanToMM0TMap.tUniv LeanToMM0TMap.tBase) (.var .zero))
        (LeanToMM0TMap.tLam (LeanToMM0TMap.tUniv LeanToMM0TMap.tBase) (.var .zero))) :=
    ReadsTerm.term (args := [.var 0, ctrl2UnivBase, ctrl2IdLam 0, ctrl2IdLam 0])
      LeanToMM0TMap.opSubst rfl rfl
      (ReadsArgs.cons (xs := []) (by rfl) huniv
        (ReadsArgs.cons (xs := [(0, exprSort)]) (by rfl) (hlam 0)
          (ReadsArgs.cons (xs := []) (by rfl) (hlam 0) ReadsArgs.nil)))
  have hsem : semClaimTerm env (freezeTerm (Γ := LeanToMM0TMap.exprCtx 2)
      (LeanToMM0TMap.tSubst (LeanToMM0TMap.tUniv LeanToMM0TMap.tBase)
        (LeanToMM0TMap.tLam (LeanToMM0TMap.tUniv LeanToMM0TMap.tBase) (.var .zero))
        (LeanToMM0TMap.tLam (LeanToMM0TMap.tUniv LeanToMM0TMap.tBase) (.var .zero)))) := by
    simp only [semClaimTerm, freezeTerm, freezeArgs, LeanToMM0TMap.tSubst, LeanToMM0TMap.tLam,
      LeanToMM0TMap.tUniv, LeanToMM0TMap.tBase, LeanToMM0TMap.opSubst]
    rfl
  exact ⟨hr1, hr0, hsem, BinderConversion.subst_separation.2.1, BinderConversion.subst_separation.2.2⟩

/-! ### Control N6: `sortAsTheorem` (`theorem t : Type := Prop`) formation control -/

/-- Non-propositional theorem candidate `theorem sortAsTheorem : Type := Prop`.
Its value typing `Prop : Type` holds, while its formation claim `Type : Prop` fails. -/
def sortAsTheorem : ArenaTheorem where
  name := .str .anonymous "sortAsTheorem"
  levelParams := []
  type := .sort (.succ .zero)
  value := .sort .zero
  typeClosed := trivial
  valueClosed := trivial

/-- **Control N6 (`sortAsTheorem` formation control)**:
1. `reconstructTheoremWithFormation` declines `sortAsTheorem` with the dedicated
   `Decline.formationNotEstablished "2" (some [])` reason (distinct from fuel/unsupported).
2. On the independent formation statement `statementFormation sortAsTheorem` (`Type : Prop`),
   MM0 `Literal` and `Modulo` derivability are both exactly equivalent to
   `VEnv.empty.IsDefEq 0 [] (.sort (.succ .zero)) (.sort (.succ .zero)) (.sort .zero)`,
   and every verified `ProofWitness` reflects to that exact `VEnv.empty.IsDefEq` judgment
   (MM0 adds zero universe collapse). -/
theorem ctrlN6_sortAsTheorem_formation_control :
    (match ArenaReconstruct.reconstructTheoremWithFormation [] (fun _ => mem_nil_elim) sortAsTheorem 128 with
     | .error (.formationNotEstablished "2" (some [])) => True
     | _ => False) ∧
    (GSLTQuotient.Literal leanAlphaTheory (pubCtx 0) [] (statementFormation sortAsTheorem) ↔
      VEnv.empty.IsDefEq 0 [] (.sort (.succ .zero)) (.sort (.succ .zero)) (.sort .zero)) ∧
    (GSLTQuotient.Modulo leanAlphaTheory (pubCtx 0) [] (statementFormation sortAsTheorem) ↔
      VEnv.empty.IsDefEq 0 [] (.sort (.succ .zero)) (.sort (.succ .zero)) (.sort .zero)) ∧
    ∀ numDummies pf,
      Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature (pubCtx numDummies) [] pf
        (statementFormation sortAsTheorem) = true →
      VEnv.empty.IsDefEq 0 [] (.sort (.succ .zero)) (.sort (.succ .zero)) (.sort .zero) := by
  have hprov : (Universe.prove 0 (.succ (.succ .zero)) .zero).isSome = false := by decide
  have hdecl : match ArenaReconstruct.reconstructTheoremWithFormation [] (fun _ => mem_nil_elim) sortAsTheorem 128 with
      | .error (.formationNotEstablished "2" (some [])) => True
      | _ => False := by
    have hinf : ArenaReconstruct.inferType (envOfHistory []) (envClosed_of_history (fun _ => mem_nil_elim))
        0 [] 128 (.sort (.succ .zero)) =
        .ok ⟨.sort (.succ (.succ .zero)),
          LeanHypothetical.sortEqD (LeanHypothetical.levelD (show VLevel.WF 0 (.succ .zero) from trivial)
            (show VLevel.WF 0 (.succ .zero) from trivial) rfl)⟩ := by
      rw [show (128 : Nat) = 127 + 1 from rfl, ArenaReconstruct.inferType]
      simp [ArenaReconstruct.proveLevelWF, Mettapedia.Tools.Formats.Lean.ArenaNDJSON.levelWF]
    have hens : ∀ (d0 : LeanHypothetical.Derives (envOfHistory []) 0
          (leanSeq [] (eqJ (.sort (.succ .zero)) (.sort (.succ .zero)) (.sort (.succ (.succ .zero)))))),
        ArenaReconstruct.ensureSort (envOfHistory []) (envClosed_of_history (fun _ => mem_nil_elim))
          0 [] 128 (.sort (.succ .zero)) (.sort (.succ (.succ .zero))) d0 =
          .ok ⟨.succ (.succ .zero), d0⟩ := by
      intro d0
      rw [show (128 : Nat) = 127 + 1 from rfl, ArenaReconstruct.ensureSort]
    unfold ArenaReconstruct.reconstructTheoremWithFormation
    simp only [sortAsTheorem, List.length_nil, hinf, Bind.bind, Except.bind]
    erw [hens]
    simp only [ArenaReconstruct.proveLevelEquiv, hprov, Bool.false_eq_true, ↓reduceDIte,
      throw, throwThe, MonadExceptOf.throw,
      ArenaReconstruct.formatLevel, ArenaReconstruct.findNonZeroValuation,
      List.replicate_zero, VLevel.eval, bne_iff_ne, ne_eq, Nat.add_eq_zero_iff]
    trivial
  have hEqEnv : LeanToMM0TMap.envCited VEnv.empty [] = VEnv.empty := by
    change VEnv.mk _ _ = VEnv.mk _ _
    congr 1
    funext df
    exact propext ⟨fun h => h.1, False.elim⟩
  have hcl1 : (VExpr.sort (.succ .zero)).ClosedN 0 := trivial
  have hcl0 : (VExpr.sort .zero).ClosedN 0 := trivial
  have hc := lean_mm0_conservativity_iff (env := VEnv.empty) (U := 0) (base := 0) (hs := [])
    empty_envClosed (fun _ => mem_nil_elim) (fun _ => mem_nil_elim)
    hcl1 hcl1 hcl0 (by decide) (by decide) (by decide)
  rw [hEqEnv] at hc
  refine ⟨hdecl, hc.1.trans (hc.2.1.trans hc.2.2.1), hc.2.1.trans hc.2.2.1, ?_⟩
  intro numDummies pf hchk
  have hchk' : Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
      leanAlphaTheory.theoremSignature (pubCtx (0 + numDummies)) [] pf
      (statementFormation sortAsTheorem) = true := by
    simpa using hchk
  exact (mm0_checks_judgmentApart_sound empty_envClosed (fun _ => mem_nil_elim)
    (fun _ => mem_nil_elim) hcl1 hcl1 hcl0 (by decide) (by decide) (by decide) hchk').1

/-! ### Control P4 & N7: Safe `def` δ-unfolding round-trip and forged `equation` refusal -/

/-- Minimal safe definition `def aliasProp : Type := Prop` for δ-unfolding controls. -/
def aliasPropName : Lean.Name := .str .anonymous "aliasProp"
def aliasPropDef : ArenaDef where
  name := aliasPropName
  levelParams := []
  type := .sort (.succ .zero)
  value := .sort .zero
  typeClosed := trivial
  valueClosed := trivial

def aliasPropHist : List AdmittedEntry := [AdmittedEntry.ofDecl (.defn aliasPropDef)]
def aliasPropFacts : List Preterm := (AdmittedEntry.ofDecl (.defn aliasPropDef)).facts

/-- **Control P4 (Definition δ-unfolding round-trip)**:
given admitted `def aliasProp : Type := Prop`, the dependent definition body
`pImpliesPType : aliasProp` (which requires δ-unfolding `aliasProp ≡ Prop` via `extraD`
and `equationApart`) compiles through `compileViaTMapDummies` and reflects back to
`(envOfDeclHistory aliasPropHist).IsDefEq 0 [] pImpliesPType pImpliesPType (.const aliasPropName [])`
and authored `LeanLogicSource.derives`. -/
theorem ctrlP4_def_delta_roundtrip :
    let target : VExpr := .const aliasPropName []
    ArenaReconstruct.checkDeclWorldFacts aliasPropHist aliasPropFacts = true ∧
    ∃ pf numDummies,
      Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature (pubCtx (2 + numDummies)) aliasPropFacts pf
        (judgmentApart 0 pImpliesPType pImpliesPType target) = true ∧
      (envOfDeclHistory aliasPropHist).IsDefEq 0 [] pImpliesPType pImpliesPType target ∧
      LeanLogicSource.derives (envOfDeclHistory aliasPropHist) 0 LeanLogicSource.source
        (leanSeq [] (eqJ pImpliesPType pImpliesPType target)) := by
  dsimp only
  have hlicCheck : ArenaReconstruct.checkDeclWorldFacts aliasPropHist aliasPropFacts = true := by
    simp [checkDeclWorldFacts, checkDeclWorldFact, aliasPropHist, aliasPropFacts,
      AdmittedEntry.ofDecl, AdmittedEntry.facts, envOfDeclHistory, worldHas, aliasPropDef]
    rw [ite_eq_right (by intro h; simp only [equationApart, declarationApart, op] at h; cases h)]
  have hclHist : ∀ e ∈ aliasPropHist, AdmittedEntryClosed e := by
    intro e he
    simp only [aliasPropHist, List.mem_singleton] at he
    subst he
    exact admittedEntryClosed_ofDecl (.defn aliasPropDef)
  have hready : ∀ f ∈ aliasPropFacts, WorldHypReady (pubCtx 2) f :=
    admittedEntry_facts_worldHypReady (admittedEntryClosed_ofDecl (.defn aliasPropDef)) (by decide)
  have hClosed : LeanCore.EnvClosed (envOfDeclHistory aliasPropHist) :=
    envClosed_of_declHistory hclHist
  have hdef : (envOfDeclHistory aliasPropHist).defeqs aliasPropDef.defEq :=
    ⟨AdmittedEntry.ofDecl (.defn aliasPropDef), List.mem_cons_self, List.mem_singleton.mpr rfl⟩
  let dDelta : LeanHypothetical.Derives (envOfDeclHistory aliasPropHist) 0
      (leanSeq [] (eqJ (.const aliasPropName []) (.sort .zero) (.sort (.succ .zero)))) :=
    LeanHypothetical.extraD (n := 0) (H := LeanHypothetical.hyps []) (ls := [])
      hClosed hdef (fun _ => mem_nil_elim) rfl
  let dProp : LeanHypothetical.Derives (envOfDeclHistory aliasPropHist) 0
      (leanSeq [] (eqJ (.sort .zero) (.sort .zero) (.sort (.succ .zero)))) :=
    LeanHypothetical.sortEqD (LeanHypothetical.levelD
      (l := .zero) (l' := .zero) (show VLevel.WF 0 .zero from trivial)
      (show VLevel.WF 0 .zero from trivial) rfl)
  let hvarP1 : Mettapedia.TypeTheory.TelescopeJudgment.Var
      (LeanHypothetical.hyps [.bvar 0, .sort .zero])
      (LeanHypothetical.lookupJ (.bvar 1) (.sort .zero)) :=
    .there (Mettapedia.TypeTheory.TelescopeJudgment.Var.transport rfl
      (by rw [LeanHypothetical.act_lookupJ, LeanHypothetical.lift_eq]; rfl)
      ((Mettapedia.TypeTheory.TelescopeJudgment.Var.here).map
        (Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.actJ
          LeanHypothetical.model LeanHypothetical.leanDecls (· + 1))))
  have heqvImax : VLevel.imax (.succ .zero) (VLevel.imax .zero .zero) ≈ .zero := by
    rw [VLevel.equiv_def]; intro ls; simp [VLevel.eval, Lean.Nat.imax]
  let dForm : LeanHypothetical.Derives (envOfDeclHistory aliasPropHist) 0
      (leanSeq [] (eqJ pImpliesPType pImpliesPType (.sort .zero))) :=
    LeanHypothetical.convD
      (LeanHypothetical.sortEqD (LeanHypothetical.levelD
        (l := VLevel.imax (.succ .zero) (VLevel.imax .zero .zero)) (l' := .zero)
        (show (VLevel.imax (.succ .zero) (VLevel.imax .zero .zero)).WF 0 from ⟨trivial, ⟨trivial, trivial⟩⟩)
        (show VLevel.WF 0 .zero from trivial) heqvImax))
      (LeanHypothetical.piD dProp
        (LeanHypothetical.piD
          (LeanHypothetical.varD (Γ := [.sort .zero]) (i := 0) (A := .sort .zero) .here)
          (LeanHypothetical.varD (Γ := [.bvar 0, .sort .zero]) (i := 1) (A := .sort .zero) hvarP1)))
  let dUse : LeanHypothetical.Derives (envOfDeclHistory aliasPropHist) 0
      (leanSeq [] (eqJ pImpliesPType pImpliesPType (.const aliasPropName []))) :=
    LeanHypothetical.convD (LeanHypothetical.symmD dDelta) dForm
  have hAll : AllCitedInFacts aliasPropFacts dUse :=
    allCited_convD
      (allCited_symmD (allCited_extraD hClosed hdef (fun _ => mem_nil_elim) rfl
        (List.mem_cons_of_mem _ List.mem_cons_self)))
      (allCited_convD (allCited_sortEqD (allCited_levelD _ _ _))
        (allCited_piD (allCited_sortEqD (allCited_levelD _ _ _))
          (allCited_piD (allCited_varD _) (allCited_varD _))))
  have hclTgt : (VExpr.const aliasPropName []).ClosedN 0 := trivial
  obtain ⟨pf, numDummies, hchk⟩ := exists_compiled_check_eq_true
    (env := envOfDeclHistory aliasPropHist) (U := 0) (base := 2) (hs := aliasPropFacts)
    hready pImpliesPType_closed pImpliesPType_closed hclTgt
    (by decide) (by decide) (by decide) dUse hAll
  obtain ⟨hdefEq, hsrc⟩ := mm0_checks_judgmentApart_sound hClosed
    (checkDeclWorldFacts_licensed_apart hlicCheck) hready
    pImpliesPType_closed pImpliesPType_closed hclTgt
    (by decide) (by decide) (by decide) hchk
  exact ⟨hlicCheck, pf, numDummies, hchk, hdefEq, hsrc⟩

def forgedAliasDefEq : VDefEq :=
  ⟨0, .const aliasPropName [], .sort (.succ .zero), .sort (.succ .zero)⟩

/-- **Control N7 (Forged `equation` world fact against admitted `def` history refused)**:
when `aliasProp` was admitted as `Prop : Type`, forging an altered equation
`aliasProp ≡ Type : Type` is neither licensed in `envOfDeclHistory aliasPropHist` nor
accepted by `checkDeclWorldFacts`, and cannot be reflected from any license-checked
MM0 derivation via `checkDeclWorldFacts_reflect_equation_apart`. -/
theorem ctrlN7_forged_def_equation_refused :
    ¬ LicensedApart (envOfDeclHistory aliasPropHist) [equationApart forgedAliasDefEq] ∧
    ArenaReconstruct.checkDeclWorldFacts aliasPropHist [equationApart forgedAliasDefEq] = false := by
  have hclHist : ∀ e ∈ aliasPropHist, AdmittedEntryClosed e := by
    intro e he
    simp only [aliasPropHist, List.mem_singleton] at he
    subst he
    exact admittedEntryClosed_ofDecl (.defn aliasPropDef)
  have hnot : ¬ (envOfDeclHistory aliasPropHist).defeqs forgedAliasDefEq := by
    rintro ⟨e, he, hdf⟩
    simp only [aliasPropHist, List.mem_singleton] at he
    subst he
    simp only [AdmittedEntry.ofDecl, aliasPropDef, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hdf
    have hRhs := congrArg VDefEq.rhs hdf
    simp [ArenaDef.defEq, forgedAliasDefEq] at hRhs
  exact altered_def_equation_unlicensed hclHist
    (show forgedAliasDefEq.lhs.ClosedN 0 from trivial)
    (show forgedAliasDefEq.rhs.ClosedN 0 from trivial)
    (show forgedAliasDefEq.type.ClosedN 0 from trivial) hnot

/-! ### Control P5 & N8: Safe `axiom` formation + citation round-trip and missing/forged axiom refusal -/

/-- Minimal safe axiom `axiom myPropAx : Prop` for axiom-admission controls. -/
def myPropAxName : Lean.Name := .str .anonymous "myPropAx"
def myPropAx : ArenaAxiom where
  name := myPropAxName
  levelParams := []
  type := .sort .zero
  typeClosed := trivial

def myPropAxHist : List AdmittedEntry := [AdmittedEntry.ofDecl (.axm myPropAx)]
def myPropAxFacts : List Preterm := (AdmittedEntry.ofDecl (.axm myPropAx)).facts

/-- **Control P5 (Axiom formation + citation round-trip)**:
1. `axiom myPropAx : Prop` has certified formation `Prop ≡ Prop : Type` (`axiomFormation myPropAx 1`)
   and yields a well-formed `VEnv.WF'` history `[VDecl.axiom ⟨myPropAx.constantInfo, myPropAxName⟩]`
   with ONLY a `has` fact (no `equation`);
2. A downstream theorem `fun (h : myPropAx) => h : myPropAx → myPropAx` citing `myPropAx`
   via `myPropAxFacts` compiles through `compileViaTMapDummies` and reflects back to
   `(envOfDeclHistory myPropAxHist).IsDefEq` and authored `LeanLogicSource.derives`. -/
theorem ctrlP5_axiom_citation_roundtrip :
    let useVal : VExpr := .lam (.const myPropAxName []) (.bvar 0)
    let useTy : VExpr := .forallE (.const myPropAxName []) (.const myPropAxName [])
    ArenaReconstruct.checkDeclWorldFacts myPropAxHist myPropAxFacts = true ∧
    (∃ pfF ndF,
      Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature (pubCtx (0 + ndF)) [] pfF
        (axiomFormation myPropAx (.succ .zero)) = true ∧
      VEnv.empty.IsDefEq 0 [] myPropAx.type myPropAx.type (.sort (.succ .zero))) ∧
    (envOfDeclHistory myPropAxHist).WF' [VDecl.axiom ⟨myPropAx.constantInfo, myPropAxName⟩] ∧
    (∃ pfU ndU,
      Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature (pubCtx (1 + ndU)) myPropAxFacts pfU
        (judgmentApart 0 useVal useVal useTy) = true ∧
      (envOfDeclHistory myPropAxHist).IsDefEq 0 [] useVal useVal useTy ∧
      LeanLogicSource.derives (envOfDeclHistory myPropAxHist) 0 LeanLogicSource.source
        (leanSeq [] (eqJ useVal useVal useTy))) := by
  dsimp only
  have hlicCheck : ArenaReconstruct.checkDeclWorldFacts myPropAxHist myPropAxFacts = true := by
    simp [checkDeclWorldFacts, checkDeclWorldFact, myPropAxHist, myPropAxFacts,
      AdmittedEntry.ofDecl, AdmittedEntry.facts, envOfDeclHistory, worldHas]
  have hclHist : ∀ e ∈ myPropAxHist, AdmittedEntryClosed e := by
    intro e he
    simp only [myPropAxHist, List.mem_singleton] at he
    subst he
    exact admittedEntryClosed_ofDecl (.axm myPropAx)
  have hClosed : LeanCore.EnvClosed (envOfDeclHistory myPropAxHist) :=
    envClosed_of_declHistory hclHist
  have hready : ∀ f ∈ myPropAxFacts, WorldHypReady (pubCtx 1) f :=
    admittedEntry_facts_worldHypReady (admittedEntryClosed_ofDecl (.axm myPropAx)) (by decide)
  -- Part 1: Certify axiom formation `Prop ≡ Prop : Type` in `VEnv.empty`
  let dAxForm : LeanHypothetical.Derives VEnv.empty 0
      (leanSeq [] (eqJ myPropAx.type myPropAx.type (.sort (.succ .zero)))) :=
    LeanHypothetical.sortEqD (LeanHypothetical.levelD
      (l := .zero) (l' := .zero) (show VLevel.WF 0 .zero from trivial)
      (show VLevel.WF 0 .zero from trivial) rfl)
  have hAllForm : AllCitedInFacts [] dAxForm := allCited_sortEqD (allCited_levelD _ _ _)
  obtain ⟨pfF, ndF, hchkF⟩ := exists_compiled_check_eq_true
    (env := VEnv.empty) (U := 0) (base := 0) (hs := [])
    (fun _ => mem_nil_elim) myPropAx.typeClosed myPropAx.typeClosed
    (show (VExpr.sort (.succ .zero)).ClosedN 0 from trivial)
    (by decide) (by decide) (by decide) dAxForm hAllForm
  obtain ⟨hAxDef, _⟩ := mm0_checks_judgmentApart_sound empty_envClosed (fun _ => mem_nil_elim)
    (fun _ => mem_nil_elim) myPropAx.typeClosed myPropAx.typeClosed
    (show (VExpr.sort (.succ .zero)).ClosedN 0 from trivial)
    (by decide) (by decide) (by decide) hchkF
  -- Part 2: `VEnv.WF'` for `[VDecl.axiom ⟨myPropAx.constantInfo, myPropAxName⟩]`
  have haddAx : VEnv.empty.addConst myPropAxName myPropAx.constantInfo =
      some (envOfDeclHistory myPropAxHist) := by
    rw [← ArenaReplay.envOfDeclHistory_nil]
    simpa [myPropAxHist, AdmittedEntry.ofDecl, myPropAx] using envOfDeclHistory_addConst_singleton
      (prior := []) (name := myPropAxName) (ci := myPropAx.constantInfo) (by simp)
  have hHistWF : (envOfDeclHistory myPropAxHist).WF' [VDecl.axiom ⟨myPropAx.constantInfo, myPropAxName⟩] :=
    .decl (.axiom ⟨.succ .zero, hAxDef⟩ haddAx) .empty
  -- Part 3: Cite `myPropAx` in `fun (h : myPropAx) => h : myPropAx → myPropAx`
  have hConst : (envOfDeclHistory myPropAxHist).constants myPropAxName = some myPropAx.constantInfo := by
    simp [envOfDeclHistory, myPropAxHist, AdmittedEntry.ofDecl, ArenaAxiom.constantInfo, myPropAx]
  let dConst : LeanHypothetical.Derives (envOfDeclHistory myPropAxHist) 0
      (leanSeq [] (eqJ (.const myPropAxName []) (.const myPropAxName []) (.sort .zero))) :=
    LeanHypothetical.constD hClosed hConst
      (fun _ => mem_nil_elim) (fun _ => mem_nil_elim) rfl .nil
  let dUse : LeanHypothetical.Derives (envOfDeclHistory myPropAxHist) 0
      (leanSeq [] (eqJ (.lam (.const myPropAxName []) (.bvar 0))
                       (.lam (.const myPropAxName []) (.bvar 0))
                       (.forallE (.const myPropAxName []) (.const myPropAxName [])))) :=
    LeanHypothetical.lamD dConst
      (LeanHypothetical.varD (Γ := [.const myPropAxName []]) (i := 0) (A := .const myPropAxName []) .here)
  have hAllUse : AllCitedInFacts myPropAxFacts dUse :=
    allCited_lamD
      (allCited_constD hClosed hConst (fun _ => mem_nil_elim) (fun _ => mem_nil_elim) rfl .nil
        (List.mem_singleton.mpr rfl))
      (allCited_varD _)
  have hclVal : (VExpr.lam (.const myPropAxName []) (.bvar 0)).ClosedN 0 :=
    ⟨trivial, Nat.zero_lt_succ 0⟩
  have hclTy : (VExpr.forallE (.const myPropAxName []) (.const myPropAxName [])).ClosedN 0 :=
    ⟨trivial, trivial⟩
  obtain ⟨pfU, ndU, hchkU⟩ := exists_compiled_check_eq_true
    (env := envOfDeclHistory myPropAxHist) (U := 0) (base := 1) (hs := myPropAxFacts)
    hready hclVal hclVal hclTy (by decide) (by decide) (by decide) dUse hAllUse
  obtain ⟨hUseDef, hUseSrc⟩ := mm0_checks_judgmentApart_sound hClosed
    (checkDeclWorldFacts_licensed_apart hlicCheck) hready
    hclVal hclVal hclTy (by decide) (by decide) (by decide) hchkU
  exact ⟨hlicCheck, ⟨pfF, ndF, hchkF, hAxDef⟩, hHistWF, ⟨pfU, ndU, hchkU, hUseDef, hUseSrc⟩⟩

def undeclaredAxName : Lean.Name := .str .anonymous "undeclaredAx"
def forgedAxDefEq : VDefEq :=
  ⟨0, .const myPropAxName [], .sort .zero, .sort (.succ .zero)⟩

/-- **Control N8 (Undeclared axiom `has` and forged axiom `equation` both refused)**:
1. Citing an axiom `undeclaredAx` absent from `myPropAxHist` is neither licensed nor accepted
   by `checkDeclWorldFacts`;
2. Forging an `equation` world fact for the admitted axiom `myPropAx` (which carries ONLY a `has`
   fact and NO unfolding equation) is neither licensed nor accepted by `checkDeclWorldFacts`. -/
theorem ctrlN8_missing_or_forged_axiom_refused :
    (¬ LicensedApart (envOfDeclHistory myPropAxHist) [worldHas undeclaredAxName myPropAx.constantInfo] ∧
     ArenaReconstruct.checkDeclWorldFacts myPropAxHist [worldHas undeclaredAxName myPropAx.constantInfo] = false) ∧
    (¬ LicensedApart (envOfDeclHistory myPropAxHist) [equationApart forgedAxDefEq] ∧
     ArenaReconstruct.checkDeclWorldFacts myPropAxHist [equationApart forgedAxDefEq] = false) := by
  have hclHist : ∀ e ∈ myPropAxHist, AdmittedEntryClosed e := by
    intro e he
    simp only [myPropAxHist, List.mem_singleton] at he
    subst he
    exact admittedEntryClosed_ofDecl (.axm myPropAx)
  have hNoConst : (envOfDeclHistory myPropAxHist).constants undeclaredAxName ≠ some myPropAx.constantInfo := by
    simp [envOfDeclHistory, myPropAxHist, AdmittedEntry.ofDecl,
      myPropAx, myPropAxName, undeclaredAxName]
  have hNoDefEq : ¬ (envOfDeclHistory myPropAxHist).defeqs forgedAxDefEq := by
    rintro ⟨e, he, hdf⟩
    simp only [myPropAxHist, List.mem_singleton] at he
    subst he
    simp [AdmittedEntry.ofDecl] at hdf
  exact ⟨missing_or_altered_decl_constant_unlicensed hclHist myPropAx.typeClosed hNoConst,
         altered_def_equation_unlicensed hclHist
           (show forgedAxDefEq.lhs.ClosedN 0 from trivial)
           (show forgedAxDefEq.rhs.ClosedN 0 from trivial)
           (show forgedAxDefEq.type.ClosedN 0 from trivial) hNoDefEq⟩

/-! ### Controls P6 & N9: Higher-order `let` under a binder and ill-typed unused `let` -/

/-- Higher-order type `(p : Prop) → p → p`. -/
def hoPropIdType : VExpr :=
  .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))

/-- Raw `ArenaExpr` for `fun (h : (p : Prop) → p → p) => let g : (p : Prop) → p → p := h; g`. -/
def hoLetRawVal : ArenaExpr :=
  .lam (ArenaExpr.ofVExpr hoPropIdType)
    (.letE (ArenaExpr.ofVExpr hoPropIdType) (.bvar 0) (.bvar 0))

private theorem exists_compiled_inScope_check_eq_true
    {env : VEnv} {U H base : Nat} {hs : List Preterm}
    (hreadyH : ∀ f ∈ hs, WorldHypReady (pubCtx H) f)
    {Γ : List VExpr} {l r A : VExpr}
    (hΓ : Mettapedia.Tools.Formats.Lean.ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbound : scopeJudgmentBound H Γ l r A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq Γ (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    ∃ pf numDummies,
      Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature (pubCtx (base + numDummies)) hs pf
        (judgmentApartInScope U H Γ l r A) = true := by
  have hchk := ScopeRebase.compileViaTMapInScope_check_eq_true
    hreadyH hΓ hl hr hA hbound deriv hAll
  generalize ScopeRebase.compileViaTMapDummiesInScope
    hreadyH hΓ hl hr hA hbound deriv hAll = res at hchk
  rcases res with ⟨pf, numDummies⟩
  exact ⟨pf, numDummies, hchk⟩

/-- **Control P6 (Higher-order `let` under a binder round-trip + `CoreTrExprS`)**:
for `fun (h : (p : Prop) → p → p) => let g : (p : Prop) → p → p := h; g`:
1. The scoped `let` obligation `[hoPropIdType] ⊢ bvar 0 ≡ bvar 0 : hoPropIdType` (with nested
   `pi` binders inside the scope `Γ`) compiles through `ScopeRebase.compileViaTMapDummiesInScope`
   (`ProofWitness.check = true`) and reflects back via `mm0_checks_judgmentApartInScope_sound`
   to `VEnv.empty.IsDefEq` and `LeanLogicSource.derives`;
2. The zeta-expanded value `fun h => h : hoPropIdType → hoPropIdType` compiles through
   `compileViaTMapDummies` and reflects back;
3. Combining both via `coreTrExprS_of_hasType_and_letObligations` produces a full `CoreTrExprS`
   witness for the original `letE`-preserving surface AST `hoLetRawVal`. -/
theorem ctrlP6_let_under_binder_roundtrip :
    let val : VExpr := .lam hoPropIdType (.bvar 0)
    let ty : VExpr := .forallE hoPropIdType hoPropIdType
    let Γ : List VExpr := [hoPropIdType]
    let baseLet := scopeJudgmentBound 0 Γ (.bvar 0) (.bvar 0) hoPropIdType
    (∃ pfL ndL,
      Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature (pubCtx (baseLet + ndL)) [] pfL
        (judgmentApartInScope 0 0 Γ (.bvar 0) (.bvar 0) hoPropIdType) = true ∧
      VEnv.empty.IsDefEq 0 Γ (.bvar 0) (.bvar 0) hoPropIdType ∧
      LeanLogicSource.derives VEnv.empty 0 LeanLogicSource.source
        (leanSeq Γ (eqJ (.bvar 0) (.bvar 0) hoPropIdType))) ∧
    (∃ pfV ndV,
      Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature (pubCtx (max (binderCount val) (binderCount ty) + ndV)) [] pfV
        (judgmentApart 0 val val ty) = true ∧
      VEnv.empty.IsDefEq 0 [] val val ty ∧
      LeanLogicSource.derives VEnv.empty 0 LeanLogicSource.source (leanSeq [] (eqJ val val ty))) ∧
    CoreTrExprS VEnv.empty 0 [] hoLetRawVal val := by
  dsimp only
  let val : VExpr := .lam hoPropIdType (.bvar 0)
  let ty : VExpr := .forallE hoPropIdType hoPropIdType
  let Γ : List VExpr := [hoPropIdType]
  let baseLet := scopeJudgmentBound 0 Γ (.bvar 0) (.bvar 0) hoPropIdType
  have hclHo : hoPropIdType.ClosedN 0 := ⟨trivial, Nat.zero_lt_succ 0, Nat.lt_succ_self 1⟩
  have hclHo1 : hoPropIdType.ClosedN 1 :=
    ⟨trivial, Nat.zero_lt_succ 1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩
  have hΓcl : Mettapedia.Tools.Formats.Lean.ArenaNDJSON.CtxClosed Γ := ⟨hclHo, trivial⟩
  -- Part 1: Compile and reflect the scoped `let` obligation `[hoPropIdType] ⊢ bvar 0 : hoPropIdType`
  let dLet : LeanHypothetical.Derives VEnv.empty 0 (leanSeq Γ (eqJ (.bvar 0) (.bvar 0) hoPropIdType)) :=
    LeanHypothetical.varD (Γ := Γ) (i := 0) (A := hoPropIdType) .here
  have hAllLet : AllCitedInFacts [] dLet := allCited_varD _
  obtain ⟨pfL, ndL, hchkL⟩ := exists_compiled_inScope_check_eq_true
    (env := VEnv.empty) (U := 0) (H := 0) (base := baseLet) (hs := [])
    (Γ := Γ) (l := .bvar 0) (r := .bvar 0) (A := hoPropIdType)
    (fun _ => mem_nil_elim) hΓcl (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0) hclHo1 le_rfl dLet hAllLet
  obtain ⟨hLetDef, hLetSrc⟩ := mm0_checks_judgmentApartInScope_sound empty_envClosed
    (fun _ => mem_nil_elim) (fun _ => mem_nil_elim)
    (Γ := Γ) (l := .bvar 0) (r := .bvar 0) (A := hoPropIdType)
    hΓcl (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0) hclHo1 le_rfl hchkL
  -- Part 2: Compile and reflect the zeta-expanded main term `fun h => h : hoPropIdType → hoPropIdType`
  let hProp : LeanHypothetical.Derives VEnv.empty 0
      (leanSeq [] (eqJ (.sort .zero) (.sort .zero) (.sort (.succ .zero)))) :=
    LeanHypothetical.sortEqD (LeanHypothetical.levelD (show VLevel.WF 0 .zero from trivial)
      (show VLevel.WF 0 .zero from trivial) rfl)
  let hHoTy : LeanHypothetical.Derives VEnv.empty 0
      (leanSeq [] (eqJ hoPropIdType hoPropIdType (.sort (.imax (.succ .zero) (.imax .zero .zero))))) :=
    LeanHypothetical.piD hProp
      (LeanHypothetical.piD (LeanHypothetical.varD (Γ := [.sort .zero]) (i := 0) (A := .sort .zero) .here)
        (LeanHypothetical.varD (Γ := [.bvar 0, .sort .zero]) (i := 1) (A := .sort .zero) (.there .here)))
  let dVal : LeanHypothetical.Derives VEnv.empty 0 (leanSeq [] (eqJ val val ty)) :=
    LeanHypothetical.lamD hHoTy dLet
  have hAllVal : AllCitedInFacts [] dVal :=
    allCited_lamD (allCited_piD (allCited_sortEqD (allCited_levelD _ _ _))
      (allCited_piD (allCited_varD _) (allCited_varD _))) hAllLet
  have hclVal : val.ClosedN 0 := ⟨hclHo, Nat.zero_lt_succ 0⟩
  have hclTy : ty.ClosedN 0 := ⟨hclHo, hclHo1⟩
  obtain ⟨pfV, ndV, hchkV⟩ := exists_compiled_check_eq_true
    (env := VEnv.empty) (U := 0) (base := max (binderCount val) (binderCount ty)) (hs := [])
    (fun _ => mem_nil_elim) hclVal hclVal hclTy
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_right _ _) dVal hAllVal
  obtain ⟨hValDef, hValSrc⟩ := mm0_checks_judgmentApart_sound empty_envClosed
    (fun _ => mem_nil_elim) (fun _ => mem_nil_elim) hclVal hclVal hclTy
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_right _ _) hchkV
  -- Part 3: Full `CoreTrExprS` witness for `hoLetRawVal` via `coreTrExprS_of_hasType_and_letObligations`
  have hOrdEmpty : VEnv.empty.Ordered := VEnv.WF.ordered ⟨[], .empty⟩
  have hclRaw : hoLetRawVal.ClosedN 0 := by
    refine ⟨ArenaExpr.ofVExpr_closedN hclHo, ArenaExpr.ofVExpr_closedN hclHo1,
      Nat.zero_lt_succ 0, Nat.zero_lt_succ 1⟩
  have hzetaEq : zeta hoLetRawVal = val := rfl
  have hTr : CoreTrExprS VEnv.empty 0 [] hoLetRawVal val := by
    have h := coreTrExprS_of_hasType_and_letObligations hOrdEmpty (Δ := []) trivial trivial hclRaw
      (hzetaEq.symm ▸ hValDef) (fun ob hob => by
        have hEqOb : collectLetObligations [] trivial hoLetRawVal hclRaw =
            [⟨Γ, .bvar 0, hoPropIdType, hΓcl, Nat.zero_lt_succ 0, hclHo1⟩] := rfl
        rw [hEqOb, List.mem_singleton] at hob
        subst hob
        exact hLetDef)
    simpa [hzetaEq] using h
  exact ⟨⟨pfL, ndL, hchkL, hLetDef, hLetSrc⟩, ⟨pfV, ndV, hchkV, hValDef, hValSrc⟩, hTr⟩

/-- Synthetic MUST-NOT-ACCEPT declaration `def badUnusedLet : Type := let x : Prop := Prop; Prop`:
its zeta-expansion `Prop : Type` is well-typed, while its unused `let` binding asks `Prop : Prop`. -/
def badUnusedLetRawVal : ArenaExpr :=
  .letE (.sort .zero) (.sort .zero) (.sort .zero)

def badUnusedLetDef : ArenaDef where
  name := .str .anonymous "badUnusedLet"
  levelParams := []
  type := .sort (.succ .zero)
  value := .sort .zero
  typeClosed := trivial
  valueClosed := trivial
  rawType := ArenaRawExpr.ofVExpr (target := .sort (.succ .zero)) trivial
  rawValue := ⟨badUnusedLetRawVal, ⟨trivial, trivial, trivial⟩, rfl⟩

/-- **Control N9 (MUST-NOT-ACCEPT ill-typed unused `let` control)**:
for `def badUnusedLet : Type := let x : Prop := Prop; Prop`:
1. The zeta-expanded main typing `Prop ≡ Prop : Type` holds in `VEnv.empty`;
2. The independent obligation collector emits the obligation `[] ⊢ Prop : Prop`;
3. The producer (`reconstructDeclBounded`) declines `badUnusedLet` (never accepts it!);
4. `CoreTrExprS VEnv.empty 0 [] badUnusedLetRawVal (.sort .zero)` implies `VEnv.empty.HasType 0 [] (.sort .zero) (.sort .zero)`;
5. Any MM0 `Kernel.Derives` proof (with any allowed dummies) of the emitted `badUnusedLet__let0`
   obligation reflects back to `VEnv.empty.IsDefEq 0 [] (.sort .zero) (.sort .zero) (.sort .zero)`. -/
theorem ctrlN9_illTyped_unused_let_refused :
    VEnv.empty.IsDefEq 0 [] badUnusedLetDef.value badUnusedLetDef.value badUnusedLetDef.type ∧
    (ArenaDecl.defn badUnusedLetDef).letObligations =
      [⟨[], .sort .zero, .sort .zero, trivial, trivial, trivial⟩] ∧
    (∃ err, BoundedReconstruct.reconstructDeclBounded [] (fun _ h => nomatch h) trivial
      (.defn badUnusedLetDef) 512 = .error err) ∧
    (CoreTrExprS VEnv.empty 0 [] badUnusedLetRawVal (.sort .zero) →
      VEnv.empty.HasType 0 [] (.sort .zero) (.sort .zero)) ∧
    (∀ (ds : List Nat), (∀ s ∈ ds, DummyAllowedVal leanAlphaTheory s) →
      let ob : LetObligation := ⟨[], .sort .zero, .sort .zero, trivial, trivial, trivial⟩
      Kernel.Derives leanAlphaTheory.termSignature (fun _ => none)
        leanAlphaTheory.theoremSignature (pubCtx (letClaimBound 0 ob) ++ ds.map Binder.bound) []
        (letClaimConclusion 0 0 ob) →
      VEnv.empty.IsDefEq 0 [] (.sort .zero) (.sort .zero) (.sort .zero)) := by
  refine ⟨VEnv.IsDefEq.sortDF (show VLevel.WF 0 .zero from trivial) (show VLevel.WF 0 .zero from trivial) rfl,
    rfl, ?_, ?_, ?_⟩
  · have hprov10 : (Universe.prove 0 (.succ .zero) .zero).isSome = false := by decide
    have hwf0 : ArenaReconstruct.proveLevelWF 0 .zero = some ⟨trivial⟩ := by
      simp [ArenaReconstruct.proveLevelWF, Mettapedia.Tools.Formats.Lean.ArenaNDJSON.levelWF]
    let hwfNil : ∀ e ∈ ([] : List AdmittedEntry), AdmittedEntryWF e := fun _ h => nomatch h
    let hwoNil : RevDeclWellOrdered ([] : List AdmittedEntry).reverse := trivial
    let hCl0 := envClosed_of_declHistory hwfNil
    let ob0 : LetObligation := ⟨[], .sort .zero, .sort .zero, trivial, trivial, trivial⟩
    let cenv0 := BoundedReconstruct.CitedEnv.ofCited (hist := []) hwoNil
      (citedLetAdmitted [] ob0) (fun _ h => citedLetAdmitted_mem h) {}
    let maxN := ReconBudget.defaultMaxExprNodes
    let env0 := envOfDeclHistory []
    let hs0 := (citedLetAdmitted [] ob0).flatMap AdmittedEntry.facts
    let emptyC : BoundedReconstruct.CoreCache env0 0 hs0 := {}
    have hrun_bind : ∀ {α β : Type} (m : BoundedReconstruct.ReconM α)
        (f : α → BoundedReconstruct.ReconM β) (b : Nat),
        (m >>= f).run b =
          match m.run b with
          | (.ok a, b') => (f a).run b'
          | (.error e, b') => (.error e, b') := by
      intro α β m f b
      simp only [ExceptT.run_bind]
      change (match m.run b with | (a, b') => ExceptT.bindCont f a b') = _
      cases m.run b with
      | mk r b' => cases r <;> rfl
    have hrunC_bind : ∀ {α β : Type} (m : BoundedReconstruct.CoreReconM env0 0 hs0 α)
        (f : α → BoundedReconstruct.CoreReconM env0 0 hs0 β)
        (st : Nat × BoundedReconstruct.CoreCache env0 0 hs0),
        (m >>= f).run st =
          match m.run st with
          | (.ok a, st') => (f a).run st'
          | (.error e, st') => (.error e, st') := by
      intro α β m f st
      simp only [ExceptT.run_bind]
      change (match m.run st with | (a, st') => ExceptT.bindCont f a st') = _
      cases m.run st with
      | mk r st' => cases r <;> rfl
    have hrunC_charge : ∀ (w : String) (b : Nat)
        (c : BoundedReconstruct.CoreCache env0 0 hs0),
        (ReconBudget.chargeCachedStep (E := ArenaReconstruct.Decline)
          (S := BoundedReconstruct.CoreCache env0 0 hs0) w).run (b + 1, c) = (.ok (), (b, c)) :=
      fun _ _ _ => rfl
    have hrunC_checkSort : ∀ (w : String) (l : VLevel) (b : Nat)
        (c : BoundedReconstruct.CoreCache env0 0 hs0),
        (BoundedReconstruct.checkExprSizeC (env := env0) (U := 0) (hs := hs0) w (.sort l) maxN).run (b, c) =
          (.ok (), (b, c)) :=
      fun _ _ _ _ => rfl
    have hinfSort : ∀ (k b : Nat) (l : VLevel) (hlwf : l.WF 0)
        (_hl : ArenaReconstruct.proveLevelWF 0 l = some ⟨hlwf⟩)
        (c : BoundedReconstruct.CoreCache env0 0 hs0),
        (BoundedReconstruct.inferDeclB hCl0 cenv0 0 maxN [] (k + 1) (.sort l)).run (b + 1, c) =
          (.ok ⟨.sort (.succ l), BoundedReconstruct.CitedDerives.sortEq hlwf hlwf rfl⟩, (b, c)) := by
      intro k b l hlwf hl c
      rw [BoundedReconstruct.inferDeclB, hrunC_bind, hrunC_charge]
      dsimp only
      rw [hl]
      rfl
    have hensSort : ∀ (k b : Nat) (e₁ e₂ : VExpr) (u : VLevel) (de)
        (c : BoundedReconstruct.CoreCache env0 0 hs0),
        (BoundedReconstruct.ensureSortEqB hCl0 cenv0 0 maxN [] (k + 1) e₁ e₂ (.sort u) de).run (b + 1, c) =
          (.ok ⟨u, de⟩, (b, c)) := by
      intro k b e₁ e₂ u de c
      rw [BoundedReconstruct.ensureSortEqB, hrunC_bind, hrunC_charge]
      rfl
    let targetErr : BoundedReconstruct.BoundedDecline := .err (.notConvertible "unequal universe levels")
    have hdefEqErr : ∀ (b : Nat) (c : BoundedReconstruct.CoreCache env0 0 hs0),
        (BoundedReconstruct.defEqTypeDB hCl0 cenv0 0 maxN [] 512 (.sort (.succ .zero)) (.sort .zero)).run (b + 2, c) =
          (.error targetErr, (b, c)) := by
      intro b c
      rw [show (512 : Nat) = 511 + 1 from rfl, BoundedReconstruct.defEqTypeDB, hrunC_bind, hrunC_charge]
      dsimp only
      rw [hrunC_bind, show (511 : Nat) = 510 + 1 from rfl, BoundedReconstruct.defEqTermB,
          hrunC_bind, hrunC_charge]
      dsimp only
      rw [hrunC_bind, hrunC_checkSort]
      dsimp only
      rw [hrunC_bind, hrunC_checkSort]
      dsimp only
      have hne : (VExpr.sort (.succ .zero) : VExpr) ≠ .sort .zero := by intro h; cases h
      simp only [hne, ↓reduceDIte]
      have hpe10 : ArenaReconstruct.proveLevelEquiv 0 (.succ .zero) .zero = none := by
        simp [ArenaReconstruct.proveLevelEquiv, hprov10]
      rw [hpe10]
      rfl
    have hrun_fresh : ∀ {α : Type} (m : BoundedReconstruct.CoreReconM env0 0 hs0 α) (b : Nat),
        (BoundedReconstruct.runWithFreshCache m).run b =
          match m.run (b, emptyC) with
          | (.ok v, (b', _)) => (.ok v, b')
          | (.error e, (b', _)) => (.error e, b') := by
      intro α m b
      unfold BoundedReconstruct.runWithFreshCache
      rw [hrun_bind]
      change (match m.run (b, emptyC) with
        | (res, (b', _)) =>
          (do set b'; match res with | .ok v => pure v | .error e => throw e :
            BoundedReconstruct.ReconM α).run b) = _
      cases m.run (b, emptyC) with
      | mk r st => cases st with | mk b' c' => cases r <;> rfl
    have hObErr : ∀ (b : Nat),
        (BoundedReconstruct.reconstructLetObligationM [] hwfNil hwoNil 0 ob0 512 maxN {}).run (b + 5) =
          (.error targetErr, b) := by
      intro b
      unfold BoundedReconstruct.reconstructLetObligationM
      dsimp only [ob0, cenv0, hCl0, maxN] at hinfSort hensSort hdefEqErr ⊢
      erw [hrun_fresh]
      rw [hrunC_bind, show (512 : Nat) = 511 + 1 from rfl, hinfSort 511 (b + 4) .zero trivial hwf0 emptyC]
      dsimp only
      rw [hrunC_bind]
      erw [hensSort 511 (b + 3) (.sort .zero) (.sort .zero) (.succ .zero) _ emptyC]
      dsimp only
      rw [hrunC_bind, hinfSort 511 (b + 2) .zero trivial hwf0 emptyC]
      dsimp only
      have hne : (VExpr.sort (.succ .zero) : VExpr) ≠ .sort .zero := by intro h; cases h
      simp only [hne, ↓reduceDIte]
      rw [hrunC_bind, ← show (512 : Nat) = 511 + 1 from rfl, hdefEqErr b emptyC]
    have hRecObs : ∀ (b : Nat),
        (BoundedReconstruct.reconstructLetObligationsM [] hwfNil hwoNil 0 512 maxN
          (ArenaDecl.defn badUnusedLetDef).letObligations {}).run (b + 5) =
          (.error targetErr, b) := by
      intro b
      change (BoundedReconstruct.reconstructLetObligationsM [] hwfNil hwoNil 0 512 maxN [ob0] {}).run (b + 5) = _
      rw [BoundedReconstruct.reconstructLetObligationsM.eq_def]
      dsimp only
      rw [hrun_bind, hObErr b]
      rfl
    refine ⟨targetErr, ?_⟩
    unfold BoundedReconstruct.reconstructDeclBounded BoundedReconstruct.reconstructDeclBoundedWithSteps
      BoundedReconstruct.reconstructDeclBoundedM
    have h5 : ReconBudget.defaultStepBudget = 999995 + 5 := rfl
    rw [h5]
    dsimp only
    rw [hrun_bind]
    erw [hRecObs 999995]
  · intro hTr
    cases hTr with
    | letE hval hty hvalTr _ =>
      cases hty
      cases hvalTr
      exact hval
  · intro ds hallow ob hder
    exact (mm0_derives_judgmentApartInScope_sound empty_envClosed (fun _ => mem_nil_elim)
      (fun _ => mem_nil_elim) (Γ := []) (l := .sort .zero) (r := .sort .zero) (A := .sort .zero)
      hallow trivial trivial trivial trivial le_rfl hder).1

/-! ### Control N10: Forged Large-Elimination from `Prop` Refused by `Spec.Check.checkDecl` -/

/-- Valid `Nonempty (α : Type) : Prop` inductive witness (`f.level = 1`, so `largeElim = false`). -/
def nonemptyValidDecl : VInductDecl where
  uvars := 0
  params := [.sort (.succ .zero)]
  types := [{
    name := .str .anonymous "MyNonempty"
    type := .forallE (.sort (.succ .zero)) (.sort .zero)
    indices := []
    level := .zero
    ctors := [{
      name := .str (.str .anonymous "MyNonempty") "intro"
      params := [.sort (.succ .zero)]
      fields := [⟨.bvar 0, .bvar 0, .succ .zero, .nonrecursive⟩]
      ret := []
    }]
    container := none
  }]

/-- Forged `Nonempty (α : Type) : Prop` witness that lies about the field's universe (`f.level = 0`
instead of `1`), causing `VInductDecl.largeElim` to evaluate to `true` (forging large elimination
from `Prop`). -/
def nonemptyForgedLargeElimDecl : VInductDecl where
  uvars := 0
  params := [.sort (.succ .zero)]
  types := [{
    name := .str .anonymous "MyNonempty"
    type := .forallE (.sort (.succ .zero)) (.sort .zero)
    indices := []
    level := .zero
    ctors := [{
      name := .str (.str .anonymous "MyNonempty") "intro"
      params := [.sort (.succ .zero)]
      fields := [⟨.bvar 0, .bvar 0, .zero, .nonrecursive⟩]
      ret := []
    }]
    container := none
  }]

/-- **Control N10 (Large-elimination-from-`Prop` witness forgery refused by `Spec.Check.checkDecl`)**:
1. The honest `MyNonempty (α : Type) : Prop` witness has `largeElim = false` and passes
   `InductiveAdmission.checkInductStep`;
2. Forging `f.level := .zero` to flip `largeElim = true` is caught and refused by
   `InductiveAdmission.checkInductStep` (`Spec.Check.checkDecl` returns `false`, catching the
   ill-typed field universe `α : Prop` when `α : Type`). -/
theorem ctrlN10_forged_largeElim_prop_refused :
    nonemptyValidDecl.largeElim = false ∧
    nonemptyForgedLargeElimDecl.largeElim = true ∧
    InductiveAdmission.checkInductStep (fun _ => none) 64 [] nonemptyValidDecl = true ∧
    InductiveAdmission.checkInductStep (fun _ => none) 64 [] nonemptyForgedLargeElimDecl = false := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

#print axioms g_leanAlpha_eq_sound
#print axioms mm0_derivesAlpha_judgmentApart_sound
#print axioms mm0_derives_judgmentApart_sound
#print axioms mm0_checks_judgmentApart_sound
#print axioms mm0_literal_judgmentApart_sound
#print axioms mm0_modulo_judgmentApart_sound
#print axioms mm0_derivesAlpha_judgmentApartInScope_sound
#print axioms mm0_derives_judgmentApartInScope_sound
#print axioms mm0_checks_judgmentApartInScope_sound
#print axioms coreTrExprS_of_hasType_and_letObligations
#print axioms lean_mm0_conservativity_iff
#print axioms shipped_proofWitness_trust_theorem
#print axioms shipped_mmb_replay_trust_theorem
#print axioms shipped_mmb_replay_history_wf
#print axioms extra_licensed_hyps_harmless
#print axioms shipped_mmb_replay_decl_history_isErasure
#print axioms shipped_mmb_replay_decl_trust_theorem
#print axioms shipped_mmb_replay_decl_history_wf
#print axioms ctrlP1_013_pImpliesP_roundtrip
#print axioms ctrlP1_013_thmProof_roundtrip
#print axioms ctrlP1_013_formation_roundtrip
#print axioms ctrlP2_universe_byCases_roundtrip
#print axioms ctrlP2_ho_beta_roundtrip
#print axioms ctrlP3_013_conservativity_iff
#print axioms ctrlP4_def_delta_roundtrip
#print axioms ctrlP5_axiom_citation_roundtrip
#print axioms ctrlP6_let_under_binder_roundtrip
#print axioms ctrlN1_forged_has_refused
#print axioms ctrlN2_forged_equation_refused
#print axioms ctrlN3_mutated_mm0_axiom_breaks_soundness
#print axioms ctrlN4_equiv_zero_succ_refused
#print axioms ctrlN4_prop_type_conservativity
#print axioms ctrlN5_ctrl2_semClaim_vs_literal
#print axioms ctrlN6_sortAsTheorem_formation_control
#print axioms ctrlN7_forged_def_equation_refused
#print axioms ctrlN8_missing_or_forged_axiom_refused
#print axioms ctrlN9_illTyped_unused_let_refused
#print axioms ctrlN10_forged_largeElim_prop_refused

end

end Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity
