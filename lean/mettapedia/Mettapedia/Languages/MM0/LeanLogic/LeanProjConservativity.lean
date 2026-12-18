module

public import Mettapedia.Languages.MM0.LeanLogic.LeanProjAxiomSoundness
public import Mettapedia.Languages.MM0.LeanLogic.ProjStatement
public import Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge
public import Mettapedia.Languages.MM0.Formats.MMB.ProofEncodingCorrectness

/-!
# Unified End-to-End Trust Theorems for `proj.mm0` (`.unary`) and `natlit.mm0` (`.compact`)

Parameterizes Layers A, B, and D over `ProjRouteSound T mode` so that BOTH the unary projection
route (`leanProjTheory`, `.unary 64`) and the compact literal arithmetic route
(`leanNatLitTheory`, `.compact 10000`) share ONE single GSLT conservativity, MM0 kernel reflection,
and `.mmb` replay theorem (`shipped_mmb_replay_route_core` / `shipped_mmb_replay_route_end_to_end`).

All existing `.unary` names and signatures (`g_leanProj_eq_sound`,
`mm0_proj_derives_judgmentApart_sound`, `shipped_mmb_replay_proj_trust_theorem`, etc.) are
preserved verbatim as instances of the unified route theorem.

## Explicit Trust Boundaries

1. **Machine-level stock `mm0-c` boundary**: these Lean theorems verify the formalized MM0 kernel
   (`Kernel.Derives`, `ProofWitness.check`) and formalized MMB proof machine (`ProofEncoding.readExport?`).
   They do not verify stock `mm0-c`'s C source code.
2. **Model boundary**: replaying a declaration's verified MMB claims certifies `Spec.TypedDefEq`
   without constructing a set-theoretic model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.LeanProjConservativity

open Lean4Lean Kernel
open Mettapedia.Languages.Lean
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON (natLitUnaryBound)
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
open Mettapedia.OSLF.Binding (Ctx Var sameVar rename)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment signature)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT (InferenceTheory)
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.SpecParserSoundness (specVerifyBytes?)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission (BlockMap)
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge
open Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
open Mettapedia.Languages.MM0.LeanLogic.NatLitSpecTables (natLitTermIdx)
open Mettapedia.Languages.MM0.LeanLogic.StrLitSpecTables (strLitTermIdx wconjTermIdx)
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement
open Mettapedia.Languages.MM0.LeanLogic.LeanAlphaSemantics (leanSemTheory leanSemTheory_holds_iff)
open Mettapedia.Languages.MM0.LeanLogic.LeanProjSemantics
open Mettapedia.Languages.MM0.LeanLogic.LeanProjAxiomSoundness

/-! ## Section 0: Unified `ProjRouteSound T mode` Interface -/

/-- Soundness bundle for an MM0 extension `(T, mode)` above `proj.mm0`.
`(leanProjTheory, .unary 64)`, `(leanNatLitTheory, .compactNat 10000)`, and
`(leanStrLitTheory, .compact 10000 4096)` each instantiate this class once,
sharing the entire Layer A/B/D conservativity and `.mmb` replay stack. -/
class ProjRouteSound (T : Theory) (mode : LitMode)
    extends ProjExtBase T, ProjExtExpr T, ProjExtClaims T where
  tableWF_eq : tableWF T = true
  exprSort_dummyAllowed : DummyAllowedVal T exprSortIdx
  evalNatLit : mode.allowsCompactNat = true →
    ∀ {F : Frame (mm0Sig T)} {rm : RegMap T F}
      (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame (S_world T)).arity)
      {Δ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Δ} {ρ : GScope Δ} {n : Nat}
      {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) Δ exprSort},
      ReadsTerm rm env_v (projOp natLitTermIdx [encodeBnum n]) exprSort t →
      EvalExpr ρ (instF σ' t) (.lit (.natVal n))
  evalStrLit : mode.allowsCompactStr = true →
    ∀ {F : Frame (mm0Sig T)} {rm : RegMap T F}
      (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame (S_world T)).arity)
      {Δ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Δ} {ρ : GScope Δ} {s : String}
      {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) Δ exprSort},
      ReadsTerm rm env_v (projOp strLitTermIdx [encodeCPList s.toList]) exprSort t →
      EvalExpr ρ (instF σ' t) (.lit (.strVal s))
  allAxioms : ∀ (E : Spec.Env) (eqs : Spec.Equation → Prop),
    SpecEnvWF E eqs →
    ∀ (id : Nat) (ax : TheoremDecl), T.theoremSignature id = some ax → AxiomSoundAt T E eqs id
  natInductHyp : mode.allowsCompactNat = true →
    ∀ (E : Spec.Env) (eqs : Spec.Equation → Prop)
      {Γ_w : Ctx (FSig T)} (_ : AllExpr Γ_w) (Δ : Ctx (FSig T))
      {rm_w : RegMap T B_world} {env_w : VarEnv (mm0Sig T) Γ_w}
      {t : GTerm Γ_w claimSort},
      E.lookup Spec.natName = some Spec.natInductInfo →
      E.lookup Spec.natZeroName = some Spec.natZeroInfo →
      E.lookup Spec.natSuccName = some Spec.natSuccInfo →
      ReadsTerm rm_w env_w natLitNatInductApart claimSort t →
      semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm t))
  wconjHyp : mode.supportsWConj = true →
    ∀ (E : Spec.Env) (eqs : Spec.Equation → Prop)
      {Γ_w : Ctx (FSig T)} (_ : AllExpr Γ_w) (Δ : Ctx (FSig T))
      {rm_w : RegMap T B_world} {env_w : VarEnv (mm0Sig T) Γ_w}
      {l r : Preterm} {t : GTerm Γ_w claimSort},
      ReadsTerm rm_w env_w (projOp wconjTermIdx [l, r]) claimSort t →
      ∃ tl tr,
        ReadsTerm rm_w env_w l claimSort tl ∧
        ReadsTerm rm_w env_w r claimSort tr ∧
        (semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tl)) →
         semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tr)) →
         semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm t)))

theorem leanProj_exprSort_dummyAllowed : DummyAllowedVal leanProjTheory exprSortIdx := by
  refine ⟨{ pure := false, strict := false, provable := false, free := false }, ?_, rfl, rfl⟩
  decide

/-- Unary `proj.mm0` instance of `ProjRouteSound`. -/
instance projUnary_routeSound : ProjRouteSound leanProjTheory (.unary natLitUnaryBound) where
  tableWF_eq := leanProjTheory_tableWF
  exprSort_dummyAllowed := leanProj_exprSort_dummyAllowed
  evalNatLit h := by cases h
  evalStrLit h := by cases h
  allAxioms E eqs _ id _ found := all_axioms_sound E eqs ⟨id, leanProjTheory_thm_lt found⟩
  natInductHyp h := by cases h
  wconjHyp h := by cases h

/-! ## Section 1: Generic Public Context Reading over Any `ProjExtBase T` -/

section GenericRoute

variable {T : Theory} [B_ext : ProjExtBase T]

/-- Native object context of `k` expression variables over `T`. -/
def routeExprCtx (T : Theory) [ProjExtBase T] (k : Nat) : Ctx (mm0Sig T) :=
  List.replicate k exprSort

theorem routeAllExpr_exprCtx (T : Theory) [ProjExtBase T] (k : Nat) :
    AllExpr (routeExprCtx T k) :=
  fun _ hs => (List.mem_replicate.mp hs).2

/-- De Bruijn variable at position `i < k` inside `routeExprCtx T k`. -/
def routeVarAt (T : Theory) [ProjExtBase T] : (k i : Nat) → i < k → Var (routeExprCtx T k) exprSort
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => .zero
  | k + 1, i + 1, h => .succ (routeVarAt T k i (Nat.lt_of_succ_lt_succ h))

/-- Position index of a variable in `routeExprCtx T k`. -/
def routeVarIdx : {k : Nat} → {s : MM0Sort T} → Var (routeExprCtx T k) s → Nat
  | 0, _, v => nomatch v
  | _ + 1, _, .zero => 0
  | _ + 1, _, .succ v => routeVarIdx v + 1

theorem routeVarIdx_lt : ∀ {k : Nat} {s : MM0Sort T} (v : Var (routeExprCtx T k) s),
    routeVarIdx v < k
  | 0, _, v => nomatch v
  | _ + 1, _, .zero => Nat.zero_lt_succ _
  | _ + 1, _, .succ v => Nat.succ_lt_succ (routeVarIdx_lt v)

theorem routeVarAt_varIdx : ∀ {k : Nat} {s : MM0Sort T} (v : Var (routeExprCtx T k) s),
    (⟨exprSort, routeVarAt T k (routeVarIdx v) (routeVarIdx_lt v)⟩ :
      Σ s', Var (routeExprCtx T k) s') = ⟨s, v⟩
  | 0, _, v => nomatch v
  | _ + 1, _, .zero => rfl
  | k + 1, s, .succ v => by
      have ih := routeVarAt_varIdx v
      have hs : exprSort = s := congrArg Sigma.fst ih
      subst hs
      have hv := eq_of_heq (Sigma.mk.inj_iff.mp ih).2
      exact congrArg (fun (w : Var (routeExprCtx T k) exprSort) =>
        (⟨exprSort, (Var.succ w : Var (routeExprCtx T (k + 1)) exprSort)⟩ :
          Σ s', Var (routeExprCtx T (k + 1)) s')) hv

theorem routeSameVar_varAt_iff : ∀ {k i j : Nat} (hi : i < k) (hj : j < k),
    sameVar (S := mm0Sig T) (routeVarAt T k i hi) (routeVarAt T k j hj) = true ↔ i = j
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ + 1, 0, 0, _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | _ + 1, 0, _ + 1, _, _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | _ + 1, _ + 1, 0, _, _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | k + 1, i + 1, j + 1, hi, hj => by
      have ih := routeSameVar_varAt_iff (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
      change sameVar (S := mm0Sig T)
          (routeVarAt T k i (Nat.lt_of_succ_lt_succ hi))
          (routeVarAt T k j (Nat.lt_of_succ_lt_succ hj)) = true ↔ i + 1 = j + 1
      rw [ih]; omega

/-- Variable environment matching `pubCtx k` over `T`. -/
def routeEnvPub (T : Theory) [ProjExtBase T] (k : Nat) : VarEnv (mm0Sig T) (routeExprCtx T k)
  | 0 => none
  | i + 1 => if h : i < k then some ⟨exprSort, routeVarAt T k i h⟩ else none

/-- Regular-variable map matching the single `world` variable `0` of `pubCtx k`. -/
def routeRegMap_world (T : Theory) [ProjExtBase T] : RegMap T B_world
  | 0 => some ⟨(), []⟩
  | _ + 1 => none

theorem routePubCtx_wf (T : Theory) [B : ProjExtBase T] (k : Nat) :
    Context.WellFormed T.sortSignature (pubCtx k) := by
  induction k with
  | zero =>
      have h0 : T.sortSignature worldSortIdx = some { pure := false, strict := true, provable := false, free := false } := by
        rw [B.sort_ext worldSortIdx (by decide)]; decide
      exact (Context.check_iff T.sortSignature [.regular worldSortIdx ∅]).mp (by
        simp [Context.check, Context.checkFrom, Context.checkBinder, h0])
  | succ k ih =>
      have heq : pubCtx (k + 1) = pubCtx k ++ [Binder.bound exprSortIdx] := by
        simp [pubCtx, List.replicate_succ']
      rw [heq]
      have hsort : T.sortSignature exprSortIdx =
          some { pure := false, strict := false, provable := false, free := false } := by
        rw [B.sort_ext exprSortIdx (by decide)]; decide
      exact context_wf_append_bound ih hsort rfl

private theorem routeBoundDeps_empty (bs : Context) : boundDeps bs ∅ = [] := by
  simp [boundDeps]

theorem routePubCtxReading (T : Theory) [ProjExtBase T] (k : Nat) :
    CtxReading T (pubCtx k) (routeExprCtx T k) (routeEnvPub T k) B_world (routeRegMap_world T) where
  bound_some i s hi := by
    cases i with
    | zero => simp [pubCtx] at hi
    | succ j =>
        simp only [pubCtx, List.getElem?_cons_succ, List.getElem?_replicate] at hi
        split at hi
        · rename_i hlt; cases hi
          exact ⟨exprSort, routeVarAt T k j hlt, rfl, by simp [routeEnvPub, hlt]⟩
        · cases hi
  env_some_bound i s v he := by
    cases i with
    | zero => simp [routeEnvPub] at he
    | succ j =>
        simp only [routeEnvPub] at he
        split at he
        · rename_i hlt; cases he
          exact pubCtx_bound (Nat.succ_le_succ (Nat.zero_le j)) (Nat.succ_le_of_lt hlt)
        · cases he
  reg_none j s deps hj := by
    cases j with
    | zero => rfl
    | succ i =>
        simp only [pubCtx, List.getElem?_cons_succ, List.getElem?_replicate] at hj
        split at hj <;> cases hj
  env_inj i₁ i₂ s₁ s₂ v₁ v₂ h1 h2 hs := by
    cases i₁ with
    | zero => simp [routeEnvPub] at h1
    | succ j₁ =>
        cases i₂ with
        | zero => simp [routeEnvPub] at h2
        | succ j₂ =>
            simp only [routeEnvPub] at h1 h2
            split at h1
            · split at h2
              · rename_i hlt1 hlt2; cases h1; cases h2
                have := (routeSameVar_varAt_iff hlt1 hlt2).mp hs; omega
              · cases h2
            · cases h1
  env_surj s v := ⟨routeVarIdx v + 1, by
    simp only [routeEnvPub, routeVarIdx_lt v, ↓reduceDIte]
    exact congrArg some (routeVarAt_varIdx v)⟩
  reg_some j s deps hj := by
    cases j with
    | zero =>
        simp only [pubCtx, List.getElem?_cons_zero, Option.some.injEq] at hj; cases hj
        exact ⟨(), [], rfl, rfl, (routeBoundDeps_empty _).symm, .nil⟩
    | succ i =>
        simp only [pubCtx, List.getElem?_cons_succ, List.getElem?_replicate] at hj
        split at hj <;> cases hj
  reg_some_ctx j u depIdxs hr := by
    cases j with
    | zero =>
        simp only [routeRegMap_world, Option.some.injEq] at hr; cases hr
        exact ⟨worldSortIdx, ∅, rfl, rfl, (routeBoundDeps_empty _).symm⟩
    | succ _ => simp [routeRegMap_world] at hr

theorem route_readsTerm_of_claimHasType {T : Theory} [ProjExtBase T] (htwf : tableWF T = true)
    {base : Nat} {f : Preterm}
    (hty : Preterm.HasType T.termSignature (pubCtx base) f [] claimSortIdx) :
    ∃ t : GTerm (routeExprCtx T base) claimSort,
      ReadsTerm (routeRegMap_world T) (routeEnvPub T base) f claimSort t := by
  obtain ⟨ms, t, hms, hread⟩ :=
    ReadsTerm.of_hasType htwf (routePubCtx_wf T base) (routePubCtxReading T base) hty
  have hmsEq : ms = claimSort := Subtype.ext hms
  subst hmsEq
  exact ⟨t, hread⟩

theorem route_hypsJ_of_hasType {T : Theory} [ProjExtBase T] (htwf : tableWF T = true)
    {base : Nat} :
    ∀ (hs : List Preterm),
      (∀ f ∈ hs, Preterm.HasType T.termSignature (pubCtx base) f [] claimSortIdx) →
      ∃ hypsJ : List (Judgment (mm0JudgeArity T) B_world),
        List.Forall₂
          (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B_world) =>
            ∃ t, j = ⟨j.head, routeExprCtx T base, .cons t .nil⟩ ∧
              ReadsTerm (routeRegMap_world T) (routeEnvPub T base) h j.head.val t)
          hs hypsJ
  | [], _ => ⟨[], .nil⟩
  | f :: fs, hty => by
      obtain ⟨t, hread⟩ := route_readsTerm_of_claimHasType htwf (hty f List.mem_cons_self)
      obtain ⟨rest, hrest⟩ := route_hypsJ_of_hasType htwf fs (fun g hg => hty g (List.mem_cons_of_mem _ hg))
      exact ⟨⟨claimHead, routeExprCtx T base, .cons t .nil⟩ :: rest, .cons ⟨t, rfl, hread⟩ hrest⟩

end GenericRoute

/-! ## Section 2: Unified Layers A, B, and D over `ProjRouteSound T mode` -/

section UnifiedRouteSoundness

variable {T : Theory} {mode : LitMode} [R : ProjRouteSound T mode]

/-- Unified GSLT translation for any `ProjRouteSound T mode`. -/
def mm0RouteToLeanTranslation (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ_w : Ctx (mm0Sig T)} (hΓw : AllExpr Γ_w)
    {rm_w : RegMap T B_world} {env_w : VarEnv (mm0Sig T) Γ_w}
    {hs : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity T) B_world)}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApartWith mode E eqs hs)
    (hfa : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B_world) =>
        ∃ t, j = ⟨j.head, Γ_w, .cons t .nil⟩ ∧ ReadsTerm rm_w env_w h j.head.val t)
      hs hypsJ) :
    InferenceTheory.Translation (exprG_LeanProjTheory hypsJ) leanSemTheory :=
  mm0ExtToLeanTranslation E eqs
    (R.allAxioms E eqs hwf)
    (fun idx Δ σ => worldHyp_sound_with (mode := mode) E eqs hΓw
      (fun hcomp => R.evalNatLit hcomp (σ_world T))
      (fun hstr => R.evalStrLit hstr (σ_world T))
      (fun hcomp Δ' => R.natInductHyp hcomp E eqs hΓw Δ')
      (fun hw Δ' => R.wconjHyp hw E eqs hΓw Δ')
      hwf hlic hfa idx Δ σ)

theorem g_route_holds_semJudgment (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ_w : Ctx (mm0Sig T)} (hΓw : AllExpr Γ_w)
    {rm_w : RegMap T B_world} {env_w : VarEnv (mm0Sig T) Γ_w}
    {hs : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity T) B_world)}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApartWith mode E eqs hs)
    (hfa : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B_world) =>
        ∃ t, j = ⟨j.head, Γ_w, .cons t .nil⟩ ∧ ReadsTerm rm_w env_w h j.head.val t)
      hs hypsJ)
    {j : FJudgment T} (hΓ : AllExpr j.context)
    (hholds : (G_LeanProj hypsJ).Holds (B := emptyFrame (S_world T)) j) :
    semJudgment E eqs j :=
  (leanSemTheory_holds_iff _).mp
    ((mm0RouteToLeanTranslation (mode := mode) E eqs hΓw hwf hlic hfa).holds
      ((exprG_LeanProjTheory_holds_iff hypsJ j hΓ).mpr hholds))

theorem typedDefEq_of_semClaimTerm_projJudgmentApartWith
    {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {Γ : Ctx (mm0Sig T)}
    {rm_w : RegMap T B_world} {env_w : VarEnv (mm0Sig T) Γ}
    {U : Nat} {l r A : Spec.Expr} {pt : Preterm}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hpt : projJudgmentApartWith mode U l r A = some pt)
    {tC : GTerm Γ claimSort}
    (hread : ReadsTerm rm_w env_w pt claimSort tC)
    (hsem : semClaimTerm E eqs (freezeTerm tC)) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe [] l r A := by
  unfold projJudgmentApartWith at hpt
  cases hlEq : projExprApartWith mode l with
  | none => simp [hlEq] at hpt
  | some tl =>
      cases hrEq : projExprApartWith mode r with
      | none => simp [hlEq, hrEq] at hpt
      | some tr =>
          cases hAEq : projExprApartWith mode A with
          | none => simp [hlEq, hrEq, hAEq] at hpt
          | some tA =>
              simp only [hlEq, hrEq, hAEq, Option.bind_eq_bind, Option.bind_some,
                Option.pure_def, Option.some.injEq] at hpt
              subst hpt
              have hread' : ReadsTerm rm_w env_w
                  (.app (.app (.app (.app (.app (.app (.term 43) world) (num U)) (.term 15))
                    tl) tr) tA) claimSort tC := hread
              obtain ⟨_, tn, tG, ta, tb, tAt, _, hn, hG, ha, hb, hAread, hEq⟩ :=
                reads_eq (σ_world T) E eqs hread'
              rw [instF_world_eq_freeze tC] at hEq
              have hsem' := hEq.mp hsem
              rw [reads_num_den (σ_world T) hn, reads_empty (σ_world T) hG] at hsem'
              obtain ⟨ea, eb, eA, hea, heb, heA, hdef⟩ := hsem' [] (fun _ => none) .empty
              have haEq : ea = l := hea.unique (readsTerm_projExprApartWith_eval (σ_world T) (fun hcomp => R.evalNatLit hcomp (σ_world T)) (fun hstr => R.evalStrLit hstr (σ_world T)) hl hlEq ha _)
              have hbEq : eb = r := heb.unique (readsTerm_projExprApartWith_eval (σ_world T) (fun hcomp => R.evalNatLit hcomp (σ_world T)) (fun hstr => R.evalStrLit hstr (σ_world T)) hr hrEq hb _)
              have hAEq' : eA = A := heA.unique (readsTerm_projExprApartWith_eval (σ_world T) (fun hcomp => R.evalNatLit hcomp (σ_world T)) (fun hstr => R.evalStrLit hstr (σ_world T)) hA hAEq hAread _)
              subst haEq; subst hbEq; subst hAEq'
              exact hdef

/-- **Unified Layer A (GSLT Soundness for `(T, mode)`)**. -/
theorem g_route_eq_sound {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {Γ : Ctx (mm0Sig T)} (hΓ : AllExpr Γ)
    {rm_w : RegMap T B_world} {env_w : VarEnv (mm0Sig T) Γ}
    {hs : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity T) B_world)}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApartWith mode E eqs hs)
    (hfa : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B_world) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm rm_w env_w h j.head.val t)
      hs hypsJ)
    {U : Nat} {l r A : Spec.Expr} {pt : Preterm}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hpt : projJudgmentApartWith mode U l r A = some pt)
    {tC : GTerm Γ claimSort}
    (hread : ReadsTerm rm_w env_w pt claimSort tC)
    (hholds : (G_LeanProj hypsJ).Holds (B := emptyFrame (S_world T))
      (freezeJudgment ⟨claimHead, Γ, .cons tC .nil⟩)) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe [] l r A :=
  typedDefEq_of_semClaimTerm_projJudgmentApartWith (mode := mode) hl hr hA hpt hread
    (g_route_holds_semJudgment (mode := mode) E eqs hΓ hwf hlic hfa hΓ hholds)

/-- **Unified Layer B.1 (`DerivesAlpha` Soundness for `(T, mode)`)**. -/
theorem mm0_route_derivesAlpha_judgmentApart_sound
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {U base : Nat}
    {hs : List Preterm} {l r A : Spec.Expr} {pt : Preterm}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApartWith mode E eqs hs)
    (hhypsTyped : ∀ f ∈ hs, Preterm.HasType T.termSignature (pubCtx base) f [] claimSortIdx)
    (hconclTyped : Preterm.HasType T.termSignature (pubCtx base) pt [] claimSortIdx)
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hpt : projJudgmentApartWith mode U l r A = some pt)
    (hder : DerivesAlpha T (pubCtx base) hs pt) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe [] l r A := by
  obtain ⟨hypsJ, hfa⟩ := route_hypsJ_of_hasType R.tableWF_eq hs hhypsTyped
  obtain ⟨tC, hread⟩ := route_readsTerm_of_claimHasType R.tableWF_eq hconclTyped
  have hhypsBelow : ∀ f ∈ hs, Preterm.VarsBelow (pubCtx base).length f :=
    fun f hf => (hhypsTyped f hf).varsBelow
  have hholds := derivesAlpha_sound R.tableWF_eq (routePubCtx_wf T base)
    (routePubCtxReading T base) hhypsBelow hfa (hd := claimHead) hread hder
  exact g_route_eq_sound (mode := mode) (routeAllExpr_exprCtx T base) hwf hlic hfa hl hr hA hpt hread hholds

/-- **Unified Layer B.2 (`Kernel.Derives` Soundness for `(T, mode)`)**. -/
theorem mm0_route_derives_judgmentApart_sound
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {U base : Nat} {ds : List Nat}
    {hs : List Preterm} {l r A : Spec.Expr} {pt : Preterm}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApartWith mode E eqs hs)
    (hhypsTyped : ∀ f ∈ hs, Preterm.HasType T.termSignature (pubCtx base) f [] claimSortIdx)
    (hconclTyped : Preterm.HasType T.termSignature (pubCtx base) pt [] claimSortIdx)
    (hallow : ∀ s ∈ ds, DummyAllowedVal T s)
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hpt : projJudgmentApartWith mode U l r A = some pt)
    (hder : Kernel.Derives T.termSignature (fun _ => none)
      T.theoremSignature (pubCtx base ++ ds.map Binder.bound) hs pt) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe [] l r A := by
  have hdefFree : T.definitionSignature = fun _ => none := by
    funext i; exact tableWF_defFree R.tableWF_eq i
  have hder' : Kernel.Derives T.termSignature T.definitionSignature
      T.theoremSignature (pubCtx base ++ ds.map Binder.bound) hs pt := by
    rw [hdefFree]; exact hder
  exact mm0_route_derivesAlpha_judgmentApart_sound (mode := mode) hwf hlic hhypsTyped hconclTyped hl hr hA hpt
    (DerivesAlpha.of_derives_with_dummies R.tableWF_eq hallow hconclTyped.varsBelow hder')

/-- **Unified Layer B.3 (`ProofWitness.check` Soundness for `(T, mode)`)**. -/
theorem mm0_route_checks_judgmentApart_sound
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {U base numDummies : Nat}
    {hs : List Preterm} {pf : Kernel.ProofWitness} {l r A : Spec.Expr} {pt : Preterm}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApartWith mode E eqs hs)
    (hhypsTyped : ∀ f ∈ hs, Preterm.HasType T.termSignature (pubCtx base) f [] claimSortIdx)
    (hconclTyped : Preterm.HasType T.termSignature (pubCtx base) pt [] claimSortIdx)
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hpt : projJudgmentApartWith mode U l r A = some pt)
    (hcheck : Kernel.ProofWitness.check T.termSignature (fun _ => none)
      T.theoremSignature (pubCtx (base + numDummies)) hs pf pt = true) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe [] l r A := by
  have hder := ((Kernel.ProofWitness.check_iff _ _ _ _ _ _ _).mp hcheck).derives
  have hctx : pubCtx (base + numDummies) =
      pubCtx base ++ (List.replicate numDummies exprSortIdx).map Binder.bound := by
    simpa [List.map_replicate] using (pubCtx_append_dummies base numDummies).symm
  rw [hctx] at hder
  refine mm0_route_derives_judgmentApart_sound (mode := mode) hwf hlic hhypsTyped hconclTyped ?_ hl hr hA hpt hder
  intro s hsMem
  rw [(List.mem_replicate.mp hsMem).2]
  exact R.exprSort_dummyAllowed

/-- **Unified Layer D (Core `.mmb` Replay Trust Theorem for `(T, mode)`)**. -/
theorem shipped_mmb_replay_route_core
    {hist : List ProjAdmittedEntry}
    (hnd : ((hist.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup)
    (hstruct : ∀ e ∈ hist, ∀ r ∈ e.structInfos,
      r.DeclaredIn e.constInfos)
    (hwf : SpecEnvWF (specEnvOfProjHistory hist) (specEqsOfProjHistory hist))
    {baseRules : Nat} {file : ByteArray} {expected : List TheoremDecl}
    {result : Tables × List Decode.DecodedStatement}
    (checked : ProofEncoding.readExport? T baseRules file expected = some result)
    {base U : Nat} {hs : List Preterm} {l r A : Spec.Expr} {pt : Preterm}
    (hmem : (⟨pubCtx base, hs, pt⟩ : TheoremDecl) ∈ expected)
    (hlicCheck : checkProjDeclWorldFactsWith mode hist hs = true)
    (hhypsTyped : ∀ f ∈ hs, Preterm.HasType T.termSignature (pubCtx base) f [] claimSortIdx)
    (hconclTyped : Preterm.HasType T.termSignature (pubCtx base) pt [] claimSortIdx)
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hpt : projJudgmentApartWith mode U l r A = some pt) :
    Spec.TypedDefEq true .strictNeverZero
      (specEnvOfProjHistory hist) (specEqsOfProjHistory hist) U .safe [] l r A := by
  obtain ⟨ds, hallow, hder⟩ := ProofEncoding.readExport_derives_with_sorts checked hmem
  have hlic : LicensedProjApartWith mode (specEnvOfProjHistory hist) (specEqsOfProjHistory hist) hs :=
    checkProjDeclWorldFactsWith_licensed hnd hstruct hlicCheck
  exact mm0_route_derives_judgmentApart_sound (mode := mode) hwf hlic hhypsTyped hconclTyped hallow hl hr hA hpt hder

/-- **Unified End-to-End Trust Theorem (`buildProjDeclStatementsWith` + `ProofEncoding.readExport?`)**:
starts ONLY from the independent statement builder `buildProjDeclStatementsWith mode vOf (earlier ++ d :: later) = .ok ss`
and the formalized MMB proof-machine replay `ProofEncoding.readExport? T (modeRuleNames mode).size file expected = some result`.
Requires ZERO external `Nodup`, `hstruct`, `SpecEnvWF`, or `EnvClosed` premises (all discharged
internally from `built`!). -/
theorem shipped_mmb_replay_route_end_to_end
    {vOf : BlockMap}
    {earlier : List (ArenaProjDeclM mode)} {d : ArenaProjDeclM mode} {later : List (ArenaProjDeclM mode)}
    {ss : List (PublicProjDeclStatementM mode)}
    (built : buildProjDeclStatementsWith mode vOf (earlier ++ d :: later) = .ok ss)
    {baseRules : Nat} {file : ByteArray} {expected : List TheoremDecl}
    {result : Tables × List Decode.DecodedStatement}
    (checked : ProofEncoding.readExport? T baseRules file expected = some result)
    {base U : Nat} {hs : List Preterm} {l r A : Spec.Expr} {pt : Preterm}
    (hmem : (⟨pubCtx base, hs, pt⟩ : TheoremDecl) ∈ expected)
    (hlicCheck : checkProjDeclWorldFactsWith mode
      (earlier.filterMap (ProjAdmittedEntry.ofDeclWithBlocks vOf)) hs = true)
    (hhypsTyped : ∀ f ∈ hs, Preterm.HasType T.termSignature (pubCtx base) f [] claimSortIdx)
    (hconclTyped : Preterm.HasType T.termSignature (pubCtx base) pt [] claimSortIdx)
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hpt : projJudgmentApartWith mode U l r A = some pt) :
    let hist := earlier.filterMap (ProjAdmittedEntry.ofDeclWithBlocks vOf)
    Spec.TypedDefEq true .strictNeverZero
      (specEnvOfProjHistory hist) (specEqsOfProjHistory hist) U .safe [] l r A := by
  obtain ⟨hist, _, hhistEq, hinv, _, _, _⟩ := buildProjDeclStatementsWith_split built
  subst hhistEq
  exact shipped_mmb_replay_route_core (T := T) (mode := mode)
    hinv.nodup hinv.structSound hinv.toSpecEnvWF checked hmem hlicCheck hhypsTyped hconclTyped hl hr hA hpt

end UnifiedRouteSoundness

/-! ## Section 3: Preserved `.unary` (`proj.mm0`) Instance Names & Exact Signatures -/

abbrev projExprCtx := routeExprCtx leanProjTheory
abbrev projAllExpr_exprCtx := routeAllExpr_exprCtx leanProjTheory
abbrev projVarAt := routeVarAt leanProjTheory
abbrev projVarIdx := @routeVarIdx leanProjTheory _
abbrev projVarIdx_lt := @routeVarIdx_lt leanProjTheory _
abbrev projVarAt_varIdx := @routeVarAt_varIdx leanProjTheory _
abbrev projSameVar_varAt_iff := @routeSameVar_varAt_iff leanProjTheory _
abbrev projEnvPub := routeEnvPub leanProjTheory
abbrev projRegMap_world := routeRegMap_world leanProjTheory
abbrev projPubCtx_wf := routePubCtx_wf leanProjTheory
abbrev projPubCtxReading := routePubCtxReading leanProjTheory

theorem proj_readsTerm_of_claimHasType {base : Nat} {f : Preterm}
    (hty : Preterm.HasType leanProjTheory.termSignature (pubCtx base) f [] claimSortIdx) :
    ∃ t : GTerm (projExprCtx base) claimSort,
      ReadsTerm projRegMap_world (projEnvPub base) f claimSort t :=
  route_readsTerm_of_claimHasType leanProjTheory_tableWF hty

theorem proj_hypsJ_of_hasType {base : Nat} (hs : List Preterm)
    (hty : ∀ f ∈ hs, Preterm.HasType leanProjTheory.termSignature (pubCtx base) f [] claimSortIdx) :
    ∃ hypsJ : List (Judgment (mm0JudgeArity leanProjTheory) B_world),
      List.Forall₂
        (fun (h : Preterm) (j : Judgment (mm0JudgeArity leanProjTheory) B_world) =>
          ∃ t, j = ⟨j.head, projExprCtx base, .cons t .nil⟩ ∧
            ReadsTerm projRegMap_world (projEnvPub base) h j.head.val t)
        hs hypsJ :=
  route_hypsJ_of_hasType leanProjTheory_tableWF hs hty

theorem typedDefEq_of_semClaimTerm_projJudgmentApart
    {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {Γ : Ctx (mm0Sig leanProjTheory)}
    {rm_w : RegMap leanProjTheory B_world} {env_w : VarEnv (mm0Sig leanProjTheory) Γ}
    {U : Nat} {l r A : Spec.Expr} {pt : Preterm}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hpt : projJudgmentApart U l r A = some pt)
    {tC : GTerm Γ claimSort}
    (hread : ReadsTerm rm_w env_w pt claimSort tC)
    (hsem : semClaimTerm E eqs (freezeTerm tC)) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe [] l r A :=
  typedDefEq_of_semClaimTerm_projJudgmentApartWith (T := leanProjTheory) (mode := .unary natLitUnaryBound)
    hl hr hA hpt hread hsem

theorem g_leanProj_eq_sound {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {Γ : Ctx (mm0Sig leanProjTheory)} (hΓ : AllExpr Γ)
    {rm_w : RegMap leanProjTheory B_world} {env_w : VarEnv (mm0Sig leanProjTheory) Γ}
    {hs : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity leanProjTheory) B_world)}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApart E eqs hs)
    (hfa : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity leanProjTheory) B_world) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm rm_w env_w h j.head.val t)
      hs hypsJ)
    {U : Nat} {l r A : Spec.Expr} {pt : Preterm}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hpt : projJudgmentApart U l r A = some pt)
    {tC : GTerm Γ claimSort}
    (hread : ReadsTerm rm_w env_w pt claimSort tC)
    (hholds : (G_LeanProj hypsJ).Holds (B := emptyFrame (S_world leanProjTheory))
      (freezeJudgment ⟨claimHead, Γ, .cons tC .nil⟩)) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe [] l r A :=
  g_route_eq_sound (T := leanProjTheory) (mode := .unary natLitUnaryBound)
    hΓ hwf hlic hfa hl hr hA hpt hread hholds

theorem mm0_proj_derivesAlpha_judgmentApart_sound
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {U base : Nat}
    {hs : List Preterm} {l r A : Spec.Expr} {pt : Preterm}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApart E eqs hs)
    (hhypsTyped : ∀ f ∈ hs, Preterm.HasType leanProjTheory.termSignature (pubCtx base) f [] claimSortIdx)
    (hconclTyped : Preterm.HasType leanProjTheory.termSignature (pubCtx base) pt [] claimSortIdx)
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hpt : projJudgmentApart U l r A = some pt)
    (hder : DerivesAlpha leanProjTheory (pubCtx base) hs pt) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe [] l r A :=
  mm0_route_derivesAlpha_judgmentApart_sound (T := leanProjTheory) (mode := .unary natLitUnaryBound)
    hwf hlic hhypsTyped hconclTyped hl hr hA hpt hder

theorem mm0_proj_derives_judgmentApart_sound
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {U base : Nat} {ds : List Nat}
    {hs : List Preterm} {l r A : Spec.Expr} {pt : Preterm}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApart E eqs hs)
    (hhypsTyped : ∀ f ∈ hs, Preterm.HasType leanProjTheory.termSignature (pubCtx base) f [] claimSortIdx)
    (hconclTyped : Preterm.HasType leanProjTheory.termSignature (pubCtx base) pt [] claimSortIdx)
    (hallow : ∀ s ∈ ds, DummyAllowedVal leanProjTheory s)
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hpt : projJudgmentApart U l r A = some pt)
    (hder : Kernel.Derives leanProjTheory.termSignature (fun _ => none)
      leanProjTheory.theoremSignature (pubCtx base ++ ds.map Binder.bound) hs pt) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe [] l r A :=
  mm0_route_derives_judgmentApart_sound (T := leanProjTheory) (mode := .unary natLitUnaryBound)
    hwf hlic hhypsTyped hconclTyped hallow hl hr hA hpt hder

theorem mm0_proj_checks_judgmentApart_sound
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {U base numDummies : Nat}
    {hs : List Preterm} {pf : Kernel.ProofWitness} {l r A : Spec.Expr} {pt : Preterm}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApart E eqs hs)
    (hhypsTyped : ∀ f ∈ hs, Preterm.HasType leanProjTheory.termSignature (pubCtx base) f [] claimSortIdx)
    (hconclTyped : Preterm.HasType leanProjTheory.termSignature (pubCtx base) pt [] claimSortIdx)
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hpt : projJudgmentApart U l r A = some pt)
    (hcheck : Kernel.ProofWitness.check leanProjTheory.termSignature (fun _ => none)
      leanProjTheory.theoremSignature (pubCtx (base + numDummies)) hs pf pt = true) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe [] l r A :=
  mm0_route_checks_judgmentApart_sound (T := leanProjTheory) (mode := .unary natLitUnaryBound)
    hwf hlic hhypsTyped hconclTyped hl hr hA hpt hcheck

/-- **Layer D (`shipped_mmb_replay_proj_trust_theorem`, `.unary` instance of `shipped_mmb_replay_route_core`)**:
preserved with its exact original name and signature. -/
theorem shipped_mmb_replay_proj_trust_theorem
    {hist : List ProjAdmittedEntry}
    (hnd : ((hist.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup)
    (hstruct : ∀ e ∈ hist, ∀ r ∈ e.structInfos,
      r.DeclaredIn e.constInfos)
    (hwf : SpecEnvWF (specEnvOfProjHistory hist) (specEqsOfProjHistory hist))
    {file : ByteArray} {expected : List TheoremDecl}
    {result : Tables × List Decode.DecodedStatement}
    (checked : ProofEncoding.readExport? leanProjTheory projRuleNames.size file expected = some result)
    {base U : Nat} {hs : List Preterm} {l r A : Spec.Expr} {pt : Preterm}
    (hmem : (⟨pubCtx base, hs, pt⟩ : TheoremDecl) ∈ expected)
    (hlicCheck : checkProjDeclWorldFacts hist hs = true)
    (hhypsTyped : ∀ f ∈ hs, Preterm.HasType leanProjTheory.termSignature (pubCtx base) f [] claimSortIdx)
    (hconclTyped : Preterm.HasType leanProjTheory.termSignature (pubCtx base) pt [] claimSortIdx)
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hpt : projJudgmentApart U l r A = some pt) :
    specVerifyBytes? leanProjBytes leanProjDecls = some leanProjTheory ∧
    Spec.TypedDefEq true .strictNeverZero
      (specEnvOfProjHistory hist) (specEqsOfProjHistory hist) U .safe [] l r A :=
  ⟨leanProjTheory_verified,
    shipped_mmb_replay_route_core (T := leanProjTheory) (mode := .unary natLitUnaryBound)
      hnd hstruct hwf checked hmem hlicCheck hhypsTyped hconclTyped hl hr hA hpt⟩

end Mettapedia.Languages.MM0.LeanLogic.LeanProjConservativity
