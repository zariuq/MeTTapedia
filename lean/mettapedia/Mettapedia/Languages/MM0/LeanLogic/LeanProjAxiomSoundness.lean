module

public import Mettapedia.Languages.MM0.LeanLogic.LeanProjCoreAxioms
public import Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding

/-!
# Soundness of All 109 Certified Axioms of `proj.mm0` and GSLT Translation into `Spec.TypedDefEq`

Proves all 27 new table-generated `AxiomSoundAt E eqs id` obligations (`82..108`) of
`ProjSpecTables.leanProjTheory` against `Spec.TypedDefEq true .strictNeverZero E eqs U .safe`,
combines them with the 82 inherited proofs from `LeanProjCoreAxioms` into `all_axioms_sound`
(`∀ id : Fin 109, AxiomSoundAt E eqs id.val`), proves `worldHyp_sound` for all licensed world
hypotheses (`has`, `delta equation`, `extra equation`, `structInfo`, `structEtaInfo`), and
constructs the GSLT `InferenceTheory.Translation`
`mm0ProjToLeanTranslation : exprG_LeanProjTheory hypsJ ⟶ leanSemTheory`.

**Literal walks up to alpha.** The specification's projection rules walk a declared telescope
literally, on de Bruijn expressions. MM0's binders are named, so its rules state each step of a
walk as a product up to alpha-equivalence, `alpha r (pi x D B)`, which also lets a proof rename
the binder apart from the argument it substitutes. The reading of MM0 terms forgets binder
names: `alpha a b` holds exactly when `a` and `b` read to one native-binder term (`reads_alpha`),
and that term evaluates to at most one de Bruijn expression (`EvalExpr.unique`). So an alpha
premise gives each walk step the literal product the specification's walk requires.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.LeanProjAxiomSoundness

open Lean4Lean Kernel
open Mettapedia.Languages.Lean
open Mettapedia.OSLF.Binding (Signature Ctx Var Args MetaArity Ren Sub
  rename renameArgs weaken weakenVar liftRen liftSub argsToSub sameVar sameVar_self
  rename_bind bind_rename rename_comp rename_id)
open Mettapedia.OSLF.Binding.ContextualFamily (signature instantiate instantiateArgs
  instantiate_rename instantiate_generator generator Judgment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT (InferenceTheory)
open Mettapedia.GSLT.Compilation.Hosting.Premises (ContextualInference)
open Mettapedia.GSLT.Compilation.Correctness (Presentation)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness
open Mettapedia.Languages.MM0.LeanLogic hiding bind Assignment Term
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
open Mettapedia.Languages.MM0.LeanLogic.NatLitSpecTables (natLitTermIdx)
open Mettapedia.Languages.MM0.LeanLogic.StrLitSpecTables (strLitTermIdx wconjTermIdx)
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON (natLitUnaryBound)
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON (LitMode)
open Mettapedia.Languages.MM0.LeanLogic.LeanAlphaSemantics
  (SemName FreeIn FreeInArgs freeIn_rename_iff not_freeIn_rename_of_avoid rename_congr_freeIn
   rename_inj_freeIn weaken_inj argHead0 argHead argTail argHead0_cons argTail_cons
   leanSemTheory leanSemTheory_holds_iff lookupVarArgs_to_ren ctxVars_var_pos allowedVarsIdx_getElem)
open Mettapedia.Languages.MM0.LeanLogic.LeanProjSemantics

/-! ## Section 1: Helpers for `appN`, `List.range`, and `hasLooseBVar` under `EvalExpr` -/

private theorem specExpr_appN_append (h : Spec.Expr) (xs ys : List Spec.Expr) :
    (h.appN xs).appN ys = h.appN (xs ++ ys) := by
  induction xs generalizing h with
  | nil => rfl
  | cons a as ih => exact ih (.app h a)

private theorem list_range_proj_step (nm : Lean.Name) (ee : Spec.Expr) {j hi : Nat} (hlt : j + 1 ≤ hi) :
    ((List.range (hi - j)).map fun k => Spec.Expr.proj nm (j + k) ee) =
      .proj nm j ee :: ((List.range (hi - (j + 1))).map fun k => Spec.Expr.proj nm (j + 1 + k) ee) := by
  rw [show hi - j = (hi - (j + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun k _ => by dsimp only [Function.comp_apply]; congr 1; omega

section HasLoose
variable {T : Theory} [B_ext : ProjExtBase T] [X_ext : ProjExtExpr T]

private theorem evalExpr_hasLooseBVar_eq_false {Γ : Ctx (FSig T)} {ρ : GScope Γ}
    {t : FTerm Γ exprSort} {e : Spec.Expr} (h : EvalExpr ρ t e) :
    ∀ {k : Nat}, (∀ v : Var Γ exprSort, FreeIn (S := FSig T) v t → ρ v ≠ some k) →
      e.hasLooseBVar k = false := by
  induction h with
  | @var _ _ x i hρ =>
      intro k hfree
      have hne : i ≠ k := fun heq => hfree x (sameVar_self x) (hρ.trans (congrArg some heq))
      simp [Spec.Expr.hasLooseBVar, hne]
  | univ | constant _ =>
      intro _ _; rfl
  | @app _ _ f a ef ea _ _ ihf iha =>
      intro k hfree
      simp only [Spec.Expr.hasLooseBVar,
        ihf (fun v hv => hfree v (Or.inl hv)),
        iha (fun v hv => hfree v (Or.inr (Or.inl hv))), Bool.or_self]
  | @lam _ ρ' A b eA eb _ _ ihA ihb =>
      intro k hfree
      simp only [Spec.Expr.hasLooseBVar,
        ihA (fun v hv => hfree v (Or.inl hv)), Bool.false_or]
      refine ihb fun v hv => ?_
      cases v with
      | zero => intro h0; cases h0
      | succ w =>
          change (ρ' w).map Nat.succ ≠ some (k + 1)
          intro h1
          cases hw : ρ' w with
          | none => simp [hw] at h1
          | some j =>
              simp [hw] at h1
              exact hfree w (Or.inr (Or.inl hv)) (by rw [hw, h1])
  | @pi _ ρ' A b eA eb _ _ ihA ihb =>
      intro k hfree
      simp only [Spec.Expr.hasLooseBVar,
        ihA (fun v hv => hfree v (Or.inl hv)), Bool.false_or]
      refine ihb fun v hv => ?_
      cases v with
      | zero => intro h0; cases h0
      | succ w =>
          change (ρ' w).map Nat.succ ≠ some (k + 1)
          intro h1
          cases hw : ρ' w with
          | none => simp [hw] at h1
          | some j =>
              simp [hw] at h1
              exact hfree w (Or.inr (Or.inl hv)) (by rw [hw, h1])
  | @proj _ _ tn i s nm es _ _ ihs =>
      intro k hfree
      exact ihs fun v hv => hfree v (Or.inr (Or.inr (Or.inl hv)))
  | extra hex =>
      intro k _
      exact ProjExtExpr.extra_no_loose k hex

private theorem evalExpr_hasLooseBVar_zero_of_not_freeIn_zero {Γ : Ctx (FSig T)} {ρ : GScope Γ}
    {t : FTerm (exprSort :: Γ) exprSort} {e : Spec.Expr}
    (hno : ¬ FreeIn (S := FSig T) (Var.zero : Var (exprSort :: Γ) exprSort) t)
    (he : EvalExpr (pushGScope ρ) t e) :
    e.hasLooseBVar 0 = false := by
  refine evalExpr_hasLooseBVar_eq_false he fun v hv => ?_
  cases v with
  | zero => exact False.elim (hno hv)
  | succ w =>
      change (ρ w).map Nat.succ ≠ some 0
      cases ρ w <;> simp

end HasLoose

/-! ## Section 2: Group 6 — New Projection Rules (`82..108`, 27 axioms) -/

section ExtProjAxioms
variable {T : Theory} [B_ext : ProjExtBase T] [X_ext : ProjExtExpr T] [C_ext : ProjExtClaims T]

theorem ax_82_instProj (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 82 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hls, hp1, hp2, hC⟩ := reads_instExpr σ' E eqs hreadC
  obtain ⟨_, _, _, htn1, hi1, ha1, hd1⟩ := reads_proj σ' hp1
  obtain ⟨_, _, _, htn2, hi2, hb2, hd2⟩ := reads_proj σ' hp2
  obtain rfl := readsTerm_eq htn1 htn2; obtain rfl := readsTerm_eq hi1 hi2
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hls1, ha', hb', hP1⟩ := reads_instExpr σ' E eqs hr1
  obtain rfl := readsTerm_eq hls hls1; obtain rfl := readsTerm_eq ha1 ha'; obtain rfl := readsTerm_eq hb2 hb'
  refine hgoal (hC.mpr fun ρ e he => ?_)
  rw [hd1] at he; rw [hd2]
  obtain ⟨nm, ea, hnm, hae, rfl⟩ := evalExpr_inv_proj he
  exact .proj hnm (hP1.mp hs1 ρ ea hae)

theorem ax_83_substProj (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 83 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, hp1, hp2, hC⟩ := reads_subst σ' E eqs hreadC
  obtain ⟨_, _, _, htn1, hi1, hs1, hd1⟩ := reads_proj σ' hp1
  obtain ⟨_, _, _, htn0, hi0, ht0, hd2⟩ := reads_proj σ' hp2
  obtain ⟨_, hr1, hs_p⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, ha1, hs1', ht0', hP1⟩ := reads_subst σ' E eqs hr1
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hs1 hs1'; obtain rfl := readsTerm_eq ht0 ht0'
  obtain ⟨x, hx⟩ := bound_lookup_expr assign (ax_bound_mem hax (u := 0)) (by rw [ax_arg_eq hax 0]; rfl)
  obtain ⟨_, _, hwkTn, _⟩ := rvar_depth1_link hre σ' (ms := nameSort) (by rw [ax_arg_eq hax 2]; rfl) hx htn0 htn1
  obtain ⟨_, _, hwkI, _⟩ := rvar_depth1_link hre σ' (ms := numSort) (by rw [ax_arg_eq hax 3]; rfl) hx hi0 hi1
  have htnEq := hwkTn (by decide) (ax_bound_mem hax (u := 0))
  have hiEq := hwkI (by decide) (ax_bound_mem hax (u := 0))
  have hd1' := hd1.trans (congrArg₂ (fun a b => mkFProj a b _) htnEq hiEq)
  refine hgoal (hC.mpr ?_)
  exact hd2.trans ((congrArg (mkFProj _ _) (hP1.mp hs_p)).trans
    ((subst0_proj _ _ _ _).symm.trans (congrArg (subst0 _) hd1'.symm)))

theorem ax_84_alphaProj (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 84 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, hp1, hp2, hC⟩ := reads_alpha σ' E eqs hreadC
  obtain ⟨_, _, _, htn1, hi1, ha1, hd1⟩ := reads_proj σ' hp1
  obtain ⟨_, _, _, htn2, hi2, hb2, hd2⟩ := reads_proj σ' hp2
  obtain rfl := readsTerm_eq htn1 htn2; obtain rfl := readsTerm_eq hi1 hi2
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, ha', hb', hP1⟩ := reads_alpha σ' E eqs hr1
  obtain rfl := readsTerm_eq ha1 ha'; obtain rfl := readsTerm_eq hb2 hb'
  exact hgoal (hC.mpr (hd1.trans ((congrArg (mkFProj _ _) (hP1.mp hs1)).trans hd2.symm)))

theorem ax_85_fstepFree (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 85 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, tP, _, _, _, hr, hpi, hC⟩ := reads_fstep σ' E eqs hreadC
  obtain ⟨_, _, _, hb, hdpi⟩ := reads_pi σ' hpi
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, hr', hpi1, hP1⟩ := reads_alpha σ' E eqs hr1
  obtain rfl := readsTerm_eq hr hr'; obtain rfl := readsTerm_eq hpi hpi1
  obtain ⟨x, hx⟩ := bound_lookup_expr assign (ax_bound_mem hax (u := 0)) (by rw [ax_arg_eq hax 0]; rfl)
  have hnoZero := rvar_depth1_avoid_zero hre σ' (ms := exprSort)
    (by rw [ax_arg_eq hax 6]; rfl) (ax_bound_mem hax (u := 0)) (by decide) hx hb
  refine hgoal (hC.mpr fun ΓL ρ er _ her => ?_)
  have hPe : EvalExpr ρ (instF σ' tP) er := by rw [← hP1.mp hs1]; exact her
  have hPe0 := hPe; rw [hdpi] at hPe0
  obtain ⟨eD, eB, _, hBe, rfl⟩ := evalExpr_inv_pi hPe0
  have hnoBV : eB.hasLooseBVar 0 = false := evalExpr_hasLooseBVar_zero_of_not_freeIn_zero hnoZero hBe
  exact ⟨eD, eB, rfl, hPe, fun htrue => by rw [hnoBV] at htrue; cases htrue⟩

theorem ax_86_fstepProp (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 86 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, tP, hw, hn, hG, hr, hpi, hC⟩ := reads_fstep σ' E eqs hreadC
  obtain ⟨_, _, hD, _, hdpi⟩ := reads_pi σ' hpi
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, hr', hpi1, hP1⟩ := reads_alpha σ' E eqs hr1
  obtain ⟨_, _, _, _, _, _, hw2, hn2, hG2, hD2, hD2', hu0, hP2⟩ := reads_eq σ' E eqs hr2
  obtain ⟨_, hb0, hdu0⟩ := reads_univ σ' hu0; have hd0 := reads_base σ' hb0
  obtain rfl := readsTerm_eq hw hw2; obtain rfl := readsTerm_eq hn hn2
  obtain rfl := readsTerm_eq hG hG2
  obtain rfl := readsTerm_eq hr hr'; obtain rfl := readsTerm_eq hpi hpi1
  obtain rfl := readsTerm_eq hD hD2; obtain rfl := readsTerm_eq hD hD2'
  refine hgoal (hC.mpr fun ΓL ρ er hsc her => ?_)
  have hPe : EvalExpr ρ (instF σ' tP) er := by rw [← hP1.mp hs1]; exact her
  have hPe0 := hPe; rw [hdpi] at hPe0
  obtain ⟨eD, eB, hDe, _, rfl⟩ := evalExpr_inv_pi hPe0
  obtain ⟨eD1, eD2, eS0, hDe1, hDe2, hS0e, hdefD⟩ := hP2.mp hs2 ΓL ρ hsc
  cases EvalExpr.unique hDe hDe1; cases EvalExpr.unique hDe hDe2
  rw [hdu0] at hS0e; obtain rfl := evalExpr_inv_univ hS0e; rw [hd0] at hdefD
  exact ⟨eD, eB, rfl, hPe, fun _ => hdefD⟩

theorem ax_87_appNil (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 87 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, hk, hh, has, hr, hC⟩ := reads_appList σ' E eqs hreadC
  have h0 := reads_zero σ' hk; have hnil := reads_enil σ' has
  obtain rfl := readsTerm_eq hh hr
  refine hgoal (hC.mpr fun ρ er her => ?_)
  exact ⟨er, [], her, by rw [hnil]; exact .nil, by rw [h0]; rfl, rfl⟩

theorem ax_88_appCons (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 88 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, hnk, hh, hcons, hr, hC⟩ := reads_appList σ' E eqs hreadC
  obtain ⟨_, hk, hdk⟩ := reads_next σ' hnk
  obtain ⟨_, _, ha, has, hdcons⟩ := reads_econs σ' hcons
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, hk1, hha, has1, hr1', hP1⟩ := reads_appList σ' E eqs hr1
  obtain ⟨_, _, hh1, ha1, hdapp⟩ := reads_app σ' hha
  obtain rfl := readsTerm_eq hk hk1; obtain rfl := readsTerm_eq hh hh1
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq has has1; obtain rfl := readsTerm_eq hr hr1'
  refine hgoal (hC.mpr fun ρ er her => ?_)
  obtain ⟨eApp, exs, hAppEv, hxsEv, hlen, heq⟩ := hP1.mp hs1 ρ er her
  rw [hdapp] at hAppEv
  obtain ⟨eh, ea, hhe, hae, rfl⟩ := evalExpr_inv_app hAppEv
  exact ⟨eh, ea :: exs, hhe, by rw [hdcons]; exact .cons hae hxsEv, by simp [hdk, hlen], heq⟩

theorem ax_89_nthHere (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 89 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hi, hcons, hv, hC⟩ := reads_nthExpr σ' E eqs hreadC
  have h0 := reads_zero σ' hi
  obtain ⟨_, _, ha, _, hdcons⟩ := reads_econs σ' hcons
  obtain rfl := readsTerm_eq ha hv
  refine hgoal (hC.mpr fun ρ exs hxs => ?_)
  rw [hdcons] at hxs
  obtain ⟨ea, _, hae, _, rfl⟩ := evalExprs_inv_cons hxs
  exact ⟨ea, hae, by rw [h0]; rfl⟩

theorem ax_90_nthNext (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 90 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hnk, hcons, hv, hC⟩ := reads_nthExpr σ' E eqs hreadC
  obtain ⟨_, hk, hdk⟩ := reads_next σ' hnk
  obtain ⟨_, _, _, has, hdcons⟩ := reads_econs σ' hcons
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hk1, has1, hv1, hP1⟩ := reads_nthExpr σ' E eqs hr1
  obtain rfl := readsTerm_eq hk hk1; obtain rfl := readsTerm_eq has has1; obtain rfl := readsTerm_eq hv hv1
  refine hgoal (hC.mpr fun ρ exs hxs => ?_)
  rw [hdcons] at hxs
  obtain ⟨ea, eas, _, hase, rfl⟩ := evalExprs_inv_cons hxs
  obtain ⟨ev, hve, hget⟩ := hP1.mp hs1 ρ eas hase
  exact ⟨ev, hve, by rw [hdk]; exact hget⟩

theorem ax_91_appProjsNil (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 91 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, _, _, hj1, hj2, hh, hr, hC⟩ := reads_appProjs σ' E eqs hreadC
  obtain rfl := readsTerm_eq hj1 hj2; obtain rfl := readsTerm_eq hh hr
  refine hgoal (hC.mpr fun ρ nm ee er _ _ her => ?_)
  exact ⟨er, Nat.le_refl _, her, by simp⟩

theorem ax_92_appProjsStep (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 92 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, htn, he, hj, hnF, hh, hr, hC⟩ := reads_appProjs σ' E eqs hreadC
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, _, _, htn1, he1, hnj, hnF1, happ, hr1', hP1⟩ := reads_appProjs σ' E eqs hr1
  obtain ⟨_, hj1, hdj⟩ := reads_next σ' hnj
  obtain ⟨_, _, hh1, hproj, hdapp⟩ := reads_app σ' happ
  obtain ⟨_, _, _, htn2, hj2, he2, hdproj⟩ := reads_proj σ' hproj
  obtain rfl := readsTerm_eq htn htn1; obtain rfl := readsTerm_eq htn htn2
  obtain rfl := readsTerm_eq he he1; obtain rfl := readsTerm_eq he he2
  obtain rfl := readsTerm_eq hj hj1; obtain rfl := readsTerm_eq hj hj2
  obtain rfl := readsTerm_eq hnF hnF1; obtain rfl := readsTerm_eq hh hh1; obtain rfl := readsTerm_eq hr hr1'
  refine hgoal (hC.mpr fun ρ nm ee er hnm hee her => ?_)
  obtain ⟨eApp, hle, hAppEv, heq⟩ := hP1.mp hs1 ρ nm ee er hnm hee her
  rw [hdj] at hle heq
  rw [hdapp] at hAppEv
  obtain ⟨eh, eProj, hhe, hpe, rfl⟩ := evalExpr_inv_app hAppEv
  rw [hdproj] at hpe
  obtain ⟨nm', ee', hnm', hee', rfl⟩ := evalExpr_inv_proj hpe
  cases SemName.embed_injective (hnm.symm.trans hnm')
  cases EvalExpr.unique hee hee'
  refine ⟨eh, by omega, hhe, ?_⟩
  rw [list_range_proj_step nm ee hle]
  exact heq

theorem ax_93_walkParamsNil (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 93 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hk, hps0, hr, hrOut, hC⟩ := reads_walkParams σ' E eqs hreadC
  have h0 := reads_zero σ' hk; have hnil := reads_enil σ' hps0
  obtain rfl := readsTerm_eq hr hrOut
  refine hgoal (hC.mpr fun ΓL ρ eps er _ heps her => ?_)
  rw [hnil] at heps; cases evalExprs_inv_nil heps
  exact ⟨by rw [h0]; rfl, er, her, WalkTrace.nil⟩

theorem ax_94_walkParamsCons (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 94 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, _, hw, hn, hG, hnk, hcons, hr, hrOut, hC⟩ := reads_walkParams σ' E eqs hreadC
  obtain ⟨_, hk, hdk⟩ := reads_next σ' hnk
  obtain ⟨_, _, hp, hps0, hdcons⟩ := reads_econs σ' hcons
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hr3, hs3⟩ := hps ⟨2, by decide⟩
  obtain ⟨_, tpi, hr', hpi, hP1⟩ := reads_alpha σ' E eqs hr1
  obtain ⟨_, _, _, hB, hdpi⟩ := reads_pi σ' hpi
  obtain ⟨_, _, tr1, hp2, hB2, hr1_s, hP2⟩ := reads_subst σ' E eqs hr2
  obtain ⟨_, _, _, _, _, _, _, hw3, hn3, hG3, hk3, hps3, hr1_w, hrOut3, hP3⟩ :=
    reads_walkParams σ' E eqs hr3
  obtain rfl := readsTerm_eq hw hw3; obtain rfl := readsTerm_eq hn hn3
  obtain rfl := readsTerm_eq hG hG3
  obtain rfl := readsTerm_eq hk hk3; obtain rfl := readsTerm_eq hp hp2
  obtain rfl := readsTerm_eq hps0 hps3; obtain rfl := readsTerm_eq hr hr'
  obtain rfl := readsTerm_eq hB hB2; obtain rfl := readsTerm_eq hr1_s hr1_w
  obtain rfl := readsTerm_eq hrOut hrOut3
  refine hgoal (hC.mpr fun ΓL ρ eps er hsc heps her => ?_)
  rw [hdcons] at heps
  obtain ⟨ep, eps', hpe, hepse, rfl⟩ := evalExprs_inv_cons heps
  have hPie : EvalExpr ρ (instF σ' tpi) er := by rw [← hP1.mp hs1]; exact her
  rw [hdpi] at hPie
  obtain ⟨eD, eB, _, hBe, rfl⟩ := evalExpr_inv_pi hPie
  have hr1Ev : EvalExpr ρ (instF σ' tr1) (eB.inst ep) := by
    rw [hP2.mp hs2]; exact EvalExpr.subst0_sound hΓ hpe hBe
  obtain ⟨hlen, erOut, hrOutEv, htail⟩ := hP3.mp hs3 ΓL ρ eps' (eB.inst ep) hsc hepse hr1Ev
  exact ⟨by simp [hdk, hlen], erOut, hrOutEv,
    WalkTrace.cons rfl (fun hg => by cases hg) htail⟩

theorem ax_95_walkFieldsNil (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 95 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hj1, hj2, hr, hrOut, hC⟩ := reads_walkFields σ' E eqs hreadC
  obtain rfl := readsTerm_eq hj1 hj2; obtain rfl := readsTerm_eq hr hrOut
  refine hgoal (hC.mpr fun ΓL ρ nm es er _ _ _ her => ?_)
  exact ⟨Nat.le_refl _, er, her, by simp [WalkTrace.nil]⟩

theorem ax_96_walkFieldsStep (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 96 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, tj, _, _, _, hw, hn, hG, htn, hs, hj, hi, hr, hrOut, hC⟩ :=
    reads_walkFields σ' E eqs hreadC
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hr3, hs3⟩ := hps ⟨2, by decide⟩
  obtain ⟨_, tpi, hr', hpi, hP1⟩ := reads_alpha σ' E eqs hr1
  obtain ⟨_, _, _, hB, hdpi⟩ := reads_pi σ' hpi
  obtain ⟨tproj, _, tr1, hproj, hB2, hr1_s, hP2⟩ := reads_subst σ' E eqs hr2
  obtain ⟨_, _, _, htn2, hj2, hs2', hdproj⟩ := reads_proj σ' hproj
  obtain ⟨_, _, _, _, _, _, _, _, _, hw3, hn3, hG3, htn3, hs3', hnj, hi3, hr1_w, hrOut3, hP3⟩ :=
    reads_walkFields σ' E eqs hr3
  obtain ⟨_, hj3, hdj⟩ := reads_next σ' hnj
  obtain rfl := readsTerm_eq hw hw3; obtain rfl := readsTerm_eq hn hn3
  obtain rfl := readsTerm_eq hG hG3
  obtain rfl := readsTerm_eq htn htn2; obtain rfl := readsTerm_eq htn htn3
  obtain rfl := readsTerm_eq hs hs2'; obtain rfl := readsTerm_eq hs hs3'
  obtain rfl := readsTerm_eq hj hj2; obtain rfl := readsTerm_eq hj hj3
  obtain rfl := readsTerm_eq hi hi3; obtain rfl := readsTerm_eq hr hr'
  obtain rfl := readsTerm_eq hB hB2; obtain rfl := readsTerm_eq hr1_s hr1_w
  obtain rfl := readsTerm_eq hrOut hrOut3
  refine hgoal (hC.mpr fun ΓL ρ nm es er hsc hnm hse her => ?_)
  have hPie : EvalExpr ρ (instF σ' tpi) er := by rw [← hP1.mp hs1]; exact her
  rw [hdpi] at hPie
  obtain ⟨eD, eB, _, hBe, rfl⟩ := evalExpr_inv_pi hPie
  have hprojEv : EvalExpr ρ (instF σ' tproj) (.proj nm (denNum (instF σ' tj)) es) := by
    rw [hdproj]; exact .proj hnm hse
  have hr1Ev : EvalExpr ρ (instF σ' tr1) (eB.inst (.proj nm (denNum (instF σ' tj)) es)) := by
    rw [hP2.mp hs2]; exact EvalExpr.subst0_sound hΓ hprojEv hBe
  obtain ⟨hle, erOut, hrOutEv, htail⟩ :=
    hP3.mp hs3 ΓL ρ nm es (eB.inst (.proj nm (denNum (instF σ' tj)) es)) hsc hnm hse hr1Ev
  rw [hdj] at hle htail
  refine ⟨by omega, erOut, hrOutEv, ?_⟩
  rw [list_range_proj_step nm es hle]
  exact WalkTrace.cons rfl (fun hg => by cases hg) htail

theorem ax_97_walkFieldsGNil (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 97 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hj1, hj2, hr, hrOut, hC⟩ := reads_walkFieldsG σ' E eqs hreadC
  obtain rfl := readsTerm_eq hj1 hj2; obtain rfl := readsTerm_eq hr hrOut
  refine hgoal (hC.mpr fun ΓL ρ nm es er _ _ _ her => ?_)
  exact ⟨Nat.le_refl _, er, her, by simp [WalkTrace.nil]⟩

theorem ax_98_walkFieldsGStep (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 98 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, tj, _, _, _, hw, hn, hG, htn, hs, hj, hi, hr, hrOut, hC⟩ :=
    reads_walkFieldsG σ' E eqs hreadC
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hr3, hs3⟩ := hps ⟨2, by decide⟩
  obtain ⟨_, _, _, _, _, hw1, hn1, hG1, hr', hpi, hP1⟩ := reads_fstep σ' E eqs hr1
  obtain ⟨_, _, _, hB, hdpi⟩ := reads_pi σ' hpi
  obtain ⟨tproj, _, tr1, hproj, hB2, hr1_s, hP2⟩ := reads_subst σ' E eqs hr2
  obtain ⟨_, _, _, htn2, hj2, hs2', hdproj⟩ := reads_proj σ' hproj
  obtain ⟨_, _, _, _, _, _, _, _, _, hw3, hn3, hG3, htn3, hs3', hnj, hi3, hr1_w, hrOut3, hP3⟩ :=
    reads_walkFieldsG σ' E eqs hr3
  obtain ⟨_, hj3, hdj⟩ := reads_next σ' hnj
  obtain rfl := readsTerm_eq hw hw1; obtain rfl := readsTerm_eq hw hw3
  obtain rfl := readsTerm_eq hn hn1; obtain rfl := readsTerm_eq hn hn3
  obtain rfl := readsTerm_eq hG hG1; obtain rfl := readsTerm_eq hG hG3
  obtain rfl := readsTerm_eq htn htn2; obtain rfl := readsTerm_eq htn htn3
  obtain rfl := readsTerm_eq hs hs2'; obtain rfl := readsTerm_eq hs hs3'
  obtain rfl := readsTerm_eq hj hj2; obtain rfl := readsTerm_eq hj hj3
  obtain rfl := readsTerm_eq hi hi3; obtain rfl := readsTerm_eq hr hr'
  obtain rfl := readsTerm_eq hB hB2; obtain rfl := readsTerm_eq hr1_s hr1_w
  obtain rfl := readsTerm_eq hrOut hrOut3
  refine hgoal (hC.mpr fun ΓL ρ nm es er hsc hnm hse her => ?_)
  obtain ⟨eD, eB, rfl, hPie, hguard⟩ := hP1.mp hs1 ΓL ρ er hsc her
  rw [hdpi] at hPie
  obtain ⟨eD', eB', _, hBe, hpiEq⟩ := evalExpr_inv_pi hPie
  rcases Spec.Expr.forallE.inj hpiEq with ⟨rfl, rfl⟩
  have hprojEv : EvalExpr ρ (instF σ' tproj) (.proj nm (denNum (instF σ' tj)) es) := by
    rw [hdproj]; exact .proj hnm hse
  have hr1Ev : EvalExpr ρ (instF σ' tr1) (eB.inst (.proj nm (denNum (instF σ' tj)) es)) := by
    rw [hP2.mp hs2]; exact EvalExpr.subst0_sound hΓ hprojEv hBe
  obtain ⟨hle, erOut, hrOutEv, htail⟩ :=
    hP3.mp hs3 ΓL ρ nm es (eB.inst (.proj nm (denNum (instF σ' tj)) es)) hsc hnm hse hr1Ev
  rw [hdj] at hle htail
  refine ⟨by omega, erOut, hrOutEv, ?_⟩
  rw [list_range_proj_step nm es hle]
  exact WalkTrace.cons rfl (fun _ => hguard) htail

theorem ax_99_nzSucc (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 99 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, hs, hC⟩ := reads_neverZero σ' E eqs hreadC
  obtain ⟨_, _, hds⟩ := reads_succ σ' hs
  exact hgoal (hC.mpr (by rw [hds]; rfl))

theorem ax_100_nzJoinL (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 100 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, hj, hC⟩ := reads_neverZero σ' E eqs hreadC
  obtain ⟨_, _, ha, _, hdj⟩ := reads_join σ' hj
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, ha1, hP1⟩ := reads_neverZero σ' E eqs hr1
  obtain rfl := readsTerm_eq ha ha1
  exact hgoal (hC.mpr (by rw [hdj]; simp [Spec.levelNeverZero, hP1.mp hs1]))

theorem ax_101_nzJoinR (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 101 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, hj, hC⟩ := reads_neverZero σ' E eqs hreadC
  obtain ⟨_, _, _, hb, hdj⟩ := reads_join σ' hj
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hb1, hP1⟩ := reads_neverZero σ' E eqs hr1
  obtain rfl := readsTerm_eq hb hb1
  exact hgoal (hC.mpr (by rw [hdj]; simp [Spec.levelNeverZero, hP1.mp hs1]))

theorem ax_102_nzImp (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 102 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, hi, hC⟩ := reads_neverZero σ' E eqs hreadC
  obtain ⟨_, _, _, hb, hdi⟩ := reads_imax σ' hi
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hb1, hP1⟩ := reads_neverZero σ' E eqs hr1
  obtain rfl := readsTerm_eq hb hb1
  exact hgoal (hC.mpr (by rw [hdi]; exact hP1.mp hs1))

theorem ax_103_projEq (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 103 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, hw, hn, hG, hp1, hp2, hFT, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, ti1, _, htn1, hi1, hs1, hdp1⟩ := reads_proj σ' hp1
  obtain ⟨_, _, _, htn2, hi2, hs2, hdp2⟩ := reads_proj σ' hp2
  obtain rfl := readsTerm_eq htn1 htn2; obtain rfl := readsTerm_eq hi1 hi2
  obtain ⟨_, hpr0, hsm0⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hpr1, hsm1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hpr2, hsm2⟩ := hps ⟨2, by decide⟩; obtain ⟨_, hpr3, hsm3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, hpr4, hsm4⟩ := hps ⟨4, by decide⟩; obtain ⟨_, hpr5, hsm5⟩ := hps ⟨5, by decide⟩
  obtain ⟨_, hpr6, hsm6⟩ := hps ⟨6, by decide⟩; obtain ⟨_, hpr7, hsm7⟩ := hps ⟨7, by decide⟩
  obtain ⟨_, hpr8, hsm8⟩ := hps ⟨8, by decide⟩; obtain ⟨_, hpr9, hsm9⟩ := hps ⟨9, by decide⟩
  obtain ⟨_, hpr10, hsm10⟩ := hps ⟨10, by decide⟩; obtain ⟨_, hpr11, hsm11⟩ := hps ⟨11, by decide⟩
  obtain ⟨_, hpr12, hsm12⟩ := hps ⟨12, by decide⟩; obtain ⟨_, hpr13, hsm13⟩ := hps ⟨13, by decide⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hw0, htn0, _, hnL0, hnP0, hnI0, hnF0, hctorTy0, hlT0, hP0⟩ :=
    reads_structInfo σ' E eqs hpr0
  obtain ⟨_, _, hi_b, hnF_b, hP1⟩ := reads_below σ' E eqs hpr1
  obtain ⟨_, _, _, _, hn2, hnL2, hls2, hls2', hP2⟩ := reads_sameLevels σ' E eqs hpr2
  obtain ⟨_, _, _, hls3, hctorTy3, hctorTyI3, hP3⟩ := reads_instExpr σ' E eqs hpr3
  obtain ⟨_, _, _, hls4, hlT4, hSL4, hP4⟩ := reads_inst σ' E eqs hpr4
  obtain ⟨_, _, _, _, hnP5, hconst5, hparams5, hheadP5, hP5⟩ := reads_appList σ' E eqs hpr5
  obtain ⟨_, _, htn5, hls5, hdconst5⟩ := reads_constant σ' hconst5
  obtain ⟨_, _, _, _, hnI6, hheadP6, hindices6, hstructTy6, hP6⟩ := reads_appList σ' E eqs hpr6
  obtain ⟨_, _, _, _, _, _, hw7, hn7, hG7, hst7, hst7', huSL, hP7⟩ := reads_eq σ' E eqs hpr7
  obtain ⟨_, hSL7, hduSL⟩ := reads_univ σ' huSL
  obtain ⟨_, _, _, _, _, _, hw8, hn8, hG8, hs1_8, hs2_8, hst8, hP8⟩ := reads_eq σ' E eqs hpr8
  obtain ⟨_, _, _, _, _, _, _, hw9, hn9, hG9, hnP9, hparams9, hctorTyI9, hrAfterP9, hP9⟩ :=
    reads_walkParams σ' E eqs hpr9
  obtain ⟨_, _, _, _, _, _, _, _, _, hw10, hn10, hG10, htn10, hs1_10, hzero10, hi10, hrAfterP10,
    hrAtI10, hP10⟩ := reads_walkFields σ' E eqs hpr10
  have hd0 := reads_zero σ' hzero10
  obtain ⟨_, tpi, hrAtI11, hpi11, hP11⟩ := reads_alpha σ' E eqs hpr11
  obtain ⟨_, _, hFT11, _, hdpi11⟩ := reads_pi σ' hpi11
  obtain ⟨_, _, _, _, _, _, hw12, hn12, hG12, hFT12, hFT12', huFdL, hP12⟩ := reads_eq σ' E eqs hpr12
  obtain ⟨_, _, hduFdL⟩ := reads_univ σ' huFdL
  obtain ⟨_, hSL13, hP13⟩ := reads_neverZero σ' E eqs hpr13
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hw hw7; obtain rfl := readsTerm_eq hw hw8
  obtain rfl := readsTerm_eq hw hw9; obtain rfl := readsTerm_eq hw hw10
  obtain rfl := readsTerm_eq hw hw12
  obtain rfl := readsTerm_eq hn hn2; obtain rfl := readsTerm_eq hn hn7; obtain rfl := readsTerm_eq hn hn8
  obtain rfl := readsTerm_eq hn hn9; obtain rfl := readsTerm_eq hn hn10
  obtain rfl := readsTerm_eq hn hn12
  obtain rfl := readsTerm_eq hG hG7; obtain rfl := readsTerm_eq hG hG8; obtain rfl := readsTerm_eq hG hG9
  obtain rfl := readsTerm_eq hG hG10; obtain rfl := readsTerm_eq hG hG12
  obtain rfl := readsTerm_eq htn1 htn0; obtain rfl := readsTerm_eq htn1 htn5
  obtain rfl := readsTerm_eq htn1 htn10
  obtain rfl := readsTerm_eq hi1 hi_b; obtain rfl := readsTerm_eq hi1 hi10
  obtain rfl := readsTerm_eq hnL0 hnL2; obtain rfl := readsTerm_eq hnP0 hnP5
  obtain rfl := readsTerm_eq hnP0 hnP9
  obtain rfl := readsTerm_eq hnI0 hnI6; obtain rfl := readsTerm_eq hnF0 hnF_b
  obtain rfl := readsTerm_eq hctorTy0 hctorTy3; obtain rfl := readsTerm_eq hctorTyI3 hctorTyI9
  obtain rfl := readsTerm_eq hlT0 hlT4
  obtain rfl := readsTerm_eq hls2 hls2'; obtain rfl := readsTerm_eq hls2 hls3
  obtain rfl := readsTerm_eq hls2 hls4; obtain rfl := readsTerm_eq hls2 hls5
  obtain rfl := readsTerm_eq hSL4 hSL7; obtain rfl := readsTerm_eq hSL4 hSL13
  obtain rfl := readsTerm_eq hparams5 hparams9; obtain rfl := readsTerm_eq hheadP5 hheadP6
  obtain rfl := readsTerm_eq hstructTy6 hst7; obtain rfl := readsTerm_eq hstructTy6 hst7'
  obtain rfl := readsTerm_eq hstructTy6 hst8
  obtain rfl := readsTerm_eq hs1 hs1_8; obtain rfl := readsTerm_eq hs1 hs1_10
  obtain rfl := readsTerm_eq hs2 hs2_8
  obtain rfl := readsTerm_eq hrAfterP9 hrAfterP10; obtain rfl := readsTerm_eq hrAtI10 hrAtI11
  obtain rfl := readsTerm_eq hFT hFT11; obtain rfl := readsTerm_eq hFT hFT12
  obtain rfl := readsTerm_eq hFT hFT12'
  obtain ⟨nmT, _, _, _, _, _, _, _, _, _, _, hnmT, _, hInd, hCtor, hΓT, hΔC, _, hCtorWF, hCtorEv⟩ :=
    hP0.mp hsm0
  have hiLt := hP1.mp hsm1
  obtain ⟨hlsLen, _, hlsWF, _, _⟩ := hP2.mp hsm2
  have hSLeq := hP4.mp hsm4
  have hNZ : Spec.projStructNeverProp .strictNeverZero _ :=
    Spec.isNeverZero_of_levelNeverZero (hP13.mp hsm13)
  rw [hSLeq] at hNZ
  refine hgoal (hC.mpr fun ΓL ρ hsc => ?_)
  obtain ⟨eST, eST', eSL, hSTe, hSTe', hSLe, hdefST⟩ := hP7.mp hsm7 ΓL ρ hsc
  cases EvalExpr.unique hSTe hSTe'
  rw [hduSL] at hSLe; obtain rfl := evalExpr_inv_univ hSLe
  rw [hSLeq] at hdefST
  obtain ⟨eHeadP, eIndices, hHeadPe, _, hIndsLen, rfl⟩ := hP6.mp hsm6 ρ eST hSTe
  obtain ⟨eConst, eParams, hConstEv, hParamsEv, hParamsLen, rfl⟩ := hP5.mp hsm5 ρ eHeadP hHeadPe
  rw [hdconst5] at hConstEv
  obtain ⟨nmT', hnmT', rfl⟩ := evalExpr_inv_const hConstEv
  cases SemName.embed_injective (hnmT.symm.trans hnmT')
  rw [specExpr_appN_append] at hdefST hSTe
  obtain ⟨es1, es2, eST2, hs1e, hs2e, hST2e, hdefs⟩ := hP8.mp hsm8 ΓL ρ hsc
  cases EvalExpr.unique hSTe hST2e
  have hCtorTyIEv := hP3.mp hsm3 ρ _ (hCtorEv ρ)
  obtain ⟨_, eAfterP, hAfterPEv, hWP⟩ := hP9.mp hsm9 ΓL ρ eParams _ hsc hParamsEv hCtorTyIEv
  obtain ⟨_, eAtI, hAtIEv, hWF⟩ := hP10.mp hsm10 ΓL ρ nmT es1 eAfterP hsc hnmT hs1e hAfterPEv
  simp only [hd0, Nat.sub_zero, Nat.zero_add] at hWF
  obtain ⟨rTys, stepDoms, stepBodies, hrLen, hdLen, hbLen, hr0, hrend, hty, hinst, _, _⟩ :=
    LitWalk.append hWP hWF
  simp only [hParamsLen, List.length_map, List.length_range] at hrLen hdLen hbLen hrend
  have hPie : EvalExpr ρ (instF σ' tpi) eAtI := by rw [← hP11.mp hsm11]; exact hAtIEv
  rw [hdpi11] at hPie
  obtain ⟨eFT, _, hFTe, _, rfl⟩ := evalExpr_inv_pi hPie
  obtain ⟨eFT1, eFT2, eFdL, hFTe1, hFTe2, hFdLe, hdefFT⟩ := hP12.mp hsm12 ΓL ρ hsc
  cases EvalExpr.unique hFTe hFTe1; cases EvalExpr.unique hFTe hFTe2
  rw [hduFdL] at hFdLe; obtain rfl := evalExpr_inv_univ hFdLe
  refine ⟨.proj nmT (denNum (instF σ' ti1)) es1, .proj nmT (denNum (instF σ' ti1)) es2, eFT,
    by rw [hdp1]; exact .proj hnmT hs1e, by rw [hdp2]; exact .proj hnmT hs2e, hFTe,
    Spec.TypedDefEq.projDF rfl hInd hCtor hΓT hΔC hiLt hParamsLen hIndsLen hlsLen hlsLen hlsWF
      hCtorWF hdefST hdefs hrLen hdLen hbLen hr0
      (fun k => hty ⟨k.val, by simp [hParamsLen, k.isLt]⟩)
      (fun k => hinst ⟨k.val, by simp [hParamsLen, k.isLt]⟩)
      (fun _ _ hnot => absurd hNZ hnot) hrend hdefFT (Or.inl hNZ)⟩

theorem ax_104_projEqProp (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 104 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, hw, hn, hG, hp1, hp2, hFT, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, ti1, _, htn1, hi1, hs1, hdp1⟩ := reads_proj σ' hp1
  obtain ⟨_, _, _, htn2, hi2, hs2, hdp2⟩ := reads_proj σ' hp2
  obtain rfl := readsTerm_eq htn1 htn2; obtain rfl := readsTerm_eq hi1 hi2
  obtain ⟨_, hpr0, hsm0⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hpr1, hsm1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hpr2, hsm2⟩ := hps ⟨2, by decide⟩; obtain ⟨_, hpr3, hsm3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, hpr4, hsm4⟩ := hps ⟨4, by decide⟩; obtain ⟨_, hpr5, hsm5⟩ := hps ⟨5, by decide⟩
  obtain ⟨_, hpr6, hsm6⟩ := hps ⟨6, by decide⟩; obtain ⟨_, hpr7, hsm7⟩ := hps ⟨7, by decide⟩
  obtain ⟨_, hpr8, hsm8⟩ := hps ⟨8, by decide⟩; obtain ⟨_, hpr9, hsm9⟩ := hps ⟨9, by decide⟩
  obtain ⟨_, hpr10, hsm10⟩ := hps ⟨10, by decide⟩; obtain ⟨_, hpr11, hsm11⟩ := hps ⟨11, by decide⟩
  obtain ⟨_, hpr12, hsm12⟩ := hps ⟨12, by decide⟩; obtain ⟨_, hpr13, hsm13⟩ := hps ⟨13, by decide⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hw0, htn0, _, hnL0, hnP0, hnI0, hnF0, hctorTy0, hlT0, hP0⟩ :=
    reads_structInfo σ' E eqs hpr0
  obtain ⟨_, _, hi_b, hnF_b, hP1⟩ := reads_below σ' E eqs hpr1
  obtain ⟨_, _, _, _, hn2, hnL2, hls2, hls2', hP2⟩ := reads_sameLevels σ' E eqs hpr2
  obtain ⟨_, _, _, hls3, hctorTy3, hctorTyI3, hP3⟩ := reads_instExpr σ' E eqs hpr3
  obtain ⟨_, _, _, hls4, hlT4, hSL4, hP4⟩ := reads_inst σ' E eqs hpr4
  obtain ⟨_, _, _, _, hnP5, hconst5, hparams5, hheadP5, hP5⟩ := reads_appList σ' E eqs hpr5
  obtain ⟨_, _, htn5, hls5, hdconst5⟩ := reads_constant σ' hconst5
  obtain ⟨_, _, _, _, hnI6, hheadP6, hindices6, hstructTy6, hP6⟩ := reads_appList σ' E eqs hpr6
  obtain ⟨_, _, _, _, _, _, hw7, hn7, hG7, hst7, hst7', huSL, hP7⟩ := reads_eq σ' E eqs hpr7
  obtain ⟨_, hSL7, hduSL⟩ := reads_univ σ' huSL
  obtain ⟨_, _, _, _, _, _, hw8, hn8, hG8, hs1_8, hs2_8, hst8, hP8⟩ := reads_eq σ' E eqs hpr8
  obtain ⟨_, _, _, _, _, _, _, hw9, hn9, hG9, hnP9, hparams9, hctorTyI9, hrAfterP9, hP9⟩ :=
    reads_walkParams σ' E eqs hpr9
  obtain ⟨_, _, _, _, _, _, _, _, _, hw10, hn10, hG10, htn10, hs1_10, hzero10, hi10, hrAfterP10,
    hrAtI10, hP10⟩ := reads_walkFieldsG σ' E eqs hpr10
  have hd0 := reads_zero σ' hzero10
  obtain ⟨_, tpi, hrAtI11, hpi11, hP11⟩ := reads_alpha σ' E eqs hpr11
  obtain ⟨_, _, hFT11, _, hdpi11⟩ := reads_pi σ' hpi11
  obtain ⟨_, _, _, _, _, _, hw12, hn12, hG12, hFT12, hFT12', huFdL, hP12⟩ := reads_eq σ' E eqs hpr12
  obtain ⟨_, hFdL, hduFdL⟩ := reads_univ σ' huFdL
  obtain ⟨_, _, _, hn13, hFdL13, hb13, hP13⟩ := reads_equiv σ' E eqs hpr13
  have hdbase := reads_base σ' hb13
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hw hw7; obtain rfl := readsTerm_eq hw hw8
  obtain rfl := readsTerm_eq hw hw9; obtain rfl := readsTerm_eq hw hw10
  obtain rfl := readsTerm_eq hw hw12
  obtain rfl := readsTerm_eq hn hn2; obtain rfl := readsTerm_eq hn hn7; obtain rfl := readsTerm_eq hn hn8
  obtain rfl := readsTerm_eq hn hn9; obtain rfl := readsTerm_eq hn hn10
  obtain rfl := readsTerm_eq hn hn12; obtain rfl := readsTerm_eq hn hn13
  obtain rfl := readsTerm_eq hG hG7; obtain rfl := readsTerm_eq hG hG8; obtain rfl := readsTerm_eq hG hG9
  obtain rfl := readsTerm_eq hG hG10; obtain rfl := readsTerm_eq hG hG12
  obtain rfl := readsTerm_eq htn1 htn0; obtain rfl := readsTerm_eq htn1 htn5
  obtain rfl := readsTerm_eq htn1 htn10
  obtain rfl := readsTerm_eq hi1 hi_b; obtain rfl := readsTerm_eq hi1 hi10
  obtain rfl := readsTerm_eq hnL0 hnL2; obtain rfl := readsTerm_eq hnP0 hnP5
  obtain rfl := readsTerm_eq hnP0 hnP9
  obtain rfl := readsTerm_eq hnI0 hnI6; obtain rfl := readsTerm_eq hnF0 hnF_b
  obtain rfl := readsTerm_eq hctorTy0 hctorTy3; obtain rfl := readsTerm_eq hctorTyI3 hctorTyI9
  obtain rfl := readsTerm_eq hlT0 hlT4
  obtain rfl := readsTerm_eq hls2 hls2'; obtain rfl := readsTerm_eq hls2 hls3
  obtain rfl := readsTerm_eq hls2 hls4; obtain rfl := readsTerm_eq hls2 hls5
  obtain rfl := readsTerm_eq hSL4 hSL7
  obtain rfl := readsTerm_eq hparams5 hparams9; obtain rfl := readsTerm_eq hheadP5 hheadP6
  obtain rfl := readsTerm_eq hstructTy6 hst7; obtain rfl := readsTerm_eq hstructTy6 hst7'
  obtain rfl := readsTerm_eq hstructTy6 hst8
  obtain rfl := readsTerm_eq hs1 hs1_8; obtain rfl := readsTerm_eq hs1 hs1_10
  obtain rfl := readsTerm_eq hs2 hs2_8
  obtain rfl := readsTerm_eq hrAfterP9 hrAfterP10; obtain rfl := readsTerm_eq hrAtI10 hrAtI11
  obtain rfl := readsTerm_eq hFT hFT11; obtain rfl := readsTerm_eq hFT hFT12
  obtain rfl := readsTerm_eq hFT hFT12'
  obtain rfl := readsTerm_eq hFdL hFdL13
  obtain ⟨nmT, _, _, _, _, _, _, _, _, _, _, hnmT, _, hInd, hCtor, hΓT, hΔC, _, hCtorWF, hCtorEv⟩ :=
    hP0.mp hsm0
  have hiLt := hP1.mp hsm1
  obtain ⟨hlsLen, _, hlsWF, _, _⟩ := hP2.mp hsm2
  have hSLeq := hP4.mp hsm4
  obtain ⟨_, _, hEqZero⟩ := hP13.mp hsm13
  rw [hdbase] at hEqZero
  refine hgoal (hC.mpr fun ΓL ρ hsc => ?_)
  obtain ⟨eST, eST', eSL, hSTe, hSTe', hSLe, hdefST⟩ := hP7.mp hsm7 ΓL ρ hsc
  cases EvalExpr.unique hSTe hSTe'
  rw [hduSL] at hSLe; obtain rfl := evalExpr_inv_univ hSLe
  rw [hSLeq] at hdefST
  obtain ⟨eHeadP, eIndices, hHeadPe, _, hIndsLen, rfl⟩ := hP6.mp hsm6 ρ eST hSTe
  obtain ⟨eConst, eParams, hConstEv, hParamsEv, hParamsLen, rfl⟩ := hP5.mp hsm5 ρ eHeadP hHeadPe
  rw [hdconst5] at hConstEv
  obtain ⟨nmT', hnmT', rfl⟩ := evalExpr_inv_const hConstEv
  cases SemName.embed_injective (hnmT.symm.trans hnmT')
  rw [specExpr_appN_append] at hdefST hSTe
  obtain ⟨es1, es2, eST2, hs1e, hs2e, hST2e, hdefs⟩ := hP8.mp hsm8 ΓL ρ hsc
  cases EvalExpr.unique hSTe hST2e
  have hCtorTyIEv := hP3.mp hsm3 ρ _ (hCtorEv ρ)
  obtain ⟨_, eAfterP, hAfterPEv, hWP⟩ := hP9.mp hsm9 ΓL ρ eParams _ hsc hParamsEv hCtorTyIEv
  obtain ⟨_, eAtI, hAtIEv, hWF⟩ := hP10.mp hsm10 ΓL ρ nmT es1 eAfterP hsc hnmT hs1e hAfterPEv
  simp only [hd0, Nat.sub_zero, Nat.zero_add] at hWF
  obtain ⟨rTys, stepDoms, stepBodies, hrLen, hdLen, hbLen, hr0, hrend, hty, hinst, _, hgd⟩ :=
    LitWalk.append hWP hWF
  simp only [hParamsLen, List.length_map, List.length_range] at hrLen hdLen hbLen hrend
  have hPie : EvalExpr ρ (instF σ' tpi) eAtI := by rw [← hP11.mp hsm11]; exact hAtIEv
  rw [hdpi11] at hPie
  obtain ⟨eFT, _, hFTe, _, rfl⟩ := evalExpr_inv_pi hPie
  obtain ⟨eFT1, eFT2, eFdL, hFTe1, hFTe2, hFdLe, hdefFT⟩ := hP12.mp hsm12 ΓL ρ hsc
  cases EvalExpr.unique hFTe hFTe1; cases EvalExpr.unique hFTe hFTe2
  rw [hduFdL] at hFdLe; obtain rfl := evalExpr_inv_univ hFdLe
  refine ⟨.proj nmT (denNum (instF σ' ti1)) es1, .proj nmT (denNum (instF σ' ti1)) es2, eFT,
    by rw [hdp1]; exact .proj hnmT hs1e, by rw [hdp2]; exact .proj hnmT hs2e, hFTe,
    Spec.TypedDefEq.projDF rfl hInd hCtor hΓT hΔC hiLt hParamsLen hIndsLen hlsLen hlsLen hlsWF
      hCtorWF hdefST hdefs hrLen hdLen hbLen hr0
      (fun k => hty ⟨k.val, by simp [hParamsLen, k.isLt]⟩)
      (fun k => hinst ⟨k.val, by simp [hParamsLen, k.isLt]⟩)
      (fun k hge _ hbv => hgd ⟨k.val, by simp [hParamsLen, k.isLt]⟩ (by show eParams.length ≤ k.val; omega)
        rfl hbv)
      hrend hdefFT (Or.inr hEqZero)⟩

theorem ax_105_walkArgsNil (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 105 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, _, _, _, has, hr, hrOut, hC⟩ := reads_walkArgs σ' E eqs hreadC
  have hnil := reads_enil σ' has
  obtain rfl := readsTerm_eq hr hrOut
  refine hgoal (hC.mpr fun ΓL ρ eas er _ heas her => ?_)
  rw [hnil] at heas; cases evalExprs_inv_nil heas
  exact ⟨er, her, ArgTrace.nil⟩

theorem ax_106_walkArgsCons (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 106 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, hw, hn, hG, hcons, hr, hrOut, hC⟩ := reads_walkArgs σ' E eqs hreadC
  obtain ⟨_, _, ha, has, hdcons⟩ := reads_econs σ' hcons
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hr3, hs3⟩ := hps ⟨2, by decide⟩; obtain ⟨_, hr4, hs4⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, tpi, hr', hpi, hP1⟩ := reads_alpha σ' E eqs hr1
  obtain ⟨_, _, hD, hB, hdpi⟩ := reads_pi σ' hpi
  obtain ⟨_, _, _, _, _, _, hw2, hn2, hG2, ha2, ha2', hD2, hP2⟩ := reads_eq σ' E eqs hr2
  obtain ⟨_, _, tr1, ha3, hB3, hr1_s, hP3⟩ := reads_subst σ' E eqs hr3
  obtain ⟨_, _, _, _, _, _, hw4, hn4, hG4, has4, hr1_w, hrOut4, hP4⟩ := reads_walkArgs σ' E eqs hr4
  obtain rfl := readsTerm_eq hw hw2; obtain rfl := readsTerm_eq hw hw4
  obtain rfl := readsTerm_eq hn hn2; obtain rfl := readsTerm_eq hn hn4
  obtain rfl := readsTerm_eq hG hG2; obtain rfl := readsTerm_eq hG hG4
  obtain rfl := readsTerm_eq ha ha2; obtain rfl := readsTerm_eq ha ha2'
  obtain rfl := readsTerm_eq ha ha3
  obtain rfl := readsTerm_eq hD hD2; obtain rfl := readsTerm_eq has has4
  obtain rfl := readsTerm_eq hr hr'; obtain rfl := readsTerm_eq hB hB3
  obtain rfl := readsTerm_eq hr1_s hr1_w; obtain rfl := readsTerm_eq hrOut hrOut4
  refine hgoal (hC.mpr fun ΓL ρ eas er hsc heas her => ?_)
  rw [hdcons] at heas
  obtain ⟨ea, eas', hae, hase, rfl⟩ := evalExprs_inv_cons heas
  have hPie : EvalExpr ρ (instF σ' tpi) er := by rw [← hP1.mp hs1]; exact her
  rw [hdpi] at hPie
  obtain ⟨eD, eB, hDe, hBe, rfl⟩ := evalExpr_inv_pi hPie
  obtain ⟨ea1, ea2, eD', hae1, hae2, hDe', hdefA⟩ := hP2.mp hs2 ΓL ρ hsc
  cases EvalExpr.unique hae hae1; cases EvalExpr.unique hae hae2
  cases EvalExpr.unique hDe hDe'
  have hr1Ev : EvalExpr ρ (instF σ' tr1) (eB.inst ea) := by
    rw [hP3.mp hs3]; exact EvalExpr.subst0_sound hΓ hae hBe
  obtain ⟨erOut, hrOutEv, htail⟩ := hP4.mp hs4 ΓL ρ eas' (eB.inst ea) hsc hase hr1Ev
  exact ⟨erOut, hrOutEv, ArgTrace.cons rfl hdefA htail⟩

theorem ax_107_projBeta (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 107 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, hw, hn, hG, hproj, hval, hFT, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, ti, _, htn, hi, hctorApp, hdp⟩ := reads_proj σ' hproj
  obtain ⟨_, hpr0, hsm0⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hpr1, hsm1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hpr2, hsm2⟩ := hps ⟨2, by decide⟩; obtain ⟨_, hpr3, hsm3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, hpr4, hsm4⟩ := hps ⟨4, by decide⟩; obtain ⟨_, hpr5, hsm5⟩ := hps ⟨5, by decide⟩
  obtain ⟨_, hpr6, hsm6⟩ := hps ⟨6, by decide⟩; obtain ⟨_, hpr7, hsm7⟩ := hps ⟨7, by decide⟩
  obtain ⟨_, hpr8, hsm8⟩ := hps ⟨8, by decide⟩; obtain ⟨_, hpr9, hsm9⟩ := hps ⟨9, by decide⟩
  obtain ⟨_, hpr10, hsm10⟩ := hps ⟨10, by decide⟩
  obtain ⟨_, _, _, _, tnP0, _, tnF0, _, _, hw0, htn0, hctor0, hnL0, hnP0, _, hnF0, hctorTy0, _, hP0⟩ :=
    reads_structInfo σ' E eqs hpr0
  obtain ⟨_, _, _, _, hn1, hnL1, hls1, hls1', hP1⟩ := reads_sameLevels σ' E eqs hpr1
  obtain ⟨_, _, hi2, hnF2, hP2⟩ := reads_below σ' E eqs hpr2
  obtain ⟨_, _, _, _, hnP3, hconst3, hparams3, hctorP3, hP3⟩ := reads_appList σ' E eqs hpr3
  obtain ⟨_, _, hctor3, hls3, hdconst3⟩ := reads_constant σ' hconst3
  obtain ⟨_, _, _, _, hnF4, hctorP4, hfields4, hctorApp4, hP4⟩ := reads_appList σ' E eqs hpr4
  obtain ⟨_, _, _, hi5, hfields5, hval5, hP5⟩ := reads_nthExpr σ' E eqs hpr5
  obtain ⟨_, _, _, hls6, hctorTy6, hctorTyI6, hP6⟩ := reads_instExpr σ' E eqs hpr6
  obtain ⟨_, _, _, _, _, _, hw7, hn7, hG7, hparams7, hctorTyI7, hrMid7, hP7⟩ :=
    reads_walkArgs σ' E eqs hpr7
  obtain ⟨_, _, _, _, _, _, hw8, hn8, hG8, hfields8, hrMid8, _, hP8⟩ := reads_walkArgs σ' E eqs hpr8
  obtain ⟨_, _, _, _, _, _, hw9, hn9, hG9, hproj9, hproj9', hFT9, hP9⟩ := reads_eq σ' E eqs hpr9
  obtain ⟨_, _, _, _, _, _, hw10, hn10, hG10, hval10, hval10', hFT10, hP10⟩ := reads_eq σ' E eqs hpr10
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hw hw7; obtain rfl := readsTerm_eq hw hw8
  obtain rfl := readsTerm_eq hw hw9; obtain rfl := readsTerm_eq hw hw10
  obtain rfl := readsTerm_eq hn hn1; obtain rfl := readsTerm_eq hn hn7; obtain rfl := readsTerm_eq hn hn8
  obtain rfl := readsTerm_eq hn hn9; obtain rfl := readsTerm_eq hn hn10
  obtain rfl := readsTerm_eq hG hG7; obtain rfl := readsTerm_eq hG hG8; obtain rfl := readsTerm_eq hG hG9
  obtain rfl := readsTerm_eq hG hG10
  obtain rfl := readsTerm_eq htn htn0; obtain rfl := readsTerm_eq hctor0 hctor3
  obtain rfl := readsTerm_eq hi hi2; obtain rfl := readsTerm_eq hi hi5
  obtain rfl := readsTerm_eq hnL0 hnL1; obtain rfl := readsTerm_eq hnP0 hnP3
  obtain rfl := readsTerm_eq hnF0 hnF2; obtain rfl := readsTerm_eq hnF0 hnF4
  obtain rfl := readsTerm_eq hls1 hls1'; obtain rfl := readsTerm_eq hls1 hls3
  obtain rfl := readsTerm_eq hls1 hls6
  obtain rfl := readsTerm_eq hctorTy0 hctorTy6; obtain rfl := readsTerm_eq hctorTyI6 hctorTyI7
  obtain rfl := readsTerm_eq hparams3 hparams7; obtain rfl := readsTerm_eq hctorP3 hctorP4
  obtain rfl := readsTerm_eq hfields4 hfields5; obtain rfl := readsTerm_eq hfields4 hfields8
  obtain rfl := readsTerm_eq hctorApp hctorApp4; obtain rfl := readsTerm_eq hrMid7 hrMid8
  obtain rfl := readsTerm_eq hproj hproj9; obtain rfl := readsTerm_eq hproj hproj9'
  obtain rfl := readsTerm_eq hval hval5; obtain rfl := readsTerm_eq hval hval10
  obtain rfl := readsTerm_eq hval hval10'
  obtain rfl := readsTerm_eq hFT hFT9; obtain rfl := readsTerm_eq hFT hFT10
  obtain ⟨nmT, nmC, _, _, _, _, _, _, _, _, _, hnmT, hnmC, hInd, hCtor, hΓT, hΔC, _, _, hCtorEv⟩ :=
    hP0.mp hsm0
  obtain ⟨hlsLen, _, _, _, _⟩ := hP1.mp hsm1
  have hiLt := hP2.mp hsm2
  refine hgoal (hC.mpr fun ΓL ρ hsc => ?_)
  obtain ⟨eProj, eProj', eFT, hProje, hProje', hFTe, hdefProj⟩ := hP9.mp hsm9 ΓL ρ hsc
  cases EvalExpr.unique hProje hProje'
  have hProje0 := hProje; rw [hdp] at hProje0
  obtain ⟨nmT', eCtorApp, hnmT', hCtorAppEv, rfl⟩ := evalExpr_inv_proj hProje0
  cases SemName.embed_injective (hnmT.symm.trans hnmT')
  obtain ⟨eCtorP, eFields, hCtorPEv, hFieldsEv, hFieldsLen, rfl⟩ := hP4.mp hsm4 ρ eCtorApp hCtorAppEv
  obtain ⟨eConst, eParams, hConstEv, hParamsEv, hParamsLen, rfl⟩ := hP3.mp hsm3 ρ eCtorP hCtorPEv
  rw [hdconst3] at hConstEv
  obtain ⟨nmC', hnmC', rfl⟩ := evalExpr_inv_const hConstEv
  cases SemName.embed_injective (hnmC.symm.trans hnmC')
  rw [specExpr_appN_append] at hdefProj hProje
  obtain ⟨eVal, hVale, hNth⟩ := hP5.mp hsm5 ρ eFields hFieldsEv
  obtain ⟨eVal1, eVal2, eFT2, hVale1, hVale2, hFTe2, hdefVal⟩ := hP10.mp hsm10 ΓL ρ hsc
  cases EvalExpr.unique hVale hVale1; cases EvalExpr.unique hVale hVale2
  cases EvalExpr.unique hFTe hFTe2
  have hCtorTyIEv := hP6.mp hsm6 ρ _ (hCtorEv ρ)
  obtain ⟨eMid, hMidEv, hWA⟩ := hP7.mp hsm7 ΓL ρ eParams _ hsc hParamsEv hCtorTyIEv
  obtain ⟨_, _, hWB⟩ := hP8.mp hsm8 ΓL ρ eFields eMid hsc hFieldsEv hMidEv
  obtain ⟨aTys, aDoms, aBodies, haLen, hdLen, hbLen, ha0, _, hlit, hinst, hargs⟩ :=
    ArgTrace.append hWA hWB
  have hArgsLen : (eParams ++ eFields).length =
      denNum (instF σ' tnP0) + denNum (instF σ' tnF0) := by
    simp [hParamsLen, hFieldsLen]
  have hArgsGet : (eParams ++ eFields)[eParams.length + denNum (instF σ' ti)]? = some eVal := by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hNth
  rw [hParamsLen] at hArgsGet
  rw [hArgsLen] at haLen hdLen hbLen
  exact ⟨_, eVal, eFT, hProje, hVale, hFTe,
    Spec.TypedDefEq.projBeta rfl hInd hCtor hΓT hΔC hlsLen hiLt hArgsLen hArgsGet haLen hdLen
      hbLen ha0 (fun k => hlit ⟨k.val, by rw [hArgsLen]; exact k.isLt⟩)
      (fun k => hinst ⟨k.val, by rw [hArgsLen]; exact k.isLt⟩)
      (fun k => hargs ⟨k.val, by rw [hArgsLen]; exact k.isLt⟩) hdefProj hdefVal⟩

theorem ax_108_structEta (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 108 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, hw, hn, hG, he, hctorApp, hST, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, hpr0, hsm0⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hpr1, hsm1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hpr2, hsm2⟩ := hps ⟨2, by decide⟩; obtain ⟨_, hpr3, hsm3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, hpr4, hsm4⟩ := hps ⟨4, by decide⟩; obtain ⟨_, hpr5, hsm5⟩ := hps ⟨5, by decide⟩
  obtain ⟨_, hpr6, hsm6⟩ := hps ⟨6, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw0, htn0, hctor0, hnL0, hnP0, hnF0, hP0⟩ :=
    reads_structEtaInfo σ' E eqs hpr0
  obtain ⟨_, _, _, _, hn1, hnL1, hls1, hls1', hP1⟩ := reads_sameLevels σ' E eqs hpr1
  obtain ⟨_, _, _, _, hnP2, hconstT, hparams2, hST2, hP2⟩ := reads_appList σ' E eqs hpr2
  obtain ⟨_, _, htn2, hls2, hdconstT⟩ := reads_constant σ' hconstT
  obtain ⟨_, _, _, _, hnP3, hconstC, hparams3, hctorP3, hP3⟩ := reads_appList σ' E eqs hpr3
  obtain ⟨_, _, hctor3, hls3, hdconstC⟩ := reads_constant σ' hconstC
  obtain ⟨_, _, _, _, _, _, htn4, he4, hzero4, hnF4, hctorP4, hctorApp4, hP4⟩ :=
    reads_appProjs σ' E eqs hpr4
  have hd0 := reads_zero σ' hzero4
  obtain ⟨_, _, _, _, _, _, hw5, hn5, hG5, he5, he5', hST5, hP5⟩ := reads_eq σ' E eqs hpr5
  obtain ⟨_, _, _, _, _, _, hw6, hn6, hG6, hctorApp6, hctorApp6', hST6, hP6⟩ := reads_eq σ' E eqs hpr6
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hw hw5; obtain rfl := readsTerm_eq hw hw6
  obtain rfl := readsTerm_eq hn hn1; obtain rfl := readsTerm_eq hn hn5; obtain rfl := readsTerm_eq hn hn6
  obtain rfl := readsTerm_eq hG hG5; obtain rfl := readsTerm_eq hG hG6
  obtain rfl := readsTerm_eq htn0 htn2; obtain rfl := readsTerm_eq htn0 htn4
  obtain rfl := readsTerm_eq hctor0 hctor3
  obtain rfl := readsTerm_eq hnL0 hnL1
  obtain rfl := readsTerm_eq hnP0 hnP2; obtain rfl := readsTerm_eq hnP0 hnP3
  obtain rfl := readsTerm_eq hnF0 hnF4
  obtain rfl := readsTerm_eq hls1 hls1'; obtain rfl := readsTerm_eq hls1 hls2
  obtain rfl := readsTerm_eq hls1 hls3
  obtain rfl := readsTerm_eq hparams2 hparams3; obtain rfl := readsTerm_eq hctorP3 hctorP4
  obtain rfl := readsTerm_eq hST hST2; obtain rfl := readsTerm_eq hST hST5; obtain rfl := readsTerm_eq hST hST6
  obtain rfl := readsTerm_eq he he4; obtain rfl := readsTerm_eq he he5; obtain rfl := readsTerm_eq he he5'
  obtain rfl := readsTerm_eq hctorApp hctorApp4; obtain rfl := readsTerm_eq hctorApp hctorApp6
  obtain rfl := readsTerm_eq hctorApp hctorApp6'
  obtain ⟨nmT, nmC, _, _, _, _, _, _, _, _, _, hnmT, hnmC, hInd, hCtor, hΓT, hΔC⟩ := hP0.mp hsm0
  obtain ⟨hlsLen, _, _, _, _⟩ := hP1.mp hsm1
  refine hgoal (hC.mpr fun ΓL ρ hsc => ?_)
  obtain ⟨ee, ee', eST, hee, hee', hSTe, hdefE⟩ := hP5.mp hsm5 ΓL ρ hsc
  cases EvalExpr.unique hee hee'
  obtain ⟨eConstT, eParams, hConstTEv, hParamsEv, hParamsLen, rfl⟩ := hP2.mp hsm2 ρ eST hSTe
  rw [hdconstT] at hConstTEv
  obtain ⟨nmT', hnmT', rfl⟩ := evalExpr_inv_const hConstTEv
  cases SemName.embed_injective (hnmT.symm.trans hnmT')
  obtain ⟨eCtorApp, eCtorApp', eST2, hCAe, hCAe', hST2e, hdefCA⟩ := hP6.mp hsm6 ΓL ρ hsc
  cases EvalExpr.unique hCAe hCAe'; cases EvalExpr.unique hSTe hST2e
  obtain ⟨eCtorP, _, hCtorPEv, hCAeq⟩ := hP4.mp hsm4 ρ nmT ee eCtorApp hnmT hee hCAe
  simp only [hd0, Nat.sub_zero, Nat.zero_add] at hCAeq
  obtain ⟨eConstC, eParams', hConstCEv, hParams'Ev, _, rfl⟩ := hP3.mp hsm3 ρ eCtorP hCtorPEv
  rw [hdconstC] at hConstCEv
  obtain ⟨nmC', hnmC', rfl⟩ := evalExpr_inv_const hConstCEv
  cases SemName.embed_injective (hnmC.symm.trans hnmC')
  cases EvalExprs.unique hParamsEv hParams'Ev
  rw [specExpr_appN_append] at hCAeq
  subst hCAeq
  exact ⟨ee, _, _, hee, hCAe, hSTe,
    Spec.TypedDefEq.structEta rfl hInd hCtor hΓT hΔC hlsLen hParamsLen hdefE hdefCA⟩

/-- **All 109 certified axioms of `core.mm0 + alpha.mm0 + proj.mm0` (`ProjSpecTables.T`)
are sound** under `semJudgment E eqs` into `Spec.TypedDefEq true .strictNeverZero E eqs U .safe`. -/
theorem all_axioms_sound (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    ∀ id : Fin 109, AxiomSoundAt T E eqs id.val
  | ⟨0, _⟩ => ax_00_bitOff E eqs | ⟨1, _⟩ => ax_01_bitOn E eqs | ⟨2, _⟩ => ax_02_offZero E eqs
  | ⟨3, _⟩ => ax_03_onZero E eqs | ⟨4, _⟩ => ax_04_offSucc E eqs | ⟨5, _⟩ => ax_05_onSucc E eqs
  | ⟨6, _⟩ => ax_06_vanBase E eqs | ⟨7, _⟩ => ax_07_vanJoin E eqs | ⟨8, _⟩ => ax_08_posSucc E eqs
  | ⟨9, _⟩ => ax_09_posLeft E eqs | ⟨10, _⟩ => ax_10_posRight E eqs | ⟨11, _⟩ => ax_11_succDirect E eqs
  | ⟨12, _⟩ => ax_12_succJoin E eqs | ⟨13, _⟩ => ax_13_branchZero E eqs | ⟨14, _⟩ => ax_14_branchParam E eqs
  | ⟨15, _⟩ => ax_15_branchSucc E eqs | ⟨16, _⟩ => ax_16_branchJoin E eqs | ⟨17, _⟩ => ax_17_branchImpZero E eqs
  | ⟨18, _⟩ => ax_18_branchImpPos E eqs | ⟨19, _⟩ => ax_19_leBase E eqs | ⟨20, _⟩ => ax_20_leParam E eqs
  | ⟨21, _⟩ => ax_21_leSucc E eqs | ⟨22, _⟩ => ax_22_leRaise E eqs | ⟨23, _⟩ => ax_23_leJoin E eqs
  | ⟨24, _⟩ => ax_24_leLeft E eqs | ⟨25, _⟩ => ax_25_leRight E eqs | ⟨26, _⟩ => ax_26_leaf E eqs
  | ⟨27, _⟩ => ax_27_fork E eqs | ⟨28, _⟩ => ax_28_byCases E eqs | ⟨29, _⟩ => ax_29_belowZero E eqs
  | ⟨30, _⟩ => ax_30_belowNext E eqs | ⟨31, _⟩ => ax_31_levelZero E eqs | ⟨32, _⟩ => ax_32_levelParam E eqs
  | ⟨33, _⟩ => ax_33_levelSucc E eqs | ⟨34, _⟩ => ax_34_levelJoin E eqs | ⟨35, _⟩ => ax_35_levelImp E eqs
  | ⟨36, _⟩ => ax_36_levelsNil E eqs | ⟨37, _⟩ => ax_37_levelsCons E eqs | ⟨38, _⟩ => ax_38_selNil E eqs
  | ⟨39, _⟩ => ax_39_selHere E eqs | ⟨40, _⟩ => ax_40_selNext E eqs | ⟨41, _⟩ => ax_41_instBase E eqs
  | ⟨42, _⟩ => ax_42_instParam E eqs | ⟨43, _⟩ => ax_43_instSucc E eqs | ⟨44, _⟩ => ax_44_instJoin E eqs
  | ⟨45, _⟩ => ax_45_instImp E eqs | ⟨46, _⟩ => ax_46_instNil E eqs | ⟨47, _⟩ => ax_47_instCons E eqs
  | ⟨48, _⟩ => ax_48_instVar E eqs | ⟨49, _⟩ => ax_49_instSort E eqs | ⟨50, _⟩ => ax_50_instConst E eqs
  | ⟨51, _⟩ => ax_51_instApp E eqs | ⟨52, _⟩ => ax_52_instLam E eqs | ⟨53, _⟩ => ax_53_instPi E eqs
  | ⟨54, _⟩ => ax_54_substVar E eqs | ⟨55, _⟩ => ax_55_substFresh E eqs | ⟨56, _⟩ => ax_56_substApp E eqs
  | ⟨57, _⟩ => ax_57_substLam E eqs | ⟨58, _⟩ => ax_58_substPi E eqs | ⟨59, _⟩ => ax_59_here E eqs
  | ⟨60, _⟩ => ax_60_there E eqs | ⟨61, _⟩ => ax_61_var E eqs | ⟨62, _⟩ => ax_62_symm E eqs
  | ⟨63, _⟩ => ax_63_trans E eqs | ⟨64, _⟩ => ax_64_sortEq E eqs | ⟨65, _⟩ => ax_65_constEq E eqs
  | ⟨66, _⟩ => ax_66_appEq E eqs | ⟨67, _⟩ => ax_67_lamEq E eqs | ⟨68, _⟩ => ax_68_piEq E eqs
  | ⟨69, _⟩ => ax_69_conv E eqs | ⟨70, _⟩ => ax_70_beta E eqs | ⟨71, _⟩ => ax_71_eta E eqs
  | ⟨72, _⟩ => ax_72_proofIrrel E eqs | ⟨73, _⟩ => ax_73_extra E eqs | ⟨74, _⟩ => ax_74_alphaRefl E eqs
  | ⟨75, _⟩ => ax_75_alphaTrans E eqs | ⟨76, _⟩ => ax_76_alphaApp E eqs | ⟨77, _⟩ => ax_77_alphaLamCong E eqs
  | ⟨78, _⟩ => ax_78_alphaPiCong E eqs | ⟨79, _⟩ => ax_79_alphaLamRename E eqs | ⟨80, _⟩ => ax_80_alphaPiRename E eqs
  | ⟨81, _⟩ => ax_81_eqAlpha E eqs | ⟨82, _⟩ => ax_82_instProj E eqs | ⟨83, _⟩ => ax_83_substProj E eqs
  | ⟨84, _⟩ => ax_84_alphaProj E eqs | ⟨85, _⟩ => ax_85_fstepFree E eqs | ⟨86, _⟩ => ax_86_fstepProp E eqs
  | ⟨87, _⟩ => ax_87_appNil E eqs | ⟨88, _⟩ => ax_88_appCons E eqs | ⟨89, _⟩ => ax_89_nthHere E eqs
  | ⟨90, _⟩ => ax_90_nthNext E eqs | ⟨91, _⟩ => ax_91_appProjsNil E eqs | ⟨92, _⟩ => ax_92_appProjsStep E eqs
  | ⟨93, _⟩ => ax_93_walkParamsNil E eqs | ⟨94, _⟩ => ax_94_walkParamsCons E eqs
  | ⟨95, _⟩ => ax_95_walkFieldsNil E eqs | ⟨96, _⟩ => ax_96_walkFieldsStep E eqs
  | ⟨97, _⟩ => ax_97_walkFieldsGNil E eqs | ⟨98, _⟩ => ax_98_walkFieldsGStep E eqs
  | ⟨99, _⟩ => ax_99_nzSucc E eqs | ⟨100, _⟩ => ax_100_nzJoinL E eqs | ⟨101, _⟩ => ax_101_nzJoinR E eqs
  | ⟨102, _⟩ => ax_102_nzImp E eqs | ⟨103, _⟩ => ax_103_projEq E eqs | ⟨104, _⟩ => ax_104_projEqProp E eqs
  | ⟨105, _⟩ => ax_105_walkArgsNil E eqs | ⟨106, _⟩ => ax_106_walkArgsCons E eqs
  | ⟨107, _⟩ => ax_107_projBeta E eqs | ⟨108, _⟩ => ax_108_structEta E eqs
  | ⟨n + 109, h⟩ => absurd h (by omega)

end ExtProjAxioms

/-! ## Section 3: Ground Round-Trips, `worldHyp_sound`, and `mm0ProjToLeanTranslation` -/

section GroundRoundTrip
variable {T : Theory} [B_ext : ProjExtBase T]
variable {B : Frame (mm0Sig T)} {rm : RegMap T B}
variable {Γ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Γ}
variable (σ : OSLF.Binding.ContextualFamily.Assignment
                (liftFrame B_world B).arity (emptyFrame (S_world T)).arity)

theorem reads_endBits {t} (hr : ReadsTerm rm env_v (.term 2) wordSort t) :
    denWord (instF σ t) = 0 := by
  have h := reads_op0 (tid := 2) (sr := wordSort) (termSig_proj) (hr := hr)
  subst h; exact (denWord.eq_def _).trans rfl

theorem reads_bitZero {w t} (hr : ReadsTerm rm env_v (.app (.term 3) w) wordSort t) :
    ∃ tw, ReadsTerm rm env_v w wordSort tw ∧ denWord (instF σ t) = 2 * denWord (instF σ tw) := by
  obtain ⟨tw, hw, rfl⟩ := reads_op1 (tid := 3) (s₁ := wordSort) (sr := wordSort)
    (termSig_proj) (hr := hr)
  exact ⟨tw, hw, (denWord.eq_def _).trans (by simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, ↓reduceDIte]; rfl)⟩

theorem reads_bitOne {w t} (hr : ReadsTerm rm env_v (.app (.term 4) w) wordSort t) :
    ∃ tw, ReadsTerm rm env_v w wordSort tw ∧ denWord (instF σ t) = 2 * denWord (instF σ tw) + 1 := by
  obtain ⟨tw, hw, rfl⟩ := reads_op1 (tid := 4) (s₁ := wordSort) (sr := wordSort)
    (termSig_proj) (hr := hr)
  exact ⟨tw, hw, (denWord.eq_def _).trans (by simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, ↓reduceDIte]; rfl)⟩

theorem reads_anon {t} (hr : ReadsTerm rm env_v (.term 5) nameSort t) :
    denName (instF σ t) = .anon := by
  have h := reads_op0 (tid := 5) (sr := nameSort) (termSig_proj) (hr := hr)
  subst h; exact (denName.eq_def _).trans rfl

theorem reads_strName {p w t} (hr : ReadsTerm rm env_v (.app (.app (.term 6) p) w) nameSort t) :
    ∃ tp tw, ReadsTerm rm env_v p nameSort tp ∧ ReadsTerm rm env_v w wordSort tw ∧
      denName (instF σ t) = .str (denName (instF σ tp)) (denWord (instF σ tw)) := by
  obtain ⟨tp, tw, hp, hw, rfl⟩ := reads_op2 (tid := 6) (s₁ := nameSort) (s₂ := wordSort) (sr := nameSort)
    (termSig_proj) (hr := hr)
  exact ⟨tp, tw, hp, hw, (denName.eq_def _).trans (by simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, ↓reduceDIte]; rfl)⟩

theorem reads_numName {p w t} (hr : ReadsTerm rm env_v (.app (.app (.term 7) p) w) nameSort t) :
    ∃ tp tw, ReadsTerm rm env_v p nameSort tp ∧ ReadsTerm rm env_v w wordSort tw ∧
      denName (instF σ t) = .num (denName (instF σ tp)) (denWord (instF σ tw)) := by
  obtain ⟨tp, tw, hp, hw, rfl⟩ := reads_op2 (tid := 7) (s₁ := nameSort) (s₂ := wordSort) (sr := nameSort)
    (termSig_proj) (hr := hr)
  exact ⟨tp, tw, hp, hw, (denName.eq_def _).trans (by simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, ↓reduceDIte]; rfl)⟩

theorem reads_empty {t} (hr : ReadsTerm rm env_v (.term 15) scopeSort t) :
    instF σ t = mkFEmpty := by
  have h := reads_op0 (tid := 15) (sr := scopeSort) (termSig_proj) (hr := hr)
  subst h; simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, mkFEmpty]; rfl

theorem reads_num_den : ∀ {n : Nat} {t},
    ReadsTerm rm env_v (num n) numSort t → denNum (instF σ t) = n
  | 0, _, hr => reads_zero σ hr
  | n + 1, _, hr => by
      obtain ⟨ta, ha, hd⟩ := reads_next σ hr
      rw [hd, reads_num_den ha]

theorem reads_word_den (n : Nat) : ∀ {t},
    ReadsTerm rm env_v (word n) wordSort t → denWord (instF σ t) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro t hr
      cases n with
      | zero => rw [word] at hr; exact reads_endBits σ hr
      | succ k =>
          rw [word] at hr
          by_cases hev : (k + 1) % 2 = 0
          · simp only [hev, ↓reduceIte, op, List.foldl] at hr
            obtain ⟨tw, hw, hd⟩ := reads_bitZero σ hr
            rw [hd, ih ((k + 1) / 2) (by omega) hw]; omega
          · simp only [hev, ↓reduceIte, op, List.foldl] at hr
            obtain ⟨tw, hw, hd⟩ := reads_bitOne σ hr
            rw [hd, ih ((k + 1) / 2) (by omega) hw]; omega

theorem reads_encodeName_den : ∀ {nm : Lean.Name} {t},
    ReadsTerm rm env_v (encodeName nm) nameSort t → denName (instF σ t) = SemName.embed nm
  | .anonymous, _, hr => reads_anon σ hr
  | .str p s, _, hr => by
      obtain ⟨tp, tw, hp, hw, hd⟩ := reads_strName σ hr
      rw [hd, reads_encodeName_den hp, reads_word_den σ (textCode s) hw]; rfl
  | .num p k, _, hr => by
      obtain ⟨tp, tw, hp, hw, hd⟩ := reads_numName σ hr
      rw [hd, reads_encodeName_den hp, reads_word_den σ k hw]; rfl

theorem reads_level_den : ∀ {l : VLevel} {t},
    ReadsTerm rm env_v (level l) levelSort t → denLevel (instF σ t) = l
  | .zero, _, hr => reads_base σ hr
  | .param i, _, hr => by
      obtain ⟨ti, hi, hd⟩ := reads_param σ hr
      rw [hd, reads_num_den σ hi]
  | .succ l, _, hr => by
      obtain ⟨ta, ha, hd⟩ := reads_succ σ hr
      rw [hd, reads_level_den ha]
  | .max a b, _, hr => by
      obtain ⟨ta, tb, ha, hb, hd⟩ := reads_join σ hr
      rw [hd, reads_level_den ha, reads_level_den hb]
  | .imax a b, _, hr => by
      obtain ⟨ta, tb, ha, hb, hd⟩ := reads_imax σ hr
      rw [hd, reads_level_den ha, reads_level_den hb]

theorem reads_levels_den : ∀ {ls : List VLevel} {t},
    ReadsTerm rm env_v (levels ls) levelsSort t → denLevels (instF σ t) = ls
  | [], _, hr => reads_nil σ hr
  | l :: ls, _, hr => by
      obtain ⟨ta, txs, ha, hxs, hd⟩ := reads_cons σ hr
      rw [hd, reads_level_den σ ha, reads_levels_den hxs]

end GroundRoundTrip

section ApartDecode
variable {T : Theory} [B_ext : ProjExtBase T] [X_ext : ProjExtExpr T]

/-- **Universal mode-parameterized binder-apart `Spec.Expr` decoder (`proj.mm0`, `natlit.mm0`, `strlit.mm0`):**
any `ReadsTerm` reading of `projApartTermWith mode θ next e = some (pt, n')` evaluates to `e`
under every scope matching `θ` on `0 .. m - 1` with fresh indices `< next`, given `hLit` for
compact `Nat` literals when `mode.allowsCompactNat = true` and `hStrLit` for compact `String`
literals when `mode.allowsCompactStr = true`. -/
theorem readsTerm_projApartTermWith_eval {mode : LitMode} {F : Frame (mm0Sig T)} {rm : RegMap T F}
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame (S_world T)).arity)
    (hLit : mode.allowsCompactNat = true →
      ∀ {Δ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Δ} {ρ : GScope Δ} {n : Nat}
        {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) Δ exprSort},
        ReadsTerm rm env_v (projOp natLitTermIdx [encodeBnum n]) exprSort t →
        EvalExpr ρ (instF σ' t) (.lit (.natVal n)))
    (hStrLit : mode.allowsCompactStr = true →
      ∀ {Δ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Δ} {ρ : GScope Δ} {s : String}
        {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) Δ exprSort},
        ReadsTerm rm env_v (projOp strLitTermIdx [encodeCPList s.toList]) exprSort t →
        EvalExpr ρ (instF σ' t) (.lit (.strVal s))) :
    ∀ {e : Spec.Expr} {m next n' : Nat} {θ : Nat → Preterm} {pt : Preterm}
      {Δ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Δ} {ρ : GScope Δ}
      {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) Δ exprSort},
      e.ClosedN m →
      projApartTermWith mode θ next e = some (pt, n') →
      (∀ i < m, ∃ (vi : Nat) (wi : Var Δ exprSort),
        vi < next ∧ θ i = .var vi ∧ env_v vi = some ⟨exprSort, wi⟩ ∧ ρ wi = some i) →
      ReadsTerm rm env_v pt exprSort t →
      EvalExpr ρ (instF σ' t) e
  | .bvar i, m, _, _, θ, _, _, _, _, _, hcl, hpt, hθ, hr => by
      simp only [projApartTermWith, Option.some.injEq, Prod.mk.injEq] at hpt
      rcases hpt with ⟨rfl, _⟩
      obtain ⟨vi, wi, _, hθi, henv, hρ⟩ := hθ i hcl
      rw [hθi] at hr
      obtain ⟨_, heq⟩ := inst_reads_bvar hr henv σ'
      rw [show instF σ' _ = .var wi from heq]
      exact .var hρ
  | .sort l, _, _, _, _, _, _, _, _, _, _, hpt, _, hr => by
      simp only [projApartTermWith, Option.some.injEq, Prod.mk.injEq] at hpt
      rcases hpt with ⟨rfl, _⟩
      obtain ⟨tl, hl, hd⟩ := reads_univ σ' hr
      rw [hd, ← reads_level_den σ' hl]; exact .univ
  | .const c ls, _, _, _, _, _, _, _, _, _, _, hpt, _, hr => by
      simp only [projApartTermWith, Option.some.injEq, Prod.mk.injEq] at hpt
      rcases hpt with ⟨rfl, _⟩
      obtain ⟨tc, tls, hc, hls, hd⟩ := reads_constant σ' hr
      rw [hd, ← reads_levels_den σ' hls]
      exact .constant (reads_encodeName_den σ' hc)
  | .app f a, m, next, _, θ, _, Δ, env_v, ρ, t, hcl, hpt, hθ, hr => by
      simp only [Spec.Expr.ClosedN] at hcl
      simp only [projApartTermWith, Bind.bind, Option.bind, Pure.pure] at hpt
      cases hpf : projApartTermWith mode θ next f with
      | none => simp [hpf] at hpt
      | some pf =>
          cases hpa : projApartTermWith mode θ next a with
          | none => simp [hpf, hpa] at hpt
          | some pa =>
              simp only [hpf, hpa, Option.some.injEq, Prod.mk.injEq] at hpt
              rcases hpt with ⟨rfl, _⟩
              simp only [op, List.foldl] at hr
              obtain ⟨tf, ta, hf, ha, hd⟩ := reads_app σ' hr
              rw [hd]
              exact .app
                (readsTerm_projApartTermWith_eval σ' hLit hStrLit hcl.1 hpf hθ hf)
                (readsTerm_projApartTermWith_eval σ' hLit hStrLit hcl.2 hpa hθ ha)
  | .lam A b, m, next, _, θ, _, Δ, env_v, ρ, t, hcl, hpt, hθ, hr => by
      simp only [Spec.Expr.ClosedN] at hcl
      simp only [projApartTermWith, Bind.bind, Option.bind, Pure.pure] at hpt
      cases hpA : projApartTermWith mode θ (next + 1) A with
      | none => simp [hpA] at hpt
      | some pA =>
          cases hpb : projApartTermWith mode (LeanLogic.bind (.var next) θ) (next + 1) b with
          | none => simp [hpA, hpb] at hpt
          | some pb =>
              simp only [hpA, hpb, Option.some.injEq, Prod.mk.injEq] at hpt
              rcases hpt with ⟨rfl, _⟩
              simp only [op, List.foldl] at hr
              obtain ⟨tA, tb, hA, hb, hd⟩ := reads_lam σ' hr
              rw [hd]
              refine .lam (readsTerm_projApartTermWith_eval σ' hLit hStrLit hcl.1 hpA (fun i hi => by
                obtain ⟨vi, wi, hlt, h1, h2, h3⟩ := hθ i hi
                exact ⟨vi, wi, Nat.lt_succ_of_lt hlt, h1, h2, h3⟩) hA)
                (readsTerm_projApartTermWith_eval σ' hLit hStrLit hcl.2 hpb (fun i hi => ?_) hb)
              cases i with
              | zero =>
                  exact ⟨next, .zero, Nat.lt_succ_self next, rfl, by simp [VarEnv.cons]; rfl, rfl⟩
              | succ j =>
                  obtain ⟨vj, wj, hlt, h1, h2, h3⟩ := hθ j (Nat.lt_of_succ_lt_succ hi)
                  have hne : vj ≠ next := by omega
                  exact ⟨vj, .succ wj, by omega, h1, by simp [VarEnv.cons, hne, h2]; rfl,
                    by change (ρ wj).map Nat.succ = some (j + 1); rw [h3]; rfl⟩
  | .forallE A b, m, next, _, θ, _, Δ, env_v, ρ, t, hcl, hpt, hθ, hr => by
      simp only [Spec.Expr.ClosedN] at hcl
      simp only [projApartTermWith, Bind.bind, Option.bind, Pure.pure] at hpt
      cases hpA : projApartTermWith mode θ (next + 1) A with
      | none => simp [hpA] at hpt
      | some pA =>
          cases hpb : projApartTermWith mode (LeanLogic.bind (.var next) θ) (next + 1) b with
          | none => simp [hpA, hpb] at hpt
          | some pb =>
              simp only [hpA, hpb, Option.some.injEq, Prod.mk.injEq] at hpt
              rcases hpt with ⟨rfl, _⟩
              simp only [op, List.foldl] at hr
              obtain ⟨tA, tb, hA, hb, hd⟩ := reads_pi σ' hr
              rw [hd]
              refine .pi (readsTerm_projApartTermWith_eval σ' hLit hStrLit hcl.1 hpA (fun i hi => by
                obtain ⟨vi, wi, hlt, h1, h2, h3⟩ := hθ i hi
                exact ⟨vi, wi, Nat.lt_succ_of_lt hlt, h1, h2, h3⟩) hA)
                (readsTerm_projApartTermWith_eval σ' hLit hStrLit hcl.2 hpb (fun i hi => ?_) hb)
              cases i with
              | zero =>
                  exact ⟨next, .zero, Nat.lt_succ_self next, rfl, by simp [VarEnv.cons]; rfl, rfl⟩
              | succ j =>
                  obtain ⟨vj, wj, hlt, h1, h2, h3⟩ := hθ j (Nat.lt_of_succ_lt_succ hi)
                  have hne : vj ≠ next := by omega
                  exact ⟨vj, .succ wj, by omega, h1, by simp [VarEnv.cons, hne, h2]; rfl,
                    by change (ρ wj).map Nat.succ = some (j + 1); rw [h3]; rfl⟩
  | .proj tn i s, m, next, _, θ, _, Δ, env_v, ρ, t, hcl, hpt, hθ, hr => by
      simp only [Spec.Expr.ClosedN] at hcl
      simp only [projApartTermWith, Bind.bind, Option.bind, Pure.pure] at hpt
      cases hps : projApartTermWith mode θ next s with
      | none => simp [hps] at hpt
      | some ps =>
          simp only [hps, Option.some.injEq, Prod.mk.injEq] at hpt
          rcases hpt with ⟨rfl, _⟩
          simp only [projOp, projTermIdx, List.foldl] at hr
          obtain ⟨ttn, ti, ts, htn, hi, hs, hd⟩ := reads_proj σ' hr
          rw [hd, ← reads_num_den σ' hi]
          exact .proj (reads_encodeName_den σ' htn)
            (readsTerm_projApartTermWith_eval σ' hLit hStrLit hcl hps hθ hs)
  | .lit (.natVal n), _, _, _, _, _, _, _, _, _, _, hpt, _, hr => by
      simp only [projApartTermWith] at hpt
      split at hpt
      · rename_i hcomp
        simp only [Option.some.injEq, Prod.mk.injEq] at hpt
        rcases hpt with ⟨rfl, _⟩
        exact hLit hcomp hr
      · cases hpt
  | .lit (.strVal s), _, _, _, _, _, _, _, _, _, _, hpt, _, hr => by
      simp only [projApartTermWith] at hpt
      split at hpt
      · rename_i hstr
        simp only [Option.some.injEq, Prod.mk.injEq] at hpt
        rcases hpt with ⟨rfl, _⟩
        exact hStrLit hstr hr
      · cases hpt
  | .letE _ _ _, _, _, _, _, _, _, _, _, _, _, hpt, _, _ => by cases hpt

/-- Unary specialization of `readsTerm_projApartTermWith_eval` (preserved with its exact signature). -/
theorem readsTerm_projApartTerm_eval {F : Frame (mm0Sig T)} {rm : RegMap T F}
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame (S_world T)).arity)
    {e : Spec.Expr} {m next n' : Nat} {θ : Nat → Preterm} {pt : Preterm}
    {Δ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Δ} {ρ : GScope Δ}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) Δ exprSort}
    (hcl : e.ClosedN m)
    (hpt : projApartTerm θ next e = some (pt, n'))
    (hθ : ∀ i < m, ∃ (vi : Nat) (wi : Var Δ exprSort),
      vi < next ∧ θ i = .var vi ∧ env_v vi = some ⟨exprSort, wi⟩ ∧ ρ wi = some i)
    (hr : ReadsTerm rm env_v pt exprSort t) :
    EvalExpr ρ (instF σ' t) e :=
  readsTerm_projApartTermWith_eval (mode := .unary natLitUnaryBound) σ'
    (fun h => by cases h) (fun h => by cases h) hcl hpt hθ hr

/-- Closed `projExprApartWith mode e = some pt` decodes to `e` in every `GScope Δ`. -/
theorem readsTerm_projExprApartWith_eval {mode : LitMode} {F : Frame (mm0Sig T)} {rm : RegMap T F}
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame (S_world T)).arity)
    (hLit : mode.allowsCompactNat = true →
      ∀ {Δ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Δ} {ρ : GScope Δ} {n : Nat}
        {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) Δ exprSort},
        ReadsTerm rm env_v (projOp natLitTermIdx [encodeBnum n]) exprSort t →
        EvalExpr ρ (instF σ' t) (.lit (.natVal n)))
    (hStrLit : mode.allowsCompactStr = true →
      ∀ {Δ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Δ} {ρ : GScope Δ} {s : String}
        {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) Δ exprSort},
        ReadsTerm rm env_v (projOp strLitTermIdx [encodeCPList s.toList]) exprSort t →
        EvalExpr ρ (instF σ' t) (.lit (.strVal s)))
    {Δ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Δ}
    {e : Spec.Expr} {pt : Preterm}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) Δ exprSort}
    (hcl : e.ClosedN 0) (hpt : projExprApartWith mode e = some pt) (hr : ReadsTerm rm env_v pt exprSort t) :
    ∀ ρ : GScope Δ, EvalExpr ρ (instF σ' t) e := by
  intro ρ
  unfold projExprApartWith at hpt
  cases hpair : projApartTermWith mode (fun _ => .var 1) 1 e with
  | none => simp [hpair] at hpt
  | some p =>
      simp only [hpair, Option.map_some, Option.some.injEq] at hpt
      subst hpt
      exact readsTerm_projApartTermWith_eval σ' hLit hStrLit hcl hpair (fun _ hi => absurd hi (Nat.not_lt_zero _)) hr

/-- Closed `projExprApart e = some pt` decodes to `e` in every `GScope Δ` (unary instance). -/
theorem readsTerm_projExprApart_eval {F : Frame (mm0Sig T)} {rm : RegMap T F}
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame (S_world T)).arity)
    {Δ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Δ}
    {e : Spec.Expr} {pt : Preterm}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) Δ exprSort}
    (hcl : e.ClosedN 0) (hpt : projExprApart e = some pt) (hr : ReadsTerm rm env_v pt exprSort t) :
    ∀ ρ : GScope Δ, EvalExpr ρ (instF σ' t) e :=
  readsTerm_projExprApartWith_eval (mode := .unary natLitUnaryBound) σ'
    (fun h => by cases h) (fun h => by cases h) hcl hpt hr

end ApartDecode

section WorldFreeze
variable {T : Theory} [B_ext : ProjExtBase T]

/-- Canonical assignment sending `B_world`'s single `world` generator to itself in `emptyFrame (S_world T)`. -/
def σ_world (T : Theory) [ProjExtBase T] :
    OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world B_world).arity (emptyFrame (S_world T)).arity :=
  fun () => .op (.inl (.inr ⟨()⟩)) .nil

mutual
theorem instF_world_eq_freeze :
    ∀ {Δ : Ctx (mm0Sig T)} {s : MM0Sort T}
      (t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B_world.arity) Δ s),
      instF (σ_world T) t = freezeTerm t
  | _, _, .var _ => rfl
  | _, _, .op (.inl _) args => congrArg _ (instFArgs_world_eq_freeze args)
  | _, _, .op (.inr ⟨()⟩) .nil => rfl

theorem instFArgs_world_eq_freeze :
    ∀ {as : List (MetaArity (mm0Sig T))} {Δ : Ctx (mm0Sig T)}
      (args : Args (signature (mm0Sig T) B_world.arity) as Δ),
      instantiateArgs (σ_world T) (liftRuleArgs (B := B_world) args) = freezeArgs args
  | _, _, .nil => rfl
  | _, _, .cons hd tl => congrArg₂ Args.cons (instF_world_eq_freeze hd) (instFArgs_world_eq_freeze tl)
end

end WorldFreeze

section WorldHyps
variable {T : Theory} [B_ext : ProjExtBase T] [X_ext : ProjExtExpr T]

/-- Closed `projExprApartWith mode e = some pt` read over `B_world` and frozen evaluates to `e`. -/
theorem readsTerm_projExprApartWith_freeze_eval {mode : LitMode} {rm_w : RegMap T B_world}
    (hLit : mode.allowsCompactNat = true →
      ∀ {Δ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Δ} {ρ : GScope Δ} {n : Nat}
        {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B_world.arity) Δ exprSort},
        ReadsTerm rm_w env_v (projOp natLitTermIdx [encodeBnum n]) exprSort t →
        EvalExpr ρ (instF (σ_world T) t) (.lit (.natVal n)))
    (hStrLit : mode.allowsCompactStr = true →
      ∀ {Δ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Δ} {ρ : GScope Δ} {s : String}
        {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B_world.arity) Δ exprSort},
        ReadsTerm rm_w env_v (projOp strLitTermIdx [encodeCPList s.toList]) exprSort t →
        EvalExpr ρ (instF (σ_world T) t) (.lit (.strVal s)))
    {Γ_w : Ctx (mm0Sig T)} {env_w : VarEnv (mm0Sig T) Γ_w}
    {e : Spec.Expr} {pt : Preterm} {t : GTerm Γ_w exprSort}
    (hcl : e.ClosedN 0) (hpt : projExprApartWith mode e = some pt) (hr : ReadsTerm rm_w env_w pt exprSort t) :
    ∀ ρ : GScope Γ_w, EvalExpr ρ (freezeTerm t) e := by
  intro ρ
  rw [← instF_world_eq_freeze t]
  exact readsTerm_projExprApartWith_eval (σ_world T) hLit hStrLit hcl hpt hr ρ

theorem readsTerm_projExprApart_freeze_eval {rm_w : RegMap T B_world}
    {Γ_w : Ctx (mm0Sig T)} {env_w : VarEnv (mm0Sig T) Γ_w}
    {e : Spec.Expr} {pt : Preterm} {t : GTerm Γ_w exprSort}
    (hcl : e.ClosedN 0) (hpt : projExprApart e = some pt) (hr : ReadsTerm rm_w env_w pt exprSort t) :
    ∀ ρ : GScope Γ_w, EvalExpr ρ (freezeTerm t) e :=
  readsTerm_projExprApartWith_freeze_eval (mode := .unary natLitUnaryBound)
    (fun h => by cases h) (fun h => by cases h) hcl hpt hr

variable [C_ext : ProjExtClaims T]

theorem semClaimTerm_weakenBy_has_with {mode : LitMode} {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {Γ_w : Ctx (FSig T)} (hΓw : AllExpr Γ_w) (Δ : Ctx (FSig T))
    {rm_w : RegMap T B_world} {env_w : VarEnv (mm0Sig T) Γ_w}
    (hLit : mode.allowsCompactNat = true →
      ∀ {Δ' : Ctx (mm0Sig T)} {env' : VarEnv (mm0Sig T) Δ'} {ρ : GScope Δ'} {n : Nat}
        {t' : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B_world.arity) Δ' exprSort},
        ReadsTerm rm_w env' (projOp natLitTermIdx [encodeBnum n]) exprSort t' →
        EvalExpr ρ (instF (σ_world T) t') (.lit (.natVal n)))
    (hStrLit : mode.allowsCompactStr = true →
      ∀ {Δ' : Ctx (mm0Sig T)} {env' : VarEnv (mm0Sig T) Δ'} {ρ : GScope Δ'} {s : String}
        {t' : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B_world.arity) Δ' exprSort},
        ReadsTerm rm_w env' (projOp strLitTermIdx [encodeCPList s.toList]) exprSort t' →
        EvalExpr ρ (instF (σ_world T) t') (.lit (.strVal s)))
    {c : Lean.Name} {ci : Spec.ConstInfo} {h : Preterm} {t : GTerm Γ_w claimSort}
    (hconst : E.lookup c = some ci) (hallow : Spec.constAllowed .safe ci)
    (hcl : ci.type.ClosedN 0) (hlwf : ci.type.LevelWF ci.uvars)
    (hpt : projHasApartWith mode c ci.uvars ci.type = some h)
    (hr : ReadsTerm rm_w env_w h claimSort t) :
    semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm t)) := by
  unfold projHasApartWith at hpt
  cases hA_eq : projExprApartWith mode ci.type with
  | none => simp [hA_eq] at hpt
  | some pA =>
      simp only [hA_eq, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hpt
      subst hpt
      obtain ⟨tw, tc, tk, tA, hw, hc, hk, hA, rfl⟩ := reads_op4 (tid := 40) (s₁ := worldSort)
        (s₂ := nameSort) (s₃ := numSort) (s₄ := exprSort) (sr := claimSort)
        (termSig_proj) (hr := hr)
      simp only [freezeTerm, freezeArgs, rename, renameArgs, liftRen, semClaimTerm]
      refine ⟨c, ci, ?_, hconst, hallow, ?_, hcl, hlwf, fun ρ => ?_⟩
      · exact (denName_rename hΓw _ (freezeTerm tc)).trans
          ((congrArg denName (instF_world_eq_freeze tc).symm).trans (reads_encodeName_den (σ_world T) hc))
      · exact ((denNum_rename hΓw _ (freezeTerm tk)).trans
          ((congrArg denNum (instF_world_eq_freeze tk).symm).trans (reads_num_den (σ_world T) hk))).symm
      · exact (readsTerm_projExprApartWith_freeze_eval hLit hStrLit hcl hA_eq hA
          (fun v => ρ (weakenBy (S := FSig T) Δ exprSort v))).rename_scope hΓw (fun _ _ => rfl)

theorem semClaimTerm_weakenBy_delta_with {mode : LitMode} {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {Γ_w : Ctx (FSig T)} (hΓw : AllExpr Γ_w) (Δ : Ctx (FSig T))
    {rm_w : RegMap T B_world} {env_w : VarEnv (mm0Sig T) Γ_w}
    (hLit : mode.allowsCompactNat = true →
      ∀ {Δ' : Ctx (mm0Sig T)} {env' : VarEnv (mm0Sig T) Δ'} {ρ : GScope Δ'} {n : Nat}
        {t' : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B_world.arity) Δ' exprSort},
        ReadsTerm rm_w env' (projOp natLitTermIdx [encodeBnum n]) exprSort t' →
        EvalExpr ρ (instF (σ_world T) t') (.lit (.natVal n)))
    (hStrLit : mode.allowsCompactStr = true →
      ∀ {Δ' : Ctx (mm0Sig T)} {env' : VarEnv (mm0Sig T) Δ'} {ρ : GScope Δ'} {s : String}
        {t' : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B_world.arity) Δ' exprSort},
        ReadsTerm rm_w env' (projOp strLitTermIdx [encodeCPList s.toList]) exprSort t' →
        EvalExpr ρ (instF (σ_world T) t') (.lit (.strVal s)))
    {c : Lean.Name} {ci : Spec.ConstInfo} {v : Spec.Expr} {h : Preterm} {t : GTerm Γ_w claimSort}
    (hconst : E.lookup c = some ci) (hallow : Spec.constAllowed .safe ci)
    (hval : ci.deltaValue? = some v)
    (hclT : ci.type.ClosedN 0) (hlwfT : ci.type.LevelWF ci.uvars)
    (hclV : v.ClosedN 0) (hlwfV : v.LevelWF ci.uvars)
    (hpt : projEquationApartWith mode ci.uvars (.const c (VLevel.params ci.uvars)) v ci.type = some h)
    (hr : ReadsTerm rm_w env_w h claimSort t) :
    semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm t)) := by
  unfold projEquationApartWith at hpt
  cases hl_eq : projExprApartWith mode (.const c (VLevel.params ci.uvars)) with
  | none => simp [hl_eq] at hpt
  | some pl =>
      cases hr_eq : projExprApartWith mode v with
      | none => simp [hl_eq, hr_eq] at hpt
      | some pr =>
          cases hT_eq : projExprApartWith mode ci.type with
          | none => simp [hl_eq, hr_eq, hT_eq] at hpt
          | some pT =>
              simp only [hl_eq, hr_eq, hT_eq, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hpt
              subst hpt
              obtain ⟨tw, tk, tl, tr, tT, hw, hk, hl, hr', hT, rfl⟩ := reads_op5 (tid := 41)
                (s₁ := worldSort) (s₂ := numSort) (s₃ := exprSort) (s₄ := exprSort) (s₅ := exprSort)
                (sr := claimSort) (termSig_proj) (hr := hr)
              simp only [freezeTerm, freezeArgs, rename, renameArgs, liftRen, semClaimTerm]
              refine ⟨.const c (VLevel.params ci.uvars), v, ci.type, trivial, hclV, hclT,
                fun ρ => ?_, fun ρ => ?_, fun ρ => ?_, Or.inl ⟨c, ci, hconst, hallow, ?_, hval, rfl, rfl, hlwfT, hlwfV⟩⟩
              · exact (readsTerm_projExprApartWith_freeze_eval hLit hStrLit (e := .const c (VLevel.params ci.uvars)) trivial hl_eq hl
                  (fun w => ρ (weakenBy (S := FSig T) Δ exprSort w))).rename_scope hΓw (fun _ _ => rfl)
              · exact (readsTerm_projExprApartWith_freeze_eval hLit hStrLit hclV hr_eq hr'
                  (fun w => ρ (weakenBy (S := FSig T) Δ exprSort w))).rename_scope hΓw (fun _ _ => rfl)
              · exact (readsTerm_projExprApartWith_freeze_eval hLit hStrLit hclT hT_eq hT
                  (fun w => ρ (weakenBy (S := FSig T) Δ exprSort w))).rename_scope hΓw (fun _ _ => rfl)
              · exact ((denNum_rename hΓw _ (freezeTerm tk)).trans
                  ((congrArg denNum (instF_world_eq_freeze tk).symm).trans (reads_num_den (σ_world T) hk))).symm

theorem semClaimTerm_weakenBy_extra_with {mode : LitMode} {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {Γ_w : Ctx (FSig T)} (hΓw : AllExpr Γ_w) (Δ : Ctx (FSig T))
    {rm_w : RegMap T B_world} {env_w : VarEnv (mm0Sig T) Γ_w}
    (hLit : mode.allowsCompactNat = true →
      ∀ {Δ' : Ctx (mm0Sig T)} {env' : VarEnv (mm0Sig T) Δ'} {ρ : GScope Δ'} {n : Nat}
        {t' : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B_world.arity) Δ' exprSort},
        ReadsTerm rm_w env' (projOp natLitTermIdx [encodeBnum n]) exprSort t' →
        EvalExpr ρ (instF (σ_world T) t') (.lit (.natVal n)))
    (hStrLit : mode.allowsCompactStr = true →
      ∀ {Δ' : Ctx (mm0Sig T)} {env' : VarEnv (mm0Sig T) Δ'} {ρ : GScope Δ'} {s : String}
        {t' : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B_world.arity) Δ' exprSort},
        ReadsTerm rm_w env' (projOp strLitTermIdx [encodeCPList s.toList]) exprSort t' →
        EvalExpr ρ (instF (σ_world T) t') (.lit (.strVal s)))
    {df : Spec.Equation} {h : Preterm} {t : GTerm Γ_w claimSort}
    (hdf : eqs df) (hallow : Spec.eqAllowed .safe df)
    (hclL : df.lhs.ClosedN 0) (hclR : df.rhs.ClosedN 0) (hclT : df.type.ClosedN 0)
    (hlwfL : df.lhs.LevelWF df.uvars) (hlwfR : df.rhs.LevelWF df.uvars) (hlwfT : df.type.LevelWF df.uvars)
    (hpt : projEquationApartWith mode df.uvars df.lhs df.rhs df.type = some h)
    (hr : ReadsTerm rm_w env_w h claimSort t) :
    semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm t)) := by
  unfold projEquationApartWith at hpt
  cases hl_eq : projExprApartWith mode df.lhs with
  | none => simp [hl_eq] at hpt
  | some pl =>
      cases hr_eq : projExprApartWith mode df.rhs with
      | none => simp [hl_eq, hr_eq] at hpt
      | some pr =>
          cases hT_eq : projExprApartWith mode df.type with
          | none => simp [hl_eq, hr_eq, hT_eq] at hpt
          | some pT =>
              simp only [hl_eq, hr_eq, hT_eq, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hpt
              subst hpt
              obtain ⟨tw, tk, tl, tr, tT, hw, hk, hl, hr', hT, rfl⟩ := reads_op5 (tid := 41)
                (s₁ := worldSort) (s₂ := numSort) (s₃ := exprSort) (s₄ := exprSort) (s₅ := exprSort)
                (sr := claimSort) (termSig_proj) (hr := hr)
              simp only [freezeTerm, freezeArgs, rename, renameArgs, liftRen, semClaimTerm]
              refine ⟨df.lhs, df.rhs, df.type, hclL, hclR, hclT,
                fun ρ => ?_, fun ρ => ?_, fun ρ => ?_, Or.inr ⟨df, hdf, hallow, ?_, rfl, rfl, rfl, hlwfL, hlwfR, hlwfT⟩⟩
              · exact (readsTerm_projExprApartWith_freeze_eval hLit hStrLit hclL hl_eq hl
                  (fun w => ρ (weakenBy (S := FSig T) Δ exprSort w))).rename_scope hΓw (fun _ _ => rfl)
              · exact (readsTerm_projExprApartWith_freeze_eval hLit hStrLit hclR hr_eq hr'
                  (fun w => ρ (weakenBy (S := FSig T) Δ exprSort w))).rename_scope hΓw (fun _ _ => rfl)
              · exact (readsTerm_projExprApartWith_freeze_eval hLit hStrLit hclT hT_eq hT
                  (fun w => ρ (weakenBy (S := FSig T) Δ exprSort w))).rename_scope hΓw (fun _ _ => rfl)
              · exact ((denNum_rename hΓw _ (freezeTerm tk)).trans
                  ((congrArg denNum (instF_world_eq_freeze tk).symm).trans (reads_num_den (σ_world T) hk))).symm

theorem semClaimTerm_weakenBy_structInfo_with {mode : LitMode} {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {Γ_w : Ctx (FSig T)} (hΓw : AllExpr Γ_w) (Δ : Ctx (FSig T))
    {rm_w : RegMap T B_world} {env_w : VarEnv (mm0Sig T) Γ_w}
    (hLit : mode.allowsCompactNat = true →
      ∀ {Δ' : Ctx (mm0Sig T)} {env' : VarEnv (mm0Sig T) Δ'} {ρ : GScope Δ'} {n : Nat}
        {t' : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B_world.arity) Δ' exprSort},
        ReadsTerm rm_w env' (projOp natLitTermIdx [encodeBnum n]) exprSort t' →
        EvalExpr ρ (instF (σ_world T) t') (.lit (.natVal n)))
    (hStrLit : mode.allowsCompactStr = true →
      ∀ {Δ' : Ctx (mm0Sig T)} {env' : VarEnv (mm0Sig T) Δ'} {ρ : GScope Δ'} {s : String}
        {t' : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B_world.arity) Δ' exprSort},
        ReadsTerm rm_w env' (projOp strLitTermIdx [encodeCPList s.toList]) exprSort t' →
        EvalExpr ρ (instF (σ_world T) t') (.lit (.strVal s)))
    {tn ctor : Lean.Name} {indU nP nI nN nF : Nat} {ΓT ΔC : List Spec.Expr} {lT : VLevel}
    {BC : Spec.Expr} {allNms : List Lean.Name} {isRec isRefl uInd uCtor : Bool}
    {h : Preterm} {t : GTerm Γ_w claimSort}
    (hInd : E.lookup tn = some (.inductInfo tn indU (Spec.Expr.forallTel ΓT (.sort lT)) nP nI nN
      allNms [ctor] isRec isRefl uInd))
    (hCtor : E.lookup ctor = some (.ctorInfo ctor indU (Spec.Expr.forallTel ΔC BC) tn 0 nP nF
      uCtor))
    (hΓT : ΓT.length = nP + nI) (hΔC : ΔC.length = nP + nF)
    (hcl : (Spec.Expr.forallTel ΔC BC).ClosedN 0)
    (hlwf : (Spec.Expr.forallTel ΔC BC).LevelWF indU)
    (hpt : projStructInfoApartWith mode tn ctor indU nP nI nF (Spec.Expr.forallTel ΔC BC) lT =
      some h)
    (hr : ReadsTerm rm_w env_w h claimSort t) :
    semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm t)) := by
  unfold projStructInfoApartWith at hpt
  cases hC_eq : projExprApartWith mode (Spec.Expr.forallTel ΔC BC) with
  | none => simp [hC_eq] at hpt
  | some pC =>
      simp only [hC_eq, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hpt
      subst hpt
      simp only [projOp, structInfoTermIdx, List.foldl] at hr
      obtain ⟨tw, ttn, tctor, tnL, tnP, tnI, tnF, tctorTy, tlT, _, htn, hctor, hnL, hnP, hnI, hnF,
          hctorTy, hlT, rfl⟩ :=
        reads_op9 (tid := 52) (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort) (s₄ := numSort)
          (s₅ := numSort) (s₆ := numSort) (s₇ := numSort) (s₈ := exprSort) (s₉ := levelSort)
          (sr := claimSort) (termSig_proj) (hr := hr)
      simp only [freezeTerm, freezeArgs, rename, renameArgs, liftRen, semClaimTerm]
      have hdnL : denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnL)) = indU :=
        (denNum_rename hΓw _ (freezeTerm tnL)).trans
          ((congrArg denNum (instF_world_eq_freeze tnL).symm).trans (reads_num_den (σ_world T) hnL))
      have hdnP : denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnP)) = nP :=
        (denNum_rename hΓw _ (freezeTerm tnP)).trans
          ((congrArg denNum (instF_world_eq_freeze tnP).symm).trans (reads_num_den (σ_world T) hnP))
      have hdnI : denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnI)) = nI :=
        (denNum_rename hΓw _ (freezeTerm tnI)).trans
          ((congrArg denNum (instF_world_eq_freeze tnI).symm).trans (reads_num_den (σ_world T) hnI))
      have hdnF : denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnF)) = nF :=
        (denNum_rename hΓw _ (freezeTerm tnF)).trans
          ((congrArg denNum (instF_world_eq_freeze tnF).symm).trans (reads_num_den (σ_world T) hnF))
      have hdlT : denLevel (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tlT)) = lT :=
        (denLevel_rename hΓw _ (freezeTerm tlT)).trans
          ((congrArg denLevel (instF_world_eq_freeze tlT).symm).trans
            (reads_level_den (σ_world T) hlT))
      refine ⟨tn, ctor, ΓT, ΔC, BC, nN, allNms, isRec, isRefl, uInd, uCtor, ?_, ?_, ?_, ?_, ?_, ?_,
        hcl, ?_, fun ρ => ?_⟩
      · exact (denName_rename hΓw _ (freezeTerm ttn)).trans
          ((congrArg denName (instF_world_eq_freeze ttn).symm).trans (reads_encodeName_den (σ_world T) htn))
      · exact (denName_rename hΓw _ (freezeTerm tctor)).trans
          ((congrArg denName (instF_world_eq_freeze tctor).symm).trans (reads_encodeName_den (σ_world T) hctor))
      · change E.lookup tn = some (.inductInfo tn
          (denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnL)))
          (Spec.Expr.forallTel ΓT
            (.sort (denLevel (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tlT)))))
          (denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnP)))
          (denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnI))) nN allNms
          [ctor] isRec isRefl uInd)
        rw [hdnL, hdlT, hdnP, hdnI]; exact hInd
      · change E.lookup ctor = some (.ctorInfo ctor
          (denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnL)))
          (Spec.Expr.forallTel ΔC BC) tn 0
          (denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnP)))
          (denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnF))) uCtor)
        rw [hdnL, hdnP, hdnF]; exact hCtor
      · change ΓT.length =
          denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnP)) +
          denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnI))
        rw [hdnP, hdnI]; exact hΓT
      · change ΔC.length =
          denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnP)) +
          denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnF))
        rw [hdnP, hdnF]; exact hΔC
      · change (Spec.Expr.forallTel ΔC BC).LevelWF
          (denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnL)))
        rw [hdnL]; exact hlwf
      · exact (readsTerm_projExprApartWith_freeze_eval hLit hStrLit hcl hC_eq hctorTy
          (fun w => ρ (weakenBy (S := FSig T) Δ exprSort w))).rename_scope hΓw (fun _ _ => rfl)

theorem semClaimTerm_weakenBy_structEtaInfo {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {Γ_w : Ctx (FSig T)} (hΓw : AllExpr Γ_w) (Δ : Ctx (FSig T))
    {rm_w : RegMap T B_world} {env_w : VarEnv (mm0Sig T) Γ_w}
    {tn ctor : Lean.Name} {indU nP nN nF : Nat} {ΓT ΔC : List Spec.Expr} {lT : VLevel}
    {BC : Spec.Expr} {allNms : List Lean.Name} {isRefl uInd uCtor : Bool}
    {t : GTerm Γ_w claimSort}
    (hInd : E.lookup tn = some (.inductInfo tn indU (Spec.Expr.forallTel ΓT (.sort lT)) nP 0 nN
      allNms [ctor] false isRefl uInd))
    (hCtor : E.lookup ctor = some (.ctorInfo ctor indU (Spec.Expr.forallTel ΔC BC) tn 0 nP nF
      uCtor))
    (hΓT : ΓT.length = nP) (hΔC : ΔC.length = nP + nF)
    (hr : ReadsTerm rm_w env_w (projStructEtaInfoApart tn ctor indU nP nF) claimSort t) :
    semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm t)) := by
  simp only [projStructEtaInfoApart, projOp, structEtaInfoTermIdx, List.foldl] at hr
  obtain ⟨tw, ttn, tctor, tnL, tnP, tnF, _, htn, hctor, hnL, hnP, hnF, rfl⟩ :=
    reads_op6 (tid := 53) (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort)
      (s₄ := numSort) (s₅ := numSort) (s₆ := numSort) (sr := claimSort)
      (termSig_proj) (hr := hr)
  simp only [freezeTerm, freezeArgs, rename, renameArgs, liftRen, semClaimTerm]
  have hdnL : denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnL)) = indU :=
    (denNum_rename hΓw _ (freezeTerm tnL)).trans
      ((congrArg denNum (instF_world_eq_freeze tnL).symm).trans (reads_num_den (σ_world T) hnL))
  have hdnP : denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnP)) = nP :=
    (denNum_rename hΓw _ (freezeTerm tnP)).trans
      ((congrArg denNum (instF_world_eq_freeze tnP).symm).trans (reads_num_den (σ_world T) hnP))
  have hdnF : denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnF)) = nF :=
    (denNum_rename hΓw _ (freezeTerm tnF)).trans
      ((congrArg denNum (instF_world_eq_freeze tnF).symm).trans (reads_num_den (σ_world T) hnF))
  refine ⟨tn, ctor, ΓT, ΔC, lT, BC, nN, allNms, isRefl, uInd, uCtor, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (denName_rename hΓw _ (freezeTerm ttn)).trans
      ((congrArg denName (instF_world_eq_freeze ttn).symm).trans (reads_encodeName_den (σ_world T) htn))
  · exact (denName_rename hΓw _ (freezeTerm tctor)).trans
      ((congrArg denName (instF_world_eq_freeze tctor).symm).trans (reads_encodeName_den (σ_world T) hctor))
  · change E.lookup tn = some (.inductInfo tn
      (denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnL)))
      (Spec.Expr.forallTel ΓT (.sort lT))
      (denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnP))) 0 nN allNms
      [ctor] false isRefl uInd)
    rw [hdnL, hdnP]; exact hInd
  · change E.lookup ctor = some (.ctorInfo ctor
      (denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnL)))
      (Spec.Expr.forallTel ΔC BC) tn 0
      (denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnP)))
      (denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnF))) uCtor)
    rw [hdnL, hdnP, hdnF]; exact hCtor
  · change ΓT.length = denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnP))
    rw [hdnP]; exact hΓT
  · change ΔC.length =
      denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnP)) +
      denNum (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnF))
    rw [hdnP, hdnF]; exact hΔC

omit X_ext C_ext in
theorem weakenBy_fsig_eq (Δ : Ctx (FSig T)) {Γ : Ctx (FSig T)} :
    (fun s (v : Var Γ s) => weakenBy (S := S_world T) Δ s v) = weakenBy (S := FSig T) Δ := by
  induction Δ with
  | nil => rfl
  | cons _ _ ih => funext s v; exact congrArg Var.succ (congrFun (congrFun ih s) v)

private theorem worldHyp_term_sound_with {mode : LitMode} (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ_w : Ctx (mm0Sig T)} (hΓw : AllExpr Γ_w)
    {rm_w : RegMap T B_world} {env_w : VarEnv (mm0Sig T) Γ_w}
    (hLit : mode.allowsCompactNat = true →
      ∀ {Δ' : Ctx (mm0Sig T)} {env' : VarEnv (mm0Sig T) Δ'} {ρ : GScope Δ'} {n : Nat}
        {t' : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B_world.arity) Δ' exprSort},
        ReadsTerm rm_w env' (projOp natLitTermIdx [encodeBnum n]) exprSort t' →
        EvalExpr ρ (instF (σ_world T) t') (.lit (.natVal n)))
    (hStrLit : mode.allowsCompactStr = true →
      ∀ {Δ' : Ctx (mm0Sig T)} {env' : VarEnv (mm0Sig T) Δ'} {ρ : GScope Δ'} {s : String}
        {t' : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B_world.arity) Δ' exprSort},
        ReadsTerm rm_w env' (projOp strLitTermIdx [encodeCPList s.toList]) exprSort t' →
        EvalExpr ρ (instF (σ_world T) t') (.lit (.strVal s)))
    (hNatHyp : mode.allowsCompactNat = true →
      ∀ (Δ : Ctx (FSig T)) {t : GTerm Γ_w claimSort},
        E.lookup Spec.natName = some Spec.natInductInfo →
        E.lookup Spec.natZeroName = some Spec.natZeroInfo →
        E.lookup Spec.natSuccName = some Spec.natSuccInfo →
        ReadsTerm rm_w env_w natLitNatInductApart claimSort t →
        semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm t)))
    (hWConjHyp : mode.supportsWConj = true →
      ∀ (Δ : Ctx (FSig T)) {l r : Preterm} {t : GTerm Γ_w claimSort},
        ReadsTerm rm_w env_w (projOp wconjTermIdx [l, r]) claimSort t →
        ∃ tl tr,
          ReadsTerm rm_w env_w l claimSort tl ∧
          ReadsTerm rm_w env_w r claimSort tr ∧
          (semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tl)) →
           semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tr)) →
           semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm t))))
    (hwf : SpecEnvWF E eqs) (Δ : Ctx (FSig T)) :
    ∀ {h : Preterm}, LicensedWorldHypWith mode E eqs h →
      ∀ {t : GTerm Γ_w claimSort}, ReadsTerm rm_w env_w h claimSort t →
        semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm t))
  | _, .leaf hleaf, t, hrt => by
      rcases hleaf with
        ⟨c, ci, hconst, hallow, hpt⟩ |
        ⟨c, ci, v, hconst, hallow, hval, hpt⟩ |
        ⟨df, hdf, hallow, hpt⟩ |
        ⟨tn, indU, nP, nI, nN, allNms, isRec, isRefl, uInd, ctor, nF, uCtor, ΓT, lT, ΔC, BC, hInd,
          hCtor, hΓT, hΔC, hpt⟩ |
        ⟨tn, indU, nP, nN, allNms, isRefl, uInd, ctor, nF, uCtor, ΓT, lT, ΔC, BC, hInd, hCtor, hΓT,
          hΔC, heq⟩ |
        ⟨hcomp, hnat, hzero, hsucc, heq⟩
      · obtain ⟨hcl, hlwf, _⟩ := hwf.constants c ci hconst
        exact semClaimTerm_weakenBy_has_with hΓw Δ hLit hStrLit hconst hallow hcl hlwf hpt hrt
      · obtain ⟨hclT, hlwfT, hv⟩ := hwf.constants c ci hconst
        obtain ⟨hclV, hlwfV⟩ := hv v hval
        exact semClaimTerm_weakenBy_delta_with hΓw Δ hLit hStrLit hconst hallow hval hclT hlwfT hclV hlwfV hpt hrt
      · obtain ⟨hclL, hclR, hclT, hlwfL, hlwfR, hlwfT⟩ := hwf.equations df hdf
        exact semClaimTerm_weakenBy_extra_with hΓw Δ hLit hStrLit hdf hallow hclL hclR hclT hlwfL hlwfR hlwfT hpt hrt
      · obtain ⟨hcl, hlwf, _⟩ := hwf.constants ctor _ hCtor
        exact semClaimTerm_weakenBy_structInfo_with hΓw Δ hLit hStrLit hInd hCtor hΓT hΔC hcl hlwf
          hpt hrt
      · rw [← heq] at hrt
        exact semClaimTerm_weakenBy_structEtaInfo hΓw Δ hInd hCtor hΓT hΔC hrt
      · rw [← heq] at hrt
        exact hNatHyp hcomp Δ hnat hzero hsucc hrt
  | _, .conj hw hL hR, t, hrt => by
      obtain ⟨tl, tr, hrtl, hrtr, hpair⟩ := hWConjHyp hw Δ hrt
      exact hpair
        (worldHyp_term_sound_with E eqs hΓw hLit hStrLit hNatHyp hWConjHyp hwf Δ hL hrtl)
        (worldHyp_term_sound_with E eqs hΓw hLit hStrLit hNatHyp hWConjHyp hwf Δ hR hrtr)

/-- **Unified soundness of licensed world hypotheses** (`has`, `delta`, `extra`,
`structInfo`, `structEtaInfo`, compact `natInduct`, and `wconj` trees) at every weakened context `Δ ++ Γ_w`. -/
theorem worldHyp_sound_with {mode : LitMode} (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ_w : Ctx (mm0Sig T)} (hΓw : AllExpr Γ_w)
    {rm_w : RegMap T B_world} {env_w : VarEnv (mm0Sig T) Γ_w}
    (hLit : mode.allowsCompactNat = true →
      ∀ {Δ' : Ctx (mm0Sig T)} {env' : VarEnv (mm0Sig T) Δ'} {ρ : GScope Δ'} {n : Nat}
        {t' : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B_world.arity) Δ' exprSort},
        ReadsTerm rm_w env' (projOp natLitTermIdx [encodeBnum n]) exprSort t' →
        EvalExpr ρ (instF (σ_world T) t') (.lit (.natVal n)))
    (hStrLit : mode.allowsCompactStr = true →
      ∀ {Δ' : Ctx (mm0Sig T)} {env' : VarEnv (mm0Sig T) Δ'} {ρ : GScope Δ'} {s : String}
        {t' : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B_world.arity) Δ' exprSort},
        ReadsTerm rm_w env' (projOp strLitTermIdx [encodeCPList s.toList]) exprSort t' →
        EvalExpr ρ (instF (σ_world T) t') (.lit (.strVal s)))
    (hNatHyp : mode.allowsCompactNat = true →
      ∀ (Δ : Ctx (FSig T)) {t : GTerm Γ_w claimSort},
        E.lookup Spec.natName = some Spec.natInductInfo →
        E.lookup Spec.natZeroName = some Spec.natZeroInfo →
        E.lookup Spec.natSuccName = some Spec.natSuccInfo →
        ReadsTerm rm_w env_w natLitNatInductApart claimSort t →
        semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm t)))
    (hWConjHyp : mode.supportsWConj = true →
      ∀ (Δ : Ctx (FSig T)) {l r : Preterm} {t : GTerm Γ_w claimSort},
        ReadsTerm rm_w env_w (projOp wconjTermIdx [l, r]) claimSort t →
        ∃ tl tr,
          ReadsTerm rm_w env_w l claimSort tl ∧
          ReadsTerm rm_w env_w r claimSort tr ∧
          (semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tl)) →
           semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tr)) →
           semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm t))))
    {hs : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity T) B_world)}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApartWith mode E eqs hs)
    (hfa : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B_world) =>
        ∃ t, j = ⟨j.head, Γ_w, .cons t .nil⟩ ∧ ReadsTerm rm_w env_w h j.head.val t)
      hs hypsJ)
    (idx : Fin hypsJ.length) (Δ : Ctx (mm0Sig T))
    (σ : OSLF.Binding.ContextualFamily.Assignment (emptyFrame (S_world T)).arity (emptyFrame (S_world T)).arity) :
    semJudgment E eqs (((G_LeanProj hypsJ).rule (.inr (idx, Δ))).conclusion.instantiate σ) := by
  have hlen := hfa.length_eq
  have hiH : idx.val < hs.length := by rw [hlen]; exact idx.isLt
  have hpair := (List.forall₂_iff_get.mp hfa).2 idx.val hiH idx.isLt
  simp only [List.get_eq_getElem] at hpair
  have hmem : hs[idx.val] ∈ hs := List.getElem_mem hiH
  have hempty : (weakenJudgment (S := S_world T) Δ (freezeJudgment (hypsJ.get idx))).instantiate σ =
      weakenJudgment (S := S_world T) Δ (freezeJudgment (hypsJ.get idx)) := by
    cases hypsJ.get idx with
    | mk hd ctx args =>
        simp only [weakenJudgment, freezeJudgment, Judgment.instantiate]
        congr 1
        rw [← freezeArgs_rename, instantiateArgs_freezeArgs_empty]
  change semJudgment E eqs ((weakenJudgment (S := S_world T) Δ (freezeJudgment (hypsJ.get idx))).instantiate σ)
  rw [hempty]
  simp only [List.get_eq_getElem]
  generalize hjdef : hypsJ[idx.val] = j at hpair ⊢
  rcases j with ⟨hd, ctx, args⟩
  have hhd : hd = claimHead := mm0Head_eq_claimHead hd
  subst hhd
  obtain ⟨t, hjeq, hrt⟩ := hpair
  have hctx : ctx = Γ_w := congrArg Judgment.context hjeq
  subst hctx
  dsimp only at t hjeq hrt
  cases hjeq
  simp only [weakenJudgment, freezeJudgment, freezeArgs, renameArgs, liftRen, semJudgment]
  refine (congrArg (fun r => semClaimTerm E eqs (rename (S := FSig T) r (freezeTerm t)))
    (weakenBy_fsig_eq Δ)).mpr ?_
  exact worldHyp_term_sound_with E eqs hΓw hLit hStrLit hNatHyp hWConjHyp hwf Δ (hlic hs[idx.val] hmem) hrt

/-- Unary specialization of `worldHyp_sound_with` (preserved with its exact signature). -/
theorem worldHyp_sound (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ_w : Ctx (mm0Sig T)} (hΓw : AllExpr Γ_w)
    {rm_w : RegMap T B_world} {env_w : VarEnv (mm0Sig T) Γ_w}
    {hs : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity T) B_world)}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApart E eqs hs)
    (hfa : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B_world) =>
        ∃ t, j = ⟨j.head, Γ_w, .cons t .nil⟩ ∧ ReadsTerm rm_w env_w h j.head.val t)
      hs hypsJ)
    (idx : Fin hypsJ.length) (Δ : Ctx (mm0Sig T))
    (σ : OSLF.Binding.ContextualFamily.Assignment (emptyFrame (S_world T)).arity (emptyFrame (S_world T)).arity) :
    semJudgment E eqs (((G_LeanProj hypsJ).rule (.inr (idx, Δ))).conclusion.instantiate σ) :=
  worldHyp_sound_with (mode := .unary natLitUnaryBound) E eqs hΓw
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    hwf hlic hfa idx Δ σ

/-- **Generic GSLT `InferenceTheory.Translation` for any `ProjExtBase` / `ProjExtExpr` /
`ProjExtClaims` theory `T`** from `exprG_LeanProjTheory hypsJ` to `leanSemTheory`, given
soundness of all axioms of `T` and of all world hypotheses in `hypsJ`. -/
def mm0ExtToLeanTranslation {T : Theory} [ProjExtBase T] [ProjExtExpr T] [ProjExtClaims T]
    (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {hypsJ : List (Judgment (mm0JudgeArity T) B_world)}
    (hAllAx : ∀ (id : Nat) (ax : TheoremDecl), T.theoremSignature id = some ax → AxiomSoundAt T E eqs id)
    (hWorldHyp : ∀ (idx : Fin hypsJ.length) (Δ : Ctx (mm0Sig T))
      (σ : OSLF.Binding.ContextualFamily.Assignment (emptyFrame (S_world T)).arity (emptyFrame (S_world T)).arity),
      semJudgment E eqs (((G_LeanProj hypsJ).rule (.inr (idx, Δ))).conclusion.instantiate σ)) :
    InferenceTheory.Translation (exprG_LeanProjTheory hypsJ) leanSemTheory :=
  InferenceTheory.Translation.ofRules (semClaim E eqs) fun {x ps} hrule => by
    refine InferenceTheory.Derives.infer (ps := ps.map (semClaim E eqs)) ?_ (fun q hq => .hyp hq)
    intro hps
    obtain ⟨site, σ, hconcl, hprems⟩ := hrule
    have hpremSem : ∀ p ∈ ((G_LeanProj hypsJ).rule site).premises, semJudgment E eqs (p.instantiate σ) := by
      intro p hp
      have hmem : p.instantiate σ ∈ ps.map Subtype.val := by
        rw [← hprems]; exact List.mem_map_of_mem hp
      obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hmem
      rw [← hqeq]
      exact hps (semClaim E eqs q) (List.mem_map_of_mem hq)
    change semJudgment E eqs x.val
    rw [← hconcl]
    cases site with
    | inr p =>
        exact hWorldHyp p.1 p.2 σ
    | inl msite =>
        cases msite with
        | axiomSite id ax found Γ assign hHead ok =>
            have hΓ : AllExpr Γ := by
              obtain ⟨u⟩ := unpackAxiomRule (Option.some_get ok).symm
              have hctx : (((G_LeanProj hypsJ).rule (.inl (.axiomSite id ax found Γ assign hHead ok))).conclusion.instantiate σ).context = Γ := by
                change ((liftRule B_world ((axiomRule? T ax Γ assign.bMap hHead).get ok)).conclusion.instantiate σ).context = Γ
                simp only [liftRule, u.conclEq]; rfl
              rw [← hctx, hconcl]; exact x.property
            exact hAllAx id ax found ax found Γ hΓ assign hHead ok σ hpremSem
        | dummySite Γ s allowed hHead =>
            have hsEq : s = exprSort := dummyAllowed_eq_exprSort allowed
            subst hsEq
            have hhEq : hHead = claimHead := mm0Head_eq_claimHead hHead
            subst hhEq
            have hΓ : AllExpr Γ := by
              have hctxEq : (((G_LeanProj hypsJ).rule (.inl (.dummySite Γ exprSort allowed claimHead))).conclusion.instantiate σ).context = Γ := rfl
              rw [← hctxEq, hconcl]; exact x.property
            have hprem1 := hpremSem _ (List.mem_singleton_self _)
            let F_d : Frame (mm0Sig T) := ⟨Unit, fun _ => (Γ, claimSort)⟩
            let σ₀ : OSLF.Binding.ContextualFamily.Assignment (S := mm0Sig T)
                F_d.arity B_world.arity := fun () => unfreezeTerm (σ ())
            have hσEq : (fun k : Unit => freezeTerm (σ₀ k)) = σ := by
              funext k; cases k; exact freezeTerm_unfreezeTerm (σ ())
            have h1 : instantiate σ (liftRuleTerm (B := B_world) (F := F_d)
                (weaken (t := exprSort) (generator (S := mm0Sig T) F_d.arity ()))) =
                weaken (t := exprSort) (σ ()) := by
              rw [← hσEq]
              refine (instantiate_liftRuleTerm (B := B_world) (F := F_d) σ₀ _).trans ?_
              unfold weaken
              rw [instantiate_rename, instantiate_generator, freezeTerm_rename]
              rfl
            have h2 : instantiate σ (liftRuleTerm (B := B_world) (F := F_d)
                (generator (S := mm0Sig T) F_d.arity ())) = σ () := by
              rw [← hσEq]
              refine (instantiate_liftRuleTerm (B := B_world) (F := F_d) σ₀ _).trans ?_
              rw [instantiate_generator]
            change semClaimTerm E eqs (instantiate σ (liftRuleTerm (B := B_world) (F := F_d)
              (weaken (t := exprSort) (generator (S := mm0Sig T) F_d.arity ())))) at hprem1
            change semClaimTerm E eqs (instantiate σ (liftRuleTerm (B := B_world) (F := F_d)
              (generator (S := mm0Sig T) F_d.arity ())))
            rw [h1] at hprem1
            rw [h2]
            exact dummySite_sound E eqs hΓ (t := σ ()) hprem1

end WorldHyps

/-- **The GSLT `InferenceTheory.Translation` from byte-certified `core.mm0 + alpha.mm0 + proj.mm0`**
(`exprG_LeanProjTheory hypsJ`) **to `Spec.TypedDefEq true .strictNeverZero` (`leanSemTheory`)**. -/
def mm0ProjToLeanTranslation (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ_w : Ctx (mm0Sig leanProjTheory)} (hΓw : AllExpr Γ_w)
    {rm_w : RegMap leanProjTheory B_world} {env_w : VarEnv (mm0Sig leanProjTheory) Γ_w}
    {hs : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity leanProjTheory) B_world)}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApart E eqs hs)
    (hfa : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity leanProjTheory) B_world) =>
        ∃ t, j = ⟨j.head, Γ_w, .cons t .nil⟩ ∧ ReadsTerm rm_w env_w h j.head.val t)
      hs hypsJ) :
    InferenceTheory.Translation (exprG_LeanProjTheory hypsJ) leanSemTheory :=
  mm0ExtToLeanTranslation E eqs
    (fun id _ found => all_axioms_sound E eqs ⟨id, leanProjTheory_thm_lt found⟩)
    (fun idx Δ σ => worldHyp_sound E eqs hΓw hwf hlic hfa idx Δ σ)

/-- Direct soundness corollary of `mm0ProjToLeanTranslation`: any `G_LeanProj hypsJ` derivation
of an `AllExpr` judgment satisfies `semJudgment E eqs`. -/
theorem g_leanProj_holds_semJudgment (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ_w : Ctx (mm0Sig leanProjTheory)} (hΓw : AllExpr Γ_w)
    {rm_w : RegMap leanProjTheory B_world} {env_w : VarEnv (mm0Sig leanProjTheory) Γ_w}
    {hs : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity leanProjTheory) B_world)}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApart E eqs hs)
    (hfa : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity leanProjTheory) B_world) =>
        ∃ t, j = ⟨j.head, Γ_w, .cons t .nil⟩ ∧ ReadsTerm rm_w env_w h j.head.val t)
      hs hypsJ)
    {j : FJudgment leanProjTheory} (hΓ : AllExpr j.context)
    (hholds : (G_LeanProj hypsJ).Holds (B := emptyFrame (S_world leanProjTheory)) j) :
    semJudgment E eqs j :=
  (leanSemTheory_holds_iff _).mp
    ((mm0ProjToLeanTranslation E eqs hΓw hwf hlic hfa).holds
      ((exprG_LeanProjTheory_holds_iff hypsJ j hΓ).mpr hholds))

end Mettapedia.Languages.MM0.LeanLogic.LeanProjAxiomSoundness
