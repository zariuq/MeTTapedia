module

public import Mettapedia.Languages.Lean.Spec.NatShapeLattice
public import Mettapedia.Languages.Lean.Spec.PropStructInversion

/-!
# Shared ranked `LE_InterpWith` soundness, validity, and substitution core

Pure-`Spec` generic infrastructure shared across finite-shape interpretations over
`NatShapeLattice.LE_InterpWith Const` (active `.v438` quotients, active `Eq`, large `Nat`,
and `Prop`-field projecting structures), avoiding duplication of the ranked `Derives`
soundness, `subst_self`, and `validity` inductions.

Zero `LeanComputationSource` or `Lean4Lean.Experimental` imports.

Exports:
1. Theory rank helpers: `below_closed_of_closed`, `grows_below_bound_of_ranked`.
2. Generic `InertCtx` / `Derives` core for any `.v438` closed no-delta theory `t`:
   - `InertCtx.lookup_formed`, `InertCtx.values_of_products`, `InertCtx.levelScope_of_closed`
   - `Derives.validity_of_formed`
   - `Derives.subst_self_of_no_delta`
3. Generic ranked finite-shape soundness for any `Const : TShape → Name → List VLevel → Prop`:
   - `LE_InterpWith.sound_ranked` (strong induction on `rank`, parameterized only by
     `hConst`, `hExtra`, `hSingleCtorBot`, and `hprop` for `projBeta`)
   - `LE_InterpWith.sound_of_ranked`
   - `LE_InterpWith.ctx_fits_of_sound`
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ShapeSoundCore

open Mettapedia.Languages.Lean.Spec.NatWeakHead
open Mettapedia.Languages.Lean.Spec.NatShapeLattice
open LE_InterpWith (InterpTypedWith FitsWith)
open Mettapedia.Languages.Lean.Spec.InertShapeInversion
open Mettapedia.Languages.Lean.Spec.PropStructInversion
open Revision (Theory Derives Grows)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)

/-! ## 1. Rank-closure helpers, generic `validity`, and generic `subst_self` -/

private theorem der_left {t : Theory} {U : Nat} {Γ : List LocalDecl} {x y T : Expr}
    (h : Derives t U .safe Γ x y T) : Derives t U .safe Γ x x T :=
  h.trans h.symm

private theorem der_right {t : Theory} {U : Nat} {Γ : List LocalDecl} {x y T : Expr}
    (h : Derives t U .safe Γ x y T) : Derives t U .safe Γ y y T :=
  h.symm.trans h

private theorem derives_outside {t : Theory} (hclosed : EnvClosed t.visible t.equations)
    {U : Nat} {x y T : Expr} (h : Derives t U .safe [] x y T)
    (hx : x.ClosedN 0) (hy : y.ClosedN 0) (hT : T.ClosedN 0) (Γ : List LocalDecl) :
    Derives t U .safe Γ x y T := by
  induction Γ with
  | nil => exact h
  | cons d _ ih =>
    have hw := ih.weak hclosed d
    simp only [Expr.lift, hx.liftN_eq (Nat.le_refl 0), hy.liftN_eq (Nat.le_refl 0),
      hT.liftN_eq (Nat.le_refl 0)] at hw
    exact hw

/-- `belowTheory t rank r` inherits `EnvClosed` from any `.v438` closed theory `t`. -/
public theorem below_closed_of_closed {t : Theory} (hrev : t.revision = .v438)
    (hclosed : EnvClosed t.visible t.equations) (rank : Name → Nat) (r : Nat) :
    EnvClosed (belowTheory t rank r).visible (belowTheory t rank r).equations where
  type_closed hit :=
    hclosed.type_closed ((belowTheory_visible_lookup_iff hrev rank r).1 hit).2
  value_closed hit hval :=
    hclosed.value_closed ((belowTheory_visible_lookup_iff hrev rank r).1 hit).2 hval
  eqn_closed law :=
    hclosed.eqn_closed ((belowTheory_grows t rank r).laws law)

/-- If every visible constant in `t` has `rank c < bound`, then `Grows t (belowTheory t rank bound)`. -/
public theorem grows_below_bound_of_ranked {t : Theory} (hrev : t.revision = .v438)
    {rank : Name → Nat} {bound : Nat}
    (hb : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → rank c < bound) :
    Grows t (belowTheory t rank bound) where
  revision := rfl
  projection := rfl
  names := {
    lookup := by
      intro c raw hit
      have hvis : t.visible.lookup c = some raw.hideProof := by
        rw [Theory.visible, hrev]; exact Env.lookup_hideProofs hit
      have hlt : rank c < bound := hb hvis
      change (if decide (rank c < bound) then t.env.lookup c else none) = some raw
      simp [hlt, hit]
    quotInit := id
  }
  features _ _ h := h
  equations _ _ h := h

/-- Every type looked up in an `InertCtx t U Γ` is formed at some sort. -/
public theorem InertCtx.lookup_formed {t : Theory} (hclosed : EnvClosed t.visible t.equations)
    {U : Nat} {Γ : List LocalDecl} (hctx : InertCtx t U Γ) {i : Nat} {A : Expr}
    (h : LocalTyLookup Γ i A) : ∃ u, Derives t U .safe Γ A A (.sort u) := by
  induction hctx generalizing i A with
  | nil => cases h
  | cdecl _ hA ih =>
    cases h with
    | zeroC => exact ⟨_, hA.weak hclosed _⟩
    | succ h' => obtain ⟨u, hu⟩ := ih h'; exact ⟨u, hu.weak hclosed _⟩
  | ldecl _ hA _ ih =>
    cases h with
    | zeroL => exact ⟨_, hA.weak hclosed _⟩
    | succ h' => obtain ⟨u, hu⟩ := ih h'; exact ⟨u, hu.weak hclosed _⟩

/-- Every `InertCtx t U Γ` satisfies `RevisionProducts.Values t .safe U Γ` once `t` has
`RevisionProducts.Signature t .safe`. -/
public theorem InertCtx.values_of_products {t : Theory}
    (hclosed : EnvClosed t.visible t.equations) (hprod : RevisionProducts.Signature t .safe)
    {U : Nat} {Γ : List LocalDecl} (hctx : InertCtx t U Γ) :
    RevisionProducts.Values t .safe U Γ := by
  induction hctx with
  | nil => intro _ _ _ h; cases h
  | cdecl _ _ ih => exact ih.extend hclosed _ (by nofun)
  | ldecl _ _ hv ih =>
    exact ih.extend hclosed _ (by
      intro _ _ eq; cases eq
      exact (RevisionProducts.endpoints hclosed hprod hv ih).1)

/-- Every declaration in an `InertCtx t U Γ` has well-scoped universe levels in `U`. -/
public theorem InertCtx.levelScope_of_closed {t : Theory} (hclosed : EnvClosed t.visible t.equations)
    {U : Nat} {Γ : List LocalDecl} (hctx : InertCtx t U Γ) :
    ∀ d ∈ Γ, LocalDecl.LevelWF U d := by
  induction hctx with
  | nil => intro _ hm; cases hm
  | cdecl _ hA ih =>
    have hwf := ((hA.forget (fun _ => hclosed)).levelScope ih).1
    exact List.forall_mem_cons.mpr ⟨hwf, ih⟩
  | ldecl _ _ hv ih =>
    have hwf := (hv.forget (fun _ => hclosed)).levelScope ih
    exact List.forall_mem_cons.mpr ⟨⟨hwf.2.2, hwf.1⟩, ih⟩

/-- Generic type-formation validity for any `.v438` closed no-delta theory `t` whose constants
and active equations have formed types and whose `RevisionProducts.Signature` holds. -/
public theorem Derives.validity_of_formed {t : Theory}
    (hrev : t.revision = .v438)
    (hclosed : EnvClosed t.visible t.equations)
    (hno_delta : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none)
    (hprod : RevisionProducts.Signature t .safe)
    (hconst_formed : ∀ ⦃c ci U ls⦄,
      t.visible.lookup c = some ci → constAllowed .safe ci →
      (∀ l ∈ ls, l.WF U) → ls.length = ci.uvars →
      ∃ u, Derives t U .safe [] (ci.type.instL ls) (ci.type.instL ls) (.sort u))
    (heqn_formed : ∀ ⦃df U ls⦄,
      t.equations df → eqAllowed .safe df →
      df.lhs.LevelWF df.uvars → df.rhs.LevelWF df.uvars → df.type.LevelWF df.uvars →
      (∀ l ∈ ls, l.WF U) → ls.length = df.uvars →
      ∃ u, Derives t U .safe [] (df.type.instL ls) (df.type.instL ls) (.sort u))
    {U : Nat} {Γ : List LocalDecl} {x y A : Expr}
    (h : Derives t U .safe Γ x y A) (hctx : InertCtx t U Γ) :
    ∃ u, Derives t U .safe Γ A A (.sort u) := by
  induction h with
  | bvar hv => exact InertCtx.lookup_formed hclosed hctx hv
  | bvarZeta hv => exact InertCtx.lookup_formed hclosed hctx (LocalValLookup.toTyLookup hv)
  | symm _ ih | eta _ ih => exact ih hctx
  | trans _ _ ih₁ _ => exact ih₁ hctx
  | sortDF wf _ _ => exact ⟨_, .sortDF wf wf rfl⟩
  | @constDF Γ c ci ls ls' hit safe _ wfl _ len _ =>
    obtain ⟨u, hty⟩ := hconst_formed hit safe wfl len
    have hcl := (hclosed.type_closed hit).instL ls
    exact ⟨u, derives_outside hclosed hty hcl hcl trivial _⟩
  | appDF _ arg ihf _ =>
    obtain ⟨_, hPi⟩ := ihf hctx
    obtain ⟨_, _, hcod⟩ :=
      (RevisionProducts.endpoints hclosed hprod hPi (InertCtx.values_of_products hclosed hprod hctx)).1 _ _ rfl
    exact ⟨_, hcod.inst_cdecl hclosed (der_left arg)⟩
  | lamDF dom _ _ ihb =>
    have hA := der_left dom
    obtain ⟨_, hB⟩ := ihb (.cdecl hctx hA)
    exact ⟨_, .forallEDF hA hB⟩
  | forallEDF dom body =>
    have hwf :=
      ((Derives.forallEDF dom body).forget (fun _ => hclosed)).levelScope
        (InertCtx.levelScope_of_closed hclosed hctx)
    exact ⟨_, .sortDF hwf.2.2 hwf.2.2 rfl⟩
  | defeqDF hAB _ => exact ⟨_, der_right hAB⟩
  | beta _ ha ihb iha =>
    obtain ⟨_, hA⟩ := iha hctx
    obtain ⟨_, hB⟩ := ihb (.cdecl hctx hA)
    exact ⟨_, hB.inst_cdecl hclosed ha⟩
  | proofIrrel hp _ _ => exact ⟨_, hp⟩
  | delta hit _ hval =>
    have hnone := hno_delta hit; rw [hval] at hnone; cases hnone
  | @extra Γ df ls law safe wfl wfr wft wfls len =>
    obtain ⟨u, hty⟩ := heqn_formed law safe wfl wfr wft wfls len
    have hcl := (hclosed.eqn_closed law).2.2.instL ls
    exact ⟨u, derives_outside hclosed hty hcl hcl trivial _⟩
  | letDF dom val _ _ _ ihb =>
    have hA := der_left dom
    have hv := der_left val
    obtain ⟨_, hB⟩ := ihb (.ldecl hctx hA hv)
    exact ⟨_, hB.inst_ldecl hclosed hv⟩
  | zeta val _ ihv ihb =>
    obtain ⟨_, hA⟩ := ihv hctx
    obtain ⟨_, hB⟩ := ihb (.ldecl hctx hA val)
    exact ⟨_, hB.inst_ldecl hclosed val⟩
  | natLitDF _ _ ih => exact ih hctx
  | strLitDF rev => rw [hrev] at rev; cases rev
  | projDF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfield _ _ _ _ _ _ =>
    exact ⟨_, hfield⟩
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihval =>
    exact ihval hctx
  | structEta _ _ _ _ _ _ _ _ ihe _ =>
    exact ihe hctx
  | unique _ _ _ _ ihx _ _ => exact ihx hctx

private theorem esubst_appN_local (σ : Subst) (f : Expr) (xs : List Expr) :
    esubst σ (f.appN xs) = (esubst σ f).appN (xs.map (esubst σ)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

private theorem esubst_projArgs_local (σ : Subst) (tn : Name) (params : List Expr) (n : Nat) (e : Expr) :
    (params ++ (List.range n).map (fun j => Expr.proj tn j e)).map (esubst σ) =
      params.map (esubst σ) ++ (List.range n).map (fun j => Expr.proj tn j (esubst σ e)) := by
  simp [List.map_append, List.map_map, Function.comp, esubst]

private theorem esubst_getD_local (σ : Subst) (xs : List Expr) (k : Nat) :
    (xs.map (esubst σ)).getD k (.sort .zero) = esubst σ (xs.getD k (.sort .zero)) := by
  simp only [List.getD, List.getElem?_map]; cases xs[k]? <;> rfl

private def liftK : Nat → Subst → Subst
  | 0, σ => σ
  | k + 1, σ => (liftK k σ).lift

private theorem liftK_lt {k i : Nat} (σ : Subst) (h : i < k) : liftK k σ i = .bvar i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp [liftK, Subst.lift, ih (Nat.lt_of_succ_lt_succ h), Expr.lift, Expr.liftN,
        Lean4Lean.liftVar, Nat.add_comm]

private theorem liftK_ge {k i : Nat} (σ : Subst) (h : k ≤ i) :
    liftK k σ i = (σ (i - k)).liftN k 0 := by
  induction k generalizing i with
  | zero => simp [liftK, Expr.liftN_zero]
  | succ k ih =>
    cases i with
    | zero => omega
    | succ j =>
      have hk : k ≤ j := Nat.le_of_succ_le_succ h
      simp only [liftK, Subst.lift, ih hk, Expr.lift]
      rw [Expr.liftN_liftN_merge _ k 1 0 0 (Nat.zero_le _) (Nat.zero_le _), Nat.succ_sub_succ]

private theorem esubst_liftK_hasLooseBVar (e : Expr) :
    ∀ (σ : Subst) (d : Nat), (esubst (liftK (d + 1) σ) e).hasLooseBVar d = e.hasLooseBVar d := by
  induction e with
  | bvar i =>
    intro σ d
    by_cases hlt : i < d + 1
    · rw [esubst, liftK_lt σ hlt]
    · have hge : d + 1 ≤ i := Nat.le_of_not_lt hlt
      rw [esubst, liftK_ge σ hge]
      rw [Expr.hasLooseBVar_liftN_gap _ (Nat.zero_le d) (by omega)]
      have hne : i ≠ d := by omega
      simp [Expr.hasLooseBVar, hne]
  | sort | const | lit => intro _ _; rfl
  | app _ _ ih1 ih2 => intro σ d; simp [esubst, Expr.hasLooseBVar, ih1, ih2]
  | lam A _ ih1 ih2 =>
    intro σ d; simp only [esubst, Expr.hasLooseBVar, ih1]
    simpa [liftK] using congrArg (A.hasLooseBVar d || ·) (ih2 σ (d + 1))
  | forallE A _ ih1 ih2 =>
    intro σ d; simp only [esubst, Expr.hasLooseBVar, ih1]
    simpa [liftK] using congrArg (A.hasLooseBVar d || ·) (ih2 σ (d + 1))
  | letE A v _ ih1 ih2 ih3 =>
    intro σ d; simp only [esubst, Expr.hasLooseBVar, ih1, ih2]
    simpa [liftK] using congrArg ((A.hasLooseBVar d || v.hasLooseBVar d) || ·) (ih3 σ (d + 1))
  | proj _ _ _ ih => intro σ d; simp [esubst, Expr.hasLooseBVar, ih]

private theorem esubst_lift_hasLooseBVar (σ : Subst) (e : Expr) :
    (esubst σ.lift e).hasLooseBVar 0 = e.hasLooseBVar 0 :=
  esubst_liftK_hasLooseBVar e σ 0

/-- Generic reflexive simultaneous substitution for any `.v438` closed no-delta theory `t`. -/
public theorem Derives.subst_self_of_no_delta {t : Theory}
    (hrev : t.revision = .v438)
    (hclosed : EnvClosed t.visible t.equations)
    (hno_delta : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none)
    {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} {x y T : Expr}
    (h : Derives t U .safe Γ x y T) (S : InertSubstSelf t U Γ₀ σ Γ) :
    Derives t U .safe Γ₀ (esubst σ x) (esubst σ y) (esubst σ T) := by
  induction h generalizing Γ₀ σ with
  | bvar hv => exact S.bvar hv
  | symm _ ih => exact (ih S).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ S).trans (ih₂ S)
  | sortDF wf₁ wf₂ eq => exact .sortDF wf₁ wf₂ eq
  | constDF hit safe scope wfl wfr len eq =>
    rw [closedN_esubst_zero ((hclosed.type_closed hit).instL _)]
    exact .constDF hit safe scope wfl wfr len eq
  | appDF _ _ ihf iha => rw [esubst_inst]; exact .appDF (ihf S) (iha S)
  | lamDF _ _ ihA ihb => exact .lamDF (ihA S) (ihb (S.lift_cdecl hclosed))
  | forallEDF _ _ ihA ihB => exact .forallEDF (ihA S) (ihB (S.lift_cdecl hclosed))
  | defeqDF _ _ ihT ihe => exact .defeqDF (ihT S) (ihe S)
  | beta _ _ ihb iha => rw [esubst_inst, esubst_inst]; exact .beta (ihb (S.lift_cdecl hclosed)) (iha S)
  | eta _ ih => simp only [esubst, lift_esubst]; exact .eta (ih S)
  | proofIrrel _ _ _ ihp ih₁ ih₂ => exact .proofIrrel (ihp S) (ih₁ S) (ih₂ S)
  | delta hit _ hval =>
    have hnone := hno_delta hit; rw [hval] at hnone; cases hnone
  | extra law safe wfl wfr wft wfls len =>
    obtain ⟨cl, cr, ct⟩ := hclosed.eqn_closed law
    rw [closedN_esubst_zero (cl.instL _), closedN_esubst_zero (cr.instL _),
        closedN_esubst_zero (ct.instL _)]
    exact .extra law safe wfl wfr wft wfls len
  | bvarZeta hv => exact S.bvarZeta hv
  | letDF _ _ _ ihA ihv ihb =>
    rw [esubst_inst]; exact .letDF (ihA S) (ihv S) (ihb (S.lift_ldecl hclosed))
  | zeta _ _ ihv ihb =>
    rw [esubst_inst, esubst_inst]; exact .zeta (ihv S) (ihb (S.lift_ldecl hclosed))
  | natLitDF hit _ ih =>
    rw [closedN_esubst_zero (natLitToConstructor_closed _ 0)]
    exact .natLitDF hit (by simpa [esubst, closedN_esubst_zero (natLitToConstructor_closed _ 0)] using ih S)
  | strLitDF rev => rw [hrev] at rev; cases rev
  | @projDF Γ tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor
      i ls params indices s₁ s₂ fieldLvl fieldTy ΓT ΔC lT vT BC rTys stepDoms stepBodies finalBody
      grant hl hlc arity _ hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope _ _
      hrTys hDoms hBodies hr0 hsteps hnext _ hfinal _ hguard ihHead ihSort ihObj ihDep ihField =>
    have hObj := ihObj S; have hSort := ihSort S; have hFld := ihField S
    simp only [esubst_appN_local, esubst, List.map_append] at hObj hSort ⊢
    refine .projDF (vT := vT) (rTys := rTys.map (esubst σ)) (stepDoms := stepDoms.map (esubst σ))
      (stepBodies := stepBodies.map (esubst σ.lift)) (finalBody := esubst σ.lift finalBody)
      grant hl hlc arity ?_ hΔC hi (by simpa using hparams) (by simpa using hindices)
      hls1 hls2 hlsScope hctorScope hSort hObj (by simpa using hrTys) (by simpa using hDoms)
      (by simpa using hBodies) ?_ ?_ ?_ ?_ ?_ hFld hguard
    · intro hidden
      have proof := ihHead hidden S
      have hTcl : T.ClosedN 0 := hclosed.type_closed hl
      have hArcl : (Expr.forallTel ΓT (.sort lT)).ClosedN 0 := arity.closed hTcl
      rw [closedN_esubst_zero (hTcl.instL ls), closedN_esubst_zero (hArcl.instL ls), esubst] at proof
      exact proof
    · rw [List.getElem?_map, hr0, Option.map_some]
      have hCcl : (Expr.forallTel ΔC BC).ClosedN 0 := hclosed.type_closed hlc
      exact congrArg some (closedN_esubst_zero (hCcl.instL ls) σ)
    · intro j; rw [List.getElem?_map, hsteps j, Option.map_some, esubst, esubst_getD_local, esubst_getD_local]
    · intro j
      rw [List.getElem?_map, hnext j, Option.map_some, esubst_inst, esubst_getD_local,
        ← esubst_projArgs_local σ tn params i s₁, esubst_getD_local]
    · intro j before guard uses
      rw [esubst_getD_local, esubst_lift_hasLooseBVar] at uses
      rw [esubst_getD_local]; exact ihDep j before guard uses S
    · rw [List.getElem?_map, hfinal, Option.map_some, esubst]
  | @projBeta Γ tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor
      i ls args fieldTy val ΔC BC aTys aDoms aBodies
      grant hl hlc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext _ _ _
      ihArgs ihProj ihVal =>
    have hP := ihProj S
    simp only [esubst, esubst_appN_local] at hP ⊢
    refine .projBeta (aTys := aTys.map (esubst σ)) (aDoms := aDoms.map (esubst σ))
      (aBodies := aBodies.map (esubst σ.lift)) grant hl hlc hΔC hls hi (by simpa using hargs)
      ?_ (by simpa using haTys) (by simpa using haDoms) (by simpa using haBodies)
      ?_ ?_ ?_ ?_ hP (ihVal S)
    · rw [List.getElem?_map, hval, Option.map_some]
    · rw [List.getElem?_map, ha0, Option.map_some]
      have hCcl : (Expr.forallTel ΔC BC).ClosedN 0 := hclosed.type_closed hlc
      exact congrArg some (closedN_esubst_zero (hCcl.instL ls) σ)
    · intro j; rw [List.getElem?_map, hasteps j, Option.map_some, esubst, esubst_getD_local, esubst_getD_local]
    · intro j; rw [List.getElem?_map, hanext j, Option.map_some, esubst_inst, esubst_getD_local, esubst_getD_local]
    · intro j; rw [esubst_getD_local, esubst_getD_local]; exact ihArgs j S
  | @structEta Γ tn indU T nP nN allNms isRefl uInd ctorNm ctorU nF uCtor ls params e
      ΔC BC grant hl hlc hΔC hls hparams _ _ ihObj ihFields =>
    have hO := ihObj S; have hF := ihFields S
    simp only [esubst_appN_local, esubst, esubst_projArgs_local] at hO hF ⊢
    exact .structEta grant hl hlc hΔC hls (by simpa using hparams) hO hF
  | unique rev _ _ _ ihx ihy ihg =>
    have hg := ihg ((S.lift_cdecl hclosed).lift_cdecl hclosed)
    simp only [lift_esubst] at hg
    have hl2 : ∀ (e : Expr), esubst σ.lift.lift (e.liftN 2) = (esubst σ e).liftN 2 := by
      intro e
      have h1 := lift_esubst e σ
      have h2 := lift_esubst e.lift σ.lift
      simpa [Expr.lift, Expr.liftN_liftN_merge] using h2.trans (congrArg Expr.lift h1)
    rw [hl2] at hg
    exact .unique rev (ihx S) (ihy S) hg

/-! ## 2. Generic ranked `LE_InterpWith Const` soundness driver -/

private theorem stripExpr_proj_local (Γ : List LocalDecl) (tn : Name) (i : Nat) (e : Expr) :
    stripExpr Γ (.proj tn i e) = .proj tn i (stripExpr Γ e) := rfl

private theorem stripExpr_appN_local (Γ : List LocalDecl) (f : Expr) (xs : List Expr) :
    stripExpr Γ (f.appN xs) = (stripExpr Γ f).appN (xs.map (stripExpr Γ)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

private theorem le_interpWith_closedN_iff {Const : TShape → Name → List VLevel → Prop}
    {e : Expr} {k : Nat} (hc : e.ClosedN k)
    {ρ₁ ρ₂ : Valuation} (hag : ∀ i, i < k → ρ₁ i = ρ₂ i) {m : TShape} :
    LE_InterpWith Const ρ₁ m e ↔ LE_InterpWith Const ρ₂ m e := by
  have dir : ∀ {ρ₁ ρ₂ : Valuation} {m : TShape} {e : Expr} {k : Nat},
      e.ClosedN k → (∀ i, i < k → ρ₁ i = ρ₂ i) →
      LE_InterpWith Const ρ₁ m e → LE_InterpWith Const ρ₂ m e := by
    intro ρ₁ ρ₂ m e k hc hag h
    induction h generalizing k ρ₂ with
    | bot hb => exact .bot hb
    | bvar hb => exact .bvar (hag _ hc ▸ hb)
    | sort hb => exact .sort hb
    | const hc' => exact .const hc'
    | app _ _ hb ihf iha => exact .app (ihf hc.1 hag) (iha hc.2 hag) hb
    | lam _ hd _ hle iha ihb =>
      refine .lam (iha hc.1 hag) hd (fun x hx => ihb x hx hc.2 (fun i hi => ?_)) hle
      cases i with
      | zero => rfl
      | succ j => exact hag j (Nat.lt_of_succ_lt_succ hi)
    | forallE _ _ hd _ hle ihb ihb' ihbody =>
      refine .forallE (ihb hc.1 hag) (ihb' hc.1 hag) hd
        (fun x hx => ihbody x hx hc.2 (fun i hi => ?_)) hle
      cases i with
      | zero => rfl
      | succ j => exact hag j (Nat.lt_of_succ_lt_succ hi)
  exact ⟨dir hc hag, dir hc (fun i hi => (hag i hi).symm)⟩

private theorem stripSubst_telPrefix (Δ : List Expr) (k : Nat) :
    stripSubst (telPrefix Δ k) = Subst.id := by
  have go : ∀ (L : List LocalDecl), (∀ d ∈ L, ∃ A, d = .cdecl A) → stripSubst L = Subst.id := by
    intro L hL
    induction L with
    | nil => rfl
    | cons d tl ih =>
      obtain ⟨A, rfl⟩ := hL d List.mem_cons_self
      have htl := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      change (stripSubst tl).lift = Subst.id
      rw [htl]; funext i; cases i with
      | zero => rfl
      | succ j => simp [Subst.lift, Subst.id, Expr.lift, Expr.liftN, Lean4Lean.liftVar, Nat.add_comm]
  refine go (telPrefix Δ k) fun d hd => ?_
  simp only [telPrefix, List.mem_reverse, List.mem_map] at hd
  obtain ⟨A, _, rfl⟩ := hd; exact ⟨A, rfl⟩

private theorem stripExpr_telPrefix (Δ : List Expr) (k : Nat) (e : Expr) :
    stripExpr (telPrefix Δ k) e = zetaErase e := by
  simp [stripExpr, stripSubst_telPrefix, esubst_id]

private def argSub (xs : List Expr) : Nat → Subst
  | 0 => Subst.id
  | k + 1 => (argSub xs k).cons (xs.getD k (.sort .zero))

private theorem argSub_lt (xs : List Expr) :
    ∀ {k i : Nat}, i < k → argSub xs k i = xs.getD (k - 1 - i) (.sort .zero) := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    intro i hi
    cases i with
    | zero => simp [argSub, Subst.cons]
    | succ j =>
      have hj : j < k := Nat.lt_of_succ_lt_succ hi
      have hsub : k + 1 - 1 - (j + 1) = k - 1 - j := by omega
      rw [argSub, Subst.cons, hsub]; exact ih hj

private theorem esubst_congr_closedN {e : Expr} {k : Nat} (hc : e.ClosedN k)
    {σ₁ σ₂ : Subst} (heq : ∀ i < k, σ₁ i = σ₂ i) : esubst σ₁ e = esubst σ₂ e := by
  induction e generalizing k σ₁ σ₂ with
  | bvar i => exact heq i hc
  | sort | const | lit => rfl
  | app _ _ ih1 ih2 => rw [esubst, esubst, ih1 hc.1 heq, ih2 hc.2 heq]
  | lam _ _ ih1 ih2 =>
    rw [esubst, esubst, ih1 hc.1 heq]
    refine congrArg (Expr.lam _) (ih2 hc.2 fun i hi => ?_)
    cases i with | zero => rfl | succ j => simp [Subst.lift, heq j (Nat.lt_of_succ_lt_succ hi)]
  | forallE _ _ ih1 ih2 =>
    rw [esubst, esubst, ih1 hc.1 heq]
    refine congrArg (Expr.forallE _) (ih2 hc.2 fun i hi => ?_)
    cases i with | zero => rfl | succ j => simp [Subst.lift, heq j (Nat.lt_of_succ_lt_succ hi)]
  | letE _ _ _ ih1 ih2 ih3 =>
    rw [esubst, esubst, ih1 hc.1 heq, ih2 hc.2.1 heq]
    refine congrArg (Expr.letE _ _) (ih3 hc.2.2 fun i hi => ?_)
    cases i with | zero => rfl | succ j => simp [Subst.lift, heq j (Nat.lt_of_succ_lt_succ hi)]
  | proj _ _ _ ih => exact congrArg (Expr.proj _ _) (ih hc heq)

private theorem zetaErase_esubst_gen (e : Expr) :
    ∀ (σ : Subst), zetaErase (esubst σ e) = esubst (fun i => zetaErase (σ i)) (zetaErase e) := by
  induction e with
  | bvar i => intro _; rfl
  | sort | const => intro _; rfl
  | lit l =>
    intro σ
    cases l with
    | natVal n =>
      have hcl : (natToPeano n).ClosedN 0 := by
        simpa [zetaErase_natLitToConstructor] using closedN_zetaErase (natLitToConstructor_closed n 0)
      exact (closedN_esubst_zero hcl _).symm
    | strVal _ => rfl
  | app _ _ ih1 ih2 => intro σ; simp [esubst, zetaErase, ih1, ih2]
  | lam _ _ ih1 ih2 =>
    intro σ
    have hlift : (fun i => zetaErase (σ.lift i)) = Subst.lift (fun i => zetaErase (σ i)) := by
      funext i; cases i with | zero => rfl | succ j => exact zetaErase_lift (σ j)
    simp [esubst, zetaErase, ih1, ih2, hlift]
  | forallE _ _ ih1 ih2 =>
    intro σ
    have hlift : (fun i => zetaErase (σ.lift i)) = Subst.lift (fun i => zetaErase (σ i)) := by
      funext i; cases i with | zero => rfl | succ j => exact zetaErase_lift (σ j)
    simp [esubst, zetaErase, ih1, ih2, hlift]
  | letE _ _ _ _ ih2 ih3 =>
    intro σ
    simp only [esubst, zetaErase, ih2, ih3]
    rw [esubst_inst, inst_eq_esubst, Subst.liftAt_zero, esubst_comp,
      inst_eq_esubst, Subst.liftAt_zero, esubst_comp]
    apply esubst_congr; intro i; cases i with
    | zero => rfl
    | succ j => simp only [Subst.lift, zetaErase_lift]
  | proj _ _ _ ih => intro σ; simp [esubst, zetaErase, ih]

private theorem stripExpr_esubst_argSub (Γ : List LocalDecl) (args : List Expr) {k : Nat}
    {e : Expr} (hc : e.ClosedN k) :
    stripExpr Γ (esubst (argSub args k) e) =
      esubst (argSub (args.map (stripExpr Γ)) k) (zetaErase e) := by
  simp only [stripExpr, zetaErase_esubst_gen, esubst_comp]
  apply esubst_congr_closedN (closedN_zetaErase hc)
  intro i hi
  rw [argSub_lt _ hi, argSub_lt _ hi]
  have hget : (args.map (stripExpr Γ)).getD (k - 1 - i) (.sort .zero) =
      stripExpr Γ (args.getD (k - 1 - i) (.sort .zero)) := by
    simp only [List.getD, List.getElem?_map]; cases args[k - 1 - i]? <;> rfl
  rw [hget]; rfl

private theorem closedN_forallTel_drop {Δ : List Expr} {BC : Expr} :
    ∀ {k : Nat}, (Expr.forallTel Δ BC).ClosedN k →
      (∀ (j : Nat) (hj : j < Δ.length), (Δ[j]'hj).ClosedN (k + j)) ∧
      BC.ClosedN (k + Δ.length) := by
  induction Δ with
  | nil => intro k hc; exact ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), by simpa using hc⟩
  | cons A rest ih =>
    intro k hc
    rw [Expr.forallTel_cons] at hc
    obtain ⟨hrest, hBC⟩ := ih hc.2
    refine ⟨fun j hj => ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using hBC⟩
    cases j with
    | zero => simpa using hc.1
    | succ j' =>
      have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
      simpa [Nat.add_assoc, Nat.add_comm 1] using hrest j' hj'

private theorem levelWF_forallTel_all {Δ : List Expr} {BC : Expr} {U : Nat}
    (hwf : (Expr.forallTel Δ BC).LevelWF U) :
    (∀ d ∈ Δ, d.LevelWF U) ∧ BC.LevelWF U := by
  induction Δ with
  | nil => exact ⟨(fun _ hm => nomatch hm), hwf⟩
  | cons A rest ih =>
    rw [Expr.forallTel_cons] at hwf
    obtain ⟨hrest, hBC⟩ := ih hwf.2
    exact ⟨List.forall_mem_cons.mpr ⟨hwf.1, hrest⟩, hBC⟩

private theorem levelWF_liftN {e : Expr} {U n k : Nat} (h : e.LevelWF U) :
    (e.liftN n k).LevelWF U := by
  induction e generalizing k with
  | bvar | lit => trivial
  | sort | const => exact h
  | app _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | lam _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | forallE _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | proj _ _ _ ih => exact ih h

private theorem levelWF_instL {e : Expr} {U V : Nat} {ls : List VLevel}
    (he : e.LevelWF U) (hls : ∀ l ∈ ls, l.WF V) (hlen : ls.length = U) :
    (e.instL ls).LevelWF V := by
  have lvl : ∀ {l : VLevel}, l.WF U → (l.inst ls).WF V := by
    intro l hl
    induction l with
    | zero => trivial
    | succ _ ih => exact ih hl
    | max _ _ ih1 ih2 => exact ⟨ih1 hl.1, ih2 hl.2⟩
    | imax _ _ ih1 ih2 => exact ⟨ih1 hl.1, ih2 hl.2⟩
    | param i =>
      have hi : i < ls.length := hlen ▸ hl
      simp only [VLevel.inst, List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hls _ (List.getElem_mem hi)
  induction e with
  | bvar | lit => trivial
  | sort l => exact lvl he
  | const _ us =>
    intro l hl; obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl; exact lvl (he u hu)
  | app _ _ ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
  | lam _ _ ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
  | forallE _ _ ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1 he.1, ih2 he.2.1, ih3 he.2.2⟩
  | proj _ _ _ ih => exact ih he

private theorem levelWF_appN_head {f : Expr} {xs : List Expr} {U : Nat}
    (h : (f.appN xs).LevelWF U) : f.LevelWF U := by
  induction xs generalizing f with
  | nil => exact h
  | cons x xs ih => exact (ih h).1

private theorem aTys_eq_esubst {ΔC : List Expr} {BC : Expr} {ls : List VLevel}
    {args aTys aDoms aBodies : List Expr}
    (h0 : aTys[0]? = some ((Expr.forallTel ΔC BC).instL ls))
    (hsteps : ∀ k : Fin ΔC.length,
      aTys[k.val]? = some (.forallE (aDoms.getD k.val (.sort .zero))
        (aBodies.getD k.val (.sort .zero))))
    (hnext : ∀ k : Fin ΔC.length,
      aTys[k.val + 1]? = some ((aBodies.getD k.val (.sort .zero)).inst
        (args.getD k.val (.sort .zero)))) :
    ∀ k, k ≤ ΔC.length →
      aTys[k]? = some (esubst (argSub args k) ((Expr.forallTel (ΔC.drop k) BC).instL ls)) := by
  intro k
  induction k with
  | zero => intro _; simpa [argSub, esubst_id] using h0
  | succ k ih =>
    intro hk
    have hlt : k < ΔC.length := Nat.lt_of_succ_le hk
    have hprev := ih (Nat.le_of_lt hlt)
    have hstep := hsteps ⟨k, hlt⟩
    rw [List.drop_eq_getElem_cons hlt, Expr.forallTel_cons, Expr.instL, esubst] at hprev
    have heq := Option.some.inj (hstep.symm.trans hprev)
    injection heq with _ hbody
    rw [hnext ⟨k, hlt⟩, hbody, inst_lift_cons]; rfl

private def pushVec : ∀ {k : Nat}, Valuation → (Fin k → TShape) → Valuation
  | 0, ρ, _ => ρ
  | _ + 1, ρ, xs => (pushVec ρ (fun j => xs j.castSucc)).push (xs ⟨_, Nat.lt_succ_self _⟩)

private theorem pushVec_lt : ∀ {k : Nat} (ρ : Valuation) (xs : Fin k → TShape) {i : Nat} (hi : i < k),
    pushVec ρ xs i = xs ⟨k - 1 - i, by omega⟩ := by
  intro k
  induction k with
  | zero => intro _ _ _ hi; omega
  | succ k ih =>
    intro ρ xs i hi
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < k := Nat.lt_of_succ_lt_succ hi
      have hsub : k + 1 - 1 - (j + 1) = k - 1 - j := by omega
      change pushVec ρ (fun r => xs r.castSucc) j = xs ⟨k + 1 - 1 - (j + 1), _⟩
      rw [ih ρ (fun r => xs r.castSucc) hj]
      exact congrArg xs (Fin.ext hsub.symm)

private theorem appN_const_bot {Const : TShape → Name → List VLevel → Prop}
    {ρ : Valuation} {c : Name} {ls : List VLevel} {xs : List Expr}
    (hbot : ∀ ⦃m⦄, Const m c ls → m ≤ TShape.bot)
    {m : TShape} (h : LE_InterpWith Const ρ m ((Expr.const c ls).appN xs)) : m ≤ TShape.bot := by
  have go : ∀ (f : Expr) (ys : List Expr),
      (∀ {m'}, LE_InterpWith Const ρ m' f → m' ≤ TShape.bot) →
      ∀ {m'}, LE_InterpWith Const ρ m' (f.appN ys) → m' ≤ TShape.bot := by
    intro f ys
    induction ys generalizing f with
    | nil => exact fun hf _ hm => hf hm
    | cons y ys ih =>
      intro hf
      refine ih (.app f y) fun {m'} hm => ?_
      cases hm with
      | bot hb => exact hb
      | @app _ f' a' _ _ _ hf' _ hle =>
        have hfb := hf hf'
        have happ := TShape.app_mono hfb (TShape.le_refl a')
        rw [TShape.app_bot_l] at happ
        exact TShape.le_trans hle happ
  exact go (.const c ls) xs (fun hm => by
    cases hm with
    | bot hb => exact hb
    | const hc => exact hbot hc) h

/-- Generic ranked finite-shape soundness driver for `LE_InterpWith Const` over any `.v438`
closed no-delta theory `t` with ranked `Prop`-field projection closure.
All structural rules (`bvar`, `bvarZeta`, `symm`, `trans`, `sortDF`, `appDF`, `lamDF`,
`forallEDF`, `defeqDF`, `beta`, `eta`, `proofIrrel`, `delta`, `letDF`, `zeta`, `natLitDF`,
`strLitDF`, `projDF`, ranked `projBeta`, `structEta`, `unique`) are proved once; callers
supply only the 3 domain plugins (`hConst`, `hExtra`, `hSingleCtorBot`) and `hprop`. -/
public theorem LE_InterpWith.sound_ranked
    {Const : TShape → Name → List VLevel → Prop} {t : Theory}
    (hrev : t.revision = .v438)
    (hclosed : EnvClosed t.visible t.equations)
    (hno_delta : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none)
    (hCMono : ∀ ⦃m₁ m₂ c ls⦄, m₁ ≤ m₂ → Const m₂ c ls → Const m₁ c ls)
    (hCJoin : ∀ ⦃m₁ m₂ c ls⦄, Const m₁ c ls → Const m₂ c ls →
      ∃ hc : m₁.Compat m₂, TShape.join m₁ m₂ hc ≤ TShape.bot ∨ Const (TShape.join m₁ m₂ hc) c ls)
    {rank : Name → Nat}
    (hConst : ∀ {U : Nat} {Γ : List LocalDecl} {c : Name} {ci : ConstInfo}
      {ls₁ ls₂ : List VLevel} {ρ : Valuation},
      t.visible.lookup c = some ci →
      constAllowed .safe ci →
      ci.type.LevelWF ci.uvars →
      (∀ l ∈ ls₁, l.WF U) →
      (∀ l ∈ ls₂, l.WF U) →
      ls₁.length = ci.uvars →
      List.Forall₂ (· ≈ ·) ls₁ ls₂ →
      (∀ {m : TShape}, LE_InterpWith Const ρ m (.const c ls₁) ↔
        LE_InterpWith Const ρ m (.const c ls₂)) ∧
      (∀ {m : TShape}, LE_InterpWith Const ρ m (.const c ls₁) →
        InterpTypedWith Const ρ m (.const c ls₁) (stripExpr Γ (ci.type.instL ls₁))))
    (hExtra : ∀ {U : Nat} {Γ : List LocalDecl} {df : Equation} {ls : List VLevel} {ρ : Valuation},
      t.equations df →
      eqAllowed .safe df →
      df.lhs.LevelWF df.uvars →
      df.rhs.LevelWF df.uvars →
      df.type.LevelWF df.uvars →
      (∀ l ∈ ls, l.WF U) →
      ls.length = df.uvars →
      (∀ {m : TShape}, LE_InterpWith Const ρ m (stripExpr Γ (df.lhs.instL ls)) ↔
        LE_InterpWith Const ρ m (stripExpr Γ (df.rhs.instL ls))) ∧
      (∀ {m : TShape}, LE_InterpWith Const ρ m (stripExpr Γ (df.lhs.instL ls)) →
        InterpTypedWith Const ρ m (stripExpr Γ (df.lhs.instL ls))
          (stripExpr Γ (df.type.instL ls))))
    (hSingleCtorBot : ∀ ⦃tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor ΔC BC⦄,
      t.allow Features.eta tn = true →
      t.visible.lookup tn =
        some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      t.visible.lookup ctorNm =
        some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      (∀ ⦃m ls⦄, Const m tn ls → m ≤ TShape.bot) ∧
      (∀ ⦃m ls⦄, Const m ctorNm ls → m ≤ TShape.bot))
    (hprop : ∀ ⦃tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor U ls i⦄
      {ΔC : List Expr} {BC : Expr},
      t.allow Features.projections tn = true →
      t.visible.lookup tn =
        some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      t.visible.lookup ctorNm =
        some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      (hΔC : ΔC.length = nP + nF) →
      (hi : i < nF) →
      (∀ l ∈ ls, l.WF U) →
      ls.length = ctorU →
      (Expr.forallTel ΔC BC).LevelWF ctorU ∧
      Derives (belowTheory t rank (rank ctorNm)) U .safe
        (telPrefix (ΔC.map (·.instL ls)) (nP + i))
        ((ΔC[nP + i]'(by omega)).instL ls)
        ((ΔC[nP + i]'(by omega)).instL ls)
        (.sort .zero)) :
    ∀ (r : Nat) {U : Nat} {Γ : List LocalDecl} {M N A : Expr},
      Derives (belowTheory t rank r) U .safe Γ M N A →
      (∀ d ∈ Γ, LocalDecl.LevelWF U d) →
      ∀ {ρ : Valuation}, FitsWith Const Γ ρ →
        (∀ {m : TShape}, LE_InterpWith Const ρ m (stripExpr Γ M) ↔
          LE_InterpWith Const ρ m (stripExpr Γ N)) ∧
        (∀ {m : TShape}, LE_InterpWith Const ρ m (stripExpr Γ M) →
          InterpTypedWith Const ρ m (stripExpr Γ M) (stripExpr Γ A)) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih_rank =>
    intro U Γ M N A h
    have hcl_r : EnvClosed (belowTheory t rank r).visible (belowTheory t rank r).equations :=
      below_closed_of_closed hrev hclosed rank r
    have hCJ := fun {ρ' : Valuation} {m₁ m₂ : TShape} {e : Expr}
        (h1 : LE_InterpWith Const ρ' m₁ e) (h2 : LE_InterpWith Const ρ' m₂ e) =>
      LE_InterpWith.compat_join hCMono hCJoin (Valuation.LE.refl ρ') h1 h2
    induction h with
    | bvar hv =>
      intro _ ρ W; exact ⟨fun {_} => Iff.rfl, fun hm => W.bvar hv hm⟩
    | bvarZeta hv =>
      intro _ ρ W
      rw [stripExpr_bvarZeta hv]
      exact ⟨fun {_} => Iff.rfl, fun hm => by
        rw [← stripExpr_bvarZeta hv] at hm ⊢
        exact W.bvar (LocalValLookup.toTyLookup hv) hm⟩
    | symm _ ih =>
      intro hΓ ρ W
      obtain ⟨heq, hty⟩ := ih hΓ W
      refine ⟨fun {_} => heq.symm, fun hm => ?_⟩
      obtain ⟨m', a, hm', hm'M, haA, htm⟩ := hty (heq.2 hm)
      exact ⟨m', a, hm', heq.1 hm'M, haA, htm⟩
    | trans _ _ ih1 ih2 =>
      intro hΓ ρ W
      obtain ⟨heq1, hty1⟩ := ih1 hΓ W
      obtain ⟨heq2, _⟩ := ih2 hΓ W
      exact ⟨fun {_} => heq1.trans heq2, hty1⟩
    | @sortDF Γ l₁ l₂ _ _ heq =>
      intro _ ρ _
      have hnz : vlevelNonZero l₁ = vlevelNonZero l₂ := vlevelNonZero_congr heq
      simp only [stripExpr_sort]
      refine ⟨fun {_} => ⟨fun h => .sort (hnz ▸ LE_InterpWith.sort_le h),
        fun h => .sort (hnz.symm ▸ LE_InterpWith.sort_le h)⟩, fun {m} hm => ?_⟩
      refine ⟨TShape.sort (vlevelNonZero l₁), TShape.type, LE_InterpWith.sort_le hm,
        .sort (TShape.le_refl _), ?_, TShape.HasType.sort_type⟩
      have hsucc : vlevelNonZero (.succ l₁) = true := vlevelNonZero_succ l₁
      exact .sort (by rw [hsucc]; exact TShape.le_refl _)
    | @constDF Γ c ci ls₁ ls₂ hit hsafe hwf wfl₁ wfl₂ len heqs =>
      intro _ ρ _
      have hit_t : t.visible.lookup c = some ci :=
        ((belowTheory_visible_lookup_iff hrev rank r).1 hit).2
      simp only [stripExpr_const]
      exact hConst hit_t hsafe hwf wfl₁ wfl₂ len heqs
    | appDF _ _ ihf iha =>
      intro hΓ ρ W
      obtain ⟨hf_eq, hf_ty⟩ := ihf hΓ W
      obtain ⟨ha_eq, _⟩ := iha hΓ W
      rw [stripExpr_app, stripExpr_app, stripExpr_inst_cdecl _ _ _ _]
      refine ⟨fun {m} => ⟨fun hm => ?_, fun hm => ?_⟩, fun hm => ?_⟩
      · cases hm with
        | bot hb => exact .bot hb
        | app hf ha hle => exact .app (hf_eq.1 hf) (ha_eq.1 ha) hle
      · cases hm with
        | bot hb => exact .bot hb
        | app hf ha hle => exact .app (hf_eq.2 hf) (ha_eq.2 ha) hle
      · exact LE_InterpWith.sound_app hCMono
          (fun {m'} hm' => by simpa [stripExpr_forallE] using hf_ty hm') hm
    | lamDF hA _ ihA ihb =>
      intro hΓ ρ W
      have hΓA : ∀ d ∈ LocalDecl.cdecl _ :: _, LocalDecl.LevelWF U d :=
        List.forall_mem_cons.mpr ⟨((hA.forget (fun _ => hcl_r)).levelScope hΓ).1, hΓ⟩
      obtain ⟨hA_eq, _⟩ := ihA hΓ W
      rw [stripExpr_lam, stripExpr_lam, stripExpr_forallE]
      refine ⟨fun {m} => ⟨fun hm => ?_, fun hm => ?_⟩, fun hm => ?_⟩
      · cases hm with
        | bot hb => exact .bot hb
        | lam ha hd hbody hle =>
          exact .lam (hA_eq.1 ha) hd
            (fun x hx => (ihb hΓA (W.cdecl ha (TShape.HasType.T_iff.2 hx))).1.1 (hbody x hx)) hle
      · cases hm with
        | bot hb => exact .bot hb
        | lam ha hd hbody hle =>
          exact .lam (hA_eq.2 ha) hd
            (fun x hx => (ihb hΓA (W.cdecl (hA_eq.2 ha) (TShape.HasType.T_iff.2 hx))).1.2 (hbody x hx)) hle
      · exact LE_InterpWith.sound_lam hCMono hCJoin
          (fun ha hx => (ihb hΓA (W.cdecl ha hx)).2) hm
    | forallEDF hA _ ihA ihB =>
      intro hΓ ρ W
      have hΓA : ∀ d ∈ LocalDecl.cdecl _ :: _, LocalDecl.LevelWF U d :=
        List.forall_mem_cons.mpr ⟨((hA.forget (fun _ => hcl_r)).levelScope hΓ).1, hΓ⟩
      obtain ⟨hA_eq, hA_ty⟩ := ihA hΓ W
      rw [stripExpr_forallE, stripExpr_forallE, stripExpr_sort]
      refine ⟨fun {m} => ⟨fun hm => ?_, fun hm => ?_⟩, fun hm => ?_⟩
      · cases hm with
        | bot hb => exact .bot hb
        | forallE hb hb' hd hbody hle =>
          exact .forallE (hA_eq.1 hb) (hA_eq.1 hb') hd
            (fun x hx => (ihB hΓA (W.cdecl hb' (TShape.HasType.T_iff.2 hx))).1.1 (hbody x hx)) hle
      · cases hm with
        | bot hb => exact .bot hb
        | forallE hb hb' hd hbody hle =>
          exact .forallE (hA_eq.2 hb) (hA_eq.2 hb') hd
            (fun x hx => (ihB hΓA (W.cdecl (hA_eq.2 hb') (TShape.HasType.T_iff.2 hx))).1.2 (hbody x hx)) hle
      · exact LE_InterpWith.sound_forallE hCMono hCJoin
          (fun {a} ha => InterpTypedWith.hsort' (fun {x} hx => by simpa [stripExpr_sort] using hA_ty hx) ha)
          (fun {a x} ha hx {e} he => by simpa [stripExpr_sort] using (ihB hΓA (W.cdecl ha hx)).2 he) hm
    | defeqDF _ _ ihAB ihxy =>
      intro hΓ ρ W
      obtain ⟨hAB_eq, _⟩ := ihAB hΓ W
      obtain ⟨hxy_eq, hxy_ty⟩ := ihxy hΓ W
      refine ⟨hxy_eq, fun hm => ?_⟩
      obtain ⟨m', a, hm', hm'x, haA, htm⟩ := hxy_ty hm
      exact ⟨m', a, hm', hm'x, hAB_eq.1 haA, htm⟩
    | beta _ ha ihb iha =>
      intro hΓ ρ W
      have hΓA : ∀ d ∈ LocalDecl.cdecl _ :: _, LocalDecl.LevelWF U d :=
        List.forall_mem_cons.mpr ⟨((ha.forget (fun _ => hcl_r)).levelScope hΓ).2.2, hΓ⟩
      obtain ⟨_, ha_ty⟩ := iha hΓ W
      rw [stripExpr_app, stripExpr_lam, stripExpr_inst_cdecl _ _ _ _, stripExpr_inst_cdecl _ _ _ _]
      refine ⟨fun {m} => ⟨LE_InterpWith.app_lam_le hCMono, fun hm => ?_⟩, fun hm => ?_⟩
      · obtain ⟨x, hb_m, hx_a⟩ := (LE_InterpWith.inst_iff hCMono hCJoin).1 hm
        obtain ⟨x', a_ty, hxx', hx'a, haA, htx'⟩ := ha_ty hx_a
        let k := max (max x'.1 a_ty.1) m.1
        have hx'k : x'.1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have ha_k : a_ty.1 ≤ k := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have hmk : m.1 ≤ k := Nat.le_max_right _ _
        let x'W : WShape k := x'.2.lift k hx'k
        let aW : WShape k := a_ty.2.lift k ha_k
        let mW : WShape k := m.2.lift k hmk
        let f : WShapeFun k := WShapeFun.single x'W mW
        have htx'W : x'W.HasType aW := (TShape.HasType.def hx'k ha_k).1 htx'
        have hm_le : m ≤ TShape.app (WShape.lam' f).T x' :=
          TShape.le_trans (TShape.lift_eqv hmk).1
            (TShape.le_trans TShape.le_app_lam'_single (TShape.app_mono (TShape.le_refl _) (TShape.lift_eqv hx'k).2))
        refine .app (.lam (haA.mono hCMono (TShape.lift_eqv ha_k).2) (WShape.HasDom.single htx'W)
          (fun z _ => ?_) (TShape.le_refl _)) hx'a hm_le
        by_cases hxz : x'W ≤ z
        · rw [WShapeFun.app_single_ge hxz]
          have hle_z := TShape.le_trans hxx' (TShape.le_trans (TShape.lift_eqv hx'k).1 (WShape.le_to_T hxz))
          exact (hb_m.mono hCMono (TShape.lift_eqv hmk).2).mono_l ((Valuation.LE.refl ρ).push hle_z)
        · rw [WShapeFun.app_single_not_ge hxz]; exact .bot (TShape.le_bot.2 rfl)
      · exact LE_InterpWith.sound_app hCMono
          (LE_InterpWith.sound_lam hCMono hCJoin (fun ha hx => (ihb hΓA (W.cdecl ha hx)).2)) hm
    | @eta Γ A B f _ ihf =>
      intro hΓ ρ W
      obtain ⟨_, hf_ty⟩ := ihf hΓ W
      rw [stripExpr_lam, stripExpr_app, stripExpr_lift_cdecl, stripExpr_bvar_zero_cdecl]
      have heq : ∀ {m : TShape},
          LE_InterpWith Const ρ m (.lam (stripExpr Γ A) (.app (stripExpr Γ f).lift (.bvar 0))) ↔
          LE_InterpWith Const ρ m (stripExpr Γ f) := by
        intro m
        constructor
        · intro hm
          cases hm with
          | bot hb => exact .bot hb
          | @lam _ n a g _ _ _ ha hd hbody hle =>
            have hpair : ∀ (p : Shape n × Shape n) (hp : p ∈ g.1),
                ∃ fp : TShape, LE_InterpWith Const ρ fp (stripExpr Γ f) ∧
                  (WShape.T ⟨p.2, (g.2.2 p hp).2⟩) ≤ TShape.app fp (WShape.T ⟨p.1, (g.2.2 p hp).1⟩) := by
              intro p hp
              let p1w : WShape n := ⟨p.1, (g.2.2 p hp).1⟩
              let p2w : WShape n := ⟨p.2, (g.2.2 p hp).2⟩
              obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness p1w
              have hgx' := hbody x' hx'ty
              have hp2_gx' := WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := p1w) (y := p2w) hp) hx'app)
              cases hgx' with
              | bot hb =>
                exact ⟨TShape.bot, .bot (TShape.le_refl _),
                  TShape.le_trans hp2_gx' (TShape.le_trans hb (TShape.bot_le _))⟩
              | app hfp ha0 hle0 =>
                have hfp' := LE_InterpWith.weak_iff.1 hfp
                have ha0_le := TShape.le_trans (LE_InterpWith.bvar_iff.1 ha0) (WShape.le_to_T hx'le)
                exact ⟨_, hfp', TShape.le_trans hp2_gx'
                  (TShape.le_trans hle0 (TShape.app_mono (TShape.le_refl _) ha0_le))⟩
            have hfold : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ g.1),
                ∃ fJ : TShape, LE_InterpWith Const ρ fJ (stripExpr Γ f) ∧
                  ∀ (p : Shape n × Shape n) (hp : p ∈ fl),
                    (WShape.T ⟨p.2, (g.2.2 p (hsub p hp)).2⟩) ≤
                      TShape.app fJ (WShape.T ⟨p.1, (g.2.2 p (hsub p hp)).1⟩) := by
              intro fl
              induction fl with
              | nil => intro _; exact ⟨TShape.bot, .bot (TShape.le_refl _), fun _ h => absurd h List.not_mem_nil⟩
              | cons p fl ih =>
                intro hsub
                obtain ⟨fp, hfp, hp_le⟩ := hpair p (hsub p List.mem_cons_self)
                obtain ⟨fr, hfr, hr_le⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
                obtain ⟨hc, hj⟩ := hCJ hfp hfr
                refine ⟨TShape.join fp fr hc, hj, fun q hq => ?_⟩
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact TShape.le_trans hp_le (TShape.app_mono (TShape.join_le_l hc) (TShape.le_refl _))
                · exact TShape.le_trans (hr_le q hq') (TShape.app_mono (TShape.join_le_r hc) (TShape.le_refl _))
            obtain ⟨fJ, hfJ, hall⟩ := hfold g.1 (fun _ h => h)
            obtain ⟨f', s', hfJ_le, hf', hs', htf'⟩ := hf_ty hfJ
            by_cases hf'_bot : f' ≤ TShape.bot
            · have hnotnz : ¬ ShapeFun.NonZero g.1 := by
                rintro ⟨p, hp, hne⟩
                have h1 := TShape.le_trans (hall p hp)
                  (TShape.app_mono (TShape.le_trans hfJ_le hf'_bot) (TShape.le_refl _))
                rw [TShape.app_bot_l] at h1
                exact hne (Shape.le_bot.2 (congrArg Subtype.val (TShape.le_bot.1 h1)))
              refine .bot (TShape.le_trans hle ?_)
              unfold WShape.lam'; simp [hnotnz]; exact TShape.le_bot.2 rfl
            · have hs'_nbot : ¬ s' ≤ TShape.bot := fun hb => hf'_bot (htf'.bot_r hb)
              rw [stripExpr_forallE] at hs'
              cases hs' with
              | bot hb => exact absurd hb hs'_nbot
              | forallE _ _ _ _ hsle =>
                rcases TShape.le_forallE_inv hsle with hsb | ⟨n_s, b_s, f_s, rfl, _, _⟩
                · exact absurd hsb hs'_nbot
                · rcases TShape.HasType.forallE_inv htf' with hfb | ⟨n_g, g', hnz', rfl, _⟩
                  · exact absurd hfb hf'_bot
                  · let K := max n n_g
                    have hnK : n ≤ K := Nat.le_max_left n n_g
                    have hngK : n_g ≤ K := Nat.le_max_right n n_g
                    have hg_le : g.lift K hnK ≤ g'.lift K hngK := by
                      refine ShapeFun.LE.iff.2 fun x y hxy => ?_
                      obtain ⟨⟨ox, oy⟩, hom, hpair'⟩ := List.mem_map.1 hxy
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair'
                      let oxw : WShape n := ⟨ox, (g.2.2 (ox, oy) hom).1⟩
                      let oyw : WShape n := ⟨oy, (g.2.2 (ox, oy) hom).2⟩
                      have hoy_app : oyw.T ≤ ((g'.lift K hngK).app (oxw.lift K hnK)).T := by
                        have h1 := TShape.le_trans (hall (ox, oy) hom) (TShape.app_mono hfJ_le (TShape.le_refl _))
                        have hgl := TShape.lift_eqv (x := WShape.lam g' hnz') (Nat.succ_le_succ hngK)
                        have heqv := TShape.app_lam_eqv (g'.lift K hngK)
                          ((WShapeFun.nonZero_lift_iff hngK).2 hnz') (oxw.lift K hnK)
                        exact TShape.le_trans h1
                          (TShape.le_trans (TShape.app_mono hgl.1 (TShape.lift_eqv hnK).1) heqv.1)
                      have hoy_w : oyw.lift K hnK ≤ (g'.lift K hngK).app (oxw.lift K hnK) := by
                        have := (TShape.LE.def hnK (Nat.le_refl K)).1 hoy_app
                        dsimp only [WShape.T] at this; rwa [WShape.lift_self] at this
                      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := (g'.lift K hngK).2.app_spec (oxw.lift K hnK).2
                      exact ⟨x0, y0, hm0, hx0, heq0 ▸ hoy_w⟩
                    have hlam_le : (WShape.lam' g).T ≤ (WShape.lam g' hnz').T := by
                      have h1 : (WShape.lam' g).T ≤ (WShape.lam' (g.lift K hnK)).T := by
                        rw [← WShape.lift_lam' hnK]; exact (TShape.lift_eqv (Nat.succ_le_succ hnK)).1
                      have h2 : (WShape.lam' (g.lift K hnK)).T ≤ (WShape.lam' (g'.lift K hngK)).T :=
                        WShape.le_to_T (WShape.lam'_le_lam' hg_le)
                      have h3 : (WShape.lam' (g'.lift K hngK)).T ≤ (WShape.lam g' hnz').T := by
                        have hnzK := (WShapeFun.nonZero_lift_iff hngK).2 hnz'
                        unfold WShape.lam'; simp only [hnzK, dite_true]
                        exact (TShape.lift_eqv (x := WShape.lam g' hnz') (Nat.succ_le_succ hngK)).2
                      exact TShape.le_trans h1 (TShape.le_trans h2 h3)
                    exact hf'.mono hCMono (TShape.le_trans hle hlam_le)
        · intro hm
          obtain ⟨f', s', hmf', hf', hs', htf'⟩ := hf_ty hm
          by_cases hf'_bot : f' ≤ TShape.bot
          · exact .bot (TShape.le_trans hmf' hf'_bot)
          · have hs'_nbot : ¬ s' ≤ TShape.bot := fun hb => hf'_bot (htf'.bot_r hb)
            rw [stripExpr_forallE] at hs'
            cases hs' with
            | bot hb => exact absurd hb hs'_nbot
            | @forallE _ n_pi b_pi b_pi' f_pi _ _ _ hb_pi hb_pi' hd_pi hbody_pi hsle =>
              rcases TShape.le_forallE_inv hsle with hsb | ⟨n_s, b_s, f_s, rfl, _, _⟩
              · exact absurd hsb hs'_nbot
              · rcases TShape.HasType.forallE_inv htf' with hfb | ⟨n_g, g, hnz, rfl, hlam⟩
                · exact absurd hfb hf'_bot
                · let K := max n_g n_s
                  have hng : n_g ≤ K := Nat.le_max_left n_g n_s
                  have hns : n_s ≤ K := Nat.le_max_right n_g n_s
                  have hs_orig : LE_InterpWith Const ρ (WShape.forallE b_s f_s).T
                      (.forallE (stripExpr Γ A) (stripExpr (.cdecl A :: Γ) B)) :=
                    .forallE hb_pi hb_pi' hd_pi hbody_pi hsle
                  have hb_A : LE_InterpWith Const ρ (b_s.lift K hns).T (stripExpr Γ A) :=
                    (hs_orig.forallE_inv hCMono).1.mono hCMono (TShape.lift_eqv hns).2
                  have hm_le : m ≤ (WShape.lam' (g.lift K hng)).T := by
                    have hnzK := (WShapeFun.nonZero_lift_iff hng).2 hnz
                    unfold WShape.lam'; simp only [hnzK, dite_true]
                    exact TShape.le_trans hmf' (TShape.lift_eqv (x := WShape.lam g hnz) (Nat.succ_le_succ hng)).1
                  refine .lam hb_A hlam.2.1 (fun x _ => ?_) hm_le
                  have happ_le : ((g.lift K hng).app x).T ≤ TShape.app (WShape.lam g hnz).T x.T := by
                    have heqv := TShape.app_lam_eqv (g.lift K hng) ((WShapeFun.nonZero_lift_iff hng).2 hnz) x
                    have hgl := TShape.lift_eqv (x := WShape.lam g hnz) (Nat.succ_le_succ hng)
                    exact TShape.le_trans heqv.2 (TShape.app_mono hgl.2 (TShape.le_refl _))
                  exact .app hf'.weak (.bvar (TShape.le_refl x.T)) happ_le
      refine ⟨heq, fun hm => ?_⟩
      obtain ⟨m', a, hm', hm'f, ha, htm⟩ := hf_ty (heq.1 hm)
      exact ⟨m', a, hm', heq.2 hm'f, ha, htm⟩
    | @proofIrrel Γ P p q _ _ _ ihP ihp ihq =>
      intro hΓ ρ W
      obtain ⟨_, hP_ty⟩ := ihP hΓ W
      obtain ⟨_, hp_ty⟩ := ihp hΓ W
      obtain ⟨_, hq_ty⟩ := ihq hΓ W
      have toBot : ∀ {M : Expr},
          (∀ {m}, LE_InterpWith Const ρ m M → InterpTypedWith Const ρ m M (stripExpr Γ P)) →
          ∀ {m}, LE_InterpWith Const ρ m M → m ≤ TShape.bot := by
        intro M hM m hm
        obtain ⟨m', a, hmm', _, haP, htm'⟩ := hM hm
        obtain ⟨a', s, haa', _, hs0, hta'⟩ := hP_ty haP
        rw [stripExpr_sort] at hs0
        have ha'_prop : a'.HasType (TShape.sort false) := by
          have hle := LE_InterpWith.sort_le hs0; rw [vlevelNonZero_zero] at hle
          exact TShape.HasType.mono_r hle TShape.HasType.sort_type hta'
        have hm'_a' : m'.HasType a' := TShape.HasType.mono_r haa' ha'_prop.toType htm'
        exact TShape.le_trans hmm' (ha'_prop.proofIrrel hm'_a')
      exact ⟨fun {_} => ⟨fun h => .bot (toBot hp_ty h), fun h => .bot (toBot hq_ty h)⟩,
        fun h => InterpTypedWith.bot (toBot hp_ty h)⟩
    | delta hit _ hval =>
      have hnone := hno_delta ((belowTheory_visible_lookup_iff hrev rank r).1 hit).2
      rw [hval] at hnone; cases hnone
    | @extra Γ df ls law hok wfl wfr wft wfls len =>
      intro _ ρ _
      exact hExtra ((belowTheory_grows t rank r).laws law) hok wfl wfr wft wfls len
    | @letDF Γ A A' _ v v' b b' B _ hv _ _ ihv ihb =>
      intro hΓ ρ W
      have hlv := (hv.forget (fun _ => hcl_r)).levelScope hΓ
      have hΓL : ∀ d ∈ LocalDecl.ldecl A v :: Γ, LocalDecl.LevelWF U d :=
        List.forall_mem_cons.mpr ⟨⟨hlv.2.2, hlv.1⟩, hΓ⟩
      obtain ⟨hv_eq, hv_ty⟩ := ihv hΓ W
      obtain ⟨hb_eq, hb_ty⟩ := ihb hΓL (W.ldecl hv_ty)
      rw [stripExpr_letE, stripExpr_letE, ← stripExpr_inst_ldecl Γ A v B]
      refine ⟨fun {m} => ?_, hb_ty⟩
      refine hb_eq.trans ?_
      rw [stripExpr_inst_ldecl Γ A v b', stripExpr_inst_ldecl Γ A' v' b',
        stripExpr_inst_cdecl Γ A b' v, stripExpr_inst_cdecl Γ A b' v']
      simp only [LE_InterpWith.inst_iff hCMono hCJoin]
      exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, h1, hv_eq.1 h2⟩, fun ⟨a, h1, h2⟩ => ⟨a, h1, hv_eq.2 h2⟩⟩
    | zeta hv _ ihv ihb =>
      intro hΓ ρ W
      have hlv := (hv.forget (fun _ => hcl_r)).levelScope hΓ
      have hΓL : ∀ d ∈ LocalDecl.ldecl _ _ :: _, LocalDecl.LevelWF U d :=
        List.forall_mem_cons.mpr ⟨⟨hlv.2.2, hlv.1⟩, hΓ⟩
      obtain ⟨_, hv_ty⟩ := ihv hΓ W
      obtain ⟨_, hb_ty⟩ := ihb hΓL (W.ldecl hv_ty)
      rw [stripExpr_letE, ← stripExpr_inst_ldecl _ _ _ _, ← stripExpr_inst_ldecl _ _ _ _]
      exact ⟨fun {_} => Iff.rfl, hb_ty⟩
    | natLitDF _ _ ih =>
      intro hΓ ρ W
      obtain ⟨_, typed⟩ := ih hΓ W
      rw [stripExpr_natLit, stripExpr_natLitToConstructor]
      simp only [stripExpr_natLitToConstructor] at typed
      exact ⟨fun {_} => Iff.rfl, typed⟩
    | strLitDF rev =>
      change t.revision = .v436 at rev
      rw [hrev] at rev; cases rev
    | projDF =>
      intro _ ρ _
      rw [stripExpr_proj_local, stripExpr_proj_local]
      exact ⟨fun {_} => ⟨fun h => .bot (LE_InterpWith.proj_le h), fun h => .bot (LE_InterpWith.proj_le h)⟩,
        fun hm => InterpTypedWith.bot (LE_InterpWith.proj_le hm)⟩
    | @projBeta Γ tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor
        i ls args fieldTy val ΔC BC aTys aDoms aBodies
        grant hl hlc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext _ hproj _
        ihArgs _ _ =>
      intro hΓ ρ W
      rw [stripExpr_proj_local]
      have hl_t := ((belowTheory_visible_lookup_iff hrev rank r).1 hl).2
      obtain ⟨hrank_lt, hlc_t⟩ := (belowTheory_visible_lookup_iff hrev rank r).1 hlc
      have hls_wf : ∀ l ∈ ls, l.WF U :=
        levelWF_appN_head ((hproj.forget (fun _ => hcl_r)).levelScope hΓ).1
      obtain ⟨hctor_lwf, hfield_prop⟩ := hprop grant hl_t hlc_t hΔC hi hls_wf hls
      have hctor_cl : (Expr.forallTel ΔC BC).ClosedN 0 := hclosed.type_closed hlc_t
      have haTys_eq := aTys_eq_esubst ha0 (fun k => hasteps (k.cast hΔC)) (fun k => hanext (k.cast hΔC))
      have haDoms_eq : ∀ (k : Nat) (hk : k < nP + nF),
          aDoms.getD k (.sort .zero) = esubst (argSub args k) ((ΔC[k]'(hΔC ▸ hk)).instL ls) := by
        intro k hk
        have h1 := hasteps ⟨k, hk⟩
        have h2 := haTys_eq k (Nat.le_of_lt (hΔC ▸ hk))
        rw [List.drop_eq_getElem_cons (hΔC ▸ hk), Expr.forallTel_cons, Expr.instL, esubst] at h2
        injection (Option.some.inj (h1.symm.trans h2))
      have hclosed_dom : ∀ (k : Nat) (hk : k < nP + nF),
          ((ΔC[k]'(hΔC ▸ hk)).instL ls).ClosedN k := fun k hk => by
        have h := (closedN_forallTel_drop hctor_cl).1 k (hΔC ▸ hk)
        rw [Nat.zero_add] at h; exact h.instL ls
      have hback : ∀ (k : Nat) (hk : k ≤ nP + i) (xs : Fin k → TShape),
          (∀ j : Fin k, LE_InterpWith Const ρ (xs j) (stripExpr Γ (args.getD j.val (.sort .zero)))) →
          ∃ xs' : Fin k → TShape,
            (∀ j : Fin k, xs j ≤ xs' j) ∧
            FitsWith Const (telPrefix (ΔC.map (·.instL ls)) k) (pushVec Valuation.nil xs') := by
        intro k
        induction k with
        | zero => intro _ _ _; exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, .nil⟩
        | succ k ih =>
          intro hk xs hxs
          have hk_lt : k < nP + nF := by omega
          have hlast := hxs ⟨k, Nat.lt_succ_self k⟩
          obtain ⟨xk', dk, hxk_le, _, hdk, htxk'⟩ := (ihArgs ⟨k, hk_lt⟩ hΓ W).2 hlast
          rw [haDoms_eq k hk_lt, stripExpr_esubst_argSub Γ args (hclosed_dom k hk_lt)] at hdk
          obtain ⟨ρy, hdk_y, hσy⟩ := LE_InterpWith.subst_inv hCMono hCJ hdk
          have hσy_j : ∀ j : Fin k,
              LE_InterpWith Const ρ (ρy (k - 1 - j.val)) (stripExpr Γ (args.getD j.val (.sort .zero))) := by
            intro j
            have h := hσy (k - 1 - j.val)
            rw [argSub_lt _ (by omega)] at h
            have hidx : k - 1 - (k - 1 - j.val) = j.val := by omega
            rw [hidx] at h
            have hget : (args.map (stripExpr Γ)).getD j.val (.sort .zero) =
                stripExpr Γ (args.getD j.val (.sort .zero)) := by
              simp only [List.getD, List.getElem?_map]; cases args[j.val]? <;> rfl
            rwa [hget] at h
          let ys : Fin k → TShape := fun j =>
            TShape.join (xs j.castSucc) (ρy (k - 1 - j.val)) (hCJ (hxs j.castSucc) (hσy_j j)).1
          have hys_ok : ∀ j : Fin k, LE_InterpWith Const ρ (ys j) (stripExpr Γ (args.getD j.val (.sort .zero))) :=
            fun j => (hCJ (hxs j.castSucc) (hσy_j j)).2
          obtain ⟨xs'_prev, hys_le, hW_prev⟩ := ih (Nat.le_of_lt hk) ys hys_ok
          let xs' : Fin (k + 1) → TShape := fun j =>
            if h : j.val < k then xs'_prev ⟨j.val, h⟩ else xk'
          have hxs_le' : ∀ j : Fin (k + 1), xs j ≤ xs' j := by
            intro j
            by_cases hj : j.val < k
            · simp only [xs', hj, dite_true]
              exact TShape.le_trans (TShape.join_le_l _) (hys_le ⟨j.val, hj⟩)
            · simp only [xs', hj, dite_false]
              have hjlt : j.val < k + 1 := j.isLt
              have hjk : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show j.val = k by omega)
              rw [hjk]; exact hxk_le
          have hdk_prev : LE_InterpWith Const (pushVec Valuation.nil xs'_prev) dk
              (stripExpr (telPrefix (ΔC.map (·.instL ls)) k) ((ΔC[k]'(hΔC ▸ hk_lt)).instL ls)) := by
            rw [stripExpr_telPrefix]
            have h1 : LE_InterpWith Const (pushVec Valuation.nil (fun j : Fin k => ρy (k - 1 - j.val))) dk
                (zetaErase ((ΔC[k]'(hΔC ▸ hk_lt)).instL ls)) := by
              refine (le_interpWith_closedN_iff (closedN_zetaErase (hclosed_dom k hk_lt)) ?_).1 hdk_y
              intro idx hidx
              rw [pushVec_lt _ _ hidx]
              have hrev' : k - 1 - (k - 1 - idx) = idx := by omega
              rw [hrev']
            refine h1.mono_l fun idx => ?_
            by_cases hidx : idx < k
            · rw [pushVec_lt _ _ hidx, pushVec_lt _ _ hidx]
              exact TShape.le_trans (TShape.join_le_r _) (hys_le ⟨k - 1 - idx, by omega⟩)
            · have hbot : ∀ {n : Nat} (v : Fin n → TShape) {i : Nat}, n ≤ i →
                  pushVec Valuation.nil v i = TShape.bot := by
                intro n; induction n with
                | zero => intro _ _ _; rfl
                | succ n ihn => intro v i hi; cases i with | zero => omega | succ j => exact ihn _ (Nat.le_of_succ_le_succ hi)
              rw [hbot _ (Nat.le_of_not_lt hidx), hbot _ (Nat.le_of_not_lt hidx)]
              exact TShape.le_refl _
          have hW_ext : FitsWith Const (telPrefix (ΔC.map (·.instL ls)) (k + 1)) (pushVec Valuation.nil xs') := by
            have hk_map : k < (ΔC.map (·.instL ls)).length := by simp [hΔC, hk_lt]
            rw [telPrefix_succ hk_map]
            have heq_prev : (fun j : Fin k => xs' j.castSucc) = xs'_prev := by
              funext j; simp [xs', j.isLt]
            have heq_last : xs' ⟨k, Nat.lt_succ_self k⟩ = xk' := by simp [xs']
            simpa [pushVec, heq_prev, heq_last, List.getElem_map] using hW_prev.cdecl hdk_prev htxk'
          exact ⟨xs', hxs_le', hW_ext⟩
      have toBot_val : ∀ {m : TShape}, LE_InterpWith Const ρ m (stripExpr Γ val) → m ≤ TShape.bot := by
        intro m hm
        have hval_getD : args.getD (nP + i) (.sort .zero) = val := by simp [List.getD, hval]
        have hm' : LE_InterpWith Const ρ m (stripExpr Γ (args.getD (nP + i) (.sort .zero))) := by rwa [hval_getD]
        obtain ⟨m', a, hmm', _, ha, htm'⟩ := (ihArgs ⟨nP + i, by omega⟩ hΓ W).2 hm'
        rw [haDoms_eq (nP + i) (by omega), stripExpr_esubst_argSub Γ args (hclosed_dom (nP + i) (by omega))] at ha
        obtain ⟨ρy, ha_y, hσy⟩ := LE_InterpWith.subst_inv hCMono hCJ ha
        let xs : Fin (nP + i) → TShape := fun j => ρy (nP + i - 1 - j.val)
        have hxs : ∀ j : Fin (nP + i), LE_InterpWith Const ρ (xs j) (stripExpr Γ (args.getD j.val (.sort .zero))) := by
          intro j
          have h := hσy (nP + i - 1 - j.val)
          rw [argSub_lt _ (by omega)] at h
          have hidx : nP + i - 1 - (nP + i - 1 - j.val) = j.val := by omega
          rw [hidx] at h
          have hget : (args.map (stripExpr Γ)).getD j.val (.sort .zero) =
              stripExpr Γ (args.getD j.val (.sort .zero)) := by
            simp only [List.getD, List.getElem?_map]; cases args[j.val]? <;> rfl
          rwa [hget] at h
        obtain ⟨xs', hxs_le, hW_tel⟩ := hback (nP + i) (Nat.le_refl _) xs hxs
        have ha_tel : LE_InterpWith Const (pushVec Valuation.nil xs') a
            (stripExpr (telPrefix (ΔC.map (·.instL ls)) (nP + i)) ((ΔC[nP + i]'(by omega)).instL ls)) := by
          rw [stripExpr_telPrefix]
          have h1 : LE_InterpWith Const (pushVec Valuation.nil xs) a
              (zetaErase ((ΔC[nP + i]'(by omega)).instL ls)) := by
            refine (le_interpWith_closedN_iff (closedN_zetaErase (hclosed_dom (nP + i) (by omega))) ?_).1 ha_y
            intro idx hidx; rw [pushVec_lt _ _ hidx]
            have hrev' : nP + i - 1 - (nP + i - 1 - idx) = idx := by omega
            simp only [xs, hrev']
          refine h1.mono_l fun idx => ?_
          by_cases hidx : idx < nP + i
          · rw [pushVec_lt _ _ hidx, pushVec_lt _ _ hidx]; exact hxs_le _
          · have hbot : ∀ {n : Nat} (v : Fin n → TShape) {j : Nat}, n ≤ j →
                pushVec Valuation.nil v j = TShape.bot := by
              intro n; induction n with
              | zero => intro _ _ _; rfl
              | succ n ihn => intro v j hj; cases j with | zero => omega | succ j' => exact ihn _ (Nat.le_of_succ_le_succ hj)
            rw [hbot _ (Nat.le_of_not_lt hidx), hbot _ (Nat.le_of_not_lt hidx)]
            exact TShape.le_refl _
        have htel_lwf : ∀ d ∈ telPrefix (ΔC.map (·.instL ls)) (nP + i), LocalDecl.LevelWF U d := by
          intro d hd
          simp only [telPrefix, List.mem_reverse, List.mem_map] at hd
          obtain ⟨A', hA', rfl⟩ := hd
          obtain ⟨D, hD, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hA')
          exact levelWF_instL ((levelWF_forallTel_all hctor_lwf).1 D hD) hls_wf hls
        obtain ⟨a', s, haa', _, hs0, hta'⟩ :=
          (ih_rank (rank ctorNm) hrank_lt hfield_prop htel_lwf hW_tel).2 ha_tel
        rw [stripExpr_sort] at hs0
        have ha'_prop : a'.HasType (TShape.sort false) := by
          have hle := LE_InterpWith.sort_le hs0; rw [vlevelNonZero_zero] at hle
          exact TShape.HasType.mono_r hle TShape.HasType.sort_type hta'
        have hm'_a' : m'.HasType a' := TShape.HasType.mono_r haa' ha'_prop.toType htm'
        exact TShape.le_trans hmm' (ha'_prop.proofIrrel hm'_a')
      exact ⟨fun {_} => ⟨fun h => .bot (LE_InterpWith.proj_le h), fun h => .bot (toBot_val h)⟩,
        fun hm => InterpTypedWith.bot (LE_InterpWith.proj_le hm)⟩
    | @structEta Γ tn indU T nP nN allNms isRefl uInd ctorNm ctorU nF uCtor ls params e
        ΔC BC grant hl hlc _ _ _ _ _ ihObj _ =>
      intro hΓ ρ W
      have hl_t := ((belowTheory_visible_lookup_iff hrev rank r).1 hl).2
      have hlc_t := ((belowTheory_visible_lookup_iff hrev rank r).1 hlc).2
      obtain ⟨htn_bot, hct_bot⟩ := hSingleCtorBot grant hl_t hlc_t
      obtain ⟨_, he_ty⟩ := ihObj hΓ W
      have toBot_e : ∀ {m : TShape}, LE_InterpWith Const ρ m (stripExpr Γ e) → m ≤ TShape.bot := by
        intro m hm
        obtain ⟨m', a, hmm', _, ha, htm'⟩ := he_ty hm
        rw [stripExpr_appN_local, stripExpr_const] at ha
        exact TShape.le_trans hmm' (htm'.bot_r (appN_const_bot (fun _ hc => htn_bot hc) ha))
      have toBot_rhs : ∀ {m : TShape},
          LE_InterpWith Const ρ m (stripExpr Γ ((Expr.const ctorNm ls).appN
            (params ++ (List.range nF).map (fun j => Expr.proj tn j e)))) → m ≤ TShape.bot := by
        intro m hm
        rw [stripExpr_appN_local, stripExpr_const] at hm
        exact appN_const_bot (fun _ hc => hct_bot hc) hm
      exact ⟨fun {_} => ⟨fun h => .bot (toBot_e h), fun h => .bot (toBot_rhs h)⟩,
        fun hm => InterpTypedWith.bot (toBot_e hm)⟩
    | @unique Γ A x y _ hx _ _ ihx ihy ihg =>
      intro hΓ ρ W
      have hA_wf : A.LevelWF U := ((hx.forget (fun _ => hcl_r)).levelScope hΓ).2.2
      have hΓ2 : ∀ d ∈ GenericPair.context Γ A, LocalDecl.LevelWF U d :=
        List.forall_mem_cons.mpr ⟨levelWF_liftN hA_wf, List.forall_mem_cons.mpr ⟨hA_wf, hΓ⟩⟩
      obtain ⟨_, hx_ty⟩ := ihx hΓ W
      obtain ⟨_, hy_ty⟩ := ihy hΓ W
      have toBot : ∀ {M : Expr},
          (∀ {m}, LE_InterpWith Const ρ m M → InterpTypedWith Const ρ m M (stripExpr Γ A)) →
          ∀ {m}, LE_InterpWith Const ρ m M → m ≤ TShape.bot := by
        intro M hM m hm
        obtain ⟨m', a, hmm', _, haA, htm'⟩ := hM hm
        have W1 : FitsWith Const (.cdecl A :: Γ) (ρ.push m') := W.cdecl haA htm'
        have haA1 : LE_InterpWith Const (ρ.push m') a (stripExpr (.cdecl A :: Γ) A.lift) := by
          rw [stripExpr_lift_cdecl]; exact haA.weak
        have W2 : FitsWith Const (GenericPair.context Γ A) ((ρ.push m').push TShape.bot) :=
          W1.cdecl haA1 (TShape.HasType.bot_iff.2 htm'.isType)
        have hb1 : LE_InterpWith Const ((ρ.push m').push TShape.bot) m'
            (stripExpr (GenericPair.context Γ A) (.bvar 1)) := by
          dsimp only [GenericPair.context]
          rw [stripExpr_bvar_succ_cdecl, stripExpr_bvar_zero_cdecl]
          exact .bvar (TShape.le_refl m')
        have hb0 := (ihg hΓ2 W2).1.1 hb1
        dsimp only [GenericPair.context] at hb0
        rw [stripExpr_bvar_zero_cdecl] at hb0
        exact TShape.le_trans hmm' (LE_InterpWith.bvar_iff.1 hb0)
      exact ⟨fun {_} => ⟨fun h => .bot (toBot hx_ty h), fun h => .bot (toBot hy_ty h)⟩,
        fun h => InterpTypedWith.bot (toBot hx_ty h)⟩

/-- Top-level `LE_InterpWith Const` soundness for any ranked `.v438` theory `t`. -/
public theorem LE_InterpWith.sound_of_ranked
    {Const : TShape → Name → List VLevel → Prop} {t : Theory}
    (hrev : t.revision = .v438)
    (hclosed : EnvClosed t.visible t.equations)
    (hno_delta : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none)
    (hCMono : ∀ ⦃m₁ m₂ c ls⦄, m₁ ≤ m₂ → Const m₂ c ls → Const m₁ c ls)
    (hCJoin : ∀ ⦃m₁ m₂ c ls⦄, Const m₁ c ls → Const m₂ c ls →
      ∃ hc : m₁.Compat m₂, TShape.join m₁ m₂ hc ≤ TShape.bot ∨ Const (TShape.join m₁ m₂ hc) c ls)
    (rank : Name → Nat) (bound : Nat)
    (hb : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → rank c < bound)
    (hConst : ∀ {U : Nat} {Γ : List LocalDecl} {c : Name} {ci : ConstInfo}
      {ls₁ ls₂ : List VLevel} {ρ : Valuation},
      t.visible.lookup c = some ci →
      constAllowed .safe ci →
      ci.type.LevelWF ci.uvars →
      (∀ l ∈ ls₁, l.WF U) →
      (∀ l ∈ ls₂, l.WF U) →
      ls₁.length = ci.uvars →
      List.Forall₂ (· ≈ ·) ls₁ ls₂ →
      (∀ {m : TShape}, LE_InterpWith Const ρ m (.const c ls₁) ↔
        LE_InterpWith Const ρ m (.const c ls₂)) ∧
      (∀ {m : TShape}, LE_InterpWith Const ρ m (.const c ls₁) →
        InterpTypedWith Const ρ m (.const c ls₁) (stripExpr Γ (ci.type.instL ls₁))))
    (hExtra : ∀ {U : Nat} {Γ : List LocalDecl} {df : Equation} {ls : List VLevel} {ρ : Valuation},
      t.equations df →
      eqAllowed .safe df →
      df.lhs.LevelWF df.uvars →
      df.rhs.LevelWF df.uvars →
      df.type.LevelWF df.uvars →
      (∀ l ∈ ls, l.WF U) →
      ls.length = df.uvars →
      (∀ {m : TShape}, LE_InterpWith Const ρ m (stripExpr Γ (df.lhs.instL ls)) ↔
        LE_InterpWith Const ρ m (stripExpr Γ (df.rhs.instL ls))) ∧
      (∀ {m : TShape}, LE_InterpWith Const ρ m (stripExpr Γ (df.lhs.instL ls)) →
        InterpTypedWith Const ρ m (stripExpr Γ (df.lhs.instL ls))
          (stripExpr Γ (df.type.instL ls))))
    (hSingleCtorBot : ∀ ⦃tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor ΔC BC⦄,
      t.allow Features.eta tn = true →
      t.visible.lookup tn =
        some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      t.visible.lookup ctorNm =
        some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      (∀ ⦃m ls⦄, Const m tn ls → m ≤ TShape.bot) ∧
      (∀ ⦃m ls⦄, Const m ctorNm ls → m ≤ TShape.bot))
    (hprop : ∀ ⦃tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor U ls i⦄
      {ΔC : List Expr} {BC : Expr},
      t.allow Features.projections tn = true →
      t.visible.lookup tn =
        some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      t.visible.lookup ctorNm =
        some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      (hΔC : ΔC.length = nP + nF) →
      (hi : i < nF) →
      (∀ l ∈ ls, l.WF U) →
      ls.length = ctorU →
      (Expr.forallTel ΔC BC).LevelWF ctorU ∧
      Derives (belowTheory t rank (rank ctorNm)) U .safe
        (telPrefix (ΔC.map (·.instL ls)) (nP + i))
        ((ΔC[nP + i]'(by omega)).instL ls)
        ((ΔC[nP + i]'(by omega)).instL ls)
        (.sort .zero))
    {U : Nat} {Γ : List LocalDecl} {M N A : Expr}
    (h : Derives t U .safe Γ M N A)
    (hΓ : ∀ d ∈ Γ, LocalDecl.LevelWF U d)
    {ρ : Valuation} (W : FitsWith Const Γ ρ) :
    (∀ {m : TShape}, LE_InterpWith Const ρ m (stripExpr Γ M) ↔
      LE_InterpWith Const ρ m (stripExpr Γ N)) ∧
    (∀ {m : TShape}, LE_InterpWith Const ρ m (stripExpr Γ M) →
      InterpTypedWith Const ρ m (stripExpr Γ M) (stripExpr Γ A)) :=
  LE_InterpWith.sound_ranked hrev hclosed hno_delta hCMono hCJoin hConst hExtra
    hSingleCtorBot hprop bound (h.weakenTheory (grows_below_bound_of_ranked hrev hb)) hΓ W

/-- Generic `InertCtx` fitting at `Valuation.nil` from `LE_InterpWith Const` soundness. -/
public theorem LE_InterpWith.ctx_fits_of_sound
    {Const : TShape → Name → List VLevel → Prop} {t : Theory}
    (hclosed : EnvClosed t.visible t.equations)
    (hsound : ∀ {U : Nat} {Γ : List LocalDecl} {M N A : Expr} {ρ : Valuation},
      Derives t U .safe Γ M N A → (∀ d ∈ Γ, LocalDecl.LevelWF U d) → FitsWith Const Γ ρ →
      ∀ {m : TShape}, LE_InterpWith Const ρ m (stripExpr Γ M) →
        InterpTypedWith Const ρ m (stripExpr Γ M) (stripExpr Γ A))
    {U : Nat} {Γ : List LocalDecl} (hctx : InertCtx t U Γ) :
    FitsWith Const Γ Valuation.nil := by
  induction hctx with
  | nil => exact .nil
  | cdecl hctx' hA ih =>
    obtain ⟨a', _, ha'A, ha'_ty⟩ := InterpTypedWith.hsort
      (fun {a} ha => by
        simpa [stripExpr_sort] using
          hsound hA (InertCtx.levelScope_of_closed hclosed hctx') ih ha)
      (.bot (TShape.le_refl _))
    have hpush : Valuation.nil.push TShape.bot = Valuation.nil := by
      funext i; cases i <;> rfl
    rw [← hpush]
    exact ih.cdecl ha'A (TShape.HasType.bot_iff.2 ha'_ty)
  | ldecl hctx' _ hv ih =>
    exact ih.ldecl (hsound hv (InertCtx.levelScope_of_closed hclosed hctx') ih)

end Mettapedia.Languages.Lean.Spec.ShapeSoundCore
