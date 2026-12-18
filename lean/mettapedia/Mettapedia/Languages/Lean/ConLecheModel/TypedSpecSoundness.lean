module

public import Mettapedia.Languages.Lean.Spec.TypedDefEq
public import Mettapedia.Languages.Lean.ConLecheModel.CoreSoundness
public import Mettapedia.Languages.Lean.ConLecheModel.ZFSetInstance
public import Mettapedia.Languages.Lean.ConLecheModel.SafeVEnv

/-!
# Set-model soundness of the typed specification: `Spec → Lean4Lean → ConLeche.SetModel → ZFSet`

Composes three layers:

1. `Spec.TypedDefEq.toLean4Lean`: every core derivation of the typed specification (the
   extensions off) erases to `Lean4Lean.VEnv.IsDefEq` in every lean4lean environment that
   simulates the specification's environment (`EnvSim`).
2. `ConLecheModel.CoreSoundness`: `IsDefEq.sound_of_ordered`, `no_false_of_model`,
   `sort_inv_empty` and `sort_forallE_inv_empty` interpret lean4lean's judgment in any model of
   `ConLeche.SetTheory`.
3. `ConLecheModel.ZFSetInstance`: under `OmegaInaccessibles.{u}` (ω strongly inaccessible
   cardinals, a stated hypothesis), a model on `ZFSet.{u}` from von Neumann stages.

So the core judgment of the specification is sound in the set model over every environment that
simulates a modeled ordered lean4lean environment (in particular a `SafeVEnv`): no closed proof of
`∀ p : Prop, p`, semantic sort injectivity, and `Sort`/`∀` non-confusion, with concrete controls in
the empty environment; and no safe lean4lean environment proves `∀ p : Prop, p` in `ZFSet` with ω
inaccessible cardinals (`consistency_of_omegaInaccessibles`). That every environment admitted by the specification is erased to a
`SafeVEnv` is a separate statement about admission.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open ConLeche
open ConLeche.SetTheory
open ConLeche.SetModel
open VModel
open Lean4Lean
open Mettapedia.Languages.Lean.Spec
open _root_.Lean (DefinitionSafety)

universe u

section AbstractSetModel

variable {V : Type u} [SetTheory V]

/-- **Set-model soundness of the core judgment:** every core derivation over an environment
simulating a modeled ordered `VEnv` denotes equal elements of the denoted type, for every
valuation satisfying the erased context. -/
theorem typedSpec_sound_in_setModel
    {M : VModel V} {venv : VEnv}
    (ho : venv.Ordered) (hm : M.Models venv)
    {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
    {safety : DefinitionSafety}
    (hsim : EnvSim E eqs safety venv)
    {Γ : List LocalDecl} {vΓ : List VExpr}
    (hctx : ctxToV Γ = some vΓ)
    (hΓ : OnCtx vΓ (venv.IsType U))
    {e₁ e₂ A : Expr}
    (H : TypedDefEq false pg E eqs U safety Γ e₁ e₂ A) :
    ∃ ve₁ ve₂ vA : VExpr,
      toV e₁ = some ve₁ ∧ toV e₂ = some ve₂ ∧ toV A = some vA ∧
      ∀ {ns : List Nat} {ρ : List V}, M.CtxSat ns vΓ ρ →
        M.eval ns ρ ve₁ = M.eval ns ρ ve₂ ∧ M.eval ns ρ ve₁ ∈ˢ M.eval ns ρ vA := by
  obtain ⟨ve₁, ve₂, vA, h1, h2, hA, hd⟩ := TypedDefEq.toLean4Lean hsim H hctx
  exact ⟨ve₁, ve₂, vA, h1, h2, hA, fun hsat => IsDefEq.sound_of_ordered ho hm hΓ hd hsat⟩

/-- **Consistency in any modeled ordered `VEnv`:** no core derivation inhabits
`falseExpr = ∀ p : Prop, p` in the empty context. -/
theorem typedSpec_no_false_of_model
    {M : VModel V} {venv : VEnv}
    (ho : venv.Ordered) (hm : M.Models venv)
    {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
    {safety : DefinitionSafety}
    (hsim : EnvSim E eqs safety venv) :
    ¬ ∃ e, TypedHasType false pg E eqs U safety [] e falseExpr := by
  rintro ⟨e, he⟩
  obtain ⟨ve, ve', vF, h1, h2, hF, hd⟩ := TypedDefEq.toLean4Lean hsim he (vΓ := []) rfl
  rw [h1] at h2; cases h2
  rw [toV_falseExpr] at hF; cases hF
  exact no_false_of_model ho hm U ⟨ve, hd⟩

/-- **Consistency for every environment simulating a `SafeVEnv`.** -/
theorem typedSpec_consistent_of_safeVEnv
    {venv : VEnv} (hs : VModel.SafeVEnv V venv)
    {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
    {safety : DefinitionSafety}
    (hsim : EnvSim E eqs safety venv) :
    ¬ ∃ e, TypedHasType false pg E eqs U safety [] e falseExpr := by
  obtain ⟨ho, M, hm, _, _⟩ := hs.ordered_and_model
  exact typedSpec_no_false_of_model ho hm hsim

/-- **Semantic sort injectivity (empty context):** `Sort l₁ ≡ Sort l₂` in the core over a
modeled ordered `VEnv` forces `l₁ ≈ l₂`. -/
theorem typedSpec_sort_inv_empty
    {M : VModel V} {venv : VEnv}
    (ho : venv.Ordered) (hm : M.Models venv)
    {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
    {safety : DefinitionSafety}
    (hsim : EnvSim E eqs safety venv)
    {l₁ l₂ : VLevel} {A : Expr}
    (H : TypedDefEq false pg E eqs U safety [] (.sort l₁) (.sort l₂) A) :
    l₁ ≈ l₂ := by
  obtain ⟨v1, v2, vA, h1, h2, _, hd⟩ := TypedDefEq.toLean4Lean hsim H (vΓ := []) rfl
  simp only [toV, Option.some.injEq] at h1 h2
  subst h1; subst h2
  exact sort_inv_empty ho hm ⟨vA, hd⟩

/-- **Semantic `Sort`/`∀` non-confusion (empty context):** `Sort l` is never definitionally
equal to a `∀` in the core over a modeled ordered `VEnv`. -/
theorem typedSpec_sort_forallE_inv_empty
    {M : VModel V} {venv : VEnv}
    (ho : venv.Ordered) (hm : M.Models venv)
    {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
    {safety : DefinitionSafety}
    (hsim : EnvSim E eqs safety venv)
    {l : VLevel} {dom cod T : Expr} :
    ¬ TypedDefEq false pg E eqs U safety [] (.sort l) (.forallE dom cod) T := by
  intro H
  obtain ⟨v1, v2, vT, h1, h2, _, hd⟩ := TypedDefEq.toLean4Lean hsim H (vΓ := []) rfl
  simp only [toV, Option.some.injEq] at h1
  subst h1
  obtain ⟨vdom, vcod, -, -, rfl⟩ := toV_bind2 h2
  exact sort_forallE_inv_empty ho hm ⟨vT, hd⟩

end AbstractSetModel

section ZFSetConcrete

/-- **Relative consistency in `ZFSet.{u}` under ω inaccessible cardinals:** no core derivation
inhabits `falseExpr` over an environment simulating a `SafeVEnv ZFSet.{u}`. -/
theorem typedSpec_consistent_of_omegaInaccessibles
    (hω : OmegaInaccessibles.{u})
    {venv : VEnv}
    (hsafe : ∀ [SetTheory ZFSet.{u}], VModel.SafeVEnv ZFSet.{u} venv)
    {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
    {safety : DefinitionSafety}
    (hsim : EnvSim E eqs safety venv) :
    ¬ ∃ e, TypedHasType false pg E eqs U safety [] e falseExpr := by
  obtain ⟨κ, hmono, hinacc⟩ := hω
  let _inst : SetTheory ZFSet.{u} := zfSetTheoryOfInaccessibles κ hmono hinacc
  exact typedSpec_consistent_of_safeVEnv (V := ZFSet.{u}) hsafe hsim

/-- **Negative control:** in the empty environment `falseExpr` is uninhabited (relative to
`OmegaInaccessibles.{u}`). -/
theorem typedSpec_empty_consistent_of_omegaInaccessibles
    (hω : OmegaInaccessibles.{u}) (pg : ProjGuardPolicy) (U : Nat) (safety : DefinitionSafety) :
    ¬ ∃ e, TypedHasType false pg Env.empty (fun _ => False) U safety [] e falseExpr :=
  typedSpec_consistent_of_omegaInaccessibles hω (fun {_} => .empty) (EnvSim.empty safety)

/-- **Negative control:** in the empty environment `Sort 0` and `Sort 1` are not definitionally
equal (relative to `OmegaInaccessibles.{u}`). -/
theorem typedSpec_empty_sort_zero_ne_one
    (hω : OmegaInaccessibles.{u}) (pg : ProjGuardPolicy) (U : Nat) (safety : DefinitionSafety)
    (A : Expr) :
    ¬ TypedDefEq false pg Env.empty (fun _ => False) U safety []
        (.sort .zero) (.sort (.succ .zero)) A := by
  intro H
  obtain ⟨κ, hmono, hinacc⟩ := hω
  let _inst : SetTheory ZFSet.{u} := zfSetTheoryOfInaccessibles κ hmono hinacc
  have ho : VEnv.empty.Ordered := (SafeVEnv.empty (V := ZFSet.{u})).ordered_and_model.1
  have heq := typedSpec_sort_inv_empty (M := VModel.empty (V := ZFSet.{u}))
    ho Models.empty (EnvSim.empty safety) H
  rw [VLevel.equiv_def] at heq
  have h01 := heq []
  simp [VLevel.eval] at h01

/-- **Negative control:** in the empty environment `Sort 0` is not definitionally equal to
`falseExpr` (relative to `OmegaInaccessibles.{u}`). -/
theorem typedSpec_empty_sort_zero_ne_falseExpr
    (hω : OmegaInaccessibles.{u}) (pg : ProjGuardPolicy) (U : Nat) (safety : DefinitionSafety)
    (A : Expr) :
    ¬ TypedDefEq false pg Env.empty (fun _ => False) U safety [] (.sort .zero) falseExpr A := by
  obtain ⟨κ, hmono, hinacc⟩ := hω
  let _inst : SetTheory ZFSet.{u} := zfSetTheoryOfInaccessibles κ hmono hinacc
  have ho : VEnv.empty.Ordered := (SafeVEnv.empty (V := ZFSet.{u})).ordered_and_model.1
  exact typedSpec_sort_forallE_inv_empty (M := VModel.empty (V := ZFSet.{u}))
    ho Models.empty (EnvSim.empty safety)

/-- **Positive control:** the identity on proofs `fun (p : Prop) (x : p) => x` is typed in the
core over the empty environment and denotes an element of its `∀`-type in `VModel.empty` over
`ZFSet.{u}`. -/
theorem typedSpec_positive_control_prop_id_in_zf
    (pg : ProjGuardPolicy) :
    ∃ (e ty : Expr),
      TypedHasType false pg Env.empty (fun _ => False) 0 .safe [] e ty ∧
      ∀ (κ : ℕ → Cardinal.{u}) (hmono : StrictMono κ) (hinacc : ∀ n, (κ n).IsInaccessible),
        let _inst : SetTheory ZFSet.{u} := zfSetTheoryOfInaccessibles κ hmono hinacc
        ∃ ve vty : VExpr,
          toV e = some ve ∧
          toV ty = some vty ∧
          (VModel.empty (V := ZFSet.{u})).eval [] [] ve ∈ˢ
            (VModel.empty (V := ZFSet.{u})).eval [] [] vty := by
  refine ⟨_, _, positive_control_prop_id pg, fun κ hmono hinacc => ?_⟩
  let _inst : SetTheory ZFSet.{u} := zfSetTheoryOfInaccessibles κ hmono hinacc
  have ho : VEnv.empty.Ordered := (SafeVEnv.empty (V := ZFSet.{u})).ordered_and_model.1
  obtain ⟨ve, _, vty, he, _, hty, hsound⟩ :=
    typedSpec_sound_in_setModel (M := VModel.empty (V := ZFSet.{u}))
      ho Models.empty (EnvSim.empty .safe)
      (vΓ := []) rfl (show OnCtx [] _ from trivial) (positive_control_prop_id pg)
  exact ⟨ve, vty, he, hty, (hsound .nil).2⟩

end ZFSetConcrete

/-- **Consistency of safe `Lean4Lean` environments relative to `OmegaInaccessibles.{u}`.**
Matches the exact hypothesis of `lean4lean-model`, restricting `env` to `SafeVEnv`
(since `raw_VEnv_WF_inconsistent_via_axiom` and `raw_VEnv_WF_inconsistent_via_mutualDef`
show unrestricted `VEnv.WF` admits inconsistent axioms and cyclic mutual definitions). -/
theorem consistency_of_omegaInaccessibles
    (hω : OmegaInaccessibles.{u})
    {env : Lean4Lean.VEnv}
    (hsafe : ∀ [SetTheory ZFSet.{u}], VModel.SafeVEnv ZFSet.{u} env)
    (U : Nat) :
    ¬ ∃ e, env.HasType U [] e vFalse := by
  obtain ⟨κ, hmono, hinacc⟩ := hω
  let _inst : SetTheory ZFSet.{u} := zfSetTheoryOfInaccessibles κ hmono hinacc
  exact VModel.SafeVEnv.consistent (V := ZFSet.{u}) hsafe U

end Mettapedia.Languages.Lean.ConLecheModel
