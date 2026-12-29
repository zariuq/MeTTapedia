module

public import Mettapedia.Languages.Lean.Spec.QuotShapeAlgebra
public import Mettapedia.Languages.Lean.Spec.ShapeSoundCore

/-!
# Active `.v438` quotient finite-shape soundness and conversion inversion

Pure-`Spec` soundness and conversion inversion for every `.v438` theory `t` satisfying
`QuotStructTheory natOn t` (`natOn = false` for `QuotPropStructTheory`, `natOn = true`
for `LargeNatQuotPropStructTheory`): active `quotEqn` under
`Revision.quotSort .v438 u = .max (.succ .zero) u`, inactive `Eq.iota`, no `delta`
definitions, optional large `Nat` with its 2 recursor equations, and `Prop`-field
projecting structures.

Zero `LeanComputationSource` or `Lean4Lean.Experimental` imports.

Structure:
1. Quotient constant/equation formation (`quot_type_formed`, `quotMk_type_formed`,
   `quotLift_type_formed`, `quotInd_type_formed`, `quotEqn_type_formed`, `quotBeta_derives`),
   `products`, `constant_formed`, `validity`, and `subst_self` (via `ShapeSoundCore`).
2. Finite-shape soundness `quotStruct_QuotLE_sound` & `quotStruct_ctx_fits` (via
   `ShapeSoundCore.LE_InterpWith.sound_of_ranked`), and `ShapeModel`/`HasNatModel` instances.
3. Closed adequacy of `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, and `quotEqn` in
   `GenLR t true`.
4. Rank-stratified adequacy `QuotStructTheory.adequacy` and public pure-`Spec`
   conversion inversion and disjointness exports, including concrete corollaries for
   `smallEqQuotTheory`, `smallEqQuotSoundTheory`, and `largeNatSmallEqQuotTheory`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.QuotInversion

open Mettapedia.Languages.Lean.Spec.NatWeakHead
open Mettapedia.Languages.Lean.Spec.NatShapeLattice
open LE_InterpWith (InterpTypedWith FitsWith)
open Mettapedia.Languages.Lean.Spec.ShapeSoundCore
open Mettapedia.Languages.Lean.Spec.ShapeLogRelCore
open Mettapedia.Languages.Lean.Spec.InertShapeInversion
open Mettapedia.Languages.Lean.Spec.PropStructInversion
open Mettapedia.Languages.Lean.Spec.NatIffInversion
open Mettapedia.Languages.Lean.Spec.QuotShapeAlgebra
open Revision (Theory Derives Grows)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)

/-! ## 1. Quotient formation, `quotBeta_derives`, `validity`, and `subst_self` -/

private theorem der_right {t : Theory} {U : Nat} {Γ : List LocalDecl} {x y T : Expr}
    (h : Derives t U .safe Γ x y T) : Derives t U .safe Γ y y T :=
  h.symm.trans h

private theorem inst_liftN_succ_self (e x : Expr) (n : Nat) :
    (e.liftN (n + 1) 0).inst x n = e.liftN n 0 :=
  Expr.inst_liftN_gap e x n 0 n (Nat.zero_le _) (by omega)

/-- Instantiated invariance-proof hypothesis type of `Quot.lift.{u, v} α r β f`:
`∀ (a b : α), r a b → Eq.{v} β (f a) (f b)`. -/
def quotLiftInvTy (v : VLevel) (α r β f : Expr) : Expr :=
  .forallE α
    (.forallE α.lift
      (.forallE (.app (.app (r.liftN 2) (.bvar 1)) (.bvar 0))
        (.app (.app (.app (.const eqName [v]) (β.liftN 3))
          (.app (f.liftN 3) (.bvar 2)))
          (.app (f.liftN 3) (.bvar 1)))))

private theorem beta2_gen {t : Theory} {U : Nat} {Γ : List LocalDecl}
    {A₁ A₂ body R a₁ a₂ : Expr}
    (hclosed : EnvClosed t.visible t.equations)
    (hA₂ : ∃ u, Derives t U .safe (.cdecl A₁ :: Γ) A₂ A₂ (.sort u))
    (hbody : Derives t U .safe (.cdecl A₂ :: .cdecl A₁ :: Γ) body body R)
    (ha₁ : Derives t U .safe Γ a₁ a₁ A₁)
    (ha₂ : Derives t U .safe Γ a₂ a₂ (A₂.inst a₁)) :
    Derives t U .safe Γ
      (.app (.app (.lam A₁ (.lam A₂ body)) a₁) a₂)
      ((body.inst a₁ 1).inst a₂)
      ((R.inst a₁ 1).inst a₂) := by
  obtain ⟨u₂, hA₂'⟩ := hA₂
  have hlam2 := Derives.lamDF hA₂' hbody
  have hb1 : Derives t U .safe Γ (.app (.lam A₁ (.lam A₂ body)) a₁)
      (.lam (A₂.inst a₁) (body.inst a₁ 1)) (.forallE (A₂.inst a₁) (R.inst a₁ 1)) := by
    simpa [Expr.inst] using Derives.beta hlam2 ha₁
  have hbody1 : Derives t U .safe (.cdecl (A₂.inst a₁) :: Γ) (body.inst a₁ 1) (body.inst a₁ 1) (R.inst a₁ 1) := by
    simpa [LocalDecl.inst, Expr.inst] using hbody.supply hclosed (d := .cdecl A₁) ha₁ (.succ .zero)
  exact (Derives.appDF hb1 ha₂).trans (Derives.beta hbody1 ha₂)

private theorem beta6_gen {t : Theory} {U : Nat} {Γ : List LocalDecl}
    {A₁ A₂ A₃ A₄ A₅ A₆ body R a₁ a₂ a₃ a₄ a₅ a₆ : Expr}
    (hclosed : EnvClosed t.visible t.equations)
    (hA₂ : ∃ u, Derives t U .safe (.cdecl A₁ :: Γ) A₂ A₂ (.sort u))
    (hA₃ : ∃ u, Derives t U .safe (.cdecl A₂ :: .cdecl A₁ :: Γ) A₃ A₃ (.sort u))
    (hA₄ : ∃ u, Derives t U .safe (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) A₄ A₄ (.sort u))
    (hA₅ : ∃ u, Derives t U .safe (.cdecl A₄ :: .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) A₅ A₅ (.sort u))
    (hA₆ : ∃ u, Derives t U .safe (.cdecl A₅ :: .cdecl A₄ :: .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) A₆ A₆ (.sort u))
    (hbody : Derives t U .safe (.cdecl A₆ :: .cdecl A₅ :: .cdecl A₄ :: .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) body body R)
    (ha₁ : Derives t U .safe Γ a₁ a₁ A₁)
    (ha₂ : Derives t U .safe Γ a₂ a₂ (A₂.inst a₁))
    (ha₃ : Derives t U .safe Γ a₃ a₃ ((A₃.inst a₁ 1).inst a₂))
    (ha₄ : Derives t U .safe Γ a₄ a₄ (((A₄.inst a₁ 2).inst a₂ 1).inst a₃))
    (ha₅ : Derives t U .safe Γ a₅ a₅ ((((A₅.inst a₁ 3).inst a₂ 2).inst a₃ 1).inst a₄))
    (ha₆ : Derives t U .safe Γ a₆ a₆ (((((A₆.inst a₁ 4).inst a₂ 3).inst a₃ 2).inst a₄ 1).inst a₅)) :
    Derives t U .safe Γ
      (.app (.app (.app (.app (.app (.app
        (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ (.lam A₅ (.lam A₆ body)))))) a₁) a₂) a₃) a₄) a₅) a₆)
      ((((((body.inst a₁ 5).inst a₂ 4).inst a₃ 3).inst a₄ 2).inst a₅ 1).inst a₆)
      ((((((R.inst a₁ 5).inst a₂ 4).inst a₃ 3).inst a₄ 2).inst a₅ 1).inst a₆) := by
  obtain ⟨u₆, hA₆'⟩ := hA₆
  obtain ⟨u₅, hA₅'⟩ := hA₅
  obtain ⟨u₄, hA₄'⟩ := hA₄
  obtain ⟨u₃, hA₃'⟩ := hA₃
  have hlam6 := Derives.lamDF hA₆' hbody
  have hlam5 := Derives.lamDF hA₅' hlam6
  have hlam4 := Derives.lamDF hA₄' hlam5
  have hlam3 := Derives.lamDF hA₃' hlam4
  have h12 := beta2_gen hclosed hA₂ hlam3 ha₁ ha₂
  have hA₄_1 := hA₄'.supply hclosed (d := .cdecl A₁) ha₁ (.succ (.succ .zero))
  have hA₄_12 : Derives t U .safe (.cdecl ((A₃.inst a₁ 1).inst a₂) :: Γ)
      ((A₄.inst a₁ 2).inst a₂ 1) ((A₄.inst a₁ 2).inst a₂ 1) (.sort u₄) := by
    simpa [LocalDecl.inst, Expr.inst] using hA₄_1.supply hclosed (d := .cdecl (A₂.inst a₁)) ha₂ (.succ .zero)
  have hA₅_1 := hA₅'.supply hclosed (d := .cdecl A₁) ha₁ (.succ (.succ (.succ .zero)))
  have hA₅_12 : Derives t U .safe
      (.cdecl ((A₄.inst a₁ 2).inst a₂ 1) :: .cdecl ((A₃.inst a₁ 1).inst a₂) :: Γ)
      ((A₅.inst a₁ 3).inst a₂ 2) ((A₅.inst a₁ 3).inst a₂ 2) (.sort u₅) := by
    simpa [LocalDecl.inst, Expr.inst] using hA₅_1.supply hclosed (d := .cdecl (A₂.inst a₁)) ha₂ (.succ (.succ .zero))
  have hA₆_1 := hA₆'.supply hclosed (d := .cdecl A₁) ha₁ (.succ (.succ (.succ (.succ .zero))))
  have hA₆_12 : Derives t U .safe
      (.cdecl ((A₅.inst a₁ 3).inst a₂ 2) :: .cdecl ((A₄.inst a₁ 2).inst a₂ 1) :: .cdecl ((A₃.inst a₁ 1).inst a₂) :: Γ)
      ((A₆.inst a₁ 4).inst a₂ 3) ((A₆.inst a₁ 4).inst a₂ 3) (.sort u₆) := by
    simpa [LocalDecl.inst, Expr.inst] using hA₆_1.supply hclosed (d := .cdecl (A₂.inst a₁)) ha₂ (.succ (.succ (.succ .zero)))
  have hbody_1 := hbody.supply hclosed (d := .cdecl A₁) ha₁ (.succ (.succ (.succ (.succ (.succ .zero)))))
  have hbody_12 : Derives t U .safe
      (.cdecl ((A₆.inst a₁ 4).inst a₂ 3) :: .cdecl ((A₅.inst a₁ 3).inst a₂ 2) ::
       .cdecl ((A₄.inst a₁ 2).inst a₂ 1) :: .cdecl ((A₃.inst a₁ 1).inst a₂) :: Γ)
      ((body.inst a₁ 5).inst a₂ 4) ((body.inst a₁ 5).inst a₂ 4) ((R.inst a₁ 5).inst a₂ 4) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hbody_1.supply hclosed (d := .cdecl (A₂.inst a₁)) ha₂ (.succ (.succ (.succ (.succ .zero))))
  have hlam5_12 := Derives.lamDF hA₅_12 (Derives.lamDF hA₆_12 hbody_12)
  have h34 := beta2_gen hclosed ⟨u₄, hA₄_12⟩ hlam5_12 ha₃ ha₄
  have h12' : Derives t U .safe Γ
      (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ (.lam A₅ (.lam A₆ body)))))) a₁) a₂)
      (.lam ((A₃.inst a₁ 1).inst a₂)
        (.lam ((A₄.inst a₁ 2).inst a₂ 1)
          (.lam ((A₅.inst a₁ 3).inst a₂ 2)
            (.lam ((A₆.inst a₁ 4).inst a₂ 3) ((body.inst a₁ 5).inst a₂ 4)))))
      (.forallE ((A₃.inst a₁ 1).inst a₂)
        (.forallE ((A₄.inst a₁ 2).inst a₂ 1)
          (.forallE ((A₅.inst a₁ 3).inst a₂ 2)
            (.forallE ((A₆.inst a₁ 4).inst a₂ 3) ((R.inst a₁ 5).inst a₂ 4))))) := by
    simpa [Expr.inst] using h12
  have h123 := Derives.appDF h12' ha₃
  have h1234_a := Derives.appDF (by simpa [Expr.inst] using h123) ha₄
  have h1234_lhs : Derives t U .safe Γ
      (.app (.app (.app (.app
        (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ (.lam A₅ (.lam A₆ body)))))) a₁) a₂) a₃) a₄)
      (.app (.app (.lam ((A₃.inst a₁ 1).inst a₂)
        (.lam ((A₄.inst a₁ 2).inst a₂ 1)
          (.lam ((A₅.inst a₁ 3).inst a₂ 2)
            (.lam ((A₆.inst a₁ 4).inst a₂ 3) ((body.inst a₁ 5).inst a₂ 4))))) a₃) a₄)
      (.forallE ((((A₅.inst a₁ 3).inst a₂ 2).inst a₃ 1).inst a₄)
        (.forallE ((((A₆.inst a₁ 4).inst a₂ 3).inst a₃ 2).inst a₄ 1)
          ((((R.inst a₁ 5).inst a₂ 4).inst a₃ 3).inst a₄ 2))) := by
    simpa [Expr.inst] using h1234_a
  have h34' : Derives t U .safe Γ
      (.app (.app (.lam ((A₃.inst a₁ 1).inst a₂)
        (.lam ((A₄.inst a₁ 2).inst a₂ 1)
          (.lam ((A₅.inst a₁ 3).inst a₂ 2)
            (.lam ((A₆.inst a₁ 4).inst a₂ 3) ((body.inst a₁ 5).inst a₂ 4))))) a₃) a₄)
      (.lam ((((A₅.inst a₁ 3).inst a₂ 2).inst a₃ 1).inst a₄)
        (.lam ((((A₆.inst a₁ 4).inst a₂ 3).inst a₃ 2).inst a₄ 1)
          ((((body.inst a₁ 5).inst a₂ 4).inst a₃ 3).inst a₄ 2)))
      (.forallE ((((A₅.inst a₁ 3).inst a₂ 2).inst a₃ 1).inst a₄)
        (.forallE ((((A₆.inst a₁ 4).inst a₂ 3).inst a₃ 2).inst a₄ 1)
          ((((R.inst a₁ 5).inst a₂ 4).inst a₃ 3).inst a₄ 2))) := by
    simpa [Expr.inst] using h34
  have h1234 := h1234_lhs.trans h34'
  have hA₆_123 := hA₆_12.supply hclosed (d := .cdecl ((A₃.inst a₁ 1).inst a₂)) ha₃ (.succ (.succ .zero))
  have hA₆_1234 : Derives t U .safe
      (.cdecl ((((A₅.inst a₁ 3).inst a₂ 2).inst a₃ 1).inst a₄) :: Γ)
      ((((A₆.inst a₁ 4).inst a₂ 3).inst a₃ 2).inst a₄ 1)
      ((((A₆.inst a₁ 4).inst a₂ 3).inst a₃ 2).inst a₄ 1) (.sort u₆) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hA₆_123.supply hclosed (d := .cdecl (((A₄.inst a₁ 2).inst a₂ 1).inst a₃)) ha₄ (.succ .zero)
  have hbody_123 := hbody_12.supply hclosed (d := .cdecl ((A₃.inst a₁ 1).inst a₂)) ha₃ (.succ (.succ (.succ .zero)))
  have hbody_1234 : Derives t U .safe
      (.cdecl ((((A₆.inst a₁ 4).inst a₂ 3).inst a₃ 2).inst a₄ 1) ::
       .cdecl ((((A₅.inst a₁ 3).inst a₂ 2).inst a₃ 1).inst a₄) :: Γ)
      ((((body.inst a₁ 5).inst a₂ 4).inst a₃ 3).inst a₄ 2)
      ((((body.inst a₁ 5).inst a₂ 4).inst a₃ 3).inst a₄ 2)
      ((((R.inst a₁ 5).inst a₂ 4).inst a₃ 3).inst a₄ 2) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hbody_123.supply hclosed (d := .cdecl (((A₄.inst a₁ 2).inst a₂ 1).inst a₃)) ha₄ (.succ (.succ .zero))
  have h56 := beta2_gen hclosed ⟨u₆, hA₆_1234⟩ hbody_1234 ha₅ ha₆
  have h12345 := Derives.appDF h1234 ha₅
  have h123456 := Derives.appDF (by simpa [Expr.inst] using h12345) ha₆
  have h123456' : Derives t U .safe Γ
      (.app (.app (.app (.app (.app (.app
        (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ (.lam A₅ (.lam A₆ body)))))) a₁) a₂) a₃) a₄) a₅) a₆)
      (.app (.app (.lam ((((A₅.inst a₁ 3).inst a₂ 2).inst a₃ 1).inst a₄)
        (.lam ((((A₆.inst a₁ 4).inst a₂ 3).inst a₃ 2).inst a₄ 1)
          ((((body.inst a₁ 5).inst a₂ 4).inst a₃ 3).inst a₄ 2))) a₅) a₆)
      ((((((R.inst a₁ 5).inst a₂ 4).inst a₃ 3).inst a₄ 2).inst a₅ 1).inst a₆) := by
    simpa [Expr.inst] using h123456
  exact h123456'.trans h56

section QuotTheoryFormation

variable {natOn : Bool} {t : Theory}

theorem QuotStructTheory.quot_typed (ht : QuotStructTheory natOn t) {U : Nat} {Γ : List LocalDecl}
    {u₁ u₂ : VLevel} (hu₁ : u₁.WF U) (hu₂ : u₂.WF U) (hu : u₁ ≈ u₂) :
    Derives t U .safe Γ (.const quotName [u₁]) (.const quotName [u₂])
      ((Revision.quotientType .v438).instL [u₁]) :=
  Derives.constDF ht.lookup_quot (by decide)
    (by simp [ConstInfo.type, ConstInfo.uvars, Revision.quotientType, Revision.quotSort, Expr.LevelWF, VLevel.WF])
    (by intro x hx; cases hx with | head => exact hu₁ | tail _ h => cases h)
    (by intro x hx; cases hx with | head => exact hu₂ | tail _ h => cases h)
    rfl (.cons hu .nil)

theorem QuotStructTheory.quot_app2_congr (ht : QuotStructTheory natOn t) {U : Nat} {Γ : List LocalDecl}
    {u₁ u₂ : VLevel} {α₁ α₂ r₁ r₂ : Expr}
    (hu₁ : u₁.WF U) (hu₂ : u₂.WF U) (hu : u₁ ≈ u₂)
    (hα : Derives t U .safe Γ α₁ α₂ (.sort u₁))
    (hr : Derives t U .safe Γ r₁ r₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero)))) :
    Derives t U .safe Γ
      (.app (.app (.const quotName [u₁]) α₁) r₁)
      (.app (.app (.const quotName [u₂]) α₂) r₂)
      (.sort (Revision.quotSort .v438 u₁)) := by
  have h1 := Derives.appDF (QuotStructTheory.quot_typed ht hu₁ hu₂ hu) hα
  have h2 := Derives.appDF (by
    simpa [Revision.quotientType, Revision.quotSort_inst, Expr.instL, VLevel.inst,
      Expr.inst, Expr.instVar, Expr.liftN_zero] using h1) hr
  simpa [Expr.inst] using h2

theorem QuotStructTheory.quotMk_typed (ht : QuotStructTheory natOn t) {U : Nat} {Γ : List LocalDecl}
    {u₁ u₂ : VLevel} (hu₁ : u₁.WF U) (hu₂ : u₂.WF U) (hu : u₁ ≈ u₂) :
    Derives t U .safe Γ (.const quotMkName [u₁]) (.const quotMkName [u₂])
      (canonicalQuotMkType.instL [u₁]) :=
  Derives.constDF ht.lookup_quotMk (by decide)
    (by simp [ConstInfo.type, ConstInfo.uvars, canonicalQuotMkType, Expr.LevelWF, VLevel.WF])
    (by intro x hx; cases hx with | head => exact hu₁ | tail _ h => cases h)
    (by intro x hx; cases hx with | head => exact hu₂ | tail _ h => cases h)
    rfl (.cons hu .nil)

theorem QuotStructTheory.quotMk_app3_congr (ht : QuotStructTheory natOn t) {U : Nat} {Γ : List LocalDecl}
    {u₁ u₂ : VLevel} {α₁ α₂ r₁ r₂ a₁ a₂ : Expr}
    (hu₁ : u₁.WF U) (hu₂ : u₂.WF U) (hu : u₁ ≈ u₂)
    (hα : Derives t U .safe Γ α₁ α₂ (.sort u₁))
    (hr : Derives t U .safe Γ r₁ r₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))))
    (ha : Derives t U .safe Γ a₁ a₂ α₁) :
    Derives t U .safe Γ
      (.app (.app (.app (.const quotMkName [u₁]) α₁) r₁) a₁)
      (.app (.app (.app (.const quotMkName [u₂]) α₂) r₂) a₂)
      (.app (.app (.const quotName [u₁]) α₁) r₁) := by
  have h1 := Derives.appDF (QuotStructTheory.quotMk_typed ht hu₁ hu₂ hu) hα
  have h2 := Derives.appDF (by
    simpa [canonicalQuotMkType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
      Expr.liftN_zero] using h1) hr
  have h3 := Derives.appDF (by
    simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using h2) ha
  simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using h3

theorem QuotStructTheory.eq_typed (ht : QuotStructTheory natOn t) {U : Nat} {Γ : List LocalDecl}
    {u : VLevel} (hu : u.WF U) :
    Derives t U .safe Γ (.const eqName [u]) (.const eqName [u]) (canonicalEqType.instL [u]) := by
  obtain ⟨_, _, _, _, _, _, _, hl⟩ := ht.lookup_eq
  exact Derives.constDF hl (by constructor <;> (intro h; cases h))
    (by simp [ConstInfo.type, ConstInfo.uvars, canonicalEqType, Expr.LevelWF, VLevel.WF])
    (by intro x hx; cases hx with | head => exact hu | tail _ h => cases h)
    (by intro x hx; cases hx with | head => exact hu | tail _ h => cases h)
    rfl (.cons rfl .nil)

theorem QuotStructTheory.eq_app3_typed (ht : QuotStructTheory natOn t) {U : Nat} {Γ : List LocalDecl}
    {u : VLevel} {α a b : Expr} (hu : u.WF U)
    (hα : Derives t U .safe Γ α α (.sort u))
    (ha : Derives t U .safe Γ a a α) (hb : Derives t U .safe Γ b b α) :
    Derives t U .safe Γ
      (.app (.app (.app (.const eqName [u]) α) a) b)
      (.app (.app (.app (.const eqName [u]) α) a) b)
      (.sort .zero) := by
  have h1 := Derives.appDF (QuotStructTheory.eq_typed ht hu) hα
  have h2 := Derives.appDF (by
    simpa [canonicalEqType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.liftN_zero] using h1) ha
  have h3 := Derives.appDF (by
    simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using h2) hb
  exact h3

theorem QuotStructTheory.quotLift_typed (ht : QuotStructTheory natOn t) {U : Nat} {Γ : List LocalDecl}
    {u₁ u₂ v₁ v₂ : VLevel} (hu₁ : u₁.WF U) (hv₁ : v₁.WF U) (hu₂ : u₂.WF U) (hv₂ : v₂.WF U)
    (hu : u₁ ≈ u₂) (hv : v₁ ≈ v₂) :
    Derives t U .safe Γ (.const quotLiftName [u₁, v₁]) (.const quotLiftName [u₂, v₂])
      (canonicalQuotLiftType.instL [u₁, v₁]) :=
  Derives.constDF ht.lookup_quotLift (by decide)
    (by simp [ConstInfo.type, ConstInfo.uvars, canonicalQuotLiftType, Expr.LevelWF, VLevel.WF])
    (by intro x hx; rcases List.mem_cons.1 hx with rfl | hx'
        · exact hu₁
        · rcases List.mem_cons.1 hx' with rfl | h; exact hv₁; cases h)
    (by intro x hx; rcases List.mem_cons.1 hx with rfl | hx'
        · exact hu₂
        · rcases List.mem_cons.1 hx' with rfl | h; exact hv₂; cases h)
    rfl (.cons hu (.cons hv .nil))

theorem QuotStructTheory.quotLift_app6_congr (ht : QuotStructTheory natOn t) {U : Nat} {Γ : List LocalDecl}
    {u₁ u₂ v₁ v₂ : VLevel} {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ q₁ q₂ : Expr}
    (hu₁ : u₁.WF U) (hv₁ : v₁.WF U) (hu₂ : u₂.WF U) (hv₂ : v₂.WF U)
    (hu : u₁ ≈ u₂) (hv : v₁ ≈ v₂)
    (hα : Derives t U .safe Γ α₁ α₂ (.sort u₁))
    (hr : Derives t U .safe Γ r₁ r₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))))
    (hβ : Derives t U .safe Γ β₁ β₂ (.sort v₁))
    (hf : Derives t U .safe Γ f₁ f₂ (.forallE α₁ β₁.lift))
    (hh : Derives t U .safe Γ h₁ h₂ (quotLiftInvTy v₁ α₁ r₁ β₁ f₁))
    (hq : Derives t U .safe Γ q₁ q₂ (.app (.app (.const quotName [u₁]) α₁) r₁)) :
    Derives t U .safe Γ
      (.app (.app (.app (.app (.app (.app (.const quotLiftName [u₁, v₁]) α₁) r₁) β₁) f₁) h₁) q₁)
      (.app (.app (.app (.app (.app (.app (.const quotLiftName [u₂, v₂]) α₂) r₂) β₂) f₂) h₂) q₂)
      β₁ := by
  have s1 := Derives.appDF (QuotStructTheory.quotLift_typed ht hu₁ hv₁ hu₂ hv₂ hu hv) hα
  have s2 := Derives.appDF (by
    simpa [canonicalQuotLiftType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.liftN_zero] using s1) hr
  have s3 := Derives.appDF (by
    simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using s2) hβ
  have s4 := Derives.appDF (by
    simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using s3) hf
  have s5 := Derives.appDF (by
    simpa [quotLiftInvTy, Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self,
      Expr.inst_lift_self] using s4) hh
  have s6 := Derives.appDF (by
    simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using s5) hq
  simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using s6

theorem QuotStructTheory.quotInd_typed (ht : QuotStructTheory natOn t) {U : Nat} {Γ : List LocalDecl}
    {u₁ u₂ : VLevel} (hu₁ : u₁.WF U) (hu₂ : u₂.WF U) (hu : u₁ ≈ u₂) :
    Derives t U .safe Γ (.const quotIndName [u₁]) (.const quotIndName [u₂])
      (canonicalQuotIndType.instL [u₁]) :=
  Derives.constDF ht.lookup_quotInd (by decide)
    (by simp [ConstInfo.type, ConstInfo.uvars, canonicalQuotIndType, Expr.LevelWF, VLevel.WF])
    (by intro x hx; cases hx with | head => exact hu₁ | tail _ h => cases h)
    (by intro x hx; cases hx with | head => exact hu₂ | tail _ h => cases h)
    rfl (.cons hu .nil)

theorem QuotStructTheory.quot_type_formed (ht : QuotStructTheory natOn t) {U : Nat} {Γ : List LocalDecl}
    {u : VLevel} (hu : u.WF U) :
    ∃ w, Derives t U .safe Γ
      ((Revision.quotientType .v438).instL [u]) ((Revision.quotientType .v438).instL [u]) (.sort w) := by
  have h1 : Derives t U .safe Γ (.sort u) (.sort u) (.sort (.succ u)) := Derives.sortDF hu hu rfl
  let Γ1 := .cdecl (.sort u) :: Γ
  have hα1 : Derives t U .safe Γ1 (.bvar 0) (.bvar 0) (.sort u) := by
    simpa [Γ1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ1) .zeroC)
  have hrel1 : Derives t U .safe Γ1 (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
      (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) (.sort (.imax u (.imax u (.succ .zero)))) := by
    simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using Der.relType ht.closed hα1
  have hqsort_wf : (Revision.quotSort .v438 u).WF U := ⟨trivial, hu⟩
  have h3 : Derives t U .safe (.cdecl (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) :: Γ1)
      (.sort (Revision.quotSort .v438 u)) (.sort (Revision.quotSort .v438 u))
      (.sort (.succ (Revision.quotSort .v438 u))) :=
    Derives.sortDF hqsort_wf hqsort_wf rfl
  exact ⟨_, by
    simpa [Revision.quotientType, Revision.quotSort_inst, Expr.instL, VLevel.inst] using
      Derives.forallEDF h1 (Derives.forallEDF hrel1 h3)⟩

theorem QuotStructTheory.quotMk_type_formed (ht : QuotStructTheory natOn t) {U : Nat} {Γ : List LocalDecl}
    {u : VLevel} (hu : u.WF U) :
    ∃ w, Derives t U .safe Γ
      (canonicalQuotMkType.instL [u]) (canonicalQuotMkType.instL [u]) (.sort w) := by
  have h1 : Derives t U .safe Γ (.sort u) (.sort u) (.sort (.succ u)) := Derives.sortDF hu hu rfl
  let Γ1 := .cdecl (.sort u) :: Γ
  have hα1 : Derives t U .safe Γ1 (.bvar 0) (.bvar 0) (.sort u) := by
    simpa [Γ1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ1) .zeroC)
  have hrel1 : Derives t U .safe Γ1 (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
      (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) (.sort (.imax u (.imax u (.succ .zero)))) := by
    simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using Der.relType ht.closed hα1
  let Γ2 := .cdecl (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) :: Γ1
  have hα2 : Derives t U .safe Γ2 (.bvar 1) (.bvar 1) (.sort u) := by
    simpa [Γ2, Γ1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
  let Γ3 := .cdecl (.bvar 1) :: Γ2
  have hα3 : Derives t U .safe Γ3 (.bvar 2) (.bvar 2) (.sort u) := by
    simpa [Γ3, Γ2, Γ1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ (.succ .zeroC)))
  have hr3 : Derives t U .safe Γ3 (.bvar 1) (.bvar 1)
      (.forallE (.bvar 2) (.forallE (Expr.bvar 2).lift (.sort .zero))) := by
    simpa [Γ3, Γ2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ .zeroC))
  have hq3 := QuotStructTheory.quot_app2_congr ht hu hu rfl hα3 hr3
  exact ⟨_, by
    simpa [canonicalQuotMkType, Expr.instL, VLevel.inst] using
      Derives.forallEDF h1 (Derives.forallEDF hrel1 (Derives.forallEDF hα2 hq3))⟩

theorem QuotStructTheory.quotLiftInvTy_formed (ht : QuotStructTheory natOn t) {U : Nat} {Γ : List LocalDecl}
    {u v : VLevel} {α r β f : Expr} (hv : v.WF U)
    (hα : Derives t U .safe Γ α α (.sort u))
    (hr : Derives t U .safe Γ r r (.forallE α (.forallE α.lift (.sort .zero))))
    (hβ : Derives t U .safe Γ β β (.sort v))
    (hf : Derives t U .safe Γ f f (.forallE α β.lift)) :
    Derives t U .safe Γ (quotLiftInvTy v α r β f) (quotLiftInvTy v α r β f)
      (.sort (.imax u (.imax u (.imax .zero .zero)))) := by
  let Γ1 := .cdecl α :: Γ
  have hα1 : Derives t U .safe Γ1 α.lift α.lift (.sort u) := by
    simpa [Γ1, Expr.lift, Expr.liftN] using hα.weak ht.closed (.cdecl α)
  let Γ2 := .cdecl α.lift :: Γ1
  have hr2 : Derives t U .safe Γ2 (r.liftN 2) (r.liftN 2)
      (.forallE (α.liftN 2) (.forallE (α.liftN 2).lift (.sort .zero))) := by
    have h1 := (hr.weak ht.closed (.cdecl α)).weak ht.closed (.cdecl α.lift)
    simpa [Γ2, Γ1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using h1
  have ha2 : Derives t U .safe Γ2 (.bvar 1) (.bvar 1) (α.liftN 2) := by
    simpa [Γ2, Γ1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
  have hb2 : Derives t U .safe Γ2 (.bvar 0) (.bvar 0) (α.liftN 2) := by
    simpa [Γ2, Γ1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) .zeroC)
  have hrab2 : Derives t U .safe Γ2 (.app (.app (r.liftN 2) (.bvar 1)) (.bvar 0))
      (.app (.app (r.liftN 2) (.bvar 1)) (.bvar 0)) (.sort .zero) := by
    have h1 := Derives.appDF hr2 ha2
    have h2 := Derives.appDF (by simpa [Expr.inst, Expr.inst_lift_self] using h1) hb2
    simpa [Expr.inst] using h2
  let dRab : LocalDecl := .cdecl (.app (.app (r.liftN 2) (.bvar 1)) (.bvar 0))
  let Γ3 := dRab :: Γ2
  have hβ3 : Derives t U .safe Γ3 (β.liftN 3) (β.liftN 3) (.sort v) := by
    have h1 := ((hβ.weak ht.closed (.cdecl α)).weak ht.closed (.cdecl α.lift)).weak ht.closed dRab
    simpa [Γ3, Γ2, Γ1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using h1
  have hf3 : Derives t U .safe Γ3 (f.liftN 3) (f.liftN 3) (.forallE (α.liftN 3) (β.liftN 3).lift) := by
    have h1 := ((hf.weak ht.closed (.cdecl α)).weak ht.closed (.cdecl α.lift)).weak ht.closed dRab
    simpa [Γ3, Γ2, Γ1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using h1
  have ha3 : Derives t U .safe Γ3 (.bvar 2) (.bvar 2) (α.liftN 3) := by
    simpa [Γ3, Γ2, Γ1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ (.succ .zeroC)))
  have hb3 : Derives t U .safe Γ3 (.bvar 1) (.bvar 1) (α.liftN 3) := by
    simpa [Γ3, Γ2, Γ1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ .zeroC))
  have hfa3 : Derives t U .safe Γ3 (.app (f.liftN 3) (.bvar 2)) (.app (f.liftN 3) (.bvar 2)) (β.liftN 3) := by
    simpa [Expr.inst, Expr.inst_lift_self] using Derives.appDF hf3 ha3
  have hfb3 : Derives t U .safe Γ3 (.app (f.liftN 3) (.bvar 1)) (.app (f.liftN 3) (.bvar 1)) (β.liftN 3) := by
    simpa [Expr.inst, Expr.inst_lift_self] using Derives.appDF hf3 hb3
  have heq3 := QuotStructTheory.eq_app3_typed ht hv hβ3 hfa3 hfb3
  exact Derives.forallEDF hα (Derives.forallEDF hα1 (Derives.forallEDF hrab2 heq3))

theorem QuotStructTheory.quotLift_type_formed (ht : QuotStructTheory natOn t) {U : Nat} {Γ : List LocalDecl}
    {u v : VLevel} (hu : u.WF U) (hv : v.WF U) :
    ∃ w, Derives t U .safe Γ
      (canonicalQuotLiftType.instL [u, v]) (canonicalQuotLiftType.instL [u, v]) (.sort w) := by
  let A1 : Expr := .sort u
  let A2 : Expr := .forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))
  let A3 : Expr := .sort v
  let A4 : Expr := .forallE (.bvar 2) (.bvar 1)
  let A5 : Expr := quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)
  let A6 : Expr := .app (.app (.const quotName [u]) (.bvar 4)) (.bvar 3)
  have h1 : Derives t U .safe Γ A1 A1 (.sort (.succ u)) := Derives.sortDF hu hu rfl
  let Γ1 := .cdecl A1 :: Γ
  have hα1 : Derives t U .safe Γ1 (.bvar 0) (.bvar 0) (.sort u) := by
    simpa [Γ1, A1, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ1) .zeroC)
  have h2 : Derives t U .safe Γ1 A2 A2 (.sort (.imax u (.imax u (.succ .zero)))) := by
    simpa [A2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using Der.relType ht.closed hα1
  let Γ2 := .cdecl A2 :: Γ1
  have h3 : Derives t U .safe Γ2 A3 A3 (.sort (.succ v)) := Derives.sortDF hv hv rfl
  let Γ3 := .cdecl A3 :: Γ2
  have hα3 : Derives t U .safe Γ3 (.bvar 2) (.bvar 2) (.sort u) := by
    simpa [Γ3, Γ2, Γ1, A1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ (.succ .zeroC)))
  have hβ3 : Derives t U .safe (.cdecl (.bvar 2) :: Γ3) (.bvar 1) (.bvar 1) (.sort v) := by
    simpa [Γ3, A3, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl (.bvar 2) :: Γ3) (.succ .zeroC))
  have h4 : Derives t U .safe Γ3 A4 A4 (.sort (.imax u v)) := Derives.forallEDF hα3 hβ3
  let Γ4 := .cdecl A4 :: Γ3
  have hα4 : Derives t U .safe Γ4 (.bvar 3) (.bvar 3) (.sort u) := by
    simpa [Γ4, Γ3, Γ2, Γ1, A1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ (.succ .zeroC))))
  have hr4 : Derives t U .safe Γ4 (.bvar 2) (.bvar 2)
      (.forallE (.bvar 3) (.forallE (Expr.bvar 3).lift (.sort .zero))) := by
    simpa [Γ4, Γ3, Γ2, A2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ .zeroC)))
  have hβ4 : Derives t U .safe Γ4 (.bvar 1) (.bvar 1) (.sort v) := by
    simpa [Γ4, Γ3, A3, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ .zeroC))
  have hf4 : Derives t U .safe Γ4 (.bvar 0) (.bvar 0) (.forallE (.bvar 3) (Expr.bvar 1).lift) := by
    simpa [Γ4, A4, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) .zeroC)
  have h5 := QuotStructTheory.quotLiftInvTy_formed ht hv hα4 hr4 hβ4 hf4
  let Γ5 := .cdecl A5 :: Γ4
  have hα5 : Derives t U .safe Γ5 (.bvar 4) (.bvar 4) (.sort u) := by
    simpa [Γ5, Γ4, Γ3, Γ2, Γ1, A1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ5) (.succ (.succ (.succ (.succ .zeroC)))))
  have hr5 : Derives t U .safe Γ5 (.bvar 3) (.bvar 3)
      (.forallE (.bvar 4) (.forallE (Expr.bvar 4).lift (.sort .zero))) := by
    simpa [Γ5, Γ4, Γ3, Γ2, A2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ5) (.succ (.succ (.succ .zeroC))))
  have h6 : Derives t U .safe Γ5 A6 A6 (.sort (Revision.quotSort .v438 u)) :=
    QuotStructTheory.quot_app2_congr ht hu hu rfl hα5 hr5
  have hβ6 : Derives t U .safe (.cdecl A6 :: Γ5) (.bvar 3) (.bvar 3) (.sort v) := by
    simpa [Γ5, Γ4, Γ3, A3, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl A6 :: Γ5) (.succ (.succ (.succ .zeroC))))
  exact ⟨_, by
    have hall := Derives.forallEDF h1 (Derives.forallEDF h2 (Derives.forallEDF h3
      (Derives.forallEDF h4 (Derives.forallEDF h5 (Derives.forallEDF h6 hβ6)))))
    simpa [canonicalQuotLiftType, A1, A2, A3, A4, A5, A6, quotLiftInvTy, Expr.lift, Expr.liftN,
      Expr.liftN_bvar, Expr.instL, VLevel.inst] using hall⟩

theorem QuotStructTheory.quotInd_type_formed (ht : QuotStructTheory natOn t) {U : Nat} {Γ : List LocalDecl}
    {u : VLevel} (hu : u.WF U) :
    ∃ w, Derives t U .safe Γ
      (canonicalQuotIndType.instL [u]) (canonicalQuotIndType.instL [u]) (.sort w) := by
  let A1 : Expr := .sort u
  let A2 : Expr := .forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))
  let qTy2 : Expr := .app (.app (.const quotName [u]) (.bvar 1)) (.bvar 0)
  let A3 : Expr := .forallE qTy2 (.sort .zero)
  let A4 : Expr := .forallE (.bvar 2)
    (.app (.bvar 1) (.app (.app (.app (.const quotMkName [u]) (.bvar 3)) (.bvar 2)) (.bvar 0)))
  let qTy4 : Expr := .app (.app (.const quotName [u]) (.bvar 3)) (.bvar 2)
  have h1 : Derives t U .safe Γ A1 A1 (.sort (.succ u)) := Derives.sortDF hu hu rfl
  let Γ1 := .cdecl A1 :: Γ
  have hα1 : Derives t U .safe Γ1 (.bvar 0) (.bvar 0) (.sort u) := by
    simpa [Γ1, A1, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ1) .zeroC)
  have h2 : Derives t U .safe Γ1 A2 A2 (.sort (.imax u (.imax u (.succ .zero)))) := by
    simpa [A2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using Der.relType ht.closed hα1
  let Γ2 := .cdecl A2 :: Γ1
  have hα2 : Derives t U .safe Γ2 (.bvar 1) (.bvar 1) (.sort u) := by
    simpa [Γ2, Γ1, A1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
  have hr2 : Derives t U .safe Γ2 (.bvar 0) (.bvar 0)
      (.forallE (.bvar 1) (.forallE (Expr.bvar 1).lift (.sort .zero))) := by
    simpa [Γ2, A2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) .zeroC)
  have hq2 : Derives t U .safe Γ2 qTy2 qTy2 (.sort (Revision.quotSort .v438 u)) :=
    QuotStructTheory.quot_app2_congr ht hu hu rfl hα2 hr2
  have h3 : Derives t U .safe Γ2 A3 A3 (.sort (.imax (Revision.quotSort .v438 u) (.succ .zero))) :=
    Derives.forallEDF hq2 (Derives.sortDF trivial trivial rfl)
  let Γ3 := .cdecl A3 :: Γ2
  have hα3 : Derives t U .safe Γ3 (.bvar 2) (.bvar 2) (.sort u) := by
    simpa [Γ3, Γ2, Γ1, A1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ (.succ .zeroC)))
  let Γ3a := .cdecl (.bvar 2) :: Γ3
  have hα3a : Derives t U .safe Γ3a (.bvar 3) (.bvar 3) (.sort u) := by
    simpa [Γ3a, Γ3, Γ2, Γ1, A1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3a) (.succ (.succ (.succ .zeroC))))
  have hr3a : Derives t U .safe Γ3a (.bvar 2) (.bvar 2)
      (.forallE (.bvar 3) (.forallE (Expr.bvar 3).lift (.sort .zero))) := by
    simpa [Γ3a, Γ3, Γ2, A2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3a) (.succ (.succ .zeroC)))
  have hβ3a : Derives t U .safe Γ3a (.bvar 1) (.bvar 1)
      (.forallE (.app (.app (.const quotName [u]) (.bvar 3)) (.bvar 2)) (.sort .zero)) := by
    simpa [Γ3a, Γ3, A3, qTy2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3a) (.succ .zeroC))
  have ha3a : Derives t U .safe Γ3a (.bvar 0) (.bvar 0) (.bvar 3) := by
    simpa [Γ3a, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3a) .zeroC)
  have hmk3a := QuotStructTheory.quotMk_app3_congr ht hu hu rfl hα3a hr3a ha3a
  have hβmk3a : Derives t U .safe Γ3a
      (.app (.bvar 1) (.app (.app (.app (.const quotMkName [u]) (.bvar 3)) (.bvar 2)) (.bvar 0)))
      (.app (.bvar 1) (.app (.app (.app (.const quotMkName [u]) (.bvar 3)) (.bvar 2)) (.bvar 0)))
      (.sort .zero) := by
    simpa [Expr.inst] using Derives.appDF hβ3a hmk3a
  have h4 : Derives t U .safe Γ3 A4 A4 (.sort (.imax u .zero)) := Derives.forallEDF hα3 hβmk3a
  let Γ4 := .cdecl A4 :: Γ3
  have hα4 : Derives t U .safe Γ4 (.bvar 3) (.bvar 3) (.sort u) := by
    simpa [Γ4, Γ3, Γ2, Γ1, A1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ (.succ .zeroC))))
  have hr4 : Derives t U .safe Γ4 (.bvar 2) (.bvar 2)
      (.forallE (.bvar 3) (.forallE (Expr.bvar 3).lift (.sort .zero))) := by
    simpa [Γ4, Γ3, Γ2, A2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ .zeroC)))
  have hq4 : Derives t U .safe Γ4 qTy4 qTy4 (.sort (Revision.quotSort .v438 u)) :=
    QuotStructTheory.quot_app2_congr ht hu hu rfl hα4 hr4
  let Γ5 := .cdecl qTy4 :: Γ4
  have hβ5 : Derives t U .safe Γ5 (.bvar 2) (.bvar 2)
      (.forallE (.app (.app (.const quotName [u]) (.bvar 4)) (.bvar 3)) (.sort .zero)) := by
    simpa [Γ5, Γ4, Γ3, A3, qTy2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ5) (.succ (.succ .zeroC)))
  have hq5 : Derives t U .safe Γ5 (.bvar 0) (.bvar 0)
      (.app (.app (.const quotName [u]) (.bvar 4)) (.bvar 3)) := by
    simpa [Γ5, qTy4, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ5) .zeroC)
  have hβq5 : Derives t U .safe Γ5 (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.sort .zero) := by
    simpa [Expr.inst] using Derives.appDF hβ5 hq5
  exact ⟨_, by
    have hall := Derives.forallEDF h1 (Derives.forallEDF h2 (Derives.forallEDF h3
      (Derives.forallEDF h4 (Derives.forallEDF hq4 hβq5))))
    simpa [canonicalQuotIndType, A1, A2, A3, A4, qTy2, qTy4, Expr.instL, VLevel.inst] using hall⟩

theorem QuotStructTheory.quotEqn_type_formed (ht : QuotStructTheory natOn t) {U : Nat} {Γ : List LocalDecl}
    {u v : VLevel} (hu : u.WF U) (hv : v.WF U) :
    ∃ w, Derives t U .safe Γ
      (quotEqn.type.instL [u, v]) (quotEqn.type.instL [u, v]) (.sort w) := by
  let A1 : Expr := .sort u
  let A2 : Expr := .forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))
  let A3 : Expr := .sort v
  let A4 : Expr := .forallE (.bvar 2) (.bvar 1)
  let A5 : Expr := quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)
  let A6 : Expr := .bvar 4
  have h1 : Derives t U .safe Γ A1 A1 (.sort (.succ u)) := Derives.sortDF hu hu rfl
  let Γ1 := .cdecl A1 :: Γ
  have hα1 : Derives t U .safe Γ1 (.bvar 0) (.bvar 0) (.sort u) := by
    simpa [Γ1, A1, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ1) .zeroC)
  have h2 : Derives t U .safe Γ1 A2 A2 (.sort (.imax u (.imax u (.succ .zero)))) := by
    simpa [A2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using Der.relType ht.closed hα1
  let Γ2 := .cdecl A2 :: Γ1
  have h3 : Derives t U .safe Γ2 A3 A3 (.sort (.succ v)) := Derives.sortDF hv hv rfl
  let Γ3 := .cdecl A3 :: Γ2
  have hα3 : Derives t U .safe Γ3 (.bvar 2) (.bvar 2) (.sort u) := by
    simpa [Γ3, Γ2, Γ1, A1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ (.succ .zeroC)))
  have hβ3 : Derives t U .safe (.cdecl (.bvar 2) :: Γ3) (.bvar 1) (.bvar 1) (.sort v) := by
    simpa [Γ3, A3, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl (.bvar 2) :: Γ3) (.succ .zeroC))
  have h4 : Derives t U .safe Γ3 A4 A4 (.sort (.imax u v)) := Derives.forallEDF hα3 hβ3
  let Γ4 := .cdecl A4 :: Γ3
  have hα4 : Derives t U .safe Γ4 (.bvar 3) (.bvar 3) (.sort u) := by
    simpa [Γ4, Γ3, Γ2, Γ1, A1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ (.succ .zeroC))))
  have hr4 : Derives t U .safe Γ4 (.bvar 2) (.bvar 2)
      (.forallE (.bvar 3) (.forallE (Expr.bvar 3).lift (.sort .zero))) := by
    simpa [Γ4, Γ3, Γ2, A2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ .zeroC)))
  have hβ4 : Derives t U .safe Γ4 (.bvar 1) (.bvar 1) (.sort v) := by
    simpa [Γ4, Γ3, A3, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ .zeroC))
  have hf4 : Derives t U .safe Γ4 (.bvar 0) (.bvar 0) (.forallE (.bvar 3) (Expr.bvar 1).lift) := by
    simpa [Γ4, A4, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) .zeroC)
  have h5 := QuotStructTheory.quotLiftInvTy_formed ht hv hα4 hr4 hβ4 hf4
  let Γ5 := .cdecl A5 :: Γ4
  have h6 : Derives t U .safe Γ5 A6 A6 (.sort u) := by
    simpa [Γ5, Γ4, Γ3, Γ2, Γ1, A1, A6, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ5) (.succ (.succ (.succ (.succ .zeroC)))))
  have hβ6 : Derives t U .safe (.cdecl A6 :: Γ5) (.bvar 3) (.bvar 3) (.sort v) := by
    simpa [Γ5, Γ4, Γ3, A3, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl A6 :: Γ5) (.succ (.succ (.succ .zeroC))))
  exact ⟨_, by
    have hall := Derives.forallEDF h1 (Derives.forallEDF h2 (Derives.forallEDF h3
      (Derives.forallEDF h4 (Derives.forallEDF h5 (Derives.forallEDF h6 hβ6)))))
    simpa [quotEqn, quotTel, Expr.forallTel, A1, A2, A3, A4, A5, A6, quotLiftInvTy, Expr.lift,
      Expr.liftN, Expr.liftN_bvar, Expr.instL, VLevel.inst] using hall⟩

/-- Quotient computation rule applied to concrete arguments:
`Quot.lift.{u, v} α r β f h (Quot.mk.{u} α r a) ≡ f a : β`. -/
theorem QuotStructTheory.quotBeta_derives (ht : QuotStructTheory natOn t) {U : Nat} {Γ : List LocalDecl}
    {u v : VLevel} {α r β f h a : Expr}
    (hu : u.WF U) (hv : v.WF U)
    (hα : Derives t U .safe Γ α α (.sort u))
    (hr : Derives t U .safe Γ r r (.forallE α (.forallE α.lift (.sort .zero))))
    (hβ : Derives t U .safe Γ β β (.sort v))
    (hf : Derives t U .safe Γ f f (.forallE α β.lift))
    (hh : Derives t U .safe Γ h h (quotLiftInvTy v α r β f))
    (ha : Derives t U .safe Γ a a α) :
    Derives t U .safe Γ
      (.app (.app (.app (.app (.app (.app (.const quotLiftName [u, v]) α) r) β) f) h)
        (.app (.app (.app (.const quotMkName [u]) α) r) a))
      (.app f a) β := by
  let A1 : Expr := .sort u
  let A2 : Expr := .forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))
  let A3 : Expr := .sort v
  let A4 : Expr := .forallE (.bvar 2) (.bvar 1)
  let A5 : Expr := quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)
  let A6 : Expr := .bvar 4
  let lhsBody : Expr := quotLiftRedex.instL [u, v]
  let rhsBody : Expr := .app (.bvar 2) (.bvar 0)
  let R : Expr := .bvar 3
  let Γ1 := .cdecl A1 :: Γ
  let Γ2 := .cdecl A2 :: Γ1
  let Γ3 := .cdecl A3 :: Γ2
  let Γ4 := .cdecl A4 :: Γ3
  let Γ5 := .cdecl A5 :: Γ4
  let Γ6 := .cdecl A6 :: Γ5
  have hα1 : Derives t U .safe Γ1 (.bvar 0) (.bvar 0) (.sort u) := by
    simpa [Γ1, A1, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ1) .zeroC)
  have hA2 : Derives t U .safe Γ1 A2 A2 (.sort (.imax u (.imax u (.succ .zero)))) := by
    simpa [A2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using Der.relType ht.closed hα1
  have hA3 : Derives t U .safe Γ2 A3 A3 (.sort (.succ v)) := Derives.sortDF hv hv rfl
  have hα3 : Derives t U .safe Γ3 (.bvar 2) (.bvar 2) (.sort u) := by
    simpa [Γ3, Γ2, Γ1, A1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ (.succ .zeroC)))
  have hβ3 : Derives t U .safe (.cdecl (.bvar 2) :: Γ3) (.bvar 1) (.bvar 1) (.sort v) := by
    simpa [Γ3, A3, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl (.bvar 2) :: Γ3) (.succ .zeroC))
  have hA4 : Derives t U .safe Γ3 A4 A4 (.sort (.imax u v)) := Derives.forallEDF hα3 hβ3
  have hα4 : Derives t U .safe Γ4 (.bvar 3) (.bvar 3) (.sort u) := by
    simpa [Γ4, Γ3, Γ2, Γ1, A1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ (.succ .zeroC))))
  have hr4 : Derives t U .safe Γ4 (.bvar 2) (.bvar 2)
      (.forallE (.bvar 3) (.forallE (Expr.bvar 3).lift (.sort .zero))) := by
    simpa [Γ4, Γ3, Γ2, A2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ .zeroC)))
  have hβ4 : Derives t U .safe Γ4 (.bvar 1) (.bvar 1) (.sort v) := by
    simpa [Γ4, Γ3, A3, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ .zeroC))
  have hf4 : Derives t U .safe Γ4 (.bvar 0) (.bvar 0) (.forallE (.bvar 3) (Expr.bvar 1).lift) := by
    simpa [Γ4, A4, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) .zeroC)
  have hA5 := QuotStructTheory.quotLiftInvTy_formed ht hv hα4 hr4 hβ4 hf4
  have hA6 : Derives t U .safe Γ5 A6 A6 (.sort u) := by
    simpa [Γ5, Γ4, Γ3, Γ2, Γ1, A1, A6, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ5) (.succ (.succ (.succ (.succ .zeroC)))))
  have hα6 : Derives t U .safe Γ6 (.bvar 5) (.bvar 5) (.sort u) := by
    simpa [Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, A1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ6) (.succ (.succ (.succ (.succ (.succ .zeroC))))))
  have hr6 : Derives t U .safe Γ6 (.bvar 4) (.bvar 4)
      (.forallE (.bvar 5) (.forallE (Expr.bvar 5).lift (.sort .zero))) := by
    simpa [Γ6, Γ5, Γ4, Γ3, Γ2, A2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ6) (.succ (.succ (.succ (.succ .zeroC)))))
  have hβ6 : Derives t U .safe Γ6 (.bvar 3) (.bvar 3) (.sort v) := by
    simpa [Γ6, Γ5, Γ4, Γ3, A3, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ6) (.succ (.succ (.succ .zeroC))))
  have hf6 : Derives t U .safe Γ6 (.bvar 2) (.bvar 2) (.forallE (.bvar 5) (Expr.bvar 3).lift) := by
    simpa [Γ6, Γ5, Γ4, A4, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ6) (.succ (.succ .zeroC)))
  have hh6 : Derives t U .safe Γ6 (.bvar 1) (.bvar 1)
      (quotLiftInvTy v (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2)) := by
    simpa [Γ6, Γ5, A5, quotLiftInvTy, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ6) (.succ .zeroC))
  have ha6 : Derives t U .safe Γ6 (.bvar 0) (.bvar 0) (.bvar 5) := by
    simpa [Γ6, A6, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ6) .zeroC)
  have hlhsBody : Derives t U .safe Γ6 lhsBody lhsBody R := by
    have hmk6 := QuotStructTheory.quotMk_app3_congr ht hu hu rfl hα6 hr6 ha6
    simpa [lhsBody, quotLiftRedex, R, Expr.instL, VLevel.inst] using
      QuotStructTheory.quotLift_app6_congr ht hu hv hu hv rfl rfl hα6 hr6 hβ6 hf6 hh6 hmk6
  have hrhsBody : Derives t U .safe Γ6 rhsBody rhsBody R := by
    simpa [rhsBody, R, Expr.inst, Expr.inst_lift_self] using Derives.appDF hf6 ha6
  have hex := Derives.extra (t := t) (U := U) (safety := .safe) (Γ := Γ)
    (df := quotEqn) (ls := [u, v]) ht.quotEqn_active (by decide)
    (by simp [quotEqn, quotTel, quotLiftRedex, Expr.lamTel, Expr.LevelWF, VLevel.WF])
    (by simp [quotEqn, quotTel, Expr.lamTel, Expr.LevelWF, VLevel.WF])
    (by simp [quotEqn, quotTel, Expr.forallTel, Expr.LevelWF, VLevel.WF])
    (by intro x hx; rcases List.mem_cons.1 hx with rfl | hx'
        · exact hu
        · rcases List.mem_cons.1 hx' with rfl | h'; exact hv; cases h')
    rfl
  have hex1 := Derives.appDF hex hα
  have hex2 := Derives.appDF (by
    simpa [quotEqn, quotTel, Expr.forallTel, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
      Expr.liftN_zero] using hex1) hr
  have hex3 := Derives.appDF (by
    simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using hex2) hβ
  have hex4 := Derives.appDF (by
    simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using hex3) hf
  have hex5 := Derives.appDF (by
    simpa [quotLiftInvTy, Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self,
      Expr.inst_lift_self] using hex4) hh
  have hex6 : Derives t U .safe Γ
      (.app (.app (.app (.app (.app (.app
        (.lam A1 (.lam A2 (.lam A3 (.lam A4 (.lam A5 (.lam A6 lhsBody)))))) α) r) β) f) h) a)
      (.app (.app (.app (.app (.app (.app
        (.lam A1 (.lam A2 (.lam A3 (.lam A4 (.lam A5 (.lam A6 rhsBody)))))) α) r) β) f) h) a) β := by
    have h6' := Derives.appDF (by
      simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using hex5) ha
    simpa [quotEqn, quotTel, Expr.lamTel, A1, A2, A3, A4, A5, A6, quotLiftInvTy, lhsBody, rhsBody,
      Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
      Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using h6'
  have hbL : Derives t U .safe Γ
      (.app (.app (.app (.app (.app (.app
        (.lam A1 (.lam A2 (.lam A3 (.lam A4 (.lam A5 (.lam A6 lhsBody)))))) α) r) β) f) h) a)
      (.app (.app (.app (.app (.app (.app (.const quotLiftName [u, v]) α) r) β) f) h)
        (.app (.app (.app (.const quotMkName [u]) α) r) a)) β := by
    have hb := beta6_gen ht.closed ⟨_, hA2⟩ ⟨_, hA3⟩ ⟨_, hA4⟩ ⟨_, hA5⟩ ⟨_, hA6⟩ hlhsBody
      hα
      (by simpa [A2, Expr.inst, Expr.instVar, Expr.liftN_zero] using hr)
      (by simpa [A3, Expr.inst] using hβ)
      (by simpa [A4, Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using hf)
      (by simpa [A5, quotLiftInvTy, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.inst, Expr.instVar,
        Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using hh)
      (by simpa [A6, Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using ha)
    simpa [lhsBody, quotLiftRedex, R, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
      Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using hb
  have hbR : Derives t U .safe Γ
      (.app (.app (.app (.app (.app (.app
        (.lam A1 (.lam A2 (.lam A3 (.lam A4 (.lam A5 (.lam A6 rhsBody)))))) α) r) β) f) h) a)
      (.app f a) β := by
    have hb := beta6_gen ht.closed ⟨_, hA2⟩ ⟨_, hA3⟩ ⟨_, hA4⟩ ⟨_, hA5⟩ ⟨_, hA6⟩ hrhsBody
      hα
      (by simpa [A2, Expr.inst, Expr.instVar, Expr.liftN_zero] using hr)
      (by simpa [A3, Expr.inst] using hβ)
      (by simpa [A4, Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using hf)
      (by simpa [A5, quotLiftInvTy, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.inst, Expr.instVar,
        Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using hh)
      (by simpa [A6, Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using ha)
    simpa [rhsBody, R, Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self,
      Expr.inst_lift_self] using hb
  exact hbL.symm.trans (hex6.trans hbR)

theorem QuotStructTheory.products (ht : QuotStructTheory natOn t) :
    RevisionProducts.Signature t .safe where
  definition _ _ _ hit _ hval _ _ _ _ := by
    have hnone := ht.no_delta hit
    rw [hval] at hnone; cases hnone
  equation _ law _ _ _ _ _ := by
    rcases (ht.equations_iff _).1 law with rfl | ⟨_, rfl | rfl⟩ <;>
      exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩

theorem QuotStructTheory.constant_formed (ht : QuotStructTheory natOn t)
    {c : Name} {ci : ConstInfo} {U : Nat} {ls : List VLevel}
    (hit : t.visible.lookup c = some ci) (hsafe : constAllowed .safe ci)
    (hwf : ∀ l ∈ ls, l.WF U) (hlen : ls.length = ci.uvars) :
    ∃ u, Derives t U .safe [] (ci.type.instL ls) (ci.type.instL ls) (.sort u) := by
  by_cases hq1 : c = quotName
  · subst hq1
    have hci := Option.some.inj (hit.symm.trans ht.lookup_quot); subst hci
    match ls with
    | [u] => exact QuotStructTheory.quot_type_formed ht (hwf u List.mem_cons_self)
    | [] | _ :: _ :: _ => cases hlen
  · by_cases hq2 : c = quotMkName
    · subst hq2
      have hci := Option.some.inj (hit.symm.trans ht.lookup_quotMk); subst hci
      match ls with
      | [u] => exact QuotStructTheory.quotMk_type_formed ht (hwf u List.mem_cons_self)
      | [] | _ :: _ :: _ => cases hlen
    · by_cases hq3 : c = quotLiftName
      · subst hq3
        have hci := Option.some.inj (hit.symm.trans ht.lookup_quotLift); subst hci
        match ls with
        | [u, v] =>
          exact QuotStructTheory.quotLift_type_formed ht (hwf u List.mem_cons_self)
            (hwf v (List.mem_cons_of_mem _ List.mem_cons_self))
        | [] | [_] | _ :: _ :: _ :: _ => cases hlen
      · by_cases hq4 : c = quotIndName
        · subst hq4
          have hci := Option.some.inj (hit.symm.trans ht.lookup_quotInd); subst hci
          match ls with
          | [u] => exact QuotStructTheory.quotInd_type_formed ht (hwf u List.mem_cons_self)
          | [] | _ :: _ :: _ => cases hlen
        · cases hnat : natOn with
          | false =>
            subst hnat
            obtain ⟨rank, _, _, hform, _⟩ := ht.ranked
            obtain ⟨u, hu⟩ := hform hit hsafe hwf hlen hq1 hq2 hq3 hq4 (fun h => by cases h)
            exact ⟨u, hu.weakenTheory (belowTheory_grows t rank (rank c))⟩
          | true =>
            subst hnat
            have hgn := ht.grows_nat rfl
            by_cases hn1 : c = natName
            · subst hn1
              have hci := Option.some.inj (hit.symm.trans (hgn.visible.lookup natTheory_lookup_nat)); subst hci
              exact ⟨_, (Derives.sortDF (t := natTheory) (U := U) (safety := .safe) (Γ := [])
                (l := .succ .zero) (l' := .succ .zero) trivial trivial rfl).weakenTheory hgn⟩
            · by_cases hn2 : c = natZeroName
              · subst hn2
                have hci := Option.some.inj (hit.symm.trans (hgn.visible.lookup natTheory_lookup_zero)); subst hci
                exact ⟨_, NatWeakHead.nat_const_typed.weakenTheory hgn⟩
              · by_cases hn3 : c = natSuccName
                · subst hn3
                  have hci := Option.some.inj (hit.symm.trans (hgn.visible.lookup natTheory_lookup_succ)); subst hci
                  exact ⟨_, (Derives.forallEDF NatWeakHead.nat_const_typed
                    NatWeakHead.nat_const_typed).weakenTheory hgn⟩
                · by_cases hn4 : c = natRecName
                  · subst hn4
                    have hci := Option.some.inj (hit.symm.trans (hgn.visible.lookup natTheory_lookup_rec)); subst hci
                    match ls with
                    | [l] =>
                      rw [natRecInfo_type_eq]
                      obtain ⟨u, hu⟩ := natRecType_formed (U := U) (Γ := []) (hwf l List.mem_cons_self)
                      exact ⟨u, hu.weakenTheory hgn⟩
                    | [] | _ :: _ :: _ => cases hlen
                  · obtain ⟨rank, _, _, hform, _⟩ := ht.ranked
                    obtain ⟨u, hu⟩ := hform hit hsafe hwf hlen hq1 hq2 hq3 hq4 (fun _ => ⟨hn1, hn2, hn3, hn4⟩)
                    exact ⟨u, hu.weakenTheory (belowTheory_grows t rank (rank c))⟩

theorem QuotStructTheory.validity (ht : QuotStructTheory natOn t)
    {U : Nat} {Γ : List LocalDecl} {x y A : Expr}
    (h : Derives t U .safe Γ x y A) (hctx : InertCtx t U Γ) :
    ∃ u, Derives t U .safe Γ A A (.sort u) :=
  Derives.validity_of_formed ht.revision ht.closed ht.no_delta (QuotStructTheory.products ht)
    (fun _ _ _ _ hit hsafe hwf hlen => QuotStructTheory.constant_formed ht hit hsafe hwf hlen)
    (fun df U' ls law safe wfl wfr wft wfls len => by
      rcases (ht.equations_iff df).1 law with rfl | ⟨hnat, hnat_eq⟩
      · match ls with
        | [u, v] =>
          exact QuotStructTheory.quotEqn_type_formed ht (wfls u List.mem_cons_self)
            (wfls v (List.mem_cons_of_mem _ List.mem_cons_self))
        | [] | [_] | _ :: _ :: _ :: _ => cases len
      · have hnat_law : natTheory.equations df := natTheory_equations_iff.mpr hnat_eq
        have hnat_der : Derives natTheory U' .safe [] (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) :=
          .extra hnat_law safe wfl wfr wft wfls len
        obtain ⟨u, hu⟩ := natValidity hnat_der .nil
        exact ⟨u, hu.weakenTheory (ht.grows_nat hnat)⟩)
    h hctx

theorem QuotStructTheory.subst_self (ht : QuotStructTheory natOn t)
    {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} {x y T : Expr}
    (h : Derives t U .safe Γ x y T) (S : InertSubstSelf t U Γ₀ σ Γ) :
    Derives t U .safe Γ₀ (esubst σ x) (esubst σ y) (esubst σ T) :=
  Derives.subst_self_of_no_delta ht.revision ht.closed ht.no_delta h S

theorem QuotStructTheory.single_ctor_ctor_const_bot (ht : QuotStructTheory natOn t)
    {tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor ΔC BC m ls}
    (hl : t.visible.lookup tn =
      some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd))
    (hlc : t.visible.lookup ctorNm =
      some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor))
    (hc : QuotConst natOn m ctorNm ls) : m ≤ TShape.bot := by
  have hnq : ctorNm ≠ quotName ∧ ctorNm ≠ quotMkName ∧ ctorNm ≠ quotLiftName := by
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; cases Option.some.inj (hlc.symm.trans ht.lookup_quot)
    · rintro rfl; cases Option.some.inj (hlc.symm.trans ht.lookup_quotMk)
    · rintro rfl; cases Option.some.inj (hlc.symm.trans ht.lookup_quotLift)
  cases natOn with
  | false => exact (QuotExtra.rejects_nonQuot hnq.1 hnq.2.1 hnq.2.2 hc).elim
  | true =>
    rcases hc with hn | hq
    · have hgn := ht.grows_nat rfl
      generalize hcn : ctorNm = cn at hn
      cases hn with
      | natConst _ =>
        rw [hcn] at hlc
        cases Option.some.inj (hlc.symm.trans (hgn.visible.lookup natTheory_lookup_nat))
      | natRec _ _ _ _ =>
        rw [hcn] at hlc
        cases Option.some.inj (hlc.symm.trans (hgn.visible.lookup natTheory_lookup_rec))
      | natZero _ =>
        rw [hcn] at hlc
        have hinj := Option.some.inj (hlc.symm.trans (hgn.visible.lookup natTheory_lookup_zero))
        injection hinj with _ _ _ htn
        subst htn
        cases Option.some.inj (hl.symm.trans (hgn.visible.lookup natTheory_lookup_nat))
      | natSucc _ _ _ =>
        rw [hcn] at hlc
        have hinj := Option.some.inj (hlc.symm.trans (hgn.visible.lookup natTheory_lookup_succ))
        injection hinj with _ _ _ htn
        subst htn
        cases Option.some.inj (hl.symm.trans (hgn.visible.lookup natTheory_lookup_nat))
    · exact (QuotExtra.rejects_nonQuot hnq.1 hnq.2.1 hnq.2.2 hq).elim

end QuotTheoryFormation

/-! ## 2. Finite-shape soundness `quotStruct_QuotLE_sound`, `ShapeModel`, and `HasNatModel` -/

/-- On `OnlyNat` expressions, `QuotLE true` coincides identically with `NatShapeLattice.LE_Interp`. -/
theorem QuotLE.iff_le_interp_of_onlyNat {ρ : Valuation} {m : TShape} {e : Expr} (hne : OnlyNat e) :
    QuotLE true ρ m e ↔ LE_Interp ρ m e := by
  rw [← LE_InterpWith.iff_LE_Interp]
  constructor
  · intro h
    induction h with
    | bot hb => exact .bot hb
    | bvar hb => exact .bvar hb
    | sort hb => exact .sort hb
    | const hc => exact .const ((QuotConst.nat_iff hne).1 hc)
    | app _ _ hb ihf iha => exact .app (ihf hne.1) (iha hne.2) hb
    | lam _ hd _ hle iha ihb => exact .lam (iha hne.1) hd (fun x hx => ihb x hx hne.2) hle
    | forallE _ _ hd _ hle ihb ihb' ihbody =>
      exact .forallE (ihb hne.1) (ihb' hne.1) hd (fun x hx => ihbody x hx hne.2) hle
  · intro h
    induction h with
    | bot hb => exact .bot hb
    | bvar hb => exact .bvar hb
    | sort hb => exact .sort hb
    | const hc => exact .const ((QuotConst.nat_iff hne).2 hc)
    | app _ _ hb ihf iha => exact .app (ihf hne.1) (iha hne.2) hb
    | lam _ hd _ hle iha ihb => exact .lam (iha hne.1) hd (fun x hx => ihb x hx hne.2) hle
    | forallE _ _ hd _ hle ihb ihb' ihbody =>
      exact .forallE (ihb hne.1) (ihb' hne.1) hd (fun x hx => ihbody x hx hne.2) hle

private theorem QuotTyped.of_interpTyped_onlyNat {ρ : Valuation} {m : TShape} {M A : Expr}
    (hM : OnlyNat M) (hA : OnlyNat A) (h : InterpTyped ρ m M A) : QuotTyped true ρ m M A := by
  obtain ⟨m', a, hm', hm'M, haA, ht⟩ := h
  exact ⟨m', a, hm', (QuotLE.iff_le_interp_of_onlyNat hM).2 hm'M,
    (QuotLE.iff_le_interp_of_onlyNat hA).2 haA, ht⟩

private theorem onlyNat_natRecZeroEq_lhs (l : VLevel) : OnlyNat (natRecZeroEq.lhs.instL [l]) := by
  unfold natRecZeroEq; simp [Expr.instL, OnlyNat]
private theorem onlyNat_natRecZeroEq_rhs (l : VLevel) : OnlyNat (natRecZeroEq.rhs.instL [l]) := by
  unfold natRecZeroEq; simp [Expr.instL, OnlyNat]
private theorem onlyNat_natRecZeroEq_type (l : VLevel) : OnlyNat (natRecZeroEq.type.instL [l]) := by
  unfold natRecZeroEq; simp [Expr.instL, OnlyNat]
private theorem onlyNat_natRecSuccEq_lhs (l : VLevel) : OnlyNat (natRecSuccEq.lhs.instL [l]) := by
  unfold natRecSuccEq; simp [Expr.instL, OnlyNat]
private theorem onlyNat_natRecSuccEq_rhs (l : VLevel) : OnlyNat (natRecSuccEq.rhs.instL [l]) := by
  unfold natRecSuccEq; simp [Expr.instL, OnlyNat]
private theorem onlyNat_natRecSuccEq_type (l : VLevel) : OnlyNat (natRecSuccEq.type.instL [l]) := by
  unfold natRecSuccEq; simp [Expr.instL, OnlyNat]
private theorem onlyNat_natRecType (l : VLevel) : OnlyNat (natRecType.instL [l]) := by
  unfold natRecType; simp [Expr.instL, OnlyNat]

/-- Main pure-`Spec` finite-shape soundness theorem for every `QuotStructTheory natOn t`
over `QuotLE natOn` (plugs directly into `UniverseObservation.Model (QuotLE natOn)`). -/
public theorem quotStruct_QuotLE_sound {natOn : Bool} {t : Theory} (ht : QuotStructTheory natOn t)
    {U : Nat} {Γ : List LocalDecl} {M N A : Expr}
    (h : Derives t U .safe Γ M N A)
    (hΓ : ∀ d ∈ Γ, LocalDecl.LevelWF U d)
    {ρ : Valuation} (W : QuotFits natOn Γ ρ) :
    (∀ {m : TShape}, QuotLE natOn ρ m (stripExpr Γ M) ↔ QuotLE natOn ρ m (stripExpr Γ N)) ∧
    (∀ {m : TShape}, QuotLE natOn ρ m (stripExpr Γ M) →
      QuotTyped natOn ρ m (stripExpr Γ M) (stripExpr Γ A)) := by
  obtain ⟨rank, bound, hb, _, hprop⟩ := ht.ranked
  refine LE_InterpWith.sound_of_ranked ht.revision ht.closed ht.no_delta
    QuotConst.mono QuotConst.compat_join rank bound hb ?_ ?_ ?_ hprop h hΓ W
  · -- `hConst`
    intro U' Γ' c ci ls₁ ls₂ ρ' hit_t _ _ _ _ len heqs
    have hcl_ci : (ci.type.instL ls₁).ClosedN 0 := (ht.closed.type_closed hit_t).instL ls₁
    by_cases hq1 : c = quotName
    · subst hq1
      have hci := Option.some.inj (hit_t.symm.trans ht.lookup_quot); subst hci
      cases ls₁ with
      | nil => cases len
      | cons u₁ r₁ =>
        cases r₁ with
        | cons _ _ => cases len
        | nil =>
          cases ls₂ with
          | nil => cases heqs
          | cons u₂ r₂ =>
            cases r₂ with
            | cons _ _ => cases heqs with | cons _ h' => cases h'
            | nil =>
              cases heqs with | cons hu _ =>
              dsimp only [ConstInfo.type] at hcl_ci ⊢
              have hstrip : stripExpr Γ' ((Revision.quotientType .v438).instL [u₁]) =
                  (Revision.quotientType .v438).instL [u₁] := by
                rw [stripExpr_closed hcl_ci]; unfold Revision.quotientType; rfl
              rw [hstrip]
              refine ⟨fun {m} => ⟨fun hm => ?_, fun hm => ?_⟩, fun {m} hm => ?_⟩
              · cases hm with
                | bot hb => exact .bot hb
                | const hc =>
                  exact .const ((QuotConst.quot_iff (Or.inl rfl)).2
                    ((QuotExtra.quot_congr hu).1 ((QuotConst.quot_iff (Or.inl rfl)).1 hc)))
              · cases hm with
                | bot hb => exact .bot hb
                | const hc =>
                  exact .const ((QuotConst.quot_iff (Or.inl rfl)).2
                    ((QuotExtra.quot_congr hu).2 ((QuotConst.quot_iff (Or.inl rfl)).1 hc)))
              · cases hm with
                | bot hb => exact InterpTypedWith.bot hb
                | const hc =>
                  have hc' := (QuotConst.quot_iff (Or.inl rfl)).1 hc
                  generalize hcn : quotName = cn at hc'
                  cases hc' with
                  | quot hm' ht' ha' hf' =>
                    exact ⟨_, _, hm',
                      .const ((QuotConst.quot_iff (Or.inl rfl)).2 (.quot (TShape.le_refl _) ht' ha' hf')),
                      (LE_InterpWith.closed_iff hcl_ci).1 ha'.to_quotBaseLE.to_quotLE, ht'⟩
                  | quotMk _ _ _ _ => simp [quotName, quotMkName] at hcn
    · by_cases hq2 : c = quotMkName
      · subst hq2
        have hci := Option.some.inj (hit_t.symm.trans ht.lookup_quotMk); subst hci
        cases ls₁ with
        | nil => cases len
        | cons u₁ r₁ =>
          cases r₁ with
          | cons _ _ => cases len
          | nil =>
            cases ls₂ with
            | nil => cases heqs
            | cons u₂ r₂ =>
              cases r₂ with
              | cons _ _ => cases heqs with | cons _ h' => cases h'
              | nil =>
                cases heqs with | cons hu _ =>
                dsimp only [ConstInfo.type] at hcl_ci ⊢
                have hstrip : stripExpr Γ' (canonicalQuotMkType.instL [u₁]) =
                    canonicalQuotMkType.instL [u₁] := by
                  rw [stripExpr_closed hcl_ci]; unfold canonicalQuotMkType; rfl
                rw [hstrip]
                refine ⟨fun {m} => ⟨fun hm => ?_, fun hm => ?_⟩, fun {m} hm => ?_⟩
                · cases hm with
                  | bot hb => exact .bot hb
                  | const hc =>
                    exact .const ((QuotConst.quot_iff (Or.inr (Or.inl rfl))).2
                      ((QuotExtra.quotMk_congr hu).1 ((QuotConst.quot_iff (Or.inr (Or.inl rfl))).1 hc)))
                · cases hm with
                  | bot hb => exact .bot hb
                  | const hc =>
                    exact .const ((QuotConst.quot_iff (Or.inr (Or.inl rfl))).2
                      ((QuotExtra.quotMk_congr hu).2 ((QuotConst.quot_iff (Or.inr (Or.inl rfl))).1 hc)))
                · cases hm with
                  | bot hb => exact InterpTypedWith.bot hb
                  | const hc =>
                    have hc' := (QuotConst.quot_iff (Or.inr (Or.inl rfl))).1 hc
                    generalize hcn : quotMkName = cn at hc'
                    cases hc' with
                    | quotMk hm' ht' ha' hf' =>
                      exact ⟨_, _, hm',
                        .const ((QuotConst.quot_iff (Or.inr (Or.inl rfl))).2 (.quotMk (TShape.le_refl _) ht' ha' hf')),
                        (LE_InterpWith.closed_iff hcl_ci).1 ha'.to_quotLE, ht'⟩
                    | quot _ _ _ _ => simp [quotName, quotMkName] at hcn
      · by_cases hq3 : c = quotLiftName
        · subst hq3
          have hci := Option.some.inj (hit_t.symm.trans ht.lookup_quotLift); subst hci
          cases ls₁ with
          | nil => cases len
          | cons u₁ r₁ =>
            cases r₁ with
            | nil => cases len
            | cons v₁ r₂ =>
              cases r₂ with
              | cons _ _ => cases len
              | nil =>
                cases ls₂ with
                | nil => cases heqs
                | cons u₂ r₁' =>
                  cases r₁' with
                  | nil => cases heqs with | cons _ h' => cases h'
                  | cons v₂ r₂' =>
                    cases r₂' with
                    | cons _ _ => cases heqs with | cons _ h' => cases h' with | cons _ h'' => cases h''
                    | nil =>
                      cases heqs with | cons hu htail => cases htail with | cons hv _ =>
                      dsimp only [ConstInfo.type] at hcl_ci ⊢
                      have hstrip : stripExpr Γ' (canonicalQuotLiftType.instL [u₁, v₁]) =
                          canonicalQuotLiftType.instL [u₁, v₁] := by
                        rw [stripExpr_closed hcl_ci]; unfold canonicalQuotLiftType; rfl
                      rw [hstrip]
                      refine ⟨fun {m} => ⟨fun hm => ?_, fun hm => ?_⟩, fun {m} hm => ?_⟩
                      · cases hm with
                        | bot hb => exact .bot hb
                        | const hc =>
                          exact .const ((QuotConst.quot_iff (Or.inr (Or.inr rfl))).2
                            ((QuotExtra.quotLift_congr hu hv).1 ((QuotConst.quot_iff (Or.inr (Or.inr rfl))).1 hc)))
                      · cases hm with
                        | bot hb => exact .bot hb
                        | const hc =>
                          exact .const ((QuotConst.quot_iff (Or.inr (Or.inr rfl))).2
                            ((QuotExtra.quotLift_congr hu hv).2 ((QuotConst.quot_iff (Or.inr (Or.inr rfl))).1 hc)))
                      · cases hm with
                        | bot hb => exact InterpTypedWith.bot hb
                        | const hc =>
                          have hc' := (QuotConst.quot_iff (Or.inr (Or.inr rfl))).1 hc
                          generalize hcn : quotLiftName = cn at hc'
                          cases hc' with
                          | quotLift hm' ht' ha' hf' =>
                            exact ⟨_, _, hm',
                              .const ((QuotConst.quot_iff (Or.inr (Or.inr rfl))).2 (.quotLift (TShape.le_refl _) ht' ha' hf')),
                              (LE_InterpWith.closed_iff hcl_ci).1 ha'.to_quotLE, ht'⟩
        · cases hnat : natOn with
          | false =>
            subst hnat
            have hbot_c : ∀ {ls₀ m}, QuotLE false ρ' m (.const c ls₀) → m ≤ TShape.bot := fun hm => by
              cases hm with
              | bot hb => exact hb
              | const hc => exact (QuotExtra.rejects_nonQuot hq1 hq2 hq3 hc).elim
            exact ⟨fun {_} => ⟨fun hm => .bot (hbot_c hm), fun hm => .bot (hbot_c hm)⟩,
              fun hm => InterpTypedWith.bot (hbot_c hm)⟩
          | true =>
            subst hnat
            have hgn := ht.grows_nat rfl
            by_cases hn1 : c = natName
            · subst hn1
              have hci := Option.some.inj (hit_t.symm.trans (hgn.visible.lookup natTheory_lookup_nat)); subst hci
              cases ls₁ with
              | cons _ _ => cases len
              | nil =>
                cases ls₂ with
                | cons _ _ => cases heqs
                | nil =>
                  have hty_eq : stripExpr Γ' (natInductInfo.type.instL []) = .sort (.succ .zero) := rfl
                  rw [hty_eq]
                  refine ⟨fun {_} => Iff.rfl, fun hm => ?_⟩
                  have hm_nat := (QuotLE.iff_le_interp_of_onlyNat (e := .const natName []) (Or.inl rfl)).1 hm
                  refine ⟨TShape.nat, TShape.type, LE_InterpGen.natConst_le hm_nat,
                    .const ((QuotConst.nat_iff (Or.inl rfl)).2 (.natConst (TShape.le_refl _))), ?_,
                    TShape.HasType.nat_type⟩
                  have hsucc : vlevelNonZero (.succ .zero) = true := vlevelNonZero_succ .zero
                  exact .sort (by rw [hsucc]; exact TShape.le_refl _)
            · by_cases hn2 : c = natZeroName
              · subst hn2
                have hci := Option.some.inj (hit_t.symm.trans (hgn.visible.lookup natTheory_lookup_zero)); subst hci
                cases ls₁ with
                | cons _ _ => cases len
                | nil =>
                  cases ls₂ with
                  | cons _ _ => cases heqs
                  | nil =>
                    have hty_eq : stripExpr Γ' (natZeroInfo.type.instL []) = .const natName [] := rfl
                    rw [hty_eq]
                    refine ⟨fun {_} => Iff.rfl, fun hm => ?_⟩
                    have hm_z := (QuotLE.iff_le_interp_of_onlyNat (e := .const natZeroName []) (Or.inr (Or.inl rfl))).1 hm
                    exact ⟨TShape.zero, TShape.nat, LE_InterpGen.natZero_le hm_z,
                      .const ((QuotConst.nat_iff (Or.inr (Or.inl rfl))).2 (.natZero (TShape.le_refl _))),
                      .const ((QuotConst.nat_iff (Or.inl rfl)).2 (.natConst (TShape.le_refl _))),
                      TShape.HasType.zero_nat⟩
              · by_cases hn3 : c = natSuccName
                · subst hn3
                  have hci := Option.some.inj (hit_t.symm.trans (hgn.visible.lookup natTheory_lookup_succ)); subst hci
                  cases ls₁ with
                  | cons _ _ => cases len
                  | nil =>
                    cases ls₂ with
                    | cons _ _ => cases heqs
                    | nil =>
                      have hty_eq : stripExpr Γ' (natSuccInfo.type.instL []) =
                          .forallE (.const natName []) (.const natName []) := rfl
                      rw [hty_eq]
                      refine ⟨fun {_} => Iff.rfl, fun hm => ?_⟩
                      exact QuotTyped.of_interpTyped_onlyNat (Or.inr (Or.inr (Or.inl rfl)))
                        ⟨Or.inl rfl, Or.inl rfl⟩
                        (natSucc_interp_typed ((QuotLE.iff_le_interp_of_onlyNat (e := .const natSuccName [])
                          (Or.inr (Or.inr (Or.inl rfl)))).1 hm))
                · by_cases hn4 : c = natRecName
                  · subst hn4
                    have hci := Option.some.inj (hit_t.symm.trans (hgn.visible.lookup natTheory_lookup_rec)); subst hci
                    cases ls₁ with
                    | nil => cases len
                    | cons l₁ r₁ =>
                      cases r₁ with
                      | cons _ _ => cases len
                      | nil =>
                        cases ls₂ with
                        | nil => cases heqs
                        | cons l₂ r₂ =>
                          cases r₂ with
                          | cons _ _ => cases heqs with | cons _ h' => cases h'
                          | nil =>
                            cases heqs with | cons hl _ =>
                            rw [natRecInfo_type_eq] at hcl_ci ⊢
                            have hstrip : stripExpr Γ' (natRecType.instL [l₁]) = natRecType.instL [l₁] := by
                              rw [stripExpr_closed hcl_ci]; unfold natRecType; rfl
                            rw [hstrip]
                            refine ⟨fun {m} => ⟨fun hm => ?_, fun hm => ?_⟩, fun {m} hm => ?_⟩
                            · cases hm with
                              | bot hb => exact .bot hb
                              | const hc =>
                                have hc' := (QuotConst.nat_iff (Or.inr (Or.inr (Or.inr rfl)))).1 hc
                                generalize hcn : natRecName = cn at hc'
                                cases hc' with
                                | natRec hm' ht' hr hf =>
                                  exact .const ((QuotConst.nat_iff (Or.inr (Or.inr (Or.inr rfl)))).2
                                    (.natRec hm' ht' ((LE_Interp0.natRecType_congr hl).1 hr) hf))
                            · cases hm with
                              | bot hb => exact .bot hb
                              | const hc =>
                                have hc' := (QuotConst.nat_iff (Or.inr (Or.inr (Or.inr rfl)))).1 hc
                                generalize hcn : natRecName = cn at hc'
                                cases hc' with
                                | natRec hm' ht' hr hf =>
                                  exact .const ((QuotConst.nat_iff (Or.inr (Or.inr (Or.inr rfl)))).2
                                    (.natRec hm' ht' ((LE_Interp0.natRecType_congr hl).2 hr) hf))
                            · cases hm with
                              | bot hb => exact InterpTypedWith.bot hb
                              | const hc =>
                                have hc' := (QuotConst.nat_iff (Or.inr (Or.inr (Or.inr rfl)))).1 hc
                                generalize hcn : natRecName = cn at hc'
                                cases hc' with
                                | natRec hm' ht' hr hf =>
                                  exact ⟨_, _, hm',
                                    .const ((QuotConst.nat_iff (Or.inr (Or.inr (Or.inr rfl)))).2
                                      (.natRec (TShape.le_refl _) ht' hr hf)),
                                    (QuotLE.iff_le_interp_of_onlyNat (onlyNat_natRecType l₁)).2
                                      ((LE_InterpGen.closed_iff hcl_ci).1 (LE_Interp0.toFull hr)), ht'⟩
                  · have hbot_c : ∀ {ls₀ m}, QuotLE true ρ' m (.const c ls₀) → m ≤ TShape.bot := fun hm => by
                      cases hm with
                      | bot hb => exact hb
                      | const hc =>
                        rcases hc with hn | hq
                        · cases hn with
                          | natConst _ => exact absurd rfl hn1
                          | natZero _ => exact absurd rfl hn2
                          | natSucc _ _ _ => exact absurd rfl hn3
                          | natRec _ _ _ _ => exact absurd rfl hn4
                        · exact (QuotExtra.rejects_nonQuot hq1 hq2 hq3 hq).elim
                    exact ⟨fun {_} => ⟨fun hm => .bot (hbot_c hm), fun hm => .bot (hbot_c hm)⟩,
                      fun hm => InterpTypedWith.bot (hbot_c hm)⟩
  · -- `hExtra`
    intro U' Γ' df ls ρ' law_t _ _ _ _ _ len
    obtain ⟨cl, cr, ct⟩ := ht.closed.eqn_closed law_t
    rcases (ht.equations_iff df).1 law_t with rfl | ⟨hnat, rfl | rfl⟩
    · match ls with
      | [u, v] =>
        have h1 : stripExpr Γ' (quotEqn.lhs.instL [u, v]) = quotEqn.lhs.instL [u, v] := by
          rw [stripExpr_closed (cl.instL _)]; unfold quotEqn quotTel quotLiftRedex Expr.lamTel; rfl
        have h2 : stripExpr Γ' (quotEqn.rhs.instL [u, v]) = quotEqn.rhs.instL [u, v] := by
          rw [stripExpr_closed (cr.instL _)]; unfold quotEqn quotTel Expr.lamTel; rfl
        have h3 : stripExpr Γ' (quotEqn.type.instL [u, v]) = quotEqn.type.instL [u, v] := by
          rw [stripExpr_closed (ct.instL _)]; unfold quotEqn quotTel Expr.forallTel; rfl
        rw [h1, h2, h3]
        exact ⟨fun {_} => quotEqn_sound.1, fun hm => quotEqn_sound.2 hm⟩
      | [] | [_] | _ :: _ :: _ :: _ => cases len
    · subst hnat
      match ls with
      | [l] =>
        have h1 : stripExpr Γ' (natRecZeroEq.lhs.instL [l]) = natRecZeroEq.lhs.instL [l] := by
          rw [stripExpr_closed (cl.instL _)]; unfold natRecZeroEq; rfl
        have h2 : stripExpr Γ' (natRecZeroEq.rhs.instL [l]) = natRecZeroEq.rhs.instL [l] := by
          rw [stripExpr_closed (cr.instL _)]; unfold natRecZeroEq; rfl
        have h3 : stripExpr Γ' (natRecZeroEq.type.instL [l]) = natRecZeroEq.type.instL [l] := by
          rw [stripExpr_closed (ct.instL _)]; unfold natRecZeroEq; rfl
        rw [h1, h2, h3]
        refine ⟨fun {m} =>
          (QuotLE.iff_le_interp_of_onlyNat (onlyNat_natRecZeroEq_lhs l)).trans
            (natRecZeroEq_sound.1.trans (QuotLE.iff_le_interp_of_onlyNat (onlyNat_natRecZeroEq_rhs l)).symm),
          fun {m} hm => QuotTyped.of_interpTyped_onlyNat (onlyNat_natRecZeroEq_lhs l)
            (onlyNat_natRecZeroEq_type l)
            (natRecZeroEq_sound.2 ((QuotLE.iff_le_interp_of_onlyNat (onlyNat_natRecZeroEq_lhs l)).1 hm))⟩
      | [] | _ :: _ :: _ => cases len
    · subst hnat
      match ls with
      | [l] =>
        have h1 : stripExpr Γ' (natRecSuccEq.lhs.instL [l]) = natRecSuccEq.lhs.instL [l] := by
          rw [stripExpr_closed (cl.instL _)]; unfold natRecSuccEq; rfl
        have h2 : stripExpr Γ' (natRecSuccEq.rhs.instL [l]) = natRecSuccEq.rhs.instL [l] := by
          rw [stripExpr_closed (cr.instL _)]; unfold natRecSuccEq; rfl
        have h3 : stripExpr Γ' (natRecSuccEq.type.instL [l]) = natRecSuccEq.type.instL [l] := by
          rw [stripExpr_closed (ct.instL _)]; unfold natRecSuccEq; rfl
        rw [h1, h2, h3]
        refine ⟨fun {m} =>
          (QuotLE.iff_le_interp_of_onlyNat (onlyNat_natRecSuccEq_lhs l)).trans
            (natRecSuccEq_sound.1.trans (QuotLE.iff_le_interp_of_onlyNat (onlyNat_natRecSuccEq_rhs l)).symm),
          fun {m} hm => QuotTyped.of_interpTyped_onlyNat (onlyNat_natRecSuccEq_lhs l)
            (onlyNat_natRecSuccEq_type l)
            (natRecSuccEq_sound.2 ((QuotLE.iff_le_interp_of_onlyNat (onlyNat_natRecSuccEq_lhs l)).1 hm))⟩
      | [] | _ :: _ :: _ => cases len
  · -- `hSingleCtorBot`
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl hlc
    exact ⟨fun _ _ hc => ht.single_ctor_const_bot hl hc,
      fun _ _ hc => QuotStructTheory.single_ctor_ctor_const_bot ht hl hlc hc⟩

/-- Every well-formed `InertCtx t U Γ` over a `QuotStructTheory natOn t` is fitted
by `Valuation.nil` under `QuotFits natOn`. -/
public theorem quotStruct_ctx_fits {natOn : Bool} {t : Theory} (ht : QuotStructTheory natOn t)
    {U : Nat} {Γ : List LocalDecl} (hctx : InertCtx t U Γ) :
    QuotFits natOn Γ Valuation.nil :=
  LE_InterpWith.ctx_fits_of_sound ht.closed
    (fun h hΓ W _ hm => (quotStruct_QuotLE_sound ht h hΓ W).2 hm) hctx

private theorem inertCtx_to_safeCtx {t : Theory} {U : Nat} {Γ : List LocalDecl}
    (h : InertCtx t U Γ) : SafeCtx t U Γ := by
  induction h with
  | nil => exact .nil
  | cdecl _ hA ih => exact .cdecl ih hA
  | ldecl _ hA hv ih => exact .ldecl ih hA hv

private theorem safeCtx_to_inertCtx {t : Theory} {U : Nat} {Γ : List LocalDecl}
    (h : SafeCtx t U Γ) : InertCtx t U Γ := by
  induction h with
  | nil => exact .nil
  | cdecl _ hA ih => exact .cdecl ih hA
  | ldecl _ hA hv ih => exact .ldecl ih hA hv

/-- Every `QuotStructTheory natOn t` instantiates `ShapeModel (QuotConst natOn) true t`. -/
theorem QuotStructTheory.shapeModel {natOn : Bool} {t : Theory} (ht : QuotStructTheory natOn t) :
    ShapeModel (QuotConst natOn) true t where
  revision := ht.revision
  closed := ht.closed
  no_delta := ht.no_delta
  validity h hctx := QuotStructTheory.validity ht h (safeCtx_to_inertCtx hctx)
  subst_self h S := QuotStructTheory.subst_self ht h ⟨S.bvar, S.bvarZeta⟩
  const_mono _ _ _ _ hle hc := QuotConst.mono hle hc
  const_join _ _ _ _ h1 h2 := QuotConst.compat_join h1 h2
  le_sound h hctx hfits :=
    quotStruct_QuotLE_sound ht h (InertCtx.levelScope_of_closed ht.closed (safeCtx_to_inertCtx hctx)) hfits

/-- Every `LargeNatQuotPropStructTheory t` (`natOn = true`) instantiates
`HasNatModel (QuotConst true) true t`. -/
theorem QuotStructTheory.hasNatModel {t : Theory} (ht : LargeNatQuotPropStructTheory t) :
    HasNatModel (QuotConst true) true t where
  toShapeModel := QuotStructTheory.shapeModel ht
  grows_nat := ht.grows_nat rfl
  nat_const_iff h := QuotConst.nat_iff h

/-! ## 3. Closed adequacy of `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, and `quotEqn` -/

private theorem lift_liftN11 (e : Expr) :
    (e.liftN 1 0).liftN 1 1 = (e.liftN 1 0).liftN 1 0 := by
  rw [Expr.liftN_liftN_merge e 1 1 0 1 (Nat.zero_le _) (Nat.le_refl _),
    Expr.liftN_liftN_merge e 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _)]

section CoreLRHelpers

variable {natOn : Bool} {t : Theory}

/-- Rebound `DefEq` across arbitrary ranks and compatible type shapes. -/
private theorem defEq_rebound (hclosed : EnvClosed t.visible t.equations)
    {U n₁ n₂ : Nat} {Γ₀ : List LocalDecl} {M N A : Expr}
    {m₁ a₁ : WShape n₁} {m₂ a₂ : WShape n₂}
    (hm₁ : m₁.HasType a₁) (hm₂ : m₂.HasType a₂)
    (hle_m : m₂.T ≤ m₁.T) (hc : a₁.T.Compat a₂.T)
    (hTy₁ : (GenLR t true hclosed U Γ₀).TyDefEq A A a₁)
    (hTy₂ : (GenLR t true hclosed U Γ₀).TyDefEq A A a₂)
    (h : (GenLR t true hclosed U Γ₀).DefEq M N A m₁ a₁) :
    (GenLR t true hclosed U Γ₀).DefEq M N A m₂ a₂ := by
  let K := max n₁ n₂
  have h1 : n₁ ≤ K := Nat.le_max_left n₁ n₂
  have h2 : n₂ ≤ K := Nat.le_max_right n₁ n₂
  have hm₁K : (m₁.lift K h1).HasType (a₁.lift K h1) := (WShape.HasType.lift_iff h1).2 hm₁
  have hm₂K : (m₂.lift K h2).HasType (a₂.lift K h2) := (WShape.HasType.lift_iff h2).2 hm₂
  have hleK : m₂.lift K h2 ≤ m₁.lift K h1 := (TShape.LE.def h2 h1).1 hle_m
  have hcK : (a₁.lift K h1).Compat (a₂.lift K h2) := (TShape.Compat.def h1 h2).1 hc
  let aJ : WShape K := (a₁.lift K h1).join (a₂.lift K h2) hcK
  have hj1 : a₁.lift K h1 ≤ aJ := WShape.join_le_l hcK
  have hj2 : a₂.lift K h2 ≤ aJ := WShape.join_le_r hcK
  have hta₁ : (a₁.lift K h1).HasType WShape.type := by
    simpa [WShape.type] using (WShape.HasType.lift_iff h1).2 hm₁.isType
  have hta₂ : (a₂.lift K h2).HasType WShape.type := by
    simpa [WShape.type] using (WShape.HasType.lift_iff h2).2 hm₂.isType
  have haJ_ty : aJ.HasType WShape.type := by
    have hJ := hta₁.join hcK (WShape.compat_refl _) hta₂
    rwa [WShape.sort_join_sort] at hJ
  have hTyJ : (GenLR t true hclosed U Γ₀).TyDefEq A A aJ :=
    (GenLR t true hclosed U Γ₀).join_ty hcK hta₁ hta₂
      ((GenLR.TyDefEq.lift hclosed h1 hm₁.isType).2 hTy₁)
      ((GenLR.TyDefEq.lift hclosed h2 hm₂.isType).2 hTy₂)
  exact (GenLR.DefEq.lift hclosed h2 hm₂).1 <|
    (GenLR t true hclosed U Γ₀).mono_r_2 hj2 hm₂K haJ_ty <|
    (GenLR t true hclosed U Γ₀).mono_l hleK (WShape.HasType.mono_r hj2 haJ_ty hm₂K)
      (WShape.HasType.mono_r hj1 haJ_ty hm₁K) <|
    (GenLR t true hclosed U Γ₀).mono_r_1 hj1 hm₁K (WShape.HasType.mono_r hj1 haJ_ty hm₁K) hTyJ <|
    (GenLR.DefEq.lift hclosed h1 hm₁).2 h

/-- Extract `TyDefEq M N b` at any rank `n₂` from `DefEq M N (.sort u) m a` at any rank `n₁`. -/
private theorem tyDefEq_of_sort_rebound (hclosed : EnvClosed t.visible t.equations)
    {U n₁ n₂ : Nat} {Γ₀ : List LocalDecl} {M N : Expr} {u : VLevel}
    {m a : WShape n₁} {b : WShape n₂}
    (hm : m.HasType a) (hSort : a.T ≤ TShape.sort (vlevelNonZero u))
    (hb_le : b.T ≤ m.T) (hb_ty : b.HasType WShape.type)
    (h : (GenLR t true hclosed U Γ₀).DefEq M N (.sort u) m a) :
    (GenLR t true hclosed U Γ₀).TyDefEq M N b := by
  let K := max n₁ n₂
  have h1 : n₁ ≤ K := Nat.le_max_left n₁ n₂
  have h2 : n₂ ≤ K := Nat.le_max_right n₁ n₂
  have hmK : (m.lift K h1).HasType (a.lift K h1) := (WShape.HasType.lift_iff h1).2 hm
  have haK : a.lift K h1 ≤ WShape.sort (vlevelNonZero u) := by
    have h0 := (TShape.LE.def h1 (Nat.zero_le K)).1 hSort
    dsimp only [TShape.sort, WShape.T] at h0
    rwa [WShape.lift_sort] at h0
  exact GenLR.toValTy_le hclosed h2 (TShape.le_trans hb_le (TShape.lift_eqv h1).1)
    hb_ty haK hmK ((GenLR.DefEq.lift hclosed h1 hm).2 h)

variable [hMod : ShapeModel (QuotConst natOn) true t]

/-- Single-binder peeling combinator for `DefEq M N (.forallE A B) m a`. -/
private theorem defEq_lam_step
    {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    {A_syn B_syn A B M N : Expr} {u v : VLevel} {m a : WShape n}
    (hA_der : Der t U Γ₀ A A (.sort u))
    (hB_der : Der t U (.cdecl A :: Γ₀) B B (.sort v))
    (hA_le : LE_InterpWith (QuotConst natOn) ρ a.T (.forallE A_syn B_syn))
    (hmem : m.HasType a)
    (hdom : ∀ {k} {d : WShape k}, LE_InterpWith (QuotConst natOn) ρ d.T A_syn →
      d.HasType WShape.type → (GenLR t true hMod.closed U Γ₀).TyDefEq A A d)
    (hcod : ∀ {k} {d p c : WShape k} {x y : Expr},
      LE_InterpWith (QuotConst natOn) ρ d.T A_syn → p.HasType d → Der t U Γ₀ x y A →
      (GenLR t true hMod.closed U Γ₀).DefEq x y A p d →
      LE_InterpWith (QuotConst natOn) (ρ.push p.T) c.T B_syn → c.HasType WShape.type →
      (GenLR t true hMod.closed U Γ₀).TyDefEq (B.inst x) (B.inst y) c)
    (hself : ∀ {k} {d p : WShape k} {g : WShapeFun k} {hnz : ShapeFun.NonZero g.1}
      {f : WShapeFun k} {x y : Expr},
      m.T = (WShape.lam g hnz).T →
      LE_InterpWith (QuotConst natOn) ρ d.T A_syn → p.HasType d → Der t U Γ₀ x y A →
      (GenLR t true hMod.closed U Γ₀).DefEq x y A p d →
      LE_InterpWith (QuotConst natOn) (ρ.push p.T) (f.app p).T B_syn →
      (g.app p).HasType (f.app p) →
      (GenLR t true hMod.closed U Γ₀).DefEq (.app M x) (.app M y) (B.inst x) (g.app p) (f.app p) ∧
      (GenLR t true hMod.closed U Γ₀).DefEq (.app N x) (.app N y) (B.inst x) (g.app p) (f.app p))
    (hcross : ∀ {k} {d p : WShape k} {g : WShapeFun k} {hnz : ShapeFun.NonZero g.1}
      {f : WShapeFun k} {x : Expr},
      m.T = (WShape.lam g hnz).T →
      LE_InterpWith (QuotConst natOn) ρ d.T A_syn → p.HasType d → Der t U Γ₀ x x A →
      (GenLR t true hMod.closed U Γ₀).DefEq x x A p d →
      LE_InterpWith (QuotConst natOn) (ρ.push p.T) (f.app p).T B_syn →
      (g.app p).HasType (f.app p) →
      (GenLR t true hMod.closed U Γ₀).DefEq (.app M x) (.app N x) (B.inst x) (g.app p) (f.app p)) :
    (GenLR t true hMod.closed U Γ₀).DefEq M N (.forallE A B) m a := by
  cases n with
  | zero =>
    have hbot : a = WShape.bot := LE_InterpWith.forallE_shape_cases0 hA_le
    subst hbot; trivial
  | succ k =>
    rcases LE_InterpWith.forallE_shape_casesS hA_le hmem.isType with rfl | ⟨d, f, rfl, htpi⟩
    · trivial
    · rcases WShape.HasType.forallE_inv hmem with rfl | ⟨g, hnz, rfl, htm⟩
      · trivial
      · have hd_le : LE_InterpWith (QuotConst natOn) ρ d.T A_syn :=
          (LE_InterpWith.forallE_inv QuotConst.mono hA_le).1
        have hPi : GenLRS.PiDefEq (GenLR t true hMod.closed U Γ₀) A B B d f := by
          refine ⟨fun {x y p} hp hxy hLR => ?_, fun {x p} hp hx hLR => ?_⟩
          · have hfc := (LE_InterpWith.forallE_inv' QuotConst.mono hA_le).2 p
            have h1 := hcod hd_le hp hxy hLR hfc (WShape.HasTypePi.app htpi p).toType
            exact ⟨h1, h1⟩
          · have hfc := (LE_InterpWith.forallE_inv' QuotConst.mono hA_le).2 p
            exact hcod hd_le hp hx hLR hfc (WShape.HasTypePi.app htpi p).toType
        exact GenLRS.defEq_lam_intro ⟨A, B, u, v, .rfl, .same, hA_der,
          hdom hd_le (WShape.HasTypePi.isType_dom htpi), hB_der, hPi,
          fun {x y p} hp hxy hLR => hself rfl hd_le hp hxy hLR
            ((LE_InterpWith.forallE_inv' QuotConst.mono hA_le).2 p) (WShape.HasTypeLam.app htm p),
          fun {x p} hp hx hLR => hcross rfl hd_le hp hx hLR
            ((LE_InterpWith.forallE_inv' QuotConst.mono hA_le).2 p) (WShape.HasTypeLam.app htm p)⟩

/-- Apply a non-dependent arrow `f₁ ≡ f₂ : Dom → Cod` in `GenLR t true` and rebound to `(m_out, a_out)`. -/
private theorem defEq_arrow_app {U nf nx nout : Nat} {Γ₀ : List LocalDecl} {ρf : Valuation}
    {Dom_syn Cod_syn Dom Cod f₁ f₂ x₁ x₂ : Expr} {uDom uCod : TShape}
    {mf af : WShape nf} {mx ax : WShape nx} {m_out a_out : WShape nout}
    (hf_ty : mf.HasType af)
    (haf : LE_InterpWith (QuotConst natOn) ρf af.T (.forallE Dom_syn Cod_syn))
    (hdom_ub : ∀ {d : TShape}, LE_InterpWith (QuotConst natOn) ρf d Dom_syn → d ≤ uDom)
    (hcod_ub : ∀ {p c : TShape}, LE_InterpWith (QuotConst natOn) (ρf.push p) c Cod_syn → c ≤ uCod)
    (hLR_f : (GenLR t true hMod.closed U Γ₀).DefEq f₁ f₂ (.forallE Dom Cod.lift) mf af)
    (hDom_ty : ∀ {k} {d : WShape k}, d.T ≤ uDom → d.HasType WShape.type →
      (GenLR t true hMod.closed U Γ₀).TyDefEq Dom Dom d)
    (hCod_ty : ∀ {k} {c : WShape k}, c.T ≤ uCod → c.HasType WShape.type →
      (GenLR t true hMod.closed U Γ₀).TyDefEq Cod Cod c)
    (hxy : Der t U Γ₀ x₁ x₂ Dom)
    (hmx_ty : mx.HasType ax) (hax_le : ax.T ≤ uDom)
    (hLR_x : (GenLR t true hMod.closed U Γ₀).DefEq x₁ x₂ Dom mx ax)
    (hm_out : m_out.HasType a_out)
    (hm_le : m_out.T ≤ TShape.app mf.T mx.T) (ha_le : a_out.T ≤ uCod) :
    (GenLR t true hMod.closed U Γ₀).DefEq (.app f₁ x₁) (.app f₂ x₂) Cod m_out a_out := by
  by_cases hmb : m_out = WShape.bot
  · subst hmb; exact (GenLR t true hMod.closed U Γ₀).bot hm_out.isType
  · have hnbot : ¬ TShape.app mf.T mx.T ≤ TShape.bot := fun hb =>
      hmb (TShape.le_bot.1 (TShape.le_trans hm_le hb))
    have hmf_nbot : mf ≠ WShape.bot := fun hb => hnbot (by
      subst hb
      have h := TShape.app_mono (TShape.le_bot.2 rfl : (WShape.bot (n := nf)).T ≤ TShape.bot) (TShape.le_refl mx.T)
      rwa [TShape.app_bot_l] at h)
    cases nf with
    | zero =>
      have hab : af = WShape.bot := LE_InterpWith.forallE_shape_cases0 haf
      subst hab; exact absurd (WShape.HasType.bot_r hf_ty) hmf_nbot
    | succ kf =>
      rcases LE_InterpWith.forallE_shape_casesS haf hf_ty.isType with rfl | ⟨df, ff, rfl, htpi⟩
      · exact absurd (WShape.HasType.bot_r hf_ty) hmf_nbot
      · rcases WShape.HasType.forallE_inv hf_ty with rfl | ⟨gf, hnz, rfl, htm⟩
        · exact absurd rfl hmf_nbot
        · obtain ⟨A₁, A₂, _, _, rA, _, _, _, _, _, hLam⟩ :=
            GenLRS.defEq_lam_forallE_inv (IH := GenLR t true hMod.closed U Γ₀) (hnz := hnz) hLR_f
          have hEq := QuotWHNF.forallE.whRedS rA
          injection hEq with hA1eq hA2eq; subst hA1eq; subst hA2eq
          have hlam'_eq : WShape.lam' gf = WShape.lam gf hnz := by unfold WShape.lam'; simp [hnz]
          obtain ⟨qx, hqx_le, hqx_df, happ_le⟩ := WShape.HasDom.elim_T htm.2.1 mx.T
          rw [hlam'_eq] at happ_le
          have hdf_le : df.T ≤ uDom := hdom_ub (LE_InterpWith.forallE_inv QuotConst.mono haf).1
          have hLR_qx : (GenLR t true hMod.closed U Γ₀).DefEq x₁ x₂ Dom qx df :=
            defEq_rebound hMod.closed hmx_ty hqx_df hqx_le ((TShape.compat_refl uDom).mono hax_le hdf_le)
              (hDom_ty hax_le hmx_ty.isType) (hDom_ty hdf_le hqx_df.isType) hLR_x
          have h12 : (GenLR t true hMod.closed U Γ₀).DefEq (.app f₁ x₁) (.app f₂ x₂) Cod
              (gf.app qx) (ff.app qx) := by
            have h1 := hLam.2 hqx_df hxy.left ((GenLR t true hMod.closed U Γ₀).left hLR_qx)
            have h2 := (hLam.1 hqx_df hxy hLR_qx).2
            simpa [Expr.inst_lift_self] using (GenLR t true hMod.closed U Γ₀).trans h1 h2
          have hff_le : (ff.app qx).T ≤ uCod :=
            hcod_ub ((LE_InterpWith.forallE_inv' QuotConst.mono haf).2 qx)
          exact defEq_rebound hMod.closed (WShape.HasTypeLam.app htm qx) hm_out (TShape.le_trans hm_le happ_le)
            ((TShape.compat_refl uCod).mono hff_le ha_le)
            (hCod_ty hff_le (WShape.HasTypePi.app htpi qx).toType) (hCod_ty ha_le hm_out.isType) h12

/-- Apply a `Prop`-valued predicate `β₁ ≡ β₂ : Dom → Prop` and extract `TyDefEq (β₁ x₁) (β₂ x₂) c`. -/
private theorem tyDefEq_propArrow_app {U nf nx nc : Nat} {Γ₀ : List LocalDecl} {ρf : Valuation}
    {Dom_syn Dom β₁ β₂ x₁ x₂ : Expr} {uDom : TShape}
    {mβ aβ : WShape nf} {mx ax : WShape nx} {c : WShape nc}
    (hβ_ty : mβ.HasType aβ)
    (haβ : LE_InterpWith (QuotConst natOn) ρf aβ.T (.forallE Dom_syn (.sort .zero)))
    (hdom_ub : ∀ {d : TShape}, LE_InterpWith (QuotConst natOn) ρf d Dom_syn → d ≤ uDom)
    (hLR_β : (GenLR t true hMod.closed U Γ₀).DefEq β₁ β₂ (.forallE Dom (.sort .zero)) mβ aβ)
    (hDom_ty : ∀ {k} {d : WShape k}, d.T ≤ uDom → d.HasType WShape.type →
      (GenLR t true hMod.closed U Γ₀).TyDefEq Dom Dom d)
    (hxy : Der t U Γ₀ x₁ x₂ Dom)
    (hmx_ty : mx.HasType ax) (hax_le : ax.T ≤ uDom)
    (hLR_x : (GenLR t true hMod.closed U Γ₀).DefEq x₁ x₂ Dom mx ax)
    (hc : c.HasType WShape.type) (hc_le : c.T ≤ TShape.app mβ.T mx.T) :
    (GenLR t true hMod.closed U Γ₀).TyDefEq (.app β₁ x₁) (.app β₂ x₂) c := by
  by_cases hcb : c = WShape.bot
  · subst hcb; cases nc <;> trivial
  · have hnbot : ¬ TShape.app mβ.T mx.T ≤ TShape.bot := fun hb =>
      hcb (TShape.le_bot.1 (TShape.le_trans hc_le hb))
    have hmβ_nbot : mβ ≠ WShape.bot := fun hb => hnbot (by
      subst hb
      have h := TShape.app_mono (TShape.le_bot.2 rfl : (WShape.bot (n := nf)).T ≤ TShape.bot) (TShape.le_refl mx.T)
      rwa [TShape.app_bot_l] at h)
    cases nf with
    | zero =>
      have hab : aβ = WShape.bot := LE_InterpWith.forallE_shape_cases0 haβ
      subst hab; exact absurd (WShape.HasType.bot_r hβ_ty) hmβ_nbot
    | succ kf =>
      rcases LE_InterpWith.forallE_shape_casesS haβ hβ_ty.isType with rfl | ⟨df, ff, rfl, _⟩
      · exact absurd (WShape.HasType.bot_r hβ_ty) hmβ_nbot
      · rcases WShape.HasType.forallE_inv hβ_ty with rfl | ⟨gf, hnz, rfl, htm⟩
        · exact absurd rfl hmβ_nbot
        · obtain ⟨A₁, A₂, _, _, rA, _, _, _, _, _, hLam⟩ :=
            GenLRS.defEq_lam_forallE_inv (IH := GenLR t true hMod.closed U Γ₀) (hnz := hnz) hLR_β
          have hEq := QuotWHNF.forallE.whRedS rA
          injection hEq with hA1eq hA2eq; subst hA1eq; subst hA2eq
          have hlam'_eq : WShape.lam' gf = WShape.lam gf hnz := by unfold WShape.lam'; simp [hnz]
          obtain ⟨qx, hqx_le, hqx_df, happ_le⟩ := WShape.HasDom.elim_T htm.2.1 mx.T
          rw [hlam'_eq] at happ_le
          have hdf_le : df.T ≤ uDom := hdom_ub (LE_InterpWith.forallE_inv QuotConst.mono haβ).1
          have hLR_qx : (GenLR t true hMod.closed U Γ₀).DefEq x₁ x₂ Dom qx df :=
            defEq_rebound hMod.closed hmx_ty hqx_df hqx_le ((TShape.compat_refl uDom).mono hax_le hdf_le)
              (hDom_ty hax_le hmx_ty.isType) (hDom_ty hdf_le hqx_df.isType) hLR_x
          have h12 : (GenLR t true hMod.closed U Γ₀).DefEq (.app β₁ x₁) (.app β₂ x₂) (.sort .zero)
              (gf.app qx) (ff.app qx) := by
            have h1 := hLam.2 hqx_df hxy.left ((GenLR t true hMod.closed U Γ₀).left hLR_qx)
            have h2 := (hLam.1 hqx_df hxy hLR_qx).2
            simpa [Expr.inst] using (GenLR t true hMod.closed U Γ₀).trans h1 h2
          have hff_sort : (ff.app qx).T ≤ TShape.sort (vlevelNonZero .zero) :=
            LE_InterpWith.sort_le ((LE_InterpWith.forallE_inv' QuotConst.mono haβ).2 qx)
          exact tyDefEq_of_sort_rebound hMod.closed (WShape.HasTypeLam.app htm qx) hff_sort
            (TShape.le_trans hc_le happ_le) hc h12

/-- `TyDefEq` for binary relation types `α₁ → α₁ → Prop ≡ α₂ → α₂ → Prop`. -/
private theorem tyDefEq_relType {U n nα : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    {u : VLevel} {α_syn α₁ α₂ : Expr} {pα aα : WShape nα} {a : WShape n}
    (hα : Der t U Γ₀ α₁ α₂ (.sort u))
    (hpα : pα.HasType aα) (haα : aα.T ≤ TShape.sort (vlevelNonZero u))
    (hLR_α : (GenLR t true hMod.closed U Γ₀).DefEq α₁ α₂ (.sort u) pα aα)
    (hα_syn : ∀ {d : TShape}, LE_InterpWith (QuotConst natOn) ρ d α_syn → d ≤ pα.T)
    (ha : LE_InterpWith (QuotConst natOn) ρ a.T (.forallE α_syn (.forallE α_syn.lift (.sort .zero))))
    (hta : a.HasType WShape.type) :
    (GenLR t true hMod.closed U Γ₀).TyDefEq
      (.forallE α₁ (.forallE α₁.lift (.sort .zero)))
      (.forallE α₂ (.forallE α₂.lift (.sort .zero))) a := by
  have hα₁ := hα.left
  have hα₂ := hα.right
  have hα₁_w : Der t U (.cdecl α₁ :: Γ₀) α₁.lift α₁.lift (.sort u) := by
    simpa [Expr.lift, Expr.liftN] using hα₁.weak hMod.closed (.cdecl α₁)
  have hα₂_w : Der t U (.cdecl α₂ :: Γ₀) α₂.lift α₂.lift (.sort u) := by
    simpa [Expr.lift, Expr.liftN] using hα₂.weak hMod.closed (.cdecl α₂)
  have hα12_w : Der t U (.cdecl α₁ :: Γ₀) α₁.lift α₂.lift (.sort u) := by
    simpa [Expr.lift, Expr.liftN] using hα.weak hMod.closed (.cdecl α₁)
  have hB₁ : Der t U (.cdecl α₁ :: Γ₀) (.forallE α₁.lift (.sort .zero)) (.forallE α₁.lift (.sort .zero))
      (.sort (.imax u (.succ .zero))) :=
    Derives.forallEDF hα₁_w (Derives.sortDF trivial trivial rfl)
  have hB₂ : Der t U (.cdecl α₂ :: Γ₀) (.forallE α₂.lift (.sort .zero)) (.forallE α₂.lift (.sort .zero))
      (.sort (.imax u (.succ .zero))) :=
    Derives.forallEDF hα₂_w (Derives.sortDF trivial trivial rfl)
  have pB : Path t U (.cdecl α₁ :: Γ₀) (.forallE α₁.lift (.sort .zero)) (.forallE α₂.lift (.sort .zero)) :=
    TypePath.one (Derives.forallEDF hα12_w (Derives.sortDF trivial trivial rfl))
  refine GenLR.tyDefEq_forallE hα₁ hB₁ hα₂ hB₂ (TypePath.one hα) pB ha hta
    (fun hd htd => tyDefEq_of_sort_rebound hMod.closed hpα haα (hα_syn hd) htd hLR_α)
    (fun _ _ _ _ hc htc => ?_)
  have h_in : ∀ {X Y : Expr}, Der t U Γ₀ X Y (.sort u) →
      (GenLR t true hMod.closed U Γ₀).DefEq X Y (.sort u) pα aα →
      (GenLR t true hMod.closed U Γ₀).TyDefEq (.forallE X (.sort .zero)) (.forallE Y (.sort .zero)) _ :=
    fun hXY hLR_XY => GenLR.tyDefEq_forallE hXY.left (Derives.sortDF trivial trivial rfl)
      hXY.right (Derives.sortDF trivial trivial rfl) (TypePath.one hXY) .same hc htc
      (fun hd htd => tyDefEq_of_sort_rebound hMod.closed hpα haα (hα_syn (LE_InterpWith.weak_iff.1 hd)) htd hLR_XY)
      (fun _ _ _ _ hc2 htc2 =>
        let hs := GenLR.tyDefEq_sort (Const := QuotConst natOn) (quotOn := true) (t := t)
          (U := U) (Γ₀ := Γ₀) rfl hc2 htc2
        ⟨hs, hs, hs⟩)
  refine ⟨?_, ?_, ?_⟩
  · simpa [Expr.inst, Expr.inst_lift_self] using h_in hα₁ ((GenLR t true hMod.closed U Γ₀).left hLR_α)
  · simpa [Expr.inst, Expr.inst_lift_self] using
      h_in hα₂ ((GenLR t true hMod.closed U Γ₀).left ((GenLR t true hMod.closed U Γ₀).symm hLR_α))
  · simpa [Expr.inst, Expr.inst_lift_self] using h_in hα hLR_α

/-- Apply a binary relation `r₁ ≡ r₂ : α₁ → α₁ → Prop` to `a₁ ≡ a₂ : α₁` and `b₁ ≡ b₂ : α₁`
and extract `TyDefEq (r₁ a₁ b₁) (r₂ a₂ b₂) c`. -/
private theorem tyDefEq_relApp {U nα nr na nb nc : Nat} {Γ₀ : List LocalDecl} {ρr : Valuation}
    {u : VLevel} {α_syn α₁ r₁ r₂ a₁ a₂ b₁ b₂ : Expr}
    {pα aα : WShape nα} {pr dr : WShape nr} {pa da : WShape na} {pb db : WShape nb} {c : WShape nc}
    (hpα : pα.HasType aα) (haα : aα.T ≤ TShape.sort (vlevelNonZero u))
    (hLR_α : (GenLR t true hMod.closed U Γ₀).DefEq α₁ α₁ (.sort u) pα aα)
    (hα_syn : ∀ {d : TShape}, LE_InterpWith (QuotConst natOn) ρr d α_syn → d ≤ pα.T)
    (hpr : pr.HasType dr)
    (hdr : LE_InterpWith (QuotConst natOn) ρr dr.T (.forallE α_syn (.forallE α_syn.lift (.sort .zero))))
    (hLR_r : (GenLR t true hMod.closed U Γ₀).DefEq r₁ r₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))) pr dr)
    (ha_der : Der t U Γ₀ a₁ a₂ α₁) (hpa : pa.HasType da) (hda_le : da.T ≤ pα.T)
    (hLR_a : (GenLR t true hMod.closed U Γ₀).DefEq a₁ a₂ α₁ pa da)
    (hb_der : Der t U Γ₀ b₁ b₂ α₁) (hpb : pb.HasType db) (hdb_le : db.T ≤ pα.T)
    (hLR_b : (GenLR t true hMod.closed U Γ₀).DefEq b₁ b₂ α₁ pb db)
    (hc : c.HasType WShape.type) (hc_le : c.T ≤ TShape.app (TShape.app pr.T pa.T) pb.T) :
    (GenLR t true hMod.closed U Γ₀).TyDefEq (.app (.app r₁ a₁) b₁) (.app (.app r₂ a₂) b₂) c := by
  by_cases hcb : c = WShape.bot
  · subst hcb; cases nc <;> trivial
  · have hnbot : ¬ TShape.app (TShape.app pr.T pa.T) pb.T ≤ TShape.bot := fun hb =>
      hcb (TShape.le_bot.1 (TShape.le_trans hc_le hb))
    have hpr_nbot : pr ≠ WShape.bot := fun hb => hnbot (by
      subst hb
      have h1 := TShape.app_mono (TShape.le_bot.2 rfl : (WShape.bot (n := nr)).T ≤ TShape.bot) (TShape.le_refl pa.T)
      rw [TShape.app_bot_l] at h1
      have h2 := TShape.app_mono h1 (TShape.le_refl pb.T)
      rwa [TShape.app_bot_l] at h2)
    cases nr with
    | zero =>
      have hab : dr = WShape.bot := LE_InterpWith.forallE_shape_cases0 hdr
      subst hab; exact absurd (WShape.HasType.bot_r hpr) hpr_nbot
    | succ kr =>
      rcases LE_InterpWith.forallE_shape_casesS hdr hpr.isType with rfl | ⟨d1, f1, rfl, _⟩
      · exact absurd (WShape.HasType.bot_r hpr) hpr_nbot
      · rcases WShape.HasType.forallE_inv hpr with rfl | ⟨g1, hnz1, rfl, htm1⟩
        · exact absurd rfl hpr_nbot
        · obtain ⟨A₁, A₂, _, _, rA, _, _, _, _, _, hLam1⟩ :=
            GenLRS.defEq_lam_forallE_inv (IH := GenLR t true hMod.closed U Γ₀) (hnz := hnz1) hLR_r
          have hEq := QuotWHNF.forallE.whRedS rA
          injection hEq with hA1eq hA2eq; subst hA1eq; subst hA2eq
          have hlam'_eq : WShape.lam' g1 = WShape.lam g1 hnz1 := by unfold WShape.lam'; simp [hnz1]
          obtain ⟨qa, hqa_le, hqa_d1, happ1_le⟩ := WShape.HasDom.elim_T htm1.2.1 pa.T
          rw [hlam'_eq] at happ1_le
          have hd1_le : d1.T ≤ pα.T := hα_syn (LE_InterpWith.forallE_inv QuotConst.mono hdr).1
          have hLR_qa : (GenLR t true hMod.closed U Γ₀).DefEq a₁ a₂ α₁ qa d1 :=
            defEq_rebound hMod.closed hpa hqa_d1 hqa_le ((TShape.compat_refl pα.T).mono hda_le hd1_le)
              (tyDefEq_of_sort_rebound hMod.closed hpα haα hda_le hpa.isType hLR_α)
              (tyDefEq_of_sort_rebound hMod.closed hpα haα hd1_le hqa_d1.isType hLR_α) hLR_a
          have hLR_ra : (GenLR t true hMod.closed U Γ₀).DefEq (.app r₁ a₁) (.app r₂ a₂)
              (.forallE α₁ (.sort .zero)) (g1.app qa) (f1.app qa) := by
            have h1 := hLam1.2 hqa_d1 ha_der.left ((GenLR t true hMod.closed U Γ₀).left hLR_qa)
            have h2 := (hLam1.1 hqa_d1 ha_der hLR_qa).2
            simpa [Expr.inst, Expr.inst_lift_self] using (GenLR t true hMod.closed U Γ₀).trans h1 h2
          exact tyDefEq_propArrow_app (WShape.HasTypeLam.app htm1 qa)
            ((LE_InterpWith.forallE_inv' QuotConst.mono hdr).2 qa)
            (fun hd => hα_syn (LE_InterpWith.weak_iff.1 hd))
            hLR_ra
            (fun hd htd => tyDefEq_of_sort_rebound hMod.closed hpα haα hd htd hLR_α)
            hb_der hpb hdb_le hLR_b hc
            (TShape.le_trans hc_le (TShape.app_mono happ1_le (TShape.le_refl pb.T)))

end CoreLRHelpers

section QuotClosedAdequacy

variable {natOn : Bool} {t : Theory}

private theorem eq_app3_congr (ht : QuotStructTheory natOn t) {U : Nat} {Γ : List LocalDecl}
    {v : VLevel} {α₁ α₂ a₁ a₂ b₁ b₂ : Expr} (hv : v.WF U)
    (hα : Derives t U .safe Γ α₁ α₂ (.sort v))
    (ha : Derives t U .safe Γ a₁ a₂ α₁) (hb : Derives t U .safe Γ b₁ b₂ α₁) :
    Derives t U .safe Γ
      (.app (.app (.app (.const eqName [v]) α₁) a₁) b₁)
      (.app (.app (.app (.const eqName [v]) α₂) a₂) b₂)
      (.sort .zero) := by
  have h1 := Derives.appDF (QuotStructTheory.eq_typed ht hv) hα
  have h2 := Derives.appDF (by
    simpa [canonicalEqType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.liftN_zero] using h1) ha
  exact Derives.appDF (by
    simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using h2) hb

private theorem eq_app3_bot (ht : QuotStructTheory natOn t) {ρ : Valuation} {v : VLevel} {α a b : Expr}
    {m : TShape} (hm : QuotLE natOn ρ m (.app (.app (.app (.const eqName [v]) α) a) b)) :
    m ≤ TShape.bot := by
  have heq_bot : ∀ {m0 : TShape}, QuotConst natOn m0 eqName [v] → m0 ≤ TShape.bot := by
    intro m0 hc
    have hnq : eqName ≠ quotName ∧ eqName ≠ quotMkName ∧ eqName ≠ quotLiftName := by
      simp [eqName, quotName, quotMkName, quotLiftName]
    cases natOn with
    | false => exact (QuotExtra.rejects_nonQuot hnq.1 hnq.2.1 hnq.2.2 hc).elim
    | true =>
      rcases hc with hn | hq
      · generalize hcn : eqName = cn at hn
        cases hn with
        | natRec _ _ _ _ =>
          exact absurd hcn (by simp [eqName, natRecName, Lean4Lean.recName])
      · exact (QuotExtra.rejects_nonQuot hnq.1 hnq.2.1 hnq.2.2 hq).elim
  have app_bot : ∀ {f x : TShape}, f ≤ TShape.bot → TShape.app f x ≤ TShape.bot := fun {f x} hf => by
    have := TShape.app_mono hf (TShape.le_refl x); rwa [TShape.app_bot_l] at this
  cases hm with
  | bot hb => exact hb
  | app h2 _ h3 =>
    cases h2 with
    | bot hb => exact TShape.le_trans h3 (app_bot hb)
    | app h1 _ h2le =>
      cases h1 with
      | bot hb => exact TShape.le_trans h3 (app_bot (TShape.le_trans h2le (app_bot hb)))
      | @app _ f0 _ _ _ _ h0 _ h1le =>
        have h0b : f0 ≤ TShape.bot := by
          cases h0 with
          | bot hb => exact hb
          | const hc => exact heq_bot hc
        exact TShape.le_trans h3 (app_bot (TShape.le_trans h2le (app_bot (TShape.le_trans h1le (app_bot h0b)))))

private theorem quotLiftInvTy_congr (ht : QuotStructTheory natOn t) {U : Nat} {Γ : List LocalDecl}
    {u v : VLevel} {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ : Expr} (hv : v.WF U)
    (hα : Derives t U .safe Γ α₁ α₂ (.sort u))
    (hr : Derives t U .safe Γ r₁ r₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))))
    (hβ : Derives t U .safe Γ β₁ β₂ (.sort v))
    (hf : Derives t U .safe Γ f₁ f₂ (.forallE α₁ β₁.lift)) :
    Derives t U .safe Γ (quotLiftInvTy v α₁ r₁ β₁ f₁) (quotLiftInvTy v α₂ r₂ β₂ f₂)
      (.sort (.imax u (.imax u (.imax .zero .zero)))) := by
  let Γ1 := .cdecl α₁ :: Γ
  have hα1 : Derives t U .safe Γ1 α₁.lift α₂.lift (.sort u) := by
    simpa [Γ1, Expr.lift, Expr.liftN] using hα.weak ht.closed (.cdecl α₁)
  let Γ2 := .cdecl α₁.lift :: Γ1
  have hr2 : Derives t U .safe Γ2 (r₁.liftN 2) (r₂.liftN 2)
      (.forallE (α₁.liftN 2) (.forallE (α₁.liftN 2).lift (.sort .zero))) := by
    have h1 := (hr.weak ht.closed (.cdecl α₁)).weak ht.closed (.cdecl α₁.lift)
    simpa [Γ2, Γ1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using h1
  have ha2 : Derives t U .safe Γ2 (.bvar 1) (.bvar 1) (α₁.liftN 2) := by
    simpa [Γ2, Γ1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
  have hb2 : Derives t U .safe Γ2 (.bvar 0) (.bvar 0) (α₁.liftN 2) := by
    simpa [Γ2, Γ1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) .zeroC)
  have hrab2 : Derives t U .safe Γ2 (.app (.app (r₁.liftN 2) (.bvar 1)) (.bvar 0))
      (.app (.app (r₂.liftN 2) (.bvar 1)) (.bvar 0)) (.sort .zero) := by
    have h1 := Derives.appDF hr2 ha2
    have h2 := Derives.appDF (by simpa [Expr.inst, Expr.inst_lift_self] using h1) hb2
    simpa [Expr.inst] using h2
  let dRab : LocalDecl := .cdecl (.app (.app (r₁.liftN 2) (.bvar 1)) (.bvar 0))
  let Γ3 := dRab :: Γ2
  have hβ3 : Derives t U .safe Γ3 (β₁.liftN 3) (β₂.liftN 3) (.sort v) := by
    have h1 := ((hβ.weak ht.closed (.cdecl α₁)).weak ht.closed (.cdecl α₁.lift)).weak ht.closed dRab
    simpa [Γ3, Γ2, Γ1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using h1
  have hf3 : Derives t U .safe Γ3 (f₁.liftN 3) (f₂.liftN 3) (.forallE (α₁.liftN 3) (β₁.liftN 3).lift) := by
    have h1 := ((hf.weak ht.closed (.cdecl α₁)).weak ht.closed (.cdecl α₁.lift)).weak ht.closed dRab
    simpa [Γ3, Γ2, Γ1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using h1
  have ha3 : Derives t U .safe Γ3 (.bvar 2) (.bvar 2) (α₁.liftN 3) := by
    simpa [Γ3, Γ2, Γ1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ (.succ .zeroC)))
  have hb3 : Derives t U .safe Γ3 (.bvar 1) (.bvar 1) (α₁.liftN 3) := by
    simpa [Γ3, Γ2, Γ1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ .zeroC))
  have hfa3 : Derives t U .safe Γ3 (.app (f₁.liftN 3) (.bvar 2)) (.app (f₂.liftN 3) (.bvar 2)) (β₁.liftN 3) := by
    simpa [Expr.inst, Expr.inst_lift_self] using Derives.appDF hf3 ha3
  have hfb3 : Derives t U .safe Γ3 (.app (f₁.liftN 3) (.bvar 1)) (.app (f₂.liftN 3) (.bvar 1)) (β₁.liftN 3) := by
    simpa [Expr.inst, Expr.inst_lift_self] using Derives.appDF hf3 hb3
  exact Derives.forallEDF hα (Derives.forallEDF hα1 (Derives.forallEDF hrab2
    (eq_app3_congr ht hv hβ3 hfa3 hfb3)))

/-- Direct `TyDefEq` for `Quot.{u₁} α₁ r₁ ≡ Quot.{u₂} α₂ r₂` at any shape `a ≤ encQuotT pα.T`. -/
private theorem tyDefEq_quot_direct (ht : QuotStructTheory natOn t)
    {U n nα : Nat} {Γ₀ : List LocalDecl}
    {u₁ u₂ : VLevel} {α₁ α₂ r₁ r₂ : Expr} {pα aα : WShape nα} {a : WShape n}
    (hu₁ : u₁.WF U) (hu₂ : u₂.WF U) (hu : u₁ ≈ u₂)
    (hα : Der t U Γ₀ α₁ α₂ (.sort u₁)) (hα₂ : Der t U Γ₀ α₂ α₂ (.sort u₂))
    (hr : Der t U Γ₀ r₁ r₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))))
    (hpα : pα.HasType aα) (haα : aα.T ≤ TShape.sort (vlevelNonZero u₁))
    (hLR_α : (GenLR t true ht.closed U Γ₀).DefEq α₁ α₂ (.sort u₁) pα aα)
    (ha_le : a.T ≤ encQuotT pα.T) (hta : a.HasType WShape.type) :
    (GenLR t true ht.closed U Γ₀).TyDefEq
      (.app (.app (.const quotName [u₁]) α₁) r₁)
      (.app (.app (.const quotName [u₂]) α₂) r₂) a := by
  rcases le_encQuotT_inv ha_le with rfl | ⟨k, rfl, b, f, rfl, hb_nat, hf_bot, hqf_le⟩
  · cases n <;> trivial
  · have htpi : WShape.HasTypePi f b true := Shape.HasType.forallE_sort_iff.1 hta
    have hqf_ty : (quotField f).HasType WShape.type := (quotField_hasType_pi htpi).toType
    refine GenLRS.tyDefEq_quot_intro ⟨rfl, hb_nat, hf_bot, u₁, u₂, α₁, α₂, r₁, r₂,
      hu₁, hu₂, .rfl, .rfl, .same, .same,
      TypePath.one (QuotStructTheory.quot_app2_congr ht hu₁ hu₂ hu hα hr),
      hu, hα, hα₂, hr,
      tyDefEq_of_sort_rebound ht.closed hpα haα hqf_le hqf_ty hLR_α⟩

/-- Direct `DefEq` for `Quot.mk.{u₁} α₁ r₁ x₁ ≡ Quot.mk.{u₂} α₂ r₂ x₂ : Quot.{u_T} α_T r_T`
at any shape `m : a` with `m.T ≤ encQuotMkT px.T` and `a.T ≤ encQuotT pα.T`. -/
private theorem defEq_quotMk_direct (ht : QuotStructTheory natOn t)
    {U n nα nx : Nat} {Γ₀ : List LocalDecl}
    {uT u₁ u₂ : VLevel} {αT α₁ α₂ rT r₁ r₂ x₁ x₂ : Expr}
    {pα aα : WShape nα} {px ax : WShape nx} {m a : WShape n}
    (huT : uT.WF U) (hu₁ : u₁.WF U) (hu₂ : u₂.WF U) (hu1T : u₁ ≈ uT) (hu2T : u₂ ≈ uT)
    (hαT : Der t U Γ₀ αT αT (.sort uT))
    (hrT : Der t U Γ₀ rT rT (.forallE αT (.forallE αT.lift (.sort .zero))))
    (hα1T : Der t U Γ₀ α₁ αT (.sort uT)) (hα2T : Der t U Γ₀ α₂ αT (.sort uT))
    (hr1T : Der t U Γ₀ r₁ rT (.forallE αT (.forallE αT.lift (.sort .zero))))
    (hr2T : Der t U Γ₀ r₂ rT (.forallE αT (.forallE αT.lift (.sort .zero))))
    (hx : Der t U Γ₀ x₁ x₂ αT)
    (hpα : pα.HasType aα) (haα : aα.T ≤ TShape.sort (vlevelNonZero uT))
    (hLR_αT : (GenLR t true ht.closed U Γ₀).DefEq αT αT (.sort uT) pα aα)
    (hpx : px.HasType ax) (hax_le : ax.T ≤ pα.T)
    (hLR_x : (GenLR t true ht.closed U Γ₀).DefEq x₁ x₂ αT px ax)
    (hm_le : m.T ≤ encQuotMkT px.T) (ha_le : a.T ≤ encQuotT pα.T) (hmem : m.HasType a) :
    (GenLR t true ht.closed U Γ₀).DefEq
      (.app (.app (.app (.const quotMkName [u₁]) α₁) r₁) x₁)
      (.app (.app (.app (.const quotMkName [u₂]) α₂) r₂) x₂)
      (.app (.app (.const quotName [uT]) αT) rT) m a := by
  rcases le_encQuotT_inv ha_le with rfl | ⟨k, rfl, b, f, rfl, hb_nat, hf_bot, hqf_le⟩
  · cases n <;> trivial
  · rcases WShape.HasType.forallE_inv hmem with rfl | ⟨g, hnz, rfl, htm⟩
    · trivial
    · obtain ⟨hg_bot, hqg_le⟩ := le_encQuotMkT_inv hm_le
      have hqf_ty : (quotField f).HasType WShape.type := (quotField_hasType_pi htm.1).toType
      have hqg_ty : (quotField g).HasType (quotField f) := quotField_hasType_lam htm
      have hLR_q : (GenLR t true ht.closed U Γ₀).DefEq x₁ x₂ αT (quotField g) (quotField f) :=
        defEq_rebound ht.closed hpx hqg_ty hqg_le ((TShape.compat_refl pα.T).mono hax_le hqf_le)
          (tyDefEq_of_sort_rebound ht.closed hpα haα hax_le hpx.isType hLR_αT)
          (tyDefEq_of_sort_rebound ht.closed hpα haα hqf_le hqf_ty hLR_αT) hLR_x
      have hdM : Der t U Γ₀
          (.app (.app (.app (.const quotMkName [u₁]) α₁) r₁) x₁)
          (.app (.app (.app (.const quotMkName [u₁]) α₁) r₁) x₁)
          (.app (.app (.const quotName [uT]) αT) rT) := by
        have hα1_u1 : Der t U Γ₀ α₁ α₁ (.sort u₁) :=
          Derives.defeqDF (Derives.sortDF huT hu₁ hu1T.symm) hα1T.left
        have hr1_α1 : Der t U Γ₀ r₁ r₁ (.forallE α₁ (.forallE α₁.lift (.sort .zero))) :=
          Derives.defeqDF (Der.relType ht.closed hα1T).symm hr1T.left
        have hx1_α1 : Der t U Γ₀ x₁ x₁ α₁ := Derives.defeqDF hα1T.symm hx.left
        have hmk1 := QuotStructTheory.quotMk_app3_congr ht hu₁ hu₁ rfl hα1_u1 hr1_α1 hx1_α1
        have hq1T : Der t U Γ₀ (.app (.app (.const quotName [u₁]) α₁) r₁)
            (.app (.app (.const quotName [uT]) αT) rT) (.sort (Revision.quotSort .v438 u₁)) :=
          QuotStructTheory.quot_app2_congr ht hu₁ huT hu1T
            (Derives.defeqDF (Derives.sortDF huT hu₁ hu1T.symm) hα1T)
            (Derives.defeqDF (Der.relType ht.closed hα1T).symm hr1T)
        exact Derives.defeqDF hq1T hmk1
      have hdN : Der t U Γ₀
          (.app (.app (.app (.const quotMkName [u₂]) α₂) r₂) x₂)
          (.app (.app (.app (.const quotMkName [u₂]) α₂) r₂) x₂)
          (.app (.app (.const quotName [uT]) αT) rT) := by
        have hα2_u2 : Der t U Γ₀ α₂ α₂ (.sort u₂) :=
          Derives.defeqDF (Derives.sortDF huT hu₂ hu2T.symm) hα2T.left
        have hr2_α2 : Der t U Γ₀ r₂ r₂ (.forallE α₂ (.forallE α₂.lift (.sort .zero))) :=
          Derives.defeqDF (Der.relType ht.closed hα2T).symm hr2T.left
        have hx2_α2 : Der t U Γ₀ x₂ x₂ α₂ := Derives.defeqDF hα2T.symm hx.right
        have hmk2 := QuotStructTheory.quotMk_app3_congr ht hu₂ hu₂ rfl hα2_u2 hr2_α2 hx2_α2
        have hq2T : Der t U Γ₀ (.app (.app (.const quotName [u₂]) α₂) r₂)
            (.app (.app (.const quotName [uT]) αT) rT) (.sort (Revision.quotSort .v438 u₂)) :=
          QuotStructTheory.quot_app2_congr ht hu₂ huT hu2T
            (Derives.defeqDF (Derives.sortDF huT hu₂ hu2T.symm) hα2T)
            (Derives.defeqDF (Der.relType ht.closed hα2T).symm hr2T)
        exact Derives.defeqDF hq2T hmk2
      exact GenLRS.defEq_quot_intro ⟨rfl, hb_nat, hf_bot, hg_bot,
        uT, αT, rT, huT, .rfl, .same, hαT, hrT,
        tyDefEq_of_sort_rebound ht.closed hpα haα hqf_le hqf_ty hLR_αT,
        u₁, u₂, α₁, α₂, r₁, r₂, x₁, x₂, hu₁, hu₂, .rfl, .rfl, hdM, hdN,
        hu1T, hu2T, hα1T, hα2T, hr1T, hr2T, hx, hLR_q⟩

/-- `TyDefEq` for `Quot.{u}`'s type `(Revision.quotientType .v438).instL [u]`. -/
private theorem tyDefEq_quotType (ht : QuotStructTheory natOn t)
    {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation} {u : VLevel} {a : WShape n}
    (hu : u.WF U)
    (ha : QuotLE natOn ρ a.T ((Revision.quotientType .v438).instL [u]))
    (hta : a.HasType WShape.type) :
    (GenLR t true ht.closed U Γ₀).TyDefEq
      ((Revision.quotientType .v438).instL [u])
      ((Revision.quotientType .v438).instL [u]) a := by
  let _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  unfold Revision.quotientType at ha ⊢
  simp only [Expr.instL, VLevel.inst, Revision.quotSort_inst] at ha ⊢
  have h1 : Der t U Γ₀ (.sort u) (.sort u) (.sort (.succ u)) := Derives.sortDF hu hu rfl
  let Γ1 := .cdecl (.sort u) :: Γ₀
  have hα1 : Der t U Γ1 (.bvar 0) (.bvar 0) (.sort u) := by
    simpa [Γ1, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ1) .zeroC)
  have hrel1 : Der t U Γ1 (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
      (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) (.sort (.imax u (.imax u (.succ .zero)))) := by
    simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using Der.relType ht.closed hα1
  have hqs_wf : (Revision.quotSort .v438 u).WF U := ⟨trivial, hu⟩
  have hB1 : Der t U Γ1
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) (.sort (Revision.quotSort .v438 u)))
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) (.sort (Revision.quotSort .v438 u)))
      (.sort (.imax (.imax u (.imax u (.succ .zero))) (.succ (Revision.quotSort .v438 u)))) :=
    Derives.forallEDF hrel1 (Derives.sortDF hqs_wf hqs_wf rfl)
  refine GenLR.tyDefEq_forallE h1 hB1 h1 hB1 .same .same ha hta
    (fun hd htd => GenLR.tyDefEq_sort rfl hd htd)
    (fun {k1 d1 p1 c1 α₁ α₂} hd1 hp1 hα hLR_α hc1 htc1 => ?_)
  have h_in : ∀ {X Y : Expr}, Der t U Γ₀ X Y (.sort u) →
      (GenLR t true ht.closed U Γ₀).DefEq X Y (.sort u) p1 d1 →
      (GenLR t true ht.closed U Γ₀).TyDefEq
        (.forallE (.forallE X (.forallE X.lift (.sort .zero))) (.sort (Revision.quotSort .v438 u)))
        (.forallE (.forallE Y (.forallE Y.lift (.sort .zero))) (.sort (Revision.quotSort .v438 u))) c1 :=
    fun hXY hLR_XY => GenLR.tyDefEq_forallE (Der.relType ht.closed hXY.left)
      (Derives.sortDF hqs_wf hqs_wf rfl) (Der.relType ht.closed hXY.right)
      (Derives.sortDF hqs_wf hqs_wf rfl) (TypePath.one (Der.relType ht.closed hXY)) .same hc1 htc1
      (fun hd2 htd2 => tyDefEq_relType hXY hp1 (LE_InterpWith.sort_le hd1) hLR_XY
        (fun h => LE_InterpWith.bvar_iff.1 h) hd2 htd2)
      (fun _ _ _ _ hc2 htc2 =>
        let hs := GenLR.tyDefEq_sort (Const := QuotConst natOn) (quotOn := true) (t := t)
          (U := U) (Γ₀ := Γ₀) rfl hc2 htc2
        ⟨hs, hs, hs⟩)
  refine ⟨?_, ?_, ?_⟩
  · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero] using h_in hα hLR_α
  · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero] using h_in hα hLR_α
  · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero] using
      h_in hα.left ((GenLR t true ht.closed U Γ₀).left hLR_α)

/-- Closed adequacy for `Quot.{u₁} ≡ Quot.{u₂}` at `(Revision.quotientType .v438).instL [u_T]`. -/
private theorem defEq_quot (ht : QuotStructTheory natOn t)
    {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    {uT u₁ u₂ : VLevel} {m a : WShape n}
    (huT : uT.WF U) (hu₁ : u₁.WF U) (hu₂ : u₂.WF U) (hu1T : u₁ ≈ uT) (hu2T : u₂ ≈ uT)
    (hM : QuotLE natOn ρ m.T (.const quotName [u₁]))
    (hA : QuotLE natOn ρ a.T ((Revision.quotientType .v438).instL [uT]))
    (hmem : m.HasType a) :
    (GenLR t true ht.closed U Γ₀).DefEq (.const quotName [u₁]) (.const quotName [u₂])
      ((Revision.quotientType .v438).instL [uT]) m a := by
  let _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  unfold Revision.quotientType at hA ⊢
  simp only [Expr.instL, VLevel.inst, Revision.quotSort_inst] at hA ⊢
  have h1 : Der t U Γ₀ (.sort uT) (.sort uT) (.sort (.succ uT)) := Derives.sortDF huT huT rfl
  let Γ1 := .cdecl (.sort uT) :: Γ₀
  have hα1 : Der t U Γ1 (.bvar 0) (.bvar 0) (.sort uT) := by
    simpa [Γ1, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ1) .zeroC)
  have hrel1 : Der t U Γ1 (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
      (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) (.sort (.imax uT (.imax uT (.succ .zero)))) := by
    simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using Der.relType ht.closed hα1
  have hqs_wf : (Revision.quotSort .v438 uT).WF U := ⟨trivial, huT⟩
  have hB1 : Der t U Γ1
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) (.sort (Revision.quotSort .v438 uT)))
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) (.sort (Revision.quotSort .v438 uT)))
      (.sort (.imax (.imax uT (.imax uT (.succ .zero))) (.succ (Revision.quotSort .v438 uT)))) :=
    Derives.forallEDF hrel1 (Derives.sortDF hqs_wf hqs_wf rfl)
  -- Inner 1-binder step: `Quot.{vL} αL ≡ Quot.{vR} αR : (αT → αT → Prop) → Sort (quotSort uT)`.
  have step1 : ∀ {k1 : Nat} {d1 p1 m1 a1 : WShape k1}
      {vL vR : VLevel} {αT αL αR : Expr},
      vL.WF U → vR.WF U → vL ≈ uT → vR ≈ uT →
      QuotLE natOn ρ d1.T (.sort uT) → p1.HasType d1 →
      Der t U Γ₀ αT αL (.sort uT) → Der t U Γ₀ αT αR (.sort uT) →
      (GenLR t true ht.closed U Γ₀).DefEq αT αL (.sort uT) p1 d1 →
      (GenLR t true ht.closed U Γ₀).DefEq αT αR (.sort uT) p1 d1 →
      QuotLE natOn (ρ.push p1.T) m1.T (.app (.const quotName [u₁]) (.bvar 0)) →
      QuotLE natOn (ρ.push p1.T) a1.T
        (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) (.sort (Revision.quotSort .v438 uT))) →
      m1.HasType a1 →
      (GenLR t true ht.closed U Γ₀).DefEq (.app (.const quotName [vL]) αL) (.app (.const quotName [vR]) αR)
        (.forallE (.forallE αT (.forallE αT.lift (.sort .zero))) (.sort (Revision.quotSort .v438 uT))) m1 a1 := by
    intro k1 d1 p1 m1 a1 vL vR αT αL αR hvL hvR hvLT hvRT hd1 hp1 hαL hαR hLR_L hLR_R hm1 ha1 hmem1
    have hαT := hαL.left
    have hrelT := Der.relType ht.closed hαT
    have hαLR : Der t U Γ₀ αL αR (.sort uT) := hαL.symm.trans hαR
    have hLR_LR : (GenLR t true ht.closed U Γ₀).DefEq αL αR (.sort uT) p1 d1 :=
      (GenLR t true ht.closed U Γ₀).trans ((GenLR t true ht.closed U Γ₀).symm hLR_L) hLR_R
    have finish : ∀ {k2 : Nat} {m2 a2 : WShape k2} {p2 : TShape} {wL wR : VLevel} {βL βR sL sR : Expr},
        wL.WF U → wR.WF U → wL ≈ uT → wR ≈ uT →
        Der t U Γ₀ βL βR (.sort uT) →
        (GenLR t true ht.closed U Γ₀).DefEq βL βR (.sort uT) p1 d1 →
        Der t U Γ₀ sL sR (.forallE αT (.forallE αT.lift (.sort .zero))) →
        Der t U Γ₀ αT βL (.sort uT) →
        QuotLE natOn ((ρ.push p1.T).push p2) m2.T
          (.app (.app (.const quotName [u₁]) (.bvar 1)) (.bvar 0)) →
        QuotLE natOn ((ρ.push p1.T).push p2) a2.T (.sort (Revision.quotSort .v438 uT)) →
        m2.HasType a2 →
        (GenLR t true ht.closed U Γ₀).DefEq
          (.app (.app (.const quotName [wL]) βL) sL) (.app (.app (.const quotName [wR]) βR) sR)
          (.sort (Revision.quotSort .v438 uT)) m2 a2 := by
      intro k2 m2 a2 p2 wL wR βL βR sL sR hwL hwR hwLT hwRT hβLR hLR_β hsLR hTβL hm2 ha2 hmem2
      rcases QuotLE.quot_app2_inv hm2 with hbot | ⟨mα, hmα_bv, hm2_le⟩
      · have hmb : m2 = WShape.bot := TShape.le_bot.1 hbot
        subst hmb; exact (GenLR t true ht.closed U Γ₀).bot hmem2.isType
      · have hmα_le : mα ≤ p1.T := LE_InterpWith.bvar_iff.1 hmα_bv
        have hβL_wL : Der t U Γ₀ βL βR (.sort wL) := Derives.defeqDF (Derives.sortDF huT hwL hwLT.symm) hβLR
        have hβR_wR : Der t U Γ₀ βR βR (.sort wR) := Derives.defeqDF (Derives.sortDF huT hwR hwRT.symm) hβLR.right
        have hs_βL : Der t U Γ₀ sL sR (.forallE βL (.forallE βL.lift (.sort .zero))) :=
          Derives.defeqDF (Der.relType ht.closed hTβL) hsLR
        have hLR_β_wL : (GenLR t true ht.closed U Γ₀).DefEq βL βR (.sort wL) p1 d1 :=
          (GenLR t true ht.closed U Γ₀).conv
            (GenLR.tyDefEq_sort (Const := QuotConst natOn) (quotOn := true) (t := t)
              (U := U) (Γ₀ := Γ₀) hwLT.symm hd1 hp1.isType) hLR_β
        have ha1_wL : d1.T ≤ TShape.sort (vlevelNonZero wL) := by
          rw [vlevelNonZero_congr hwLT]; exact LE_InterpWith.sort_le hd1
        have hm2_ty : m2.HasType WShape.type :=
          (WShape.HasType.mono_r
            (by
              have h := (TShape.LE.def (Nat.le_refl k2) (Nat.zero_le k2)).1 (LE_InterpWith.sort_le ha2)
              dsimp only [TShape.sort, WShape.T] at h; rwa [WShape.lift_self, WShape.lift_sort] at h)
            WShape.HasType.sort_type hmem2).toType
        exact GenLR.defEq_of_sort_le ⟨Revision.quotSort .v438 uT, .same⟩ ha2
          (tyDefEq_quot_direct ht hwL hwR (hwLT.trans hwRT.symm) hβL_wL hβR_wR hs_βL hp1 ha1_wL hLR_β_wL
            (TShape.le_trans hm2_le (encQuotT_mono hmα_le)) hm2_ty)
    refine defEq_lam_step hrelT (Derives.sortDF hqs_wf hqs_wf rfl) ha1 hmem1
      (fun hd2 htd2 => tyDefEq_relType hαT hp1 (LE_InterpWith.sort_le hd1)
        ((GenLR t true ht.closed U Γ₀).left hLR_L) (fun h => LE_InterpWith.bvar_iff.1 h) hd2 htd2)
      (fun _ _ _ _ hc2 htc2 =>
        GenLR.tyDefEq_sort (Const := QuotConst natOn) (quotOn := true) (t := t) (U := U) (Γ₀ := Γ₀) rfl hc2 htc2)
      (fun {k2 d2 p2 g2 hnz2 f2 r₁ r₂} heq2 _ _ hr12 _ hf2 hgp2 => by
        have hm2 : QuotLE natOn ((ρ.push p1.T).push p2.T) (g2.app p2).T
            (.app (.app (.const quotName [u₁]) (.bvar 1)) (.bvar 0)) := by
          have hm1' : QuotLE natOn (ρ.push p1.T) (WShape.lam g2 hnz2).T
              (.app (.const quotName [u₁]) (.bvar 0)) := by rwa [← heq2]
          exact LE_InterpWith.app (hm1'.weak (x := p2.T)) (.bvar (TShape.le_refl p2.T))
            (TShape.app_lam_eqv g2 hnz2 p2).2
        simpa [Expr.inst] using
          ⟨finish hvL hvL hvLT hvLT hαL.right ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_L)) hr12 hαL hm2 hf2 hgp2,
           finish hvR hvR hvRT hvRT hαR.right ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_R)) hr12 hαR hm2 hf2 hgp2⟩)
      (fun {k2 d2 p2 g2 hnz2 f2 r₁} heq2 _ _ hr1 _ hf2 hgp2 => by
        have hm2 : QuotLE natOn ((ρ.push p1.T).push p2.T) (g2.app p2).T
            (.app (.app (.const quotName [u₁]) (.bvar 1)) (.bvar 0)) := by
          have hm1' : QuotLE natOn (ρ.push p1.T) (WShape.lam g2 hnz2).T
              (.app (.const quotName [u₁]) (.bvar 0)) := by rwa [← heq2]
          exact LE_InterpWith.app (hm1'.weak (x := p2.T)) (.bvar (TShape.le_refl p2.T))
            (TShape.app_lam_eqv g2 hnz2 p2).2
        simpa [Expr.inst] using finish hvL hvR hvLT hvRT hαLR hLR_LR hr1 hαL hm2 hf2 hgp2)
  -- Outer binder: `α : Sort uT`
  refine defEq_lam_step h1 hB1 hA hmem
    (fun hd htd => GenLR.tyDefEq_sort rfl hd htd)
    (fun {k1 d1 p1 c1 α₁ α₂} hd1 hp1 hα hLR_α hc1 htc1 => by
      simpa [Expr.inst, Expr.instVar, Expr.liftN_zero] using
        GenLR.tyDefEq_forallE (Der.relType ht.closed hα.left) (Derives.sortDF hqs_wf hqs_wf rfl)
          (Der.relType ht.closed hα.right) (Derives.sortDF hqs_wf hqs_wf rfl)
          (TypePath.one (Der.relType ht.closed hα)) .same hc1 htc1
          (fun hd2 htd2 => tyDefEq_relType hα hp1 (LE_InterpWith.sort_le hd1) hLR_α
            (fun h => LE_InterpWith.bvar_iff.1 h) hd2 htd2)
          (fun _ _ _ _ hc2 htc2 =>
            let hs := GenLR.tyDefEq_sort (Const := QuotConst natOn) (quotOn := true) (t := t)
              (U := U) (Γ₀ := Γ₀) rfl hc2 htc2
            ⟨hs, hs, hs⟩))
    (fun {k1 d1 p1 g1 hnz1 f1 α₁ α₂} heq1 hd1 hp1 hα hLR_α hf1 hgp1 => by
      have hm1 : QuotLE natOn (ρ.push p1.T) (g1.app p1).T (.app (.const quotName [u₁]) (.bvar 0)) := by
        have hM' : QuotLE natOn ρ (WShape.lam g1 hnz1).T (.const quotName [u₁]) := by rwa [← heq1]
        exact LE_InterpWith.app (hM'.weak (x := p1.T)) (.bvar (TShape.le_refl p1.T))
          (TShape.app_lam_eqv g1 hnz1 p1).2
      simpa [Expr.inst, Expr.instVar, Expr.liftN_zero] using
        ⟨step1 hu₁ hu₁ hu1T hu1T hd1 hp1 hα.left hα ((GenLR t true ht.closed U Γ₀).left hLR_α) hLR_α hm1 hf1 hgp1,
         step1 hu₂ hu₂ hu2T hu2T hd1 hp1 hα.left hα ((GenLR t true ht.closed U Γ₀).left hLR_α) hLR_α hm1 hf1 hgp1⟩)
    (fun {k1 d1 p1 g1 hnz1 f1 α₁} heq1 hd1 hp1 hα hLR_α hf1 hgp1 => by
      have hm1 : QuotLE natOn (ρ.push p1.T) (g1.app p1).T (.app (.const quotName [u₁]) (.bvar 0)) := by
        have hM' : QuotLE natOn ρ (WShape.lam g1 hnz1).T (.const quotName [u₁]) := by rwa [← heq1]
        exact LE_InterpWith.app (hM'.weak (x := p1.T)) (.bvar (TShape.le_refl p1.T))
          (TShape.app_lam_eqv g1 hnz1 p1).2
      simpa [Expr.inst, Expr.instVar, Expr.liftN_zero] using
        step1 hu₁ hu₂ hu1T hu2T hd1 hp1 hα hα hLR_α hLR_α hm1 hf1 hgp1)

/-- `TyDefEq` for `Quot.mk.{u}`'s type `canonicalQuotMkType.instL [u]`. -/
private theorem tyDefEq_quotMkType (ht : QuotStructTheory natOn t)
    {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation} {u : VLevel} {a : WShape n}
    (hu : u.WF U)
    (ha : QuotLE natOn ρ a.T (canonicalQuotMkType.instL [u]))
    (hta : a.HasType WShape.type) :
    (GenLR t true ht.closed U Γ₀).TyDefEq
      (canonicalQuotMkType.instL [u]) (canonicalQuotMkType.instL [u]) a := by
  let _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  unfold canonicalQuotMkType at ha ⊢
  simp only [Expr.instL, List.map, VLevel.inst] at ha ⊢
  have h1 : Der t U Γ₀ (.sort u) (.sort u) (.sort (.succ u)) := Derives.sortDF hu hu rfl
  let Γ1 := .cdecl (.sort u) :: Γ₀
  have hα1 : Der t U Γ1 (.bvar 0) (.bvar 0) (.sort u) := by
    simpa [Γ1, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ1) .zeroC)
  have hrel1 : Der t U Γ1 (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
      (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) (.sort (.imax u (.imax u (.succ .zero)))) := by
    simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using Der.relType ht.closed hα1
  let Γ2 := .cdecl (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) :: Γ1
  have hα2 : Der t U Γ2 (.bvar 1) (.bvar 1) (.sort u) := by
    simpa [Γ2, Γ1, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
  let Γ3 := .cdecl (.bvar 1) :: Γ2
  have hα3 : Der t U Γ3 (.bvar 2) (.bvar 2) (.sort u) := by
    simpa [Γ3, Γ2, Γ1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ (.succ .zeroC)))
  have hr3 : Der t U Γ3 (.bvar 1) (.bvar 1) (.forallE (.bvar 2) (.forallE (Expr.bvar 2).lift (.sort .zero))) := by
    simpa [Γ3, Γ2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ .zeroC))
  have hB1 := Derives.forallEDF hrel1 (Derives.forallEDF hα2 (QuotStructTheory.quot_app2_congr ht hu hu rfl hα3 hr3))
  refine GenLR.tyDefEq_forallE h1 hB1 h1 hB1 .same .same ha hta
    (fun hd htd => GenLR.tyDefEq_sort rfl hd htd)
    (fun {k1 d1 p1 c1 α₁ α₂} hd1 hp1 hα hLR_α hc1 htc1 => ?_)
  have h_in1 : ∀ {X Y : Expr}, Der t U Γ₀ X Y (.sort u) →
      (GenLR t true ht.closed U Γ₀).DefEq X Y (.sort u) p1 d1 →
      (GenLR t true ht.closed U Γ₀).TyDefEq
        (.forallE (.forallE X (.forallE X.lift (.sort .zero)))
          (.forallE X.lift (.app (.app (.const quotName [u]) (X.liftN 2)) (.bvar 1))))
        (.forallE (.forallE Y (.forallE Y.lift (.sort .zero)))
          (.forallE Y.lift (.app (.app (.const quotName [u]) (Y.liftN 2)) (.bvar 1)))) c1 := by
    intro X Y hXY hLR_XY
    have hX := hXY.left; have hY := hXY.right
    have hXw : Der t U (.cdecl (.forallE X (.forallE X.lift (.sort .zero))) :: Γ₀) X.lift X.lift (.sort u) := by
      simpa [Expr.lift, Expr.liftN] using hX.weak ht.closed _
    have hYw : Der t U (.cdecl (.forallE Y (.forallE Y.lift (.sort .zero))) :: Γ₀) Y.lift Y.lift (.sort u) := by
      simpa [Expr.lift, Expr.liftN] using hY.weak ht.closed _
    have hXYw : Der t U (.cdecl (.forallE X (.forallE X.lift (.sort .zero))) :: Γ₀) X.lift Y.lift (.sort u) := by
      simpa [Expr.lift, Expr.liftN] using hXY.weak ht.closed _
    let ΓX2 := .cdecl X.lift :: .cdecl (.forallE X (.forallE X.lift (.sort .zero))) :: Γ₀
    let ΓY2 := .cdecl Y.lift :: .cdecl (.forallE Y (.forallE Y.lift (.sort .zero))) :: Γ₀
    have hX2 : Der t U ΓX2 (X.liftN 2) (X.liftN 2) (.sort u) := by
      simpa [ΓX2, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using (hX.weak ht.closed _).weak ht.closed _
    have hY2 : Der t U ΓY2 (Y.liftN 2) (Y.liftN 2) (.sort u) := by
      simpa [ΓY2, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using (hY.weak ht.closed _).weak ht.closed _
    have hXY2 : Der t U ΓX2 (X.liftN 2) (Y.liftN 2) (.sort u) := by
      simpa [ΓX2, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using (hXY.weak ht.closed _).weak ht.closed _
    have hrX2 : Der t U ΓX2 (.bvar 1) (.bvar 1) (.forallE (X.liftN 2) (.forallE (X.liftN 2).lift (.sort .zero))) := by
      simpa [ΓX2, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := ΓX2) (.succ .zeroC))
    have hrY2 : Der t U ΓY2 (.bvar 1) (.bvar 1) (.forallE (Y.liftN 2) (.forallE (Y.liftN 2).lift (.sort .zero))) := by
      simpa [ΓY2, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := ΓY2) (.succ .zeroC))
    refine GenLR.tyDefEq_forallE (Der.relType ht.closed hX)
      (Derives.forallEDF hXw (QuotStructTheory.quot_app2_congr ht hu hu rfl hX2 hrX2))
      (Der.relType ht.closed hY)
      (Derives.forallEDF hYw (QuotStructTheory.quot_app2_congr ht hu hu rfl hY2 hrY2))
      (TypePath.one (Der.relType ht.closed hXY))
      (TypePath.one (Derives.forallEDF hXYw (QuotStructTheory.quot_app2_congr ht hu hu rfl hXY2 hrX2)))
      hc1 htc1
      (fun hd2 htd2 => tyDefEq_relType hXY hp1 (LE_InterpWith.sort_le hd1) hLR_XY
        (fun h => LE_InterpWith.bvar_iff.1 h) hd2 htd2)
      (fun {k2 d2 p2 c2 r₁ r₂} _ _ hr12 _ hc2 htc2 => ?_)
    have h_in2 : ∀ {Z₁ Z₂ S₁ S₂ : Expr}, Der t U Γ₀ Z₁ Z₂ (.sort u) →
        (GenLR t true ht.closed U Γ₀).DefEq Z₁ Z₂ (.sort u) p1 d1 →
        Der t U Γ₀ S₁ S₂ (.forallE Z₁ (.forallE Z₁.lift (.sort .zero))) →
        (GenLR t true ht.closed U Γ₀).TyDefEq
          (.forallE Z₁ (.app (.app (.const quotName [u]) Z₁.lift) S₁.lift))
          (.forallE Z₂ (.app (.app (.const quotName [u]) Z₂.lift) S₂.lift)) c2 := by
      intro Z₁ Z₂ S₁ S₂ hZ hLR_Z hS
      have hZ1w : Der t U (.cdecl Z₁ :: Γ₀) Z₁.lift Z₁.lift (.sort u) := by
        simpa [Expr.lift, Expr.liftN] using hZ.left.weak ht.closed _
      have hZ2w : Der t U (.cdecl Z₂ :: Γ₀) Z₂.lift Z₂.lift (.sort u) := by
        simpa [Expr.lift, Expr.liftN] using hZ.right.weak ht.closed _
      have hZw : Der t U (.cdecl Z₁ :: Γ₀) Z₁.lift Z₂.lift (.sort u) := by
        simpa [Expr.lift, Expr.liftN] using hZ.weak ht.closed _
      have hS1w : Der t U (.cdecl Z₁ :: Γ₀) S₁.lift S₁.lift (.forallE Z₁.lift (.forallE Z₁.lift.lift (.sort .zero))) := by
        simpa [Expr.lift, Expr.liftN, lift_liftN11] using hS.left.weak ht.closed (.cdecl Z₁)
      have hS2w : Der t U (.cdecl Z₂ :: Γ₀) S₂.lift S₂.lift (.forallE Z₂.lift (.forallE Z₂.lift.lift (.sort .zero))) := by
        simpa [Expr.lift, Expr.liftN, lift_liftN11] using
          (Derives.defeqDF (Der.relType ht.closed hZ) hS.right).weak ht.closed (.cdecl Z₂)
      have hSw : Der t U (.cdecl Z₁ :: Γ₀) S₁.lift S₂.lift (.forallE Z₁.lift (.forallE Z₁.lift.lift (.sort .zero))) := by
        simpa [Expr.lift, Expr.liftN, lift_liftN11] using hS.weak ht.closed (.cdecl Z₁)
      refine GenLR.tyDefEq_forallE hZ.left
        (QuotStructTheory.quot_app2_congr ht hu hu rfl hZ1w hS1w)
        hZ.right (QuotStructTheory.quot_app2_congr ht hu hu rfl hZ2w hS2w)
        (TypePath.one hZ) (TypePath.one (QuotStructTheory.quot_app2_congr ht hu hu rfl hZw hSw))
        hc2 htc2
        (fun hd3 htd3 => tyDefEq_of_sort_rebound ht.closed hp1 (LE_InterpWith.sort_le hd1)
          (LE_InterpWith.bvar_iff.1 hd3) htd3 hLR_Z)
        (fun {k3 _ _ c3 _ _} _ _ _ _ hc3 htc3 => by
          rcases QuotLE.quot_app2_inv hc3 with hbot | ⟨mα, hmα_bv, hc3_le⟩
          · have hcb : c3 = WShape.bot := TShape.le_bot.1 hbot
            subst hcb; cases k3 <;> exact ⟨trivial, trivial, trivial⟩
          · have hmα_le : mα ≤ p1.T := LE_InterpWith.bvar_iff.1 hmα_bv
            have hq_le := TShape.le_trans hc3_le (encQuotT_mono hmα_le)
            refine ⟨?_, ?_, ?_⟩
            · simpa [Expr.inst, Expr.inst_lift_self] using
                tyDefEq_quot_direct ht hu hu rfl hZ.left hZ.left hS.left hp1 (LE_InterpWith.sort_le hd1)
                  ((GenLR t true ht.closed U Γ₀).left hLR_Z) hq_le htc3
            · simpa [Expr.inst, Expr.inst_lift_self] using
                tyDefEq_quot_direct ht hu hu rfl hZ.right hZ.right
                  (Derives.defeqDF (Der.relType ht.closed hZ) hS.right) hp1 (LE_InterpWith.sort_le hd1)
                  ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_Z)) hq_le htc3
            · simpa [Expr.inst, Expr.inst_lift_self] using
                tyDefEq_quot_direct ht hu hu rfl hZ hZ.right hS hp1 (LE_InterpWith.sort_le hd1)
                  hLR_Z hq_le htc3)
    refine ⟨?_, ?_, ?_⟩
    · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
        h_in2 hX ((GenLR t true ht.closed U Γ₀).left hLR_XY) hr12
    · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
        h_in2 hY ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_XY))
          (Derives.defeqDF (Der.relType ht.closed hXY) hr12)
    · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
        h_in2 hXY hLR_XY hr12.left
  refine ⟨?_, ?_, ?_⟩
  · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
      h_in1 hα hLR_α
  · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
      h_in1 hα hLR_α
  · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
      h_in1 hα.left ((GenLR t true ht.closed U Γ₀).left hLR_α)

/-- Closed adequacy for `Quot.mk.{u₁} ≡ Quot.mk.{u₂}` at `canonicalQuotMkType.instL [u_T]`. -/
private theorem defEq_quotMk (ht : QuotStructTheory natOn t)
    {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    {uT u₁ u₂ : VLevel} {m a : WShape n}
    (huT : uT.WF U) (hu₁ : u₁.WF U) (hu₂ : u₂.WF U) (hu1T : u₁ ≈ uT) (hu2T : u₂ ≈ uT)
    (hM : QuotLE natOn ρ m.T (.const quotMkName [u₁]))
    (hA : QuotLE natOn ρ a.T (canonicalQuotMkType.instL [uT]))
    (hmem : m.HasType a) :
    (GenLR t true ht.closed U Γ₀).DefEq (.const quotMkName [u₁]) (.const quotMkName [u₂])
      (canonicalQuotMkType.instL [uT]) m a := by
  let _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  unfold canonicalQuotMkType at hA ⊢
  simp only [Expr.instL, List.map, VLevel.inst] at hA ⊢
  have h1 : Der t U Γ₀ (.sort uT) (.sort uT) (.sort (.succ uT)) := Derives.sortDF huT huT rfl
  let Γ1 := .cdecl (.sort uT) :: Γ₀
  have hα1 : Der t U Γ1 (.bvar 0) (.bvar 0) (.sort uT) := by
    simpa [Γ1, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ1) .zeroC)
  have hrel1 : Der t U Γ1 (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
      (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) (.sort (.imax uT (.imax uT (.succ .zero)))) := by
    simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using Der.relType ht.closed hα1
  let Γ2 := .cdecl (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) :: Γ1
  have hα2 : Der t U Γ2 (.bvar 1) (.bvar 1) (.sort uT) := by
    simpa [Γ2, Γ1, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
  let Γ3 := .cdecl (.bvar 1) :: Γ2
  have hα3 : Der t U Γ3 (.bvar 2) (.bvar 2) (.sort uT) := by
    simpa [Γ3, Γ2, Γ1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ (.succ .zeroC)))
  have hr3 : Der t U Γ3 (.bvar 1) (.bvar 1) (.forallE (.bvar 2) (.forallE (Expr.bvar 2).lift (.sort .zero))) := by
    simpa [Γ3, Γ2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ .zeroC))
  have hB1 := Derives.forallEDF hrel1 (Derives.forallEDF hα2 (QuotStructTheory.quot_app2_congr ht huT huT rfl hα3 hr3))
  -- Inner 1-binder step: `Quot.mk.{vL} αL rL ≡ Quot.mk.{vR} αR rR : αT → Quot.{uT} αT rT`
  have step2 : ∀ {k1 k2 : Nat} {d1 p1 : WShape k1} {m2 a2 : WShape k2} {p2 : TShape}
      {vL vR : VLevel} {αT αL αR rT rL rR : Expr},
      vL.WF U → vR.WF U → vL ≈ uT → vR ≈ uT →
      QuotLE natOn ρ d1.T (.sort uT) → p1.HasType d1 →
      Der t U Γ₀ αT αL (.sort uT) → Der t U Γ₀ αT αR (.sort uT) →
      (GenLR t true ht.closed U Γ₀).DefEq αT αT (.sort uT) p1 d1 →
      Der t U Γ₀ rT rL (.forallE αT (.forallE αT.lift (.sort .zero))) →
      Der t U Γ₀ rT rR (.forallE αT (.forallE αT.lift (.sort .zero))) →
      QuotLE natOn ((ρ.push p1.T).push p2) m2.T
        (.app (.app (.const quotMkName [u₁]) (.bvar 1)) (.bvar 0)) →
      QuotLE natOn ((ρ.push p1.T).push p2) a2.T
        (.forallE (.bvar 1) (.app (.app (.const quotName [uT]) (.bvar 2)) (.bvar 1))) →
      m2.HasType a2 →
      (GenLR t true ht.closed U Γ₀).DefEq
        (.app (.app (.const quotMkName [vL]) αL) rL)
        (.app (.app (.const quotMkName [vR]) αR) rR)
        (.forallE αT (.app (.app (.const quotName [uT]) αT.lift) rT.lift)) m2 a2 := by
    intro k1 k2 d1 p1 m2 a2 p2 vL vR αT αL αR rT rL rR hvL hvR hvLT hvRT hd1 hp1
      hαL hαR hLR_αT hrL hrR hm2 ha2 hmem2
    have hαT := hαL.left
    have hαTw : Der t U (.cdecl αT :: Γ₀) αT.lift αT.lift (.sort uT) := by
      simpa [Expr.lift, Expr.liftN] using hαT.weak ht.closed _
    have hrTw : Der t U (.cdecl αT :: Γ₀) rT.lift rT.lift (.forallE αT.lift (.forallE αT.lift.lift (.sort .zero))) := by
      simpa [Expr.lift, Expr.liftN, lift_liftN11] using hrL.left.weak ht.closed (.cdecl αT)
    have finish : ∀ {k3 : Nat} {d3 p3 m3 a3 : WShape k3} {wL wR : VLevel} {βL βR sL sR x₁ x₂ : Expr},
        wL.WF U → wR.WF U → wL ≈ uT → wR ≈ uT →
        Der t U Γ₀ αT βL (.sort uT) → Der t U Γ₀ αT βR (.sort uT) →
        Der t U Γ₀ rT sL (.forallE αT (.forallE αT.lift (.sort .zero))) →
        Der t U Γ₀ rT sR (.forallE αT (.forallE αT.lift (.sort .zero))) →
        QuotLE natOn ((ρ.push p1.T).push p2) d3.T (.bvar 1) →
        p3.HasType d3 → Der t U Γ₀ x₁ x₂ αT →
        (GenLR t true ht.closed U Γ₀).DefEq x₁ x₂ αT p3 d3 →
        QuotLE natOn (((ρ.push p1.T).push p2).push p3.T) m3.T
          (.app (.app (.app (.const quotMkName [u₁]) (.bvar 2)) (.bvar 1)) (.bvar 0)) →
        QuotLE natOn (((ρ.push p1.T).push p2).push p3.T) a3.T
          (.app (.app (.const quotName [uT]) (.bvar 2)) (.bvar 1)) →
        m3.HasType a3 →
        (GenLR t true ht.closed U Γ₀).DefEq
          (.app (.app (.app (.const quotMkName [wL]) βL) sL) x₁)
          (.app (.app (.app (.const quotMkName [wR]) βR) sR) x₂)
          (.app (.app (.const quotName [uT]) αT) rT) m3 a3 := by
      intro k3 d3 p3 m3 a3 wL wR βL βR sL sR x₁ x₂ hwL hwR hwLT hwRT hβL hβR hsL hsR
        hd3 hp3 hx hLR_x hm3 ha3 hmem3
      rcases QuotLE.quotMk_app3_inv hm3 with hbot | ⟨mx, hmx_bv, hm3_le⟩
      · have hmb : m3 = WShape.bot := TShape.le_bot.1 hbot
        subst hmb; exact (GenLR t true ht.closed U Γ₀).bot hmem3.isType
      · rcases QuotLE.quot_app2_inv ha3 with habot | ⟨mα, hmα_bv, ha3_le⟩
        · have hab : a3 = WShape.bot := TShape.le_bot.1 habot
          subst hab; cases k3 <;> trivial
        · exact defEq_quotMk_direct ht huT hwL hwR hwLT hwRT hαT hrL.left
            hβL.symm hβR.symm hsL.symm hsR.symm hx hp1 (LE_InterpWith.sort_le hd1) hLR_αT
            hp3 (LE_InterpWith.bvar_iff.1 hd3) hLR_x
            (TShape.le_trans hm3_le (encQuotMkT_mono (LE_InterpWith.bvar_iff.1 hmx_bv)))
            (TShape.le_trans ha3_le (encQuotT_mono (LE_InterpWith.bvar_iff.1 hmα_bv))) hmem3
    refine defEq_lam_step hαT (QuotStructTheory.quot_app2_congr ht huT huT rfl hαTw hrTw) ha2 hmem2
      (fun hd3 htd3 => tyDefEq_of_sort_rebound ht.closed hp1 (LE_InterpWith.sort_le hd1)
        (LE_InterpWith.bvar_iff.1 hd3) htd3 hLR_αT)
      (fun {k3 _ _ c3 _ _} _ _ _ _ hc3 htc3 => by
        rcases QuotLE.quot_app2_inv hc3 with hbot | ⟨mα, hmα_bv, hc3_le⟩
        · have hcb : c3 = WShape.bot := TShape.le_bot.1 hbot
          subst hcb; cases k3 <;> trivial
        · simpa [Expr.inst, Expr.inst_lift_self] using
            tyDefEq_quot_direct ht huT huT rfl hαT hαT hrL.left hp1 (LE_InterpWith.sort_le hd1) hLR_αT
              (TShape.le_trans hc3_le (encQuotT_mono (LE_InterpWith.bvar_iff.1 hmα_bv))) htc3)
      (fun {k3 d3 p3 g3 hnz3 f3 x₁ x₂} heq3 hd3 hp3 hx hLR_x hf3 hgp3 => by
        have hm3 : QuotLE natOn (((ρ.push p1.T).push p2).push p3.T) (g3.app p3).T
            (.app (.app (.app (.const quotMkName [u₁]) (.bvar 2)) (.bvar 1)) (.bvar 0)) := by
          have hm2' : QuotLE natOn ((ρ.push p1.T).push p2) (WShape.lam g3 hnz3).T
              (.app (.app (.const quotMkName [u₁]) (.bvar 1)) (.bvar 0)) := by rwa [← heq3]
          exact LE_InterpWith.app (hm2'.weak (x := p3.T)) (.bvar (TShape.le_refl p3.T))
            (TShape.app_lam_eqv g3 hnz3 p3).2
        simpa [Expr.inst, Expr.inst_lift_self] using
          ⟨finish hvL hvL hvLT hvLT hαL hαL hrL hrL hd3 hp3 hx hLR_x hm3 hf3 hgp3,
           finish hvR hvR hvRT hvRT hαR hαR hrR hrR hd3 hp3 hx hLR_x hm3 hf3 hgp3⟩)
      (fun {k3 d3 p3 g3 hnz3 f3 x₁} heq3 hd3 hp3 hx hLR_x hf3 hgp3 => by
        have hm3 : QuotLE natOn (((ρ.push p1.T).push p2).push p3.T) (g3.app p3).T
            (.app (.app (.app (.const quotMkName [u₁]) (.bvar 2)) (.bvar 1)) (.bvar 0)) := by
          have hm2' : QuotLE natOn ((ρ.push p1.T).push p2) (WShape.lam g3 hnz3).T
              (.app (.app (.const quotMkName [u₁]) (.bvar 1)) (.bvar 0)) := by rwa [← heq3]
          exact LE_InterpWith.app (hm2'.weak (x := p3.T)) (.bvar (TShape.le_refl p3.T))
            (TShape.app_lam_eqv g3 hnz3 p3).2
        simpa [Expr.inst, Expr.inst_lift_self] using
          finish hvL hvR hvLT hvRT hαL hαR hrL hrR hd3 hp3 hx hLR_x hm3 hf3 hgp3)
  -- Middle 2-binder step: `Quot.mk.{vL} αL ≡ Quot.mk.{vR} αR`
  have step1 : ∀ {k1 : Nat} {d1 p1 m1 a1 : WShape k1}
      {vL vR : VLevel} {αT αL αR : Expr},
      vL.WF U → vR.WF U → vL ≈ uT → vR ≈ uT →
      QuotLE natOn ρ d1.T (.sort uT) → p1.HasType d1 →
      Der t U Γ₀ αT αL (.sort uT) → Der t U Γ₀ αT αR (.sort uT) →
      (GenLR t true ht.closed U Γ₀).DefEq αT αT (.sort uT) p1 d1 →
      QuotLE natOn (ρ.push p1.T) m1.T (.app (.const quotMkName [u₁]) (.bvar 0)) →
      QuotLE natOn (ρ.push p1.T) a1.T
        (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
          (.forallE (.bvar 1) (.app (.app (.const quotName [uT]) (.bvar 2)) (.bvar 1)))) →
      m1.HasType a1 →
      (GenLR t true ht.closed U Γ₀).DefEq (.app (.const quotMkName [vL]) αL) (.app (.const quotMkName [vR]) αR)
        (.forallE (.forallE αT (.forallE αT.lift (.sort .zero)))
          (.forallE αT.lift (.app (.app (.const quotName [uT]) (αT.liftN 2)) (.bvar 1)))) m1 a1 := by
    intro k1 d1 p1 m1 a1 vL vR αT αL αR hvL hvR hvLT hvRT hd1 hp1 hαL hαR hLR_αT hm1 ha1 hmem1
    have hαT := hαL.left
    have hαTw : Der t U (.cdecl (.forallE αT (.forallE αT.lift (.sort .zero))) :: Γ₀) αT.lift αT.lift (.sort uT) := by
      simpa [Expr.lift, Expr.liftN] using hαT.weak ht.closed _
    let ΓT2 := .cdecl αT.lift :: .cdecl (.forallE αT (.forallE αT.lift (.sort .zero))) :: Γ₀
    have hαT2 : Der t U ΓT2 (αT.liftN 2) (αT.liftN 2) (.sort uT) := by
      simpa [ΓT2, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using (hαT.weak ht.closed _).weak ht.closed _
    have hrT2 : Der t U ΓT2 (.bvar 1) (.bvar 1) (.forallE (αT.liftN 2) (.forallE (αT.liftN 2).lift (.sort .zero))) := by
      simpa [ΓT2, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := ΓT2) (.succ .zeroC))
    refine defEq_lam_step (Der.relType ht.closed hαT)
      (Derives.forallEDF hαTw (QuotStructTheory.quot_app2_congr ht huT huT rfl hαT2 hrT2)) ha1 hmem1
      (fun hd2 htd2 => tyDefEq_relType hαT hp1 (LE_InterpWith.sort_le hd1) hLR_αT
        (fun h => LE_InterpWith.bvar_iff.1 h) hd2 htd2)
      (fun {k2 _ _ c2 r₁ r₂} _ _ hr12 _ hc2 htc2 => by
        have hαTw1 : Der t U (.cdecl αT :: Γ₀) αT.lift αT.lift (.sort uT) := by
          simpa [Expr.lift, Expr.liftN] using hαT.weak ht.closed (.cdecl αT)
        have hr1w : Der t U (.cdecl αT :: Γ₀) r₁.lift r₁.lift (.forallE αT.lift (.forallE αT.lift.lift (.sort .zero))) := by
          simpa [Expr.lift, Expr.liftN, lift_liftN11] using hr12.left.weak ht.closed (.cdecl αT)
        have hr2w : Der t U (.cdecl αT :: Γ₀) r₂.lift r₂.lift (.forallE αT.lift (.forallE αT.lift.lift (.sort .zero))) := by
          simpa [Expr.lift, Expr.liftN, lift_liftN11] using hr12.right.weak ht.closed (.cdecl αT)
        have hr12w : Der t U (.cdecl αT :: Γ₀) r₁.lift r₂.lift (.forallE αT.lift (.forallE αT.lift.lift (.sort .zero))) := by
          simpa [Expr.lift, Expr.liftN, lift_liftN11] using hr12.weak ht.closed (.cdecl αT)
        simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
          GenLR.tyDefEq_forallE hαT (QuotStructTheory.quot_app2_congr ht huT huT rfl hαTw1 hr1w)
            hαT (QuotStructTheory.quot_app2_congr ht huT huT rfl hαTw1 hr2w)
            .same (TypePath.one (QuotStructTheory.quot_app2_congr ht huT huT rfl hαTw1 hr12w))
            hc2 htc2
            (fun hd3 htd3 => tyDefEq_of_sort_rebound ht.closed hp1 (LE_InterpWith.sort_le hd1)
              (LE_InterpWith.bvar_iff.1 hd3) htd3 hLR_αT)
            (fun {k3 _ _ c3 _ _} _ _ _ _ hc3 htc3 => by
              rcases QuotLE.quot_app2_inv hc3 with hbot | ⟨mα, hmα_bv, hc3_le⟩
              · have hcb : c3 = WShape.bot := TShape.le_bot.1 hbot
                subst hcb; cases k3 <;> exact ⟨trivial, trivial, trivial⟩
              · have hq_le := TShape.le_trans hc3_le (encQuotT_mono (LE_InterpWith.bvar_iff.1 hmα_bv))
                refine ⟨?_, ?_, ?_⟩
                · simpa [Expr.inst, Expr.inst_lift_self] using
                    tyDefEq_quot_direct ht huT huT rfl hαT hαT hr12.left hp1 (LE_InterpWith.sort_le hd1) hLR_αT hq_le htc3
                · simpa [Expr.inst, Expr.inst_lift_self] using
                    tyDefEq_quot_direct ht huT huT rfl hαT hαT hr12.right hp1 (LE_InterpWith.sort_le hd1) hLR_αT hq_le htc3
                · simpa [Expr.inst, Expr.inst_lift_self] using
                    tyDefEq_quot_direct ht huT huT rfl hαT hαT hr12 hp1 (LE_InterpWith.sort_le hd1) hLR_αT hq_le htc3))
      (fun {k2 d2 p2 g2 hnz2 f2 r₁ r₂} heq2 _ _ hr12 _ hf2 hgp2 => by
        have hm2 : QuotLE natOn ((ρ.push p1.T).push p2.T) (g2.app p2).T
            (.app (.app (.const quotMkName [u₁]) (.bvar 1)) (.bvar 0)) := by
          have hm1' : QuotLE natOn (ρ.push p1.T) (WShape.lam g2 hnz2).T
              (.app (.const quotMkName [u₁]) (.bvar 0)) := by rwa [← heq2]
          exact LE_InterpWith.app (hm1'.weak (x := p2.T)) (.bvar (TShape.le_refl p2.T))
            (TShape.app_lam_eqv g2 hnz2 p2).2
        simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
          ⟨step2 hvL hvL hvLT hvLT hd1 hp1 hαL hαL hLR_αT hr12.left hr12 hm2 hf2 hgp2,
           step2 hvR hvR hvRT hvRT hd1 hp1 hαR hαR hLR_αT hr12.left hr12 hm2 hf2 hgp2⟩)
      (fun {k2 d2 p2 g2 hnz2 f2 r₁} heq2 _ _ hr1 _ hf2 hgp2 => by
        have hm2 : QuotLE natOn ((ρ.push p1.T).push p2.T) (g2.app p2).T
            (.app (.app (.const quotMkName [u₁]) (.bvar 1)) (.bvar 0)) := by
          have hm1' : QuotLE natOn (ρ.push p1.T) (WShape.lam g2 hnz2).T
              (.app (.const quotMkName [u₁]) (.bvar 0)) := by rwa [← heq2]
          exact LE_InterpWith.app (hm1'.weak (x := p2.T)) (.bvar (TShape.le_refl p2.T))
            (TShape.app_lam_eqv g2 hnz2 p2).2
        simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
          step2 hvL hvR hvLT hvRT hd1 hp1 hαL hαR hLR_αT hr1 hr1 hm2 hf2 hgp2)
  -- Outer binder: `α : Sort uT`
  refine defEq_lam_step h1 hB1 hA hmem
    (fun hd htd => GenLR.tyDefEq_sort rfl hd htd)
    (fun {k1 d1 p1 c1 α₁ α₂} hd1 hp1 hα hLR_α hc1 htc1 => by
      have hty := tyDefEq_quotMkType ht (Γ₀ := Γ₀) huT (a := WShape.forallE d1 (WShapeFun.single p1 c1))
        (LE_InterpWith.forallE_single (by simpa [canonicalQuotMkType, Expr.instL, List.map, VLevel.inst] using hd1) hp1
          (by simpa [canonicalQuotMkType, Expr.instL, List.map, VLevel.inst] using hc1))
        (WShape.HasType.forallE_sort.2 (WShape.HasTypePi.of_forall (WShape.HasDom.single hp1) fun x _ => by
          by_cases hx : p1 ≤ x
          · rw [WShapeFun.app_single_ge hx]; exact htc1
          · rw [WShapeFun.app_single_not_ge hx]; exact WShape.HasType.bot_sort))
      have hty' : (GenLR t true ht.closed U Γ₀).TyDefEq
          (.forallE (.sort uT)
            (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
              (.forallE (.bvar 1) (.app (.app (.const quotName [uT]) (.bvar 2)) (.bvar 1)))))
          (.forallE (.sort uT)
            (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
              (.forallE (.bvar 1) (.app (.app (.const quotName [uT]) (.bvar 2)) (.bvar 1)))))
          (WShape.forallE d1 (WShapeFun.single p1 c1)) := by
        simpa [canonicalQuotMkType, Expr.instL, List.map, VLevel.inst] using hty
      obtain ⟨B₁, F₁, B₂, F₂, _, _, _, _, r1, r2, _, _, _, _, _, _, _, _, _, hE⟩ :=
        GenLRS.tyDefEq_forallE_inv (IH := GenLR t true ht.closed U Γ₀) hty'
      have e1 := QuotWHNF.forallE.whRedS r1
      have e2 := QuotWHNF.forallE.whRedS r2
      injection e1 with hb1 hf1; injection e2 with hb2 hf2
      subst hb1; subst hf1; subst hb2; subst hf2
      have hres := (hE.1 hp1 (by simpa [List.getD] using hα) (by simpa [List.getD] using hLR_α)).1
      rw [WShapeFun.app_single_ge (WShape.le_refl p1)] at hres
      simpa [List.getD] using hres)
    (fun {k1 d1 p1 g1 hnz1 f1 α₁ α₂} heq1 hd1 hp1 hα hLR_α hf1 hgp1 => by
      have hm1 : QuotLE natOn (ρ.push p1.T) (g1.app p1).T (.app (.const quotMkName [u₁]) (.bvar 0)) := by
        have hM' : QuotLE natOn ρ (WShape.lam g1 hnz1).T (.const quotMkName [u₁]) := by rwa [← heq1]
        exact LE_InterpWith.app (hM'.weak (x := p1.T)) (.bvar (TShape.le_refl p1.T))
          (TShape.app_lam_eqv g1 hnz1 p1).2
      simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
        ⟨step1 hu₁ hu₁ hu1T hu1T hd1 hp1 hα.left hα ((GenLR t true ht.closed U Γ₀).left hLR_α) hm1 hf1 hgp1,
         step1 hu₂ hu₂ hu2T hu2T hd1 hp1 hα.left hα ((GenLR t true ht.closed U Γ₀).left hLR_α) hm1 hf1 hgp1⟩)
    (fun {k1 d1 p1 g1 hnz1 f1 α₁} heq1 hd1 hp1 hα hLR_α hf1 hgp1 => by
      have hm1 : QuotLE natOn (ρ.push p1.T) (g1.app p1).T (.app (.const quotMkName [u₁]) (.bvar 0)) := by
        have hM' : QuotLE natOn ρ (WShape.lam g1 hnz1).T (.const quotMkName [u₁]) := by rwa [← heq1]
        exact LE_InterpWith.app (hM'.weak (x := p1.T)) (.bvar (TShape.le_refl p1.T))
          (TShape.app_lam_eqv g1 hnz1 p1).2
      simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
        step1 hu₁ hu₂ hu1T hu2T hd1 hp1 hα hα hLR_α hm1 hf1 hgp1)

/-- `TyDefEq` for the invariance-proof hypothesis `quotLiftInvTy v α₁ r₁ β₁ f₁ ≡ quotLiftInvTy v α₂ r₂ β₂ f₂`. -/
private theorem tyDefEq_quotInvTy (ht : QuotStructTheory natOn t)
    {U n nα nr : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    {u v : VLevel} {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ : Expr}
    {pα aα : WShape nα} {pr dr : WShape nr} {a : WShape n}
    (hv : v.WF U)
    (hα : Der t U Γ₀ α₁ α₂ (.sort u))
    (hr : Der t U Γ₀ r₁ r₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))))
    (hβ : Der t U Γ₀ β₁ β₂ (.sort v))
    (hf : Der t U Γ₀ f₁ f₂ (.forallE α₁ β₁.lift))
    (hpα : pα.HasType aα) (haα : aα.T ≤ TShape.sort (vlevelNonZero u))
    (hLR_α : (GenLR t true ht.closed U Γ₀).DefEq α₁ α₂ (.sort u) pα aα)
    (hpr : pr.HasType dr)
    (hdr : QuotLE natOn ρ dr.T (.forallE (.bvar 3) (.forallE (.bvar 4) (.sort .zero))))
    (hLR_r : (GenLR t true ht.closed U Γ₀).DefEq r₁ r₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))) pr dr)
    (hρ_α : ∀ {d : TShape}, QuotLE natOn ρ d (.bvar 3) → d ≤ pα.T)
    (hρ_r : ∀ {d : TShape}, QuotLE natOn ρ d (.bvar 2) → d ≤ pr.T)
    (ha : QuotLE natOn ρ a.T (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)))
    (hta : a.HasType WShape.type) :
    (GenLR t true ht.closed U Γ₀).TyDefEq
      (quotLiftInvTy v α₁ r₁ β₁ f₁) (quotLiftInvTy v α₂ r₂ β₂ f₂) a := by
  let _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  have hα₁ := hα.left; have hα₂ := hα.right
  have hr₁ := hr.left
  have hr₂ : Der t U Γ₀ r₂ r₂ (.forallE α₂ (.forallE α₂.lift (.sort .zero))) :=
    Derives.defeqDF (Der.relType ht.closed hα) hr.right
  have hβ₁ := hβ.left; have hβ₂ := hβ.right
  have hf₁ := hf.left
  have hf₂ : Der t U Γ₀ f₂ f₂ (.forallE α₂ β₂.lift) :=
    Derives.defeqDF (Derives.forallEDF hα (by simpa [Expr.lift, Expr.liftN] using hβ.weak ht.closed _)) hf.right
  -- Helper: formed inner 2-binder body `∀ (b : α) (_ : r a b), Eq β (f a) (f b)`
  have hBody_form : ∀ {Γ' : List LocalDecl} {X₁ X₂ R₁ R₂ B₁ B₂ F₁ F₂ : Expr},
      Der t U Γ' X₁ X₂ (.sort u) →
      Der t U Γ' R₁ R₂ (.forallE X₁ (.forallE X₁.lift (.sort .zero))) →
      Der t U Γ' B₁ B₂ (.sort v) →
      Der t U Γ' F₁ F₂ (.forallE X₁ B₁.lift) →
      Der t U (.cdecl X₁ :: Γ')
        (.forallE X₁.lift (.forallE (.app (.app (R₁.liftN 2) (.bvar 1)) (.bvar 0))
          (.app (.app (.app (.const eqName [v]) (B₁.liftN 3)) (.app (F₁.liftN 3) (.bvar 2)))
            (.app (F₁.liftN 3) (.bvar 1)))))
        (.forallE X₂.lift (.forallE (.app (.app (R₂.liftN 2) (.bvar 1)) (.bvar 0))
          (.app (.app (.app (.const eqName [v]) (B₂.liftN 3)) (.app (F₂.liftN 3) (.bvar 2)))
            (.app (F₂.liftN 3) (.bvar 1)))))
        (.sort (.imax u (.imax .zero .zero))) := by
    intro Γ' X₁ X₂ R₁ R₂ B₁ B₂ F₁ F₂ hX hR hB hF
    let G1 := .cdecl X₁ :: Γ'
    have hXw : Der t U G1 X₁.lift X₂.lift (.sort u) := by simpa [G1, Expr.lift, Expr.liftN] using hX.weak ht.closed _
    let G2 := .cdecl X₁.lift :: G1
    have hR2 : Der t U G2 (R₁.liftN 2) (R₂.liftN 2) (.forallE (X₁.liftN 2) (.forallE (X₁.liftN 2).lift (.sort .zero))) := by
      simpa [G2, G1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using (hR.weak ht.closed _).weak ht.closed _
    have ha2 : Der t U G2 (.bvar 1) (.bvar 1) (X₁.liftN 2) := by
      simpa [G2, G1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := G2) (.succ .zeroC))
    have hb2 : Der t U G2 (.bvar 0) (.bvar 0) (X₁.liftN 2) := by
      simpa [G2, G1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := G2) .zeroC)
    have hrab2 : Der t U G2 (.app (.app (R₁.liftN 2) (.bvar 1)) (.bvar 0))
        (.app (.app (R₂.liftN 2) (.bvar 1)) (.bvar 0)) (.sort .zero) := by
      have s1 := Derives.appDF hR2 ha2
      exact Derives.appDF (by simpa [Expr.inst, Expr.inst_lift_self] using s1) hb2
    let G3 := .cdecl (.app (.app (R₁.liftN 2) (.bvar 1)) (.bvar 0)) :: G2
    have hB3 : Der t U G3 (B₁.liftN 3) (B₂.liftN 3) (.sort v) := by
      simpa [G3, G2, G1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
        ((hB.weak ht.closed _).weak ht.closed _).weak ht.closed _
    have hF3 : Der t U G3 (F₁.liftN 3) (F₂.liftN 3) (.forallE (X₁.liftN 3) (B₁.liftN 3).lift) := by
      simpa [G3, G2, G1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
        ((hF.weak ht.closed _).weak ht.closed _).weak ht.closed _
    have ha3 : Der t U G3 (.bvar 2) (.bvar 2) (X₁.liftN 3) := by
      simpa [G3, G2, G1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := G3) (.succ (.succ .zeroC)))
    have hb3 : Der t U G3 (.bvar 1) (.bvar 1) (X₁.liftN 3) := by
      simpa [G3, G2, G1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := G3) (.succ .zeroC))
    have hfa3 : Der t U G3 (.app (F₁.liftN 3) (.bvar 2)) (.app (F₂.liftN 3) (.bvar 2)) (B₁.liftN 3) := by
      simpa [Expr.inst, Expr.inst_lift_self] using Derives.appDF hF3 ha3
    have hfb3 : Der t U G3 (.app (F₁.liftN 3) (.bvar 1)) (.app (F₂.liftN 3) (.bvar 1)) (B₁.liftN 3) := by
      simpa [Expr.inst, Expr.inst_lift_self] using Derives.appDF hF3 hb3
    exact Derives.forallEDF hXw (Derives.forallEDF hrab2 (eq_app3_congr ht hv hB3 hfa3 hfb3))
  -- Binder 1: `a : α`
  unfold quotLiftInvTy at ha ⊢
  refine GenLR.tyDefEq_forallE hα₁ (hBody_form hα₁ hr₁ hβ₁ hf₁) hα₂ (hBody_form hα₂ hr₂ hβ₂ hf₂)
    (TypePath.one hα) (TypePath.one (hBody_form hα hr hβ hf)) ha hta
    (fun hd1 htd1 => tyDefEq_of_sort_rebound ht.closed hpα haα (hρ_α hd1) htd1 hLR_α)
    (fun {k1 d1 p1 c1 x₁ x₂} hd1 hp1 hx hLR_x hc1 htc1 => ?_)
  -- Inner 2-binder helper for `(αL, αR, rL, rR, βL, βR, fL, fR, xL, xR)`
  have h_in2 : ∀ {XL XR RL RR BL BR FL FR aL aR : Expr},
      Der t U Γ₀ XL XR (.sort u) → Der t U Γ₀ α₁ XL (.sort u) →
      (GenLR t true ht.closed U Γ₀).DefEq α₁ XL (.sort u) pα aα →
      (GenLR t true ht.closed U Γ₀).DefEq XL XR (.sort u) pα aα →
      Der t U Γ₀ RL RR (.forallE α₁ (.forallE α₁.lift (.sort .zero))) →
      (GenLR t true ht.closed U Γ₀).DefEq RL RR (.forallE α₁ (.forallE α₁.lift (.sort .zero))) pr dr →
      Der t U Γ₀ BL BR (.sort v) → Der t U Γ₀ β₁ BL (.sort v) →
      Der t U Γ₀ FL FR (.forallE α₁ β₁.lift) →
      Der t U Γ₀ aL aR α₁ →
      (GenLR t true ht.closed U Γ₀).DefEq aL aR α₁ p1 d1 →
      (GenLR t true ht.closed U Γ₀).TyDefEq
        (.forallE XL (.forallE (.app (.app RL.lift aL.lift) (.bvar 0))
          (.app (.app (.app (.const eqName [v]) (BL.liftN 2)) (.app (FL.liftN 2) (aL.liftN 2)))
            (.app (FL.liftN 2) (.bvar 1)))))
        (.forallE XR (.forallE (.app (.app RR.lift aR.lift) (.bvar 0))
          (.app (.app (.app (.const eqName [v]) (BR.liftN 2)) (.app (FR.liftN 2) (aR.liftN 2)))
            (.app (FR.liftN 2) (.bvar 1))))) c1 := by
    intro XL XR RL RR BL BR FL FR aL aR hX hαXL hLR_αXL hLR_X hR hLR_R hB hβBL hF ha_lr hLR_a
    have hXL := hX.left; have hXR := hX.right
    have hαXR : Der t U Γ₀ α₁ XR (.sort u) := hαXL.trans hX
    have hβBR : Der t U Γ₀ β₁ BR (.sort v) := hβBL.trans hB
    have hBody1 : ∀ {Y₁ Y₂ S₁ S₂ C₁ C₂ G₁ G₂ u₁ u₂ : Expr},
        Der t U Γ₀ Y₁ Y₂ (.sort u) → Der t U Γ₀ α₁ Y₁ (.sort u) →
        Der t U Γ₀ S₁ S₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))) →
        Der t U Γ₀ C₁ C₂ (.sort v) → Der t U Γ₀ β₁ C₁ (.sort v) →
        Der t U Γ₀ G₁ G₂ (.forallE α₁ β₁.lift) → Der t U Γ₀ u₁ u₂ α₁ →
        Der t U (.cdecl Y₁ :: Γ₀)
          (.forallE (.app (.app S₁.lift u₁.lift) (.bvar 0))
            (.app (.app (.app (.const eqName [v]) (C₁.liftN 2)) (.app (G₁.liftN 2) (u₁.liftN 2)))
              (.app (G₁.liftN 2) (.bvar 1))))
          (.forallE (.app (.app S₂.lift u₂.lift) (.bvar 0))
            (.app (.app (.app (.const eqName [v]) (C₂.liftN 2)) (.app (G₂.liftN 2) (u₂.liftN 2)))
              (.app (G₂.liftN 2) (.bvar 1))))
          (.sort (.imax .zero .zero)) := by
      intro Y₁ Y₂ S₁ S₂ C₁ C₂ G₁ G₂ u₁ u₂ hY hαY hS hC hβC hG hu_d
      let H1 := .cdecl Y₁ :: Γ₀
      have hS1 : Der t U H1 S₁.lift S₂.lift (.forallE α₁.lift (.forallE α₁.lift.lift (.sort .zero))) := by
        simpa [H1, Expr.lift, Expr.liftN, lift_liftN11] using hS.weak ht.closed (.cdecl Y₁)
      have hu1 : Der t U H1 u₁.lift u₂.lift α₁.lift := by
        simpa [H1, Expr.lift, Expr.liftN] using hu_d.weak ht.closed (.cdecl Y₁)
      have hb1 : Der t U H1 (.bvar 0) (.bvar 0) α₁.lift :=
        Derives.defeqDF (by simpa [H1, Expr.lift, Expr.liftN] using hαY.symm.weak ht.closed (.cdecl Y₁))
          (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := H1) .zeroC)
      have hSu : Der t U H1 (.app (.app S₁.lift u₁.lift) (.bvar 0))
          (.app (.app S₂.lift u₂.lift) (.bvar 0)) (.sort .zero) := by
        have s1 := Derives.appDF hS1 hu1
        exact Derives.appDF (by simpa [Expr.inst, Expr.inst_lift_self] using s1) hb1
      let H2 := .cdecl (.app (.app S₁.lift u₁.lift) (.bvar 0)) :: H1
      have hC2 : Der t U H2 (C₁.liftN 2) (C₂.liftN 2) (.sort v) := by
        simpa [H2, H1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using (hC.weak ht.closed _).weak ht.closed _
      have hG2 : Der t U H2 (G₁.liftN 2) (G₂.liftN 2) (.forallE (α₁.liftN 2) (β₁.liftN 2).lift) := by
        simpa [H2, H1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using (hG.weak ht.closed _).weak ht.closed _
      have hu2 : Der t U H2 (u₁.liftN 2) (u₂.liftN 2) (α₁.liftN 2) := by
        simpa [H2, H1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using (hu_d.weak ht.closed _).weak ht.closed _
      have hb2 : Der t U H2 (.bvar 1) (.bvar 1) (α₁.liftN 2) :=
        Derives.defeqDF (by simpa [H2, H1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using (hαY.symm.weak ht.closed _).weak ht.closed _)
          (by simpa [H2, H1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
            (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := H2) (.succ .zeroC)))
      have hβC2 : Der t U H2 (β₁.liftN 2) (C₁.liftN 2) (.sort v) := by
        simpa [H2, H1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using (hβC.weak ht.closed _).weak ht.closed _
      have hGu : Der t U H2 (.app (G₁.liftN 2) (u₁.liftN 2)) (.app (G₂.liftN 2) (u₂.liftN 2)) (C₁.liftN 2) :=
        Derives.defeqDF hβC2 (by simpa [Expr.inst, Expr.inst_lift_self] using Derives.appDF hG2 hu2)
      have hGb : Der t U H2 (.app (G₁.liftN 2) (.bvar 1)) (.app (G₂.liftN 2) (.bvar 1)) (C₁.liftN 2) :=
        Derives.defeqDF hβC2 (by simpa [Expr.inst, Expr.inst_lift_self] using Derives.appDF hG2 hb2)
      exact Derives.forallEDF hSu (eq_app3_congr ht hv hC2 hGu hGb)
    refine GenLR.tyDefEq_forallE hXL (hBody1 hXL hαXL hR.left hB.left hβBL hF.left ha_lr.left)
      hXR (hBody1 hXR hαXR hR.right hB.right hβBR hF.right ha_lr.right)
      (TypePath.one hX) (TypePath.one (hBody1 hX hαXL hR hB hβBL hF ha_lr)) hc1 htc1
      (fun hd2 htd2 => tyDefEq_of_sort_rebound ht.closed hpα haα (hρ_α (LE_InterpWith.weak_iff.1 hd2)) htd2 hLR_X)
      (fun {k2 d2 p2 c2 y₁ y₂} hd2 hp2 hy hLR_y hc2 htc2 => ?_)
    have hy_α1 : Der t U Γ₀ y₁ y₂ α₁ := Derives.defeqDF hαXL.symm hy
    have hLR_y_α1 : (GenLR t true ht.closed U Γ₀).DefEq y₁ y₂ α₁ p2 d2 :=
      (GenLR t true ht.closed U Γ₀).conv
        (tyDefEq_of_sort_rebound ht.closed hpα haα (hρ_α (LE_InterpWith.weak_iff.1 hd2)) hp2.isType
          ((GenLR t true ht.closed U Γ₀).symm hLR_αXL)) hLR_y
    have h_in3 : ∀ {S₁ S₂ C₁ C₂ G₁ G₂ u₁ u₂ v₁ v₂ : Expr},
        Der t U Γ₀ S₁ S₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))) →
        (GenLR t true ht.closed U Γ₀).DefEq S₁ S₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))) pr dr →
        Der t U Γ₀ C₁ C₂ (.sort v) → Der t U Γ₀ β₁ C₁ (.sort v) →
        Der t U Γ₀ G₁ G₂ (.forallE α₁ β₁.lift) →
        Der t U Γ₀ u₁ u₂ α₁ → (GenLR t true ht.closed U Γ₀).DefEq u₁ u₂ α₁ p1 d1 →
        Der t U Γ₀ v₁ v₂ α₁ → (GenLR t true ht.closed U Γ₀).DefEq v₁ v₂ α₁ p2 d2 →
        (GenLR t true ht.closed U Γ₀).TyDefEq
          (.forallE (.app (.app S₁ u₁) v₁)
            (.app (.app (.app (.const eqName [v]) C₁.lift) (.app G₁.lift u₁.lift)) (.app G₁.lift v₁.lift)))
          (.forallE (.app (.app S₂ u₂) v₂)
            (.app (.app (.app (.const eqName [v]) C₂.lift) (.app G₂.lift u₂.lift)) (.app G₂.lift v₂.lift))) c2 := by
      intro S₁ S₂ C₁ C₂ G₁ G₂ u₁ u₂ v₁ v₂ hS hLR_S hC hβC hG hu_d hLR_u hv_d hLR_v
      have hSuv : Der t U Γ₀ (.app (.app S₁ u₁) v₁) (.app (.app S₂ u₂) v₂) (.sort .zero) := by
        have s1 := Derives.appDF hS hu_d
        exact Derives.appDF (by simpa [Expr.inst, Expr.inst_lift_self] using s1) hv_d
      have hEqD : ∀ {Γ' : List LocalDecl} {C₁' C₂' G₁' G₂' u₁' u₂' v₁' v₂' : Expr} (d : LocalDecl),
          Der t U Γ' C₁' C₂' (.sort v) → Der t U Γ' β₁ C₁' (.sort v) →
          Der t U Γ' G₁' G₂' (.forallE α₁ β₁.lift) →
          Der t U Γ' u₁' u₂' α₁ → Der t U Γ' v₁' v₂' α₁ →
          Der t U (d :: Γ')
            (.app (.app (.app (.const eqName [v]) C₁'.lift) (.app G₁'.lift u₁'.lift)) (.app G₁'.lift v₁'.lift))
            (.app (.app (.app (.const eqName [v]) C₂'.lift) (.app G₂'.lift u₂'.lift)) (.app G₂'.lift v₂'.lift))
            (.sort .zero) := by
        intro Γ' C₁' C₂' G₁' G₂' u₁' u₂' v₁' v₂' d hC' hβC' hG' hu' hv'
        have hC'w : Der t U (d :: Γ') C₁'.lift C₂'.lift (.sort v) := by simpa [Expr.lift, Expr.liftN] using hC'.weak ht.closed d
        have hβC'w : Der t U (d :: Γ') β₁.lift C₁'.lift (.sort v) := by simpa [Expr.lift, Expr.liftN] using hβC'.weak ht.closed d
        have hG'w : Der t U (d :: Γ') G₁'.lift G₂'.lift (.forallE α₁.lift β₁.lift.lift) := by
          simpa [Expr.lift, Expr.liftN, lift_liftN11] using hG'.weak ht.closed d
        have hu'w : Der t U (d :: Γ') u₁'.lift u₂'.lift α₁.lift := by simpa [Expr.lift, Expr.liftN] using hu'.weak ht.closed d
        have hv'w : Der t U (d :: Γ') v₁'.lift v₂'.lift α₁.lift := by simpa [Expr.lift, Expr.liftN] using hv'.weak ht.closed d
        exact eq_app3_congr ht hv hC'w
          (Derives.defeqDF hβC'w (by simpa [Expr.inst, Expr.inst_lift_self] using Derives.appDF hG'w hu'w))
          (Derives.defeqDF hβC'w (by simpa [Expr.inst, Expr.inst_lift_self] using Derives.appDF hG'w hv'w))
      refine GenLR.tyDefEq_forallE hSuv.left
        (hEqD _ hC.left hβC hG.left hu_d.left hv_d.left)
        hSuv.right
        (hEqD _ hC.right (hβC.trans hC) hG.right hu_d.right hv_d.right)
        (TypePath.one hSuv)
        (TypePath.one (hEqD _ hC hβC hG hu_d hv_d))
        hc2 htc2
        (fun {k3 d3} hd3 htd3 => by
          cases hd3 with
          | bot hb =>
            have hdb : d3 = WShape.bot := TShape.le_bot.1 hb
            subst hdb; cases k3 <;> trivial
          | @app _ f0 a0 _ _ _ h1 hb hle =>
            cases h1 with
            | bot hb1 =>
              have hdb : d3 = WShape.bot := TShape.le_bot.1 (TShape.le_trans hle (by
                have h := TShape.app_mono hb1 (TShape.le_refl a0); rwa [TShape.app_bot_l] at h))
              subst hdb; cases k3 <;> trivial
            | app h0 ha h1le =>
              have h0_le : _ ≤ pr.T := hρ_r (LE_InterpWith.weak_iff.1 (LE_InterpWith.weak_iff.1 h0))
              have ha_le : _ ≤ p1.T := LE_InterpWith.bvar_iff.1 ha
              have hb_le : _ ≤ p2.T := LE_InterpWith.bvar_iff.1 hb
              have hd3_le : d3.T ≤ TShape.app (TShape.app pr.T p1.T) p2.T :=
                TShape.le_trans hle (TShape.app_mono (TShape.le_trans h1le (TShape.app_mono h0_le ha_le)) hb_le)
              exact tyDefEq_relApp hpα haα ((GenLR t true ht.closed U Γ₀).left hLR_α)
                hρ_α hpr hdr hLR_S hu_d hp1 (hρ_α hd1) hLR_u hv_d hp2
                (hρ_α (LE_InterpWith.weak_iff.1 hd2)) hLR_v htd3 hd3_le)
        (fun {k3 _ _ c3 _ _} _ _ _ _ hc3 _ => by
          have hcb : c3 = WShape.bot := TShape.le_bot.1 (eq_app3_bot ht hc3)
          subst hcb; cases k3 <;> exact ⟨trivial, trivial, trivial⟩)
    refine ⟨?_, ?_, ?_⟩
    · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
        h_in3 hR.left ((GenLR t true ht.closed U Γ₀).left hLR_R) hB.left hβBL hF.left ha_lr.left
          ((GenLR t true ht.closed U Γ₀).left hLR_a) hy_α1 hLR_y_α1
    · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
        h_in3 hR.right ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_R))
          hB.right hβBR hF.right ha_lr.right
          ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_a)) hy_α1 hLR_y_α1
    · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
        h_in3 hR hLR_R hB hβBL hF ha_lr hLR_a hy_α1.left ((GenLR t true ht.closed U Γ₀).left hLR_y_α1)
  refine ⟨?_, ?_, ?_⟩
  · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
      h_in2 hα₁ hα₁ ((GenLR t true ht.closed U Γ₀).left hLR_α) ((GenLR t true ht.closed U Γ₀).left hLR_α)
        hr₁ ((GenLR t true ht.closed U Γ₀).left hLR_r) hβ₁ hβ₁ hf₁ hx hLR_x
  · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
      h_in2 hα₂ hα hLR_α ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_α))
        hr.right ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_r))
        hβ₂ hβ hf.right hx hLR_x
  · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
      h_in2 hα hα₁ ((GenLR t true ht.closed U Γ₀).left hLR_α) hLR_α hr hLR_r hβ hβ₁ hf hx.left
        ((GenLR t true ht.closed U Γ₀).left hLR_x)

/-- `TyDefEq` for `Quot.ind.{u}`'s type `canonicalQuotIndType.instL [u]`. -/
private theorem tyDefEq_quotIndType (ht : QuotStructTheory natOn t)
    {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation} {u : VLevel} {a : WShape n}
    (hu : u.WF U)
    (ha : QuotLE natOn ρ a.T (canonicalQuotIndType.instL [u]))
    (hta : a.HasType WShape.type) :
    (GenLR t true ht.closed U Γ₀).TyDefEq
      (canonicalQuotIndType.instL [u]) (canonicalQuotIndType.instL [u]) a := by
  have _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  unfold canonicalQuotIndType at ha ⊢
  simp only [Expr.instL, List.map, VLevel.inst] at ha ⊢
  -- Helper: build `TyDefEq` for `β₁ (Quot.mk α₁ r₁ a₁) ≡ β₂ (Quot.mk α₂ r₂ a₂)` at `c`
  have hβ_mk_ty : ∀ {k1 k3 k4 kc : Nat} {d1 p1 : WShape k1} {d3 p3 : WShape k3}
      {d4 p4 : WShape k4} {c : WShape kc} {ρ3 : Valuation}
      {αT αL αR rT rL rR βL βR xL xR : Expr},
      QuotLE natOn ρ d1.T (.sort u) → p1.HasType d1 →
      Der t U Γ₀ αT αL (.sort u) → Der t U Γ₀ αT αR (.sort u) →
      (GenLR t true ht.closed U Γ₀).DefEq αT αT (.sort u) p1 d1 →
      Der t U Γ₀ rT rL (.forallE αT (.forallE αT.lift (.sort .zero))) →
      Der t U Γ₀ rT rR (.forallE αT (.forallE αT.lift (.sort .zero))) →
      p3.HasType d3 →
      QuotLE natOn ρ3 d3.T (.forallE (.app (.app (.const quotName [u]) (.bvar 1)) (.bvar 0)) (.sort .zero)) →
      (∀ {d : TShape}, QuotLE natOn ρ3 d (.bvar 1) → d ≤ p1.T) →
      (GenLR t true ht.closed U Γ₀).DefEq βL βR
        (.forallE (.app (.app (.const quotName [u]) αT) rT) (.sort .zero)) p3 d3 →
      p4.HasType d4 → d4.T ≤ p1.T →
      Der t U Γ₀ xL xR αT →
      (GenLR t true ht.closed U Γ₀).DefEq xL xR αT p4 d4 →
      c.HasType WShape.type →
      QuotLE natOn ((ρ3.push p3.T).push p4.T) c.T
        (.app (.bvar 1) (.app (.app (.app (.const quotMkName [u]) (.bvar 3)) (.bvar 2)) (.bvar 0))) →
      (GenLR t true ht.closed U Γ₀).TyDefEq
        (.app βL (.app (.app (.app (.const quotMkName [u]) αL) rL) xL))
        (.app βR (.app (.app (.app (.const quotMkName [u]) αR) rR) xR)) c := by
    intro k1 k3 k4 kc d1 p1 d3 p3 d4 p4 c ρ3 αT αL αR rT rL rR βL βR xL xR
      hd1 hp1 hαL hαR hLR_αT hrL hrR hp3 hd3 hρ3_α hLR_β hp4 hd4_le hx hLR_x htc hc
    have hq_dom_ub : ∀ {d : TShape},
        QuotLE natOn ρ3 d (.app (.app (.const quotName [u]) (.bvar 1)) (.bvar 0)) →
        d ≤ encQuotT p1.T := fun hd => by
      rcases QuotLE.quot_app2_inv hd with hb | ⟨mα, hmα_bv, hle⟩
      · exact TShape.le_trans hb (TShape.bot_le _)
      · exact TShape.le_trans hle (encQuotT_mono (hρ3_α hmα_bv))
    have hq_dom_ty : ∀ {k} {d : WShape k}, d.T ≤ encQuotT p1.T → d.HasType WShape.type →
        (GenLR t true ht.closed U Γ₀).TyDefEq
          (.app (.app (.const quotName [u]) αT) rT) (.app (.app (.const quotName [u]) αT) rT) d :=
      fun hd htd => tyDefEq_quot_direct ht hu hu rfl hαL.left hαL.left hrL.left
        hp1 (LE_InterpWith.sort_le hd1) hLR_αT hd htd
    have hmk_der : Der t U Γ₀
        (.app (.app (.app (.const quotMkName [u]) αL) rL) xL)
        (.app (.app (.app (.const quotMkName [u]) αR) rR) xR)
        (.app (.app (.const quotName [u]) αT) rT) := by
      have hαLR : Der t U Γ₀ αL αR (.sort u) := hαL.symm.trans hαR
      have hrLR : Der t U Γ₀ rL rR (.forallE αL (.forallE αL.lift (.sort .zero))) :=
        Derives.defeqDF (Der.relType ht.closed hαL) (hrL.symm.trans hrR)
      have hx_αL : Der t U Γ₀ xL xR αL := Derives.defeqDF hαL hx
      have hmk := QuotStructTheory.quotMk_app3_congr ht hu hu rfl hαLR hrLR hx_αL
      have hqLT : Der t U Γ₀ (.app (.app (.const quotName [u]) αL) rL)
          (.app (.app (.const quotName [u]) αT) rT) (.sort (Revision.quotSort .v438 u)) :=
        QuotStructTheory.quot_app2_congr ht hu hu rfl hαL.symm
          (Derives.defeqDF (Der.relType ht.closed hαL) hrL.symm)
      exact Derives.defeqDF hqLT hmk
    cases hc with
    | bot hb =>
      have hcb : c = WShape.bot := TShape.le_bot.1 hb
      subst hcb; cases kc <;> trivial
    | app hf hq hle =>
      have hf_le : _ ≤ p3.T := LE_InterpWith.bvar_iff.1 hf
      rcases QuotLE.quotMk_app3_inv hq with hqb | ⟨ma, hma_bv, hq_le⟩
      · exact tyDefEq_propArrow_app hp3 hd3 hq_dom_ub hLR_β hq_dom_ty hmk_der
          (WShape.HasType.bot_iff.2 (WShape.HasType.bot_sort (n := 0))) (TShape.bot_le _)
          trivial htc (TShape.le_trans hle (TShape.app_mono hf_le hqb))
      · have hma_le : ma ≤ p4.T := LE_InterpWith.bvar_iff.1 hma_bv
        have hmkW_ty : (encQuotMk p4).HasType (encQuot d4) := encQuotMk_hasType_encQuot_iff.2 ⟨hp4.isType, hp4⟩
        have hmk_le_self : (encQuotMk p4).T ≤ encQuotMkT p4.T := TShape.le_refl (encQuotMkT p4.T)
        have hq_le_enc : (encQuot d4).T ≤ encQuotT p1.T := encQuotT_mono hd4_le
        have hLR_mk : (GenLR t true ht.closed U Γ₀).DefEq
            (.app (.app (.app (.const quotMkName [u]) αL) rL) xL)
            (.app (.app (.app (.const quotMkName [u]) αR) rR) xR)
            (.app (.app (.const quotName [u]) αT) rT) (encQuotMk p4) (encQuot d4) :=
          defEq_quotMk_direct ht hu hu hu rfl rfl hαL.left hrL.left hαL.symm hαR.symm hrL.symm hrR.symm
            hx hp1 (LE_InterpWith.sort_le hd1) hLR_αT hp4 hd4_le hLR_x
            hmk_le_self hq_le_enc hmkW_ty
        have hmk_eq : encQuotMkT p4.T = (encQuotMk p4).T := rfl
        have hc_le_app : c.T ≤ TShape.app p3.T (encQuotMk p4).T := by
          rw [← hmk_eq]
          exact TShape.le_trans hle (TShape.app_mono hf_le (TShape.le_trans hq_le (encQuotMkT_mono hma_le)))
        have hgo : ∀ {nq : Nat} {mq aq : WShape nq},
            mq.HasType aq → aq.T ≤ encQuotT p1.T → c.T ≤ TShape.app p3.T mq.T →
            (GenLR t true ht.closed U Γ₀).DefEq
              (.app (.app (.app (.const quotMkName [u]) αL) rL) xL)
              (.app (.app (.app (.const quotMkName [u]) αR) rR) xR)
              (.app (.app (.const quotName [u]) αT) rT) mq aq →
            (GenLR t true ht.closed U Γ₀).TyDefEq
              (.app βL (.app (.app (.app (.const quotMkName [u]) αL) rL) xL))
              (.app βR (.app (.app (.app (.const quotMkName [u]) αR) rR) xR)) c :=
          fun hmq haq hcle hLRq => tyDefEq_propArrow_app hp3 hd3 hq_dom_ub hLR_β hq_dom_ty
            hmk_der hmq haq hLRq htc hcle
        exact hgo hmkW_ty hq_le_enc hc_le_app hLR_mk
  -- Build formation derivations for the 5-binder `Quot.ind` telescope
  have h1 : Der t U Γ₀ (.sort u) (.sort u) (.sort (.succ u)) := Derives.sortDF hu hu rfl
  let Γ1 := .cdecl (.sort u) :: Γ₀
  let A2s : Expr := .forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))
  let qTy2 : Expr := .app (.app (.const quotName [u]) (.bvar 1)) (.bvar 0)
  let A3s : Expr := .forallE qTy2 (.sort .zero)
  let A4s : Expr := .forallE (.bvar 2)
    (.app (.bvar 1) (.app (.app (.app (.const quotMkName [u]) (.bvar 3)) (.bvar 2)) (.bvar 0)))
  let qTy4 : Expr := .app (.app (.const quotName [u]) (.bvar 3)) (.bvar 2)
  have hα1 : Der t U Γ1 (.bvar 0) (.bvar 0) (.sort u) := by
    simpa [Γ1, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ1) .zeroC)
  have hA2 : Der t U Γ1 A2s A2s (.sort (.imax u (.imax u (.succ .zero)))) := by
    simpa [A2s, Expr.lift, Expr.liftN, Expr.liftN_bvar] using Der.relType ht.closed hα1
  let Γ2 := .cdecl A2s :: Γ1
  have hα2 : Der t U Γ2 (.bvar 1) (.bvar 1) (.sort u) := by
    simpa [Γ2, Γ1, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
  have hr2 : Der t U Γ2 (.bvar 0) (.bvar 0) (.forallE (.bvar 1) (.forallE (Expr.bvar 1).lift (.sort .zero))) := by
    simpa [Γ2, A2s, Expr.lift, Expr.liftN, Expr.liftN_bvar] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) .zeroC)
  have hA3 : Der t U Γ2 A3s A3s (.sort (.imax (Revision.quotSort .v438 u) (.succ .zero))) :=
    Derives.forallEDF (QuotStructTheory.quot_app2_congr ht hu hu rfl hα2 hr2) (Derives.sortDF trivial trivial rfl)
  let Γ3 := .cdecl A3s :: Γ2
  have hα3 : Der t U Γ3 (.bvar 2) (.bvar 2) (.sort u) := by
    simpa [Γ3, Γ2, Γ1, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ (.succ .zeroC)))
  let Γ3a := .cdecl (.bvar 2) :: Γ3
  have hα3a : Der t U Γ3a (.bvar 3) (.bvar 3) (.sort u) := by
    simpa [Γ3a, Γ3, Γ2, Γ1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3a) (.succ (.succ (.succ .zeroC))))
  have hr3a : Der t U Γ3a (.bvar 2) (.bvar 2) (.forallE (.bvar 3) (.forallE (Expr.bvar 3).lift (.sort .zero))) := by
    simpa [Γ3a, Γ3, Γ2, A2s, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3a) (.succ (.succ .zeroC)))
  have hβ3a : Der t U Γ3a (.bvar 1) (.bvar 1) (.forallE (.app (.app (.const quotName [u]) (.bvar 3)) (.bvar 2)) (.sort .zero)) := by
    simpa [Γ3a, Γ3, A3s, qTy2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3a) (.succ .zeroC))
  have ha3a : Der t U Γ3a (.bvar 0) (.bvar 0) (.bvar 3) := by
    simpa [Γ3a, Expr.lift, Expr.liftN, Expr.liftN_bvar] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3a) .zeroC)
  have hA4 : Der t U Γ3 A4s A4s (.sort (.imax u .zero)) :=
    Derives.forallEDF hα3 (by simpa [Expr.inst] using Derives.appDF hβ3a (QuotStructTheory.quotMk_app3_congr ht hu hu rfl hα3a hr3a ha3a))
  let Γ4 := .cdecl A4s :: Γ3
  have hα4 : Der t U Γ4 (.bvar 3) (.bvar 3) (.sort u) := by
    simpa [Γ4, Γ3, Γ2, Γ1, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ (.succ .zeroC))))
  have hr4 : Der t U Γ4 (.bvar 2) (.bvar 2) (.forallE (.bvar 3) (.forallE (Expr.bvar 3).lift (.sort .zero))) := by
    simpa [Γ4, Γ3, Γ2, A2s, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ .zeroC)))
  let Γ5 := .cdecl qTy4 :: Γ4
  have hβ5 : Der t U Γ5 (.bvar 2) (.bvar 2) (.forallE (.app (.app (.const quotName [u]) (.bvar 4)) (.bvar 3)) (.sort .zero)) := by
    simpa [Γ5, Γ4, Γ3, A3s, qTy2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ5) (.succ (.succ .zeroC)))
  have hq5 : Der t U Γ5 (.bvar 0) (.bvar 0) (.app (.app (.const quotName [u]) (.bvar 4)) (.bvar 3)) := by
    simpa [Γ5, qTy4, Expr.lift, Expr.liftN, Expr.liftN_bvar] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ5) .zeroC)
  have hB1 := Derives.forallEDF hA2 (Derives.forallEDF hA3 (Derives.forallEDF hA4
    (Derives.forallEDF (QuotStructTheory.quot_app2_congr ht hu hu rfl hα4 hr4)
      (by simpa [Expr.inst] using Derives.appDF hβ5 hq5))))
  -- Peel binder 1: `α : Sort u`
  refine GenLR.tyDefEq_forallE h1 hB1 h1 hB1 .same .same ha hta
    (fun hd htd => GenLR.tyDefEq_sort rfl hd htd)
    (fun {k1 d1 p1 c1 α₁ α₂} hd1 hp1 hα hLR_α hc1 htc1 => ?_)
  -- Inner 4-binder step for `(αL, αR)`
  have h_in1 : ∀ {αL αR : Expr}, Der t U Γ₀ αL αR (.sort u) →
      (GenLR t true ht.closed U Γ₀).DefEq αL αR (.sort u) p1 d1 →
      (GenLR t true ht.closed U Γ₀).TyDefEq
        (.forallE (.forallE αL (.forallE αL.lift (.sort .zero)))
          (.forallE (.forallE (.app (.app (.const quotName [u]) αL.lift) (.bvar 0)) (.sort .zero))
            (.forallE (.forallE (αL.liftN 2)
                (.app (.bvar 1) (.app (.app (.app (.const quotMkName [u]) (αL.liftN 3)) (.bvar 2)) (.bvar 0))))
              (.forallE (.app (.app (.const quotName [u]) (αL.liftN 3)) (.bvar 2))
                (.app (.bvar 2) (.bvar 0))))))
        (.forallE (.forallE αR (.forallE αR.lift (.sort .zero)))
          (.forallE (.forallE (.app (.app (.const quotName [u]) αR.lift) (.bvar 0)) (.sort .zero))
            (.forallE (.forallE (αR.liftN 2)
                (.app (.bvar 1) (.app (.app (.app (.const quotMkName [u]) (αR.liftN 3)) (.bvar 2)) (.bvar 0))))
              (.forallE (.app (.app (.const quotName [u]) (αR.liftN 3)) (.bvar 2))
                (.app (.bvar 2) (.bvar 0)))))) c1 := by
    intro αL αR hαLR hLR_αLR
    have hαL := hαLR.left; have hαR := hαLR.right
    have hBody2 : ∀ {X₁ X₂ : Expr}, Der t U Γ₀ X₁ X₂ (.sort u) →
        Der t U (.cdecl (.forallE X₁ (.forallE X₁.lift (.sort .zero))) :: Γ₀)
          (.forallE (.forallE (.app (.app (.const quotName [u]) X₁.lift) (.bvar 0)) (.sort .zero))
            (.forallE (.forallE (X₁.liftN 2)
                (.app (.bvar 1) (.app (.app (.app (.const quotMkName [u]) (X₁.liftN 3)) (.bvar 2)) (.bvar 0))))
              (.forallE (.app (.app (.const quotName [u]) (X₁.liftN 3)) (.bvar 2))
                (.app (.bvar 2) (.bvar 0)))))
          (.forallE (.forallE (.app (.app (.const quotName [u]) X₂.lift) (.bvar 0)) (.sort .zero))
            (.forallE (.forallE (X₂.liftN 2)
                (.app (.bvar 1) (.app (.app (.app (.const quotMkName [u]) (X₂.liftN 3)) (.bvar 2)) (.bvar 0))))
              (.forallE (.app (.app (.const quotName [u]) (X₂.liftN 3)) (.bvar 2))
                (.app (.bvar 2) (.bvar 0)))))
          (.sort (.imax (.imax (Revision.quotSort .v438 u) (.succ .zero))
            (.imax (.imax u .zero) (.imax (Revision.quotSort .v438 u) .zero)))) := by
      intro X₁ X₂ hX
      let H1 := .cdecl (.forallE X₁ (.forallE X₁.lift (.sort .zero))) :: Γ₀
      have hX1 : Der t U H1 X₁.lift X₂.lift (.sort u) := by simpa [H1, Expr.lift, Expr.liftN] using hX.weak ht.closed _
      have hr1 : Der t U H1 (.bvar 0) (.bvar 0) (.forallE X₁.lift (.forallE X₁.lift.lift (.sort .zero))) := by
        simpa [H1, Expr.lift, Expr.liftN, lift_liftN11] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := H1) .zeroC)
      have hprop0 : Der t U (.cdecl (.app (.app (.const quotName [u]) X₁.lift) (.bvar 0)) :: H1)
          (.sort .zero) (.sort .zero) (.sort (.succ .zero)) :=
        Derives.sortDF trivial trivial rfl
      have hD3 := Derives.forallEDF (QuotStructTheory.quot_app2_congr ht hu hu rfl hX1 hr1) hprop0
      let H2 := .cdecl (.forallE (.app (.app (.const quotName [u]) X₁.lift) (.bvar 0)) (.sort .zero)) :: H1
      have hX2 : Der t U H2 (X₁.liftN 2) (X₂.liftN 2) (.sort u) := by
        simpa [H2, H1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using (hX.weak ht.closed _).weak ht.closed _
      let H2a := .cdecl (X₁.liftN 2) :: H2
      have hX2a : Der t U H2a (X₁.liftN 3) (X₂.liftN 3) (.sort u) := by
        simpa [H2a, H2, H1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
          ((hX.weak ht.closed _).weak ht.closed _).weak ht.closed _
      have hr2a : Der t U H2a (.bvar 2) (.bvar 2) (.forallE (X₁.liftN 3) (.forallE (X₁.liftN 3).lift (.sort .zero))) := by
        simpa [H2a, H2, H1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
          (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := H2a) (.succ (.succ .zeroC)))
      have hβ2a : Der t U H2a (.bvar 1) (.bvar 1) (.forallE (.app (.app (.const quotName [u]) (X₁.liftN 3)) (.bvar 2)) (.sort .zero)) := by
        simpa [H2a, H2, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_liftN_merge] using
          (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := H2a) (.succ .zeroC))
      have ha2a : Der t U H2a (.bvar 0) (.bvar 0) (X₁.liftN 3) := by
        simpa [H2a, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
          (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := H2a) .zeroC)
      have hD4 := Derives.forallEDF hX2
        (by simpa [Expr.inst] using Derives.appDF hβ2a (QuotStructTheory.quotMk_app3_congr ht hu hu rfl hX2a hr2a ha2a))
      let H3 := .cdecl (.forallE (X₁.liftN 2)
        (.app (.bvar 1) (.app (.app (.app (.const quotMkName [u]) (X₁.liftN 3)) (.bvar 2)) (.bvar 0)))) :: H2
      have hX3 : Der t U H3 (X₁.liftN 3) (X₂.liftN 3) (.sort u) := by
        simpa [H3, H2, H1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
          ((hX.weak ht.closed _).weak ht.closed _).weak ht.closed _
      have hr3' : Der t U H3 (.bvar 2) (.bvar 2) (.forallE (X₁.liftN 3) (.forallE (X₁.liftN 3).lift (.sort .zero))) := by
        simpa [H3, H2, H1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
          (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := H3) (.succ (.succ .zeroC)))
      let H4 := .cdecl (.app (.app (.const quotName [u]) (X₁.liftN 3)) (.bvar 2)) :: H3
      have hβ4 : Der t U H4 (.bvar 2) (.bvar 2) (.forallE (.app (.app (.const quotName [u]) (X₁.liftN 4)) (.bvar 3)) (.sort .zero)) := by
        simpa [H4, H3, H2, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_liftN_merge] using
          (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := H4) (.succ (.succ .zeroC)))
      have hq4 : Der t U H4 (.bvar 0) (.bvar 0) (.app (.app (.const quotName [u]) (X₁.liftN 4)) (.bvar 3)) := by
        simpa [H4, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_liftN_merge] using
          (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := H4) .zeroC)
      exact Derives.forallEDF hD3 (Derives.forallEDF hD4
        (Derives.forallEDF (QuotStructTheory.quot_app2_congr ht hu hu rfl hX3 hr3')
          (by simpa [Expr.inst] using Derives.appDF hβ4 hq4)))
    -- Peel binder 2: `r : α → α → Prop`
    refine GenLR.tyDefEq_forallE (Der.relType ht.closed hαL) (hBody2 hαL)
      (Der.relType ht.closed hαR) (hBody2 hαR)
      (TypePath.one (Der.relType ht.closed hαLR)) (TypePath.one (hBody2 hαLR)) hc1 htc1
      (fun hd2 htd2 => tyDefEq_relType hαLR hp1 (LE_InterpWith.sort_le hd1) hLR_αLR
        (fun h => LE_InterpWith.bvar_iff.1 h) hd2 htd2)
      (fun {k2 d2 p2 c2 r₁ r₂} _ _ hr12 _ hc2 htc2 => ?_)
    -- Inner 3-binder step for `(XL, XR, RL, RR)`
    have h_in2 : ∀ {XL XR RL RR : Expr}, Der t U Γ₀ XL XR (.sort u) →
        (GenLR t true ht.closed U Γ₀).DefEq XL XR (.sort u) p1 d1 →
        Der t U Γ₀ RL RR (.forallE XL (.forallE XL.lift (.sort .zero))) →
        (GenLR t true ht.closed U Γ₀).TyDefEq
          (.forallE (.forallE (.app (.app (.const quotName [u]) XL) RL) (.sort .zero))
            (.forallE (.forallE XL.lift
                (.app (.bvar 1) (.app (.app (.app (.const quotMkName [u]) (XL.liftN 2)) (RL.liftN 2)) (.bvar 0))))
              (.forallE (.app (.app (.const quotName [u]) (XL.liftN 2)) (RL.liftN 2))
                (.app (.bvar 2) (.bvar 0)))))
          (.forallE (.forallE (.app (.app (.const quotName [u]) XR) RR) (.sort .zero))
            (.forallE (.forallE XR.lift
                (.app (.bvar 1) (.app (.app (.app (.const quotMkName [u]) (XR.liftN 2)) (RR.liftN 2)) (.bvar 0))))
              (.forallE (.app (.app (.const quotName [u]) (XR.liftN 2)) (RR.liftN 2))
                (.app (.bvar 2) (.bvar 0))))) c2 := by
      intro XL XR RL RR hX hLR_X hR
      have hXL := hX.left; have hXR := hX.right
      have hRR : Der t U Γ₀ RR RR (.forallE XR (.forallE XR.lift (.sort .zero))) :=
        Derives.defeqDF (Der.relType ht.closed hX) hR.right
      have hBody3 : ∀ {Y₁ Y₂ S₁ S₂ : Expr}, Der t U Γ₀ Y₁ Y₂ (.sort u) →
          Der t U Γ₀ S₁ S₂ (.forallE Y₁ (.forallE Y₁.lift (.sort .zero))) →
          Der t U (.cdecl (.forallE (.app (.app (.const quotName [u]) Y₁) S₁) (.sort .zero)) :: Γ₀)
            (.forallE (.forallE Y₁.lift
                (.app (.bvar 1) (.app (.app (.app (.const quotMkName [u]) (Y₁.liftN 2)) (S₁.liftN 2)) (.bvar 0))))
              (.forallE (.app (.app (.const quotName [u]) (Y₁.liftN 2)) (S₁.liftN 2))
                (.app (.bvar 2) (.bvar 0))))
            (.forallE (.forallE Y₂.lift
                (.app (.bvar 1) (.app (.app (.app (.const quotMkName [u]) (Y₂.liftN 2)) (S₂.liftN 2)) (.bvar 0))))
              (.forallE (.app (.app (.const quotName [u]) (Y₂.liftN 2)) (S₂.liftN 2))
                (.app (.bvar 2) (.bvar 0))))
            (.sort (.imax (.imax u .zero) (.imax (Revision.quotSort .v438 u) .zero))) := by
        intro Y₁ Y₂ S₁ S₂ hY hS
        let K1 := .cdecl (.forallE (.app (.app (.const quotName [u]) Y₁) S₁) (.sort .zero)) :: Γ₀
        have hY1 : Der t U K1 Y₁.lift Y₂.lift (.sort u) := by simpa [K1, Expr.lift, Expr.liftN] using hY.weak ht.closed _
        let K1a := .cdecl Y₁.lift :: K1
        have hY1a : Der t U K1a (Y₁.liftN 2) (Y₂.liftN 2) (.sort u) := by
          simpa [K1a, K1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using (hY.weak ht.closed _).weak ht.closed _
        have hS1a : Der t U K1a (S₁.liftN 2) (S₂.liftN 2) (.forallE (Y₁.liftN 2) (.forallE (Y₁.liftN 2).lift (.sort .zero))) := by
          simpa [K1a, K1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using (hS.weak ht.closed _).weak ht.closed _
        have hβ1a : Der t U K1a (.bvar 1) (.bvar 1) (.forallE (.app (.app (.const quotName [u]) (Y₁.liftN 2)) (S₁.liftN 2)) (.sort .zero)) := by
          simpa [K1a, K1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
            (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := K1a) (.succ .zeroC))
        have ha1a : Der t U K1a (.bvar 0) (.bvar 0) (Y₁.liftN 2) := by
          simpa [K1a, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
            (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := K1a) .zeroC)
        have hD4 := Derives.forallEDF hY1
          (by simpa [Expr.inst] using Derives.appDF hβ1a (QuotStructTheory.quotMk_app3_congr ht hu hu rfl hY1a hS1a ha1a))
        let K2 := .cdecl (.forallE Y₁.lift
          (.app (.bvar 1) (.app (.app (.app (.const quotMkName [u]) (Y₁.liftN 2)) (S₁.liftN 2)) (.bvar 0)))) :: K1
        have hY2 : Der t U K2 (Y₁.liftN 2) (Y₂.liftN 2) (.sort u) := by
          simpa [K2, K1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using (hY.weak ht.closed _).weak ht.closed _
        have hS2 : Der t U K2 (S₁.liftN 2) (S₂.liftN 2) (.forallE (Y₁.liftN 2) (.forallE (Y₁.liftN 2).lift (.sort .zero))) := by
          simpa [K2, K1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using (hS.weak ht.closed _).weak ht.closed _
        let K3 := .cdecl (.app (.app (.const quotName [u]) (Y₁.liftN 2)) (S₁.liftN 2)) :: K2
        have hβ3 : Der t U K3 (.bvar 2) (.bvar 2) (.forallE (.app (.app (.const quotName [u]) (Y₁.liftN 3)) (S₁.liftN 3)) (.sort .zero)) := by
          simpa [K3, K2, K1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
            (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := K3) (.succ (.succ .zeroC)))
        have hq3 : Der t U K3 (.bvar 0) (.bvar 0) (.app (.app (.const quotName [u]) (Y₁.liftN 3)) (S₁.liftN 3)) := by
          simpa [K3, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
            (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := K3) .zeroC)
        exact Derives.forallEDF hD4
          (Derives.forallEDF (QuotStructTheory.quot_app2_congr ht hu hu rfl hY2 hS2)
            (by simpa [Expr.inst] using Derives.appDF hβ3 hq3))
      -- Peel binder 3: `β : Quot.{u} X R → Prop`
      refine GenLR.tyDefEq_forallE
        (Derives.forallEDF (QuotStructTheory.quot_app2_congr ht hu hu rfl hXL hR.left) (Derives.sortDF trivial trivial rfl))
        (hBody3 hXL hR.left)
        (Derives.forallEDF (QuotStructTheory.quot_app2_congr ht hu hu rfl hXR hRR) (Derives.sortDF trivial trivial rfl))
        (hBody3 hXR hRR)
        (TypePath.one (Derives.forallEDF (QuotStructTheory.quot_app2_congr ht hu hu rfl hX hR) (Derives.sortDF trivial trivial rfl)))
        (TypePath.one (hBody3 hX hR)) hc2 htc2
        (fun hd3 htd3 => GenLR.tyDefEq_forallE
          (QuotStructTheory.quot_app2_congr ht hu hu rfl hXL hR.left) (Derives.sortDF trivial trivial rfl)
          (QuotStructTheory.quot_app2_congr ht hu hu rfl hXR hRR) (Derives.sortDF trivial trivial rfl)
          (TypePath.one (QuotStructTheory.quot_app2_congr ht hu hu rfl hX hR)) .same hd3 htd3
          (fun {k3 d3} hdq htdq => by
            rcases QuotLE.quot_app2_inv hdq with hbot | ⟨mα, hmα_bv, hle⟩
            · have hdb : d3 = WShape.bot := TShape.le_bot.1 hbot
              subst hdb; cases k3 <;> trivial
            · exact tyDefEq_quot_direct ht hu hu rfl hX hXR hR hp1 (LE_InterpWith.sort_le hd1) hLR_X
                (TShape.le_trans hle (encQuotT_mono (LE_InterpWith.bvar_iff.1 hmα_bv))) htdq)
          (fun _ _ _ _ hc3 htc3 =>
            let hs := GenLR.tyDefEq_sort (Const := QuotConst natOn) (quotOn := true) (t := t)
              (U := U) (Γ₀ := Γ₀) rfl hc3 htc3
            ⟨hs, hs, hs⟩))
        (fun {k3 d3 p3 c3 β₁ β₂} hd3 hp3 hβ hLR_β hc3 htc3 => ?_)
      -- Inner 2-binder step for `(βL, βR, YL, YR, SL, SR)`
      have h_in3 : ∀ {YL YR SL SR βL βR : Expr},
          Der t U Γ₀ YL YR (.sort u) → Der t U Γ₀ XL YL (.sort u) →
          (GenLR t true ht.closed U Γ₀).DefEq XL YL (.sort u) p1 d1 →
          (GenLR t true ht.closed U Γ₀).DefEq YL YR (.sort u) p1 d1 →
          Der t U Γ₀ SL SR (.forallE XL (.forallE XL.lift (.sort .zero))) →
          Der t U Γ₀ RL SL (.forallE XL (.forallE XL.lift (.sort .zero))) →
          Der t U Γ₀ βL βR (.forallE (.app (.app (.const quotName [u]) XL) RL) (.sort .zero)) →
          (GenLR t true ht.closed U Γ₀).DefEq βL βR
            (.forallE (.app (.app (.const quotName [u]) XL) RL) (.sort .zero)) p3 d3 →
          (GenLR t true ht.closed U Γ₀).TyDefEq
            (.forallE (.forallE YL (.app βL.lift (.app (.app (.app (.const quotMkName [u]) YL.lift) SL.lift) (.bvar 0))))
              (.forallE (.app (.app (.const quotName [u]) YL.lift) SL.lift) (.app (βL.liftN 2) (.bvar 0))))
            (.forallE (.forallE YR (.app βR.lift (.app (.app (.app (.const quotMkName [u]) YR.lift) SR.lift) (.bvar 0))))
              (.forallE (.app (.app (.const quotName [u]) YR.lift) SR.lift) (.app (βR.liftN 2) (.bvar 0)))) c3 := by
        intro YL YR SL SR βL βR hY hXYL hLR_XYL hLR_Y hS hRLS hβLR hLR_βLR
        have hYL := hY.left; have hYR := hY.right
        have hXYR : Der t U Γ₀ XL YR (.sort u) := hXYL.trans hY
        have hRLSR : Der t U Γ₀ RL SR (.forallE XL (.forallE XL.lift (.sort .zero))) := hRLS.trans hS
        have hD4_gen : ∀ {Z₁ Z₂ T₁ T₂ B₁ B₂ : Expr},
            Der t U Γ₀ Z₁ Z₂ (.sort u) → Der t U Γ₀ XL Z₁ (.sort u) →
            Der t U Γ₀ T₁ T₂ (.forallE XL (.forallE XL.lift (.sort .zero))) →
            Der t U Γ₀ RL T₁ (.forallE XL (.forallE XL.lift (.sort .zero))) →
            Der t U Γ₀ B₁ B₂ (.forallE (.app (.app (.const quotName [u]) XL) RL) (.sort .zero)) →
            Der t U Γ₀
              (.forallE Z₁ (.app B₁.lift (.app (.app (.app (.const quotMkName [u]) Z₁.lift) T₁.lift) (.bvar 0))))
              (.forallE Z₂ (.app B₂.lift (.app (.app (.app (.const quotMkName [u]) Z₂.lift) T₂.lift) (.bvar 0))))
              (.sort (.imax u .zero)) := by
          intro Z₁ Z₂ T₁ T₂ B₁ B₂ hZ hXZ hT hRT hB
          let L1 := .cdecl Z₁ :: Γ₀
          have hZ1 : Der t U L1 Z₁.lift Z₂.lift (.sort u) := by simpa [L1, Expr.lift, Expr.liftN] using hZ.weak ht.closed _
          have hXZ1 : Der t U L1 XL.lift Z₁.lift (.sort u) := by simpa [L1, Expr.lift, Expr.liftN] using hXZ.weak ht.closed _
          have hT1 : Der t U L1 T₁.lift T₂.lift (.forallE Z₁.lift (.forallE Z₁.lift.lift (.sort .zero))) :=
            Derives.defeqDF (Der.relType ht.closed hXZ1) (by simpa [L1, Expr.lift, Expr.liftN, lift_liftN11] using hT.weak ht.closed (.cdecl Z₁))
          have hRT1 : Der t U L1 RL.lift T₁.lift (.forallE XL.lift (.forallE XL.lift.lift (.sort .zero))) := by
            simpa [L1, Expr.lift, Expr.liftN, lift_liftN11] using hRT.weak ht.closed (.cdecl Z₁)
          have hB1' : Der t U L1 B₁.lift B₂.lift (.forallE (.app (.app (.const quotName [u]) XL.lift) RL.lift) (.sort .zero)) := by
            simpa [L1, Expr.lift, Expr.liftN] using hB.weak ht.closed (.cdecl Z₁)
          have ha1 : Der t U L1 (.bvar 0) (.bvar 0) Z₁.lift := by
            simpa [L1, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := L1) .zeroC)
          have hmk := QuotStructTheory.quotMk_app3_congr ht hu hu rfl hZ1 hT1 ha1
          have hqZ_X : Der t U L1 (.app (.app (.const quotName [u]) Z₁.lift) T₁.lift)
              (.app (.app (.const quotName [u]) XL.lift) RL.lift) (.sort (Revision.quotSort .v438 u)) :=
            QuotStructTheory.quot_app2_congr ht hu hu rfl hXZ1.symm (Derives.defeqDF (Der.relType ht.closed hXZ1) hRT1.symm)
          exact Derives.forallEDF hZ (by simpa [Expr.inst] using Derives.appDF hB1' (Derives.defeqDF hqZ_X hmk))
        have hBody4_gen : ∀ {Z₁ Z₂ T₁ T₂ B₁ B₂ : Expr} (d : LocalDecl),
            Der t U Γ₀ Z₁ Z₂ (.sort u) → Der t U Γ₀ XL Z₁ (.sort u) →
            Der t U Γ₀ T₁ T₂ (.forallE XL (.forallE XL.lift (.sort .zero))) →
            Der t U Γ₀ RL T₁ (.forallE XL (.forallE XL.lift (.sort .zero))) →
            Der t U Γ₀ B₁ B₂ (.forallE (.app (.app (.const quotName [u]) XL) RL) (.sort .zero)) →
            Der t U (d :: Γ₀)
              (.forallE (.app (.app (.const quotName [u]) Z₁.lift) T₁.lift) (.app (B₁.liftN 2) (.bvar 0)))
              (.forallE (.app (.app (.const quotName [u]) Z₂.lift) T₂.lift) (.app (B₂.liftN 2) (.bvar 0)))
              (.sort (.imax (Revision.quotSort .v438 u) .zero)) := by
          intro Z₁ Z₂ T₁ T₂ B₁ B₂ d hZ hXZ hT hRT hB
          let L1 := d :: Γ₀
          have hZ1 : Der t U L1 Z₁.lift Z₂.lift (.sort u) := by simpa [L1, Expr.lift, Expr.liftN] using hZ.weak ht.closed d
          have hXZ1 : Der t U L1 XL.lift Z₁.lift (.sort u) := by simpa [L1, Expr.lift, Expr.liftN] using hXZ.weak ht.closed d
          have hT1 : Der t U L1 T₁.lift T₂.lift (.forallE Z₁.lift (.forallE Z₁.lift.lift (.sort .zero))) :=
            Derives.defeqDF (Der.relType ht.closed hXZ1) (by simpa [L1, Expr.lift, Expr.liftN, lift_liftN11] using hT.weak ht.closed d)
          let L2 := .cdecl (.app (.app (.const quotName [u]) Z₁.lift) T₁.lift) :: L1
          have hXZ2 : Der t U L2 (XL.liftN 2) (Z₁.liftN 2) (.sort u) := by
            simpa [L2, L1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using (hXZ.weak ht.closed d).weak ht.closed _
          have hRT2 : Der t U L2 (RL.liftN 2) (T₁.liftN 2) (.forallE (XL.liftN 2) (.forallE (XL.liftN 2).lift (.sort .zero))) := by
            simpa [L2, L1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using (hRT.weak ht.closed d).weak ht.closed _
          have hB2 : Der t U L2 (B₁.liftN 2) (B₂.liftN 2) (.forallE (.app (.app (.const quotName [u]) (XL.liftN 2)) (RL.liftN 2)) (.sort .zero)) := by
            simpa [L2, L1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using (hB.weak ht.closed d).weak ht.closed _
          have hq2 : Der t U L2 (.bvar 0) (.bvar 0) (.app (.app (.const quotName [u]) (Z₁.liftN 2)) (T₁.liftN 2)) := by
            simpa [L2, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
              (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := L2) .zeroC)
          have hqZ_X2 : Der t U L2 (.app (.app (.const quotName [u]) (Z₁.liftN 2)) (T₁.liftN 2))
              (.app (.app (.const quotName [u]) (XL.liftN 2)) (RL.liftN 2)) (.sort (Revision.quotSort .v438 u)) :=
            QuotStructTheory.quot_app2_congr ht hu hu rfl hXZ2.symm (Derives.defeqDF (Der.relType ht.closed hXZ2) hRT2.symm)
          exact Derives.forallEDF (QuotStructTheory.quot_app2_congr ht hu hu rfl hZ1 hT1)
            (by simpa [Expr.inst] using Derives.appDF hB2 (Derives.defeqDF hqZ_X2 hq2))
        -- Peel binder 4: `h : ∀ (a : Y), β (Quot.mk Y S a)`
        refine GenLR.tyDefEq_forallE (hD4_gen hYL hXYL hS.left hRLS hβLR.left)
          (hBody4_gen _ hYL hXYL hS.left hRLS hβLR.left)
          (hD4_gen hYR hXYR hS.right hRLSR hβLR.right)
          (hBody4_gen _ hYR hXYR hS.right hRLSR hβLR.right)
          (TypePath.one (hD4_gen hY hXYL hS hRLS hβLR))
          (TypePath.one (hBody4_gen _ hY hXYL hS hRLS hβLR)) hc3 htc3
          (fun hd4 htd4 => by
            -- `TyDefEq` for `∀ (a : YL), βL (Quot.mk YL SL a) ≡ ∀ (a : YR), βR (Quot.mk YR SR a)`
            have hmk_body : ∀ {Z₁ Z₂ T₁ T₂ B₁ B₂ : Expr},
                Der t U Γ₀ Z₁ Z₂ (.sort u) → Der t U Γ₀ XL Z₁ (.sort u) →
                Der t U Γ₀ T₁ T₂ (.forallE XL (.forallE XL.lift (.sort .zero))) →
                Der t U Γ₀ RL T₁ (.forallE XL (.forallE XL.lift (.sort .zero))) →
                Der t U Γ₀ B₁ B₂ (.forallE (.app (.app (.const quotName [u]) XL) RL) (.sort .zero)) →
                Der t U (.cdecl Z₁ :: Γ₀)
                  (.app B₁.lift (.app (.app (.app (.const quotMkName [u]) Z₁.lift) T₁.lift) (.bvar 0)))
                  (.app B₂.lift (.app (.app (.app (.const quotMkName [u]) Z₂.lift) T₂.lift) (.bvar 0)))
                  (.sort .zero) := by
              intro Z₁ Z₂ T₁ T₂ B₁ B₂ hZ hXZ hT hRT hB
              let L1 := .cdecl Z₁ :: Γ₀
              have hZ1 : Der t U L1 Z₁.lift Z₂.lift (.sort u) := by simpa [L1, Expr.lift, Expr.liftN] using hZ.weak ht.closed _
              have hXZ1 : Der t U L1 XL.lift Z₁.lift (.sort u) := by simpa [L1, Expr.lift, Expr.liftN] using hXZ.weak ht.closed _
              have hT1 : Der t U L1 T₁.lift T₂.lift (.forallE Z₁.lift (.forallE Z₁.lift.lift (.sort .zero))) :=
                Derives.defeqDF (Der.relType ht.closed hXZ1) (by simpa [L1, Expr.lift, Expr.liftN, lift_liftN11] using hT.weak ht.closed (.cdecl Z₁))
              have hRT1 : Der t U L1 RL.lift T₁.lift (.forallE XL.lift (.forallE XL.lift.lift (.sort .zero))) := by
                simpa [L1, Expr.lift, Expr.liftN, lift_liftN11] using hRT.weak ht.closed (.cdecl Z₁)
              have hB1' : Der t U L1 B₁.lift B₂.lift (.forallE (.app (.app (.const quotName [u]) XL.lift) RL.lift) (.sort .zero)) := by
                simpa [L1, Expr.lift, Expr.liftN] using hB.weak ht.closed (.cdecl Z₁)
              have ha1 : Der t U L1 (.bvar 0) (.bvar 0) Z₁.lift := by
                simpa [L1, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := L1) .zeroC)
              have hmk := QuotStructTheory.quotMk_app3_congr ht hu hu rfl hZ1 hT1 ha1
              have hqZ_X : Der t U L1 (.app (.app (.const quotName [u]) Z₁.lift) T₁.lift)
                  (.app (.app (.const quotName [u]) XL.lift) RL.lift) (.sort (Revision.quotSort .v438 u)) :=
                QuotStructTheory.quot_app2_congr ht hu hu rfl hXZ1.symm (Derives.defeqDF (Der.relType ht.closed hXZ1) hRT1.symm)
              exact Derives.appDF hB1' (Derives.defeqDF hqZ_X hmk)
            refine GenLR.tyDefEq_forallE hYL (hmk_body hYL hXYL hS.left hRLS hβLR.left)
              hYR (hmk_body hYR hXYR hS.right hRLSR hβLR.right)
              (TypePath.one hY) (TypePath.one (hmk_body hY hXYL hS hRLS hβLR)) hd4 htd4
              (fun hd4a htd4a => tyDefEq_of_sort_rebound ht.closed hp1 (LE_InterpWith.sort_le hd1)
                (LE_InterpWith.bvar_iff.1 hd4a) htd4a hLR_Y)
              (fun {k4 d4 p4 c4 a₁ a₂} hd4a hp4 ha_der hLR_a hc4 htc4 => by
                have ha_XL : Der t U Γ₀ a₁ a₂ XL := Derives.defeqDF hXYL.symm ha_der
                have hd4_le : d4.T ≤ p1.T := LE_InterpWith.bvar_iff.1 hd4a
                have hTy_YXL : (GenLR t true ht.closed U Γ₀).TyDefEq YL XL d4 :=
                  tyDefEq_of_sort_rebound ht.closed hp1 (LE_InterpWith.sort_le hd1) hd4_le hp4.isType
                    ((GenLR t true ht.closed U Γ₀).symm hLR_XYL)
                have hLR_a_XL : (GenLR t true ht.closed U Γ₀).DefEq a₁ a₂ XL p4 d4 :=
                  (GenLR t true ht.closed U Γ₀).conv hTy_YXL hLR_a
                have hLR_XL := (GenLR t true ht.closed U Γ₀).left hLR_X
                refine ⟨?_, ?_, ?_⟩
                · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, Expr.inst_lift_self] using
                    hβ_mk_ty hd1 hp1 hXYL hXYL hLR_XL hRLS hRLS hp3 hd3
                      (fun h => LE_InterpWith.bvar_iff.1 h) ((GenLR t true ht.closed U Γ₀).left hLR_βLR)
                      hp4 hd4_le ha_XL hLR_a_XL htc4 hc4
                · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, Expr.inst_lift_self] using
                    hβ_mk_ty hd1 hp1 hXYR hXYR hLR_XL hRLSR hRLSR hp3 hd3
                      (fun h => LE_InterpWith.bvar_iff.1 h)
                      ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_βLR))
                      hp4 hd4_le ha_XL hLR_a_XL htc4 hc4
                · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, Expr.inst_lift_self] using
                    hβ_mk_ty hd1 hp1 hXYL hXYR hLR_XL hRLS hRLSR hp3 hd3
                      (fun h => LE_InterpWith.bvar_iff.1 h) hLR_βLR
                      hp4 hd4_le ha_XL.left ((GenLR t true ht.closed U Γ₀).left hLR_a_XL) htc4 hc4) )
          (fun {k4 d4 p4 c4 _ _} _ _ _ _ hc4 htc4 => by
            -- Peel binder 5: `q : Quot Y S` -> `β q`
            have hqBody : ∀ {Z₁ Z₂ T₁ T₂ B₁ B₂ : Expr},
                Der t U Γ₀ Z₁ Z₂ (.sort u) → Der t U Γ₀ XL Z₁ (.sort u) →
                Der t U Γ₀ T₁ T₂ (.forallE XL (.forallE XL.lift (.sort .zero))) →
                Der t U Γ₀ RL T₁ (.forallE XL (.forallE XL.lift (.sort .zero))) →
                Der t U Γ₀ B₁ B₂ (.forallE (.app (.app (.const quotName [u]) XL) RL) (.sort .zero)) →
                Der t U (.cdecl (.app (.app (.const quotName [u]) Z₁) T₁) :: Γ₀)
                  (.app B₁.lift (.bvar 0)) (.app B₂.lift (.bvar 0)) (.sort .zero) := by
              intro Z₁ Z₂ T₁ T₂ B₁ B₂ hZ hXZ hT hRT hB
              let M1 := .cdecl (.app (.app (.const quotName [u]) Z₁) T₁) :: Γ₀
              have hXZ1 : Der t U M1 XL.lift Z₁.lift (.sort u) := by simpa [M1, Expr.lift, Expr.liftN] using hXZ.weak ht.closed _
              have hRT1 : Der t U M1 RL.lift T₁.lift (.forallE XL.lift (.forallE XL.lift.lift (.sort .zero))) := by
                simpa [M1, Expr.lift, Expr.liftN, lift_liftN11] using hRT.weak ht.closed _
              have hB1' : Der t U M1 B₁.lift B₂.lift (.forallE (.app (.app (.const quotName [u]) XL.lift) RL.lift) (.sort .zero)) := by
                simpa [M1, Expr.lift, Expr.liftN] using hB.weak ht.closed _
              have hq1 : Der t U M1 (.bvar 0) (.bvar 0) (.app (.app (.const quotName [u]) Z₁.lift) T₁.lift) := by
                simpa [M1, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := M1) .zeroC)
              have hqZ_X : Der t U M1 (.app (.app (.const quotName [u]) Z₁.lift) T₁.lift)
                  (.app (.app (.const quotName [u]) XL.lift) RL.lift) (.sort (Revision.quotSort .v438 u)) :=
                QuotStructTheory.quot_app2_congr ht hu hu rfl hXZ1.symm (Derives.defeqDF (Der.relType ht.closed hXZ1) hRT1.symm)
              exact Derives.appDF hB1' (Derives.defeqDF hqZ_X hq1)
            have h_in4 : ∀ {Z₁ Z₂ T₁ T₂ B₁ B₂ : Expr},
                Der t U Γ₀ Z₁ Z₂ (.sort u) → Der t U Γ₀ XL Z₁ (.sort u) →
                (GenLR t true ht.closed U Γ₀).DefEq XL Z₁ (.sort u) p1 d1 →
                (GenLR t true ht.closed U Γ₀).DefEq Z₁ Z₂ (.sort u) p1 d1 →
                Der t U Γ₀ T₁ T₂ (.forallE XL (.forallE XL.lift (.sort .zero))) →
                Der t U Γ₀ RL T₁ (.forallE XL (.forallE XL.lift (.sort .zero))) →
                Der t U Γ₀ B₁ B₂ (.forallE (.app (.app (.const quotName [u]) XL) RL) (.sort .zero)) →
                (GenLR t true ht.closed U Γ₀).DefEq B₁ B₂
                  (.forallE (.app (.app (.const quotName [u]) XL) RL) (.sort .zero)) p3 d3 →
                (GenLR t true ht.closed U Γ₀).TyDefEq
                  (.forallE (.app (.app (.const quotName [u]) Z₁) T₁) (.app B₁.lift (.bvar 0)))
                  (.forallE (.app (.app (.const quotName [u]) Z₂) T₂) (.app B₂.lift (.bvar 0))) c4 := by
              intro Z₁ Z₂ T₁ T₂ B₁ B₂ hZ hXZ hLR_XZ hLR_Z hT hRT hB hLR_B
              have hT1_Z1 : Der t U Γ₀ T₁ T₁ (.forallE Z₁ (.forallE Z₁.lift (.sort .zero))) :=
                Derives.defeqDF (Der.relType ht.closed hXZ) hT.left
              have hT2_Z2 : Der t U Γ₀ T₂ T₂ (.forallE Z₂ (.forallE Z₂.lift (.sort .zero))) :=
                Derives.defeqDF (Der.relType ht.closed (hXZ.trans hZ)) hT.right
              have hT_Z1 : Der t U Γ₀ T₁ T₂ (.forallE Z₁ (.forallE Z₁.lift (.sort .zero))) :=
                Derives.defeqDF (Der.relType ht.closed hXZ) hT
              refine GenLR.tyDefEq_forallE
                (QuotStructTheory.quot_app2_congr ht hu hu rfl hZ.left hT1_Z1)
                (hqBody hZ.left hXZ hT.left hRT hB.left)
                (QuotStructTheory.quot_app2_congr ht hu hu rfl hZ.right hT2_Z2)
                (hqBody hZ.right (hXZ.trans hZ) hT.right (hRT.trans hT) hB.right)
                (TypePath.one (QuotStructTheory.quot_app2_congr ht hu hu rfl hZ hT_Z1))
                (TypePath.one (hqBody hZ hXZ hT hRT hB)) hc4 htc4
                (fun {k5 d5} hd5 htd5 => by
                  rcases QuotLE.quot_app2_inv hd5 with hbot | ⟨mα, hmα_bv, hle⟩
                  · have hdb : d5 = WShape.bot := TShape.le_bot.1 hbot
                    subst hdb; cases k5 <;> trivial
                  · exact tyDefEq_quot_direct ht hu hu rfl hZ hZ.right hT_Z1 hp1 (LE_InterpWith.sort_le hd1)
                      hLR_Z (TShape.le_trans hle (encQuotT_mono (LE_InterpWith.bvar_iff.1 hmα_bv))) htd5)
                (fun {k5 d5 p5 c5 q₁ q₂} hd5 hp5 hq_der hLR_q hc5 htc5 => by
                  have hqZ_X : Der t U Γ₀ (.app (.app (.const quotName [u]) Z₁) T₁)
                      (.app (.app (.const quotName [u]) XL) RL) (.sort (Revision.quotSort .v438 u)) :=
                    QuotStructTheory.quot_app2_congr ht hu hu rfl hXZ.symm
                      (Derives.defeqDF (Der.relType ht.closed hXZ) hRT.symm)
                  have hq_XL : Der t U Γ₀ q₁ q₂ (.app (.app (.const quotName [u]) XL) RL) :=
                    Derives.defeqDF hqZ_X hq_der
                  have hd5_ub : d5.T ≤ encQuotT p1.T := by
                    rcases QuotLE.quot_app2_inv hd5 with hb | ⟨mα, hmα_bv, hle⟩
                    · exact TShape.le_trans hb (TShape.bot_le _)
                    · exact TShape.le_trans hle (encQuotT_mono (LE_InterpWith.bvar_iff.1 hmα_bv))
                  have hTy_qZX : (GenLR t true ht.closed U Γ₀).TyDefEq
                      (.app (.app (.const quotName [u]) Z₁) T₁)
                      (.app (.app (.const quotName [u]) XL) RL) d5 :=
                    tyDefEq_quot_direct ht hu hu rfl hXZ.symm hXL
                      (Derives.defeqDF (Der.relType ht.closed hXZ) hRT.symm)
                      hp1 (LE_InterpWith.sort_le hd1) ((GenLR t true ht.closed U Γ₀).symm hLR_XZ)
                      hd5_ub hp5.isType
                  have hLR_q_XL : (GenLR t true ht.closed U Γ₀).DefEq q₁ q₂
                      (.app (.app (.const quotName [u]) XL) RL) p5 d5 :=
                    (GenLR t true ht.closed U Γ₀).conv hTy_qZX hLR_q
                  have hq_dom_ub : ∀ {d : TShape},
                      QuotLE natOn ((ρ.push p1.T).push p2.T) d
                        (.app (.app (.const quotName [u]) (.bvar 1)) (.bvar 0)) →
                      d ≤ encQuotT p1.T := fun hd => by
                    rcases QuotLE.quot_app2_inv hd with hb | ⟨mα, hmα_bv, hle⟩
                    · exact TShape.le_trans hb (TShape.bot_le _)
                    · exact TShape.le_trans hle (encQuotT_mono (LE_InterpWith.bvar_iff.1 hmα_bv))
                  have hq_dom_ty : ∀ {k} {d : WShape k}, d.T ≤ encQuotT p1.T → d.HasType WShape.type →
                      (GenLR t true ht.closed U Γ₀).TyDefEq
                        (.app (.app (.const quotName [u]) XL) RL)
                        (.app (.app (.const quotName [u]) XL) RL) d :=
                    fun hd htd => tyDefEq_quot_direct ht hu hu rfl hXL hXL hR.left
                      hp1 (LE_InterpWith.sort_le hd1) ((GenLR t true ht.closed U Γ₀).left hLR_X) hd htd
                  cases hc5 with
                  | bot hb =>
                    have hcb : c5 = WShape.bot := TShape.le_bot.1 hb
                    subst hcb; cases k5 <;> exact ⟨trivial, trivial, trivial⟩
                  | app hf hq hle =>
                    have hc5_le : c5.T ≤ TShape.app p3.T p5.T :=
                      TShape.le_trans hle (TShape.app_mono (LE_InterpWith.bvar_iff.1 hf) (LE_InterpWith.bvar_iff.1 hq))
                    refine ⟨?_, ?_, ?_⟩
                    · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, Expr.inst_lift_self] using
                        tyDefEq_propArrow_app hp3 hd3 hq_dom_ub ((GenLR t true ht.closed U Γ₀).left hLR_B)
                          hq_dom_ty hq_XL hp5 hd5_ub hLR_q_XL htc5 hc5_le
                    · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, Expr.inst_lift_self] using
                        tyDefEq_propArrow_app hp3 hd3 hq_dom_ub
                          ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_B))
                          hq_dom_ty hq_XL hp5 hd5_ub hLR_q_XL htc5 hc5_le
                    · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, Expr.inst_lift_self] using
                        tyDefEq_propArrow_app hp3 hd3 hq_dom_ub hLR_B
                          hq_dom_ty hq_XL.left hp5 hd5_ub ((GenLR t true ht.closed U Γ₀).left hLR_q_XL) htc5 hc5_le)
            refine ⟨?_, ?_, ?_⟩
            · simpa [Expr.inst, Expr.instVar, Expr.lift, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
                h_in4 hYL hXYL hLR_XYL ((GenLR t true ht.closed U Γ₀).left hLR_Y) hS.left hRLS hβLR.left
                  ((GenLR t true ht.closed U Γ₀).left hLR_βLR)
            · simpa [Expr.inst, Expr.instVar, Expr.lift, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
                h_in4 hYR hXYR ((GenLR t true ht.closed U Γ₀).trans hLR_XYL hLR_Y)
                  ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_Y))
                  hS.right hRLSR hβLR.right
                  ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_βLR))
            · simpa [Expr.inst, Expr.instVar, Expr.lift, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
                h_in4 hY hXYL hLR_XYL hLR_Y hS hRLS hβLR hLR_βLR)
      refine ⟨?_, ?_, ?_⟩
      · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
          h_in3 hXL hXL ((GenLR t true ht.closed U Γ₀).left hLR_X) ((GenLR t true ht.closed U Γ₀).left hLR_X)
            hR.left hR.left hβ hLR_β
      · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
          h_in3 hXR hX hLR_X ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_X))
            hR.right hR hβ hLR_β
      · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
          h_in3 hX hXL ((GenLR t true ht.closed U Γ₀).left hLR_X) hLR_X hR hR.left hβ.left
            ((GenLR t true ht.closed U Γ₀).left hLR_β)
    refine ⟨?_, ?_, ?_⟩
    · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
        h_in2 hαL ((GenLR t true ht.closed U Γ₀).left hLR_αLR) hr12
    · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
        h_in2 hαR ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_αLR))
          (Derives.defeqDF (Der.relType ht.closed hαLR) hr12)
    · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
        h_in2 hαLR hLR_αLR hr12.left
  refine ⟨?_, ?_, ?_⟩
  · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
      h_in1 hα hLR_α
  · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
      h_in1 hα hLR_α
  · simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
      h_in1 hα.left ((GenLR t true ht.closed U Γ₀).left hLR_α)

/-! ### Shared 6-binder telescope adequacy (`Quot.lift` & `quotEqn`) -/

/-- Parameterized 6th-binder domain of `Quot.lift` (`isQuot = true`: `Quot.{u} α r`)
vs `quotEqn` (`isQuot = false`: `α`). -/
private def qt6Dom (isQuot : Bool) (u : VLevel) (α r : Expr) : Expr :=
  if isQuot then .app (.app (.const quotName [u]) α) r else α

/-- Bottom-up rung 6: `TyDefEq` for `∀ (_ : qt6Dom isQuot u α r), β`. -/
private theorem tyDefEq_qt6 (ht : QuotStructTheory natOn t) (isQuot : Bool)
    {U n nα nβ : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    {u v : VLevel} {α₁ α₂ r₁ r₂ β₁ β₂ : Expr}
    {pα aα : WShape nα} {pβ aβ : WShape nβ} {a : WShape n}
    (hu : u.WF U)
    (hα : Der t U Γ₀ α₁ α₂ (.sort u))
    (hr : Der t U Γ₀ r₁ r₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))))
    (hβ : Der t U Γ₀ β₁ β₂ (.sort v))
    (hpα : pα.HasType aα) (haα : aα.T ≤ TShape.sort (vlevelNonZero u))
    (hLR_α : (GenLR t true ht.closed U Γ₀).DefEq α₁ α₂ (.sort u) pα aα)
    (hpβ : pβ.HasType aβ) (haβ : aβ.T ≤ TShape.sort (vlevelNonZero v))
    (hLR_β : (GenLR t true ht.closed U Γ₀).DefEq β₁ β₂ (.sort v) pβ aβ)
    (hρ_α : ∀ {d : TShape}, QuotLE natOn ρ d (.bvar 4) → d ≤ pα.T)
    (hρ_β : ∀ {d : TShape}, QuotLE natOn ρ d (.bvar 2) → d ≤ pβ.T)
    (ha : QuotLE natOn ρ a.T (.forallE (qt6Dom isQuot u (.bvar 4) (.bvar 3)) (.bvar 3)))
    (hta : a.HasType WShape.type) :
    (GenLR t true ht.closed U Γ₀).TyDefEq
      (.forallE (qt6Dom isQuot u α₁ r₁) β₁.lift)
      (.forallE (qt6Dom isQuot u α₂ r₂) β₂.lift) a := by
  have _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  have hβ1w : Der t U (.cdecl (qt6Dom isQuot u α₁ r₁) :: Γ₀) β₁.lift β₁.lift (.sort v) := by
    simpa [Expr.lift, Expr.liftN] using hβ.left.weak ht.closed _
  have hβ2w : Der t U (.cdecl (qt6Dom isQuot u α₂ r₂) :: Γ₀) β₂.lift β₂.lift (.sort v) := by
    simpa [Expr.lift, Expr.liftN] using hβ.right.weak ht.closed _
  have hβ12w : Der t U (.cdecl (qt6Dom isQuot u α₁ r₁) :: Γ₀) β₁.lift β₂.lift (.sort v) := by
    simpa [Expr.lift, Expr.liftN] using hβ.weak ht.closed _
  have hr₂ : Der t U Γ₀ r₂ r₂ (.forallE α₂ (.forallE α₂.lift (.sort .zero))) :=
    Derives.defeqDF (Der.relType ht.closed hα) hr.right
  cases isQuot with
  | false =>
    simp only [qt6Dom, Bool.false_eq_true, ↓reduceIte] at ha hβ1w hβ2w hβ12w ⊢
    refine GenLR.tyDefEq_forallE hα.left hβ1w hα.right hβ2w (TypePath.one hα) (TypePath.one hβ12w) ha hta
      (fun hd htd => tyDefEq_of_sort_rebound ht.closed hpα haα (hρ_α hd) htd hLR_α)
      (fun _ _ _ _ hc htc => by
        have hc_le : _ ≤ pβ.T := hρ_β (LE_InterpWith.weak_iff.1 hc)
        refine ⟨?_, ?_, ?_⟩
        · simpa [Expr.inst_lift_self] using
            tyDefEq_of_sort_rebound ht.closed hpβ haβ hc_le htc ((GenLR t true ht.closed U Γ₀).left hLR_β)
        · simpa [Expr.inst_lift_self] using
            tyDefEq_of_sort_rebound ht.closed hpβ haβ hc_le htc
              ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_β))
        · simpa [Expr.inst_lift_self] using
            tyDefEq_of_sort_rebound ht.closed hpβ haβ hc_le htc hLR_β)
  | true =>
    simp only [qt6Dom, ↓reduceIte] at ha hβ1w hβ2w hβ12w ⊢
    refine GenLR.tyDefEq_forallE
      (QuotStructTheory.quot_app2_congr ht hu hu rfl hα.left hr.left) hβ1w
      (QuotStructTheory.quot_app2_congr ht hu hu rfl hα.right hr₂) hβ2w
      (TypePath.one (QuotStructTheory.quot_app2_congr ht hu hu rfl hα hr))
      (TypePath.one hβ12w) ha hta
      (fun {k d} hd htd => by
        rcases QuotLE.quot_app2_inv hd with hbot | ⟨mα, hmα_bv, hle⟩
        · have hdb : d = WShape.bot := TShape.le_bot.1 hbot
          subst hdb; cases k <;> trivial
        · exact tyDefEq_quot_direct ht hu hu rfl hα hα.right hr hpα haα hLR_α
            (TShape.le_trans hle (encQuotT_mono (hρ_α hmα_bv))) htd)
      (fun _ _ _ _ hc htc => by
        have hc_le : _ ≤ pβ.T := hρ_β (LE_InterpWith.weak_iff.1 hc)
        refine ⟨?_, ?_, ?_⟩
        · simpa [Expr.inst_lift_self] using
            tyDefEq_of_sort_rebound ht.closed hpβ haβ hc_le htc ((GenLR t true ht.closed U Γ₀).left hLR_β)
        · simpa [Expr.inst_lift_self] using
            tyDefEq_of_sort_rebound ht.closed hpβ haβ hc_le htc
              ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_β))
        · simpa [Expr.inst_lift_self] using
            tyDefEq_of_sort_rebound ht.closed hpβ haβ hc_le htc hLR_β)

private def qt6Sort (isQuot : Bool) (u v : VLevel) : VLevel :=
  .imax (if isQuot then Revision.quotSort .v438 u else u) v

private def qt5Sort (isQuot : Bool) (u v : VLevel) : VLevel :=
  .imax (.imax u (.imax u (.imax .zero .zero))) (qt6Sort isQuot u v)

private def qt4Sort (isQuot : Bool) (u v : VLevel) : VLevel :=
  .imax (.imax u v) (qt5Sort isQuot u v)

private def qt3Sort (isQuot : Bool) (u v : VLevel) : VLevel :=
  .imax (.succ v) (qt4Sort isQuot u v)

private def qt2Sort (isQuot : Bool) (u v : VLevel) : VLevel :=
  .imax (.imax u (.imax u (.succ .zero))) (qt3Sort isQuot u v)

private theorem qt6_form (ht : QuotStructTheory natOn t) (isQuot : Bool)
    {U : Nat} {Γ : List LocalDecl} {u v : VLevel} {α₁ α₂ r₁ r₂ β₁ β₂ : Expr} (hu : u.WF U)
    (hα : Der t U Γ α₁ α₂ (.sort u))
    (hr : Der t U Γ r₁ r₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))))
    (hβ : Der t U Γ β₁ β₂ (.sort v)) :
    Der t U Γ
      (.forallE (qt6Dom isQuot u α₁ r₁) β₁.lift)
      (.forallE (qt6Dom isQuot u α₂ r₂) β₂.lift)
      (.sort (qt6Sort isQuot u v)) := by
  have hβw : Der t U (.cdecl (qt6Dom isQuot u α₁ r₁) :: Γ) β₁.lift β₂.lift (.sort v) := by
    simpa [Expr.lift, Expr.liftN] using hβ.weak ht.closed _
  cases isQuot with
  | false =>
    simp only [qt6Dom, qt6Sort, Bool.false_eq_true, ↓reduceIte] at hβw ⊢
    exact Derives.forallEDF hα hβw
  | true =>
    simp only [qt6Dom, qt6Sort, ↓reduceIte] at hβw ⊢
    exact Derives.forallEDF (QuotStructTheory.quot_app2_congr ht hu hu rfl hα hr) hβw

/-- Bottom-up rung 5: `TyDefEq` for `∀ (h : quotLiftInvTy v α r β f) (_ : qt6Dom ...), β`. -/
private theorem tyDefEq_qt5 (ht : QuotStructTheory natOn t) (isQuot : Bool)
    {U n nα nr nβ : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    {u v : VLevel} {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ : Expr}
    {pα aα : WShape nα} {pr dr : WShape nr} {pβ aβ : WShape nβ} {a : WShape n}
    (hu : u.WF U) (hv : v.WF U)
    (hα : Der t U Γ₀ α₁ α₂ (.sort u))
    (hr : Der t U Γ₀ r₁ r₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))))
    (hβ : Der t U Γ₀ β₁ β₂ (.sort v))
    (hf : Der t U Γ₀ f₁ f₂ (.forallE α₁ β₁.lift))
    (hpα : pα.HasType aα) (haα : aα.T ≤ TShape.sort (vlevelNonZero u))
    (hLR_α : (GenLR t true ht.closed U Γ₀).DefEq α₁ α₂ (.sort u) pα aα)
    (hpr : pr.HasType dr)
    (hdr : QuotLE natOn ρ dr.T (.forallE (.bvar 3) (.forallE (.bvar 4) (.sort .zero))))
    (hLR_r : (GenLR t true ht.closed U Γ₀).DefEq r₁ r₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))) pr dr)
    (hpβ : pβ.HasType aβ) (haβ : aβ.T ≤ TShape.sort (vlevelNonZero v))
    (hLR_β : (GenLR t true ht.closed U Γ₀).DefEq β₁ β₂ (.sort v) pβ aβ)
    (hρ_α : ∀ {d : TShape}, QuotLE natOn ρ d (.bvar 3) → d ≤ pα.T)
    (hρ_r : ∀ {d : TShape}, QuotLE natOn ρ d (.bvar 2) → d ≤ pr.T)
    (hρ_β : ∀ {d : TShape}, QuotLE natOn ρ d (.bvar 1) → d ≤ pβ.T)
    (ha : QuotLE natOn ρ a.T (.forallE (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
      (.forallE (qt6Dom isQuot u (.bvar 4) (.bvar 3)) (.bvar 3))))
    (hta : a.HasType WShape.type) :
    (GenLR t true ht.closed U Γ₀).TyDefEq
      (.forallE (quotLiftInvTy v α₁ r₁ β₁ f₁) (.forallE (qt6Dom isQuot u α₁.lift r₁.lift) (β₁.liftN 2)))
      (.forallE (quotLiftInvTy v α₂ r₂ β₂ f₂) (.forallE (qt6Dom isQuot u α₂.lift r₂.lift) (β₂.liftN 2))) a := by
  have _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  have hr₂ : Der t U Γ₀ r₂ r₂ (.forallE α₂ (.forallE α₂.lift (.sort .zero))) :=
    Derives.defeqDF (Der.relType ht.closed hα) hr.right
  have hf₂ : Der t U Γ₀ f₂ f₂ (.forallE α₂ β₂.lift) :=
    Derives.defeqDF (Derives.forallEDF hα (by simpa [Expr.lift, Expr.liftN] using hβ.weak ht.closed _)) hf.right
  have hB : ∀ {X₁ X₂ R₁ R₂ B₁ B₂ : Expr} (d : LocalDecl),
      Der t U Γ₀ X₁ X₂ (.sort u) →
      Der t U Γ₀ R₁ R₂ (.forallE X₁ (.forallE X₁.lift (.sort .zero))) →
      Der t U Γ₀ B₁ B₂ (.sort v) →
      Der t U (d :: Γ₀)
        (.forallE (qt6Dom isQuot u X₁.lift R₁.lift) (B₁.liftN 2))
        (.forallE (qt6Dom isQuot u X₂.lift R₂.lift) (B₂.liftN 2))
        (.sort (qt6Sort isQuot u v)) := by
    intro X₁ X₂ R₁ R₂ B₁ B₂ d hX hR hB'
    have hXw : Der t U (d :: Γ₀) X₁.lift X₂.lift (.sort u) := by simpa [Expr.lift, Expr.liftN] using hX.weak ht.closed d
    have hRw : Der t U (d :: Γ₀) R₁.lift R₂.lift (.forallE X₁.lift (.forallE X₁.lift.lift (.sort .zero))) := by
      simpa [Expr.lift, Expr.liftN, lift_liftN11] using hR.weak ht.closed d
    have hBw : Der t U (d :: Γ₀) B₁.lift B₂.lift (.sort v) := by simpa [Expr.lift, Expr.liftN] using hB'.weak ht.closed d
    simpa [Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using qt6_form ht isQuot hu hXw hRw hBw
  refine GenLR.tyDefEq_forallE
    (quotLiftInvTy_congr ht hv hα.left hr.left hβ.left hf.left) (hB _ hα.left hr.left hβ.left)
    (quotLiftInvTy_congr ht hv hα.right hr₂ hβ.right hf₂) (hB _ hα.right hr₂ hβ.right)
    (TypePath.one (quotLiftInvTy_congr ht hv hα hr hβ hf)) (TypePath.one (hB _ hα hr hβ)) ha hta
    (fun hd htd => tyDefEq_quotInvTy ht hv hα hr hβ hf hpα haα hLR_α hpr hdr hLR_r hρ_α hρ_r hd htd)
    (fun _ _ _ _ hc htc => by
      have hinst_dom : ∀ (X R : Expr) (x : Expr), (qt6Dom isQuot u X.lift R.lift).inst x = qt6Dom isQuot u X R := by
        intro X R x; cases isQuot <;> simp [qt6Dom, Expr.inst, Expr.inst_lift_self]
      have hinst_b : ∀ (B x : Expr), (B.liftN 2).inst x 1 = B.lift := fun B x => by
        simpa [Expr.lift] using inst_liftN_succ_self B x 1
      refine ⟨?_, ?_, ?_⟩
      · simpa [Expr.inst, hinst_dom, hinst_b] using
          tyDefEq_qt6 ht isQuot hu hα.left hr.left hβ.left hpα haα ((GenLR t true ht.closed U Γ₀).left hLR_α)
            hpβ haβ ((GenLR t true ht.closed U Γ₀).left hLR_β)
            (fun h => hρ_α (LE_InterpWith.weak_iff.1 h)) (fun h => hρ_β (LE_InterpWith.weak_iff.1 h)) hc htc
      · simpa [Expr.inst, hinst_dom, hinst_b] using
          tyDefEq_qt6 ht isQuot hu hα.right hr₂ hβ.right hpα haα
            ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_α))
            hpβ haβ ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_β))
            (fun h => hρ_α (LE_InterpWith.weak_iff.1 h)) (fun h => hρ_β (LE_InterpWith.weak_iff.1 h)) hc htc
      · simpa [Expr.inst, hinst_dom, hinst_b] using
          tyDefEq_qt6 ht isQuot hu hα hr hβ hpα haα hLR_α hpβ haβ hLR_β
            (fun h => hρ_α (LE_InterpWith.weak_iff.1 h)) (fun h => hρ_β (LE_InterpWith.weak_iff.1 h)) hc htc)

private theorem qt5_form (ht : QuotStructTheory natOn t) (isQuot : Bool)
    {U : Nat} {Γ : List LocalDecl} {u v : VLevel} {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ : Expr}
    (hu : u.WF U) (hv : v.WF U)
    (hα : Der t U Γ α₁ α₂ (.sort u))
    (hr : Der t U Γ r₁ r₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))))
    (hβ : Der t U Γ β₁ β₂ (.sort v))
    (hf : Der t U Γ f₁ f₂ (.forallE α₁ β₁.lift)) :
    Der t U Γ
      (.forallE (quotLiftInvTy v α₁ r₁ β₁ f₁) (.forallE (qt6Dom isQuot u α₁.lift r₁.lift) (β₁.liftN 2)))
      (.forallE (quotLiftInvTy v α₂ r₂ β₂ f₂) (.forallE (qt6Dom isQuot u α₂.lift r₂.lift) (β₂.liftN 2)))
      (.sort (qt5Sort isQuot u v)) := by
  let d : LocalDecl := .cdecl (quotLiftInvTy v α₁ r₁ β₁ f₁)
  have hαw : Der t U (d :: Γ) α₁.lift α₂.lift (.sort u) := by simpa [Expr.lift, Expr.liftN] using hα.weak ht.closed d
  have hrw : Der t U (d :: Γ) r₁.lift r₂.lift (.forallE α₁.lift (.forallE α₁.lift.lift (.sort .zero))) := by
    simpa [Expr.lift, Expr.liftN, lift_liftN11] using hr.weak ht.closed d
  have hβw : Der t U (d :: Γ) β₁.lift β₂.lift (.sort v) := by simpa [Expr.lift, Expr.liftN] using hβ.weak ht.closed d
  exact Derives.forallEDF (quotLiftInvTy_congr ht hv hα hr hβ hf)
    (by simpa [Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using qt6_form ht isQuot hu hαw hrw hβw)

/-- Bottom-up rung 4: `TyDefEq` for `∀ (f : α → β), qt5`. -/
private theorem tyDefEq_qt4 (ht : QuotStructTheory natOn t) (isQuot : Bool)
    {U n nα nr nβ : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    {u v : VLevel} {α₁ α₂ r₁ r₂ β₁ β₂ : Expr}
    {pα aα : WShape nα} {pr dr : WShape nr} {pβ aβ : WShape nβ} {a : WShape n}
    (hu : u.WF U) (hv : v.WF U)
    (hα : Der t U Γ₀ α₁ α₂ (.sort u))
    (hr : Der t U Γ₀ r₁ r₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))))
    (hβ : Der t U Γ₀ β₁ β₂ (.sort v))
    (hpα : pα.HasType aα) (haα : aα.T ≤ TShape.sort (vlevelNonZero u))
    (hLR_α : (GenLR t true ht.closed U Γ₀).DefEq α₁ α₂ (.sort u) pα aα)
    (hpr : pr.HasType dr)
    (hdr : QuotLE natOn ρ dr.T (.forallE (.bvar 2) (.forallE (.bvar 3) (.sort .zero))))
    (hLR_r : (GenLR t true ht.closed U Γ₀).DefEq r₁ r₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))) pr dr)
    (hpβ : pβ.HasType aβ) (haβ : aβ.T ≤ TShape.sort (vlevelNonZero v))
    (hLR_β : (GenLR t true ht.closed U Γ₀).DefEq β₁ β₂ (.sort v) pβ aβ)
    (hρ_α : ∀ {d : TShape}, QuotLE natOn ρ d (.bvar 2) → d ≤ pα.T)
    (hρ_r : ∀ {d : TShape}, QuotLE natOn ρ d (.bvar 1) → d ≤ pr.T)
    (hρ_β : ∀ {d : TShape}, QuotLE natOn ρ d (.bvar 0) → d ≤ pβ.T)
    (ha : QuotLE natOn ρ a.T (.forallE (.forallE (.bvar 2) (.bvar 1))
      (.forallE (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
        (.forallE (qt6Dom isQuot u (.bvar 4) (.bvar 3)) (.bvar 3)))))
    (hta : a.HasType WShape.type) :
    (GenLR t true ht.closed U Γ₀).TyDefEq
      (.forallE (.forallE α₁ β₁.lift)
        (.forallE (quotLiftInvTy v α₁.lift r₁.lift β₁.lift (.bvar 0))
          (.forallE (qt6Dom isQuot u (α₁.liftN 2) (r₁.liftN 2)) (β₁.liftN 3))))
      (.forallE (.forallE α₂ β₂.lift)
        (.forallE (quotLiftInvTy v α₂.lift r₂.lift β₂.lift (.bvar 0))
          (.forallE (qt6Dom isQuot u (α₂.liftN 2) (r₂.liftN 2)) (β₂.liftN 3)))) a := by
  have _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  have hr₂ : Der t U Γ₀ r₂ r₂ (.forallE α₂ (.forallE α₂.lift (.sort .zero))) :=
    Derives.defeqDF (Der.relType ht.closed hα) hr.right
  have hArr : ∀ {X₁ X₂ B₁ B₂ : Expr}, Der t U Γ₀ X₁ X₂ (.sort u) → Der t U Γ₀ B₁ B₂ (.sort v) →
      Der t U Γ₀ (.forallE X₁ B₁.lift) (.forallE X₂ B₂.lift) (.sort (.imax u v)) := fun hX hB =>
    Derives.forallEDF hX (by simpa [Expr.lift, Expr.liftN] using hB.weak ht.closed _)
  have hB : ∀ {X₁ X₂ R₁ R₂ B₁ B₂ : Expr}, Der t U Γ₀ X₁ X₂ (.sort u) →
      Der t U Γ₀ R₁ R₂ (.forallE X₁ (.forallE X₁.lift (.sort .zero))) →
      Der t U Γ₀ B₁ B₂ (.sort v) →
      Der t U (.cdecl (.forallE X₁ B₁.lift) :: Γ₀)
        (.forallE (quotLiftInvTy v X₁.lift R₁.lift B₁.lift (.bvar 0))
          (.forallE (qt6Dom isQuot u (X₁.liftN 2) (R₁.liftN 2)) (B₁.liftN 3)))
        (.forallE (quotLiftInvTy v X₂.lift R₂.lift B₂.lift (.bvar 0))
          (.forallE (qt6Dom isQuot u (X₂.liftN 2) (R₂.liftN 2)) (B₂.liftN 3)))
        (.sort (qt5Sort isQuot u v)) := by
    intro X₁ X₂ R₁ R₂ B₁ B₂ hX hR hB'
    let d : LocalDecl := .cdecl (.forallE X₁ B₁.lift)
    have hXw : Der t U (d :: Γ₀) X₁.lift X₂.lift (.sort u) := by simpa [Expr.lift, Expr.liftN] using hX.weak ht.closed d
    have hRw : Der t U (d :: Γ₀) R₁.lift R₂.lift (.forallE X₁.lift (.forallE X₁.lift.lift (.sort .zero))) := by
      simpa [Expr.lift, Expr.liftN, lift_liftN11] using hR.weak ht.closed d
    have hBw : Der t U (d :: Γ₀) B₁.lift B₂.lift (.sort v) := by simpa [Expr.lift, Expr.liftN] using hB'.weak ht.closed d
    have hfw : Der t U (d :: Γ₀) (.bvar 0) (.bvar 0) (.forallE X₁.lift B₁.lift.lift) := by
      simpa [d, Expr.lift, Expr.liftN, lift_liftN11] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := d :: Γ₀) .zeroC)
    simpa [Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using qt5_form ht isQuot hu hv hXw hRw hBw hfw
  refine GenLR.tyDefEq_forallE (hArr hα.left hβ.left) (hB hα.left hr.left hβ.left)
    (hArr hα.right hβ.right) (hB hα.right hr₂ hβ.right)
    (TypePath.one (hArr hα hβ)) (TypePath.one (hB hα hr hβ)) ha hta
    (fun hd htd => GenLR.tyDefEq_forallE hα.left
      (by simpa [Expr.lift, Expr.liftN] using hβ.left.weak ht.closed _)
      hα.right (by simpa [Expr.lift, Expr.liftN] using hβ.right.weak ht.closed _)
      (TypePath.one hα) (TypePath.one (by simpa [Expr.lift, Expr.liftN] using hβ.weak ht.closed _)) hd htd
      (fun hd' htd' => tyDefEq_of_sort_rebound ht.closed hpα haα (hρ_α hd') htd' hLR_α)
      (fun _ _ _ _ hc' htc' => by
        have hc_le : _ ≤ pβ.T := hρ_β (LE_InterpWith.weak_iff.1 hc')
        refine ⟨?_, ?_, ?_⟩
        · simpa [Expr.inst_lift_self] using
            tyDefEq_of_sort_rebound ht.closed hpβ haβ hc_le htc' ((GenLR t true ht.closed U Γ₀).left hLR_β)
        · simpa [Expr.inst_lift_self] using
            tyDefEq_of_sort_rebound ht.closed hpβ haβ hc_le htc'
              ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_β))
        · simpa [Expr.inst_lift_self] using
            tyDefEq_of_sort_rebound ht.closed hpβ haβ hc_le htc' hLR_β))
    (fun {k d p c f₁ f₂} _ _ hf _ hc htc => by
      have hinst_inv : ∀ (X R B x : Expr),
          (quotLiftInvTy v X.lift R.lift B.lift (.bvar 0)).inst x = quotLiftInvTy v X R B x := fun X R B x => by
        simp [quotLiftInvTy, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.liftN_zero,
          Expr.liftN_liftN_merge, inst_liftN_succ_self]
      have hinst_dom : ∀ (X R x : Expr),
          (qt6Dom isQuot u (X.liftN 2) (R.liftN 2)).inst x 1 = qt6Dom isQuot u X.lift R.lift := fun X R x => by
        cases isQuot <;> simp [qt6Dom, Expr.inst, Expr.lift, inst_liftN_succ_self]
      have hinst_b : ∀ (B x : Expr), (B.liftN 3).inst x 2 = B.liftN 2 := fun B x =>
        inst_liftN_succ_self B x 2
      have hdr_w : QuotLE natOn (ρ.push p.T) dr.T (.forallE (.bvar 3) (.forallE (.bvar 4) (.sort .zero))) := by
        simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using hdr.weak (x := p.T)
      have hf₂ : Der t U Γ₀ f₁ f₂ (.forallE α₂ β₂.lift) := Derives.defeqDF (hArr hα hβ) hf
      refine ⟨?_, ?_, ?_⟩
      · simpa [Expr.inst, hinst_inv, hinst_dom, hinst_b] using
          tyDefEq_qt5 ht isQuot hu hv hα.left hr.left hβ.left hf hpα haα
            ((GenLR t true ht.closed U Γ₀).left hLR_α) hpr hdr_w ((GenLR t true ht.closed U Γ₀).left hLR_r)
            hpβ haβ ((GenLR t true ht.closed U Γ₀).left hLR_β)
            (fun h => hρ_α (LE_InterpWith.weak_iff.1 h)) (fun h => hρ_r (LE_InterpWith.weak_iff.1 h))
            (fun h => hρ_β (LE_InterpWith.weak_iff.1 h)) hc htc
      · have hLR_r2 : (GenLR t true ht.closed U Γ₀).DefEq r₂ r₂ (.forallE α₂ (.forallE α₂.lift (.sort .zero))) pr dr :=
          (GenLR t true ht.closed U Γ₀).conv
            (tyDefEq_relType hα hpα haα hLR_α hρ_α hdr hpr.isType)
            ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_r))
        simpa [Expr.inst, hinst_inv, hinst_dom, hinst_b] using
          tyDefEq_qt5 ht isQuot hu hv hα.right hr₂ hβ.right hf₂ hpα haα
            ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_α))
            hpr hdr_w hLR_r2 hpβ haβ
            ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_β))
            (fun h => hρ_α (LE_InterpWith.weak_iff.1 h)) (fun h => hρ_r (LE_InterpWith.weak_iff.1 h))
            (fun h => hρ_β (LE_InterpWith.weak_iff.1 h)) hc htc
      · simpa [Expr.inst, hinst_inv, hinst_dom, hinst_b] using
          tyDefEq_qt5 ht isQuot hu hv hα hr hβ hf.left hpα haα hLR_α hpr hdr_w hLR_r hpβ haβ hLR_β
            (fun h => hρ_α (LE_InterpWith.weak_iff.1 h)) (fun h => hρ_r (LE_InterpWith.weak_iff.1 h))
            (fun h => hρ_β (LE_InterpWith.weak_iff.1 h)) hc htc)

private theorem qt4_form (ht : QuotStructTheory natOn t) (isQuot : Bool)
    {U : Nat} {Γ : List LocalDecl} {u v : VLevel} {α₁ α₂ r₁ r₂ β₁ β₂ : Expr}
    (hu : u.WF U) (hv : v.WF U)
    (hα : Der t U Γ α₁ α₂ (.sort u))
    (hr : Der t U Γ r₁ r₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))))
    (hβ : Der t U Γ β₁ β₂ (.sort v)) :
    Der t U Γ
      (.forallE (.forallE α₁ β₁.lift)
        (.forallE (quotLiftInvTy v α₁.lift r₁.lift β₁.lift (.bvar 0))
          (.forallE (qt6Dom isQuot u (α₁.liftN 2) (r₁.liftN 2)) (β₁.liftN 3))))
      (.forallE (.forallE α₂ β₂.lift)
        (.forallE (quotLiftInvTy v α₂.lift r₂.lift β₂.lift (.bvar 0))
          (.forallE (qt6Dom isQuot u (α₂.liftN 2) (r₂.liftN 2)) (β₂.liftN 3))))
      (.sort (qt4Sort isQuot u v)) := by
  let d : LocalDecl := .cdecl (.forallE α₁ β₁.lift)
  have hαw : Der t U (d :: Γ) α₁.lift α₂.lift (.sort u) := by simpa [Expr.lift, Expr.liftN] using hα.weak ht.closed d
  have hrw : Der t U (d :: Γ) r₁.lift r₂.lift (.forallE α₁.lift (.forallE α₁.lift.lift (.sort .zero))) := by
    simpa [Expr.lift, Expr.liftN, lift_liftN11] using hr.weak ht.closed d
  have hβw : Der t U (d :: Γ) β₁.lift β₂.lift (.sort v) := by simpa [Expr.lift, Expr.liftN] using hβ.weak ht.closed d
  have hfw : Der t U (d :: Γ) (.bvar 0) (.bvar 0) (.forallE α₁.lift β₁.lift.lift) := by
    simpa [d, Expr.lift, Expr.liftN, lift_liftN11] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := d :: Γ) .zeroC)
  exact Derives.forallEDF (Derives.forallEDF hα (by simpa [Expr.lift, Expr.liftN] using hβ.weak ht.closed _))
    (by simpa [Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using qt5_form ht isQuot hu hv hαw hrw hβw hfw)

/-- Bottom-up rung 3: `TyDefEq` for `∀ (β : Sort v), qt4`. -/
private theorem tyDefEq_qt3 (ht : QuotStructTheory natOn t) (isQuot : Bool)
    {U n nα nr : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    {u v : VLevel} {α₁ α₂ r₁ r₂ : Expr}
    {pα aα : WShape nα} {pr dr : WShape nr} {a : WShape n}
    (hu : u.WF U) (hv : v.WF U)
    (hα : Der t U Γ₀ α₁ α₂ (.sort u))
    (hr : Der t U Γ₀ r₁ r₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))))
    (hpα : pα.HasType aα) (haα : aα.T ≤ TShape.sort (vlevelNonZero u))
    (hLR_α : (GenLR t true ht.closed U Γ₀).DefEq α₁ α₂ (.sort u) pα aα)
    (hpr : pr.HasType dr)
    (hdr : QuotLE natOn ρ dr.T (.forallE (.bvar 1) (.forallE (.bvar 2) (.sort .zero))))
    (hLR_r : (GenLR t true ht.closed U Γ₀).DefEq r₁ r₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))) pr dr)
    (hρ_α : ∀ {d : TShape}, QuotLE natOn ρ d (.bvar 1) → d ≤ pα.T)
    (hρ_r : ∀ {d : TShape}, QuotLE natOn ρ d (.bvar 0) → d ≤ pr.T)
    (ha : QuotLE natOn ρ a.T (.forallE (.sort v) (.forallE (.forallE (.bvar 2) (.bvar 1))
      (.forallE (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
        (.forallE (qt6Dom isQuot u (.bvar 4) (.bvar 3)) (.bvar 3))))))
    (hta : a.HasType WShape.type) :
    (GenLR t true ht.closed U Γ₀).TyDefEq
      (.forallE (.sort v) (.forallE (.forallE α₁.lift (.bvar 1))
        (.forallE (quotLiftInvTy v (α₁.liftN 2) (r₁.liftN 2) (.bvar 1) (.bvar 0))
          (.forallE (qt6Dom isQuot u (α₁.liftN 3) (r₁.liftN 3)) (.bvar 3)))))
      (.forallE (.sort v) (.forallE (.forallE α₂.lift (.bvar 1))
        (.forallE (quotLiftInvTy v (α₂.liftN 2) (r₂.liftN 2) (.bvar 1) (.bvar 0))
          (.forallE (qt6Dom isQuot u (α₂.liftN 3) (r₂.liftN 3)) (.bvar 3))))) a := by
  have _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  have hr₂ : Der t U Γ₀ r₂ r₂ (.forallE α₂ (.forallE α₂.lift (.sort .zero))) :=
    Derives.defeqDF (Der.relType ht.closed hα) hr.right
  have hB : ∀ {X₁ X₂ R₁ R₂ : Expr}, Der t U Γ₀ X₁ X₂ (.sort u) →
      Der t U Γ₀ R₁ R₂ (.forallE X₁ (.forallE X₁.lift (.sort .zero))) →
      Der t U (.cdecl (.sort v) :: Γ₀)
        (.forallE (.forallE X₁.lift (.bvar 1))
          (.forallE (quotLiftInvTy v (X₁.liftN 2) (R₁.liftN 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom isQuot u (X₁.liftN 3) (R₁.liftN 3)) (.bvar 3))))
        (.forallE (.forallE X₂.lift (.bvar 1))
          (.forallE (quotLiftInvTy v (X₂.liftN 2) (R₂.liftN 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom isQuot u (X₂.liftN 3) (R₂.liftN 3)) (.bvar 3))))
        (.sort (qt4Sort isQuot u v)) := by
    intro X₁ X₂ R₁ R₂ hX hR
    let d : LocalDecl := .cdecl (.sort v)
    have hXw : Der t U (d :: Γ₀) X₁.lift X₂.lift (.sort u) := by simpa [Expr.lift, Expr.liftN] using hX.weak ht.closed d
    have hRw : Der t U (d :: Γ₀) R₁.lift R₂.lift (.forallE X₁.lift (.forallE X₁.lift.lift (.sort .zero))) := by
      simpa [Expr.lift, Expr.liftN, lift_liftN11] using hR.weak ht.closed d
    have hβw : Der t U (d :: Γ₀) (.bvar 0) (.bvar 0) (.sort v) := by
      simpa [d, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := d :: Γ₀) .zeroC)
    simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_liftN_merge] using qt4_form ht isQuot hu hv hXw hRw hβw
  refine GenLR.tyDefEq_forallE (Derives.sortDF hv hv rfl) (hB hα.left hr.left)
    (Derives.sortDF hv hv rfl) (hB hα.right hr₂) .same (TypePath.one (hB hα hr)) ha hta
    (fun hd htd => GenLR.tyDefEq_sort rfl hd htd)
    (fun {k d p c β₁ β₂} hd hp hβ hLR_β hc htc => by
      have hinst_all : ∀ (X R B : Expr),
          (Expr.forallE (.forallE X.lift (.bvar 1))
            (.forallE (quotLiftInvTy v (X.liftN 2) (R.liftN 2) (.bvar 1) (.bvar 0))
              (.forallE (qt6Dom isQuot u (X.liftN 3) (R.liftN 3)) (.bvar 3)))).inst B =
          Expr.forallE (.forallE X B.lift)
            (.forallE (quotLiftInvTy v X.lift R.lift B.lift (.bvar 0))
              (.forallE (qt6Dom isQuot u (X.liftN 2) (R.liftN 2)) (B.liftN 3))) := fun X R B => by
        cases isQuot <;>
          simp [qt6Dom, quotLiftInvTy, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN,
            Expr.liftN_zero, Expr.liftN_liftN_merge, inst_liftN_succ_self]
      have hdr_w : QuotLE natOn (ρ.push p.T) dr.T (.forallE (.bvar 2) (.forallE (.bvar 3) (.sort .zero))) := by
        simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using hdr.weak (x := p.T)
      refine ⟨?_, ?_, ?_⟩
      · simpa [hinst_all] using
          tyDefEq_qt4 ht isQuot hu hv hα.left hr.left hβ hpα haα ((GenLR t true ht.closed U Γ₀).left hLR_α)
            hpr hdr_w ((GenLR t true ht.closed U Γ₀).left hLR_r) hp (LE_InterpWith.sort_le hd) hLR_β
            (fun h => hρ_α (LE_InterpWith.weak_iff.1 h)) (fun h => hρ_r (LE_InterpWith.weak_iff.1 h))
            (fun h => LE_InterpWith.bvar_iff.1 h) hc htc
      · have hLR_r2 : (GenLR t true ht.closed U Γ₀).DefEq r₂ r₂ (.forallE α₂ (.forallE α₂.lift (.sort .zero))) pr dr :=
          (GenLR t true ht.closed U Γ₀).conv
            (tyDefEq_relType hα hpα haα hLR_α hρ_α hdr hpr.isType)
            ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_r))
        simpa [hinst_all] using
          tyDefEq_qt4 ht isQuot hu hv hα.right hr₂ hβ hpα haα
            ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_α))
            hpr hdr_w hLR_r2 hp (LE_InterpWith.sort_le hd) hLR_β
            (fun h => hρ_α (LE_InterpWith.weak_iff.1 h)) (fun h => hρ_r (LE_InterpWith.weak_iff.1 h))
            (fun h => LE_InterpWith.bvar_iff.1 h) hc htc
      · simpa [hinst_all] using
          tyDefEq_qt4 ht isQuot hu hv hα hr hβ.left hpα haα hLR_α hpr hdr_w hLR_r
            hp (LE_InterpWith.sort_le hd) ((GenLR t true ht.closed U Γ₀).left hLR_β)
            (fun h => hρ_α (LE_InterpWith.weak_iff.1 h)) (fun h => hρ_r (LE_InterpWith.weak_iff.1 h))
            (fun h => LE_InterpWith.bvar_iff.1 h) hc htc)

private theorem qt3_form (ht : QuotStructTheory natOn t) (isQuot : Bool)
    {U : Nat} {Γ : List LocalDecl} {u v : VLevel} {α₁ α₂ r₁ r₂ : Expr}
    (hu : u.WF U) (hv : v.WF U)
    (hα : Der t U Γ α₁ α₂ (.sort u))
    (hr : Der t U Γ r₁ r₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero)))) :
    Der t U Γ
      (.forallE (.sort v) (.forallE (.forallE α₁.lift (.bvar 1))
        (.forallE (quotLiftInvTy v (α₁.liftN 2) (r₁.liftN 2) (.bvar 1) (.bvar 0))
          (.forallE (qt6Dom isQuot u (α₁.liftN 3) (r₁.liftN 3)) (.bvar 3)))))
      (.forallE (.sort v) (.forallE (.forallE α₂.lift (.bvar 1))
        (.forallE (quotLiftInvTy v (α₂.liftN 2) (r₂.liftN 2) (.bvar 1) (.bvar 0))
          (.forallE (qt6Dom isQuot u (α₂.liftN 3) (r₂.liftN 3)) (.bvar 3)))))
      (.sort (qt3Sort isQuot u v)) := by
  let d : LocalDecl := .cdecl (.sort v)
  have hαw : Der t U (d :: Γ) α₁.lift α₂.lift (.sort u) := by simpa [Expr.lift, Expr.liftN] using hα.weak ht.closed d
  have hrw : Der t U (d :: Γ) r₁.lift r₂.lift (.forallE α₁.lift (.forallE α₁.lift.lift (.sort .zero))) := by
    simpa [Expr.lift, Expr.liftN, lift_liftN11] using hr.weak ht.closed d
  have hβw : Der t U (d :: Γ) (.bvar 0) (.bvar 0) (.sort v) := by
    simpa [d, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := d :: Γ) .zeroC)
  exact Derives.forallEDF (Derives.sortDF hv hv rfl)
    (by simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_liftN_merge] using qt4_form ht isQuot hu hv hαw hrw hβw)

/-- Bottom-up rung 2: `TyDefEq` for `∀ (r : α → α → Prop), qt3`. -/
private theorem tyDefEq_qt2 (ht : QuotStructTheory natOn t) (isQuot : Bool)
    {U n nα : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    {u v : VLevel} {α₁ α₂ : Expr} {pα aα : WShape nα} {a : WShape n}
    (hu : u.WF U) (hv : v.WF U)
    (hα : Der t U Γ₀ α₁ α₂ (.sort u))
    (hpα : pα.HasType aα) (haα : aα.T ≤ TShape.sort (vlevelNonZero u))
    (hLR_α : (GenLR t true ht.closed U Γ₀).DefEq α₁ α₂ (.sort u) pα aα)
    (hρ_α : ∀ {d : TShape}, QuotLE natOn ρ d (.bvar 0) → d ≤ pα.T)
    (ha : QuotLE natOn ρ a.T (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
      (.forallE (.sort v) (.forallE (.forallE (.bvar 2) (.bvar 1))
        (.forallE (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
          (.forallE (qt6Dom isQuot u (.bvar 4) (.bvar 3)) (.bvar 3)))))))
    (hta : a.HasType WShape.type) :
    (GenLR t true ht.closed U Γ₀).TyDefEq
      (.forallE (.forallE α₁ (.forallE α₁.lift (.sort .zero)))
        (.forallE (.sort v) (.forallE (.forallE (α₁.liftN 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (α₁.liftN 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom isQuot u (α₁.liftN 4) (.bvar 3)) (.bvar 3))))))
      (.forallE (.forallE α₂ (.forallE α₂.lift (.sort .zero)))
        (.forallE (.sort v) (.forallE (.forallE (α₂.liftN 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (α₂.liftN 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom isQuot u (α₂.liftN 4) (.bvar 3)) (.bvar 3)))))) a := by
  have _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  have hB : ∀ {X₁ X₂ : Expr}, Der t U Γ₀ X₁ X₂ (.sort u) →
      Der t U (.cdecl (.forallE X₁ (.forallE X₁.lift (.sort .zero))) :: Γ₀)
        (.forallE (.sort v) (.forallE (.forallE (X₁.liftN 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (X₁.liftN 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom isQuot u (X₁.liftN 4) (.bvar 3)) (.bvar 3)))))
        (.forallE (.sort v) (.forallE (.forallE (X₂.liftN 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (X₂.liftN 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom isQuot u (X₂.liftN 4) (.bvar 3)) (.bvar 3)))))
        (.sort (qt3Sort isQuot u v)) := by
    intro X₁ X₂ hX
    let d : LocalDecl := .cdecl (.forallE X₁ (.forallE X₁.lift (.sort .zero)))
    have hXw : Der t U (d :: Γ₀) X₁.lift X₂.lift (.sort u) := by simpa [Expr.lift, Expr.liftN] using hX.weak ht.closed d
    have hrw : Der t U (d :: Γ₀) (.bvar 0) (.bvar 0) (.forallE X₁.lift (.forallE X₁.lift.lift (.sort .zero))) := by
      simpa [d, Expr.lift, Expr.liftN, lift_liftN11] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := d :: Γ₀) .zeroC)
    simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_liftN_merge] using qt3_form ht isQuot hu hv hXw hrw
  refine GenLR.tyDefEq_forallE (Der.relType ht.closed hα.left) (hB hα.left)
    (Der.relType ht.closed hα.right) (hB hα.right)
    (TypePath.one (Der.relType ht.closed hα)) (TypePath.one (hB hα)) ha hta
    (fun hd htd => tyDefEq_relType hα hpα haα hLR_α hρ_α hd htd)
    (fun {k d p c r₁ r₂} hd hp hr hLR_r hc htc => by
      have hinst_all : ∀ (X R : Expr),
          (Expr.forallE (.sort v) (.forallE (.forallE (X.liftN 2) (.bvar 1))
            (.forallE (quotLiftInvTy v (X.liftN 3) (.bvar 2) (.bvar 1) (.bvar 0))
              (.forallE (qt6Dom isQuot u (X.liftN 4) (.bvar 3)) (.bvar 3))))).inst R =
          Expr.forallE (.sort v) (.forallE (.forallE X.lift (.bvar 1))
            (.forallE (quotLiftInvTy v (X.liftN 2) (R.liftN 2) (.bvar 1) (.bvar 0))
              (.forallE (qt6Dom isQuot u (X.liftN 3) (R.liftN 3)) (.bvar 3)))) := fun X R => by
        cases isQuot <;>
          simp [qt6Dom, quotLiftInvTy, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN,
            Expr.liftN_liftN_merge, inst_liftN_succ_self]
      have hd_w : QuotLE natOn (ρ.push p.T) d.T (.forallE (.bvar 1) (.forallE (.bvar 2) (.sort .zero))) := by
        simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using hd.weak (x := p.T)
      have hr₂ : Der t U Γ₀ r₁ r₂ (.forallE α₂ (.forallE α₂.lift (.sort .zero))) :=
        Derives.defeqDF (Der.relType ht.closed hα) hr
      have hLR_r2 : (GenLR t true ht.closed U Γ₀).DefEq r₁ r₂ (.forallE α₂ (.forallE α₂.lift (.sort .zero))) p d :=
        (GenLR t true ht.closed U Γ₀).conv (tyDefEq_relType hα hpα haα hLR_α hρ_α hd hp.isType) hLR_r
      refine ⟨?_, ?_, ?_⟩
      · simpa [hinst_all] using
          tyDefEq_qt3 ht isQuot hu hv hα.left hr hpα haα ((GenLR t true ht.closed U Γ₀).left hLR_α)
            hp hd_w hLR_r (fun h => hρ_α (LE_InterpWith.weak_iff.1 h))
            (fun h => LE_InterpWith.bvar_iff.1 h) hc htc
      · simpa [hinst_all] using
          tyDefEq_qt3 ht isQuot hu hv hα.right hr₂ hpα haα
            ((GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_α))
            hp hd_w hLR_r2 (fun h => hρ_α (LE_InterpWith.weak_iff.1 h))
            (fun h => LE_InterpWith.bvar_iff.1 h) hc htc
      · simpa [hinst_all] using
          tyDefEq_qt3 ht isQuot hu hv hα hr.left hpα haα hLR_α hp hd_w
            ((GenLR t true ht.closed U Γ₀).left hLR_r)
            (fun h => hρ_α (LE_InterpWith.weak_iff.1 h))
            (fun h => LE_InterpWith.bvar_iff.1 h) hc htc)

private theorem qt2_form (ht : QuotStructTheory natOn t) (isQuot : Bool)
    {U : Nat} {Γ : List LocalDecl} {u v : VLevel} {α₁ α₂ : Expr}
    (hu : u.WF U) (hv : v.WF U) (hα : Der t U Γ α₁ α₂ (.sort u)) :
    Der t U Γ
      (.forallE (.forallE α₁ (.forallE α₁.lift (.sort .zero)))
        (.forallE (.sort v) (.forallE (.forallE (α₁.liftN 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (α₁.liftN 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom isQuot u (α₁.liftN 4) (.bvar 3)) (.bvar 3))))))
      (.forallE (.forallE α₂ (.forallE α₂.lift (.sort .zero)))
        (.forallE (.sort v) (.forallE (.forallE (α₂.liftN 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (α₂.liftN 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom isQuot u (α₂.liftN 4) (.bvar 3)) (.bvar 3))))))
      (.sort (qt2Sort isQuot u v)) := by
  let d : LocalDecl := .cdecl (.forallE α₁ (.forallE α₁.lift (.sort .zero)))
  have hαw : Der t U (d :: Γ) α₁.lift α₂.lift (.sort u) := by simpa [Expr.lift, Expr.liftN] using hα.weak ht.closed d
  have hrw : Der t U (d :: Γ) (.bvar 0) (.bvar 0) (.forallE α₁.lift (.forallE α₁.lift.lift (.sort .zero))) := by
    simpa [d, Expr.lift, Expr.liftN, lift_liftN11] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := d :: Γ) .zeroC)
  exact Derives.forallEDF (Der.relType ht.closed hα)
    (by simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_liftN_merge] using qt3_form ht isQuot hu hv hαw hrw)

/-- Bottom-up rung 1: `TyDefEq` for both `canonicalQuotLiftType.instL [u, v]` (`isQuot = true`)
and `quotEqn.type.instL [u, v]` (`isQuot = false`). -/
private theorem tyDefEq_qt1 (ht : QuotStructTheory natOn t) (isQuot : Bool)
    {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation} {u v : VLevel} {a : WShape n}
    (hu : u.WF U) (hv : v.WF U)
    (ha : QuotLE natOn ρ a.T (.forallE (.sort u) (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
      (.forallE (.sort v) (.forallE (.forallE (.bvar 2) (.bvar 1))
        (.forallE (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
          (.forallE (qt6Dom isQuot u (.bvar 4) (.bvar 3)) (.bvar 3))))))))
    (hta : a.HasType WShape.type) :
    (GenLR t true ht.closed U Γ₀).TyDefEq
      (.forallE (.sort u) (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.sort v) (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom isQuot u (.bvar 4) (.bvar 3)) (.bvar 3)))))))
      (.forallE (.sort u) (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.sort v) (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom isQuot u (.bvar 4) (.bvar 3)) (.bvar 3))))))) a := by
  have _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  have hB : Der t U (.cdecl (.sort u) :: Γ₀)
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.sort v) (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom isQuot u (.bvar 4) (.bvar 3)) (.bvar 3))))))
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.sort v) (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom isQuot u (.bvar 4) (.bvar 3)) (.bvar 3))))))
      (.sort (qt2Sort isQuot u v)) := by
    have hα0 : Der t U (.cdecl (.sort u) :: Γ₀) (.bvar 0) (.bvar 0) (.sort u) := by
      simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl (.sort u) :: Γ₀) .zeroC)
    simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using qt2_form ht isQuot hu hv hα0
  refine GenLR.tyDefEq_forallE (Derives.sortDF hu hu rfl) hB (Derives.sortDF hu hu rfl) hB .same .same ha hta
    (fun hd htd => GenLR.tyDefEq_sort rfl hd htd)
    (fun {k d p c α₁ α₂} hd hp hα hLR_α hc htc => by
      have hinst_all : ∀ (X : Expr),
          (Expr.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
            (.forallE (.sort v) (.forallE (.forallE (.bvar 2) (.bvar 1))
              (.forallE (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
                (.forallE (qt6Dom isQuot u (.bvar 4) (.bvar 3)) (.bvar 3)))))).inst X =
          Expr.forallE (.forallE X (.forallE X.lift (.sort .zero)))
            (.forallE (.sort v) (.forallE (.forallE (X.liftN 2) (.bvar 1))
              (.forallE (quotLiftInvTy v (X.liftN 3) (.bvar 2) (.bvar 1) (.bvar 0))
                (.forallE (qt6Dom isQuot u (X.liftN 4) (.bvar 3)) (.bvar 3))))) := fun X => by
        cases isQuot <;>
          simp [qt6Dom, quotLiftInvTy, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN,
            Expr.liftN_zero, Expr.liftN_liftN_merge]
      refine ⟨?_, ?_, ?_⟩
      · simpa [hinst_all] using
          tyDefEq_qt2 ht isQuot hu hv hα hp (LE_InterpWith.sort_le hd) hLR_α
            (fun h => LE_InterpWith.bvar_iff.1 h) hc htc
      · simpa [hinst_all] using
          tyDefEq_qt2 ht isQuot hu hv hα hp (LE_InterpWith.sort_le hd) hLR_α
            (fun h => LE_InterpWith.bvar_iff.1 h) hc htc
      · simpa [hinst_all] using
          tyDefEq_qt2 ht isQuot hu hv hα.left hp (LE_InterpWith.sort_le hd)
            ((GenLR t true ht.closed U Γ₀).left hLR_α)
            (fun h => LE_InterpWith.bvar_iff.1 h) hc htc)

private theorem tyDefEq_quotLiftType (ht : QuotStructTheory natOn t)
    {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation} {u v : VLevel} {a : WShape n}
    (hu : u.WF U) (hv : v.WF U)
    (ha : QuotLE natOn ρ a.T (canonicalQuotLiftType.instL [u, v]))
    (hta : a.HasType WShape.type) :
    (GenLR t true ht.closed U Γ₀).TyDefEq
      (canonicalQuotLiftType.instL [u, v]) (canonicalQuotLiftType.instL [u, v]) a := by
  have heq : canonicalQuotLiftType.instL [u, v] =
      .forallE (.sort u) (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.sort v) (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom true u (.bvar 4) (.bvar 3)) (.bvar 3)))))) := by
    simp [canonicalQuotLiftType, quotLiftInvTy, qt6Dom, Expr.instL, VLevel.inst, Expr.lift, Expr.liftN]
  rw [heq] at ha ⊢
  exact tyDefEq_qt1 ht true hu hv ha hta

private theorem tyDefEq_quotEqnType (ht : QuotStructTheory natOn t)
    {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation} {u v : VLevel} {a : WShape n}
    (hu : u.WF U) (hv : v.WF U)
    (ha : QuotLE natOn ρ a.T (quotEqn.type.instL [u, v]))
    (hta : a.HasType WShape.type) :
    (GenLR t true ht.closed U Γ₀).TyDefEq
      (quotEqn.type.instL [u, v]) (quotEqn.type.instL [u, v]) a := by
  have heq : quotEqn.type.instL [u, v] =
      .forallE (.sort u) (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.sort v) (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom false u (.bvar 4) (.bvar 3)) (.bvar 3)))))) := by
    simp [quotEqn, quotTel, Expr.forallTel, quotLiftInvTy, qt6Dom, Expr.instL, VLevel.inst, Expr.lift,
      Expr.liftN]
  rw [heq] at ha ⊢
  exact tyDefEq_qt1 ht false hu hv ha hta

/-! ### Closed adequacy of `Quot.lift` (`defEq_quotLift`) -/

/-- Base case: `Quot.lift.{uL,vL} αL rL βL fL hL qL ≡ Quot.lift.{uR,vR} αR rR βR fR hR qR : βT`. -/
private theorem defEq_quotLift_applied (ht : QuotStructTheory natOn t)
    {U nα nβ nf nq nout : Nat} {Γ₀ : List LocalDecl} {ρf : Valuation}
    {uT vT uL vL uR vR : VLevel}
    {αT αL αR rT rL rR βT βL βR fL fR hL hR qL qR : Expr}
    {pα aα : WShape nα} {pβ aβ : WShape nβ} {pf af : WShape nf} {pq aq : WShape nq}
    {m_out a_out : WShape nout}
    (huT : uT.WF U) (hvT : vT.WF U)
    (huL : uL.WF U) (hvL : vL.WF U) (huR : uR.WF U) (hvR : vR.WF U)
    (huLT : uL ≈ uT) (hvLT : vL ≈ vT) (huRT : uR ≈ uT) (hvRT : vR ≈ vT)
    (hαL : Der t U Γ₀ αT αL (.sort uT)) (hαR : Der t U Γ₀ αT αR (.sort uT))
    (hrL : Der t U Γ₀ rT rL (.forallE αT (.forallE αT.lift (.sort .zero))))
    (hrR : Der t U Γ₀ rT rR (.forallE αT (.forallE αT.lift (.sort .zero))))
    (hβL : Der t U Γ₀ βT βL (.sort vT)) (hβR : Der t U Γ₀ βT βR (.sort vT))
    (hfL : Der t U Γ₀ fL fL (.forallE αT βT.lift)) (hfR : Der t U Γ₀ fR fR (.forallE αT βT.lift))
    (hhL : Der t U Γ₀ hL hL (quotLiftInvTy vT αT rT βT fL))
    (hhR : Der t U Γ₀ hR hR (quotLiftInvTy vT αT rT βT fR))
    (hpα : pα.HasType aα) (haα : aα.T ≤ TShape.sort (vlevelNonZero uT))
    (hLR_αT : (GenLR t true ht.closed U Γ₀).DefEq αT αT (.sort uT) pα aα)
    (hpβ : pβ.HasType aβ) (haβ : aβ.T ≤ TShape.sort (vlevelNonZero vT))
    (hLR_βT : (GenLR t true ht.closed U Γ₀).DefEq βT βT (.sort vT) pβ aβ)
    (hpf : pf.HasType af)
    (haf : QuotLE natOn ρf af.T (.forallE (.bvar 2) (.bvar 1)))
    (hρf_α : ∀ {d : TShape}, QuotLE natOn ρf d (.bvar 2) → d ≤ pα.T)
    (hρf_β : ∀ {d : TShape}, QuotLE natOn ρf d (.bvar 0) → d ≤ pβ.T)
    (hLR_f : (GenLR t true ht.closed U Γ₀).DefEq fL fR (.forallE αT βT.lift) pf af)
    (hpq : pq.HasType aq) (haq_le : aq.T ≤ encQuotT pα.T)
    (hLR_q : (GenLR t true ht.closed U Γ₀).DefEq qL qR (.app (.app (.const quotName [uT]) αT) rT) pq aq)
    (hm_out : m_out.HasType a_out)
    (hm_le : m_out.T ≤ quotLiftBound pf.T pq.T) (ha_le : a_out.T ≤ pβ.T) :
    (GenLR t true ht.closed U Γ₀).DefEq
      (.app (.app (.app (.app (.app (.app (.const quotLiftName [uL, vL]) αL) rL) βL) fL) hL) qL)
      (.app (.app (.app (.app (.app (.app (.const quotLiftName [uR, vR]) αR) rR) βR) fR) hR) qR)
      βT m_out a_out := by
  have _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  by_cases hmb : m_out = WShape.bot
  · subst hmb; exact (GenLR t true ht.closed U Γ₀).bot hm_out.isType
  · have hnbot : ¬ quotLiftBound pf.T pq.T ≤ TShape.bot := fun hb =>
      hmb (TShape.le_bot.1 (TShape.le_trans hm_le hb))
    have hpq_nbot : pq ≠ WShape.bot := fun hb => hnbot (by
      subst hb; exact quotLiftBound_of_le_bot (TShape.le_bot.2 rfl))
    rcases le_encQuotT_inv haq_le with rfl | ⟨kq, rfl, bq, fq, rfl, _, _, hqf_le⟩
    · exact absurd (WShape.HasType.bot_r hpq) hpq_nbot
    · rcases WShape.HasType.forallE_inv hpq with rfl | ⟨gq, hnz_q, rfl, htm_q⟩
      · exact absurd rfl hpq_nbot
      · obtain ⟨_, _, _, hgb, u0, α0, r0, _, rA, _, _, _, _,
            u₁', u₂', α₁', α₂', r₁', r₂', x₁, x₂, hu₁', hu₂', rM, rN, dM, dN,
            hu1, hu2, hα1, hα2, hr1, hr2, dx, hx⟩ :=
          GenLRS.defEq_quot_inv (IH := GenLR t true ht.closed U Γ₀) (hnz := hnz_q) hLR_q
        have hEqA := QuotWHNF.quot.whRedS rA
        injection hEqA with hq1 hr0eq; subst hr0eq
        injection hq1 with hc1 hα0eq; subst hα0eq
        injection hc1 with _ hls0; injection hls0 with hu0eq _; subst hu0eq
        have hm_app_le : m_out.T ≤ TShape.app pf.T (quotField gq).T := by
          have h1 : quotLiftBound pf.T (WShape.lam gq hnz_q).T = TShape.app pf.T (quotPayload gq).T := rfl
          rw [h1, quotPayload_eq_quotField gq hgb] at hm_le
          exact hm_le
        have hLR_fx : (GenLR t true ht.closed U Γ₀).DefEq (.app fL x₁) (.app fR x₂) βT m_out a_out :=
          defEq_arrow_app hpf haf hρf_α (fun hc => hρf_β (LE_InterpWith.weak_iff.1 hc)) hLR_f
            (fun hd htd => tyDefEq_of_sort_rebound ht.closed hpα haα hd htd hLR_αT)
            (fun hc htc => tyDefEq_of_sort_rebound ht.closed hpβ haβ hc htc hLR_βT)
            dx (quotField_hasType_lam htm_q) hqf_le hx hm_out hm_app_le ha_le
        -- Helper: derive `Quot.lift.{w,z} αS rS βS fS hS qS ≡ fS xS : βT` from `qS → Quot.mk u' α' r' xS`
        have hside : ∀ {w z u' : VLevel} {αS rS βS fS hS qS α' r' xS : Expr},
            w.WF U → z.WF U → u'.WF U → w ≈ uT → z ≈ vT → u' ≈ uT →
            Der t U Γ₀ αT αS (.sort uT) →
            Der t U Γ₀ rT rS (.forallE αT (.forallE αT.lift (.sort .zero))) →
            Der t U Γ₀ βT βS (.sort vT) →
            Der t U Γ₀ fS fS (.forallE αT βT.lift) →
            Der t U Γ₀ hS hS (quotLiftInvTy vT αT rT βT fS) →
            Der t U Γ₀ qS (.app (.app (.app (.const quotMkName [u']) α') r') xS)
              (.app (.app (.const quotName [uT]) αT) rT) →
            Der t U Γ₀ α' αT (.sort uT) →
            Der t U Γ₀ r' rT (.forallE αT (.forallE αT.lift (.sort .zero))) →
            Der t U Γ₀ xS xS αT →
            Der t U Γ₀
              (.app (.app (.app (.app (.app (.app (.const quotLiftName [w, z]) αS) rS) βS) fS) hS) qS)
              (.app fS xS) βT := by
          intro w z u' αS rS βS fS hS qS α' r' xS hw hz hu' hwT hzT hu'T
            hαS hrS hβS hfS hhS dqS hα' hr' hxS
          have hαS_w : Der t U Γ₀ αS αS (.sort w) := Derives.defeqDF (Derives.sortDF huT hw hwT.symm) hαS.right
          have hrS_αS : Der t U Γ₀ rS rS (.forallE αS (.forallE αS.lift (.sort .zero))) :=
            Derives.defeqDF (Der.relType ht.closed hαS) hrS.right
          have hβS_z : Der t U Γ₀ βS βS (.sort z) := Derives.defeqDF (Derives.sortDF hvT hz hzT.symm) hβS.right
          have hfS_S : Der t U Γ₀ fS fS (.forallE αS βS.lift) :=
            Derives.defeqDF (Derives.forallEDF hαS (by simpa [Expr.lift, Expr.liftN] using hβS.weak ht.closed _)) hfS
          have hhS_S : Der t U Γ₀ hS hS (quotLiftInvTy z αS rS βS fS) := by
            have h1 := Derives.defeqDF (quotLiftInvTy_congr ht hvT hαS hrS hβS hfS) hhS
            have hinv_z : Der t U Γ₀ (quotLiftInvTy vT αS rS βS fS) (quotLiftInvTy z αS rS βS fS)
                (.sort (.imax uT (.imax uT (.imax .zero .zero)))) := by
              -- `eqName` level congruence `vT ≈ z`
              let G1 := .cdecl αS :: Γ₀
              let G2 := .cdecl αS.lift :: G1
              have hαS1 : Der t U G1 αS.lift αS.lift (.sort uT) := by simpa [G1, Expr.lift, Expr.liftN] using hαS.right.weak ht.closed _
              have hrS2 : Der t U G2 (rS.liftN 2) (rS.liftN 2) (.forallE (αS.liftN 2) (.forallE (αS.liftN 2).lift (.sort .zero))) := by
                simpa [G2, G1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using (hrS_αS.weak ht.closed _).weak ht.closed _
              have ha2 : Der t U G2 (.bvar 1) (.bvar 1) (αS.liftN 2) := by
                simpa [G2, G1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
                  (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := G2) (.succ .zeroC))
              have hb2 : Der t U G2 (.bvar 0) (.bvar 0) (αS.liftN 2) := by
                simpa [G2, G1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
                  (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := G2) .zeroC)
              have hrab2 : Der t U G2 (.app (.app (rS.liftN 2) (.bvar 1)) (.bvar 0))
                  (.app (.app (rS.liftN 2) (.bvar 1)) (.bvar 0)) (.sort .zero) := by
                have s1 := Derives.appDF hrS2 ha2
                exact Derives.appDF (by simpa [Expr.inst, Expr.inst_lift_self] using s1) hb2
              let G3 := .cdecl (.app (.app (rS.liftN 2) (.bvar 1)) (.bvar 0)) :: G2
              have hβS3 : Der t U G3 (βS.liftN 3) (βS.liftN 3) (.sort vT) := by
                simpa [G3, G2, G1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
                  ((hβS.right.weak ht.closed _).weak ht.closed _).weak ht.closed _
              have hfS3 : Der t U G3 (fS.liftN 3) (fS.liftN 3) (.forallE (αS.liftN 3) (βS.liftN 3).lift) := by
                simpa [G3, G2, G1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
                  ((hfS_S.weak ht.closed _).weak ht.closed _).weak ht.closed _
              have ha3 : Der t U G3 (.bvar 2) (.bvar 2) (αS.liftN 3) := by
                simpa [G3, G2, G1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
                  (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := G3) (.succ (.succ .zeroC)))
              have hb3 : Der t U G3 (.bvar 1) (.bvar 1) (αS.liftN 3) := by
                simpa [G3, G2, G1, Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using
                  (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := G3) (.succ .zeroC))
              have hfa3 : Der t U G3 (.app (fS.liftN 3) (.bvar 2)) (.app (fS.liftN 3) (.bvar 2)) (βS.liftN 3) := by
                simpa [Expr.inst, Expr.inst_lift_self] using Derives.appDF hfS3 ha3
              have hfb3 : Der t U G3 (.app (fS.liftN 3) (.bvar 1)) (.app (fS.liftN 3) (.bvar 1)) (βS.liftN 3) := by
                simpa [Expr.inst, Expr.inst_lift_self] using Derives.appDF hfS3 hb3
              obtain ⟨_, _, _, _, _, _, _, hleq⟩ := ht.lookup_eq
              have heqC : Der t U G3 (.const eqName [vT]) (.const eqName [z]) (canonicalEqType.instL [vT]) :=
                Derives.constDF hleq (by constructor <;> (intro h; cases h))
                  (by simp [ConstInfo.type, ConstInfo.uvars, canonicalEqType, Expr.LevelWF, VLevel.WF])
                  (by intro x hx; cases hx with | head => exact hvT | tail _ h' => cases h')
                  (by intro x hx; cases hx with | head => exact hz | tail _ h' => cases h')
                  rfl (.cons hzT.symm .nil)
              have e1 := Derives.appDF heqC hβS3
              have e2 := Derives.appDF (by simpa [canonicalEqType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.liftN_zero] using e1) hfa3
              have e3 := Derives.appDF (by simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using e2) hfb3
              exact Derives.forallEDF hαS.right (Derives.forallEDF hαS1 (Derives.forallEDF hrab2 e3))
            exact Derives.defeqDF hinv_z h1
          have hqTS : Der t U Γ₀ (.app (.app (.const quotName [uT]) αT) rT)
              (.app (.app (.const quotName [w]) αS) rS) (.sort (Revision.quotSort .v438 uT)) :=
            QuotStructTheory.quot_app2_congr ht huT hw hwT.symm hαS hrS
          have hmk_eq : Der t U Γ₀
              (.app (.app (.app (.const quotMkName [u']) α') r') xS)
              (.app (.app (.app (.const quotMkName [w]) αS) rS) xS)
              (.app (.app (.const quotName [w]) αS) rS) := by
            have hα'S : Der t U Γ₀ α' αS (.sort u') :=
              Derives.defeqDF (Derives.sortDF huT hu' hu'T.symm) (hα'.trans hαS)
            have hr'S : Der t U Γ₀ r' rS (.forallE α' (.forallE α'.lift (.sort .zero))) :=
              Derives.defeqDF (Der.relType ht.closed hα').symm (hr'.trans hrS)
            have hxS' : Der t U Γ₀ xS xS α' := Derives.defeqDF hα'.symm hxS
            have hmk := QuotStructTheory.quotMk_app3_congr ht hu' hw (hu'T.trans hwT.symm) hα'S hr'S hxS'
            have hq'S : Der t U Γ₀ (.app (.app (.const quotName [u']) α') r')
                (.app (.app (.const quotName [w]) αS) rS) (.sort (Revision.quotSort .v438 u')) :=
              QuotStructTheory.quot_app2_congr ht hu' hw (hu'T.trans hwT.symm) hα'S hr'S
            exact Derives.defeqDF hq'S hmk
          have dqS_S : Der t U Γ₀ qS (.app (.app (.app (.const quotMkName [w]) αS) rS) xS)
              (.app (.app (.const quotName [w]) αS) rS) :=
            (Derives.defeqDF hqTS dqS).trans hmk_eq
          have hstep1 := QuotStructTheory.quotLift_app6_congr ht hw hz hw hz rfl rfl
            hαS_w hrS_αS hβS_z hfS_S hhS_S dqS_S
          have hstep2 := QuotStructTheory.quotBeta_derives ht hw hz hαS_w hrS_αS hβS_z hfS_S hhS_S
            (Derives.defeqDF hαS hxS)
          exact Derives.defeqDF hβS.symm (hstep1.trans hstep2)
        have dL := hside huL hvL hu₁' huLT hvLT hu1 hαL hrL hβL hfL hhL dM hα1 hr1 dx.left
        have dR := hside huR hvR hu₂' huRT hvRT hu2 hαR hrR hβR hfR hhR dN hα2 hr2 dx.right
        exact ((GenLR t true ht.closed U Γ₀).whr
          ((QuotWHRedS.quotLiftMajor rfl rM).tail (.quotLiftBeta rfl)) dL
          ((QuotWHRedS.quotLiftMajor rfl rN).tail (.quotLiftBeta rfl)) dR).2 hLR_fx

/-- Closed adequacy for `Quot.lift.{u₁,v₁} ≡ Quot.lift.{u₂,v₂}` at `canonicalQuotLiftType.instL [uT,vT]`. -/
private theorem defEq_quotLift (ht : QuotStructTheory natOn t)
    {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    {uT vT u₁ v₁ u₂ v₂ : VLevel} {m a : WShape n}
    (huT : uT.WF U) (hvT : vT.WF U)
    (hu₁ : u₁.WF U) (hv₁ : v₁.WF U) (hu₂ : u₂.WF U) (hv₂ : v₂.WF U)
    (hu1T : u₁ ≈ uT) (hv1T : v₁ ≈ vT) (hu2T : u₂ ≈ uT) (hv2T : v₂ ≈ vT)
    (hM : QuotLE natOn ρ m.T (.const quotLiftName [u₁, v₁]))
    (hA : QuotLE natOn ρ a.T (canonicalQuotLiftType.instL [uT, vT]))
    (hmem : m.HasType a) :
    (GenLR t true ht.closed U Γ₀).DefEq (.const quotLiftName [u₁, v₁]) (.const quotLiftName [u₂, v₂])
      (canonicalQuotLiftType.instL [uT, vT]) m a := by
  have _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  have heqA : canonicalQuotLiftType.instL [uT, vT] =
      .forallE (.sort uT) (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.sort vT) (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE (quotLiftInvTy vT (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom true uT (.bvar 4) (.bvar 3)) (.bvar 3)))))) := by
    simp [canonicalQuotLiftType, quotLiftInvTy, qt6Dom, Expr.instL, VLevel.inst, Expr.lift, Expr.liftN]
  rw [heqA] at hA ⊢
  -- Helper: weaken `QuotLE` step across one `.app _ (.bvar 0)`
  have appStep : ∀ {ρ' : Valuation} {k : Nat} {g : WShapeFun k} {hnz : ShapeFun.NonZero g.1}
      {p : WShape k} {F : Expr},
      QuotLE natOn ρ' (WShape.lam g hnz).T F →
      QuotLE natOn (ρ'.push p.T) (g.app p).T (.app F.lift (.bvar 0)) := fun {ρ' k g hnz p F} h =>
    LE_InterpWith.app (h.weak (x := p.T)) (.bvar (TShape.le_refl p.T)) (TShape.app_lam_eqv g hnz p).2
  -- Step 5 (binder 6: `q : Quot uT αT rT`)
  have step5 : ∀ {k1 k3 k4 k5 : Nat} {d1 p1 : WShape k1} {d3 p3 : WShape k3}
      {d4 p4 : WShape k4} {m5 a5 : WShape k5} {p2 p5 : TShape}
      {wL zL wR zR : VLevel} {αT αL αR rT rL rR βT βL βR fT fL fR hL hR : Expr},
      wL.WF U → zL.WF U → wR.WF U → zR.WF U → wL ≈ uT → zL ≈ vT → wR ≈ uT → zR ≈ vT →
      QuotLE natOn ρ d1.T (.sort uT) → p1.HasType d1 →
      Der t U Γ₀ αT αL (.sort uT) → Der t U Γ₀ αT αR (.sort uT) →
      (GenLR t true ht.closed U Γ₀).DefEq αT αT (.sort uT) p1 d1 →
      Der t U Γ₀ rT rL (.forallE αT (.forallE αT.lift (.sort .zero))) →
      Der t U Γ₀ rT rR (.forallE αT (.forallE αT.lift (.sort .zero))) →
      QuotLE natOn ((ρ.push p1.T).push p2) d3.T (.sort vT) → p3.HasType d3 →
      Der t U Γ₀ βT βL (.sort vT) → Der t U Γ₀ βT βR (.sort vT) →
      (GenLR t true ht.closed U Γ₀).DefEq βT βT (.sort vT) p3 d3 →
      QuotLE natOn (((ρ.push p1.T).push p2).push p3.T) d4.T (.forallE (.bvar 2) (.bvar 1)) → p4.HasType d4 →
      Der t U Γ₀ fT fL (.forallE αT βT.lift) → Der t U Γ₀ fT fR (.forallE αT βT.lift) →
      (GenLR t true ht.closed U Γ₀).DefEq fT fL (.forallE αT βT.lift) p4 d4 →
      (GenLR t true ht.closed U Γ₀).DefEq fT fR (.forallE αT βT.lift) p4 d4 →
      Der t U Γ₀ hL hL (quotLiftInvTy vT αT rT βT fL) →
      Der t U Γ₀ hR hR (quotLiftInvTy vT αT rT βT fR) →
      QuotLE natOn (((((ρ.push p1.T).push p2).push p3.T).push p4.T).push p5) m5.T
        (.app (.app (.app (.app (.app (.const quotLiftName [u₁, v₁]) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)) →
      QuotLE natOn (((((ρ.push p1.T).push p2).push p3.T).push p4.T).push p5) a5.T
        (.forallE (qt6Dom true uT (.bvar 4) (.bvar 3)) (.bvar 3)) →
      m5.HasType a5 →
      (GenLR t true ht.closed U Γ₀).DefEq
        (.app (.app (.app (.app (.app (.const quotLiftName [wL, zL]) αL) rL) βL) fL) hL)
        (.app (.app (.app (.app (.app (.const quotLiftName [wR, zR]) αR) rR) βR) fR) hR)
        (.forallE (qt6Dom true uT αT rT) βT.lift) m5 a5 := by
    intro k1 k3 k4 k5 d1 p1 d3 p3 d4 p4 m5 a5 p2 p5 wL zL wR zR αT αL αR rT rL rR βT βL βR fT fL fR hL hR
      hwL hzL hwR hzR hwLT hzLT hwRT hzRT hd1 hp1 hαL hαR hLR_αT hrL hrR hd3 hp3 hβL hβR hLR_βT
      hd4 hp4 hfL hfR hLR_fL hLR_fR hhL hhR hm5 ha5 hmem5
    have hαT := hαL.left; have hrT := hrL.left; have hβT := hβL.left
    have hβTw : Der t U (.cdecl (qt6Dom true uT αT rT) :: Γ₀) βT.lift βT.lift (.sort vT) := by
      simpa [Expr.lift, Expr.liftN] using hβT.weak ht.closed _
    have hLR_fLR : (GenLR t true ht.closed U Γ₀).DefEq fL fR (.forallE αT βT.lift) p4 d4 :=
      (GenLR t true ht.closed U Γ₀).trans ((GenLR t true ht.closed U Γ₀).symm hLR_fL) hLR_fR
    have hLR_fLL := (GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_fL)
    have hLR_fRR := (GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_fR)
    have finish6 : ∀ {k6 : Nat} {d6 p6 m6 a6 : WShape k6}
        {w1 z1 w2 z2 : VLevel} {α1 α2 r1 r2 β1 β2 f1 f2 h1 h2 q1 q2 : Expr},
        w1.WF U → z1.WF U → w2.WF U → z2.WF U → w1 ≈ uT → z1 ≈ vT → w2 ≈ uT → z2 ≈ vT →
        Der t U Γ₀ αT α1 (.sort uT) → Der t U Γ₀ αT α2 (.sort uT) →
        Der t U Γ₀ rT r1 (.forallE αT (.forallE αT.lift (.sort .zero))) →
        Der t U Γ₀ rT r2 (.forallE αT (.forallE αT.lift (.sort .zero))) →
        Der t U Γ₀ βT β1 (.sort vT) → Der t U Γ₀ βT β2 (.sort vT) →
        Der t U Γ₀ f1 f1 (.forallE αT βT.lift) → Der t U Γ₀ f2 f2 (.forallE αT βT.lift) →
        (GenLR t true ht.closed U Γ₀).DefEq f1 f2 (.forallE αT βT.lift) p4 d4 →
        Der t U Γ₀ h1 h1 (quotLiftInvTy vT αT rT βT f1) →
        Der t U Γ₀ h2 h2 (quotLiftInvTy vT αT rT βT f2) →
        QuotLE natOn (((((ρ.push p1.T).push p2).push p3.T).push p4.T).push p5) d6.T (qt6Dom true uT (.bvar 4) (.bvar 3)) →
        p6.HasType d6 →
        (GenLR t true ht.closed U Γ₀).DefEq q1 q2 (.app (.app (.const quotName [uT]) αT) rT) p6 d6 →
        QuotLE natOn ((((((ρ.push p1.T).push p2).push p3.T).push p4.T).push p5).push p6.T) m6.T
          (.app (.app (.app (.app (.app (.app (.const quotLiftName [u₁, v₁]) (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)) →
        QuotLE natOn ((((((ρ.push p1.T).push p2).push p3.T).push p4.T).push p5).push p6.T) a6.T (.bvar 3) →
        m6.HasType a6 →
        (GenLR t true ht.closed U Γ₀).DefEq
          (.app (.app (.app (.app (.app (.app (.const quotLiftName [w1, z1]) α1) r1) β1) f1) h1) q1)
          (.app (.app (.app (.app (.app (.app (.const quotLiftName [w2, z2]) α2) r2) β2) f2) h2) q2)
          βT m6 a6 := by
      intro k6 d6 p6 m6 a6 w1 z1 w2 z2 α1 α2 r1 r2 β1 β2 f1 f2 h1 h2 q1 q2
        hw1 hz1 hw2 hz2 hw1T hz1T hw2T hz2T hα1 hα2 hr1 hr2 hβ1 hβ2 hf1 hf2 hLR_f12 hh1 hh2
        hd6 hp6 hLR_q hm6 ha6 hmem6
      rcases QuotLE.quotLift_app6_inv hm6 with hbot | ⟨mf, mq, hmf_bv, hmq_bv, hm6_le⟩
      · have hmb : m6 = WShape.bot := TShape.le_bot.1 hbot
        subst hmb; exact (GenLR t true ht.closed U Γ₀).bot hmem6.isType
      · have hd6_ub : d6.T ≤ encQuotT p1.T := by
          rcases QuotLE.quot_app2_inv hd6 with hb | ⟨mα, hmα_bv, hle⟩
          · exact TShape.le_trans hb (TShape.bot_le _)
          · exact TShape.le_trans hle (encQuotT_mono (LE_InterpWith.bvar_iff.1 hmα_bv))
        exact defEq_quotLift_applied ht huT hvT hw1 hz1 hw2 hz2 hw1T hz1T hw2T hz2T
          hα1 hα2 hr1 hr2 hβ1 hβ2 hf1 hf2 hh1 hh2
          hp1 (LE_InterpWith.sort_le hd1) hLR_αT hp3 (LE_InterpWith.sort_le hd3) hLR_βT
          hp4 hd4 (fun h => LE_InterpWith.bvar_iff.1 h) (fun h => LE_InterpWith.bvar_iff.1 h) hLR_f12
          hp6 hd6_ub hLR_q hmem6
          (TShape.le_trans hm6_le (quotLiftBound_mono (LE_InterpWith.bvar_iff.1 hmf_bv) (LE_InterpWith.bvar_iff.1 hmq_bv)))
          (LE_InterpWith.bvar_iff.1 ha6)
    refine defEq_lam_step (QuotStructTheory.quot_app2_congr ht huT huT rfl hαT hrT) hβTw ha5 hmem5
      (fun {k6 d6} hd6 htd6 => by
        rcases QuotLE.quot_app2_inv hd6 with hbot | ⟨mα, hmα_bv, hle⟩
        · have hdb : d6 = WShape.bot := TShape.le_bot.1 hbot
          subst hdb; cases k6 <;> trivial
        · exact tyDefEq_quot_direct ht huT huT rfl hαT hαT hrT hp1 (LE_InterpWith.sort_le hd1) hLR_αT
            (TShape.le_trans hle (encQuotT_mono (LE_InterpWith.bvar_iff.1 hmα_bv))) htd6)
      (fun _ _ _ _ hc6 htc6 => by
        simpa [Expr.inst_lift_self] using
          tyDefEq_of_sort_rebound ht.closed hp3 (LE_InterpWith.sort_le hd3)
            (LE_InterpWith.bvar_iff.1 hc6) htc6 hLR_βT)
      (fun {k6 d6 p6 g6 hnz6 f6 q₁ q₂} heq6 hd6 hp6 _ hLR_q hf6 hgp6 => by
        have hm6 := appStep (p := p6) (heq6 ▸ hm5)
        simp only [Expr.lift, Expr.liftN] at hm6
        simpa [Expr.inst_lift_self] using
          ⟨finish6 hwL hzL hwL hzL hwLT hzLT hwLT hzLT hαL hαL hrL hrL hβL hβL hfL.right hfL.right hLR_fLL hhL hhL hd6 hp6 hLR_q hm6 hf6 hgp6,
           finish6 hwR hzR hwR hzR hwRT hzRT hwRT hzRT hαR hαR hrR hrR hβR hβR hfR.right hfR.right hLR_fRR hhR hhR hd6 hp6 hLR_q hm6 hf6 hgp6⟩)
      (fun {k6 d6 p6 g6 hnz6 f6 q₁} heq6 hd6 hp6 _ hLR_q hf6 hgp6 => by
        have hm6 := appStep (p := p6) (heq6 ▸ hm5)
        simp only [Expr.lift, Expr.liftN] at hm6
        simpa [Expr.inst_lift_self] using
          finish6 hwL hzL hwR hzR hwLT hzLT hwRT hzRT hαL hαR hrL hrR hβL hβR hfL.right hfR.right hLR_fLR hhL hhR hd6 hp6 hLR_q hm6 hf6 hgp6)
  -- Step 4 (binder 5: `h : quotLiftInvTy vT αT rT βT fT`)
  have step4 : ∀ {k1 k2 k3 k4 : Nat} {d1 p1 : WShape k1} {d2 p2 : WShape k2} {d3 p3 : WShape k3}
      {d4 p4 m4 a4 : WShape k4}
      {wL zL wR zR : VLevel} {αT αL αR rT rL rR βT βL βR fT fL fR : Expr},
      wL.WF U → zL.WF U → wR.WF U → zR.WF U → wL ≈ uT → zL ≈ vT → wR ≈ uT → zR ≈ vT →
      QuotLE natOn ρ d1.T (.sort uT) → p1.HasType d1 →
      Der t U Γ₀ αT αL (.sort uT) → Der t U Γ₀ αT αR (.sort uT) →
      (GenLR t true ht.closed U Γ₀).DefEq αT αT (.sort uT) p1 d1 →
      QuotLE natOn (ρ.push p1.T) d2.T (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) → p2.HasType d2 →
      Der t U Γ₀ rT rL (.forallE αT (.forallE αT.lift (.sort .zero))) →
      Der t U Γ₀ rT rR (.forallE αT (.forallE αT.lift (.sort .zero))) →
      (GenLR t true ht.closed U Γ₀).DefEq rT rT (.forallE αT (.forallE αT.lift (.sort .zero))) p2 d2 →
      QuotLE natOn ((ρ.push p1.T).push p2.T) d3.T (.sort vT) → p3.HasType d3 →
      Der t U Γ₀ βT βL (.sort vT) → Der t U Γ₀ βT βR (.sort vT) →
      (GenLR t true ht.closed U Γ₀).DefEq βT βT (.sort vT) p3 d3 →
      QuotLE natOn (((ρ.push p1.T).push p2.T).push p3.T) d4.T (.forallE (.bvar 2) (.bvar 1)) → p4.HasType d4 →
      Der t U Γ₀ fT fL (.forallE αT βT.lift) → Der t U Γ₀ fT fR (.forallE αT βT.lift) →
      (GenLR t true ht.closed U Γ₀).DefEq fT fL (.forallE αT βT.lift) p4 d4 →
      (GenLR t true ht.closed U Γ₀).DefEq fT fR (.forallE αT βT.lift) p4 d4 →
      QuotLE natOn ((((ρ.push p1.T).push p2.T).push p3.T).push p4.T) m4.T
        (.app (.app (.app (.app (.const quotLiftName [u₁, v₁]) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)) →
      QuotLE natOn ((((ρ.push p1.T).push p2.T).push p3.T).push p4.T) a4.T
        (.forallE (quotLiftInvTy vT (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
          (.forallE (qt6Dom true uT (.bvar 4) (.bvar 3)) (.bvar 3))) →
      m4.HasType a4 →
      (GenLR t true ht.closed U Γ₀).DefEq
        (.app (.app (.app (.app (.const quotLiftName [wL, zL]) αL) rL) βL) fL)
        (.app (.app (.app (.app (.const quotLiftName [wR, zR]) αR) rR) βR) fR)
        (.forallE (quotLiftInvTy vT αT rT βT fT)
          (.forallE (qt6Dom true uT αT.lift rT.lift) (βT.liftN 2))) m4 a4 := by
    intro k1 k2 k3 k4 d1 p1 d2 p2 d3 p3 d4 p4 m4 a4 wL zL wR zR αT αL αR rT rL rR βT βL βR fT fL fR
      hwL hzL hwR hzR hwLT hzLT hwRT hzRT hd1 hp1 hαL hαR hLR_αT hd2 hp2 hrL hrR hLR_rT
      hd3 hp3 hβL hβR hLR_βT hd4 hp4 hfL hfR hLR_fL hLR_fR hm4 ha4 hmem4
    have hαT := hαL.left; have hrT := hrL.left; have hβT := hβL.left; have hfT := hfL.left
    have hB4 : Der t U (.cdecl (quotLiftInvTy vT αT rT βT fT) :: Γ₀)
        (.forallE (qt6Dom true uT αT.lift rT.lift) (βT.liftN 2))
        (.forallE (qt6Dom true uT αT.lift rT.lift) (βT.liftN 2))
        (.sort (qt6Sort true uT vT)) := by
      let d : LocalDecl := .cdecl (quotLiftInvTy vT αT rT βT fT)
      have hαw : Der t U (d :: Γ₀) αT.lift αT.lift (.sort uT) := by simpa [Expr.lift, Expr.liftN] using hαT.weak ht.closed d
      have hrw : Der t U (d :: Γ₀) rT.lift rT.lift (.forallE αT.lift (.forallE αT.lift.lift (.sort .zero))) := by
        simpa [Expr.lift, Expr.liftN, lift_liftN11] using hrT.weak ht.closed d
      have hβw : Der t U (d :: Γ₀) βT.lift βT.lift (.sort vT) := by simpa [Expr.lift, Expr.liftN] using hβT.weak ht.closed d
      simpa [Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using qt6_form ht true huT hαw hrw hβw
    have hd2_w : QuotLE natOn ((((ρ.push p1.T).push p2.T).push p3.T).push p4.T) d2.T
        (.forallE (.bvar 3) (.forallE (.bvar 4) (.sort .zero))) := by
      simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using ((hd2.weak (x := p2.T)).weak (x := p3.T)).weak (x := p4.T)
    refine defEq_lam_step (quotLiftInvTy_congr ht hvT hαT hrT hβT hfT) hB4 ha4 hmem4
      (fun hd5 htd5 => tyDefEq_quotInvTy ht hvT hαT hrT hβT hfT hp1 (LE_InterpWith.sort_le hd1) hLR_αT
        hp2 hd2_w hLR_rT (fun h => LE_InterpWith.bvar_iff.1 h) (fun h => LE_InterpWith.bvar_iff.1 h) hd5 htd5)
      (fun _ _ _ _ hc5 htc5 => by
        have hinst_dom : ∀ (x : Expr), (qt6Dom true uT αT.lift rT.lift).inst x = qt6Dom true uT αT rT := fun x => by
          simp [qt6Dom, Expr.inst, Expr.inst_lift_self]
        have hinst_b : ∀ (x : Expr), (βT.liftN 2).inst x 1 = βT.lift := fun x => by
          simpa [Expr.lift] using inst_liftN_succ_self βT x 1
        simpa [Expr.inst, hinst_dom, hinst_b] using
          tyDefEq_qt6 ht true huT hαT hrT hβT hp1 (LE_InterpWith.sort_le hd1) hLR_αT
            hp3 (LE_InterpWith.sort_le hd3) hLR_βT
            (fun h => LE_InterpWith.bvar_iff.1 h) (fun h => LE_InterpWith.bvar_iff.1 h) hc5 htc5)
      (fun {k5 d5 p5 g5 hnz5 f5 h₁ h₂} heq5 _ _ hh _ hf5 hgp5 => by
        have hm5 := appStep (p := p5) (heq5 ▸ hm4)
        simp only [Expr.lift, Expr.liftN] at hm5
        have hinst_qt6 : (Expr.forallE (qt6Dom true uT αT.lift rT.lift) (βT.liftN 2)).inst h₁ =
            Expr.forallE (qt6Dom true uT αT rT) βT.lift := by
          simp [qt6Dom, Expr.inst, Expr.lift, Expr.liftN_zero, inst_liftN_succ_self]
        have hh1L : Der t U Γ₀ h₁ h₁ (quotLiftInvTy vT αT rT βT fL) :=
          Derives.defeqDF (quotLiftInvTy_congr ht hvT hαT hrT hβT hfL) hh.left
        have hh2L : Der t U Γ₀ h₂ h₂ (quotLiftInvTy vT αT rT βT fL) :=
          Derives.defeqDF (quotLiftInvTy_congr ht hvT hαT hrT hβT hfL) hh.right
        have hh1R : Der t U Γ₀ h₁ h₁ (quotLiftInvTy vT αT rT βT fR) :=
          Derives.defeqDF (quotLiftInvTy_congr ht hvT hαT hrT hβT hfR) hh.left
        have hh2R : Der t U Γ₀ h₂ h₂ (quotLiftInvTy vT αT rT βT fR) :=
          Derives.defeqDF (quotLiftInvTy_congr ht hvT hαT hrT hβT hfR) hh.right
        rw [hinst_qt6]
        exact ⟨step5 hwL hzL hwL hzL hwLT hzLT hwLT hzLT hd1 hp1 hαL hαL hLR_αT hrL hrL hd3 hp3 hβL hβL hLR_βT
            hd4 hp4 hfL hfL hLR_fL hLR_fL hh1L hh2L hm5 hf5 hgp5,
          step5 hwR hzR hwR hzR hwRT hzRT hwRT hzRT hd1 hp1 hαR hαR hLR_αT hrR hrR hd3 hp3 hβR hβR hLR_βT
            hd4 hp4 hfR hfR hLR_fR hLR_fR hh1R hh2R hm5 hf5 hgp5⟩)
      (fun {k5 d5 p5 g5 hnz5 f5 h₁} heq5 _ _ hh _ hf5 hgp5 => by
        have hm5 := appStep (p := p5) (heq5 ▸ hm4)
        simp only [Expr.lift, Expr.liftN] at hm5
        have hinst_qt6 : (Expr.forallE (qt6Dom true uT αT.lift rT.lift) (βT.liftN 2)).inst h₁ =
            Expr.forallE (qt6Dom true uT αT rT) βT.lift := by
          simp [qt6Dom, Expr.inst, Expr.lift, Expr.liftN_zero, inst_liftN_succ_self]
        have hh1L : Der t U Γ₀ h₁ h₁ (quotLiftInvTy vT αT rT βT fL) :=
          Derives.defeqDF (quotLiftInvTy_congr ht hvT hαT hrT hβT hfL) hh
        have hh1R : Der t U Γ₀ h₁ h₁ (quotLiftInvTy vT αT rT βT fR) :=
          Derives.defeqDF (quotLiftInvTy_congr ht hvT hαT hrT hβT hfR) hh
        rw [hinst_qt6]
        exact step5 hwL hzL hwR hzR hwLT hzLT hwRT hzRT hd1 hp1 hαL hαR hLR_αT hrL hrR hd3 hp3 hβL hβR hLR_βT
          hd4 hp4 hfL hfR hLR_fL hLR_fR hh1L hh1R hm5 hf5 hgp5)
  -- Step 3 (binder 4: `f : αT → βT`)
  have step3 : ∀ {k1 k2 k3 : Nat} {d1 p1 : WShape k1} {d2 p2 : WShape k2} {d3 p3 m3 a3 : WShape k3}
      {wL zL wR zR : VLevel} {αT αL αR rT rL rR βT βL βR : Expr},
      wL.WF U → zL.WF U → wR.WF U → zR.WF U → wL ≈ uT → zL ≈ vT → wR ≈ uT → zR ≈ vT →
      QuotLE natOn ρ d1.T (.sort uT) → p1.HasType d1 →
      Der t U Γ₀ αT αL (.sort uT) → Der t U Γ₀ αT αR (.sort uT) →
      (GenLR t true ht.closed U Γ₀).DefEq αT αT (.sort uT) p1 d1 →
      QuotLE natOn (ρ.push p1.T) d2.T (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) → p2.HasType d2 →
      Der t U Γ₀ rT rL (.forallE αT (.forallE αT.lift (.sort .zero))) →
      Der t U Γ₀ rT rR (.forallE αT (.forallE αT.lift (.sort .zero))) →
      (GenLR t true ht.closed U Γ₀).DefEq rT rT (.forallE αT (.forallE αT.lift (.sort .zero))) p2 d2 →
      QuotLE natOn ((ρ.push p1.T).push p2.T) d3.T (.sort vT) → p3.HasType d3 →
      Der t U Γ₀ βT βL (.sort vT) → Der t U Γ₀ βT βR (.sort vT) →
      (GenLR t true ht.closed U Γ₀).DefEq βT βT (.sort vT) p3 d3 →
      QuotLE natOn (((ρ.push p1.T).push p2.T).push p3.T) m3.T
        (.app (.app (.app (.const quotLiftName [u₁, v₁]) (.bvar 2)) (.bvar 1)) (.bvar 0)) →
      QuotLE natOn (((ρ.push p1.T).push p2.T).push p3.T) a3.T
        (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE (quotLiftInvTy vT (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom true uT (.bvar 4) (.bvar 3)) (.bvar 3)))) →
      m3.HasType a3 →
      (GenLR t true ht.closed U Γ₀).DefEq
        (.app (.app (.app (.const quotLiftName [wL, zL]) αL) rL) βL)
        (.app (.app (.app (.const quotLiftName [wR, zR]) αR) rR) βR)
        (.forallE (.forallE αT βT.lift)
          (.forallE (quotLiftInvTy vT αT.lift rT.lift βT.lift (.bvar 0))
            (.forallE (qt6Dom true uT (αT.liftN 2) (rT.liftN 2)) (βT.liftN 3)))) m3 a3 := by
    intro k1 k2 k3 d1 p1 d2 p2 d3 p3 m3 a3 wL zL wR zR αT αL αR rT rL rR βT βL βR
      hwL hzL hwR hzR hwLT hzLT hwRT hzRT hd1 hp1 hαL hαR hLR_αT hd2 hp2 hrL hrR hLR_rT
      hd3 hp3 hβL hβR hLR_βT hm3 ha3 hmem3
    have hαT := hαL.left; have hrT := hrL.left; have hβT := hβL.left
    have hArr : Der t U Γ₀ (.forallE αT βT.lift) (.forallE αT βT.lift) (.sort (.imax uT vT)) :=
      Derives.forallEDF hαT (by simpa [Expr.lift, Expr.liftN] using hβT.weak ht.closed _)
    have hB3 : Der t U (.cdecl (.forallE αT βT.lift) :: Γ₀)
        (.forallE (quotLiftInvTy vT αT.lift rT.lift βT.lift (.bvar 0))
          (.forallE (qt6Dom true uT (αT.liftN 2) (rT.liftN 2)) (βT.liftN 3)))
        (.forallE (quotLiftInvTy vT αT.lift rT.lift βT.lift (.bvar 0))
          (.forallE (qt6Dom true uT (αT.liftN 2) (rT.liftN 2)) (βT.liftN 3)))
        (.sort (qt5Sort true uT vT)) := by
      let d : LocalDecl := .cdecl (.forallE αT βT.lift)
      have hαw : Der t U (d :: Γ₀) αT.lift αT.lift (.sort uT) := by simpa [Expr.lift, Expr.liftN] using hαT.weak ht.closed d
      have hrw : Der t U (d :: Γ₀) rT.lift rT.lift (.forallE αT.lift (.forallE αT.lift.lift (.sort .zero))) := by
        simpa [Expr.lift, Expr.liftN, lift_liftN11] using hrT.weak ht.closed d
      have hβw : Der t U (d :: Γ₀) βT.lift βT.lift (.sort vT) := by simpa [Expr.lift, Expr.liftN] using hβT.weak ht.closed d
      have hfw : Der t U (d :: Γ₀) (.bvar 0) (.bvar 0) (.forallE αT.lift βT.lift.lift) := by
        simpa [d, Expr.lift, Expr.liftN, lift_liftN11] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := d :: Γ₀) .zeroC)
      simpa [Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using qt5_form ht true huT hvT hαw hrw hβw hfw
    have hinst4 : ∀ (F : Expr),
        (Expr.forallE (quotLiftInvTy vT αT.lift rT.lift βT.lift (.bvar 0))
          (.forallE (qt6Dom true uT (αT.liftN 2) (rT.liftN 2)) (βT.liftN 3))).inst F =
        Expr.forallE (quotLiftInvTy vT αT rT βT F)
          (.forallE (qt6Dom true uT αT.lift rT.lift) (βT.liftN 2)) := fun F => by
      simp [qt6Dom, quotLiftInvTy, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.liftN_zero,
        Expr.liftN_liftN_merge, inst_liftN_succ_self]
    refine defEq_lam_step hArr hB3 ha3 hmem3
      (fun hd4 htd4 => GenLR.tyDefEq_forallE hαT (by simpa [Expr.lift, Expr.liftN] using hβT.weak ht.closed _)
        hαT (by simpa [Expr.lift, Expr.liftN] using hβT.weak ht.closed _) .same .same hd4 htd4
        (fun hd' htd' => tyDefEq_of_sort_rebound ht.closed hp1 (LE_InterpWith.sort_le hd1)
          (LE_InterpWith.bvar_iff.1 hd') htd' hLR_αT)
        (fun _ _ _ _ hc' htc' => by
          have h := tyDefEq_of_sort_rebound ht.closed hp3 (LE_InterpWith.sort_le hd3)
            (LE_InterpWith.bvar_iff.1 hc') htc' hLR_βT
          refine ⟨?_, ?_, ?_⟩ <;> simpa [Expr.inst_lift_self] using h))
      (fun {k4 d4 p4 c4 f₁ f₂} _ _ hf _ hc4 htc4 => by
        have hd2_w : QuotLE natOn ((((ρ.push p1.T).push p2.T).push p3.T).push p4.T) d2.T
            (.forallE (.bvar 3) (.forallE (.bvar 4) (.sort .zero))) := by
          simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using ((hd2.weak (x := p2.T)).weak (x := p3.T)).weak (x := p4.T)
        rw [hinst4, hinst4]
        exact tyDefEq_qt5 ht true huT hvT hαT hrT hβT hf hp1 (LE_InterpWith.sort_le hd1) hLR_αT
          hp2 hd2_w hLR_rT hp3 (LE_InterpWith.sort_le hd3) hLR_βT
          (fun h => LE_InterpWith.bvar_iff.1 h) (fun h => LE_InterpWith.bvar_iff.1 h)
          (fun h => LE_InterpWith.bvar_iff.1 h) hc4 htc4)
      (fun {k4 d4 p4 g4 hnz4 f4 f₁ f₂} heq4 hd4 hp4 hf hLR_f hf4 hgp4 => by
        have hm4 := appStep (p := p4) (heq4 ▸ hm3)
        simp only [Expr.lift, Expr.liftN] at hm4
        rw [hinst4]
        exact ⟨step4 hwL hzL hwL hzL hwLT hzLT hwLT hzLT hd1 hp1 hαL hαL hLR_αT hd2 hp2 hrL hrL hLR_rT
            hd3 hp3 hβL hβL hLR_βT hd4 hp4 hf.left hf ((GenLR t true ht.closed U Γ₀).left hLR_f) hLR_f hm4 hf4 hgp4,
          step4 hwR hzR hwR hzR hwRT hzRT hwRT hzRT hd1 hp1 hαR hαR hLR_αT hd2 hp2 hrR hrR hLR_rT
            hd3 hp3 hβR hβR hLR_βT hd4 hp4 hf.left hf ((GenLR t true ht.closed U Γ₀).left hLR_f) hLR_f hm4 hf4 hgp4⟩)
      (fun {k4 d4 p4 g4 hnz4 f4 f₁} heq4 hd4 hp4 hf hLR_f hf4 hgp4 => by
        have hm4 := appStep (p := p4) (heq4 ▸ hm3)
        simp only [Expr.lift, Expr.liftN] at hm4
        rw [hinst4]
        exact step4 hwL hzL hwR hzR hwLT hzLT hwRT hzRT hd1 hp1 hαL hαR hLR_αT hd2 hp2 hrL hrR hLR_rT
          hd3 hp3 hβL hβR hLR_βT hd4 hp4 hf hf hLR_f hLR_f hm4 hf4 hgp4)
  -- Step 2 (binder 3: `β : Sort vT`)
  have step2 : ∀ {k1 k2 : Nat} {d1 p1 : WShape k1} {d2 p2 m2 a2 : WShape k2}
      {wL zL wR zR : VLevel} {αT αL αR rT rL rR : Expr},
      wL.WF U → zL.WF U → wR.WF U → zR.WF U → wL ≈ uT → zL ≈ vT → wR ≈ uT → zR ≈ vT →
      QuotLE natOn ρ d1.T (.sort uT) → p1.HasType d1 →
      Der t U Γ₀ αT αL (.sort uT) → Der t U Γ₀ αT αR (.sort uT) →
      (GenLR t true ht.closed U Γ₀).DefEq αT αT (.sort uT) p1 d1 →
      QuotLE natOn (ρ.push p1.T) d2.T (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) → p2.HasType d2 →
      Der t U Γ₀ rT rL (.forallE αT (.forallE αT.lift (.sort .zero))) →
      Der t U Γ₀ rT rR (.forallE αT (.forallE αT.lift (.sort .zero))) →
      (GenLR t true ht.closed U Γ₀).DefEq rT rT (.forallE αT (.forallE αT.lift (.sort .zero))) p2 d2 →
      QuotLE natOn ((ρ.push p1.T).push p2.T) m2.T
        (.app (.app (.const quotLiftName [u₁, v₁]) (.bvar 1)) (.bvar 0)) →
      QuotLE natOn ((ρ.push p1.T).push p2.T) a2.T
        (.forallE (.sort vT) (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE (quotLiftInvTy vT (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom true uT (.bvar 4) (.bvar 3)) (.bvar 3))))) →
      m2.HasType a2 →
      (GenLR t true ht.closed U Γ₀).DefEq
        (.app (.app (.const quotLiftName [wL, zL]) αL) rL)
        (.app (.app (.const quotLiftName [wR, zR]) αR) rR)
        (.forallE (.sort vT) (.forallE (.forallE αT.lift (.bvar 1))
          (.forallE (quotLiftInvTy vT (αT.liftN 2) (rT.liftN 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom true uT (αT.liftN 3) (rT.liftN 3)) (.bvar 3))))) m2 a2 := by
    intro k1 k2 d1 p1 d2 p2 m2 a2 wL zL wR zR αT αL αR rT rL rR
      hwL hzL hwR hzR hwLT hzLT hwRT hzRT hd1 hp1 hαL hαR hLR_αT hd2 hp2 hrL hrR hLR_rT hm2 ha2 hmem2
    have hαT := hαL.left; have hrT := hrL.left
    have hB2 : Der t U (.cdecl (.sort vT) :: Γ₀)
        (.forallE (.forallE αT.lift (.bvar 1))
          (.forallE (quotLiftInvTy vT (αT.liftN 2) (rT.liftN 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom true uT (αT.liftN 3) (rT.liftN 3)) (.bvar 3))))
        (.forallE (.forallE αT.lift (.bvar 1))
          (.forallE (quotLiftInvTy vT (αT.liftN 2) (rT.liftN 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom true uT (αT.liftN 3) (rT.liftN 3)) (.bvar 3))))
        (.sort (qt4Sort true uT vT)) := by
      let d : LocalDecl := .cdecl (.sort vT)
      have hαw : Der t U (d :: Γ₀) αT.lift αT.lift (.sort uT) := by simpa [Expr.lift, Expr.liftN] using hαT.weak ht.closed d
      have hrw : Der t U (d :: Γ₀) rT.lift rT.lift (.forallE αT.lift (.forallE αT.lift.lift (.sort .zero))) := by
        simpa [Expr.lift, Expr.liftN, lift_liftN11] using hrT.weak ht.closed d
      have hβw : Der t U (d :: Γ₀) (.bvar 0) (.bvar 0) (.sort vT) := by
        simpa [d, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := d :: Γ₀) .zeroC)
      simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_liftN_merge] using qt4_form ht true huT hvT hαw hrw hβw
    have hinst3 : ∀ (B : Expr),
        (Expr.forallE (.forallE αT.lift (.bvar 1))
          (.forallE (quotLiftInvTy vT (αT.liftN 2) (rT.liftN 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom true uT (αT.liftN 3) (rT.liftN 3)) (.bvar 3)))).inst B =
        Expr.forallE (.forallE αT B.lift)
          (.forallE (quotLiftInvTy vT αT.lift rT.lift B.lift (.bvar 0))
            (.forallE (qt6Dom true uT (αT.liftN 2) (rT.liftN 2)) (B.liftN 3))) := fun B => by
      simp [qt6Dom, quotLiftInvTy, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN,
        Expr.liftN_zero, Expr.liftN_liftN_merge, inst_liftN_succ_self]
    refine defEq_lam_step (Derives.sortDF hvT hvT rfl) hB2 ha2 hmem2
      (fun hd htd => GenLR.tyDefEq_sort rfl hd htd)
      (fun {k3 d3 p3 c3 β₁ β₂} hd3 hp3 hβ hLR_β hc3 htc3 => by
        have hd2_w : QuotLE natOn (((ρ.push p1.T).push p2.T).push p3.T) d2.T
            (.forallE (.bvar 2) (.forallE (.bvar 3) (.sort .zero))) := by
          simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using (hd2.weak (x := p2.T)).weak (x := p3.T)
        rw [hinst3, hinst3]
        exact tyDefEq_qt4 ht true huT hvT hαT hrT hβ hp1 (LE_InterpWith.sort_le hd1) hLR_αT
          hp2 hd2_w hLR_rT hp3 (LE_InterpWith.sort_le hd3) hLR_β
          (fun h => LE_InterpWith.bvar_iff.1 h) (fun h => LE_InterpWith.bvar_iff.1 h)
          (fun h => LE_InterpWith.bvar_iff.1 h) hc3 htc3)
      (fun {k3 d3 p3 g3 hnz3 f3 β₁ β₂} heq3 hd3 hp3 hβ hLR_β hf3 hgp3 => by
        have hm3 := appStep (p := p3) (heq3 ▸ hm2)
        simp only [Expr.lift, Expr.liftN] at hm3
        rw [hinst3]
        exact ⟨step3 hwL hzL hwL hzL hwLT hzLT hwLT hzLT hd1 hp1 hαL hαL hLR_αT hd2 hp2 hrL hrL hLR_rT
            hd3 hp3 hβ.left hβ ((GenLR t true ht.closed U Γ₀).left hLR_β) hm3 hf3 hgp3,
          step3 hwR hzR hwR hzR hwRT hzRT hwRT hzRT hd1 hp1 hαR hαR hLR_αT hd2 hp2 hrR hrR hLR_rT
            hd3 hp3 hβ.left hβ ((GenLR t true ht.closed U Γ₀).left hLR_β) hm3 hf3 hgp3⟩)
      (fun {k3 d3 p3 g3 hnz3 f3 β₁} heq3 hd3 hp3 hβ hLR_β hf3 hgp3 => by
        have hm3 := appStep (p := p3) (heq3 ▸ hm2)
        simp only [Expr.lift, Expr.liftN] at hm3
        rw [hinst3]
        exact step3 hwL hzL hwR hzR hwLT hzLT hwRT hzRT hd1 hp1 hαL hαR hLR_αT hd2 hp2 hrL hrR hLR_rT
          hd3 hp3 hβ hβ hLR_β hm3 hf3 hgp3)
  -- Step 1 (binder 2: `r : αT → αT → Prop`)
  have step1 : ∀ {k1 : Nat} {d1 p1 m1 a1 : WShape k1}
      {wL zL wR zR : VLevel} {αT αL αR : Expr},
      wL.WF U → zL.WF U → wR.WF U → zR.WF U → wL ≈ uT → zL ≈ vT → wR ≈ uT → zR ≈ vT →
      QuotLE natOn ρ d1.T (.sort uT) → p1.HasType d1 →
      Der t U Γ₀ αT αL (.sort uT) → Der t U Γ₀ αT αR (.sort uT) →
      (GenLR t true ht.closed U Γ₀).DefEq αT αT (.sort uT) p1 d1 →
      QuotLE natOn (ρ.push p1.T) m1.T (.app (.const quotLiftName [u₁, v₁]) (.bvar 0)) →
      QuotLE natOn (ρ.push p1.T) a1.T
        (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
          (.forallE (.sort vT) (.forallE (.forallE (.bvar 2) (.bvar 1))
            (.forallE (quotLiftInvTy vT (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
              (.forallE (qt6Dom true uT (.bvar 4) (.bvar 3)) (.bvar 3)))))) →
      m1.HasType a1 →
      (GenLR t true ht.closed U Γ₀).DefEq
        (.app (.const quotLiftName [wL, zL]) αL) (.app (.const quotLiftName [wR, zR]) αR)
        (.forallE (.forallE αT (.forallE αT.lift (.sort .zero)))
          (.forallE (.sort vT) (.forallE (.forallE (αT.liftN 2) (.bvar 1))
            (.forallE (quotLiftInvTy vT (αT.liftN 3) (.bvar 2) (.bvar 1) (.bvar 0))
              (.forallE (qt6Dom true uT (αT.liftN 4) (.bvar 3)) (.bvar 3)))))) m1 a1 := by
    intro k1 d1 p1 m1 a1 wL zL wR zR αT αL αR hwL hzL hwR hzR hwLT hzLT hwRT hzRT hd1 hp1 hαL hαR hLR_αT hm1 ha1 hmem1
    have hαT := hαL.left
    have hB1 : Der t U (.cdecl (.forallE αT (.forallE αT.lift (.sort .zero))) :: Γ₀)
        (.forallE (.sort vT) (.forallE (.forallE (αT.liftN 2) (.bvar 1))
          (.forallE (quotLiftInvTy vT (αT.liftN 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom true uT (αT.liftN 4) (.bvar 3)) (.bvar 3)))))
        (.forallE (.sort vT) (.forallE (.forallE (αT.liftN 2) (.bvar 1))
          (.forallE (quotLiftInvTy vT (αT.liftN 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom true uT (αT.liftN 4) (.bvar 3)) (.bvar 3)))))
        (.sort (qt3Sort true uT vT)) := by
      let d : LocalDecl := .cdecl (.forallE αT (.forallE αT.lift (.sort .zero)))
      have hαw : Der t U (d :: Γ₀) αT.lift αT.lift (.sort uT) := by simpa [Expr.lift, Expr.liftN] using hαT.weak ht.closed d
      have hrw : Der t U (d :: Γ₀) (.bvar 0) (.bvar 0) (.forallE αT.lift (.forallE αT.lift.lift (.sort .zero))) := by
        simpa [d, Expr.lift, Expr.liftN, lift_liftN11] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := d :: Γ₀) .zeroC)
      simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_liftN_merge] using qt3_form ht true huT hvT hαw hrw
    have hinst2 : ∀ (R : Expr),
        (Expr.forallE (.sort vT) (.forallE (.forallE (αT.liftN 2) (.bvar 1))
          (.forallE (quotLiftInvTy vT (αT.liftN 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom true uT (αT.liftN 4) (.bvar 3)) (.bvar 3))))).inst R =
        Expr.forallE (.sort vT) (.forallE (.forallE αT.lift (.bvar 1))
          (.forallE (quotLiftInvTy vT (αT.liftN 2) (R.liftN 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom true uT (αT.liftN 3) (R.liftN 3)) (.bvar 3)))) := fun R => by
      simp [qt6Dom, quotLiftInvTy, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN,
        Expr.liftN_liftN_merge, inst_liftN_succ_self]
    refine defEq_lam_step (Der.relType ht.closed hαT) hB1 ha1 hmem1
      (fun hd2 htd2 => tyDefEq_relType hαT hp1 (LE_InterpWith.sort_le hd1) hLR_αT
        (fun h => LE_InterpWith.bvar_iff.1 h) hd2 htd2)
      (fun {k2 d2 p2 c2 r₁ r₂} hd2 hp2 hr hLR_r hc2 htc2 => by
        have hd2_w : QuotLE natOn ((ρ.push p1.T).push p2.T) d2.T
            (.forallE (.bvar 1) (.forallE (.bvar 2) (.sort .zero))) := by
          simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using hd2.weak (x := p2.T)
        rw [hinst2, hinst2]
        exact tyDefEq_qt3 ht true huT hvT hαT hr hp1 (LE_InterpWith.sort_le hd1) hLR_αT
          hp2 hd2_w hLR_r (fun h => LE_InterpWith.bvar_iff.1 h)
          (fun h => LE_InterpWith.bvar_iff.1 h) hc2 htc2)
      (fun {k2 d2 p2 g2 hnz2 f2 r₁ r₂} heq2 hd2 hp2 hr hLR_r hf2 hgp2 => by
        have hm2 := appStep (p := p2) (heq2 ▸ hm1)
        simp only [Expr.lift, Expr.liftN] at hm2
        rw [hinst2]
        exact ⟨step2 hwL hzL hwL hzL hwLT hzLT hwLT hzLT hd1 hp1 hαL hαL hLR_αT hd2 hp2 hr.left hr
            ((GenLR t true ht.closed U Γ₀).left hLR_r) hm2 hf2 hgp2,
          step2 hwR hzR hwR hzR hwRT hzRT hwRT hzRT hd1 hp1 hαR hαR hLR_αT hd2 hp2 hr.left hr
            ((GenLR t true ht.closed U Γ₀).left hLR_r) hm2 hf2 hgp2⟩)
      (fun {k2 d2 p2 g2 hnz2 f2 r₁} heq2 hd2 hp2 hr hLR_r hf2 hgp2 => by
        have hm2 := appStep (p := p2) (heq2 ▸ hm1)
        simp only [Expr.lift, Expr.liftN] at hm2
        rw [hinst2]
        exact step2 hwL hzL hwR hzR hwLT hzLT hwRT hzRT hd1 hp1 hαL hαR hLR_αT hd2 hp2 hr hr hLR_r hm2 hf2 hgp2)
  -- Outer binder (binder 1: `α : Sort uT`)
  have hB0 : Der t U (.cdecl (.sort uT) :: Γ₀)
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.sort vT) (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE (quotLiftInvTy vT (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom true uT (.bvar 4) (.bvar 3)) (.bvar 3))))))
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.sort vT) (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE (quotLiftInvTy vT (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom true uT (.bvar 4) (.bvar 3)) (.bvar 3))))))
      (.sort (qt2Sort true uT vT)) := by
    have hα0 : Der t U (.cdecl (.sort uT) :: Γ₀) (.bvar 0) (.bvar 0) (.sort uT) := by
      simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl (.sort uT) :: Γ₀) .zeroC)
    simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using qt2_form ht true huT hvT hα0
  have hinst1 : ∀ (X : Expr),
      (Expr.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.sort vT) (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE (quotLiftInvTy vT (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom true uT (.bvar 4) (.bvar 3)) (.bvar 3)))))).inst X =
      Expr.forallE (.forallE X (.forallE X.lift (.sort .zero)))
        (.forallE (.sort vT) (.forallE (.forallE (X.liftN 2) (.bvar 1))
          (.forallE (quotLiftInvTy vT (X.liftN 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom true uT (X.liftN 4) (.bvar 3)) (.bvar 3))))) := fun X => by
    simp [qt6Dom, quotLiftInvTy, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN,
      Expr.liftN_zero, Expr.liftN_liftN_merge]
  refine defEq_lam_step (Derives.sortDF huT huT rfl) hB0 hA hmem
    (fun hd htd => GenLR.tyDefEq_sort rfl hd htd)
    (fun {k1 d1 p1 c1 α₁ α₂} hd1 hp1 hα hLR_α hc1 htc1 => by
      rw [hinst1, hinst1]
      exact tyDefEq_qt2 ht true huT hvT hα hp1 (LE_InterpWith.sort_le hd1) hLR_α
        (fun h => LE_InterpWith.bvar_iff.1 h) hc1 htc1)
    (fun {k1 d1 p1 g1 hnz1 f1 α₁ α₂} heq1 hd1 hp1 hα hLR_α hf1 hgp1 => by
      have hm1 := appStep (p := p1) (heq1 ▸ hM)
      simp only [Expr.lift, Expr.liftN] at hm1
      rw [hinst1]
      exact ⟨step1 hu₁ hv₁ hu₁ hv₁ hu1T hv1T hu1T hv1T hd1 hp1 hα.left hα
          ((GenLR t true ht.closed U Γ₀).left hLR_α) hm1 hf1 hgp1,
        step1 hu₂ hv₂ hu₂ hv₂ hu2T hv2T hu2T hv2T hd1 hp1 hα.left hα
          ((GenLR t true ht.closed U Γ₀).left hLR_α) hm1 hf1 hgp1⟩)
    (fun {k1 d1 p1 g1 hnz1 f1 α₁} heq1 hd1 hp1 hα hLR_α hf1 hgp1 => by
      have hm1 := appStep (p := p1) (heq1 ▸ hM)
      simp only [Expr.lift, Expr.liftN] at hm1
      rw [hinst1]
      exact step1 hu₁ hv₁ hu₂ hv₂ hu1T hv1T hu2T hv2T hd1 hp1 hα hα hLR_α hm1 hf1 hgp1)

/-! ### Closed adequacy of `quotEqn` (`defEq_quotEqn`) -/

private def quotEqnSide (b : Bool) (u v : VLevel) : Expr :=
  if b then quotEqn.lhs.instL [u, v] else quotEqn.rhs.instL [u, v]

private theorem quotWHRedS_beta6 {Γ : List LocalDecl}
    {A₁ A₂ A₃ A₄ A₅ A₆ body a₁ a₂ a₃ a₄ a₅ a₆ : Expr} :
    QuotWHRedS true Γ
      (.app (.app (.app (.app (.app (.app
        (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ (.lam A₅ (.lam A₆ body)))))) a₁) a₂) a₃) a₄) a₅) a₆)
      ((((((body.inst a₁ 5).inst a₂ 4).inst a₃ 3).inst a₄ 2).inst a₅ 1).inst a₆) := by
  have s1 : QuotWHRedS true Γ
      (.app (.app (.app (.app (.app (.app
        (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ (.lam A₅ (.lam A₆ body)))))) a₁) a₂) a₃) a₄) a₅) a₆)
      (.app (.app (.app (.app (.app
        (.lam (A₂.inst a₁) (.lam (A₃.inst a₁ 1) (.lam (A₄.inst a₁ 2) (.lam (A₅.inst a₁ 3)
          (.lam (A₆.inst a₁ 4) (body.inst a₁ 5)))))) a₂) a₃) a₄) a₅) a₆) :=
    QuotWHRedS.app (QuotWHRedS.app (QuotWHRedS.app (QuotWHRedS.app (QuotWHRedS.app
      (.single .beta)))))
  have s2 : QuotWHRedS true Γ
      (.app (.app (.app (.app (.app
        (.lam (A₂.inst a₁) (.lam (A₃.inst a₁ 1) (.lam (A₄.inst a₁ 2) (.lam (A₅.inst a₁ 3)
          (.lam (A₆.inst a₁ 4) (body.inst a₁ 5)))))) a₂) a₃) a₄) a₅) a₆)
      (.app (.app (.app (.app
        (.lam ((A₃.inst a₁ 1).inst a₂) (.lam ((A₄.inst a₁ 2).inst a₂ 1) (.lam ((A₅.inst a₁ 3).inst a₂ 2)
          (.lam ((A₆.inst a₁ 4).inst a₂ 3) ((body.inst a₁ 5).inst a₂ 4))))) a₃) a₄) a₅) a₆) :=
    QuotWHRedS.app (QuotWHRedS.app (QuotWHRedS.app (QuotWHRedS.app (.single .beta))))
  have s3 : QuotWHRedS true Γ
      (.app (.app (.app (.app
        (.lam ((A₃.inst a₁ 1).inst a₂) (.lam ((A₄.inst a₁ 2).inst a₂ 1) (.lam ((A₅.inst a₁ 3).inst a₂ 2)
          (.lam ((A₆.inst a₁ 4).inst a₂ 3) ((body.inst a₁ 5).inst a₂ 4))))) a₃) a₄) a₅) a₆)
      (.app (.app (.app
        (.lam (((A₄.inst a₁ 2).inst a₂ 1).inst a₃) (.lam (((A₅.inst a₁ 3).inst a₂ 2).inst a₃ 1)
          (.lam (((A₆.inst a₁ 4).inst a₂ 3).inst a₃ 2) (((body.inst a₁ 5).inst a₂ 4).inst a₃ 3)))) a₄) a₅) a₆) :=
    QuotWHRedS.app (QuotWHRedS.app (QuotWHRedS.app (.single .beta)))
  have s4 : QuotWHRedS true Γ
      (.app (.app (.app
        (.lam (((A₄.inst a₁ 2).inst a₂ 1).inst a₃) (.lam (((A₅.inst a₁ 3).inst a₂ 2).inst a₃ 1)
          (.lam (((A₆.inst a₁ 4).inst a₂ 3).inst a₃ 2) (((body.inst a₁ 5).inst a₂ 4).inst a₃ 3)))) a₄) a₅) a₆)
      (.app (.app
        (.lam ((((A₅.inst a₁ 3).inst a₂ 2).inst a₃ 1).inst a₄)
          (.lam ((((A₆.inst a₁ 4).inst a₂ 3).inst a₃ 2).inst a₄ 1)
            ((((body.inst a₁ 5).inst a₂ 4).inst a₃ 3).inst a₄ 2))) a₅) a₆) :=
    QuotWHRedS.app (QuotWHRedS.app (.single .beta))
  have s5 : QuotWHRedS true Γ
      (.app (.app
        (.lam ((((A₅.inst a₁ 3).inst a₂ 2).inst a₃ 1).inst a₄)
          (.lam ((((A₆.inst a₁ 4).inst a₂ 3).inst a₃ 2).inst a₄ 1)
            ((((body.inst a₁ 5).inst a₂ 4).inst a₃ 3).inst a₄ 2))) a₅) a₆)
      (.app (.lam (((((A₆.inst a₁ 4).inst a₂ 3).inst a₃ 2).inst a₄ 1).inst a₅)
        (((((body.inst a₁ 5).inst a₂ 4).inst a₃ 3).inst a₄ 2).inst a₅ 1)) a₆) :=
    QuotWHRedS.app (.single .beta)
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (.single .beta)))))

private theorem quotEqnSide_red_and_der (ht : QuotStructTheory natOn t)
    {U : Nat} {Γ : List LocalDecl} {b : Bool} {u v : VLevel} {α r β f h a : Expr}
    (hu : u.WF U) (hv : v.WF U)
    (hα : Der t U Γ α α (.sort u))
    (hr : Der t U Γ r r (.forallE α (.forallE α.lift (.sort .zero))))
    (hβ : Der t U Γ β β (.sort v))
    (hf : Der t U Γ f f (.forallE α β.lift))
    (hh : Der t U Γ h h (quotLiftInvTy v α r β f))
    (ha : Der t U Γ a a α) :
    QuotWHRedS true Γ
      (.app (.app (.app (.app (.app (.app (quotEqnSide b u v) α) r) β) f) h) a) (.app f a) ∧
    Der t U Γ
      (.app (.app (.app (.app (.app (.app (quotEqnSide b u v) α) r) β) f) h) a) (.app f a) β := by
  let A1 : Expr := .sort u
  let A2 : Expr := .forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))
  let A3 : Expr := .sort v
  let A4 : Expr := .forallE (.bvar 2) (.bvar 1)
  let A5 : Expr := quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)
  let A6 : Expr := .bvar 4
  let lhsBody : Expr := quotLiftRedex.instL [u, v]
  let rhsBody : Expr := .app (.bvar 2) (.bvar 0)
  let R : Expr := .bvar 3
  let Γ1 := .cdecl A1 :: Γ; let Γ2 := .cdecl A2 :: Γ1; let Γ3 := .cdecl A3 :: Γ2
  let Γ4 := .cdecl A4 :: Γ3; let Γ5 := .cdecl A5 :: Γ4; let Γ6 := .cdecl A6 :: Γ5
  have hα1 : Der t U Γ1 (.bvar 0) (.bvar 0) (.sort u) := by
    simpa [Γ1, A1, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ1) .zeroC)
  have hA2 : Der t U Γ1 A2 A2 (.sort (.imax u (.imax u (.succ .zero)))) := by
    simpa [A2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using Der.relType ht.closed hα1
  have hA3 : Der t U Γ2 A3 A3 (.sort (.succ v)) := Derives.sortDF hv hv rfl
  have hα3 : Der t U Γ3 (.bvar 2) (.bvar 2) (.sort u) := by
    simpa [Γ3, Γ2, Γ1, A1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ (.succ .zeroC)))
  have hβ3 : Der t U (.cdecl (.bvar 2) :: Γ3) (.bvar 1) (.bvar 1) (.sort v) := by
    simpa [Γ3, A3, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl (.bvar 2) :: Γ3) (.succ .zeroC))
  have hA4 : Der t U Γ3 A4 A4 (.sort (.imax u v)) := Derives.forallEDF hα3 hβ3
  have hα4 : Der t U Γ4 (.bvar 3) (.bvar 3) (.sort u) := by
    simpa [Γ4, Γ3, Γ2, Γ1, A1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ (.succ .zeroC))))
  have hr4 : Der t U Γ4 (.bvar 2) (.bvar 2) (.forallE (.bvar 3) (.forallE (Expr.bvar 3).lift (.sort .zero))) := by
    simpa [Γ4, Γ3, Γ2, A2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ .zeroC)))
  have hβ4 : Der t U Γ4 (.bvar 1) (.bvar 1) (.sort v) := by
    simpa [Γ4, Γ3, A3, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ .zeroC))
  have hf4 : Der t U Γ4 (.bvar 0) (.bvar 0) (.forallE (.bvar 3) (Expr.bvar 1).lift) := by
    simpa [Γ4, A4, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) .zeroC)
  have hA5 := QuotStructTheory.quotLiftInvTy_formed ht hv hα4 hr4 hβ4 hf4
  have hA6 : Der t U Γ5 A6 A6 (.sort u) := by
    simpa [Γ5, Γ4, Γ3, Γ2, Γ1, A1, A6, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ5) (.succ (.succ (.succ (.succ .zeroC)))))
  have hα6 : Der t U Γ6 (.bvar 5) (.bvar 5) (.sort u) := by
    simpa [Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, A1, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ6) (.succ (.succ (.succ (.succ (.succ .zeroC))))))
  have hr6 : Der t U Γ6 (.bvar 4) (.bvar 4) (.forallE (.bvar 5) (.forallE (Expr.bvar 5).lift (.sort .zero))) := by
    simpa [Γ6, Γ5, Γ4, Γ3, Γ2, A2, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ6) (.succ (.succ (.succ (.succ .zeroC)))))
  have hβ6 : Der t U Γ6 (.bvar 3) (.bvar 3) (.sort v) := by
    simpa [Γ6, Γ5, Γ4, Γ3, A3, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ6) (.succ (.succ (.succ .zeroC))))
  have hf6 : Der t U Γ6 (.bvar 2) (.bvar 2) (.forallE (.bvar 5) (Expr.bvar 3).lift) := by
    simpa [Γ6, Γ5, Γ4, A4, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ6) (.succ (.succ .zeroC)))
  have hh6 : Der t U Γ6 (.bvar 1) (.bvar 1) (quotLiftInvTy v (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2)) := by
    simpa [Γ6, Γ5, A5, quotLiftInvTy, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ6) (.succ .zeroC))
  have ha6 : Der t U Γ6 (.bvar 0) (.bvar 0) (.bvar 5) := by
    simpa [Γ6, A6, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ6) .zeroC)
  cases b with
  | false =>
    have heq : quotEqnSide false u v = .lam A1 (.lam A2 (.lam A3 (.lam A4 (.lam A5 (.lam A6 rhsBody))))) := by
      simp [quotEqnSide, quotEqn, quotTel, Expr.lamTel, A1, A2, A3, A4, A5, A6, quotLiftInvTy, rhsBody,
        Expr.instL, VLevel.inst, Expr.lift, Expr.liftN]
    rw [heq]
    have hrhsBody : Der t U Γ6 rhsBody rhsBody R := by
      simpa [rhsBody, R, Expr.inst, Expr.inst_lift_self] using Derives.appDF hf6 ha6
    refine ⟨?_, ?_⟩
    · simpa [rhsBody, Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
        (quotWHRedS_beta6 (Γ := Γ) (A₁ := A1) (A₂ := A2) (A₃ := A3) (A₄ := A4) (A₅ := A5) (A₆ := A6)
          (body := rhsBody) (a₁ := α) (a₂ := r) (a₃ := β) (a₄ := f) (a₅ := h) (a₆ := a))
    · have hb := beta6_gen ht.closed ⟨_, hA2⟩ ⟨_, hA3⟩ ⟨_, hA4⟩ ⟨_, hA5⟩ ⟨_, hA6⟩ hrhsBody
        hα
        (by simpa [A2, Expr.inst, Expr.instVar, Expr.liftN_zero] using hr)
        (by simpa [A3, Expr.inst] using hβ)
        (by simpa [A4, Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using hf)
        (by simpa [A5, quotLiftInvTy, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.inst, Expr.instVar,
          Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using hh)
        (by simpa [A6, Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using ha)
      simpa [rhsBody, R, Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using hb
  | true =>
    have heq : quotEqnSide true u v = .lam A1 (.lam A2 (.lam A3 (.lam A4 (.lam A5 (.lam A6 lhsBody))))) := by
      simp [quotEqnSide, quotEqn, quotTel, Expr.lamTel, A1, A2, A3, A4, A5, A6, quotLiftInvTy, lhsBody,
        quotLiftRedex, Expr.instL, VLevel.inst, Expr.lift, Expr.liftN]
    rw [heq]
    have hlhsBody : Der t U Γ6 lhsBody lhsBody R := by
      have hmk6 := QuotStructTheory.quotMk_app3_congr ht hu hu rfl hα6 hr6 ha6
      simpa [lhsBody, quotLiftRedex, R, Expr.instL, VLevel.inst] using
        QuotStructTheory.quotLift_app6_congr ht hu hv hu hv rfl rfl hα6 hr6 hβ6 hf6 hh6 hmk6
    refine ⟨?_, ?_⟩
    · have hred1 : QuotWHRedS true Γ
          (.app (.app (.app (.app (.app (.app
            (.lam A1 (.lam A2 (.lam A3 (.lam A4 (.lam A5 (.lam A6 lhsBody)))))) α) r) β) f) h) a)
          (.app (.app (.app (.app (.app (.app (.const quotLiftName [u, v]) α) r) β) f) h)
            (.app (.app (.app (.const quotMkName [u]) α) r) a)) := by
        simpa [lhsBody, quotLiftRedex, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
          Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using
          (quotWHRedS_beta6 (Γ := Γ) (A₁ := A1) (A₂ := A2) (A₃ := A3) (A₄ := A4) (A₅ := A5) (A₆ := A6)
            (body := lhsBody) (a₁ := α) (a₂ := r) (a₃ := β) (a₄ := f) (a₅ := h) (a₆ := a))
      exact hred1.tail (.quotLiftBeta rfl)
    · have hb := beta6_gen ht.closed ⟨_, hA2⟩ ⟨_, hA3⟩ ⟨_, hA4⟩ ⟨_, hA5⟩ ⟨_, hA6⟩ hlhsBody
        hα
        (by simpa [A2, Expr.inst, Expr.instVar, Expr.liftN_zero] using hr)
        (by simpa [A3, Expr.inst] using hβ)
        (by simpa [A4, Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using hf)
        (by simpa [A5, quotLiftInvTy, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.inst, Expr.instVar,
          Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using hh)
        (by simpa [A6, Expr.inst, Expr.instVar, Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using ha)
      have hb' : Der t U Γ
          (.app (.app (.app (.app (.app (.app
            (.lam A1 (.lam A2 (.lam A3 (.lam A4 (.lam A5 (.lam A6 lhsBody)))))) α) r) β) f) h) a)
          (.app (.app (.app (.app (.app (.app (.const quotLiftName [u, v]) α) r) β) f) h)
            (.app (.app (.app (.const quotMkName [u]) α) r) a)) β := by
        simpa [lhsBody, quotLiftRedex, R, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
          Expr.liftN_zero, inst_liftN_succ_self, Expr.inst_lift_self] using hb
      exact hb'.trans (QuotStructTheory.quotBeta_derives ht hu hv hα hr hβ hf hh ha)

/-- Closed adequacy for `quotEqnSide bL u v ≡ quotEqnSide bR u v` at `quotEqn.type.instL [u, v]`. -/
private theorem defEq_quotEqn (ht : QuotStructTheory natOn t) (bL bR : Bool)
    {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation} {u v : VLevel} {m a : WShape n}
    (hu : u.WF U) (hv : v.WF U)
    (hM : QuotLE natOn ρ m.T (quotEqn.lhs.instL [u, v]))
    (hA : QuotLE natOn ρ a.T (quotEqn.type.instL [u, v]))
    (hmem : m.HasType a) :
    (GenLR t true ht.closed U Γ₀).DefEq (quotEqnSide bL u v) (quotEqnSide bR u v)
      (quotEqn.type.instL [u, v]) m a := by
  have _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  have hMrhs : QuotLE natOn ρ m.T (quotEqn.rhs.instL [u, v]) := quotEqn_sound.1.1 hM
  have heqR : quotEqn.rhs.instL [u, v] =
      .lam (.sort u) (.lam (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.lam (.sort v) (.lam (.forallE (.bvar 2) (.bvar 1))
          (.lam (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.lam (.bvar 4) (.app (.bvar 2) (.bvar 0))))))) := by
    simp [quotEqn, quotTel, Expr.lamTel, quotLiftInvTy, Expr.instL, VLevel.inst, Expr.lift, Expr.liftN]
  have heqA : quotEqn.type.instL [u, v] =
      .forallE (.sort u) (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.sort v) (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom false u (.bvar 4) (.bvar 3)) (.bvar 3)))))) := by
    simp [quotEqn, quotTel, Expr.forallTel, quotLiftInvTy, qt6Dom, Expr.instL, VLevel.inst, Expr.lift,
      Expr.liftN]
  rw [heqR] at hMrhs
  rw [heqA] at hA ⊢
  have lamStep : ∀ {ρ' : Valuation} {k : Nat} {g : WShapeFun k} {hnz : ShapeFun.NonZero g.1}
      {p : WShape k} {A B : Expr},
      QuotLE natOn ρ' (WShape.lam g hnz).T (.lam A B) →
      QuotLE natOn (ρ'.push p.T) (g.app p).T B := fun {ρ' k g hnz p A B} h => by
    have h' : QuotLE natOn ρ' (WShape.lam' g).T (.lam A B) := by unfold WShape.lam'; simp [hnz]; exact h
    exact h'.lam_inv' QuotConst.mono p
  -- Step 5 (binder 6: `a : αT`)
  have step5 : ∀ {k1 k3 k4 k5 : Nat} {d1 p1 : WShape k1} {d3 p3 : WShape k3}
      {d4 p4 : WShape k4} {m5 a5 : WShape k5} {p2 p5 : TShape}
      {cL cR : Bool} {αT αL αR rT rL rR βT βL βR fT fL fR hL hR : Expr},
      QuotLE natOn ρ d1.T (.sort u) → p1.HasType d1 →
      Der t U Γ₀ αT αL (.sort u) → Der t U Γ₀ αT αR (.sort u) →
      (GenLR t true ht.closed U Γ₀).DefEq αT αT (.sort u) p1 d1 →
      Der t U Γ₀ rT rL (.forallE αT (.forallE αT.lift (.sort .zero))) →
      Der t U Γ₀ rT rR (.forallE αT (.forallE αT.lift (.sort .zero))) →
      QuotLE natOn ((ρ.push p1.T).push p2) d3.T (.sort v) → p3.HasType d3 →
      Der t U Γ₀ βT βL (.sort v) → Der t U Γ₀ βT βR (.sort v) →
      (GenLR t true ht.closed U Γ₀).DefEq βT βT (.sort v) p3 d3 →
      QuotLE natOn (((ρ.push p1.T).push p2).push p3.T) d4.T (.forallE (.bvar 2) (.bvar 1)) → p4.HasType d4 →
      Der t U Γ₀ fT fL (.forallE αT βT.lift) → Der t U Γ₀ fT fR (.forallE αT βT.lift) →
      (GenLR t true ht.closed U Γ₀).DefEq fT fL (.forallE αT βT.lift) p4 d4 →
      (GenLR t true ht.closed U Γ₀).DefEq fT fR (.forallE αT βT.lift) p4 d4 →
      Der t U Γ₀ hL hL (quotLiftInvTy v αT rT βT fL) →
      Der t U Γ₀ hR hR (quotLiftInvTy v αT rT βT fR) →
      QuotLE natOn (((((ρ.push p1.T).push p2).push p3.T).push p4.T).push p5) m5.T
        (.lam (.bvar 4) (.app (.bvar 2) (.bvar 0))) →
      QuotLE natOn (((((ρ.push p1.T).push p2).push p3.T).push p4.T).push p5) a5.T
        (.forallE (qt6Dom false u (.bvar 4) (.bvar 3)) (.bvar 3)) →
      m5.HasType a5 →
      (GenLR t true ht.closed U Γ₀).DefEq
        (.app (.app (.app (.app (.app (quotEqnSide cL u v) αL) rL) βL) fL) hL)
        (.app (.app (.app (.app (.app (quotEqnSide cR u v) αR) rR) βR) fR) hR)
        (.forallE (qt6Dom false u αT rT) βT.lift) m5 a5 := by
    intro k1 k3 k4 k5 d1 p1 d3 p3 d4 p4 m5 a5 p2 p5 cL cR αT αL αR rT rL rR βT βL βR fT fL fR hL hR
      hd1 hp1 hαL hαR hLR_αT hrL hrR hd3 hp3 hβL hβR hLR_βT hd4 hp4 hfL hfR hLR_fL hLR_fR hhL hhR hm5 ha5 hmem5
    have hαT := hαL.left; have hrT := hrL.left; have hβT := hβL.left
    have hβTw : Der t U (.cdecl (qt6Dom false u αT rT) :: Γ₀) βT.lift βT.lift (.sort v) := by
      simpa [Expr.lift, Expr.liftN] using hβT.weak ht.closed _
    have hLR_fLR : (GenLR t true ht.closed U Γ₀).DefEq fL fR (.forallE αT βT.lift) p4 d4 :=
      (GenLR t true ht.closed U Γ₀).trans ((GenLR t true ht.closed U Γ₀).symm hLR_fL) hLR_fR
    have hLR_fLL := (GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_fL)
    have hLR_fRR := (GenLR t true ht.closed U Γ₀).left ((GenLR t true ht.closed U Γ₀).symm hLR_fR)
    have finish6 : ∀ {k6 : Nat} {d6 p6 m6 a6 : WShape k6}
        {s1 s2 : Bool} {α1 α2 r1 r2 β1 β2 f1 f2 h1 h2 x1 x2 : Expr},
        Der t U Γ₀ αT α1 (.sort u) → Der t U Γ₀ αT α2 (.sort u) →
        Der t U Γ₀ rT r1 (.forallE αT (.forallE αT.lift (.sort .zero))) →
        Der t U Γ₀ rT r2 (.forallE αT (.forallE αT.lift (.sort .zero))) →
        Der t U Γ₀ βT β1 (.sort v) → Der t U Γ₀ βT β2 (.sort v) →
        Der t U Γ₀ f1 f1 (.forallE αT βT.lift) → Der t U Γ₀ f2 f2 (.forallE αT βT.lift) →
        (GenLR t true ht.closed U Γ₀).DefEq f1 f2 (.forallE αT βT.lift) p4 d4 →
        Der t U Γ₀ h1 h1 (quotLiftInvTy v αT rT βT f1) →
        Der t U Γ₀ h2 h2 (quotLiftInvTy v αT rT βT f2) →
        QuotLE natOn (((((ρ.push p1.T).push p2).push p3.T).push p4.T).push p5) d6.T (.bvar 4) →
        p6.HasType d6 → Der t U Γ₀ x1 x2 αT →
        (GenLR t true ht.closed U Γ₀).DefEq x1 x2 αT p6 d6 →
        QuotLE natOn ((((((ρ.push p1.T).push p2).push p3.T).push p4.T).push p5).push p6.T) m6.T
          (.app (.bvar 2) (.bvar 0)) →
        QuotLE natOn ((((((ρ.push p1.T).push p2).push p3.T).push p4.T).push p5).push p6.T) a6.T (.bvar 3) →
        m6.HasType a6 →
        (GenLR t true ht.closed U Γ₀).DefEq
          (.app (.app (.app (.app (.app (.app (quotEqnSide s1 u v) α1) r1) β1) f1) h1) x1)
          (.app (.app (.app (.app (.app (.app (quotEqnSide s2 u v) α2) r2) β2) f2) h2) x2)
          βT m6 a6 := by
      intro k6 d6 p6 m6 a6 s1 s2 α1 α2 r1 r2 β1 β2 f1 f2 h1 h2 x1 x2
        hα1 hα2 hr1 hr2 hβ1 hβ2 hf1 hf2 hLR_f12 hh1 hh2 hd6 hp6 hx hLR_x hm6 ha6 hmem6
      cases hm6 with
      | bot hb =>
        have hmb : m6 = WShape.bot := TShape.le_bot.1 hb
        subst hmb; exact (GenLR t true ht.closed U Γ₀).bot hmem6.isType
      | app hbf hba hle =>
        have hm_app_le : m6.T ≤ TShape.app p4.T p6.T :=
          TShape.le_trans hle (TShape.app_mono (LE_InterpWith.bvar_iff.1 hbf) (LE_InterpWith.bvar_iff.1 hba))
        have hd6_le : d6.T ≤ p1.T := LE_InterpWith.bvar_iff.1 hd6
        have ha6_le : a6.T ≤ p3.T := LE_InterpWith.bvar_iff.1 ha6
        have hLR_fx : (GenLR t true ht.closed U Γ₀).DefEq (.app f1 x1) (.app f2 x2) βT m6 a6 :=
          defEq_arrow_app (uDom := p1.T) (uCod := p3.T) hp4 hd4
            (fun h => LE_InterpWith.bvar_iff.1 h) (fun h => LE_InterpWith.bvar_iff.1 h) hLR_f12
            (fun hd htd => tyDefEq_of_sort_rebound ht.closed hp1 (LE_InterpWith.sort_le hd1) hd htd hLR_αT)
            (fun hc htc => tyDefEq_of_sort_rebound ht.closed hp3 (LE_InterpWith.sort_le hd3) hc htc hLR_βT)
            hx hp6 hd6_le hLR_x hmem6 hm_app_le ha6_le
        have hside : ∀ {s : Bool} {αS rS βS fS hS xS : Expr},
            Der t U Γ₀ αT αS (.sort u) →
            Der t U Γ₀ rT rS (.forallE αT (.forallE αT.lift (.sort .zero))) →
            Der t U Γ₀ βT βS (.sort v) →
            Der t U Γ₀ fS fS (.forallE αT βT.lift) →
            Der t U Γ₀ hS hS (quotLiftInvTy v αT rT βT fS) →
            Der t U Γ₀ xS xS αT →
            QuotWHRedS true Γ₀
              (.app (.app (.app (.app (.app (.app (quotEqnSide s u v) αS) rS) βS) fS) hS) xS) (.app fS xS) ∧
            Der t U Γ₀
              (.app (.app (.app (.app (.app (.app (quotEqnSide s u v) αS) rS) βS) fS) hS) xS) (.app fS xS) βT := by
          intro s αS rS βS fS hS xS hαS hrS hβS hfS hhS hxS
          have hrS_S : Der t U Γ₀ rS rS (.forallE αS (.forallE αS.lift (.sort .zero))) :=
            Derives.defeqDF (Der.relType ht.closed hαS) hrS.right
          have hfS_S : Der t U Γ₀ fS fS (.forallE αS βS.lift) :=
            Derives.defeqDF (Derives.forallEDF hαS (by simpa [Expr.lift, Expr.liftN] using hβS.weak ht.closed _)) hfS
          have hhS_S : Der t U Γ₀ hS hS (quotLiftInvTy v αS rS βS fS) :=
            Derives.defeqDF (quotLiftInvTy_congr ht hv hαS hrS hβS hfS) hhS
          obtain ⟨hred, hder⟩ := quotEqnSide_red_and_der ht hu hv hαS.right hrS_S hβS.right hfS_S hhS_S
            (Derives.defeqDF hαS hxS)
          exact ⟨hred, Derives.defeqDF hβS.symm hder⟩
        obtain ⟨rL', dL'⟩ := hside hα1 hr1 hβ1 hf1 hh1 hx.left
        obtain ⟨rR', dR'⟩ := hside hα2 hr2 hβ2 hf2 hh2 hx.right
        exact ((GenLR t true ht.closed U Γ₀).whr rL' dL' rR' dR').2 hLR_fx
    refine defEq_lam_step hαT hβTw ha5 hmem5
      (fun hd6 htd6 => tyDefEq_of_sort_rebound ht.closed hp1 (LE_InterpWith.sort_le hd1)
        (LE_InterpWith.bvar_iff.1 hd6) htd6 hLR_αT)
      (fun _ _ _ _ hc6 htc6 => by
        simpa [Expr.inst_lift_self] using
          tyDefEq_of_sort_rebound ht.closed hp3 (LE_InterpWith.sort_le hd3)
            (LE_InterpWith.bvar_iff.1 hc6) htc6 hLR_βT)
      (fun {k6 d6 p6 g6 hnz6 f6 x₁ x₂} heq6 hd6 hp6 hx hLR_x hf6 hgp6 => by
        have hm6 := lamStep (heq6 ▸ hm5) (p := p6)
        simpa [Expr.inst_lift_self] using
          ⟨finish6 hαL hαL hrL hrL hβL hβL hfL.right hfL.right hLR_fLL hhL hhL hd6 hp6 hx hLR_x hm6 hf6 hgp6,
           finish6 hαR hαR hrR hrR hβR hβR hfR.right hfR.right hLR_fRR hhR hhR hd6 hp6 hx hLR_x hm6 hf6 hgp6⟩)
      (fun {k6 d6 p6 g6 hnz6 f6 x₁} heq6 hd6 hp6 hx hLR_x hf6 hgp6 => by
        have hm6 := lamStep (heq6 ▸ hm5) (p := p6)
        simpa [Expr.inst_lift_self] using
          finish6 hαL hαR hrL hrR hβL hβR hfL.right hfR.right hLR_fLR hhL hhR hd6 hp6 hx hLR_x hm6 hf6 hgp6)
  -- Step 4 (binder 5: `h : quotLiftInvTy v αT rT βT fT`)
  have step4 : ∀ {k1 k2 k3 k4 : Nat} {d1 p1 : WShape k1} {d2 p2 : WShape k2} {d3 p3 : WShape k3}
      {d4 p4 m4 a4 : WShape k4}
      {cL cR : Bool} {αT αL αR rT rL rR βT βL βR fT fL fR : Expr},
      QuotLE natOn ρ d1.T (.sort u) → p1.HasType d1 →
      Der t U Γ₀ αT αL (.sort u) → Der t U Γ₀ αT αR (.sort u) →
      (GenLR t true ht.closed U Γ₀).DefEq αT αT (.sort u) p1 d1 →
      QuotLE natOn (ρ.push p1.T) d2.T (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) → p2.HasType d2 →
      Der t U Γ₀ rT rL (.forallE αT (.forallE αT.lift (.sort .zero))) →
      Der t U Γ₀ rT rR (.forallE αT (.forallE αT.lift (.sort .zero))) →
      (GenLR t true ht.closed U Γ₀).DefEq rT rT (.forallE αT (.forallE αT.lift (.sort .zero))) p2 d2 →
      QuotLE natOn ((ρ.push p1.T).push p2.T) d3.T (.sort v) → p3.HasType d3 →
      Der t U Γ₀ βT βL (.sort v) → Der t U Γ₀ βT βR (.sort v) →
      (GenLR t true ht.closed U Γ₀).DefEq βT βT (.sort v) p3 d3 →
      QuotLE natOn (((ρ.push p1.T).push p2.T).push p3.T) d4.T (.forallE (.bvar 2) (.bvar 1)) → p4.HasType d4 →
      Der t U Γ₀ fT fL (.forallE αT βT.lift) → Der t U Γ₀ fT fR (.forallE αT βT.lift) →
      (GenLR t true ht.closed U Γ₀).DefEq fT fL (.forallE αT βT.lift) p4 d4 →
      (GenLR t true ht.closed U Γ₀).DefEq fT fR (.forallE αT βT.lift) p4 d4 →
      QuotLE natOn ((((ρ.push p1.T).push p2.T).push p3.T).push p4.T) m4.T
        (.lam (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
          (.lam (.bvar 4) (.app (.bvar 2) (.bvar 0)))) →
      QuotLE natOn ((((ρ.push p1.T).push p2.T).push p3.T).push p4.T) a4.T
        (.forallE (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
          (.forallE (qt6Dom false u (.bvar 4) (.bvar 3)) (.bvar 3))) →
      m4.HasType a4 →
      (GenLR t true ht.closed U Γ₀).DefEq
        (.app (.app (.app (.app (quotEqnSide cL u v) αL) rL) βL) fL)
        (.app (.app (.app (.app (quotEqnSide cR u v) αR) rR) βR) fR)
        (.forallE (quotLiftInvTy v αT rT βT fT)
          (.forallE (qt6Dom false u αT.lift rT.lift) (βT.liftN 2))) m4 a4 := by
    intro k1 k2 k3 k4 d1 p1 d2 p2 d3 p3 d4 p4 m4 a4 cL cR αT αL αR rT rL rR βT βL βR fT fL fR
      hd1 hp1 hαL hαR hLR_αT hd2 hp2 hrL hrR hLR_rT hd3 hp3 hβL hβR hLR_βT hd4 hp4 hfL hfR hLR_fL hLR_fR hm4 ha4 hmem4
    have hαT := hαL.left; have hrT := hrL.left; have hβT := hβL.left; have hfT := hfL.left
    have hB4 : Der t U (.cdecl (quotLiftInvTy v αT rT βT fT) :: Γ₀)
        (.forallE (qt6Dom false u αT.lift rT.lift) (βT.liftN 2))
        (.forallE (qt6Dom false u αT.lift rT.lift) (βT.liftN 2))
        (.sort (qt6Sort false u v)) := by
      let d : LocalDecl := .cdecl (quotLiftInvTy v αT rT βT fT)
      have hαw : Der t U (d :: Γ₀) αT.lift αT.lift (.sort u) := by simpa [Expr.lift, Expr.liftN] using hαT.weak ht.closed d
      have hrw : Der t U (d :: Γ₀) rT.lift rT.lift (.forallE αT.lift (.forallE αT.lift.lift (.sort .zero))) := by
        simpa [Expr.lift, Expr.liftN, lift_liftN11] using hrT.weak ht.closed d
      have hβw : Der t U (d :: Γ₀) βT.lift βT.lift (.sort v) := by simpa [Expr.lift, Expr.liftN] using hβT.weak ht.closed d
      simpa [Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using qt6_form ht false hu hαw hrw hβw
    have hd2_w : QuotLE natOn ((((ρ.push p1.T).push p2.T).push p3.T).push p4.T) d2.T
        (.forallE (.bvar 3) (.forallE (.bvar 4) (.sort .zero))) := by
      simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using ((hd2.weak (x := p2.T)).weak (x := p3.T)).weak (x := p4.T)
    refine defEq_lam_step (quotLiftInvTy_congr ht hv hαT hrT hβT hfT) hB4 ha4 hmem4
      (fun hd5 htd5 => tyDefEq_quotInvTy ht hv hαT hrT hβT hfT hp1 (LE_InterpWith.sort_le hd1) hLR_αT
        hp2 hd2_w hLR_rT (fun h => LE_InterpWith.bvar_iff.1 h) (fun h => LE_InterpWith.bvar_iff.1 h) hd5 htd5)
      (fun _ _ _ _ hc5 htc5 => by
        have hinst_dom : ∀ (x : Expr), (qt6Dom false u αT.lift rT.lift).inst x = qt6Dom false u αT rT := fun x => by
          simp [qt6Dom, Expr.inst_lift_self]
        have hinst_b : ∀ (x : Expr), (βT.liftN 2).inst x 1 = βT.lift := fun x => by
          simpa [Expr.lift] using inst_liftN_succ_self βT x 1
        simpa [Expr.inst, hinst_dom, hinst_b] using
          tyDefEq_qt6 ht false hu hαT hrT hβT hp1 (LE_InterpWith.sort_le hd1) hLR_αT
            hp3 (LE_InterpWith.sort_le hd3) hLR_βT
            (fun h => LE_InterpWith.bvar_iff.1 h) (fun h => LE_InterpWith.bvar_iff.1 h) hc5 htc5)
      (fun {k5 d5 p5 g5 hnz5 f5 h₁ h₂} heq5 _ _ hh _ hf5 hgp5 => by
        have hm5 := lamStep (heq5 ▸ hm4) (p := p5)
        have hinst_qt6 : (Expr.forallE (qt6Dom false u αT.lift rT.lift) (βT.liftN 2)).inst h₁ =
            Expr.forallE (qt6Dom false u αT rT) βT.lift := by
          simp [qt6Dom, Expr.inst, Expr.lift, Expr.liftN_zero, inst_liftN_succ_self]
        have hh1L := Derives.defeqDF (quotLiftInvTy_congr ht hv hαT hrT hβT hfL) hh.left
        have hh2L := Derives.defeqDF (quotLiftInvTy_congr ht hv hαT hrT hβT hfL) hh.right
        have hh1R := Derives.defeqDF (quotLiftInvTy_congr ht hv hαT hrT hβT hfR) hh.left
        have hh2R := Derives.defeqDF (quotLiftInvTy_congr ht hv hαT hrT hβT hfR) hh.right
        rw [hinst_qt6]
        exact ⟨step5 hd1 hp1 hαL hαL hLR_αT hrL hrL hd3 hp3 hβL hβL hLR_βT hd4 hp4 hfL hfL hLR_fL hLR_fL hh1L hh2L hm5 hf5 hgp5,
          step5 hd1 hp1 hαR hαR hLR_αT hrR hrR hd3 hp3 hβR hβR hLR_βT hd4 hp4 hfR hfR hLR_fR hLR_fR hh1R hh2R hm5 hf5 hgp5⟩)
      (fun {k5 d5 p5 g5 hnz5 f5 h₁} heq5 _ _ hh _ hf5 hgp5 => by
        have hm5 := lamStep (heq5 ▸ hm4) (p := p5)
        have hinst_qt6 : (Expr.forallE (qt6Dom false u αT.lift rT.lift) (βT.liftN 2)).inst h₁ =
            Expr.forallE (qt6Dom false u αT rT) βT.lift := by
          simp [qt6Dom, Expr.inst, Expr.lift, Expr.liftN_zero, inst_liftN_succ_self]
        have hh1L := Derives.defeqDF (quotLiftInvTy_congr ht hv hαT hrT hβT hfL) hh
        have hh1R := Derives.defeqDF (quotLiftInvTy_congr ht hv hαT hrT hβT hfR) hh
        rw [hinst_qt6]
        exact step5 hd1 hp1 hαL hαR hLR_αT hrL hrR hd3 hp3 hβL hβR hLR_βT hd4 hp4 hfL hfR hLR_fL hLR_fR hh1L hh1R hm5 hf5 hgp5)
  -- Step 3 (binder 4: `f : αT → βT`)
  have step3 : ∀ {k1 k2 k3 : Nat} {d1 p1 : WShape k1} {d2 p2 : WShape k2} {d3 p3 m3 a3 : WShape k3}
      {cL cR : Bool} {αT αL αR rT rL rR βT βL βR : Expr},
      QuotLE natOn ρ d1.T (.sort u) → p1.HasType d1 →
      Der t U Γ₀ αT αL (.sort u) → Der t U Γ₀ αT αR (.sort u) →
      (GenLR t true ht.closed U Γ₀).DefEq αT αT (.sort u) p1 d1 →
      QuotLE natOn (ρ.push p1.T) d2.T (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) → p2.HasType d2 →
      Der t U Γ₀ rT rL (.forallE αT (.forallE αT.lift (.sort .zero))) →
      Der t U Γ₀ rT rR (.forallE αT (.forallE αT.lift (.sort .zero))) →
      (GenLR t true ht.closed U Γ₀).DefEq rT rT (.forallE αT (.forallE αT.lift (.sort .zero))) p2 d2 →
      QuotLE natOn ((ρ.push p1.T).push p2.T) d3.T (.sort v) → p3.HasType d3 →
      Der t U Γ₀ βT βL (.sort v) → Der t U Γ₀ βT βR (.sort v) →
      (GenLR t true ht.closed U Γ₀).DefEq βT βT (.sort v) p3 d3 →
      QuotLE natOn (((ρ.push p1.T).push p2.T).push p3.T) m3.T
        (.lam (.forallE (.bvar 2) (.bvar 1))
          (.lam (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.lam (.bvar 4) (.app (.bvar 2) (.bvar 0))))) →
      QuotLE natOn (((ρ.push p1.T).push p2.T).push p3.T) a3.T
        (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom false u (.bvar 4) (.bvar 3)) (.bvar 3)))) →
      m3.HasType a3 →
      (GenLR t true ht.closed U Γ₀).DefEq
        (.app (.app (.app (quotEqnSide cL u v) αL) rL) βL)
        (.app (.app (.app (quotEqnSide cR u v) αR) rR) βR)
        (.forallE (.forallE αT βT.lift)
          (.forallE (quotLiftInvTy v αT.lift rT.lift βT.lift (.bvar 0))
            (.forallE (qt6Dom false u (αT.liftN 2) (rT.liftN 2)) (βT.liftN 3)))) m3 a3 := by
    intro k1 k2 k3 d1 p1 d2 p2 d3 p3 m3 a3 cL cR αT αL αR rT rL rR βT βL βR
      hd1 hp1 hαL hαR hLR_αT hd2 hp2 hrL hrR hLR_rT hd3 hp3 hβL hβR hLR_βT hm3 ha3 hmem3
    have hαT := hαL.left; have hrT := hrL.left; have hβT := hβL.left
    have hArr : Der t U Γ₀ (.forallE αT βT.lift) (.forallE αT βT.lift) (.sort (.imax u v)) :=
      Derives.forallEDF hαT (by simpa [Expr.lift, Expr.liftN] using hβT.weak ht.closed _)
    have hB3 : Der t U (.cdecl (.forallE αT βT.lift) :: Γ₀)
        (.forallE (quotLiftInvTy v αT.lift rT.lift βT.lift (.bvar 0))
          (.forallE (qt6Dom false u (αT.liftN 2) (rT.liftN 2)) (βT.liftN 3)))
        (.forallE (quotLiftInvTy v αT.lift rT.lift βT.lift (.bvar 0))
          (.forallE (qt6Dom false u (αT.liftN 2) (rT.liftN 2)) (βT.liftN 3)))
        (.sort (qt5Sort false u v)) := by
      let d : LocalDecl := .cdecl (.forallE αT βT.lift)
      have hαw : Der t U (d :: Γ₀) αT.lift αT.lift (.sort u) := by simpa [Expr.lift, Expr.liftN] using hαT.weak ht.closed d
      have hrw : Der t U (d :: Γ₀) rT.lift rT.lift (.forallE αT.lift (.forallE αT.lift.lift (.sort .zero))) := by
        simpa [Expr.lift, Expr.liftN, lift_liftN11] using hrT.weak ht.closed d
      have hβw : Der t U (d :: Γ₀) βT.lift βT.lift (.sort v) := by simpa [Expr.lift, Expr.liftN] using hβT.weak ht.closed d
      have hfw : Der t U (d :: Γ₀) (.bvar 0) (.bvar 0) (.forallE αT.lift βT.lift.lift) := by
        simpa [d, Expr.lift, Expr.liftN, lift_liftN11] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := d :: Γ₀) .zeroC)
      simpa [Expr.lift, Expr.liftN, Expr.liftN_liftN_merge] using qt5_form ht false hu hv hαw hrw hβw hfw
    have hinst4 : ∀ (F : Expr),
        (Expr.forallE (quotLiftInvTy v αT.lift rT.lift βT.lift (.bvar 0))
          (.forallE (qt6Dom false u (αT.liftN 2) (rT.liftN 2)) (βT.liftN 3))).inst F =
        Expr.forallE (quotLiftInvTy v αT rT βT F)
          (.forallE (qt6Dom false u αT.lift rT.lift) (βT.liftN 2)) := fun F => by
      simp [qt6Dom, quotLiftInvTy, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.liftN_zero,
        Expr.liftN_liftN_merge, inst_liftN_succ_self]
    refine defEq_lam_step hArr hB3 ha3 hmem3
      (fun hd4 htd4 => GenLR.tyDefEq_forallE hαT (by simpa [Expr.lift, Expr.liftN] using hβT.weak ht.closed _)
        hαT (by simpa [Expr.lift, Expr.liftN] using hβT.weak ht.closed _) .same .same hd4 htd4
        (fun hd' htd' => tyDefEq_of_sort_rebound ht.closed hp1 (LE_InterpWith.sort_le hd1)
          (LE_InterpWith.bvar_iff.1 hd') htd' hLR_αT)
        (fun _ _ _ _ hc' htc' => by
          have h := tyDefEq_of_sort_rebound ht.closed hp3 (LE_InterpWith.sort_le hd3)
            (LE_InterpWith.bvar_iff.1 hc') htc' hLR_βT
          refine ⟨?_, ?_, ?_⟩ <;> simpa [Expr.inst_lift_self] using h))
      (fun {k4 d4 p4 c4 f₁ f₂} _ _ hf _ hc4 htc4 => by
        have hd2_w : QuotLE natOn ((((ρ.push p1.T).push p2.T).push p3.T).push p4.T) d2.T
            (.forallE (.bvar 3) (.forallE (.bvar 4) (.sort .zero))) := by
          simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using ((hd2.weak (x := p2.T)).weak (x := p3.T)).weak (x := p4.T)
        rw [hinst4, hinst4]
        exact tyDefEq_qt5 ht false hu hv hαT hrT hβT hf hp1 (LE_InterpWith.sort_le hd1) hLR_αT
          hp2 hd2_w hLR_rT hp3 (LE_InterpWith.sort_le hd3) hLR_βT
          (fun h => LE_InterpWith.bvar_iff.1 h) (fun h => LE_InterpWith.bvar_iff.1 h)
          (fun h => LE_InterpWith.bvar_iff.1 h) hc4 htc4)
      (fun {k4 d4 p4 g4 hnz4 f4 f₁ f₂} heq4 hd4 hp4 hf hLR_f hf4 hgp4 => by
        have hm4 := lamStep (heq4 ▸ hm3) (p := p4)
        rw [hinst4]
        exact ⟨step4 hd1 hp1 hαL hαL hLR_αT hd2 hp2 hrL hrL hLR_rT hd3 hp3 hβL hβL hLR_βT
            hd4 hp4 hf.left hf ((GenLR t true ht.closed U Γ₀).left hLR_f) hLR_f hm4 hf4 hgp4,
          step4 hd1 hp1 hαR hαR hLR_αT hd2 hp2 hrR hrR hLR_rT hd3 hp3 hβR hβR hLR_βT
            hd4 hp4 hf.left hf ((GenLR t true ht.closed U Γ₀).left hLR_f) hLR_f hm4 hf4 hgp4⟩)
      (fun {k4 d4 p4 g4 hnz4 f4 f₁} heq4 hd4 hp4 hf hLR_f hf4 hgp4 => by
        have hm4 := lamStep (heq4 ▸ hm3) (p := p4)
        rw [hinst4]
        exact step4 hd1 hp1 hαL hαR hLR_αT hd2 hp2 hrL hrR hLR_rT hd3 hp3 hβL hβR hLR_βT
          hd4 hp4 hf hf hLR_f hLR_f hm4 hf4 hgp4)
  -- Step 2 (binder 3: `β : Sort v`)
  have step2 : ∀ {k1 k2 : Nat} {d1 p1 : WShape k1} {d2 p2 m2 a2 : WShape k2}
      {cL cR : Bool} {αT αL αR rT rL rR : Expr},
      QuotLE natOn ρ d1.T (.sort u) → p1.HasType d1 →
      Der t U Γ₀ αT αL (.sort u) → Der t U Γ₀ αT αR (.sort u) →
      (GenLR t true ht.closed U Γ₀).DefEq αT αT (.sort u) p1 d1 →
      QuotLE natOn (ρ.push p1.T) d2.T (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) → p2.HasType d2 →
      Der t U Γ₀ rT rL (.forallE αT (.forallE αT.lift (.sort .zero))) →
      Der t U Γ₀ rT rR (.forallE αT (.forallE αT.lift (.sort .zero))) →
      (GenLR t true ht.closed U Γ₀).DefEq rT rT (.forallE αT (.forallE αT.lift (.sort .zero))) p2 d2 →
      QuotLE natOn ((ρ.push p1.T).push p2.T) m2.T
        (.lam (.sort v) (.lam (.forallE (.bvar 2) (.bvar 1))
          (.lam (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.lam (.bvar 4) (.app (.bvar 2) (.bvar 0)))))) →
      QuotLE natOn ((ρ.push p1.T).push p2.T) a2.T
        (.forallE (.sort v) (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom false u (.bvar 4) (.bvar 3)) (.bvar 3))))) →
      m2.HasType a2 →
      (GenLR t true ht.closed U Γ₀).DefEq
        (.app (.app (quotEqnSide cL u v) αL) rL)
        (.app (.app (quotEqnSide cR u v) αR) rR)
        (.forallE (.sort v) (.forallE (.forallE αT.lift (.bvar 1))
          (.forallE (quotLiftInvTy v (αT.liftN 2) (rT.liftN 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom false u (αT.liftN 3) (rT.liftN 3)) (.bvar 3))))) m2 a2 := by
    intro k1 k2 d1 p1 d2 p2 m2 a2 cL cR αT αL αR rT rL rR
      hd1 hp1 hαL hαR hLR_αT hd2 hp2 hrL hrR hLR_rT hm2 ha2 hmem2
    have hαT := hαL.left; have hrT := hrL.left
    have hB2 : Der t U (.cdecl (.sort v) :: Γ₀)
        (.forallE (.forallE αT.lift (.bvar 1))
          (.forallE (quotLiftInvTy v (αT.liftN 2) (rT.liftN 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom false u (αT.liftN 3) (rT.liftN 3)) (.bvar 3))))
        (.forallE (.forallE αT.lift (.bvar 1))
          (.forallE (quotLiftInvTy v (αT.liftN 2) (rT.liftN 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom false u (αT.liftN 3) (rT.liftN 3)) (.bvar 3))))
        (.sort (qt4Sort false u v)) := by
      let d : LocalDecl := .cdecl (.sort v)
      have hαw : Der t U (d :: Γ₀) αT.lift αT.lift (.sort u) := by simpa [Expr.lift, Expr.liftN] using hαT.weak ht.closed d
      have hrw : Der t U (d :: Γ₀) rT.lift rT.lift (.forallE αT.lift (.forallE αT.lift.lift (.sort .zero))) := by
        simpa [Expr.lift, Expr.liftN, lift_liftN11] using hrT.weak ht.closed d
      have hβw : Der t U (d :: Γ₀) (.bvar 0) (.bvar 0) (.sort v) := by
        simpa [d, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := d :: Γ₀) .zeroC)
      simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_liftN_merge] using qt4_form ht false hu hv hαw hrw hβw
    have hinst3 : ∀ (B : Expr),
        (Expr.forallE (.forallE αT.lift (.bvar 1))
          (.forallE (quotLiftInvTy v (αT.liftN 2) (rT.liftN 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom false u (αT.liftN 3) (rT.liftN 3)) (.bvar 3)))).inst B =
        Expr.forallE (.forallE αT B.lift)
          (.forallE (quotLiftInvTy v αT.lift rT.lift B.lift (.bvar 0))
            (.forallE (qt6Dom false u (αT.liftN 2) (rT.liftN 2)) (B.liftN 3))) := fun B => by
      simp [qt6Dom, quotLiftInvTy, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN,
        Expr.liftN_zero, Expr.liftN_liftN_merge, inst_liftN_succ_self]
    refine defEq_lam_step (Derives.sortDF hv hv rfl) hB2 ha2 hmem2
      (fun hd htd => GenLR.tyDefEq_sort rfl hd htd)
      (fun {k3 d3 p3 c3 β₁ β₂} hd3 hp3 hβ hLR_β hc3 htc3 => by
        have hd2_w : QuotLE natOn (((ρ.push p1.T).push p2.T).push p3.T) d2.T
            (.forallE (.bvar 2) (.forallE (.bvar 3) (.sort .zero))) := by
          simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using (hd2.weak (x := p2.T)).weak (x := p3.T)
        rw [hinst3, hinst3]
        exact tyDefEq_qt4 ht false hu hv hαT hrT hβ hp1 (LE_InterpWith.sort_le hd1) hLR_αT
          hp2 hd2_w hLR_rT hp3 (LE_InterpWith.sort_le hd3) hLR_β
          (fun h => LE_InterpWith.bvar_iff.1 h) (fun h => LE_InterpWith.bvar_iff.1 h)
          (fun h => LE_InterpWith.bvar_iff.1 h) hc3 htc3)
      (fun {k3 d3 p3 g3 hnz3 f3 β₁ β₂} heq3 hd3 hp3 hβ hLR_β hf3 hgp3 => by
        have hm3 := lamStep (heq3 ▸ hm2) (p := p3)
        rw [hinst3]
        exact ⟨step3 hd1 hp1 hαL hαL hLR_αT hd2 hp2 hrL hrL hLR_rT hd3 hp3 hβ.left hβ
            ((GenLR t true ht.closed U Γ₀).left hLR_β) hm3 hf3 hgp3,
          step3 hd1 hp1 hαR hαR hLR_αT hd2 hp2 hrR hrR hLR_rT hd3 hp3 hβ.left hβ
            ((GenLR t true ht.closed U Γ₀).left hLR_β) hm3 hf3 hgp3⟩)
      (fun {k3 d3 p3 g3 hnz3 f3 β₁} heq3 hd3 hp3 hβ hLR_β hf3 hgp3 => by
        have hm3 := lamStep (heq3 ▸ hm2) (p := p3)
        rw [hinst3]
        exact step3 hd1 hp1 hαL hαR hLR_αT hd2 hp2 hrL hrR hLR_rT hd3 hp3 hβ hβ hLR_β hm3 hf3 hgp3)
  -- Step 1 (binder 2: `r : αT → αT → Prop`)
  have step1 : ∀ {k1 : Nat} {d1 p1 m1 a1 : WShape k1} {cL cR : Bool} {αT αL αR : Expr},
      QuotLE natOn ρ d1.T (.sort u) → p1.HasType d1 →
      Der t U Γ₀ αT αL (.sort u) → Der t U Γ₀ αT αR (.sort u) →
      (GenLR t true ht.closed U Γ₀).DefEq αT αT (.sort u) p1 d1 →
      QuotLE natOn (ρ.push p1.T) m1.T
        (.lam (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
          (.lam (.sort v) (.lam (.forallE (.bvar 2) (.bvar 1))
            (.lam (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
              (.lam (.bvar 4) (.app (.bvar 2) (.bvar 0))))))) →
      QuotLE natOn (ρ.push p1.T) a1.T
        (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
          (.forallE (.sort v) (.forallE (.forallE (.bvar 2) (.bvar 1))
            (.forallE (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
              (.forallE (qt6Dom false u (.bvar 4) (.bvar 3)) (.bvar 3)))))) →
      m1.HasType a1 →
      (GenLR t true ht.closed U Γ₀).DefEq
        (.app (quotEqnSide cL u v) αL) (.app (quotEqnSide cR u v) αR)
        (.forallE (.forallE αT (.forallE αT.lift (.sort .zero)))
          (.forallE (.sort v) (.forallE (.forallE (αT.liftN 2) (.bvar 1))
            (.forallE (quotLiftInvTy v (αT.liftN 3) (.bvar 2) (.bvar 1) (.bvar 0))
              (.forallE (qt6Dom false u (αT.liftN 4) (.bvar 3)) (.bvar 3)))))) m1 a1 := by
    intro k1 d1 p1 m1 a1 cL cR αT αL αR hd1 hp1 hαL hαR hLR_αT hm1 ha1 hmem1
    have hαT := hαL.left
    have hB1 : Der t U (.cdecl (.forallE αT (.forallE αT.lift (.sort .zero))) :: Γ₀)
        (.forallE (.sort v) (.forallE (.forallE (αT.liftN 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (αT.liftN 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom false u (αT.liftN 4) (.bvar 3)) (.bvar 3)))))
        (.forallE (.sort v) (.forallE (.forallE (αT.liftN 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (αT.liftN 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom false u (αT.liftN 4) (.bvar 3)) (.bvar 3)))))
        (.sort (qt3Sort false u v)) := by
      let d : LocalDecl := .cdecl (.forallE αT (.forallE αT.lift (.sort .zero)))
      have hαw : Der t U (d :: Γ₀) αT.lift αT.lift (.sort u) := by simpa [Expr.lift, Expr.liftN] using hαT.weak ht.closed d
      have hrw : Der t U (d :: Γ₀) (.bvar 0) (.bvar 0) (.forallE αT.lift (.forallE αT.lift.lift (.sort .zero))) := by
        simpa [d, Expr.lift, Expr.liftN, lift_liftN11] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := d :: Γ₀) .zeroC)
      simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_liftN_merge] using qt3_form ht false hu hv hαw hrw
    have hinst2 : ∀ (R : Expr),
        (Expr.forallE (.sort v) (.forallE (.forallE (αT.liftN 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (αT.liftN 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom false u (αT.liftN 4) (.bvar 3)) (.bvar 3))))).inst R =
        Expr.forallE (.sort v) (.forallE (.forallE αT.lift (.bvar 1))
          (.forallE (quotLiftInvTy v (αT.liftN 2) (R.liftN 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom false u (αT.liftN 3) (R.liftN 3)) (.bvar 3)))) := fun R => by
      simp [qt6Dom, quotLiftInvTy, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN,
        Expr.liftN_liftN_merge, inst_liftN_succ_self]
    refine defEq_lam_step (Der.relType ht.closed hαT) hB1 ha1 hmem1
      (fun hd2 htd2 => tyDefEq_relType hαT hp1 (LE_InterpWith.sort_le hd1) hLR_αT
        (fun h => LE_InterpWith.bvar_iff.1 h) hd2 htd2)
      (fun {k2 d2 p2 c2 r₁ r₂} hd2 hp2 hr hLR_r hc2 htc2 => by
        have hd2_w : QuotLE natOn ((ρ.push p1.T).push p2.T) d2.T
            (.forallE (.bvar 1) (.forallE (.bvar 2) (.sort .zero))) := by
          simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using hd2.weak (x := p2.T)
        rw [hinst2, hinst2]
        exact tyDefEq_qt3 ht false hu hv hαT hr hp1 (LE_InterpWith.sort_le hd1) hLR_αT
          hp2 hd2_w hLR_r (fun h => LE_InterpWith.bvar_iff.1 h)
          (fun h => LE_InterpWith.bvar_iff.1 h) hc2 htc2)
      (fun {k2 d2 p2 g2 hnz2 f2 r₁ r₂} heq2 hd2 hp2 hr hLR_r hf2 hgp2 => by
        have hm2 := lamStep (heq2 ▸ hm1) (p := p2)
        rw [hinst2]
        exact ⟨step2 hd1 hp1 hαL hαL hLR_αT hd2 hp2 hr.left hr
            ((GenLR t true ht.closed U Γ₀).left hLR_r) hm2 hf2 hgp2,
          step2 hd1 hp1 hαR hαR hLR_αT hd2 hp2 hr.left hr
            ((GenLR t true ht.closed U Γ₀).left hLR_r) hm2 hf2 hgp2⟩)
      (fun {k2 d2 p2 g2 hnz2 f2 r₁} heq2 hd2 hp2 hr hLR_r hf2 hgp2 => by
        have hm2 := lamStep (heq2 ▸ hm1) (p := p2)
        rw [hinst2]
        exact step2 hd1 hp1 hαL hαR hLR_αT hd2 hp2 hr hr hLR_r hm2 hf2 hgp2)
  -- Outer binder (binder 1: `α : Sort u`)
  have hB0 : Der t U (.cdecl (.sort u) :: Γ₀)
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.sort v) (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom false u (.bvar 4) (.bvar 3)) (.bvar 3))))))
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.sort v) (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom false u (.bvar 4) (.bvar 3)) (.bvar 3))))))
      (.sort (qt2Sort false u v)) := by
    have hα0 : Der t U (.cdecl (.sort u) :: Γ₀) (.bvar 0) (.bvar 0) (.sort u) := by
      simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl (.sort u) :: Γ₀) .zeroC)
    simpa [Expr.lift, Expr.liftN, Expr.liftN_bvar] using qt2_form ht false hu hv hα0
  have hinst1 : ∀ (X : Expr),
      (Expr.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.sort v) (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom false u (.bvar 4) (.bvar 3)) (.bvar 3)))))).inst X =
      Expr.forallE (.forallE X (.forallE X.lift (.sort .zero)))
        (.forallE (.sort v) (.forallE (.forallE (X.liftN 2) (.bvar 1))
          (.forallE (quotLiftInvTy v (X.liftN 3) (.bvar 2) (.bvar 1) (.bvar 0))
            (.forallE (qt6Dom false u (X.liftN 4) (.bvar 3)) (.bvar 3))))) := fun X => by
    simp [qt6Dom, quotLiftInvTy, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN,
      Expr.liftN_zero, Expr.liftN_liftN_merge]
  refine defEq_lam_step (Derives.sortDF hu hu rfl) hB0 hA hmem
    (fun hd htd => GenLR.tyDefEq_sort rfl hd htd)
    (fun {k1 d1 p1 c1 α₁ α₂} hd1 hp1 hα hLR_α hc1 htc1 => by
      rw [hinst1, hinst1]
      exact tyDefEq_qt2 ht false hu hv hα hp1 (LE_InterpWith.sort_le hd1) hLR_α
        (fun h => LE_InterpWith.bvar_iff.1 h) hc1 htc1)
    (fun {k1 d1 p1 g1 hnz1 f1 α₁ α₂} heq1 hd1 hp1 hα hLR_α hf1 hgp1 => by
      have hm1 := lamStep (heq1 ▸ hMrhs) (p := p1)
      rw [hinst1]
      exact ⟨step1 hd1 hp1 hα.left hα ((GenLR t true ht.closed U Γ₀).left hLR_α) hm1 hf1 hgp1,
        step1 hd1 hp1 hα.left hα ((GenLR t true ht.closed U Γ₀).left hLR_α) hm1 hf1 hgp1⟩)
    (fun {k1 d1 p1 g1 hnz1 f1 α₁} heq1 hd1 hp1 hα hLR_α hf1 hgp1 => by
      have hm1 := lamStep (heq1 ▸ hMrhs) (p := p1)
      rw [hinst1]
      exact step1 hd1 hp1 hα hα hLR_α hm1 hf1 hgp1)

end QuotClosedAdequacy

/-! ## 4. Rank-stratified adequacy and public pure-`Spec` conversion inversion exports -/

/-- Helper: closed adequacy for the 4 quotient constants and `quotEqn` in any `QuotStructTheory`. -/
private theorem quotStruct_quotConst_adequate {natOn : Bool} {t : Theory} (ht : QuotStructTheory natOn t)
    {U : Nat} {Γ₀ Γ' : List LocalDecl} {c : Name} {ci : ConstInfo} {ls₁ ls₂ : List VLevel}
    (hit_t : t.visible.lookup c = some ci)
    (wfls₁ : ∀ l ∈ ls₁, l.WF U) (wfls₂ : ∀ l ∈ ls₂, l.WF U)
    (len : ls₁.length = ci.uvars) (heq : List.Forall₂ (· ≈ ·) ls₁ ls₂)
    (hq : c = quotName ∨ c = quotMkName ∨ c = quotLiftName ∨ c = quotIndName) :
    let _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
    GenLR.DerAdequate (QuotConst natOn) true t U Γ₀ Γ' (.const c ls₁) (.const c ls₂) (ci.type.instL ls₁) := by
  have _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  have hcl : (ci.type.instL ls₁).ClosedN 0 := (ht.closed.type_closed hit_t).instL ls₁
  have hstrip_ty : stripExpr Γ' (ci.type.instL ls₁) = zetaErase (ci.type.instL ls₁) := stripExpr_closed hcl
  have hesubst_ty : ∀ σ : Subst, esubst σ (ci.type.instL ls₁) = ci.type.instL ls₁ :=
    fun σ => closedN_esubst_zero hcl σ
  rcases hq with rfl | rfl | rfl | rfl
  · have hci := Option.some.inj (hit_t.symm.trans ht.lookup_quot); subst hci
    dsimp only [ConstInfo.type, ConstInfo.uvars] at hcl hstrip_ty hesubst_ty len ⊢
    match ls₁, ls₂ with
    | [u₁], [u₂] =>
      have hu₁ := wfls₁ u₁ List.mem_cons_self
      have hu₂ := wfls₂ u₂ List.mem_cons_self
      have hu := (List.forall₂_cons.1 heq).1
      have hsr : stripExpr Γ' ((Revision.quotientType .v438).instL [u₁]) = (Revision.quotientType .v438).instL [u₁] := by
        rw [hstrip_ty]; unfold Revision.quotientType; rfl
      refine ⟨fun {ρ _ m _} hM hA hmem => ?_,
        by intro _ _ _ hA hta _ _ _; rw [hsr] at hA; rw [hesubst_ty, hesubst_ty]; exact tyDefEq_quotType ht hu₁ hA hta⟩
      rw [stripExpr_const] at hM; rw [hsr] at hA
      have hM₂ : QuotLE natOn ρ m.T (.const quotName [u₂]) := by
        cases hM with
        | bot hb => exact .bot hb
        | const hc => exact .const ((QuotConst.quot_iff (Or.inl rfl)).2
            ((QuotExtra.quot_congr hu).1 ((QuotConst.quot_iff (Or.inl rfl)).1 hc)))
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · simp only [esubst, hesubst_ty]
        exact ⟨defEq_quot ht hu₁ hu₁ hu₁ rfl rfl hM hA hmem,
          defEq_quot ht hu₁ hu₂ hu₂ hu.symm hu.symm hM₂ hA hmem⟩
      · simp only [esubst, hesubst_ty]
        exact defEq_quot ht hu₁ hu₁ hu₂ rfl hu.symm hM hA hmem
    | [], _ | _ :: _ :: _, _ => cases len
    | [_], [] => cases heq
    | [_], _ :: _ :: _ => cases heq with | cons _ h' => cases h'
  · have hci := Option.some.inj (hit_t.symm.trans ht.lookup_quotMk); subst hci
    dsimp only [ConstInfo.type, ConstInfo.uvars] at hcl hstrip_ty hesubst_ty len ⊢
    match ls₁, ls₂ with
    | [u₁], [u₂] =>
      have hu₁ := wfls₁ u₁ List.mem_cons_self
      have hu₂ := wfls₂ u₂ List.mem_cons_self
      have hu := (List.forall₂_cons.1 heq).1
      have hsr : stripExpr Γ' (canonicalQuotMkType.instL [u₁]) = canonicalQuotMkType.instL [u₁] := by
        rw [hstrip_ty]; unfold canonicalQuotMkType; rfl
      refine ⟨fun {ρ _ m _} hM hA hmem => ?_,
        by intro _ _ _ hA hta _ _ _; rw [hsr] at hA; rw [hesubst_ty, hesubst_ty]; exact tyDefEq_quotMkType ht hu₁ hA hta⟩
      rw [stripExpr_const] at hM; rw [hsr] at hA
      have hM₂ : QuotLE natOn ρ m.T (.const quotMkName [u₂]) := by
        cases hM with
        | bot hb => exact .bot hb
        | const hc => exact .const ((QuotConst.quot_iff (Or.inr (Or.inl rfl))).2
            ((QuotExtra.quotMk_congr hu).1 ((QuotConst.quot_iff (Or.inr (Or.inl rfl))).1 hc)))
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · simp only [esubst, hesubst_ty]
        exact ⟨defEq_quotMk ht hu₁ hu₁ hu₁ rfl rfl hM hA hmem,
          defEq_quotMk ht hu₁ hu₂ hu₂ hu.symm hu.symm hM₂ hA hmem⟩
      · simp only [esubst, hesubst_ty]
        exact defEq_quotMk ht hu₁ hu₁ hu₂ rfl hu.symm hM hA hmem
    | [], _ | _ :: _ :: _, _ => cases len
    | [_], [] => cases heq
    | [_], _ :: _ :: _ => cases heq with | cons _ h' => cases h'
  · have hci := Option.some.inj (hit_t.symm.trans ht.lookup_quotLift); subst hci
    dsimp only [ConstInfo.type, ConstInfo.uvars] at hcl hstrip_ty hesubst_ty len ⊢
    match ls₁, ls₂ with
    | [u₁, v₁], [u₂, v₂] =>
      have hu₁ := wfls₁ u₁ List.mem_cons_self
      have hv₁ := wfls₁ v₁ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hu₂ := wfls₂ u₂ List.mem_cons_self
      have hv₂ := wfls₂ v₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hu := (List.forall₂_cons.1 heq).1
      have hv := (List.forall₂_cons.1 (List.forall₂_cons.1 heq).2).1
      have hsr : stripExpr Γ' (canonicalQuotLiftType.instL [u₁, v₁]) = canonicalQuotLiftType.instL [u₁, v₁] := by
        rw [hstrip_ty]; unfold canonicalQuotLiftType; rfl
      refine ⟨fun {ρ _ m _} hM hA hmem => ?_,
        by intro _ _ _ hA hta _ _ _; rw [hsr] at hA; rw [hesubst_ty, hesubst_ty]; exact tyDefEq_quotLiftType ht hu₁ hv₁ hA hta⟩
      rw [stripExpr_const] at hM; rw [hsr] at hA
      have hM₂ : QuotLE natOn ρ m.T (.const quotLiftName [u₂, v₂]) := by
        cases hM with
        | bot hb => exact .bot hb
        | const hc => exact .const ((QuotConst.quot_iff (Or.inr (Or.inr rfl))).2
            ((QuotExtra.quotLift_congr hu hv).1 ((QuotConst.quot_iff (Or.inr (Or.inr rfl))).1 hc)))
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · simp only [esubst, hesubst_ty]
        exact ⟨defEq_quotLift ht hu₁ hv₁ hu₁ hv₁ hu₁ hv₁ rfl rfl rfl rfl hM hA hmem,
          defEq_quotLift ht hu₁ hv₁ hu₂ hv₂ hu₂ hv₂ hu.symm hv.symm hu.symm hv.symm hM₂ hA hmem⟩
      · simp only [esubst, hesubst_ty]
        exact defEq_quotLift ht hu₁ hv₁ hu₁ hv₁ hu₂ hv₂ rfl rfl hu.symm hv.symm hM hA hmem
    | [], _ | [_], _ | _ :: _ :: _ :: _, _ => cases len
    | [_, _], [] => cases heq
    | [_, _], [_] => cases heq with | cons _ h' => cases h'
    | [_, _], _ :: _ :: _ :: _ => cases heq with | cons _ h' => cases h' with | cons _ h'' => cases h''
  · have hci := Option.some.inj (hit_t.symm.trans ht.lookup_quotInd); subst hci
    dsimp only [ConstInfo.type, ConstInfo.uvars] at hcl hstrip_ty hesubst_ty len ⊢
    match ls₁ with
    | [u₁] =>
      have hu₁ := wfls₁ u₁ List.mem_cons_self
      have hsr : stripExpr [] (canonicalQuotIndType.instL [u₁]) = canonicalQuotIndType.instL [u₁] := by
        rw [stripExpr_closed hcl]; unfold canonicalQuotIndType; rfl
      refine GenLR.derAdequate_const_bot hcl (fun {m} hc => ?_) (fun {ρ n a} hA hta σ σ' _ => ?_)
      · have hnq : quotIndName ≠ quotName ∧ quotIndName ≠ quotMkName ∧ quotIndName ≠ quotLiftName := by
          simp [quotIndName, quotName, quotMkName, quotLiftName]
        cases natOn with
        | false => exact (QuotExtra.rejects_nonQuot hnq.1 hnq.2.1 hnq.2.2 hc).elim
        | true =>
          rcases hc with hn | hq
          · generalize hcn : quotIndName = cn at hn
            cases hn with
            | natRec _ _ _ _ => exact absurd hcn (by simp [quotIndName, natRecName, Lean4Lean.recName])
          · exact (QuotExtra.rejects_nonQuot hnq.1 hnq.2.1 hnq.2.2 hq).elim
      · rw [hsr] at hA
        rw [closedN_esubst_zero hcl σ, closedN_esubst_zero hcl σ']
        exact tyDefEq_quotIndType ht hu₁ hA hta
    | [] | _ :: _ :: _ => cases len

/-- Helper: closed adequacy for `quotEqn` in any `QuotStructTheory`. -/
private theorem quotStruct_quotEqn_adequate {natOn : Bool} {t : Theory} (ht : QuotStructTheory natOn t)
    {U : Nat} {Γ₀ Γ' : List LocalDecl} {ls : List VLevel}
    (wfls : ∀ l ∈ ls, l.WF U) (len : ls.length = quotEqn.uvars) :
    let _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
    GenLR.DerAdequate (QuotConst natOn) true t U Γ₀ Γ'
      (quotEqn.lhs.instL ls) (quotEqn.rhs.instL ls) (quotEqn.type.instL ls) := by
  have _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  obtain ⟨cl, cr, ct⟩ := ht.closed.eqn_closed ht.quotEqn_active
  match ls with
  | [u, v] =>
    have hu := wfls u List.mem_cons_self
    have hv := wfls v (List.mem_cons_of_mem _ List.mem_cons_self)
    have hsL : stripExpr Γ' (quotEqn.lhs.instL [u, v]) = quotEqn.lhs.instL [u, v] := by
      rw [stripExpr_closed (cl.instL _)]; unfold quotEqn quotTel quotLiftRedex Expr.lamTel; rfl
    have hsT : stripExpr Γ' (quotEqn.type.instL [u, v]) = quotEqn.type.instL [u, v] := by
      rw [stripExpr_closed (ct.instL _)]; unfold quotEqn quotTel Expr.forallTel; rfl
    have heL : ∀ σ, esubst σ (quotEqn.lhs.instL [u, v]) = quotEqn.lhs.instL [u, v] :=
      fun σ => closedN_esubst_zero (cl.instL _) σ
    have heR : ∀ σ, esubst σ (quotEqn.rhs.instL [u, v]) = quotEqn.rhs.instL [u, v] :=
      fun σ => closedN_esubst_zero (cr.instL _) σ
    have heT : ∀ σ, esubst σ (quotEqn.type.instL [u, v]) = quotEqn.type.instL [u, v] :=
      fun σ => closedN_esubst_zero (ct.instL _) σ
    refine ⟨fun hM hA hmem => ?_,
      by intro _ _ _ hA hta _ _ _; rw [hsT] at hA; rw [heT, heT]; exact tyDefEq_quotEqnType ht hu hv hA hta⟩
    rw [hsL] at hM; rw [hsT] at hA
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · rw [heL, heL, heR, heR, heT]
      exact ⟨defEq_quotEqn ht true true hu hv hM hA hmem,
        defEq_quotEqn ht false false hu hv hM hA hmem⟩
    · rw [heL, heR, heT]
      exact defEq_quotEqn ht true false hu hv hM hA hmem
  | [] | [_] | _ :: _ :: _ :: _ => cases len

/-- Rank-stratified adequacy for every `.v438` `QuotStructTheory natOn t`
(both `natOn = false` and `natOn = true`), instantiated from `ShapeLogRelCore`. -/
theorem QuotStructTheory.adequacy {natOn : Bool} {t : Theory} (ht : QuotStructTheory natOn t)
    {U : Nat} {Γ₀ Γ : List LocalDecl} {M N A : Expr}
    (H : Derives t U .safe Γ M N A) :
    let _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
    GenLR.DerAdequate (QuotConst natOn) true t U Γ₀ Γ M N A := by
  have _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  obtain ⟨rank, bound, hbound, hrank, _⟩ := ht.ranked
  cases natOn with
  | false =>
    have go : ∀ (r : Nat) {Γ M N A},
        Derives (belowTheory t rank r) U .safe Γ M N A →
        GenLR.DerAdequate (QuotConst false) true t U Γ₀ Γ M N A := by
      intro r
      induction r using Nat.strongRecOn with
      | ind r ih_rank =>
        intro Γ M N A Hsub
        refine GenLR.adequacy_sub (Const := QuotConst false) (quotOn := true) (t := t)
          (belowTheory_grows t rank r) ?_ ?_ ?_ Hsub
        · intro Γ' c ci ls₁ ls₂ hit hsafe _ wfls₁ wfls₂ len heq
          obtain ⟨hlt, hit_t⟩ := (belowTheory_visible_lookup_iff ht.revision rank r).1 hit
          by_cases hq1 : c = quotName
          · exact quotStruct_quotConst_adequate ht hit_t wfls₁ wfls₂ len heq (Or.inl hq1)
          · by_cases hq2 : c = quotMkName
            · exact quotStruct_quotConst_adequate ht hit_t wfls₁ wfls₂ len heq (Or.inr (Or.inl hq2))
            · by_cases hq3 : c = quotLiftName
              · exact quotStruct_quotConst_adequate ht hit_t wfls₁ wfls₂ len heq (Or.inr (Or.inr (Or.inl hq3)))
              · by_cases hq4 : c = quotIndName
                · exact quotStruct_quotConst_adequate ht hit_t wfls₁ wfls₂ len heq (Or.inr (Or.inr (Or.inr hq4)))
                · obtain ⟨u, hTy⟩ := hrank hit_t hsafe wfls₁ len hq1 hq2 hq3 hq4 (fun h => by cases h)
                  exact GenLR.derAdequate_const_bot ((ht.closed.type_closed hit_t).instL ls₁)
                    (fun hc => (QuotExtra.rejects_nonQuot hq1 hq2 hq3 hc).elim)
                    (GenLR.adequateTy_of_sort (hTy.weakenTheory (belowTheory_grows t rank (rank c)))
                      (ih_rank (rank c) hlt hTy).1)
        · intro Γ' df ls law _ _ _ _ wfls len
          rcases (ht.equations_iff df).1 ((belowTheory_grows t rank r).laws law) with rfl | ⟨h, _⟩
          · exact quotStruct_quotEqn_adequate ht wfls len
          · cases h
        · intro tn indU T nP nI nN allNms ctorNm isRec isRefl uInd m ls hl hc
          exact ht.single_ctor_const_bot ((belowTheory_visible_lookup_iff ht.revision rank r).1 hl).2 hc
    exact go bound (H.weakenTheory (ht.grows_below_bound hbound))
  | true =>
    have _ : HasNatModel (QuotConst true) true t := QuotStructTheory.hasNatModel ht
    have go : ∀ (r : Nat) {Γ M N A},
        Derives (belowTheory t rank r) U .safe Γ M N A →
        GenLR.DerAdequate (QuotConst true) true t U Γ₀ Γ M N A := by
      intro r
      induction r using Nat.strongRecOn with
      | ind r ih_rank =>
        intro Γ M N A Hsub
        refine GenLR.adequacy_sub_nat (Const := QuotConst true) (quotOn := true) (t := t)
          (belowTheory_grows t rank r) ?_ ?_ ?_ Hsub
        · intro Γ' c ci ls₁ ls₂ hit hsafe _ wfls₁ wfls₂ len heq hn1 hn2 hn3 hn4
          obtain ⟨hlt, hit_t⟩ := (belowTheory_visible_lookup_iff ht.revision rank r).1 hit
          by_cases hq1 : c = quotName
          · exact quotStruct_quotConst_adequate ht hit_t wfls₁ wfls₂ len heq (Or.inl hq1)
          · by_cases hq2 : c = quotMkName
            · exact quotStruct_quotConst_adequate ht hit_t wfls₁ wfls₂ len heq (Or.inr (Or.inl hq2))
            · by_cases hq3 : c = quotLiftName
              · exact quotStruct_quotConst_adequate ht hit_t wfls₁ wfls₂ len heq (Or.inr (Or.inr (Or.inl hq3)))
              · by_cases hq4 : c = quotIndName
                · exact quotStruct_quotConst_adequate ht hit_t wfls₁ wfls₂ len heq (Or.inr (Or.inr (Or.inr hq4)))
                · obtain ⟨u, hTy⟩ := hrank hit_t hsafe wfls₁ len hq1 hq2 hq3 hq4 (fun _ => ⟨hn1, hn2, hn3, hn4⟩)
                  exact GenLR.derAdequate_const_bot ((ht.closed.type_closed hit_t).instL ls₁)
                    (fun hc => by
                      rcases hc with hn | hq
                      · generalize hcn : c = cn at hn
                        cases hn with
                        | natConst _ => exact absurd hcn hn1
                        | natZero _ => exact absurd hcn hn2
                        | natSucc _ _ _ => exact absurd hcn hn3
                        | natRec _ _ _ _ => exact absurd hcn hn4
                      · exact (QuotExtra.rejects_nonQuot hq1 hq2 hq3 hq).elim)
                    (GenLR.adequateTy_of_sort (hTy.weakenTheory (belowTheory_grows t rank (rank c)))
                      (ih_rank (rank c) hlt hTy).1)
        · intro Γ' df ls law _ _ _ _ wfls len h1 h2
          rcases (ht.equations_iff df).1 ((belowTheory_grows t rank r).laws law) with rfl | ⟨_, rfl | rfl⟩
          · exact quotStruct_quotEqn_adequate ht wfls len
          · exact absurd rfl h1
          · exact absurd rfl h2
        · intro tn indU T nP nI nN allNms ctorNm isRec isRefl uInd m ls hl hc
          exact ht.single_ctor_const_bot ((belowTheory_visible_lookup_iff ht.revision rank r).1 hl).2 hc
    exact go bound (H.weakenTheory (ht.grows_below_bound hbound))

/-! ### Public pure-`Spec` conversion inversion & disjointness exports -/

/-- Sort inversion for every active `.v438` `QuotStructTheory natOn t`:
convertible sorts in any `InertCtx t U Γ` have equivalent universe levels. -/
public theorem quotStruct_sort_inv {natOn : Bool} {t : Theory} (ht : QuotStructTheory natOn t)
    {U : Nat} {Γ : List LocalDecl} {l m : VLevel}
    (hctx : InertCtx t U Γ) (p : TypePath t U .safe Γ (.sort l) (.sort m)) : l ≈ m := by
  have _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  exact GenLR.sort_inv (Const := QuotConst natOn) (quotOn := true) (t := t)
    (fun h => QuotStructTheory.adequacy ht h) (inertCtx_to_safeCtx hctx) p

/-- Full product inversion (domain and codomain) for every active `.v438` `QuotStructTheory natOn t`
in any `InertCtx t U Γ`. -/
public theorem quotStruct_forallE_inv {natOn : Bool} {t : Theory} (ht : QuotStructTheory natOn t)
    {U : Nat} {Γ : List LocalDecl} {A B C D : Expr}
    (hctx : InertCtx t U Γ) (p : TypePath t U .safe Γ (.forallE A B) (.forallE C D)) :
    TypePath t U .safe Γ A C ∧ TypePath t U .safe (.cdecl A :: Γ) B D := by
  have _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  exact GenLR.forallE_inv (Const := QuotConst natOn) (quotOn := true) (t := t)
    (fun h => QuotStructTheory.adequacy ht h) (inertCtx_to_safeCtx hctx) p

/-- Disjointness of sorts and products for every active `.v438` `QuotStructTheory natOn t`. -/
public theorem quotStruct_sort_forallE_false {natOn : Bool} {t : Theory} (ht : QuotStructTheory natOn t)
    {U : Nat} {Γ : List LocalDecl} {l : VLevel} {A B : Expr} (hctx : InertCtx t U Γ) :
    ¬ TypePath t U .safe Γ (.sort l) (.forallE A B) := by
  have _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  exact GenLR.sort_forallE_false (Const := QuotConst natOn) (quotOn := true) (t := t)
    (fun h => QuotStructTheory.adequacy ht h) (inertCtx_to_safeCtx hctx)

/-- Disjointness of sorts and `Quot.{u} α r` for every active `.v438` `QuotStructTheory natOn t`. -/
public theorem quotStruct_sort_quot_false {natOn : Bool} {t : Theory} (ht : QuotStructTheory natOn t)
    {U : Nat} {Γ : List LocalDecl} {l u : VLevel} {α r : Expr} (hctx : InertCtx t U Γ) :
    ¬ TypePath t U .safe Γ (.sort l) (.app (.app (.const quotName [u]) α) r) := by
  have _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  intro p
  rcases Path.cases_eq_or_ne p with h | hne
  · cases h
  · have hty : (GenLR t true ht.closed U Γ).TyDefEq
        (.sort l) (.app (.app (.const quotName [u]) α) r) (WShape.sort (n := 0) (vlevelNonZero l)) :=
      hne.tyDefEq (fun h => QuotStructTheory.adequacy ht h) (inertCtx_to_safeCtx hctx)
        (by rw [stripExpr_sort]; exact .sort (TShape.le_refl _)) WShape.HasType.sort_type
    obtain ⟨_, _, _, r2, _, _, _⟩ := hty
    cases QuotWHNF.quot.whRedS r2

/-- Disjointness of products and `Quot.{u} α r` for every active `.v438` `QuotStructTheory natOn t`. -/
public theorem quotStruct_forallE_quot_false {natOn : Bool} {t : Theory} (ht : QuotStructTheory natOn t)
    {U : Nat} {Γ : List LocalDecl} {A B α r : Expr} {u : VLevel} (hctx : InertCtx t U Γ) :
    ¬ TypePath t U .safe Γ (.forallE A B) (.app (.app (.const quotName [u]) α) r) := by
  have _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  intro p
  rcases Path.cases_eq_or_ne p with h | hne
  · cases h
  · let a0 : WShape 1 := WShape.forallE (WShape.bot (n := 0)) (WShapeFun.bot (n := 0))
    have hdom : WShape.HasDom (WShapeFun.bot (n := 0)) (WShape.bot (n := 0)) := fun _ _ hmem => by
      cases hmem with
      | head => exact ⟨Shape.bot, Shape.bot, .head _, Shape.le_refl _, Shape.le_refl _,
          WShape.HasType.bot_iff.2 (WShape.HasType.bot_sort (n := 0))⟩
      | tail _ h => cases h
    have ha0_le : QuotLE natOn Valuation.nil a0.T (stripExpr Γ (.forallE A B)) := by
      rw [stripExpr_forallE]
      exact .forallE (.bot (TShape.le_refl _)) (.bot (TShape.le_refl _)) hdom
        (fun _ _ => .bot (TShape.le_bot.2 rfl)) (TShape.le_refl _)
    have ha0_ty : a0.HasType WShape.type :=
      WShape.HasType.forallE_sort.2 (WShape.HasTypePi.of_forall hdom fun _ _ => WShape.HasType.bot_sort)
    have hty : (GenLR t true ht.closed U Γ).TyDefEq
        (.forallE A B) (.app (.app (.const quotName [u]) α) r) a0 :=
      hne.tyDefEq (fun h => QuotStructTheory.adequacy ht h) (inertCtx_to_safeCtx hctx) ha0_le ha0_ty
    obtain ⟨_, _, _, _, _, _, _, _, _, r2, _⟩ :=
      GenLRS.tyDefEq_forallE_inv (IH := GenLR t true ht.closed U Γ) hty
    cases QuotWHNF.quot.whRedS r2

/-- Quotient type head inversion for every active `.v438` `QuotStructTheory natOn t`:
convertible `Quot.{u₁} α₁ r₁` and `Quot.{u₂} α₂ r₂` have equivalent levels `u₁ ≈ u₂`
and convertible carrier types `TypePath t U .safe Γ α₁ α₂`. -/
public theorem quotStruct_quot_inv {natOn : Bool} {t : Theory} (ht : QuotStructTheory natOn t)
    {U : Nat} {Γ : List LocalDecl} {u₁ u₂ : VLevel} {α₁ α₂ r₁ r₂ : Expr}
    (hctx : InertCtx t U Γ)
    (p : TypePath t U .safe Γ
      (.app (.app (.const quotName [u₁]) α₁) r₁) (.app (.app (.const quotName [u₂]) α₂) r₂)) :
    u₁ ≈ u₂ ∧ TypePath t U .safe Γ α₁ α₂ := by
  have _ : ShapeModel (QuotConst natOn) true t := QuotStructTheory.shapeModel ht
  rcases Path.cases_eq_or_ne p with h | hne
  · injection h with h1 _; injection h1 with h2 hα; injection h2 with _ hls; injection hls with hu _
    subst hu; subst hα; exact ⟨rfl, .same⟩
  · let q0 : WShape 2 := encQuot (WShape.bot (n := 0))
    have hq0_ty : q0.HasType WShape.type := encQuot_hasType_type_iff.2 WShape.HasType.bot_sort
    obtain ⟨fq, hfq, hfq_ge⟩ := quot_realize (u := u₁) (aα := TShape.sort (vlevelNonZero u₁))
      (mα := TShape.bot) (.sort (TShape.le_refl _)) (TShape.HasType.bot_iff.2 TShape.HasType.sort_type) TShape.bot
    have hq0_le : QuotLE natOn Valuation.nil q0.T (stripExpr Γ (.app (.app (.const quotName [u₁]) α₁) r₁)) := by
      rw [stripExpr_app, stripExpr_app, stripExpr_const]
      exact .app (.app hfq.to_quotLE (.bot (TShape.le_refl _)) (TShape.le_refl _))
        (.bot (TShape.le_refl _)) hfq_ge
    have hty : (GenLR t true ht.closed U Γ).TyDefEq
        (.app (.app (.const quotName [u₁]) α₁) r₁) (.app (.app (.const quotName [u₂]) α₂) r₂) q0 :=
      hne.tyDefEq (fun h => QuotStructTheory.adequacy ht h) (inertCtx_to_safeCtx hctx) hq0_le hq0_ty
    obtain ⟨_, _, _, u₁', u₂', α₁', α₂', r₁', r₂', _, _, r1, r2, _, _, _, hu, hα, _, _, _⟩ :=
      GenLRS.tyDefEq_quot_inv (IH := GenLR t true ht.closed U Γ) hty
    have e1 := QuotWHNF.quot.whRedS r1
    have e2 := QuotWHNF.quot.whRedS r2
    injection e1 with hq1 hr1; injection hq1 with hc1 hα1; injection hc1 with _ hls1; injection hls1 with hu1 _
    injection e2 with hq2 hr2; injection hq2 with hc2 hα2; injection hc2 with _ hls2; injection hls2 with hu2 _
    subst hu1; subst hα1; subst hr1; subst hu2; subst hα2; subst hr2
    exact ⟨hu, TypePath.one hα⟩

/-- Disjointness of sorts and `Nat` for every `LargeNatQuotPropStructTheory t`. -/
public theorem largeNatQuotStruct_sort_nat_false {t : Theory} (ht : LargeNatQuotPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} {l : VLevel} (hctx : InertCtx t U Γ) :
    ¬ TypePath t U .safe Γ (.sort l) (.const natName []) := by
  have _ : ShapeModel (QuotConst true) true t := QuotStructTheory.shapeModel ht
  intro p
  rcases Path.cases_eq_or_ne p with h | hne
  · cases h
  · have hty : (GenLR t true ht.closed U Γ).TyDefEq
        (.sort l) (.const natName []) (WShape.sort (n := 0) (vlevelNonZero l)) :=
      hne.tyDefEq (fun h => QuotStructTheory.adequacy ht h) (inertCtx_to_safeCtx hctx)
        (by rw [stripExpr_sort]; exact .sort (TShape.le_refl _)) WShape.HasType.sort_type
    obtain ⟨_, _, _, r2, _, _, _⟩ := hty
    cases QuotWHNF.const.whRedS r2

/-- Disjointness of products and `Nat` for every `LargeNatQuotPropStructTheory t`. -/
public theorem largeNatQuotStruct_forallE_nat_false {t : Theory} (ht : LargeNatQuotPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} {A B : Expr} (hctx : InertCtx t U Γ) :
    ¬ TypePath t U .safe Γ (.forallE A B) (.const natName []) := by
  have _ : ShapeModel (QuotConst true) true t := QuotStructTheory.shapeModel ht
  intro p
  rcases Path.cases_eq_or_ne p with h | hne
  · cases h
  · let a0 : WShape 1 := WShape.forallE (WShape.bot (n := 0)) (WShapeFun.bot (n := 0))
    have hdom : WShape.HasDom (WShapeFun.bot (n := 0)) (WShape.bot (n := 0)) := fun _ _ hmem => by
      cases hmem with
      | head => exact ⟨Shape.bot, Shape.bot, .head _, Shape.le_refl _, Shape.le_refl _,
          WShape.HasType.bot_iff.2 (WShape.HasType.bot_sort (n := 0))⟩
      | tail _ h => cases h
    have ha0_le : QuotLE true Valuation.nil a0.T (stripExpr Γ (.forallE A B)) := by
      rw [stripExpr_forallE]
      exact .forallE (.bot (TShape.le_refl _)) (.bot (TShape.le_refl _)) hdom
        (fun _ _ => .bot (TShape.le_bot.2 rfl)) (TShape.le_refl _)
    have ha0_ty : a0.HasType WShape.type :=
      WShape.HasType.forallE_sort.2 (WShape.HasTypePi.of_forall hdom fun _ _ => WShape.HasType.bot_sort)
    have hty : (GenLR t true ht.closed U Γ).TyDefEq (.forallE A B) (.const natName []) a0 :=
      hne.tyDefEq (fun h => QuotStructTheory.adequacy ht h) (inertCtx_to_safeCtx hctx) ha0_le ha0_ty
    obtain ⟨_, _, _, _, _, _, _, _, _, r2, _⟩ :=
      GenLRS.tyDefEq_forallE_inv (IH := GenLR t true ht.closed U Γ) hty
    cases QuotWHNF.const.whRedS r2

/-- Disjointness of `Quot.{u} α r` and `Nat` for every `LargeNatQuotPropStructTheory t`. -/
public theorem largeNatQuotStruct_quot_nat_false {t : Theory} (ht : LargeNatQuotPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} {u : VLevel} {α r : Expr} (hctx : InertCtx t U Γ) :
    ¬ TypePath t U .safe Γ (.app (.app (.const quotName [u]) α) r) (.const natName []) := by
  have _ : ShapeModel (QuotConst true) true t := QuotStructTheory.shapeModel ht
  intro p
  rcases Path.cases_eq_or_ne p with h | hne
  · cases h
  · let q0 : WShape 2 := encQuot (WShape.bot (n := 0))
    have hq0_ty : q0.HasType WShape.type := encQuot_hasType_type_iff.2 WShape.HasType.bot_sort
    obtain ⟨fq, hfq, hfq_ge⟩ := quot_realize (u := u) (aα := TShape.sort (vlevelNonZero u))
      (mα := TShape.bot) (.sort (TShape.le_refl _)) (TShape.HasType.bot_iff.2 TShape.HasType.sort_type) TShape.bot
    have hq0_le : QuotLE true Valuation.nil q0.T (stripExpr Γ (.app (.app (.const quotName [u]) α) r)) := by
      rw [stripExpr_app, stripExpr_app, stripExpr_const]
      exact .app (.app hfq.to_quotLE (.bot (TShape.le_refl _)) (TShape.le_refl _))
        (.bot (TShape.le_refl _)) hfq_ge
    have hty : (GenLR t true ht.closed U Γ).TyDefEq
        (.app (.app (.const quotName [u]) α) r) (.const natName []) q0 :=
      hne.tyDefEq (fun h => QuotStructTheory.adequacy ht h) (inertCtx_to_safeCtx hctx) hq0_le hq0_ty
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, r2, _⟩ :=
      GenLRS.tyDefEq_quot_inv (IH := GenLR t true ht.closed U Γ) hty
    cases QuotWHNF.const.whRedS r2

/-! ### Concrete positive-control corollaries -/

public theorem smallEqQuot_sort_inv {U : Nat} {Γ : List LocalDecl} {l m : VLevel}
    (hctx : InertCtx smallEqQuotTheory U Γ)
    (p : TypePath smallEqQuotTheory U .safe Γ (.sort l) (.sort m)) : l ≈ m :=
  quotStruct_sort_inv smallEqQuotTheory_quotPropStruct hctx p

public theorem smallEqQuot_forallE_inv {U : Nat} {Γ : List LocalDecl} {A B C D : Expr}
    (hctx : InertCtx smallEqQuotTheory U Γ)
    (p : TypePath smallEqQuotTheory U .safe Γ (.forallE A B) (.forallE C D)) :
    TypePath smallEqQuotTheory U .safe Γ A C ∧ TypePath smallEqQuotTheory U .safe (.cdecl A :: Γ) B D :=
  quotStruct_forallE_inv smallEqQuotTheory_quotPropStruct hctx p

public theorem smallEqQuot_sort_forallE_false {U : Nat} {Γ : List LocalDecl}
    {l : VLevel} {A B : Expr} (hctx : InertCtx smallEqQuotTheory U Γ) :
    ¬ TypePath smallEqQuotTheory U .safe Γ (.sort l) (.forallE A B) :=
  quotStruct_sort_forallE_false smallEqQuotTheory_quotPropStruct hctx

public theorem smallEqQuot_sort_quot_false {U : Nat} {Γ : List LocalDecl}
    {l u : VLevel} {α r : Expr} (hctx : InertCtx smallEqQuotTheory U Γ) :
    ¬ TypePath smallEqQuotTheory U .safe Γ (.sort l) (.app (.app (.const quotName [u]) α) r) :=
  quotStruct_sort_quot_false smallEqQuotTheory_quotPropStruct hctx

public theorem smallEqQuot_forallE_quot_false {U : Nat} {Γ : List LocalDecl}
    {A B α r : Expr} {u : VLevel} (hctx : InertCtx smallEqQuotTheory U Γ) :
    ¬ TypePath smallEqQuotTheory U .safe Γ (.forallE A B) (.app (.app (.const quotName [u]) α) r) :=
  quotStruct_forallE_quot_false smallEqQuotTheory_quotPropStruct hctx

public theorem smallEqQuot_quot_inv {U : Nat} {Γ : List LocalDecl}
    {u₁ u₂ : VLevel} {α₁ α₂ r₁ r₂ : Expr} (hctx : InertCtx smallEqQuotTheory U Γ)
    (p : TypePath smallEqQuotTheory U .safe Γ
      (.app (.app (.const quotName [u₁]) α₁) r₁) (.app (.app (.const quotName [u₂]) α₂) r₂)) :
    u₁ ≈ u₂ ∧ TypePath smallEqQuotTheory U .safe Γ α₁ α₂ :=
  quotStruct_quot_inv smallEqQuotTheory_quotPropStruct hctx p

public theorem smallEqQuotSound_sort_inv {U : Nat} {Γ : List LocalDecl} {l m : VLevel}
    (hctx : InertCtx smallEqQuotSoundTheory U Γ)
    (p : TypePath smallEqQuotSoundTheory U .safe Γ (.sort l) (.sort m)) : l ≈ m :=
  quotStruct_sort_inv smallEqQuotSoundTheory_quotPropStruct hctx p

public theorem smallEqQuotSound_forallE_inv {U : Nat} {Γ : List LocalDecl} {A B C D : Expr}
    (hctx : InertCtx smallEqQuotSoundTheory U Γ)
    (p : TypePath smallEqQuotSoundTheory U .safe Γ (.forallE A B) (.forallE C D)) :
    TypePath smallEqQuotSoundTheory U .safe Γ A C ∧
    TypePath smallEqQuotSoundTheory U .safe (.cdecl A :: Γ) B D :=
  quotStruct_forallE_inv smallEqQuotSoundTheory_quotPropStruct hctx p

public theorem smallEqQuotSound_sort_quot_false {U : Nat} {Γ : List LocalDecl}
    {l u : VLevel} {α r : Expr} (hctx : InertCtx smallEqQuotSoundTheory U Γ) :
    ¬ TypePath smallEqQuotSoundTheory U .safe Γ (.sort l) (.app (.app (.const quotName [u]) α) r) :=
  quotStruct_sort_quot_false smallEqQuotSoundTheory_quotPropStruct hctx

public theorem smallEqQuotSound_forallE_quot_false {U : Nat} {Γ : List LocalDecl}
    {A B α r : Expr} {u : VLevel} (hctx : InertCtx smallEqQuotSoundTheory U Γ) :
    ¬ TypePath smallEqQuotSoundTheory U .safe Γ (.forallE A B) (.app (.app (.const quotName [u]) α) r) :=
  quotStruct_forallE_quot_false smallEqQuotSoundTheory_quotPropStruct hctx

public theorem largeNatSmallEqQuot_sort_inv {U : Nat} {Γ : List LocalDecl} {l m : VLevel}
    (hctx : InertCtx largeNatSmallEqQuotTheory U Γ)
    (p : TypePath largeNatSmallEqQuotTheory U .safe Γ (.sort l) (.sort m)) : l ≈ m :=
  quotStruct_sort_inv largeNatSmallEqQuotTheory_largeNatQuotPropStruct hctx p

public theorem largeNatSmallEqQuot_forallE_inv {U : Nat} {Γ : List LocalDecl} {A B C D : Expr}
    (hctx : InertCtx largeNatSmallEqQuotTheory U Γ)
    (p : TypePath largeNatSmallEqQuotTheory U .safe Γ (.forallE A B) (.forallE C D)) :
    TypePath largeNatSmallEqQuotTheory U .safe Γ A C ∧
    TypePath largeNatSmallEqQuotTheory U .safe (.cdecl A :: Γ) B D :=
  quotStruct_forallE_inv largeNatSmallEqQuotTheory_largeNatQuotPropStruct hctx p

public theorem largeNatSmallEqQuot_sort_forallE_false {U : Nat} {Γ : List LocalDecl}
    {l : VLevel} {A B : Expr} (hctx : InertCtx largeNatSmallEqQuotTheory U Γ) :
    ¬ TypePath largeNatSmallEqQuotTheory U .safe Γ (.sort l) (.forallE A B) :=
  quotStruct_sort_forallE_false largeNatSmallEqQuotTheory_largeNatQuotPropStruct hctx

public theorem largeNatSmallEqQuot_sort_quot_false {U : Nat} {Γ : List LocalDecl}
    {l u : VLevel} {α r : Expr} (hctx : InertCtx largeNatSmallEqQuotTheory U Γ) :
    ¬ TypePath largeNatSmallEqQuotTheory U .safe Γ (.sort l) (.app (.app (.const quotName [u]) α) r) :=
  quotStruct_sort_quot_false largeNatSmallEqQuotTheory_largeNatQuotPropStruct hctx

public theorem largeNatSmallEqQuot_forallE_quot_false {U : Nat} {Γ : List LocalDecl}
    {A B α r : Expr} {u : VLevel} (hctx : InertCtx largeNatSmallEqQuotTheory U Γ) :
    ¬ TypePath largeNatSmallEqQuotTheory U .safe Γ (.forallE A B) (.app (.app (.const quotName [u]) α) r) :=
  quotStruct_forallE_quot_false largeNatSmallEqQuotTheory_largeNatQuotPropStruct hctx

public theorem largeNatSmallEqQuot_quot_inv {U : Nat} {Γ : List LocalDecl}
    {u₁ u₂ : VLevel} {α₁ α₂ r₁ r₂ : Expr} (hctx : InertCtx largeNatSmallEqQuotTheory U Γ)
    (p : TypePath largeNatSmallEqQuotTheory U .safe Γ
      (.app (.app (.const quotName [u₁]) α₁) r₁) (.app (.app (.const quotName [u₂]) α₂) r₂)) :
    u₁ ≈ u₂ ∧ TypePath largeNatSmallEqQuotTheory U .safe Γ α₁ α₂ :=
  quotStruct_quot_inv largeNatSmallEqQuotTheory_largeNatQuotPropStruct hctx p

public theorem largeNatSmallEqQuot_sort_nat_false {U : Nat} {Γ : List LocalDecl}
    {l : VLevel} (hctx : InertCtx largeNatSmallEqQuotTheory U Γ) :
    ¬ TypePath largeNatSmallEqQuotTheory U .safe Γ (.sort l) (.const natName []) :=
  largeNatQuotStruct_sort_nat_false largeNatSmallEqQuotTheory_largeNatQuotPropStruct hctx

public theorem largeNatSmallEqQuot_forallE_nat_false {U : Nat} {Γ : List LocalDecl}
    {A B : Expr} (hctx : InertCtx largeNatSmallEqQuotTheory U Γ) :
    ¬ TypePath largeNatSmallEqQuotTheory U .safe Γ (.forallE A B) (.const natName []) :=
  largeNatQuotStruct_forallE_nat_false largeNatSmallEqQuotTheory_largeNatQuotPropStruct hctx

public theorem largeNatSmallEqQuot_quot_nat_false {U : Nat} {Γ : List LocalDecl}
    {u : VLevel} {α r : Expr} (hctx : InertCtx largeNatSmallEqQuotTheory U Γ) :
    ¬ TypePath largeNatSmallEqQuotTheory U .safe Γ (.app (.app (.const quotName [u]) α) r) (.const natName []) :=
  largeNatQuotStruct_quot_nat_false largeNatSmallEqQuotTheory_largeNatQuotPropStruct hctx

end Mettapedia.Languages.Lean.Spec.QuotInversion
