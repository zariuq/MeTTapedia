module

public import Mettapedia.Languages.Lean.Spec.NatShapeLattice

/-!
# Shared finite-shape logical relation core over `NatShapeLattice.LE_Interp`

Pure `Spec` Coquand–Huber finite-shape logical relation parameterized by `NatShapeModel t`,
a 7-field algebraic interface for any `.v438` theory `t` extending `natTheory` with closed
environment, no `delta` definitions, validity, self-substitution, and finite-shape soundness
over `NatShapeLattice.LE_Interp`.

Proved once for every `[NatShapeModel t]`:
- Section 1: `SafeCtx`, `SafeSubstSelf`, `NatShapeModel`, derived `Nat` & context laws,
  `WShape`/`WShapeFun`/`LE_InterpGen` helpers, and `SubstCongr`.
- Section 2: Level-indexed `LogRel`, `LR0`, `LRS`, `LR`, and rank-lifting equivalences.
- Section 3: Well-formed substitutions `LR.SubstWF`, `LR.Adequate`, `LR.AdequateTy`, `LR.DerAdequate`.
- Section 4: Closed `Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec`, `natRecZeroEq`, `natRecSuccEq` adequacy.
- Section 5: Master sub-theory adequacy driver `LR.adequacy_sub` handling all structural/core
  rules (`bvar`, `bvarZeta`, `symm`, `trans`, `sortDF`, `delta`, `appDF`, `lamDF`, `forallEDF`,
  `defeqDF`, `beta`, `eta`, `proofIrrel`, `letDF`, `zeta`, `natLitDF`, `strLitDF`, `projDF`,
  `projBeta`, `structEta`, `unique`) plus the 4 `Nat` constants and 2 `Nat.rec` equations,
  parameterized only by plugins for non-`Nat` constant type adequacy and non-`Nat` equations.
- Section 6: Identity substitution `LR.SubstWF.id`, `PathNE`, and generic conversion inversion
  (`LR.sort_inv`, `LR.forallE_inv`, `LR.sort_forallE_false`).
- Section 7: Real Instantiation #1 (`natTheory`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ShapeLogRelCore

open Mettapedia.Languages.Lean.Spec.NatWeakHead
open Mettapedia.Languages.Lean.Spec.NatShapeLattice
open LE_InterpWith (InterpTypedWith FitsWith)
open Revision (Theory Derives Grows)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)

/-! ## 1. Contexts, substitutions, `NatShapeModel`, and `WShape` helpers -/

abbrev Der (t : Theory) (U : Nat) (Γ : List LocalDecl) (e₁ e₂ T : Expr) : Prop :=
  Derives t U .safe Γ e₁ e₂ T

abbrev Path (t : Theory) (U : Nat) (Γ : List LocalDecl) (A B : Expr) : Prop :=
  TypePath t U .safe Γ A B

theorem Der.left {t : Theory} {U : Nat} {Γ : List LocalDecl} {e₁ e₂ T : Expr}
    (h : Der t U Γ e₁ e₂ T) : Der t U Γ e₁ e₁ T :=
  h.trans h.symm

theorem Der.right {t : Theory} {U : Nat} {Γ : List LocalDecl} {e₁ e₂ T : Expr}
    (h : Der t U Γ e₁ e₂ T) : Der t U Γ e₂ e₂ T :=
  h.symm.trans h

theorem NatWHRedS.determ_l {Γ : List LocalDecl} {e e₁ e₂ : Expr}
    (h₁ : NatWHRedS Γ e e₁) (h₂ : NatWHRedS Γ e e₂) (hnf : NatWHNF Γ e₂) :
    NatWHRedS Γ e₁ e₂ := by
  induction h₁ with
  | rfl => exact h₂
  | step hs₁ _ ih =>
    cases h₂ with
    | rfl => exact absurd hs₁ (hnf _)
    | step hs₂ h₂' =>
      cases NatWHRed.determ hs₁ hs₂
      exact ih h₂'

/-- Well-formed `.cdecl`/`.ldecl` context for an arbitrary theory `t` at `.safe`. -/
inductive SafeCtx (t : Theory) (U : Nat) : List LocalDecl → Prop where
  | nil : SafeCtx t U []
  | cdecl {Γ A u} :
      SafeCtx t U Γ →
      Derives t U .safe Γ A A (.sort u) →
      SafeCtx t U (.cdecl A :: Γ)
  | ldecl {Γ A v u} :
      SafeCtx t U Γ →
      Derives t U .safe Γ A A (.sort u) →
      Derives t U .safe Γ v v A →
      SafeCtx t U (.ldecl A v :: Γ)

theorem SafeCtx.ofNatCtx {U : Nat} {Γ : List LocalDecl} (h : NatCtx U Γ) :
    SafeCtx natTheory U Γ := by
  induction h with
  | nil => exact .nil
  | cdecl _ hA ih => exact .cdecl ih hA
  | ldecl _ hA hv ih => exact .ldecl ih hA hv

theorem SafeCtx.toNatCtx {U : Nat} {Γ : List LocalDecl} (h : SafeCtx natTheory U Γ) :
    NatCtx U Γ := by
  induction h with
  | nil => exact .nil
  | cdecl _ hA ih => exact .cdecl ih hA
  | ldecl _ hA hv ih => exact .ldecl ih hA hv

/-- Simultaneous self-typing substitution `Γ₀ ⊢ σ : Γ` for an arbitrary theory `t` at `.safe`. -/
structure SafeSubstSelf (t : Theory) (U : Nat) (Γ₀ : List LocalDecl) (σ : Subst)
    (Γ : List LocalDecl) : Prop where
  bvar : ∀ {i : Nat} {A : Expr}, LocalTyLookup Γ i A →
    Derives t U .safe Γ₀ (σ i) (σ i) (esubst σ A)
  bvarZeta : ∀ {i : Nat} {v A : Expr}, LocalValLookup Γ i v A →
    Derives t U .safe Γ₀ (σ i) (esubst σ v) (esubst σ A)

theorem SafeSubstSelf.id {t : Theory} {U : Nat} {Γ : List LocalDecl} :
    SafeSubstSelf t U Γ Subst.id Γ where
  bvar h := by rw [esubst_id]; exact .bvar h
  bvarZeta h := by rw [esubst_id, esubst_id]; exact .bvarZeta h

theorem SafeSubstSelf.ofNat {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst}
    (S : SubstSelf U Γ₀ σ Γ) : SafeSubstSelf natTheory U Γ₀ σ Γ :=
  ⟨S.bvar, S.bvarZeta⟩

theorem SafeSubstSelf.toNat {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst}
    (S : SafeSubstSelf natTheory U Γ₀ σ Γ) : SubstSelf U Γ₀ σ Γ :=
  ⟨S.bvar, S.bvarZeta⟩

private theorem esubst_lift_fun_core (σ : Subst) (e : Expr) :
    esubst (fun i => (σ i).lift) e = (esubst σ e).lift := by
  rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero, esubst_comp]
  apply esubst_congr; intro i; rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero]

theorem SafeSubstSelf.weak {t : Theory} (hclosed : EnvClosed t.visible t.equations)
    {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} (d : LocalDecl)
    (S : SafeSubstSelf t U Γ₀ σ Γ) :
    SafeSubstSelf t U (d :: Γ₀) (fun i => (σ i).lift) Γ where
  bvar h := by rw [esubst_lift_fun_core]; exact (S.bvar h).weak hclosed d
  bvarZeta h := by rw [esubst_lift_fun_core, esubst_lift_fun_core]; exact (S.bvarZeta h).weak hclosed d

theorem SafeSubstSelf.lift_cdecl {t : Theory} (hclosed : EnvClosed t.visible t.equations)
    {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} {A : Expr}
    (S : SafeSubstSelf t U Γ₀ σ Γ) :
    SafeSubstSelf t U (.cdecl (esubst σ A) :: Γ₀) σ.lift (.cdecl A :: Γ) where
  bvar := by
    intro i B h
    cases h with
    | zeroC => rw [lift_esubst]; exact .bvar .zeroC
    | succ h' => rw [lift_esubst]; exact (S.bvar h').weak hclosed (.cdecl (esubst σ A))
  bvarZeta := by
    intro i v B h
    cases h with
    | succ h' =>
      rw [lift_esubst, lift_esubst]
      exact (S.bvarZeta h').weak hclosed (.cdecl (esubst σ A))

theorem SafeSubstSelf.lift_ldecl {t : Theory} (hclosed : EnvClosed t.visible t.equations)
    {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} {A v : Expr}
    (S : SafeSubstSelf t U Γ₀ σ Γ) :
    SafeSubstSelf t U (.ldecl (esubst σ A) (esubst σ v) :: Γ₀) σ.lift (.ldecl A v :: Γ) where
  bvar := by
    intro i B h
    cases h with
    | zeroL => rw [lift_esubst]; exact .bvar .zeroL
    | succ h' =>
      rw [lift_esubst]
      exact (S.bvar h').weak hclosed (.ldecl (esubst σ A) (esubst σ v))
  bvarZeta := by
    intro i w B h
    cases h with
    | zero => rw [lift_esubst, lift_esubst]; exact .bvarZeta .zero
    | succ h' =>
      rw [lift_esubst, lift_esubst]
      exact (S.bvarZeta h').weak hclosed (.ldecl (esubst σ A) (esubst σ v))

theorem SafeSubstSelf.cons_cdecl {t : Theory} {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst}
    {A a : Expr} (S : SafeSubstSelf t U Γ₀ σ Γ)
    (ha : Derives t U .safe Γ₀ a a (esubst σ A)) :
    SafeSubstSelf t U Γ₀ (σ.cons a) (.cdecl A :: Γ) where
  bvar := by
    intro i B h
    cases h with
    | zeroC => rw [lift_esubst_cons]; exact ha
    | succ h' => rw [lift_esubst_cons]; exact S.bvar h'
  bvarZeta := by
    intro i v B h
    cases h with
    | succ h' => rw [lift_esubst_cons, lift_esubst_cons]; exact S.bvarZeta h'

theorem SafeSubstSelf.cons_ldecl {t : Theory} {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst}
    {A v x : Expr} (S : SafeSubstSelf t U Γ₀ σ Γ)
    (hx : Derives t U .safe Γ₀ x (esubst σ v) (esubst σ A)) :
    SafeSubstSelf t U Γ₀ (σ.cons x) (.ldecl A v :: Γ) where
  bvar := by
    intro i B h
    cases h with
    | zeroL => rw [lift_esubst_cons]; exact hx.trans hx.symm
    | succ h' => rw [lift_esubst_cons]; exact S.bvar h'
  bvarZeta := by
    intro i w B h
    cases h with
    | zero => rw [lift_esubst_cons, lift_esubst_cons]; exact hx
    | succ h' => rw [lift_esubst_cons, lift_esubst_cons]; exact S.bvarZeta h'

/-- Constant predicate recovering `LE_Interp` identically. -/
abbrev NatConstFull : TShape → Name → List VLevel → Prop :=
  NatConstPred (fun l a => LE_Interp0 Valuation.nil a (natRecType.instL [l]))

theorem NatConstFull.mono {m₁ m₂ : TShape} {c : Name} {ls : List VLevel}
    (hle : m₁ ≤ m₂) (h : NatConstFull m₂ c ls) : NatConstFull m₁ c ls :=
  NatConstPred.mono hle h

theorem NatConstFull.compat_join {m₁ m₂ : TShape} {c : Name} {ls : List VLevel}
    (h1 : NatConstFull m₁ c ls) (h2 : NatConstFull m₂ c ls) :
    ∃ hc : m₁.Compat m₂, TShape.join m₁ m₂ hc ≤ TShape.bot ∨ NatConstFull (TShape.join m₁ m₂ hc) c ls :=
  NatConstPred.compat_join
    (RecTy := fun l a => LE_Interp0 Valuation.nil a (natRecType.instL [l]))
    (fun _ _ _ h1' h2' => LE_Interp0.compat_join (Valuation.LE.refl Valuation.nil) h1' h2')
    (fun _ _ h => LE_Interp0.natRecType_isPiAt4 h) h1 h2

theorem LE_InterpWith.iff_LE_Interp {ρ : Valuation} {m : TShape} {e : Expr} :
    LE_InterpWith NatConstFull ρ m e ↔ LE_Interp ρ m e :=
  LE_InterpWith.iff_LE_InterpGen

theorem InterpTypedWith.iff_InterpTyped {ρ : Valuation} {m : TShape} {M A : Expr} :
    InterpTypedWith NatConstFull ρ m M A ↔ InterpTyped ρ m M A := by
  constructor
  · rintro ⟨m', a, hm', hM, hA, ht⟩
    exact ⟨m', a, hm', LE_InterpWith.iff_LE_Interp.mp hM, LE_InterpWith.iff_LE_Interp.mp hA, ht⟩
  · rintro ⟨m', a, hm', hM, hA, ht⟩
    exact ⟨m', a, hm', LE_InterpWith.iff_LE_Interp.mpr hM, LE_InterpWith.iff_LE_Interp.mpr hA, ht⟩

theorem FitsWith.iff_Fits {Γ : List LocalDecl} {ρ : Valuation} :
    FitsWith NatConstFull Γ ρ ↔ Valuation.Fits Γ ρ := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cdecl _ ha hp ih => exact .cdecl ih (LE_InterpWith.iff_LE_Interp.1 ha) hp
    | ldecl _ hv ih =>
      exact .ldecl ih fun hm =>
        InterpTypedWith.iff_InterpTyped.1 (hv (LE_InterpWith.iff_LE_Interp.2 hm))
  · intro h
    induction h with
    | nil => exact .nil
    | cdecl _ ha hp ih => exact .cdecl ih (LE_InterpWith.iff_LE_Interp.2 ha) hp
    | ldecl _ hv ih =>
      exact .ldecl ih fun hm =>
        InterpTypedWith.iff_InterpTyped.2 (hv (LE_InterpWith.iff_LE_Interp.1 hm))

/-- General algebraic interface for a `.v438` theory `t` whose safe derivations are sound for
`LE_InterpWith Const`, parameterized by `Const` and `quotOn : Bool`.
No inversion conclusions or `Nat` presence are assumed. -/
class ShapeModel (Const : TShape → Name → List VLevel → Prop) (quotOn : Bool) (t : Theory) : Prop where
  revision : t.revision = .v438
  closed : EnvClosed t.visible t.equations
  no_delta : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none
  validity : ∀ {U : Nat} {Γ : List LocalDecl} {x y A : Expr},
    Derives t U .safe Γ x y A → SafeCtx t U Γ →
    ∃ u, Derives t U .safe Γ A A (.sort u)
  subst_self : ∀ {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} {x y T : Expr},
    Derives t U .safe Γ x y T → SafeSubstSelf t U Γ₀ σ Γ →
    Derives t U .safe Γ₀ (esubst σ x) (esubst σ y) (esubst σ T)
  const_mono : ∀ ⦃m₁ m₂ c ls⦄, m₁ ≤ m₂ → Const m₂ c ls → Const m₁ c ls
  const_join : ∀ ⦃m₁ m₂ c ls⦄, Const m₁ c ls → Const m₂ c ls →
    ∃ hc : m₁.Compat m₂, TShape.join m₁ m₂ hc ≤ TShape.bot ∨ Const (TShape.join m₁ m₂ hc) c ls
  le_sound : ∀ {U : Nat} {Γ : List LocalDecl} {M N A : Expr} {ρ : Valuation},
    Derives t U .safe Γ M N A → SafeCtx t U Γ → FitsWith Const Γ ρ →
    (∀ {m}, LE_InterpWith Const ρ m (stripExpr Γ M) ↔ LE_InterpWith Const ρ m (stripExpr Γ N)) ∧
      (∀ {m}, LE_InterpWith Const ρ m (stripExpr Γ M) →
        InterpTypedWith Const ρ m (stripExpr Γ M) (stripExpr Γ A))

/-- Extension of `ShapeModel Const quotOn t` for theories that grow `natTheory` and interpret
the 4 `Nat` constants identically to `NatConstFull`. -/
class HasNatModel (Const : TShape → Name → List VLevel → Prop) (quotOn : Bool) (t : Theory) : Prop
    extends ShapeModel Const quotOn t where
  grows_nat : Grows natTheory t
  nat_const_iff : ∀ {m : TShape} {c : Name} {ls : List VLevel},
    (c = natName ∨ c = natZeroName ∨ c = natSuccName ∨ c = natRecName) →
    (Const m c ls ↔ NatConstFull m c ls)

namespace ShapeModel

variable {Const : TShape → Name → List VLevel → Prop} {quotOn : Bool} {t : Theory}

theorem inst_congr_type (_ht : ShapeModel Const quotOn t)
    {U : Nat} {Γ : List LocalDecl} {A a a' B : Expr} {u v : VLevel}
    (hA : Derives t U .safe Γ A A (.sort u))
    (ha : Derives t U .safe Γ a a' A)
    (hB : Derives t U .safe (.cdecl A :: Γ) B B (.sort v)) :
    Derives t U .safe Γ (B.inst a) (B.inst a') (.sort v) := by
  have hlam := Derives.lamDF hA hB
  have happ : Derives t U .safe Γ (.app (.lam A B) a) (.app (.lam A B) a') (.sort v) := by
    simpa [Expr.inst] using Derives.appDF hlam ha
  have hb1 : Derives t U .safe Γ (.app (.lam A B) a) (B.inst a) (.sort v) := by
    simpa [Expr.inst] using Derives.beta hB (ha.trans ha.symm)
  have hb2 : Derives t U .safe Γ (.app (.lam A B) a') (B.inst a') (.sort v) := by
    simpa [Expr.inst] using Derives.beta hB (ha.symm.trans ha)
  exact hb1.symm.trans (happ.trans hb2)

theorem inst_congr (ht : ShapeModel Const quotOn t)
    {U : Nat} {Γ : List LocalDecl} {A a a' e B : Expr} {u v : VLevel}
    (hA : Derives t U .safe Γ A A (.sort u))
    (ha : Derives t U .safe Γ a a' A)
    (he : Derives t U .safe (.cdecl A :: Γ) e e B)
    (hB : Derives t U .safe (.cdecl A :: Γ) B B (.sort v)) :
    Derives t U .safe Γ (e.inst a) (e.inst a') (B.inst a) := by
  have hlam := Derives.lamDF hA he
  have happ := Derives.appDF hlam ha
  have hb1 := Derives.beta he (ha.trans ha.symm)
  have hb2 := Derives.defeqDF (ht.inst_congr_type hA ha hB).symm
    (Derives.beta he (ha.symm.trans ha))
  exact hb1.symm.trans (happ.trans hb2)

theorem change_ldecl_val (ht : ShapeModel Const quotOn t)
    {U : Nat} {Γ : List LocalDecl} {A v v' x y T : Expr}
    (hvv' : Derives t U .safe Γ v v' A)
    (h : Derives t U .safe (.ldecl A v :: Γ) x y T) :
    Derives t U .safe (.ldecl A v' :: Γ) x y T := by
  have S : SafeSubstSelf t U (.ldecl A v' :: Γ) Subst.id (.ldecl A v :: Γ) := {
    bvar := by
      intro i B hb; rw [esubst_id]
      cases hb with
      | zeroL => exact .bvar .zeroL
      | succ hb' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvar hb').weak ht.closed (.ldecl A v')
    bvarZeta := by
      intro i w B hv; rw [esubst_id, esubst_id]
      cases hv with
      | zero => exact (Derives.bvarZeta .zero).trans (hvv'.symm.weak ht.closed _)
      | succ hv' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvarZeta hv').weak ht.closed (.ldecl A v')
  }
  simpa [esubst_id] using ht.subst_self h S

theorem change_ldecl (ht : ShapeModel Const quotOn t)
    {U : Nat} {Γ : List LocalDecl} {A A' v v' x y T : Expr} {u : VLevel}
    (hAA' : Derives t U .safe Γ A A' (.sort u))
    (hvv' : Derives t U .safe Γ v v' A)
    (h : Derives t U .safe (.ldecl A v :: Γ) x y T) :
    Derives t U .safe (.ldecl A' v' :: Γ) x y T := by
  have S : SafeSubstSelf t U (.ldecl A' v' :: Γ) Subst.id (.ldecl A v :: Γ) := {
    bvar := by
      intro i B hb; rw [esubst_id]
      cases hb with
      | zeroL => exact Derives.defeqDF (hAA'.symm.weak ht.closed _) (.bvar .zeroL)
      | succ hb' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvar hb').weak ht.closed (.ldecl A' v')
    bvarZeta := by
      intro i w B hv; rw [esubst_id, esubst_id]
      cases hv with
      | zero =>
        exact Derives.defeqDF (hAA'.symm.weak ht.closed _)
          ((Derives.bvarZeta .zero).trans
            (Derives.defeqDF (hAA'.weak ht.closed _) (hvv'.symm.weak ht.closed _)))
      | succ hv' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvarZeta hv').weak ht.closed (.ldecl A' v')
  }
  simpa [esubst_id] using ht.subst_self h S

theorem ctx_fits (ht : ShapeModel Const quotOn t)
    {U : Nat} {Γ : List LocalDecl} (hctx : SafeCtx t U Γ) :
    FitsWith Const Γ Valuation.nil := by
  induction hctx with
  | nil => exact .nil
  | cdecl _ _ ih =>
    have hpush : Valuation.nil.push TShape.bot = Valuation.nil := by
      funext i; cases i <;> rfl
    rw [← hpush]
    exact ih.cdecl (.bot (TShape.le_refl _))
      (TShape.HasType.T_iff.2 (WShape.HasType.bot_iff.2 (Shape.HasType.bot_sort (n := 0))))
  | ldecl hctx _ hv ih =>
    exact ih.ldecl (ht.le_sound hv hctx ih).2

theorem compat (ht : ShapeModel Const quotOn t) {ρ : Valuation} {m₁ m₂ : TShape} {e : Expr}
    (h1 : LE_InterpWith Const ρ m₁ e) (h2 : LE_InterpWith Const ρ m₂ e) : m₁.Compat m₂ :=
  (LE_InterpWith.compat_join ht.const_mono ht.const_join (Valuation.LE.refl ρ) h1 h2).1

theorem join (ht : ShapeModel Const quotOn t) {ρ : Valuation} {m₁ m₂ : TShape} {e : Expr}
    (h1 : LE_InterpWith Const ρ m₁ e) (h2 : LE_InterpWith Const ρ m₂ e) :
    LE_InterpWith Const ρ (TShape.join m₁ m₂ (ht.compat h1 h2)) e :=
  (LE_InterpWith.compat_join ht.const_mono ht.const_join (Valuation.LE.refl ρ) h1 h2).2

theorem path_subst_self (ht : ShapeModel Const quotOn t)
    {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} {A B : Expr}
    (p : Path t U Γ A B) (S : SafeSubstSelf t U Γ₀ σ Γ) :
    Path t U Γ₀ (esubst σ A) (esubst σ B) :=
  p.map (esubst σ) fun _ _ w h => ⟨w, ht.subst_self h S⟩

end ShapeModel

theorem Der.relType {t : Theory} (hclosed : EnvClosed t.visible t.equations)
    {U : Nat} {Γ₀ : List LocalDecl} {α₁ α₂ : Expr} {u : VLevel}
    (hα : Der t U Γ₀ α₁ α₂ (.sort u)) :
    Der t U Γ₀
      (.forallE α₁ (.forallE α₁.lift (.sort .zero)))
      (.forallE α₂ (.forallE α₂.lift (.sort .zero)))
      (.sort (.imax u (.imax u (.succ .zero)))) := by
  have hα_w : Der t U (.cdecl α₁ :: Γ₀) α₁.lift α₂.lift (.sort u) := by
    simpa [Expr.lift, Expr.liftN] using hα.weak hclosed (.cdecl α₁)
  have hprop : Der t U (.cdecl α₁.lift :: .cdecl α₁ :: Γ₀)
      (.sort .zero) (.sort .zero) (.sort (.succ .zero)) :=
    Derives.sortDF trivial trivial rfl
  exact Derives.forallEDF hα (Derives.forallEDF hα_w hprop)

/-- Minimal 7-field algebraic interface for a `.v438` theory `t` extending `natTheory`
whose safe derivations are sound for `NatShapeLattice.LE_Interp`.
No inversion conclusions are assumed; all inversion results are proved from this core. -/
class NatShapeModel (t : Theory) : Prop where
  revision : t.revision = .v438
  grows_nat : Grows natTheory t
  closed : EnvClosed t.visible t.equations
  no_delta : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none
  validity : ∀ {U : Nat} {Γ : List LocalDecl} {x y A : Expr},
    Derives t U .safe Γ x y A → SafeCtx t U Γ →
    ∃ u, Derives t U .safe Γ A A (.sort u)
  subst_self : ∀ {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} {x y T : Expr},
    Derives t U .safe Γ x y T → SafeSubstSelf t U Γ₀ σ Γ →
    Derives t U .safe Γ₀ (esubst σ x) (esubst σ y) (esubst σ T)
  le_sound : ∀ {U : Nat} {Γ : List LocalDecl} {M N A : Expr} {ρ : Valuation},
    Derives t U .safe Γ M N A → SafeCtx t U Γ → Valuation.Fits Γ ρ →
    (∀ {m}, LE_Interp ρ m (stripExpr Γ M) ↔ LE_Interp ρ m (stripExpr Γ N)) ∧
      (∀ {m}, LE_Interp ρ m (stripExpr Γ M) →
        InterpTyped ρ m (stripExpr Γ M) (stripExpr Γ A))

instance NatShapeModel.toHasNatModel {t : Theory} [ht : NatShapeModel t] :
    HasNatModel NatConstFull false t where
  revision := ht.revision
  closed := ht.closed
  no_delta := ht.no_delta
  validity := ht.validity
  subst_self := ht.subst_self
  const_mono _ _ _ _ hle h := NatConstFull.mono hle h
  const_join _ _ _ _ h1 h2 := NatConstFull.compat_join h1 h2
  le_sound h hctx hfits := by
    have hs := ht.le_sound h hctx (FitsWith.iff_Fits.1 hfits)
    refine ⟨fun {m} => LE_InterpWith.iff_LE_Interp.trans (hs.1.trans LE_InterpWith.iff_LE_Interp.symm),
            fun {m} hm => InterpTypedWith.iff_InterpTyped.2 (hs.2 (LE_InterpWith.iff_LE_Interp.1 hm))⟩
  grows_nat := ht.grows_nat
  nat_const_iff _ := Iff.rfl

/-- Expressions whose only constants are `Nat`, `Nat.zero`, `Nat.succ` (no `Nat.rec` or extra constants). -/
def OnlyNatNoRec : Expr → Prop
  | .bvar _ | .sort _ | .lit _ => True
  | .const c _ => c = natName ∨ c = natZeroName ∨ c = natSuccName
  | .app f a => OnlyNatNoRec f ∧ OnlyNatNoRec a
  | .lam A b => OnlyNatNoRec A ∧ OnlyNatNoRec b
  | .forallE A B => OnlyNatNoRec A ∧ OnlyNatNoRec B
  | .letE A v b => OnlyNatNoRec A ∧ OnlyNatNoRec v ∧ OnlyNatNoRec b
  | .proj _ _ e => OnlyNatNoRec e

/-- Expressions whose only constants are `Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec`. -/
def OnlyNat : Expr → Prop
  | .bvar _ | .sort _ | .lit _ => True
  | .const c _ => c = natName ∨ c = natZeroName ∨ c = natSuccName ∨ c = natRecName
  | .app f a => OnlyNat f ∧ OnlyNat a
  | .lam A b => OnlyNat A ∧ OnlyNat b
  | .forallE A B => OnlyNat A ∧ OnlyNat B
  | .letE A v b => OnlyNat A ∧ OnlyNat v ∧ OnlyNat b
  | .proj _ _ e => OnlyNat e

namespace HasNatModel

variable {Const : TShape → Name → List VLevel → Prop} {quotOn : Bool} {t : Theory}

theorem lookup_nat (ht : HasNatModel Const quotOn t) :
    t.visible.lookup natName = some natInductInfo :=
  ht.grows_nat.visible.lookup natTheory_lookup_nat

theorem lookup_zero (ht : HasNatModel Const quotOn t) :
    t.visible.lookup natZeroName = some natZeroInfo :=
  ht.grows_nat.visible.lookup natTheory_lookup_zero

theorem lookup_succ (ht : HasNatModel Const quotOn t) :
    t.visible.lookup natSuccName = some natSuccInfo :=
  ht.grows_nat.visible.lookup natTheory_lookup_succ

theorem lookup_rec (ht : HasNatModel Const quotOn t) :
    t.visible.lookup natRecName = some natRecInfo :=
  ht.grows_nat.visible.lookup natTheory_lookup_rec

theorem single_ctor_nonNat (ht : HasNatModel Const quotOn t)
    {tn indU T nP nI nN allNms isRec isRefl uInd ctorNm}
    (hl : t.visible.lookup tn =
      some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd)) :
    tn ≠ natName ∧ tn ≠ natZeroName ∧ tn ≠ natSuccName ∧ tn ≠ natRecName := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; cases Option.some.inj (hl.symm.trans ht.lookup_nat)
  · rintro rfl; cases Option.some.inj (hl.symm.trans ht.lookup_zero)
  · rintro rfl; cases Option.some.inj (hl.symm.trans ht.lookup_succ)
  · rintro rfl; cases Option.some.inj (hl.symm.trans ht.lookup_rec)

theorem nat_const_typed (ht : HasNatModel Const quotOn t)
    {U : Nat} {Γ : List LocalDecl} :
    Derives t U .safe Γ (.const natName []) (.const natName []) (.sort (.succ .zero)) :=
  NatWeakHead.nat_const_typed.weakenTheory ht.grows_nat

theorem natZero_typed (ht : HasNatModel Const quotOn t)
    {U : Nat} {Γ : List LocalDecl} :
    Derives t U .safe Γ (.const natZeroName []) (.const natZeroName []) (.const natName []) :=
  NatWeakHead.natZero_typed.weakenTheory ht.grows_nat

theorem natSucc_typed (ht : HasNatModel Const quotOn t)
    {U : Nat} {Γ : List LocalDecl} :
    Derives t U .safe Γ (.const natSuccName []) (.const natSuccName [])
      (.forallE (.const natName []) (.const natName [])) :=
  NatWeakHead.natSucc_typed.weakenTheory ht.grows_nat

theorem natRec_typed (ht : HasNatModel Const quotOn t)
    {U : Nat} {Γ : List LocalDecl} {l : VLevel} (hl : l.WF U) :
    Derives t U .safe Γ (.const natRecName [l]) (.const natRecName [l])
      (natRecType.instL [l]) :=
  (NatWeakHead.natRec_typed hl).weakenTheory ht.grows_nat

theorem natConst_le (ht : HasNatModel Const quotOn t) {ρ : Valuation} {m : TShape}
    (h : LE_InterpWith Const ρ m (.const natName [])) : m ≤ TShape.nat := by
  generalize he : Expr.const natName [] = e at h
  cases h with
  | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
  | const hc =>
    obtain ⟨rfl, rfl⟩ := Expr.const.inj he
    have hc' := (ht.nat_const_iff (Or.inl rfl)).1 hc
    generalize hcn : natName = cn at hc'
    cases hc' with
    | natConst hb => exact hb
    | natZero _ | natSucc _ _ _ => simp [natName, natZeroName, natSuccName] at hcn
  | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he

theorem natZero_le (ht : HasNatModel Const quotOn t) {ρ : Valuation} {m : TShape}
    (h : LE_InterpWith Const ρ m (.const natZeroName [])) : m ≤ TShape.zero := by
  generalize he : Expr.const natZeroName [] = e at h
  cases h with
  | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
  | const hc =>
    obtain ⟨rfl, rfl⟩ := Expr.const.inj he
    have hc' := (ht.nat_const_iff (Or.inr (Or.inl rfl))).1 hc
    generalize hcn : natZeroName = cn at hc'
    cases hc' with
    | natZero hb => exact hb
    | natConst _ | natSucc _ _ _ => simp [natName, natZeroName, natSuccName] at hcn
  | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he

theorem natSucc_app_inv (ht : HasNatModel Const quotOn t) {ρ : Valuation} {m : TShape} {X : Expr}
    (h : LE_InterpWith Const ρ m (.app (.const natSuccName []) X)) :
    m ≤ TShape.bot ∨ ∃ a, LE_InterpWith Const ρ a X ∧ m ≤ TShape.succ a := by
  cases h with
  | bot hb => exact Or.inl hb
  | @app _ f a _ _ _ hf ha hle =>
    generalize he : Expr.const natSuccName [] = e at hf
    cases hf with
    | bot hb =>
      have happ := TShape.app_mono hb (TShape.le_refl a)
      rw [TShape.app_bot_l] at happ
      exact Or.inl (TShape.le_trans hle happ)
    | const hc =>
      obtain ⟨rfl, rfl⟩ := Expr.const.inj he
      have hc' := (ht.nat_const_iff (Or.inr (Or.inr (Or.inl rfl)))).1 hc
      generalize hcn : natSuccName = cn at hc'
      cases hc' with
      | @natSucc n sf _ hd hsf hfle =>
        have hf_nat : LE_Interp (Valuation.nil.push a) f (.const natSuccName []) := .natSucc hd hsf hfle
        have happ_nat : LE_Interp (Valuation.nil.push a) m (.app (.const natSuccName []) (.bvar 0)) :=
          .app hf_nat (.bvar (TShape.le_refl a)) hle
        rcases LE_InterpGen.natSucc_app_inv (ρ := Valuation.nil.push a) happ_nat with hbot | ⟨q, hq, hms⟩
        · exact Or.inl hbot
        · exact Or.inr ⟨a, ha, TShape.le_trans hms (TShape.succ_le_succ_iff.2 (LE_InterpGen.bvar_iff.1 hq))⟩
      | natConst _ | natZero _ => simp [natName, natZeroName, natSuccName] at hcn
    | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he

theorem natRec_fun (ht : HasNatModel Const quotOn t) {ρ : Valuation} {l : VLevel} {m : TShape}
    (h : LE_InterpWith Const ρ m (.const natRecName [l])) : NatRecFun m := by
  generalize he : Expr.const natRecName [l] = e at h
  cases h with
  | bot hb => exact NatRecFun.bot.mono hb
  | const hc =>
    obtain ⟨rfl, rfl⟩ := Expr.const.inj he
    have hc' := (ht.nat_const_iff (Or.inr (Or.inr (Or.inr rfl)))).1 hc
    generalize hcn : natRecName = cn, hls : [l] = ls' at hc'
    cases hc' with
    | natRec hm' _ _ hfun => exact hfun.mono hm'
    | natConst _ | natZero _ | natSucc _ _ _ => cases hls
  | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he

theorem natRec_app4_inv (ht : HasNatModel Const quotOn t) {ρ : Valuation} {l : VLevel}
    {m : TShape} {C Z S T : Expr}
    (h : LE_InterpWith Const ρ m (.app (.app (.app (.app (.const natRecName [l]) C) Z) S) T)) :
    m ≤ TShape.bot ∨
    ∃ mc mz ms mt,
      LE_InterpWith Const ρ mc C ∧ LE_InterpWith Const ρ mz Z ∧
      LE_InterpWith Const ρ ms S ∧ LE_InterpWith Const ρ mt T ∧
      NatRecOut mz ms mt m := by
  cases h with
  | bot hb => exact Or.inl hb
  | @app _ f3 mt _ _ _ h3 hmt hmle =>
    cases h3 with
    | bot hb =>
      exact Or.inl (TShape.le_trans hmle (by have h := TShape.app_mono hb (TShape.le_refl mt); rwa [TShape.app_bot_l] at h))
    | @app _ f2 ms _ _ _ h2 hms h3le =>
      cases h2 with
      | bot hb =>
        exact Or.inl (TShape.le_trans hmle (TShape.le_trans (TShape.app_mono
          (TShape.le_trans h3le (by have h := TShape.app_mono hb (TShape.le_refl ms); rwa [TShape.app_bot_l] at h))
          (TShape.le_refl mt)) (by rw [TShape.app_bot_l]; exact TShape.le_refl _)))
      | @app _ f1 mz _ _ _ h1 hmz h2le =>
        cases h1 with
        | bot hb =>
          have hb2 : f2 ≤ TShape.bot := TShape.le_trans h2le (by have h := TShape.app_mono hb (TShape.le_refl mz); rwa [TShape.app_bot_l] at h)
          have hb3 : f3 ≤ TShape.bot := TShape.le_trans h3le (by have h := TShape.app_mono hb2 (TShape.le_refl ms); rwa [TShape.app_bot_l] at h)
          exact Or.inl (TShape.le_trans hmle (by have h := TShape.app_mono hb3 (TShape.le_refl mt); rwa [TShape.app_bot_l] at h))
        | @app _ f0 mc _ _ _ h0 hmc h1le =>
          have hfun := ht.natRec_fun h0
          have hout_le : m ≤ TShape.app (TShape.app (TShape.app (TShape.app f0 mc) mz) ms) mt :=
            TShape.le_trans hmle (TShape.app_mono
              (TShape.le_trans h3le (TShape.app_mono
                (TShape.le_trans h2le (TShape.app_mono h1le (TShape.le_refl _)))
                (TShape.le_refl _)))
              (TShape.le_refl _))
          exact Or.inr ⟨mc, mz, ms, mt, hmc, hmz, hms, hmt, (hfun mc mz ms mt).mono_out hout_le⟩

theorem le_interp_to0 (ht : HasNatModel Const quotOn t) {ρ : Valuation} {m : TShape} {e : Expr}
    (hne : OnlyNatNoRec e) (h : LE_InterpWith Const ρ m e) : LE_Interp0 ρ m e := by
  induction h with
  | bot hb => exact .bot hb
  | bvar hb => exact .bvar hb
  | sort hb => exact .sort hb
  | @const _ m c ls hc =>
    have hc' : NatConstFull m c ls :=
      (ht.nat_const_iff (by rcases hne with rfl | rfl | rfl <;> simp)).1 hc
    cases hc' with
    | natConst hb => exact .natConst hb
    | natZero hb => exact .natZero hb
    | natSucc hd hs hb => exact .natSucc hd hs hb
    | natRec _ _ _ _ => rcases hne with h | h | h <;> simp [natName, natZeroName, natSuccName, natRecName, Lean4Lean.recName] at h
  | app _ _ hb ihf iha => exact .app (ihf hne.1) (iha hne.2) hb
  | lam _ hd _ hle iha ihb => exact .lam (iha hne.1) hd (fun x hx => ihb x hx hne.2) hle
  | forallE _ _ hd _ hle ihb ihb' ihbody =>
    exact .forallE (ihb hne.1) (ihb' hne.1) hd (fun x hx => ihbody x hx hne.2) hle

theorem le_interp_iff_nat (ht : HasNatModel Const quotOn t) {ρ : Valuation} {m : TShape} {e : Expr}
    (hne : OnlyNat e) : LE_InterpWith Const ρ m e ↔ LE_Interp ρ m e := by
  rw [← LE_InterpWith.iff_LE_Interp]
  constructor
  · intro h
    induction h with
    | bot hb => exact .bot hb
    | bvar hb => exact .bvar hb
    | sort hb => exact .sort hb
    | const hc => exact .const ((ht.nat_const_iff hne).1 hc)
    | app _ _ hb ihf iha => exact .app (ihf hne.1) (iha hne.2) hb
    | lam _ hd _ hle iha ihb => exact .lam (iha hne.1) hd (fun x hx => ihb x hx hne.2) hle
    | forallE _ _ hd _ hle ihb ihb' ihbody =>
      exact .forallE (ihb hne.1) (ihb' hne.1) hd (fun x hx => ihbody x hx hne.2) hle
  · intro h
    induction h with
    | bot hb => exact .bot hb
    | bvar hb => exact .bvar hb
    | sort hb => exact .sort hb
    | const hc => exact .const ((ht.nat_const_iff hne).2 hc)
    | app _ _ hb ihf iha => exact .app (ihf hne.1) (iha hne.2) hb
    | lam _ hd _ hle iha ihb => exact .lam (iha hne.1) hd (fun x hx => ihb x hx hne.2) hle
    | forallE _ _ hd _ hle ihb ihb' ihbody =>
      exact .forallE (ihb hne.1) (ihb' hne.1) hd (fun x hx => ihbody x hx hne.2) hle

theorem le_interp_of0 (ht : HasNatModel Const quotOn t) {ρ : Valuation} {m : TShape} {e : Expr}
    (h : LE_Interp0 ρ m e) : LE_InterpWith Const ρ m e := by
  induction h with
  | bot hb => exact .bot hb
  | bvar hb => exact .bvar hb
  | sort hb => exact .sort hb
  | natConst hb => exact .const ((ht.nat_const_iff (Or.inl rfl)).2 (.natConst hb))
  | natZero hb => exact .const ((ht.nat_const_iff (Or.inr (Or.inl rfl))).2 (.natZero hb))
  | natSucc hd hs hb => exact .const ((ht.nat_const_iff (Or.inr (Or.inr (Or.inl rfl)))).2 (.natSucc hd hs hb))
  | natRec _ _ hr _ => exact False.elim hr
  | app _ _ hb ihf iha => exact .app ihf iha hb
  | lam _ hd _ hle iha ihb => exact .lam iha hd ihb hle
  | forallE _ _ hd _ hle ihb ihb' ihbody => exact .forallE ihb ihb' hd ihbody hle

end HasNatModel

namespace NatShapeModel

theorem lookup_nat {t : Theory} (ht : NatShapeModel t) :
    t.visible.lookup natName = some natInductInfo :=
  ht.grows_nat.visible.lookup natTheory_lookup_nat

theorem lookup_zero {t : Theory} (ht : NatShapeModel t) :
    t.visible.lookup natZeroName = some natZeroInfo :=
  ht.grows_nat.visible.lookup natTheory_lookup_zero

theorem lookup_succ {t : Theory} (ht : NatShapeModel t) :
    t.visible.lookup natSuccName = some natSuccInfo :=
  ht.grows_nat.visible.lookup natTheory_lookup_succ

theorem lookup_rec {t : Theory} (ht : NatShapeModel t) :
    t.visible.lookup natRecName = some natRecInfo :=
  ht.grows_nat.visible.lookup natTheory_lookup_rec

theorem single_ctor_nonNat {t : Theory} (ht : NatShapeModel t)
    {tn indU T nP nI nN allNms isRec isRefl uInd ctorNm}
    (hl : t.visible.lookup tn =
      some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd)) :
    tn ≠ natName ∧ tn ≠ natZeroName ∧ tn ≠ natSuccName ∧ tn ≠ natRecName :=
  (@NatShapeModel.toHasNatModel t ht).single_ctor_nonNat hl

theorem nat_const_typed {t : Theory} (ht : NatShapeModel t)
    {U : Nat} {Γ : List LocalDecl} :
    Derives t U .safe Γ (.const natName []) (.const natName []) (.sort (.succ .zero)) :=
  NatWeakHead.nat_const_typed.weakenTheory ht.grows_nat

theorem natZero_typed {t : Theory} (ht : NatShapeModel t)
    {U : Nat} {Γ : List LocalDecl} :
    Derives t U .safe Γ (.const natZeroName []) (.const natZeroName []) (.const natName []) :=
  NatWeakHead.natZero_typed.weakenTheory ht.grows_nat

theorem natSucc_typed {t : Theory} (ht : NatShapeModel t)
    {U : Nat} {Γ : List LocalDecl} :
    Derives t U .safe Γ (.const natSuccName []) (.const natSuccName [])
      (.forallE (.const natName []) (.const natName [])) :=
  NatWeakHead.natSucc_typed.weakenTheory ht.grows_nat

theorem natRec_typed {t : Theory} (ht : NatShapeModel t)
    {U : Nat} {Γ : List LocalDecl} {l : VLevel} (hl : l.WF U) :
    Derives t U .safe Γ (.const natRecName [l]) (.const natRecName [l])
      (natRecType.instL [l]) :=
  (NatWeakHead.natRec_typed hl).weakenTheory ht.grows_nat

theorem inst_congr_type {t : Theory} (ht : NatShapeModel t)
    {U : Nat} {Γ : List LocalDecl} {A a a' B : Expr} {u v : VLevel}
    (hA : Derives t U .safe Γ A A (.sort u))
    (ha : Derives t U .safe Γ a a' A)
    (hB : Derives t U .safe (.cdecl A :: Γ) B B (.sort v)) :
    Derives t U .safe Γ (B.inst a) (B.inst a') (.sort v) :=
  (@NatShapeModel.toHasNatModel t ht).toShapeModel.inst_congr_type hA ha hB

theorem inst_congr {t : Theory} (ht : NatShapeModel t)
    {U : Nat} {Γ : List LocalDecl} {A a a' e B : Expr} {u v : VLevel}
    (hA : Derives t U .safe Γ A A (.sort u))
    (ha : Derives t U .safe Γ a a' A)
    (he : Derives t U .safe (.cdecl A :: Γ) e e B)
    (hB : Derives t U .safe (.cdecl A :: Γ) B B (.sort v)) :
    Derives t U .safe Γ (e.inst a) (e.inst a') (B.inst a) :=
  (@NatShapeModel.toHasNatModel t ht).toShapeModel.inst_congr hA ha he hB

theorem change_ldecl_val {t : Theory} (ht : NatShapeModel t)
    {U : Nat} {Γ : List LocalDecl} {A v v' x y T : Expr}
    (hvv' : Derives t U .safe Γ v v' A)
    (h : Derives t U .safe (.ldecl A v :: Γ) x y T) :
    Derives t U .safe (.ldecl A v' :: Γ) x y T :=
  (@NatShapeModel.toHasNatModel t ht).toShapeModel.change_ldecl_val hvv' h

theorem change_ldecl {t : Theory} (ht : NatShapeModel t)
    {U : Nat} {Γ : List LocalDecl} {A A' v v' x y T : Expr} {u : VLevel}
    (hAA' : Derives t U .safe Γ A A' (.sort u))
    (hvv' : Derives t U .safe Γ v v' A)
    (h : Derives t U .safe (.ldecl A v :: Γ) x y T) :
    Derives t U .safe (.ldecl A' v' :: Γ) x y T :=
  (@NatShapeModel.toHasNatModel t ht).toShapeModel.change_ldecl hAA' hvv' h

theorem ctx_fits {t : Theory} (ht : NatShapeModel t)
    {U : Nat} {Γ : List LocalDecl} (hctx : SafeCtx t U Γ) :
    Valuation.Fits Γ Valuation.nil :=
  FitsWith.iff_Fits.1 ((@NatShapeModel.toHasNatModel t ht).toShapeModel.ctx_fits hctx)

end NatShapeModel

theorem Path.subst_self {t : Theory} (ht : NatShapeModel t)
    {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} {A B : Expr}
    (p : Path t U Γ A B) (S : SafeSubstSelf t U Γ₀ σ Γ) :
    Path t U Γ₀ (esubst σ A) (esubst σ B) :=
  (@NatShapeModel.toHasNatModel t ht).toShapeModel.path_subst_self p S

private theorem inst_liftN_succ_self (e x : Expr) (n : Nat) :
    (e.liftN (n + 1) 0).inst x n = e.liftN n 0 :=
  Expr.inst_liftN_gap e x n 0 n (Nat.zero_le _) (by omega)

private theorem lift_lift_eq (e : Expr) :
    e.lift.lift = e.liftN 2 0 :=
  Expr.liftN_liftN_merge e 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _)

private theorem beta3_gen {t : Theory} {U : Nat} {Γ : List LocalDecl}
    {A₁ A₂ A₃ body R a₁ a₂ a₃ : Expr}
    (hclosed : EnvClosed t.visible t.equations)
    (hA₂ : ∃ u, Derives t U .safe (.cdecl A₁ :: Γ) A₂ A₂ (.sort u))
    (hA₃ : ∃ u, Derives t U .safe (.cdecl A₂ :: .cdecl A₁ :: Γ) A₃ A₃ (.sort u))
    (hbody : Derives t U .safe (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) body body R)
    (ha₁ : Derives t U .safe Γ a₁ a₁ A₁)
    (ha₂ : Derives t U .safe Γ a₂ a₂ (A₂.inst a₁))
    (ha₃ : Derives t U .safe Γ a₃ a₃ ((A₃.inst a₁ 1).inst a₂)) :
    Derives t U .safe Γ
      (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ body))) a₁) a₂) a₃)
      (((body.inst a₁ 2).inst a₂ 1).inst a₃)
      (((R.inst a₁ 2).inst a₂ 1).inst a₃) := by
  obtain ⟨u₃, hA₃'⟩ := hA₃
  obtain ⟨u₂, hA₂'⟩ := hA₂
  have hlam3 := Derives.lamDF hA₃' hbody
  have hlam2 := Derives.lamDF hA₂' hlam3
  have hb1 : Derives t U .safe Γ (.app (.lam A₁ (.lam A₂ (.lam A₃ body))) a₁)
      (.lam (A₂.inst a₁) (.lam (A₃.inst a₁ 1) (body.inst a₁ 2)))
      (.forallE (A₂.inst a₁) (.forallE (A₃.inst a₁ 1) (R.inst a₁ 2))) := by
    simpa [Expr.inst] using Derives.beta hlam2 ha₁
  have hb1_app := Derives.appDF hb1 ha₂
  have hlam3_i1 : Derives t U .safe (.cdecl (A₂.inst a₁) :: Γ)
      (.lam (A₃.inst a₁ 1) (body.inst a₁ 2)) (.lam (A₃.inst a₁ 1) (body.inst a₁ 2))
      (.forallE (A₃.inst a₁ 1) (R.inst a₁ 2)) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hlam3.supply hclosed (d := .cdecl A₁) ha₁ (InstCtx.succ InstCtx.zero)
  have hb2 : Derives t U .safe Γ
      (.app (.lam (A₂.inst a₁) (.lam (A₃.inst a₁ 1) (body.inst a₁ 2))) a₂)
      (.lam ((A₃.inst a₁ 1).inst a₂) ((body.inst a₁ 2).inst a₂ 1))
      (.forallE ((A₃.inst a₁ 1).inst a₂) ((R.inst a₁ 2).inst a₂ 1)) := by
    simpa [Expr.inst] using Derives.beta hlam3_i1 ha₂
  have h12 := hb1_app.trans hb2
  have h12_app := Derives.appDF h12 ha₃
  have hbody_i1 : Derives t U .safe (.cdecl (A₃.inst a₁ 1) :: .cdecl (A₂.inst a₁) :: Γ)
      (body.inst a₁ 2) (body.inst a₁ 2) (R.inst a₁ 2) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hbody.supply hclosed (d := .cdecl A₁) ha₁ (InstCtx.succ (InstCtx.succ InstCtx.zero))
  have hbody_i12 : Derives t U .safe (.cdecl ((A₃.inst a₁ 1).inst a₂) :: Γ)
      ((body.inst a₁ 2).inst a₂ 1) ((body.inst a₁ 2).inst a₂ 1) ((R.inst a₁ 2).inst a₂ 1) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hbody_i1.supply hclosed (d := .cdecl (A₂.inst a₁)) ha₂ (InstCtx.succ InstCtx.zero)
  exact h12_app.trans (Derives.beta hbody_i12 ha₃)

private theorem beta4_gen {t : Theory} {U : Nat} {Γ : List LocalDecl}
    {A₁ A₂ A₃ A₄ body R a₁ a₂ a₃ a₄ : Expr}
    (hclosed : EnvClosed t.visible t.equations)
    (hA₂ : ∃ u, Derives t U .safe (.cdecl A₁ :: Γ) A₂ A₂ (.sort u))
    (hA₃ : ∃ u, Derives t U .safe (.cdecl A₂ :: .cdecl A₁ :: Γ) A₃ A₃ (.sort u))
    (hA₄ : ∃ u, Derives t U .safe (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) A₄ A₄ (.sort u))
    (hbody : Derives t U .safe (.cdecl A₄ :: .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) body body R)
    (ha₁ : Derives t U .safe Γ a₁ a₁ A₁)
    (ha₂ : Derives t U .safe Γ a₂ a₂ (A₂.inst a₁))
    (ha₃ : Derives t U .safe Γ a₃ a₃ ((A₃.inst a₁ 1).inst a₂))
    (ha₄ : Derives t U .safe Γ a₄ a₄ (((A₄.inst a₁ 2).inst a₂ 1).inst a₃)) :
    Derives t U .safe Γ
      (.app (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ body)))) a₁) a₂) a₃) a₄)
      ((((body.inst a₁ 3).inst a₂ 2).inst a₃ 1).inst a₄)
      ((((R.inst a₁ 3).inst a₂ 2).inst a₃ 1).inst a₄) := by
  obtain ⟨u₄, hA₄'⟩ := hA₄
  have hlam4 := Derives.lamDF hA₄' hbody
  have h3 := beta3_gen hclosed hA₂ hA₃ hlam4 ha₁ ha₂ ha₃
  have h3_app : Derives t U .safe Γ
      (.app (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ body)))) a₁) a₂) a₃) a₄)
      (.app (.lam (((A₄.inst a₁ 2).inst a₂ 1).inst a₃) (((body.inst a₁ 3).inst a₂ 2).inst a₃ 1)) a₄)
      ((((R.inst a₁ 3).inst a₂ 2).inst a₃ 1).inst a₄) := by
    simpa [Expr.inst] using Derives.appDF h3 ha₄
  have hbody1 : Derives t U .safe (.cdecl (A₄.inst a₁ 2) :: .cdecl (A₃.inst a₁ 1) :: .cdecl (A₂.inst a₁) :: Γ)
      (body.inst a₁ 3) (body.inst a₁ 3) (R.inst a₁ 3) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hbody.supply hclosed (d := .cdecl A₁) ha₁ (InstCtx.succ (InstCtx.succ (InstCtx.succ InstCtx.zero)))
  have hbody12 : Derives t U .safe (.cdecl ((A₄.inst a₁ 2).inst a₂ 1) :: .cdecl ((A₃.inst a₁ 1).inst a₂) :: Γ)
      ((body.inst a₁ 3).inst a₂ 2) ((body.inst a₁ 3).inst a₂ 2) ((R.inst a₁ 3).inst a₂ 2) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hbody1.supply hclosed (d := .cdecl (A₂.inst a₁)) ha₂ (InstCtx.succ (InstCtx.succ InstCtx.zero))
  have hbody123 : Derives t U .safe (.cdecl (((A₄.inst a₁ 2).inst a₂ 1).inst a₃) :: Γ)
      (((body.inst a₁ 3).inst a₂ 2).inst a₃ 1) (((body.inst a₁ 3).inst a₂ 2).inst a₃ 1)
      (((R.inst a₁ 3).inst a₂ 2).inst a₃ 1) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hbody12.supply hclosed (d := .cdecl ((A₃.inst a₁ 1).inst a₂)) ha₃ (InstCtx.succ InstCtx.zero)
  exact h3_app.trans (Derives.beta hbody123 ha₄)

/-- `Nat.rec.{l} m z s Nat.zero ≡ z` in any closed theory growing `natTheory`. -/
theorem natRecZero_derives_of_grows {t : Theory} (hgrow : Grows natTheory t)
    (hclosed : EnvClosed t.visible t.equations)
    {U : Nat} {Γ : List LocalDecl} {l : VLevel} {m z s : Expr}
    (hl : l.WF U)
    (hm : Derives t U .safe Γ m m (.forallE (.const natName []) (.sort l)))
    (hz : Derives t U .safe Γ z z (.app m (.const natZeroName [])))
    (hs : Derives t U .safe Γ s s
      (.forallE (.const natName [])
        (.forallE (.app m.lift (.bvar 0))
          (.app m.lift.lift (.app (.const natSuccName []) (.bvar 1)))))) :
    Derives t U .safe Γ
      (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.const natZeroName []))
      z (.app m (.const natZeroName [])) := by
  let A₁ : Expr := .forallE (.const natName []) (.sort l)
  let A₂ : Expr := .app (.bvar 0) (.const natZeroName [])
  let A₃ : Expr := .forallE (.const natName [])
    (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))
  let R : Expr := .app (.bvar 2) (.const natZeroName [])
  let lhsBody : Expr :=
    .app (.app (.app (.app (.const natRecName [l]) (.bvar 2)) (.bvar 1)) (.bvar 0))
      (.const natZeroName [])
  have hA₂_form : Derives t U .safe (.cdecl A₁ :: Γ) A₂ A₂ (.sort l) := by
    have hm0 : Derives t U .safe (.cdecl A₁ :: Γ) (.bvar 0) (.bvar 0) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl A₁ :: Γ) .zeroC)
    simpa [A₂, Expr.inst] using Derives.appDF hm0 (NatWeakHead.natZero_typed.weakenTheory hgrow)
  have hA₃_form : Derives t U .safe (.cdecl A₂ :: .cdecl A₁ :: Γ) A₃ A₃
      (.sort (.imax (.succ .zero) (.imax l l))) := by
    have hm2 : Derives t U .safe (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.bvar 2) (.bvar 2) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe)
          (Γ := .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
          (.succ (.succ .zeroC)))
    have hn0 : Derives t U .safe (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.bvar 0) (.bvar 0) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe)
          (Γ := .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) .zeroC)
    have hmn : Derives t U .safe (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm2 hn0
    have hm3 : Derives t U .safe
        (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.bvar 3) (.bvar 3) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe)
          (Γ := .cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
          (.succ (.succ (.succ .zeroC))))
    have hn1 : Derives t U .safe
        (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.bvar 1) (.bvar 1) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe)
          (Γ := .cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
          (.succ .zeroC))
    have hsn1 : Derives t U .safe
        (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.app (.const natSuccName []) (.bvar 1)) (.app (.const natSuccName []) (.bvar 1))
        (.const natName []) := by
      simpa [Expr.inst] using Derives.appDF (NatWeakHead.natSucc_typed.weakenTheory hgrow) hn1
    have hmsn1 : Derives t U .safe
        (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))
        (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm3 hsn1
    exact Derives.forallEDF (NatWeakHead.nat_const_typed.weakenTheory hgrow) (Derives.forallEDF hmn hmsn1)
  have hctx_m : Derives t U .safe (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ)
      (.bvar 2) (.bvar 2) A₁ := by
    simpa [A₁, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe)
        (Γ := .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.succ (.succ .zeroC)))
  have hctx_z : Derives t U .safe (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ)
      (.bvar 1) (.bvar 1) R := by
    simpa [A₂, R, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe)
        (Γ := .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.succ .zeroC))
  have hctx_s : Derives t U .safe (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ)
      (.bvar 0) (.bvar 0) A₃.lift :=
    Derives.bvar .zeroC
  have hlhsBody : Derives t U .safe (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ)
      lhsBody lhsBody R := by
    have hr := (NatWeakHead.natRec_typed (U := U) (Γ := .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) hl).weakenTheory hgrow
    have hr1 := Derives.appDF hr hctx_m
    have hr2 := Derives.appDF hr1 (by
      simpa [natRecType, R, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN,
        Expr.liftN_bvar, Expr.liftN_zero] using hctx_z)
    have hr3 := Derives.appDF hr2 (by
      simpa [natRecType, A₃, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN,
        Expr.liftN_bvar, Expr.liftN_zero] using hctx_s)
    simpa [lhsBody, natRecType, R, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.lift,
      Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using Derives.appDF hr3 (NatWeakHead.natZero_typed.weakenTheory hgrow)
  have hex := Derives.extra (t := t) (U := U) (safety := .safe) (Γ := Γ)
    (df := natRecZeroEq) (ls := [l])
    (hgrow.laws (natTheory_equations_iff.2 (Or.inl rfl)))
    (by decide)
    (by simp [natRecZeroEq, Expr.LevelWF, VLevel.WF])
    (by simp [natRecZeroEq, Expr.LevelWF, VLevel.WF])
    (by simp [natRecZeroEq, Expr.LevelWF, VLevel.WF])
    (by intro u hu; cases hu with | head => exact hl | tail _ hm' => cases hm')
    rfl
  have hex_app : Derives t U .safe Γ
      (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ lhsBody))) m) z) s)
      (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.bvar 1)))) m) z) s)
      (.app m (.const natZeroName [])) := by
    have h3 := Derives.appDF (Derives.appDF (Derives.appDF hex hm)
      (by simpa [natRecZeroEq, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.liftN_zero] using hz))
      (by simpa [natRecZeroEq, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
        inst_liftN_succ_self, lift_lift_eq, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hs)
    simpa [A₁, A₂, A₃, lhsBody, natRecZeroEq, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
      inst_liftN_succ_self, lift_lift_eq, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using h3
  have hbL : Derives t U .safe Γ
      (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ lhsBody))) m) z) s)
      (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.const natZeroName []))
      (.app m (.const natZeroName [])) := by
    simpa [lhsBody, R, Expr.inst, Expr.instVar, inst_liftN_succ_self, lift_lift_eq,
      Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.inst_lift_self, Expr.liftN_zero] using
      beta3_gen hclosed ⟨l, hA₂_form⟩ ⟨_, hA₃_form⟩ hlhsBody hm
        (by simpa [A₂, Expr.inst, Expr.instVar, Expr.liftN_zero] using hz)
        (by simpa [A₃, Expr.inst, Expr.instVar, inst_liftN_succ_self, lift_lift_eq,
          Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hs)
  have hbR : Derives t U .safe Γ
      (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.bvar 1)))) m) z) s)
      z (.app m (.const natZeroName [])) := by
    simpa [R, Expr.inst, Expr.instVar, inst_liftN_succ_self, lift_lift_eq,
      Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.inst_lift_self, Expr.liftN_zero] using
      beta3_gen hclosed ⟨l, hA₂_form⟩ ⟨_, hA₃_form⟩ hctx_z hm
        (by simpa [A₂, Expr.inst, Expr.instVar, Expr.liftN_zero] using hz)
        (by simpa [A₃, Expr.inst, Expr.instVar, inst_liftN_succ_self, lift_lift_eq,
          Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hs)
  exact hbL.symm.trans (hex_app.trans hbR)

/-- `Nat.rec.{l} m z s (Nat.succ k) ≡ s k (Nat.rec.{l} m z s k)` in any closed theory growing `natTheory`. -/
theorem natRecSucc_derives_of_grows {t : Theory} (hgrow : Grows natTheory t)
    (hclosed : EnvClosed t.visible t.equations)
    {U : Nat} {Γ : List LocalDecl} {l : VLevel} {m z s k : Expr}
    (hl : l.WF U)
    (hm : Derives t U .safe Γ m m (.forallE (.const natName []) (.sort l)))
    (hz : Derives t U .safe Γ z z (.app m (.const natZeroName [])))
    (hs : Derives t U .safe Γ s s
      (.forallE (.const natName [])
        (.forallE (.app m.lift (.bvar 0))
          (.app m.lift.lift (.app (.const natSuccName []) (.bvar 1))))))
    (hk : Derives t U .safe Γ k k (.const natName [])) :
    Derives t U .safe Γ
      (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.app (.const natSuccName []) k))
      (.app (.app s k) (.app (.app (.app (.app (.const natRecName [l]) m) z) s) k))
      (.app m (.app (.const natSuccName []) k)) := by
  let A₁ : Expr := .forallE (.const natName []) (.sort l)
  let A₂ : Expr := .app (.bvar 0) (.const natZeroName [])
  let A₃ : Expr := .forallE (.const natName [])
    (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))
  let A₄ : Expr := .const natName []
  let R : Expr := .app (.bvar 3) (.app (.const natSuccName []) (.bvar 0))
  let recK : Expr :=
    .app (.app (.app (.app (.const natRecName [l]) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)
  let lhsBody : Expr :=
    .app (.app (.app (.app (.const natRecName [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
      (.app (.const natSuccName []) (.bvar 0))
  let rhsBody : Expr := .app (.app (.bvar 1) (.bvar 0)) recK
  have hA₂_form : Derives t U .safe (.cdecl A₁ :: Γ) A₂ A₂ (.sort l) := by
    have hm0 : Derives t U .safe (.cdecl A₁ :: Γ) (.bvar 0) (.bvar 0) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl A₁ :: Γ) .zeroC)
    simpa [A₂, Expr.inst] using Derives.appDF hm0 (NatWeakHead.natZero_typed.weakenTheory hgrow)
  have hA₃_form : Derives t U .safe (.cdecl A₂ :: .cdecl A₁ :: Γ) A₃ A₃
      (.sort (.imax (.succ .zero) (.imax l l))) := by
    have hm2 : Derives t U .safe (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.bvar 2) (.bvar 2) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe)
          (Γ := .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
          (.succ (.succ .zeroC)))
    have hn0 : Derives t U .safe (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.bvar 0) (.bvar 0) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe)
          (Γ := .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) .zeroC)
    have hmn : Derives t U .safe (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm2 hn0
    have hm3 : Derives t U .safe
        (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.bvar 3) (.bvar 3) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe)
          (Γ := .cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
          (.succ (.succ (.succ .zeroC))))
    have hn1 : Derives t U .safe
        (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.bvar 1) (.bvar 1) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe)
          (Γ := .cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
          (.succ .zeroC))
    have hsn1 : Derives t U .safe
        (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.app (.const natSuccName []) (.bvar 1)) (.app (.const natSuccName []) (.bvar 1))
        (.const natName []) := by
      simpa [Expr.inst] using Derives.appDF (NatWeakHead.natSucc_typed.weakenTheory hgrow) hn1
    have hmsn1 : Derives t U .safe
        (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))
        (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm3 hsn1
    exact Derives.forallEDF (NatWeakHead.nat_const_typed.weakenTheory hgrow) (Derives.forallEDF hmn hmsn1)
  have hA₄_form : Derives t U .safe (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ)
      A₄ A₄ (.sort (.succ .zero)) := (NatWeakHead.nat_const_typed.weakenTheory hgrow)
  let Γ4 : List LocalDecl := .cdecl A₄ :: .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ
  have hctx_m : Derives t U .safe Γ4 (.bvar 3) (.bvar 3) A₁ := by
    simpa [Γ4, A₁, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4)
        (.succ (.succ (.succ .zeroC))))
  have hctx_z : Derives t U .safe Γ4 (.bvar 2) (.bvar 2) (.app (.bvar 3) (.const natZeroName [])) := by
    simpa [Γ4, A₂, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4)
        (.succ (.succ .zeroC)))
  have hctx_s : Derives t U .safe Γ4 (.bvar 1) (.bvar 1)
      (.forallE (.const natName [])
        (.forallE (.app (.bvar 4) (.bvar 0))
          (.app (.bvar 5) (.app (.const natSuccName []) (.bvar 1))))) := by
    simpa [Γ4, A₃, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4)
        (.succ .zeroC))
  have hctx_n : Derives t U .safe Γ4 (.bvar 0) (.bvar 0) (.const natName []) := by
    simpa [Γ4, A₄, Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) .zeroC)
  have hr3 : Derives t U .safe Γ4
      (.app (.app (.app (.const natRecName [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
      (.app (.app (.app (.const natRecName [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
      (.forallE (.const natName []) (.app (.bvar 4) (.bvar 0))) := by
    have hr := (NatWeakHead.natRec_typed (U := U) (Γ := Γ4) hl).weakenTheory hgrow
    have hr1 := Derives.appDF hr hctx_m
    have hr2 := Derives.appDF hr1 (by
      simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN,
        Expr.liftN_bvar, Expr.liftN_zero] using hctx_z)
    simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN,
      Expr.liftN_bvar, Expr.liftN_zero] using
      Derives.appDF hr2 (by
        simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN,
          Expr.liftN_bvar, Expr.liftN_zero] using hctx_s)
  have hsn : Derives t U .safe Γ4
      (.app (.const natSuccName []) (.bvar 0)) (.app (.const natSuccName []) (.bvar 0))
      (.const natName []) := by
    simpa [Expr.inst] using Derives.appDF (NatWeakHead.natSucc_typed.weakenTheory hgrow) hctx_n
  have hlhsBody : Derives t U .safe Γ4 lhsBody lhsBody R := by
    simpa [lhsBody, R, Expr.inst, Expr.instVar, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using
      Derives.appDF hr3 hsn
  have hrecK : Derives t U .safe Γ4 recK recK (.app (.bvar 3) (.bvar 0)) := by
    simpa [recK, Expr.inst, Expr.instVar, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using
      Derives.appDF hr3 hctx_n
  have hrhsBody : Derives t U .safe Γ4 rhsBody rhsBody R := by
    have hs1 : Derives t U .safe Γ4 (.app (.bvar 1) (.bvar 0)) (.app (.bvar 1) (.bvar 0))
        (.forallE (.app (.bvar 3) (.bvar 0)) (.app (.bvar 4) (.app (.const natSuccName []) (.bvar 1)))) := by
      simpa [Expr.inst, Expr.instVar, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using
        Derives.appDF hctx_s hctx_n
    have hs2 := Derives.appDF hs1 hrecK
    simpa [rhsBody, R, Expr.inst, Expr.instVar, Expr.liftN_zero] using hs2
  have hex := Derives.extra (t := t) (U := U) (safety := .safe) (Γ := Γ)
    (df := natRecSuccEq) (ls := [l])
    (hgrow.laws (natTheory_equations_iff.2 (Or.inr rfl)))
    (by decide)
    (by simp [natRecSuccEq, Expr.LevelWF, VLevel.WF])
    (by simp [natRecSuccEq, Expr.LevelWF, VLevel.WF])
    (by simp [natRecSuccEq, Expr.LevelWF, VLevel.WF])
    (by intro u hu; cases hu with | head => exact hl | tail _ hm' => cases hm')
    rfl
  have hex_app : Derives t U .safe Γ
      (.app (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ lhsBody)))) m) z) s) k)
      (.app (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ rhsBody)))) m) z) s) k)
      (.app m (.app (.const natSuccName []) k)) := by
    have h4 := Derives.appDF (Derives.appDF (Derives.appDF (Derives.appDF hex hm)
      (by simpa [natRecSuccEq, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.liftN_zero] using hz))
      (by simpa [natRecSuccEq, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
        inst_liftN_succ_self, lift_lift_eq, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hs))
      (by simpa [natRecSuccEq, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
        inst_liftN_succ_self, lift_lift_eq, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hk)
    simpa [A₁, A₂, A₃, A₄, lhsBody, rhsBody, recK, natRecSuccEq, Expr.instL, VLevel.inst, Expr.inst,
      Expr.instVar, inst_liftN_succ_self, lift_lift_eq, Expr.lift, Expr.liftN, Expr.liftN_bvar,
      Expr.liftN_zero] using h4
  have hbL : Derives t U .safe Γ
      (.app (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ lhsBody)))) m) z) s) k)
      (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.app (.const natSuccName []) k))
      (.app m (.app (.const natSuccName []) k)) := by
    simpa [lhsBody, R, Expr.inst, Expr.instVar, inst_liftN_succ_self, lift_lift_eq,
      Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.inst_lift_self, Expr.liftN_zero] using
      beta4_gen hclosed ⟨l, hA₂_form⟩ ⟨_, hA₃_form⟩ ⟨_, hA₄_form⟩ hlhsBody hm
        (by simpa [A₂, Expr.inst, Expr.instVar, Expr.liftN_zero] using hz)
        (by simpa [A₃, Expr.inst, Expr.instVar, inst_liftN_succ_self, lift_lift_eq,
          Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hs)
        (by simpa [A₄, Expr.inst, Expr.instVar, Expr.liftN_zero] using hk)
  have hbR : Derives t U .safe Γ
      (.app (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ rhsBody)))) m) z) s) k)
      (.app (.app s k) (.app (.app (.app (.app (.const natRecName [l]) m) z) s) k))
      (.app m (.app (.const natSuccName []) k)) := by
    simpa [rhsBody, recK, R, Expr.inst, Expr.instVar, inst_liftN_succ_self, lift_lift_eq,
      Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.inst_lift_self, Expr.liftN_zero] using
      beta4_gen hclosed ⟨l, hA₂_form⟩ ⟨_, hA₃_form⟩ ⟨_, hA₄_form⟩ hrhsBody hm
        (by simpa [A₂, Expr.inst, Expr.instVar, Expr.liftN_zero] using hz)
        (by simpa [A₃, Expr.inst, Expr.instVar, inst_liftN_succ_self, lift_lift_eq,
          Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hs)
        (by simpa [A₄, Expr.inst, Expr.instVar, Expr.liftN_zero] using hk)
  exact hbL.symm.trans (hex_app.trans hbR)


theorem HasNatModel.natRecZero_derives
    {Const : TShape → Name → List VLevel → Prop} {quotOn : Bool} {t : Theory}
    (ht : HasNatModel Const quotOn t)
    {U : Nat} {Γ : List LocalDecl} {l : VLevel} {m z s : Expr}
    (hl : l.WF U)
    (hm : Derives t U .safe Γ m m (.forallE (.const natName []) (.sort l)))
    (hz : Derives t U .safe Γ z z (.app m (.const natZeroName [])))
    (hs : Derives t U .safe Γ s s
      (.forallE (.const natName [])
        (.forallE (.app m.lift (.bvar 0))
          (.app m.lift.lift (.app (.const natSuccName []) (.bvar 1)))))) :
    Derives t U .safe Γ
      (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.const natZeroName []))
      z (.app m (.const natZeroName [])) :=
  natRecZero_derives_of_grows ht.grows_nat ht.closed hl hm hz hs

theorem HasNatModel.natRecSucc_derives
    {Const : TShape → Name → List VLevel → Prop} {quotOn : Bool} {t : Theory}
    (ht : HasNatModel Const quotOn t)
    {U : Nat} {Γ : List LocalDecl} {l : VLevel} {m z s k : Expr}
    (hl : l.WF U)
    (hm : Derives t U .safe Γ m m (.forallE (.const natName []) (.sort l)))
    (hz : Derives t U .safe Γ z z (.app m (.const natZeroName [])))
    (hs : Derives t U .safe Γ s s
      (.forallE (.const natName [])
        (.forallE (.app m.lift (.bvar 0))
          (.app m.lift.lift (.app (.const natSuccName []) (.bvar 1))))))
    (hk : Derives t U .safe Γ k k (.const natName [])) :
    Derives t U .safe Γ
      (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.app (.const natSuccName []) k))
      (.app (.app s k) (.app (.app (.app (.app (.const natRecName [l]) m) z) s) k))
      (.app m (.app (.const natSuccName []) k)) :=
  natRecSucc_derives_of_grows ht.grows_nat ht.closed hl hm hz hs hk

theorem NatShapeModel.natRecZero_derives {t : Theory} (ht : NatShapeModel t)
    {U : Nat} {Γ : List LocalDecl} {l : VLevel} {m z s : Expr}
    (hl : l.WF U)
    (hm : Derives t U .safe Γ m m (.forallE (.const natName []) (.sort l)))
    (hz : Derives t U .safe Γ z z (.app m (.const natZeroName [])))
    (hs : Derives t U .safe Γ s s
      (.forallE (.const natName [])
        (.forallE (.app m.lift (.bvar 0))
          (.app m.lift.lift (.app (.const natSuccName []) (.bvar 1)))))) :
    Derives t U .safe Γ
      (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.const natZeroName []))
      z (.app m (.const natZeroName [])) :=
  natRecZero_derives_of_grows ht.grows_nat ht.closed hl hm hz hs

theorem NatShapeModel.natRecSucc_derives {t : Theory} (ht : NatShapeModel t)
    {U : Nat} {Γ : List LocalDecl} {l : VLevel} {m z s k : Expr}
    (hl : l.WF U)
    (hm : Derives t U .safe Γ m m (.forallE (.const natName []) (.sort l)))
    (hz : Derives t U .safe Γ z z (.app m (.const natZeroName [])))
    (hs : Derives t U .safe Γ s s
      (.forallE (.const natName [])
        (.forallE (.app m.lift (.bvar 0))
          (.app m.lift.lift (.app (.const natSuccName []) (.bvar 1))))))
    (hk : Derives t U .safe Γ k k (.const natName [])) :
    Derives t U .safe Γ
      (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.app (.const natSuccName []) k))
      (.app (.app s k) (.app (.app (.app (.app (.const natRecName [l]) m) z) s) k))
      (.app m (.app (.const natSuccName []) k)) :=
  natRecSucc_derives_of_grows ht.grows_nat ht.closed hl hm hz hs hk

theorem le_interp_proj_le {ρ : Valuation} {m : TShape} {n : Name} {i : Nat} {e : Expr}
    (h : LE_Interp ρ m (.proj n i e)) : m ≤ TShape.bot := by
  cases h with
  | bot hb => exact hb

theorem le_interp_nonNat_const_le {ρ : Valuation} {m : TShape} {c : Name} {ls : List VLevel}
    (h1 : c ≠ natName) (h2 : c ≠ natZeroName) (h3 : c ≠ natSuccName) (h4 : c ≠ natRecName)
    (h : LE_Interp ρ m (.const c ls)) : m ≤ TShape.bot := by
  generalize he : Expr.const c ls = e at h
  cases h with
  | bot hb => exact hb
  | natConst _ => exact absurd (Expr.const.inj he).1 h1
  | natZero _ => exact absurd (Expr.const.inj he).1 h2
  | natSucc _ _ _ => exact absurd (Expr.const.inj he).1 h3
  | natRec _ _ _ _ => exact absurd (Expr.const.inj he).1 h4
  | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he

theorem le_interp_appN_nonNat_const_le {ρ : Valuation} {m : TShape} {c : Name} {ls : List VLevel}
    {xs : List Expr}
    (h1 : c ≠ natName) (h2 : c ≠ natZeroName) (h3 : c ≠ natSuccName) (h4 : c ≠ natRecName)
    (h : LE_Interp ρ m ((Expr.const c ls).appN xs)) : m ≤ TShape.bot := by
  have go : ∀ (f : Expr) (ys : List Expr),
      (∀ {m'}, LE_Interp ρ m' f → m' ≤ TShape.bot) →
      ∀ {m'}, LE_Interp ρ m' (f.appN ys) → m' ≤ TShape.bot := by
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
  exact go (.const c ls) xs (fun hm => le_interp_nonNat_const_le h1 h2 h3 h4 hm) h

private theorem le_interp_closedN_iff {e : Expr} {k : Nat} (hc : e.ClosedN k)
    {ρ₁ ρ₂ : Valuation} (hag : ∀ i, i < k → ρ₁ i = ρ₂ i) {m : TShape} :
    LE_Interp ρ₁ m e ↔ LE_Interp ρ₂ m e := by
  have dir : ∀ {ρ₁ ρ₂ : Valuation} {m : TShape} {e : Expr} {k : Nat},
      e.ClosedN k → (∀ i, i < k → ρ₁ i = ρ₂ i) → LE_Interp ρ₁ m e → LE_Interp ρ₂ m e := by
    intro ρ₁ ρ₂ m e k hc hag h
    induction h generalizing k ρ₂ with
    | bot hb => exact .bot hb
    | bvar hb => exact .bvar (hag _ hc ▸ hb)
    | sort hb => exact .sort hb
    | natConst hb => exact .natConst hb
    | natZero hb => exact .natZero hb
    | natSucc hd hf hb => exact .natSucc hd hf hb
    | natRec hm ht hr hf => exact .natRec hm ht hr hf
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

theorem stripExpr_proj (Γ : List LocalDecl) (tn : Name) (i : Nat) (e : Expr) :
    stripExpr Γ (.proj tn i e) = .proj tn i (stripExpr Γ e) := rfl

theorem stripExpr_appN (Γ : List LocalDecl) (f : Expr) (xs : List Expr) :
    stripExpr Γ (f.appN xs) = (stripExpr Γ f).appN (xs.map (stripExpr Γ)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

/-! ### `WShape` / `WShapeFun` structural helpers -/

theorem WShape.HasDom.isType {n : Nat} {f : WShapeFun n} {a : WShape n}
    (hd : WShape.HasDom f a) : a.HasType WShape.type := by
  obtain ⟨y, hy⟩ := f.2.1.1
  obtain ⟨_, _, _, _, _, hx'⟩ := hd .bot y hy
  exact Shape.HasType.isType hx'

theorem WShape.HasDom.elim {n : Nat} {f : WShapeFun n} {a : WShape n}
    (hd : WShape.HasDom f a) (x : WShape n) :
    ∃ x' : WShape n, x' ≤ x ∧ x'.HasType a ∧ f.app x ≤ f.app x' := by
  obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f.2.app_spec x.2
  obtain ⟨x1, y1, hm1, hx1, hy1, htx1⟩ := hd x0 y0 hm0
  let x1w : WShape n := ⟨x1, (f.2.2 (x1, y1) hm1).1⟩
  refine ⟨x1w, Shape.le_trans hx1 hx0, htx1, ?_⟩
  change ShapeFun.app f.1 x.1 ≤ ShapeFun.app f.1 x1
  rw [heq0]
  exact Shape.le_trans hy1 (f.2.app_of_mem hm1)

theorem WShape.HasDom.elim_T {n : Nat} {f : WShapeFun n} {a : WShape n}
    (hd : WShape.HasDom f a) (t : TShape) :
    ∃ x' : WShape n, x'.T ≤ t ∧ x'.HasType a ∧ TShape.app (WShape.lam' f).T t ≤ (f.app x').T := by
  let K := max n t.1
  have hnK : n ≤ K := Nat.le_max_left n t.1
  have htK : t.1 ≤ K := Nat.le_max_right n t.1
  have h1 := TShape.app_def (f := (WShape.lam' f).T) (a := t) (Nat.succ_le_succ hnK) htK
  dsimp only [WShape.T] at h1
  rw [WShape.lift_lam' hnK] at h1
  by_cases hnz : ShapeFun.NonZero (f.lift K hnK).1
  · simp only [WShape.lam', hnz, dite_true, WShape.lam] at h1
    have hle_app : TShape.app (WShape.lam' f).T t ≤ ((f.lift K hnK).app (t.2.lift K htK)).T := h1.1
    obtain ⟨xL, yL, hmL, hxL, heqL, _⟩ := (f.lift K hnK).2.app_spec (t.2.lift K htK).2
    obtain ⟨⟨x0, y0⟩, hm0, hpair⟩ := List.mem_map.1 hmL
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    obtain ⟨x1, y1, hm1, hx1, hy1, htx1⟩ := hd x0 y0 hm0
    let x1w : WShape n := ⟨x1, (f.2.2 (x1, y1) hm1).1⟩
    refine ⟨x1w, ?_, htx1, TShape.le_trans hle_app ?_⟩
    · refine (TShape.LE.def hnK htK).2 ?_
      exact Shape.le_trans ((Shape.lift_le_lift hnK).2 hx1) hxL
    · refine (TShape.LE.def (Nat.le_refl K) hnK).2 ?_
      change (ShapeFun.app (f.lift K hnK).1 (t.2.lift K htK).1).lift K ≤
        (ShapeFun.app f.1 x1).lift K
      rw [Shape.lift_self, heqL]
      exact (Shape.lift_le_lift hnK).2 (Shape.le_trans hy1 (f.2.app_of_mem hm1))
  · simp only [WShape.lam', hnz, dite_false, WShape.bot, Shape.bot] at h1
    have hbot_eq : TShape.app (WShape.lam' f).T t = TShape.bot := h1
    refine ⟨WShape.bot, ?_, WShape.HasType.bot_iff.2 (WShape.HasDom.isType hd), ?_⟩
    · refine (TShape.LE.def hnK htK).2 ?_
      dsimp only [WShape.T]; rw [WShape.lift_bot]; exact WShape.bot_le
    · rw [hbot_eq]; exact TShape.bot_le _

theorem WShape.HasTypePi.app {n : Nat} {f : WShapeFun n} {a : WShape n} {r : Bool}
    (hp : WShape.HasTypePi f a r) (x : WShape n) : (f.app x).HasType (WShape.sort r) :=
  Shape.HasType.app_pi f.2 hp x.2

theorem WShape.HasTypePi.isType_dom {n : Nat} {f : WShapeFun n} {a : WShape n} {r : Bool}
    (hp : WShape.HasTypePi f a r) : a.HasType WShape.type :=
  WShape.HasDom.isType hp.1

theorem WShape.HasTypeLam.app {n : Nat} {g f : WShapeFun n} {a : WShape n}
    (hl : WShape.HasTypeLam g a f) (x : WShape n) : (g.app x).HasType (f.app x) :=
  WShape.HasType.app_lam hl x

theorem WShape.sort_le_iff {n : Nat} {r : Bool} {y : WShape n} :
    WShape.sort r ≤ y ↔ y = WShape.sort r := by
  constructor
  · rcases y with ⟨sy, wy⟩
    intro h
    cases n with
    | zero =>
      cases sy with
      | sort r' =>
        have hr : r = r' := by simpa [LE.le, WShape.sort, Shape.sort, Shape.le] using h
        cases hr; rfl
      | bot | nat => cases h
    | succ _ =>
      cases sy with
      | sort r' =>
        have hr : r = r' := by simpa [LE.le, WShape.sort, Shape.sort, Shape.le] using h
        cases hr; rfl
      | _ => cases h
  · rintro rfl; exact WShape.le_refl _

theorem WShape.le_sort_iff {n : Nat} {r : Bool} {x : WShape n} :
    x ≤ WShape.sort r ↔ x = WShape.bot ∨ x = WShape.sort r := by
  constructor
  · rcases x with ⟨sx, wx⟩
    intro h
    cases n with
    | zero =>
      cases sx with
      | bot => exact Or.inl rfl
      | sort r' =>
        have hr : r' = r := by simpa [LE.le, WShape.sort, Shape.sort, Shape.le] using h
        cases hr; exact Or.inr rfl
      | nat => cases h
    | succ _ =>
      cases sx with
      | bot => exact Or.inl rfl
      | sort r' =>
        have hr : r' = r := by simpa [LE.le, WShape.sort, Shape.sort, Shape.le] using h
        cases hr; exact Or.inr rfl
      | _ => cases h
  · rintro (rfl | rfl)
    · exact WShape.bot_le
    · exact WShape.le_refl _

theorem WShape.nat_le_iff {n : Nat} {y : WShape n} :
    WShape.nat ≤ y ↔ y = WShape.nat := by
  constructor
  · rcases y with ⟨sy, wy⟩
    intro h
    cases n with
    | zero => cases sy <;> first | rfl | cases h
    | succ _ => cases sy <;> first | rfl | cases h
  · rintro rfl; exact WShape.le_refl _

theorem WShape.le_nat_iff {n : Nat} {x : WShape n} :
    x ≤ WShape.nat ↔ x = WShape.bot ∨ x = WShape.nat := by
  constructor
  · rcases x with ⟨sx, wx⟩
    intro h
    cases n with
    | zero => cases sx <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h
    | succ _ => cases sx <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h
  · rintro (rfl | rfl)
    · exact WShape.bot_le
    · exact WShape.le_refl _

theorem WShape.zero_le_iff {n : Nat} {y : WShape (n + 1)} :
    WShape.zero ≤ y ↔ y = WShape.zero := by
  constructor
  · rcases y with ⟨sy, wy⟩; intro h; cases sy <;> first | rfl | cases h
  · rintro rfl; exact WShape.le_refl _

theorem WShape.succ_le_iff {n : Nat} {k : WShape n} {y : WShape (n + 1)} :
    WShape.succ k ≤ y ↔ ∃ k' : WShape n, k ≤ k' ∧ y = WShape.succ k' := by
  constructor
  · rcases y with ⟨sy, wy⟩
    intro h
    cases sy with
    | succ k' => exact ⟨⟨k', wy⟩, h, rfl⟩
    | _ => cases h
  · rintro ⟨k', hle, rfl⟩; exact hle

theorem WShape.forallE_le_iff {n : Nat} {a : WShape n} {f : WShapeFun n} {y : WShape (n + 1)} :
    WShape.forallE a f ≤ y ↔ ∃ a' f', a ≤ a' ∧ f ≤ f' ∧ y = WShape.forallE a' f' := by
  constructor
  · rcases y with ⟨sy, wy⟩
    intro h
    cases sy with
    | forallE a' f' =>
      have h' : Shape.le a.1 a' = true ∧ ShapeFun.le Shape.le f.1 f' = true := by
        simpa [LE.le, WShape.forallE, Shape.le, Bool.and_eq_true] using h
      exact ⟨⟨a', wy.1⟩, ⟨f', wy.2⟩, h'.1, h'.2, rfl⟩
    | _ => cases h
  · rintro ⟨a', f', h1, h2, rfl⟩
    change Shape.le (n := n + 1) (ShapeS.forallE a.1 f.1) (ShapeS.forallE a'.1 f'.1) = true
    simp only [Shape.le, Bool.and_eq_true]
    exact ⟨h1, h2⟩

theorem WShape.le_forallE_iff {n : Nat} {a : WShape n} {f : WShapeFun n} {x : WShape (n + 1)} :
    x ≤ WShape.forallE a f ↔ x = WShape.bot ∨ ∃ a' f', a' ≤ a ∧ f' ≤ f ∧ x = WShape.forallE a' f' := by
  constructor
  · rcases x with ⟨sx, wx⟩
    intro h
    cases sx with
    | bot => exact Or.inl rfl
    | forallE a' f' =>
      have h' : Shape.le a' a.1 = true ∧ ShapeFun.le Shape.le f' f.1 = true := by
        simpa [LE.le, WShape.forallE, Shape.le, Bool.and_eq_true] using h
      exact Or.inr ⟨⟨a', wx.1⟩, ⟨f', wx.2⟩, h'.1, h'.2, rfl⟩
    | _ => cases h
  · rintro (rfl | ⟨a', f', h1, h2, rfl⟩)
    · exact WShape.bot_le
    · change Shape.le (n := n + 1) (ShapeS.forallE a'.1 f'.1) (ShapeS.forallE a.1 f.1) = true
      simp only [Shape.le, Bool.and_eq_true]
      exact ⟨h1, h2⟩

theorem WShape.lam_le_iff {n : Nat} {g : WShapeFun n} {hnz : ShapeFun.NonZero g.1}
    {y : WShape (n + 1)} :
    WShape.lam g hnz ≤ y ↔ ∃ g' hnz', g ≤ g' ∧ y = WShape.lam g' hnz' := by
  constructor
  · rcases y with ⟨sy, wy⟩
    intro h
    cases sy with
    | lam g' => exact ⟨⟨g', wy.1⟩, wy.2, h, rfl⟩
    | _ => cases h
  · rintro ⟨g', hnz', hle, rfl⟩; exact hle

theorem WShape.HasType.forallE_sort {n : Nat} {a : WShape n} {f : WShapeFun n} {r : Bool} :
    (WShape.forallE a f).HasType (WShape.sort r) ↔ WShape.HasTypePi f a r :=
  Shape.HasType.forallE_sort_iff

theorem WShape.HasType.lam_forallE {n : Nat} {g f : WShapeFun n} {hnz : ShapeFun.NonZero g.1}
    {a : WShape n} :
    (WShape.lam g hnz).HasType (WShape.forallE a f) ↔ WShape.HasTypeLam g a f :=
  Shape.HasType.lam_forallE_iff

theorem WShape.HasType.forallE_inv {n : Nat} {m : WShape (n + 1)} {a : WShape n} {f : WShapeFun n}
    (ht : m.HasType (WShape.forallE a f)) :
    m = WShape.bot ∨ ∃ g hnz, m = WShape.lam g hnz ∧ WShape.HasTypeLam g a f := by
  rcases m with ⟨sm, wm⟩
  cases sm with
  | bot => exact Or.inl rfl
  | lam g => exact Or.inr ⟨⟨g, wm.1⟩, wm.2, rfl, Shape.HasType.lam_forallE_iff.1 ht⟩
  | _ => cases ht

theorem WShape.HasType.sort_type {n : Nat} {r : Bool} :
    (WShape.sort (n := n) r).HasType WShape.type :=
  Shape.HasType.sort_type

theorem WShape.HasType.nat_type {n : Nat} :
    (WShape.nat (n := n)).HasType WShape.type :=
  Shape.HasType.nat_type

theorem WShape.HasType.bot_sort {n : Nat} {r : Bool} :
    (WShape.bot (n := n)).HasType (WShape.sort r) :=
  Shape.HasType.bot_sort

theorem WShape.HasType.zero_nat {n : Nat} :
    (WShape.zero (n := n)).HasType WShape.nat :=
  Shape.HasType.zero_nat

theorem WShape.HasType.succ_nat {n : Nat} {k : WShape n} :
    (WShape.succ k).HasType WShape.nat ↔ k.HasType WShape.nat :=
  Iff.rfl

theorem WShape.HasType.type_cases0 {a : WShape 0} (ha : a.HasType WShape.type) :
    a = WShape.bot ∨ (∃ r, a = WShape.sort r) ∨ a = WShape.nat := by
  rcases a with ⟨sa, wa⟩
  cases sa with
  | bot => exact Or.inl rfl
  | sort r => exact Or.inr (Or.inl ⟨r, rfl⟩)
  | nat => exact Or.inr (Or.inr rfl)

theorem WShape.HasType.type_casesS {n : Nat} {a : WShape (n + 1)} (ha : a.HasType WShape.type) :
    a = WShape.bot ∨ (∃ r, a = WShape.sort r) ∨ a = WShape.nat ∨
      ∃ d f, a = WShape.forallE d f ∧ WShape.HasTypePi f d true := by
  rcases a with ⟨sa, wa⟩
  cases sa with
  | bot => exact Or.inl rfl
  | sort r => exact Or.inr (Or.inl ⟨r, rfl⟩)
  | nat => exact Or.inr (Or.inr (Or.inl rfl))
  | forallE d f =>
    exact Or.inr (Or.inr (Or.inr ⟨⟨d, wa.1⟩, ⟨f, wa.2⟩, rfl, Shape.HasType.forallE_sort_iff.1 ha⟩))
  | zero | succ _ | lam _ => cases ha

theorem WShape.bot_join {n : Nat} {x : WShape n} (hc : WShape.bot.Compat x) :
    WShape.bot.join x hc = x :=
  Subtype.ext Shape.bot_join

theorem WShape.join_bot {n : Nat} {x : WShape n} (hc : x.Compat WShape.bot) :
    x.join WShape.bot hc = x :=
  Subtype.ext Shape.join_bot

theorem WShape.forallE_join_forallE {n : Nat} {a₁ a₂ : WShape n} {f₁ f₂ : WShapeFun n}
    (hc : (WShape.forallE a₁ f₁).Compat (WShape.forallE a₂ f₂)) :
    (WShape.forallE a₁ f₁).join (WShape.forallE a₂ f₂) hc =
      WShape.forallE (a₁.join a₂ (Eq.mp (Bool.and_eq_true _ _) hc).1)
        (f₁.join f₂ (Eq.mp (Bool.and_eq_true _ _) hc).2) := rfl

theorem WShape.sort_compat_sort {n : Nat} {r₁ r₂ : Bool} :
    (WShape.sort (n := n) r₁).Compat (WShape.sort r₂) ↔ r₁ = r₂ := by
  cases n <;> simp [WShape.Compat, WShape.sort, Shape.Compat, Shape.compat, Shape.sort]

theorem WShape.sort_join_sort {n : Nat} {r : Bool}
    (hc : (WShape.sort (n := n) r).Compat (WShape.sort r)) :
    (WShape.sort r).join (WShape.sort r) hc = WShape.sort r := by
  cases n <;> simp [WShape.join, WShape.sort, Shape.join, Shape.sort]

theorem WShape.nat_join_nat {n : Nat}
    (hc : (WShape.nat (n := n)).Compat WShape.nat) :
    (WShape.nat (n := n)).join WShape.nat hc = WShape.nat := by
  cases n <;> simp [WShape.join, WShape.nat, Shape.join, Shape.nat]

theorem WShapeFun.join_app_le {n : Nat} {f g : WShapeFun n} (hc : f.Compat g) (a : WShape n) :
    (f.app a).join (g.app a) (WShapeFun.app_compat hc a) ≤ (f.join g hc).app a := by
  have hcf : (WShape.forallE WShape.bot f).Compat (WShape.forallE WShape.bot g) := by
    change Shape.compat (n := n + 1) (ShapeS.forallE Shape.bot f.1) (ShapeS.forallE Shape.bot g.1) = true
    simp only [Shape.compat, Bool.and_eq_true]
    exact ⟨Shape.WF.bot.compat_refl, hc⟩
  have hfl : f ≤ f.join g hc := by
    have h := WShape.join_le_l hcf
    exact (by simpa [LE.le, WShape.forallE, WShape.join, WShapeFun.join, Shape.join, Shape.le, ShapeFun.LE, Bool.and_eq_true] using h : _ ∧ f ≤ f.join g hc).2
  have hgl : g ≤ f.join g hc := by
    have h := WShape.join_le_r hcf
    exact (by simpa [LE.le, WShape.forallE, WShape.join, WShapeFun.join, Shape.join, Shape.le, ShapeFun.LE, Bool.and_eq_true] using h : _ ∧ g ≤ f.join g hc).2
  exact WShape.join_lub (WShapeFun.app_compat hc a)
    (WShapeFun.app_mono_l hfl a) (WShapeFun.app_mono_l hgl a)

theorem WShapeFun.app_join_le_join {n : Nat} {f g : WShapeFun n} (hc : f.Compat g) (a : WShape n) :
    (f.join g hc).app a ≤ (f.app a).join (g.app a) (WShapeFun.app_compat hc a) :=
  WShapeFun.app_join_le hc a

theorem WShape.zero_T_le_zero {n : Nat} : (WShape.zero (n := n)).T ≤ TShape.zero := by
  refine (TShape.LE.def (Nat.le_refl (n + 1)) (Nat.succ_le_succ (Nat.zero_le n))).2 ?_
  dsimp only [WShape.T, TShape.zero]; rw [WShape.lift_self, WShape.lift_zero]; exact WShape.le_refl _

theorem WShape.zero_le_zero_T {n : Nat} : TShape.zero ≤ (WShape.zero (n := n)).T := by
  refine (TShape.LE.def (Nat.succ_le_succ (Nat.zero_le n)) (Nat.le_refl (n + 1))).2 ?_
  dsimp only [WShape.T, TShape.zero]; rw [WShape.lift_self, WShape.lift_zero]; exact WShape.le_refl _

theorem LE_InterpGen.forallE_shape_cases0 {RecTy : VLevel → TShape → Prop} {ρ : Valuation}
    {B F : Expr} {a : WShape 0} (h : LE_InterpGen RecTy ρ a.T (.forallE B F)) :
    a = WShape.bot := by
  cases h with
  | bot hb => exact TShape.le_bot.1 hb
  | forallE _ _ _ _ hle =>
    rcases TShape.le_forallE_inv hle with hb | ⟨m, _, _, heq, _, _⟩
    · exact TShape.le_bot.1 hb
    · have h0 : (0 : Nat) = m + 1 := congrArg Sigma.fst heq
      cases h0

theorem LE_InterpGen.forallE_shape_casesS {RecTy : VLevel → TShape → Prop} {ρ : Valuation}
    {B F : Expr} {k : Nat} {a : WShape (k + 1)}
    (h : LE_InterpGen RecTy ρ a.T (.forallE B F)) (ha : a.HasType WShape.type) :
    a = WShape.bot ∨ ∃ d f, a = WShape.forallE d f ∧ WShape.HasTypePi f d true := by
  cases h with
  | bot hb => exact Or.inl (TShape.le_bot.1 hb)
  | forallE _ _ _ _ hle =>
    rcases TShape.le_forallE_inv hle with hb | ⟨m, b', f', heq, _, _⟩
    · exact Or.inl (TShape.le_bot.1 hb)
    · have hkm : k = m := Nat.succ.inj (congrArg Sigma.fst heq)
      subst hkm
      have haeq : a = WShape.forallE b' f' := eq_of_heq (Sigma.mk.inj heq).2
      subst haeq
      exact Or.inr ⟨b', f', rfl, WShape.HasType.forallE_sort.1 ha⟩

/-! ### Quotient argument & field projection helpers on `WShape`/`WShapeFun` -/

/-- Canonical rank-`(n + 1)` quotient payload slot `succ bot`, strictly above `bot` and disjoint from `zero`. -/
def quotArg (n : Nat) : WShape (n + 1) := WShape.succ WShape.bot

theorem quotArg_hasType_nat (n : Nat) : (quotArg n).HasType WShape.nat :=
  WShape.HasType.succ_nat.2 (WShape.HasType.bot_iff.2 WShape.HasType.nat_type)

theorem lift_quotArg {n m : Nat} (hle : n ≤ m) :
    (quotArg n).lift (m + 1) (Nat.succ_le_succ hle) = quotArg m := by
  dsimp only [quotArg]
  rw [WShape.lift_succ hle, WShape.lift_bot]

theorem lift_app_quotArg {n m : Nat} (f : WShapeFun (n + 1)) (hle : n ≤ m) :
    (f.lift (m + 1) (Nat.succ_le_succ hle)).app (quotArg m) =
      (f.app (quotArg n)).lift (m + 1) (Nat.succ_le_succ hle) := by
  rw [← lift_quotArg hle, ← WShapeFun.lift_app]

theorem WShapeFun.lift_app_bot {n m : Nat} (f : WShapeFun n) (hle : n ≤ m) :
    (f.lift m hle).app WShape.bot = (f.app WShape.bot).lift m hle := by
  simpa [WShape.lift_bot] using (WShapeFun.lift_app f WShape.bot hle).symm

theorem WShape.lift_eq_bot_iff {n m : Nat} {x : WShape n} (hle : n ≤ m) :
    x.lift m hle = WShape.bot ↔ x = WShape.bot := by
  constructor
  · intro h
    have hle' : x.lift m hle ≤ WShape.bot.lift m hle := by
      rw [h, WShape.lift_bot hle]; exact WShape.le_refl _
    exact WShape.le_bot.1 ((WShape.lift_le_lift hle).1 hle')
  · rintro rfl; exact WShape.lift_bot hle

/-- Rank-polymorphic payload projection for quotient encodings: `bot` at rank `0`,
and `f.app (quotArg k)` at rank `k + 1`. -/
def quotField : ∀ {n : Nat}, WShapeFun n → WShape n
  | 0, _ => WShape.bot
  | _ + 1, f => f.app (quotArg _)

theorem quotField_hasType_pi {n : Nat} {f : WShapeFun n} {a : WShape n} {r : Bool}
    (hp : WShape.HasTypePi f a r) : (quotField f).HasType (WShape.sort r) := by
  cases n with
  | zero => exact WShape.HasType.bot_sort
  | succ k => exact WShape.HasTypePi.app hp (quotArg k)

theorem quotField_hasType_lam {n : Nat} {g a₂ : WShapeFun n} {a₁ : WShape n}
    (hl : WShape.HasTypeLam g a₁ a₂) : (quotField g).HasType (quotField a₂) := by
  cases n with
  | zero => exact WShape.HasType.bot_iff.2 WShape.HasType.bot_sort
  | succ k => exact WShape.HasTypeLam.app hl (quotArg k)

theorem quotField_mono {n : Nat} {f₁ f₂ : WShapeFun n} (hle : f₁ ≤ f₂) :
    quotField f₁ ≤ quotField f₂ := by
  cases n with
  | zero => exact WShape.le_refl _
  | succ k => exact WShapeFun.app_mono_l hle (quotArg k)

theorem quotField_compat {n : Nat} {f₁ f₂ : WShapeFun n} (hc : f₁.Compat f₂) :
    (quotField f₁).Compat (quotField f₂) := by
  cases n with
  | zero => exact WShape.compat_refl _
  | succ k => exact WShapeFun.app_compat hc (quotArg k)

theorem quotField_app_join_le {n : Nat} {f₁ f₂ : WShapeFun n} (hc : f₁.Compat f₂) :
    quotField (f₁.join f₂ hc) ≤ (quotField f₁).join (quotField f₂) (quotField_compat hc) := by
  cases n with
  | zero => exact WShape.bot_le
  | succ k => exact WShapeFun.app_join_le_join hc (quotArg k)

theorem quotField_join_app_le {n : Nat} {f₁ f₂ : WShapeFun n} (hc : f₁.Compat f₂) :
    (quotField f₁).join (quotField f₂) (quotField_compat hc) ≤ quotField (f₁.join f₂ hc) := by
  cases n with
  | zero => exact WShape.bot_le
  | succ k => exact WShapeFun.join_app_le hc (quotArg k)

theorem quotField_lift_of_app_bot {n m : Nat} (f : WShapeFun n) (hle : n ≤ m)
    (hb : f.app WShape.bot = WShape.bot) :
    quotField (f.lift m hle) = (quotField f).lift m hle := by
  cases n with
  | zero =>
    cases m with
    | zero => rfl
    | succ k =>
      dsimp only [quotField]
      rw [WShape.lift_bot]
      obtain ⟨xL, yL, hmL, hxL, heqL, _⟩ := (f.lift (k + 1) hle).2.app_spec (quotArg k).2
      obtain ⟨⟨x0, y0⟩, hm0, hpair⟩ := List.mem_map.1 hmL
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      cases x0 with
      | bot =>
        have hy0 : y0 ≤ Shape.bot := by
          have h1 : y0 ≤ (f.app WShape.bot).1 := f.2.app_of_mem hm0
          rw [hb] at h1; exact h1
        have hy0_eq : y0 = Shape.bot := Shape.le_bot.1 hy0
        subst hy0_eq
        exact Subtype.ext (heqL.trans (Shape.lift_bot (n := 0) (m := k + 1)))
      | sort _ => cases hxL
      | nat => cases hxL
  | succ n' =>
    cases m with
    | zero => cases hle
    | succ m' =>
      exact lift_app_quotArg f (Nat.le_of_succ_le_succ hle)

theorem no_lam_rank0 {g : WShapeFun 0} (hnz : ShapeFun.NonZero g.1)
    {a₁ : WShape 0} {a₂ : WShapeFun 0}
    (hdom : a₁ ≤ WShape.nat) (ha2bot : a₂.app WShape.bot = WShape.bot)
    (ht : WShape.HasTypeLam g a₁ a₂) : False := by
  obtain ⟨⟨x, y⟩, hm, hy⟩ := hnz
  obtain ⟨x', y', hm', _, hy_le, hx'⟩ := ht.2.1 x y hm
  let xw : WShape 0 := ⟨x', (g.2.2 (x', y') hm').1⟩
  have hx'_nat : xw.HasType WShape.nat :=
    WShape.HasType.mono_r hdom WShape.HasType.nat_type (hx' : xw.HasType a₁)
  have hx'_bot : xw = WShape.bot := WShape.HasType.nat_cases_zero hx'_nat
  have hx'_eq : x' = Shape.bot := congrArg Subtype.val hx'_bot
  subst hx'_eq
  have hy'_le_app : y' ≤ (g.app WShape.bot).1 := g.2.app_of_mem hm'
  have hgbot_ht : (g.app WShape.bot).HasType (a₂.app WShape.bot) := WShape.HasTypeLam.app ht WShape.bot
  rw [ha2bot] at hgbot_ht
  have hgbot_eq : g.app WShape.bot = WShape.bot := WShape.HasType.bot_r hgbot_ht
  have hy_bot : y ≤ Shape.bot := by
    have h := Shape.le_trans hy_le hy'_le_app
    rwa [congrArg Subtype.val hgbot_eq] at h
  exact hy hy_bot

section
variable {Const : TShape → Name → List VLevel → Prop} {quotOn : Bool} {t : Theory}

/-- Simultaneous substitution congruence `Γ₀ ⊢ σ ≡ σ' : Γ` supporting both `.cdecl`
and arbitrary convertible `.ldecl` witnesses (including `.bvar k` in shifted contexts). -/
structure SubstCongr (t : Theory) (U : Nat) (Γ₀ : List LocalDecl) (σ σ' : Subst) (Γ : List LocalDecl) : Prop where
  ctx : SafeCtx t U Γ
  left : SafeSubstSelf t U Γ₀ σ Γ
  right : SafeSubstSelf t U Γ₀ σ' Γ
  congr : ∀ {e₁ e₂ T : Expr}, Der t U Γ e₁ e₂ T →
    Der t U Γ₀ (esubst σ e₁) (esubst σ' e₂) (esubst σ T)

theorem SubstCongr.of_self (hMod : ShapeModel Const quotOn t) {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst}
    (hctx : SafeCtx t U Γ) (S : SafeSubstSelf t U Γ₀ σ Γ) :
    SubstCongr t U Γ₀ σ σ Γ where
  ctx := hctx
  left := S
  right := S
  congr h := hMod.subst_self h S

theorem SubstCongr.nil (hMod : ShapeModel Const quotOn t) {U : Nat} {Γ₀ : List LocalDecl} (σ : Subst) :
    SubstCongr t U Γ₀ σ σ [] :=
  SubstCongr.of_self hMod .nil (SafeSubstSelf.mk (fun h => nomatch h) (fun h => nomatch h))

theorem SubstCongr.left_self (hMod : ShapeModel Const quotOn t) {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst}
    (S : SubstCongr t U Γ₀ σ σ' Γ) : SubstCongr t U Γ₀ σ σ Γ :=
  SubstCongr.of_self hMod S.ctx S.left

theorem SubstCongr.right_self (hMod : ShapeModel Const quotOn t) {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst}
    (S : SubstCongr t U Γ₀ σ σ' Γ) : SubstCongr t U Γ₀ σ' σ' Γ :=
  SubstCongr.of_self hMod S.ctx S.right

theorem SubstCongr.symm (hMod : ShapeModel Const quotOn t) {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst}
    (S : SubstCongr t U Γ₀ σ σ' Γ) : SubstCongr t U Γ₀ σ' σ Γ where
  ctx := S.ctx
  left := S.right
  right := S.left
  congr {e₁ e₂ T} h := by
    obtain ⟨u, hT⟩ := hMod.validity h S.ctx
    exact Derives.defeqDF (S.congr hT) (S.congr h.symm).symm

theorem SubstCongr.cons_cdecl (hMod : ShapeModel Const quotOn t) {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst}
    {A a a' : Expr} {u : VLevel}
    (S : SubstCongr t U Γ₀ σ σ' Γ)
    (hA : Der t U Γ A A (.sort u))
    (ha : Der t U Γ₀ a a' (esubst σ A)) :
    SubstCongr t U Γ₀ (σ.cons a) (σ'.cons a') (.cdecl A :: Γ) := by
  have hctx' : SafeCtx t U (.cdecl A :: Γ) := .cdecl S.ctx hA
  have hA_eq : Der t U Γ₀ (esubst σ A) (esubst σ' A) (.sort u) := S.congr hA
  have Sl' : SafeSubstSelf t U Γ₀ (σ.cons a) (.cdecl A :: Γ) := S.left.cons_cdecl ha.left
  have Sr' : SafeSubstSelf t U Γ₀ (σ'.cons a') (.cdecl A :: Γ) :=
    S.right.cons_cdecl (Derives.defeqDF hA_eq ha.right)
  refine ⟨hctx', Sl', Sr', fun {e₁ e₂ T} h => ?_⟩
  obtain ⟨v, hT⟩ := hMod.validity h hctx'
  have h1 : Der t U Γ₀ (esubst (σ.cons a) e₁) (esubst (σ.cons a) e₂) (esubst (σ.cons a) T) :=
    hMod.subst_self h Sl'
  have he₂_l : Der t U (.cdecl (esubst σ A) :: Γ₀)
      (esubst σ.lift e₂) (esubst σ.lift e₂) (esubst σ.lift T) :=
    hMod.subst_self h.right (S.left.lift_cdecl hMod.closed)
  have he₂_r : Der t U (.cdecl (esubst σ' A) :: Γ₀)
      (esubst σ'.lift e₂) (esubst σ'.lift e₂) (esubst σ'.lift T) :=
    hMod.subst_self h.right (S.right.lift_cdecl hMod.closed)
  have hT_l : Der t U (.cdecl (esubst σ A) :: Γ₀)
      (esubst σ.lift T) (esubst σ.lift T) (.sort v) :=
    hMod.subst_self hT (S.left.lift_cdecl hMod.closed)
  have hT_r : Der t U (.cdecl (esubst σ' A) :: Γ₀)
      (esubst σ'.lift T) (esubst σ'.lift T) (.sort v) :=
    hMod.subst_self hT (S.right.lift_cdecl hMod.closed)
  have h2 : Der t U Γ₀ (esubst (σ.cons a) e₂) (esubst (σ.cons a') e₂) (esubst (σ.cons a) T) := by
    rw [← inst_lift_cons, ← inst_lift_cons, ← inst_lift_cons]
    exact hMod.inst_congr hA_eq.left ha he₂_l hT_l
  have hT_a_a' : Der t U Γ₀ ((esubst σ.lift T).inst a) ((esubst σ.lift T).inst a') (.sort v) :=
    hMod.inst_congr_type hA_eq.left ha hT_l
  have ha'_l : Der t U Γ₀ a' a' (esubst σ A) := ha.right
  have ha'_r : Der t U Γ₀ a' a' (esubst σ' A) := Derives.defeqDF hA_eq ha'_l
  have hT_lam : Der t U Γ₀
      (.lam (esubst σ A) (esubst σ.lift T)) (.lam (esubst σ' A) (esubst σ'.lift T))
      (.forallE (esubst σ A) (.sort v)) :=
    S.congr (Derives.lamDF hA hT)
  have hT_a'_eq : Der t U Γ₀ ((esubst σ.lift T).inst a') ((esubst σ'.lift T).inst a') (.sort v) := by
    have happ : Der t U Γ₀
        (.app (.lam (esubst σ A) (esubst σ.lift T)) a')
        (.app (.lam (esubst σ' A) (esubst σ'.lift T)) a') (.sort v) := by
      simpa [Expr.inst] using Derives.appDF hT_lam ha'_l
    have hbL : Der t U Γ₀
        (.app (.lam (esubst σ A) (esubst σ.lift T)) a') ((esubst σ.lift T).inst a') (.sort v) := by
      simpa [Expr.inst] using Derives.beta hT_l ha'_l
    have hbR : Der t U Γ₀
        (.app (.lam (esubst σ' A) (esubst σ'.lift T)) a') ((esubst σ'.lift T).inst a') (.sort v) := by
      simpa [Expr.inst] using Derives.beta hT_r ha'_r
    exact hbL.symm.trans (happ.trans hbR)
  have he_lam : Der t U Γ₀
      (.lam (esubst σ A) (esubst σ.lift e₂)) (.lam (esubst σ' A) (esubst σ'.lift e₂))
      (.forallE (esubst σ A) (esubst σ.lift T)) :=
    S.congr (Derives.lamDF hA h.right)
  have h3 : Der t U Γ₀ (esubst (σ.cons a') e₂) (esubst (σ'.cons a') e₂) (esubst (σ.cons a) T) := by
    rw [← inst_lift_cons, ← inst_lift_cons, ← inst_lift_cons]
    have happ := Derives.appDF he_lam ha'_l
    have hbL := Derives.beta he₂_l ha'_l
    have hbR := Derives.defeqDF hT_a'_eq.symm (Derives.beta he₂_r ha'_r)
    exact Derives.defeqDF hT_a_a'.symm (hbL.symm.trans (happ.trans hbR))
  exact h1.trans (h2.trans h3)

theorem SubstCongr.cons_ldecl (hMod : ShapeModel Const quotOn t) {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst}
    {A v x x' : Expr} {u : VLevel}
    (S : SubstCongr t U Γ₀ σ σ' Γ)
    (hA : Der t U Γ A A (.sort u))
    (hv : Der t U Γ v v A)
    (hx : Der t U Γ₀ x (esubst σ v) (esubst σ A))
    (hx' : Der t U Γ₀ x' (esubst σ' v) (esubst σ' A)) :
    SubstCongr t U Γ₀ (σ.cons x) (σ'.cons x') (.ldecl A v :: Γ) := by
  have hctx' : SafeCtx t U (.ldecl A v :: Γ) := .ldecl S.ctx hA hv
  have Sl' : SafeSubstSelf t U Γ₀ (σ.cons x) (.ldecl A v :: Γ) := S.left.cons_ldecl hx
  have Sr' : SafeSubstSelf t U Γ₀ (σ'.cons x') (.ldecl A v :: Γ) := S.right.cons_ldecl hx'
  have hA_l : Der t U Γ₀ (esubst σ A) (esubst σ A) (.sort u) := hMod.subst_self hA S.left
  have hA_r : Der t U Γ₀ (esubst σ' A) (esubst σ' A) (.sort u) := hMod.subst_self hA S.right
  have hv_l : Der t U Γ₀ (esubst σ v) (esubst σ v) (esubst σ A) := hMod.subst_self hv S.left
  have hv_r : Der t U Γ₀ (esubst σ' v) (esubst σ' v) (esubst σ' A) := hMod.subst_self hv S.right
  refine ⟨hctx', Sl', Sr', fun {e₁ e₂ T} h => ?_⟩
  obtain ⟨w, hT⟩ := hMod.validity h hctx'
  have hT_l : Der t U (.ldecl (esubst σ A) (esubst σ v) :: Γ₀)
      (esubst σ.lift T) (esubst σ.lift T) (.sort w) :=
    hMod.subst_self hT (S.left.lift_ldecl hMod.closed)
  have hT_r : Der t U (.ldecl (esubst σ' A) (esubst σ' v) :: Γ₀)
      (esubst σ'.lift T) (esubst σ'.lift T) (.sort w) :=
    hMod.subst_self hT (S.right.lift_ldecl hMod.closed)
  have he₁_l : Der t U (.ldecl (esubst σ A) (esubst σ v) :: Γ₀)
      (esubst σ.lift e₁) (esubst σ.lift e₁) (esubst σ.lift T) :=
    hMod.subst_self h.left (S.left.lift_ldecl hMod.closed)
  have he₂_r : Der t U (.ldecl (esubst σ' A) (esubst σ' v) :: Γ₀)
      (esubst σ'.lift e₂) (esubst σ'.lift e₂) (esubst σ'.lift T) :=
    hMod.subst_self h.right (S.right.lift_ldecl hMod.closed)
  have hlet_mid : Der t U Γ₀
      (.letE (esubst σ A) (esubst σ v) (esubst σ.lift e₁))
      (.letE (esubst σ' A) (esubst σ' v) (esubst σ'.lift e₂))
      (esubst σ (T.inst v)) := by
    simpa [esubst] using S.congr (Derives.letDF hA hv h)
  have hT_v_v' : Der t U Γ₀ (esubst σ (T.inst v)) (esubst σ' (T.inst v)) (.sort w) := by
    have hl : Der t U Γ₀
        (.letE (esubst σ A) (esubst σ v) (esubst σ.lift T))
        (.letE (esubst σ' A) (esubst σ' v) (esubst σ'.lift T)) (.sort w) := by
      simpa [esubst, Expr.inst] using S.congr (Derives.letDF hA hv hT)
    have hz1 : Der t U Γ₀
        (.letE (esubst σ A) (esubst σ v) (esubst σ.lift T)) (esubst σ (T.inst v)) (.sort w) := by
      simpa [esubst, Expr.inst] using hMod.subst_self (Derives.zeta hv hT) S.left
    have hz2 : Der t U Γ₀
        (.letE (esubst σ' A) (esubst σ' v) (esubst σ'.lift T)) (esubst σ' (T.inst v)) (.sort w) := by
      simpa [esubst, Expr.inst] using hMod.subst_self (Derives.zeta hv hT) S.right
    exact hz1.symm.trans (hl.trans hz2)
  have hT_v_x : Der t U Γ₀ (esubst σ (T.inst v)) (esubst (σ.cons x) T) (.sort w) := by
    rw [← inst_lift_cons, esubst_inst]
    have hl : Der t U Γ₀
        (.letE (esubst σ A) (esubst σ v) (esubst σ.lift T))
        (.letE (esubst σ A) x (esubst σ.lift T)) (.sort w) := by
      simpa [Expr.inst] using Derives.letDF hA_l hx.symm hT_l
    have hz1 : Der t U Γ₀
        (.letE (esubst σ A) (esubst σ v) (esubst σ.lift T))
        ((esubst σ.lift T).inst (esubst σ v)) (.sort w) := by
      simpa [Expr.inst] using Derives.zeta hv_l hT_l
    have hz2 : Der t U Γ₀
        (.letE (esubst σ A) x (esubst σ.lift T))
        ((esubst σ.lift T).inst x) (.sort w) := by
      simpa [Expr.inst] using Derives.zeta hx.left (hMod.change_ldecl_val hx.symm hT_l)
    exact hz1.symm.trans (hl.trans hz2)
  have hT_v'_x' : Der t U Γ₀ (esubst σ' (T.inst v)) (esubst (σ'.cons x') T) (.sort w) := by
    rw [← inst_lift_cons, esubst_inst]
    have hl : Der t U Γ₀
        (.letE (esubst σ' A) (esubst σ' v) (esubst σ'.lift T))
        (.letE (esubst σ' A) x' (esubst σ'.lift T)) (.sort w) := by
      simpa [Expr.inst] using Derives.letDF hA_r hx'.symm hT_r
    have hz1 : Der t U Γ₀
        (.letE (esubst σ' A) (esubst σ' v) (esubst σ'.lift T))
        ((esubst σ'.lift T).inst (esubst σ' v)) (.sort w) := by
      simpa [Expr.inst] using Derives.zeta hv_r hT_r
    have hz2 : Der t U Γ₀
        (.letE (esubst σ' A) x' (esubst σ'.lift T))
        ((esubst σ'.lift T).inst x') (.sort w) := by
      simpa [Expr.inst] using Derives.zeta hx'.left (hMod.change_ldecl_val hx'.symm hT_r)
    exact hz1.symm.trans (hl.trans hz2)
  have hleft_step : Der t U Γ₀
      (esubst (σ.cons x) e₁) (.letE (esubst σ A) (esubst σ v) (esubst σ.lift e₁))
      (esubst σ (T.inst v)) := by
    have hl : Der t U Γ₀
        (.letE (esubst σ A) (esubst σ v) (esubst σ.lift e₁))
        (.letE (esubst σ A) x (esubst σ.lift e₁)) (esubst σ (T.inst v)) := by
      rw [esubst_inst]; exact Derives.letDF hA_l hx.symm he₁_l
    have hz : Der t U Γ₀
        (.letE (esubst σ A) x (esubst σ.lift e₁))
        (esubst (σ.cons x) e₁) (esubst (σ.cons x) T) := by
      rw [← inst_lift_cons, ← inst_lift_cons]
      exact Derives.zeta hx.left (hMod.change_ldecl_val hx.symm he₁_l)
    exact (hl.trans (Derives.defeqDF hT_v_x.symm hz)).symm
  have hright_step : Der t U Γ₀
      (.letE (esubst σ' A) (esubst σ' v) (esubst σ'.lift e₂)) (esubst (σ'.cons x') e₂)
      (esubst σ (T.inst v)) := by
    have hl : Der t U Γ₀
        (.letE (esubst σ' A) (esubst σ' v) (esubst σ'.lift e₂))
        (.letE (esubst σ' A) x' (esubst σ'.lift e₂)) (esubst σ' (T.inst v)) := by
      rw [esubst_inst]; exact Derives.letDF hA_r hx'.symm he₂_r
    have hz : Der t U Γ₀
        (.letE (esubst σ' A) x' (esubst σ'.lift e₂))
        (esubst (σ'.cons x') e₂) (esubst (σ'.cons x') T) := by
      rw [← inst_lift_cons, ← inst_lift_cons]
      exact Derives.zeta hx'.left (hMod.change_ldecl_val hx'.symm he₂_r)
    exact Derives.defeqDF hT_v_v'.symm (hl.trans (Derives.defeqDF hT_v'_x'.symm hz))
  exact Derives.defeqDF hT_v_x (hleft_step.trans (hlet_mid.trans hright_step))

theorem SubstCongr.path (hMod : ShapeModel Const quotOn t) {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst} {A B : Expr}
    (S : SubstCongr t U Γ₀ σ σ' Γ) (p : Path t U Γ A B) :
    Path t U Γ₀ (esubst σ A) (esubst σ B) :=
  hMod.path_subst_self p S.left

end

/-! ## 2. Parameterized finite-shape logical relation `GenLogRel`, `GenLR0`, `GenLRS`, `GenLR` -/

structure LogRelBase (U : Nat) (Γ₀ : List LocalDecl) (n : Nat) where
  DefEq (M N A : Expr) (m a : WShape n) : Prop
  TyDefEq (A B : Expr) (a : WShape n) : Prop

structure GenLogRel (t : Theory) (quotOn : Bool) (U : Nat) (Γ₀ : List LocalDecl) (n : Nat)
    extends LogRelBase U Γ₀ n where
  sort_iff : ∀ {M N A r r'},
    DefEq M N A (.sort r) (.sort r') ↔
      (∃ l, Path t U Γ₀ A (.sort l)) ∧
      ∃ l₁ l₂, QuotWHRedS quotOn Γ₀ M (.sort l₁) ∧ QuotWHRedS quotOn Γ₀ N (.sort l₂) ∧
        Path t U Γ₀ M (.sort l₁) ∧ Path t U Γ₀ N (.sort l₂) ∧ l₁ ≈ l₂
  sort_iff_ty : ∀ {M N r},
    TyDefEq M N (.sort r) ↔
      ∃ l₁ l₂, QuotWHRedS quotOn Γ₀ M (.sort l₁) ∧ QuotWHRedS quotOn Γ₀ N (.sort l₂) ∧
        Path t U Γ₀ M (.sort l₁) ∧ Path t U Γ₀ N (.sort l₂) ∧ l₁ ≈ l₂
  nat_iff_ty : ∀ {A B},
    TyDefEq A B .nat ↔
      QuotWHRedS quotOn Γ₀ A (.const natName []) ∧ QuotWHRedS quotOn Γ₀ B (.const natName []) ∧
      Path t U Γ₀ A (.const natName []) ∧ Path t U Γ₀ B (.const natName [])
  bot : ∀ {M N A a}, a.HasType WShape.type → DefEq M N A .bot a
  toType : ∀ {M N A m r}, DefEq M N A m (.sort r) → TyDefEq M N m
  left : ∀ {M N A m a}, DefEq M N A m a → DefEq M M A m a
  left_ty : ∀ {M N m}, TyDefEq M N m → TyDefEq M M m
  symm : ∀ {M N A m a}, DefEq M N A m a → DefEq N M A m a
  symm_ty : ∀ {M N m}, TyDefEq M N m → TyDefEq N M m
  trans : ∀ {M₁ M₂ M₃ A m a}, DefEq M₁ M₂ A m a → DefEq M₂ M₃ A m a → DefEq M₁ M₃ A m a
  trans_ty : ∀ {M₁ M₂ M₃ m}, TyDefEq M₁ M₂ m → TyDefEq M₂ M₃ m → TyDefEq M₁ M₃ m
  conv : ∀ {A B M N m a}, TyDefEq A B a → DefEq M N A m a → DefEq M N B m a
  mono_r_2 : ∀ {a a' M N A m}, a ≤ a' → m.HasType a → a'.HasType WShape.type →
    DefEq M N A m a' → DefEq M N A m a
  mono_r_2_ty : ∀ {a a' A B}, a ≤ a' → a.HasType WShape.type → a'.HasType WShape.type →
    TyDefEq A B a' → TyDefEq A B a
  mono_r_1 : ∀ {a a' M N A m}, a ≤ a' → m.HasType a → m.HasType a' →
    TyDefEq A A a' → DefEq M N A m a → DefEq M N A m a'
  mono_l : ∀ {m m' M N A a}, m ≤ m' → m.HasType a → m'.HasType a →
    DefEq M N A m' a → DefEq M N A m a
  join_ty : ∀ {A B m₁ m₂} (hC : m₁.Compat m₂),
    m₁.HasType WShape.type → m₂.HasType WShape.type →
    TyDefEq A B m₁ → TyDefEq A B m₂ → TyDefEq A B (m₁.join m₂ hC)
  whr : ∀ {M M' N N' A m a},
    QuotWHRedS quotOn Γ₀ M M' → Der t U Γ₀ M M' A →
    QuotWHRedS quotOn Γ₀ N N' → Der t U Γ₀ N N' A →
    (DefEq M N A m a ↔ DefEq M' N' A m a)
  whr_ty : ∀ {A A' B B' m},
    QuotWHRedS quotOn Γ₀ A A' → Path t U Γ₀ A A' →
    QuotWHRedS quotOn Γ₀ B B' → Path t U Γ₀ B B' →
    (TyDefEq A B m ↔ TyDefEq A' B' m)

section
variable {t : Theory} {quotOn : Bool}

/-! ### Rank 0: `GenLR0` -/

def GenLR0.TyDefEq (t : Theory) (quotOn : Bool) (U : Nat) (Γ₀ : List LocalDecl) (A B : Expr) :
    WShape 0 → Prop
  | ⟨.bot, _⟩ => True
  | ⟨.sort _, _⟩ =>
      ∃ l₁ l₂, QuotWHRedS quotOn Γ₀ A (.sort l₁) ∧ QuotWHRedS quotOn Γ₀ B (.sort l₂) ∧
        Path t U Γ₀ A (.sort l₁) ∧ Path t U Γ₀ B (.sort l₂) ∧ l₁ ≈ l₂
  | ⟨.nat, _⟩ =>
      QuotWHRedS quotOn Γ₀ A (.const natName []) ∧ QuotWHRedS quotOn Γ₀ B (.const natName []) ∧
      Path t U Γ₀ A (.const natName []) ∧ Path t U Γ₀ B (.const natName [])

def GenLR0.DefEq (t : Theory) (quotOn : Bool) (U : Nat) (Γ₀ : List LocalDecl)
    (M N A : Expr) (m a : WShape 0) : Prop :=
  match a.1 with
  | .bot => True
  | .sort _ =>
      match m.1 with
      | .bot => True
      | _ => (∃ l, Path t U Γ₀ A (.sort l)) ∧ GenLR0.TyDefEq t quotOn U Γ₀ M N m
  | .nat =>
      match m.1 with
      | .bot => True
      | _ => False

theorem GenLR0.TyDefEq.left {U : Nat} {Γ₀ : List LocalDecl} {M N : Expr} {m : WShape 0}
    (h : GenLR0.TyDefEq t quotOn U Γ₀ M N m) : GenLR0.TyDefEq t quotOn U Γ₀ M M m := by
  rcases m with ⟨sm, _⟩
  cases sm with
  | bot => trivial
  | sort _ =>
    obtain ⟨l₁, _, rM, _, pM, _, _⟩ := h
    exact ⟨l₁, l₁, rM, rM, pM, pM, rfl⟩
  | nat =>
    obtain ⟨rM, _, pM, _⟩ := h
    exact ⟨rM, rM, pM, pM⟩

theorem GenLR0.TyDefEq.symm {U : Nat} {Γ₀ : List LocalDecl} {M N : Expr} {m : WShape 0}
    (h : GenLR0.TyDefEq t quotOn U Γ₀ M N m) : GenLR0.TyDefEq t quotOn U Γ₀ N M m := by
  rcases m with ⟨sm, _⟩
  cases sm with
  | bot => trivial
  | sort _ =>
    obtain ⟨l₁, l₂, rM, rN, pM, pN, heq⟩ := h
    exact ⟨l₂, l₁, rN, rM, pN, pM, heq.symm⟩
  | nat =>
    obtain ⟨rM, rN, pM, pN⟩ := h
    exact ⟨rN, rM, pN, pM⟩

theorem GenLR0.TyDefEq.trans {U : Nat} {Γ₀ : List LocalDecl} {M₁ M₂ M₃ : Expr} {m : WShape 0}
    (h1 : GenLR0.TyDefEq t quotOn U Γ₀ M₁ M₂ m) (h2 : GenLR0.TyDefEq t quotOn U Γ₀ M₂ M₃ m) :
    GenLR0.TyDefEq t quotOn U Γ₀ M₁ M₃ m := by
  rcases m with ⟨sm, _⟩
  cases sm with
  | bot => trivial
  | sort _ =>
    obtain ⟨l₁, l₂, r1, r2, p1, _, e12⟩ := h1
    obtain ⟨l₂', l₃, r2', r3, _, p3, e23⟩ := h2
    have hEq := r2.determ QuotWHNF.sort r2' QuotWHNF.sort
    injection hEq with hEq
    subst hEq
    exact ⟨l₁, l₃, r1, r3, p1, p3, e12.trans e23⟩
  | nat =>
    exact ⟨h1.1, h2.2.1, h1.2.2.1, h2.2.2.2⟩

theorem GenLR0.TyDefEq.whr {U : Nat} {Γ₀ : List LocalDecl} {A A' B B' : Expr} {m : WShape 0}
    (hA : QuotWHRedS quotOn Γ₀ A A') (pA : Path t U Γ₀ A A')
    (hB : QuotWHRedS quotOn Γ₀ B B') (pB : Path t U Γ₀ B B') :
    GenLR0.TyDefEq t quotOn U Γ₀ A B m ↔ GenLR0.TyDefEq t quotOn U Γ₀ A' B' m := by
  rcases m with ⟨sm, _⟩
  cases sm with
  | bot => exact Iff.rfl
  | sort _ =>
    constructor <;> intro ⟨l₁, l₂, r1, r2, q1, q2, heq⟩
    · exact ⟨l₁, l₂, QuotWHRedS.determ_l hA r1 QuotWHNF.sort, QuotWHRedS.determ_l hB r2 QuotWHNF.sort,
        pA.symm.trans q1, pB.symm.trans q2, heq⟩
    · exact ⟨l₁, l₂, hA.trans r1, hB.trans r2, pA.trans q1, pB.trans q2, heq⟩
  | nat =>
    constructor <;> intro ⟨r1, r2, q1, q2⟩
    · exact ⟨QuotWHRedS.determ_l hA r1 QuotWHNF.const, QuotWHRedS.determ_l hB r2 QuotWHNF.const,
        pA.symm.trans q1, pB.symm.trans q2⟩
    · exact ⟨hA.trans r1, hB.trans r2, pA.trans q1, pB.trans q2⟩

def GenLR0 (t : Theory) (quotOn : Bool) (U : Nat) (Γ₀ : List LocalDecl) : GenLogRel t quotOn U Γ₀ 0 where
  DefEq := GenLR0.DefEq t quotOn U Γ₀
  TyDefEq := GenLR0.TyDefEq t quotOn U Γ₀
  sort_iff := Iff.rfl
  sort_iff_ty := Iff.rfl
  nat_iff_ty := Iff.rfl
  bot {_ _ _ a} _ := by
    rcases a with ⟨sa, _⟩
    cases sa <;> trivial
  toType {_ _ _ m _} h := by
    rcases m with ⟨sm, _⟩
    cases sm with
    | bot => trivial
    | sort _ | nat => exact h.2
  left {_ _ _ m a} h := by
    rcases a with ⟨sa, _⟩
    cases sa with
    | bot => trivial
    | sort _ =>
      rcases m with ⟨sm, _⟩
      cases sm with
      | bot => trivial
      | sort _ | nat => exact ⟨h.1, h.2.left⟩
    | nat =>
      rcases m with ⟨sm, _⟩
      cases sm <;> exact h
  left_ty := GenLR0.TyDefEq.left
  symm {_ _ _ m a} h := by
    rcases a with ⟨sa, _⟩
    cases sa with
    | bot => trivial
    | sort _ =>
      rcases m with ⟨sm, _⟩
      cases sm with
      | bot => trivial
      | sort _ | nat => exact ⟨h.1, h.2.symm⟩
    | nat =>
      rcases m with ⟨sm, _⟩
      cases sm <;> exact h
  symm_ty := GenLR0.TyDefEq.symm
  trans {_ _ _ _ m a} h1 h2 := by
    rcases a with ⟨sa, _⟩
    cases sa with
    | bot => trivial
    | sort _ =>
      rcases m with ⟨sm, _⟩
      cases sm with
      | bot => trivial
      | sort _ | nat => exact ⟨h1.1, h1.2.trans h2.2⟩
    | nat =>
      rcases m with ⟨sm, _⟩
      cases sm <;> exact h1
  trans_ty := GenLR0.TyDefEq.trans
  conv {_ _ _ _ m a} hTy h := by
    rcases a with ⟨sa, _⟩
    cases sa with
    | bot => trivial
    | sort _ =>
      rcases m with ⟨sm, _⟩
      cases sm with
      | bot => trivial
      | sort _ | nat =>
        obtain ⟨_, l₂, _, _, _, pB, _⟩ := hTy
        exact ⟨⟨l₂, pB⟩, h.2⟩
    | nat => exact h
  mono_r_2 {a a' _ _ _ _} le _ _ h := by
    rcases a with ⟨sa, _⟩
    rcases a' with ⟨sa', _⟩
    cases sa with
    | bot => trivial
    | sort _ =>
      cases sa' with
      | sort _ => exact h
      | bot | nat => cases le
    | nat =>
      cases sa' with
      | nat => exact h
      | bot | sort _ => cases le
  mono_r_2_ty {a a' _ _} le _ _ h := by
    rcases a with ⟨sa, _⟩
    rcases a' with ⟨sa', _⟩
    cases sa with
    | bot => trivial
    | sort _ =>
      cases sa' with
      | sort _ => exact h
      | bot | nat => cases le
    | nat =>
      cases sa' with
      | nat => exact h
      | bot | sort _ => cases le
  mono_r_1 {a a' _ _ _ m} le h1 _ _ h := by
    rcases a with ⟨sa, _⟩
    rcases a' with ⟨sa', _⟩
    cases sa with
    | bot =>
      have hmb : m = WShape.bot := WShape.HasType.bot_r h1
      subst hmb
      cases sa' <;> trivial
    | sort _ =>
      cases sa' with
      | sort _ => exact h
      | bot | nat => cases le
    | nat =>
      cases sa' with
      | nat => exact h
      | bot | sort _ => cases le
  mono_l {m m' _ _ _ a} le _ _ h := by
    rcases a with ⟨sa, _⟩
    cases sa with
    | bot => trivial
    | sort _ =>
      rcases m with ⟨sm, _⟩
      rcases m' with ⟨sm', _⟩
      cases sm with
      | bot => trivial
      | sort _ =>
        cases sm' with
        | sort _ => exact h
        | bot | nat => cases le
      | nat =>
        cases sm' with
        | nat => exact h
        | bot | sort _ => cases le
    | nat =>
      rcases m with ⟨sm, _⟩
      rcases m' with ⟨sm', _⟩
      cases sm with
      | bot => trivial
      | sort _ | nat => cases sm' <;> first | exact h | cases le
  join_ty {_ _ m₁ m₂} hC _ _ h1 h2 := by
    rcases m₁ with ⟨s1, _⟩
    rcases m₂ with ⟨s2, _⟩
    cases s1 with
    | bot => simpa [WShape.join, Shape.join] using h2
    | sort r1 =>
      cases s2 with
      | bot => simpa [WShape.join, Shape.join] using h1
      | sort r2 =>
        have hr : r1 = r2 := by simpa [WShape.Compat, Shape.Compat, Shape.compat] using hC
        subst hr
        simpa [WShape.join, Shape.join] using h1
      | nat => cases hC
    | nat =>
      cases s2 with
      | bot => simpa [WShape.join, Shape.join] using h1
      | nat => simpa [WShape.join, Shape.join] using h1
      | sort _ => cases hC
  whr {_ _ _ _ _ m a} hM dM hN dN := by
    rcases a with ⟨sa, _⟩
    cases sa with
    | bot => exact Iff.rfl
    | sort _ =>
      rcases m with ⟨sm, _⟩
      cases sm with
      | bot => exact Iff.rfl
      | sort _ | nat =>
        constructor <;> rintro ⟨⟨l, pA⟩, hty⟩
        · exact ⟨⟨l, pA⟩, (GenLR0.TyDefEq.whr hM (TypePath.one (pA.cast dM))
            hN (TypePath.one (pA.cast dN))).1 hty⟩
        · exact ⟨⟨l, pA⟩, (GenLR0.TyDefEq.whr hM (TypePath.one (pA.cast dM))
            hN (TypePath.one (pA.cast dN))).2 hty⟩
    | nat =>
      rcases m with ⟨sm, _⟩
      cases sm <;> exact Iff.rfl
  whr_ty := GenLR0.TyDefEq.whr

/-! ### Rank `n + 1`: `GenLRS` (Pi/Lam + conservative active-`Quot` clauses) -/

def GenLRS.PiDefEq {U n : Nat} {Γ₀ : List LocalDecl} (IH : GenLogRel t quotOn U Γ₀ n)
    (B F₁ F₂ : Expr) (b : WShape n) (f : WShapeFun n) : Prop :=
  (∀ {a b' : Expr} {p : WShape n}, p.HasType b → Der t U Γ₀ a b' B → IH.DefEq a b' B p b →
    IH.TyDefEq (F₁.inst a) (F₁.inst b') (f.app p) ∧
    IH.TyDefEq (F₂.inst a) (F₂.inst b') (f.app p)) ∧
  (∀ {a : Expr} {p : WShape n}, p.HasType b → Der t U Γ₀ a a B → IH.DefEq a a B p b →
    IH.TyDefEq (F₁.inst a) (F₂.inst a) (f.app p))

theorem GenLRS.PiDefEq.left {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {B F₁ F₂ : Expr} {b : WShape n} {f : WShapeFun n}
    (h : GenLRS.PiDefEq IH B F₁ F₂ b f) : GenLRS.PiDefEq IH B F₁ F₁ b f :=
  ⟨fun hp ha a1 => ⟨(h.1 hp ha a1).1, (h.1 hp ha a1).1⟩,
   fun hp ha a1 => (h.1 hp ha a1).1⟩

def GenLRS.ValTyPi2 {U n : Nat} {Γ₀ : List LocalDecl} (IH : GenLogRel t quotOn U Γ₀ n)
    (M₁ M₂ : Expr) (b : WShape n) (f : WShapeFun n) : Prop :=
  ∃ B₁ F₁ B₂ F₂ u₁ v₁ u₂ v₂,
    QuotWHRedS quotOn Γ₀ M₁ (.forallE B₁ F₁) ∧ QuotWHRedS quotOn Γ₀ M₂ (.forallE B₂ F₂) ∧
    Path t U Γ₀ M₁ (.forallE B₁ F₁) ∧ Path t U Γ₀ M₂ (.forallE B₂ F₂) ∧
    Path t U Γ₀ B₁ B₂ ∧ Path t U (.cdecl B₁ :: Γ₀) F₁ F₂ ∧
    Der t U Γ₀ B₁ B₁ (.sort u₁) ∧ Der t U (.cdecl B₁ :: Γ₀) F₁ F₁ (.sort v₁) ∧
    Der t U Γ₀ B₂ B₂ (.sort u₂) ∧ Der t U (.cdecl B₂ :: Γ₀) F₂ F₂ (.sort v₂) ∧
    IH.TyDefEq B₁ B₂ b ∧
    GenLRS.PiDefEq IH B₁ F₁ F₂ b f

def GenLRS.LamDefEq {U n : Nat} {Γ₀ : List LocalDecl} (IH : GenLogRel t quotOn U Γ₀ n)
    (M N A₁ A₂ : Expr) (m : WShapeFun n) (a₁ : WShape n) (a₂ : WShapeFun n) : Prop :=
  (∀ {a b : Expr} {p : WShape n}, p.HasType a₁ → Der t U Γ₀ a b A₁ → IH.DefEq a b A₁ p a₁ →
    IH.DefEq (.app M a) (.app M b) (A₂.inst a) (m.app p) (a₂.app p) ∧
    IH.DefEq (.app N a) (.app N b) (A₂.inst a) (m.app p) (a₂.app p)) ∧
  (∀ {a : Expr} {p : WShape n}, p.HasType a₁ → Der t U Γ₀ a a A₁ → IH.DefEq a a A₁ p a₁ →
    IH.DefEq (.app M a) (.app N a) (A₂.inst a) (m.app p) (a₂.app p))

def GenLRS.ValLam {U n : Nat} {Γ₀ : List LocalDecl} (IH : GenLogRel t quotOn U Γ₀ n)
    (M N A : Expr) (mg : WShapeFun n) (a₁ : WShape n) (a₂ : WShapeFun n) : Prop :=
  ∃ A₁ A₂ u v,
    QuotWHRedS quotOn Γ₀ A (.forallE A₁ A₂) ∧ Path t U Γ₀ A (.forallE A₁ A₂) ∧
    Der t U Γ₀ A₁ A₁ (.sort u) ∧ IH.TyDefEq A₁ A₁ a₁ ∧
    Der t U (.cdecl A₁ :: Γ₀) A₂ A₂ (.sort v) ∧
    GenLRS.PiDefEq IH A₁ A₂ A₂ a₁ a₂ ∧
    GenLRS.LamDefEq IH M N A₁ A₂ mg a₁ a₂

/-- Quotient type relation at shape `forallE b f` when `quotOn = true`.
Active for all sub-`encQuot` approximants (`b ≤ nat ∧ f.app bot = bot`) across all ranks `n ≥ 0`. -/
def GenLRS.ValTyQuot {U n : Nat} {Γ₀ : List LocalDecl} (IH : GenLogRel t quotOn U Γ₀ n)
    (M₁ M₂ : Expr) (b : WShape n) (f : WShapeFun n) : Prop :=
  quotOn = true ∧
  b ≤ WShape.nat ∧ f.app WShape.bot = WShape.bot ∧
  ∃ u₁ u₂ α₁ α₂ r₁ r₂,
    u₁.WF U ∧ u₂.WF U ∧
    QuotWHRedS quotOn Γ₀ M₁ (.app (.app (.const quotName [u₁]) α₁) r₁) ∧
    QuotWHRedS quotOn Γ₀ M₂ (.app (.app (.const quotName [u₂]) α₂) r₂) ∧
    Path t U Γ₀ M₁ (.app (.app (.const quotName [u₁]) α₁) r₁) ∧
    Path t U Γ₀ M₂ (.app (.app (.const quotName [u₂]) α₂) r₂) ∧
    Path t U Γ₀ (.app (.app (.const quotName [u₁]) α₁) r₁) (.app (.app (.const quotName [u₂]) α₂) r₂) ∧
    u₁ ≈ u₂ ∧
    Der t U Γ₀ α₁ α₂ (.sort u₁) ∧
    Der t U Γ₀ α₂ α₂ (.sort u₂) ∧
    Der t U Γ₀ r₁ r₂ (.forallE α₁ (.forallE α₁.lift (.sort .zero))) ∧
    IH.TyDefEq α₁ α₂ (quotField f)

/-- Quotient element relation at shape `lam mg : forallE a₁ a₂` when `quotOn = true`. -/
def GenLRS.ValQuotElem {U n : Nat} {Γ₀ : List LocalDecl} (IH : GenLogRel t quotOn U Γ₀ n)
    (M N A : Expr) (mg : WShapeFun n) (a₁ : WShape n) (a₂ : WShapeFun n) : Prop :=
  quotOn = true ∧
  a₁ ≤ WShape.nat ∧ a₂.app WShape.bot = WShape.bot ∧ mg.app WShape.bot = WShape.bot ∧
  ∃ u α r,
    u.WF U ∧
    QuotWHRedS quotOn Γ₀ A (.app (.app (.const quotName [u]) α) r) ∧
    Path t U Γ₀ A (.app (.app (.const quotName [u]) α) r) ∧
    Der t U Γ₀ α α (.sort u) ∧
    Der t U Γ₀ r r (.forallE α (.forallE α.lift (.sort .zero))) ∧
    IH.TyDefEq α α (quotField a₂) ∧
    ∃ u₁ u₂ α₁ α₂ r₁ r₂ x₁ x₂,
      u₁.WF U ∧ u₂.WF U ∧
      QuotWHRedS quotOn Γ₀ M (.app (.app (.app (.const quotMkName [u₁]) α₁) r₁) x₁) ∧
      QuotWHRedS quotOn Γ₀ N (.app (.app (.app (.const quotMkName [u₂]) α₂) r₂) x₂) ∧
      Der t U Γ₀ M (.app (.app (.app (.const quotMkName [u₁]) α₁) r₁) x₁)
        (.app (.app (.const quotName [u]) α) r) ∧
      Der t U Γ₀ N (.app (.app (.app (.const quotMkName [u₂]) α₂) r₂) x₂)
        (.app (.app (.const quotName [u]) α) r) ∧
      u₁ ≈ u ∧ u₂ ≈ u ∧
      Der t U Γ₀ α₁ α (.sort u) ∧ Der t U Γ₀ α₂ α (.sort u) ∧
      Der t U Γ₀ r₁ r (.forallE α (.forallE α.lift (.sort .zero))) ∧
      Der t U Γ₀ r₂ r (.forallE α (.forallE α.lift (.sort .zero))) ∧
      Der t U Γ₀ x₁ x₂ α ∧
      IH.DefEq x₁ x₂ α (quotField mg) (quotField a₂)

theorem GenLRS.LamDefEq.left {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N A₁ A₂ : Expr} {m : WShapeFun n} {a₁ : WShape n} {a₂ : WShapeFun n}
    (h : GenLRS.LamDefEq IH M N A₁ A₂ m a₁ a₂) : GenLRS.LamDefEq IH M M A₁ A₂ m a₁ a₂ :=
  ⟨fun hp ha a1 => ⟨(h.1 hp ha a1).1, (h.1 hp ha a1).1⟩,
   fun hp ha a1 => (h.1 hp ha a1).1⟩

theorem GenLRS.LamDefEq.symm {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N A₁ A₂ : Expr} {m : WShapeFun n} {a₁ : WShape n} {a₂ : WShapeFun n}
    (h : GenLRS.LamDefEq IH M N A₁ A₂ m a₁ a₂) : GenLRS.LamDefEq IH N M A₁ A₂ m a₁ a₂ :=
  ⟨fun hp ha a1 => ⟨(h.1 hp ha a1).2, (h.1 hp ha a1).1⟩,
   fun hp ha a1 => IH.symm (h.2 hp ha a1)⟩

theorem GenLRS.LamDefEq.trans {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M₁ M₂ M₃ A₁ A₂ : Expr} {m : WShapeFun n} {a₁ : WShape n} {a₂ : WShapeFun n}
    (h1 : GenLRS.LamDefEq IH M₁ M₂ A₁ A₂ m a₁ a₂)
    (h2 : GenLRS.LamDefEq IH M₂ M₃ A₁ A₂ m a₁ a₂) :
    GenLRS.LamDefEq IH M₁ M₃ A₁ A₂ m a₁ a₂ :=
  ⟨fun hp ha a1 => ⟨(h1.1 hp ha a1).1, (h2.1 hp ha a1).2⟩,
   fun hp ha a1 => IH.trans (h1.2 hp ha a1) (h2.2 hp ha a1)⟩

theorem GenLRS.PiDefEq.mono_r_2 {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {B F₁ F₂ : Expr} {b b' : WShape n} {f f' : WShapeFun n} {r r' : Bool}
    (le₁ : b ≤ b') (le₂ : f ≤ f')
    (htpi : WShape.HasTypePi f b r) (htpi' : WShape.HasTypePi f' b' r')
    (hValB : IH.TyDefEq B B b')
    (h : GenLRS.PiDefEq IH B F₁ F₂ b' f') :
    GenLRS.PiDefEq IH B F₁ F₂ b f := by
  refine ⟨fun {a b₀ p} hp ha a1 => ?_, fun {a p} hp ha a1 => ?_⟩
  all_goals
    have hp' : p.HasType b' := WShape.HasType.mono_r le₁ (WShape.HasTypePi.isType_dom htpi') hp
    have a2 := IH.mono_r_1 le₁ hp hp' hValB a1
    have hm_tgt := (WShape.HasTypePi.app htpi p).toType
    have hm_src := (WShape.HasTypePi.app htpi' p).toType
  · obtain ⟨t1, t2⟩ := h.1 hp' ha a2
    exact ⟨IH.mono_r_2_ty (WShapeFun.app_mono_l le₂ p) hm_tgt hm_src t1,
           IH.mono_r_2_ty (WShapeFun.app_mono_l le₂ p) hm_tgt hm_src t2⟩
  · exact IH.mono_r_2_ty (WShapeFun.app_mono_l le₂ p) hm_tgt hm_src (h.2 hp' ha a2)

theorem GenLRS.LamDefEq.mono_r_1 {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N A₁ A₂ : Expr} {m : WShapeFun n} {a₁ a₁' : WShape n} {a₂ a₂' : WShapeFun n}
    (le₁ : a₁ ≤ a₁') (le₂ : a₂ ≤ a₂')
    (hm : WShape.HasTypeLam m a₁ a₂) (hm' : WShape.HasTypeLam m a₁' a₂')
    (piEV : GenLRS.PiDefEq IH A₁ A₂ A₂ a₁' a₂')
    (h : GenLRS.LamDefEq IH M N A₁ A₂ m a₁ a₂) :
    GenLRS.LamDefEq IH M N A₁ A₂ m a₁' a₂' := by
  refine ⟨fun {a b x} hx ha a1 => ?_, fun {a x} hx ha a1 => ?_⟩
  all_goals
    obtain ⟨x', le', hax, h1⟩ := WShape.HasDom.elim hm.2.1 x
    have hax' := WShape.HasType.mono_r le₁ hx.isType hax
    have a1_x := IH.mono_l le' hax' hx a1
    have a1_down := IH.mono_r_2 le₁ hax hx.isType a1_x
    have hg_x : (m.app x').HasType (a₂.app x') := WShape.HasTypeLam.app hm x'
    have hg_p : (m.app x).HasType (a₂.app x') :=
      Shape.HasType.mono_equiv (m.app x').2 (m.app x).2 (a₂.app x').2
        (WShapeFun.app_mono_r m le') h1 hg_x
    have le_cod : a₂.app x' ≤ a₂'.app x :=
      WShape.le_trans (WShapeFun.app_mono_r a₂ le') (WShapeFun.app_mono_l le₂ x)
    have ht_cod : (a₂'.app x).HasType WShape.type := (WShape.HasTypePi.app hm'.1 x).toType
    have hm_target : (m.app x).HasType (a₂'.app x) := WShape.HasType.mono_r le_cod ht_cod hg_p
  · obtain ⟨p1, p2⟩ := h.1 hax ha a1_down
    have tyA₂ := (piEV.1 hx ha.left (IH.left a1)).1
    exact ⟨IH.mono_r_1 le_cod hg_p hm_target tyA₂ (IH.mono_l h1 hg_p hg_x p1),
           IH.mono_r_1 le_cod hg_p hm_target tyA₂ (IH.mono_l h1 hg_p hg_x p2)⟩
  · have q := h.2 hax ha a1_down
    have tyA₂ := piEV.2 hx ha a1
    exact IH.mono_r_1 le_cod hg_p hm_target tyA₂ (IH.mono_l h1 hg_p hg_x q)

theorem GenLRS.LamDefEq.mono_r_2 {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N A₁ A₂ : Expr} {m : WShapeFun n} {a₁ a₁' : WShape n} {a₂ a₂' : WShapeFun n} {r' : Bool}
    (le₁ : a₁ ≤ a₁') (le₂ : a₂ ≤ a₂')
    (hm : WShape.HasTypeLam m a₁ a₂)
    (hValA₁ : IH.TyDefEq A₁ A₁ a₁')
    (htpi' : WShape.HasTypePi a₂' a₁' r')
    (h : GenLRS.LamDefEq IH M N A₁ A₂ m a₁' a₂') :
    GenLRS.LamDefEq IH M N A₁ A₂ m a₁ a₂ := by
  refine ⟨fun {a b x} hp ha a1 => ?_, fun {a x} hp ha a1 => ?_⟩
  all_goals
    have hp' := WShape.HasType.mono_r le₁ (WShape.HasTypePi.isType_dom htpi') hp
    have a1' := IH.mono_r_1 le₁ hp hp' hValA₁ a1
    have hm_tgt := WShape.HasTypeLam.app hm x
    have ht_src := (WShape.HasTypePi.app htpi' x).toType
  · obtain ⟨d1, d2⟩ := h.1 hp' ha a1'
    exact ⟨IH.mono_r_2 (WShapeFun.app_mono_l le₂ x) hm_tgt ht_src d1,
           IH.mono_r_2 (WShapeFun.app_mono_l le₂ x) hm_tgt ht_src d2⟩
  · exact IH.mono_r_2 (WShapeFun.app_mono_l le₂ x) hm_tgt ht_src (h.2 hp' ha a1')

theorem GenLRS.LamDefEq.mono_l {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N A₁ A₂ : Expr} {m m' : WShapeFun n} {a₁ : WShape n} {a₂ : WShapeFun n}
    (le : m ≤ m') (hm : WShape.HasTypeLam m a₁ a₂) (hm' : WShape.HasTypeLam m' a₁ a₂)
    (h : GenLRS.LamDefEq IH M N A₁ A₂ m' a₁ a₂) :
    GenLRS.LamDefEq IH M N A₁ A₂ m a₁ a₂ := by
  refine ⟨fun {a b x} hp ha a1 => ?_, fun {a x} hp ha a1 => ?_⟩
  all_goals
    have hm_tgt := WShape.HasTypeLam.app hm x
    have hm_src := WShape.HasTypeLam.app hm' x
  · obtain ⟨d1, d2⟩ := h.1 hp ha a1
    exact ⟨IH.mono_l (WShapeFun.app_mono_l le x) hm_tgt hm_src d1,
           IH.mono_l (WShapeFun.app_mono_l le x) hm_tgt hm_src d2⟩
  · exact IH.mono_l (WShapeFun.app_mono_l le x) hm_tgt hm_src (h.2 hp ha a1)

theorem GenLRS.PiDefEq.join {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {B₁ F₁ F₂ : Expr} {b₁ b₂ : WShape n} {f₁ f₂ : WShapeFun n} {r₁ r₂ : Bool}
    (htB₁ : b₁.HasType WShape.type) (htB₂ : b₂.HasType WShape.type)
    (hC_b : b₁.Compat b₂)
    (ht₁ : WShape.HasTypePi f₁ b₁ r₁) (ht₂ : WShape.HasTypePi f₂ b₂ r₂)
    (hC_f : f₁.Compat f₂)
    (hE₁ : GenLRS.PiDefEq IH B₁ F₁ F₂ b₁ f₁)
    (hE₂ : GenLRS.PiDefEq IH B₁ F₁ F₂ b₂ f₂) :
    GenLRS.PiDefEq IH B₁ F₁ F₂ (b₁.join b₂ hC_b) (f₁.join f₂ hC_f) := by
  have htB_join : (b₁.join b₂ hC_b).HasType WShape.type := by
    have hJ := htB₁.join hC_b (WShape.compat_refl _) htB₂
    rwa [WShape.sort_join_sort] at hJ
  refine ⟨fun {a b' p} hp ha a1 => ?_, fun {a p} hp ha a1 => ?_⟩
  all_goals
    obtain ⟨dx, dle, dht, dapp⟩ := WShape.HasDom.elim ht₁.1 p
    have c2 := IH.mono_r_2 (WShape.join_le_l hC_b) dht htB_join
      (IH.mono_l dle (WShape.HasType.mono_r (WShape.join_le_l hC_b) htB_join dht) hp a1)
    obtain ⟨ex, ele, eht, eapp⟩ := WShape.HasDom.elim ht₂.1 p
    have c3 := IH.mono_r_2 (WShape.join_le_r hC_b) eht htB_join
      (IH.mono_l ele (WShape.HasType.mono_r (WShape.join_le_r hC_b) htB_join eht) hp a1)
    have ht_f1 : (f₁.app p).HasType WShape.type := (WShape.HasTypePi.app ht₁ p).toType
    have ht_f2 : (f₂.app p).HasType WShape.type := (WShape.HasTypePi.app ht₂ p).toType
    have hC_fp : (f₁.app p).Compat (f₂.app p) := WShapeFun.app_compat hC_f p
    have ht_fJ' : ((f₁.app p).join (f₂.app p) hC_fp).HasType WShape.type := by
      have hJ := ht_f1.join hC_fp (WShape.compat_refl _) ht_f2
      rwa [WShape.sort_join_sort] at hJ
    have hle_J : (f₁.join f₂ hC_f).app p ≤ (f₁.app p).join (f₂.app p) hC_fp :=
      WShapeFun.app_join_le_join hC_f p
    have ht_fJ : ((f₁.join f₂ hC_f).app p).HasType WShape.type :=
      Shape.HasType.mono_equiv ((f₁.app p).join (f₂.app p) hC_fp).2 ((f₁.join f₂ hC_f).app p).2
        WShape.type.2 (WShapeFun.join_app_le hC_f p) hle_J ht_fJ'
    have cvt_d {X Y} (h : IH.TyDefEq X Y (f₁.app dx)) : IH.TyDefEq X Y (f₁.app p) :=
      IH.mono_r_2_ty dapp ht_f1 (WShape.HasTypePi.app ht₁ dx).toType h
    have cvt_e {X Y} (h : IH.TyDefEq X Y (f₂.app ex)) : IH.TyDefEq X Y (f₂.app p) :=
      IH.mono_r_2_ty eapp ht_f2 (WShape.HasTypePi.app ht₂ ex).toType h
  · constructor
    · exact IH.mono_r_2_ty hle_J ht_fJ ht_fJ' <| IH.join_ty hC_fp ht_f1 ht_f2
        (cvt_d (hE₁.1 dht ha c2).1) (cvt_e (hE₂.1 eht ha c3).1)
    · exact IH.mono_r_2_ty hle_J ht_fJ ht_fJ' <| IH.join_ty hC_fp ht_f1 ht_f2
        (cvt_d (hE₁.1 dht ha c2).2) (cvt_e (hE₂.1 eht ha c3).2)
  · exact IH.mono_r_2_ty hle_J ht_fJ ht_fJ' <| IH.join_ty hC_fp ht_f1 ht_f2
      (cvt_d (hE₁.2 dht ha c2)) (cvt_e (hE₂.2 eht ha c3))

theorem GenLRS.LamDefEq.whr {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M M' N N' A₁ A₂ : Expr} {m : WShapeFun n} {a₁ : WShape n} {a₂ : WShapeFun n}
    (hM : QuotWHRedS quotOn Γ₀ M M') (dM : Der t U Γ₀ M M' (.forallE A₁ A₂))
    (hN : QuotWHRedS quotOn Γ₀ N N') (dN : Der t U Γ₀ N N' (.forallE A₁ A₂)) :
    GenLRS.LamDefEq IH M N A₁ A₂ m a₁ a₂ ↔ GenLRS.LamDefEq IH M' N' A₁ A₂ m a₁ a₂ := by
  constructor <;> intro ⟨pav, pae⟩ <;>
    refine ⟨fun {a b p} hp ha a1 => ?_, fun {a p} hp ha a1 => ?_⟩
  · obtain ⟨d1, d2⟩ := pav hp ha a1
    have hMa := Derives.appDF dM ha.left
    have hNa := Derives.appDF dN ha.left
    have hMb_a : Der t U Γ₀ (.app M b) (.app M' b) (A₂.inst a) :=
      (Derives.appDF dM.left ha).symm.trans (Derives.appDF dM ha)
    have hNb_a : Der t U Γ₀ (.app N b) (.app N' b) (A₂.inst a) :=
      (Derives.appDF dN.left ha).symm.trans (Derives.appDF dN ha)
    exact ⟨(IH.whr (QuotWHRedS.app hM) hMa (QuotWHRedS.app hM) hMb_a).1 d1,
           (IH.whr (QuotWHRedS.app hN) hNa (QuotWHRedS.app hN) hNb_a).1 d2⟩
  · exact (IH.whr (QuotWHRedS.app hM) (Derives.appDF dM ha)
      (QuotWHRedS.app hN) (Derives.appDF dN ha)).1 (pae hp ha a1)
  · obtain ⟨d1, d2⟩ := pav hp ha a1
    have hMa := Derives.appDF dM ha.left
    have hNa := Derives.appDF dN ha.left
    have hMb_a : Der t U Γ₀ (.app M b) (.app M' b) (A₂.inst a) :=
      (Derives.appDF dM.left ha).symm.trans (Derives.appDF dM ha)
    have hNb_a : Der t U Γ₀ (.app N b) (.app N' b) (A₂.inst a) :=
      (Derives.appDF dN.left ha).symm.trans (Derives.appDF dN ha)
    exact ⟨(IH.whr (QuotWHRedS.app hM) hMa (QuotWHRedS.app hM) hMb_a).2 d1,
           (IH.whr (QuotWHRedS.app hN) hNa (QuotWHRedS.app hN) hNb_a).2 d2⟩
  · exact (IH.whr (QuotWHRedS.app hM) (Derives.appDF dM ha)
      (QuotWHRedS.app hN) (Derives.appDF dN ha)).2 (pae hp ha a1)

/-! ### Helper laws for `ValTyPi2`, `ValTyQuot`, `ValLam`, `ValQuotElem` -/

theorem GenLRS.ValTyPi2.left {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N : Expr} {b : WShape n} {f : WShapeFun n} (h : GenLRS.ValTyPi2 IH M N b f) :
    GenLRS.ValTyPi2 IH M M b f := by
  obtain ⟨B₁, F₁, _, _, u₁, v₁, _, _, rM, _, pM, _, _, _, hB₁, hF₁, _, _, hValB, hE⟩ := h
  exact ⟨B₁, F₁, B₁, F₁, u₁, v₁, u₁, v₁, rM, rM, pM, pM, .same, .same,
    hB₁, hF₁, hB₁, hF₁, IH.left_ty hValB, hE.left⟩

theorem GenLRS.ValTyPi2.symm (hclosed : EnvClosed t.visible t.equations)
    {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N : Expr} {b : WShape n} {f : WShapeFun n} (h : GenLRS.ValTyPi2 IH M N b f) :
    GenLRS.ValTyPi2 IH N M b f := by
  obtain ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂, rM, rN, pM, pN, pB, pF,
    hB₁, hF₁, hB₂, hF₂, hValB, hE1, hE2⟩ := h
  have hValB' := IH.symm_ty hValB
  refine ⟨B₂, F₂, B₁, F₁, u₂, v₂, u₁, v₁, rN, rM, pN, pM,
    pB.symm, pB.change_cdecl_path hclosed pF.symm,
    hB₂, hF₂, hB₁, hF₁, hValB', fun hp ha a1 => ?_, fun hp ha a1 => ?_⟩
  · exact (hE1 hp (pB.symm.cast ha) (IH.conv hValB' a1)).symm
  · exact IH.symm_ty (hE2 hp (pB.symm.cast ha) (IH.conv hValB' a1))

theorem GenLRS.ValTyPi2.trans (hclosed : EnvClosed t.visible t.equations)
    {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M₁ M₂ M₃ : Expr} {b : WShape n} {f : WShapeFun n}
    (h1 : GenLRS.ValTyPi2 IH M₁ M₂ b f) (h2 : GenLRS.ValTyPi2 IH M₂ M₃ b f) :
    GenLRS.ValTyPi2 IH M₁ M₃ b f := by
  obtain ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂, r1, r2, p1, _, pB12, pF12,
    hB₁, hF₁, _, _, hValB12, hE1⟩ := h1
  obtain ⟨B₂', F₂', B₃, F₃, _, _, u₃, v₃, r2', r3, _, p3, pB23, pF23,
    _, _, hB₃, hF₃, hValB23, hE2⟩ := h2
  have hEq := r2.determ QuotWHNF.forallE r2' QuotWHNF.forallE
  injection hEq with hB2eq hF2eq; subst hB2eq; subst hF2eq
  have pF23' : Path t U (.cdecl B₁ :: Γ₀) F₂ F₃ :=
    pB12.symm.change_cdecl_path hclosed pF23
  refine ⟨B₁, F₁, B₃, F₃, u₁, v₁, u₃, v₃, r1, r3, p1, p3,
    pB12.trans pB23, pF12.trans pF23', hB₁, hF₁, hB₃, hF₃,
    IH.trans_ty hValB12 hValB23, fun hp ha a1 => ?_, fun hp ha a1 => ?_⟩
  · exact ⟨(hE1.1 hp ha a1).1, (hE2.1 hp (pB12.cast ha) (IH.conv hValB12 a1)).2⟩
  · exact IH.trans_ty (hE1.2 hp ha a1) (hE2.2 hp (pB12.cast ha) (IH.conv hValB12 a1))

theorem GenLRS.ValTyPi2.whr {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {A A' B B' : Expr} {b : WShape n} {f : WShapeFun n}
    (hA : QuotWHRedS quotOn Γ₀ A A') (pA : Path t U Γ₀ A A')
    (hB : QuotWHRedS quotOn Γ₀ B B') (pB : Path t U Γ₀ B B') :
    GenLRS.ValTyPi2 IH A B b f ↔ GenLRS.ValTyPi2 IH A' B' b f := by
  constructor <;>
    intro ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂, r1, r2, q1, q2, rest⟩
  · exact ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂,
      QuotWHRedS.determ_l hA r1 QuotWHNF.forallE, QuotWHRedS.determ_l hB r2 QuotWHNF.forallE,
      pA.symm.trans q1, pB.symm.trans q2, rest⟩
  · exact ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂,
      hA.trans r1, hB.trans r2, pA.trans q1, pB.trans q2, rest⟩

theorem GenLRS.ValTyPi2.mono_r_2 {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {A B : Expr} {b b' : WShape n} {f f' : WShapeFun n}
    (le₁ : b ≤ b') (le₂ : f ≤ f')
    (hp : WShape.HasTypePi f b true) (hp' : WShape.HasTypePi f' b' true)
    (h : GenLRS.ValTyPi2 IH A B b' f') : GenLRS.ValTyPi2 IH A B b f := by
  obtain ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂, rA, rB, pA, pB, pBB, pFF,
    hB₁, hF₁, hB₂, hF₂, hValB, hEdge⟩ := h
  exact ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂, rA, rB, pA, pB, pBB, pFF,
    hB₁, hF₁, hB₂, hF₂,
    IH.mono_r_2_ty le₁ (WShape.HasTypePi.isType_dom hp) (WShape.HasTypePi.isType_dom hp') hValB,
    hEdge.mono_r_2 le₁ le₂ hp hp' (IH.left_ty hValB)⟩

theorem GenLRS.ValTyPi2.join {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {A B : Expr} {b₁ b₂ : WShape n} {f₁ f₂ : WShapeFun n}
    (hCb : b₁.Compat b₂) (hCf : f₁.Compat f₂)
    (hp₁ : WShape.HasTypePi f₁ b₁ true) (hp₂ : WShape.HasTypePi f₂ b₂ true)
    (h1 : GenLRS.ValTyPi2 IH A B b₁ f₁) (h2 : GenLRS.ValTyPi2 IH A B b₂ f₂) :
    GenLRS.ValTyPi2 IH A B (b₁.join b₂ hCb) (f₁.join f₂ hCf) := by
  obtain ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂, rA, rB, pA, pB, pBB, pFF,
    hB₁, hF₁, hB₂, hF₂, hValB₁, hEdge₁⟩ := h1
  obtain ⟨B₁', F₁', B₂', F₂', _, _, _, _, rA', rB', _, _, _, _,
    _, _, _, _, hValB₂, hEdge₂⟩ := h2
  have hEq1 := rA.determ QuotWHNF.forallE rA' QuotWHNF.forallE
  injection hEq1 with hB1eq hF1eq; subst hB1eq; subst hF1eq
  have hEq2 := rB.determ QuotWHNF.forallE rB' QuotWHNF.forallE
  injection hEq2 with hB2eq hF2eq; subst hB2eq; subst hF2eq
  exact ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂, rA, rB, pA, pB, pBB, pFF,
    hB₁, hF₁, hB₂, hF₂,
    IH.join_ty hCb (WShape.HasTypePi.isType_dom hp₁) (WShape.HasTypePi.isType_dom hp₂) hValB₁ hValB₂,
    GenLRS.PiDefEq.join (WShape.HasTypePi.isType_dom hp₁) (WShape.HasTypePi.isType_dom hp₂) hCb hp₁ hp₂ hCf hEdge₁ hEdge₂⟩

theorem GenLRS.ValTyQuot.left {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N : Expr} {b : WShape n} {f : WShapeFun n} (h : GenLRS.ValTyQuot IH M N b f) :
    GenLRS.ValTyQuot IH M M b f := by
  obtain ⟨hq, hb, hf, u₁, _, α₁, _, r₁, _, hu₁, _, rM, _, pM, _, _, _, hα, _, hr, hTyα⟩ := h
  exact ⟨hq, hb, hf, u₁, u₁, α₁, α₁, r₁, r₁, hu₁, hu₁, rM, rM, pM, pM, .same, rfl,
    hα.left, hα.left, hr.left, IH.left_ty hTyα⟩

theorem GenLRS.ValTyQuot.symm (hclosed : EnvClosed t.visible t.equations)
    {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N : Expr} {b : WShape n} {f : WShapeFun n} (h : GenLRS.ValTyQuot IH M N b f) :
    GenLRS.ValTyQuot IH N M b f := by
  obtain ⟨hq, hb, hf, u₁, u₂, α₁, α₂, r₁, r₂, hu₁, hu₂, rM, rN, pM, pN, pQ, hu, hα, _, hr, hTyα⟩ := h
  exact ⟨hq, hb, hf, u₂, u₁, α₂, α₁, r₂, r₁, hu₂, hu₁, rN, rM, pN, pM, pQ.symm, hu.symm,
    Derives.defeqDF (Derives.sortDF hu₁ hu₂ hu) hα.symm, hα.left,
    Derives.defeqDF (Der.relType hclosed hα) hr.symm, IH.symm_ty hTyα⟩

theorem GenLRS.ValTyQuot.trans (hclosed : EnvClosed t.visible t.equations)
    {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M₁ M₂ M₃ : Expr} {b : WShape n} {f : WShapeFun n}
    (h1 : GenLRS.ValTyQuot IH M₁ M₂ b f) (h2 : GenLRS.ValTyQuot IH M₂ M₃ b f) :
    GenLRS.ValTyQuot IH M₁ M₃ b f := by
  obtain ⟨hq, hb, hf, u₁, u₂, α₁, α₂, r₁, r₂, hu₁, hu₂, rM1, rM2, pM1, _, pQ12, hu12, hα12, _, hr12, hTy12⟩ := h1
  obtain ⟨_, _, _, u₂', u₃, α₂', α₃, r₂', r₃, _, hu₃, rM2', rM3, _, pM3, pQ23, hu23, hα23, hα33, hr23, hTy23⟩ := h2
  have hEq := rM2.determ QuotWHNF.quot rM2' QuotWHNF.quot
  injection hEq with hq1 hr2eq; subst hr2eq
  injection hq1 with hc1 hα2eq; subst hα2eq
  injection hc1 with _ hls
  injection hls with hu2eq _; subst hu2eq
  exact ⟨hq, hb, hf, u₁, u₃, α₁, α₃, r₁, r₃, hu₁, hu₃, rM1, rM3, pM1, pM3, pQ12.trans pQ23,
    hu12.trans hu23,
    hα12.trans (Derives.defeqDF (Derives.sortDF hu₂ hu₁ hu12.symm) hα23), hα33,
    hr12.trans (Derives.defeqDF (Der.relType hclosed hα12).symm hr23),
    IH.trans_ty hTy12 hTy23⟩

theorem GenLRS.ValTyQuot.whr {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {A A' B B' : Expr} {b : WShape n} {f : WShapeFun n}
    (hA : QuotWHRedS quotOn Γ₀ A A') (pA : Path t U Γ₀ A A')
    (hB : QuotWHRedS quotOn Γ₀ B B') (pB : Path t U Γ₀ B B') :
    GenLRS.ValTyQuot IH A B b f ↔ GenLRS.ValTyQuot IH A' B' b f := by
  constructor <;>
    rintro ⟨hq, hb, hf, u₁, u₂, α₁, α₂, r₁, r₂, hu₁, hu₂, r1, r2, q1, q2, rest⟩
  · exact ⟨hq, hb, hf, u₁, u₂, α₁, α₂, r₁, r₂, hu₁, hu₂,
      QuotWHRedS.determ_l hA r1 QuotWHNF.quot, QuotWHRedS.determ_l hB r2 QuotWHNF.quot,
      pA.symm.trans q1, pB.symm.trans q2, rest⟩
  · exact ⟨hq, hb, hf, u₁, u₂, α₁, α₂, r₁, r₂, hu₁, hu₂,
      hA.trans r1, hB.trans r2, pA.trans q1, pB.trans q2, rest⟩

theorem GenLRS.ValTyQuot.mono_r_2 {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {A B : Expr} {b b' : WShape n} {f f' : WShapeFun n}
    (le₁ : b ≤ b') (le₂ : f ≤ f')
    (hp : WShape.HasTypePi f b true) (hp' : WShape.HasTypePi f' b' true)
    (h : GenLRS.ValTyQuot IH A B b' f') : GenLRS.ValTyQuot IH A B b f := by
  obtain ⟨hq, hb', hf', u₁, u₂, α₁, α₂, r₁, r₂, hu₁, hu₂, r1, r2, p1, p2, pQ, hu, hα, hα2, hr, hTy⟩ := h
  have hf_bot : f.app WShape.bot = WShape.bot := by
    have h1 := WShapeFun.app_mono_l le₂ WShape.bot
    rw [hf'] at h1; exact WShape.le_bot.1 h1
  exact ⟨hq, WShape.le_trans le₁ hb', hf_bot,
    u₁, u₂, α₁, α₂, r₁, r₂, hu₁, hu₂, r1, r2, p1, p2, pQ, hu, hα, hα2, hr,
    IH.mono_r_2_ty (quotField_mono le₂) (quotField_hasType_pi hp).toType (quotField_hasType_pi hp').toType hTy⟩

theorem GenLRS.ValTyQuot.join {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {A B : Expr} {b₁ b₂ : WShape n} {f₁ f₂ : WShapeFun n}
    (hCb : b₁.Compat b₂) (hCf : f₁.Compat f₂)
    (hp₁ : WShape.HasTypePi f₁ b₁ true) (hp₂ : WShape.HasTypePi f₂ b₂ true)
    (h1 : GenLRS.ValTyQuot IH A B b₁ f₁) (h2 : GenLRS.ValTyQuot IH A B b₂ f₂) :
    GenLRS.ValTyQuot IH A B (b₁.join b₂ hCb) (f₁.join f₂ hCf) := by
  obtain ⟨hq, hb₁, hf₁, u₁, u₂, α₁, α₂, r₁, r₂, hu₁, hu₂, rA, rB, pA, pB, pQ, hu, hα, hα2, hr, hTy1⟩ := h1
  obtain ⟨_, hb₂, hf₂, u₁', u₂', α₁', α₂', r₁', r₂', _, _, rA', rB', _, _, _, _, _, _, _, hTy2⟩ := h2
  have hEq1 := rA.determ QuotWHNF.quot rA' QuotWHNF.quot
  injection hEq1 with hq1 hr1eq; subst hr1eq
  injection hq1 with hc1 hα1eq; subst hα1eq
  injection hc1 with _ hls1; injection hls1 with hu1eq _; subst hu1eq
  have hEq2 := rB.determ QuotWHNF.quot rB' QuotWHNF.quot
  injection hEq2 with hq2 hr2eq; subst hr2eq
  injection hq2 with hc2 hα2eq; subst hα2eq
  injection hc2 with _ hls2; injection hls2 with hu2eq _; subst hu2eq
  have hfJ_bot : (f₁.join f₂ hCf).app WShape.bot = WShape.bot := by
    have hle := WShapeFun.app_join_le_join hCf WShape.bot
    have hjb : (f₁.app WShape.bot).join (f₂.app WShape.bot) (WShapeFun.app_compat hCf WShape.bot) = WShape.bot := by
      simp only [hf₁, hf₂, WShape.bot_join]
    rw [hjb] at hle; exact WShape.le_bot.1 hle
  have hC_qf := quotField_compat hCf
  have ht1 : (quotField f₁).HasType WShape.type := (quotField_hasType_pi hp₁).toType
  have ht2 : (quotField f₂).HasType WShape.type := (quotField_hasType_pi hp₂).toType
  have htJ' : ((quotField f₁).join (quotField f₂) hC_qf).HasType WShape.type := by
    have hJ := ht1.join hC_qf (WShape.compat_refl _) ht2
    rwa [WShape.sort_join_sort] at hJ
  have htJ : (quotField (f₁.join f₂ hCf)).HasType WShape.type :=
    Shape.HasType.mono_equiv ((quotField f₁).join (quotField f₂) hC_qf).2
      (quotField (f₁.join f₂ hCf)).2 WShape.type.2
      (quotField_join_app_le hCf) (quotField_app_join_le hCf) htJ'
  exact ⟨hq, WShape.join_lub hCb hb₁ hb₂, hfJ_bot,
    u₁, u₂, α₁, α₂, r₁, r₂, hu₁, hu₂, rA, rB, pA, pB, pQ, hu, hα, hα2, hr,
    IH.mono_r_2_ty (quotField_app_join_le hCf) htJ htJ' (IH.join_ty hC_qf ht1 ht2 hTy1 hTy2)⟩

theorem GenLRS.ValTyPi2_not_ValTyQuot {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M₁ M₂ : Expr} {b₁ b₂ : WShape n} {f₁ f₂ : WShapeFun n}
    (hpi : GenLRS.ValTyPi2 IH M₁ M₂ b₁ f₁) (hq : GenLRS.ValTyQuot IH M₁ M₂ b₂ f₂) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, r1, _⟩ := hpi
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, r2, _⟩ := hq
  exact QuotWHRedS.not_forallE_and_quot r1 r2

theorem GenLRS.ValLam_not_ValQuotElem {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M₁ N₁ M₂ N₂ A : Expr} {g₁ g₂ : WShapeFun n} {a₁ a₁' : WShape n} {a₂ a₂' : WShapeFun n}
    (hlam : GenLRS.ValLam IH M₁ N₁ A g₁ a₁ a₂) (hq : GenLRS.ValQuotElem IH M₂ N₂ A g₂ a₁' a₂') : False := by
  obtain ⟨_, _, _, _, r1, _⟩ := hlam
  obtain ⟨_, _, _, _, _, _, _, _, r2, _⟩ := hq
  exact QuotWHRedS.not_forallE_and_quot r1 r2

theorem GenLRS.ValLam.left {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N A : Expr} {mg : WShapeFun n} {a₁ : WShape n} {a₂ : WShapeFun n}
    (h : GenLRS.ValLam IH M N A mg a₁ a₂) : GenLRS.ValLam IH M M A mg a₁ a₂ := by
  obtain ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE, hP⟩ := h
  exact ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE, hP.left⟩

theorem GenLRS.ValLam.symm {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N A : Expr} {mg : WShapeFun n} {a₁ : WShape n} {a₂ : WShapeFun n}
    (h : GenLRS.ValLam IH M N A mg a₁ a₂) : GenLRS.ValLam IH N M A mg a₁ a₂ := by
  obtain ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE, hP⟩ := h
  exact ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE, hP.symm⟩

theorem GenLRS.ValLam.trans {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M₁ M₂ M₃ A : Expr} {mg : WShapeFun n} {a₁ : WShape n} {a₂ : WShapeFun n}
    (h1 : GenLRS.ValLam IH M₁ M₂ A mg a₁ a₂) (h2 : GenLRS.ValLam IH M₂ M₃ A mg a₁ a₂) :
    GenLRS.ValLam IH M₁ M₃ A mg a₁ a₂ := by
  obtain ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE, hP1⟩ := h1
  obtain ⟨A₁', A₂', _, _, rA', _, _, _, _, _, hP2⟩ := h2
  have hEq := rA.determ QuotWHNF.forallE rA' QuotWHNF.forallE
  injection hEq with h1eq h2eq; subst h1eq; subst h2eq
  exact ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE, hP1.trans hP2⟩

theorem GenLRS.ValLam.conv {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {A B M N : Expr} {mg : WShapeFun n} {a₁ : WShape n} {a₂ : WShapeFun n}
    (hTy : GenLRS.ValTyPi2 IH A B a₁ a₂) (h : GenLRS.ValLam IH M N A mg a₁ a₂) :
    GenLRS.ValLam IH M N B mg a₁ a₂ := by
  obtain ⟨B₁, F₁, B', F', _, _, u₂, v₂, rA, rA', _, pA', pBB', _, _, _, hB', hF', hValB, hEdge⟩ := hTy
  obtain ⟨A₁, A₂, _, _, rA₁, _, _, _, _, _, hP⟩ := h
  have hEq := rA.determ QuotWHNF.forallE rA₁ QuotWHNF.forallE
  injection hEq with h1eq h2eq; subst h1eq; subst h2eq
  refine ⟨B', F', u₂, v₂, rA', pA', hB', IH.left_ty (IH.symm_ty hValB), hF', ?_, ?_⟩
  · refine ⟨fun hp ha a1 => ?_, fun hp ha a1 => ?_⟩ <;>
      have ha' := pBB'.symm.cast ha
    · exact and_self_iff.2 (hEdge.1 hp ha' (IH.conv (IH.symm_ty hValB) a1)).2
    · exact (hEdge.1 hp ha' (IH.conv (IH.symm_ty hValB) a1)).2
  · refine ⟨fun hp ha a1 => ?_, fun hp ha a1 => ?_⟩
    all_goals
      have a2 := IH.conv (IH.symm_ty hValB) a1
      have ha' := pBB'.symm.cast ha
      have c := hEdge.2 hp (Der.left ha') (IH.left a2)
    · obtain ⟨v1, v2⟩ := hP.1 hp ha' a2
      exact ⟨IH.conv c v1, IH.conv c v2⟩
    · exact IH.conv c (hP.2 hp ha' a2)

theorem GenLRS.ValLam.mono_r_2 {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N A : Expr} {mg : WShapeFun n} {a₁ a₁' : WShape n} {a₂ a₂' : WShapeFun n}
    (le₁ : a₁ ≤ a₁') (le₂ : a₂ ≤ a₂')
    (hp : WShape.HasTypePi a₂ a₁ true) (hp' : WShape.HasTypePi a₂' a₁' true)
    (hm' : WShape.HasTypeLam mg a₁ a₂)
    (h : GenLRS.ValLam IH M N A mg a₁' a₂') : GenLRS.ValLam IH M N A mg a₁ a₂ := by
  obtain ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hEdge, hP⟩ := h
  exact ⟨A₁, A₂, u, v, rA, pA, hA₁,
    IH.mono_r_2_ty le₁ (WShape.HasTypePi.isType_dom hp) (WShape.HasTypePi.isType_dom hp') hValA, hA₂,
    hEdge.mono_r_2 le₁ le₂ hp hp' hValA,
    hP.mono_r_2 le₁ le₂ hm' hValA hp'⟩

theorem GenLRS.ValLam.mono_r_1 {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N A : Expr} {mg : WShapeFun n} {a₁ a₁' : WShape n} {a₂ a₂' : WShapeFun n}
    (le₁ : a₁ ≤ a₁') (le₂ : a₂ ≤ a₂')
    (hm_lam : WShape.HasTypeLam mg a₁ a₂) (hm'_lam : WShape.HasTypeLam mg a₁' a₂')
    (hA : GenLRS.ValTyPi2 IH A A a₁' a₂') (h : GenLRS.ValLam IH M N A mg a₁ a₂) :
    GenLRS.ValLam IH M N A mg a₁' a₂' := by
  obtain ⟨A₁, A₂, _, _, rA, pA, _, _, _, _, hP⟩ := h
  obtain ⟨B₁, F₁, _, _, u₁, v₁, _, _, rA', _, _, _, _, _, hB₁, hF₁, _, _, hValB, hEdge_tgt⟩ := hA
  have hEq := rA.determ QuotWHNF.forallE rA' QuotWHNF.forallE
  injection hEq with h1eq h2eq; subst h1eq; subst h2eq
  exact ⟨A₁, A₂, u₁, v₁, rA, pA, hB₁, IH.left_ty hValB, hF₁, hEdge_tgt.left,
    hP.mono_r_1 le₁ le₂ hm_lam hm'_lam hEdge_tgt.left⟩

theorem GenLRS.ValLam.mono_l {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N A : Expr} {g g' : WShapeFun n} {a₁ : WShape n} {a₂ : WShapeFun n}
    (le : g ≤ g') (hm_lam : WShape.HasTypeLam g a₁ a₂) (hm'_lam : WShape.HasTypeLam g' a₁ a₂)
    (h : GenLRS.ValLam IH M N A g' a₁ a₂) : GenLRS.ValLam IH M N A g a₁ a₂ := by
  obtain ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE, hP⟩ := h
  exact ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE, hP.mono_l le hm_lam hm'_lam⟩

theorem GenLRS.ValLam.whr {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M M' N N' A : Expr} {mg : WShapeFun n} {a₁ : WShape n} {a₂ : WShapeFun n}
    (hM : QuotWHRedS quotOn Γ₀ M M') (dM : Der t U Γ₀ M M' A)
    (hN : QuotWHRedS quotOn Γ₀ N N') (dN : Der t U Γ₀ N N' A) :
    GenLRS.ValLam IH M N A mg a₁ a₂ ↔ GenLRS.ValLam IH M' N' A mg a₁ a₂ := by
  constructor <;> rintro ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE, hP⟩
  · exact ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE,
      (GenLRS.LamDefEq.whr hM (pA.cast dM) hN (pA.cast dN)).1 hP⟩
  · exact ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE,
      (GenLRS.LamDefEq.whr hM (pA.cast dM) hN (pA.cast dN)).2 hP⟩

theorem GenLRS.ValQuotElem.left {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N A : Expr} {mg : WShapeFun n} {a₁ : WShape n} {a₂ : WShapeFun n}
    (h : GenLRS.ValQuotElem IH M N A mg a₁ a₂) : GenLRS.ValQuotElem IH M M A mg a₁ a₂ := by
  obtain ⟨hq, ha1, ha2b, hgb, u, α, r, hu, rA, pA, hα, hr, hTyα,
    u₁, _, α₁, _, r₁, _, x₁, _, hu₁, _, rM, _, dM, _, hu1, _, hα1, _, hr1, _, dx, hx⟩ := h
  exact ⟨hq, ha1, ha2b, hgb, u, α, r, hu, rA, pA, hα, hr, hTyα,
    u₁, u₁, α₁, α₁, r₁, r₁, x₁, x₁, hu₁, hu₁, rM, rM, dM, dM, hu1, hu1, hα1, hα1, hr1, hr1,
    dx.left, IH.left hx⟩

theorem GenLRS.ValQuotElem.symm {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N A : Expr} {mg : WShapeFun n} {a₁ : WShape n} {a₂ : WShapeFun n}
    (h : GenLRS.ValQuotElem IH M N A mg a₁ a₂) : GenLRS.ValQuotElem IH N M A mg a₁ a₂ := by
  obtain ⟨hq, ha1, ha2b, hgb, u, α, r, hu, rA, pA, hα, hr, hTyα,
    u₁, u₂, α₁, α₂, r₁, r₂, x₁, x₂, hu₁, hu₂, rM, rN, dM, dN, hu1, hu2, hα1, hα2, hr1, hr2, dx, hx⟩ := h
  exact ⟨hq, ha1, ha2b, hgb, u, α, r, hu, rA, pA, hα, hr, hTyα,
    u₂, u₁, α₂, α₁, r₂, r₁, x₂, x₁, hu₂, hu₁, rN, rM, dN, dM, hu2, hu1, hα2, hα1, hr2, hr1,
    dx.symm, IH.symm hx⟩

theorem GenLRS.ValQuotElem.trans {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M₁ M₂ M₃ A : Expr} {mg : WShapeFun n} {a₁ : WShape n} {a₂ : WShapeFun n}
    (h1 : GenLRS.ValQuotElem IH M₁ M₂ A mg a₁ a₂) (h2 : GenLRS.ValQuotElem IH M₂ M₃ A mg a₁ a₂) :
    GenLRS.ValQuotElem IH M₁ M₃ A mg a₁ a₂ := by
  obtain ⟨hq, ha1, ha2b, hgb, u, α, r, hu, rA, pA, hα, hr, hTyα,
    u₁, u₂, α₁, α₂, r₁, r₂, x₁, x₂, hu₁, _, rM1, rM2, dM1, _, hu1, _, hα1, _, hr1, _, dx12, hx12⟩ := h1
  obtain ⟨_, _, _, _, u', α', r', _, rA', _, _, _, _,
    u₂', u₃, α₂', α₃, r₂', r₃, x₂', x₃, _, hu₃, rM2', rM3, _, dM3, _, hu3, _, hα3, _, hr3, dx23, hx23⟩ := h2
  have hEqA := rA.determ QuotWHNF.quot rA' QuotWHNF.quot
  injection hEqA with hqA hrAeq; subst hrAeq
  injection hqA with hcA hαAeq; subst hαAeq
  injection hcA with _ hlsA; injection hlsA with huAeq _; subst huAeq
  have hEqM := rM2.determ QuotWHNF.quotMk rM2' QuotWHNF.quotMk
  injection hEqM with hqM hx2eq; subst hx2eq
  injection hqM with hqM1 hr2eq; subst hr2eq
  injection hqM1 with hcM hα2eq; subst hα2eq
  injection hcM with _ hlsM; injection hlsM with hu2eq _; subst hu2eq
  exact ⟨hq, ha1, ha2b, hgb, u, α, r, hu, rA, pA, hα, hr, hTyα,
    u₁, u₃, α₁, α₃, r₁, r₃, x₁, x₃, hu₁, hu₃, rM1, rM3, dM1, dM3, hu1, hu3, hα1, hα3, hr1, hr3,
    dx12.trans dx23, IH.trans hx12 hx23⟩

theorem GenLRS.ValQuotElem.conv (hclosed : EnvClosed t.visible t.equations)
    {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {A B M N : Expr} {mg : WShapeFun n} {a₁ : WShape n} {a₂ : WShapeFun n}
    (hTy : GenLRS.ValTyQuot IH A B a₁ a₂) (h : GenLRS.ValQuotElem IH M N A mg a₁ a₂) :
    GenLRS.ValQuotElem IH M N B mg a₁ a₂ := by
  obtain ⟨_, _, _, u, u', α, α', r, r', hu, hu', rA, rB, _, pB, pQ, hu_eq, hα, hα', hr, hTyα⟩ := hTy
  obtain ⟨hq, ha1, ha2b, hgb, u0, α0, r0, _, rA0, _, _, _, _,
    u₁, u₂, α₁, α₂, r₁, r₂, x₁, x₂, hu₁, hu₂, rM, rN, dM, dN, hu1, hu2, hα1, hα2, hr1, hr2, dx, hx⟩ := h
  have hEqA := rA.determ QuotWHNF.quot rA0 QuotWHNF.quot
  injection hEqA with hqA hrAeq; subst hrAeq
  injection hqA with hcA hαAeq; subst hαAeq
  injection hcA with _ hlsA; injection hlsA with huAeq _; subst huAeq
  have hrel := Der.relType hclosed hα
  have hsort : Der t U Γ₀ (.sort u) (.sort u') (.sort (.succ u)) := Derives.sortDF hu hu' hu_eq
  exact ⟨hq, ha1, ha2b, hgb, u', α', r', hu', rB, pB, hα',
    Derives.defeqDF hrel hr.right, IH.left_ty (IH.symm_ty hTyα),
    u₁, u₂, α₁, α₂, r₁, r₂, x₁, x₂, hu₁, hu₂, rM, rN,
    pQ.cast dM, pQ.cast dN, hu1.trans hu_eq, hu2.trans hu_eq,
    Derives.defeqDF hsort (hα1.trans hα), Derives.defeqDF hsort (hα2.trans hα),
    Derives.defeqDF hrel (hr1.trans hr), Derives.defeqDF hrel (hr2.trans hr),
    Derives.defeqDF hα dx, IH.conv hTyα hx⟩

theorem GenLRS.ValQuotElem.mono_r_2 {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N A : Expr} {mg : WShapeFun n} {a₁ a₁' : WShape n} {a₂ a₂' : WShapeFun n}
    (le₁ : a₁ ≤ a₁') (le₂ : a₂ ≤ a₂')
    (hp : WShape.HasTypePi a₂ a₁ true) (hp' : WShape.HasTypePi a₂' a₁' true)
    (hm' : WShape.HasTypeLam mg a₁ a₂)
    (h : GenLRS.ValQuotElem IH M N A mg a₁' a₂') : GenLRS.ValQuotElem IH M N A mg a₁ a₂ := by
  obtain ⟨hq, ha1', ha2b', hgb, u, α, r, hu, rA, pA, hα, hr, hTyα,
    u₁, u₂, α₁, α₂, r₁, r₂, x₁, x₂, hu₁, hu₂, rM, rN, dM, dN, hu1, hu2, hα1, hα2, hr1, hr2, dx, hx⟩ := h
  have ha2b : a₂.app WShape.bot = WShape.bot := by
    have h1 := WShapeFun.app_mono_l le₂ WShape.bot
    rw [ha2b'] at h1; exact WShape.le_bot.1 h1
  exact ⟨hq, WShape.le_trans le₁ ha1', ha2b, hgb, u, α, r, hu, rA, pA, hα, hr,
    IH.mono_r_2_ty (quotField_mono le₂) (quotField_hasType_pi hp).toType (quotField_hasType_pi hp').toType hTyα,
    u₁, u₂, α₁, α₂, r₁, r₂, x₁, x₂, hu₁, hu₂, rM, rN, dM, dN, hu1, hu2, hα1, hα2, hr1, hr2, dx,
    IH.mono_r_2 (quotField_mono le₂) (quotField_hasType_lam hm') (quotField_hasType_pi hp').toType hx⟩

theorem GenLRS.ValQuotElem.mono_r_1 {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N A : Expr} {mg : WShapeFun n} {a₁ a₁' : WShape n} {a₂ a₂' : WShapeFun n}
    (_le₁ : a₁ ≤ a₁') (le₂ : a₂ ≤ a₂')
    (hm_lam : WShape.HasTypeLam mg a₁ a₂) (hm'_lam : WShape.HasTypeLam mg a₁' a₂')
    (hA : GenLRS.ValTyQuot IH A A a₁' a₂') (h : GenLRS.ValQuotElem IH M N A mg a₁ a₂) :
    GenLRS.ValQuotElem IH M N A mg a₁' a₂' := by
  obtain ⟨_, ha1', ha2b', u', _, α', _, r', _, _, _, rA', _, _, _, _, _, _, _, _, hTyα'⟩ := hA
  obtain ⟨hq, _, _, hgb, u, α, r, hu, rA, pA, hα, hr, _,
    u₁, u₂, α₁, α₂, r₁, r₂, x₁, x₂, hu₁, hu₂, rM, rN, dM, dN, hu1, hu2, hα1, hα2, hr1, hr2, dx, hx⟩ := h
  have hEqA := rA.determ QuotWHNF.quot rA' QuotWHNF.quot
  injection hEqA with hqA hrAeq; subst hrAeq
  injection hqA with hcA hαAeq; subst hαAeq
  injection hcA with _ hlsA; injection hlsA with huAeq _; subst huAeq
  exact ⟨hq, ha1', ha2b', hgb, u, α, r, hu, rA, pA, hα, hr, IH.left_ty hTyα',
    u₁, u₂, α₁, α₂, r₁, r₂, x₁, x₂, hu₁, hu₂, rM, rN, dM, dN, hu1, hu2, hα1, hα2, hr1, hr2, dx,
    IH.mono_r_1 (quotField_mono le₂) (quotField_hasType_lam hm_lam) (quotField_hasType_lam hm'_lam)
      (IH.left_ty hTyα') hx⟩

theorem GenLRS.ValQuotElem.mono_l {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N A : Expr} {g g' : WShapeFun n} {a₁ : WShape n} {a₂ : WShapeFun n}
    (le : g ≤ g') (hm_lam : WShape.HasTypeLam g a₁ a₂) (hm'_lam : WShape.HasTypeLam g' a₁ a₂)
    (h : GenLRS.ValQuotElem IH M N A g' a₁ a₂) : GenLRS.ValQuotElem IH M N A g a₁ a₂ := by
  obtain ⟨hq, ha1, ha2b, hgb', u, α, r, hu, rA, pA, hα, hr, hTyα,
    u₁, u₂, α₁, α₂, r₁, r₂, x₁, x₂, hu₁, hu₂, rM, rN, dM, dN, hu1, hu2, hα1, hα2, hr1, hr2, dx, hx⟩ := h
  have hgb : g.app WShape.bot = WShape.bot := by
    have h1 := WShapeFun.app_mono_l le WShape.bot
    rw [hgb'] at h1; exact WShape.le_bot.1 h1
  exact ⟨hq, ha1, ha2b, hgb, u, α, r, hu, rA, pA, hα, hr, hTyα,
    u₁, u₂, α₁, α₂, r₁, r₂, x₁, x₂, hu₁, hu₂, rM, rN, dM, dN, hu1, hu2, hα1, hα2, hr1, hr2, dx,
    IH.mono_l (quotField_mono le) (quotField_hasType_lam hm_lam) (quotField_hasType_lam hm'_lam) hx⟩

theorem GenLRS.ValQuotElem.whr {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M M' N N' A : Expr} {mg : WShapeFun n} {a₁ : WShape n} {a₂ : WShapeFun n}
    (hM : QuotWHRedS quotOn Γ₀ M M') (dM : Der t U Γ₀ M M' A)
    (hN : QuotWHRedS quotOn Γ₀ N N') (dN : Der t U Γ₀ N N' A) :
    GenLRS.ValQuotElem IH M N A mg a₁ a₂ ↔ GenLRS.ValQuotElem IH M' N' A mg a₁ a₂ := by
  constructor <;>
    rintro ⟨hq, ha1, ha2b, hgb, u, α, r, hu, rA, pA, hα, hr, hTyα,
      u₁, u₂, α₁, α₂, r₁, r₂, x₁, x₂, hu₁, hu₂, rM, rN, dM0, dN0, rest⟩
  · exact ⟨hq, ha1, ha2b, hgb, u, α, r, hu, rA, pA, hα, hr, hTyα,
      u₁, u₂, α₁, α₂, r₁, r₂, x₁, x₂, hu₁, hu₂,
      QuotWHRedS.determ_l hM rM QuotWHNF.quotMk, QuotWHRedS.determ_l hN rN QuotWHNF.quotMk,
      (pA.cast dM).symm.trans dM0, (pA.cast dN).symm.trans dN0, rest⟩
  · exact ⟨hq, ha1, ha2b, hgb, u, α, r, hu, rA, pA, hα, hr, hTyα,
      u₁, u₂, α₁, α₂, r₁, r₂, x₁, x₂, hu₁, hu₂,
      hM.trans rM, hN.trans rN,
      (pA.cast dM).trans dM0, (pA.cast dN).trans dN0, rest⟩

def GenLRS.TyDefEq {U n : Nat} {Γ₀ : List LocalDecl} (IH : GenLogRel t quotOn U Γ₀ n) (M N : Expr) :
    WShape (n + 1) → Prop
  | ⟨.bot, _⟩ | ⟨.zero, _⟩ | ⟨.succ _, _⟩ | ⟨.lam _, _⟩ => True
  | ⟨.sort _, _⟩ =>
      ∃ l₁ l₂, QuotWHRedS quotOn Γ₀ M (.sort l₁) ∧ QuotWHRedS quotOn Γ₀ N (.sort l₂) ∧
        Path t U Γ₀ M (.sort l₁) ∧ Path t U Γ₀ N (.sort l₂) ∧ l₁ ≈ l₂
  | ⟨.nat, _⟩ =>
      QuotWHRedS quotOn Γ₀ M (.const natName []) ∧ QuotWHRedS quotOn Γ₀ N (.const natName []) ∧
      Path t U Γ₀ M (.const natName []) ∧ Path t U Γ₀ N (.const natName [])
  | ⟨.forallE b f, wf⟩ =>
      if quotOn then
        GenLRS.ValTyPi2 IH M N ⟨b, wf.1⟩ ⟨f, wf.2⟩ ∨ GenLRS.ValTyQuot IH M N ⟨b, wf.1⟩ ⟨f, wf.2⟩
      else
        GenLRS.ValTyPi2 IH M N ⟨b, wf.1⟩ ⟨f, wf.2⟩

theorem GenLRS.tyDefEq_pi_intro {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N : Expr} {b : WShape n} {f : WShapeFun n} (h : GenLRS.ValTyPi2 IH M N b f) :
    GenLRS.TyDefEq IH M N (WShape.forallE b f) := by
  cases quotOn <;> first | exact h | exact Or.inl h

theorem GenLRS.tyDefEq_quot_intro {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t true U Γ₀ n}
    {M N : Expr} {b : WShape n} {f : WShapeFun n} (h : GenLRS.ValTyQuot IH M N b f) :
    GenLRS.TyDefEq IH M N (WShape.forallE b f) :=
  Or.inr h

theorem GenLRS.tyDefEq_forallE_inv {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {B F N : Expr} {b : WShape n} {f : WShapeFun n}
    (h : GenLRS.TyDefEq IH (.forallE B F) N (WShape.forallE b f)) :
    GenLRS.ValTyPi2 IH (.forallE B F) N b f := by
  cases quotOn with
  | false => exact h
  | true =>
    rcases h with hpi | hq
    · exact hpi
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, r1, _⟩ := hq
      exact absurd r1 (QuotWHRedS.not_forallE_and_quot .rfl)

theorem GenLRS.tyDefEq_forallE_eq_inv {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M₁ M₂ B F : Expr} {b : WShape n} {f : WShapeFun n}
    (heq : M₁ = .forallE B F)
    (h : GenLRS.TyDefEq IH M₁ M₂ (WShape.forallE b f)) :
    GenLRS.ValTyPi2 IH M₁ M₂ b f := by
  subst heq; exact GenLRS.tyDefEq_forallE_inv h

theorem GenLRS.tyDefEq_quot_inv {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t true U Γ₀ n}
    {u : VLevel} {α r N : Expr} {b : WShape n} {f : WShapeFun n}
    (h : GenLRS.TyDefEq IH (.app (.app (.const quotName [u]) α) r) N (WShape.forallE b f)) :
    GenLRS.ValTyQuot IH (.app (.app (.const quotName [u]) α) r) N b f := by
  rcases h with hpi | hq
  · obtain ⟨_, _, _, _, _, _, _, _, r1, _⟩ := hpi
    exact (QuotWHRedS.not_forallE_and_quot r1 .rfl).elim
  · exact hq

theorem GenLRS.TyDefEq.left {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N : Expr} {m : WShape (n + 1)} (h : GenLRS.TyDefEq IH M N m) :
    GenLRS.TyDefEq IH M M m := by
  rcases m with ⟨sm, wm⟩
  cases sm with
  | bot | zero | succ _ | lam _ => trivial
  | sort _ =>
    obtain ⟨l₁, _, rM, _, pM, _, _⟩ := h
    exact ⟨l₁, l₁, rM, rM, pM, pM, rfl⟩
  | nat =>
    obtain ⟨rM, _, pM, _⟩ := h
    exact ⟨rM, rM, pM, pM⟩
  | forallE b f =>
    cases quotOn with
    | false => exact h.left
    | true => exact h.elim (fun hpi => Or.inl hpi.left) (fun hq => Or.inr hq.left)

theorem GenLRS.TyDefEq.symm (hclosed : EnvClosed t.visible t.equations)
    {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N : Expr} {m : WShape (n + 1)} (h : GenLRS.TyDefEq IH M N m) :
    GenLRS.TyDefEq IH N M m := by
  rcases m with ⟨sm, wm⟩
  cases sm with
  | bot | zero | succ _ | lam _ => trivial
  | sort _ =>
    obtain ⟨l₁, l₂, rM, rN, pM, pN, heq⟩ := h
    exact ⟨l₂, l₁, rN, rM, pN, pM, heq.symm⟩
  | nat =>
    obtain ⟨rM, rN, pM, pN⟩ := h
    exact ⟨rN, rM, pN, pM⟩
  | forallE b f =>
    cases quotOn with
    | false => exact h.symm hclosed
    | true => exact h.elim (fun hpi => Or.inl (hpi.symm hclosed)) (fun hq => Or.inr (hq.symm hclosed))

theorem GenLRS.TyDefEq.trans (hclosed : EnvClosed t.visible t.equations)
    {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M₁ M₂ M₃ : Expr} {m : WShape (n + 1)}
    (h1 : GenLRS.TyDefEq IH M₁ M₂ m) (h2 : GenLRS.TyDefEq IH M₂ M₃ m) :
    GenLRS.TyDefEq IH M₁ M₃ m := by
  rcases m with ⟨sm, wm⟩
  cases sm with
  | bot | zero | succ _ | lam _ => trivial
  | sort _ =>
    obtain ⟨l₁, l₂, r1, r2, p1, _, e12⟩ := h1
    obtain ⟨l₂', l₃, r2', r3, _, p3, e23⟩ := h2
    have hEq := r2.determ QuotWHNF.sort r2' QuotWHNF.sort
    injection hEq with hEq; subst hEq
    exact ⟨l₁, l₃, r1, r3, p1, p3, e12.trans e23⟩
  | nat =>
    exact ⟨h1.1, h2.2.1, h1.2.2.1, h2.2.2.2⟩
  | forallE b f =>
    cases quotOn with
    | false => exact h1.trans hclosed h2
    | true =>
      rcases h1 with h1pi | h1q
      · rcases h2 with h2pi | h2q
        · exact Or.inl (h1pi.trans hclosed h2pi)
        · obtain ⟨_, _, _, _, _, _, _, _, _, r2, _⟩ := h1pi
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, r2', _⟩ := h2q
          exact (QuotWHRedS.not_forallE_and_quot r2 r2').elim
      · rcases h2 with h2pi | h2q
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, r2, _⟩ := h1q
          obtain ⟨_, _, _, _, _, _, _, _, r2', _⟩ := h2pi
          exact (QuotWHRedS.not_forallE_and_quot r2' r2).elim
        · exact Or.inr (h1q.trans hclosed h2q)

theorem GenLRS.TyDefEq.whr {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {A A' B B' : Expr} {m : WShape (n + 1)}
    (hA : QuotWHRedS quotOn Γ₀ A A') (pA : Path t U Γ₀ A A')
    (hB : QuotWHRedS quotOn Γ₀ B B') (pB : Path t U Γ₀ B B') :
    GenLRS.TyDefEq IH A B m ↔ GenLRS.TyDefEq IH A' B' m := by
  rcases m with ⟨sm, wm⟩
  cases sm with
  | bot | zero | succ _ | lam _ => exact Iff.rfl
  | sort _ =>
    constructor <;> intro ⟨l₁, l₂, r1, r2, q1, q2, heq⟩
    · exact ⟨l₁, l₂, QuotWHRedS.determ_l hA r1 QuotWHNF.sort, QuotWHRedS.determ_l hB r2 QuotWHNF.sort,
        pA.symm.trans q1, pB.symm.trans q2, heq⟩
    · exact ⟨l₁, l₂, hA.trans r1, hB.trans r2, pA.trans q1, pB.trans q2, heq⟩
  | nat =>
    constructor <;> intro ⟨r1, r2, q1, q2⟩
    · exact ⟨QuotWHRedS.determ_l hA r1 QuotWHNF.const, QuotWHRedS.determ_l hB r2 QuotWHNF.const,
        pA.symm.trans q1, pB.symm.trans q2⟩
    · exact ⟨hA.trans r1, hB.trans r2, pA.trans q1, pB.trans q2⟩
  | forallE b f =>
    cases quotOn with
    | false => exact GenLRS.ValTyPi2.whr hA pA hB pB
    | true => exact or_congr (GenLRS.ValTyPi2.whr hA pA hB pB) (GenLRS.ValTyQuot.whr hA pA hB pB)

def GenLRS.DefEq {U n : Nat} {Γ₀ : List LocalDecl} (IH : GenLogRel t quotOn U Γ₀ n)
    (M N A : Expr) (m a : WShape (n + 1)) : Prop :=
  match ha : a.1 with
  | .bot => True
  | .sort _ =>
      match m.1 with
      | .bot => True
      | _ => (∃ l, Path t U Γ₀ A (.sort l)) ∧ GenLRS.TyDefEq IH M N m
  | .nat =>
      match hm : m.1 with
      | .bot => True
      | .zero =>
          QuotWHRedS quotOn Γ₀ A (.const natName []) ∧ Path t U Γ₀ A (.const natName []) ∧
          QuotWHRedS quotOn Γ₀ M (.const natZeroName []) ∧ QuotWHRedS quotOn Γ₀ N (.const natZeroName []) ∧
          Der t U Γ₀ M (.const natZeroName []) (.const natName []) ∧
          Der t U Γ₀ N (.const natZeroName []) (.const natName [])
      | .succ k =>
          QuotWHRedS quotOn Γ₀ A (.const natName []) ∧ Path t U Γ₀ A (.const natName []) ∧
          ∃ M' N',
            QuotWHRedS quotOn Γ₀ M (.app (.const natSuccName []) M') ∧
            QuotWHRedS quotOn Γ₀ N (.app (.const natSuccName []) N') ∧
            Der t U Γ₀ M (.app (.const natSuccName []) M') (.const natName []) ∧
            Der t U Γ₀ N (.app (.const natSuccName []) N') (.const natName []) ∧
            Der t U Γ₀ M' N' (.const natName []) ∧
            IH.DefEq M' N' (.const natName []) ⟨k, show Shape.WF (n := n + 1) (ShapeS.succ k) from hm ▸ m.2⟩ WShape.nat
      | _ => False
  | .forallE a₁ a₂ =>
      have wfa1 : a₁.WF := (ha ▸ a.2).1
      have wfa2 : ShapeFun.WF Shape.WF a₂ := (ha ▸ a.2).2
      match hm : m.1 with
      | .bot => True
      | .lam mg =>
          if quotOn then
            GenLRS.ValLam IH M N A ⟨mg, (hm ▸ m.2).1⟩ ⟨a₁, wfa1⟩ ⟨a₂, wfa2⟩ ∨
            GenLRS.ValQuotElem IH M N A ⟨mg, (hm ▸ m.2).1⟩ ⟨a₁, wfa1⟩ ⟨a₂, wfa2⟩
          else
            GenLRS.ValLam IH M N A ⟨mg, (hm ▸ m.2).1⟩ ⟨a₁, wfa1⟩ ⟨a₂, wfa2⟩
      | _ => False
  | _ => False

theorem GenLRS.defEq_lam_intro {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N A : Expr} {g : WShapeFun n} {a₁ : WShape n} {a₂ : WShapeFun n}
    (h : GenLRS.ValLam IH M N A g a₁ a₂) (hnz : ShapeFun.NonZero g.1 := by assumption) :
    GenLRS.DefEq IH M N A (WShape.lam g hnz) (WShape.forallE a₁ a₂) := by
  cases quotOn <;> first | exact h | exact Or.inl h

theorem GenLRS.defEq_quot_intro {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t true U Γ₀ n}
    {M N A : Expr} {g : WShapeFun n} {a₁ : WShape n} {a₂ : WShapeFun n}
    (h : GenLRS.ValQuotElem IH M N A g a₁ a₂) (hnz : ShapeFun.NonZero g.1 := by assumption) :
    GenLRS.DefEq IH M N A (WShape.lam g hnz) (WShape.forallE a₁ a₂) :=
  Or.inr h

theorem GenLRS.defEq_lam_forallE_inv {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t quotOn U Γ₀ n}
    {M N B F : Expr} {g : WShapeFun n} {hnz : ShapeFun.NonZero g.1}
    {a₁ : WShape n} {a₂ : WShapeFun n}
    (h : GenLRS.DefEq IH M N (.forallE B F) (WShape.lam g hnz) (WShape.forallE a₁ a₂)) :
    GenLRS.ValLam IH M N (.forallE B F) g a₁ a₂ := by
  cases quotOn with
  | false => exact h
  | true =>
    rcases h with hlam | hq
    · exact hlam
    · obtain ⟨_, _, _, _, _, _, _, _, rA, _⟩ := hq
      exact absurd rA (QuotWHRedS.not_forallE_and_quot .rfl)

theorem GenLRS.defEq_quot_inv {U n : Nat} {Γ₀ : List LocalDecl} {IH : GenLogRel t true U Γ₀ n}
    {M N : Expr} {u : VLevel} {α r : Expr} {g : WShapeFun n} {hnz : ShapeFun.NonZero g.1}
    {a₁ : WShape n} {a₂ : WShapeFun n}
    (h : GenLRS.DefEq IH M N (.app (.app (.const quotName [u]) α) r) (WShape.lam g hnz) (WShape.forallE a₁ a₂)) :
    GenLRS.ValQuotElem IH M N (.app (.app (.const quotName [u]) α) r) g a₁ a₂ := by
  rcases h with hlam | hq
  · obtain ⟨_, _, _, _, rA, _⟩ := hlam
    exact (QuotWHRedS.not_forallE_and_quot rA .rfl).elim
  · exact hq

def GenLRS (hclosed : EnvClosed t.visible t.equations)
    {U n : Nat} {Γ₀ : List LocalDecl} (IH : GenLogRel t quotOn U Γ₀ n) :
    GenLogRel t quotOn U Γ₀ (n + 1) where
  DefEq := GenLRS.DefEq IH
  TyDefEq := GenLRS.TyDefEq IH
  sort_iff := Iff.rfl
  sort_iff_ty := Iff.rfl
  nat_iff_ty := Iff.rfl
  bot {_ _ _ a} ha := by
    rcases WShape.HasType.type_casesS ha with rfl | ⟨_, rfl⟩ | rfl | ⟨_, _, rfl, _⟩ <;> trivial
  toType {_ _ _ m _} h := by
    rcases m with ⟨sm, _⟩
    cases sm with
    | bot => trivial
    | _ => exact h.2
  left {_ _ _ m a} h := by
    rcases a with ⟨sa, wa⟩
    cases sa with
    | bot => trivial
    | sort _ =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | _ => exact ⟨h.1, h.2.left⟩
    | nat =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | zero => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.1⟩
      | succ k =>
        obtain ⟨rA, pA, M', _, rM, _, dM, _, dMN, hrec⟩ := h
        exact ⟨rA, pA, M', M', rM, rM, dM, dM, dMN.left, IH.left hrec⟩
      | sort _ | nat | forallE _ _ | lam _ => exact h
    | forallE a₁ a₂ =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | lam mg =>
        cases quotOn with
        | false => exact h.left
        | true => exact h.elim (fun hl => Or.inl hl.left) (fun hq => Or.inr hq.left)
      | sort _ | nat | zero | succ _ | forallE _ _ => exact h
    | zero | succ _ | lam _ => exact h
  left_ty := GenLRS.TyDefEq.left
  symm {_ _ _ m a} h := by
    rcases a with ⟨sa, wa⟩
    cases sa with
    | bot => trivial
    | sort _ =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | _ => exact ⟨h.1, h.2.symm hclosed⟩
    | nat =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | zero => exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩
      | succ k =>
        obtain ⟨rA, pA, M', N', rM, rN, dM, dN, dMN, hrec⟩ := h
        exact ⟨rA, pA, N', M', rN, rM, dN, dM, dMN.symm, IH.symm hrec⟩
      | sort _ | nat | forallE _ _ | lam _ => exact h
    | forallE a₁ a₂ =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | lam mg =>
        cases quotOn with
        | false => exact h.symm
        | true => exact h.elim (fun hl => Or.inl hl.symm) (fun hq => Or.inr hq.symm)
      | sort _ | nat | zero | succ _ | forallE _ _ => exact h
    | zero | succ _ | lam _ => exact h
  symm_ty := GenLRS.TyDefEq.symm hclosed
  trans {_ _ _ _ m a} h1 h2 := by
    rcases a with ⟨sa, wa⟩
    cases sa with
    | bot => trivial
    | sort _ =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | _ => exact ⟨h1.1, h1.2.trans hclosed h2.2⟩
    | nat =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | zero => exact ⟨h1.1, h1.2.1, h1.2.2.1, h2.2.2.2.1, h1.2.2.2.2.1, h2.2.2.2.2.2⟩
      | succ k =>
        obtain ⟨rA, pA, M₁', M₂', r1, r2, d1, _, d12, hrec1⟩ := h1
        obtain ⟨_, _, M₂'', M₃', r2', r3, _, d3, d23, hrec2⟩ := h2
        have hEq := r2.determ QuotWHNF.succ_app r2' QuotWHNF.succ_app
        injection hEq with _ hM2eq; subst hM2eq
        exact ⟨rA, pA, M₁', M₃', r1, r3, d1, d3, d12.trans d23, IH.trans hrec1 hrec2⟩
      | sort _ | nat | forallE _ _ | lam _ => exact h1
    | forallE a₁ a₂ =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | lam mg =>
        cases quotOn with
        | false => exact h1.trans h2
        | true =>
          rcases h1 with h1l | h1q
          · rcases h2 with h2l | h2q
            · exact Or.inl (h1l.trans h2l)
            · exact (GenLRS.ValLam_not_ValQuotElem h1l h2q).elim
          · rcases h2 with h2l | h2q
            · exact (GenLRS.ValLam_not_ValQuotElem h2l h1q).elim
            · exact Or.inr (h1q.trans h2q)
      | sort _ | nat | zero | succ _ | forallE _ _ => exact h1
    | zero | succ _ | lam _ => exact h1
  trans_ty := GenLRS.TyDefEq.trans hclosed
  conv {_ _ _ _ m a} hTy h := by
    rcases a with ⟨sa, wa⟩
    cases sa with
    | bot => trivial
    | sort _ =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | _ =>
        obtain ⟨_, l₂, _, _, _, pB, _⟩ := hTy
        exact ⟨⟨l₂, pB⟩, h.2⟩
    | nat =>
      obtain ⟨_, rB, _, pB⟩ := hTy
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | zero => exact ⟨rB, pB, h.2.2⟩
      | succ k => exact ⟨rB, pB, h.2.2⟩
      | sort _ | nat | forallE _ _ | lam _ => exact h
    | forallE a₁ a₂ =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | lam mg =>
        cases quotOn with
        | false => exact h.conv hTy
        | true =>
          rcases hTy with hTypi | hTyq
          · rcases h with hl | hq
            · exact Or.inl (hl.conv hTypi)
            · obtain ⟨_, _, _, _, _, _, _, _, rA, _⟩ := hTypi
              obtain ⟨_, _, _, _, _, _, _, _, rA', _⟩ := hq
              exact (QuotWHRedS.not_forallE_and_quot rA rA').elim
          · rcases h with hl | hq
            · obtain ⟨_, _, _, _, rA, _⟩ := hl
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rA', _⟩ := hTyq
              exact (QuotWHRedS.not_forallE_and_quot rA rA').elim
            · exact Or.inr (hq.conv hclosed hTyq)
      | sort _ | nat | zero | succ _ | forallE _ _ => exact h
    | zero | succ _ | lam _ => exact h
  mono_r_2 {a a' M N A m} le hm ht h := by
    rcases a with ⟨sa, wa⟩
    rcases a' with ⟨sa', wa'⟩
    cases sa with
    | bot => trivial
    | sort _ =>
      cases sa' with
      | sort _ => exact h
      | _ => cases le
    | nat =>
      cases sa' with
      | nat => exact h
      | _ => cases le
    | forallE a₁ a₂ =>
      cases sa' with
      | forallE a₁' a₂' =>
        have hle : (⟨a₁, wa.1⟩ : WShape n) ≤ ⟨a₁', wa'.1⟩ ∧
            (⟨a₂, wa.2⟩ : WShapeFun n) ≤ ⟨a₂', wa'.2⟩ := by
          simpa [LE.le, Shape.le, ShapeFun.LE, Bool.and_eq_true] using le
        rcases m with ⟨sm, wm⟩
        cases sm with
        | bot => trivial
        | lam mg =>
          have hp : WShape.HasTypePi ⟨a₂, wa.2⟩ ⟨a₁, wa.1⟩ true :=
            Shape.HasType.forallE_sort_iff.1 hm.isType
          have hp' : WShape.HasTypePi ⟨a₂', wa'.2⟩ ⟨a₁', wa'.1⟩ true :=
            Shape.HasType.forallE_sort_iff.1 ht
          have hm' : WShape.HasTypeLam ⟨mg, wm.1⟩ ⟨a₁, wa.1⟩ ⟨a₂, wa.2⟩ :=
            Shape.HasType.lam_forallE_iff.1 hm
          cases quotOn with
          | false => exact h.mono_r_2 hle.1 hle.2 hp hp' hm'
          | true =>
            exact h.elim (fun hl => Or.inl (hl.mono_r_2 hle.1 hle.2 hp hp' hm'))
              (fun hq => Or.inr (hq.mono_r_2 hle.1 hle.2 hp hp' hm'))
        | sort _ | nat | zero | succ _ | forallE _ _ => exact h
      | _ => cases le
    | zero | succ _ | lam _ => cases hm.isType
  mono_r_2_ty {a a' A B} le ha ha' h := by
    rcases a with ⟨sa, wa⟩
    rcases a' with ⟨sa', wa'⟩
    cases sa with
    | bot => trivial
    | sort _ =>
      cases sa' with
      | sort _ => exact h
      | _ => cases le
    | nat =>
      cases sa' with
      | nat => exact h
      | _ => cases le
    | forallE a₁ a₂ =>
      cases sa' with
      | forallE a₁' a₂' =>
        have hle : (⟨a₁, wa.1⟩ : WShape n) ≤ ⟨a₁', wa'.1⟩ ∧
            (⟨a₂, wa.2⟩ : WShapeFun n) ≤ ⟨a₂', wa'.2⟩ := by
          simpa [LE.le, Shape.le, ShapeFun.LE, Bool.and_eq_true] using le
        have hp : WShape.HasTypePi ⟨a₂, wa.2⟩ ⟨a₁, wa.1⟩ true :=
          Shape.HasType.forallE_sort_iff.1 ha
        have hp' : WShape.HasTypePi ⟨a₂', wa'.2⟩ ⟨a₁', wa'.1⟩ true :=
          Shape.HasType.forallE_sort_iff.1 ha'
        cases quotOn with
        | false => exact h.mono_r_2 hle.1 hle.2 hp hp'
        | true =>
          exact h.elim (fun hpi => Or.inl (hpi.mono_r_2 hle.1 hle.2 hp hp'))
            (fun hq => Or.inr (hq.mono_r_2 hle.1 hle.2 hp hp'))
      | _ => cases le
    | zero | succ _ | lam _ => trivial
  mono_r_1 {a a' M N A m} le ha ha' hA h := by
    rcases a' with ⟨sa', wa'⟩
    cases sa' with
    | bot => trivial
    | sort _ =>
      rcases a with ⟨sa, wa⟩
      cases sa with
      | bot =>
        have hmb : m = WShape.bot := WShape.HasType.bot_r ha
        subst hmb; trivial
      | sort _ => exact h
      | _ => cases le
    | nat =>
      rcases a with ⟨sa, wa⟩
      cases sa with
      | bot =>
        have hmb : m = WShape.bot := WShape.HasType.bot_r ha
        subst hmb; trivial
      | nat => exact h
      | _ => cases le
    | forallE a₁' a₂' =>
      rcases a with ⟨sa, wa⟩
      cases sa with
      | bot =>
        have hmb : m = WShape.bot := WShape.HasType.bot_r ha
        subst hmb; trivial
      | forallE a₁ a₂ =>
        have hle : (⟨a₁, wa.1⟩ : WShape n) ≤ ⟨a₁', wa'.1⟩ ∧
            (⟨a₂, wa.2⟩ : WShapeFun n) ≤ ⟨a₂', wa'.2⟩ := by
          simpa [LE.le, Shape.le, ShapeFun.LE, Bool.and_eq_true] using le
        rcases m with ⟨sm, wm⟩
        cases sm with
        | bot => trivial
        | lam mg =>
          have hm_lam : WShape.HasTypeLam ⟨mg, wm.1⟩ ⟨a₁, wa.1⟩ ⟨a₂, wa.2⟩ :=
            Shape.HasType.lam_forallE_iff.1 ha
          have hm'_lam : WShape.HasTypeLam ⟨mg, wm.1⟩ ⟨a₁', wa'.1⟩ ⟨a₂', wa'.2⟩ :=
            Shape.HasType.lam_forallE_iff.1 ha'
          cases quotOn with
          | false => exact h.mono_r_1 hle.1 hle.2 hm_lam hm'_lam hA
          | true =>
            rcases hA with hApi | hAq
            · rcases h with hl | hq
              · exact Or.inl (hl.mono_r_1 hle.1 hle.2 hm_lam hm'_lam hApi)
              · obtain ⟨_, _, _, _, _, _, _, _, rA, _⟩ := hApi
                obtain ⟨_, _, _, _, _, _, _, _, rA', _⟩ := hq
                exact (QuotWHRedS.not_forallE_and_quot rA rA').elim
            · rcases h with hl | hq
              · obtain ⟨_, _, _, _, rA, _⟩ := hl
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rA', _⟩ := hAq
                exact (QuotWHRedS.not_forallE_and_quot rA rA').elim
              · exact Or.inr (hq.mono_r_1 hle.1 hle.2 hm_lam hm'_lam hAq)
        | sort _ | nat | zero | succ _ | forallE _ _ => exact h
      | _ => cases le
    | zero | succ _ | lam _ => cases ha'.isType
  mono_l {m m' M N A a} le hm hm' h := by
    rcases a with ⟨sa, wa⟩
    cases sa with
    | bot => trivial
    | sort _ =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | sort _ =>
        rcases m' with ⟨sm', wm'⟩
        cases sm' with
        | sort _ => exact h
        | _ => cases le
      | nat =>
        rcases m' with ⟨sm', wm'⟩
        cases sm' with
        | nat => exact h
        | _ => cases le
      | forallE b f =>
        rcases m' with ⟨sm', wm'⟩
        cases sm' with
        | forallE b' f' =>
          have hle : (⟨b, wm.1⟩ : WShape n) ≤ ⟨b', wm'.1⟩ ∧
              (⟨f, wm.2⟩ : WShapeFun n) ≤ ⟨f', wm'.2⟩ := by
            simpa [LE.le, Shape.le, ShapeFun.LE, Bool.and_eq_true] using le
          have hp : WShape.HasTypePi ⟨f, wm.2⟩ ⟨b, wm.1⟩ true :=
            Shape.HasType.forallE_sort_iff.1 hm.toType
          have hp' : WShape.HasTypePi ⟨f', wm'.2⟩ ⟨b', wm'.1⟩ true :=
            Shape.HasType.forallE_sort_iff.1 hm'.toType
          refine ⟨h.1, ?_⟩
          cases quotOn with
          | false => exact h.2.mono_r_2 hle.1 hle.2 hp hp'
          | true =>
            exact h.2.elim (fun hpi => Or.inl (hpi.mono_r_2 hle.1 hle.2 hp hp'))
              (fun hq => Or.inr (hq.mono_r_2 hle.1 hle.2 hp hp'))
        | _ => cases le
      | zero | succ _ | lam _ => cases hm
    | nat =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | zero =>
        rcases m' with ⟨sm', wm'⟩
        cases sm' with
        | zero => exact h
        | _ => cases le
      | succ k =>
        rcases m' with ⟨sm', wm'⟩
        cases sm' with
        | succ k' =>
          obtain ⟨rA, pA, M', N', rM, rN, dM, dN, dMN, hrec⟩ := h
          exact ⟨rA, pA, M', N', rM, rN, dM, dN, dMN, IH.mono_l le hm hm' hrec⟩
        | _ => cases le
      | sort _ | nat | forallE _ _ | lam _ => cases hm
    | forallE a₁ a₂ =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | lam g =>
        rcases m' with ⟨sm', wm'⟩
        cases sm' with
        | lam g' =>
          have hm_lam : WShape.HasTypeLam ⟨g, wm.1⟩ ⟨a₁, wa.1⟩ ⟨a₂, wa.2⟩ :=
            Shape.HasType.lam_forallE_iff.1 hm
          have hm'_lam : WShape.HasTypeLam ⟨g', wm'.1⟩ ⟨a₁, wa.1⟩ ⟨a₂, wa.2⟩ :=
            Shape.HasType.lam_forallE_iff.1 hm'
          cases quotOn with
          | false => exact h.mono_l le hm_lam hm'_lam
          | true =>
            exact h.elim (fun hl => Or.inl (hl.mono_l le hm_lam hm'_lam))
              (fun hq => Or.inr (hq.mono_l le hm_lam hm'_lam))
        | _ => cases le
      | sort _ | nat | zero | succ _ | forallE _ _ => cases hm
    | zero | succ _ | lam _ => cases hm.isType
  join_ty {A B m₁ m₂} hC hm₁ hm₂ h1 h2 := by
    rcases WShape.HasType.type_casesS hm₁ with rfl | ⟨r1, rfl⟩ | rfl | ⟨b₁, f₁, rfl, hp₁⟩
    · rwa [WShape.bot_join]
    · rcases WShape.HasType.type_casesS hm₂ with rfl | ⟨r2, rfl⟩ | rfl | ⟨b₂, f₂, rfl, hp₂⟩
      · rwa [WShape.join_bot]
      · have hr : r1 = r2 := WShape.sort_compat_sort.1 hC
        subst hr; rwa [WShape.sort_join_sort]
      · cases hC
      · cases hC
    · rcases WShape.HasType.type_casesS hm₂ with rfl | ⟨r2, rfl⟩ | rfl | ⟨b₂, f₂, rfl, hp₂⟩
      · rwa [WShape.join_bot]
      · cases hC
      · rwa [WShape.nat_join_nat]
      · cases hC
    · rcases WShape.HasType.type_casesS hm₂ with rfl | ⟨r2, rfl⟩ | rfl | ⟨b₂, f₂, rfl, hp₂⟩
      · rwa [WShape.join_bot]
      · cases hC
      · cases hC
      · rw [WShape.forallE_join_forallE hC]
        have hCb : b₁.Compat b₂ := (Eq.mp (Bool.and_eq_true _ _) hC).1
        have hCf : f₁.Compat f₂ := (Eq.mp (Bool.and_eq_true _ _) hC).2
        cases quotOn with
        | false => exact h1.join hCb hCf hp₁ hp₂ h2
        | true =>
          rcases h1 with h1pi | h1q
          · rcases h2 with h2pi | h2q
            · exact Or.inl (h1pi.join hCb hCf hp₁ hp₂ h2pi)
            · exact (GenLRS.ValTyPi2_not_ValTyQuot h1pi h2q).elim
          · rcases h2 with h2pi | h2q
            · exact (GenLRS.ValTyPi2_not_ValTyQuot h2pi h1q).elim
            · exact Or.inr (h1q.join hCb hCf hp₁ hp₂ h2q)
  whr {M M' N N' A m a} hM dM hN dN := by
    rcases a with ⟨sa, wa⟩
    cases sa with
    | bot => exact Iff.rfl
    | sort _ =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => exact Iff.rfl
      | _ =>
        constructor <;> rintro ⟨⟨l, pA⟩, hty⟩
        · exact ⟨⟨l, pA⟩, (GenLRS.TyDefEq.whr hM (TypePath.one (pA.cast dM))
            hN (TypePath.one (pA.cast dN))).1 hty⟩
        · exact ⟨⟨l, pA⟩, (GenLRS.TyDefEq.whr hM (TypePath.one (pA.cast dM))
            hN (TypePath.one (pA.cast dN))).2 hty⟩
    | nat =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => exact Iff.rfl
      | zero =>
        constructor <;> rintro ⟨rA, pA, rM, rN, dM0, dN0⟩
        · exact ⟨rA, pA, QuotWHRedS.determ_l hM rM QuotWHNF.const, QuotWHRedS.determ_l hN rN QuotWHNF.const,
            (pA.cast dM).symm.trans dM0, (pA.cast dN).symm.trans dN0⟩
        · exact ⟨rA, pA, hM.trans rM, hN.trans rN,
            (pA.cast dM).trans dM0, (pA.cast dN).trans dN0⟩
      | succ k =>
        constructor <;> rintro ⟨rA, pA, M₁, N₁, rM, rN, dM1, dN1, dMN, hrec⟩
        · exact ⟨rA, pA, M₁, N₁,
            QuotWHRedS.determ_l hM rM QuotWHNF.succ_app, QuotWHRedS.determ_l hN rN QuotWHNF.succ_app,
            (pA.cast dM).symm.trans dM1, (pA.cast dN).symm.trans dN1, dMN, hrec⟩
        · exact ⟨rA, pA, M₁, N₁,
            hM.trans rM, hN.trans rN,
            (pA.cast dM).trans dM1, (pA.cast dN).trans dN1, dMN, hrec⟩
      | sort _ | nat | forallE _ _ | lam _ => exact Iff.rfl
    | forallE a₁ a₂ =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | lam mg =>
        cases quotOn with
        | false => exact GenLRS.ValLam.whr hM dM hN dN
        | true => exact or_congr (GenLRS.ValLam.whr hM dM hN dN) (GenLRS.ValQuotElem.whr hM dM hN dN)
      | _ => exact Iff.rfl
    | zero | succ _ | lam _ => exact Iff.rfl
  whr_ty := GenLRS.TyDefEq.whr

def GenLR (t : Theory) (quotOn : Bool) (hclosed : EnvClosed t.visible t.equations)
    (U : Nat) (Γ₀ : List LocalDecl) : ∀ {n}, GenLogRel t quotOn U Γ₀ n
  | 0 => GenLR0 t quotOn U Γ₀
  | _ + 1 => GenLRS hclosed (GenLR t quotOn hclosed U Γ₀)

@[simp] theorem GenLR_zero (hclosed : EnvClosed t.visible t.equations) {U : Nat} {Γ₀ : List LocalDecl} :
    GenLR (t := t) (quotOn := quotOn) hclosed (n := 0) U Γ₀ = GenLR0 t quotOn U Γ₀ := rfl

@[simp] theorem GenLR_succ (hclosed : EnvClosed t.visible t.equations) {U n : Nat} {Γ₀ : List LocalDecl} :
    GenLR (t := t) (quotOn := quotOn) hclosed (n := n + 1) U Γ₀ =
      GenLRS hclosed (GenLR (t := t) (quotOn := quotOn) hclosed (n := n) U Γ₀) := rfl

/-! ### Rank-lifting equivalences for `GenLR` -/

private theorem GenLRS.PiDefEq.lift_aux (hclosed : EnvClosed t.visible t.equations)
    {U n n' : Nat} {Γ₀ : List LocalDecl}
    {B F₁ F₂ : Expr} {b : WShape n} {f : WShapeFun n}
    (le : n ≤ n') (htpi : WShape.HasTypePi f b true)
    (IH1 : ∀ {M N : Expr} {m : WShape n}, m.HasType WShape.type →
      ((GenLR t quotOn hclosed U Γ₀).TyDefEq M N (m.lift n' le) ↔
        (GenLR t quotOn hclosed U Γ₀).TyDefEq M N m))
    (IH2 : ∀ {M N A : Expr} {m a : WShape n}, m.HasType a →
      ((GenLR t quotOn hclosed U Γ₀).DefEq M N A (m.lift n' le) (a.lift n' le) ↔
        (GenLR t quotOn hclosed U Γ₀).DefEq M N A m a)) :
    GenLRS.PiDefEq (GenLR t quotOn hclosed U Γ₀) B F₁ F₂ (b.lift n' le) (f.lift n' le) ↔
    GenLRS.PiDefEq (GenLR t quotOn hclosed U Γ₀) B F₁ F₂ b f := by
  constructor <;> intro hEdge
  · refine ⟨fun {a b' p} hp ha v => ?_, fun {a p} hp ha v => ?_⟩
    all_goals
      have hp' := (WShape.HasType.lift_iff le).2 hp
      have v' := (IH2 hp).2 v
    · obtain ⟨r1, r2⟩ := hEdge.1 hp' ha v'
      rw [← WShapeFun.lift_app] at r1 r2
      exact ⟨(IH1 (WShape.HasTypePi.app htpi p).toType).1 r1, (IH1 (WShape.HasTypePi.app htpi p).toType).1 r2⟩
    · have r := hEdge.2 hp' ha v'
      rw [← WShapeFun.lift_app] at r
      exact (IH1 (WShape.HasTypePi.app htpi p).toType).1 r
  · refine ⟨fun {a b' p} hp ha v => ?_, fun {a p} hp ha v => ?_⟩
    all_goals
      obtain ⟨xL, yL, hmL, hxL, heqL, _⟩ := (f.lift n' le).2.app_spec p.2
      obtain ⟨⟨q0, y0⟩, hm0, hpair⟩ := List.mem_map.1 hmL
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      obtain ⟨qx, qy, hm0', qxle, qyle, hq⟩ := htpi.1 q0 y0 hm0
      let qxw : WShape n := ⟨qx, (f.2.2 (qx, qy) hm0').1⟩
      let y0w : WShape n := ⟨y0, (f.2.2 (q0, y0) hm0).2⟩
      have hqw : qxw.HasType b := hq
      have hqx_le_p : qxw.lift n' le ≤ p := Shape.le_trans ((Shape.lift_le_lift le).2 qxle) hxL
      have hq' : (qxw.lift n' le).HasType (b.lift n' le) := (WShape.HasType.lift_iff le).2 hqw
      have v' := (IH2 hqw).1 ((GenLR t quotOn hclosed U Γ₀).mono_l hqx_le_p hq' hp v)
      have ht_q : (f.app qxw).HasType WShape.type := (WShape.HasTypePi.app htpi qxw).toType
      have ht_y0 : y0w.HasType WShape.type := (htpi.2 q0 y0 hm0).toType
      have hy0_le : y0w ≤ f.app qxw := Shape.le_trans qyle (f.2.app_of_mem hm0')
      have ht_q_l : ((f.app qxw).lift n' le).HasType WShape.type := by
        simpa [WShape.type] using (WShape.HasType.lift_iff le).2 ht_q
      have ht_y0_l : (y0w.lift n' le).HasType WShape.type := by
        simpa [WShape.type] using (WShape.HasType.lift_iff le).2 ht_y0
      have heq_app : (f.lift n' le).app p = y0w.lift n' le := Subtype.ext heqL
      rw [heq_app]
    · obtain ⟨r1, r2⟩ := hEdge.1 hqw ha v'
      exact ⟨(GenLR t quotOn hclosed U Γ₀).mono_r_2_ty ((WShape.lift_le_lift le).2 hy0_le) ht_y0_l ht_q_l ((IH1 ht_q).2 r1),
             (GenLR t quotOn hclosed U Γ₀).mono_r_2_ty ((WShape.lift_le_lift le).2 hy0_le) ht_y0_l ht_q_l ((IH1 ht_q).2 r2)⟩
    · exact (GenLR t quotOn hclosed U Γ₀).mono_r_2_ty ((WShape.lift_le_lift le).2 hy0_le) ht_y0_l ht_q_l
        ((IH1 ht_q).2 (hEdge.2 hqw ha v'))

private theorem GenLRS.LamDefEq.lift_aux (hclosed : EnvClosed t.visible t.equations)
    {U n n' : Nat} {Γ₀ : List LocalDecl}
    {M N A₁ A₂ : Expr} {g a₂ : WShapeFun n} {a₁ : WShape n}
    (le : n ≤ n') (htm : WShape.HasTypeLam g a₁ a₂)
    (IH : ∀ {M N A : Expr} {m a : WShape n}, m.HasType a →
      ((GenLR t quotOn hclosed U Γ₀).DefEq M N A (m.lift n' le) (a.lift n' le) ↔
        (GenLR t quotOn hclosed U Γ₀).DefEq M N A m a))
    (hEdge : GenLRS.PiDefEq (GenLR t quotOn hclosed U Γ₀) A₁ A₂ A₂ a₁ a₂) :
    GenLRS.LamDefEq (GenLR t quotOn hclosed U Γ₀) M N A₁ A₂ (g.lift n' le) (a₁.lift n' le) (a₂.lift n' le) ↔
    GenLRS.LamDefEq (GenLR t quotOn hclosed U Γ₀) M N A₁ A₂ g a₁ a₂ := by
  constructor <;> intro hP
  · refine ⟨fun {a b p} hp ha v => ?_, fun {a p} hp ha v => ?_⟩
    all_goals
      have hp' := (WShape.HasType.lift_iff le).2 hp
      have v' := (IH hp).2 v
    · obtain ⟨r1, r2⟩ := hP.1 hp' ha v'
      rw [← WShapeFun.lift_app, ← WShapeFun.lift_app] at r1 r2
      exact ⟨(IH (WShape.HasTypeLam.app htm p)).1 r1, (IH (WShape.HasTypeLam.app htm p)).1 r2⟩
    · have r := hP.2 hp' ha v'
      rw [← WShapeFun.lift_app, ← WShapeFun.lift_app] at r
      exact (IH (WShape.HasTypeLam.app htm p)).1 r
  · refine ⟨fun {a' b' p} hp ha v => ?_, fun {a' p} hp ha v => ?_⟩
    all_goals
      obtain ⟨xgL, ygL, hmgL, hxgL, heqgL, _⟩ := (g.lift n' le).2.app_spec p.2
      obtain ⟨xaL, yaL, hmaL, hxaL, heqaL, _⟩ := (a₂.lift n' le).2.app_spec p.2
      obtain ⟨⟨qg, yg⟩, hmg0, hpg⟩ := List.mem_map.1 hmgL
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpg
      obtain ⟨⟨qa, ya⟩, hma0, hpa⟩ := List.mem_map.1 hmaL
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpa
      let qgw : WShape n := ⟨qg, (g.2.2 (qg, yg) hmg0).1⟩
      let ygw : WShape n := ⟨yg, (g.2.2 (qg, yg) hmg0).2⟩
      let qaw : WShape n := ⟨qa, (a₂.2.2 (qa, ya) hma0).1⟩
      let yaw : WShape n := ⟨ya, (a₂.2.2 (qa, ya) hma0).2⟩
      obtain ⟨qg', hqg'_le, hqg, hqg'_app⟩ := WShape.HasDom.elim htm.2.1 qgw
      obtain ⟨qa', hqa'_le, hqa, hqa'_app⟩ := WShape.HasDom.elim htm.1.1 qaw
      have heq_g : (g.lift n' le).app p = ygw.lift n' le := Subtype.ext heqgL
      have heq_a : (a₂.lift n' le).app p = yaw.lift n' le := Subtype.ext heqaL
      rw [heq_g, heq_a]
      have v_lo := (IH hqg).1 ((GenLR t quotOn hclosed U Γ₀).mono_l
        (Shape.le_trans ((Shape.lift_le_lift le).2 hqg'_le) hxgL)
        ((WShape.HasType.lift_iff le).2 hqg) hp v)
      have v_lo_qa := (IH hqa).1 ((GenLR t quotOn hclosed U Γ₀).mono_l
        (Shape.le_trans ((Shape.lift_le_lift le).2 hqa'_le) hxaL)
        ((WShape.HasType.lift_iff le).2 hqa) hp v)
      have ht_lo : (g.app qg').HasType (a₂.app qg') := WShape.HasTypeLam.app htm qg'
      have vt_qa := hEdge.2 hqa ha.left ((GenLR t quotOn hclosed U Γ₀).left v_lo_qa)
      have vt_qa' := (GenLR t quotOn hclosed U Γ₀).mono_r_2_ty hqa'_app (WShape.HasTypePi.app htm.1 qaw).toType
        (WShape.HasTypePi.app htm.1 qa').toType vt_qa
      have hya_le : yaw ≤ a₂.app qaw := a₂.2.app_of_mem hma0
      have hle_ya : a₂.app qaw ≤ yaw := a₂.2.app_le_of_mem hma0
      have ya_sort : yaw.HasType WShape.type :=
        Shape.HasType.mono_equiv (a₂.app qaw).2 yaw.2 WShape.type.2 hle_ya hya_le
          (WShape.HasTypePi.app htm.1 qaw).toType
      have hyg_le : ygw ≤ g.app qg' := Shape.le_trans (g.2.app_of_mem hmg0) hqg'_app
      have hle_yg : g.app qg' ≤ ygw :=
        Shape.le_trans (WShapeFun.app_mono_r g hqg'_le) (g.2.app_le_of_mem hmg0)
      have ht_yg_qg' : ygw.HasType (a₂.app qg') :=
        Shape.HasType.mono_equiv (g.app qg').2 ygw.2 (a₂.app qg').2 hle_yg hyg_le ht_lo
      have le_a2_ya : a₂.app qg' ≤ yaw := by
        refine (WShape.lift_le_lift le).1 ?_
        rw [WShapeFun.lift_app, ← heq_a]
        exact WShapeFun.app_mono_r (a₂.lift n' le)
          (Shape.le_trans ((Shape.lift_le_lift le).2 hqg'_le) hxgL)
      have ht_yg : ygw.HasType yaw := WShape.HasType.mono_r le_a2_ya ya_sort ht_yg_qg'
      have vt_ya := (GenLR t quotOn hclosed U Γ₀).mono_r_2_ty hya_le ya_sort (WShape.HasTypePi.app htm.1 qaw).toType vt_qa'
      have go {X Y : Expr} (r : (GenLR t quotOn hclosed U Γ₀).DefEq X Y (A₂.inst a') (g.app qg') (a₂.app qg')) :
          (GenLR t quotOn hclosed U Γ₀).DefEq X Y (A₂.inst a') (ygw.lift n' le) (yaw.lift n' le) :=
        (IH ht_yg).2 <|
          (GenLR t quotOn hclosed U Γ₀).mono_r_1 le_a2_ya ht_yg_qg' ht_yg vt_ya <|
          (GenLR t quotOn hclosed U Γ₀).mono_l hyg_le ht_yg_qg' ht_lo r
    · obtain ⟨r1, r2⟩ := hP.1 hqg ha v_lo
      exact ⟨go r1, go r2⟩
    · exact go (hP.2 hqg ha v_lo)

private theorem GenLRS.ValTyQuot.lift_aux (hclosed : EnvClosed t.visible t.equations)
    {U n n' : Nat} {Γ₀ : List LocalDecl} {M N : Expr} {b : WShape n} {f : WShapeFun n}
    (le : n ≤ n') (htpi : WShape.HasTypePi f b true)
    (IH1 : ∀ {M N : Expr} {m : WShape n}, m.HasType WShape.type →
      ((GenLR t quotOn hclosed U Γ₀).TyDefEq M N (m.lift n' le) ↔
        (GenLR t quotOn hclosed U Γ₀).TyDefEq M N m)) :
    GenLRS.ValTyQuot (GenLR t quotOn hclosed U Γ₀) M N (b.lift n' le) (f.lift n' le) ↔
    GenLRS.ValTyQuot (GenLR t quotOn hclosed U Γ₀) M N b f := by
  have hb_iff : b.lift n' le ≤ WShape.nat ↔ b ≤ WShape.nat := by
    simpa [WShape.lift_nat] using (WShape.lift_le_lift (x := b) (y := WShape.nat) le)
  have hf_iff : (f.lift n' le).app WShape.bot = WShape.bot ↔ f.app WShape.bot = WShape.bot := by
    rw [WShapeFun.lift_app_bot, WShape.lift_eq_bot_iff]
  constructor <;> rintro ⟨hq, hb, hf, u₁, u₂, α₁, α₂, r₁, r₂, hu₁, hu₂, r1, r2, p1, p2, pQ, hu, hα, hα2, hr, hTy⟩
  · have hfb : f.app WShape.bot = WShape.bot := hf_iff.1 hf
    rw [quotField_lift_of_app_bot f le hfb] at hTy
    exact ⟨hq, hb_iff.1 hb, hfb, u₁, u₂, α₁, α₂, r₁, r₂, hu₁, hu₂, r1, r2, p1, p2, pQ, hu, hα, hα2, hr,
      (IH1 (quotField_hasType_pi htpi).toType).1 hTy⟩
  · refine ⟨hq, hb_iff.2 hb, hf_iff.2 hf, u₁, u₂, α₁, α₂, r₁, r₂, hu₁, hu₂, r1, r2, p1, p2, pQ, hu, hα, hα2, hr, ?_⟩
    rw [quotField_lift_of_app_bot f le hf]
    exact (IH1 (quotField_hasType_pi htpi).toType).2 hTy

private theorem GenLRS.ValQuotElem.lift_aux (hclosed : EnvClosed t.visible t.equations)
    {U n n' : Nat} {Γ₀ : List LocalDecl} {M N A : Expr} {g a₂ : WShapeFun n} {a₁ : WShape n}
    (le : n ≤ n') (htpi : WShape.HasTypePi a₂ a₁ true) (htm : WShape.HasTypeLam g a₁ a₂)
    (IH1 : ∀ {M N : Expr} {m : WShape n}, m.HasType WShape.type →
      ((GenLR t quotOn hclosed U Γ₀).TyDefEq M N (m.lift n' le) ↔
        (GenLR t quotOn hclosed U Γ₀).TyDefEq M N m))
    (IH2 : ∀ {M N A : Expr} {m a : WShape n}, m.HasType a →
      ((GenLR t quotOn hclosed U Γ₀).DefEq M N A (m.lift n' le) (a.lift n' le) ↔
        (GenLR t quotOn hclosed U Γ₀).DefEq M N A m a)) :
    GenLRS.ValQuotElem (GenLR t quotOn hclosed U Γ₀) M N A (g.lift n' le) (a₁.lift n' le) (a₂.lift n' le) ↔
    GenLRS.ValQuotElem (GenLR t quotOn hclosed U Γ₀) M N A g a₁ a₂ := by
  have ha1_iff : a₁.lift n' le ≤ WShape.nat ↔ a₁ ≤ WShape.nat := by
    simpa [WShape.lift_nat] using (WShape.lift_le_lift (x := a₁) (y := WShape.nat) le)
  have ha2_iff : (a₂.lift n' le).app WShape.bot = WShape.bot ↔ a₂.app WShape.bot = WShape.bot := by
    rw [WShapeFun.lift_app_bot, WShape.lift_eq_bot_iff]
  have hg_iff : (g.lift n' le).app WShape.bot = WShape.bot ↔ g.app WShape.bot = WShape.bot := by
    rw [WShapeFun.lift_app_bot, WShape.lift_eq_bot_iff]
  constructor <;>
    rintro ⟨hq, ha1, ha2b, hgb, u, α, r, hu, rA, pA, hα, hr, hTyα,
      u₁, u₂, α₁, α₂, r₁, r₂, x₁, x₂, hu₁, hu₂, rM, rN, dM, dN, hu1, hu2, hα1, hα2, hr1, hr2, dx, hx⟩
  · have ha2b' := ha2_iff.1 ha2b
    have hgb' := hg_iff.1 hgb
    rw [quotField_lift_of_app_bot a₂ le ha2b'] at hTyα hx
    rw [quotField_lift_of_app_bot g le hgb'] at hx
    exact ⟨hq, ha1_iff.1 ha1, ha2b', hgb', u, α, r, hu, rA, pA, hα, hr,
      (IH1 (quotField_hasType_pi htpi).toType).1 hTyα,
      u₁, u₂, α₁, α₂, r₁, r₂, x₁, x₂, hu₁, hu₂, rM, rN, dM, dN, hu1, hu2, hα1, hα2, hr1, hr2, dx,
      (IH2 (quotField_hasType_lam htm)).1 hx⟩
  · refine ⟨hq, ha1_iff.2 ha1, ha2_iff.2 ha2b, hg_iff.2 hgb, u, α, r, hu, rA, pA, hα, hr, ?_,
      u₁, u₂, α₁, α₂, r₁, r₂, x₁, x₂, hu₁, hu₂, rM, rN, dM, dN, hu1, hu2, hα1, hα2, hr1, hr2, dx, ?_⟩
    · rw [quotField_lift_of_app_bot a₂ le ha2b]
      exact (IH1 (quotField_hasType_pi htpi).toType).2 hTyα
    · rw [quotField_lift_of_app_bot a₂ le ha2b, quotField_lift_of_app_bot g le hgb]
      exact (IH2 (quotField_hasType_lam htm)).2 hx

private theorem GenLR.lift_succ_aux (hclosed : EnvClosed t.visible t.equations)
    {U : Nat} {Γ₀ : List LocalDecl} :
    ∀ {n : Nat},
      (∀ {M N : Expr} {m : WShape n}, m.HasType WShape.type →
        (GenLRS.TyDefEq (GenLR t quotOn hclosed U Γ₀) M N (m.lift (n + 1) (Nat.le_succ n)) ↔
          (GenLR t quotOn hclosed U Γ₀).TyDefEq M N m)) ∧
      (∀ {M N A : Expr} {m a : WShape n}, m.HasType a →
        (GenLRS.DefEq (GenLR t quotOn hclosed U Γ₀) M N A (m.lift (n + 1) (Nat.le_succ n)) (a.lift (n + 1) (Nat.le_succ n)) ↔
          (GenLR t quotOn hclosed U Γ₀).DefEq M N A m a))
  | 0 => by
    refine ⟨fun {M N m} _ => ?_, fun {M N A m a} hma => ?_⟩
    · rcases m with ⟨sm, _⟩
      cases sm <;> exact Iff.rfl
    · rcases a with ⟨sa, _⟩
      cases sa with
      | bot => exact Iff.rfl
      | sort _ =>
        rcases m with ⟨sm, _⟩
        cases sm <;> exact Iff.rfl
      | nat =>
        have hmb : m = WShape.bot := WShape.HasType.nat_cases_zero hma
        subst hmb; exact Iff.rfl
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := GenLR.lift_succ_aux hclosed (U := U) (Γ₀ := Γ₀) (n := k)
    have hty_pi : ∀ {M N : Expr} {b : WShape k} {f : WShapeFun k},
        WShape.HasTypePi f b true →
        (GenLRS.ValTyPi2 (GenLR t quotOn hclosed U Γ₀) M N (b.lift (k + 1) (Nat.le_succ k)) (f.lift (k + 1) (Nat.le_succ k)) ↔
          GenLRS.ValTyPi2 (GenLR t quotOn hclosed U Γ₀) M N b f) := by
      intro M N b f htpi
      constructor <;>
        intro ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂, rM, rN, pM, pN, pB, pF,
          hB₁, hF₁, hB₂, hF₂, hValB, hE⟩ <;>
        refine ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂, rM, rN, pM, pN, pB, pF,
          hB₁, hF₁, hB₂, hF₂, ?_, ?_⟩
      · exact (ih1 (WShape.HasTypePi.isType_dom htpi)).1 hValB
      · exact (GenLRS.PiDefEq.lift_aux hclosed (Nat.le_succ k) htpi ih1 ih2).1 hE
      · exact (ih1 (WShape.HasTypePi.isType_dom htpi)).2 hValB
      · exact (GenLRS.PiDefEq.lift_aux hclosed (Nat.le_succ k) htpi ih1 ih2).2 hE
    have hty : ∀ {M N : Expr} {m : WShape (k + 1)}, m.HasType WShape.type →
        (GenLRS.TyDefEq (GenLR t quotOn hclosed U Γ₀) M N (m.lift (k + 2) (Nat.le_succ (k + 1))) ↔
          (GenLR t quotOn hclosed U Γ₀).TyDefEq M N m) := by
      intro M N m hmt
      rcases WShape.HasType.type_casesS hmt with rfl | ⟨_, rfl⟩ | rfl | ⟨b, f, rfl, htpi⟩
      · exact Iff.rfl
      · exact Iff.rfl
      · exact Iff.rfl
      · rw [WShape.lift_forallE (Nat.le_succ k)]
        cases quotOn with
        | false => exact hty_pi htpi
        | true =>
          exact or_congr (hty_pi htpi)
            (GenLRS.ValTyQuot.lift_aux hclosed (Nat.le_succ k) htpi ih1)
    refine ⟨hty, fun {M N A m a} hma => ?_⟩
    rcases WShape.HasType.type_casesS hma.isType with rfl | ⟨r, rfl⟩ | rfl | ⟨a₁, a₂, rfl, htpi_a⟩
    · exact Iff.rfl
    · rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => exact Iff.rfl
      | sort _ => exact and_congr_right fun _ => hty hma.toType
      | nat => exact and_congr_right fun _ => hty hma.toType
      | forallE _ _ => exact and_congr_right fun _ => hty hma.toType
      | zero | succ _ | lam _ => cases hma
    · rcases WShape.HasType.nat_cases hma with rfl | rfl | ⟨x, rfl, hx⟩
      · exact Iff.rfl
      · exact Iff.rfl
      · rw [WShape.lift_succ (Nat.le_succ k), WShape.lift_nat]
        constructor <;>
          rintro ⟨rA, pA, M', N', rM, rN, dM, dN, dMN, hrec⟩ <;>
          refine ⟨rA, pA, M', N', rM, rN, dM, dN, dMN, ?_⟩
        · have hrec' : GenLRS.DefEq (GenLR t quotOn hclosed U Γ₀) M' N' (.const natName [])
              (x.lift (k + 1) (Nat.le_succ k)) (WShape.nat.lift (k + 1) (Nat.le_succ k)) := by
            rw [WShape.lift_nat]; exact hrec
          exact (ih2 hx).1 hrec'
        · have hrec' : GenLRS.DefEq (GenLR t quotOn hclosed U Γ₀) M' N' (.const natName [])
              (x.lift (k + 1) (Nat.le_succ k)) (WShape.nat.lift (k + 1) (Nat.le_succ k)) := (ih2 hx).2 hrec
          rw [WShape.lift_nat] at hrec'
          exact hrec'
    · rcases WShape.HasType.forallE_inv hma with rfl | ⟨g, hnz, rfl, htm⟩
      · rw [WShape.lift_bot, WShape.lift_forallE (Nat.le_succ k)]; exact Iff.rfl
      · rw [WShape.lift_forallE (Nat.le_succ k)]
        have hnz' : ShapeFun.NonZero (g.lift (k + 1) (Nat.le_succ k)).1 :=
          (WShapeFun.nonZero_lift_iff (Nat.le_succ k)).2 hnz
        have hlam_eq : (WShape.lam g hnz).lift (k + 2) (Nat.le_succ (k + 1)) =
            WShape.lam (g.lift (k + 1) (Nat.le_succ k)) hnz' := rfl
        rw [hlam_eq]
        have hlam_iff :
            GenLRS.ValLam (GenLR t quotOn hclosed U Γ₀) M N A
              (g.lift (k + 1) (Nat.le_succ k)) (a₁.lift (k + 1) (Nat.le_succ k)) (a₂.lift (k + 1) (Nat.le_succ k)) ↔
            GenLRS.ValLam (GenLR t quotOn hclosed U Γ₀) M N A g a₁ a₂ := by
          constructor <;>
            intro ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hEdge, hP⟩
          · have hEdge' := (GenLRS.PiDefEq.lift_aux hclosed (Nat.le_succ k) htm.1 ih1 ih2).1 hEdge
            exact ⟨A₁, A₂, u, v, rA, pA, hA₁, (ih1 (WShape.HasTypePi.isType_dom htpi_a)).1 hValA, hA₂, hEdge',
              (GenLRS.LamDefEq.lift_aux hclosed (Nat.le_succ k) htm ih2 hEdge').1 hP⟩
          · have hEdge' := (GenLRS.PiDefEq.lift_aux hclosed (Nat.le_succ k) htm.1 ih1 ih2).2 hEdge
            exact ⟨A₁, A₂, u, v, rA, pA, hA₁, (ih1 (WShape.HasTypePi.isType_dom htpi_a)).2 hValA, hA₂, hEdge',
              (GenLRS.LamDefEq.lift_aux hclosed (Nat.le_succ k) htm ih2 hEdge).2 hP⟩
        cases quotOn with
        | false => exact hlam_iff
        | true =>
          exact or_congr hlam_iff
            (GenLRS.ValQuotElem.lift_aux hclosed (Nat.le_succ k) htpi_a htm ih1 ih2)

theorem GenLR.DefEq.lift (hclosed : EnvClosed t.visible t.equations)
    {U n n' : Nat} {Γ₀ : List LocalDecl} {M N A : Expr}
    {m a : WShape n} (le : n ≤ n') (hma : m.HasType a) :
    (GenLR t quotOn hclosed U Γ₀).DefEq M N A (m.lift n' le) (a.lift n' le) ↔
      (GenLR t quotOn hclosed U Γ₀).DefEq M N A m a := by
  induction le with
  | refl => rw [WShape.lift_self, WShape.lift_self]
  | @step k hle ih =>
    rw [← WShape.lift_lift hle (Nat.le_succ k), ← WShape.lift_lift hle (Nat.le_succ k)]
    exact ((GenLR.lift_succ_aux hclosed).2 ((WShape.HasType.lift_iff hle).2 hma)).trans ih

theorem GenLR.TyDefEq.lift (hclosed : EnvClosed t.visible t.equations)
    {U n n' : Nat} {Γ₀ : List LocalDecl} {M N : Expr}
    {m : WShape n} (le : n ≤ n') (hmt : m.HasType WShape.type) :
    (GenLR t quotOn hclosed U Γ₀).TyDefEq M N (m.lift n' le) ↔
      (GenLR t quotOn hclosed U Γ₀).TyDefEq M N m := by
  induction le with
  | refl => rw [WShape.lift_self]
  | @step k hle ih =>
    rw [← WShape.lift_lift hle (Nat.le_succ k)]
    have hmt' : (m.lift k hle).HasType WShape.type := by
      simpa [WShape.type] using (WShape.HasType.lift_iff hle).2 hmt
    exact ((GenLR.lift_succ_aux hclosed).1 hmt').trans ih

end

section
variable {Const : TShape → Name → List VLevel → Prop} {quotOn : Bool} {t : Theory}
variable [hMod : ShapeModel Const quotOn t]

theorem GenLR.toValTy_le {t : Theory} {quotOn : Bool} (hclosed : EnvClosed t.visible t.equations)
    {U n n' : Nat} {Γ₀ : List LocalDecl} {M N : Expr} {u : VLevel}
    {m a : WShape n'} {b : WShape n} (le_n : n ≤ n') (le_a : b.T ≤ m.T)
    (ht : b.HasType WShape.type) (hle_a : a ≤ WShape.sort (vlevelNonZero u)) (hmem : m.HasType a)
    (H : (GenLR t quotOn hclosed U Γ₀).DefEq M N (.sort u) m a) :
    (GenLR t quotOn hclosed U Γ₀).TyDefEq M N b := by
  have hmem_s : m.HasType (WShape.sort (vlevelNonZero u)) :=
    WShape.HasType.mono_r hle_a WShape.HasType.sort_type hmem
  have hty_s : (GenLR t quotOn hclosed (n := n') U Γ₀).TyDefEq (.sort u) (.sort u)
      (WShape.sort (vlevelNonZero u)) :=
    (GenLR t quotOn hclosed (n := n') U Γ₀).sort_iff_ty.2 ⟨u, u, .rfl, .rfl, .same, .same, rfl⟩
  have hDefS : (GenLR t quotOn hclosed U Γ₀).DefEq M N (.sort u) m (WShape.sort (vlevelNonZero u)) :=
    (GenLR t quotOn hclosed U Γ₀).mono_r_1 hle_a hmem hmem_s hty_s H
  have hTy_m : (GenLR t quotOn hclosed U Γ₀).TyDefEq M N m :=
    (GenLR t quotOn hclosed U Γ₀).toType hDefS
  have hle_bm : b.lift n' le_n ≤ m := by
    have h := (TShape.LE.def le_n (Nat.le_refl n')).1 le_a
    dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h
  have hbt' : (b.lift n' le_n).HasType WShape.type := by
    simpa [WShape.type] using (WShape.HasType.lift_iff le_n).2 ht
  exact (GenLR.TyDefEq.lift hclosed le_n ht).1
    ((GenLR t quotOn hclosed U Γ₀).mono_r_2_ty hle_bm hbt' hmem_s.toType hTy_m)

theorem GenLR.toValTy {U n n' : Nat} {Γ₀ : List LocalDecl} {M N : Expr} {u : VLevel} {ρ : Valuation}
    {m a : WShape n'} {b : WShape n} (le_n : n ≤ n') (le_a : b.T ≤ m.T)
    (ht : b.HasType WShape.type) (hSort : LE_InterpWith Const ρ a.T (.sort u)) (hmem : m.HasType a)
    (H : (GenLR t quotOn hMod.closed U Γ₀).DefEq M N (.sort u) m a) :
    (GenLR t quotOn hMod.closed U Γ₀).TyDefEq M N b := by
  have hle_a : a ≤ WShape.sort (vlevelNonZero u) := by
    have h := (TShape.LE.def (Nat.le_refl n') (Nat.zero_le n')).1 (LE_InterpWith.sort_le hSort)
    dsimp only [WShape.T, TShape.sort] at h
    rwa [WShape.lift_self, WShape.lift_sort] at h
  exact GenLR.toValTy_le hMod.closed le_n le_a ht hle_a hmem H

/-! ## 3. Well-formed substitutions `GenLR.SubstWF`, `GenLR.Adequate`, and `GenLR.DerAdequate` -/

/-- Single-variable logical-relation witness for a `.cdecl` binder. -/
def GenLR.Subst1 (Const : TShape → Name → List VLevel → Prop) (quotOn : Bool)
    (t : Theory) [hMod : ShapeModel Const quotOn t]
    (U : Nat) (Γ₀ : List LocalDecl) (x x' A₀ A A' : Expr) (ρ : Valuation) : Prop :=
  Der t U Γ₀ x x' A ∧
  ∀ {n : Nat} (a : WShape n), LE_InterpWith Const ρ a.T A₀ →
    (a.HasType WShape.type → Path t U Γ₀ A A' ∧ (GenLR t quotOn hMod.closed U Γ₀).TyDefEq A A' a) ∧
    ∀ {m : WShape n}, LE_InterpWith Const ρ m.T (.bvar 0) → m.HasType a →
      (GenLR t quotOn hMod.closed U Γ₀).DefEq x x' A m a

/-- Well-formed convertible simultaneous substitutions `Γ₀ ⊢ σ ≡ σ' : Γ` respecting `ρ`. -/
inductive GenLR.SubstWF (Const : TShape → Name → List VLevel → Prop) (quotOn : Bool)
    (t : Theory) [hMod : ShapeModel Const quotOn t] (U : Nat) (Γ₀ : List LocalDecl) :
    Subst → Subst → List LocalDecl → Valuation → Prop where
  | nil (σ : Subst) : GenLR.SubstWF Const quotOn t U Γ₀ σ σ [] Valuation.nil
  | cons_cdecl {σ σ' : Subst} {Γ : List LocalDecl} {ρ : Valuation}
      {A x x' : Expr} {u : VLevel} {a p : TShape} :
      GenLR.SubstWF Const quotOn t U Γ₀ σ σ' Γ ρ →
      LE_InterpWith Const ρ a (stripExpr Γ A) →
      p.HasType a →
      Der t U Γ A A (.sort u) →
      GenLR.Subst1 Const quotOn t U Γ₀ x x' (stripExpr (.cdecl A :: Γ) A.lift)
        (esubst σ A) (esubst σ' A) (ρ.push p) →
      GenLR.SubstWF Const quotOn t U Γ₀ (σ.cons x) (σ'.cons x') (.cdecl A :: Γ) (ρ.push p)
  | cons_ldecl {σ σ' : Subst} {Γ : List LocalDecl} {ρ : Valuation}
      {A v x x' : Expr} {u : VLevel} :
      GenLR.SubstWF Const quotOn t U Γ₀ σ σ' Γ ρ →
      (∀ {m}, LE_InterpWith Const ρ m (stripExpr Γ v) →
        InterpTypedWith Const ρ m (stripExpr Γ v) (stripExpr Γ A)) →
      Der t U Γ A A (.sort u) →
      Der t U Γ v v A →
      Der t U Γ₀ x (esubst σ v) (esubst σ A) →
      Der t U Γ₀ x' (esubst σ' v) (esubst σ' A) →
      (∀ {n : Nat} (a : WShape n), LE_InterpWith Const ρ a.T (stripExpr Γ A) → a.HasType WShape.type →
        Path t U Γ₀ (esubst σ A) (esubst σ' A) ∧
        (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (esubst σ A) (esubst σ' A) a) →
      (∀ {n : Nat} {m a : WShape n}, LE_InterpWith Const ρ m.T (stripExpr Γ v) →
        LE_InterpWith Const ρ a.T (stripExpr Γ A) → m.HasType a →
        (GenLR t quotOn hMod.closed U Γ₀).DefEq x x' (esubst σ A) m a ∧
        (GenLR t quotOn hMod.closed U Γ₀).DefEq x (esubst σ v) (esubst σ A) m a ∧
        (GenLR t quotOn hMod.closed U Γ₀).DefEq (esubst σ v) (esubst σ' v) (esubst σ A) m a) →
      GenLR.SubstWF Const quotOn t U Γ₀ (σ.cons x) (σ'.cons x') (.ldecl A v :: Γ) ρ

theorem GenLR.SubstWF.fits {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst} {ρ : Valuation}
    (W : GenLR.SubstWF Const quotOn t U Γ₀ σ σ' Γ ρ) : FitsWith Const Γ ρ := by
  induction W with
  | nil _ => exact .nil
  | cons_cdecl _ ha hp _ _ ih => exact .cdecl ih ha hp
  | cons_ldecl _ hv_ty _ _ _ _ _ _ ih => exact .ldecl ih hv_ty

theorem GenLR.SubstWF.toSubstCongr {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst} {ρ : Valuation}
    (W : GenLR.SubstWF Const quotOn t U Γ₀ σ σ' Γ ρ) : SubstCongr t U Γ₀ σ σ' Γ := by
  induction W with
  | nil σ => exact SubstCongr.nil hMod σ
  | cons_cdecl _ _ _ hA h0 ih => exact ih.cons_cdecl hMod hA h0.1
  | cons_ldecl _ _ hA hv hx hx' _ _ ih => exact ih.cons_ldecl hMod hA hv hx hx'

theorem GenLR.SubstWF.left {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst} {ρ : Valuation}
    (W : GenLR.SubstWF Const quotOn t U Γ₀ σ σ' Γ ρ) :
    GenLR.SubstWF Const quotOn t U Γ₀ σ σ Γ ρ := by
  induction W with
  | nil σ => exact .nil σ
  | cons_cdecl _ ha hp hA h0 ih =>
    refine .cons_cdecl ih ha hp hA ⟨h0.1.left, fun a ha' => ⟨fun ht => ?_, fun hM hmem => ?_⟩⟩
    · exact ⟨.same, (GenLR t quotOn hMod.closed U Γ₀).left_ty ((h0.2 a ha').1 ht).2⟩
    · exact (GenLR t quotOn hMod.closed U Γ₀).left ((h0.2 a ha').2 hM hmem)
  | cons_ldecl _ hv_ty hA hv hx _ hTyA hVal ih =>
    refine .cons_ldecl ih hv_ty hA hv hx hx
      (fun a ha' ht => ⟨.same, (GenLR t quotOn hMod.closed U Γ₀).left_ty (hTyA a ha' ht).2⟩)
      (fun hm ha' hmem => ?_)
    obtain ⟨h1, h2, h3⟩ := hVal hm ha' hmem
    exact ⟨(GenLR t quotOn hMod.closed U Γ₀).left h1, h2, (GenLR t quotOn hMod.closed U Γ₀).left h3⟩

theorem GenLR.SubstWF.symm {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst} {ρ : Valuation}
    (W : GenLR.SubstWF Const quotOn t U Γ₀ σ σ' Γ ρ) :
    GenLR.SubstWF Const quotOn t U Γ₀ σ' σ Γ ρ := by
  induction W with
  | nil σ => exact .nil σ
  | cons_cdecl _ ha hp hA h0 ih =>
    have hbot_p : Path t U Γ₀ (esubst _ _) (esubst _ _) :=
      ((h0.2 (WShape.bot (n := 0)) (.bot (TShape.bot_le _))).1 WShape.HasType.bot_sort).1
    refine .cons_cdecl ih ha hp hA
      ⟨hbot_p.cast h0.1.symm, fun a ha' => ⟨fun ht => ?_, fun hM hmem => ?_⟩⟩
    · obtain ⟨pAA, hty⟩ := (h0.2 a ha').1 ht
      exact ⟨pAA.symm, (GenLR t quotOn hMod.closed U Γ₀).symm_ty hty⟩
    · obtain ⟨_, hty⟩ := (h0.2 a ha').1 hmem.isType
      exact (GenLR t quotOn hMod.closed U Γ₀).conv hty
        ((GenLR t quotOn hMod.closed U Γ₀).symm ((h0.2 a ha').2 hM hmem))
  | cons_ldecl _ hv_ty hA hv hx hx' hTyA hVal ih =>
    refine .cons_ldecl ih hv_ty hA hv hx' hx
      (fun a ha' ht =>
        let ⟨pAA, hty⟩ := hTyA a ha' ht
        ⟨pAA.symm, (GenLR t quotOn hMod.closed U Γ₀).symm_ty hty⟩)
      (fun hm ha' hmem => ?_)
    obtain ⟨_, hty⟩ := hTyA _ ha' hmem.isType
    obtain ⟨h1, h2, h3⟩ := hVal hm ha' hmem
    refine ⟨(GenLR t quotOn hMod.closed U Γ₀).conv hty ((GenLR t quotOn hMod.closed U Γ₀).symm h1), ?_,
      (GenLR t quotOn hMod.closed U Γ₀).conv hty ((GenLR t quotOn hMod.closed U Γ₀).symm h3)⟩
    exact (GenLR t quotOn hMod.closed U Γ₀).conv hty
      ((GenLR t quotOn hMod.closed U Γ₀).trans ((GenLR t quotOn hMod.closed U Γ₀).symm h1)
        ((GenLR t quotOn hMod.closed U Γ₀).trans h2 h3))

theorem GenLR.SubstWF.bvar_ty {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst} {ρ : Valuation}
    (W : GenLR.SubstWF Const quotOn t U Γ₀ σ σ' Γ ρ) {i : Nat} {A : Expr} (h : LocalTyLookup Γ i A)
    {n : Nat} {a : WShape n} (hA : LE_InterpWith Const ρ a.T (stripExpr Γ A)) (ha : a.HasType WShape.type) :
    (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (esubst σ A) (esubst σ' A) a := by
  induction W generalizing i A with
  | nil _ => cases h
  | cons_cdecl _ _ _ _ h0 ih =>
    cases h with
    | zeroC =>
      rw [lift_esubst_cons, lift_esubst_cons]
      exact ((h0.2 a hA).1 ha).2
    | succ h' =>
      rw [stripExpr_lift_cdecl] at hA
      rw [lift_esubst_cons, lift_esubst_cons]
      exact ih h' (LE_InterpWith.weak_iff.1 hA)
  | cons_ldecl _ _ _ _ _ _ hTyA _ ih =>
    cases h with
    | zeroL =>
      rw [stripExpr_lift_ldecl] at hA
      rw [lift_esubst_cons, lift_esubst_cons]
      exact (hTyA a hA ha).2
    | succ h' =>
      rw [stripExpr_lift_ldecl] at hA
      rw [lift_esubst_cons, lift_esubst_cons]
      exact ih h' hA

theorem GenLR.SubstWF.bvar {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst} {ρ : Valuation}
    (W : GenLR.SubstWF Const quotOn t U Γ₀ σ σ' Γ ρ) {i : Nat} {A : Expr} (h : LocalTyLookup Γ i A)
    {n : Nat} {m a : WShape n}
    (hM : LE_InterpWith Const ρ m.T (stripExpr Γ (.bvar i)))
    (hA : LE_InterpWith Const ρ a.T (stripExpr Γ A)) (hmem : m.HasType a) :
    (GenLR t quotOn hMod.closed U Γ₀).DefEq (σ i) (σ' i) (esubst σ A) m a := by
  induction W generalizing i A with
  | nil _ => cases h
  | cons_cdecl _ _ _ _ h0 ih =>
    cases h with
    | zeroC =>
      rw [stripExpr_bvar_zero_cdecl] at hM
      rw [lift_esubst_cons]
      exact (h0.2 a hA).2 hM hmem
    | succ h' =>
      rw [stripExpr_bvar_succ_cdecl] at hM
      rw [stripExpr_lift_cdecl] at hA
      rw [lift_esubst_cons]
      exact ih h' (LE_InterpWith.weak_iff.1 hM) (LE_InterpWith.weak_iff.1 hA)
  | cons_ldecl _ _ _ _ _ _ _ hVal ih =>
    cases h with
    | zeroL =>
      rw [stripExpr_bvar_zero_ldecl] at hM
      rw [stripExpr_lift_ldecl] at hA
      rw [lift_esubst_cons]
      exact (hVal hM hA hmem).1
    | succ h' =>
      rw [stripExpr_bvar_succ_ldecl] at hM
      rw [stripExpr_lift_ldecl] at hA
      rw [lift_esubst_cons]
      exact ih h' hM hA

theorem GenLR.SubstWF.bvarZeta {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst} {ρ : Valuation}
    (W : GenLR.SubstWF Const quotOn t U Γ₀ σ σ' Γ ρ) {i : Nat} {v A : Expr} (h : LocalValLookup Γ i v A)
    {n : Nat} {m a : WShape n}
    (hM : LE_InterpWith Const ρ m.T (stripExpr Γ (.bvar i)))
    (hA : LE_InterpWith Const ρ a.T (stripExpr Γ A)) (hmem : m.HasType a) :
    (GenLR t quotOn hMod.closed U Γ₀).DefEq (σ i) (σ' i) (esubst σ A) m a ∧
    (GenLR t quotOn hMod.closed U Γ₀).DefEq (σ i) (esubst σ v) (esubst σ A) m a ∧
    (GenLR t quotOn hMod.closed U Γ₀).DefEq (esubst σ v) (esubst σ' v) (esubst σ A) m a := by
  induction W generalizing i v A with
  | nil _ => cases h
  | cons_cdecl _ _ _ _ _ ih =>
    cases h with
    | succ h' =>
      rw [stripExpr_bvar_succ_cdecl] at hM
      rw [stripExpr_lift_cdecl] at hA
      rw [lift_esubst_cons, lift_esubst_cons, lift_esubst_cons]
      exact ih h' (LE_InterpWith.weak_iff.1 hM) (LE_InterpWith.weak_iff.1 hA)
  | cons_ldecl _ _ _ _ _ _ _ hVal ih =>
    cases h with
    | zero =>
      rw [stripExpr_bvar_zero_ldecl] at hM
      rw [stripExpr_lift_ldecl] at hA
      rw [lift_esubst_cons, lift_esubst_cons, lift_esubst_cons]
      exact hVal hM hA hmem
    | succ h' =>
      rw [stripExpr_bvar_succ_ldecl] at hM
      rw [stripExpr_lift_ldecl] at hA
      rw [lift_esubst_cons, lift_esubst_cons, lift_esubst_cons]
      exact ih h' hM hA

/-- Adequacy of a term comparison `M ≡ N : A` at shape `(m, a)` under `ρ`. -/
def GenLR.Adequate (Const : TShape → Name → List VLevel → Prop) (quotOn : Bool)
    (t : Theory) [hMod : ShapeModel Const quotOn t]
    (U : Nat) (Γ₀ Γ : List LocalDecl) (ρ : Valuation) (M N A : Expr)
    {n : Nat} (m a : WShape n) : Prop :=
  (∀ {σ σ'}, GenLR.SubstWF Const quotOn t U Γ₀ σ σ' Γ ρ →
    (GenLR t quotOn hMod.closed U Γ₀).DefEq (esubst σ M) (esubst σ' M) (esubst σ A) m a ∧
    (GenLR t quotOn hMod.closed U Γ₀).DefEq (esubst σ N) (esubst σ' N) (esubst σ A) m a) ∧
  (∀ {σ}, GenLR.SubstWF Const quotOn t U Γ₀ σ σ Γ ρ →
    (GenLR t quotOn hMod.closed U Γ₀).DefEq (esubst σ M) (esubst σ N) (esubst σ A) m a)

/-- Presupposed type adequacy of `A` in `Γ` across all valuations and valid substitutions. -/
def GenLR.AdequateTy (Const : TShape → Name → List VLevel → Prop) (quotOn : Bool)
    (t : Theory) [hMod : ShapeModel Const quotOn t]
    (U : Nat) (Γ₀ Γ : List LocalDecl) (A : Expr) : Prop :=
  ∀ {ρ n} {a : WShape n},
    LE_InterpWith Const ρ a.T (stripExpr Γ A) → a.HasType WShape.type →
    ∀ {σ σ'}, GenLR.SubstWF Const quotOn t U Γ₀ σ σ' Γ ρ →
      (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (esubst σ A) (esubst σ' A) a

/-- Joint induction invariant for `GenLR.adequacy_sub`: term adequacy + presupposed type adequacy. -/
def GenLR.DerAdequate (Const : TShape → Name → List VLevel → Prop) (quotOn : Bool)
    (t : Theory) [ShapeModel Const quotOn t]
    (U : Nat) (Γ₀ Γ : List LocalDecl) (M N A : Expr) : Prop :=
  (∀ {ρ n} {m a : WShape n},
    LE_InterpWith Const ρ m.T (stripExpr Γ M) →
    LE_InterpWith Const ρ a.T (stripExpr Γ A) →
    m.HasType a →
    GenLR.Adequate Const quotOn t U Γ₀ Γ ρ M N A m a) ∧
  GenLR.AdequateTy Const quotOn t U Γ₀ Γ A

theorem GenLR.Adequate.bot {U n : Nat} {Γ₀ Γ : List LocalDecl} {ρ : Valuation} {M N A : Expr}
    {a : WShape n} (ha : a.HasType WShape.type) :
    GenLR.Adequate Const quotOn t U Γ₀ Γ ρ M N A WShape.bot a :=
  ⟨fun _ => ⟨(GenLR t quotOn hMod.closed U Γ₀).bot ha, (GenLR t quotOn hMod.closed U Γ₀).bot ha⟩,
   fun _ => (GenLR t quotOn hMod.closed U Γ₀).bot ha⟩

theorem GenLR.Adequate.fits {U n : Nat} {Γ₀ Γ : List LocalDecl} {ρ : Valuation} {M N A : Expr}
    {m a : WShape n} (H : FitsWith Const Γ ρ → GenLR.Adequate Const quotOn t U Γ₀ Γ ρ M N A m a) :
    GenLR.Adequate Const quotOn t U Γ₀ Γ ρ M N A m a :=
  ⟨fun W => (H W.fits).1 W, fun W => (H W.fits).2 W⟩

theorem GenLR.Adequate.fits_ctx {U n : Nat} {Γ₀ Γ : List LocalDecl}
    {ρ : Valuation} {M N A : Expr} {m a : WShape n}
    (H : FitsWith Const Γ ρ → SafeCtx t U Γ → GenLR.Adequate Const quotOn t U Γ₀ Γ ρ M N A m a) :
    GenLR.Adequate Const quotOn t U Γ₀ Γ ρ M N A m a :=
  ⟨fun W => (H W.fits W.toSubstCongr.ctx).1 W, fun W => (H W.fits W.toSubstCongr.ctx).2 W⟩

theorem GenLR.Adequate.refl {U n : Nat} {Γ₀ Γ : List LocalDecl} {ρ : Valuation} {M A : Expr}
    {m a : WShape n}
    (H : ∀ {σ σ'}, GenLR.SubstWF Const quotOn t U Γ₀ σ σ' Γ ρ →
      (GenLR t quotOn hMod.closed U Γ₀).DefEq (esubst σ M) (esubst σ' M) (esubst σ A) m a) :
    GenLR.Adequate Const quotOn t U Γ₀ Γ ρ M M A m a :=
  ⟨fun W => ⟨H W, H W⟩, fun W => H W⟩

theorem GenLR.Adequate.left {U n : Nat} {Γ₀ Γ : List LocalDecl} {ρ : Valuation} {M N A : Expr}
    {m a : WShape n} (h : GenLR.Adequate Const quotOn t U Γ₀ Γ ρ M N A m a) :
    GenLR.Adequate Const quotOn t U Γ₀ Γ ρ M M A m a :=
  .refl fun W => (h.1 W).1

theorem GenLR.Adequate.symm {U n : Nat} {Γ₀ Γ : List LocalDecl} {ρ : Valuation} {M N A : Expr}
    {m a : WShape n} (h : GenLR.Adequate Const quotOn t U Γ₀ Γ ρ M N A m a) :
    GenLR.Adequate Const quotOn t U Γ₀ Γ ρ N M A m a :=
  ⟨fun W => (h.1 W).symm, fun W => (GenLR t quotOn hMod.closed U Γ₀).symm (h.2 W)⟩

theorem GenLR.Adequate.trans {U n : Nat} {Γ₀ Γ : List LocalDecl} {ρ : Valuation}
    {M₁ M₂ M₃ A : Expr} {m a : WShape n}
    (h1 : GenLR.Adequate Const quotOn t U Γ₀ Γ ρ M₁ M₂ A m a)
    (h2 : GenLR.Adequate Const quotOn t U Γ₀ Γ ρ M₂ M₃ A m a) :
    GenLR.Adequate Const quotOn t U Γ₀ Γ ρ M₁ M₃ A m a :=
  ⟨fun W => ⟨(h1.1 W).1, (h2.1 W).2⟩,
   fun W => (GenLR t quotOn hMod.closed U Γ₀).trans (h1.2 W) (h2.2 W)⟩

/-- Extract `GenLR.AdequateTy` from term adequacy of `Der t U Γ A A' (.sort u)`. -/
theorem GenLR.adequateTy_of_sort {U : Nat} {Γ₀ Γ : List LocalDecl} {A A' : Expr} {u : VLevel}
    (HA : Der t U Γ A A' (.sort u))
    (ihA : ∀ {ρ n} {m a : WShape n},
      LE_InterpWith Const ρ m.T (stripExpr Γ A) →
      LE_InterpWith Const ρ a.T (stripExpr Γ (.sort u)) →
      m.HasType a → GenLR.Adequate Const quotOn t U Γ₀ Γ ρ A A' (.sort u) m a) :
    GenLR.AdequateTy Const quotOn t U Γ₀ Γ A := by
  intro ρ n a ha hta σ σ' W
  obtain ⟨m', s', ham', hm'A, hs', htm'⟩ := (hMod.le_sound HA W.toSubstCongr.ctx W.fits).2 ha
  let K := max (max n m'.1) s'.1
  have hnK : n ≤ K := Nat.le_trans (Nat.le_max_left n m'.1) (Nat.le_max_left _ s'.1)
  have hmK : m'.1 ≤ K := Nat.le_trans (Nat.le_max_right n m'.1) (Nat.le_max_left _ s'.1)
  have hsK : s'.1 ≤ K := Nat.le_max_right _ s'.1
  let mK : WShape K := m'.2.lift K hmK
  let sK : WShape K := s'.2.lift K hsK
  have hmK_le : LE_InterpWith Const ρ mK.T (stripExpr Γ A) :=
    hm'A.mono hMod.const_mono (TShape.lift_eqv hmK).2
  have hsK_le : LE_InterpWith Const ρ sK.T (.sort u) := by
    rw [stripExpr_sort] at hs'
    exact hs'.mono hMod.const_mono (TShape.lift_eqv hsK).2
  have hmemK : mK.HasType sK := (TShape.HasType.def hmK hsK).1 htm'
  have hdef : (GenLR t quotOn hMod.closed U Γ₀).DefEq (esubst σ A) (esubst σ' A) (.sort u) mK sK := by
    simpa [esubst] using (ihA hmK_le (by rwa [stripExpr_sort]) hmemK).1 W |>.1
  exact GenLR.toValTy hnK (TShape.le_trans ham' (TShape.lift_eqv hmK).1) hta hsK_le hmemK hdef

/-- Extract `GenLR.AdequateTy` for `A'` from term adequacy of `Der t U Γ A A' (.sort u)`. -/
theorem GenLR.adequateTy_of_sort_r {U : Nat} {Γ₀ Γ : List LocalDecl} {A A' : Expr} {u : VLevel}
    (HA : Der t U Γ A A' (.sort u))
    (ihA : ∀ {ρ n} {m a : WShape n},
      LE_InterpWith Const ρ m.T (stripExpr Γ A) →
      LE_InterpWith Const ρ a.T (stripExpr Γ (.sort u)) →
      m.HasType a → GenLR.Adequate Const quotOn t U Γ₀ Γ ρ A A' (.sort u) m a) :
    GenLR.AdequateTy Const quotOn t U Γ₀ Γ A' := by
  intro ρ n a ha' hta σ σ' W
  have ha : LE_InterpWith Const ρ a.T (stripExpr Γ A) :=
    (hMod.le_sound HA W.toSubstCongr.ctx W.fits).1.2 ha'
  obtain ⟨m', s', ham', hm'A, hs', htm'⟩ := (hMod.le_sound HA W.toSubstCongr.ctx W.fits).2 ha
  let K := max (max n m'.1) s'.1
  have hnK : n ≤ K := Nat.le_trans (Nat.le_max_left n m'.1) (Nat.le_max_left _ s'.1)
  have hmK : m'.1 ≤ K := Nat.le_trans (Nat.le_max_right n m'.1) (Nat.le_max_left _ s'.1)
  have hsK : s'.1 ≤ K := Nat.le_max_right _ s'.1
  let mK : WShape K := m'.2.lift K hmK
  let sK : WShape K := s'.2.lift K hsK
  have hmK_le : LE_InterpWith Const ρ mK.T (stripExpr Γ A) :=
    hm'A.mono hMod.const_mono (TShape.lift_eqv hmK).2
  have hsK_le : LE_InterpWith Const ρ sK.T (.sort u) := by
    rw [stripExpr_sort] at hs'
    exact hs'.mono hMod.const_mono (TShape.lift_eqv hsK).2
  have hmemK : mK.HasType sK := (TShape.HasType.def hmK hsK).1 htm'
  have hdef : (GenLR t quotOn hMod.closed U Γ₀).DefEq (esubst σ A') (esubst σ' A') (.sort u) mK sK := by
    simpa [esubst] using (ihA hmK_le (by rwa [stripExpr_sort]) hmemK).1 W |>.2
  exact GenLR.toValTy hnK (TShape.le_trans ham' (TShape.lift_eqv hmK).1) hta hsK_le hmemK hdef

/-- Extend a well-formed substitution by a `.cdecl A` binder using only `AdequateTy` on `A`. -/
theorem GenLR.Adequate.cons_cdecl {U k : Nat} {Γ₀ Γ : List LocalDecl} {ρ : Valuation}
    {A x x' : Expr} {u : VLevel} {σ σ' : Subst} {a₁ p : WShape k}
    (hTyA : GenLR.AdequateTy Const quotOn t U Γ₀ Γ A)
    (hA : Der t U Γ A A (.sort u))
    (hp : p.HasType a₁)
    (hA₁ : LE_InterpWith Const ρ a₁.T (stripExpr Γ A))
    (hx : Der t U Γ₀ x x' (esubst σ A))
    (hv : (GenLR t quotOn hMod.closed U Γ₀).DefEq x x' (esubst σ A) p a₁)
    (W : GenLR.SubstWF Const quotOn t U Γ₀ σ σ' Γ ρ) :
    GenLR.SubstWF Const quotOn t U Γ₀ (σ.cons x) (σ'.cons x') (.cdecl A :: Γ) (ρ.push p.T) := by
  refine .cons_cdecl W hA₁ (TShape.HasType.T_iff.2 hp) hA ⟨hx, fun {n} a' ha' => ?_⟩
  rw [stripExpr_lift_cdecl] at ha'
  have ha'w : LE_InterpWith Const ρ a'.T (stripExpr Γ A) := LE_InterpWith.weak_iff.1 ha'
  refine ⟨fun ht => ⟨TypePath.one (W.toSubstCongr.congr hA), hTyA ha'w ht W⟩,
    fun {m'} hm' ht => ?_⟩
  let K := max k n
  have hkK : k ≤ K := Nat.le_max_left k n
  have hnK : n ≤ K := Nat.le_max_right k n
  have ht' : (m'.lift K hnK).HasType (a'.lift K hnK) := (WShape.HasType.lift_iff hnK).2 ht
  have hp' : (p.lift K hkK).HasType (a₁.lift K hkK) := (WShape.HasType.lift_iff hkK).2 hp
  have hle' : m'.lift K hnK ≤ p.lift K hkK :=
    (TShape.LE.def hnK hkK).1 (LE_InterpWith.bvar_iff.1 hm')
  have hta₁ : (a₁.lift K hkK).HasType WShape.type := by
    simpa [WShape.type] using (WShape.HasType.lift_iff hkK).2 hp.isType
  have hta' : (a'.lift K hnK).HasType WShape.type := by
    simpa [WShape.type] using (WShape.HasType.lift_iff hnK).2 ht.isType
  have hcT : a₁.T.Compat a'.T := hMod.compat hA₁ ha'w
  have hcK : (a₁.lift K hkK).Compat (a'.lift K hnK) := (TShape.Compat.def hkK hnK).1 hcT
  let aJ : WShape K := (a₁.lift K hkK).join (a'.lift K hnK) hcK
  have hj1 : a₁.lift K hkK ≤ aJ := WShape.join_le_l hcK
  have hj2 : a'.lift K hnK ≤ aJ := WShape.join_le_r hcK
  have hJ : aJ.HasType WShape.type := by
    have h := hta₁.join hcK (WShape.compat_refl _) hta'
    rwa [WShape.sort_join_sort] at h
  have hJ_p : (p.lift K hkK).HasType aJ := WShape.HasType.mono_r hj1 hJ hp'
  have hJ_m : (m'.lift K hnK).HasType aJ := WShape.HasType.mono_r hj2 hJ ht'
  have hTyJ : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (esubst σ A) (esubst σ A) aJ :=
    (GenLR t quotOn hMod.closed U Γ₀).join_ty hcK hta₁ hta'
      ((GenLR.TyDefEq.lift hMod.closed hkK hp.isType).2 (hTyA hA₁ hp.isType W.left))
      ((GenLR.TyDefEq.lift hMod.closed hnK ht.isType).2 (hTyA ha'w ht.isType W.left))
  exact (GenLR.DefEq.lift hMod.closed hnK ht).1 <|
    (GenLR t quotOn hMod.closed U Γ₀).mono_r_2 hj2 ht' hJ <|
    (GenLR t quotOn hMod.closed U Γ₀).mono_l hle' hJ_m hJ_p <|
    (GenLR t quotOn hMod.closed U Γ₀).mono_r_1 hj1 hp' hJ_p hTyJ <|
    (GenLR.DefEq.lift hMod.closed hkK hp).2 hv

/-- Extend a well-formed substitution by a `.ldecl A v` binder. -/
theorem GenLR.Adequate.cons_ldecl {U : Nat} {Γ₀ Γ : List LocalDecl} {ρ : Valuation}
    {A v x x' : Expr} {u : VLevel} {σ σ' : Subst}
    (hTyA : GenLR.AdequateTy Const quotOn t U Γ₀ Γ A)
    (hA : Der t U Γ A A (.sort u))
    (hv : Der t U Γ v v A)
    (hx : Der t U Γ₀ x (esubst σ v) (esubst σ A))
    (hx' : Der t U Γ₀ x' (esubst σ' v) (esubst σ' A))
    (hVal : ∀ {n : Nat} {m a : WShape n},
      LE_InterpWith Const ρ m.T (stripExpr Γ v) → LE_InterpWith Const ρ a.T (stripExpr Γ A) → m.HasType a →
      (GenLR t quotOn hMod.closed U Γ₀).DefEq x x' (esubst σ A) m a ∧
      (GenLR t quotOn hMod.closed U Γ₀).DefEq x (esubst σ v) (esubst σ A) m a ∧
      (GenLR t quotOn hMod.closed U Γ₀).DefEq (esubst σ v) (esubst σ' v) (esubst σ A) m a)
    (W : GenLR.SubstWF Const quotOn t U Γ₀ σ σ' Γ ρ) :
    GenLR.SubstWF Const quotOn t U Γ₀ (σ.cons x) (σ'.cons x') (.ldecl A v :: Γ) ρ :=
  .cons_ldecl W (hMod.le_sound hv W.toSubstCongr.ctx W.fits).2 hA hv hx hx'
    (fun _ ha ht => ⟨TypePath.one (W.toSubstCongr.congr hA), hTyA ha ht W⟩)
    hVal

omit hMod in
theorem GenLR.defEq_of_tyDefEq (hclosed : EnvClosed t.visible t.equations)
    {U n : Nat} {Γ₀ : List LocalDecl} {M N A : Expr}
    {m : WShape n} {r : Bool}
    (hp : ∃ l, Path t U Γ₀ A (.sort l))
    (hty : (GenLR t quotOn hclosed U Γ₀).TyDefEq M N m) :
    (GenLR t quotOn hclosed U Γ₀).DefEq M N A m (WShape.sort r) := by
  cases n with
  | zero =>
    rcases m with ⟨sm, _⟩
    cases sm with
    | bot => trivial
    | sort _ | nat => exact ⟨hp, hty⟩
  | succ k =>
    rcases m with ⟨sm, wm⟩
    cases sm with
    | bot => trivial
    | _ => exact ⟨hp, hty⟩

/-- Helper: build `TyDefEq` for `Sort l₁ ≡ Sort l₂` at any shape `a ≤ ⟦Sort l₁⟧` with `a : type`. -/
theorem GenLR.tyDefEq_sort {U n : Nat} {Γ₀ : List LocalDecl} {l₁ l₂ : VLevel} {ρ : Valuation}
    {a : WShape n} (heq : l₁ ≈ l₂)
    (ha : LE_InterpWith Const ρ a.T (.sort l₁)) (_hta : a.HasType WShape.type) :
    (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (.sort l₁) (.sort l₂) a := by
  have hle : a ≤ WShape.sort (vlevelNonZero l₁) := by
    have h := (TShape.LE.def (Nat.le_refl n) (Nat.zero_le n)).1 (LE_InterpWith.sort_le ha)
    dsimp only [WShape.T, TShape.sort] at h
    rwa [WShape.lift_self, WShape.lift_sort] at h
  rcases WShape.le_sort_iff.1 hle with rfl | rfl
  · cases n <;> trivial
  · exact (GenLR t quotOn hMod.closed U Γ₀).sort_iff_ty.2 ⟨l₁, l₂, .rfl, .rfl, .same, .same, heq⟩

/-- Helper: build `TyDefEq` for `∀ A₁, B₁ ≡ ∀ A₂, B₂` from `TyDefEq` on domains and codomains,
allowing separate syntactic shape expressions `(A_syn, B_syn)` for `LE_InterpWith Const`. -/
theorem GenLR.tyDefEq_forallE {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    {A_syn B_syn A₁ B₁ A₂ B₂ : Expr} {u₁ v₁ u₂ v₂ : VLevel} {a : WShape n}
    (hA₁ : Der t U Γ₀ A₁ A₁ (.sort u₁)) (hB₁ : Der t U (.cdecl A₁ :: Γ₀) B₁ B₁ (.sort v₁))
    (hA₂ : Der t U Γ₀ A₂ A₂ (.sort u₂)) (hB₂ : Der t U (.cdecl A₂ :: Γ₀) B₂ B₂ (.sort v₂))
    (pA : Path t U Γ₀ A₁ A₂) (pB : Path t U (.cdecl A₁ :: Γ₀) B₁ B₂)
    (ha : LE_InterpWith Const ρ a.T (.forallE A_syn B_syn)) (hta : a.HasType WShape.type)
    (hdom : ∀ {k : Nat} {d : WShape k}, LE_InterpWith Const ρ d.T A_syn → d.HasType WShape.type →
      (GenLR t quotOn hMod.closed U Γ₀).TyDefEq A₁ A₂ d)
    (hcod : ∀ {k : Nat} {d p c : WShape k} {x y : Expr},
      LE_InterpWith Const ρ d.T A_syn → p.HasType d → Der t U Γ₀ x y A₁ →
      (GenLR t quotOn hMod.closed U Γ₀).DefEq x y A₁ p d →
      LE_InterpWith Const (ρ.push p.T) c.T B_syn → c.HasType WShape.type →
      (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (B₁.inst x) (B₁.inst y) c ∧
      (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (B₂.inst x) (B₂.inst y) c ∧
      (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (B₁.inst x) (B₂.inst x) c) :
    (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (.forallE A₁ B₁) (.forallE A₂ B₂) a := by
  cases n with
  | zero =>
    have hbot : a = WShape.bot := LE_InterpWith.forallE_shape_cases0 ha
    subst hbot; trivial
  | succ k =>
    rcases LE_InterpWith.forallE_shape_casesS ha hta with rfl | ⟨d, f, rfl, htpi⟩
    · trivial
    · have hd_le : LE_InterpWith Const ρ d.T A_syn := (LE_InterpWith.forallE_inv hMod.const_mono ha).1
      have hdom_d := hdom hd_le (WShape.HasTypePi.isType_dom htpi)
      refine GenLRS.tyDefEq_pi_intro
        ⟨A₁, B₁, A₂, B₂, u₁, v₁, u₂, v₂, .rfl, .rfl, .same, .same, pA, pB,
          hA₁, hB₁, hA₂, hB₂, hdom_d, ?_, ?_⟩
      · intro x y p hp hxy hLR
        have hfc : LE_InterpWith Const (ρ.push p.T) (f.app p).T B_syn :=
          (LE_InterpWith.forallE_inv' hMod.const_mono ha).2 p
        have h := hcod hd_le hp hxy hLR hfc (WShape.HasTypePi.app htpi p).toType
        exact ⟨h.1, h.2.1⟩
      · intro x p hp hx hLR
        have hfc : LE_InterpWith Const (ρ.push p.T) (f.app p).T B_syn :=
          (LE_InterpWith.forallE_inv' hMod.const_mono ha).2 p
        exact (hcod hd_le hp hx hLR hfc (WShape.HasTypePi.app htpi p).toType).2.2

end

/-! ## 4. Closed `Nat` adequacy for any `[HasNatModel Const quotOn t]` -/

section
variable {Const : TShape → Name → List VLevel → Prop} {quotOn : Bool} {t : Theory}
variable [hMod : HasNatModel Const quotOn t]

/-- Helper: build `TyDefEq` for `Nat ≡ Nat` at any shape `a ≤ ⟦Nat⟧` with `a : type`. -/
theorem GenLR.tyDefEq_nat {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    {a : WShape n} (ha : LE_InterpWith Const ρ a.T (.const natName [])) :
    (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (.const natName []) (.const natName []) a := by
  have hle : a ≤ WShape.nat := by
    have h := (TShape.LE.def (Nat.le_refl n) (Nat.zero_le n)).1 (hMod.natConst_le ha)
    dsimp only [WShape.T, TShape.nat] at h
    rwa [WShape.lift_self, WShape.lift_nat] at h
  rcases WShape.le_nat_iff.1 hle with rfl | rfl
  · cases n <;> trivial
  · exact (GenLR t quotOn hMod.closed U Γ₀).nat_iff_ty.2 ⟨.rfl, .rfl, .same, .same⟩

omit hMod in
/-- Helper: lift/restrict `DefEq` at `WShape.nat` from any rank `kt` to a shape `q : d ≤ Nat` at rank `nq`. -/
theorem GenLR.defEq_nat_restrict (hMod : HasNatModel Const quotOn t) {U kt nq : Nat} {Γ₀ : List LocalDecl} {t₁ t₂ : Expr}
    {pt : WShape kt} {q d : WShape nq}
    (hpt : pt.HasType WShape.nat) (hqd : q.HasType d) (hd_nat : d ≤ WShape.nat)
    (hq_le : q.T ≤ pt.T)
    (hLR : (GenLR t quotOn hMod.closed U Γ₀).DefEq t₁ t₂ (.const natName []) pt WShape.nat) :
    (GenLR t quotOn hMod.closed U Γ₀).DefEq t₁ t₂ (.const natName []) q d := by
  let K := max kt nq
  have hkt : kt ≤ K := Nat.le_max_left kt nq
  have hnq : nq ≤ K := Nat.le_max_right kt nq
  have hq_le_K : q.lift K hnq ≤ pt.lift K hkt := (TShape.LE.def hnq hkt).1 hq_le
  have hd_le_K : d.lift K hnq ≤ WShape.nat := by
    have := (WShape.lift_le_lift hnq).2 hd_nat; rwa [WShape.lift_nat] at this
  have hLR_K : (GenLR t quotOn hMod.closed U Γ₀).DefEq t₁ t₂ (.const natName []) (pt.lift K hkt) WShape.nat := by
    have := (GenLR.DefEq.lift hMod.closed hkt hpt).2 hLR; rwa [WShape.lift_nat] at this
  have hpt_K : (pt.lift K hkt).HasType WShape.nat := by
    have := (WShape.HasType.lift_iff hkt).2 hpt; rwa [WShape.lift_nat] at this
  have hqd_K : (q.lift K hnq).HasType (d.lift K hnq) := (WShape.HasType.lift_iff hnq).2 hqd
  have hqn_K : (q.lift K hnq).HasType WShape.nat :=
    WShape.HasType.mono_r hd_le_K WShape.HasType.nat_type hqd_K
  exact (GenLR.DefEq.lift hMod.closed hnq hqd).1 <|
    (GenLR t quotOn hMod.closed U Γ₀).mono_r_2 hd_le_K hqd_K WShape.HasType.nat_type <|
    (GenLR t quotOn hMod.closed U Γ₀).mono_l hq_le_K hqn_K hpt_K hLR_K

/-- Helper: adequacy for `Nat.zero` at any `(m, a)` with `m ≤ ⟦Nat.zero⟧`, `a ≤ ⟦Nat⟧`, `m : a`. -/
theorem GenLR.defEq_natZero {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation} {m a : WShape n}
    (hM : LE_InterpWith Const ρ m.T (.const natZeroName []))
    (hA : LE_InterpWith Const ρ a.T (.const natName []))
    (hmem : m.HasType a) :
    (GenLR t quotOn hMod.closed U Γ₀).DefEq (.const natZeroName []) (.const natZeroName []) (.const natName []) m a := by
  have ha_le : a ≤ WShape.nat := by
    have h := (TShape.LE.def (Nat.le_refl n) (Nat.zero_le n)).1 (hMod.natConst_le hA)
    dsimp only [WShape.T, TShape.nat] at h; rwa [WShape.lift_self, WShape.lift_nat] at h
  rcases WShape.le_nat_iff.1 ha_le with rfl | rfl
  · cases n <;> trivial
  · cases n with
    | zero =>
      have hmb : m = WShape.bot := WShape.HasType.nat_cases_zero hmem
      subst hmb; trivial
    | succ k =>
      rcases WShape.HasType.nat_cases hmem with rfl | rfl | ⟨x, rfl, _⟩
      · trivial
      · exact ⟨.rfl, .same, .rfl, .rfl, hMod.natZero_typed, hMod.natZero_typed⟩
      · exact absurd (hMod.natZero_le hM : TShape.succ x.T ≤ TShape.zero)
          (TShape.succ_le_zero_false _)

omit hMod in
/-- Helper: adequacy for `Nat.succ` applied to a valid `Nat` pair. -/
theorem GenLR.defEq_natSucc_app (hMod : HasNatModel Const quotOn t) {U n : Nat} {Γ₀ : List LocalDecl} {x y : Expr}
    {p : WShape n} {m : WShape (n + 1)}
    (hp : p.HasType WShape.nat) (hm : m.HasType WShape.nat)
    (hle : m.T ≤ TShape.succ p.T)
    (hxy : Der t U Γ₀ x y (.const natName []))
    (hLR : (GenLR t quotOn hMod.closed U Γ₀).DefEq x y (.const natName []) p WShape.nat) :
    (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app (.const natSuccName []) x) (.app (.const natSuccName []) y)
      (.const natName []) m WShape.nat := by
  rcases WShape.HasType.nat_cases hm with rfl | rfl | ⟨k, rfl, hk⟩
  · trivial
  · exact absurd (TShape.le_trans WShape.zero_le_zero_T hle) (TShape.zero_le_succ_false _)
  · have hkp : k ≤ p := by
      have hle' : TShape.succ k.T ≤ TShape.succ p.T := hle
      have h := TShape.succ_le_succ_iff.1 hle'
      have h' := (TShape.LE.def (Nat.le_refl n) (Nat.le_refl n)).1 h
      dsimp only [WShape.T] at h'; rwa [WShape.lift_self, WShape.lift_self] at h'
    have hsx : Der t U Γ₀ (.app (.const natSuccName []) x) (.app (.const natSuccName []) x)
        (.const natName []) := by
      simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hxy.left
    have hsy : Der t U Γ₀ (.app (.const natSuccName []) y) (.app (.const natSuccName []) y)
        (.const natName []) := by
      simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hxy.right
    exact ⟨.rfl, .same, x, y, .rfl, .rfl, hsx, hsy, hxy,
      (GenLR t quotOn hMod.closed U Γ₀).mono_l hkp hk hp hLR⟩

/-- Helper: adequacy for `Nat.succ` itself at `Nat → Nat`. -/
theorem GenLR.defEq_natSucc {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation} {m a : WShape n}
    (hM : LE_InterpWith Const ρ m.T (.const natSuccName []))
    (hA : LE_InterpWith Const ρ a.T (.forallE (.const natName []) (.const natName [])))
    (hmem : m.HasType a) :
    (GenLR t quotOn hMod.closed U Γ₀).DefEq (.const natSuccName []) (.const natSuccName [])
      (.forallE (.const natName []) (.const natName [])) m a := by
  cases n with
  | zero =>
    have hbot : a = WShape.bot := LE_InterpWith.forallE_shape_cases0 hA
    subst hbot; trivial
  | succ k =>
    rcases LE_InterpWith.forallE_shape_casesS hA hmem.isType with rfl | ⟨a₁, a₂, rfl, htpi⟩
    · trivial
    · rcases WShape.HasType.forallE_inv hmem with rfl | ⟨g, hnz, rfl, htm⟩
      · trivial
      · have ha₁_le : LE_InterpWith Const ρ a₁.T (.const natName []) := (LE_InterpWith.forallE_inv hMod.const_mono hA).1
        have ha₁_nat : a₁ ≤ WShape.nat := by
          have h := (TShape.LE.def (Nat.le_refl k) (Nat.zero_le k)).1 (hMod.natConst_le ha₁_le)
          dsimp only [WShape.T, TShape.nat] at h; rwa [WShape.lift_self, WShape.lift_nat] at h
        have hPi : GenLRS.PiDefEq (GenLR t quotOn hMod.closed U Γ₀) (.const natName []) (.const natName []) (.const natName []) a₁ a₂ := by
          refine ⟨fun {x y p} _ _ _ => ?_, fun {x p} _ _ _ => ?_⟩
          all_goals
            have hf_le : LE_InterpWith Const (ρ.push p.T) (a₂.app p).T (.const natName []) :=
              (LE_InterpWith.forallE_inv' hMod.const_mono hA).2 p
            have hty := GenLR.tyDefEq_nat (quotOn := quotOn) (t := t) (U := U) (Γ₀ := Γ₀) hf_le
          · exact ⟨hty, hty⟩
          · exact hty
        have hstep : ∀ {x y : Expr} {p : WShape k},
            p.HasType a₁ → Der t U Γ₀ x y (.const natName []) →
            (GenLR t quotOn hMod.closed U Γ₀).DefEq x y (.const natName []) p a₁ →
            (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app (.const natSuccName []) x) (.app (.const natSuccName []) y)
              (.const natName []) (g.app p) (a₂.app p) := by
          intro x y p hp hxy hLR
          have hb0 : LE_InterpWith Const (ρ.push p.T) p.T (.bvar 0) :=
            LE_InterpWith.bvar (i := 0) (TShape.le_refl p.T)
          have happ_inv := hMod.natSucc_app_inv (LE_InterpWith.app (hM.weak (x := p.T))
            hb0 (TShape.app_lam_eqv g hnz p).2)
          rcases happ_inv with hbot | ⟨q, hq, hle_succ⟩
          · have hgb : g.app p = WShape.bot := TShape.le_bot.1 hbot
            rw [hgb]; exact (GenLR t quotOn hMod.closed U Γ₀).bot (WShape.HasTypePi.app htpi p).toType
          · have hqp : q ≤ p.T := LE_InterpWith.bvar_iff.1 hq
            have hle_sp : (g.app p).T ≤ TShape.succ p.T :=
              TShape.le_trans hle_succ (TShape.succ_le_succ_iff.2 hqp)
            have ha2_nat : a₂.app p ≤ WShape.nat := by
              have hf_le := (LE_InterpWith.forallE_inv' hMod.const_mono hA).2 p
              have h := (TShape.LE.def (Nat.le_refl k) (Nat.zero_le k)).1 (hMod.natConst_le hf_le)
              dsimp only [WShape.T, TShape.nat] at h; rwa [WShape.lift_self, WShape.lift_nat] at h
            have hp_nat : p.HasType WShape.nat :=
              WShape.HasType.mono_r ha₁_nat WShape.HasType.nat_type hp
            have hLR_nat : (GenLR t quotOn hMod.closed U Γ₀).DefEq x y (.const natName []) p WShape.nat :=
              (GenLR t quotOn hMod.closed U Γ₀).mono_r_1 ha₁_nat hp hp_nat
                ((GenLR t quotOn hMod.closed U Γ₀).nat_iff_ty.2 ⟨.rfl, .rfl, .same, .same⟩) hLR
            have hgp_ht : (g.app p).HasType (a₂.app p) := WShape.HasTypeLam.app htm p
            have hgp_nat : (g.app p).HasType WShape.nat :=
              WShape.HasType.mono_r ha2_nat WShape.HasType.nat_type hgp_ht
            have hsucc_up : (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app (.const natSuccName []) x)
                (.app (.const natSuccName []) y) (.const natName [])
                ((g.app p).lift (k + 1) (Nat.le_succ k)) WShape.nat := by
              refine GenLR.defEq_natSucc_app hMod hp_nat ?_ ?_ hxy hLR_nat
              · simpa [WShape.lift_nat] using (WShape.HasType.lift_iff (Nat.le_succ k)).2 hgp_nat
              · exact TShape.le_trans (TShape.lift_eqv (Nat.le_succ k)).2 hle_sp
            have hsucc_k : (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app (.const natSuccName []) x)
                (.app (.const natSuccName []) y) (.const natName []) (g.app p) WShape.nat :=
              (GenLR.DefEq.lift hMod.closed (Nat.le_succ k) hgp_nat).1 (by simpa [WShape.lift_nat] using hsucc_up)
            exact (GenLR t quotOn hMod.closed U Γ₀).mono_r_2 ha2_nat hgp_ht WShape.HasType.nat_type hsucc_k
        exact GenLRS.defEq_lam_intro ⟨.const natName [], .const natName [], .succ .zero, .succ .zero,
          .rfl, .same, hMod.nat_const_typed, GenLR.tyDefEq_nat ha₁_le, hMod.nat_const_typed, hPi,
          fun hp hxy hLR => ⟨hstep hp hxy hLR, hstep hp hxy hLR⟩,
          fun hp hx hLR => hstep hp hx hLR⟩

/-- Helper: adequacy for `natToPeano k` at `Nat`. -/
theorem GenLR.defEq_natToPeano {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    (k : Nat) {m a : WShape n}
    (hM : LE_InterpWith Const ρ m.T (natToPeano k))
    (hA : LE_InterpWith Const ρ a.T (.const natName []))
    (hmem : m.HasType a) :
    (GenLR t quotOn hMod.closed U Γ₀).DefEq (natToPeano k) (natToPeano k) (.const natName []) m a := by
  have ha_le : a ≤ WShape.nat := by
    have h := (TShape.LE.def (Nat.le_refl n) (Nat.zero_le n)).1 (hMod.natConst_le hA)
    dsimp only [WShape.T, TShape.nat] at h; rwa [WShape.lift_self, WShape.lift_nat] at h
  rcases WShape.le_nat_iff.1 ha_le with rfl | rfl
  · cases n <;> trivial
  · clear hA ha_le
    induction k generalizing n m with
    | zero => exact GenLR.defEq_natZero hM (.const ((hMod.nat_const_iff (Or.inl rfl)).2 (.natConst (TShape.nat_eqv n).1))) hmem
    | succ j ih =>
      rcases hMod.natSucc_app_inv hM with hbot | ⟨q, hq, hle⟩
      · have hmb : m = WShape.bot := TShape.le_bot.1 hbot
        subst hmb; exact (GenLR t quotOn hMod.closed U Γ₀).bot WShape.HasType.nat_type
      · cases n with
        | zero =>
          have hmb : m = WShape.bot := WShape.HasType.nat_cases_zero hmem
          subst hmb; trivial
        | succ r =>
          rcases WShape.HasType.nat_cases hmem with rfl | rfl | ⟨x, rfl, hx⟩
          · trivial
          · exact absurd (TShape.le_trans WShape.zero_le_zero_T hle) (TShape.zero_le_succ_false _)
          · have hxq : x.T ≤ q := TShape.succ_le_succ_iff.1 (hle : TShape.succ x.T ≤ TShape.succ q)
            have hrec := ih (hq.mono hMod.const_mono hxq) hx
            have hj_der : Der t U Γ₀ (natToPeano j) (natToPeano j) (.const natName []) := by
              clear ih hM hq hle hrec hx
              induction j with
              | zero => exact hMod.natZero_typed
              | succ j' ihj => simpa [natToPeano, Expr.inst] using Derives.appDF hMod.natSucc_typed ihj
            exact GenLR.defEq_natSucc_app hMod hx (WShape.HasType.succ_nat.2 hx) (TShape.le_refl _) hj_der hrec

omit hMod in
/-- Helper: adequacy for `Nat.rec.{l₁} m₁ z₁ s₁ t₁ ≡ Nat.rec.{l₂} m₂ z₂ s₂ t₂` at `m₁ t₁`,
proved by structural induction on `NatRecOut p₂.T p₃.T t_shape out_shape`. -/
theorem GenLR.defEq_natRec_applied (hMod : HasNatModel Const quotOn t) {U n₁ n₂ n₃ : Nat} {Γ₀ : List LocalDecl}
    {l₁ l₂ : VLevel} {m₁ m₂ z₁ z₂ s₁ s₂ : Expr}
    {p₁ a₁ : WShape n₁} {p₂ a₂ : WShape n₂} {p₃ a₃ : WShape n₃}
    (hl₁ : l₁.WF U) (hl₂ : l₂.WF U) (hl_eq : l₁ ≈ l₂)
    (hp₁ : p₁.HasType a₁) (ha₁ : LE_Interp0 Valuation.nil a₁.T (.forallE (.const natName []) (.sort l₁)))
    (hp₂ : p₂.HasType a₂) (ha₂ : LE_Interp0 (Valuation.nil.push p₁.T) a₂.T (.app (.bvar 0) (.const natZeroName [])))
    (hp₃ : p₃.HasType a₃)
    (ha₃ : LE_Interp0 ((Valuation.nil.push p₁.T).push p₂.T) a₃.T
      (.forallE (.const natName [])
        (.forallE (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))))
    (hm : Der t U Γ₀ m₁ m₂ (.forallE (.const natName []) (.sort l₁)))
    (hLR_m : (GenLR t quotOn hMod.closed U Γ₀).DefEq m₁ m₂ (.forallE (.const natName []) (.sort l₁)) p₁ a₁)
    (hz : Der t U Γ₀ z₁ z₂ (.app m₁ (.const natZeroName [])))
    (hLR_z : (GenLR t quotOn hMod.closed U Γ₀).DefEq z₁ z₂ (.app m₁ (.const natZeroName [])) p₂ a₂)
    (hs : Der t U Γ₀ s₁ s₂
      (.forallE (.const natName [])
        (.forallE (.app m₁.lift (.bvar 0))
          (.app m₁.lift.lift (.app (.const natSuccName []) (.bvar 1))))))
    (hLR_s : (GenLR t quotOn hMod.closed U Γ₀).DefEq s₁ s₂
      (.forallE (.const natName [])
        (.forallE (.app m₁.lift (.bvar 0))
          (.app m₁.lift.lift (.app (.const natSuccName []) (.bvar 1))))) p₃ a₃)
    {t_shape out_shape : TShape} (hrec : NatRecOut p₂.T p₃.T t_shape out_shape) :
    ∀ {kt ko : Nat} {t₁ t₂ : Expr} {pt : WShape kt} {out a_out : WShape ko},
      pt.HasType WShape.nat →
      Der t U Γ₀ t₁ t₂ (.const natName []) →
      (GenLR t quotOn hMod.closed U Γ₀).DefEq t₁ t₂ (.const natName []) pt WShape.nat →
      t_shape ≤ pt.T →
      out.T ≤ out_shape →
      out.HasType a_out →
      a_out.T ≤ TShape.app p₁.T pt.T →
      (GenLR t quotOn hMod.closed U Γ₀).DefEq
        (.app (.app (.app (.app (.const natRecName [l₁]) m₁) z₁) s₁) t₁)
        (.app (.app (.app (.app (.const natRecName [l₂]) m₂) z₂) s₂) t₂)
        (.app m₁ t₁) out a_out := by
  -- Auxiliary conversions from `m₁` to `m₂` and `l₁` to `l₂` for right-side derivations
  have hm₁ : Der t U Γ₀ m₁ m₁ (.forallE (.const natName []) (.sort l₁)) := hm.left
  have hm₂_l1 : Der t U Γ₀ m₂ m₂ (.forallE (.const natName []) (.sort l₁)) := hm.right
  have hm₂ : Der t U Γ₀ m₂ m₂ (.forallE (.const natName []) (.sort l₂)) :=
    Derives.defeqDF (Derives.forallEDF hMod.nat_const_typed (Derives.sortDF hl₁ hl₂ hl_eq)) hm₂_l1
  have hz₁ : Der t U Γ₀ z₁ z₁ (.app m₁ (.const natZeroName [])) := hz.left
  have hm_zero_eq : Der t U Γ₀ (.app m₁ (.const natZeroName [])) (.app m₂ (.const natZeroName [])) (.sort l₁) := by
    simpa [Expr.inst] using Derives.appDF hm hMod.natZero_typed
  have hz₂ : Der t U Γ₀ z₂ z₂ (.app m₂ (.const natZeroName [])) :=
    Derives.defeqDF hm_zero_eq hz.right
  have hs₁ := hs.left
  have hs_ty_eq : Der t U Γ₀
      (.forallE (.const natName [])
        (.forallE (.app m₁.lift (.bvar 0))
          (.app m₁.lift.lift (.app (.const natSuccName []) (.bvar 1)))))
      (.forallE (.const natName [])
        (.forallE (.app m₂.lift (.bvar 0))
          (.app m₂.lift.lift (.app (.const natSuccName []) (.bvar 1)))))
      (.sort (.imax (.succ .zero) (.imax l₁ l₁))) := by
    have hm12_1 : Der t U (.cdecl (.const natName []) :: Γ₀) m₁.lift m₂.lift
        (.forallE (.const natName []) (.sort l₁)) := by
      simpa [Expr.lift, Expr.liftN] using hm.weak hMod.closed (.cdecl (.const natName []))
    have hn0 : Der t U (.cdecl (.const natName []) :: Γ₀) (.bvar 0) (.bvar 0) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl (.const natName []) :: Γ₀) .zeroC)
    have hmn_eq : Der t U (.cdecl (.const natName []) :: Γ₀)
        (.app m₁.lift (.bvar 0)) (.app m₂.lift (.bvar 0)) (.sort l₁) := by
      simpa [Expr.inst] using Derives.appDF hm12_1 hn0
    let Γ2 := .cdecl (.app m₁.lift (.bvar 0)) :: .cdecl (.const natName []) :: Γ₀
    have hm12_2 : Der t U Γ2 m₁.lift.lift m₂.lift.lift (.forallE (.const natName []) (.sort l₁)) := by
      simpa [Expr.lift, Expr.liftN] using hm12_1.weak hMod.closed (.cdecl (.app m₁.lift (.bvar 0)))
    have hn1 : Der t U Γ2 (.bvar 1) (.bvar 1) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
    have hsn1 : Der t U Γ2 (.app (.const natSuccName []) (.bvar 1))
        (.app (.const natSuccName []) (.bvar 1)) (.const natName []) := by
      simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hn1
    have hmsn_eq : Der t U Γ2
        (.app m₁.lift.lift (.app (.const natSuccName []) (.bvar 1)))
        (.app m₂.lift.lift (.app (.const natSuccName []) (.bvar 1))) (.sort l₁) := by
      simpa [Expr.inst] using Derives.appDF hm12_2 hsn1
    exact Derives.forallEDF hMod.nat_const_typed (Derives.forallEDF hmn_eq hmsn_eq)
  have hs₂ : Der t U Γ₀ s₂ s₂
      (.forallE (.const natName [])
        (.forallE (.app m₂.lift (.bvar 0))
          (.app m₂.lift.lift (.app (.const natSuccName []) (.bvar 1))))) :=
    Derives.defeqDF hs_ty_eq hs.right
  -- Helper: from `m₁` at `p₁ : a₁`, extract `TyDefEq (m₁ x) (m₁ y)` at a shape dominating `TShape.app p₁.T pt.T`
  have motive_ty : ∀ {kt' : Nat} {x y : Expr} {pt' : WShape kt'},
      pt'.HasType WShape.nat →
      Der t U Γ₀ x y (.const natName []) →
      (GenLR t quotOn hMod.closed U Γ₀).DefEq x y (.const natName []) pt' WShape.nat →
      ¬ TShape.app p₁.T pt'.T ≤ TShape.bot →
      ∃ (nm : Nat) (um : WShape nm),
        TShape.app p₁.T pt'.T ≤ um.T ∧ um.HasType WShape.type ∧
        (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (.app m₁ x) (.app m₁ y) um := by
    intro kt' x y pt' hpt' hxy hLR_xy hnbot
    have hp1_nbot : p₁ ≠ WShape.bot := by
      intro hb; apply hnbot; subst hb
      have : TShape.app (WShape.bot (n := n₁)).T pt'.T ≤ TShape.bot := by
        have h1 : (WShape.bot (n := n₁)).T ≤ TShape.bot := TShape.le_bot.2 rfl
        have := TShape.app_mono h1 (TShape.le_refl pt'.T)
        rwa [TShape.app_bot_l] at this
      exact this
    cases n₁ with
    | zero =>
      have : a₁ = WShape.bot := LE_InterpGen.forallE_shape_cases0 ha₁
      subst this; exact absurd (WShape.HasType.bot_r hp₁) hp1_nbot
    | succ k₁ =>
      have ha1_nbot : a₁ ≠ WShape.bot := fun hb => hp1_nbot (WShape.HasType.bot_r (hb ▸ hp₁))
      rcases LE_InterpGen.forallE_shape_casesS ha₁ hp₁.isType with rfl | ⟨dm, fm, rfl, htpim⟩
      · exact absurd rfl ha1_nbot
      · rcases WShape.HasType.forallE_inv hp₁ with rfl | ⟨gm, hnz_m, rfl, htm_m⟩
        · exact absurd rfl hp1_nbot
        · obtain ⟨A₁, A₂, _, _, rA, _, _, _, _, _, hLam_m⟩ := GenLRS.defEq_lam_forallE_inv (hnz := hnz_m) hLR_m
          have hEq := QuotWHNF.forallE.whRedS rA
          injection hEq with hA1eq hA2eq; subst hA1eq; subst hA2eq
          have hdm_le : LE_Interp0 Valuation.nil dm.T (.const natName []) := (LE_InterpGen.forallE_inv ha₁).1
          have hdm_nat : dm ≤ WShape.nat := by
            have h := (TShape.LE.def (Nat.le_refl k₁) (Nat.zero_le k₁)).1 (LE_InterpGen.natConst_le hdm_le)
            dsimp only [WShape.T, TShape.nat] at h; rwa [WShape.lift_self, WShape.lift_nat] at h
          have hlam'_eq : WShape.lam' gm = WShape.lam gm hnz_m := by
            unfold WShape.lam'; simp [hnz_m]
          obtain ⟨qt, hqt_le, hqt_d, happ_le⟩ := WShape.HasDom.elim_T htm_m.2.1 pt'.T
          rw [hlam'_eq] at happ_le
          have hLR_qt : (GenLR t quotOn hMod.closed U Γ₀).DefEq x y (.const natName []) qt dm :=
            GenLR.defEq_nat_restrict hMod hpt' hqt_d hdm_nat hqt_le hLR_xy
          have hDef_m : (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app m₁ x) (.app m₁ y) (.sort l₁) (gm.app qt) (fm.app qt) := by
            simpa [Expr.inst] using (hLam_m.1 hqt_d hxy hLR_qt).1
          have hfm_le : LE_Interp0 (Valuation.nil.push qt.T) (fm.app qt).T (.sort l₁) :=
            (LE_InterpGen.forallE_inv' ha₁).2 qt
          have hfm_sort : fm.app qt ≤ WShape.sort (vlevelNonZero l₁) := by
            have h := (TShape.LE.def (Nat.le_refl k₁) (Nat.zero_le k₁)).1 (LE_InterpGen.sort_le hfm_le)
            dsimp only [WShape.T, TShape.sort] at h; rwa [WShape.lift_self, WShape.lift_sort] at h
          have hgm_ty : (gm.app qt).HasType WShape.type :=
            (WShape.HasType.mono_r hfm_sort WShape.HasType.sort_type (WShape.HasTypeLam.app htm_m qt)).toType
          have hTy_m : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (.app m₁ x) (.app m₁ y) (gm.app qt) :=
            GenLR.toValTy_le hMod.closed (Nat.le_refl k₁) (TShape.le_refl _) hgm_ty
              hfm_sort (WShape.HasTypeLam.app htm_m qt) hDef_m
          exact ⟨k₁, gm.app qt, happ_le, hgm_ty, hTy_m⟩
  -- Helper: transport a `DefEq X Y B p_src a_src` to `DefEq X Y A_tgt out a_out`
  -- given `out.T ≤ p_src.T`, `a_src.T ≤ um.T`, `a_out.T ≤ um.T`, `TyDefEq B A_tgt um`
  have transport_defeq : ∀ {ns no nm : Nat} {X Y B A_tgt : Expr}
      {p_src a_src : WShape ns} {out a_out : WShape no} {um : WShape nm},
      p_src.HasType a_src → out.HasType a_out → um.HasType WShape.type →
      out.T ≤ p_src.T → a_src.T ≤ um.T → a_out.T ≤ um.T →
      (GenLR t quotOn hMod.closed U Γ₀).TyDefEq B A_tgt um →
      (GenLR t quotOn hMod.closed U Γ₀).DefEq X Y B p_src a_src →
      (GenLR t quotOn hMod.closed U Γ₀).DefEq X Y A_tgt out a_out := by
    intro ns no nm X Y B A_tgt p_src a_src out a_out um hps hout hum hout_p ha_u haout_u hTy hD
    let K := max (max ns no) nm
    have hns : ns ≤ K := Nat.le_trans (Nat.le_max_left ns no) (Nat.le_max_left _ nm)
    have hno : no ≤ K := Nat.le_trans (Nat.le_max_right ns no) (Nat.le_max_left _ nm)
    have hnm : nm ≤ K := Nat.le_max_right _ nm
    have hum_K : (um.lift K hnm).HasType WShape.type := by
      simpa [WShape.type] using (WShape.HasType.lift_iff hnm).2 hum
    have hps_K : (p_src.lift K hns).HasType (a_src.lift K hns) := (WShape.HasType.lift_iff hns).2 hps
    have hout_K : (out.lift K hno).HasType (a_out.lift K hno) := (WShape.HasType.lift_iff hno).2 hout
    have hps_u : (p_src.lift K hns).HasType (um.lift K hnm) :=
      WShape.HasType.mono_r ((TShape.LE.def hns hnm).1 ha_u) hum_K hps_K
    have hout_u : (out.lift K hno).HasType (um.lift K hnm) :=
      WShape.HasType.mono_r ((TShape.LE.def hno hnm).1 haout_u) hum_K hout_K
    have hTy_K : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq B A_tgt (um.lift K hnm) := (GenLR.TyDefEq.lift hMod.closed hnm hum).2 hTy
    have hD_u : (GenLR t quotOn hMod.closed U Γ₀).DefEq X Y B (p_src.lift K hns) (um.lift K hnm) :=
      (GenLR t quotOn hMod.closed U Γ₀).mono_r_1 ((TShape.LE.def hns hnm).1 ha_u) hps_K hps_u
        ((GenLR t quotOn hMod.closed U Γ₀).left_ty hTy_K) ((GenLR.DefEq.lift hMod.closed hns hps).2 hD)
    have hD_out : (GenLR t quotOn hMod.closed U Γ₀).DefEq X Y B (out.lift K hno) (um.lift K hnm) :=
      (GenLR t quotOn hMod.closed U Γ₀).mono_l ((TShape.LE.def hno hns).1 hout_p) hout_u hps_u hD_u
    exact (GenLR.DefEq.lift hMod.closed hno hout).1 <|
      (GenLR t quotOn hMod.closed U Γ₀).mono_r_2 ((TShape.LE.def hno hnm).1 haout_u) hout_K hum_K <|
      (GenLR t quotOn hMod.closed U Γ₀).conv hTy_K hD_out
  -- Main structural induction on `hrec : NatRecOut p₂.T p₃.T t_shape out_shape`
  induction hrec with
  | bot hbot =>
    intro kt ko t₁ t₂ pt out a_out _ _ _ _ hout_le hout_ht _
    have hmb : out = WShape.bot := TShape.le_bot.1 (TShape.le_trans hout_le hbot)
    subst hmb; exact (GenLR t quotOn hMod.closed U Γ₀).bot hout_ht.isType
  | @zero t_s out_s h0 hle_z =>
    intro kt ko t₁ t₂ pt out a_out hpt ht hLR_t hts hout_le hout_ht ha_out_le
    by_cases hout_b : out = WShape.bot
    · subst hout_b; exact (GenLR t quotOn hMod.closed U Γ₀).bot hout_ht.isType
    · have haout_nbot : ¬ a_out.T ≤ TShape.bot := fun hb =>
        hout_b (WShape.HasType.bot_r ((TShape.le_bot.1 hb) ▸ hout_ht))
      have happ_nbot : ¬ TShape.app p₁.T pt.T ≤ TShape.bot :=
        fun hb => haout_nbot (TShape.le_trans ha_out_le hb)
      cases kt with
      | zero =>
        have hptb : pt = WShape.bot := WShape.HasType.nat_cases_zero hpt
        subst hptb
        have hcontra := TShape.le_trans h0 hts
        have hb : TShape.zero ≤ TShape.bot := TShape.le_trans hcontra (TShape.le_bot.2 rfl)
        have : WShape.zero (n := 0) = WShape.bot := TShape.le_bot.1 hb
        cases congrArg Subtype.val this
      | succ kt' =>
        rcases WShape.HasType.nat_cases hpt with rfl | rfl | ⟨pt', rfl, _⟩
        · have hb : TShape.zero ≤ TShape.bot :=
            TShape.le_trans (TShape.le_trans h0 hts) (TShape.le_bot.2 rfl)
          have : WShape.zero (n := 0) = WShape.bot := TShape.le_bot.1 hb
          cases congrArg Subtype.val this
        · obtain ⟨_, _, rt₁, rt₂, dt₁, dt₂⟩ := hLR_t
          have hred₁ : QuotWHRedS quotOn Γ₀
              (.app (.app (.app (.app (.const natRecName [l₁]) m₁) z₁) s₁) t₁) z₁ :=
            (QuotWHRedS.recMajor rt₁).tail .recZero
          have hred₂ : QuotWHRedS quotOn Γ₀
              (.app (.app (.app (.app (.const natRecName [l₂]) m₂) z₂) s₂) t₂) z₂ :=
            (QuotWHRedS.recMajor rt₂).tail .recZero
          have hm1_t1_z : Der t U Γ₀ (.app m₁ (.const natZeroName [])) (.app m₁ t₁) (.sort l₁) := by
            simpa [Expr.inst] using Derives.appDF hm₁ dt₁.symm
          have hrec1_base : Der t U Γ₀
              (.app (.app (.app (.const natRecName [l₁]) m₁) z₁) s₁)
              (.app (.app (.app (.const natRecName [l₁]) m₁) z₁) s₁)
              (.forallE (.const natName []) (.app m₁.lift (.bvar 0))) := by
            have hr := hMod.natRec_typed (U := U) (Γ := Γ₀) hl₁
            have hr1 := Derives.appDF hr hm₁
            have hr2 := Derives.appDF hr1 (by simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.liftN_zero] using hz₁)
            simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
              Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero, Expr.inst_liftN_gap,
              Expr.liftN_liftN_merge] using
              Derives.appDF hr2 (by
                simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
                  Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero, Expr.inst_liftN_gap,
                  Expr.liftN_liftN_merge] using hs₁)
          have hder₁ : Der t U Γ₀
              (.app (.app (.app (.app (.const natRecName [l₁]) m₁) z₁) s₁) t₁) z₁ (.app m₁ t₁) := by
            have ha := Derives.appDF hrec1_base dt₁
            have ha' : Der t U Γ₀
                (.app (.app (.app (.app (.const natRecName [l₁]) m₁) z₁) s₁) t₁)
                (.app (.app (.app (.app (.const natRecName [l₁]) m₁) z₁) s₁) (.const natZeroName []))
                (.app m₁ t₁) := by
              simpa [Expr.inst, Expr.inst_lift_self, Expr.instVar, Expr.liftN_zero] using ha
            exact ha'.trans (Derives.defeqDF hm1_t1_z (hMod.natRecZero_derives hl₁ hm₁ hz₁ hs₁))
          have hrec2_base : Der t U Γ₀
              (.app (.app (.app (.const natRecName [l₂]) m₂) z₂) s₂)
              (.app (.app (.app (.const natRecName [l₂]) m₂) z₂) s₂)
              (.forallE (.const natName []) (.app m₂.lift (.bvar 0))) := by
            have hr := hMod.natRec_typed (U := U) (Γ := Γ₀) hl₂
            have hr1 := Derives.appDF hr hm₂
            have hr2 := Derives.appDF hr1 (by simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.liftN_zero] using hz₂)
            simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
              Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero, Expr.inst_liftN_gap,
              Expr.liftN_liftN_merge] using
              Derives.appDF hr2 (by
                simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
                  Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero, Expr.inst_liftN_gap,
                  Expr.liftN_liftN_merge] using hs₂)
          have hm2_t2_eq : Der t U Γ₀ (.app m₂ t₂) (.app m₁ t₁) (.sort l₁) := by
            simpa [Expr.inst] using Derives.appDF hm.symm ht.symm
          have hm2_z_t2 : Der t U Γ₀ (.app m₂ (.const natZeroName [])) (.app m₂ t₂) (.sort l₂) := by
            simpa [Expr.inst] using Derives.appDF hm₂ dt₂.symm
          have hder₂ : Der t U Γ₀
              (.app (.app (.app (.app (.const natRecName [l₂]) m₂) z₂) s₂) t₂) z₂ (.app m₁ t₁) := by
            have ha := Derives.appDF hrec2_base dt₂
            have ha' : Der t U Γ₀
                (.app (.app (.app (.app (.const natRecName [l₂]) m₂) z₂) s₂) t₂)
                (.app (.app (.app (.app (.const natRecName [l₂]) m₂) z₂) s₂) (.const natZeroName []))
                (.app m₂ t₂) := by
              simpa [Expr.inst, Expr.inst_lift_self, Expr.instVar, Expr.liftN_zero] using ha
            exact Derives.defeqDF hm2_t2_eq
              (ha'.trans (Derives.defeqDF hm2_z_t2 (hMod.natRecZero_derives hl₂ hm₂ hz₂ hs₂)))
          refine ((GenLR t quotOn hMod.closed U Γ₀).whr hred₁ hder₁ hred₂ hder₂).2 ?_
          have hLR_z_t1 : (GenLR t quotOn hMod.closed U Γ₀).DefEq (.const natZeroName []) t₁ (.const natName [])
              (WShape.zero (n := kt')) WShape.nat :=
            ⟨.rfl, .same, .rfl, rt₁, hMod.natZero_typed, dt₁⟩
          obtain ⟨nm, um, hum_ge, hum_ty, hTy_z_t1⟩ :=
            motive_ty WShape.HasType.zero_nat dt₁.symm hLR_z_t1 happ_nbot
          have ha2_le : a₂.T ≤ TShape.app p₁.T (WShape.zero (n := kt')).T := by
            cases ha₂ with
            | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
            | app hbf hba hle_app =>
              have hbf' : _ ≤ p₁.T := LE_InterpGen.bvar_iff.1 hbf
              have hba' : _ ≤ TShape.zero := LE_InterpGen.natZero_le hba
              have hzeqv : TShape.zero ≤ (WShape.zero (n := kt')).T := by
                refine (TShape.LE.def (Nat.succ_le_succ (Nat.zero_le kt')) (Nat.le_refl _)).2 ?_
                dsimp only [TShape.zero, WShape.T]; rw [WShape.lift_zero, WShape.lift_self]; exact WShape.le_refl _
              exact TShape.le_trans hle_app (TShape.app_mono hbf' (TShape.le_trans hba' hzeqv))
          exact transport_defeq hp₂ hout_ht hum_ty (TShape.le_trans hout_le hle_z)
            (TShape.le_trans ha2_le hum_ge) (TShape.le_trans ha_out_le hum_ge) hTy_z_t1 hLR_z
        · exact absurd (TShape.le_trans h0 hts) (TShape.zero_le_succ_false pt'.T)
  | @succ t_s k_t a_ih out_s hsk _ hle_s ih =>
    intro kt ko t₁ t₂ pt out a_out hpt ht hLR_t hts hout_le hout_ht ha_out_le
    by_cases hout_b : out = WShape.bot
    · subst hout_b; exact (GenLR t quotOn hMod.closed U Γ₀).bot hout_ht.isType
    · have haout_nbot : ¬ a_out.T ≤ TShape.bot := fun hb =>
        hout_b (WShape.HasType.bot_r ((TShape.le_bot.1 hb) ▸ hout_ht))
      have happ_nbot : ¬ TShape.app p₁.T pt.T ≤ TShape.bot :=
        fun hb => haout_nbot (TShape.le_trans ha_out_le hb)
      cases kt with
      | zero =>
        have hptb : pt = WShape.bot := WShape.HasType.nat_cases_zero hpt
        subst hptb
        have hb : TShape.succ k_t ≤ TShape.bot :=
          TShape.le_trans (TShape.le_trans hsk hts) (TShape.le_bot.2 rfl)
        have : WShape.succ k_t.2 = WShape.bot := TShape.le_bot.1 hb
        cases congrArg Subtype.val this
      | succ kt' =>
        rcases WShape.HasType.nat_cases hpt with rfl | rfl | ⟨pt', rfl, hpt'⟩
        · have hb : TShape.succ k_t ≤ TShape.bot :=
            TShape.le_trans (TShape.le_trans hsk hts) (TShape.le_bot.2 rfl)
          have : WShape.succ k_t.2 = WShape.bot := TShape.le_bot.1 hb
          cases congrArg Subtype.val this
        · exact absurd (TShape.le_trans (TShape.le_trans hsk hts) WShape.zero_T_le_zero)
            (TShape.succ_le_zero_false _)
        · have hkt_le : k_t ≤ pt'.T := TShape.succ_le_succ_iff.1 (TShape.le_trans hsk hts)
          obtain ⟨_, _, M', N', rt₁, rt₂, dt₁, dt₂, dMN, hLR_MN⟩ := hLR_t
          have hred₁ : QuotWHRedS quotOn Γ₀
              (.app (.app (.app (.app (.const natRecName [l₁]) m₁) z₁) s₁) t₁)
              (.app (.app s₁ M') (.app (.app (.app (.app (.const natRecName [l₁]) m₁) z₁) s₁) M')) :=
            (QuotWHRedS.recMajor rt₁).tail .recSucc
          have hred₂ : QuotWHRedS quotOn Γ₀
              (.app (.app (.app (.app (.const natRecName [l₂]) m₂) z₂) s₂) t₂)
              (.app (.app s₂ N') (.app (.app (.app (.app (.const natRecName [l₂]) m₂) z₂) s₂) N')) :=
            (QuotWHRedS.recMajor rt₂).tail .recSucc
          have hrec1_base : Der t U Γ₀
              (.app (.app (.app (.const natRecName [l₁]) m₁) z₁) s₁)
              (.app (.app (.app (.const natRecName [l₁]) m₁) z₁) s₁)
              (.forallE (.const natName []) (.app m₁.lift (.bvar 0))) := by
            have hr := hMod.natRec_typed (U := U) (Γ := Γ₀) hl₁
            have hr1 := Derives.appDF hr hm₁
            have hr2 := Derives.appDF hr1 (by simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.liftN_zero] using hz₁)
            simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
              Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero, Expr.inst_liftN_gap,
              Expr.liftN_liftN_merge] using
              Derives.appDF hr2 (by
                simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
                  Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero, Expr.inst_liftN_gap,
                  Expr.liftN_liftN_merge] using hs₁)
          have hrec2_base : Der t U Γ₀
              (.app (.app (.app (.const natRecName [l₂]) m₂) z₂) s₂)
              (.app (.app (.app (.const natRecName [l₂]) m₂) z₂) s₂)
              (.forallE (.const natName []) (.app m₂.lift (.bvar 0))) := by
            have hr := hMod.natRec_typed (U := U) (Γ := Γ₀) hl₂
            have hr1 := Derives.appDF hr hm₂
            have hr2 := Derives.appDF hr1 (by simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.liftN_zero] using hz₂)
            simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
              Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero, Expr.inst_liftN_gap,
              Expr.liftN_liftN_merge] using
              Derives.appDF hr2 (by
                simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
                  Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero, Expr.inst_liftN_gap,
                  Expr.liftN_liftN_merge] using hs₂)
          have hm1_sm_t1 : Der t U Γ₀ (.app m₁ (.app (.const natSuccName []) M')) (.app m₁ t₁) (.sort l₁) := by
            simpa [Expr.inst] using Derives.appDF hm₁ dt₁.symm
          have hder₁ : Der t U Γ₀
              (.app (.app (.app (.app (.const natRecName [l₁]) m₁) z₁) s₁) t₁)
              (.app (.app s₁ M') (.app (.app (.app (.app (.const natRecName [l₁]) m₁) z₁) s₁) M'))
              (.app m₁ t₁) := by
            have ha := Derives.appDF hrec1_base dt₁
            have ha' : Der t U Γ₀
                (.app (.app (.app (.app (.const natRecName [l₁]) m₁) z₁) s₁) t₁)
                (.app (.app (.app (.app (.const natRecName [l₁]) m₁) z₁) s₁) (.app (.const natSuccName []) M'))
                (.app m₁ t₁) := by
              simpa [Expr.inst, Expr.inst_lift_self, Expr.instVar, Expr.liftN_zero] using ha
            exact ha'.trans (Derives.defeqDF hm1_sm_t1 (hMod.natRecSucc_derives hl₁ hm₁ hz₁ hs₁ dMN.left))
          have hm2_t2_eq : Der t U Γ₀ (.app m₂ t₂) (.app m₁ t₁) (.sort l₁) := by
            simpa [Expr.inst] using Derives.appDF hm.symm ht.symm
          have hm2_sn_t2 : Der t U Γ₀ (.app m₂ (.app (.const natSuccName []) N')) (.app m₂ t₂) (.sort l₂) := by
            simpa [Expr.inst] using Derives.appDF hm₂ dt₂.symm
          have hder₂ : Der t U Γ₀
              (.app (.app (.app (.app (.const natRecName [l₂]) m₂) z₂) s₂) t₂)
              (.app (.app s₂ N') (.app (.app (.app (.app (.const natRecName [l₂]) m₂) z₂) s₂) N'))
              (.app m₁ t₁) := by
            have ha := Derives.appDF hrec2_base dt₂
            have ha' : Der t U Γ₀
                (.app (.app (.app (.app (.const natRecName [l₂]) m₂) z₂) s₂) t₂)
                (.app (.app (.app (.app (.const natRecName [l₂]) m₂) z₂) s₂) (.app (.const natSuccName []) N'))
                (.app m₂ t₂) := by
              simpa [Expr.inst, Expr.inst_lift_self, Expr.instVar, Expr.liftN_zero] using ha
            exact Derives.defeqDF hm2_t2_eq
              (ha'.trans (Derives.defeqDF hm2_sn_t2 (hMod.natRecSucc_derives hl₂ hm₂ hz₂ hs₂ dMN.right)))
          refine ((GenLR t quotOn hMod.closed U Γ₀).whr hred₁ hder₁ hred₂ hder₂).2 ?_
          -- Unpack `p₃ : a₃` (must be non-bot since `out ≠ bot` and `out.T ≤ app (app p₃.T k_t) a_ih`)
          have hout_s_le : out.T ≤ TShape.app (TShape.app p₃.T k_t) a_ih :=
            TShape.le_trans hout_le hle_s
          have hp3_nbot : p₃ ≠ WShape.bot := by
            intro hb; apply hout_b
            have h1 : TShape.app (WShape.bot (n := n₃)).T k_t ≤ TShape.bot := by
              have h := TShape.app_mono (TShape.le_bot.2 rfl : (WShape.bot (n := n₃)).T ≤ TShape.bot) (TShape.le_refl k_t)
              rwa [TShape.app_bot_l] at h
            have h2 := TShape.app_mono h1 (TShape.le_refl a_ih)
            rw [TShape.app_bot_l] at h2
            exact TShape.le_bot.1 (TShape.le_trans (hb ▸ hout_s_le) h2)
          cases n₃ with
          | zero =>
            have : a₃ = WShape.bot := LE_InterpGen.forallE_shape_cases0 ha₃
            subst this; exact absurd (WShape.HasType.bot_r hp₃) hp3_nbot
          | succ n₃' =>
            have ha3_nbot : a₃ ≠ WShape.bot := fun hb => hp3_nbot (WShape.HasType.bot_r (hb ▸ hp₃))
            rcases LE_InterpGen.forallE_shape_casesS ha₃ hp₃.isType with rfl | ⟨d₃, f₃, rfl, htpi3⟩
            · exact absurd rfl ha3_nbot
            · rcases WShape.HasType.forallE_inv hp₃ with rfl | ⟨gs, hnz_s, rfl, htm_s⟩
              · exact absurd rfl hp3_nbot
              · obtain ⟨A₁, A₂, _, _, rA, _, _, _, _, _, hLam_s⟩ := GenLRS.defEq_lam_forallE_inv (hnz := hnz_s) hLR_s
                have hEq := QuotWHNF.forallE.whRedS rA
                injection hEq with hA1eq hA2eq; subst hA1eq; subst hA2eq
                have hd3_nat : d₃ ≤ WShape.nat := by
                  have h := (TShape.LE.def (Nat.le_refl n₃') (Nat.zero_le n₃')).1
                    (LE_InterpGen.natConst_le (LE_InterpGen.forallE_inv ha₃).1)
                  dsimp only [WShape.T, TShape.nat] at h; rwa [WShape.lift_self, WShape.lift_nat] at h
                have hlam_s_eq : WShape.lam' gs = WShape.lam gs hnz_s := by
                  unfold WShape.lam'; simp [hnz_s]
                obtain ⟨qn, hqn_le, hqn_d, hgs_app_le⟩ := WShape.HasDom.elim_T htm_s.2.1 k_t
                rw [hlam_s_eq] at hgs_app_le
                have hLR_qn : (GenLR t quotOn hMod.closed U Γ₀).DefEq M' N' (.const natName []) qn d₃ :=
                  GenLR.defEq_nat_restrict hMod hpt' hqn_d hd3_nat (TShape.le_trans hqn_le hkt_le) hLR_MN
                have hLR_sM : (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app s₁ M') (.app s₂ N')
                    (.forallE (.app m₁ M') (.app m₁.lift (.app (.const natSuccName []) M'.lift)))
                    (gs.app qn) (f₃.app qn) := by
                  have h1 := (hLam_s.1 hqn_d dMN hLR_qn).1
                  have h2 := hLam_s.2 hqn_d dMN.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_qn))
                  -- Wait: `(hLam_s.2 hqn_d dMN.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_qn))` gives `s₁ M' ≡ s₂ M'`,
                  -- and `(hLam_s.1 hqn_d dMN hLR_qn).2` gives `s₂ M' ≡ s₂ N'` at `A₂.inst M'`!
                  have h12 := (GenLR t quotOn hMod.closed U Γ₀).trans
                    (hLam_s.2 hqn_d dMN.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_qn))
                    (hLam_s.1 hqn_d dMN hLR_qn).2
                  simpa [Expr.inst, Expr.inst_lift_self, Expr.lift, Expr.liftN, Expr.liftN_bvar,
                    Expr.inst_liftN_gap, Expr.liftN_liftN_merge, Expr.instVar, Expr.liftN_zero] using h12
                -- Now unpack `gs.app qn : f₃.app qn` (must be non-bot since `out ≠ bot`)
                have hout_sn_le : out.T ≤ TShape.app (gs.app qn).T a_ih :=
                  TShape.le_trans hout_s_le (TShape.app_mono hgs_app_le (TShape.le_refl a_ih))
                have hgsqn_ht : (gs.app qn).HasType (f₃.app qn) := WShape.HasTypeLam.app htm_s qn
                have hgsqn_nbot : gs.app qn ≠ WShape.bot := by
                  intro hb; apply hout_b
                  have h2 := TShape.app_mono (TShape.le_bot.2 rfl : (WShape.bot (n := n₃')).T ≤ TShape.bot) (TShape.le_refl a_ih)
                  rw [TShape.app_bot_l] at h2
                  exact TShape.le_bot.1 (TShape.le_trans (hb ▸ hout_sn_le) h2)
                have hf3_le : LE_Interp0 (((Valuation.nil.push p₁.T).push p₂.T).push qn.T) (f₃.app qn).T
                    (.forallE (.app (.bvar 2) (.bvar 0))
                      (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))) :=
                  (LE_InterpGen.forallE_inv' ha₃).2 qn
                cases n₃' with
                | zero =>
                  have : f₃.app qn = WShape.bot := LE_InterpGen.forallE_shape_cases0 hf3_le
                  rw [this] at hgsqn_ht
                  exact absurd (WShape.HasType.bot_r hgsqn_ht) hgsqn_nbot
                | succ n₃'' =>
                  have hf3_nbot : f₃.app qn ≠ WShape.bot := fun hb => hgsqn_nbot (WShape.HasType.bot_r (hb ▸ hgsqn_ht))
                  generalize hf3_eq : f₃.app qn = a3_in at hgsqn_ht hf3_le hLR_sM hf3_nbot
                  generalize hgs_eq : gs.app qn = p3_in at hgsqn_ht hout_sn_le hLR_sM hgsqn_nbot
                  rcases LE_InterpGen.forallE_shape_casesS hf3_le hgsqn_ht.isType with rfl | ⟨d_ih, f_ret, rfl, htpi_ih⟩
                  · exact absurd rfl hf3_nbot
                  · rcases WShape.HasType.forallE_inv hgsqn_ht with rfl | ⟨gsn, hnz_sn, rfl, htm_sn⟩
                    · exact absurd rfl hgsqn_nbot
                    · obtain ⟨B₁, B₂, _, _, rB, _, _, _, _, _, hLam_sn⟩ := GenLRS.defEq_lam_forallE_inv (hnz := hnz_sn) hLR_sM
                      have hEqB := QuotWHNF.forallE.whRedS rB
                      injection hEqB with hB1eq hB2eq; subst hB1eq; subst hB2eq
                      have hlam_sn_eq : WShape.lam' gsn = WShape.lam gsn hnz_sn := by
                        unfold WShape.lam'; simp [hnz_sn]
                      obtain ⟨q_ih, hqih_le, hqih_d, hgsn_app_le⟩ := WShape.HasDom.elim_T htm_sn.2.1 a_ih
                      rw [hlam_sn_eq] at hgsn_app_le
                      -- Check `d_ih.T ≤ TShape.app p₁.T pt'.T` for the inductive call on `M', N'`!
                      have hdih_le : d_ih.T ≤ TShape.app p₁.T pt'.T := by
                        have h := (LE_InterpGen.forallE_inv hf3_le).1
                        cases h with
                        | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
                        | app hbf hba hle_app =>
                          have hbf' : _ ≤ p₁.T := LE_InterpGen.bvar_iff.1 hbf
                          have hba' : _ ≤ qn.T := LE_InterpGen.bvar_iff.1 hba
                          exact TShape.le_trans hle_app
                            (TShape.app_mono hbf' (TShape.le_trans hba' (TShape.le_trans hqn_le hkt_le)))
                      have hLR_recM := ih hpt' dMN hLR_MN hkt_le hqih_le hqih_d hdih_le
                      -- Derive `Der (Nat.rec.{l₁} m₁ z₁ s₁ M') (Nat.rec.{l₂} m₂ z₂ s₂ N') (m₁ M')`
                      have hder_recM : Der t U Γ₀
                          (.app (.app (.app (.app (.const natRecName [l₁]) m₁) z₁) s₁) M')
                          (.app (.app (.app (.app (.const natRecName [l₂]) m₂) z₂) s₂) N')
                          (.app m₁ M') := by
                        have hr_eq : Der t U Γ₀ (.const natRecName [l₁]) (.const natRecName [l₂])
                            (natRecType.instL [l₁]) := by
                          have h := Derives.constDF (t := t) (U := U) (safety := .safe) (Γ := Γ₀)
                            hMod.lookup_rec (by decide)
                            (by rw [natRecInfo_type_eq]; simp [natRecType, Expr.LevelWF, VLevel.WF]; decide)
                            (by intro u hu; cases hu with | head => exact hl₁ | tail _ h' => cases h')
                            (by intro u hu; cases hu with | head => exact hl₂ | tail _ h' => cases h')
                            rfl (List.Forall₂.cons hl_eq List.Forall₂.nil)
                          rwa [natRecInfo_type_eq] at h
                        have h1 := Derives.appDF hr_eq hm
                        have h2 := Derives.appDF h1 (by simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.liftN_zero] using hz)
                        have h3 := Derives.appDF h2 (by
                          simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
                            Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero, Expr.inst_liftN_gap,
                            Expr.liftN_liftN_merge] using hs)
                        simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
                          Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero, Expr.inst_liftN_gap,
                          Expr.liftN_liftN_merge, Expr.inst_lift_self] using Derives.appDF h3 dMN
                      -- Apply `hLam_sn` to `Nat.rec m₁ z₁ s₁ M' ≡ Nat.rec m₂ z₂ s₂ N'` at `q_ih : d_ih`!
                      have hLR_step : (GenLR t quotOn hMod.closed U Γ₀).DefEq
                          (.app (.app s₁ M') (.app (.app (.app (.app (.const natRecName [l₁]) m₁) z₁) s₁) M'))
                          (.app (.app s₂ N') (.app (.app (.app (.app (.const natRecName [l₂]) m₂) z₂) s₂) N'))
                          (.app m₁ (.app (.const natSuccName []) M'))
                          (gsn.app q_ih) (f_ret.app q_ih) := by
                        have h12 := (GenLR t quotOn hMod.closed U Γ₀).trans
                          (hLam_sn.2 hqih_d hder_recM.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_recM))
                          (hLam_sn.1 hqih_d hder_recM hLR_recM).2
                        simpa [Expr.inst, Expr.inst_lift_self] using h12
                      -- Transport from `(m₁ (succ M'), gsn.app q_ih, f_ret.app q_ih)` to `(m₁ t₁, out, a_out)`!
                      have hLR_sm_t1 : (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app (.const natSuccName []) M') t₁ (.const natName [])
                          (WShape.succ pt') WShape.nat :=
                        ⟨.rfl, .same, M', M', .rfl, rt₁,
                          by simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed dMN.left,
                          dt₁, dMN.left, (GenLR t quotOn hMod.closed U Γ₀).left hLR_MN⟩
                      obtain ⟨nm, um, hum_ge, hum_ty, hTy_sm_t1⟩ :=
                        motive_ty (WShape.HasType.succ_nat.2 hpt') dt₁.symm hLR_sm_t1 happ_nbot
                      have hfret_le : (f_ret.app q_ih).T ≤ TShape.app p₁.T (WShape.succ pt').T := by
                        have h := (LE_InterpGen.forallE_inv' hf3_le).2 q_ih
                        cases h with
                        | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
                        | app hbf hba hle_app =>
                          have hbf' : _ ≤ p₁.T := LE_InterpGen.bvar_iff.1 hbf
                          rcases LE_InterpGen.natSucc_app_inv hba with hbb | ⟨r, hr, hrs⟩
                          · exact TShape.le_trans hle_app
                              (TShape.app_mono hbf' (TShape.le_trans hbb (TShape.bot_le _)))
                          · have hr' : r ≤ qn.T := LE_InterpGen.bvar_iff.1 hr
                            exact TShape.le_trans hle_app
                              (TShape.app_mono hbf' (TShape.le_trans hrs
                                (TShape.succ_le_succ_iff.2 (TShape.le_trans hr' (TShape.le_trans hqn_le hkt_le)))))
                      exact transport_defeq (WShape.HasTypeLam.app htm_sn q_ih) hout_ht hum_ty
                        (TShape.le_trans hout_sn_le hgsn_app_le)
                        (TShape.le_trans hfret_le hum_ge)
                        (TShape.le_trans ha_out_le hum_ge)
                        hTy_sm_t1 hLR_step

omit hMod in
/-- Standalone motive type extraction at an arbitrary shape `c : type` with `c.T ≤ app p₁.T pt.T`. -/
theorem GenLR.motive_ty_of_defEq (hMod : HasNatModel Const quotOn t) {U n₁ kt nc : Nat} {Γ₀ : List LocalDecl}
    {l₁ : VLevel} {m₁ m₂ x y : Expr}
    {p₁ a₁ : WShape n₁} {pt : WShape kt} {c : WShape nc}
    (hp₁ : p₁.HasType a₁)
    (ha₁ : LE_Interp0 Valuation.nil a₁.T (.forallE (.const natName []) (.sort l₁)))
    (hLR_m : (GenLR t quotOn hMod.closed U Γ₀).DefEq m₁ m₂ (.forallE (.const natName []) (.sort l₁)) p₁ a₁)
    (hpt : pt.HasType WShape.nat)
    (hxy : Der t U Γ₀ x y (.const natName []))
    (hLR_xy : (GenLR t quotOn hMod.closed U Γ₀).DefEq x y (.const natName []) pt WShape.nat)
    (hc : c.HasType WShape.type) (hc_le : c.T ≤ TShape.app p₁.T pt.T) :
    (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (.app m₁ x) (.app m₁ y) c ∧
    (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (.app m₂ x) (.app m₂ y) c ∧
    (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (.app m₁ x) (.app m₂ x) c := by
  by_cases hcb : c = WShape.bot
  · subst hcb; cases nc <;> exact ⟨trivial, trivial, trivial⟩
  · have hnbot : ¬ TShape.app p₁.T pt.T ≤ TShape.bot := fun hb =>
      hcb (TShape.le_bot.1 (TShape.le_trans hc_le hb))
    have hp1_nbot : p₁ ≠ WShape.bot := by
      intro hb; apply hnbot; subst hb
      have h := TShape.app_mono (TShape.le_bot.2 rfl : (WShape.bot (n := n₁)).T ≤ TShape.bot) (TShape.le_refl pt.T)
      rwa [TShape.app_bot_l] at h
    cases n₁ with
    | zero =>
      have : a₁ = WShape.bot := LE_InterpGen.forallE_shape_cases0 ha₁
      subst this; exact absurd (WShape.HasType.bot_r hp₁) hp1_nbot
    | succ k₁ =>
      have ha1_nbot : a₁ ≠ WShape.bot := fun hb => hp1_nbot (WShape.HasType.bot_r (hb ▸ hp₁))
      rcases LE_InterpGen.forallE_shape_casesS ha₁ hp₁.isType with rfl | ⟨dm, fm, rfl, _⟩
      · exact absurd rfl ha1_nbot
      · rcases WShape.HasType.forallE_inv hp₁ with rfl | ⟨gm, hnz_m, rfl, htm_m⟩
        · exact absurd rfl hp1_nbot
        · obtain ⟨A₁, A₂, _, _, rA, _, _, _, _, _, hLam_m⟩ := GenLRS.defEq_lam_forallE_inv (hnz := hnz_m) hLR_m
          have hEq := QuotWHNF.forallE.whRedS rA
          injection hEq with hA1eq hA2eq; subst hA1eq; subst hA2eq
          have hdm_nat : dm ≤ WShape.nat := by
            have h := (TShape.LE.def (Nat.le_refl k₁) (Nat.zero_le k₁)).1
              (LE_InterpGen.natConst_le (LE_InterpGen.forallE_inv ha₁).1)
            dsimp only [WShape.T, TShape.nat] at h; rwa [WShape.lift_self, WShape.lift_nat] at h
          have hlam'_eq : WShape.lam' gm = WShape.lam gm hnz_m := by
            unfold WShape.lam'; simp [hnz_m]
          obtain ⟨qt, hqt_le, hqt_d, happ_le⟩ := WShape.HasDom.elim_T htm_m.2.1 pt.T
          rw [hlam'_eq] at happ_le
          have hLR_qt : (GenLR t quotOn hMod.closed U Γ₀).DefEq x y (.const natName []) qt dm :=
            GenLR.defEq_nat_restrict hMod hpt hqt_d hdm_nat hqt_le hLR_xy
          have hfm_le : LE_Interp0 (Valuation.nil.push qt.T) (fm.app qt).T (.sort l₁) :=
            (LE_InterpGen.forallE_inv' ha₁).2 qt
          let K := max nc k₁
          have hnc : nc ≤ K := Nat.le_max_left nc k₁
          have hk1 : k₁ ≤ K := Nat.le_max_right nc k₁
          have hgt_K : ((gm.app qt).lift K hk1).HasType ((fm.app qt).lift K hk1) :=
            (WShape.HasType.lift_iff hk1).2 (WShape.HasTypeLam.app htm_m qt)
          have hfm_sort : (fm.app qt).lift K hk1 ≤ WShape.sort (vlevelNonZero l₁) := by
            have h := (TShape.LE.def (Nat.le_refl K) (Nat.zero_le K)).1
              (TShape.le_trans (TShape.lift_eqv hk1).2 (LE_InterpGen.sort_le hfm_le))
            dsimp only [WShape.T, TShape.sort] at h
            rwa [WShape.lift_self, WShape.lift_sort] at h
          have hc_le_K : c.T ≤ ((gm.app qt).lift K hk1).T :=
            TShape.le_trans (TShape.le_trans hc_le happ_le) (TShape.lift_eqv hk1).1
          have h12 : (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app m₁ x) (.app m₁ y) (.sort l₁) (gm.app qt) (fm.app qt) ∧
              (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app m₂ x) (.app m₂ y) (.sort l₁) (gm.app qt) (fm.app qt) := by
            simpa [Expr.inst] using hLam_m.1 hqt_d hxy hLR_qt
          have h3 : (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app m₁ x) (.app m₂ x) (.sort l₁) (gm.app qt) (fm.app qt) := by
            simpa [Expr.inst] using hLam_m.2 hqt_d hxy.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_qt)
          refine ⟨?_, ?_, ?_⟩
          · exact GenLR.toValTy_le hMod.closed hnc hc_le_K hc hfm_sort hgt_K
              ((GenLR.DefEq.lift hMod.closed hk1 (WShape.HasTypeLam.app htm_m qt)).2 h12.1)
          · exact GenLR.toValTy_le hMod.closed hnc hc_le_K hc hfm_sort hgt_K
              ((GenLR.DefEq.lift hMod.closed hk1 (WShape.HasTypeLam.app htm_m qt)).2 h12.2)
          · exact GenLR.toValTy_le hMod.closed hnc hc_le_K hc hfm_sort hgt_K
              ((GenLR.DefEq.lift hMod.closed hk1 (WShape.HasTypeLam.app htm_m qt)).2 h3)

/-- Helper: `TyDefEq` for `Nat → Nat`. -/
theorem GenLR.tyDefEq_natSuccType {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation} {a : WShape n}
    (ha : LE_InterpWith Const ρ a.T (.forallE (.const natName []) (.const natName [])))
    (hta : a.HasType WShape.type) :
    (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (.forallE (.const natName []) (.const natName []))
      (.forallE (.const natName []) (.const natName [])) a :=
  GenLR.tyDefEq_forallE hMod.nat_const_typed hMod.nat_const_typed hMod.nat_const_typed hMod.nat_const_typed .same .same ha hta
    (fun hd _ => GenLR.tyDefEq_nat hd)
    (fun _ _ _ _ hc _ =>
      let h := GenLR.tyDefEq_nat (U := U) (Γ₀ := Γ₀) hc
      ⟨h, h, h⟩)

/-- Helper: `TyDefEq` for `Nat → Sort l`. -/
theorem GenLR.tyDefEq_motiveType {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    {l : VLevel} {a : WShape n} (hl : l.WF U)
    (ha : LE_InterpWith Const ρ a.T (.forallE (.const natName []) (.sort l)))
    (hta : a.HasType WShape.type) :
    (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (.forallE (.const natName []) (.sort l))
      (.forallE (.const natName []) (.sort l)) a :=
  GenLR.tyDefEq_forallE hMod.nat_const_typed (Derives.sortDF hl hl rfl)
    hMod.nat_const_typed (Derives.sortDF hl hl rfl) .same .same ha hta
    (fun hd _ => GenLR.tyDefEq_nat hd)
    (fun _ _ _ _ hc htc =>
      let h := GenLR.tyDefEq_sort (U := U) (Γ₀ := Γ₀) rfl hc htc
      ⟨h, h, h⟩)

/-- Helper: `TyDefEq` for the step-case type `∀ n : Nat, m n → m (succ n)`. -/
theorem GenLR.tyDefEq_stepType {U n₁ n : Nat} {Γ₀ : List LocalDecl}
    {l : VLevel} {m₁ m₂ : Expr} {p₁ a₁ : WShape n₁} {a : WShape n} {ρ : Valuation}
    (hp₁ : p₁.HasType a₁)
    (ha₁ : LE_Interp0 Valuation.nil a₁.T (.forallE (.const natName []) (.sort l)))
    (hm : Der t U Γ₀ m₁ m₂ (.forallE (.const natName []) (.sort l)))
    (hLR_m : (GenLR t quotOn hMod.closed U Γ₀).DefEq m₁ m₂ (.forallE (.const natName []) (.sort l)) p₁ a₁)
    (ha : LE_InterpWith Const (ρ.push p₁.T) a.T
      (.forallE (.const natName [])
        (.forallE (.app (.bvar 1) (.bvar 0))
          (.app (.bvar 2) (.app (.const natSuccName []) (.bvar 1))))))
    (hta : a.HasType WShape.type) :
    (GenLR t quotOn hMod.closed U Γ₀).TyDefEq
      (.forallE (.const natName [])
        (.forallE (.app m₁.lift (.bvar 0))
          (.app m₁.lift.lift (.app (.const natSuccName []) (.bvar 1)))))
      (.forallE (.const natName [])
        (.forallE (.app m₂.lift (.bvar 0))
          (.app m₂.lift.lift (.app (.const natSuccName []) (.bvar 1))))) a := by
  have form : ∀ {m : Expr}, Der t U Γ₀ m m (.forallE (.const natName []) (.sort l)) →
      Der t U (.cdecl (.const natName []) :: Γ₀)
        (.forallE (.app m.lift (.bvar 0))
          (.app m.lift.lift (.app (.const natSuccName []) (.bvar 1))))
        (.forallE (.app m.lift (.bvar 0))
          (.app m.lift.lift (.app (.const natSuccName []) (.bvar 1))))
        (.sort (.imax l l)) := by
    intro m hm0
    have hm1 : Der t U (.cdecl (.const natName []) :: Γ₀) m.lift m.lift
        (.forallE (.const natName []) (.sort l)) := by
      simpa [Expr.lift, Expr.liftN] using hm0.weak hMod.closed (.cdecl (.const natName []))
    have hn0 : Der t U (.cdecl (.const natName []) :: Γ₀) (.bvar 0) (.bvar 0) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl (.const natName []) :: Γ₀) .zeroC)
    have hmn : Der t U (.cdecl (.const natName []) :: Γ₀)
        (.app m.lift (.bvar 0)) (.app m.lift (.bvar 0)) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm1 hn0
    let Γ2 := .cdecl (.app m.lift (.bvar 0)) :: .cdecl (.const natName []) :: Γ₀
    have hm2 : Der t U Γ2 m.lift.lift m.lift.lift (.forallE (.const natName []) (.sort l)) := by
      simpa [Expr.lift, Expr.liftN] using hm1.weak hMod.closed (.cdecl (.app m.lift (.bvar 0)))
    have hn1 : Der t U Γ2 (.bvar 1) (.bvar 1) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
    have hsn1 : Der t U Γ2 (.app (.const natSuccName []) (.bvar 1))
        (.app (.const natSuccName []) (.bvar 1)) (.const natName []) := by
      simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hn1
    have hmsn : Der t U Γ2 (.app m.lift.lift (.app (.const natSuccName []) (.bvar 1)))
        (.app m.lift.lift (.app (.const natSuccName []) (.bvar 1))) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm2 hsn1
    exact Derives.forallEDF hmn hmsn
  have pB : Path t U (.cdecl (.const natName []) :: Γ₀)
      (.forallE (.app m₁.lift (.bvar 0))
        (.app m₁.lift.lift (.app (.const natSuccName []) (.bvar 1))))
      (.forallE (.app m₂.lift (.bvar 0))
        (.app m₂.lift.lift (.app (.const natSuccName []) (.bvar 1)))) := by
    have hm12_1 : Der t U (.cdecl (.const natName []) :: Γ₀) m₁.lift m₂.lift
        (.forallE (.const natName []) (.sort l)) := by
      simpa [Expr.lift, Expr.liftN] using hm.weak hMod.closed (.cdecl (.const natName []))
    have hn0 : Der t U (.cdecl (.const natName []) :: Γ₀) (.bvar 0) (.bvar 0) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl (.const natName []) :: Γ₀) .zeroC)
    have hmn_eq : Der t U (.cdecl (.const natName []) :: Γ₀)
        (.app m₁.lift (.bvar 0)) (.app m₂.lift (.bvar 0)) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm12_1 hn0
    let Γ2 := .cdecl (.app m₁.lift (.bvar 0)) :: .cdecl (.const natName []) :: Γ₀
    have hm12_2 : Der t U Γ2 m₁.lift.lift m₂.lift.lift (.forallE (.const natName []) (.sort l)) := by
      simpa [Expr.lift, Expr.liftN] using hm12_1.weak hMod.closed (.cdecl (.app m₁.lift (.bvar 0)))
    have hn1 : Der t U Γ2 (.bvar 1) (.bvar 1) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
    have hsn1 : Der t U Γ2 (.app (.const natSuccName []) (.bvar 1))
        (.app (.const natSuccName []) (.bvar 1)) (.const natName []) := by
      simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hn1
    have hmsn_eq : Der t U Γ2 (.app m₁.lift.lift (.app (.const natSuccName []) (.bvar 1)))
        (.app m₂.lift.lift (.app (.const natSuccName []) (.bvar 1))) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm12_2 hsn1
    exact TypePath.one (Derives.forallEDF hmn_eq hmsn_eq)
  refine GenLR.tyDefEq_forallE hMod.nat_const_typed (form hm.left) hMod.nat_const_typed (form hm.right)
    .same pB ha hta (fun hd _ => GenLR.tyDefEq_nat hd) ?_
  intro k d p c x y hd hp hxy hLR hc htc
  have hd_nat : d ≤ WShape.nat := by
    have h := (TShape.LE.def (Nat.le_refl k) (Nat.zero_le k)).1 (hMod.natConst_le hd)
    dsimp only [WShape.T, TShape.nat] at h; rwa [WShape.lift_self, WShape.lift_nat] at h
  have hp_nat : p.HasType WShape.nat := WShape.HasType.mono_r hd_nat WShape.HasType.nat_type hp
  have hLR_nat : (GenLR t quotOn hMod.closed U Γ₀).DefEq x y (.const natName []) p WShape.nat :=
    (GenLR t quotOn hMod.closed U Γ₀).mono_r_1 hd_nat hp hp_nat ((GenLR t quotOn hMod.closed U Γ₀).nat_iff_ty.2 ⟨.rfl, .rfl, .same, .same⟩) hLR
  have inner : ∀ {ma mb : Expr} {xa xb : Expr},
      Der t U Γ₀ ma mb (.forallE (.const natName []) (.sort l)) →
      (GenLR t quotOn hMod.closed U Γ₀).DefEq ma mb (.forallE (.const natName []) (.sort l)) p₁ a₁ →
      Der t U Γ₀ xa xb (.const natName []) →
      (GenLR t quotOn hMod.closed U Γ₀).DefEq xa xb (.const natName []) p WShape.nat →
      (GenLR t quotOn hMod.closed U Γ₀).TyDefEq
        (.forallE (.app ma xa) (.app ma.lift (.app (.const natSuccName []) xa.lift)))
        (.forallE (.app mb xb) (.app mb.lift (.app (.const natSuccName []) xb.lift))) c := by
    intro ma mb xa xb hma hLR_ma hxa hLR_xa
    have hdom_a : Der t U Γ₀ (.app ma xa) (.app ma xa) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hma.left hxa.left
    have hdom_b : Der t U Γ₀ (.app mb xb) (.app mb xb) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hma.right hxa.right
    have hdom_ab : Der t U Γ₀ (.app ma xa) (.app mb xb) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hma hxa
    have hcod_form : ∀ {m0 x0 : Expr},
        Der t U Γ₀ m0 m0 (.forallE (.const natName []) (.sort l)) →
        Der t U Γ₀ x0 x0 (.const natName []) →
        Der t U (.cdecl (.app m0 x0) :: Γ₀)
          (.app m0.lift (.app (.const natSuccName []) x0.lift))
          (.app m0.lift (.app (.const natSuccName []) x0.lift)) (.sort l) := by
      intro m0 x0 hm0 hx0
      have hm0' : Der t U (.cdecl (.app m0 x0) :: Γ₀) m0.lift m0.lift (.forallE (.const natName []) (.sort l)) := by
        simpa [Expr.lift, Expr.liftN] using hm0.weak hMod.closed (.cdecl (.app m0 x0))
      have hx0' : Der t U (.cdecl (.app m0 x0) :: Γ₀) x0.lift x0.lift (.const natName []) := by
        simpa [Expr.lift, Expr.liftN] using hx0.weak hMod.closed (.cdecl (.app m0 x0))
      have hsx : Der t U (.cdecl (.app m0 x0) :: Γ₀)
          (.app (.const natSuccName []) x0.lift) (.app (.const natSuccName []) x0.lift) (.const natName []) := by
        simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hx0'
      simpa [Expr.inst] using Derives.appDF hm0' hsx
    have hcod_eq : Path t U (.cdecl (.app ma xa) :: Γ₀)
        (.app ma.lift (.app (.const natSuccName []) xa.lift))
        (.app mb.lift (.app (.const natSuccName []) xb.lift)) := by
      have hmab' : Der t U (.cdecl (.app ma xa) :: Γ₀) ma.lift mb.lift (.forallE (.const natName []) (.sort l)) := by
        simpa [Expr.lift, Expr.liftN] using hma.weak hMod.closed (.cdecl (.app ma xa))
      have hxab' : Der t U (.cdecl (.app ma xa) :: Γ₀) xa.lift xb.lift (.const natName []) := by
        simpa [Expr.lift, Expr.liftN] using hxa.weak hMod.closed (.cdecl (.app ma xa))
      have hsx : Der t U (.cdecl (.app ma xa) :: Γ₀)
          (.app (.const natSuccName []) xa.lift) (.app (.const natSuccName []) xb.lift) (.const natName []) := by
        simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hxab'
      exact TypePath.one (by simpa [Expr.inst] using Derives.appDF hmab' hsx)
    refine GenLR.tyDefEq_forallE hdom_a (hcod_form hma.left hxa.left)
      hdom_b (hcod_form hma.right hxa.right) (TypePath.one hdom_ab) hcod_eq hc htc ?_ ?_
    · intro j d0 hd0 htd0
      have hd0_le : d0.T ≤ TShape.app p₁.T p.T := by
        cases hd0 with
        | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
        | app hf harg hle =>
          exact TShape.le_trans hle (TShape.app_mono (LE_InterpWith.bvar_iff.1 hf) (LE_InterpWith.bvar_iff.1 harg))
      have hmt := GenLR.motive_ty_of_defEq hMod hp₁ ha₁ hLR_ma hp_nat hxa hLR_xa htd0 hd0_le
      exact (GenLR t quotOn hMod.closed U Γ₀).trans_ty hmt.1 (GenLR.motive_ty_of_defEq hMod hp₁ ha₁ hLR_ma hp_nat hxa.right
        ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_xa)) htd0 hd0_le).2.2
    · intro j d0 q c0 u v _ _ _ _ hc0 htc0
      have hc0_le : c0.T ≤ TShape.app p₁.T (WShape.succ p).T := by
        cases hc0 with
        | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
        | app hf harg hle =>
          have hf' : _ ≤ p₁.T := LE_InterpWith.bvar_iff.1 hf
          rcases hMod.natSucc_app_inv harg with hbb | ⟨r, hr, hrs⟩
          · exact TShape.le_trans hle (TShape.app_mono hf' (TShape.le_trans hbb (TShape.bot_le _)))
          · exact TShape.le_trans hle (TShape.app_mono hf'
              (TShape.le_trans hrs (TShape.succ_le_succ_iff.2 (LE_InterpWith.bvar_iff.1 hr))))
      have hsxa_xb : Der t U Γ₀ (.app (.const natSuccName []) xa) (.app (.const natSuccName []) xb) (.const natName []) := by
        simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hxa
      have hLR_sxa_xb : (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app (.const natSuccName []) xa) (.app (.const natSuccName []) xb)
          (.const natName []) (WShape.succ p) WShape.nat :=
        GenLR.defEq_natSucc_app hMod hp_nat (WShape.HasType.succ_nat.2 hp_nat) (TShape.le_refl _) hxa hLR_xa
      have hmt_a := GenLR.motive_ty_of_defEq hMod hp₁ ha₁ ((GenLR t quotOn hMod.closed U Γ₀).left hLR_ma) (WShape.HasType.succ_nat.2 hp_nat)
        hsxa_xb.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_sxa_xb) htc0 hc0_le
      have hmt_b := GenLR.motive_ty_of_defEq hMod hp₁ ha₁ ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_ma)) (WShape.HasType.succ_nat.2 hp_nat)
        hsxa_xb.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_sxa_xb)) htc0 hc0_le
      have hmt_ab := GenLR.motive_ty_of_defEq hMod hp₁ ha₁ hLR_ma (WShape.HasType.succ_nat.2 hp_nat)
        hsxa_xb hLR_sxa_xb htc0 hc0_le
      have hmt_ab2 := GenLR.motive_ty_of_defEq hMod hp₁ ha₁ hLR_ma (WShape.HasType.succ_nat.2 hp_nat)
        hsxa_xb.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_sxa_xb)) htc0 hc0_le
      simp only [Expr.inst, Expr.inst_lift_self]
      exact ⟨hmt_a.1, hmt_b.1, (GenLR t quotOn hMod.closed U Γ₀).trans_ty hmt_ab.1 hmt_ab2.2.2⟩
  have hll : ∀ (e x : Expr), (e.lift.lift).inst x 1 = e.lift := fun e x => by
    rw [Expr.lift, Expr.lift, Expr.liftN_liftN_merge e 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _),
        Expr.inst_liftN_gap e x 1 0 1 (Nat.zero_le _) (by omega)]
  simp [Expr.inst, Expr.inst_lift_self, Expr.instVar, Expr.liftN_zero, hll]
  exact ⟨inner hm.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_m) hxy hLR_nat,
         inner hm.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_m)) hxy hLR_nat,
         inner hm hLR_m hxy.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_nat)⟩

private theorem liftN_two_eq (e : Expr) : e.liftN 2 = e.lift.lift :=
  (Expr.liftN_liftN_merge e 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _)).symm

private theorem liftN_three_eq (e : Expr) : e.liftN 3 = e.lift.lift.lift := by
  rw [Expr.lift, ← liftN_two_eq]
  exact (Expr.liftN_liftN_merge e 2 1 0 0 (Nat.le_refl _) (Nat.zero_le _)).symm

private theorem lift2_inst1 (e x : Expr) : (e.lift.lift).inst x 1 = e.lift := by
  rw [← liftN_two_eq]
  exact Expr.inst_liftN_gap e x 1 0 1 (Nat.zero_le _) (by omega)

private theorem lift3_inst1 (e x : Expr) : (e.lift.lift.lift).inst x 1 = e.lift.lift := by
  rw [← liftN_three_eq, ← liftN_two_eq]
  exact Expr.inst_liftN_gap e x 2 0 1 (Nat.zero_le _) (by omega)

private theorem lift3_inst2 (e x : Expr) : (e.lift.lift.lift).inst x 2 = e.lift.lift := by
  rw [← liftN_three_eq, ← liftN_two_eq]
  exact Expr.inst_liftN_gap e x 2 0 2 (Nat.zero_le _) (by omega)

private theorem liftN2_inst1 (e x : Expr) : (e.liftN 2).inst x 1 = e.lift := by
  rw [liftN_two_eq]; exact lift2_inst1 e x

private theorem liftN3_inst1 (e x : Expr) : (e.liftN 3).inst x 1 = e.lift.lift := by
  rw [liftN_three_eq]; exact lift3_inst1 e x

private theorem liftN3_inst2 (e x : Expr) : (e.liftN 3).inst x 2 = e.lift.lift := by
  rw [liftN_three_eq]; exact lift3_inst2 e x

/-- Helper: `TyDefEq` for the target telescope `∀ t : Nat, m t`. -/
theorem GenLR.tyDefEq_targetType {U n₁ n : Nat} {Γ₀ : List LocalDecl}
    {l : VLevel} {m₁ m₂ : Expr} {p₁ a₁ : WShape n₁} {a : WShape n} {ρ : Valuation}
    (hp₁ : p₁.HasType a₁)
    (ha₁ : LE_Interp0 Valuation.nil a₁.T (.forallE (.const natName []) (.sort l)))
    (hm : Der t U Γ₀ m₁ m₂ (.forallE (.const natName []) (.sort l)))
    (hLR_m : (GenLR t quotOn hMod.closed U Γ₀).DefEq m₁ m₂ (.forallE (.const natName []) (.sort l)) p₁ a₁)
    (ha : LE_InterpWith Const (ρ.push p₁.T) a.T (.forallE (.const natName []) (.app (.bvar 1) (.bvar 0))))
    (hta : a.HasType WShape.type) :
    (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (.forallE (.const natName []) (.app m₁.lift (.bvar 0)))
      (.forallE (.const natName []) (.app m₂.lift (.bvar 0))) a := by
  have hm12 : Der t U (.cdecl (.const natName []) :: Γ₀) m₁.lift m₂.lift
      (.forallE (.const natName []) (.sort l)) := by
    simpa [Expr.lift, Expr.liftN] using hm.weak hMod.closed (.cdecl (.const natName []))
  have hn0 : Der t U (.cdecl (.const natName []) :: Γ₀) (.bvar 0) (.bvar 0) (.const natName []) := by
    simpa [Expr.lift, Expr.liftN] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl (.const natName []) :: Γ₀) .zeroC)
  have hB1 : Der t U (.cdecl (.const natName []) :: Γ₀) (.app m₁.lift (.bvar 0)) (.app m₁.lift (.bvar 0)) (.sort l) := by
    simpa [Expr.inst] using Derives.appDF hm12.left hn0
  have hB2 : Der t U (.cdecl (.const natName []) :: Γ₀) (.app m₂.lift (.bvar 0)) (.app m₂.lift (.bvar 0)) (.sort l) := by
    simpa [Expr.inst] using Derives.appDF hm12.right hn0
  have hB12 : Der t U (.cdecl (.const natName []) :: Γ₀) (.app m₁.lift (.bvar 0)) (.app m₂.lift (.bvar 0)) (.sort l) := by
    simpa [Expr.inst] using Derives.appDF hm12 hn0
  refine GenLR.tyDefEq_forallE hMod.nat_const_typed hB1 hMod.nat_const_typed hB2 .same (TypePath.one hB12) ha hta
    (fun hd _ => GenLR.tyDefEq_nat hd) ?_
  intro k d p c x y hd hp hxy hLR hc htc
  have hd_nat : d ≤ WShape.nat := by
    have h := (TShape.LE.def (Nat.le_refl k) (Nat.zero_le k)).1 (hMod.natConst_le hd)
    dsimp only [WShape.T, TShape.nat] at h; rwa [WShape.lift_self, WShape.lift_nat] at h
  have hp_nat : p.HasType WShape.nat := WShape.HasType.mono_r hd_nat WShape.HasType.nat_type hp
  have hLR_nat : (GenLR t quotOn hMod.closed U Γ₀).DefEq x y (.const natName []) p WShape.nat :=
    (GenLR t quotOn hMod.closed U Γ₀).mono_r_1 hd_nat hp hp_nat ((GenLR t quotOn hMod.closed U Γ₀).nat_iff_ty.2 ⟨.rfl, .rfl, .same, .same⟩) hLR
  have hc_le : c.T ≤ TShape.app p₁.T p.T := by
    cases hc with
    | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
    | app hf harg hle =>
      exact TShape.le_trans hle (TShape.app_mono (LE_InterpWith.bvar_iff.1 hf) (LE_InterpWith.bvar_iff.1 harg))
  simpa [Expr.inst, Expr.inst_lift_self, Expr.instVar, Expr.liftN_zero] using
    GenLR.motive_ty_of_defEq hMod hp₁ ha₁ hLR_m hp_nat hxy hLR_nat htc hc_le

/-- Helper: `TyDefEq` for `natRecType.instL [l]` at any shape `a ≤ ⟦natRecType.instL [l]⟧` with `a : type`. -/
theorem GenLR.tyDefEq_natRecType {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    {l : VLevel} {a : WShape n} (hl : l.WF U)
    (ha : LE_InterpWith Const ρ a.T (natRecType.instL [l])) (hta : a.HasType WShape.type) :
    (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (natRecType.instL [l]) (natRecType.instL [l]) a := by
  let A₁ : Expr := .forallE (.const natName []) (.sort l)
  let A₂ : Expr := .app (.bvar 0) (.const natZeroName [])
  let A₃ : Expr := .forallE (.const natName [])
    (.forallE (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))
  let A₄ : Expr := .forallE (.const natName []) (.app (.bvar 3) (.bvar 0))
  have hA₁ : Der t U Γ₀ A₁ A₁ (.sort (.imax (.succ .zero) (.succ l))) :=
    Derives.forallEDF hMod.nat_const_typed (Derives.sortDF hl hl rfl)
  have hA₂_form : ∀ {Γ : List LocalDecl}, Der t U (.cdecl A₁ :: Γ) A₂ A₂ (.sort l) := by
    intro Γ
    have hm0 : Der t U (.cdecl A₁ :: Γ) (.bvar 0) (.bvar 0) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl A₁ :: Γ) .zeroC)
    simpa [A₂, Expr.inst] using Derives.appDF hm0 hMod.natZero_typed
  have hA₃_form : ∀ {Γ : List LocalDecl},
      Der t U (.cdecl A₂ :: .cdecl A₁ :: Γ) A₃ A₃ (.sort (.imax (.succ .zero) (.imax l l))) := by
    intro Γ
    have hm2 : Der t U (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.bvar 2) (.bvar 2) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe)
          (Γ := .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.succ (.succ .zeroC)))
    have hn0 : Der t U (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.bvar 0) (.bvar 0) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe)
          (Γ := .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) .zeroC)
    have hmn : Der t U (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ)
        (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm2 hn0
    let Γ4 := .cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ
    have hm3 : Der t U Γ4 (.bvar 3) (.bvar 3) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ (.succ .zeroC))))
    have hn1 : Der t U Γ4 (.bvar 1) (.bvar 1) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ .zeroC))
    have hsn1 : Der t U Γ4 (.app (.const natSuccName []) (.bvar 1)) (.app (.const natSuccName []) (.bvar 1)) (.const natName []) := by
      simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hn1
    have hmsn1 : Der t U Γ4 (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))
        (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm3 hsn1
    exact Derives.forallEDF hMod.nat_const_typed (Derives.forallEDF hmn hmsn1)
  have hA₄_form : ∀ {Γ : List LocalDecl},
      Der t U (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) A₄ A₄ (.sort (.imax (.succ .zero) l)) := by
    intro Γ
    let Γ4 := .cdecl (.const natName []) :: .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ
    have hm3 : Der t U Γ4 (.bvar 3) (.bvar 3) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ (.succ .zeroC))))
    have hn0 : Der t U Γ4 (.bvar 0) (.bvar 0) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) .zeroC)
    have hmn : Der t U Γ4 (.app (.bvar 3) (.bvar 0)) (.app (.bvar 3) (.bvar 0)) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm3 hn0
    exact Derives.forallEDF hMod.nat_const_typed hmn
  have hRest1 : Der t U (.cdecl A₁ :: Γ₀) (.forallE A₂ (.forallE A₃ A₄)) (.forallE A₂ (.forallE A₃ A₄))
      (.sort (.imax l (.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l)))) :=
    Derives.forallEDF hA₂_form (Derives.forallEDF hA₃_form hA₄_form)
  change (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (.forallE A₁ (.forallE A₂ (.forallE A₃ A₄)))
    (.forallE A₁ (.forallE A₂ (.forallE A₃ A₄))) a
  have ha' : LE_InterpWith Const ρ a.T (.forallE A₁ (.forallE A₂ (.forallE A₃ A₄))) := ha
  refine GenLR.tyDefEq_forallE hA₁ hRest1 hA₁ hRest1 .same .same ha' hta
    (fun hd htd => GenLR.tyDefEq_motiveType hl hd htd) ?_
  intro k₁ d₁ p₁ c₁ m₁ m₂ hd₁ hp₁ hm hLR_m hc₁ htc₁
  have hnr1 : OnlyNatNoRec A₁ := by simp [A₁, OnlyNatNoRec]
  have hd₁0 : LE_Interp0 Valuation.nil d₁.T A₁ :=
    LE_InterpGen.closed_eq (k := 0) ⟨trivial, trivial⟩ (fun _ h => absurd h (Nat.not_lt_zero _))
      (hMod.le_interp_to0 hnr1 hd₁)
  -- Helper: given `m₁ ≡ m₂ : A₁`, build `TyDefEq` for `∀ (z : m zero), ∀ (s : step m), ∀ (t : Nat), m t`
  have layer2 : ∀ {ma mb : Expr},
      Der t U Γ₀ ma mb A₁ → (GenLR t quotOn hMod.closed U Γ₀).DefEq ma mb A₁ p₁ d₁ →
      (GenLR t quotOn hMod.closed U Γ₀).TyDefEq ((Expr.forallE A₂ (.forallE A₃ A₄)).inst ma)
        ((Expr.forallE A₂ (.forallE A₃ A₄)).inst mb) c₁ := by
    intro ma mb hma hLR_ma
    have hma_z : Der t U Γ₀ (.app ma (.const natZeroName [])) (.app mb (.const natZeroName [])) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hma hMod.natZero_typed
    have hRest2_form : ∀ {m0 : Expr}, Der t U Γ₀ m0 m0 A₁ →
        Der t U (.cdecl (.app m0 (.const natZeroName [])) :: Γ₀)
          (.forallE (A₃.inst m0 1) (A₄.inst m0 2)) (.forallE (A₃.inst m0 1) (A₄.inst m0 2))
          (.sort (.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l))) := by
      intro m0 hm0
      simpa [A₂, LocalDecl.inst, Expr.inst, Expr.instVar, Expr.liftN_zero] using
        (Derives.forallEDF hA₃_form hA₄_form).supply hMod.closed (d := .cdecl A₁) hm0 (.succ .zero)
    have hRest2_eq : Path t U (.cdecl (.app ma (.const natZeroName [])) :: Γ₀)
        (.forallE (A₃.inst ma 1) (A₄.inst ma 2)) (.forallE (A₃.inst mb 1) (A₄.inst mb 2)) := by
      -- Direct step-by-step via weakening `hma`!
      let Γ1 := .cdecl (.app ma (.const natZeroName [])) :: Γ₀
      have hma1 : Der t U Γ1 ma.lift mb.lift A₁ := by
        simpa [A₁, Expr.lift, Expr.liftN] using hma.weak hMod.closed (.cdecl (.app ma (.const natZeroName [])))
      -- First `A₃.inst ma 1 ≡ A₃.inst mb 1`:
      let Γ2 := .cdecl (.const natName []) :: Γ1
      have hma2 : Der t U Γ2 ma.lift.lift mb.lift.lift A₁ := by
        simpa [A₁, Expr.lift, Expr.liftN] using hma1.weak hMod.closed (.cdecl (.const natName []))
      have hn0 : Der t U Γ2 (.bvar 0) (.bvar 0) (.const natName []) := by
        simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) .zeroC)
      have hmn : Der t U Γ2 (.app ma.lift.lift (.bvar 0)) (.app mb.lift.lift (.bvar 0)) (.sort l) := by
        simpa [Expr.inst] using Derives.appDF hma2 hn0
      let Γ3 := .cdecl (.app ma.lift.lift (.bvar 0)) :: Γ2
      have hma3 : Der t U Γ3 ma.lift.lift.lift mb.lift.lift.lift A₁ := by
        simpa [A₁, Expr.lift, Expr.liftN] using hma2.weak hMod.closed (.cdecl (.app ma.lift.lift (.bvar 0)))
      have hn1 : Der t U Γ3 (.bvar 1) (.bvar 1) (.const natName []) := by
        simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ .zeroC))
      have hsn1 : Der t U Γ3 (.app (.const natSuccName []) (.bvar 1)) (.app (.const natSuccName []) (.bvar 1)) (.const natName []) := by
        simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hn1
      have hmsn : Der t U Γ3 (.app ma.lift.lift.lift (.app (.const natSuccName []) (.bvar 1)))
          (.app mb.lift.lift.lift (.app (.const natSuccName []) (.bvar 1))) (.sort l) := by
        simpa [Expr.inst] using Derives.appDF hma3 hsn1
      have hA3_eq : Der t U Γ1 (A₃.inst ma 1) (A₃.inst mb 1) (.sort (.imax (.succ .zero) (.imax l l))) := by
        simpa [A₃, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.liftN_bvar,
          Expr.liftN_liftN_merge, Expr.liftN_zero] using Derives.forallEDF hMod.nat_const_typed (Derives.forallEDF hmn hmsn)
      let Γs := .cdecl (A₃.inst ma 1) :: Γ1
      let Γst := .cdecl (.const natName []) :: Γs
      have hma_st : Der t U Γst ((ma.lift.lift).lift) ((mb.lift.lift).lift) A₁ := by
        have h1 : Der t U Γs ma.lift.lift mb.lift.lift A₁ := by
          simpa [A₁, Expr.lift, Expr.liftN] using hma1.weak hMod.closed (.cdecl (A₃.inst ma 1))
        simpa [A₁, Expr.lift, Expr.liftN] using h1.weak hMod.closed (.cdecl (.const natName []))
      have ht0 : Der t U Γst (.bvar 0) (.bvar 0) (.const natName []) := by
        simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γst) .zeroC)
      have hA4_eq : Der t U Γs (A₄.inst ma 2) (A₄.inst mb 2) (.sort (.imax (.succ .zero) l)) := by
        simpa [A₄, Expr.inst, Expr.instVar, liftN_three_eq] using
          Derives.forallEDF hMod.nat_const_typed (by simpa [Expr.inst] using Derives.appDF hma_st ht0)
      exact TypePath.one (Derives.forallEDF hA3_eq hA4_eq)
    have hinst_eq : ∀ (m0 : Expr), (Expr.forallE A₂ (.forallE A₃ A₄)).inst m0 =
        .forallE (.app m0 (.const natZeroName [])) (.forallE (A₃.inst m0 1) (A₄.inst m0 2)) := by
      intro m0; simp [A₂, Expr.inst, Expr.instVar, Expr.liftN_zero]
    rw [hinst_eq ma, hinst_eq mb]
    refine GenLR.tyDefEq_forallE hma_z.left (hRest2_form hma.left) hma_z.right (hRest2_form hma.right)
      (TypePath.one hma_z) hRest2_eq hc₁ htc₁ ?_ ?_
    · intro k₂ d₂ hd₂ htd₂
      dsimp only [A₂] at hd₂
      have hd₂_le : d₂.T ≤ TShape.app p₁.T (WShape.zero (n := 0)).T := by
        cases hd₂ with
        | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
        | app hf harg hle =>
          exact TShape.le_trans hle (TShape.app_mono (LE_InterpWith.bvar_iff.1 hf)
            (TShape.le_trans (hMod.natZero_le harg) WShape.zero_le_zero_T))
      exact (GenLR.motive_ty_of_defEq hMod hp₁ hd₁0 hLR_ma WShape.HasType.zero_nat hMod.natZero_typed
        ⟨.rfl, .same, .rfl, .rfl, hMod.natZero_typed, hMod.natZero_typed⟩ htd₂ hd₂_le).2.2
    · intro k₂ d₂ p₂ c₂ z₁ z₂ _ _ _ _ hc₂ htc₂
      -- Inside `∀ (s : step m), ∀ (t : Nat), m t`, `z₁`/`z₂` do not appear!
      have hA3_inst : ∀ (m0 z0 : Expr), (A₃.inst m0 1).inst z0 =
          .forallE (.const natName [])
            (.forallE (.app m0.lift (.bvar 0))
              (.app m0.lift.lift (.app (.const natSuccName []) (.bvar 1)))) := by
        intro m0 z0
        simp [A₃, Expr.inst, Expr.instVar, liftN2_inst1, liftN3_inst2]
      have hA4_inst : ∀ (m0 z0 : Expr), (A₄.inst m0 2).inst z0 1 =
          .forallE (.const natName []) (.app m0.lift.lift (.bvar 0)) := by
        intro m0 z0
        simp [A₄, Expr.inst, Expr.instVar, liftN3_inst2]
      have layer3 : ∀ {mL mR : Expr},
          Der t U Γ₀ mL mR A₁ → (GenLR t quotOn hMod.closed U Γ₀).DefEq mL mR A₁ p₁ d₁ →
          (GenLR t quotOn hMod.closed U Γ₀).TyDefEq
            (.forallE (.forallE (.const natName [])
              (.forallE (.app mL.lift (.bvar 0)) (.app mL.lift.lift (.app (.const natSuccName []) (.bvar 1)))))
              (.forallE (.const natName []) (.app mL.lift.lift (.bvar 0))))
            (.forallE (.forallE (.const natName [])
              (.forallE (.app mR.lift (.bvar 0)) (.app mR.lift.lift (.app (.const natSuccName []) (.bvar 1)))))
              (.forallE (.const natName []) (.app mR.lift.lift (.bvar 0)))) c₂ := by
        intro mL mR hmLR hLR_mLR
        -- Form step type and target type in Γ₀ and under step binder
        have hstep_eq : Der t U Γ₀
            (.forallE (.const natName [])
              (.forallE (.app mL.lift (.bvar 0)) (.app mL.lift.lift (.app (.const natSuccName []) (.bvar 1)))))
            (.forallE (.const natName [])
              (.forallE (.app mR.lift (.bvar 0)) (.app mR.lift.lift (.app (.const natSuccName []) (.bvar 1)))))
            (.sort (.imax (.succ .zero) (.imax l l))) := by
          have h1 : Der t U (.cdecl (.const natName []) :: Γ₀) mL.lift mR.lift A₁ := by
            simpa [A₁, Expr.lift, Expr.liftN] using hmLR.weak hMod.closed (.cdecl (.const natName []))
          have hn0 : Der t U (.cdecl (.const natName []) :: Γ₀) (.bvar 0) (.bvar 0) (.const natName []) := by
            simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl (.const natName []) :: Γ₀) .zeroC)
          have hmn : Der t U (.cdecl (.const natName []) :: Γ₀) (.app mL.lift (.bvar 0)) (.app mR.lift (.bvar 0)) (.sort l) := by
            simpa [Expr.inst] using Derives.appDF h1 hn0
          let Γ2 := .cdecl (.app mL.lift (.bvar 0)) :: .cdecl (.const natName []) :: Γ₀
          have h2 : Der t U Γ2 mL.lift.lift mR.lift.lift A₁ := by
            simpa [A₁, Expr.lift, Expr.liftN] using h1.weak hMod.closed (.cdecl (.app mL.lift (.bvar 0)))
          have hn1 : Der t U Γ2 (.bvar 1) (.bvar 1) (.const natName []) := by
            simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
          have hsn1 : Der t U Γ2 (.app (.const natSuccName []) (.bvar 1)) (.app (.const natSuccName []) (.bvar 1)) (.const natName []) := by
            simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hn1
          have hmsn : Der t U Γ2 (.app mL.lift.lift (.app (.const natSuccName []) (.bvar 1)))
              (.app mR.lift.lift (.app (.const natSuccName []) (.bvar 1))) (.sort l) := by
            simpa [Expr.inst] using Derives.appDF h2 hsn1
          exact Derives.forallEDF hMod.nat_const_typed (Derives.forallEDF hmn hmsn)
        let SL := Expr.forallE (.const natName [])
          (.forallE (.app mL.lift (.bvar 0)) (.app mL.lift.lift (.app (.const natSuccName []) (.bvar 1))))
        let SR := Expr.forallE (.const natName [])
          (.forallE (.app mR.lift (.bvar 0)) (.app mR.lift.lift (.app (.const natSuccName []) (.bvar 1))))
        have htgt_eq : ∀ {S : Expr} {ma' mb' : Expr}, Der t U Γ₀ ma' mb' A₁ →
            Der t U (.cdecl S :: Γ₀) (.forallE (.const natName []) (.app ma'.lift.lift (.bvar 0)))
              (.forallE (.const natName []) (.app mb'.lift.lift (.bvar 0)))
              (.sort (.imax (.succ .zero) l)) := by
          intro S ma' mb' h
          have h1 : Der t U (.cdecl S :: Γ₀) ma'.lift mb'.lift A₁ := by
            simpa [A₁, Expr.lift, Expr.liftN] using h.weak hMod.closed (.cdecl S)
          have h2 : Der t U (.cdecl (.const natName []) :: .cdecl S :: Γ₀) ma'.lift.lift mb'.lift.lift A₁ := by
            simpa [A₁, Expr.lift, Expr.liftN] using h1.weak hMod.closed (.cdecl (.const natName []))
          have hn0 : Der t U (.cdecl (.const natName []) :: .cdecl S :: Γ₀) (.bvar 0) (.bvar 0) (.const natName []) := by
            simpa [Expr.lift, Expr.liftN] using
              (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl (.const natName []) :: .cdecl S :: Γ₀) .zeroC)
          exact Derives.forallEDF hMod.nat_const_typed (by simpa [Expr.inst] using Derives.appDF h2 hn0)
        refine GenLR.tyDefEq_forallE hstep_eq.left (htgt_eq hmLR.left) hstep_eq.right (htgt_eq hmLR.right)
          (TypePath.one hstep_eq) (TypePath.one (htgt_eq hmLR)) hc₂ htc₂ ?_ ?_
        · intro k₃ d₃ hd₃ htd₃
          have hd₃' : LE_InterpWith Const (ρ.push p₁.T) d₃.T
              (.forallE (.const natName [])
                (.forallE (.app (.bvar 1) (.bvar 0))
                  (.app (.bvar 2) (.app (.const natSuccName []) (.bvar 1))))) := by
            have hA3_lift : A₃ = (Expr.forallE (.const natName [])
                (.forallE (.app (.bvar 1) (.bvar 0))
                  (.app (.bvar 2) (.app (.const natSuccName []) (.bvar 1))))).lift := by
              simp [A₃, Expr.lift, Expr.liftN]
            rw [hA3_lift] at hd₃
            exact LE_InterpWith.weak_iff.1 hd₃
          exact GenLR.tyDefEq_stepType hp₁ hd₁0 hmLR hLR_mLR hd₃' htd₃
        · intro k₃ d₃ p₃ c₃ s₁ s₂ _ _ _ _ hc₃ htc₃
          have hc₃' : LE_InterpWith Const (ρ.push p₁.T) c₃.T
              (.forallE (.const natName []) (.app (.bvar 1) (.bvar 0))) := by
            have hA4_lift : A₄ = ((Expr.forallE (.const natName [])
                (.app (.bvar 1) (.bvar 0))).lift).lift := by
              simp [A₄, Expr.lift, Expr.liftN]
            rw [hA4_lift] at hc₃
            exact LE_InterpWith.weak_iff.1 (LE_InterpWith.weak_iff.1 hc₃)
          have hinst4 : ∀ (m0 s0 : Expr),
              (Expr.forallE (.const natName []) (.app m0.lift.lift (.bvar 0))).inst s0 =
                .forallE (.const natName []) (.app m0.lift (.bvar 0)) := by
            intro m0 s0
            simp [Expr.inst, Expr.instVar, lift2_inst1]
          rw [hinst4 mL s₁, hinst4 mL s₂, hinst4 mR s₁, hinst4 mR s₂]
          exact ⟨GenLR.tyDefEq_targetType hp₁ hd₁0 hmLR.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_mLR) hc₃' htc₃,
                 GenLR.tyDefEq_targetType hp₁ hd₁0 hmLR.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_mLR)) hc₃' htc₃,
                 GenLR.tyDefEq_targetType hp₁ hd₁0 hmLR hLR_mLR hc₃' htc₃⟩
      simp only [Expr.inst, hA3_inst, hA4_inst]
      exact ⟨layer3 hma.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_ma),
             layer3 hma.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_ma)),
             layer3 hma hLR_ma⟩
  exact ⟨layer2 hm hLR_m, layer2 hm hLR_m, layer2 hm.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_m)⟩

/-- Full adequacy of `Nat.rec.{l₁} ≡ Nat.rec.{l₂}` at `natRecType.instL [l₁]`. -/
theorem GenLR.defEq_natRec {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    {l₁ l₂ : VLevel} {m a : WShape n}
    (hl₁ : l₁.WF U) (hl₂ : l₂.WF U) (hl_eq : l₁ ≈ l₂)
    (hM : LE_InterpWith Const ρ m.T (.const natRecName [l₁]))
    (hA : LE_InterpWith Const ρ a.T (natRecType.instL [l₁]))
    (hmem : m.HasType a) :
    (GenLR t quotOn hMod.closed U Γ₀).DefEq (.const natRecName [l₁]) (.const natRecName [l₂])
      (natRecType.instL [l₁]) m a := by
  have hfun_m : NatRecFun m.T := hMod.natRec_fun hM
  -- Peel layer 1 (`m : Nat → Sort l₁`)
  have hTy_all := GenLR.tyDefEq_natRecType (quotOn := quotOn) (t := t) (U := U) (Γ₀ := Γ₀) hl₁ hA hmem.isType
  cases n with
  | zero =>
    have hbot : a = WShape.bot := LE_InterpWith.forallE_shape_cases0 hA
    subst hbot; trivial
  | succ k₁ =>
    rcases LE_InterpWith.forallE_shape_casesS hA hmem.isType with rfl | ⟨d₁, f₁, rfl, _⟩
    · trivial
    · rcases WShape.HasType.forallE_inv hmem with rfl | ⟨g₁, hnz₁, rfl, htm₁⟩
      · trivial
      · obtain ⟨B₁, F₁, B₁', F₁', u₁, v₁, _, _, rA, rB, pA, _, _, _, hB₁, hF₁, _, _, hValB₁, hPi₁⟩ := GenLRS.tyDefEq_forallE_inv hTy_all
        let B₁0 : Expr := .forallE (.const natName []) (.sort l₁)
        let F₁0 : Expr :=
          .forallE (.app (.bvar 0) (.const natZeroName []))
            (.forallE
              (.forallE (.const natName [])
                (.forallE (.app (.bvar 2) (.bvar 0))
                  (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))))
              (.forallE (.const natName []) (.app (.bvar 3) (.bvar 0))))
        have hEq1 : Expr.forallE B₁0 F₁0 = Expr.forallE B₁ F₁ := QuotWHNF.forallE.whRedS rA
        injection hEq1 with hB1eq hF1eq
        subst hB1eq; subst hF1eq
        have hEq1' : Expr.forallE B₁0 F₁0 = Expr.forallE B₁' F₁' := QuotWHNF.forallE.whRedS rB
        injection hEq1' with hB1eq' hF1eq'
        subst hB1eq'; subst hF1eq'
        have hd₁_le : LE_InterpWith Const ρ d₁.T B₁0 := (LE_InterpWith.forallE_inv hMod.const_mono hA).1
        have hnr1 : OnlyNatNoRec B₁0 := by simp [B₁0, OnlyNatNoRec]
        have hd₁0 : LE_Interp0 Valuation.nil d₁.T B₁0 :=
          LE_InterpGen.closed_eq (k := 0) ⟨trivial, trivial⟩ (fun _ h => absurd h (Nat.not_lt_zero _))
            (hMod.le_interp_to0 hnr1 hd₁_le)
        -- Step helper for layer 1 → layer 2 → layer 3 → layer 4
        have step1 : ∀ {m₁ m₂ : Expr} {p₁ : WShape k₁} {la lb : VLevel},
            la.WF U → lb.WF U → la ≈ lb → l₁ ≈ la →
            p₁.HasType d₁ → Der t U Γ₀ m₁ m₂ B₁0 →
            (GenLR t quotOn hMod.closed U Γ₀).DefEq m₁ m₂ B₁0 p₁ d₁ →
            (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app (.const natRecName [la]) m₁) (.app (.const natRecName [lb]) m₂)
              (F₁0.inst m₁) (g₁.app p₁) (f₁.app p₁) := by
          intro m₁ m₂ p₁ la lb hla hlb hlab hl1a hp₁ hm hLR_m
          have hgp1_ht : (g₁.app p₁).HasType (f₁.app p₁) := WShape.HasTypeLam.app htm₁ p₁
          have hf1_le : LE_InterpWith Const (ρ.push p₁.T) (f₁.app p₁).T F₁0 := (LE_InterpWith.forallE_inv' hMod.const_mono hA).2 p₁
          have hTy_F1 : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (F₁0.inst m₁) (F₁0.inst m₁) (f₁.app p₁) :=
            hPi₁.2 hp₁ hm.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_m)
          cases k₁ with
          | zero =>
            have hbot : f₁.app p₁ = WShape.bot := LE_InterpWith.forallE_shape_cases0 hf1_le
            rw [hbot]; trivial
          | succ k₂ =>
            generalize hf1_eq : f₁.app p₁ = a_2 at hgp1_ht hf1_le hTy_F1
            generalize hg1_eq : g₁.app p₁ = m_2 at hgp1_ht
            rcases LE_InterpWith.forallE_shape_casesS hf1_le hgp1_ht.isType with rfl | ⟨d₂, f₂, rfl, _⟩
            · trivial
            · rcases WShape.HasType.forallE_inv hgp1_ht with rfl | ⟨g₂, hnz₂, rfl, htm₂⟩
              · trivial
              · let B₂0 : Expr := .app m₁ (.const natZeroName [])
                let F₂0 : Expr :=
                  .forallE
                    (.forallE (.const natName [])
                      (.forallE (.app m₁.lift.lift (.bvar 0))
                        (.app m₁.lift.lift.lift (.app (.const natSuccName []) (.bvar 1)))))
                    (.forallE (.const natName []) (.app m₁.lift.lift.lift (.bvar 0)))
                have hF1_inst : F₁0.inst m₁ = .forallE B₂0 F₂0 := by
                  simp [F₁0, B₂0, F₂0, Expr.inst, Expr.instVar,
                    Expr.lift, Expr.liftN_liftN_merge, Expr.liftN_zero]
                obtain ⟨B₂, F₂, B₂', F₂', u₂, v₂, _, _, rA₂, rB₂, pA₂, _, _, _, hB₂, hF₂, _, _, hValB₂, hPi₂⟩ := GenLRS.tyDefEq_forallE_eq_inv hF1_inst hTy_F1
                have hd₂_le : LE_InterpWith Const (ρ.push p₁.T) d₂.T (.app (.bvar 0) (.const natZeroName [])) :=
                  (LE_InterpWith.forallE_inv hMod.const_mono hf1_le).1
                have hnr2 : OnlyNatNoRec (.app (.bvar 0) (.const natZeroName [])) := by
                  simp [OnlyNatNoRec]
                have hd₂0 : LE_Interp0 (Valuation.nil.push p₁.T) d₂.T (.app (.bvar 0) (.const natZeroName [])) :=
                  LE_InterpGen.closed_eq (k := 1) ⟨Nat.zero_lt_one, trivial⟩
                    (fun i hi => by cases i with | zero => rfl | succ _ => omega)
                    (hMod.le_interp_to0 hnr2 hd₂_le)
                have hEq2 : Expr.forallE B₂0 F₂0 = Expr.forallE B₂ F₂ := QuotWHNF.forallE.whRedS (hF1_inst ▸ rA₂)
                injection hEq2 with hB2eq hF2eq; subst hB2eq; subst hF2eq
                have hEq2' : Expr.forallE B₂0 F₂0 = Expr.forallE B₂' F₂' := QuotWHNF.forallE.whRedS (hF1_inst ▸ rB₂)
                injection hEq2' with hB2eq' hF2eq'; subst hB2eq'; subst hF2eq'
                have step2 : ∀ {z₁ z₂ : Expr} {p₂ : WShape k₂} {la' lb' : VLevel} {ma mb : Expr},
                    la'.WF U → lb'.WF U → la' ≈ lb' → l₁ ≈ la' →
                    Der t U Γ₀ ma mb (.forallE (.const natName []) (.sort l₁)) →
                    (GenLR t quotOn hMod.closed U Γ₀).DefEq ma mb (.forallE (.const natName []) (.sort l₁)) p₁ d₁ →
                    p₂.HasType d₂ → Der t U Γ₀ z₁ z₂ (.app m₁ (.const natZeroName [])) →
                    (GenLR t quotOn hMod.closed U Γ₀).DefEq z₁ z₂ (.app m₁ (.const natZeroName [])) p₂ d₂ →
                    Der t U Γ₀ ma m₁ (.forallE (.const natName []) (.sort l₁)) →
                    (GenLR t quotOn hMod.closed U Γ₀).DefEq ma m₁ (.forallE (.const natName []) (.sort l₁)) p₁ d₁ →
                    (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app (.app (.const natRecName [la']) ma) z₁)
                      (.app (.app (.const natRecName [lb']) mb) z₂)
                      (F₂0.inst z₁) (g₂.app p₂) (f₂.app p₂) := by
                  intro z₁ z₂ p₂ la' lb' ma mb hla' hlb' hlab' hl1a' hma hLR_ma hp₂ hz hLR_z hma1 hLR_ma1
                  have hgp2_ht : (g₂.app p₂).HasType (f₂.app p₂) := WShape.HasTypeLam.app htm₂ p₂
                  have hf2_le : LE_InterpWith Const ((ρ.push p₁.T).push p₂.T) (f₂.app p₂).T
                      (.forallE
                        (.forallE (.const natName [])
                          (.forallE (.app (.bvar 2) (.bvar 0))
                            (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))))
                        (.forallE (.const natName []) (.app (.bvar 3) (.bvar 0)))) :=
                    (LE_InterpWith.forallE_inv' hMod.const_mono hf1_le).2 p₂
                  have hTy_F2 : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (F₂0.inst z₁) (F₂0.inst z₁) (f₂.app p₂) :=
                    hPi₂.2 hp₂ hz.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_z)
                  let B₃0 : Expr :=
                    .forallE (.const natName [])
                      (.forallE (.app m₁.lift (.bvar 0))
                        (.app m₁.lift.lift (.app (.const natSuccName []) (.bvar 1))))
                  let F₃0 : Expr := .forallE (.const natName []) (.app m₁.lift.lift (.bvar 0))
                  have hF2_inst : F₂0.inst z₁ = .forallE B₃0 F₃0 := by
                    simp [F₂0, B₃0, F₃0, Expr.inst, Expr.instVar, lift2_inst1, lift3_inst2]
                  cases k₂ with
                  | zero =>
                    have hbot : f₂.app p₂ = WShape.bot := LE_InterpWith.forallE_shape_cases0 hf2_le
                    rw [hbot]; trivial
                  | succ k₃ =>
                    generalize hf2_eq : f₂.app p₂ = a_3 at hgp2_ht hf2_le hTy_F2
                    generalize hg2_eq : g₂.app p₂ = m_3 at hgp2_ht
                    rcases LE_InterpWith.forallE_shape_casesS hf2_le hgp2_ht.isType with rfl | ⟨d₃, f₃, rfl, _⟩
                    · trivial
                    · rcases WShape.HasType.forallE_inv hgp2_ht with rfl | ⟨g₃, hnz₃, rfl, htm₃⟩
                      · trivial
                      · obtain ⟨B₃, F₃, B₃', F₃', u₃, v₃, _, _, rA₃, rB₃, pA₃, _, _, _, hB₃, hF₃, _, _, hValB₃, hPi₃⟩ := GenLRS.tyDefEq_forallE_eq_inv hF2_inst hTy_F2
                        have hEq3 : Expr.forallE B₃0 F₃0 = Expr.forallE B₃ F₃ := QuotWHNF.forallE.whRedS (hF2_inst ▸ rA₃)
                        injection hEq3 with hB3eq hF3eq; subst hB3eq; subst hF3eq
                        have hEq3' : Expr.forallE B₃0 F₃0 = Expr.forallE B₃' F₃' := QuotWHNF.forallE.whRedS (hF2_inst ▸ rB₃)
                        injection hEq3' with hB3eq' hF3eq'; subst hB3eq'; subst hF3eq'
                        have hd₃_le : LE_InterpWith Const ((ρ.push p₁.T).push p₂.T) d₃.T
                            (.forallE (.const natName [])
                              (.forallE (.app (.bvar 2) (.bvar 0))
                                (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))) :=
                          (LE_InterpWith.forallE_inv hMod.const_mono hf2_le).1
                        have hnr3 : OnlyNatNoRec (.forallE (.const natName [])
                            (.forallE (.app (.bvar 2) (.bvar 0))
                              (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))) := by
                          simp [OnlyNatNoRec]
                        have hcl3 : (Expr.forallE (.const natName [])
                            (.forallE (.app (.bvar 2) (.bvar 0))
                              (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))).ClosedN 2 := by
                          simp only [Expr.ClosedN]
                          exact ⟨trivial, ⟨⟨by omega, by omega⟩, ⟨by omega, ⟨trivial, by omega⟩⟩⟩⟩
                        have hd₃0 : LE_Interp0 ((Valuation.nil.push p₁.T).push p₂.T) d₃.T
                            (.forallE (.const natName [])
                              (.forallE (.app (.bvar 2) (.bvar 0))
                                (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))) :=
                          LE_InterpGen.closed_eq (k := 2) hcl3
                            (fun i hi => by
                              cases i with
                              | zero => rfl
                              | succ j => cases j with | zero => rfl | succ _ => omega)
                            (hMod.le_interp_to0 hnr3 hd₃_le)
                        have step3 : ∀ {s₁ s₂ : Expr} {p₃ : WShape k₃} {la'' lb'' : VLevel}
                            {ma' mb' za zb : Expr},
                            la''.WF U → lb''.WF U → la'' ≈ lb'' → l₁ ≈ la'' →
                            Der t U Γ₀ ma' mb' (.forallE (.const natName []) (.sort l₁)) →
                            (GenLR t quotOn hMod.closed U Γ₀).DefEq ma' mb' (.forallE (.const natName []) (.sort l₁)) p₁ d₁ →
                            Der t U Γ₀ ma' m₁ (.forallE (.const natName []) (.sort l₁)) →
                            (GenLR t quotOn hMod.closed U Γ₀).DefEq ma' m₁ (.forallE (.const natName []) (.sort l₁)) p₁ d₁ →
                            Der t U Γ₀ za zb (.app m₁ (.const natZeroName [])) →
                            (GenLR t quotOn hMod.closed U Γ₀).DefEq za zb (.app m₁ (.const natZeroName [])) p₂ d₂ →
                            p₃.HasType d₃ → Der t U Γ₀ s₁ s₂ B₃0 →
                            (GenLR t quotOn hMod.closed U Γ₀).DefEq s₁ s₂ B₃0 p₃ d₃ →
                            (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app (.app (.app (.const natRecName [la'']) ma') za) s₁)
                              (.app (.app (.app (.const natRecName [lb'']) mb') zb) s₂)
                              (F₃0.inst s₁) (g₃.app p₃) (f₃.app p₃) := by
                          intro s₁ s₂ p₃ la'' lb'' ma' mb' za zb hla'' hlb'' hlab'' hl1a''
                            hma' hLR_ma' hma1' hLR_ma1' hza hLR_za hp₃ hs hLR_s
                          have hgp3_ht : (g₃.app p₃).HasType (f₃.app p₃) := WShape.HasTypeLam.app htm₃ p₃
                          have hf3_le : LE_InterpWith Const (((ρ.push p₁.T).push p₂.T).push p₃.T) (f₃.app p₃).T
                              (.forallE (.const natName []) (.app (.bvar 3) (.bvar 0))) :=
                            (LE_InterpWith.forallE_inv' hMod.const_mono hf2_le).2 p₃
                          have hTy_F3 : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (F₃0.inst s₁) (F₃0.inst s₁) (f₃.app p₃) :=
                            hPi₃.2 hp₃ hs.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_s)
                          let B₄0 : Expr := .const natName []
                          let F₄0 : Expr := .app m₁.lift (.bvar 0)
                          have hF3_inst : F₃0.inst s₁ = .forallE B₄0 F₄0 := by
                            simp [F₃0, B₄0, F₄0, Expr.inst, Expr.instVar, lift2_inst1]
                          cases k₃ with
                          | zero =>
                            have hbot : f₃.app p₃ = WShape.bot := LE_InterpWith.forallE_shape_cases0 hf3_le
                            rw [hbot]; trivial
                          | succ k₄ =>
                            generalize hf3_eq : f₃.app p₃ = a_4 at hgp3_ht hf3_le hTy_F3
                            generalize hg3_eq : g₃.app p₃ = m_4 at hgp3_ht
                            rcases LE_InterpWith.forallE_shape_casesS hf3_le hgp3_ht.isType with rfl | ⟨d₄, f₄, rfl, _⟩
                            · trivial
                            · rcases WShape.HasType.forallE_inv hgp3_ht with rfl | ⟨g₄, hnz₄, rfl, htm₄⟩
                              · trivial
                              · obtain ⟨B₄, F₄, B₄', F₄', u₄, v₄, _, _, rA₄, rB₄, pA₄, _, _, _, hB₄, hF₄, _, _, hValB₄, hPi₄⟩ := GenLRS.tyDefEq_forallE_eq_inv hF3_inst hTy_F3
                                have hEq4 : Expr.forallE B₄0 F₄0 = Expr.forallE B₄ F₄ := QuotWHNF.forallE.whRedS (hF3_inst ▸ rA₄)
                                injection hEq4 with hB4eq hF4eq; subst hB4eq; subst hF4eq
                                have hEq4' : Expr.forallE B₄0 F₄0 = Expr.forallE B₄' F₄' := QuotWHNF.forallE.whRedS (hF3_inst ▸ rB₄)
                                injection hEq4' with hB4eq' hF4eq'; subst hB4eq'; subst hF4eq'
                                have hd₄_nat : d₄ ≤ WShape.nat := by
                                  have h := (TShape.LE.def (Nat.le_refl k₄) (Nat.zero_le k₄)).1
                                    (hMod.natConst_le (LE_InterpWith.forallE_inv hMod.const_mono hf3_le).1)
                                  dsimp only [WShape.T, TShape.nat] at h; rwa [WShape.lift_self, WShape.lift_nat] at h
                                have step4 : ∀ {t₁ t₂ : Expr} {p₄ : WShape k₄} {lA lB : VLevel}
                                    {mA mB zA zB sA sB : Expr},
                                    lA.WF U → lB.WF U → lA ≈ lB → l₁ ≈ lA →
                                    Der t U Γ₀ mA mB (.forallE (.const natName []) (.sort l₁)) →
                                    (GenLR t quotOn hMod.closed U Γ₀).DefEq mA mB (.forallE (.const natName []) (.sort l₁)) p₁ d₁ →
                                    Der t U Γ₀ mA m₁ (.forallE (.const natName []) (.sort l₁)) →
                                    (GenLR t quotOn hMod.closed U Γ₀).DefEq mA m₁ (.forallE (.const natName []) (.sort l₁)) p₁ d₁ →
                                    Der t U Γ₀ zA zB (.app m₁ (.const natZeroName [])) →
                                    (GenLR t quotOn hMod.closed U Γ₀).DefEq zA zB (.app m₁ (.const natZeroName [])) p₂ d₂ →
                                    Der t U Γ₀ sA sB B₃0 →
                                    (GenLR t quotOn hMod.closed U Γ₀).DefEq sA sB B₃0 p₃ d₃ →
                                    p₄.HasType d₄ → Der t U Γ₀ t₁ t₂ (.const natName []) →
                                    (GenLR t quotOn hMod.closed U Γ₀).DefEq t₁ t₂ (.const natName []) p₄ d₄ →
                                    (GenLR t quotOn hMod.closed U Γ₀).DefEq
                                      (.app (.app (.app (.app (.const natRecName [lA]) mA) zA) sA) t₁)
                                      (.app (.app (.app (.app (.const natRecName [lB]) mB) zB) sB) t₂)
                                      (.app m₁ t₁) (g₄.app p₄) (f₄.app p₄) := by
                                  intro t₁ t₂ p₄ lA lB mA mB zA zB sA sB hlA hlB hlAB hl1A
                                    hmAB hLR_mAB hmA1 hLR_mA1 hzAB hLR_zAB hsAB hLR_sAB hp₄ ht hLR_t
                                  have hp₄_nat : p₄.HasType WShape.nat :=
                                    WShape.HasType.mono_r hd₄_nat WShape.HasType.nat_type hp₄
                                  have hLR_t_nat : (GenLR t quotOn hMod.closed U Γ₀).DefEq t₁ t₂ (.const natName []) p₄ WShape.nat :=
                                    (GenLR t quotOn hMod.closed U Γ₀).mono_r_1 hd₄_nat hp₄ hp₄_nat
                                      ((GenLR t quotOn hMod.closed U Γ₀).nat_iff_ty.2 ⟨.rfl, .rfl, .same, .same⟩) hLR_t
                                  -- Convert `mA, zA, sA` from `m₁`/`l₁` to `mA`/`lA`!
                                  have hconv_l1_lA : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq
                                      (.forallE (.const natName []) (.sort l₁))
                                      (.forallE (.const natName []) (.sort lA)) d₁ :=
                                    GenLR.tyDefEq_forallE hMod.nat_const_typed (Derives.sortDF hl₁ hl₁ rfl)
                                      hMod.nat_const_typed (Derives.sortDF hlA hlA rfl)
                                      .same (TypePath.one (Derives.sortDF hl₁ hlA hl1A)) hd₁_le hp₁.isType
                                      (fun hd _ => GenLR.tyDefEq_nat hd)
                                      (fun _ _ _ _ hc htc =>
                                        ⟨GenLR.tyDefEq_sort rfl hc htc,
                                         GenLR.tyDefEq_sort (Const := Const) (ρ := Valuation.nil) rfl (by
                                           have hs := LE_InterpWith.sort_le hc
                                           rw [vlevelNonZero_congr hl1A] at hs; exact .sort hs) htc,
                                         GenLR.tyDefEq_sort hl1A hc htc⟩)
                                  have hd₁0_lA : LE_Interp0 Valuation.nil d₁.T (.forallE (.const natName []) (.sort lA)) := by
                                    dsimp only [B₁0] at hd₁0
                                    cases hd₁0 with
                                    | bot hb => exact .bot hb
                                    | forallE hb hb' hd hbody hle =>
                                      exact .forallE hb hb' hd (fun x hx => by
                                        have hs := LE_InterpGen.sort_le (hbody x hx)
                                        rw [vlevelNonZero_congr hl1A] at hs; exact .sort hs) hle
                                  have hmAB_lA : Der t U Γ₀ mA mB (.forallE (.const natName []) (.sort lA)) :=
                                    Derives.defeqDF (Derives.forallEDF hMod.nat_const_typed (Derives.sortDF hl₁ hlA hl1A)) hmAB
                                  have hLR_mAB_lA := (GenLR t quotOn hMod.closed U Γ₀).conv hconv_l1_lA hLR_mAB
                                  have hm1A_z : Der t U Γ₀ (.app m₁ (.const natZeroName [])) (.app mA (.const natZeroName [])) (.sort l₁) := by
                                    simpa [Expr.inst] using Derives.appDF hmA1.symm hMod.natZero_typed
                                  have hzAB_mA : Der t U Γ₀ zA zB (.app mA (.const natZeroName [])) :=
                                    Derives.defeqDF hm1A_z hzAB
                                  have hd₂_le_z : d₂.T ≤ TShape.app p₁.T (WShape.zero (n := 0)).T := by
                                    cases hd₂0 with
                                    | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
                                    | app hf harg hle =>
                                      exact TShape.le_trans hle (TShape.app_mono (LE_InterpGen.bvar_iff.1 hf)
                                        (TShape.le_trans (LE_InterpGen.natZero_le harg) WShape.zero_le_zero_T))
                                  have hTy_m1A_z : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (.app m₁ (.const natZeroName []))
                                      (.app mA (.const natZeroName [])) d₂ :=
                                    (GenLR.motive_ty_of_defEq hMod hp₁ hd₁0 ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_mA1)
                                      WShape.HasType.zero_nat hMod.natZero_typed
                                      ⟨.rfl, .same, .rfl, .rfl, hMod.natZero_typed, hMod.natZero_typed⟩
                                      hp₂.isType hd₂_le_z).2.2
                                  have hLR_zAB_mA := (GenLR t quotOn hMod.closed U Γ₀).conv hTy_m1A_z hLR_zAB
                                  -- Convert `hsAB` from `B₃` (at `m₁`) to step-type at `mA`
                                  let BA := Expr.forallE (.const natName [])
                                    (.forallE (.app mA.lift (.bvar 0))
                                      (.app mA.lift.lift (.app (.const natSuccName []) (.bvar 1))))
                                  have hB3_to_BA : Der t U Γ₀ B₃0 BA (.sort (.imax (.succ .zero) (.imax l₁ l₁))) := by
                                    have h1 : Der t U (.cdecl (.const natName []) :: Γ₀) m₁.lift mA.lift (.forallE (.const natName []) (.sort l₁)) := by
                                      simpa [Expr.lift, Expr.liftN] using hmA1.symm.weak hMod.closed (.cdecl (.const natName []))
                                    have hn0 : Der t U (.cdecl (.const natName []) :: Γ₀) (.bvar 0) (.bvar 0) (.const natName []) := by
                                      simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl (.const natName []) :: Γ₀) .zeroC)
                                    have hmn : Der t U (.cdecl (.const natName []) :: Γ₀) (.app m₁.lift (.bvar 0)) (.app mA.lift (.bvar 0)) (.sort l₁) := by
                                      simpa [Expr.inst] using Derives.appDF h1 hn0
                                    let Γ2 := .cdecl (.app m₁.lift (.bvar 0)) :: .cdecl (.const natName []) :: Γ₀
                                    have h2 : Der t U Γ2 m₁.lift.lift mA.lift.lift (.forallE (.const natName []) (.sort l₁)) := by
                                      simpa [Expr.lift, Expr.liftN] using h1.weak hMod.closed (.cdecl (.app m₁.lift (.bvar 0)))
                                    have hn1 : Der t U Γ2 (.bvar 1) (.bvar 1) (.const natName []) := by
                                      simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
                                    have hsn1 : Der t U Γ2 (.app (.const natSuccName []) (.bvar 1)) (.app (.const natSuccName []) (.bvar 1)) (.const natName []) := by
                                      simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hn1
                                    have hmsn : Der t U Γ2 (.app m₁.lift.lift (.app (.const natSuccName []) (.bvar 1)))
                                        (.app mA.lift.lift (.app (.const natSuccName []) (.bvar 1))) (.sort l₁) := by
                                      simpa [Expr.inst] using Derives.appDF h2 hsn1
                                    exact Derives.forallEDF hMod.nat_const_typed (Derives.forallEDF hmn hmsn)
                                  have hsAB_mA : Der t U Γ₀ sA sB BA := Derives.defeqDF hB3_to_BA hsAB
                                  have hd₃_unlift : LE_InterpWith Const (ρ.push p₁.T) d₃.T
                                      (.forallE (.const natName [])
                                        (.forallE (.app (.bvar 1) (.bvar 0))
                                          (.app (.bvar 2) (.app (.const natSuccName []) (.bvar 1))))) := by
                                    have hlift : (Expr.forallE (.const natName [])
                                        (.forallE (.app (.bvar 2) (.bvar 0))
                                          (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))) =
                                        (Expr.forallE (.const natName [])
                                          (.forallE (.app (.bvar 1) (.bvar 0))
                                            (.app (.bvar 2) (.app (.const natSuccName []) (.bvar 1))))).lift := by
                                      simp [Expr.lift, Expr.liftN]
                                    rw [hlift] at hd₃_le; exact LE_InterpWith.weak_iff.1 hd₃_le
                                  have hTy_B3_BA : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq B₃0 BA d₃ :=
                                    GenLR.tyDefEq_stepType hp₁ hd₁0 hmA1.symm ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_mA1) hd₃_unlift hp₃.isType
                                  have hLR_sAB_mA := (GenLR t quotOn hMod.closed U Γ₀).conv hTy_B3_BA hLR_sAB
                                  -- Check `NatRecOut p₂.T p₃.T p₄.T (g₄.app p₄).T` from `hfun_m`!
                                  have hle_out : (g₄.app p₄).T ≤
                                      TShape.app (TShape.app (TShape.app (TShape.app (WShape.lam g₁ hnz₁).T p₁.T) p₂.T) p₃.T) p₄.T := by
                                    have e1 : (WShape.lam g₂ hnz₂).T ≤ TShape.app (WShape.lam g₁ hnz₁).T p₁.T := by
                                      rw [← hg1_eq]; exact (TShape.app_lam_eqv g₁ hnz₁ p₁).2
                                    have e2 : (WShape.lam g₃ hnz₃).T ≤ TShape.app (WShape.lam g₂ hnz₂).T p₂.T := by
                                      rw [← hg2_eq]; exact (TShape.app_lam_eqv g₂ hnz₂ p₂).2
                                    have e3 : (WShape.lam g₄ hnz₄).T ≤ TShape.app (WShape.lam g₃ hnz₃).T p₃.T := by
                                      rw [← hg3_eq]; exact (TShape.app_lam_eqv g₃ hnz₃ p₃).2
                                    have e4 : (g₄.app p₄).T ≤ TShape.app (WShape.lam g₄ hnz₄).T p₄.T :=
                                      (TShape.app_lam_eqv g₄ hnz₄ p₄).2
                                    exact TShape.le_trans e4 (TShape.app_mono
                                      (TShape.le_trans e3 (TShape.app_mono
                                        (TShape.le_trans e2 (TShape.app_mono e1 (TShape.le_refl _)))
                                        (TShape.le_refl _)))
                                      (TShape.le_refl _))
                                  have hrec_out : NatRecOut p₂.T p₃.T p₄.T (g₄.app p₄).T :=
                                    (hfun_m p₁.T p₂.T p₃.T p₄.T).mono_out hle_out
                                  have hf4_le : (f₄.app p₄).T ≤ TShape.app p₁.T p₄.T := by
                                    have h := (LE_InterpWith.forallE_inv' hMod.const_mono hf3_le).2 p₄
                                    cases h with
                                    | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
                                    | app hf harg hle =>
                                      exact TShape.le_trans hle
                                        (TShape.app_mono (LE_InterpWith.bvar_iff.1 hf) (LE_InterpWith.bvar_iff.1 harg))
                                  have hres_mA := GenLR.defEq_natRec_applied hMod hlA hlB hlAB hp₁ hd₁0_lA hp₂ hd₂0 hp₃ hd₃0
                                    hmAB_lA hLR_mAB_lA hzAB_mA hLR_zAB_mA hsAB_mA hLR_sAB_mA hrec_out
                                    hp₄_nat ht hLR_t_nat (TShape.le_refl _) (TShape.le_refl _)
                                    (WShape.HasTypeLam.app htm₄ p₄) hf4_le
                                  -- Convert result type from `mA t₁` back to `m₁ t₁`
                                  have hTy_mA_m1 : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (.app mA t₁) (.app m₁ t₁) (f₄.app p₄) :=
                                    (GenLR.motive_ty_of_defEq hMod hp₁ hd₁0 hLR_mA1 hp₄_nat ht.left
                                      ((GenLR t quotOn hMod.closed U Γ₀).left hLR_t_nat) (WShape.HasTypeLam.app htm₄ p₄).isType hf4_le).2.2
                                  exact (GenLR t quotOn hMod.closed U Γ₀).conv hTy_mA_m1 hres_mA
                                refine GenLRS.defEq_lam_intro ⟨B₄0, F₄0, u₄, v₄, rA₄, pA₄, hB₄, hValB₄, hF₄, hPi₄, ?_, ?_⟩
                                · intro t₁ t₂ p₄ hp₄ ht hLR_t
                                  have hinst_t : F₄0.inst t₁ = .app m₁ t₁ := by
                                    simp [F₄0, Expr.inst, Expr.inst_lift_self, Expr.instVar, Expr.liftN_zero]
                                  rw [hinst_t]
                                  have hmb1 : Der t U Γ₀ mb' m₁ (.forallE (.const natName []) (.sort l₁)) :=
                                    hma'.symm.trans hma1'
                                  have hLR_mb1 := (GenLR t quotOn hMod.closed U Γ₀).trans ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_ma') hLR_ma1'
                                  exact ⟨step4 hla'' hla'' rfl hl1a'' hma'.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_ma')
                                      hma1' hLR_ma1' hza.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_za)
                                      hs.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_s) hp₄ ht hLR_t,
                                    step4 hlb'' hlb'' rfl (hl1a''.trans hlab'') hma'.right
                                      ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_ma')) hmb1 hLR_mb1
                                      hza.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_za))
                                      hs.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_s)) hp₄ ht hLR_t⟩
                                · intro t₁ p₄ hp₄ ht hLR_t
                                  have hinst_t : F₄0.inst t₁ = .app m₁ t₁ := by
                                    simp [F₄0, Expr.inst, Expr.inst_lift_self, Expr.instVar, Expr.liftN_zero]
                                  rw [hinst_t]
                                  exact step4 hla'' hlb'' hlab'' hl1a'' hma' hLR_ma' hma1' hLR_ma1'
                                    hza hLR_za hs hLR_s hp₄ ht hLR_t
                        refine GenLRS.defEq_lam_intro ⟨B₃0, F₃0, u₃, v₃, rA₃, pA₃, hB₃, hValB₃, hF₃, hPi₃, ?_, ?_⟩
                        · intro s₁ s₂ p₃ hp₃ hs hLR_s
                          have hmb1 : Der t U Γ₀ mb m₁ (.forallE (.const natName []) (.sort l₁)) :=
                            hma.symm.trans hma1
                          have hLR_mb1 := (GenLR t quotOn hMod.closed U Γ₀).trans ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_ma) hLR_ma1
                          exact ⟨step3 hla' hla' rfl hl1a' hma.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_ma)
                              hma1 hLR_ma1 hz.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_z) hp₃ hs hLR_s,
                            step3 hlb' hlb' rfl (hl1a'.trans hlab') hma.right
                              ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_ma)) hmb1 hLR_mb1
                              hz.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_z)) hp₃ hs hLR_s⟩
                        · intro s₁ p₃ hp₃ hs hLR_s
                          exact step3 hla' hlb' hlab' hl1a' hma hLR_ma hma1 hLR_ma1 hz hLR_z hp₃ hs hLR_s
                refine GenLRS.defEq_lam_intro ⟨B₂0, F₂0, u₂, v₂, rA₂, pA₂, hB₂, hValB₂, hF₂, hPi₂, ?_, ?_⟩
                · intro z₁ z₂ p₂ hp₂ hz hLR_z
                  exact ⟨step2 hla hla rfl hl1a hm.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_m) hp₂ hz hLR_z hm.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_m),
                    step2 hlb hlb rfl (hl1a.trans hlab) hm.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_m))
                      hp₂ hz hLR_z hm.symm ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_m)⟩
                · intro z₁ p₂ hp₂ hz hLR_z
                  exact step2 hla hlb hlab hl1a hm hLR_m hp₂ hz hLR_z hm.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_m)
        refine GenLRS.defEq_lam_intro ⟨B₁0, F₁0, u₁, v₁, rA, pA, hB₁, hValB₁, hF₁, hPi₁, ?_, ?_⟩
        · intro m₁ m₂ p₁ hp₁ hm hLR_m
          exact ⟨step1 hl₁ hl₁ rfl rfl hp₁ hm hLR_m,
                 step1 hl₂ hl₂ rfl hl_eq hp₁ hm hLR_m⟩
        · intro m₁ p₁ hp₁ hm hLR_m
          exact step1 hl₁ hl₂ hl_eq rfl hp₁ hm hLR_m

omit hMod in
/-- Local `beta3` helper for closed equation telescopes in `natTheory`. -/
private theorem beta3_nat (hMod : HasNatModel Const quotOn t) {U : Nat} {Γ : List LocalDecl}
    {A₁ A₂ A₃ body R a₁ a₂ a₃ : Expr}
    (hA₂ : ∃ u, Der t U (.cdecl A₁ :: Γ) A₂ A₂ (.sort u))
    (hA₃ : ∃ u, Der t U (.cdecl A₂ :: .cdecl A₁ :: Γ) A₃ A₃ (.sort u))
    (hbody : Der t U (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) body body R)
    (ha₁ : Der t U Γ a₁ a₁ A₁)
    (ha₂ : Der t U Γ a₂ a₂ (A₂.inst a₁))
    (ha₃ : Der t U Γ a₃ a₃ ((A₃.inst a₁ 1).inst a₂)) :
    Der t U Γ
      (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ body))) a₁) a₂) a₃)
      (((body.inst a₁ 2).inst a₂ 1).inst a₃)
      (((R.inst a₁ 2).inst a₂ 1).inst a₃) := by
  obtain ⟨u₂, hA₂'⟩ := hA₂
  obtain ⟨u₃, hA₃'⟩ := hA₃
  have hlam3 := Derives.lamDF hA₃' hbody
  have hlam2 := Derives.lamDF hA₂' hlam3
  have h1 := Derives.beta hlam2 ha₁
  have h1_app : Der t U Γ
      (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ body))) a₁) a₂)
      (.app (.lam (A₂.inst a₁) (.lam (A₃.inst a₁ 1) (body.inst a₁ 2))) a₂)
      (.forallE ((A₃.inst a₁ 1).inst a₂) ((R.inst a₁ 2).inst a₂ 1)) := by
    simpa [Expr.inst] using Derives.appDF h1 ha₂
  have hlam3_1 : Der t U (.cdecl (A₂.inst a₁) :: Γ)
      (.lam (A₃.inst a₁ 1) (body.inst a₁ 2)) (.lam (A₃.inst a₁ 1) (body.inst a₁ 2))
      (.forallE (A₃.inst a₁ 1) (R.inst a₁ 2)) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hlam3.supply hMod.closed (d := .cdecl A₁) ha₁ (.succ .zero)
  have h2 := h1_app.trans (Derives.beta hlam3_1 ha₂)
  have h2_app : Der t U Γ
      (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ body))) a₁) a₂) a₃)
      (.app (.lam ((A₃.inst a₁ 1).inst a₂) ((body.inst a₁ 2).inst a₂ 1)) a₃)
      (((R.inst a₁ 2).inst a₂ 1).inst a₃) := by
    simpa [Expr.inst] using Derives.appDF h2 ha₃
  have hbody1 : Der t U (.cdecl (A₃.inst a₁ 1) :: .cdecl (A₂.inst a₁) :: Γ)
      (body.inst a₁ 2) (body.inst a₁ 2) (R.inst a₁ 2) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hbody.supply hMod.closed (d := .cdecl A₁) ha₁ (.succ (.succ .zero))
  have hbody12 : Der t U (.cdecl ((A₃.inst a₁ 1).inst a₂) :: Γ)
      ((body.inst a₁ 2).inst a₂ 1) ((body.inst a₁ 2).inst a₂ 1) ((R.inst a₁ 2).inst a₂ 1) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hbody1.supply hMod.closed (d := .cdecl (A₂.inst a₁)) ha₂ (.succ .zero)
  exact h2_app.trans (Derives.beta hbody12 ha₃)

omit hMod in
/-- Local `beta4` helper for closed equation telescopes in `natTheory`. -/
private theorem beta4_nat (hMod : HasNatModel Const quotOn t) {U : Nat} {Γ : List LocalDecl}
    {A₁ A₂ A₃ A₄ body R a₁ a₂ a₃ a₄ : Expr}
    (hA₂ : ∃ u, Der t U (.cdecl A₁ :: Γ) A₂ A₂ (.sort u))
    (hA₃ : ∃ u, Der t U (.cdecl A₂ :: .cdecl A₁ :: Γ) A₃ A₃ (.sort u))
    (hA₄ : ∃ u, Der t U (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) A₄ A₄ (.sort u))
    (hbody : Der t U (.cdecl A₄ :: .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) body body R)
    (ha₁ : Der t U Γ a₁ a₁ A₁)
    (ha₂ : Der t U Γ a₂ a₂ (A₂.inst a₁))
    (ha₃ : Der t U Γ a₃ a₃ ((A₃.inst a₁ 1).inst a₂))
    (ha₄ : Der t U Γ a₄ a₄ (((A₄.inst a₁ 2).inst a₂ 1).inst a₃)) :
    Der t U Γ
      (.app (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ body)))) a₁) a₂) a₃) a₄)
      ((((body.inst a₁ 3).inst a₂ 2).inst a₃ 1).inst a₄)
      ((((R.inst a₁ 3).inst a₂ 2).inst a₃ 1).inst a₄) := by
  obtain ⟨u₄, hA₄'⟩ := hA₄
  have hlam4 := Derives.lamDF hA₄' hbody
  have h3 := beta3_nat hMod hA₂ hA₃ hlam4 ha₁ ha₂ ha₃
  have h3_app : Der t U Γ
      (.app (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ body)))) a₁) a₂) a₃) a₄)
      (.app (.lam (((A₄.inst a₁ 2).inst a₂ 1).inst a₃) (((body.inst a₁ 3).inst a₂ 2).inst a₃ 1)) a₄)
      ((((R.inst a₁ 3).inst a₂ 2).inst a₃ 1).inst a₄) := by
    simpa [Expr.inst] using Derives.appDF h3 ha₄
  have hbody1 : Der t U (.cdecl (A₄.inst a₁ 2) :: .cdecl (A₃.inst a₁ 1) :: .cdecl (A₂.inst a₁) :: Γ)
      (body.inst a₁ 3) (body.inst a₁ 3) (R.inst a₁ 3) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hbody.supply hMod.closed (d := .cdecl A₁) ha₁ (.succ (.succ (.succ .zero)))
  have hbody12 : Der t U (.cdecl ((A₄.inst a₁ 2).inst a₂ 1) :: .cdecl ((A₃.inst a₁ 1).inst a₂) :: Γ)
      ((body.inst a₁ 3).inst a₂ 2) ((body.inst a₁ 3).inst a₂ 2) ((R.inst a₁ 3).inst a₂ 2) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hbody1.supply hMod.closed (d := .cdecl (A₂.inst a₁)) ha₂ (.succ (.succ .zero))
  have hbody123 : Der t U (.cdecl (((A₄.inst a₁ 2).inst a₂ 1).inst a₃) :: Γ)
      (((body.inst a₁ 3).inst a₂ 2).inst a₃ 1) (((body.inst a₁ 3).inst a₂ 2).inst a₃ 1)
      (((R.inst a₁ 3).inst a₂ 2).inst a₃ 1) := by
    simpa [LocalDecl.inst, Expr.inst] using
      hbody12.supply hMod.closed (d := .cdecl ((A₃.inst a₁ 1).inst a₂)) ha₃ (.succ .zero)
  exact h3_app.trans (Derives.beta hbody123 ha₄)

omit hMod in
private theorem whr_beta3 {Γ : List LocalDecl} {A₁ A₂ A₃ body a₁ a₂ a₃ : Expr} :
    QuotWHRedS quotOn Γ
      (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ body))) a₁) a₂) a₃)
      (((body.inst a₁ 2).inst a₂ 1).inst a₃) := by
  have s1 : QuotWHRedS quotOn Γ
      (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ body))) a₁) a₂) a₃)
      (.app (.app (.lam (A₂.inst a₁) (.lam (A₃.inst a₁ 1) (body.inst a₁ 2))) a₂) a₃) :=
    QuotWHRedS.app (QuotWHRedS.app (QuotWHRedS.single .beta))
  have s2 : QuotWHRedS quotOn Γ
      (.app (.app (.lam (A₂.inst a₁) (.lam (A₃.inst a₁ 1) (body.inst a₁ 2))) a₂) a₃)
      (.app (.lam ((A₃.inst a₁ 1).inst a₂) ((body.inst a₁ 2).inst a₂ 1)) a₃) :=
    QuotWHRedS.app (QuotWHRedS.single .beta)
  exact (s1.trans s2).trans (QuotWHRedS.single .beta)

omit hMod in
private theorem whr_beta4 {Γ : List LocalDecl} {A₁ A₂ A₃ A₄ body a₁ a₂ a₃ a₄ : Expr} :
    QuotWHRedS quotOn Γ
      (.app (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ body)))) a₁) a₂) a₃) a₄)
      ((((body.inst a₁ 3).inst a₂ 2).inst a₃ 1).inst a₄) := by
  have s3 : QuotWHRedS quotOn Γ
      (.app (.app (.app (.app (.lam A₁ (.lam A₂ (.lam A₃ (.lam A₄ body)))) a₁) a₂) a₃) a₄)
      (.app (.lam (((A₄.inst a₁ 2).inst a₂ 1).inst a₃) (((body.inst a₁ 3).inst a₂ 2).inst a₃ 1)) a₄) :=
    QuotWHRedS.app whr_beta3
  exact s3.trans (QuotWHRedS.single .beta)

omit hMod in
/-- Reduction of both sides of `natRecZeroEq` when fully applied to `(m, z, s)`. -/
private theorem natRecZeroEq_side_red (hMod : HasNatModel Const quotOn t) {U : Nat} {Γ : List LocalDecl} {l : VLevel}
    {m z s : Expr} (b : Bool) (hl : l.WF U)
    (hm : Der t U Γ m m (.forallE (.const natName []) (.sort l)))
    (hz : Der t U Γ z z (.app m (.const natZeroName [])))
    (hs : Der t U Γ s s
      (.forallE (.const natName [])
        (.forallE (.app m.lift (.bvar 0))
          (.app m.lift.lift (.app (.const natSuccName []) (.bvar 1)))))) :
    QuotWHRedS quotOn Γ (.app (.app (.app (if b then natRecZeroEq.lhs.instL [l] else natRecZeroEq.rhs.instL [l]) m) z) s) z ∧
    Der t U Γ (.app (.app (.app (if b then natRecZeroEq.lhs.instL [l] else natRecZeroEq.rhs.instL [l]) m) z) s) z
      (.app m (.const natZeroName [])) := by
  let A₁ : Expr := .forallE (.const natName []) (.sort l)
  let A₂ : Expr := .app (.bvar 0) (.const natZeroName [])
  let A₃ : Expr := .forallE (.const natName [])
    (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))
  let R : Expr := .app (.bvar 2) (.const natZeroName [])
  have hA₂_form : Der t U (.cdecl A₁ :: Γ) A₂ A₂ (.sort l) := by
    have hm0 : Der t U (.cdecl A₁ :: Γ) (.bvar 0) (.bvar 0) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl A₁ :: Γ) .zeroC)
    simpa [A₂, Expr.inst] using Derives.appDF hm0 hMod.natZero_typed
  have hA₃_form : Der t U (.cdecl A₂ :: .cdecl A₁ :: Γ) A₃ A₃ (.sort (.imax (.succ .zero) (.imax l l))) := by
    have hm2 : Der t U (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.bvar 2) (.bvar 2) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe)
          (Γ := .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.succ (.succ .zeroC)))
    have hn0 : Der t U (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.bvar 0) (.bvar 0) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe)
          (Γ := .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) .zeroC)
    have hmn : Der t U (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm2 hn0
    let Γ4 := .cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ
    have hm3 : Der t U Γ4 (.bvar 3) (.bvar 3) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ (.succ .zeroC))))
    have hn1 : Der t U Γ4 (.bvar 1) (.bvar 1) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ .zeroC))
    have hsn1 : Der t U Γ4 (.app (.const natSuccName []) (.bvar 1)) (.app (.const natSuccName []) (.bvar 1)) (.const natName []) := by
      simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hn1
    have hmsn : Der t U Γ4 (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))) (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm3 hsn1
    exact Derives.forallEDF hMod.nat_const_typed (Derives.forallEDF hmn hmsn)
  let Γ3 := .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ
  have hctx_m : Der t U Γ3 (.bvar 2) (.bvar 2) A₁ := by
    simpa [Γ3, A₁, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ (.succ .zeroC)))
  have hctx_z : Der t U Γ3 (.bvar 1) (.bvar 1) R := by
    simpa [Γ3, A₂, R, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ .zeroC))
  have hctx_s : Der t U Γ3 (.bvar 0) (.bvar 0) A₃.lift := Derives.bvar .zeroC
  have hz' : Der t U Γ z z (A₂.inst m) := by simpa [A₂, Expr.inst, Expr.instVar, Expr.liftN_zero] using hz
  have hs' : Der t U Γ s s ((A₃.inst m 1).inst z) := by
    simpa [A₃, Expr.inst, Expr.instVar, liftN2_inst1, liftN3_inst2] using hs
  cases b with
  | false =>
    refine ⟨?_, ?_⟩
    · simpa [natRecZeroEq, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
        Expr.inst_lift_self, Expr.liftN_zero] using
        (whr_beta3 (Γ := Γ) (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) (body := .bvar 1) (a₁ := m) (a₂ := z) (a₃ := s))
    · simpa [natRecZeroEq, A₁, A₂, A₃, R, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
        Expr.inst_lift_self, liftN2_inst1, Expr.liftN_zero] using
        beta3_nat hMod ⟨l, hA₂_form⟩ ⟨_, hA₃_form⟩ hctx_z hm hz' hs'
  | true =>
    let lhsBody : Expr :=
      .app (.app (.app (.app (.const natRecName [l]) (.bvar 2)) (.bvar 1)) (.bvar 0)) (.const natZeroName [])
    have hlhsBody : Der t U Γ3 lhsBody lhsBody R := by
      have hr := hMod.natRec_typed (U := U) (Γ := Γ3) hl
      have hr1 := Derives.appDF hr hctx_m
      have hr2 := Derives.appDF hr1 (by
        simpa [natRecType, R, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hctx_z)
      have hr3 := Derives.appDF hr2 (by
        simpa [natRecType, A₃, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hctx_s)
      simpa [lhsBody, natRecType, R, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using
        Derives.appDF hr3 hMod.natZero_typed
    have hred1 : QuotWHRedS quotOn Γ
        (.app (.app (.app (natRecZeroEq.lhs.instL [l]) m) z) s)
        (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.const natZeroName [])) := by
      simpa [natRecZeroEq, lhsBody, A₁, A₂, A₃, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
        Expr.inst_lift_self, liftN2_inst1, Expr.liftN_zero] using
        (whr_beta3 (quotOn := quotOn) (Γ := Γ) (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) (body := lhsBody) (a₁ := m) (a₂ := z) (a₃ := s))
    have hder1 : Der t U Γ
        (.app (.app (.app (natRecZeroEq.lhs.instL [l]) m) z) s)
        (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.const natZeroName []))
        (.app m (.const natZeroName [])) := by
      simpa [natRecZeroEq, lhsBody, A₁, A₂, A₃, R, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
        Expr.inst_lift_self, liftN2_inst1, Expr.liftN_zero] using
        beta3_nat hMod ⟨l, hA₂_form⟩ ⟨_, hA₃_form⟩ hlhsBody hm hz' hs'
    exact ⟨hred1.tail .recZero, hder1.trans (hMod.natRecZero_derives hl hm hz hs)⟩

omit hMod in
/-- Reduction of both sides of `natRecSuccEq` when fully applied to `(m, z, s, k)` to `s k (Nat.rec m z s k)`. -/
private theorem natRecSuccEq_side_red (hMod : HasNatModel Const quotOn t) {U : Nat} {Γ : List LocalDecl} {l : VLevel}
    {m z s k : Expr} (b : Bool) (hl : l.WF U)
    (hm : Der t U Γ m m (.forallE (.const natName []) (.sort l)))
    (hz : Der t U Γ z z (.app m (.const natZeroName [])))
    (hs : Der t U Γ s s
      (.forallE (.const natName [])
        (.forallE (.app m.lift (.bvar 0))
          (.app m.lift.lift (.app (.const natSuccName []) (.bvar 1))))))
    (hk : Der t U Γ k k (.const natName [])) :
    QuotWHRedS quotOn Γ
      (.app (.app (.app (.app (if b then natRecSuccEq.lhs.instL [l] else natRecSuccEq.rhs.instL [l]) m) z) s) k)
      (.app (.app s k) (.app (.app (.app (.app (.const natRecName [l]) m) z) s) k)) ∧
    Der t U Γ
      (.app (.app (.app (.app (if b then natRecSuccEq.lhs.instL [l] else natRecSuccEq.rhs.instL [l]) m) z) s) k)
      (.app (.app s k) (.app (.app (.app (.app (.const natRecName [l]) m) z) s) k))
      (.app m (.app (.const natSuccName []) k)) := by
  let A₁ : Expr := .forallE (.const natName []) (.sort l)
  let A₂ : Expr := .app (.bvar 0) (.const natZeroName [])
  let A₃ : Expr := .forallE (.const natName [])
    (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))
  let A₄ : Expr := .const natName []
  let R : Expr := .app (.bvar 3) (.app (.const natSuccName []) (.bvar 0))
  have hA₂_form : Der t U (.cdecl A₁ :: Γ) A₂ A₂ (.sort l) := by
    have hm0 : Der t U (.cdecl A₁ :: Γ) (.bvar 0) (.bvar 0) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl A₁ :: Γ) .zeroC)
    simpa [A₂, Expr.inst] using Derives.appDF hm0 hMod.natZero_typed
  have hA₃_form : Der t U (.cdecl A₂ :: .cdecl A₁ :: Γ) A₃ A₃ (.sort (.imax (.succ .zero) (.imax l l))) := by
    have hm2 : Der t U (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.bvar 2) (.bvar 2) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe)
          (Γ := .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.succ (.succ .zeroC)))
    have hn0 : Der t U (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.bvar 0) (.bvar 0) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe)
          (Γ := .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) .zeroC)
    have hmn : Der t U (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm2 hn0
    let Γ4 := .cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ
    have hm3 : Der t U Γ4 (.bvar 3) (.bvar 3) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ (.succ .zeroC))))
    have hn1 : Der t U Γ4 (.bvar 1) (.bvar 1) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ .zeroC))
    have hsn1 : Der t U Γ4 (.app (.const natSuccName []) (.bvar 1)) (.app (.const natSuccName []) (.bvar 1)) (.const natName []) := by
      simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hn1
    have hmsn : Der t U Γ4 (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))) (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm3 hsn1
    exact Derives.forallEDF hMod.nat_const_typed (Derives.forallEDF hmn hmsn)
  have hA₄_form : Der t U (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) A₄ A₄ (.sort (.succ .zero)) := hMod.nat_const_typed
  let Γ4 := .cdecl A₄ :: .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ
  have hctx_m : Der t U Γ4 (.bvar 3) (.bvar 3) A₁ := by
    simpa [Γ4, A₁, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ (.succ .zeroC))))
  have hctx_z : Der t U Γ4 (.bvar 2) (.bvar 2) (.app (.bvar 3) (.const natZeroName [])) := by
    simpa [Γ4, A₂, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ .zeroC)))
  have hctx_s : Der t U Γ4 (.bvar 1) (.bvar 1)
      (.forallE (.const natName [])
        (.forallE (.app (.bvar 4) (.bvar 0)) (.app (.bvar 5) (.app (.const natSuccName []) (.bvar 1))))) := by
    simpa [Γ4, A₃, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
      (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ .zeroC))
  have hctx_n : Der t U Γ4 (.bvar 0) (.bvar 0) (.const natName []) := by
    simpa [Γ4, A₄, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) .zeroC)
  have hr3 : Der t U Γ4
      (.app (.app (.app (.const natRecName [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
      (.app (.app (.app (.const natRecName [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
      (.forallE (.const natName []) (.app (.bvar 4) (.bvar 0))) := by
    have hr := hMod.natRec_typed (U := U) (Γ := Γ4) hl
    have hr1 := Derives.appDF hr hctx_m
    have hr2 := Derives.appDF hr1 (by
      simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hctx_z)
    simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using
      Derives.appDF hr2 (by
        simpa [natRecType, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using hctx_s)
  have hz' : Der t U Γ z z (A₂.inst m) := by simpa [A₂, Expr.inst, Expr.instVar, Expr.liftN_zero] using hz
  have hs' : Der t U Γ s s ((A₃.inst m 1).inst z) := by
    simpa [A₃, Expr.inst, Expr.instVar, liftN2_inst1, liftN3_inst2] using hs
  have hk' : Der t U Γ k k (((A₄.inst m 2).inst z 1).inst s) := by simpa [A₄, Expr.inst] using hk
  cases b with
  | false =>
    let recK : Expr := .app (.app (.app (.app (.const natRecName [l]) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)
    let rhsBody : Expr := .app (.app (.bvar 1) (.bvar 0)) recK
    have hrecK : Der t U Γ4 recK recK (.app (.bvar 3) (.bvar 0)) := by
      simpa [recK, Expr.inst, Expr.instVar, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using Derives.appDF hr3 hctx_n
    have hrhsBody : Der t U Γ4 rhsBody rhsBody R := by
      have hs1 : Der t U Γ4 (.app (.bvar 1) (.bvar 0)) (.app (.bvar 1) (.bvar 0))
          (.forallE (.app (.bvar 3) (.bvar 0)) (.app (.bvar 4) (.app (.const natSuccName []) (.bvar 1)))) := by
        simpa [Expr.inst, Expr.instVar, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using Derives.appDF hctx_s hctx_n
      simpa [rhsBody, R, Expr.inst, Expr.instVar, Expr.liftN_zero] using Derives.appDF hs1 hrecK
    refine ⟨?_, ?_⟩
    · simpa [natRecSuccEq, rhsBody, recK, A₁, A₂, A₃, A₄, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
        Expr.inst_lift_self, lift2_inst1, liftN2_inst1, liftN3_inst1, liftN3_inst2, Expr.liftN_zero] using
        (whr_beta4 (quotOn := quotOn) (Γ := Γ) (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) (A₄ := A₄) (body := rhsBody)
          (a₁ := m) (a₂ := z) (a₃ := s) (a₄ := k))
    · simpa [natRecSuccEq, rhsBody, recK, A₁, A₂, A₃, A₄, R, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
        Expr.inst_lift_self, lift2_inst1, liftN2_inst1, liftN3_inst1, liftN3_inst2, Expr.liftN_zero] using
        beta4_nat hMod ⟨l, hA₂_form⟩ ⟨_, hA₃_form⟩ ⟨_, hA₄_form⟩ hrhsBody hm hz' hs' hk'
  | true =>
    let lhsBody : Expr :=
      .app (.app (.app (.app (.const natRecName [l]) (.bvar 3)) (.bvar 2)) (.bvar 1))
        (.app (.const natSuccName []) (.bvar 0))
    have hsn : Der t U Γ4 (.app (.const natSuccName []) (.bvar 0)) (.app (.const natSuccName []) (.bvar 0)) (.const natName []) := by
      simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hctx_n
    have hlhsBody : Der t U Γ4 lhsBody lhsBody R := by
      simpa [lhsBody, R, Expr.inst, Expr.instVar, Expr.liftN, Expr.liftN_bvar, Expr.liftN_zero] using Derives.appDF hr3 hsn
    have hred1 : QuotWHRedS quotOn Γ
        (.app (.app (.app (.app (natRecSuccEq.lhs.instL [l]) m) z) s) k)
        (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.app (.const natSuccName []) k)) := by
      simpa [natRecSuccEq, lhsBody, A₁, A₂, A₃, A₄, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
        Expr.inst_lift_self, lift2_inst1, liftN2_inst1, liftN3_inst1, liftN3_inst2, Expr.liftN_zero] using
        (whr_beta4 (quotOn := quotOn) (Γ := Γ) (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) (A₄ := A₄) (body := lhsBody)
          (a₁ := m) (a₂ := z) (a₃ := s) (a₄ := k))
    have hder1 : Der t U Γ
        (.app (.app (.app (.app (natRecSuccEq.lhs.instL [l]) m) z) s) k)
        (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.app (.const natSuccName []) k))
        (.app m (.app (.const natSuccName []) k)) := by
      simpa [natRecSuccEq, lhsBody, A₁, A₂, A₃, A₄, R, Expr.instL, VLevel.inst, Expr.inst, Expr.instVar,
        Expr.inst_lift_self, lift2_inst1, liftN2_inst1, liftN3_inst1, liftN3_inst2, Expr.liftN_zero] using
        beta4_nat hMod ⟨l, hA₂_form⟩ ⟨_, hA₃_form⟩ ⟨_, hA₄_form⟩ hlhsBody hm hz' hs' hk'
    exact ⟨hred1.tail .recSucc, hder1.trans (hMod.natRecSucc_derives hl hm hz hs hk)⟩

/-- Helper: `TyDefEq` for `natRecZeroEq.type.instL [l]`. -/
theorem GenLR.tyDefEq_natRecZeroEqType {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    {l : VLevel} {a : WShape n} (hl : l.WF U)
    (ha : LE_InterpWith Const ρ a.T (natRecZeroEq.type.instL [l])) (hta : a.HasType WShape.type) :
    (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (natRecZeroEq.type.instL [l]) (natRecZeroEq.type.instL [l]) a := by
  let A₁ : Expr := .forallE (.const natName []) (.sort l)
  let A₂ : Expr := .app (.bvar 0) (.const natZeroName [])
  let A₃ : Expr := .forallE (.const natName [])
    (.forallE (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))
  let R : Expr := .app (.bvar 2) (.const natZeroName [])
  have hA₁ : Der t U Γ₀ A₁ A₁ (.sort (.imax (.succ .zero) (.succ l))) :=
    Derives.forallEDF hMod.nat_const_typed (Derives.sortDF hl hl rfl)
  have hA₂_form : ∀ {Γ : List LocalDecl}, Der t U (.cdecl A₁ :: Γ) A₂ A₂ (.sort l) := by
    intro Γ
    have hm0 : Der t U (.cdecl A₁ :: Γ) (.bvar 0) (.bvar 0) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl A₁ :: Γ) .zeroC)
    simpa [A₂, Expr.inst] using Derives.appDF hm0 hMod.natZero_typed
  have hA₃_form : ∀ {Γ : List LocalDecl}, Der t U (.cdecl A₂ :: .cdecl A₁ :: Γ) A₃ A₃ (.sort (.imax (.succ .zero) (.imax l l))) := by
    intro Γ
    have hm2 : Der t U (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.bvar 2) (.bvar 2) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe)
          (Γ := .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.succ (.succ .zeroC)))
    have hn0 : Der t U (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.bvar 0) (.bvar 0) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe)
          (Γ := .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) .zeroC)
    have hmn : Der t U (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm2 hn0
    let Γ4 := .cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ
    have hm3 : Der t U Γ4 (.bvar 3) (.bvar 3) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ (.succ .zeroC))))
    have hn1 : Der t U Γ4 (.bvar 1) (.bvar 1) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ .zeroC))
    have hsn1 : Der t U Γ4 (.app (.const natSuccName []) (.bvar 1)) (.app (.const natSuccName []) (.bvar 1)) (.const natName []) := by
      simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hn1
    have hmsn : Der t U Γ4 (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))) (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm3 hsn1
    exact Derives.forallEDF hMod.nat_const_typed (Derives.forallEDF hmn hmsn)
  have hR_form : ∀ {Γ : List LocalDecl}, Der t U (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) R R (.sort l) := by
    intro Γ
    have hm2 : Der t U (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.bvar 2) (.bvar 2) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.succ (.succ .zeroC)))
    simpa [R, Expr.inst] using Derives.appDF hm2 hMod.natZero_typed
  have hRest1 : Der t U (.cdecl A₁ :: Γ₀) (.forallE A₂ (.forallE A₃ R)) (.forallE A₂ (.forallE A₃ R))
      (.sort (.imax l (.imax (.imax (.succ .zero) (.imax l l)) l))) :=
    Derives.forallEDF hA₂_form (Derives.forallEDF hA₃_form hR_form)
  change (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (.forallE A₁ (.forallE A₂ (.forallE A₃ R)))
    (.forallE A₁ (.forallE A₂ (.forallE A₃ R))) a
  have ha' : LE_InterpWith Const ρ a.T (.forallE A₁ (.forallE A₂ (.forallE A₃ R))) := ha
  refine GenLR.tyDefEq_forallE hA₁ hRest1 hA₁ hRest1 .same .same ha' hta
    (fun hd htd => GenLR.tyDefEq_motiveType hl hd htd) ?_
  intro k₁ d₁ p₁ c₁ m₁ m₂ hd₁ hp₁ hm hLR_m hc₁ htc₁
  have hnr1 : OnlyNatNoRec A₁ := by simp [A₁, OnlyNatNoRec]
  have hd₁0 : LE_Interp0 Valuation.nil d₁.T A₁ :=
    LE_InterpGen.closed_eq (k := 0) ⟨trivial, trivial⟩ (fun _ h => absurd h (Nat.not_lt_zero _))
      (hMod.le_interp_to0 hnr1 hd₁)
  have layer2 : ∀ {ma mb : Expr},
      Der t U Γ₀ ma mb A₁ → (GenLR t quotOn hMod.closed U Γ₀).DefEq ma mb A₁ p₁ d₁ →
      (GenLR t quotOn hMod.closed U Γ₀).TyDefEq ((Expr.forallE A₂ (.forallE A₃ R)).inst ma)
        ((Expr.forallE A₂ (.forallE A₃ R)).inst mb) c₁ := by
    intro ma mb hma hLR_ma
    have hma_z : Der t U Γ₀ (.app ma (.const natZeroName [])) (.app mb (.const natZeroName [])) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hma hMod.natZero_typed
    have hRest2_form : ∀ {m0 : Expr}, Der t U Γ₀ m0 m0 A₁ →
        Der t U (.cdecl (.app m0 (.const natZeroName [])) :: Γ₀)
          (.forallE (A₃.inst m0 1) (R.inst m0 2)) (.forallE (A₃.inst m0 1) (R.inst m0 2))
          (.sort (.imax (.imax (.succ .zero) (.imax l l)) l)) := by
      intro m0 hm0
      simpa [A₂, LocalDecl.inst, Expr.inst, Expr.instVar, Expr.liftN_zero] using
        (Derives.forallEDF hA₃_form hR_form).supply hMod.closed (d := .cdecl A₁) hm0 (.succ .zero)
    have hRest2_eq : Path t U (.cdecl (.app ma (.const natZeroName [])) :: Γ₀)
        (.forallE (A₃.inst ma 1) (R.inst ma 2)) (.forallE (A₃.inst mb 1) (R.inst mb 2)) := by
      let Γ1 := .cdecl (.app ma (.const natZeroName [])) :: Γ₀
      have hma1 : Der t U Γ1 ma.lift mb.lift A₁ := by
        simpa [A₁, Expr.lift, Expr.liftN] using hma.weak hMod.closed (.cdecl (.app ma (.const natZeroName [])))
      let Γ2 := .cdecl (.const natName []) :: Γ1
      have hma2 : Der t U Γ2 ma.lift.lift mb.lift.lift A₁ := by
        simpa [A₁, Expr.lift, Expr.liftN] using hma1.weak hMod.closed (.cdecl (.const natName []))
      have hn0 : Der t U Γ2 (.bvar 0) (.bvar 0) (.const natName []) := by
        simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) .zeroC)
      have hmn : Der t U Γ2 (.app ma.lift.lift (.bvar 0)) (.app mb.lift.lift (.bvar 0)) (.sort l) := by
        simpa [Expr.inst] using Derives.appDF hma2 hn0
      let Γ3 := .cdecl (.app ma.lift.lift (.bvar 0)) :: Γ2
      have hma3 : Der t U Γ3 ma.lift.lift.lift mb.lift.lift.lift A₁ := by
        simpa [A₁, Expr.lift, Expr.liftN] using hma2.weak hMod.closed (.cdecl (.app ma.lift.lift (.bvar 0)))
      have hn1 : Der t U Γ3 (.bvar 1) (.bvar 1) (.const natName []) := by
        simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ .zeroC))
      have hsn1 : Der t U Γ3 (.app (.const natSuccName []) (.bvar 1)) (.app (.const natSuccName []) (.bvar 1)) (.const natName []) := by
        simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hn1
      have hmsn : Der t U Γ3 (.app ma.lift.lift.lift (.app (.const natSuccName []) (.bvar 1)))
          (.app mb.lift.lift.lift (.app (.const natSuccName []) (.bvar 1))) (.sort l) := by
        simpa [Expr.inst] using Derives.appDF hma3 hsn1
      have hA3_eq : Der t U Γ1 (A₃.inst ma 1) (A₃.inst mb 1) (.sort (.imax (.succ .zero) (.imax l l))) := by
        simpa [A₃, Expr.inst, Expr.instVar, liftN_two_eq, liftN_three_eq] using
          Derives.forallEDF hMod.nat_const_typed (Derives.forallEDF hmn hmsn)
      let Γs := .cdecl (A₃.inst ma 1) :: Γ1
      have hma_s : Der t U Γs ma.lift.lift mb.lift.lift A₁ := by
        simpa [A₁, Expr.lift, Expr.liftN] using hma1.weak hMod.closed (.cdecl (A₃.inst ma 1))
      have hR_eq : Der t U Γs (R.inst ma 2) (R.inst mb 2) (.sort l) := by
        simpa [R, Expr.inst, Expr.instVar, liftN_two_eq] using Derives.appDF hma_s hMod.natZero_typed
      exact TypePath.one (Derives.forallEDF hA3_eq hR_eq)
    have hinst_eq : ∀ (m0 : Expr), (Expr.forallE A₂ (.forallE A₃ R)).inst m0 =
        .forallE (.app m0 (.const natZeroName [])) (.forallE (A₃.inst m0 1) (R.inst m0 2)) := by
      intro m0; simp [A₂, Expr.inst, Expr.instVar, Expr.liftN_zero]
    rw [hinst_eq ma, hinst_eq mb]
    refine GenLR.tyDefEq_forallE hma_z.left (hRest2_form hma.left) hma_z.right (hRest2_form hma.right)
      (TypePath.one hma_z) hRest2_eq hc₁ htc₁ ?_ ?_
    · intro k₂ d₂ hd₂ htd₂
      dsimp only [A₂] at hd₂
      have hd₂_le : d₂.T ≤ TShape.app p₁.T (WShape.zero (n := 0)).T := by
        cases hd₂ with
        | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
        | app hf harg hle =>
          exact TShape.le_trans hle (TShape.app_mono (LE_InterpWith.bvar_iff.1 hf)
            (TShape.le_trans (hMod.natZero_le harg) WShape.zero_le_zero_T))
      exact (GenLR.motive_ty_of_defEq hMod hp₁ hd₁0 hLR_ma WShape.HasType.zero_nat hMod.natZero_typed
        ⟨.rfl, .same, .rfl, .rfl, hMod.natZero_typed, hMod.natZero_typed⟩ htd₂ hd₂_le).2.2
    · intro k₂ d₂ p₂ c₂ z₁ z₂ _ _ _ _ hc₂ htc₂
      have hA3_inst : ∀ (m0 z0 : Expr), (A₃.inst m0 1).inst z0 =
          .forallE (.const natName [])
            (.forallE (.app m0.lift (.bvar 0)) (.app m0.lift.lift (.app (.const natSuccName []) (.bvar 1)))) := by
        intro m0 z0; simp [A₃, Expr.inst, Expr.instVar, liftN2_inst1, liftN3_inst2]
      have hR_inst : ∀ (m0 z0 : Expr), (R.inst m0 2).inst z0 1 = .app m0.lift (.const natZeroName []) := by
        intro m0 z0; simp [R, Expr.inst, Expr.instVar, liftN2_inst1]
      have layer3 : ∀ {mL mR : Expr},
          Der t U Γ₀ mL mR A₁ → (GenLR t quotOn hMod.closed U Γ₀).DefEq mL mR A₁ p₁ d₁ →
          (GenLR t quotOn hMod.closed U Γ₀).TyDefEq
            (.forallE (.forallE (.const natName [])
              (.forallE (.app mL.lift (.bvar 0)) (.app mL.lift.lift (.app (.const natSuccName []) (.bvar 1)))))
              (.app mL.lift (.const natZeroName [])))
            (.forallE (.forallE (.const natName [])
              (.forallE (.app mR.lift (.bvar 0)) (.app mR.lift.lift (.app (.const natSuccName []) (.bvar 1)))))
              (.app mR.lift (.const natZeroName []))) c₂ := by
        intro mL mR hmLR hLR_mLR
        have hstep_eq : Der t U Γ₀
            (.forallE (.const natName [])
              (.forallE (.app mL.lift (.bvar 0)) (.app mL.lift.lift (.app (.const natSuccName []) (.bvar 1)))))
            (.forallE (.const natName [])
              (.forallE (.app mR.lift (.bvar 0)) (.app mR.lift.lift (.app (.const natSuccName []) (.bvar 1)))))
            (.sort (.imax (.succ .zero) (.imax l l))) := by
          have h1 : Der t U (.cdecl (.const natName []) :: Γ₀) mL.lift mR.lift A₁ := by
            simpa [A₁, Expr.lift, Expr.liftN] using hmLR.weak hMod.closed (.cdecl (.const natName []))
          have hn0 : Der t U (.cdecl (.const natName []) :: Γ₀) (.bvar 0) (.bvar 0) (.const natName []) := by
            simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl (.const natName []) :: Γ₀) .zeroC)
          have hmn : Der t U (.cdecl (.const natName []) :: Γ₀) (.app mL.lift (.bvar 0)) (.app mR.lift (.bvar 0)) (.sort l) := by
            simpa [Expr.inst] using Derives.appDF h1 hn0
          let Γ2 := .cdecl (.app mL.lift (.bvar 0)) :: .cdecl (.const natName []) :: Γ₀
          have h2 : Der t U Γ2 mL.lift.lift mR.lift.lift A₁ := by
            simpa [A₁, Expr.lift, Expr.liftN] using h1.weak hMod.closed (.cdecl (.app mL.lift (.bvar 0)))
          have hn1 : Der t U Γ2 (.bvar 1) (.bvar 1) (.const natName []) := by
            simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
          have hsn1 : Der t U Γ2 (.app (.const natSuccName []) (.bvar 1)) (.app (.const natSuccName []) (.bvar 1)) (.const natName []) := by
            simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hn1
          have hmsn : Der t U Γ2 (.app mL.lift.lift (.app (.const natSuccName []) (.bvar 1)))
              (.app mR.lift.lift (.app (.const natSuccName []) (.bvar 1))) (.sort l) := by
            simpa [Expr.inst] using Derives.appDF h2 hsn1
          exact Derives.forallEDF hMod.nat_const_typed (Derives.forallEDF hmn hmsn)
        have hR_step : ∀ {S : Expr} {ma' mb' : Expr}, Der t U Γ₀ ma' mb' A₁ →
            Der t U (.cdecl S :: Γ₀) (.app ma'.lift (.const natZeroName [])) (.app mb'.lift (.const natZeroName [])) (.sort l) := by
          intro S ma' mb' h
          have h1 : Der t U (.cdecl S :: Γ₀) ma'.lift mb'.lift A₁ := by
            simpa [A₁, Expr.lift, Expr.liftN] using h.weak hMod.closed (.cdecl S)
          simpa [Expr.inst] using Derives.appDF h1 hMod.natZero_typed
        refine GenLR.tyDefEq_forallE hstep_eq.left (hR_step hmLR.left) hstep_eq.right (hR_step hmLR.right)
          (TypePath.one hstep_eq) (TypePath.one (hR_step hmLR)) hc₂ htc₂ ?_ ?_
        · intro k₃ d₃ hd₃ htd₃
          have hA3_lift : A₃ = (Expr.forallE (.const natName [])
              (.forallE (.app (.bvar 1) (.bvar 0))
                (.app (.bvar 2) (.app (.const natSuccName []) (.bvar 1))))).lift := by
            simp [A₃, Expr.lift, Expr.liftN]
          rw [hA3_lift] at hd₃
          exact GenLR.tyDefEq_stepType hp₁ hd₁0 hmLR hLR_mLR (LE_InterpWith.weak_iff.1 hd₃) htd₃
        · intro k₃ d₃ p₃ c₃ s₁ s₂ _ _ _ _ hc₃ htc₃
          dsimp only [R] at hc₃
          have hc₃_le : c₃.T ≤ TShape.app p₁.T (WShape.zero (n := 0)).T := by
            cases hc₃ with
            | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
            | app hf harg hle =>
              exact TShape.le_trans hle (TShape.app_mono (LE_InterpWith.bvar_iff.1 hf)
                (TShape.le_trans (hMod.natZero_le harg) WShape.zero_le_zero_T))
          simp only [Expr.inst, Expr.inst_lift_self]
          exact GenLR.motive_ty_of_defEq hMod hp₁ hd₁0 hLR_mLR WShape.HasType.zero_nat hMod.natZero_typed
            ⟨.rfl, .same, .rfl, .rfl, hMod.natZero_typed, hMod.natZero_typed⟩ htc₃ hc₃_le
      simp only [Expr.inst, hA3_inst, hR_inst]
      exact ⟨layer3 hma.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_ma),
             layer3 hma.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_ma)),
             layer3 hma hLR_ma⟩
  exact ⟨layer2 hm hLR_m, layer2 hm hLR_m, layer2 hm.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_m)⟩

/-- Adequacy for any pair of sides (`b₁, b₂ : Bool`) of `natRecZeroEq` at level `l`. -/
theorem GenLR.defEq_natRecZeroEq {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    {l : VLevel} {m a : WShape n} (b₁ b₂ : Bool) (hl : l.WF U)
    (hM : LE_InterpWith Const ρ m.T (natRecZeroEq.lhs.instL [l]))
    (hA : LE_InterpWith Const ρ a.T (natRecZeroEq.type.instL [l]))
    (hmem : m.HasType a) :
    (GenLR t quotOn hMod.closed U Γ₀).DefEq
      (if b₁ then natRecZeroEq.lhs.instL [l] else natRecZeroEq.rhs.instL [l])
      (if b₂ then natRecZeroEq.lhs.instL [l] else natRecZeroEq.rhs.instL [l])
      (natRecZeroEq.type.instL [l]) m a := by
  have hMrhs : LE_InterpWith Const ρ m.T (natRecZeroEq.rhs.instL [l]) :=
    (hMod.le_interp_iff_nat (by simp [natRecZeroEq, Expr.instL, OnlyNat])).2
      (natRecZeroEq_sound.1.1 ((hMod.le_interp_iff_nat (by simp [natRecZeroEq, Expr.instL, OnlyNat])).1 hM))
  have hTy_all := GenLR.tyDefEq_natRecZeroEqType (quotOn := quotOn) (t := t) (U := U) (Γ₀ := Γ₀) hl hA hmem.isType
  cases n with
  | zero =>
    have hbot : a = WShape.bot := LE_InterpWith.forallE_shape_cases0 hA
    subst hbot; trivial
  | succ k₁ =>
    rcases LE_InterpWith.forallE_shape_casesS hA hmem.isType with rfl | ⟨d₁, f₁, rfl, _⟩
    · trivial
    · rcases WShape.HasType.forallE_inv hmem with rfl | ⟨g₁, hnz₁, rfl, htm₁⟩
      · trivial
      · obtain ⟨B₁, F₁, B₁', F₁', u₁, v₁, _, _, rA, rB, pA, _, _, _, hB₁, hF₁, _, _, hValB₁, hPi₁⟩ := GenLRS.tyDefEq_forallE_inv hTy_all
        let B₁0 : Expr := .forallE (.const natName []) (.sort l)
        let F₁0 : Expr :=
          .forallE (.app (.bvar 0) (.const natZeroName []))
            (.forallE
              (.forallE (.const natName [])
                (.forallE (.app (.bvar 2) (.bvar 0))
                  (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))))
              (.app (.bvar 2) (.const natZeroName [])))
        have hEq1 : Expr.forallE B₁0 F₁0 = Expr.forallE B₁ F₁ := QuotWHNF.forallE.whRedS rA
        injection hEq1 with hB1eq hF1eq; subst hB1eq; subst hF1eq
        have hEq1' : Expr.forallE B₁0 F₁0 = Expr.forallE B₁' F₁' := QuotWHNF.forallE.whRedS rB
        injection hEq1' with hB1eq' hF1eq'; subst hB1eq'; subst hF1eq'
        have hd₁_le : LE_InterpWith Const ρ d₁.T B₁0 := (LE_InterpWith.forallE_inv hMod.const_mono hA).1
        have hnr1 : OnlyNatNoRec B₁0 := by simp [B₁0, OnlyNatNoRec]
        have hd₁0 : LE_Interp0 Valuation.nil d₁.T B₁0 :=
          LE_InterpGen.closed_eq (k := 0) ⟨trivial, trivial⟩ (fun _ h => absurd h (Nat.not_lt_zero _))
            (hMod.le_interp_to0 hnr1 hd₁_le)
        have hMrhs1 : LE_InterpWith Const ρ (WShape.lam' g₁).T (natRecZeroEq.rhs.instL [l]) := by
          unfold WShape.lam'; simp only [hnz₁, dite_true]; exact hMrhs
        let E (b : Bool) : Expr := if b then natRecZeroEq.lhs.instL [l] else natRecZeroEq.rhs.instL [l]
        have step1 : ∀ {m₁ m₂ : Expr} {p₁ : WShape k₁} (ba bb : Bool),
            p₁.HasType d₁ → Der t U Γ₀ m₁ m₂ B₁0 → (GenLR t quotOn hMod.closed U Γ₀).DefEq m₁ m₂ B₁0 p₁ d₁ →
            (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app (E ba) m₁) (.app (E bb) m₂) (F₁0.inst m₁) (g₁.app p₁) (f₁.app p₁) := by
          intro m₁ m₂ p₁ ba bb hp₁ hm hLR_m
          have hgp1_ht : (g₁.app p₁).HasType (f₁.app p₁) := WShape.HasTypeLam.app htm₁ p₁
          have hf1_le : LE_InterpWith Const (ρ.push p₁.T) (f₁.app p₁).T F₁0 := (LE_InterpWith.forallE_inv' hMod.const_mono hA).2 p₁
          have hg1_rhs : LE_InterpWith Const (ρ.push p₁.T) (g₁.app p₁).T
              (.lam (.app (.bvar 0) (.const natZeroName []))
                (.lam (.forallE (.const natName [])
                  (.forallE (.app (.bvar 2) (.bvar 0))
                    (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))) (.bvar 1))) :=
            LE_InterpWith.lam_inv' hMod.const_mono hMrhs1 p₁
          have hTy_F1 : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (F₁0.inst m₁) (F₁0.inst m₁) (f₁.app p₁) :=
            hPi₁.2 hp₁ hm.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_m)
          cases k₁ with
          | zero =>
            have hbot : f₁.app p₁ = WShape.bot := LE_InterpWith.forallE_shape_cases0 hf1_le
            rw [hbot]; trivial
          | succ k₂ =>
            generalize hf1_eq : f₁.app p₁ = a_2 at hgp1_ht hf1_le hTy_F1
            generalize hg1_eq : g₁.app p₁ = m_2 at hgp1_ht hg1_rhs
            rcases LE_InterpWith.forallE_shape_casesS hf1_le hgp1_ht.isType with rfl | ⟨d₂, f₂, rfl, _⟩
            · trivial
            · rcases WShape.HasType.forallE_inv hgp1_ht with rfl | ⟨g₂, hnz₂, rfl, htm₂⟩
              · trivial
              · let B₂0 : Expr := .app m₁ (.const natZeroName [])
                let F₂0 : Expr :=
                  .forallE
                    (.forallE (.const natName [])
                      (.forallE (.app m₁.lift.lift (.bvar 0))
                        (.app m₁.lift.lift.lift (.app (.const natSuccName []) (.bvar 1)))))
                    (.app m₁.lift.lift (.const natZeroName []))
                have hF1_inst : F₁0.inst m₁ = .forallE B₂0 F₂0 := by
                  simp [F₁0, B₂0, F₂0, Expr.inst, Expr.instVar, liftN_two_eq, liftN_three_eq, Expr.liftN_zero]
                obtain ⟨B₂, F₂, B₂', F₂', u₂, v₂, _, _, rA₂, rB₂, pA₂, _, _, _, hB₂, hF₂, _, _, hValB₂, hPi₂⟩ := GenLRS.tyDefEq_forallE_eq_inv hF1_inst hTy_F1
                have hEq2 : Expr.forallE B₂0 F₂0 = Expr.forallE B₂ F₂ := QuotWHNF.forallE.whRedS (hF1_inst ▸ rA₂)
                injection hEq2 with hB2eq hF2eq; subst hB2eq; subst hF2eq
                have hEq2' : Expr.forallE B₂0 F₂0 = Expr.forallE B₂' F₂' := QuotWHNF.forallE.whRedS (hF1_inst ▸ rB₂)
                injection hEq2' with hB2eq' hF2eq'; subst hB2eq'; subst hF2eq'
                have hd₂_le : LE_InterpWith Const (ρ.push p₁.T) d₂.T (.app (.bvar 0) (.const natZeroName [])) :=
                  (LE_InterpWith.forallE_inv hMod.const_mono hf1_le).1
                have hg2_rhs : LE_InterpWith Const (ρ.push p₁.T) (WShape.lam' g₂).T
                    (.lam (.app (.bvar 0) (.const natZeroName []))
                      (.lam (.forallE (.const natName [])
                        (.forallE (.app (.bvar 2) (.bvar 0))
                          (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))) (.bvar 1))) := by
                  unfold WShape.lam'; simp only [hnz₂, dite_true]; exact hg1_rhs
                have step2 : ∀ {z₁ z₂ : Expr} {p₂ : WShape k₂} (ba' bb' : Bool) {ma mb : Expr},
                    Der t U Γ₀ ma mb B₁0 → (GenLR t quotOn hMod.closed U Γ₀).DefEq ma mb B₁0 p₁ d₁ →
                    Der t U Γ₀ ma m₁ B₁0 → (GenLR t quotOn hMod.closed U Γ₀).DefEq ma m₁ B₁0 p₁ d₁ →
                    p₂.HasType d₂ → Der t U Γ₀ z₁ z₂ B₂0 → (GenLR t quotOn hMod.closed U Γ₀).DefEq z₁ z₂ B₂0 p₂ d₂ →
                    (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app (.app (E ba') ma) z₁) (.app (.app (E bb') mb) z₂)
                      (F₂0.inst z₁) (g₂.app p₂) (f₂.app p₂) := by
                  intro z₁ z₂ p₂ ba' bb' ma mb hma hLR_ma hma1 hLR_ma1 hp₂ hz hLR_z
                  have hgp2_ht : (g₂.app p₂).HasType (f₂.app p₂) := WShape.HasTypeLam.app htm₂ p₂
                  have hf2_le : LE_InterpWith Const ((ρ.push p₁.T).push p₂.T) (f₂.app p₂).T
                      (.forallE
                        (.forallE (.const natName [])
                          (.forallE (.app (.bvar 2) (.bvar 0))
                            (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))))
                        (.app (.bvar 2) (.const natZeroName []))) :=
                    (LE_InterpWith.forallE_inv' hMod.const_mono hf1_le).2 p₂
                  have hg2_p2_rhs : LE_InterpWith Const ((ρ.push p₁.T).push p₂.T) (g₂.app p₂).T
                      (.lam (.forallE (.const natName [])
                        (.forallE (.app (.bvar 2) (.bvar 0))
                          (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))) (.bvar 1)) :=
                    LE_InterpWith.lam_inv' hMod.const_mono hg2_rhs p₂
                  have hTy_F2 : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (F₂0.inst z₁) (F₂0.inst z₁) (f₂.app p₂) :=
                    hPi₂.2 hp₂ hz.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_z)
                  let B₃0 : Expr :=
                    .forallE (.const natName [])
                      (.forallE (.app m₁.lift (.bvar 0))
                        (.app m₁.lift.lift (.app (.const natSuccName []) (.bvar 1))))
                  let F₃0 : Expr := .app m₁.lift (.const natZeroName [])
                  have hF2_inst : F₂0.inst z₁ = .forallE B₃0 F₃0 := by
                    simp [F₂0, B₃0, F₃0, Expr.inst, Expr.instVar, lift2_inst1, lift3_inst2]
                  cases k₂ with
                  | zero =>
                    have hbot : f₂.app p₂ = WShape.bot := LE_InterpWith.forallE_shape_cases0 hf2_le
                    rw [hbot]; trivial
                  | succ k₃ =>
                    generalize hf2_eq : f₂.app p₂ = a_3 at hgp2_ht hf2_le hTy_F2
                    generalize hg2_eq : g₂.app p₂ = m_3 at hgp2_ht hg2_p2_rhs
                    rcases LE_InterpWith.forallE_shape_casesS hf2_le hgp2_ht.isType with rfl | ⟨d₃, f₃, rfl, _⟩
                    · trivial
                    · rcases WShape.HasType.forallE_inv hgp2_ht with rfl | ⟨g₃, hnz₃, rfl, htm₃⟩
                      · trivial
                      · obtain ⟨B₃, F₃, B₃', F₃', u₃, v₃, _, _, rA₃, rB₃, pA₃, _, _, _, hB₃, hF₃, _, _, hValB₃, hPi₃⟩ := GenLRS.tyDefEq_forallE_eq_inv hF2_inst hTy_F2
                        have hEq3 : Expr.forallE B₃0 F₃0 = Expr.forallE B₃ F₃ := QuotWHNF.forallE.whRedS (hF2_inst ▸ rA₃)
                        injection hEq3 with hB3eq hF3eq; subst hB3eq; subst hF3eq
                        have hEq3' : Expr.forallE B₃0 F₃0 = Expr.forallE B₃' F₃' := QuotWHNF.forallE.whRedS (hF2_inst ▸ rB₃)
                        injection hEq3' with hB3eq' hF3eq'; subst hB3eq'; subst hF3eq'
                        have hg3_rhs : LE_InterpWith Const ((ρ.push p₁.T).push p₂.T) (WShape.lam' g₃).T
                            (.lam (.forallE (.const natName [])
                              (.forallE (.app (.bvar 2) (.bvar 0))
                                (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))) (.bvar 1)) := by
                          unfold WShape.lam'; simp only [hnz₃, dite_true]; exact hg2_p2_rhs
                        have step3 : ∀ {s₁ s₂ : Expr} {p₃ : WShape k₃} (bL bR : Bool) {mA mB zA zB : Expr},
                            Der t U Γ₀ mA mB B₁0 → Der t U Γ₀ mA m₁ B₁0 →
                            Der t U Γ₀ zA zB B₂0 → (GenLR t quotOn hMod.closed U Γ₀).DefEq zA zB B₂0 p₂ d₂ →
                            p₃.HasType d₃ → Der t U Γ₀ s₁ s₂ B₃0 →
                            (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app (.app (.app (E bL) mA) zA) s₁)
                              (.app (.app (.app (E bR) mB) zB) s₂)
                              B₂0 (g₃.app p₃) (f₃.app p₃) := by
                          intro s₁ s₂ p₃ bL bR mA mB zA zB hmAB hmA1 hzAB hLR_zAB hp₃ hs
                          have hgp3_ht : (g₃.app p₃).HasType (f₃.app p₃) := WShape.HasTypeLam.app htm₃ p₃
                          have hgp3_le_p2 : (g₃.app p₃).T ≤ p₂.T :=
                            LE_InterpWith.bvar_iff.1 (LE_InterpWith.lam_inv' hMod.const_mono hg3_rhs p₃)
                          have hf3_le_interp : LE_InterpWith Const (((ρ.push p₁.T).push p₂.T).push p₃.T) (f₃.app p₃).T
                              (.app (.bvar 2) (.const natZeroName [])) :=
                            (LE_InterpWith.forallE_inv' hMod.const_mono hf2_le).2 p₃
                          have hf3_le_app : (f₃.app p₃).T ≤ TShape.app p₁.T (WShape.zero (n := 0)).T := by
                            cases hf3_le_interp with
                            | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
                            | app hf harg hle =>
                              exact TShape.le_trans hle (TShape.app_mono (LE_InterpWith.bvar_iff.1 hf)
                                (TShape.le_trans (hMod.natZero_le harg) WShape.zero_le_zero_T))
                          have hd2_le_app : d₂.T ≤ TShape.app p₁.T (WShape.zero (n := 0)).T := by
                            cases hd₂_le with
                            | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
                            | app hf harg hle =>
                              exact TShape.le_trans hle (TShape.app_mono (LE_InterpWith.bvar_iff.1 hf)
                                (TShape.le_trans (hMod.natZero_le harg) WShape.zero_le_zero_T))
                          -- Lift `(g₃.app p₃, f₃.app p₃)` from `k₃` to `k₃ + 1` and compare with `(p₂, d₂)`!
                          have hle_k : k₃ ≤ k₃ + 1 := Nat.le_succ k₃
                          have hcT : d₂.T.Compat (f₃.app p₃).T := by
                            have hd2_w : LE_InterpWith Const (((ρ.push p₁.T).push p₂.T).push p₃.T) d₂.T
                                (.app (.bvar 2) (.const natZeroName [])) := by
                              have h1 := hd₂_le.weak (x := p₂.T)
                              have h2 := h1.weak (x := p₃.T)
                              simpa [Expr.lift, Expr.liftN] using h2
                            exact hMod.compat hd2_w hf3_le_interp
                          have hcW : d₂.Compat ((f₃.app p₃).lift (k₃ + 1) hle_k) := by
                            have h := (TShape.Compat.def (Nat.le_refl (k₃ + 1)) hle_k).1 hcT
                            dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h
                          let aJ : WShape (k₃ + 1) := d₂.join ((f₃.app p₃).lift (k₃ + 1) hle_k) hcW
                          have hj1 : d₂ ≤ aJ := WShape.join_le_l hcW
                          have hj2 : (f₃.app p₃).lift (k₃ + 1) hle_k ≤ aJ := WShape.join_le_r hcW
                          have htaJ : aJ.HasType WShape.type := by
                            have h1 : d₂.HasType WShape.type := hp₂.isType
                            have h2 : ((f₃.app p₃).lift (k₃ + 1) hle_k).HasType WShape.type := by
                              simpa [WShape.type] using (WShape.HasType.lift_iff hle_k).2 hgp3_ht.isType
                            have h := h1.join hcW (WShape.compat_refl _) h2
                            rwa [WShape.sort_join_sort] at h
                          have haJ_le : aJ.T ≤ TShape.app p₁.T (WShape.zero (n := 0)).T := by
                            let U0 := TShape.app p₁.T (WShape.zero (n := 0)).T
                            let M := max (k₃ + 1) U0.1
                            have hm1 : k₃ + 1 ≤ M := Nat.le_max_left _ _
                            have hm2 : U0.1 ≤ M := Nat.le_max_right _ _
                            refine (TShape.LE.def hm1 hm2).2 ?_
                            dsimp only [WShape.T, aJ]
                            rw [WShape.lift_join hm1]
                            exact WShape.join_lub _
                              ((TShape.LE.def hm1 hm2).1 hd2_le_app)
                              ((TShape.LE.def hm1 hm2).1 (TShape.le_trans (TShape.lift_eqv hle_k).2 hf3_le_app))
                          have hTyJ : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq B₂0 B₂0 aJ :=
                            (GenLR.motive_ty_of_defEq hMod hp₁ hd₁0 ((GenLR t quotOn hMod.closed U Γ₀).left hLR_m) WShape.HasType.zero_nat
                              hMod.natZero_typed ⟨.rfl, .same, .rfl, .rfl, hMod.natZero_typed, hMod.natZero_typed⟩ htaJ haJ_le).1
                          have hgp3_le_p2_w : (g₃.app p₃).lift (k₃ + 1) hle_k ≤ p₂ := by
                            have h := (TShape.LE.def hle_k (Nat.le_refl _)).1 hgp3_le_p2
                            dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h
                          have hLR_z_target : (GenLR t quotOn hMod.closed U Γ₀).DefEq zA zB B₂0 (g₃.app p₃) (f₃.app p₃) :=
                            (GenLR.DefEq.lift hMod.closed hle_k hgp3_ht).1 <|
                              (GenLR t quotOn hMod.closed U Γ₀).mono_r_2 hj2 ((WShape.HasType.lift_iff hle_k).2 hgp3_ht) htaJ <|
                              (GenLR t quotOn hMod.closed U Γ₀).mono_l hgp3_le_p2_w
                                (WShape.HasType.mono_r hj2 htaJ ((WShape.HasType.lift_iff hle_k).2 hgp3_ht))
                                (WShape.HasType.mono_r hj1 htaJ hp₂) <|
                              (GenLR t quotOn hMod.closed U Γ₀).mono_r_1 hj1 hp₂ (WShape.HasType.mono_r hj1 htaJ hp₂) hTyJ hLR_zAB
                          -- Reduce left and right sides to `zA` and `zB`!
                          have hstep_conv : ∀ {mX : Expr}, Der t U Γ₀ m₁ mX B₁0 →
                              Der t U Γ₀ B₃0
                                (.forallE (.const natName [])
                                  (.forallE (.app mX.lift (.bvar 0))
                                    (.app mX.lift.lift (.app (.const natSuccName []) (.bvar 1)))))
                                (.sort (.imax (.succ .zero) (.imax l l))) := by
                            intro mX hmX
                            have h1 : Der t U (.cdecl (.const natName []) :: Γ₀) m₁.lift mX.lift B₁0 := by
                              simpa [B₁0, Expr.lift, Expr.liftN] using hmX.weak hMod.closed (.cdecl (.const natName []))
                            have hn0 : Der t U (.cdecl (.const natName []) :: Γ₀) (.bvar 0) (.bvar 0) (.const natName []) := by
                              simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl (.const natName []) :: Γ₀) .zeroC)
                            have hmn : Der t U (.cdecl (.const natName []) :: Γ₀) (.app m₁.lift (.bvar 0)) (.app mX.lift (.bvar 0)) (.sort l) := by
                              simpa [Expr.inst] using Derives.appDF h1 hn0
                            let Γ2 := .cdecl (.app m₁.lift (.bvar 0)) :: .cdecl (.const natName []) :: Γ₀
                            have h2 : Der t U Γ2 m₁.lift.lift mX.lift.lift B₁0 := by
                              simpa [B₁0, Expr.lift, Expr.liftN] using h1.weak hMod.closed (.cdecl (.app m₁.lift (.bvar 0)))
                            have hn1 : Der t U Γ2 (.bvar 1) (.bvar 1) (.const natName []) := by
                              simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
                            have hsn1 : Der t U Γ2 (.app (.const natSuccName []) (.bvar 1)) (.app (.const natSuccName []) (.bvar 1)) (.const natName []) := by
                              simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hn1
                            have hmsn : Der t U Γ2 (.app m₁.lift.lift (.app (.const natSuccName []) (.bvar 1)))
                                (.app mX.lift.lift (.app (.const natSuccName []) (.bvar 1))) (.sort l) := by
                              simpa [Expr.inst] using Derives.appDF h2 hsn1
                            exact Derives.forallEDF hMod.nat_const_typed (Derives.forallEDF hmn hmsn)
                          have hmB1 : Der t U Γ₀ mB m₁ B₁0 := hmAB.symm.trans hmA1
                          have h1A_z : Der t U Γ₀ B₂0 (.app mA (.const natZeroName [])) (.sort l) := by
                            simpa [B₂0, Expr.inst] using Derives.appDF hmA1.symm hMod.natZero_typed
                          have h1B_z : Der t U Γ₀ B₂0 (.app mB (.const natZeroName [])) (.sort l) := by
                            simpa [B₂0, Expr.inst] using Derives.appDF hmB1.symm hMod.natZero_typed
                          obtain ⟨hredL, hderL⟩ := natRecZeroEq_side_red hMod bL hl hmAB.left
                            (Derives.defeqDF h1A_z hzAB.left) (Derives.defeqDF (hstep_conv hmA1.symm) hs.left)
                          obtain ⟨hredR, hderR⟩ := natRecZeroEq_side_red hMod bR hl hmAB.right
                            (Derives.defeqDF h1B_z hzAB.right) (Derives.defeqDF (hstep_conv hmB1.symm) hs.right)
                          exact ((GenLR t quotOn hMod.closed U Γ₀).whr hredL (Derives.defeqDF h1A_z.symm hderL)
                            hredR (Derives.defeqDF h1B_z.symm hderR)).2 hLR_z_target
                        refine GenLRS.defEq_lam_intro ⟨B₃0, F₃0, u₃, v₃, rA₃, pA₃, hB₃, hValB₃, hF₃, hPi₃, ?_, ?_⟩
                        · intro s₁ s₂ p₃ hp₃ hs _
                          have hinst_s : F₃0.inst s₁ = B₂0 := by simp [F₃0, B₂0, Expr.inst, Expr.inst_lift_self]
                          rw [hinst_s]
                          have hmb1 : Der t U Γ₀ mb m₁ B₁0 := hma.symm.trans hma1
                          exact ⟨step3 ba' ba' hma.left hma1 hz.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_z) hp₃ hs,
                                 step3 bb' bb' hma.right hmb1 hz.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_z)) hp₃ hs⟩
                        · intro s₁ p₃ hp₃ hs _
                          have hinst_s : F₃0.inst s₁ = B₂0 := by simp [F₃0, B₂0, Expr.inst, Expr.inst_lift_self]
                          rw [hinst_s]
                          exact step3 ba' bb' hma hma1 hz hLR_z hp₃ hs
                refine GenLRS.defEq_lam_intro ⟨B₂0, F₂0, u₂, v₂, rA₂, pA₂, hB₂, hValB₂, hF₂, hPi₂, ?_, ?_⟩
                · intro z₁ z₂ p₂ hp₂ hz hLR_z
                  exact ⟨step2 ba ba hm.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_m) hm.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_m) hp₂ hz hLR_z,
                         step2 bb bb hm.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_m)) hm.symm ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_m) hp₂ hz hLR_z⟩
                · intro z₁ p₂ hp₂ hz hLR_z
                  exact step2 ba bb hm hLR_m hm.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_m) hp₂ hz hLR_z
        refine GenLRS.defEq_lam_intro ⟨B₁0, F₁0, u₁, v₁, rA, pA, hB₁, hValB₁, hF₁, hPi₁, ?_, ?_⟩
        · intro m₁ m₂ p₁ hp₁ hm hLR_m
          exact ⟨step1 b₁ b₁ hp₁ hm hLR_m, step1 b₂ b₂ hp₁ hm hLR_m⟩
        · intro m₁ p₁ hp₁ hm hLR_m
          exact step1 b₁ b₂ hp₁ hm hLR_m

/-- Helper: `TyDefEq` for `natRecSuccEq.type.instL [l]`. -/
theorem GenLR.tyDefEq_natRecSuccEqType {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    {l : VLevel} {a : WShape n} (hl : l.WF U)
    (ha : LE_InterpWith Const ρ a.T (natRecSuccEq.type.instL [l])) (hta : a.HasType WShape.type) :
    (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (natRecSuccEq.type.instL [l]) (natRecSuccEq.type.instL [l]) a := by
  let A₁ : Expr := .forallE (.const natName []) (.sort l)
  let A₂ : Expr := .app (.bvar 0) (.const natZeroName [])
  let A₃ : Expr := .forallE (.const natName [])
    (.forallE (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))
  let A₄ : Expr := .forallE (.const natName []) (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 0)))
  have hA₁ : Der t U Γ₀ A₁ A₁ (.sort (.imax (.succ .zero) (.succ l))) :=
    Derives.forallEDF hMod.nat_const_typed (Derives.sortDF hl hl rfl)
  have hA₂_form : ∀ {Γ : List LocalDecl}, Der t U (.cdecl A₁ :: Γ) A₂ A₂ (.sort l) := by
    intro Γ
    have hm0 : Der t U (.cdecl A₁ :: Γ) (.bvar 0) (.bvar 0) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl A₁ :: Γ) .zeroC)
    simpa [A₂, Expr.inst] using Derives.appDF hm0 hMod.natZero_typed
  have hA₃_form : ∀ {Γ : List LocalDecl}, Der t U (.cdecl A₂ :: .cdecl A₁ :: Γ) A₃ A₃ (.sort (.imax (.succ .zero) (.imax l l))) := by
    intro Γ
    have hm2 : Der t U (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.bvar 2) (.bvar 2) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe)
          (Γ := .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.succ (.succ .zeroC)))
    have hn0 : Der t U (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.bvar 0) (.bvar 0) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using
        (Derives.bvar (t := t) (U := U) (safety := .safe)
          (Γ := .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) .zeroC)
    have hmn : Der t U (.cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ) (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm2 hn0
    let Γ4 := .cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl (.const natName []) :: .cdecl A₂ :: .cdecl A₁ :: Γ
    have hm3 : Der t U Γ4 (.bvar 3) (.bvar 3) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ (.succ .zeroC))))
    have hn1 : Der t U Γ4 (.bvar 1) (.bvar 1) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ .zeroC))
    have hsn1 : Der t U Γ4 (.app (.const natSuccName []) (.bvar 1)) (.app (.const natSuccName []) (.bvar 1)) (.const natName []) := by
      simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hn1
    have hmsn : Der t U Γ4 (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))) (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm3 hsn1
    exact Derives.forallEDF hMod.nat_const_typed (Derives.forallEDF hmn hmsn)
  have hA₄_form : ∀ {Γ : List LocalDecl}, Der t U (.cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ) A₄ A₄ (.sort (.imax (.succ .zero) l)) := by
    intro Γ
    let Γ4 := .cdecl (.const natName []) :: .cdecl A₃ :: .cdecl A₂ :: .cdecl A₁ :: Γ
    have hm3 : Der t U Γ4 (.bvar 3) (.bvar 3) A₁ := by
      simpa [A₁, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) (.succ (.succ (.succ .zeroC))))
    have hn0 : Der t U Γ4 (.bvar 0) (.bvar 0) (.const natName []) := by
      simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ4) .zeroC)
    have hsn0 : Der t U Γ4 (.app (.const natSuccName []) (.bvar 0)) (.app (.const natSuccName []) (.bvar 0)) (.const natName []) := by
      simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hn0
    exact Derives.forallEDF hMod.nat_const_typed (by simpa [Expr.inst] using Derives.appDF hm3 hsn0)
  have hRest1 : Der t U (.cdecl A₁ :: Γ₀) (.forallE A₂ (.forallE A₃ A₄)) (.forallE A₂ (.forallE A₃ A₄))
      (.sort (.imax l (.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l)))) :=
    Derives.forallEDF hA₂_form (Derives.forallEDF hA₃_form hA₄_form)
  change (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (.forallE A₁ (.forallE A₂ (.forallE A₃ A₄)))
    (.forallE A₁ (.forallE A₂ (.forallE A₃ A₄))) a
  have ha' : LE_InterpWith Const ρ a.T (.forallE A₁ (.forallE A₂ (.forallE A₃ A₄))) := ha
  refine GenLR.tyDefEq_forallE hA₁ hRest1 hA₁ hRest1 .same .same ha' hta
    (fun hd htd => GenLR.tyDefEq_motiveType hl hd htd) ?_
  intro k₁ d₁ p₁ c₁ m₁ m₂ hd₁ hp₁ hm hLR_m hc₁ htc₁
  have hnr1 : OnlyNatNoRec A₁ := by simp [A₁, OnlyNatNoRec]
  have hd₁0 : LE_Interp0 Valuation.nil d₁.T A₁ :=
    LE_InterpGen.closed_eq (k := 0) ⟨trivial, trivial⟩ (fun _ h => absurd h (Nat.not_lt_zero _))
      (hMod.le_interp_to0 hnr1 hd₁)
  have layer2 : ∀ {ma mb : Expr},
      Der t U Γ₀ ma mb A₁ → (GenLR t quotOn hMod.closed U Γ₀).DefEq ma mb A₁ p₁ d₁ →
      (GenLR t quotOn hMod.closed U Γ₀).TyDefEq ((Expr.forallE A₂ (.forallE A₃ A₄)).inst ma)
        ((Expr.forallE A₂ (.forallE A₃ A₄)).inst mb) c₁ := by
    intro ma mb hma hLR_ma
    have hma_z : Der t U Γ₀ (.app ma (.const natZeroName [])) (.app mb (.const natZeroName [])) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hma hMod.natZero_typed
    have hRest2_form : ∀ {m0 : Expr}, Der t U Γ₀ m0 m0 A₁ →
        Der t U (.cdecl (.app m0 (.const natZeroName [])) :: Γ₀)
          (.forallE (A₃.inst m0 1) (A₄.inst m0 2)) (.forallE (A₃.inst m0 1) (A₄.inst m0 2))
          (.sort (.imax (.imax (.succ .zero) (.imax l l)) (.imax (.succ .zero) l))) := by
      intro m0 hm0
      simpa [A₂, LocalDecl.inst, Expr.inst, Expr.instVar, Expr.liftN_zero] using
        (Derives.forallEDF hA₃_form hA₄_form).supply hMod.closed (d := .cdecl A₁) hm0 (.succ .zero)
    have hRest2_eq : Path t U (.cdecl (.app ma (.const natZeroName [])) :: Γ₀)
        (.forallE (A₃.inst ma 1) (A₄.inst ma 2)) (.forallE (A₃.inst mb 1) (A₄.inst mb 2)) := by
      let Γ1 := .cdecl (.app ma (.const natZeroName [])) :: Γ₀
      have hma1 : Der t U Γ1 ma.lift mb.lift A₁ := by
        simpa [A₁, Expr.lift, Expr.liftN] using hma.weak hMod.closed (.cdecl (.app ma (.const natZeroName [])))
      let Γ2 := .cdecl (.const natName []) :: Γ1
      have hma2 : Der t U Γ2 ma.lift.lift mb.lift.lift A₁ := by
        simpa [A₁, Expr.lift, Expr.liftN] using hma1.weak hMod.closed (.cdecl (.const natName []))
      have hn0 : Der t U Γ2 (.bvar 0) (.bvar 0) (.const natName []) := by
        simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) .zeroC)
      have hmn : Der t U Γ2 (.app ma.lift.lift (.bvar 0)) (.app mb.lift.lift (.bvar 0)) (.sort l) := by
        simpa [Expr.inst] using Derives.appDF hma2 hn0
      let Γ3 := .cdecl (.app ma.lift.lift (.bvar 0)) :: Γ2
      have hma3 : Der t U Γ3 ma.lift.lift.lift mb.lift.lift.lift A₁ := by
        simpa [A₁, Expr.lift, Expr.liftN] using hma2.weak hMod.closed (.cdecl (.app ma.lift.lift (.bvar 0)))
      have hn1 : Der t U Γ3 (.bvar 1) (.bvar 1) (.const natName []) := by
        simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ3) (.succ .zeroC))
      have hsn1 : Der t U Γ3 (.app (.const natSuccName []) (.bvar 1)) (.app (.const natSuccName []) (.bvar 1)) (.const natName []) := by
        simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hn1
      have hmsn : Der t U Γ3 (.app ma.lift.lift.lift (.app (.const natSuccName []) (.bvar 1)))
          (.app mb.lift.lift.lift (.app (.const natSuccName []) (.bvar 1))) (.sort l) := by
        simpa [Expr.inst] using Derives.appDF hma3 hsn1
      have hA3_eq : Der t U Γ1 (A₃.inst ma 1) (A₃.inst mb 1) (.sort (.imax (.succ .zero) (.imax l l))) := by
        simpa [A₃, Expr.inst, Expr.instVar, liftN_two_eq, liftN_three_eq] using
          Derives.forallEDF hMod.nat_const_typed (Derives.forallEDF hmn hmsn)
      let Γs := .cdecl (A₃.inst ma 1) :: Γ1
      let Γst := .cdecl (.const natName []) :: Γs
      have hma_st : Der t U Γst ma.lift.lift.lift mb.lift.lift.lift A₁ := by
        have h1 : Der t U Γs ma.lift.lift mb.lift.lift A₁ := by
          simpa [A₁, Expr.lift, Expr.liftN] using hma1.weak hMod.closed (.cdecl (A₃.inst ma 1))
        simpa [A₁, Expr.lift, Expr.liftN] using h1.weak hMod.closed (.cdecl (.const natName []))
      have ht0 : Der t U Γst (.bvar 0) (.bvar 0) (.const natName []) := by
        simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γst) .zeroC)
      have hst0 : Der t U Γst (.app (.const natSuccName []) (.bvar 0)) (.app (.const natSuccName []) (.bvar 0)) (.const natName []) := by
        simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed ht0
      have hA4_eq : Der t U Γs (A₄.inst ma 2) (A₄.inst mb 2) (.sort (.imax (.succ .zero) l)) := by
        simpa [A₄, Expr.inst, Expr.instVar, liftN_three_eq] using
          Derives.forallEDF hMod.nat_const_typed (by simpa [Expr.inst] using Derives.appDF hma_st hst0)
      exact TypePath.one (Derives.forallEDF hA3_eq hA4_eq)
    have hinst_eq : ∀ (m0 : Expr), (Expr.forallE A₂ (.forallE A₃ A₄)).inst m0 =
        .forallE (.app m0 (.const natZeroName [])) (.forallE (A₃.inst m0 1) (A₄.inst m0 2)) := by
      intro m0; simp [A₂, Expr.inst, Expr.instVar, Expr.liftN_zero]
    rw [hinst_eq ma, hinst_eq mb]
    refine GenLR.tyDefEq_forallE hma_z.left (hRest2_form hma.left) hma_z.right (hRest2_form hma.right)
      (TypePath.one hma_z) hRest2_eq hc₁ htc₁ ?_ ?_
    · intro k₂ d₂ hd₂ htd₂
      dsimp only [A₂] at hd₂
      have hd₂_le : d₂.T ≤ TShape.app p₁.T (WShape.zero (n := 0)).T := by
        cases hd₂ with
        | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
        | app hf harg hle =>
          exact TShape.le_trans hle (TShape.app_mono (LE_InterpWith.bvar_iff.1 hf)
            (TShape.le_trans (hMod.natZero_le harg) WShape.zero_le_zero_T))
      exact (GenLR.motive_ty_of_defEq hMod hp₁ hd₁0 hLR_ma WShape.HasType.zero_nat hMod.natZero_typed
        ⟨.rfl, .same, .rfl, .rfl, hMod.natZero_typed, hMod.natZero_typed⟩ htd₂ hd₂_le).2.2
    · intro k₂ d₂ p₂ c₂ z₁ z₂ _ _ _ _ hc₂ htc₂
      have hA3_inst : ∀ (m0 z0 : Expr), (A₃.inst m0 1).inst z0 =
          .forallE (.const natName [])
            (.forallE (.app m0.lift (.bvar 0)) (.app m0.lift.lift (.app (.const natSuccName []) (.bvar 1)))) := by
        intro m0 z0; simp [A₃, Expr.inst, Expr.instVar, liftN2_inst1, liftN3_inst2]
      have hA4_inst : ∀ (m0 z0 : Expr), (A₄.inst m0 2).inst z0 1 =
          .forallE (.const natName []) (.app m0.lift.lift (.app (.const natSuccName []) (.bvar 0))) := by
        intro m0 z0; simp [A₄, Expr.inst, Expr.instVar, liftN3_inst2]
      have layer3 : ∀ {mL mR : Expr},
          Der t U Γ₀ mL mR A₁ → (GenLR t quotOn hMod.closed U Γ₀).DefEq mL mR A₁ p₁ d₁ →
          (GenLR t quotOn hMod.closed U Γ₀).TyDefEq
            (.forallE (.forallE (.const natName [])
              (.forallE (.app mL.lift (.bvar 0)) (.app mL.lift.lift (.app (.const natSuccName []) (.bvar 1)))))
              (.forallE (.const natName []) (.app mL.lift.lift (.app (.const natSuccName []) (.bvar 0)))))
            (.forallE (.forallE (.const natName [])
              (.forallE (.app mR.lift (.bvar 0)) (.app mR.lift.lift (.app (.const natSuccName []) (.bvar 1)))))
              (.forallE (.const natName []) (.app mR.lift.lift (.app (.const natSuccName []) (.bvar 0))))) c₂ := by
        intro mL mR hmLR hLR_mLR
        have hstep_eq : Der t U Γ₀
            (.forallE (.const natName [])
              (.forallE (.app mL.lift (.bvar 0)) (.app mL.lift.lift (.app (.const natSuccName []) (.bvar 1)))))
            (.forallE (.const natName [])
              (.forallE (.app mR.lift (.bvar 0)) (.app mR.lift.lift (.app (.const natSuccName []) (.bvar 1)))))
            (.sort (.imax (.succ .zero) (.imax l l))) := by
          have h1 : Der t U (.cdecl (.const natName []) :: Γ₀) mL.lift mR.lift A₁ := by
            simpa [A₁, Expr.lift, Expr.liftN] using hmLR.weak hMod.closed (.cdecl (.const natName []))
          have hn0 : Der t U (.cdecl (.const natName []) :: Γ₀) (.bvar 0) (.bvar 0) (.const natName []) := by
            simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl (.const natName []) :: Γ₀) .zeroC)
          have hmn : Der t U (.cdecl (.const natName []) :: Γ₀) (.app mL.lift (.bvar 0)) (.app mR.lift (.bvar 0)) (.sort l) := by
            simpa [Expr.inst] using Derives.appDF h1 hn0
          let Γ2 := .cdecl (.app mL.lift (.bvar 0)) :: .cdecl (.const natName []) :: Γ₀
          have h2 : Der t U Γ2 mL.lift.lift mR.lift.lift A₁ := by
            simpa [A₁, Expr.lift, Expr.liftN] using h1.weak hMod.closed (.cdecl (.app mL.lift (.bvar 0)))
          have hn1 : Der t U Γ2 (.bvar 1) (.bvar 1) (.const natName []) := by
            simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
          have hsn1 : Der t U Γ2 (.app (.const natSuccName []) (.bvar 1)) (.app (.const natSuccName []) (.bvar 1)) (.const natName []) := by
            simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hn1
          have hmsn : Der t U Γ2 (.app mL.lift.lift (.app (.const natSuccName []) (.bvar 1)))
              (.app mR.lift.lift (.app (.const natSuccName []) (.bvar 1))) (.sort l) := by
            simpa [Expr.inst] using Derives.appDF h2 hsn1
          exact Derives.forallEDF hMod.nat_const_typed (Derives.forallEDF hmn hmsn)
        have htgt_eq : ∀ {S : Expr} {ma' mb' : Expr}, Der t U Γ₀ ma' mb' A₁ →
            Der t U (.cdecl S :: Γ₀) (.forallE (.const natName []) (.app ma'.lift.lift (.app (.const natSuccName []) (.bvar 0))))
              (.forallE (.const natName []) (.app mb'.lift.lift (.app (.const natSuccName []) (.bvar 0))))
              (.sort (.imax (.succ .zero) l)) := by
          intro S ma' mb' h
          have h1 : Der t U (.cdecl S :: Γ₀) ma'.lift mb'.lift A₁ := by
            simpa [A₁, Expr.lift, Expr.liftN] using h.weak hMod.closed (.cdecl S)
          have h2 : Der t U (.cdecl (.const natName []) :: .cdecl S :: Γ₀) ma'.lift.lift mb'.lift.lift A₁ := by
            simpa [A₁, Expr.lift, Expr.liftN] using h1.weak hMod.closed (.cdecl (.const natName []))
          have hn0 : Der t U (.cdecl (.const natName []) :: .cdecl S :: Γ₀) (.bvar 0) (.bvar 0) (.const natName []) := by
            simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl (.const natName []) :: .cdecl S :: Γ₀) .zeroC)
          have hsn0 : Der t U (.cdecl (.const natName []) :: .cdecl S :: Γ₀) (.app (.const natSuccName []) (.bvar 0)) (.app (.const natSuccName []) (.bvar 0)) (.const natName []) := by
            simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hn0
          exact Derives.forallEDF hMod.nat_const_typed (by simpa [Expr.inst] using Derives.appDF h2 hsn0)
        refine GenLR.tyDefEq_forallE hstep_eq.left (htgt_eq hmLR.left) hstep_eq.right (htgt_eq hmLR.right)
          (TypePath.one hstep_eq) (TypePath.one (htgt_eq hmLR)) hc₂ htc₂ ?_ ?_
        · intro k₃ d₃ hd₃ htd₃
          have hA3_lift : A₃ = (Expr.forallE (.const natName [])
              (.forallE (.app (.bvar 1) (.bvar 0))
                (.app (.bvar 2) (.app (.const natSuccName []) (.bvar 1))))).lift := by
            simp [A₃, Expr.lift, Expr.liftN]
          rw [hA3_lift] at hd₃
          exact GenLR.tyDefEq_stepType hp₁ hd₁0 hmLR hLR_mLR (LE_InterpWith.weak_iff.1 hd₃) htd₃
        · intro k₃ d₃ p₃ c₃ s₁ s₂ _ _ _ _ hc₃ htc₃
          have hinst4 : ∀ (m0 s0 : Expr),
              (Expr.forallE (.const natName []) (.app m0.lift.lift (.app (.const natSuccName []) (.bvar 0)))).inst s0 =
                .forallE (.const natName []) (.app m0.lift (.app (.const natSuccName []) (.bvar 0))) := by
            intro m0 s0; simp [Expr.inst, Expr.instVar, lift2_inst1]
          rw [hinst4 mL s₁, hinst4 mL s₂, hinst4 mR s₁, hinst4 mR s₂]
          have layer4 : ∀ {ma' mb' : Expr}, Der t U Γ₀ ma' mb' A₁ → (GenLR t quotOn hMod.closed U Γ₀).DefEq ma' mb' A₁ p₁ d₁ →
              (GenLR t quotOn hMod.closed U Γ₀).TyDefEq
                (.forallE (.const natName []) (.app ma'.lift (.app (.const natSuccName []) (.bvar 0))))
                (.forallE (.const natName []) (.app mb'.lift (.app (.const natSuccName []) (.bvar 0)))) c₃ := by
            intro ma' mb' hm' hLR_m'
            have h1 : Der t U (.cdecl (.const natName []) :: Γ₀) ma'.lift mb'.lift A₁ := by
              simpa [A₁, Expr.lift, Expr.liftN] using hm'.weak hMod.closed (.cdecl (.const natName []))
            have hn0 : Der t U (.cdecl (.const natName []) :: Γ₀) (.bvar 0) (.bvar 0) (.const natName []) := by
              simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl (.const natName []) :: Γ₀) .zeroC)
            have hsn0 : Der t U (.cdecl (.const natName []) :: Γ₀) (.app (.const natSuccName []) (.bvar 0)) (.app (.const natSuccName []) (.bvar 0)) (.const natName []) := by
              simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hn0
            have hmsn : Der t U (.cdecl (.const natName []) :: Γ₀) (.app ma'.lift (.app (.const natSuccName []) (.bvar 0)))
                (.app mb'.lift (.app (.const natSuccName []) (.bvar 0))) (.sort l) := by
              simpa [Expr.inst] using Derives.appDF h1 hsn0
            refine GenLR.tyDefEq_forallE hMod.nat_const_typed hmsn.left hMod.nat_const_typed hmsn.right
              .same (TypePath.one hmsn) hc₃ htc₃ (fun hd _ => GenLR.tyDefEq_nat hd) ?_
            intro k₄ d₄ p₄ c₄ xa xb hd₄ hp₄ hxa hLR_xa hc₄ htc₄
            have hd₄_nat : d₄ ≤ WShape.nat := by
              have h := (TShape.LE.def (Nat.le_refl k₄) (Nat.zero_le k₄)).1 (hMod.natConst_le hd₄)
              dsimp only [WShape.T, TShape.nat] at h; rwa [WShape.lift_self, WShape.lift_nat] at h
            have hp₄_nat : p₄.HasType WShape.nat := WShape.HasType.mono_r hd₄_nat WShape.HasType.nat_type hp₄
            have hLR_nat : (GenLR t quotOn hMod.closed U Γ₀).DefEq xa xb (.const natName []) p₄ WShape.nat :=
              (GenLR t quotOn hMod.closed U Γ₀).mono_r_1 hd₄_nat hp₄ hp₄_nat ((GenLR t quotOn hMod.closed U Γ₀).nat_iff_ty.2 ⟨.rfl, .rfl, .same, .same⟩) hLR_xa
            have hc₄_le : c₄.T ≤ TShape.app p₁.T (WShape.succ p₄).T := by
              cases hc₄ with
              | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
              | app hf harg hle =>
                rcases hMod.natSucc_app_inv harg with hbb | ⟨r, hr, hrs⟩
                · exact TShape.le_trans hle (TShape.app_mono (LE_InterpWith.bvar_iff.1 hf)
                    (TShape.le_trans hbb (TShape.bot_le _)))
                · exact TShape.le_trans hle (TShape.app_mono (LE_InterpWith.bvar_iff.1 hf)
                    (TShape.le_trans hrs (TShape.succ_le_succ_iff.2 (LE_InterpWith.bvar_iff.1 hr))))
            have hsxa : Der t U Γ₀ (.app (.const natSuccName []) xa) (.app (.const natSuccName []) xb) (.const natName []) := by
              simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hxa
            have hLR_sxa : (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app (.const natSuccName []) xa) (.app (.const natSuccName []) xb)
                (.const natName []) (WShape.succ p₄) WShape.nat :=
              GenLR.defEq_natSucc_app hMod hp₄_nat (WShape.HasType.succ_nat.2 hp₄_nat) (TShape.le_refl _) hxa hLR_nat
            simpa [Expr.inst, Expr.inst_lift_self, Expr.instVar, Expr.liftN_zero] using
              GenLR.motive_ty_of_defEq hMod hp₁ hd₁0 hLR_m' (WShape.HasType.succ_nat.2 hp₄_nat) hsxa hLR_sxa htc₄ hc₄_le
          exact ⟨layer4 hmLR.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_mLR),
                 layer4 hmLR.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_mLR)),
                 layer4 hmLR hLR_mLR⟩
      simp only [Expr.inst, hA3_inst, hA4_inst]
      exact ⟨layer3 hma.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_ma),
             layer3 hma.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_ma)),
             layer3 hma hLR_ma⟩
  exact ⟨layer2 hm hLR_m, layer2 hm hLR_m, layer2 hm.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_m)⟩

/-- Adequacy for any pair of sides (`b₁, b₂ : Bool`) of `natRecSuccEq` at level `l`. -/
theorem GenLR.defEq_natRecSuccEq {U n : Nat} {Γ₀ : List LocalDecl} {ρ : Valuation}
    {l : VLevel} {m a : WShape n} (b₁ b₂ : Bool) (hl : l.WF U)
    (hM : LE_InterpWith Const ρ m.T (natRecSuccEq.lhs.instL [l]))
    (hA : LE_InterpWith Const ρ a.T (natRecSuccEq.type.instL [l]))
    (hmem : m.HasType a) :
    (GenLR t quotOn hMod.closed U Γ₀).DefEq
      (if b₁ then natRecSuccEq.lhs.instL [l] else natRecSuccEq.rhs.instL [l])
      (if b₂ then natRecSuccEq.lhs.instL [l] else natRecSuccEq.rhs.instL [l])
      (natRecSuccEq.type.instL [l]) m a := by
  have hTy_all := GenLR.tyDefEq_natRecSuccEqType (quotOn := quotOn) (t := t) (U := U) (Γ₀ := Γ₀) hl hA hmem.isType
  cases n with
  | zero =>
    have hbot : a = WShape.bot := LE_InterpWith.forallE_shape_cases0 hA
    subst hbot; trivial
  | succ k₁ =>
    rcases LE_InterpWith.forallE_shape_casesS hA hmem.isType with rfl | ⟨d₁, f₁, rfl, _⟩
    · trivial
    · rcases WShape.HasType.forallE_inv hmem with rfl | ⟨g₁, hnz₁, rfl, htm₁⟩
      · trivial
      · obtain ⟨B₁, F₁, B₁', F₁', u₁, v₁, _, _, rA, rB, pA, _, _, _, hB₁, hF₁, _, _, hValB₁, hPi₁⟩ := GenLRS.tyDefEq_forallE_inv hTy_all
        let B₁0 : Expr := .forallE (.const natName []) (.sort l)
        let F₁0 : Expr :=
          .forallE (.app (.bvar 0) (.const natZeroName []))
            (.forallE
              (.forallE (.const natName [])
                (.forallE (.app (.bvar 2) (.bvar 0))
                  (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))))
              (.forallE (.const natName []) (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 0)))))
        have hEq1 : Expr.forallE B₁0 F₁0 = Expr.forallE B₁ F₁ := QuotWHNF.forallE.whRedS rA
        injection hEq1 with hB1eq hF1eq; subst hB1eq; subst hF1eq
        have hEq1' : Expr.forallE B₁0 F₁0 = Expr.forallE B₁' F₁' := QuotWHNF.forallE.whRedS rB
        injection hEq1' with hB1eq' hF1eq'; subst hB1eq'; subst hF1eq'
        have hd₁_le : LE_InterpWith Const ρ d₁.T B₁0 := (LE_InterpWith.forallE_inv hMod.const_mono hA).1
        have hnr1 : OnlyNatNoRec B₁0 := by simp [B₁0, OnlyNatNoRec]
        have hd₁0 : LE_Interp0 Valuation.nil d₁.T B₁0 :=
          LE_InterpGen.closed_eq (k := 0) ⟨trivial, trivial⟩ (fun _ h => absurd h (Nat.not_lt_zero _))
            (hMod.le_interp_to0 hnr1 hd₁_le)
        have hM1 : LE_InterpWith Const ρ (WShape.lam' g₁).T (natRecSuccEq.lhs.instL [l]) := by
          unfold WShape.lam'; simp only [hnz₁, dite_true]; exact hM
        let E (b : Bool) : Expr := if b then natRecSuccEq.lhs.instL [l] else natRecSuccEq.rhs.instL [l]
        have step1 : ∀ {m₁ m₂ : Expr} {p₁ : WShape k₁} (ba bb : Bool),
            p₁.HasType d₁ → Der t U Γ₀ m₁ m₂ B₁0 → (GenLR t quotOn hMod.closed U Γ₀).DefEq m₁ m₂ B₁0 p₁ d₁ →
            (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app (E ba) m₁) (.app (E bb) m₂) (F₁0.inst m₁) (g₁.app p₁) (f₁.app p₁) := by
          intro m₁ m₂ p₁ ba bb hp₁ hm hLR_m
          have hgp1_ht : (g₁.app p₁).HasType (f₁.app p₁) := WShape.HasTypeLam.app htm₁ p₁
          have hf1_le : LE_InterpWith Const (ρ.push p₁.T) (f₁.app p₁).T F₁0 := (LE_InterpWith.forallE_inv' hMod.const_mono hA).2 p₁
          have hg1_m := LE_InterpWith.lam_inv' hMod.const_mono hM1 p₁
          have hTy_F1 : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (F₁0.inst m₁) (F₁0.inst m₁) (f₁.app p₁) :=
            hPi₁.2 hp₁ hm.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_m)
          cases k₁ with
          | zero =>
            have hbot : f₁.app p₁ = WShape.bot := LE_InterpWith.forallE_shape_cases0 hf1_le
            rw [hbot]; trivial
          | succ k₂ =>
            generalize hf1_eq : f₁.app p₁ = a_2 at hgp1_ht hf1_le hTy_F1
            generalize hg1_eq : g₁.app p₁ = m_2 at hgp1_ht hg1_m
            rcases LE_InterpWith.forallE_shape_casesS hf1_le hgp1_ht.isType with rfl | ⟨d₂, f₂, rfl, _⟩
            · trivial
            · rcases WShape.HasType.forallE_inv hgp1_ht with rfl | ⟨g₂, hnz₂, rfl, htm₂⟩
              · trivial
              · let B₂0 : Expr := .app m₁ (.const natZeroName [])
                let F₂0 : Expr :=
                  .forallE
                    (.forallE (.const natName [])
                      (.forallE (.app m₁.lift.lift (.bvar 0))
                        (.app m₁.lift.lift.lift (.app (.const natSuccName []) (.bvar 1)))))
                    (.forallE (.const natName []) (.app m₁.lift.lift.lift (.app (.const natSuccName []) (.bvar 0))))
                have hF1_inst : F₁0.inst m₁ = .forallE B₂0 F₂0 := by
                  simp [F₁0, B₂0, F₂0, Expr.inst, Expr.instVar, liftN_two_eq, liftN_three_eq, Expr.liftN_zero]
                obtain ⟨B₂, F₂, B₂', F₂', u₂, v₂, _, _, rA₂, rB₂, pA₂, _, _, _, hB₂, hF₂, _, _, hValB₂, hPi₂⟩ := GenLRS.tyDefEq_forallE_eq_inv hF1_inst hTy_F1
                have hEq2 : Expr.forallE B₂0 F₂0 = Expr.forallE B₂ F₂ := QuotWHNF.forallE.whRedS (hF1_inst ▸ rA₂)
                injection hEq2 with hB2eq hF2eq; subst hB2eq; subst hF2eq
                have hEq2' : Expr.forallE B₂0 F₂0 = Expr.forallE B₂' F₂' := QuotWHNF.forallE.whRedS (hF1_inst ▸ rB₂)
                injection hEq2' with hB2eq' hF2eq'; subst hB2eq'; subst hF2eq'
                have hd₂_le : LE_InterpWith Const (ρ.push p₁.T) d₂.T (.app (.bvar 0) (.const natZeroName [])) :=
                  (LE_InterpWith.forallE_inv hMod.const_mono hf1_le).1
                have hnr2 : OnlyNatNoRec (.app (.bvar 0) (.const natZeroName [])) := by
                  simp [OnlyNatNoRec]
                have hd₂0 : LE_Interp0 (Valuation.nil.push p₁.T) d₂.T (.app (.bvar 0) (.const natZeroName [])) :=
                  LE_InterpGen.closed_eq (k := 1) ⟨Nat.zero_lt_one, trivial⟩
                    (fun i hi => by cases i with | zero => rfl | succ _ => omega)
                    (hMod.le_interp_to0 hnr2 hd₂_le)
                have hg2_m := by
                  have hlam2 : WShape.lam g₂ hnz₂ = WShape.lam' g₂ := by unfold WShape.lam'; simp [hnz₂]
                  rw [hlam2] at hg1_m; exact hg1_m
                have step2 : ∀ {z₁ z₂ : Expr} {p₂ : WShape k₂} (ba' bb' : Bool) {ma mb : Expr},
                    Der t U Γ₀ ma mb B₁0 → (GenLR t quotOn hMod.closed U Γ₀).DefEq ma mb B₁0 p₁ d₁ →
                    Der t U Γ₀ ma m₁ B₁0 → (GenLR t quotOn hMod.closed U Γ₀).DefEq ma m₁ B₁0 p₁ d₁ →
                    p₂.HasType d₂ → Der t U Γ₀ z₁ z₂ B₂0 → (GenLR t quotOn hMod.closed U Γ₀).DefEq z₁ z₂ B₂0 p₂ d₂ →
                    (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app (.app (E ba') ma) z₁) (.app (.app (E bb') mb) z₂)
                      (F₂0.inst z₁) (g₂.app p₂) (f₂.app p₂) := by
                  intro z₁ z₂ p₂ ba' bb' ma mb hma hLR_ma hma1 hLR_ma1 hp₂ hz hLR_z
                  have hgp2_ht : (g₂.app p₂).HasType (f₂.app p₂) := WShape.HasTypeLam.app htm₂ p₂
                  have hf2_le : LE_InterpWith Const ((ρ.push p₁.T).push p₂.T) (f₂.app p₂).T
                      (.forallE
                        (.forallE (.const natName [])
                          (.forallE (.app (.bvar 2) (.bvar 0))
                            (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1)))))
                        (.forallE (.const natName []) (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 0))))) :=
                    (LE_InterpWith.forallE_inv' hMod.const_mono hf1_le).2 p₂
                  have hg2_p2_m := LE_InterpWith.lam_inv' hMod.const_mono hg2_m p₂
                  have hTy_F2 : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (F₂0.inst z₁) (F₂0.inst z₁) (f₂.app p₂) :=
                    hPi₂.2 hp₂ hz.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_z)
                  let B₃0 : Expr :=
                    .forallE (.const natName [])
                      (.forallE (.app m₁.lift (.bvar 0))
                        (.app m₁.lift.lift (.app (.const natSuccName []) (.bvar 1))))
                  let F₃0 : Expr := .forallE (.const natName []) (.app m₁.lift.lift (.app (.const natSuccName []) (.bvar 0)))
                  have hF2_inst : F₂0.inst z₁ = .forallE B₃0 F₃0 := by
                    simp [F₂0, B₃0, F₃0, Expr.inst, Expr.instVar, lift2_inst1, lift3_inst2]
                  cases k₂ with
                  | zero =>
                    have hbot : f₂.app p₂ = WShape.bot := LE_InterpWith.forallE_shape_cases0 hf2_le
                    rw [hbot]; trivial
                  | succ k₃ =>
                    generalize hf2_eq : f₂.app p₂ = a_3 at hgp2_ht hf2_le hTy_F2
                    generalize hg2_eq : g₂.app p₂ = m_3 at hgp2_ht hg2_p2_m
                    rcases LE_InterpWith.forallE_shape_casesS hf2_le hgp2_ht.isType with rfl | ⟨d₃, f₃, rfl, _⟩
                    · trivial
                    · rcases WShape.HasType.forallE_inv hgp2_ht with rfl | ⟨g₃, hnz₃, rfl, htm₃⟩
                      · trivial
                      · obtain ⟨B₃, F₃, B₃', F₃', u₃, v₃, _, _, rA₃, rB₃, pA₃, _, _, _, hB₃, hF₃, _, _, hValB₃, hPi₃⟩ := GenLRS.tyDefEq_forallE_eq_inv hF2_inst hTy_F2
                        have hEq3 : Expr.forallE B₃0 F₃0 = Expr.forallE B₃ F₃ := QuotWHNF.forallE.whRedS (hF2_inst ▸ rA₃)
                        injection hEq3 with hB3eq hF3eq; subst hB3eq; subst hF3eq
                        have hEq3' : Expr.forallE B₃0 F₃0 = Expr.forallE B₃' F₃' := QuotWHNF.forallE.whRedS (hF2_inst ▸ rB₃)
                        injection hEq3' with hB3eq' hF3eq'; subst hB3eq'; subst hF3eq'
                        have hd₃_le : LE_InterpWith Const ((ρ.push p₁.T).push p₂.T) d₃.T
                            (.forallE (.const natName [])
                              (.forallE (.app (.bvar 2) (.bvar 0))
                                (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))) :=
                          (LE_InterpWith.forallE_inv hMod.const_mono hf2_le).1
                        have hnr3 : OnlyNatNoRec (.forallE (.const natName [])
                            (.forallE (.app (.bvar 2) (.bvar 0))
                              (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))) := by
                          simp [OnlyNatNoRec]
                        have hcl3 : (Expr.forallE (.const natName [])
                            (.forallE (.app (.bvar 2) (.bvar 0))
                              (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))).ClosedN 2 := by
                          simp only [Expr.ClosedN]
                          exact ⟨trivial, ⟨⟨by omega, by omega⟩, ⟨by omega, ⟨trivial, by omega⟩⟩⟩⟩
                        have hd₃0 : LE_Interp0 ((Valuation.nil.push p₁.T).push p₂.T) d₃.T
                            (.forallE (.const natName [])
                              (.forallE (.app (.bvar 2) (.bvar 0))
                                (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))) :=
                          LE_InterpGen.closed_eq (k := 2) hcl3
                            (fun i hi => by
                              cases i with
                              | zero => rfl
                              | succ j => cases j with | zero => rfl | succ _ => omega)
                            (hMod.le_interp_to0 hnr3 hd₃_le)
                        have hg3_m := by
                          have hlam3 : WShape.lam g₃ hnz₃ = WShape.lam' g₃ := by unfold WShape.lam'; simp [hnz₃]
                          rw [hlam3] at hg2_p2_m; exact hg2_p2_m
                        have step3 : ∀ {s₁ s₂ : Expr} {p₃ : WShape k₃} (ba'' bb'' : Bool) {ma' mb' za zb : Expr},
                            Der t U Γ₀ ma' mb' B₁0 → (GenLR t quotOn hMod.closed U Γ₀).DefEq ma' mb' B₁0 p₁ d₁ →
                            Der t U Γ₀ ma' m₁ B₁0 → (GenLR t quotOn hMod.closed U Γ₀).DefEq ma' m₁ B₁0 p₁ d₁ →
                            Der t U Γ₀ za zb B₂0 → (GenLR t quotOn hMod.closed U Γ₀).DefEq za zb B₂0 p₂ d₂ →
                            p₃.HasType d₃ → Der t U Γ₀ s₁ s₂ B₃0 → (GenLR t quotOn hMod.closed U Γ₀).DefEq s₁ s₂ B₃0 p₃ d₃ →
                            (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app (.app (.app (E ba'') ma') za) s₁)
                              (.app (.app (.app (E bb'') mb') zb) s₂)
                              (F₃0.inst s₁) (g₃.app p₃) (f₃.app p₃) := by
                          intro s₁ s₂ p₃ ba'' bb'' ma' mb' za zb hma' hLR_ma' hma1' hLR_ma1' hza hLR_za hp₃ hs hLR_s
                          have hgp3_ht : (g₃.app p₃).HasType (f₃.app p₃) := WShape.HasTypeLam.app htm₃ p₃
                          have hf3_le : LE_InterpWith Const (((ρ.push p₁.T).push p₂.T).push p₃.T) (f₃.app p₃).T
                              (.forallE (.const natName []) (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 0)))) :=
                            (LE_InterpWith.forallE_inv' hMod.const_mono hf2_le).2 p₃
                          have hg3_p3_m := LE_InterpWith.lam_inv' hMod.const_mono hg3_m p₃
                          have hTy_F3 : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (F₃0.inst s₁) (F₃0.inst s₁) (f₃.app p₃) :=
                            hPi₃.2 hp₃ hs.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_s)
                          let B₄0 : Expr := .const natName []
                          let F₄0 : Expr := .app m₁.lift (.app (.const natSuccName []) (.bvar 0))
                          have hF3_inst : F₃0.inst s₁ = .forallE B₄0 F₄0 := by
                            simp [F₃0, B₄0, F₄0, Expr.inst, Expr.instVar, lift2_inst1]
                          cases k₃ with
                          | zero =>
                            have hbot : f₃.app p₃ = WShape.bot := LE_InterpWith.forallE_shape_cases0 hf3_le
                            rw [hbot]; trivial
                          | succ k₄ =>
                            generalize hf3_eq : f₃.app p₃ = a_4 at hgp3_ht hf3_le hTy_F3
                            generalize hg3_eq : g₃.app p₃ = m_4 at hgp3_ht hg3_p3_m
                            rcases LE_InterpWith.forallE_shape_casesS hf3_le hgp3_ht.isType with rfl | ⟨d₄, f₄, rfl, _⟩
                            · trivial
                            · rcases WShape.HasType.forallE_inv hgp3_ht with rfl | ⟨g₄, hnz₄, rfl, htm₄⟩
                              · trivial
                              · obtain ⟨B₄, F₄, B₄', F₄', u₄, v₄, _, _, rA₄, rB₄, pA₄, _, _, _, hB₄, hF₄, _, _, hValB₄, hPi₄⟩ := GenLRS.tyDefEq_forallE_eq_inv hF3_inst hTy_F3
                                have hEq4 : Expr.forallE B₄0 F₄0 = Expr.forallE B₄ F₄ := QuotWHNF.forallE.whRedS (hF3_inst ▸ rA₄)
                                injection hEq4 with hB4eq hF4eq; subst hB4eq; subst hF4eq
                                have hEq4' : Expr.forallE B₄0 F₄0 = Expr.forallE B₄' F₄' := QuotWHNF.forallE.whRedS (hF3_inst ▸ rB₄)
                                injection hEq4' with hB4eq' hF4eq'; subst hB4eq'; subst hF4eq'
                                have hd₄_nat : d₄ ≤ WShape.nat := by
                                  have h := (TShape.LE.def (Nat.le_refl k₄) (Nat.zero_le k₄)).1
                                    (hMod.natConst_le (LE_InterpWith.forallE_inv hMod.const_mono hf3_le).1)
                                  dsimp only [WShape.T, TShape.nat] at h; rwa [WShape.lift_self, WShape.lift_nat] at h
                                have hg4_m := by
                                  have hlam4 : WShape.lam g₄ hnz₄ = WShape.lam' g₄ := by unfold WShape.lam'; simp [hnz₄]
                                  rw [hlam4] at hg3_p3_m; exact hg3_p3_m
                                have step4 : ∀ {t₁ t₂ : Expr} {p₄ : WShape k₄} (bL bR : Bool)
                                    {mA mB zA zB sA sB : Expr},
                                    Der t U Γ₀ mA mB B₁0 → (GenLR t quotOn hMod.closed U Γ₀).DefEq mA mB B₁0 p₁ d₁ →
                                    Der t U Γ₀ mA m₁ B₁0 → (GenLR t quotOn hMod.closed U Γ₀).DefEq mA m₁ B₁0 p₁ d₁ →
                                    Der t U Γ₀ zA zB B₂0 → (GenLR t quotOn hMod.closed U Γ₀).DefEq zA zB B₂0 p₂ d₂ →
                                    Der t U Γ₀ sA sB B₃0 → (GenLR t quotOn hMod.closed U Γ₀).DefEq sA sB B₃0 p₃ d₃ →
                                    p₄.HasType d₄ → Der t U Γ₀ t₁ t₂ (.const natName []) →
                                    (GenLR t quotOn hMod.closed U Γ₀).DefEq t₁ t₂ (.const natName []) p₄ d₄ →
                                    (GenLR t quotOn hMod.closed U Γ₀).DefEq
                                      (.app (.app (.app (.app (E bL) mA) zA) sA) t₁)
                                      (.app (.app (.app (.app (E bR) mB) zB) sB) t₂)
                                      (.app m₁ (.app (.const natSuccName []) t₁)) (g₄.app p₄) (f₄.app p₄) := by
                                  intro t₁ t₂ p₄ bL bR mA mB zA zB sA sB
                                    hmAB hLR_mAB hmA1 hLR_mA1 hzAB hLR_zAB hsAB hLR_sAB hp₄ ht hLR_t
                                  have hp₄_nat : p₄.HasType WShape.nat := WShape.HasType.mono_r hd₄_nat WShape.HasType.nat_type hp₄
                                  have hLR_t_nat : (GenLR t quotOn hMod.closed U Γ₀).DefEq t₁ t₂ (.const natName []) p₄ WShape.nat :=
                                    (GenLR t quotOn hMod.closed U Γ₀).mono_r_1 hd₄_nat hp₄ hp₄_nat ((GenLR t quotOn hMod.closed U Γ₀).nat_iff_ty.2 ⟨.rfl, .rfl, .same, .same⟩) hLR_t
                                  -- Extract `NatRecOut p₂.T p₃.T (WShape.succ p₄).T (g₄.app p₄).T` from `hg4_m`!
                                  have hg4_body := LE_InterpWith.lam_inv' hMod.const_mono hg4_m p₄
                                  have hrec_out : NatRecOut p₂.T p₃.T (WShape.succ p₄).T (g₄.app p₄).T := by
                                    rcases hMod.natRec_app4_inv hg4_body with hb | ⟨_, mz', ms', mt', _, hmz', hms', hmt', hout⟩
                                    · exact .bot hb
                                    · have hmz_le : mz' ≤ p₂.T := LE_InterpWith.bvar_iff.1 hmz'
                                      have hms_le : ms' ≤ p₃.T := LE_InterpWith.bvar_iff.1 hms'
                                      have hmt_le : mt' ≤ (WShape.succ p₄).T := by
                                        rcases hMod.natSucc_app_inv hmt' with hbb | ⟨r, hr, hrs⟩
                                        · exact TShape.le_trans hbb (TShape.bot_le _)
                                        · exact TShape.le_trans hrs (TShape.succ_le_succ_iff.2 (LE_InterpWith.bvar_iff.1 hr))
                                      exact hout.mono_args hmz_le hms_le hmt_le
                                  have hf4_le : (f₄.app p₄).T ≤ TShape.app p₁.T (WShape.succ p₄).T := by
                                    have h := (LE_InterpWith.forallE_inv' hMod.const_mono hf3_le).2 p₄
                                    cases h with
                                    | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
                                    | app hf harg hle =>
                                      rcases hMod.natSucc_app_inv harg with hbb | ⟨r, hr, hrs⟩
                                      · exact TShape.le_trans hle (TShape.app_mono (LE_InterpWith.bvar_iff.1 hf)
                                          (TShape.le_trans hbb (TShape.bot_le _)))
                                      · exact TShape.le_trans hle (TShape.app_mono (LE_InterpWith.bvar_iff.1 hf)
                                          (TShape.le_trans hrs (TShape.succ_le_succ_iff.2 (LE_InterpWith.bvar_iff.1 hr))))
                                  -- Convert `zA, sA` to `mA`
                                  have hm1A_z : Der t U Γ₀ B₂0 (.app mA (.const natZeroName [])) (.sort l) := by
                                    simpa [B₂0, Expr.inst] using Derives.appDF hmA1.symm hMod.natZero_typed
                                  have hzAB_mA : Der t U Γ₀ zA zB (.app mA (.const natZeroName [])) :=
                                    Derives.defeqDF hm1A_z hzAB
                                  have hd₂_le_z : d₂.T ≤ TShape.app p₁.T (WShape.zero (n := 0)).T := by
                                    cases hd₂0 with
                                    | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
                                    | app hf harg hle =>
                                      exact TShape.le_trans hle (TShape.app_mono (LE_InterpGen.bvar_iff.1 hf)
                                        (TShape.le_trans (LE_InterpGen.natZero_le harg) WShape.zero_le_zero_T))
                                  have hTy_m1A_z : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq B₂0 (.app mA (.const natZeroName [])) d₂ :=
                                    (GenLR.motive_ty_of_defEq hMod hp₁ hd₁0 ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_mA1)
                                      WShape.HasType.zero_nat hMod.natZero_typed
                                      ⟨.rfl, .same, .rfl, .rfl, hMod.natZero_typed, hMod.natZero_typed⟩ hp₂.isType hd₂_le_z).2.2
                                  have hLR_zAB_mA := (GenLR t quotOn hMod.closed U Γ₀).conv hTy_m1A_z hLR_zAB
                                  have hstep_conv : ∀ {mX : Expr}, Der t U Γ₀ m₁ mX B₁0 →
                                      Der t U Γ₀ B₃0
                                        (.forallE (.const natName [])
                                          (.forallE (.app mX.lift (.bvar 0))
                                            (.app mX.lift.lift (.app (.const natSuccName []) (.bvar 1)))))
                                        (.sort (.imax (.succ .zero) (.imax l l))) := by
                                    intro mX hmX
                                    have h1 : Der t U (.cdecl (.const natName []) :: Γ₀) m₁.lift mX.lift B₁0 := by
                                      simpa [B₁0, Expr.lift, Expr.liftN] using hmX.weak hMod.closed (.cdecl (.const natName []))
                                    have hn0 : Der t U (.cdecl (.const natName []) :: Γ₀) (.bvar 0) (.bvar 0) (.const natName []) := by
                                      simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := .cdecl (.const natName []) :: Γ₀) .zeroC)
                                    have hmn : Der t U (.cdecl (.const natName []) :: Γ₀) (.app m₁.lift (.bvar 0)) (.app mX.lift (.bvar 0)) (.sort l) := by
                                      simpa [Expr.inst] using Derives.appDF h1 hn0
                                    let Γ2 := .cdecl (.app m₁.lift (.bvar 0)) :: .cdecl (.const natName []) :: Γ₀
                                    have h2 : Der t U Γ2 m₁.lift.lift mX.lift.lift B₁0 := by
                                      simpa [B₁0, Expr.lift, Expr.liftN] using h1.weak hMod.closed (.cdecl (.app m₁.lift (.bvar 0)))
                                    have hn1 : Der t U Γ2 (.bvar 1) (.bvar 1) (.const natName []) := by
                                      simpa [Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ2) (.succ .zeroC))
                                    have hsn1 : Der t U Γ2 (.app (.const natSuccName []) (.bvar 1)) (.app (.const natSuccName []) (.bvar 1)) (.const natName []) := by
                                      simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed hn1
                                    have hmsn : Der t U Γ2 (.app m₁.lift.lift (.app (.const natSuccName []) (.bvar 1)))
                                        (.app mX.lift.lift (.app (.const natSuccName []) (.bvar 1))) (.sort l) := by
                                      simpa [Expr.inst] using Derives.appDF h2 hsn1
                                    exact Derives.forallEDF hMod.nat_const_typed (Derives.forallEDF hmn hmsn)
                                  have hsAB_mA := Derives.defeqDF (hstep_conv hmA1.symm) hsAB
                                  have hd₃_unlift : LE_InterpWith Const (ρ.push p₁.T) d₃.T
                                      (.forallE (.const natName [])
                                        (.forallE (.app (.bvar 1) (.bvar 0))
                                          (.app (.bvar 2) (.app (.const natSuccName []) (.bvar 1))))) := by
                                    have hlift : (Expr.forallE (.const natName [])
                                        (.forallE (.app (.bvar 2) (.bvar 0))
                                          (.app (.bvar 3) (.app (.const natSuccName []) (.bvar 1))))) =
                                        (Expr.forallE (.const natName [])
                                          (.forallE (.app (.bvar 1) (.bvar 0))
                                            (.app (.bvar 2) (.app (.const natSuccName []) (.bvar 1))))).lift := by
                                      simp [Expr.lift, Expr.liftN]
                                    rw [hlift] at hd₃_le; exact LE_InterpWith.weak_iff.1 hd₃_le
                                  have hTy_B3_BA := GenLR.tyDefEq_stepType hp₁ hd₁0 hmA1.symm ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_mA1) hd₃_unlift hp₃.isType
                                  have hLR_sAB_mA := (GenLR t quotOn hMod.closed U Γ₀).conv hTy_B3_BA hLR_sAB
                                  -- Apply `GenLR.defEq_natRec_applied` on `(Nat.succ t₁, Nat.succ t₂)`!
                                  have hst : Der t U Γ₀ (.app (.const natSuccName []) t₁) (.app (.const natSuccName []) t₂) (.const natName []) := by
                                    simpa [Expr.inst] using Derives.appDF hMod.natSucc_typed ht
                                  have hLR_st : (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app (.const natSuccName []) t₁) (.app (.const natSuccName []) t₂)
                                      (.const natName []) (WShape.succ p₄) WShape.nat :=
                                    GenLR.defEq_natSucc_app hMod hp₄_nat (WShape.HasType.succ_nat.2 hp₄_nat) (TShape.le_refl _) ht hLR_t_nat
                                  have hres_mA := GenLR.defEq_natRec_applied hMod hl hl rfl hp₁ hd₁0 hp₂ hd₂0 hp₃ hd₃0
                                    hmAB hLR_mAB hzAB_mA hLR_zAB_mA hsAB_mA hLR_sAB_mA hrec_out
                                    (WShape.HasType.succ_nat.2 hp₄_nat) hst hLR_st (TShape.le_refl _) (TShape.le_refl _)
                                    (WShape.HasTypeLam.app htm₄ p₄) hf4_le
                                  -- Convert `hres_mA` from `mA (succ t₁)` to `m₁ (succ t₁)`, then apply `whr` forward `.recSucc` and backward `natRecSuccEq_side_red`!
                                  have hTy_mA_m1 : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (.app mA (.app (.const natSuccName []) t₁))
                                      (.app m₁ (.app (.const natSuccName []) t₁)) (f₄.app p₄) :=
                                    (GenLR.motive_ty_of_defEq hMod hp₁ hd₁0 hLR_mA1 (WShape.HasType.succ_nat.2 hp₄_nat) hst.left
                                      ((GenLR t quotOn hMod.closed U Γ₀).left hLR_st) (WShape.HasTypeLam.app htm₄ p₄).isType hf4_le).2.2
                                  have hres_m1 := (GenLR t quotOn hMod.closed U Γ₀).conv hTy_mA_m1 hres_mA
                                  have hmB1 : Der t U Γ₀ mB m₁ B₁0 := hmAB.symm.trans hmA1
                                  have hm1B_z : Der t U Γ₀ B₂0 (.app mB (.const natZeroName [])) (.sort l) := by
                                    simpa [B₂0, Expr.inst] using Derives.appDF hmB1.symm hMod.natZero_typed
                                  have h1A_st : Der t U Γ₀ (.app mA (.app (.const natSuccName []) t₁))
                                      (.app m₁ (.app (.const natSuccName []) t₁)) (.sort l) := by
                                    simpa [Expr.inst] using Derives.appDF hmA1 hst.left
                                  have h1B_st : Der t U Γ₀ (.app mB (.app (.const natSuccName []) t₂))
                                      (.app m₁ (.app (.const natSuccName []) t₁)) (.sort l) := by
                                    simpa [Expr.inst] using Derives.appDF hmB1 hst.symm
                                  have hzB_mB := Derives.defeqDF hm1B_z hzAB.right
                                  have hsB_mB := Derives.defeqDF (hstep_conv hmB1.symm) hsAB.right
                                  have hstep_A := hMod.natRecSucc_derives hl hmAB.left hzAB_mA.left (Der.left hsAB_mA) ht.left
                                  have hstep_B := hMod.natRecSucc_derives hl hmAB.right hzB_mB hsB_mB ht.right
                                  have hsrec_m1 := ((GenLR t quotOn hMod.closed U Γ₀).whr
                                    (QuotWHRedS.single .recSucc) (Derives.defeqDF h1A_st hstep_A)
                                    (QuotWHRedS.single .recSucc) (Derives.defeqDF h1B_st hstep_B)).1 hres_m1
                                  obtain ⟨hredL, hderL⟩ := natRecSuccEq_side_red hMod bL hl hmAB.left hzAB_mA.left (Der.left hsAB_mA) ht.left
                                  obtain ⟨hredR, hderR⟩ := natRecSuccEq_side_red hMod bR hl hmAB.right hzB_mB hsB_mB ht.right
                                  exact ((GenLR t quotOn hMod.closed U Γ₀).whr hredL (Derives.defeqDF h1A_st hderL)
                                    hredR (Derives.defeqDF h1B_st hderR)).2 hsrec_m1
                                refine GenLRS.defEq_lam_intro ⟨B₄0, F₄0, u₄, v₄, rA₄, pA₄, hB₄, hValB₄, hF₄, hPi₄, ?_, ?_⟩
                                · intro t₁ t₂ p₄ hp₄ ht hLR_t
                                  have hinst_t : F₄0.inst t₁ = .app m₁ (.app (.const natSuccName []) t₁) := by
                                    simp [F₄0, Expr.inst, Expr.inst_lift_self, Expr.instVar, Expr.liftN_zero]
                                  rw [hinst_t]
                                  have hmb1 : Der t U Γ₀ mb' m₁ B₁0 := hma'.symm.trans hma1'
                                  have hLR_mb1 := (GenLR t quotOn hMod.closed U Γ₀).trans ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_ma') hLR_ma1'
                                  exact ⟨step4 ba'' ba'' hma'.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_ma') hma1' hLR_ma1'
                                      hza.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_za) hs.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_s) hp₄ ht hLR_t,
                                    step4 bb'' bb'' hma'.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_ma')) hmb1 hLR_mb1
                                      hza.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_za))
                                      hs.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_s)) hp₄ ht hLR_t⟩
                                · intro t₁ p₄ hp₄ ht hLR_t
                                  have hinst_t : F₄0.inst t₁ = .app m₁ (.app (.const natSuccName []) t₁) := by
                                    simp [F₄0, Expr.inst, Expr.inst_lift_self, Expr.instVar, Expr.liftN_zero]
                                  rw [hinst_t]
                                  exact step4 ba'' bb'' hma' hLR_ma' hma1' hLR_ma1' hza hLR_za hs hLR_s hp₄ ht hLR_t
                        refine GenLRS.defEq_lam_intro ⟨B₃0, F₃0, u₃, v₃, rA₃, pA₃, hB₃, hValB₃, hF₃, hPi₃, ?_, ?_⟩
                        · intro s₁ s₂ p₃ hp₃ hs hLR_s
                          have hmb1 : Der t U Γ₀ mb m₁ B₁0 := hma.symm.trans hma1
                          have hLR_mb1 := (GenLR t quotOn hMod.closed U Γ₀).trans ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_ma) hLR_ma1
                          exact ⟨step3 ba' ba' hma.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_ma) hma1 hLR_ma1
                              hz.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_z) hp₃ hs hLR_s,
                            step3 bb' bb' hma.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_ma)) hmb1 hLR_mb1
                              hz.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_z)) hp₃ hs hLR_s⟩
                        · intro s₁ p₃ hp₃ hs hLR_s
                          exact step3 ba' bb' hma hLR_ma hma1 hLR_ma1 hz hLR_z hp₃ hs hLR_s
                refine GenLRS.defEq_lam_intro ⟨B₂0, F₂0, u₂, v₂, rA₂, pA₂, hB₂, hValB₂, hF₂, hPi₂, ?_, ?_⟩
                · intro z₁ z₂ p₂ hp₂ hz hLR_z
                  exact ⟨step2 ba ba hm.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_m) hm.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_m) hp₂ hz hLR_z,
                         step2 bb bb hm.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_m)) hm.symm ((GenLR t quotOn hMod.closed U Γ₀).symm hLR_m) hp₂ hz hLR_z⟩
                · intro z₁ p₂ hp₂ hz hLR_z
                  exact step2 ba bb hm hLR_m hm.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_m) hp₂ hz hLR_z
        refine GenLRS.defEq_lam_intro ⟨B₁0, F₁0, u₁, v₁, rA, pA, hB₁, hValB₁, hF₁, hPi₁, ?_, ?_⟩
        · intro m₁ m₂ p₁ hp₁ hm hLR_m
          exact ⟨step1 b₁ b₁ hp₁ hm hLR_m, step1 b₂ b₂ hp₁ hm hLR_m⟩
        · intro m₁ p₁ hp₁ hm hLR_m
          exact step1 b₁ b₂ hp₁ hm hLR_m


end

section
variable {Const : TShape → Name → List VLevel → Prop} {quotOn : Bool} {t : Theory}
variable [hMod : ShapeModel Const quotOn t]

/-! ## 4B. Context helpers, `GenLR.adequacy`, and identity substitution -/

private theorem esubst_lift_fun_local (σ : Subst) (e : Expr) :
    esubst (fun i => (σ i).lift) e = (esubst σ e).lift := by
  rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero, esubst_comp]
  apply esubst_congr
  intro i
  rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero]

private theorem Subst.lift_eq_cons_weak (σ : Subst) :
    σ.lift = Subst.cons (fun i => (σ i).lift) (.bvar 0) := by
  funext i; cases i <;> rfl

omit hMod in
/-- Weakening a `SubstCongr` by an arbitrary local declaration in the target context. -/
theorem SubstCongr.weak (hMod : ShapeModel Const quotOn t) {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst} (d : LocalDecl)
    (S : SubstCongr t U Γ₀ σ σ' Γ) :
    SubstCongr t U (d :: Γ₀) (fun i => (σ i).lift) (fun i => (σ' i).lift) Γ where
  ctx := S.ctx
  left := SafeSubstSelf.weak hMod.closed d S.left
  right := SafeSubstSelf.weak hMod.closed d S.right
  congr h := by
    rw [esubst_lift_fun_local, esubst_lift_fun_local, esubst_lift_fun_local]
    exact (S.congr h).weak hMod.closed d

omit hMod in
/-- Lifting a `SubstCongr` across a `.cdecl A` binder. -/
theorem SubstCongr.lift_cdecl (hMod : ShapeModel Const quotOn t) {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst}
    {A : Expr} {u : VLevel}
    (S : SubstCongr t U Γ₀ σ σ' Γ) (hA : Der t U Γ A A (.sort u)) :
    SubstCongr t U (.cdecl (esubst σ A) :: Γ₀) σ.lift σ'.lift (.cdecl A :: Γ) := by
  have h0 : Der t U (.cdecl (esubst σ A) :: Γ₀) (.bvar 0) (.bvar 0) (esubst (fun i => (σ i).lift) A) := by
    rw [esubst_lift_fun_local]; exact .bvar .zeroC
  rw [Subst.lift_eq_cons_weak σ, Subst.lift_eq_cons_weak σ']
  exact (S.weak hMod (.cdecl (esubst σ A))).cons_cdecl hMod hA h0

/-- Extract `(GenLR t quotOn hMod.closed U Γ₀).TyDefEq (esubst σ A) (esubst σ B) a` from `GenLR.Adequate` on `Der t U Γ A B (.sort u)`. -/
theorem GenLR.tyDefEq_of_sort_lr {U n : Nat} {Γ₀ Γ : List LocalDecl} {ρ : Valuation}
    {σ : Subst} {A B : Expr} {u : VLevel} {a : WShape n}
    (HAB : Der t U Γ A B (.sort u))
    (ihAB : ∀ {ρ' n'} {m' a' : WShape n'},
      LE_InterpWith Const ρ' m'.T (stripExpr Γ A) →
      LE_InterpWith Const ρ' a'.T (stripExpr Γ (.sort u)) →
      m'.HasType a' → GenLR.Adequate Const quotOn t U Γ₀ Γ ρ' A B (.sort u) m' a')
    (ha : LE_InterpWith Const ρ a.T (stripExpr Γ A)) (hta : a.HasType WShape.type)
    (W : GenLR.SubstWF Const quotOn t U Γ₀ σ σ Γ ρ) :
    (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (esubst σ A) (esubst σ B) a := by
  obtain ⟨m', s', ham', hm'A, hs', htm'⟩ := (hMod.le_sound HAB W.toSubstCongr.ctx W.fits).2 ha
  let K := max (max n m'.1) s'.1
  have hnK : n ≤ K := Nat.le_trans (Nat.le_max_left n m'.1) (Nat.le_max_left _ s'.1)
  have hmK : m'.1 ≤ K := Nat.le_trans (Nat.le_max_right n m'.1) (Nat.le_max_left _ s'.1)
  have hsK : s'.1 ≤ K := Nat.le_max_right _ s'.1
  let mK : WShape K := m'.2.lift K hmK
  let sK : WShape K := s'.2.lift K hsK
  have hmK_le : LE_InterpWith Const ρ mK.T (stripExpr Γ A) := hm'A.mono hMod.const_mono (TShape.lift_eqv hmK).2
  have hsK_le : LE_InterpWith Const ρ sK.T (.sort u) := by
    rw [stripExpr_sort] at hs'; exact hs'.mono hMod.const_mono (TShape.lift_eqv hsK).2
  have hmemK : mK.HasType sK := (TShape.HasType.def hmK hsK).1 htm'
  have hdef : (GenLR t quotOn hMod.closed U Γ₀).DefEq (esubst σ A) (esubst σ B) (.sort u) mK sK := by
    simpa [esubst] using (ihAB hmK_le (by rwa [stripExpr_sort]) hmemK).2 W
  exact GenLR.toValTy hnK (TShape.le_trans ham' (TShape.lift_eqv hmK).1) hta hsK_le hmemK hdef

private theorem inst_liftN1_bvar0_local (e : Expr) : (e.liftN 1 1).inst (.bvar 0) = e := by
  have h : ∀ (e : Expr) (k : Nat), (e.liftN 1 (k + 1)).inst (.bvar 0) k = e := by
    intro e; induction e with
    | bvar i =>
      intro k
      simp only [Expr.liftN, Lean4Lean.liftVar, Expr.inst, Expr.instVar]
      by_cases h1 : i < k + 1
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i < k
        · simp [h2]
        · have hik : i = k := by omega
          subst hik; simp
      · simp only [h1, ↓reduceIte]
        have hgt : ¬ (1 + i < k) := by omega
        have hne : ¬ (1 + i = k) := by omega
        simp [hgt, hne]
    | sort _ | const _ _ | lit _ => intro _; rfl
    | app _ _ ih1 ih2 => intro k; simp [Expr.liftN, Expr.inst, ih1, ih2]
    | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 => intro k; simp [Expr.liftN, Expr.inst, ih1, ih2]
    | letE _ _ _ ih1 ih2 ih3 => intro k; simp [Expr.liftN, Expr.inst, ih1, ih2, ih3]
    | proj _ _ _ ih => intro k; simp [Expr.liftN, Expr.inst, ih]
  exact h e 0

omit hMod in
private theorem Path.supply_cdecl (hclosed : EnvClosed t.visible t.equations)
    {U : Nat} {Γ : List LocalDecl} {A B C a : Expr}
    (p : Path t U (.cdecl A :: Γ) B C) (ha : Der t U Γ a a A) :
    Path t U Γ (B.inst a) (C.inst a) := by
  induction p with
  | same => exact .same
  | next _ h ih => exact ih.next (by simpa [Expr.inst] using h.supply hclosed (d := .cdecl A) ha .zero)

theorem GenLR.defEq_of_sort_le {U n : Nat} {Γ₀ : List LocalDecl} {M N A : Expr}
    {m a : WShape n} {l : VLevel} {ρ : Valuation}
    (hp : ∃ l', Path t U Γ₀ A (.sort l'))
    (hA : LE_InterpWith Const ρ a.T (.sort l))
    (hty : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq M N m) :
    (GenLR t quotOn hMod.closed U Γ₀).DefEq M N A m a := by
  have hle : a ≤ WShape.sort (vlevelNonZero l) := by
    have h := (TShape.LE.def (Nat.le_refl n) (Nat.zero_le n)).1 (LE_InterpWith.sort_le hA)
    dsimp only [WShape.T, TShape.sort] at h
    rwa [WShape.lift_self, WShape.lift_sort] at h
  rcases WShape.le_sort_iff.1 hle with rfl | rfl
  · cases n <;> trivial
  · exact GenLR.defEq_of_tyDefEq hMod.closed hp hty


/-- Helper: closed adequacy for any inert constant `c` whose shape predicate collapses to `bot`. -/
theorem GenLR.derAdequate_const_bot {U : Nat} {Γ₀ Γ : List LocalDecl}
    {c : Name} {ls₁ ls₂ : List VLevel} {ty : Expr}
    (hcl : ty.ClosedN 0)
    (hbot : ∀ {m}, Const m c ls₁ → m ≤ TShape.bot)
    (hTy_nil : GenLR.AdequateTy Const quotOn t U Γ₀ [] ty) :
    GenLR.DerAdequate Const quotOn t U Γ₀ Γ (.const c ls₁) (.const c ls₂) ty := by
  refine ⟨fun {ρ n m a} hM _ hmem => ?_, ?_⟩
  · rw [stripExpr_const] at hM
    have hm_le : m.T ≤ TShape.bot := by
      cases hM with
      | bot hb => exact hb
      | const hc => exact hbot hc
    have hm_bot : m = WShape.bot := TShape.le_bot.1 hm_le
    subst hm_bot; exact GenLR.Adequate.bot hmem.isType
  · intro ρ n a hA hta σ σ' _
    rw [stripExpr_closed hcl] at hA
    have hA_nil : LE_InterpWith Const Valuation.nil a.T (stripExpr [] ty) := by
      rw [stripExpr_closed hcl]
      exact (LE_InterpWith.closed_iff (closedN_zetaErase hcl)).1 hA
    rw [closedN_esubst_zero hcl, closedN_esubst_zero hcl]
    simpa [esubst_id] using hTy_nil hA_nil hta (GenLR.SubstWF.nil Subst.id)

/-! ## 5. Master sub-theory adequacy driver `GenLR.adequacy_sub` -/

/-- Master adequacy theorem for any sub-theory `s` growing into a `NatShapeModel t`.
Handles all structural/core rules (`bvar`, `bvarZeta`, `symm`, `trans`, `sortDF`,
`delta`, `appDF`, `lamDF`, `forallEDF`, `defeqDF`, `beta`, `eta`, `proofIrrel`,
`letDF`, `zeta`, `natLitDF`, `strLitDF`, `projDF`, `projBeta`, `structEta`, `unique`)
plus all 4 `Nat` constants and both `Nat.rec` iota equations once; consumers supply
only type adequacy for non-`Nat` constants and adequacy for any non-`Nat` equations. -/
theorem GenLR.adequacy_sub {s : Theory} (hgrow : Grows s t)
    {U : Nat} {Γ₀ Γ : List LocalDecl} {M N A : Expr}
    (hConst : ∀ {Γ' c ci ls₁ ls₂},
      s.visible.lookup c = some ci →
      constAllowed .safe ci →
      ci.type.LevelWF ci.uvars →
      (∀ l ∈ ls₁, l.WF U) →
      (∀ l ∈ ls₂, l.WF U) →
      ls₁.length = ci.uvars →
      List.Forall₂ (· ≈ ·) ls₁ ls₂ →
      GenLR.DerAdequate Const quotOn t U Γ₀ Γ' (.const c ls₁) (.const c ls₂) (ci.type.instL ls₁))
    (hExtra : ∀ {Γ' df ls},
      s.equations df →
      eqAllowed .safe df →
      df.lhs.LevelWF df.uvars →
      df.rhs.LevelWF df.uvars →
      df.type.LevelWF df.uvars →
      (∀ l ∈ ls, l.WF U) →
      ls.length = df.uvars →
      GenLR.DerAdequate Const quotOn t U Γ₀ Γ' (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls))
    (hSingleCtorBot : ∀ ⦃tn indU T nP nI nN allNms ctorNm isRec isRefl uInd m ls⦄,
      s.visible.lookup tn =
        some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      Const m tn ls → m ≤ TShape.bot)
    (H : Derives s U .safe Γ M N A) :
    GenLR.DerAdequate Const quotOn t U Γ₀ Γ M N A := by
  induction H with
  | @bvar Γ i A h =>
    refine ⟨fun hM hA hmem => .refl fun W => W.bvar h hM hA hmem,
            by intro _ _ _ hA hta _ _ W; exact W.bvar_ty h hA hta⟩
  | @bvarZeta Γ i v A h =>
    refine ⟨fun hM hA hmem =>
      ⟨fun W => let ⟨h1, _, h3⟩ := W.bvarZeta h hM hA hmem; ⟨h1, h3⟩,
       fun W => (W.bvarZeta h hM hA hmem).2.1⟩,
      by intro _ _ _ hA hta _ _ W; exact W.bvar_ty (LocalValLookup.toTyLookup h) hA hta⟩
  | @symm Γ M N A H_raw ih =>
    have H := H_raw.weakenTheory hgrow
    refine ⟨fun hM hA hmem => GenLR.Adequate.fits_ctx fun hfits hctx =>
      (ih.1 ((hMod.le_sound H hctx hfits).1.2 hM) hA hmem).symm, ih.2⟩
  | @trans Γ M₁ M₂ M₃ A H₁_raw _ ih₁ ih₂ =>
    have H₁ := H₁_raw.weakenTheory hgrow
    refine ⟨fun hM hA hmem => GenLR.Adequate.fits_ctx fun hfits hctx =>
      (ih₁.1 hM hA hmem).trans (ih₂.1 ((hMod.le_sound H₁ hctx hfits).1.1 hM) hA hmem), ih₁.2⟩
  | @sortDF Γ l₁ l₂ hl₁ hl₂ hle =>
    refine ⟨fun {ρ n m a} hM hA hmem => ?_,
            by intro _ _ _ hA hta _ _ _; exact GenLR.tyDefEq_sort rfl hA hta⟩
    rw [stripExpr_sort] at hM hA
    have ha_sort : a.T ≤ TShape.sort true := by
      have h := LE_InterpWith.sort_le hA; rwa [vlevelNonZero_succ] at h
    have ha_w : a ≤ WShape.type := by
      have h := (TShape.LE.def (Nat.le_refl n) (Nat.zero_le n)).1 ha_sort
      dsimp only [WShape.T, TShape.sort] at h; rwa [WShape.lift_self, WShape.lift_sort] at h
    have hm_ty : m.HasType WShape.type := WShape.HasType.mono_r ha_w WShape.HasType.sort_type hmem
    have hM2 : LE_InterpWith Const ρ m.T (.sort l₂) := by
      have h := LE_InterpWith.sort_le hM; rw [vlevelNonZero_congr hle] at h; exact .sort h
    refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ?_⟩
    · exact GenLR.defEq_of_sort_le ⟨.succ l₁, .same⟩ hA (GenLR.tyDefEq_sort rfl hM hm_ty)
    · exact GenLR.defEq_of_sort_le ⟨.succ l₁, .same⟩ hA (GenLR.tyDefEq_sort rfl hM2 hm_ty)
    · exact GenLR.defEq_of_sort_le ⟨.succ l₁, .same⟩ hA (GenLR.tyDefEq_sort hle hM hm_ty)
  | @constDF Γ c ci ls₁ ls₂ hit hsafe hwf wfls₁ wfls₂ len heq =>
    exact hConst hit hsafe hwf wfls₁ wfls₂ len heq
  | delta hit _ hval =>
    have hnone := hMod.no_delta (hgrow.visible.lookup hit)
    rw [hval] at hnone; cases hnone
  | @appDF Γ f f' a a' A B hf_raw ha_raw ihf iha =>
    have hf := hf_raw.weakenTheory hgrow
    have ha := ha_raw.weakenTheory hgrow
    -- First: presupposed type adequacy for `B.inst a` via singleton Pi shape on `ihf.2`!
    have hTyBa : GenLR.AdequateTy Const quotOn t U Γ₀ Γ (B.inst a) := by
      intro ρ n aB haB htaB σ σ' W
      rw [stripExpr_inst_cdecl Γ A B a] at haB
      obtain ⟨x, hB, hx⟩ := (LE_InterpWith.inst_iff hMod.const_mono hMod.const_join).1 haB
      obtain ⟨x', dA, hxx', hx', hdA, htx'⟩ := (hMod.le_sound ha W.toSubstCongr.ctx W.fits).2 hx
      let K := max (max n x'.1) dA.1
      have hnK : n ≤ K := Nat.le_trans (Nat.le_max_left n x'.1) (Nat.le_max_left _ dA.1)
      have hxK : x'.1 ≤ K := Nat.le_trans (Nat.le_max_right n x'.1) (Nat.le_max_left _ dA.1)
      have hdK : dA.1 ≤ K := Nat.le_max_right _ dA.1
      let aBK : WShape K := aB.lift K hnK
      let xK : WShape K := x'.2.lift K hxK
      let dK : WShape K := dA.2.lift K hdK
      have htaBK : aBK.HasType WShape.type := by
        simpa [WShape.type] using (WShape.HasType.lift_iff hnK).2 htaB
      have htxK : xK.HasType dK := (TShape.HasType.def hxK hdK).1 htx'
      have hxK_le : LE_InterpWith Const ρ xK.T (stripExpr Γ a) := hx'.mono hMod.const_mono (TShape.lift_eqv hxK).2
      have hdK_le : LE_InterpWith Const ρ dK.T (stripExpr Γ A) := hdA.mono hMod.const_mono (TShape.lift_eqv hdK).2
      have hB_K : LE_InterpWith Const (ρ.push xK.T) aBK.T (stripExpr (.cdecl A :: Γ) B) :=
        (hB.mono hMod.const_mono (TShape.lift_eqv hnK).2).mono_l
          ((Valuation.LE.refl ρ).push (TShape.le_trans hxx' (TShape.lift_eqv hxK).1))
      let piS : WShape (K + 1) := WShape.forallE dK (WShapeFun.single xK aBK)
      have hpiS_le : LE_InterpWith Const ρ piS.T (stripExpr Γ (.forallE A B)) := by
        rw [stripExpr_forallE]
        exact LE_InterpWith.forallE_single hdK_le htxK hB_K
      have hpiS_ty : piS.HasType WShape.type :=
        WShape.HasType.forallE_sort.2 (WShape.HasTypePi.of_forall (WShape.HasDom.single htxK) fun z _ => by
          by_cases hxz : xK ≤ z
          · rw [WShapeFun.app_single_ge hxz]; exact htaBK
          · rw [WShapeFun.app_single_not_ge hxz]; exact WShape.HasType.bot_sort)
      have hTy_pi : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (esubst σ (.forallE A B)) (esubst σ' (.forallE A B)) piS :=
        ihf.2 hpiS_le hpiS_ty W
      obtain ⟨B₁, F₁, B₂, F₂, _, _, _, _, rA, rB, _, _, _, _, _, _, _, _, _, hPi⟩ := GenLRS.tyDefEq_forallE_inv hTy_pi
      have hEq1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁ F₁ := QuotWHNF.forallE.whRedS rA
      injection hEq1 with hB1 hF1; subst hB1; subst hF1
      have hEq2 : Expr.forallE (esubst σ' A) (esubst σ'.lift B) = Expr.forallE B₂ F₂ := QuotWHNF.forallE.whRedS rB
      injection hEq2 with hB2 hF2; subst hB2; subst hF2
      have ha_der : Der t U Γ₀ (esubst σ a) (esubst σ' a) (esubst σ A) := W.toSubstCongr.congr (Der.left ha)
      have hxa_lr : (GenLR t quotOn hMod.closed U Γ₀).DefEq (esubst σ a) (esubst σ' a) (esubst σ A) xK dK :=
        ((iha.1 hxK_le hdK_le htxK).1 W).1
      have h1 := (hPi.1 htxK ha_der hxa_lr).1
      have h2 := hPi.2 htxK ha_der.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm hxa_lr))
      have htr := (GenLR t quotOn hMod.closed U Γ₀).trans_ty h1 h2
      rw [WShapeFun.app_single_ge (WShape.le_refl xK)] at htr
      rw [esubst_inst, esubst_inst]
      exact (GenLR.TyDefEq.lift hMod.closed hnK htaB).1 htr
    refine ⟨fun {ρ n m aB} hM hA hmem => GenLR.Adequate.fits_ctx fun hfits hctx => ?_, hTyBa⟩
    rw [stripExpr_app] at hM
    cases hM with
    | bot hb =>
      have hm_bot : m = WShape.bot := TShape.le_bot.1 hb
      subst hm_bot; exact GenLR.Adequate.bot hmem.isType
    | @app _ f_m a_m _ _ _ hf_m ha_m hle_m =>
      obtain ⟨g', pi', hfg', hg'f, hpi'AB, htg'⟩ := (hMod.le_sound hf hctx hfits).2 hf_m
      rcases pi' with ⟨r_pi, piW⟩
      cases r_pi with
      | zero =>
        rw [stripExpr_forallE] at hpi'AB
        have hpi_bot : piW = WShape.bot := LE_InterpWith.forallE_shape_cases0 hpi'AB
        subst hpi_bot
        have hg_bot : g' ≤ TShape.bot := htg'.bot_r (TShape.le_bot.2 rfl)
        have hm_bot_t : m.T ≤ TShape.bot :=
          TShape.le_trans hle_m (by
            have h := TShape.app_mono (TShape.le_trans hfg' hg_bot) (TShape.le_refl a_m)
            rwa [TShape.app_bot_l] at h)
        have hm_bot : m = WShape.bot := TShape.le_bot.1 hm_bot_t
        subst hm_bot; exact GenLR.Adequate.bot hmem.isType
      | succ k =>
        rw [stripExpr_forallE] at hpi'AB
        have hpiW_ty : piW.HasType WShape.type := by
          have ht := (TShape.HasType.def (Nat.le_refl (k + 1)) (Nat.zero_le (k + 1))).1 htg'.isType
          dsimp only [WShape.T, TShape.type, TShape.sort] at ht
          rwa [WShape.lift_self, WShape.lift_sort] at ht
        rcases LE_InterpWith.forallE_shape_casesS hpi'AB hpiW_ty with rfl | ⟨d_pi, f_pi, rfl, _⟩
        · have hg_bot : g' ≤ TShape.bot := htg'.bot_r (TShape.le_bot.2 rfl)
          have hm_bot_t : m.T ≤ TShape.bot :=
            TShape.le_trans hle_m (by
              have h := TShape.app_mono (TShape.le_trans hfg' hg_bot) (TShape.le_refl a_m)
              rwa [TShape.app_bot_l] at h)
          have hm_bot : m = WShape.bot := TShape.le_bot.1 hm_bot_t
          subst hm_bot; exact GenLR.Adequate.bot hmem.isType
        · rcases TShape.HasType.forallE_inv htg' with hg_bot | ⟨ng, g_f, hnz_g, hg_eq, htm_g⟩
          · have hm_bot_t : m.T ≤ TShape.bot :=
              TShape.le_trans hle_m (by
                have h := TShape.app_mono (TShape.le_trans hfg' hg_bot) (TShape.le_refl a_m)
                rwa [TShape.app_bot_l] at h)
            have hm_bot : m = WShape.bot := TShape.le_bot.1 hm_bot_t
            subst hm_bot; exact GenLR.Adequate.bot hmem.isType
          · -- Lift `g_f` and `(d_pi, f_pi)` to common rank `K := max ng k`
            let K := max ng k
            have hngK : ng ≤ K := Nat.le_max_left ng k
            have hkK : k ≤ K := Nat.le_max_right ng k
            let gK : WShapeFun K := g_f.lift K hngK
            let hnzK : gK.val.NonZero := (WShapeFun.nonZero_lift_iff hngK).2 hnz_g
            let dK : WShape K := d_pi.lift K hkK
            let fK : WShapeFun K := f_pi.lift K hkK
            have htmK : WShape.HasTypeLam gK dK fK := htm_g
            have hgfK_ht : (WShape.lam gK hnzK).HasType (WShape.forallE dK fK) :=
              WShape.HasType.lam_forallE.2 htmK
            have hgK_le : LE_InterpWith Const ρ (WShape.lam gK hnzK).T (stripExpr Γ f) := by
              rw [hg_eq] at hg'f
              exact hg'f.mono hMod.const_mono (TShape.lift_eqv (x := WShape.lam g_f hnz_g) (Nat.succ_le_succ hngK)).2
            have hpiK_le : LE_InterpWith Const ρ (WShape.forallE dK fK).T (stripExpr Γ (.forallE A B)) := by
              rw [stripExpr_forallE]
              exact hpi'AB.mono hMod.const_mono (TShape.lift_eqv (x := WShape.forallE d_pi f_pi) (Nat.succ_le_succ hkK)).2
            -- Apply `WShape.HasDom.elim_T` to `a_m`!
            obtain ⟨p, hp_le, hp_ty, happ_le⟩ := WShape.HasDom.elim_T htmK.2.1 a_m
            have hp_a : LE_InterpWith Const ρ p.T (stripExpr Γ a) := ha_m.mono hMod.const_mono hp_le
            have hdK_A : LE_InterpWith Const ρ dK.T (stripExpr Γ A) := by
              rw [stripExpr_forallE] at hpiK_le; exact (LE_InterpWith.forallE_inv hMod.const_mono hpiK_le).1
            have hfKp_B : LE_InterpWith Const ρ (fK.app p).T (stripExpr Γ (B.inst a)) := by
              rw [stripExpr_inst_cdecl Γ A B a]
              rw [stripExpr_forallE] at hpiK_le
              exact (LE_InterpWith.forallE_inv hMod.const_mono hpiK_le).2 hp_a
            have hm_le_gp : m.T ≤ (gK.app p).T := by
              have h1 : f_m ≤ (WShape.lam gK hnzK).T := by
                rw [hg_eq] at hfg'
                exact TShape.le_trans hfg' (TShape.lift_eqv (x := WShape.lam g_f hnz_g) (Nat.succ_le_succ hngK)).1
              exact TShape.le_trans hle_m (TShape.le_trans (TShape.app_mono h1 (TShape.le_refl a_m))
                (by
                  have hlam : WShape.lam' gK = WShape.lam gK hnzK := by unfold WShape.lam'; simp [hnzK]
                  rwa [hlam] at happ_le))
            -- Helper: given `DefEq (F1 x1) (F2 x2) (B[a]) (gK.app p) (fK.app p)`, restrict to `(m, aB)`!
            have restrict_res : ∀ {σ₀ : Subst} {E1 E2 : Expr},
                GenLR.SubstWF Const quotOn t U Γ₀ σ₀ σ₀ Γ ρ →
                (GenLR t quotOn hMod.closed U Γ₀).DefEq E1 E2 (esubst σ₀ (B.inst a)) (gK.app p) (fK.app p) →
                (GenLR t quotOn hMod.closed U Γ₀).DefEq E1 E2 (esubst σ₀ (B.inst a)) m aB := by
              intro σ₀ E1 E2 W₀ hres
              let M := max n K
              have hnM : n ≤ M := Nat.le_max_left n K
              have hKM : K ≤ M := Nat.le_max_right n K
              have hcT : (fK.app p).T.Compat aB.T := hMod.compat hfKp_B hA
              have hcM : ((fK.app p).lift M hKM).Compat (aB.lift M hnM) := (TShape.Compat.def hKM hnM).1 hcT
              let aJ : WShape M := ((fK.app p).lift M hKM).join (aB.lift M hnM) hcM
              have hj1 : (fK.app p).lift M hKM ≤ aJ := WShape.join_le_l hcM
              have hj2 : aB.lift M hnM ≤ aJ := WShape.join_le_r hcM
              have hgp_ht : (gK.app p).HasType (fK.app p) := WShape.HasTypeLam.app htmK p
              have htaJ : aJ.HasType WShape.type := by
                have h1 : ((fK.app p).lift M hKM).HasType WShape.type := by
                  simpa [WShape.type] using (WShape.HasType.lift_iff hKM).2 hgp_ht.isType
                have h2 : (aB.lift M hnM).HasType WShape.type := by
                  simpa [WShape.type] using (WShape.HasType.lift_iff hnM).2 hmem.isType
                have h := h1.join hcM (WShape.compat_refl _) h2
                rwa [WShape.sort_join_sort] at h
              have hTyJ : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (esubst σ₀ (B.inst a)) (esubst σ₀ (B.inst a)) aJ :=
                (GenLR t quotOn hMod.closed U Γ₀).join_ty hcM
                  (by simpa [WShape.type] using (WShape.HasType.lift_iff hKM).2 hgp_ht.isType)
                  (by simpa [WShape.type] using (WShape.HasType.lift_iff hnM).2 hmem.isType)
                  ((GenLR.TyDefEq.lift hMod.closed hKM hgp_ht.isType).2 (hTyBa hfKp_B hgp_ht.isType W₀))
                  ((GenLR.TyDefEq.lift hMod.closed hnM hmem.isType).2 (hTyBa hA hmem.isType W₀))
              have hml : m.lift M hnM ≤ (gK.app p).lift M hKM := (TShape.LE.def hnM hKM).1 hm_le_gp
              exact (GenLR.DefEq.lift hMod.closed hnM hmem).1 <|
                (GenLR t quotOn hMod.closed U Γ₀).mono_r_2 hj2 ((WShape.HasType.lift_iff hnM).2 hmem) htaJ <|
                (GenLR t quotOn hMod.closed U Γ₀).mono_l hml
                  (WShape.HasType.mono_r hj2 htaJ ((WShape.HasType.lift_iff hnM).2 hmem))
                  (WShape.HasType.mono_r hj1 htaJ ((WShape.HasType.lift_iff hKM).2 hgp_ht)) <|
                (GenLR t quotOn hMod.closed U Γ₀).mono_r_1 hj1 ((WShape.HasType.lift_iff hKM).2 hgp_ht)
                  (WShape.HasType.mono_r hj1 htaJ ((WShape.HasType.lift_iff hKM).2 hgp_ht)) hTyJ <|
                (GenLR.DefEq.lift hMod.closed hKM hgp_ht).2 hres
            have hA_f := ihf.1 hgK_le hpiK_le hgfK_ht
            have hA_a := iha.1 hp_a hdK_A hp_ty
            refine ⟨fun {σ σ'} W => ⟨?_, ?_⟩, fun {σ} W => ?_⟩
            · -- `esubst σ (f a) ≡ esubst σ' (f a)`
              obtain ⟨B₁, F₁, _, _, rA, _, _, _, _, _, hLam⟩ := GenLRS.defEq_lam_forallE_inv (hnz := hnzK) (hA_f.1 W).1
              have hEq1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁ F₁ := QuotWHNF.forallE.whRedS rA
              injection hEq1 with hB1 hF1; subst hB1; subst hF1
              have ha_der : Der t U Γ₀ (esubst σ a) (esubst σ' a) (esubst σ A) := W.toSubstCongr.congr (Der.left ha)
              have ha_lr := (hA_a.1 W).1
              have h1 := (hLam.1 hp_ty ha_der ha_lr).1
              have h2 := hLam.2 hp_ty ha_der.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm ha_lr))
              have h2' : (GenLR t quotOn hMod.closed U Γ₀).DefEq (.app (esubst σ f) (esubst σ' a)) (.app (esubst σ' f) (esubst σ' a))
                  ((esubst σ.lift B).inst (esubst σ a)) (gK.app p) (fK.app p) := by
                have hTy_conv : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq ((esubst σ.lift B).inst (esubst σ' a))
                    ((esubst σ.lift B).inst (esubst σ a)) (fK.app p) := by
                  have hTyPi := ihf.2 hpiK_le hgfK_ht.isType W.left
                  obtain ⟨B₁', F₁', B₂', F₂', _, _, _, _, rA', rB', _, _, _, _, _, _, _, _, _, hPi'⟩ := GenLRS.tyDefEq_forallE_inv hTyPi
                  have e1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁' F₁' := QuotWHNF.forallE.whRedS rA'
                  injection e1 with eb1 ef1; subst eb1; subst ef1
                  exact (GenLR t quotOn hMod.closed U Γ₀).symm_ty (hPi'.1 hp_ty ha_der ha_lr).1
                exact (GenLR t quotOn hMod.closed U Γ₀).conv hTy_conv h2
              exact restrict_res W.left (by rw [esubst, esubst, esubst_inst]; exact (GenLR t quotOn hMod.closed U Γ₀).trans h1 h2')
            · -- `esubst σ (f' a') ≡ esubst σ' (f' a')`
              obtain ⟨B₁, F₁, _, _, rA, _, _, _, _, _, hLam⟩ := GenLRS.defEq_lam_forallE_inv (hnz := hnzK) (hA_f.1 W).2
              have hEq1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁ F₁ := QuotWHNF.forallE.whRedS rA
              injection hEq1 with hB1 hF1; subst hB1; subst hF1
              have ha_der : Der t U Γ₀ (esubst σ a') (esubst σ' a') (esubst σ A) := W.toSubstCongr.congr (Der.right ha)
              have ha_lr := (hA_a.1 W).2
              have h1 := (hLam.1 hp_ty ha_der ha_lr).1
              have h2 := hLam.2 hp_ty ha_der.right ((GenLR t quotOn hMod.closed U Γ₀).left ((GenLR t quotOn hMod.closed U Γ₀).symm ha_lr))
              have hTy_aa' : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq ((esubst σ.lift B).inst (esubst σ a'))
                  ((esubst σ.lift B).inst (esubst σ a)) (fK.app p) := by
                have hTyPi := ihf.2 hpiK_le hgfK_ht.isType W.left
                obtain ⟨B₁', F₁', _, _, _, _, _, _, rA', _, _, _, _, _, _, _, _, _, _, hPi'⟩ := GenLRS.tyDefEq_forallE_inv hTyPi
                have e1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁' F₁' := QuotWHNF.forallE.whRedS rA'
                injection e1 with eb1 ef1; subst eb1; subst ef1
                exact (GenLR t quotOn hMod.closed U Γ₀).symm_ty (hPi'.1 hp_ty (hMod.subst_self ha W.toSubstCongr.left) (hA_a.2 W.left)).1
              have hTy_a'a' : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq ((esubst σ.lift B).inst (esubst σ' a'))
                  ((esubst σ.lift B).inst (esubst σ a')) (fK.app p) := by
                have hTyPi := ihf.2 hpiK_le hgfK_ht.isType W.left
                obtain ⟨B₁', F₁', _, _, _, _, _, _, rA', _, _, _, _, _, _, _, _, _, _, hPi'⟩ := GenLRS.tyDefEq_forallE_inv hTyPi
                have e1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁' F₁' := QuotWHNF.forallE.whRedS rA'
                injection e1 with eb1 ef1; subst eb1; subst ef1
                exact (GenLR t quotOn hMod.closed U Γ₀).symm_ty (hPi'.1 hp_ty ha_der ha_lr).1
              exact restrict_res W.left (by
                rw [esubst, esubst, esubst_inst]
                exact (GenLR t quotOn hMod.closed U Γ₀).conv hTy_aa' ((GenLR t quotOn hMod.closed U Γ₀).trans h1 ((GenLR t quotOn hMod.closed U Γ₀).conv hTy_a'a' h2)))
            · -- `esubst σ (f a) ≡ esubst σ (f' a')`
              obtain ⟨B₁, F₁, _, _, rA, _, _, _, _, _, hLam⟩ := GenLRS.defEq_lam_forallE_inv (hnz := hnzK) (hA_f.2 W)
              have hEq1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁ F₁ := QuotWHNF.forallE.whRedS rA
              injection hEq1 with hB1 hF1; subst hB1; subst hF1
              have ha_der := hMod.subst_self ha W.toSubstCongr.left
              have ha_lr := hA_a.2 W
              have h1 := hLam.2 hp_ty (Der.left ha_der) ((GenLR t quotOn hMod.closed U Γ₀).left ha_lr)
              have h2 := (hLam.1 hp_ty ha_der ha_lr).2
              exact restrict_res W (by rw [esubst, esubst, esubst_inst]; exact (GenLR t quotOn hMod.closed U Γ₀).trans h1 h2)
  | @lamDF Γ A A' u b b' B hA_raw hb_raw ihA ihb =>
    have hA := hA_raw.weakenTheory hgrow
    have hb := hb_raw.weakenTheory hgrow
    have hTyA : GenLR.AdequateTy Const quotOn t U Γ₀ Γ A := GenLR.adequateTy_of_sort hA ihA.1
    have hTyPi : GenLR.AdequateTy Const quotOn t U Γ₀ Γ (.forallE A B) := by
      intro ρ n a ha hta σ σ' W
      obtain ⟨v, hB⟩ := hMod.validity hb (.cdecl W.toSubstCongr.ctx (Der.left hA))
      have hA1 : Der t U Γ₀ (esubst σ A) (esubst σ A) (.sort u) := hMod.subst_self (Der.left hA) W.toSubstCongr.left
      have hA2 : Der t U Γ₀ (esubst σ' A) (esubst σ' A) (.sort u) := hMod.subst_self (Der.left hA) W.toSubstCongr.right
      have hB1 : Der t U (.cdecl (esubst σ A) :: Γ₀) (esubst σ.lift B) (esubst σ.lift B) (.sort v) :=
        hMod.subst_self hB (W.toSubstCongr.left.lift_cdecl hMod.closed)
      have hB2 : Der t U (.cdecl (esubst σ' A) :: Γ₀) (esubst σ'.lift B) (esubst σ'.lift B) (.sort v) :=
        hMod.subst_self hB (W.toSubstCongr.right.lift_cdecl hMod.closed)
      have pAA : Path t U Γ₀ (esubst σ A) (esubst σ' A) := TypePath.one (W.toSubstCongr.congr (Der.left hA))
      have pBB : Path t U (.cdecl (esubst σ A) :: Γ₀) (esubst σ.lift B) (esubst σ'.lift B) :=
        TypePath.one ((W.toSubstCongr.lift_cdecl hMod (Der.left hA)).congr hB)
      rw [stripExpr_forallE] at ha
      refine GenLR.tyDefEq_forallE hA1 hB1 hA2 hB2 pAA pBB ha hta (fun hd htd => hTyA hd htd W) ?_
      intro k d p c x y hd hp hxy hLR hc htc
      have hTyA_d : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (esubst σ A) (esubst σ' A) d := hTyA hd hp.isType W
      have hxy' : Der t U Γ₀ x y (esubst σ' A) := Derives.defeqDF (W.toSubstCongr.congr (Der.left hA)) hxy
      have hLR' : (GenLR t quotOn hMod.closed U Γ₀).DefEq x y (esubst σ' A) p d := (GenLR t quotOn hMod.closed U Γ₀).conv hTyA_d hLR
      have W_l := GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd hxy hLR W.left
      have W_r := GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd hxy' hLR' W.symm.left
      have W_lr := GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd hxy.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR) W
      rw [inst_lift_cons, inst_lift_cons, inst_lift_cons, inst_lift_cons]
      exact ⟨ihb.2 hc htc W_l, ihb.2 hc htc W_r, ihb.2 hc htc W_lr⟩
    refine ⟨fun {ρ n m a} hM hA_s hmem => ?_, hTyPi⟩
    cases n with
    | zero =>
      rw [stripExpr_forallE] at hA_s
      have hbot : a = WShape.bot := LE_InterpWith.forallE_shape_cases0 hA_s
      subst hbot; exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
    | succ k =>
      rw [stripExpr_forallE] at hA_s
      rcases LE_InterpWith.forallE_shape_casesS hA_s hmem.isType with rfl | ⟨d, f, rfl, _⟩
      · exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
      · rcases WShape.HasType.forallE_inv hmem with rfl | ⟨g, hnz, rfl, htm⟩
        · exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
        · have hd_le : LE_InterpWith Const ρ d.T (stripExpr Γ A) := (LE_InterpWith.forallE_inv hMod.const_mono hA_s).1
          have hM' : LE_InterpWith Const ρ (WShape.lam' g).T (.lam (stripExpr Γ A) (stripExpr (.cdecl A :: Γ) b)) := by
            unfold WShape.lam'; simp only [hnz, dite_true]; exact hM
          have beta_lhs : ∀ {σ₀ : Subst} {x : Expr},
              GenLR.SubstWF Const quotOn t U Γ₀ σ₀ σ₀ Γ ρ → Der t U Γ₀ x x (esubst σ₀ A) →
              QuotWHRedS quotOn Γ₀ (.app (esubst σ₀ (.lam A b)) x) (esubst (σ₀.cons x) b) ∧
              Der t U Γ₀ (.app (esubst σ₀ (.lam A b)) x) (esubst (σ₀.cons x) b) ((esubst σ₀.lift B).inst x) := by
            intro σ₀ x W₀ hx
            refine ⟨by rw [esubst, ← inst_lift_cons]; exact QuotWHRedS.single .beta, ?_⟩
            rw [esubst, ← inst_lift_cons]
            exact Derives.beta (hMod.subst_self (Der.left hb) (W₀.toSubstCongr.left.lift_cdecl hMod.closed)) hx
          have beta_rhs : ∀ {σ₀ : Subst} {x : Expr},
              GenLR.SubstWF Const quotOn t U Γ₀ σ₀ σ₀ Γ ρ → Der t U Γ₀ x x (esubst σ₀ A) →
              QuotWHRedS quotOn Γ₀ (.app (esubst σ₀ (.lam A' b')) x) (esubst (σ₀.cons x) b') ∧
              Der t U Γ₀ (.app (esubst σ₀ (.lam A' b')) x) (esubst (σ₀.cons x) b') ((esubst σ₀.lift B).inst x) := by
            intro σ₀ x W₀ hx
            refine ⟨by rw [esubst, ← inst_lift_cons]; exact QuotWHRedS.single .beta, ?_⟩
            have hAA' : Der t U Γ₀ (esubst σ₀ A) (esubst σ₀ A') (.sort u) :=
              hMod.subst_self hA W₀.toSubstCongr.left
            have hb'_c : Der t U (.cdecl (esubst σ₀ A') :: Γ₀) (esubst σ₀.lift b') (esubst σ₀.lift b') (esubst σ₀.lift B) :=
              (TypePath.one hAA').change_cdecl hMod.closed
                (hMod.subst_self (Der.right hb) (W₀.toSubstCongr.left.lift_cdecl hMod.closed))
            rw [esubst, ← inst_lift_cons]
            exact Derives.beta hb'_c (Derives.defeqDF hAA' hx)
          refine ⟨fun {σ σ'} W => ⟨?_, ?_⟩, fun {σ} W => ?_⟩
          · -- `esubst σ (lam A b) ≡ esubst σ' (lam A b)`
            have hTy_l := hTyPi (by rwa [stripExpr_forallE]) hmem.isType W.left
            obtain ⟨B₁, F₁, B₁', F₁', u₁, v₁, _, _, rA, rB, pA, _, _, _, hB₁, hF₁, _, _, hValB₁, hPi₁⟩ := GenLRS.tyDefEq_forallE_inv hTy_l
            have e1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁ F₁ := QuotWHNF.forallE.whRedS rA
            injection e1 with eb1 ef1; subst eb1; subst ef1
            have e1' : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁' F₁' := QuotWHNF.forallE.whRedS rB
            injection e1' with eb1' ef1'; subst eb1'; subst ef1'
            refine GenLRS.defEq_lam_intro ⟨esubst σ A, esubst σ.lift B, u₁, v₁, rA, pA, hB₁, hValB₁, hF₁, hPi₁, ?_, ?_⟩
            · intro x y p hp hxy hLR_xy
              have hg_p := LE_InterpWith.lam_inv' hMod.const_mono hM' p
              have hf_p := (LE_InterpWith.forallE_inv' hMod.const_mono hA_s).2 p
              have hgp_ht := WShape.HasTypeLam.app htm p
              have W_l := GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd_le hxy hLR_xy W.left
              have hxy' : Der t U Γ₀ x y (esubst σ' A) := Derives.defeqDF (W.toSubstCongr.congr (Der.left hA)) hxy
              have hLR_xy' := (GenLR t quotOn hMod.closed U Γ₀).conv (hTyA hd_le hp.isType W) hLR_xy
              have W_r := GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd_le hxy' hLR_xy' W.symm.left
              obtain ⟨rl1, dl1⟩ := beta_lhs W.left hxy.left
              obtain ⟨rl2, dl2⟩ := beta_lhs W.left hxy.right
              have hB_xy : Der t U Γ₀ ((esubst σ.lift B).inst x) ((esubst σ.lift B).inst y) (.sort v₁) :=
                hMod.inst_congr_type hB₁ hxy hF₁
              have h1 := ((GenLR t quotOn hMod.closed U Γ₀).whr rl1 dl1 rl2 (Derives.defeqDF hB_xy.symm dl2)).2
                (by simpa [inst_lift_cons] using ((ihb.1 hg_p hf_p hgp_ht).1 W_l).1)
              obtain ⟨rr1, dr1⟩ := beta_lhs W.symm.left hxy'.left
              obtain ⟨rr2, dr2⟩ := beta_lhs W.symm.left hxy'.right
              have W_lr_x := GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd_le hxy.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_xy) W
              have hTy_σ_σ' : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (esubst (σ'.cons x) B) (esubst (σ.cons x) B) (f.app p) :=
                (GenLR t quotOn hMod.closed U Γ₀).symm_ty (ihb.2 hf_p hgp_ht.isType W_lr_x)
              have hr_inner := ((ihb.1 hg_p hf_p hgp_ht).1 W_r).1
              have hr_inner' : (GenLR t quotOn hMod.closed U Γ₀).DefEq (esubst (σ'.cons x) b) (esubst (σ'.cons y) b)
                  ((esubst σ.lift B).inst x) (g.app p) (f.app p) := by
                rw [inst_lift_cons]; exact (GenLR t quotOn hMod.closed U Γ₀).conv hTy_σ_σ' hr_inner
              obtain ⟨v', hB'⟩ := hMod.validity hb (.cdecl W.toSubstCongr.ctx (Der.left hA))
              have hB_r_xy : Der t U Γ₀ ((esubst σ'.lift B).inst x) ((esubst σ'.lift B).inst y) (.sort v') :=
                hMod.inst_congr_type (hMod.subst_self (Der.left hA) W.toSubstCongr.right) hxy'
                  (hMod.subst_self hB' (W.toSubstCongr.right.lift_cdecl hMod.closed))
              have hB_r_eq : Path t U Γ₀ ((esubst σ'.lift B).inst x) ((esubst σ.lift B).inst x) := by
                rw [inst_lift_cons, inst_lift_cons]
                exact (TypePath.one ((W.toSubstCongr.cons_cdecl hMod (Der.left hA) hxy.left).congr hB')).symm
              have h2 := ((GenLR t quotOn hMod.closed U Γ₀).whr rr1 (hB_r_eq.cast dr1)
                rr2 (hB_r_eq.cast (Derives.defeqDF hB_r_xy.symm dr2))).2 hr_inner'
              exact ⟨h1, h2⟩
            · intro x p hp hx hLR_x
              have hg_p := LE_InterpWith.lam_inv' hMod.const_mono hM' p
              have hf_p := (LE_InterpWith.forallE_inv' hMod.const_mono hA_s).2 p
              have hgp_ht := WShape.HasTypeLam.app htm p
              have W_lr := GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd_le hx hLR_x W
              have hx' : Der t U Γ₀ x x (esubst σ' A) := Derives.defeqDF (W.toSubstCongr.congr (Der.left hA)) hx
              obtain ⟨rl, dl⟩ := beta_lhs W.left hx
              obtain ⟨rr, dr⟩ := beta_lhs W.symm.left hx'
              have hB_r_eq : Path t U Γ₀ ((esubst σ'.lift B).inst x) ((esubst σ.lift B).inst x) := by
                obtain ⟨v', hB'⟩ := hMod.validity hb (.cdecl W.toSubstCongr.ctx (Der.left hA))
                rw [inst_lift_cons, inst_lift_cons]
                exact (TypePath.one ((W.toSubstCongr.cons_cdecl hMod (Der.left hA) hx).congr hB')).symm
              exact ((GenLR t quotOn hMod.closed U Γ₀).whr rl dl rr (hB_r_eq.cast dr)).2
                (by simpa [inst_lift_cons] using ((ihb.1 hg_p hf_p hgp_ht).1 W_lr).1)
          · -- `esubst σ (lam A' b') ≡ esubst σ' (lam A' b')`
            have hTy_l := hTyPi (by rwa [stripExpr_forallE]) hmem.isType W.left
            obtain ⟨B₁, F₁, B₁', F₁', u₁, v₁, _, _, rA, rB, pA, _, _, _, hB₁, hF₁, _, _, hValB₁, hPi₁⟩ := GenLRS.tyDefEq_forallE_inv hTy_l
            have e1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁ F₁ := QuotWHNF.forallE.whRedS rA
            injection e1 with eb1 ef1; subst eb1; subst ef1
            have e1' : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁' F₁' := QuotWHNF.forallE.whRedS rB
            injection e1' with eb1' ef1'; subst eb1'; subst ef1'
            refine GenLRS.defEq_lam_intro ⟨esubst σ A, esubst σ.lift B, u₁, v₁, rA, pA, hB₁, hValB₁, hF₁, hPi₁, ?_, ?_⟩
            · intro x y p hp hxy hLR_xy
              have hg_p := LE_InterpWith.lam_inv' hMod.const_mono hM' p
              have hf_p := (LE_InterpWith.forallE_inv' hMod.const_mono hA_s).2 p
              have hgp_ht := WShape.HasTypeLam.app htm p
              have W_l := GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd_le hxy hLR_xy W.left
              have hxy' : Der t U Γ₀ x y (esubst σ' A) := Derives.defeqDF (W.toSubstCongr.congr (Der.left hA)) hxy
              have hLR_xy' := (GenLR t quotOn hMod.closed U Γ₀).conv (hTyA hd_le hp.isType W) hLR_xy
              have W_r := GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd_le hxy' hLR_xy' W.symm.left
              obtain ⟨rl1, dl1⟩ := beta_rhs W.left hxy.left
              obtain ⟨rl2, dl2⟩ := beta_rhs W.left hxy.right
              have hB_xy : Der t U Γ₀ ((esubst σ.lift B).inst x) ((esubst σ.lift B).inst y) (.sort v₁) :=
                hMod.inst_congr_type hB₁ hxy hF₁
              have h1 := ((GenLR t quotOn hMod.closed U Γ₀).whr rl1 dl1 rl2 (Derives.defeqDF hB_xy.symm dl2)).2
                (by simpa [inst_lift_cons] using ((ihb.1 hg_p hf_p hgp_ht).1 W_l).2)
              obtain ⟨rr1, dr1⟩ := beta_rhs W.symm.left hxy'.left
              obtain ⟨rr2, dr2⟩ := beta_rhs W.symm.left hxy'.right
              have W_lr_x := GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd_le hxy.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_xy) W
              have hTy_σ_σ' : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (esubst (σ'.cons x) B) (esubst (σ.cons x) B) (f.app p) :=
                (GenLR t quotOn hMod.closed U Γ₀).symm_ty (ihb.2 hf_p hgp_ht.isType W_lr_x)
              have hr_inner' : (GenLR t quotOn hMod.closed U Γ₀).DefEq (esubst (σ'.cons x) b') (esubst (σ'.cons y) b')
                  ((esubst σ.lift B).inst x) (g.app p) (f.app p) := by
                rw [inst_lift_cons]; exact (GenLR t quotOn hMod.closed U Γ₀).conv hTy_σ_σ' ((ihb.1 hg_p hf_p hgp_ht).1 W_r).2
              obtain ⟨v', hB'⟩ := hMod.validity hb (.cdecl W.toSubstCongr.ctx (Der.left hA))
              have hB_r_xy : Der t U Γ₀ ((esubst σ'.lift B).inst x) ((esubst σ'.lift B).inst y) (.sort v') :=
                hMod.inst_congr_type (hMod.subst_self (Der.left hA) W.toSubstCongr.right) hxy'
                  (hMod.subst_self hB' (W.toSubstCongr.right.lift_cdecl hMod.closed))
              have hB_r_eq : Path t U Γ₀ ((esubst σ'.lift B).inst x) ((esubst σ.lift B).inst x) := by
                rw [inst_lift_cons, inst_lift_cons]
                exact (TypePath.one ((W.toSubstCongr.cons_cdecl hMod (Der.left hA) hxy.left).congr hB')).symm
              have h2 := ((GenLR t quotOn hMod.closed U Γ₀).whr rr1 (hB_r_eq.cast dr1)
                rr2 (hB_r_eq.cast (Derives.defeqDF hB_r_xy.symm dr2))).2 hr_inner'
              exact ⟨h1, h2⟩
            · intro x p hp hx hLR_x
              have hg_p := LE_InterpWith.lam_inv' hMod.const_mono hM' p
              have hf_p := (LE_InterpWith.forallE_inv' hMod.const_mono hA_s).2 p
              have hgp_ht := WShape.HasTypeLam.app htm p
              have W_lr := GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd_le hx hLR_x W
              have hx' : Der t U Γ₀ x x (esubst σ' A) := Derives.defeqDF (W.toSubstCongr.congr (Der.left hA)) hx
              obtain ⟨rl, dl⟩ := beta_rhs W.left hx
              obtain ⟨rr, dr⟩ := beta_rhs W.symm.left hx'
              have hB_r_eq : Path t U Γ₀ ((esubst σ'.lift B).inst x) ((esubst σ.lift B).inst x) := by
                obtain ⟨v', hB'⟩ := hMod.validity hb (.cdecl W.toSubstCongr.ctx (Der.left hA))
                rw [inst_lift_cons, inst_lift_cons]
                exact (TypePath.one ((W.toSubstCongr.cons_cdecl hMod (Der.left hA) hx).congr hB')).symm
              exact ((GenLR t quotOn hMod.closed U Γ₀).whr rl dl rr (hB_r_eq.cast dr)).2
                (by simpa [inst_lift_cons] using ((ihb.1 hg_p hf_p hgp_ht).1 W_lr).2)
          · -- `esubst σ (lam A b) ≡ esubst σ (lam A' b')`
            have hTy_l := hTyPi (by rwa [stripExpr_forallE]) hmem.isType W
            obtain ⟨B₁, F₁, B₁', F₁', u₁, v₁, _, _, rA, rB, pA, _, _, _, hB₁, hF₁, _, _, hValB₁, hPi₁⟩ := GenLRS.tyDefEq_forallE_inv hTy_l
            have e1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁ F₁ := QuotWHNF.forallE.whRedS rA
            injection e1 with eb1 ef1; subst eb1; subst ef1
            have e1' : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁' F₁' := QuotWHNF.forallE.whRedS rB
            injection e1' with eb1' ef1'; subst eb1'; subst ef1'
            refine GenLRS.defEq_lam_intro ⟨esubst σ A, esubst σ.lift B, u₁, v₁, rA, pA, hB₁, hValB₁, hF₁, hPi₁, ?_, ?_⟩
            · intro x y p hp hxy hLR_xy
              have hg_p := LE_InterpWith.lam_inv' hMod.const_mono hM' p
              have hf_p := (LE_InterpWith.forallE_inv' hMod.const_mono hA_s).2 p
              have hgp_ht := WShape.HasTypeLam.app htm p
              have W_xy := GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd_le hxy hLR_xy W
              have hB_xy : Der t U Γ₀ ((esubst σ.lift B).inst x) ((esubst σ.lift B).inst y) (.sort v₁) :=
                hMod.inst_congr_type hB₁ hxy hF₁
              obtain ⟨rl1, dl1⟩ := beta_lhs W hxy.left
              obtain ⟨rl2, dl2⟩ := beta_lhs W hxy.right
              obtain ⟨rr1, dr1⟩ := beta_rhs W hxy.left
              obtain ⟨rr2, dr2⟩ := beta_rhs W hxy.right
              exact ⟨((GenLR t quotOn hMod.closed U Γ₀).whr rl1 dl1 rl2 (Derives.defeqDF hB_xy.symm dl2)).2
                       (by simpa [inst_lift_cons] using ((ihb.1 hg_p hf_p hgp_ht).1 W_xy).1),
                     ((GenLR t quotOn hMod.closed U Γ₀).whr rr1 dr1 rr2 (Derives.defeqDF hB_xy.symm dr2)).2
                       (by simpa [inst_lift_cons] using ((ihb.1 hg_p hf_p hgp_ht).1 W_xy).2)⟩
            · intro x p hp hx hLR_x
              have hg_p := LE_InterpWith.lam_inv' hMod.const_mono hM' p
              have hf_p := (LE_InterpWith.forallE_inv' hMod.const_mono hA_s).2 p
              have hgp_ht := WShape.HasTypeLam.app htm p
              have W_x := GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd_le hx hLR_x W
              obtain ⟨rl, dl⟩ := beta_lhs W hx
              obtain ⟨rr, dr⟩ := beta_rhs W hx
              exact ((GenLR t quotOn hMod.closed U Γ₀).whr rl dl rr dr).2
                (by simpa [inst_lift_cons] using (ihb.1 hg_p hf_p hgp_ht).2 W_x)
  | @forallEDF Γ A A' u B B' v hA_raw hB_raw ihA ihB =>
    have hA := hA_raw.weakenTheory hgrow
    have hB := hB_raw.weakenTheory hgrow
    have hTyA : GenLR.AdequateTy Const quotOn t U Γ₀ Γ A := GenLR.adequateTy_of_sort hA ihA.1
    have hTyA' : GenLR.AdequateTy Const quotOn t U Γ₀ Γ A' := GenLR.adequateTy_of_sort_r hA ihA.1
    have hTyB : GenLR.AdequateTy Const quotOn t U Γ₀ (.cdecl A :: Γ) B := GenLR.adequateTy_of_sort hB ihB.1
    have hTyB' : GenLR.AdequateTy Const quotOn t U Γ₀ (.cdecl A :: Γ) B' := GenLR.adequateTy_of_sort_r hB ihB.1
    refine ⟨fun {ρ n m a} hM hA_s hmem => GenLR.Adequate.fits_ctx fun hfits hctx => ?_,
            by intro _ _ _ hA_s hta _ _ _; exact GenLR.tyDefEq_sort rfl hA_s hta⟩
    rw [stripExpr_sort] at hA_s
    have ha_w : a ≤ WShape.sort (vlevelNonZero (u.imax v)) := by
      have h := (TShape.LE.def (Nat.le_refl n) (Nat.zero_le n)).1 (LE_InterpWith.sort_le hA_s)
      dsimp only [WShape.T, TShape.sort] at h; rwa [WShape.lift_self, WShape.lift_sort] at h
    have hm_ty : m.HasType WShape.type := by
      have h1 : m.HasType (WShape.sort (vlevelNonZero (u.imax v))) :=
        WShape.HasType.mono_r ha_w WShape.HasType.sort_type hmem
      cases hr : vlevelNonZero (u.imax v)
      · rw [hr] at h1; exact WShape.HasType.toType h1
      · rw [hr] at h1; exact h1
    rw [stripExpr_forallE] at hM
    refine ⟨fun {σ σ'} W => ⟨?_, ?_⟩, fun {σ} W => ?_⟩
    · -- `∀ (σ A), σ B ≡ ∀ (σ' A), σ' B`
      have hA1 := hMod.subst_self (Der.left hA) W.toSubstCongr.left
      have hA2 := hMod.subst_self (Der.left hA) W.toSubstCongr.right
      have hB1 := hMod.subst_self (Der.left hB) (W.toSubstCongr.left.lift_cdecl hMod.closed)
      have hB2 := hMod.subst_self (Der.left hB) (W.toSubstCongr.right.lift_cdecl hMod.closed)
      have pAA := TypePath.one (W.toSubstCongr.congr (Der.left hA))
      have pBB := TypePath.one ((W.toSubstCongr.lift_cdecl hMod (Der.left hA)).congr (Der.left hB))
      refine GenLR.defEq_of_sort_le ⟨u.imax v, .same⟩ hA_s
        (GenLR.tyDefEq_forallE hA1 hB1 hA2 hB2 pAA pBB hM hm_ty (fun hd htd => hTyA hd htd W) ?_)
      intro k d p c x y hd hp hxy hLR hc htc
      have hxy' := Derives.defeqDF (W.toSubstCongr.congr (Der.left hA)) hxy
      have hLR' := (GenLR t quotOn hMod.closed U Γ₀).conv (hTyA hd hp.isType W) hLR
      rw [inst_lift_cons, inst_lift_cons, inst_lift_cons, inst_lift_cons]
      exact ⟨hTyB hc htc (GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd hxy hLR W.left),
             hTyB hc htc (GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd hxy' hLR' W.symm.left),
             hTyB hc htc (GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd hxy.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR) W)⟩
    · -- `∀ (σ A'), σ B' ≡ ∀ (σ' A'), σ' B'`
      have hA1 := hMod.subst_self (Der.right hA) W.toSubstCongr.left
      have hA2 := hMod.subst_self (Der.right hA) W.toSubstCongr.right
      have hB1 := (TypePath.one (hMod.subst_self hA W.toSubstCongr.left)).change_cdecl hMod.closed
        (hMod.subst_self (Der.right hB) (W.toSubstCongr.left.lift_cdecl hMod.closed))
      have hB2 := (TypePath.one (hMod.subst_self hA W.toSubstCongr.right)).change_cdecl hMod.closed
        (hMod.subst_self (Der.right hB) (W.toSubstCongr.right.lift_cdecl hMod.closed))
      have pAA := TypePath.one (W.toSubstCongr.congr (Der.right hA))
      have pBB := TypePath.one ((TypePath.one (hMod.subst_self hA W.toSubstCongr.left)).change_cdecl
        hMod.closed ((W.toSubstCongr.lift_cdecl hMod (Der.left hA)).congr (Der.right hB)))
      refine GenLR.defEq_of_sort_le ⟨u.imax v, .same⟩ hA_s
        (GenLR.tyDefEq_forallE hA1 hB1 hA2 hB2 pAA pBB hM hm_ty
          (fun hd htd => hTyA' ((hMod.le_sound hA hctx hfits).1.1 hd) htd W) ?_)
      intro k d p c x y hd hp hxy hLR hc htc
      have hAA_l := hMod.subst_self hA W.toSubstCongr.left
      have hTy_AA'_l := GenLR.tyDefEq_of_sort_lr hA ihA.1 hd hp.isType W.left
      have hxy_A : Der t U Γ₀ x y (esubst σ A) := Derives.defeqDF hAA_l.symm hxy
      have hLR_A := (GenLR t quotOn hMod.closed U Γ₀).conv ((GenLR t quotOn hMod.closed U Γ₀).symm_ty hTy_AA'_l) hLR
      have hxy'_A : Der t U Γ₀ x y (esubst σ' A) := Derives.defeqDF (W.toSubstCongr.congr (Der.left hA)) hxy_A
      have hLR'_A := (GenLR t quotOn hMod.closed U Γ₀).conv (hTyA hd hp.isType W) hLR_A
      have hc' : LE_InterpWith Const (ρ.push p.T) c.T (stripExpr (.cdecl A :: Γ) B') :=
        (hMod.le_sound hB (SafeCtx.cdecl hctx (Der.left hA)) (W.fits.cdecl hd (TShape.HasType.T_iff.2 hp))).1.1 hc
      rw [inst_lift_cons, inst_lift_cons, inst_lift_cons, inst_lift_cons]
      exact ⟨hTyB' hc' htc (GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd hxy_A hLR_A W.left),
             hTyB' hc' htc (GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd hxy'_A hLR'_A W.symm.left),
             hTyB' hc' htc (GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd hxy_A.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR_A) W)⟩
    · -- `∀ (σ A), σ B ≡ ∀ (σ A'), σ B'`
      have hA1 := hMod.subst_self (Der.left hA) W.toSubstCongr.left
      have hA2 := hMod.subst_self (Der.right hA) W.toSubstCongr.left
      have hB1 := hMod.subst_self (Der.left hB) (W.toSubstCongr.left.lift_cdecl hMod.closed)
      have hB2 := (TypePath.one (hMod.subst_self hA W.toSubstCongr.left)).change_cdecl hMod.closed
        (hMod.subst_self (Der.right hB) (W.toSubstCongr.left.lift_cdecl hMod.closed))
      have pAA := TypePath.one (hMod.subst_self hA W.toSubstCongr.left)
      have pBB := TypePath.one (hMod.subst_self hB (W.toSubstCongr.left.lift_cdecl hMod.closed))
      refine GenLR.defEq_of_sort_le ⟨u.imax v, .same⟩ hA_s
        (GenLR.tyDefEq_forallE hA1 hB1 hA2 hB2 pAA pBB hM hm_ty
          (fun hd htd => GenLR.tyDefEq_of_sort_lr hA ihA.1 hd htd W) ?_)
      intro k d p c x y hd hp hxy hLR hc htc
      have W_xy := GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd hxy hLR W
      have W_x := GenLR.Adequate.cons_cdecl hTyA (Der.left hA) hp hd hxy.left ((GenLR t quotOn hMod.closed U Γ₀).left hLR) W
      have hc' : LE_InterpWith Const (ρ.push p.T) c.T (stripExpr (.cdecl A :: Γ) B') :=
        (hMod.le_sound hB (SafeCtx.cdecl hctx (Der.left hA)) (W.fits.cdecl hd (TShape.HasType.T_iff.2 hp))).1.1 hc
      rw [inst_lift_cons, inst_lift_cons, inst_lift_cons, inst_lift_cons]
      exact ⟨hTyB hc htc W_xy, hTyB' hc' htc W_xy, GenLR.tyDefEq_of_sort_lr hB ihB.1 hc htc W_x⟩
  | @defeqDF Γ A B u x y hAB_raw hm ihAB ihm =>
    have hAB := hAB_raw.weakenTheory hgrow
    refine ⟨fun hM hB hmem => GenLR.Adequate.fits_ctx fun hfits hctx => ?_, GenLR.adequateTy_of_sort_r hAB ihAB.1⟩
    have hA : LE_InterpWith Const _ _ (stripExpr Γ A) := (hMod.le_sound hAB hctx hfits).1.2 hB
    have hsub := ihm.1 hM hA hmem
    refine ⟨fun W => ?_, fun W => ?_⟩
    · have hTyAB := GenLR.tyDefEq_of_sort_lr hAB ihAB.1 hA hmem.isType W.left
      exact ⟨(GenLR t quotOn hMod.closed U Γ₀).conv hTyAB (hsub.1 W).1, (GenLR t quotOn hMod.closed U Γ₀).conv hTyAB (hsub.1 W).2⟩
    · have hTyAB := GenLR.tyDefEq_of_sort_lr hAB ihAB.1 hA hmem.isType W
      exact (GenLR t quotOn hMod.closed U Γ₀).conv hTyAB (hsub.2 W)
  | @beta Γ A b a B hb_raw ha_raw ihb iha =>
    have hb := hb_raw.weakenTheory hgrow
    have ha := ha_raw.weakenTheory hgrow
    have hTyBa : GenLR.AdequateTy Const quotOn t U Γ₀ Γ (B.inst a) := by
      intro ρ n aB haB htaB σ σ' W
      rw [stripExpr_inst_cdecl Γ A B a] at haB
      obtain ⟨x, hB, hx⟩ := (LE_InterpWith.inst_iff hMod.const_mono hMod.const_join).1 haB
      obtain ⟨x', dA, hxx', hx', hdA, htx'⟩ := (hMod.le_sound ha W.toSubstCongr.ctx W.fits).2 hx
      let K := max x'.1 dA.1
      have hxK : x'.1 ≤ K := Nat.le_max_left _ _
      have hdK : dA.1 ≤ K := Nat.le_max_right _ _
      let xK : WShape K := x'.2.lift K hxK
      let dK : WShape K := dA.2.lift K hdK
      have htxK : xK.HasType dK := (TShape.HasType.def hxK hdK).1 htx'
      have hxK_le : LE_InterpWith Const ρ xK.T (stripExpr Γ a) := hx'.mono hMod.const_mono (TShape.lift_eqv hxK).2
      have hdK_le : LE_InterpWith Const ρ dK.T (stripExpr Γ A) := hdA.mono hMod.const_mono (TShape.lift_eqv hdK).2
      obtain ⟨u, hA⟩ := hMod.validity ha W.toSubstCongr.ctx
      have W' := GenLR.Adequate.cons_cdecl iha.2 hA htxK hdK_le (W.toSubstCongr.congr ha)
        ((iha.1 hxK_le hdK_le htxK).1 W).1 W
      have hB' : LE_InterpWith Const (ρ.push xK.T) aB.T (stripExpr (.cdecl A :: Γ) B) :=
        hB.mono_l ((Valuation.LE.refl ρ).push (TShape.le_trans hxx' (TShape.lift_eqv hxK).1))
      rw [esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons]
      exact ihb.2 hB' htaB W'
    refine ⟨fun {ρ n m aB} hM hA_s hmem => GenLR.Adequate.fits_ctx fun hfits hctx => ?_, hTyBa⟩
    have hM_inst : LE_InterpWith Const ρ m.T (stripExpr Γ (b.inst a)) :=
      (hMod.le_sound (Derives.beta hb ha) hctx hfits).1.1 hM
    rw [stripExpr_inst_cdecl Γ A b a] at hM_inst
    rw [stripExpr_inst_cdecl Γ A B a] at hA_s
    obtain ⟨x1, hb1, hx1⟩ := (LE_InterpWith.inst_iff hMod.const_mono hMod.const_join).1 hM_inst
    obtain ⟨x2, hB2, hx2⟩ := (LE_InterpWith.inst_iff hMod.const_mono hMod.const_join).1 hA_s
    have hc12 := hMod.compat hx1 hx2
    have hxJ : LE_InterpWith Const ρ (TShape.join x1 x2 hc12) (stripExpr Γ a) := hMod.join hx1 hx2
    obtain ⟨x', dA, hxJx', hx', hdA, htx'⟩ := (hMod.le_sound ha hctx hfits).2 hxJ
    let K := max x'.1 dA.1
    have hxK : x'.1 ≤ K := Nat.le_max_left _ _
    have hdK : dA.1 ≤ K := Nat.le_max_right _ _
    let xK : WShape K := x'.2.lift K hxK
    let dK : WShape K := dA.2.lift K hdK
    have htxK : xK.HasType dK := (TShape.HasType.def hxK hdK).1 htx'
    have hxK_le : LE_InterpWith Const ρ xK.T (stripExpr Γ a) := hx'.mono hMod.const_mono (TShape.lift_eqv hxK).2
    have hdK_le : LE_InterpWith Const ρ dK.T (stripExpr Γ A) := hdA.mono hMod.const_mono (TShape.lift_eqv hdK).2
    have hb_K : LE_InterpWith Const (ρ.push xK.T) m.T (stripExpr (.cdecl A :: Γ) b) :=
      hb1.mono_l ((Valuation.LE.refl ρ).push
        (TShape.le_trans (TShape.join_le_l hc12) (TShape.le_trans hxJx' (TShape.lift_eqv hxK).1)))
    have hB_K : LE_InterpWith Const (ρ.push xK.T) aB.T (stripExpr (.cdecl A :: Γ) B) :=
      hB2.mono_l ((Valuation.LE.refl ρ).push
        (TShape.le_trans (TShape.join_le_r hc12) (TShape.le_trans hxJx' (TShape.lift_eqv hxK).1)))
    have h_beta_red : ∀ {σ₀ : Subst}, GenLR.SubstWF Const quotOn t U Γ₀ σ₀ σ₀ Γ ρ →
        QuotWHRedS quotOn Γ₀ (esubst σ₀ (.app (.lam A b) a)) (esubst σ₀ (b.inst a)) ∧
        Der t U Γ₀ (esubst σ₀ (.app (.lam A b) a)) (esubst σ₀ (b.inst a)) (esubst σ₀ (B.inst a)) := by
      intro σ₀ W₀
      refine ⟨by rw [esubst, esubst, esubst_inst]; exact QuotWHRedS.single .beta, ?_⟩
      simpa [esubst, esubst_inst] using hMod.subst_self (Derives.beta hb ha) W₀.toSubstCongr.left
    refine ⟨fun {σ σ'} W => ⟨?_, ?_⟩, fun {σ} W => ?_⟩
    · obtain ⟨u, hA_ty⟩ := hMod.validity ha W.toSubstCongr.ctx
      have W' := GenLR.Adequate.cons_cdecl iha.2 hA_ty htxK hdK_le (W.toSubstCongr.congr ha)
        ((iha.1 hxK_le hdK_le htxK).1 W).1 W
      have hinner : (GenLR t quotOn hMod.closed U Γ₀).DefEq (esubst σ (b.inst a)) (esubst σ' (b.inst a)) (esubst σ (B.inst a)) m aB := by
        rw [esubst_inst, esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons, inst_lift_cons]
        exact ((ihb.1 hb_K hB_K hmem).1 W').1
      obtain ⟨rl, dl⟩ := h_beta_red W.left
      obtain ⟨rr, dr⟩ := h_beta_red W.symm.left
      have hB_eq : Path t U Γ₀ (esubst σ' (B.inst a)) (esubst σ (B.inst a)) := by
        obtain ⟨v, hB_ty⟩ := hMod.validity (Derives.beta hb ha) W.toSubstCongr.ctx
        exact (TypePath.one (W.toSubstCongr.congr hB_ty)).symm
      exact ((GenLR t quotOn hMod.closed U Γ₀).whr rl dl rr (hB_eq.cast dr)).2 hinner
    · obtain ⟨u, hA_ty⟩ := hMod.validity ha W.toSubstCongr.ctx
      have W' := GenLR.Adequate.cons_cdecl iha.2 hA_ty htxK hdK_le (W.toSubstCongr.congr ha)
        ((iha.1 hxK_le hdK_le htxK).1 W).1 W
      rw [esubst_inst, esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons, inst_lift_cons]
      exact ((ihb.1 hb_K hB_K hmem).1 W').1
    · obtain ⟨u, hA_ty⟩ := hMod.validity ha W.toSubstCongr.ctx
      have W' := GenLR.Adequate.cons_cdecl iha.2 hA_ty htxK hdK_le (W.toSubstCongr.congr ha)
        ((iha.1 hxK_le hdK_le htxK).1 W).1 W
      have hinner : (GenLR t quotOn hMod.closed U Γ₀).DefEq (esubst σ (b.inst a)) (esubst σ (b.inst a)) (esubst σ (B.inst a)) m aB := by
        rw [esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons]
        exact ((ihb.1 hb_K hB_K hmem).1 W').1
      obtain ⟨rl, dl⟩ := h_beta_red W
      exact ((GenLR t quotOn hMod.closed U Γ₀).whr rl dl .rfl (Der.right dl)).2 hinner
  | @eta Γ A B f hf_raw ihf =>
    have hf := hf_raw.weakenTheory hgrow
    refine ⟨fun {ρ n m a} hM hA_s hmem => GenLR.Adequate.fits_ctx fun hfits hctx => ?_, ihf.2⟩
    have hMf : LE_InterpWith Const ρ m.T (stripExpr Γ f) := (hMod.le_sound (Derives.eta hf) hctx hfits).1.1 hM
    cases n with
    | zero =>
      rw [stripExpr_forallE] at hA_s
      have hbot : a = WShape.bot := LE_InterpWith.forallE_shape_cases0 hA_s
      subst hbot; exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
    | succ k =>
      rw [stripExpr_forallE] at hA_s
      rcases LE_InterpWith.forallE_shape_casesS hA_s hmem.isType with rfl | ⟨d, f_s, rfl, _⟩
      · exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
      · rcases WShape.HasType.forallE_inv hmem with rfl | ⟨g, hnz, rfl, htm⟩
        · exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
        · have eta_red : ∀ {σ₀ : Subst} {x : Expr},
              GenLR.SubstWF Const quotOn t U Γ₀ σ₀ σ₀ Γ ρ → Der t U Γ₀ x x (esubst σ₀ A) →
              QuotWHRedS quotOn Γ₀ (.app (esubst σ₀ (.lam A (.app f.lift (.bvar 0)))) x) (.app (esubst σ₀ f) x) ∧
              Der t U Γ₀ (.app (esubst σ₀ (.lam A (.app f.lift (.bvar 0)))) x) (.app (esubst σ₀ f) x)
                ((esubst σ₀.lift B).inst x) := by
            intro σ₀ x W₀ hx
            have hinst : (esubst σ₀.lift (.app f.lift (.bvar 0))).inst x = .app (esubst σ₀ f) x := by
              rw [esubst, lift_esubst, Expr.inst, Expr.inst_lift_self]
              simp [esubst, Subst.lift, Expr.inst, Expr.instVar, Expr.liftN_zero]
            refine ⟨by rw [esubst, ← hinst]; exact QuotWHRedS.single .beta, ?_⟩
            have hbody : Der t U (.cdecl (esubst σ₀ A) :: Γ₀)
                (.app (esubst σ₀ f).lift (.bvar 0)) (.app (esubst σ₀ f).lift (.bvar 0)) (esubst σ₀.lift B) := by
              have hf0 := hMod.subst_self hf W₀.toSubstCongr.left
              have hfw : Der t U (.cdecl (esubst σ₀ A) :: Γ₀) (esubst σ₀ f).lift (esubst σ₀ f).lift
                  (.forallE (esubst σ₀ A).lift ((esubst σ₀.lift B).liftN 1 1)) := by
                simpa [esubst, Expr.lift, Expr.liftN] using hf0.weak hMod.closed (.cdecl (esubst σ₀ A))
              have h0 : Der t U (.cdecl (esubst σ₀ A) :: Γ₀) (.bvar 0) (.bvar 0) (esubst σ₀ A).lift := .bvar .zeroC
              simpa [Expr.inst, inst_liftN1_bvar0_local] using Derives.appDF hfw h0
            have hbody' : Der t U (.cdecl (esubst σ₀ A) :: Γ₀)
                (esubst σ₀.lift (.app f.lift (.bvar 0))) (esubst σ₀.lift (.app f.lift (.bvar 0)))
                (esubst σ₀.lift B) := by
              simpa [esubst, Subst.lift, lift_esubst] using hbody
            rw [esubst, ← hinst]
            exact Derives.beta hbody' hx
          have hA_f := ihf.1 hMf (by rwa [stripExpr_forallE]) hmem
          refine ⟨fun {σ σ'} W => ⟨?_, (hA_f.1 W).1⟩, fun {σ} W => ?_⟩
          · -- `esubst σ (lam A (f.lift 0)) ≡ esubst σ' (lam A (f.lift 0))`
            obtain ⟨B₁, F₁, u₁, v₁, rA, pA, hB₁, hValB₁, hF₁, hPi₁, hLam⟩ := GenLRS.defEq_lam_forallE_inv (hnz := hnz) (hA_f.1 W).1
            have e1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁ F₁ := QuotWHNF.forallE.whRedS rA
            injection e1 with eb1 ef1; subst eb1; subst ef1
            refine GenLRS.defEq_lam_intro ⟨esubst σ A, esubst σ.lift B, u₁, v₁, rA, pA, hB₁, hValB₁, hF₁, hPi₁, ?_, ?_⟩
            · intro x y p hp hxy hLR_xy
              obtain ⟨h1, h2⟩ := hLam.1 hp hxy hLR_xy
              have hB_xy : Der t U Γ₀ ((esubst σ.lift B).inst x) ((esubst σ.lift B).inst y) (.sort v₁) :=
                hMod.inst_congr_type hB₁ hxy hF₁
              obtain ⟨rl1, dl1⟩ := eta_red W.left hxy.left
              obtain ⟨rl2, dl2⟩ := eta_red W.left hxy.right
              have hxy' : Der t U Γ₀ x y (esubst σ' A) := by
                obtain ⟨u, hAB_ty⟩ := hMod.validity hf W.toSubstCongr.ctx
                have hA_eq : Path t U Γ₀ (esubst σ A) (esubst σ' A) := by
                  have hTyPi := ihf.2 (by rwa [stripExpr_forallE]) hmem.isType W
                  obtain ⟨B₁', _, B₂', _, _, _, _, _, rA', rB', _, _, pB', _, _, _, _, _, _, _⟩ := GenLRS.tyDefEq_forallE_inv hTyPi
                  have ea1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁' _ := QuotWHNF.forallE.whRedS rA'
                  have ea2 : Expr.forallE (esubst σ' A) (esubst σ'.lift B) = Expr.forallE B₂' _ := QuotWHNF.forallE.whRedS rB'
                  injection ea1 with h1' _; injection ea2 with h2' _; subst h1'; subst h2'; exact pB'
                exact hA_eq.cast hxy
              obtain ⟨rr1, dr1⟩ := eta_red W.symm.left hxy'.left
              obtain ⟨rr2, dr2⟩ := eta_red W.symm.left hxy'.right
              have hB_eq : Path t U (.cdecl (esubst σ A) :: Γ₀) (esubst σ.lift B) (esubst σ'.lift B) := by
                have hTyPi := ihf.2 (by rwa [stripExpr_forallE]) hmem.isType W
                obtain ⟨B₁', F₁', B₂', F₂', _, _, _, _, rA', rB', _, _, _, pF', _, _, _, _, _, _⟩ := GenLRS.tyDefEq_forallE_inv hTyPi
                have ea1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁' F₁' := QuotWHNF.forallE.whRedS rA'
                have ea2 : Expr.forallE (esubst σ' A) (esubst σ'.lift B) = Expr.forallE B₂' F₂' := QuotWHNF.forallE.whRedS rB'
                injection ea1 with h1' h1f; injection ea2 with h2' h2f; subst h1'; subst h1f; subst h2'; subst h2f; exact pF'
              have hB_x : Path t U Γ₀ ((esubst σ'.lift B).inst x) ((esubst σ.lift B).inst x) :=
                (Path.supply_cdecl hMod.closed hB_eq hxy.left).symm
              have hB_y : Path t U Γ₀ ((esubst σ'.lift B).inst y) ((esubst σ.lift B).inst y) :=
                (Path.supply_cdecl hMod.closed hB_eq hxy.right).symm
              exact ⟨((GenLR t quotOn hMod.closed U Γ₀).whr rl1 dl1 rl2 (Derives.defeqDF hB_xy.symm dl2)).2 h1,
                     ((GenLR t quotOn hMod.closed U Γ₀).whr rr1 (hB_x.cast dr1) rr2 (Derives.defeqDF hB_xy.symm (hB_y.cast dr2))).2 h2⟩
            · intro x p hp hx hLR_x
              have h1 := hLam.2 hp hx hLR_x
              have hx' : Der t U Γ₀ x x (esubst σ' A) := by
                have hTyPi := ihf.2 (by rwa [stripExpr_forallE]) hmem.isType W
                obtain ⟨B₁', _, B₂', _, _, _, _, _, rA', rB', _, _, pB', _, _, _, _, _, _, _⟩ := GenLRS.tyDefEq_forallE_inv hTyPi
                have ea1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁' _ := QuotWHNF.forallE.whRedS rA'
                have ea2 : Expr.forallE (esubst σ' A) (esubst σ'.lift B) = Expr.forallE B₂' _ := QuotWHNF.forallE.whRedS rB'
                injection ea1 with h1' _; injection ea2 with h2' _; subst h1'; subst h2'; exact pB'.cast hx
              obtain ⟨rl, dl⟩ := eta_red W.left hx
              obtain ⟨rr, dr⟩ := eta_red W.symm.left hx'
              have hB_eq : Path t U (.cdecl (esubst σ A) :: Γ₀) (esubst σ.lift B) (esubst σ'.lift B) := by
                have hTyPi := ihf.2 (by rwa [stripExpr_forallE]) hmem.isType W
                obtain ⟨B₁', F₁', B₂', F₂', _, _, _, _, rA', rB', _, _, _, pF', _, _, _, _, _, _⟩ := GenLRS.tyDefEq_forallE_inv hTyPi
                have ea1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁' F₁' := QuotWHNF.forallE.whRedS rA'
                have ea2 : Expr.forallE (esubst σ' A) (esubst σ'.lift B) = Expr.forallE B₂' F₂' := QuotWHNF.forallE.whRedS rB'
                injection ea1 with h1' h1f; injection ea2 with h2' h2f; subst h1'; subst h1f; subst h2'; subst h2f; exact pF'
              have hB_x : Path t U Γ₀ ((esubst σ'.lift B).inst x) ((esubst σ.lift B).inst x) :=
                (Path.supply_cdecl hMod.closed hB_eq hx).symm
              exact ((GenLR t quotOn hMod.closed U Γ₀).whr rl dl rr (hB_x.cast dr)).2 h1
          · -- `esubst σ (lam A (f.lift 0)) ≡ esubst σ f`
            obtain ⟨B₁, F₁, u₁, v₁, rA, pA, hB₁, hValB₁, hF₁, hPi₁, hLam⟩ := GenLRS.defEq_lam_forallE_inv (hnz := hnz) (hA_f.2 W)
            have e1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁ F₁ := QuotWHNF.forallE.whRedS rA
            injection e1 with eb1 ef1; subst eb1; subst ef1
            refine GenLRS.defEq_lam_intro ⟨esubst σ A, esubst σ.lift B, u₁, v₁, rA, pA, hB₁, hValB₁, hF₁, hPi₁, ?_, ?_⟩
            · intro x y p hp hxy hLR_xy
              obtain ⟨h1, h2⟩ := hLam.1 hp hxy hLR_xy
              have hB_xy : Der t U Γ₀ ((esubst σ.lift B).inst x) ((esubst σ.lift B).inst y) (.sort v₁) :=
                hMod.inst_congr_type hB₁ hxy hF₁
              obtain ⟨rl1, dl1⟩ := eta_red W hxy.left
              obtain ⟨rl2, dl2⟩ := eta_red W hxy.right
              exact ⟨((GenLR t quotOn hMod.closed U Γ₀).whr rl1 dl1 rl2 (Derives.defeqDF hB_xy.symm dl2)).2 h1, h2⟩
            · intro x p hp hx hLR_x
              obtain ⟨rl, dl⟩ := eta_red W hx
              exact ((GenLR t quotOn hMod.closed U Γ₀).whr rl dl .rfl (Der.right dl)).2 (hLam.2 hp hx hLR_x)
  | @proofIrrel Γ P p q hP_raw hp_raw hq ihP ihp _ =>
    have hP := hP_raw.weakenTheory hgrow
    have hp := hp_raw.weakenTheory hgrow
    refine ⟨fun {ρ n m a} hM hA hmem => GenLR.Adequate.fits_ctx fun hfits hctx => ?_, ihp.2⟩
    obtain ⟨m', a', hmm', _, haP, htm'⟩ := (hMod.le_sound hp hctx hfits).2 hM
    obtain ⟨a'', s, haa'', _, hs0, hta''⟩ := (hMod.le_sound hP hctx hfits).2 haP
    rw [stripExpr_sort] at hs0
    have ha''_prop : a''.HasType (TShape.sort false) := by
      have hle := LE_InterpWith.sort_le hs0; rw [vlevelNonZero_zero] at hle
      exact TShape.HasType.mono_r hle TShape.HasType.sort_type hta''
    have hm'_a'' : m'.HasType a'' := TShape.HasType.mono_r haa'' ha''_prop.toType htm'
    have hm_bot : m = WShape.bot :=
      TShape.le_bot.1 (TShape.le_trans hmm' (ha''_prop.proofIrrel hm'_a''))
    subst hm_bot; exact GenLR.Adequate.bot hmem.isType
  | @extra Γ df ls law hok hlw hrw htw wfls len =>
    exact hExtra law hok hlw hrw htw wfls len
  | @letDF Γ A A' u v v' b b' B hA_raw hv_raw hb_raw ihA ihv ihb =>
    have hA := hA_raw.weakenTheory hgrow
    have hv := hv_raw.weakenTheory hgrow
    have hb := hb_raw.weakenTheory hgrow
    have hTyA : GenLR.AdequateTy Const quotOn t U Γ₀ Γ A := GenLR.adequateTy_of_sort hA ihA.1
    have mkW_v : ∀ {ρ σ σ'}, GenLR.SubstWF Const quotOn t U Γ₀ σ σ' Γ ρ →
        GenLR.SubstWF Const quotOn t U Γ₀ (σ.cons (esubst σ v)) (σ'.cons (esubst σ' v)) (.ldecl A v :: Γ) ρ :=
      fun W => GenLR.Adequate.cons_ldecl hTyA (Der.left hA) (Der.left hv)
        (hMod.subst_self (Der.left hv) W.toSubstCongr.left)
        (hMod.subst_self (Der.left hv) W.toSubstCongr.right)
        (fun hm ha hmem =>
          ⟨((ihv.1 hm ha hmem).1 W).1, ((ihv.1 hm ha hmem).1 W.left).1, ((ihv.1 hm ha hmem).1 W).1⟩) W
    have mkW_v' : ∀ {ρ σ σ'}, GenLR.SubstWF Const quotOn t U Γ₀ σ σ' Γ ρ →
        GenLR.SubstWF Const quotOn t U Γ₀ (σ.cons (esubst σ v')) (σ'.cons (esubst σ' v')) (.ldecl A v :: Γ) ρ :=
      fun W => GenLR.Adequate.cons_ldecl hTyA (Der.left hA) (Der.left hv)
        (hMod.subst_self hv.symm W.toSubstCongr.left)
        (hMod.subst_self hv.symm W.toSubstCongr.right)
        (fun hm ha hmem =>
          ⟨((ihv.1 hm ha hmem).1 W).2, (GenLR t quotOn hMod.closed U Γ₀).symm ((ihv.1 hm ha hmem).2 W.left),
           ((ihv.1 hm ha hmem).1 W).1⟩) W
    have mkW_vv' : ∀ {ρ σ}, GenLR.SubstWF Const quotOn t U Γ₀ σ σ Γ ρ →
        GenLR.SubstWF Const quotOn t U Γ₀ (σ.cons (esubst σ v)) (σ.cons (esubst σ v')) (.ldecl A v :: Γ) ρ :=
      fun W => GenLR.Adequate.cons_ldecl hTyA (Der.left hA) (Der.left hv)
        (hMod.subst_self (Der.left hv) W.toSubstCongr.left)
        (hMod.subst_self hv.symm W.toSubstCongr.left)
        (fun hm ha hmem =>
          ⟨(ihv.1 hm ha hmem).2 W, ((ihv.1 hm ha hmem).1 W).1, ((ihv.1 hm ha hmem).1 W).1⟩) W
    have hTyBv : GenLR.AdequateTy Const quotOn t U Γ₀ Γ (B.inst v) := by
      intro ρ n a ha hta σ σ' W
      rw [← stripExpr_inst_ldecl Γ A v B] at ha
      rw [esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons]
      exact ihb.2 ha hta (mkW_v W)
    refine ⟨fun {ρ n m a} hM hA_s hmem => ?_, hTyBv⟩
    rw [stripExpr_letE] at hM
    rw [← stripExpr_inst_ldecl Γ A v B] at hA_s
    have zeta_l : ∀ {σ₀ : Subst}, GenLR.SubstWF Const quotOn t U Γ₀ σ₀ σ₀ Γ ρ →
        QuotWHRedS quotOn Γ₀ (esubst σ₀ (.letE A v b)) (esubst (σ₀.cons (esubst σ₀ v)) b) ∧
        Der t U Γ₀ (esubst σ₀ (.letE A v b)) (esubst (σ₀.cons (esubst σ₀ v)) b) (esubst σ₀ (B.inst v)) := by
      intro σ₀ W₀
      refine ⟨by rw [esubst, ← inst_lift_cons]; exact QuotWHRedS.single .zeta, ?_⟩
      rw [esubst, ← inst_lift_cons, esubst_inst]
      exact Derives.zeta (hMod.subst_self (Der.left hv) W₀.toSubstCongr.left)
        (hMod.subst_self (Der.left hb) (W₀.toSubstCongr.left.lift_ldecl hMod.closed))
    have zeta_r : ∀ {σ₀ : Subst}, GenLR.SubstWF Const quotOn t U Γ₀ σ₀ σ₀ Γ ρ →
        QuotWHRedS quotOn Γ₀ (esubst σ₀ (.letE A' v' b')) (esubst (σ₀.cons (esubst σ₀ v')) b') ∧
        Der t U Γ₀ (esubst σ₀ (.letE A' v' b')) (esubst (σ₀.cons (esubst σ₀ v')) b')
          (esubst (σ₀.cons (esubst σ₀ v')) B) := by
      intro σ₀ W₀
      refine ⟨by rw [esubst, ← inst_lift_cons]; exact QuotWHRedS.single .zeta, ?_⟩
      have hAA' := hMod.subst_self hA W₀.toSubstCongr.left
      have hvv' := hMod.subst_self hv W₀.toSubstCongr.left
      have hb' := hMod.change_ldecl hAA' hvv'
        (hMod.subst_self (Der.right hb) (W₀.toSubstCongr.left.lift_ldecl hMod.closed))
      rw [esubst, ← inst_lift_cons, ← inst_lift_cons]
      exact Derives.zeta (Derives.defeqDF hAA' (Der.right hvv')) hb'
    refine ⟨fun {σ σ'} W => ⟨?_, ?_⟩, fun {σ} W => ?_⟩
    · obtain ⟨rl, dl⟩ := zeta_l W.left
      obtain ⟨rr, dr⟩ := zeta_l W.symm.left
      have hB_eq : Path t U Γ₀ (esubst σ' (B.inst v)) (esubst σ (B.inst v)) := by
        obtain ⟨w, hB_ty⟩ := hMod.validity hb (.ldecl W.toSubstCongr.ctx (Der.left hA) (Der.left hv))
        rw [esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons]
        exact (TypePath.one ((mkW_v W).toSubstCongr.congr hB_ty)).symm
      exact ((GenLR t quotOn hMod.closed U Γ₀).whr rl dl rr (hB_eq.cast dr)).2
        (by rw [esubst_inst, inst_lift_cons]; exact ((ihb.1 hM hA_s hmem).1 (mkW_v W)).1)
    · obtain ⟨rl, dl⟩ := zeta_r W.left
      obtain ⟨rr, dr⟩ := zeta_r W.symm.left
      have hB_l : Path t U Γ₀ (esubst (σ.cons (esubst σ v')) B) (esubst σ (B.inst v)) := by
        obtain ⟨w, hB_ty⟩ := hMod.validity hb (.ldecl W.toSubstCongr.ctx (Der.left hA) (Der.left hv))
        rw [esubst_inst, inst_lift_cons]
        exact (TypePath.one ((mkW_vv' W.left).toSubstCongr.congr hB_ty)).symm
      have hB_r : Path t U Γ₀ (esubst (σ'.cons (esubst σ' v')) B) (esubst σ (B.inst v)) := by
        obtain ⟨w, hB_ty⟩ := hMod.validity hb (.ldecl W.toSubstCongr.ctx (Der.left hA) (Der.left hv))
        rw [esubst_inst, inst_lift_cons]
        have p1 := (TypePath.one ((mkW_v' W).toSubstCongr.congr hB_ty)).symm
        have p2 := (TypePath.one ((mkW_vv' W.left).toSubstCongr.congr hB_ty)).symm
        exact p1.trans p2
      have hTy_v'v : (GenLR t quotOn hMod.closed U Γ₀).TyDefEq (esubst (σ.cons (esubst σ v')) B) (esubst σ (B.inst v)) a := by
        rw [esubst_inst, inst_lift_cons]
        exact (GenLR t quotOn hMod.closed U Γ₀).symm_ty (ihb.2 hA_s hmem.isType (mkW_vv' W.left))
      exact ((GenLR t quotOn hMod.closed U Γ₀).whr rl (hB_l.cast dl) rr (hB_r.cast dr)).2
        ((GenLR t quotOn hMod.closed U Γ₀).conv hTy_v'v ((ihb.1 hM hA_s hmem).1 (mkW_v' W)).2)
    · obtain ⟨rl, dl⟩ := zeta_l W
      obtain ⟨rr, dr⟩ := zeta_r W
      have hB_r : Path t U Γ₀ (esubst (σ.cons (esubst σ v')) B) (esubst σ (B.inst v)) := by
        obtain ⟨w, hB_ty⟩ := hMod.validity hb (.ldecl W.toSubstCongr.ctx (Der.left hA) (Der.left hv))
        rw [esubst_inst, inst_lift_cons]
        exact (TypePath.one ((mkW_vv' W).toSubstCongr.congr hB_ty)).symm
      have h1 : (GenLR t quotOn hMod.closed U Γ₀).DefEq (esubst (σ.cons (esubst σ v)) b) (esubst (σ.cons (esubst σ v)) b')
          (esubst σ (B.inst v)) m a := by
        rw [esubst_inst, inst_lift_cons]; exact (ihb.1 hM hA_s hmem).2 (mkW_v W)
      have h2 : (GenLR t quotOn hMod.closed U Γ₀).DefEq (esubst (σ.cons (esubst σ v)) b') (esubst (σ.cons (esubst σ v')) b')
          (esubst σ (B.inst v)) m a := by
        rw [esubst_inst, inst_lift_cons]; exact ((ihb.1 hM hA_s hmem).1 (mkW_vv' W)).2
      exact ((GenLR t quotOn hMod.closed U Γ₀).whr rl dl rr (hB_r.cast dr)).2 ((GenLR t quotOn hMod.closed U Γ₀).trans h1 h2)
  | @zeta Γ A v b B hv_raw hb_raw ihv ihb =>
    have hv := hv_raw.weakenTheory hgrow
    have hb := hb_raw.weakenTheory hgrow
    have mkW_v : ∀ {ρ σ σ'}, GenLR.SubstWF Const quotOn t U Γ₀ σ σ' Γ ρ →
        GenLR.SubstWF Const quotOn t U Γ₀ (σ.cons (esubst σ v)) (σ'.cons (esubst σ' v)) (.ldecl A v :: Γ) ρ := by
      intro ρ σ σ' W
      obtain ⟨u, hA_ty⟩ := hMod.validity hv W.toSubstCongr.ctx
      exact GenLR.Adequate.cons_ldecl ihv.2 hA_ty hv
        (hMod.subst_self hv W.toSubstCongr.left)
        (hMod.subst_self hv W.toSubstCongr.right)
        (fun hm ha hmem =>
          ⟨((ihv.1 hm ha hmem).1 W).1, ((ihv.1 hm ha hmem).1 W.left).1, ((ihv.1 hm ha hmem).1 W).1⟩) W
    have hTyBv : GenLR.AdequateTy Const quotOn t U Γ₀ Γ (B.inst v) := by
      intro ρ n a ha hta σ σ' W
      rw [← stripExpr_inst_ldecl Γ A v B] at ha
      rw [esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons]
      exact ihb.2 ha hta (mkW_v W)
    refine ⟨fun {ρ n m a} hM hA_s hmem => ?_, hTyBv⟩
    rw [stripExpr_letE] at hM
    rw [← stripExpr_inst_ldecl Γ A v B] at hA_s
    have zeta_red : ∀ {σ₀ : Subst}, GenLR.SubstWF Const quotOn t U Γ₀ σ₀ σ₀ Γ ρ →
        QuotWHRedS quotOn Γ₀ (esubst σ₀ (.letE A v b)) (esubst σ₀ (b.inst v)) ∧
        Der t U Γ₀ (esubst σ₀ (.letE A v b)) (esubst σ₀ (b.inst v)) (esubst σ₀ (B.inst v)) := by
      intro σ₀ W₀
      refine ⟨by rw [esubst, esubst_inst]; exact QuotWHRedS.single .zeta, ?_⟩
      simpa [esubst, esubst_inst] using hMod.subst_self (Derives.zeta hv hb) W₀.toSubstCongr.left
    refine ⟨fun {σ σ'} W => ⟨?_, ?_⟩, fun {σ} W => ?_⟩
    · obtain ⟨rl, dl⟩ := zeta_red W.left
      obtain ⟨rr, dr⟩ := zeta_red W.symm.left
      have hB_eq : Path t U Γ₀ (esubst σ' (B.inst v)) (esubst σ (B.inst v)) := by
        obtain ⟨u, hA_ty⟩ := hMod.validity hv W.toSubstCongr.ctx
        obtain ⟨w, hB_ty⟩ := hMod.validity hb (.ldecl W.toSubstCongr.ctx hA_ty hv)
        rw [esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons]
        exact (TypePath.one ((mkW_v W).toSubstCongr.congr hB_ty)).symm
      exact ((GenLR t quotOn hMod.closed U Γ₀).whr rl dl rr (hB_eq.cast dr)).2
        (by rw [esubst_inst, esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons, inst_lift_cons]
            exact ((ihb.1 hM hA_s hmem).1 (mkW_v W)).1)
    · rw [esubst_inst, esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons, inst_lift_cons]
      exact ((ihb.1 hM hA_s hmem).1 (mkW_v W)).1
    · obtain ⟨rl, dl⟩ := zeta_red W
      exact ((GenLR t quotOn hMod.closed U Γ₀).whr rl dl .rfl (Der.right dl)).2
        (by rw [esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons]
            exact ((ihb.1 hM hA_s hmem).1 (mkW_v W)).1)
  | @natLitDF Γ k hit hC ihC =>
    have hlit_t := (Derives.natLitDF hit hC).weakenTheory hgrow
    refine ⟨fun {ρ n m a} hM hA_s hmem => ?_, ihC.2⟩
    rw [stripExpr_natLit] at hM
    have hM_c : LE_InterpWith Const ρ m.T (stripExpr Γ (natLitToConstructor k)) := by
      rwa [stripExpr_natLitToConstructor]
    have hcl : ∀ σ : Subst, esubst σ (natLitToConstructor k) = natLitToConstructor k :=
      fun σ => closedN_esubst_zero (natLitToConstructor_closed k 0) σ
    refine ⟨fun W => ?_, fun W => ?_⟩
    · have hpeano : (GenLR t quotOn hMod.closed U Γ₀).DefEq (natLitToConstructor k) (natLitToConstructor k) (.const natName []) m a := by
        simpa [hcl, esubst] using ((ihC.1 hM_c hA_s hmem).1 W).1
      have hder : Der t U Γ₀ (.lit (.natVal k)) (natLitToConstructor k) (.const natName []) := by
        simpa [hcl, esubst] using hMod.subst_self hlit_t W.toSubstCongr.left
      simp only [esubst, hcl]
      exact ⟨((GenLR t quotOn hMod.closed U Γ₀).whr (QuotWHRedS.single .natLit) hder (QuotWHRedS.single .natLit) hder).2 hpeano, hpeano⟩
    · have hpeano : (GenLR t quotOn hMod.closed U Γ₀).DefEq (natLitToConstructor k) (natLitToConstructor k) (.const natName []) m a := by
        simpa [hcl, esubst] using (ihC.1 hM_c hA_s hmem).2 W
      have hder : Der t U Γ₀ (.lit (.natVal k)) (natLitToConstructor k) (.const natName []) := by
        simpa [hcl, esubst] using hMod.subst_self hlit_t W.toSubstCongr.left
      simp only [esubst, hcl]
      exact ((GenLR t quotOn hMod.closed U Γ₀).whr (QuotWHRedS.single .natLit) hder .rfl hder.right).2 hpeano
  | strLitDF rev =>
    have hrev : t.revision = .v436 := hgrow.revision.symm.trans rev
    rw [hMod.revision] at hrev; cases hrev
  | projDF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfield _ _ _ _ _ ihField =>
    refine ⟨fun {ρ n m a} hM _ hmem => ?_,
      GenLR.adequateTy_of_sort (hfield.weakenTheory hgrow) ihField.1⟩
    rw [stripExpr_proj] at hM
    have hm_bot : m = WShape.bot := TShape.le_bot.1 (LE_InterpWith.proj_le hM)
    subst hm_bot; exact GenLR.Adequate.bot hmem.isType
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihVal =>
    refine ⟨fun {ρ n m a} hM _ hmem => ?_, ihVal.2⟩
    rw [stripExpr_proj] at hM
    have hm_bot : m = WShape.bot := TShape.le_bot.1 (LE_InterpWith.proj_le hM)
    subst hm_bot; exact GenLR.Adequate.bot hmem.isType
  | @structEta Γ tn indU T nP nN allNms isRefl uInd ctorNm ctorU nF uCtor ls params e
      ΔC BC _ hl _ _ _ _ hObj _ ihObj _ =>
    have hObj_t := hObj.weakenTheory hgrow
    refine ⟨fun {ρ n m a} hM _ hmem => GenLR.Adequate.fits_ctx fun hfits hctx => ?_, ihObj.2⟩
    obtain ⟨m', a', hmm', _, ha, htm'⟩ := (hMod.le_sound hObj_t hctx hfits).2 hM
    rw [stripExpr_appN, stripExpr_const] at ha
    have ha_bot : a' ≤ TShape.bot := by
      suffices ∀ (f : Expr) (xs : List Expr),
          (∀ {m'}, LE_InterpWith Const ρ m' f → m' ≤ TShape.bot) →
          ∀ {m'}, LE_InterpWith Const ρ m' (f.appN xs) → m' ≤ TShape.bot from
        this (.const tn ls) (params.map (stripExpr Γ))
          (fun {m0} hm0 => by cases hm0 with | bot hb => exact hb | const hc => exact hSingleCtorBot hl hc)
          ha
      intro f xs
      induction xs generalizing f with
      | nil => intro hf _ hm; exact hf hm
      | cons x xs ih =>
        intro hf m' hm'
        refine ih (.app f x) (fun {m0} hm0 => ?_) hm'
        cases hm0 with
        | bot hb => exact hb
        | @app _ _ a0 _ _ _ hf0 _ hle =>
          have h1 := TShape.app_mono (hf hf0) (TShape.le_refl a0)
          rw [TShape.app_bot_l] at h1
          exact TShape.le_trans hle h1
    have hm_bot : m = WShape.bot := TShape.le_bot.1 (TShape.le_trans hmm' (htm'.bot_r ha_bot))
    subst hm_bot; exact GenLR.Adequate.bot hmem.isType
  | @unique Γ A x y _ hx_raw _ hg_raw ihx _ _ =>
    have hx := hx_raw.weakenTheory hgrow
    have hg := hg_raw.weakenTheory hgrow
    refine ⟨fun {ρ n m a} hM _ hmem => GenLR.Adequate.fits_ctx fun hfits hctx => ?_, ihx.2⟩
    obtain ⟨u, hA⟩ := hMod.validity hx hctx
    have hctx1 : SafeCtx t U (.cdecl A :: Γ) := .cdecl hctx hA
    have hctx2 : SafeCtx t U (GenericPair.context Γ A) :=
      .cdecl hctx1 (hA.weak hMod.closed (.cdecl A))
    obtain ⟨m', a', hmm', _, haA, htm'⟩ := (hMod.le_sound hx hctx hfits).2 hM
    have W1 : FitsWith Const (.cdecl A :: Γ) (ρ.push m') := hfits.cdecl haA htm'
    have haA1 : LE_InterpWith Const (ρ.push m') a' (stripExpr (.cdecl A :: Γ) A.lift) := by
      rw [stripExpr_lift_cdecl]; exact haA.weak
    have W2 : FitsWith Const (GenericPair.context Γ A) ((ρ.push m').push TShape.bot) :=
      W1.cdecl haA1 (TShape.HasType.bot_iff.2 htm'.isType)
    have hb1 : LE_InterpWith Const ((ρ.push m').push TShape.bot) m'
        (stripExpr (GenericPair.context Γ A) (.bvar 1)) := by
      dsimp only [GenericPair.context]
      rw [stripExpr_bvar_succ_cdecl, stripExpr_bvar_zero_cdecl]
      exact .bvar (TShape.le_refl m')
    have hb0 := (hMod.le_sound hg hctx2 W2).1.1 hb1
    dsimp only [GenericPair.context] at hb0
    rw [stripExpr_bvar_zero_cdecl] at hb0
    have hm_bot : m = WShape.bot :=
      TShape.le_bot.1 (TShape.le_trans hmm' (LE_InterpWith.bvar_iff.1 hb0))
    subst hm_bot; exact GenLR.Adequate.bot hmem.isType

/-! ## 6. Identity substitution, `PathNE`, and generic conversion inversion -/

private def shiftSub (k : Nat) : Subst := fun i => .bvar (i + k)

private theorem shiftSub_zero : shiftSub 0 = Subst.id := by
  funext i; simp [shiftSub, Subst.id]

private theorem shiftSub_cons (k : Nat) :
    (shiftSub (k + 1)).cons (.bvar k) = shiftSub k := by
  funext i; cases i with
  | zero => simp [Subst.cons, shiftSub]
  | succ j => simp [Subst.cons, shiftSub]; omega

private theorem esubst_shiftSub (k : Nat) (e : Expr) :
    esubst (shiftSub k) e = e.liftN k := by
  rw [liftN_eq_esubst, Subst.liftAt_zero]
  apply esubst_congr; intro i; simp [shiftSub, Subst.shift]

private theorem localTyLookup_append_cdecl (Δ Γ : List LocalDecl) (A : Expr) :
    LocalTyLookup (Δ ++ (.cdecl A :: Γ)) Δ.length (A.liftN (Δ.length + 1)) := by
  induction Δ with
  | nil => exact .zeroC
  | cons d Δ' ih =>
    simpa [Expr.lift, Expr.liftN_liftN_merge _ (Δ'.length + 1) 1 0 0 (Nat.zero_le _) (Nat.zero_le _)]
      using LocalTyLookup.succ (d := d) ih

private theorem localValLookup_append_ldecl (Δ Γ : List LocalDecl) (A v : Expr) :
    LocalValLookup (Δ ++ (.ldecl A v :: Γ)) Δ.length (v.liftN (Δ.length + 1)) (A.liftN (Δ.length + 1)) := by
  induction Δ with
  | nil => exact .zero
  | cons d Δ' ih =>
    simpa [Expr.lift, Expr.liftN_liftN_merge _ (Δ'.length + 1) 1 0 0 (Nat.zero_le _) (Nat.zero_le _)]
      using LocalValLookup.succ (d := d) ih

/-- Shifting substitution `shiftSub Δ.length` is well-formed in `GenLR.SubstWF` for every
`SafeCtx t U Γ`, given adequacy for `t`. -/
private theorem GenLR.SubstWF.shift {U : Nat}
    (had : ∀ {Γ₀ Γ M N A}, Der t U Γ M N A → GenLR.DerAdequate Const quotOn t U Γ₀ Γ M N A)
    {Γ : List LocalDecl} (hctx : SafeCtx t U Γ) :
    ∀ (Δ : List LocalDecl),
      GenLR.SubstWF Const quotOn t U (Δ ++ Γ) (shiftSub Δ.length) (shiftSub Δ.length) Γ Valuation.nil := by
  induction hctx with
  | nil => intro Δ; exact .nil (shiftSub Δ.length)
  | @cdecl Γ A u _ hA ih =>
    intro Δ
    have hlen : (Δ ++ [LocalDecl.cdecl A]).length = Δ.length + 1 := by simp
    have happ : (Δ ++ [LocalDecl.cdecl A]) ++ Γ = Δ ++ (.cdecl A :: Γ) := by simp
    have Wtail : GenLR.SubstWF Const quotOn t U (Δ ++ (.cdecl A :: Γ))
        (shiftSub (Δ.length + 1)) (shiftSub (Δ.length + 1)) Γ Valuation.nil := by
      have h := ih (Δ ++ [LocalDecl.cdecl A]); rwa [hlen, happ] at h
    have hTyA : GenLR.AdequateTy Const quotOn t U (Δ ++ (.cdecl A :: Γ)) Γ A :=
      GenLR.adequateTy_of_sort hA (had hA).1
    have hvar : Der t U (Δ ++ (.cdecl A :: Γ)) (.bvar Δ.length) (.bvar Δ.length)
        (esubst (shiftSub (Δ.length + 1)) A) := by
      rw [esubst_shiftSub]; exact Derives.bvar (localTyLookup_append_cdecl Δ Γ A)
    have hpush : Valuation.nil.push (WShape.bot (n := 0)).T = Valuation.nil := by
      funext i; cases i <;> rfl
    have W' := GenLR.Adequate.cons_cdecl hTyA hA
      (WShape.HasType.bot_iff.2 (WShape.HasType.bot_sort (n := 0)))
      (.bot (TShape.le_refl _)) hvar ((GenLR t quotOn hMod.closed U (Δ ++ (.cdecl A :: Γ))).bot WShape.HasType.bot_sort) Wtail
    rwa [shiftSub_cons, hpush] at W'
  | @ldecl Γ A v u _ hA hv ih =>
    intro Δ
    have hlen : (Δ ++ [LocalDecl.ldecl A v]).length = Δ.length + 1 := by simp
    have happ : (Δ ++ [LocalDecl.ldecl A v]) ++ Γ = Δ ++ (.ldecl A v :: Γ) := by simp
    have Wtail : GenLR.SubstWF Const quotOn t U (Δ ++ (.ldecl A v :: Γ))
        (shiftSub (Δ.length + 1)) (shiftSub (Δ.length + 1)) Γ Valuation.nil := by
      have h := ih (Δ ++ [LocalDecl.ldecl A v]); rwa [hlen, happ] at h
    have hTyA : GenLR.AdequateTy Const quotOn t U (Δ ++ (.ldecl A v :: Γ)) Γ A :=
      GenLR.adequateTy_of_sort hA (had hA).1
    have hval : LocalValLookup (Δ ++ (.ldecl A v :: Γ)) Δ.length
        (esubst (shiftSub (Δ.length + 1)) v) (esubst (shiftSub (Δ.length + 1)) A) := by
      rw [esubst_shiftSub, esubst_shiftSub]
      exact localValLookup_append_ldecl Δ Γ A v
    have hder : Der t U (Δ ++ (.ldecl A v :: Γ)) (.bvar Δ.length)
        (esubst (shiftSub (Δ.length + 1)) v) (esubst (shiftSub (Δ.length + 1)) A) :=
      Derives.bvarZeta hval
    have hred : QuotWHRedS quotOn (Δ ++ (.ldecl A v :: Γ)) (.bvar Δ.length)
        (esubst (shiftSub (Δ.length + 1)) v) :=
      QuotWHRedS.single (.bvarZeta hval)
    have W' := GenLR.Adequate.cons_ldecl hTyA hA hv hder hder (fun hm ha hmem => by
      have hvv := ((had hv).1 hm ha hmem).2 Wtail
      exact ⟨((GenLR t quotOn hMod.closed U _).whr hred hder hred hder).2 hvv,
             ((GenLR t quotOn hMod.closed U _).whr hred hder .rfl hder.right).2 hvv,
             hvv⟩) Wtail
    rwa [shiftSub_cons] at W'

theorem GenLR.SubstWF.id {U : Nat}
    (had : ∀ {Γ₀ Γ M N A}, Der t U Γ M N A → GenLR.DerAdequate Const quotOn t U Γ₀ Γ M N A)
    {Γ : List LocalDecl} (hctx : SafeCtx t U Γ) :
    GenLR.SubstWF Const quotOn t U Γ Subst.id Subst.id Γ Valuation.nil := by
  have h := GenLR.SubstWF.shift had hctx []
  simpa [shiftSub_zero] using h

/-- Non-empty `TypePath` (at least one `Derives` step at some sort). -/
inductive PathNE (t : Theory) (U : Nat) (Γ : List LocalDecl) : Expr → Expr → Prop where
  | one {A B : Expr} {u : VLevel} : Der t U Γ A B (.sort u) → PathNE t U Γ A B
  | trans {A B C : Expr} : PathNE t U Γ A B → PathNE t U Γ B C → PathNE t U Γ A C

omit hMod in
theorem Path.cases_eq_or_ne {U : Nat} {Γ : List LocalDecl} {A B : Expr}
    (p : Path t U Γ A B) : A = B ∨ PathNE t U Γ A B := by
  induction p with
  | same => exact Or.inl rfl
  | next _ h ih =>
    rcases ih with rfl | h1
    · exact Or.inr (.one h)
    · exact Or.inr (.trans h1 (.one h))

omit hMod in
theorem PathNE.interp_iff (hMod : ShapeModel Const quotOn t) {U : Nat} {Γ : List LocalDecl}
    {ρ : Valuation} {A B : Expr} (hctx : SafeCtx t U Γ) (hfits : FitsWith Const Γ ρ)
    (p : PathNE t U Γ A B) :
    ∀ {a : TShape}, LE_InterpWith Const ρ a (stripExpr Γ A) ↔ LE_InterpWith Const ρ a (stripExpr Γ B) := by
  induction p with
  | one h => exact (hMod.le_sound h hctx hfits).1
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem PathNE.tyDefEq {U n : Nat}
    (had : ∀ {Γ₀ Γ M N A}, Der t U Γ M N A → GenLR.DerAdequate Const quotOn t U Γ₀ Γ M N A)
    {Γ : List LocalDecl} {A B : Expr} {a : WShape n}
    (hctx : SafeCtx t U Γ) (p : PathNE t U Γ A B)
    (hA : LE_InterpWith Const Valuation.nil a.T (stripExpr Γ A)) (hta : a.HasType WShape.type) :
    (GenLR t quotOn hMod.closed U Γ).TyDefEq A B a := by
  induction p with
  | one h =>
    have hty := GenLR.tyDefEq_of_sort_lr h (had h).1 hA hta (GenLR.SubstWF.id had hctx)
    simpa [esubst_id] using hty
  | trans p₁ _ ih₁ ih₂ =>
    exact (GenLR t quotOn hMod.closed U Γ).trans_ty (ih₁ hA)
      (ih₂ ((p₁.interp_iff hMod hctx (hMod.ctx_fits hctx)).1 hA))

/-- Generic sort inversion from adequacy for any `NatShapeModel t`. -/
theorem GenLR.sort_inv {U : Nat}
    (had : ∀ {Γ₀ Γ M N A}, Der t U Γ M N A → GenLR.DerAdequate Const quotOn t U Γ₀ Γ M N A)
    {Γ : List LocalDecl} {l m : VLevel}
    (hctx : SafeCtx t U Γ) (p : Path t U Γ (.sort l) (.sort m)) : l ≈ m := by
  rcases Path.cases_eq_or_ne p with h | hne
  · injection h with hlm; subst hlm; rfl
  · have hty : (GenLR t quotOn hMod.closed U Γ).TyDefEq (.sort l) (.sort m)
        (WShape.sort (n := 0) (vlevelNonZero l)) :=
      hne.tyDefEq had hctx (.sort (TShape.le_refl _)) WShape.HasType.sort_type
    obtain ⟨l₁, l₂, r1, r2, _, _, hle⟩ := hty
    have e1 : Expr.sort l = Expr.sort l₁ := QuotWHNF.sort.whRedS r1
    have e2 : Expr.sort m = Expr.sort l₂ := QuotWHNF.sort.whRedS r2
    injection e1 with h1; injection e2 with h2; subst h1; subst h2; exact hle

/-- Generic full product inversion from adequacy for any `NatShapeModel t`. -/
theorem GenLR.forallE_inv {U : Nat}
    (had : ∀ {Γ₀ Γ M N A}, Der t U Γ M N A → GenLR.DerAdequate Const quotOn t U Γ₀ Γ M N A)
    {Γ : List LocalDecl} {A B C D : Expr}
    (hctx : SafeCtx t U Γ) (p : Path t U Γ (.forallE A B) (.forallE C D)) :
    Path t U Γ A C ∧ Path t U (.cdecl A :: Γ) B D := by
  rcases Path.cases_eq_or_ne p with h | hne
  · injection h with h1 h2; subst h1; subst h2; exact ⟨.same, .same⟩
  · let a0 : WShape 1 := WShape.forallE (WShape.bot (n := 0)) (WShapeFun.bot (n := 0))
    have hdom : WShape.HasDom (WShapeFun.bot (n := 0)) (WShape.bot (n := 0)) := fun x y hmem => by
      cases hmem with
      | head => exact ⟨Shape.bot, Shape.bot, .head _, Shape.le_refl _, Shape.le_refl _,
          WShape.HasType.bot_iff.2 (WShape.HasType.bot_sort (n := 0))⟩
      | tail _ h => cases h
    have ha0_le : LE_InterpWith Const Valuation.nil a0.T (stripExpr Γ (.forallE A B)) := by
      rw [stripExpr_forallE]
      refine .forallE (.bot (TShape.le_refl _)) (.bot (TShape.le_refl _)) hdom (fun _ _ => ?_) (TShape.le_refl _)
      exact .bot (TShape.le_bot.2 rfl)
    have ha0_ty : a0.HasType WShape.type :=
      WShape.HasType.forallE_sort.2 (WShape.HasTypePi.of_forall hdom fun _ _ => WShape.HasType.bot_sort)
    have hty : (GenLR t quotOn hMod.closed U Γ).TyDefEq (.forallE A B) (.forallE C D) a0 :=
      hne.tyDefEq had hctx ha0_le ha0_ty
    obtain ⟨B₁, F₁, B₂, F₂, _, _, _, _, r1, r2, _, _, pB, pF, _, _, _, _, _, _⟩ := GenLRS.tyDefEq_forallE_inv hty
    have e1 : Expr.forallE A B = Expr.forallE B₁ F₁ := QuotWHNF.forallE.whRedS r1
    have e2 : Expr.forallE C D = Expr.forallE B₂ F₂ := QuotWHNF.forallE.whRedS r2
    injection e1 with hb1 hf1; injection e2 with hb2 hf2
    subst hb1; subst hf1; subst hb2; subst hf2
    exact ⟨pB, pF⟩

/-- Generic `Sort ≠ forallE` disjointness from adequacy for any `NatShapeModel t`. -/
theorem GenLR.sort_forallE_false {U : Nat}
    (had : ∀ {Γ₀ Γ M N A}, Der t U Γ M N A → GenLR.DerAdequate Const quotOn t U Γ₀ Γ M N A)
    {Γ : List LocalDecl} {l : VLevel} {A B : Expr}
    (hctx : SafeCtx t U Γ) : ¬ Path t U Γ (.sort l) (.forallE A B) := by
  intro p
  rcases Path.cases_eq_or_ne p with h | hne
  · cases h
  · have hty : (GenLR t quotOn hMod.closed U Γ).TyDefEq (.sort l) (.forallE A B)
        (WShape.sort (n := 0) (vlevelNonZero l)) :=
      hne.tyDefEq had hctx (.sort (TShape.le_refl _)) WShape.HasType.sort_type
    obtain ⟨_, _, _, r2, _, _, _⟩ := hty
    cases QuotWHNF.forallE.whRedS r2

end

/-! ## 6B. Specialized sub-theory adequacy driver for `[HasNatModel Const quotOn t]` -/

section
variable {Const : TShape → Name → List VLevel → Prop} {quotOn : Bool} {t : Theory}
variable [hMod : HasNatModel Const quotOn t]

/-- Master sub-theory adequacy driver for any `[HasNatModel Const quotOn t]`.
Handles all structural rules plus the 4 `Nat` constants and 2 `Nat.rec` iota equations once;
consumers supply only type/term adequacy for non-`Nat` constants, non-`Nat` equations, and
`hSingleCtorBot` for single-constructor structures. -/
theorem GenLR.adequacy_sub_nat {s : Theory} (hgrow : Grows s t)
    {U : Nat} {Γ₀ Γ : List LocalDecl} {M N A : Expr}
    (hConst : ∀ {Γ' c ci ls₁ ls₂},
      s.visible.lookup c = some ci →
      constAllowed .safe ci →
      ci.type.LevelWF ci.uvars →
      (∀ l ∈ ls₁, l.WF U) →
      (∀ l ∈ ls₂, l.WF U) →
      ls₁.length = ci.uvars →
      List.Forall₂ (· ≈ ·) ls₁ ls₂ →
      c ≠ natName → c ≠ natZeroName → c ≠ natSuccName → c ≠ natRecName →
      GenLR.DerAdequate Const quotOn t U Γ₀ Γ' (.const c ls₁) (.const c ls₂) (ci.type.instL ls₁))
    (hExtra : ∀ {Γ' df ls},
      s.equations df →
      eqAllowed .safe df →
      df.lhs.LevelWF df.uvars →
      df.rhs.LevelWF df.uvars →
      df.type.LevelWF df.uvars →
      (∀ l ∈ ls, l.WF U) →
      ls.length = df.uvars →
      df ≠ natRecZeroEq →
      df ≠ natRecSuccEq →
      GenLR.DerAdequate Const quotOn t U Γ₀ Γ' (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls))
    (hSingleCtorBot : ∀ ⦃tn indU T nP nI nN allNms ctorNm isRec isRefl uInd m ls⦄,
      s.visible.lookup tn =
        some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      Const m tn ls → m ≤ TShape.bot)
    (H : Derives s U .safe Γ M N A) :
    GenLR.DerAdequate Const quotOn t U Γ₀ Γ M N A := by
  refine GenLR.adequacy_sub (Const := Const) (quotOn := quotOn) (t := t) hgrow
    (fun {Γ' c ci ls₁ ls₂} hit hsafe hwf wfls₁ wfls₂ len heq => ?_)
    (fun {Γ' df ls} law hok hlw hrw htw wfls len => ?_)
    hSingleCtorBot H
  · have hit_t := hgrow.visible.lookup hit
    have hcl : (ci.type.instL ls₁).ClosedN 0 := (hMod.closed.type_closed hit_t).instL ls₁
    have hstrip_ty : stripExpr Γ' (ci.type.instL ls₁) = zetaErase (ci.type.instL ls₁) :=
      stripExpr_closed hcl
    by_cases hc1 : c = natName
    · subst hc1
      have hci : ci = natInductInfo := Option.some.inj (hit_t.symm.trans hMod.lookup_nat)
      subst hci
      cases ls₁ with
      | cons _ _ => cases len
      | nil =>
        cases ls₂ with
        | cons _ _ => cases heq
        | nil =>
          have hty_eq : natInductInfo.type.instL [] = .sort (.succ .zero) := rfl
          rw [hty_eq]
          refine ⟨fun {ρ n m a} hM hA hmem => .refl fun _ => ?_,
                  by intro _ _ _ hA hta _ _ _; exact GenLR.tyDefEq_sort rfl hA hta⟩
          rw [stripExpr_const] at hM; rw [stripExpr_sort] at hA
          exact GenLR.defEq_of_sort_le ⟨.succ .zero, .same⟩ hA (GenLR.tyDefEq_nat hM)
    · by_cases hc2 : c = natZeroName
      · subst hc2
        have hci : ci = natZeroInfo := Option.some.inj (hit_t.symm.trans hMod.lookup_zero)
        subst hci
        cases ls₁ with
        | cons _ _ => cases len
        | nil =>
          cases ls₂ with
          | cons _ _ => cases heq
          | nil =>
            have hty_eq : natZeroInfo.type.instL [] = .const natName [] := rfl
            rw [hty_eq]
            refine ⟨fun hM hA hmem => .refl fun _ => GenLR.defEq_natZero hM hA hmem,
                    by intro _ _ _ hA _ _ _ _; exact GenLR.tyDefEq_nat hA⟩
      · by_cases hc3 : c = natSuccName
        · subst hc3
          have hci : ci = natSuccInfo := Option.some.inj (hit_t.symm.trans hMod.lookup_succ)
          subst hci
          cases ls₁ with
          | cons _ _ => cases len
          | nil =>
            cases ls₂ with
            | cons _ _ => cases heq
            | nil =>
              have hty_eq : natSuccInfo.type.instL [] = .forallE (.const natName []) (.const natName []) := rfl
              rw [hty_eq]
              refine ⟨fun hM hA hmem => .refl fun _ => GenLR.defEq_natSucc hM hA hmem,
                      by intro _ _ _ hA hta _ _ _; exact GenLR.tyDefEq_natSuccType hA hta⟩
        · by_cases hc4 : c = natRecName
          · subst hc4
            have hci : ci = natRecInfo := Option.some.inj (hit_t.symm.trans hMod.lookup_rec)
            subst hci
            cases ls₁ with
            | nil => cases len
            | cons l₁ r₁ =>
              cases r₁ with
              | cons _ _ => cases len
              | nil =>
                cases ls₂ with
                | nil => cases heq
                | cons l₂ r₂ =>
                  cases r₂ with
                  | cons _ _ => cases heq with | cons _ h2 => cases h2
                  | nil =>
                    have hl₁ : l₁.WF U := wfls₁ l₁ List.mem_cons_self
                    have hl₂ : l₂.WF U := wfls₂ l₂ List.mem_cons_self
                    have hl_eq : l₁ ≈ l₂ := (List.forall₂_cons.1 heq).1
                    have hty_eq : natRecInfo.type.instL [l₁] = natRecType.instL [l₁] := rfl
                    have hstrip_rec : stripExpr Γ' (natRecType.instL [l₁]) = natRecType.instL [l₁] := by
                      rw [← hty_eq, hstrip_ty, hty_eq]; rfl
                    have hesubst_rec : ∀ σ : Subst, esubst σ (natRecType.instL [l₁]) = natRecType.instL [l₁] :=
                      fun σ => closedN_esubst_zero (hty_eq ▸ hcl) σ
                    rw [hty_eq]
                    refine ⟨fun hM hA hmem => ?_,
                      by intro _ _ _ hA hta _ _ _; rw [hstrip_rec] at hA; rw [hesubst_rec, hesubst_rec]; exact GenLR.tyDefEq_natRecType hl₁ hA hta⟩
                    rw [stripExpr_const] at hM; rw [hstrip_rec] at hA
                    refine ⟨fun _ => ?_, fun _ => ?_⟩
                    · simp only [esubst, hesubst_rec]
                      exact ⟨GenLR.defEq_natRec hl₁ hl₁ rfl hM hA hmem,
                             (GenLR t quotOn hMod.closed U Γ₀).left
                               ((GenLR t quotOn hMod.closed U Γ₀).symm (GenLR.defEq_natRec hl₁ hl₂ hl_eq hM hA hmem))⟩
                    · simp only [esubst, hesubst_rec]
                      exact GenLR.defEq_natRec hl₁ hl₂ hl_eq hM hA hmem
          · exact hConst hit hsafe hwf wfls₁ wfls₂ len heq hc1 hc2 hc3 hc4
  · have law_t := hgrow.laws law
    obtain ⟨cl, cr, ct⟩ := hMod.closed.eqn_closed law_t
    by_cases h1 : df = natRecZeroEq
    · subst h1
      cases ls with
      | nil => cases len
      | cons l rest =>
        cases rest with
        | cons _ _ => cases len
        | nil =>
          have hl : l.WF U := wfls l List.mem_cons_self
          have hsL : stripExpr Γ' (natRecZeroEq.lhs.instL [l]) = natRecZeroEq.lhs.instL [l] := by
            rw [stripExpr_closed (cl.instL _)]; unfold natRecZeroEq; rfl
          have hsT : stripExpr Γ' (natRecZeroEq.type.instL [l]) = natRecZeroEq.type.instL [l] := by
            rw [stripExpr_closed (ct.instL _)]; unfold natRecZeroEq; rfl
          have heL : ∀ σ, esubst σ (natRecZeroEq.lhs.instL [l]) = natRecZeroEq.lhs.instL [l] :=
            fun σ => closedN_esubst_zero (cl.instL _) σ
          have heR : ∀ σ, esubst σ (natRecZeroEq.rhs.instL [l]) = natRecZeroEq.rhs.instL [l] :=
            fun σ => closedN_esubst_zero (cr.instL _) σ
          have heT : ∀ σ, esubst σ (natRecZeroEq.type.instL [l]) = natRecZeroEq.type.instL [l] :=
            fun σ => closedN_esubst_zero (ct.instL _) σ
          refine ⟨fun hM hA hmem => ?_,
                  by intro _ _ _ hA hta _ _ _; rw [hsT] at hA; rw [heT, heT]; exact GenLR.tyDefEq_natRecZeroEqType hl hA hta⟩
          rw [hsL] at hM; rw [hsT] at hA
          refine ⟨fun _ => ?_, fun _ => ?_⟩
          · rw [heL, heL, heR, heR, heT]
            exact ⟨GenLR.defEq_natRecZeroEq true true hl hM hA hmem,
                   GenLR.defEq_natRecZeroEq false false hl hM hA hmem⟩
          · rw [heL, heR, heT]
            exact GenLR.defEq_natRecZeroEq true false hl hM hA hmem
    · by_cases h2 : df = natRecSuccEq
      · subst h2
        cases ls with
        | nil => cases len
        | cons l rest =>
          cases rest with
          | cons _ _ => cases len
          | nil =>
            have hl : l.WF U := wfls l List.mem_cons_self
            have hsL : stripExpr Γ' (natRecSuccEq.lhs.instL [l]) = natRecSuccEq.lhs.instL [l] := by
              rw [stripExpr_closed (cl.instL _)]; unfold natRecSuccEq; rfl
            have hsT : stripExpr Γ' (natRecSuccEq.type.instL [l]) = natRecSuccEq.type.instL [l] := by
              rw [stripExpr_closed (ct.instL _)]; unfold natRecSuccEq; rfl
            have heL : ∀ σ, esubst σ (natRecSuccEq.lhs.instL [l]) = natRecSuccEq.lhs.instL [l] :=
              fun σ => closedN_esubst_zero (cl.instL _) σ
            have heR : ∀ σ, esubst σ (natRecSuccEq.rhs.instL [l]) = natRecSuccEq.rhs.instL [l] :=
              fun σ => closedN_esubst_zero (cr.instL _) σ
            have heT : ∀ σ, esubst σ (natRecSuccEq.type.instL [l]) = natRecSuccEq.type.instL [l] :=
              fun σ => closedN_esubst_zero (ct.instL _) σ
            refine ⟨fun hM hA hmem => ?_,
                    by intro _ _ _ hA hta _ _ _; rw [hsT] at hA; rw [heT, heT]; exact GenLR.tyDefEq_natRecSuccEqType hl hA hta⟩
            rw [hsL] at hM; rw [hsT] at hA
            refine ⟨fun _ => ?_, fun _ => ?_⟩
            · rw [heL, heL, heR, heR, heT]
              exact ⟨GenLR.defEq_natRecSuccEq true true hl hM hA hmem,
                     GenLR.defEq_natRecSuccEq false false hl hM hA hmem⟩
            · rw [heL, heR, heT]
              exact GenLR.defEq_natRecSuccEq true false hl hM hA hmem
      · exact hExtra law hok hlw hrw htw wfls len h1 h2

end

/-! ## 7. Compatibility aliases for `NatShapeModel` and Real Instantiation #1 (`natTheory`) -/

abbrev LogRel (t : Theory) (U : Nat) (Γ₀ : List LocalDecl) (n : Nat) :=
  GenLogRel t false U Γ₀ n

abbrev LR0 (t : Theory) [NatShapeModel t] (U : Nat) (Γ₀ : List LocalDecl) : LogRel t U Γ₀ 0 :=
  GenLR0 t false U Γ₀

abbrev LRS {t : Theory} [hMod : NatShapeModel t] {U n : Nat} {Γ₀ : List LocalDecl}
    (IH : LogRel t U Γ₀ n) : LogRel t U Γ₀ (n + 1) :=
  GenLRS hMod.closed IH

abbrev LR (t : Theory) [hMod : NatShapeModel t] (U : Nat) (Γ₀ : List LocalDecl) {n : Nat} :
    LogRel t U Γ₀ n :=
  GenLR t false hMod.closed U Γ₀

abbrev LR.Subst1 (t : Theory) [NatShapeModel t] (U : Nat) (Γ₀ : List LocalDecl)
    (x x' A₀ A A' : Expr) (ρ : Valuation) : Prop :=
  GenLR.Subst1 NatConstFull false t U Γ₀ x x' A₀ A A' ρ

abbrev LR.SubstWF (t : Theory) [NatShapeModel t] (U : Nat) (Γ₀ : List LocalDecl) :=
  GenLR.SubstWF NatConstFull false t U Γ₀

abbrev LR.Adequate (t : Theory) [NatShapeModel t] (U : Nat) (Γ₀ Γ : List LocalDecl)
    (ρ : Valuation) (M N A : Expr) {n : Nat} (m a : WShape n) : Prop :=
  GenLR.Adequate NatConstFull false t U Γ₀ Γ ρ M N A m a

abbrev LR.AdequateTy (t : Theory) [NatShapeModel t] (U : Nat) (Γ₀ Γ : List LocalDecl)
    (A : Expr) : Prop :=
  GenLR.AdequateTy NatConstFull false t U Γ₀ Γ A

abbrev LR.DerAdequate (t : Theory) [NatShapeModel t] (U : Nat) (Γ₀ Γ : List LocalDecl)
    (M N A : Expr) : Prop :=
  GenLR.DerAdequate NatConstFull false t U Γ₀ Γ M N A

section
variable {t : Theory} [hMod : NatShapeModel t]

theorem LR.adequateTy_of_sort {U : Nat} {Γ₀ Γ : List LocalDecl} {A A' : Expr} {u : VLevel}
    (HA : Der t U Γ A A' (.sort u))
    (ihA : ∀ {ρ n} {m a : WShape n},
      LE_InterpWith NatConstFull ρ m.T (stripExpr Γ A) →
      LE_InterpWith NatConstFull ρ a.T (stripExpr Γ (.sort u)) →
      m.HasType a → LR.Adequate t U Γ₀ Γ ρ A A' (.sort u) m a) :
    LR.AdequateTy t U Γ₀ Γ A :=
  GenLR.adequateTy_of_sort HA ihA

theorem LR.adequacy_sub {s : Theory} (hgrow : Grows s t)
    {U : Nat} {Γ₀ Γ : List LocalDecl} {M N A : Expr}
    (hConst : ∀ {c ci ls₁},
      s.visible.lookup c = some ci →
      constAllowed .safe ci →
      (∀ l ∈ ls₁, l.WF U) →
      ls₁.length = ci.uvars →
      c ≠ natName → c ≠ natZeroName → c ≠ natSuccName → c ≠ natRecName →
      LR.AdequateTy t U Γ₀ [] (ci.type.instL ls₁))
    (hExtra : ∀ {Γ' df ls},
      s.equations df →
      eqAllowed .safe df →
      df.lhs.LevelWF df.uvars →
      df.rhs.LevelWF df.uvars →
      df.type.LevelWF df.uvars →
      (∀ l ∈ ls, l.WF U) →
      ls.length = df.uvars →
      df ≠ natRecZeroEq →
      df ≠ natRecSuccEq →
      LR.DerAdequate t U Γ₀ Γ' (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls))
    (H : Derives s U .safe Γ M N A) :
    LR.DerAdequate t U Γ₀ Γ M N A :=
  GenLR.adequacy_sub_nat (Const := NatConstFull) (quotOn := false) (t := t) hgrow
    (fun {Γ' c ci ls₁ ls₂} hit hsafe _ wfls₁ _ len _ hc1 hc2 hc3 hc4 =>
      GenLR.derAdequate_const_bot
        ((hMod.closed.type_closed (hgrow.visible.lookup hit)).instL ls₁)
        (fun {m} hm => by
          cases hm with
          | natConst _ => exact absurd rfl hc1
          | natZero _ => exact absurd rfl hc2
          | natSucc _ _ _ => exact absurd rfl hc3
          | natRec _ _ _ _ => exact absurd rfl hc4)
        (hConst hit hsafe wfls₁ len hc1 hc2 hc3 hc4))
    hExtra
    (fun {tn _ _ _ _ _ _ _ _ _ _ m ls} hl hm => by
      obtain ⟨h1, h2, h3, h4⟩ := hMod.single_ctor_nonNat (hgrow.visible.lookup hl)
      cases hm with
      | natConst _ => exact absurd rfl h1
      | natZero _ => exact absurd rfl h2
      | natSucc _ _ _ => exact absurd rfl h3
      | natRec _ _ _ _ => exact absurd rfl h4)
    H

theorem LR.SubstWF.id {U : Nat}
    (had : ∀ {Γ₀ Γ M N A}, Der t U Γ M N A → LR.DerAdequate t U Γ₀ Γ M N A)
    {Γ : List LocalDecl} (hctx : SafeCtx t U Γ) :
    LR.SubstWF t U Γ Subst.id Subst.id Γ Valuation.nil :=
  GenLR.SubstWF.id had hctx

theorem LR.sort_inv {U : Nat}
    (had : ∀ {Γ₀ Γ M N A}, Der t U Γ M N A → LR.DerAdequate t U Γ₀ Γ M N A)
    {Γ : List LocalDecl} {l m : VLevel}
    (hctx : SafeCtx t U Γ) (p : Path t U Γ (.sort l) (.sort m)) : l ≈ m :=
  GenLR.sort_inv had hctx p

theorem LR.forallE_inv {U : Nat}
    (had : ∀ {Γ₀ Γ M N A}, Der t U Γ M N A → LR.DerAdequate t U Γ₀ Γ M N A)
    {Γ : List LocalDecl} {A B C D : Expr}
    (hctx : SafeCtx t U Γ) (p : Path t U Γ (.forallE A B) (.forallE C D)) :
    Path t U Γ A C ∧ Path t U (.cdecl A :: Γ) B D :=
  GenLR.forallE_inv had hctx p

theorem LR.sort_forallE_false {U : Nat}
    (had : ∀ {Γ₀ Γ M N A}, Der t U Γ M N A → LR.DerAdequate t U Γ₀ Γ M N A)
    {Γ : List LocalDecl} {l : VLevel} {A B : Expr}
    (hctx : SafeCtx t U Γ) : ¬ Path t U Γ (.sort l) (.forallE A B) :=
  GenLR.sort_forallE_false had hctx

end

instance natTheory_shapeModel : NatShapeModel natTheory where
  revision := rfl
  grows_nat := Grows.refl natTheory
  closed := natTheory_closed
  no_delta _ _ h := natTheory_no_delta h
  validity h hctx := natValidity h hctx.toNatCtx
  subst_self h S := NatWeakHead.Derives.subst_self h S.toNat
  le_sound h _ hfits := LE_Interp.sound h hfits

theorem natTheory_adequacy {U : Nat} {Γ₀ Γ : List LocalDecl} {M N A : Expr}
    (H : Derives natTheory U .safe Γ M N A) :
    LR.DerAdequate natTheory U Γ₀ Γ M N A :=
  LR.adequacy_sub (t := natTheory) (Grows.refl natTheory)
    (fun hit _ _ _ hc1 hc2 hc3 hc4 => by
      rcases natTheory_visible_lookup hit with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd rfl hc1
      · exact absurd rfl hc2
      · exact absurd rfl hc3
      · exact absurd rfl hc4)
    (fun law _ _ _ _ _ _ h1 h2 => by
      rcases natTheory_equations_iff.1 law with rfl | rfl
      · exact absurd rfl h1
      · exact absurd rfl h2)
    H

theorem natTheory_sort_inv {U : Nat} {Γ : List LocalDecl} {l m : VLevel}
    (hctx : NatCtx U Γ) (p : TypePath natTheory U .safe Γ (.sort l) (.sort m)) : l ≈ m :=
  LR.sort_inv (t := natTheory) natTheory_adequacy (SafeCtx.ofNatCtx hctx) p

theorem natTheory_forallE_inv {U : Nat} {Γ : List LocalDecl} {A B C D : Expr}
    (hctx : NatCtx U Γ) (p : TypePath natTheory U .safe Γ (.forallE A B) (.forallE C D)) :
    TypePath natTheory U .safe Γ A C ∧ TypePath natTheory U .safe (.cdecl A :: Γ) B D :=
  LR.forallE_inv (t := natTheory) natTheory_adequacy (SafeCtx.ofNatCtx hctx) p

theorem natTheory_sort_forallE_false {U : Nat} {Γ : List LocalDecl} {l : VLevel} {A B : Expr}
    (hctx : NatCtx U Γ) : ¬ TypePath natTheory U .safe Γ (.sort l) (.forallE A B) :=
  LR.sort_forallE_false (t := natTheory) natTheory_adequacy (SafeCtx.ofNatCtx hctx)

end Mettapedia.Languages.Lean.Spec.ShapeLogRelCore
