module

public import Mettapedia.Languages.Lean.Spec.ShapeLogRelCore

/-!
# Finite-shape logical relation and conversion inversion for `natTheory`

Instantiates the shared pure-`Spec` Coquand–Huber finite-shape logical relation
`ShapeLogRelCore` at `natTheory` (`ShapeLogRelCore.natTheory_shapeModel`), preserving
all existing public theorem and helper names for downstream `Spec` and adequacy modules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.NatShapeLogRel

open Mettapedia.Languages.Lean.Spec.NatWeakHead
open Mettapedia.Languages.Lean.Spec.NatShapeLattice
open Revision (Theory Derives)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)

/-! ## 1. `natTheory` shorthands and structural helper re-exports -/

abbrev Der (U : Nat) (Γ : List LocalDecl) (e₁ e₂ T : Expr) : Prop :=
  ShapeLogRelCore.Der natTheory U Γ e₁ e₂ T

abbrev Path (U : Nat) (Γ : List LocalDecl) (A B : Expr) : Prop :=
  ShapeLogRelCore.Path natTheory U Γ A B

theorem Der.left {U : Nat} {Γ : List LocalDecl} {e₁ e₂ T : Expr}
    (h : Der U Γ e₁ e₂ T) : Der U Γ e₁ e₁ T :=
  ShapeLogRelCore.Der.left h

theorem Der.right {U : Nat} {Γ : List LocalDecl} {e₁ e₂ T : Expr}
    (h : Der U Γ e₁ e₂ T) : Der U Γ e₂ e₂ T :=
  ShapeLogRelCore.Der.right h

theorem NatWHRedS.determ_l {Γ : List LocalDecl} {e e₁ e₂ : Expr}
    (h₁ : NatWHRedS Γ e e₁) (h₂ : NatWHRedS Γ e e₂) (hnf : NatWHNF Γ e₂) :
    NatWHRedS Γ e₁ e₂ :=
  ShapeLogRelCore.NatWHRedS.determ_l h₁ h₂ hnf

theorem WShape.HasDom.isType {n : Nat} {f : WShapeFun n} {a : WShape n}
    (hd : WShape.HasDom f a) : a.HasType WShape.type :=
  ShapeLogRelCore.WShape.HasDom.isType hd

theorem WShape.HasDom.elim {n : Nat} {f : WShapeFun n} {a : WShape n}
    (hd : WShape.HasDom f a) (x : WShape n) :
    ∃ x' : WShape n, x' ≤ x ∧ x'.HasType a ∧ f.app x ≤ f.app x' :=
  ShapeLogRelCore.WShape.HasDom.elim hd x

theorem WShape.HasDom.elim_T {n : Nat} {f : WShapeFun n} {a : WShape n}
    (hd : WShape.HasDom f a) (t : TShape) :
    ∃ x' : WShape n, x'.T ≤ t ∧ x'.HasType a ∧ TShape.app (WShape.lam' f).T t ≤ (f.app x').T :=
  ShapeLogRelCore.WShape.HasDom.elim_T hd t

theorem WShape.HasTypePi.app {n : Nat} {f : WShapeFun n} {a : WShape n} {r : Bool}
    (hp : WShape.HasTypePi f a r) (x : WShape n) : (f.app x).HasType (WShape.sort r) :=
  ShapeLogRelCore.WShape.HasTypePi.app hp x

theorem WShape.HasTypePi.isType_dom {n : Nat} {f : WShapeFun n} {a : WShape n} {r : Bool}
    (hp : WShape.HasTypePi f a r) : a.HasType WShape.type :=
  ShapeLogRelCore.WShape.HasTypePi.isType_dom hp

theorem WShape.HasTypeLam.app {n : Nat} {g f : WShapeFun n} {a : WShape n}
    (hl : WShape.HasTypeLam g a f) (x : WShape n) : (g.app x).HasType (f.app x) :=
  ShapeLogRelCore.WShape.HasTypeLam.app hl x

theorem WShape.sort_le_iff {n : Nat} {r : Bool} {y : WShape n} :
    WShape.sort r ≤ y ↔ y = WShape.sort r :=
  ShapeLogRelCore.WShape.sort_le_iff

theorem WShape.le_sort_iff {n : Nat} {r : Bool} {x : WShape n} :
    x ≤ WShape.sort r ↔ x = WShape.bot ∨ x = WShape.sort r :=
  ShapeLogRelCore.WShape.le_sort_iff

theorem WShape.nat_le_iff {n : Nat} {y : WShape n} :
    WShape.nat ≤ y ↔ y = WShape.nat :=
  ShapeLogRelCore.WShape.nat_le_iff

theorem WShape.le_nat_iff {n : Nat} {x : WShape n} :
    x ≤ WShape.nat ↔ x = WShape.bot ∨ x = WShape.nat :=
  ShapeLogRelCore.WShape.le_nat_iff

theorem WShape.zero_le_iff {n : Nat} {y : WShape (n + 1)} :
    WShape.zero ≤ y ↔ y = WShape.zero :=
  ShapeLogRelCore.WShape.zero_le_iff

theorem WShape.succ_le_iff {n : Nat} {k : WShape n} {y : WShape (n + 1)} :
    WShape.succ k ≤ y ↔ ∃ k' : WShape n, k ≤ k' ∧ y = WShape.succ k' :=
  ShapeLogRelCore.WShape.succ_le_iff

theorem WShape.forallE_le_iff {n : Nat} {a : WShape n} {f : WShapeFun n} {y : WShape (n + 1)} :
    WShape.forallE a f ≤ y ↔ ∃ a' f', a ≤ a' ∧ f ≤ f' ∧ y = WShape.forallE a' f' :=
  ShapeLogRelCore.WShape.forallE_le_iff

theorem WShape.le_forallE_iff {n : Nat} {a : WShape n} {f : WShapeFun n} {x : WShape (n + 1)} :
    x ≤ WShape.forallE a f ↔ x = WShape.bot ∨ ∃ a' f', a' ≤ a ∧ f' ≤ f ∧ x = WShape.forallE a' f' :=
  ShapeLogRelCore.WShape.le_forallE_iff

theorem WShape.lam_le_iff {n : Nat} {g : WShapeFun n} {hnz : ShapeFun.NonZero g.1}
    {y : WShape (n + 1)} :
    WShape.lam g hnz ≤ y ↔ ∃ g' hnz', g ≤ g' ∧ y = WShape.lam g' hnz' :=
  ShapeLogRelCore.WShape.lam_le_iff

theorem WShape.HasType.forallE_sort {n : Nat} {a : WShape n} {f : WShapeFun n} {r : Bool} :
    (WShape.forallE a f).HasType (WShape.sort r) ↔ WShape.HasTypePi f a r :=
  ShapeLogRelCore.WShape.HasType.forallE_sort

theorem WShape.HasType.lam_forallE {n : Nat} {g f : WShapeFun n} {hnz : ShapeFun.NonZero g.1}
    {a : WShape n} :
    (WShape.lam g hnz).HasType (WShape.forallE a f) ↔ WShape.HasTypeLam g a f :=
  ShapeLogRelCore.WShape.HasType.lam_forallE

theorem WShape.HasType.forallE_inv {n : Nat} {m : WShape (n + 1)} {a : WShape n} {f : WShapeFun n}
    (ht : m.HasType (WShape.forallE a f)) :
    m = WShape.bot ∨ ∃ g hnz, m = WShape.lam g hnz ∧ WShape.HasTypeLam g a f :=
  ShapeLogRelCore.WShape.HasType.forallE_inv ht

theorem WShape.HasType.sort_type {n : Nat} {r : Bool} :
    (WShape.sort (n := n) r).HasType WShape.type :=
  ShapeLogRelCore.WShape.HasType.sort_type

theorem WShape.HasType.nat_type {n : Nat} :
    (WShape.nat (n := n)).HasType WShape.type :=
  ShapeLogRelCore.WShape.HasType.nat_type

theorem WShape.HasType.bot_sort {n : Nat} {r : Bool} :
    (WShape.bot (n := n)).HasType (WShape.sort r) :=
  ShapeLogRelCore.WShape.HasType.bot_sort

theorem WShape.HasType.zero_nat {n : Nat} :
    (WShape.zero (n := n)).HasType WShape.nat :=
  ShapeLogRelCore.WShape.HasType.zero_nat

theorem WShape.HasType.succ_nat {n : Nat} {k : WShape n} :
    (WShape.succ k).HasType WShape.nat ↔ k.HasType WShape.nat :=
  ShapeLogRelCore.WShape.HasType.succ_nat

theorem WShape.HasType.type_cases0 {a : WShape 0} (ha : a.HasType WShape.type) :
    a = WShape.bot ∨ (∃ r, a = WShape.sort r) ∨ a = WShape.nat :=
  ShapeLogRelCore.WShape.HasType.type_cases0 ha

theorem WShape.HasType.type_casesS {n : Nat} {a : WShape (n + 1)} (ha : a.HasType WShape.type) :
    a = WShape.bot ∨ (∃ r, a = WShape.sort r) ∨ a = WShape.nat ∨
      ∃ d f, a = WShape.forallE d f ∧ WShape.HasTypePi f d true :=
  ShapeLogRelCore.WShape.HasType.type_casesS ha

theorem WShape.bot_join {n : Nat} {x : WShape n} (hc : WShape.bot.Compat x) :
    WShape.bot.join x hc = x :=
  ShapeLogRelCore.WShape.bot_join hc

theorem WShape.join_bot {n : Nat} {x : WShape n} (hc : x.Compat WShape.bot) :
    x.join WShape.bot hc = x :=
  ShapeLogRelCore.WShape.join_bot hc

theorem WShape.forallE_join_forallE {n : Nat} {a₁ a₂ : WShape n} {f₁ f₂ : WShapeFun n}
    (hc : (WShape.forallE a₁ f₁).Compat (WShape.forallE a₂ f₂)) :
    (WShape.forallE a₁ f₁).join (WShape.forallE a₂ f₂) hc =
      WShape.forallE (a₁.join a₂ (Eq.mp (Bool.and_eq_true _ _) hc).1)
        (f₁.join f₂ (Eq.mp (Bool.and_eq_true _ _) hc).2) :=
  ShapeLogRelCore.WShape.forallE_join_forallE hc

theorem WShape.sort_compat_sort {n : Nat} {r₁ r₂ : Bool} :
    (WShape.sort (n := n) r₁).Compat (WShape.sort r₂) ↔ r₁ = r₂ :=
  ShapeLogRelCore.WShape.sort_compat_sort

theorem WShape.sort_join_sort {n : Nat} {r : Bool}
    (hc : (WShape.sort (n := n) r).Compat (WShape.sort r)) :
    (WShape.sort r).join (WShape.sort r) hc = WShape.sort r :=
  ShapeLogRelCore.WShape.sort_join_sort hc

theorem WShape.nat_join_nat {n : Nat}
    (hc : (WShape.nat (n := n)).Compat WShape.nat) :
    (WShape.nat (n := n)).join WShape.nat hc = WShape.nat :=
  ShapeLogRelCore.WShape.nat_join_nat hc

theorem WShapeFun.join_app_le {n : Nat} {f g : WShapeFun n} (hc : f.Compat g) (a : WShape n) :
    (f.app a).join (g.app a) (WShapeFun.app_compat hc a) ≤ (f.join g hc).app a :=
  ShapeLogRelCore.WShapeFun.join_app_le hc a

theorem WShapeFun.app_join_le_join {n : Nat} {f g : WShapeFun n} (hc : f.Compat g) (a : WShape n) :
    (f.join g hc).app a ≤ (f.app a).join (g.app a) (WShapeFun.app_compat hc a) :=
  ShapeLogRelCore.WShapeFun.app_join_le_join hc a

theorem WShape.zero_T_le_zero {n : Nat} : (WShape.zero (n := n)).T ≤ TShape.zero :=
  ShapeLogRelCore.WShape.zero_T_le_zero

theorem WShape.zero_le_zero_T {n : Nat} : TShape.zero ≤ (WShape.zero (n := n)).T :=
  ShapeLogRelCore.WShape.zero_le_zero_T

theorem LE_InterpGen.forallE_shape_cases0 {RecTy : VLevel → TShape → Prop} {ρ : Valuation}
    {B F : Expr} {a : WShape 0} (h : LE_InterpGen RecTy ρ a.T (.forallE B F)) :
    a = WShape.bot :=
  ShapeLogRelCore.LE_InterpGen.forallE_shape_cases0 h

theorem LE_InterpGen.forallE_shape_casesS {RecTy : VLevel → TShape → Prop} {ρ : Valuation}
    {B F : Expr} {k : Nat} {a : WShape (k + 1)}
    (h : LE_InterpGen RecTy ρ a.T (.forallE B F)) (ha : a.HasType WShape.type) :
    a = WShape.bot ∨ ∃ d f, a = WShape.forallE d f ∧ WShape.HasTypePi f d true :=
  ShapeLogRelCore.LE_InterpGen.forallE_shape_casesS h ha

/-! ## 2. Logical relation, adequacy, and inversion for `natTheory` via `ShapeLogRelCore` -/

abbrev SubstCongr (U : Nat) (Γ₀ : List LocalDecl) (σ σ' : Subst) (Γ : List LocalDecl) : Prop :=
  ShapeLogRelCore.SubstCongr natTheory U Γ₀ σ σ' Γ

abbrev LogRelBase := ShapeLogRelCore.LogRelBase

abbrev LogRel (U : Nat) (Γ₀ : List LocalDecl) (n : Nat) :=
  ShapeLogRelCore.LogRel natTheory U Γ₀ n

abbrev LR0 (U : Nat) (Γ₀ : List LocalDecl) : LogRel U Γ₀ 0 :=
  ShapeLogRelCore.LR0 natTheory U Γ₀

abbrev LRS {U n : Nat} {Γ₀ : List LocalDecl} (IH : LogRel U Γ₀ n) : LogRel U Γ₀ (n + 1) :=
  ShapeLogRelCore.LRS IH

abbrev LR (U : Nat) (Γ₀ : List LocalDecl) {n : Nat} : LogRel U Γ₀ n :=
  ShapeLogRelCore.LR natTheory U Γ₀

abbrev LR.Subst1 (U : Nat) (Γ₀ : List LocalDecl) (x x' A₀ A A' : Expr) (ρ : Valuation) : Prop :=
  ShapeLogRelCore.LR.Subst1 natTheory U Γ₀ x x' A₀ A A' ρ

abbrev LR.SubstWF (U : Nat) (Γ₀ : List LocalDecl) :=
  ShapeLogRelCore.LR.SubstWF natTheory U Γ₀

abbrev LR.Adequate (U : Nat) (Γ₀ Γ : List LocalDecl) (ρ : Valuation) (M N A : Expr)
    {n : Nat} (m a : WShape n) : Prop :=
  ShapeLogRelCore.LR.Adequate natTheory U Γ₀ Γ ρ M N A m a

abbrev LR.AdequateTy (U : Nat) (Γ₀ Γ : List LocalDecl) (A : Expr) : Prop :=
  ShapeLogRelCore.LR.AdequateTy natTheory U Γ₀ Γ A

abbrev LR.DerAdequate (U : Nat) (Γ₀ Γ : List LocalDecl) (M N A : Expr) : Prop :=
  ShapeLogRelCore.LR.DerAdequate natTheory U Γ₀ Γ M N A

abbrev PathNE (U : Nat) (Γ : List LocalDecl) :=
  ShapeLogRelCore.PathNE natTheory U Γ

/-- Fundamental adequacy theorem for `Revision.Derives natTheory U .safe`,
instantiated directly from `ShapeLogRelCore`. -/
theorem LR.adequacy {U : Nat} {Γ₀ Γ : List LocalDecl} {M N A : Expr}
    (H : Der U Γ M N A) : LR.DerAdequate U Γ₀ Γ M N A :=
  ShapeLogRelCore.natTheory_adequacy H

/-- The identity substitution is well-formed in `LR.SubstWF` for every `NatCtx U Γ`. -/
theorem LR.SubstWF.id {U : Nat} {Γ : List LocalDecl} (hctx : NatCtx U Γ) :
    LR.SubstWF U Γ Subst.id Subst.id Γ Valuation.nil :=
  ShapeLogRelCore.LR.SubstWF.id (t := natTheory) ShapeLogRelCore.natTheory_adequacy
    (ShapeLogRelCore.SafeCtx.ofNatCtx hctx)

/-- Sort inversion for `natTheory`: convertible sorts in any `NatCtx` have equivalent levels. -/
public theorem nat_sort_inv {U : Nat} {Γ : List LocalDecl} {l m : VLevel}
    (hctx : NatCtx U Γ) (p : Path U Γ (.sort l) (.sort m)) : l ≈ m :=
  ShapeLogRelCore.natTheory_sort_inv hctx p

/-- Product inversion for `natTheory`: convertible `forallE` types in any `NatCtx` have
convertible domains and codomains. -/
public theorem nat_forallE_inv {U : Nat} {Γ : List LocalDecl} {A B C D : Expr}
    (hctx : NatCtx U Γ) (p : Path U Γ (.forallE A B) (.forallE C D)) :
    Path U Γ A C ∧ Path U (.cdecl A :: Γ) B D :=
  ShapeLogRelCore.natTheory_forallE_inv hctx p

/-- Disjointness of sorts and products in `natTheory`. -/
public theorem nat_sort_forallE_false {U : Nat} {Γ : List LocalDecl} {l : VLevel} {A B : Expr}
    (hctx : NatCtx U Γ) : ¬ Path U Γ (.sort l) (.forallE A B) :=
  ShapeLogRelCore.natTheory_sort_forallE_false hctx

end Mettapedia.Languages.Lean.Spec.NatShapeLogRel
