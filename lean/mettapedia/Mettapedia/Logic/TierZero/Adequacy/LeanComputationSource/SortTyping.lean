module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortComponents
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortNeutral
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingSaturation

/-!
# Universe uniqueness without typed product inversion

Two types assigned to the same term agree on every finite test.
The application case tests their products at the actual argument
and the binder case extends the given valuation. This proves
uniqueness of the level assigned to any type without converting
the domains or codomains of two products in the syntax.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace SortObservation

open ProjectionShapes (Constant)
open NatWeakHead
open LE_InterpWith (FitsWith)
open Revision (Theory)
open ShapeLogRelCore (SafeCtx)

variable {C : Constant} {t : Theory} {Γ : List LocalDecl} {U : Nat}
  {ρ : Valuation} {σ τ : Subst} {m i d : TShape} {x y z A B A' B' : Expr}
open TypeGeneration (Generation Compatible SortsUnique Path SortsApart)
open ReadbackTerms (Entered)
open EliminationInversion (toSpecPath)
open InertShapeInversion (InertCtx)
variable {P : Name → Prop} {l k : VLevel}

theorem safe (ctx : InertCtx t U Γ) : SafeCtx t U Γ := by
  induction ctx with
  | nil => exact .nil
  | cdecl _ h ih => exact .cdecl ih h
  | ldecl _ ht hv ih => exact .ldecl ih ht hv

def Agreement (C : Constant) (t : Theory) (U : Nat) (P : Name → Prop)
    (Γ : List LocalDecl) (A B : Expr) :=
  ∀ ⦃ρ⦄, Entered .introduced U P t .safe Γ → FitsWith C Γ ρ →
    Compares C ρ (stripExpr Γ A) (stripExpr Γ B)

theorem Agreement.trans (first : Agreement C t U P Γ x y) (next : Agreement C t U P Γ y z) :
    Agreement C t U P Γ x z :=
  fun _ ctx fit => (first ctx fit).trans (next ctx fit)

theorem Agreement.sorts (h : Agreement C t U P Γ (.sort l) (.sort k))
    (ctx : Entered .introduced U P t .safe Γ) (fit : FitsWith C Γ Valuation.nil) : l ≈ k := by
  have seen : LE_InterpWith C Valuation.nil (TShape.sort (vlevelNonZero l)) (stripExpr Γ (.sort l)) :=
    .sort (TShape.le_refl _)
  have both := ((h ctx fit).1 seen).2 (Paired.identity _)
  exact (Related.sort.mp both).extract .sort .sort

theorem Agreement.product (constants : Supports C) (dom : Revision.Derives t U .safe Γ A A (.sort l))
    (body : Agreement C t U P (.cdecl A :: Γ) B B') :
    Agreement C t U P Γ (.forallE A B) (.forallE A B') := by
  intro ρ ctx fit
  rw [stripExpr_forallE,stripExpr_forallE]
  exact ⟨Examines.product constants (fun _ _ d i => (body (.formed ctx dom) (fit.cdecl d i)).1),
    Examines.product constants (fun _ _ d i => (body (.formed ctx dom) (fit.cdecl d i)).2)⟩

variable (model : Sound C t)
include model

theorem Sound.disjoint : SortsApart t U :=
  fun {_ _ _ _} ctx => model.apart (safe ctx)

variable (ok : Generation t .safe)
include ok

theorem Sound.agreement (p : Path t U .safe Γ x y) : Agreement C t U P Γ x y :=
  fun _ ctx fit => model.compares (safe (UniverseObservation.entered ok ctx)) (toSpecPath p) fit

theorem Agreement.apply (first : Revision.Derives t U .safe Γ x x A) (second : Revision.Derives t U .safe Γ x x A')
    (products : Agreement C t U P Γ (.forallE A B) (.forallE A' B')) :
    Agreement C t U P Γ (B.inst x) (B'.inst x) := by
  intro ρ ctx fit
  have inner := safe (UniverseObservation.entered ok ctx)
  have both := products ctx fit
  rw [stripExpr_forallE,stripExpr_forallE] at both
  rw [stripExpr_inst_cdecl Γ A B,stripExpr_inst_cdecl Γ A' B']
  exact ⟨both.1.instantiate model (model.sound_ctx inner first fit).2,
    both.2.instantiate model (model.sound_ctx inner second fit).2⟩

theorem Agreement.define (arg : Revision.Derives t U .safe Γ x x A)
    (inside : Agreement C t U P (.ldecl A x :: Γ) B B') :
    Agreement C t U P Γ (B.inst x) (B'.inst x) := by
  intro ρ ctx fit
  have inner := safe (UniverseObservation.entered ok ctx)
  rw [← stripExpr_inst_ldecl Γ A,← stripExpr_inst_ldecl Γ A]
  exact inside (.defined ctx arg) (fit.ldecl (model.sound_ctx inner arg fit).2)

theorem Sound.compatible : Compatible t U .safe P (Agreement C t U P) where
  path _ _ _ h := model.agreement ok h
  move _ _ _ _ _ _ l r h := (model.agreement ok l.symm).trans (h.trans (model.agreement ok r))
  sorts _ _ _ ctx h := h.sorts ctx (model.fits (safe (UniverseObservation.entered ok ctx)))
  apply _ _ _ _ _ _ _ first second h := h.apply model ok first second
  bind _ _ _ _ _ _ dom h := h.product model.constants_ok dom
  letE _ _ _ _ _ _ arg h := h.define model ok arg
  field _ _ _ _ _ _ _ _ _ first := (first.inactive model.inactive).elim

theorem Sound.same_subject (ctx : Entered .introduced U P t .safe Γ)
    (left : Revision.Derives t U .safe Γ x x A) (right : Revision.Derives t U .safe Γ x x B) :
    Agreement C t U P Γ A B :=
  ok.classify (model.compatible ok) ctx left right

theorem Sound.unique : SortsUnique t U .safe P := by
  intro Γ x l k ctx first second
  exact (model.same_subject ok ctx first second).sorts ctx
    (model.fits (safe (UniverseObservation.entered ok ctx)))

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
