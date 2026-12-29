module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadAction

/-!
# Transporting local bindings, projections and arities

A hidden arity can be exposed by conversion. In this case the
translated telescope must still satisfy both its term and universe
bounds, even if the stored signature itself was left unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Derives)
open InversionTransfer (mapCtx)
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace HeadAction

namespace Action

variable {φ : Expr → Expr} {v A T : Expr} {i U : Nat} {Γ : List LocalDecl}
    (op : Action φ)
include op

theorem lift (x : Expr) : φ x.lift = (φ x).lift := op.shift x 1 0

theorem local_type (atVar : LocalTyLookup Γ i A) : LocalTyLookup (mapCtx φ Γ) i (φ A) := by
  induction atVar with
  | zeroC => rw [op.lift]; exact .zeroC
  | zeroL => rw [op.lift]; exact .zeroL
  | succ _ prior => rw [op.lift]; exact .succ prior

theorem local_value (atVar : LocalValLookup Γ i v A) : LocalValLookup (mapCtx φ Γ) i (φ v) (φ A) := by
  induction atVar with
  | zero => rw [op.lift,op.lift]; exact .zero
  | succ _ prior => rw [op.lift,op.lift]; exact .succ prior

theorem products (xs : List Expr) (B : Expr) :
    φ (.forallTel xs B) = .forallTel (xs.map φ) (φ B) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [Expr.forallTel_cons,op.pi,ih]; rfl

theorem arity {k : Nat} {xs : List Expr} {l : VLevel}
    (fixed : φ T = T) (shape : T.ArityForm U k xs l) :
    T.ArityForm U k (xs.map φ) l := by
  refine ⟨(List.length_map ..).trans shape.length,?_⟩
  rcases shape.form with literal | ⟨hidden,closed,wf⟩
  · left
    rw [← fixed,literal,op.products,op.sort]
  · right
    rw [← op.sort l,← op.products]
    exact ⟨hidden,op.closed closed,op.valid wf⟩

theorem applications (fn : Expr) (xs : List Expr) :
    φ (fn.appN xs) = (φ fn).appN (xs.map φ) :=
  Expr.appN_hom φ op.app fn xs

theorem slot (xs : List Expr) (k : Nat) :
    (xs.map φ).getD k (.sort .zero) = φ (xs.getD k (.sort .zero)) :=
  getD_map_fix _ xs _ (op.sort .zero) k

theorem projected (c : Name) (params : List Expr) (k : Nat) (x : Expr) :
    (params ++ (List.range k).map (fun i => Expr.proj c i x)).map φ =
      params.map φ ++ (List.range k).map (fun i => Expr.proj c i (φ x)) :=
  projArgs_map _ c params k x (fun j => op.project c j x)

end Action

variable {t : Theory} {U : Nat} {x y A : Expr}

theorem outside (closed : EnvClosed t.visible t.equations) (Γ : List LocalDecl)
    (typed : Derives t U .safe [] x y A) : Derives t U .safe Γ x y A := by
  obtain ⟨a,b,c⟩ := TypedDefEq.closedN closed (typed.forget (fun _ => closed)) trivial
  induction Γ with
  | nil => exact typed
  | cons head _ ih =>
    simpa only [Expr.lift,a.liftN_eq (Nat.zero_le _),b.liftN_eq (Nat.zero_le _),
      c.liftN_eq (Nat.zero_le _)] using ih.weak closed head

end HeadAction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
