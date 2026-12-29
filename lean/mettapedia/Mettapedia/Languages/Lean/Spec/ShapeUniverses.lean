module

public import Mettapedia.Languages.Lean.Spec.EqualityShapes

/-!
# Universe congruence of finite observations

The action on constants is the only premise about universe arguments.
The same structural proof covers the telescope used for a graph of
a recursor, including both levels of the equality eliminator.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open NatShapeLattice
open Lean4Lean (VLevel recName)
open _root_.Lean (Name)

namespace ProjectionShapes

def Respects (C : Constant) : Prop :=
  ∀ ⦃m c us vs⦄, List.Forall₂ (· ≈ ·) us vs → C m c us → C m c vs

variable {C : Constant} {m : TShape} {ρ : Valuation} {x y : Expr}

theorem Respects.action (levels : Respects C) (same : EqUpToLevels x y)
    (read : LE_InterpWith C ρ m x) : LE_InterpWith C ρ m y := by
  induction same generalizing m ρ with
  | bvar | lit => exact read
  | sort eq =>
    exact .sort (vlevelNonZero_congr eq ▸ LE_InterpWith.sort_le read)
  | const _ eq =>
    cases read with
    | bot low => exact .bot low
    | const h => exact .const (levels eq h)
  | app _ _ fn arg =>
    cases read with
    | bot low => exact .bot low
    | app f a le => exact .app (fn f) (arg a) le
  | lam _ _ dom body =>
    cases read with
    | bot low => exact .bot low
    | lam a b h le => exact .lam (dom a) b (fun v p => body (h v p)) le
  | forallE _ _ dom body =>
    cases read with
    | bot low => exact .bot low
    | forallE a b d h le => exact .forallE (dom a) (dom b) d (fun v p => body (h v p)) le
  | letE | proj => cases read with | bot low => exact .bot low

theorem Respects.observations (levels : Respects C) (same : EqUpToLevels x y) :
    LE_InterpWith C ρ m x ↔ LE_InterpWith C ρ m y :=
  ⟨levels.action same,levels.action same.symm⟩

theorem Respects.graph {n : Nat} {slot : Fin n} (levels : Respects C)
    (same : EqUpToLevels x y) (g : Graph C x slot m) : Graph C y slot m := by
  obtain ⟨f,t,le,tf,obs,result⟩ := g
  exact ⟨f,t,le,tf,levels.action same obs,result⟩

end ProjectionShapes

namespace EqualityShapes
open ProjectionShapes NatWeakHead
variable {C : Constant} {u u' v v' : VLevel}

theorem telescope_equiv (result : v ≈ v') (domain : u ≈ u') :
    EqUpToLevels (eqRecType.instL [v,u]) (eqRecType.instL [v',u']) := by
  have ty : EqUpToLevels (.const eqName [u]) (.const eqName [u']) :=
    .const _ (.cons domain .nil)
  have proof : EqUpToLevels (.const eqReflName [u]) (.const eqReflName [u']) :=
    .const _ (.cons domain .nil)
  exact .forallE (.sort domain) (.forallE (.bvar 0)
    (.forallE (.forallE (.bvar 1)
      (.forallE (.app (.app (.app ty (.bvar 2)) (.bvar 1)) (.bvar 0)) (.sort result)))
      (.forallE (.app (.app (.bvar 0) (.bvar 1)) (.app (.app proof (.bvar 2)) (.bvar 1)))
        (.forallE (.bvar 3) (.forallE (.app (.app (.app ty (.bvar 4)) (.bvar 3)) (.bvar 0))
          (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)))))))

theorem respects (levels : Respects C) : Respects (WithRec C) := by
  intro m c us vs same h
  cases h with
  | old ne h => exact .old ne (levels same h)
  | recursor g =>
    cases same with
    | cons v r =>
      cases r with
      | cons u done =>
        cases done
        exact .recursor (levels.graph (telescope_equiv v u) g)

theorem nat_respects : Respects naturals := by
  intro m c us vs same h
  cases h with
  | natConst le => cases same; exact .natConst le
  | natZero le => cases same; exact .natZero le
  | natSucc d a le => cases same; exact .natSucc d a le
  | natRec le has seen bounded =>
    cases same with
    | cons eq rest =>
      cases rest
      exact .natRec le has ((LE_Interp0.natRecType_congr eq).mp seen) bounded

theorem instantiated {ρ : Valuation} {m : TShape} :
    LE_InterpWith (WithRec naturals) ρ m (.const (recName eqName) [v,u]) ↔
      LE_InterpWith (WithRec naturals) ρ m
        (.const (recName eqName) [.max v .zero,.max u .zero]) := by
  apply (respects nat_respects).observations
  exact .const _ (.cons (VLevel.equiv_def.mpr (by intro; simp [VLevel.eval]))
    (.cons (VLevel.equiv_def.mpr (by intro; simp [VLevel.eval])) .nil))

end EqualityShapes

end Mettapedia.Languages.Lean.Spec
