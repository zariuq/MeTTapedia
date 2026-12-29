module

public import Mettapedia.Languages.Lean.Spec.TelescopeMovement
public import Mettapedia.Languages.Lean.Spec.Versions.Eta

/-!
# Opening a revised equation at its own binders

Suppose both bodies already have the asserted result type in the
open context, as for the two sides of a checked recursor rule.
Then comparing their closed abstractions and comparing their open
bodies are equivalent. At every binder the observation is made
at its fresh variable. No product inversion is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)

namespace TelescopeEquation

open Revision (Derives familyJ)
open Expr (lamTel forallTel)
open _root_.Lean (DefinitionSafety)

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {x y T A : Expr}
    {xs base : List Expr}
    (closed : EnvClosed t.visible t.equations)
include closed

theorem fresh (body : Derives t U s (.cdecl A :: Γ) x x T) :
    Derives t U s (.cdecl A :: Γ) (.app (Expr.lam A x).lift (.bvar 0)) x T := by
  have move : LiftCtx 1 1 (.cdecl A :: Γ) (.cdecl A.lift :: .cdecl A :: Γ) :=
    LiftCtx.succ (d := .cdecl A) LiftCtx.one
  have beta := Derives.beta (body.weakN closed move) (.bvar .zeroC)
  rwa [Expr.inst_self_lift x 0,Expr.inst_self_lift T 0] at beta

theorem open_one (left : Derives t U s (.cdecl A :: Γ) x x T)
    (right : Derives t U s (.cdecl A :: Γ) y y T)
    (eq : Derives t U s Γ (.lam A x) (.lam A y) (.forallE A T)) :
    Derives t U s (.cdecl A :: Γ) x y T :=
  (fresh closed left).symm.trans ((eq.atFresh closed).trans (fresh closed right))

theorem abstraction (domains : (familyJ t s).TelWF U base xs)
    (left : familyJ t s U (xs.reverse ++ base) x x T)
    (right : familyJ t s U (xs.reverse ++ base) y y T) :
    familyJ t s U base (lamTel xs x) (lamTel xs y) (forallTel xs T) ↔
      familyJ t s U (xs.reverse ++ base) x y T := by
  refine ⟨?_,TelescopeMovement.abstract_terms domains⟩
  intro held
  induction xs generalizing base with
  | nil => exact held
  | cons A xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at left right ⊢
    obtain ⟨_,rest⟩ := domains
    have l := TelescopeMovement.abstract_terms rest left
    have r := TelescopeMovement.abstract_terms rest right
    rw [Expr.lamTel_cons,Expr.lamTel_cons,Expr.forallTel_cons] at held
    exact ih rest left right (open_one closed l r held)

theorem apply_one (left : Derives t U s (.cdecl A :: Γ) x x T)
    (right : Derives t U s (.cdecl A :: Γ) y y T)
    (eq : Derives t U s Γ (.lam A x) (.lam A y) (.forallE A T))
    {a : Expr} (actual : Derives t U s Γ a a A) :
    Derives t U s Γ (x.inst a) (y.inst a) (T.inst a) :=
  (open_one closed left right eq).inst_cdecl closed actual

end TelescopeEquation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
