module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalRecursion
public import Mettapedia.Languages.Lean.Spec.NatWeakHead

/-!
# Nonrecursive case analysis from the large natural recursor

A closed result type determines a constant motive. The successor
branch binds both a predecessor and a recursive value, using only
the predecessor. The result is a typed function in any context
and may be used in a larger theory without changing its type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open NatWeakHead
open NatLitArith (natE zeroE)
open NaturalRecursion (method callType initialType methodType)
open Lean4Lean (VLevel)

namespace NaturalCases

def motive (T : Expr) := Expr.lam natE T

def domain (T : Expr) := Expr.app (motive T) (.bvar 0)

def next (T b : Expr) := Expr.lam natE (.lam (domain T) b.lift)

def select (u : VLevel) (T z b : Expr) :=
  (Expr.const natRecName [u]).appN [motive T,z,next T b]

structure Cases (U : Nat) (u : VLevel) (T z b : Expr) : Prop where
  level : u.WF U
  closed : T.ClosedN 0
  kind : ∀ Γ, Revision.Derives natTheory U .safe Γ T T (.sort u)
  zero : ∀ Γ, Revision.Derives natTheory U .safe Γ z z T
  succ : ∀ Γ, Revision.Derives natTheory U .safe (.cdecl natE :: Γ) b b T

variable {t : Theory} {U : Nat} {u : VLevel} {T z b x y : Expr} {Γ : List LocalDecl}
    (c : Cases U u T z b)
include c

theorem Cases.motive_closed : (motive T).ClosedN 0 :=
  ⟨trivial,c.closed.mono (Nat.zero_le _)⟩

theorem Cases.family : Revision.Derives natTheory U .safe Γ (motive T) (motive T)
    (.forallE natE (.sort u)) :=
  .lamDF nat_const_typed (c.kind _)

theorem Cases.value (more : Grows natTheory t) (arg : Revision.Derives t U .safe Γ x x natE) :
    Revision.Derives t U .safe Γ (.app (motive T) x) T (.sort u) := by
  have reduced := Revision.Derives.beta ((c.kind _).weakenTheory more) arg
  rw [c.closed.inst_eq' x 0] at reduced
  exact reduced

theorem Cases.seed : Revision.Derives natTheory U .safe Γ z z (.app (motive T) zeroE) :=
  .defeqDF (c.value (.refl _) natZero_typed).symm (c.zero _)

theorem Cases.argument : Revision.Derives natTheory U .safe (.cdecl natE :: Γ)
    (domain T) (domain T) (.sort u) := by
  have arg : Revision.Derives natTheory U .safe (.cdecl natE :: Γ) (.bvar 0) (.bvar 0) natE := .bvar .zeroC
  have reduced := c.value (.refl _) arg
  exact reduced.trans reduced.symm

theorem Cases.body : Revision.Derives natTheory U .safe (.cdecl (domain T) :: .cdecl natE :: Γ)
    b.lift b.lift T := by
  have moved := (c.succ Γ).weak natTheory_closed (.cdecl (domain T))
  have fixed : T.lift = T := c.closed.liftN_eq (Nat.zero_le _)
  rwa [fixed] at moved

theorem Cases.branch : Revision.Derives natTheory U .safe Γ (next T b) (next T b)
    (method (motive T)) := by
  have fixed : (motive T).lift = motive T := c.motive_closed.liftN_eq (Nat.zero_le _)
  rw [method,fixed,fixed]
  refine .lamDF nat_const_typed (.lamDF c.argument (.defeqDF (u := u) ?_ c.body))
  exact (c.value (.refl _) (.appDF natSucc_typed (.bvar (.succ .zeroC)))).symm

theorem Cases.function : Revision.Derives natTheory U .safe Γ (select u T z b) (select u T z b)
    (callType (motive T)) := by
  have head : Revision.Derives natTheory U .safe Γ (.const natRecName [u]) (.const natRecName [u])
      (.forallE (.forallE natE (.sort u)) (initialType (.bvar 0))) := natRec_typed c.level
  have family := Revision.Derives.appDF head c.family
  rw [NaturalRecursion.first_argument] at family
  have base := Revision.Derives.appDF family c.seed
  change Revision.Derives _ _ _ _ _ _ ((methodType (motive T).lift).inst z) at base
  rw [NaturalRecursion.method_type_put,Expr.inst_lift_self] at base
  have branch := Revision.Derives.appDF base c.branch
  change Revision.Derives _ _ _ _ _ _ ((callType (motive T).lift).inst (next T b)) at branch
  rw [NaturalRecursion.call_put,Expr.inst_lift_self] at branch
  exact branch

theorem Cases.map (more : Grows natTheory t) (arg : Revision.Derives t U .safe Γ x y natE) :
    Revision.Derives t U .safe Γ (.app (select u T z b) x) (.app (select u T z b) y) T := by
  have terms := Revision.Derives.appDF (c.function.weakenTheory more) arg
  change Revision.Derives _ _ _ _ _ _ ((Expr.app (motive T).lift (.bvar 0)).inst x) at terms
  rw [Expr.inst,Expr.inst_lift_self,Expr.inst_bvar_self,Expr.liftN_zero] at terms
  exact .defeqDF (c.value more (arg.trans arg.symm)) terms

end NaturalCases
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
