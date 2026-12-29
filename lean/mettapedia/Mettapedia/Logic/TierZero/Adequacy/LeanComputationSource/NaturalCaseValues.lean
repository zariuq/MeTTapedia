module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalCases
public import Mettapedia.Languages.Lean.Spec.Versions.LiteralFunctions

/-!
# The two equations of natural case analysis

The recursor step performs two beta reductions. Discharging the
second binder removes the unused recursive value. These calculations
can be carried out in the original theory and transported as a whole
to any extension, including extensions with projections.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open NatWeakHead
open NatLitArith (litE natE zeroE succE)
open Lean4Lean (VLevel)

namespace NaturalCases

open Revision.LiteralFunctions (Basis unary)

theorem numbers {U : Nat} {Γ : List LocalDecl} : Basis natTheory U .safe Γ :=
  ⟨natTheory_closed,natTheory_lookup_nat,natZero_typed,natSucc_typed⟩

def answer (z b : Expr) : Nat → Expr
  | 0 => z
  | n+1 => b.inst (litE n)

variable {t : Theory} {U i j : Nat} {u : VLevel} {T z b x y : Expr}
    {Γ : List LocalDecl} (c : Cases U u T z b)
include c

theorem Cases.open_domain (x : Expr) : (domain T).inst x = .app (motive T) x := by
  rw [domain,Expr.inst,c.motive_closed.inst_eq',Expr.inst_bvar_self,Expr.liftN_zero]

theorem Cases.beta (arg : Revision.Derives natTheory U .safe Γ x x natE)
    (previous : Revision.Derives natTheory U .safe Γ y y (.app (motive T) x)) :
    Revision.Derives natTheory U .safe Γ (.app (.app (next T b) x) y) (b.inst x) T := by
  have first := Revision.Derives.beta (.lamDF c.argument c.body) arg
  change Revision.Derives _ _ _ _ (.app (next T b) x)
    (.lam ((domain T).inst x) (b.lift.inst x 1)) ((Expr.forallE (domain T) T).inst x) at first
  rw [Expr.inst,c.open_domain,NaturalRecursion.push_inst b x 0,c.closed.inst_eq' x 1] at first
  have use := Revision.Derives.appDF first previous
  rw [c.closed.inst_eq' y 0] at use
  have val := (c.succ Γ).inst_cdecl natTheory_closed arg
  rw [c.closed.inst_eq' x 0] at val
  have last := Revision.Derives.beta (val.weak natTheory_closed (.cdecl (.app (motive T) x))) previous
  rw [Expr.inst_lift_self,Expr.inst_lift_self] at last
  exact use.trans last

theorem Cases.at_zero :
    Revision.Derives natTheory U .safe Γ (.app (select u T z b) zeroE) z T :=
  .defeqDF (c.value (.refl _) natZero_typed) (natRecZero_derives c.level c.family c.seed c.branch)

theorem Cases.at_succ (arg : Revision.Derives natTheory U .safe Γ x x natE) :
    Revision.Derives natTheory U .safe Γ (.app (select u T z b) (succE x)) (b.inst x) T := by
  have prev := Revision.Derives.defeqDF (c.value (.refl _) arg).symm (c.map (.refl _) arg)
  have succ := unary natSucc_typed arg
  have eq := natRecSucc_derives c.level c.family c.seed c.branch arg
  exact (Revision.Derives.defeqDF (c.value (.refl _) succ) eq).trans (c.beta arg prev)

theorem Cases.compute (n : Nat) :
    Revision.Derives natTheory U .safe Γ (.app (select u T z b) (litE n)) (answer z b n) T := by
  refine (c.map (.refl _) (numbers.constructor n)).trans ?_
  cases n with
  | zero => exact c.at_zero
  | succ n => exact c.at_succ (numbers.numeral n)

theorem Cases.congruent (more : Grows natTheory t)
    (same : Revision.Derives t U .safe Γ (litE i) (litE j) natE) :
    Revision.Derives t U .safe Γ (answer z b i) (answer z b j) T :=
  (((c.compute i).weakenTheory more).symm.trans (c.map more same)).trans
    ((c.compute j).weakenTheory more)

end NaturalCases
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
