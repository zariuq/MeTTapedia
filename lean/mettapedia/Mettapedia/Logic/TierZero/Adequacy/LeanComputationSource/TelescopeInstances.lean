module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TelescopeContext
public import Mettapedia.Languages.Lean.Spec.TelescopeBeta

/-!
# Simultaneous arguments for a recursor rule

Each later domain sees exactly the earlier values. The proof
relates one-step instantiation of the remaining telescope to
simultaneous substitution of the longer list. This permits
observing each of the three open expressions by the same map.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Layout (Request)

namespace TelescopeEquation

open Revision (Derives)
open Lean4Lean (VLevel)
open ProjectionUniverses (Stable)
open RecursorApplication (Installed)
open RecursiveCalls (binders lhs output)
open MethodApplication (rhs)

def residual (seen : List Expr) : Nat → List Expr → List Expr
  | _,[] => []
  | k,A :: xs => A.substAll seen 0 k :: residual seen (k+1) xs

theorem untouched (k : Nat) (xs : List Expr) : residual [] k xs = xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons _ xs ih => rw [residual,Expr.substAll_nil,Expr.liftN_zero,ih]

theorem extend (a : Expr) (seen : List Expr) (k : Nat) (xs : List Expr) :
    Expr.instTel a k (residual seen (k+1) xs) = residual (a::seen) k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons _ xs ih =>
    rw [residual,residual,Expr.instTel_cons,Expr.substAll_cons,ih]

theorem next_argument {J : Block.Judgment} {U : Nat}
    {ctx seen xs args : List Expr} {A a : Expr} :
    J.ArgsWF U ctx (a::args) (residual seen 0 (A::xs)) ↔
      J.HasType U ctx a (A.substAll seen 0) ∧ J.ArgsWF U ctx args (residual (a::seen) 0 xs) := by
  rw [residual,Block.Judgment.ArgsWF,extend]

theorem simultaneous (e : Expr) (args : List Expr) :
    e.substArgs args = e.substAll args.reverse 0 := by
  rw [Expr.substAll_eq_substArgs,Expr.liftN_zero]

theorem at_values {t : Theory} {r : Request} {p : Recursors.Policy} {i m : Nat}
    {c : Constructor} {V : Nat} {us : List VLevel} {Γ : List LocalDecl} {args : List Expr}
    (stage : Installed t r p) (hit : r.d.ctors[m]? = some (i,c))
    (law : t.equations {p.equation r.d m i c with isUnsafe := r.isUnsafe})
    (valid : t.Valid) (stable : Stable t) (wf : ∀ l ∈ us, l.WF V)
    (actual : (atBase t r.safety Γ).ArgsWF V [] args ((binders r.d p c).map (·.instL us))) :
    Derives t V r.safety Γ (((lhs r.d p i c).instL us).substAll args.reverse 0)
      (((rhs r.d p m c).instL us).substAll args.reverse 0)
      (((output r.d p i c).instL us).substAll args.reverse 0) := by
  simp only [← simultaneous]
  exact recursor stage hit law valid stable wf actual

end TelescopeEquation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
