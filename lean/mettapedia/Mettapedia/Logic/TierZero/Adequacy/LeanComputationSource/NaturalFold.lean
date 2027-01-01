module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalCaseValues

/-!
# Primitive recursion with a natural result

The motive of the dependent recursor is constant. Its step still
receives the recursive value. Both recursor equations and both
changes of presentation of the motive are used explicitly.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalFold

open Mettapedia.Languages.Lean.Spec
open NatWeakHead
open NatLitArith (litE natE zeroE succE binTy)
open Revision.LiteralFunctions (apply₂ call HasBinary Computes congruence unary)
open NaturalCases (numbers)
open NaturalRecursion (one method initialType methodType callType)

variable {U : Nat} {Γ : List LocalDecl} {z step x y : Expr}

local notation "J" => Revision.Derives natTheory U _root_.Lean.DefinitionSafety.safe

def family := Expr.lam natE natE
def start (z step : Expr) := (Expr.const natRecName [one]).appN [family,z,step]
def run (z step x : Expr) := Expr.app (start z step) x

theorem motive : J Γ family family (.forallE natE (.sort one)) :=
  .lamDF nat_const_typed nat_const_typed

theorem at_number (n : J Γ x x natE) : J Γ (.app family x) natE (.sort one) :=
  .beta nat_const_typed n

theorem method_type (typed : HasBinary natTheory U .safe Γ step natName) :
    J Γ step step (method family) := by
  refine .defeqDF (.forallEDF nat_const_typed (.forallEDF (u := one) (v := one) ?_ ?_)) typed
  · exact (at_number (.bvar .zeroC)).symm
  · exact (at_number (.appDF natSucc_typed (.bvar (.succ .zeroC)))).symm

variable (seed : Revision.Derives natTheory U .safe Γ z z natE)
    (branch : HasBinary natTheory U .safe Γ step natName)
include seed branch

theorem function : J Γ (start z step) (start z step) (callType family) := by
  have head : J Γ (.const natRecName [one]) (.const natRecName [one])
      (.forallE (.forallE natE (.sort one)) (initialType (.bvar 0))) := natRec_typed trivial
  have first := Revision.Derives.appDF head motive
  rw [NaturalRecursion.first_argument] at first
  have base := Revision.Derives.appDF first (.defeqDF (at_number natZero_typed).symm seed)
  change J _ _ _ ((methodType family.lift).inst z) at base
  rw [NaturalRecursion.method_type_put,Expr.inst_lift_self] at base
  have both := Revision.Derives.appDF base (method_type branch)
  change J _ _ _ ((callType family.lift).inst step) at both
  rw [NaturalRecursion.call_put,Expr.inst_lift_self] at both
  exact both

theorem change (eq : J Γ x y natE) :
    J Γ (run z step x) (run z step y) natE := by
  have both := Revision.Derives.appDF (function seed branch) eq
  change J _ _ _ ((Expr.app family.lift (.bvar 0)).inst x) at both
  rw [Expr.inst,Expr.inst_lift_self,Expr.inst_bvar_self,Expr.liftN_zero] at both
  exact .defeqDF (at_number (eq.trans eq.symm)) both

theorem initial : J Γ (run z step (litE 0)) z natE := by
  have entry := Revision.Derives.defeqDF (at_number natZero_typed).symm seed
  exact (change seed branch (numbers.constructor 0)).trans
    (.defeqDF (at_number natZero_typed)
      (natRecZero_derives (l := one) trivial motive entry (method_type branch)))

theorem following (n : Nat) :
    J Γ (run z step (litE (n+1))) (apply₂ step (litE n) (run z step (litE n))) natE := by
  have entry := Revision.Derives.defeqDF (at_number natZero_typed).symm seed
  have succ := unary natSucc_typed (numbers.numeral (U := U) (Γ := Γ) n)
  exact (change seed branch (numbers.constructor (n+1))).trans
    (.defeqDF (at_number succ)
      (natRecSucc_derives (l := one) trivial motive entry (method_type branch) (numbers.numeral n)))

omit seed in
theorem evaluate {a : Nat} {op : Nat → Nat → Nat}
    (value : J Γ z (litE a) natE) (acts : Computes natTheory U .safe Γ step op) (n : Nat) :
    J Γ (run z step (litE n)) (litE (Nat.rec (motive := fun _ => Nat) a op n)) natE := by
  have base := value.trans value.symm
  induction n with
  | zero => exact (initial base branch).trans value
  | succ n ih =>
    exact (following base branch n).trans
      ((congruence branch (numbers.numeral n) ih).trans (acts n _))

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalFold
