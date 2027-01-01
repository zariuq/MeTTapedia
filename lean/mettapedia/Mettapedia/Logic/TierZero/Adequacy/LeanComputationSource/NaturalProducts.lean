module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalFold

/-!
# Addition, multiplication and falling products in the natural theory

These are terms built only from the natural recursor, the constructors
and abstraction. The computation equations follow from the ordinary
typing and conversion rules. There is no computation by function name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalFold

open Mettapedia.Languages.Lean.Spec
open NatWeakHead
open NatLitArith (litE natE zeroE succE)
open Revision.LiteralFunctions (apply₂ call HasBinary Computes congruence unary)
open NaturalCases (numbers)

variable {U : Nat} {Γ : List LocalDecl} {b : Expr}

local notation "J" => Revision.Derives natTheory U _root_.Lean.DefinitionSafety.safe
local notation "B" => HasBinary natTheory U _root_.Lean.DefinitionSafety.safe
local notation "E" => Computes natTheory U _root_.Lean.DefinitionSafety.safe

def lam₂ (body : Expr) := Expr.lam natE (.lam natE body)

theorem binary (typed : J (.cdecl natE :: .cdecl natE :: Γ) b b natE) :
    B Γ (lam₂ b) natName :=
  .lamDF nat_const_typed (.lamDF nat_const_typed typed)

theorem beta_at {x : Expr} (typed : J (.cdecl natE :: .cdecl natE :: Γ) b b natE) (m : Nat)
    (input : J Γ x x natE) :
    J Γ (apply₂ (lam₂ b) (litE m) x) ((b.inst (litE m) 1).inst x) natE := by
  have a := numbers.numeral (U := U) (Γ := Γ) m
  have first := Revision.Derives.beta (.lamDF nat_const_typed typed) a
  have second := Revision.Derives.appDF first input
  have term : J (.cdecl natE :: Γ) (b.inst (litE m) 1) (b.inst (litE m) 1) natE :=
    typed.supply natTheory_closed (d := .cdecl natE) a (.succ (d := .cdecl natE) .zero)
  exact second.trans (.beta term input)

theorem beta (typed : J (.cdecl natE :: .cdecl natE :: Γ) b b natE) (m n : Nat) :
    J Γ (call (lam₂ b) m n) ((b.inst (litE m) 1).inst (litE n)) natE :=
  beta_at typed m (numbers.numeral n)

def increment := lam₂ (succE (.bvar 0))
def plus := lam₂ (run (.bvar 1) increment (.bvar 0))
def accumulate (x : Expr) := lam₂ (apply₂ plus (.bvar 0) x.lift.lift)
def times := lam₂ (run zeroE (accumulate (.bvar 1)) (.bvar 0))
def multiplyAt := lam₂ (apply₂ times (succE (.bvar 1)) (.bvar 0))
def factorial (n : Nat) := run (litE 1) multiplyAt (litE n)

theorem increment_body : J (.cdecl natE :: .cdecl natE :: Γ)
    (succE (.bvar 0)) (succE (.bvar 0)) natE :=
  unary natSucc_typed (.bvar .zeroC)

theorem increment_typed : B Γ increment natName := binary increment_body

theorem increment_value : E Γ increment (fun _ n => n+1) :=
  fun m n => (beta increment_body m n).trans (numbers.constructor (n+1)).symm

theorem plus_body : J (.cdecl natE :: .cdecl natE :: Γ)
    (run (.bvar 1) increment (.bvar 0)) (run (.bvar 1) increment (.bvar 0)) natE :=
  change (.bvar (.succ .zeroC)) increment_typed (.bvar .zeroC)

theorem plus_typed : B Γ plus natName := binary plus_body

theorem plus_value : E Γ plus Nat.add := by
  intro m n
  have calculated := evaluate increment_typed (numbers.numeral (U := U) (Γ := Γ) m) increment_value n
  have eq : Nat.rec (motive := fun _ => Nat) m (fun _ r => r+1) n = m+n := by
    clear calculated
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ ih
  rw [eq] at calculated
  exact (beta plus_body m n).trans calculated

theorem accumulate_body {x : Expr} (input : J Γ x x natE) :
    J (.cdecl natE :: .cdecl natE :: Γ)
      (apply₂ plus (.bvar 0) x.lift.lift) (apply₂ plus (.bvar 0) x.lift.lift) natE :=
  congruence plus_typed (.bvar .zeroC)
    ((input.weak natTheory_closed _).weak natTheory_closed _)

theorem accumulator {x : Expr} (input : J Γ x x natE) : B Γ (accumulate x) natName :=
  binary (accumulate_body input)

theorem accumulation (m : Nat) : E Γ (accumulate (litE m)) (fun _ r => r+m) :=
  fun i r => (beta (accumulate_body (numbers.numeral m)) i r).trans (plus_value r m)

theorem times_body : J (.cdecl natE :: .cdecl natE :: Γ)
    (run zeroE (accumulate (.bvar 1)) (.bvar 0)) (run zeroE (accumulate (.bvar 1)) (.bvar 0)) natE :=
  change natZero_typed (accumulator (.bvar (.succ .zeroC))) (.bvar .zeroC)

theorem times_typed : B Γ times natName := binary times_body

theorem times_value : E Γ times Nat.mul := by
  intro m n
  have calculated := evaluate (accumulator (numbers.numeral (U := U) (Γ := Γ) m))
    (numbers.constructor 0).symm (accumulation m) n
  have eq : Nat.rec (motive := fun _ => Nat) 0 (fun _ r => r+m) n = m*n := by
    clear calculated
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (· + m) ih
  rw [eq] at calculated
  exact (beta times_body m n).trans calculated

theorem multiplyAt_body : J (.cdecl natE :: .cdecl natE :: Γ)
    (apply₂ times (succE (.bvar 1)) (.bvar 0)) (apply₂ times (succE (.bvar 1)) (.bvar 0)) natE :=
  congruence times_typed (unary natSucc_typed (.bvar (.succ .zeroC))) (.bvar .zeroC)

theorem multiplyAt_typed : B Γ multiplyAt natName := binary multiplyAt_body

theorem multiplyAt_value : E Γ multiplyAt (fun m r => (m+1)*r) :=
  fun m n => (beta multiplyAt_body m n).trans
    ((congruence times_typed (numbers.constructor (m+1)).symm (numbers.numeral n)).trans
      (times_value _ _))

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalFold
