module

public import Mettapedia.Languages.Lean.Spec.Versions.LiteralFunctions

/-!
# Composing certified arithmetic functions

A caller uses a helper through its type and its value on arbitrary literals. The two functions may be local expressions under the same binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.IterationPermission

open NatLitArith (litE natE zeroE succE)
open LiteralFunctions
open _root_.Lean (DefinitionSafety)

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {f g : Expr} {r : Nat → Nat → Nat}

/-- The entire interface a caller needs from a binary helper.
In particular its original implementation need not be visible. -/
structure Function (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (f : Expr) (r : Nat → Nat → Nat) : Prop where
  typed : HasBinary t U s Γ f natName
  value : Computes t U s Γ f r

theorem call_at {x y : Expr} {m n : Nat} (op : Function t U s Γ f r)
    (left : Derives t U s Γ x (litE m) natE) (right : Derives t U s Γ y (litE n) natE) :
    Derives t U s Γ (apply₂ f x y) (litE (r m n)) natE :=
  apply_known op.typed left right (op.value m n)

theorem addition (ok : Basis t U s Γ) (law : Plus t U s Γ f) :
    Function t U s Γ f Nat.add := ⟨law.typed,plus ok law⟩

theorem subtraction (ok : Basis t U s Γ) (law : Minus t U s Γ f g)
    (helper : Predecessor t U s Γ g) :
    Function t U s Γ f Nat.sub := ⟨law.typed,minus ok law helper⟩

theorem multiplication (ok : Basis t U s Γ) (law : Times t U s Γ f g)
    (helper : Function t U s Γ g Nat.add) : Function t U s Γ f Nat.mul := by
  refine ⟨law.typed,?_⟩
  apply Recursion.induction ok law
  · intro m
    exact .symm (ok.constructor 0)
  · intro n ih m
    change Derives _ _ _ _
      (apply₂ (supply g.lift.lift m n) (supply (current f) m n) (litE m)) _ _
    rw [supply_lifted,supply_call]
    exact call_at (r := Nat.add) (m := Nat.mul m n) (n := m) helper (ih m) (ok.numeral m)

theorem exponentiation (ok : Basis t U s Γ) (law : Power t U s Γ f g)
    (helper : Function t U s Γ g Nat.mul) : Function t U s Γ f Nat.pow :=
  ⟨law.typed,power ok law helper.typed helper.value⟩

theorem shiftLeft (ok : Basis t U s Γ) (law : Doubling t U s Γ f g)
    (helper : Function t U s Γ g Nat.mul) : Function t U s Γ f Nat.shiftLeft :=
  ⟨law.typed,doubling ok law helper.typed helper.value⟩

def Halving (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (f g : Expr) :=
  Recursion t U s Γ f (.bvar 0)
    (apply₂ g.lift.lift (current f) (twice zeroE))

/-- The permission is at the precise helper used in the body. An
unrelated theorem about division cannot justify this call. -/
theorem shiftRight (ok : Basis t U s Γ) (law : Halving t U s Γ f g)
    (helper : Function t U s Γ g Nat.div) : Function t U s Γ f Nat.shiftRight := by
  refine ⟨law.typed,?_⟩
  apply Recursion.induction ok law
  · intro m
    exact ok.numeral m
  · intro n ih m
    change Derives _ _ _ _
      (apply₂ (supply g.lift.lift m n) (supply (current f) m n) (twice zeroE)) _ _
    rw [supply_lifted,supply_call]
    have same : Nat.shiftRight m (n+1) = Nat.div (Nat.shiftRight m n) 2 := by
      change m >>> (n+1) = (m >>> n) / 2
      rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.pow_succ]
    rw [same]
    exact call_at helper (ih m) (two ok)

end Mettapedia.Languages.Lean.Spec.Revision.IterationPermission
