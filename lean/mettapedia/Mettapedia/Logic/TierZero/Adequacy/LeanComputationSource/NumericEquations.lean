module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumericArguments

/-!
# Arithmetic equations at the arguments where they are used

The defining comparisons supply a typed call at each constructor.
Changing a known argument admits both functions with a uniform
signature and functions where only the typing of that call has
been recovered. The induction hypothesis remains available at every
first argument, as required for repeated doubling.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.LiteralFunctions
open NatLitArith (litE natE zeroE succE)
open NumericArguments (Unary Binary)
open RelationReading (Relation)
open _root_.Lean (DefinitionSafety)

namespace NumericEquations

structure Evaluation (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (f : Expr) (r : Nat → Nat → Nat) : Prop where
  replace : Binary t U s Γ f natE
  value : Computes t U s Γ f r

structure Prior (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (f : Expr) : Prop where
  replace : Unary t U s Γ f natE
  zero : Revision.Derives t U s Γ (.app f zeroE) zeroE natE
  step : Revision.Derives t U s (.cdecl natE :: Γ) (.app f.lift (succE (.bvar 0))) (.bvar 0) natE

structure Iteration (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (f z stepAt : Expr) : Prop where
  replace : Binary t U s Γ f natE
  base : Revision.Derives t U s (.cdecl natE :: Γ) (start f) z natE
  step : Revision.Derives t U s (.cdecl natE :: .cdecl natE :: Γ) (following f) stepAt natE

abbrev Addition (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (f : Expr) :=
  Iteration t U s Γ f (.bvar 0) (succE (current f))

structure Comparison (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (f R zz zs sz : Expr) : Prop where
  replace : Binary t U s Γ f R
  base : Revision.Derives t U s Γ (apply₂ f zeroE zeroE) zz R
  right : Revision.Derives t U s (.cdecl natE :: Γ)
    (apply₂ f.lift zeroE (succE (.bvar 0))) zs.lift R.lift
  left : Revision.Derives t U s (.cdecl natE :: Γ)
    (apply₂ f.lift (succE (.bvar 0)) zeroE) sz.lift R.lift
  both : Revision.Derives t U s (.cdecl natE :: .cdecl natE :: Γ)
    (apply₂ f.lift.lift (succE (.bvar 1)) (succE (.bvar 0))) (current f) R.lift.lift

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {m n : Nat}
    {f g x y z stepAt R : Expr} {r : Nat → Nat → Nat}

theorem Evaluation.of_function (fn : Revision.IterationPermission.Function t U s Γ f r) :
    Evaluation t U s Γ f r :=
  ⟨Binary.of_type fn.typed,fn.value⟩

theorem Evaluation.call_at (fn : Evaluation t U s Γ f r)
    (left : Revision.Derives t U s Γ x (litE m) natE)
    (right : Revision.Derives t U s Γ y (litE n) natE) :
    Revision.Derives t U s Γ (apply₂ f x y) (litE (r m n)) natE :=
  fn.replace left right (fn.value m n)

variable (ok : Basis t U s Γ)
include ok

theorem Prior.value (law : Prior t U s Γ f) (n : Nat) :
    Revision.Derives t U s Γ (.app f (litE n)) (litE n.pred) natE := by
  cases n with
  | zero => exact law.replace (ok.constructor 0) (law.zero.trans (ok.constructor 0).symm)
  | succ n =>
    have step := law.step.inst_cdecl ok.closed (ok.numeral n)
    change Revision.Derives _ _ _ _ (.app (f.lift.inst (litE n)) (succE (litE n))) (litE n) natE at step
    rw [Expr.inst_lift_self] at step
    exact law.replace (ok.constructor (n+1)) step

theorem Iteration.induct (law : Iteration t U s Γ f z stepAt)
    (initial : ∀ m, Revision.Derives t U s Γ (z.inst (litE m)) (litE (r m 0)) natE)
    (reduce : ∀ n, (∀ m, Revision.Derives t U s Γ (call f m n) (litE (r m n)) natE) →
      ∀ m, Revision.Derives t U s Γ (supply stepAt m n) (litE (r m (n+1))) natE) :
    Evaluation t U s Γ f r := by
  refine ⟨law.replace,?_⟩
  intro m n
  induction n generalizing m with
  | zero =>
    have eq := law.base.inst_cdecl ok.closed (ok.numeral m)
    rw [supply_start] at eq
    exact law.replace (ok.numeral m) (ok.constructor 0) (eq.trans (initial m))
  | succ n ih =>
    have eq : Revision.Derives t U s Γ (supply (following f) m n) (supply stepAt m n) natE :=
      ok.two law.step m n
    rw [supply_step] at eq
    exact law.replace (ok.numeral m) (ok.constructor (n+1)) (eq.trans (reduce n ih m))

theorem addition (law : Addition t U s Γ f) : Evaluation t U s Γ f Nat.add := by
  apply Iteration.induct (r := Nat.add) ok law (fun m => ok.numeral m)
  intro n ih m
  change Revision.Derives _ _ _ _ (succE (supply (current f) m n)) _ _
  rw [supply_call]
  exact (unary ok.succ (ih m)).trans (ok.constructor (m + n + 1)).symm

theorem subtraction (law : Iteration t U s Γ f (.bvar 0) (.app g.lift.lift (current f)))
    (prior : Prior t U s Γ g) : Evaluation t U s Γ f Nat.sub := by
  apply Iteration.induct (r := Nat.sub) ok law (fun m => ok.numeral m)
  intro n ih m
  change Revision.Derives _ _ _ _ (.app (supply g.lift.lift m n) (supply (current f) m n)) _ _
  rw [supply_lifted,supply_call]
  exact prior.replace (ih m) (Prior.value ok prior (m - n))

theorem multiplication (law : Iteration t U s Γ f zeroE (apply₂ g.lift.lift (current f) (.bvar 1)))
    (add : Evaluation t U s Γ g Nat.add) : Evaluation t U s Γ f Nat.mul := by
  apply Iteration.induct (r := Nat.mul) ok law (fun _ => (ok.constructor 0).symm)
  intro n ih m
  change Revision.Derives _ _ _ _ (apply₂ (supply g.lift.lift m n) (supply (current f) m n) (litE m)) _ _
  rw [supply_lifted,supply_call]
  exact add.call_at (ih m) (ok.numeral m)

theorem power (law : Iteration t U s Γ f (succE zeroE) (apply₂ g.lift.lift (current f) (.bvar 1)))
    (mul : Evaluation t U s Γ g Nat.mul) : Evaluation t U s Γ f Nat.pow := by
  apply Iteration.induct (r := Nat.pow) ok law (fun _ => one ok)
  intro n ih m
  change Revision.Derives _ _ _ _ (apply₂ (supply g.lift.lift m n) (supply (current f) m n) (litE m)) _ _
  rw [supply_lifted,supply_call]
  exact mul.call_at (ih m) (ok.numeral m)

theorem shiftLeft (law : Iteration t U s Γ f (.bvar 0)
    (apply₂ f.lift.lift (apply₂ g.lift.lift (twice zeroE) (.bvar 1)) (.bvar 0)))
    (mul : Evaluation t U s Γ g Nat.mul) : Evaluation t U s Γ f Nat.shiftLeft := by
  apply Iteration.induct (r := Nat.shiftLeft) ok law (fun m => ok.numeral m)
  intro n ih m
  change Revision.Derives _ _ _ _ (apply₂ (supply f.lift.lift m n)
    (apply₂ (supply g.lift.lift m n) (twice zeroE) (litE m)) (litE n)) _ _
  rw [supply_lifted,supply_lifted]
  exact law.replace (mul.call_at (two ok) (ok.numeral m)) (ok.numeral n) (ih (2 * m))

theorem shiftRight (law : Iteration t U s Γ f (.bvar 0)
    (apply₂ g.lift.lift (current f) (twice zeroE)))
    (div : Evaluation t U s Γ g Nat.div) : Evaluation t U s Γ f Nat.shiftRight := by
  apply Iteration.induct (r := Nat.shiftRight) ok law (fun m => ok.numeral m)
  intro n ih m
  change Revision.Derives _ _ _ _ (apply₂ (supply g.lift.lift m n) (supply (current f) m n) (twice zeroE)) _ _
  rw [supply_lifted,supply_call]
  have next : Nat.shiftRight m (n+1) = Nat.div (Nat.shiftRight m n) 2 := by
    change m >>> (n+1) = (m >>> n) / 2
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.pow_succ]
  rw [next]
  exact div.call_at (ih m) (two ok)

theorem decision {q : Relation} (law : Comparison t U s Γ f R x (q.atZero x y) y) (m n : Nat) :
    Revision.Derives t U s Γ (call f m n) (if q.ask m n then x else y) R := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => cases q <;> exact law.replace (ok.constructor 0) (ok.constructor 0) law.base
    | succ m =>
      have step := law.left.inst_cdecl ok.closed (ok.numeral m)
      change Revision.Derives _ _ _ _ (apply₂ (f.lift.inst (litE m)) (succE (litE m)) zeroE)
        (y.lift.inst (litE m)) (R.lift.inst (litE m)) at step
      rw [Expr.inst_lift_self,Expr.inst_lift_self,Expr.inst_lift_self] at step
      cases q <;> exact law.replace (ok.constructor (m+1)) (ok.constructor 0) step
  | succ n ih =>
    cases m with
    | zero =>
      have step := law.right.inst_cdecl ok.closed (ok.numeral n)
      change Revision.Derives _ _ _ _ (apply₂ (f.lift.inst (litE n)) zeroE (succE (litE n)))
        ((q.atZero x y).lift.inst (litE n)) (R.lift.inst (litE n)) at step
      rw [Expr.inst_lift_self,Expr.inst_lift_self,Expr.inst_lift_self] at step
      cases q <;> exact law.replace (ok.constructor 0) (ok.constructor (n+1)) step
    | succ m =>
      have step := ok.two law.both m n
      change Revision.Derives _ _ _ _ (apply₂ (supply f.lift.lift m n) (succE (litE m)) (succE (litE n)))
        (supply (current f) m n) (supply R.lift.lift m n) at step
      rw [supply_lifted,supply_call,supply_lifted] at step
      cases q <;> exact law.replace (ok.constructor (m+1)) (ok.constructor (n+1)) (step.trans (ih m))

end NumericEquations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
