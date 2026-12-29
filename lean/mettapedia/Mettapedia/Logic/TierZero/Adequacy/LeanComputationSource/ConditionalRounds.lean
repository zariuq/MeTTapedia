module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ApplicationTransport
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConditionalNumbers

/-!
# Bounded rounds with a dependent proof argument

Two calls at convertible bounds can require different types for the
proof argument. Invert the formation of the worker signature under
all three numeric binders. The open type under the first two binders
can then be used to transport the proof of the bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.LiteralFunctions (apply₂ Basis)
open Revision.Counting (tally spelling formed)
open Revision.CountingProofs (loopType guard codomain)
open Revision.BoundedRounds (Solves)
open NatLitArith (litE natE zeroE succE)
open NumericArguments (Binary)
open NumericEquations (Comparison Evaluation)
open _root_.Lean (DefinitionSafety)

namespace ConditionalRounds

abbrev call := Revision.CountingProofs.run

structure Entry (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (f g Q e R yes no : Expr) (bound : Expr → Expr) : Prop where
  replace : Binary t U s Γ f natE
  check : Comparison t U s Γ e R yes no no
  valid : Revision.CountingProofs.Formed t U s Γ Q
  worker : Revision.Derives t U s Γ g g (loopType Q)
  initial : ∀ {x}, Revision.Derives t U s Γ x x natE →
    Revision.Derives t U s Γ (apply₂ e (succE x) (succE x)) yes R →
    Revision.Derives t U s Γ (bound x) (succE x) natE
  start : ∀ {x y}, Revision.Derives t U s Γ x x natE → Revision.Derives t U s Γ y y natE →
    ∃ q, Revision.Derives t U s Γ q q (guard Q (bound x) x) ∧
      Revision.Derives t U s Γ (apply₂ f x y) (call g (bound x) x y q) natE

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {f e g x y n x' y' n' q Q R yes no r : Expr} {W : Expr → Expr}
    {i j k : Nat} {op : Nat → Nat → Nat}

theorem applied (worker : Revision.Derives t U s Γ g g (loopType Q))
    (bound : Revision.Derives t U s Γ n n' natE)
    (left : Revision.Derives t U s Γ x x' natE)
    (right : Revision.Derives t U s Γ y y' natE) :
    Revision.Derives t U s Γ (g.appN [n,x,y]) (g.appN [n',x',y']) (.forallE (guard Q n x) natE) := by
  have calls := Revision.Derives.appDF (.appDF (.appDF worker bound) left) right
  change Revision.Derives _ _ _ _ _ _ (.forallE (((Q.lift.inst n 2).inst x 1).inst y) natE) at calls
  rwa [codomain] at calls

theorem guard_family (ok : Basis t U s Γ) (types : TypeFormation.Signature t s)
    (ctx : TypeFormation.Context t U s Γ) (worker : Revision.Derives t U s Γ g g (loopType Q)) :
    Revision.CountingProofs.Formed t U s Γ Q := by
  have ty := TypeFormation.validity ok.closed types worker ctx
  obtain ⟨a,p⟩ := TypeFormation.product ok.closed types ctx ty
  have first := ctx.bind ok.closed a
  obtain ⟨b,r⟩ := TypeFormation.product ok.closed types first p
  have second := first.bind ok.closed b
  obtain ⟨c,m⟩ := TypeFormation.product ok.closed types second r
  have third := second.bind ok.closed c
  obtain ⟨l,formed⟩ := (TypeFormation.product ok.closed types third m).1
  have opened := formed.inst_cdecl ok.closed (.bvar .zeroC)
  rw [Expr.inst_lift_self] at opened
  exact ⟨l,opened⟩

theorem begin_call (ok : Basis t U s Γ) (entry : Entry t U s Γ f g Q e R yes no W) (i j : Nat) :
    ∃ q, Revision.Derives t U s Γ q q (guard Q (tally (i+1)) (tally i)) ∧
      Revision.Derives t U s Γ (apply₂ f (tally i) (tally j)) (call g (tally (i+1)) (tally i) (tally j) q) natE := by
  have bound := entry.initial (formed ok i) (ConditionalNumbers.diagonal ok entry.check (spelling ok (i+1)))
  obtain ⟨q,proof,step⟩ := entry.start (formed ok i) (formed ok j)
  obtain ⟨index,next⟩ := Revision.CountingProofs.move ok entry.valid entry.worker bound (formed ok i) (formed ok j) proof
  exact ⟨q,index,step.trans next⟩

theorem resume (ok : Basis t U s Γ) (entry : Entry t U s Γ f g Q e R yes no W)
    (done : Solves t U s Γ g Q op k)
    (left : Revision.Derives t U s Γ x (litE i) natE) (right : Revision.Derives t U s Γ y (litE j) natE)
    (small : i < k) (proof : Revision.Derives t U s Γ q q (guard Q (tally k) x)) :
    Revision.Derives t U s Γ (call g (tally k) x y q) (litE (op i j)) natE := by
  obtain ⟨new,converted⟩ := Revision.CountingProofs.move ok entry.valid entry.worker (formed ok k)
    (left.trans (spelling ok i).symm) (right.trans (spelling ok j).symm) proof
  exact converted.trans (done small new)

theorem started (ok : Basis t U s Γ) (entry : Entry t U s Γ f g Q e R yes no W)
    (step : ∀ k, Solves t U s Γ g Q op k → Solves t U s Γ g Q op (k+1)) :
    Evaluation t U s Γ f op := by
  have invariant (k : Nat) : Solves t U s Γ g Q op k := by
    induction k with
    | zero => intro i j q small; exact (Nat.not_lt_zero _ small).elim
    | succ k ih => exact step k ih
  apply ConditionalNumbers.counted ok entry.replace
  intro i j
  obtain ⟨_,proof,initial⟩ := begin_call ok entry i j
  exact initial.trans (invariant (i+1) (Nat.lt_succ_self i) proof)

structure Euclid (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (g Q r : Expr) : Prop where
  remainder : Evaluation t U s Γ r Nat.mod
  zero : ∀ {y n q}, Revision.Derives t U s Γ y y natE → Revision.Derives t U s Γ n n natE →
    Revision.Derives t U s Γ q q (guard Q (succE n) zeroE) →
    Revision.Derives t U s Γ (call g (succE n) zeroE y q) y natE
  next : ∀ {y n x q}, Revision.Derives t U s Γ y y natE → Revision.Derives t U s Γ n n natE →
    Revision.Derives t U s Γ x x natE → Revision.Derives t U s Γ q q (guard Q (succE n) (succE x)) →
    ∃ c, Revision.Derives t U s Γ c c (guard Q n (apply₂ r y (succE x))) ∧
      Revision.Derives t U s Γ (call g (succE n) (succE x) y q)
        (call g n (apply₂ r y (succE x)) (succE x) c) natE

theorem gcd (ok : Basis t U s Γ) (entry : Entry t U s Γ f g Q e R yes no W)
    (law : Euclid t U s Γ g Q r) : Evaluation t U s Γ f Nat.gcd := by
  apply started ok entry
  intro k done i j q small proof
  cases i with
  | zero =>
    rw [Nat.gcd_zero_left]
    exact (law.zero (formed ok j) (formed ok k) proof).trans (spelling ok j)
  | succ i =>
    obtain ⟨_,issued,step⟩ := law.next (formed ok j) (formed ok k) (formed ok i) proof
    have old := spelling ok (i+1)
    have reduced := law.remainder.call_at (spelling ok j) old
    have smaller : j % (i+1) < k :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos i)) (Nat.le_of_lt_succ small)
    rw [Nat.gcd_rec]
    exact step.trans (resume ok entry done reduced old smaller issued)

end ConditionalRounds
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
