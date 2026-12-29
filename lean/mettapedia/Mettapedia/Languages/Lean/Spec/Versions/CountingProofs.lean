module

public import Mettapedia.Languages.Lean.Spec.Versions.ShortDivision

/-!
# Changing the representation of a bound used in a proof type

A round receives two operands and a proof about the first operand and the bound. Carrying the proof through conversion requires a comparison of its two types. The second operand does not occur in its type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.CountingProofs

open NatLitArith (litE natE zeroE succE)
open LiteralFunctions
open Counting (spelling tally formed)
open _root_.Lean (DefinitionSafety)
open Lean4Lean (VLevel)

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x y x' y' n n' e R yes no f g q Q : Expr} {i j : Nat} {u : VLevel}

/-- Q is open under n and x, in that order. The extra lift in
the signature steps across the binder of y. -/
def guard (Q n x : Expr) := (Q.inst n 1).inst x

def loopType (Q : Expr) := Expr.forallE natE (.forallE natE
  (.forallE natE (.forallE Q.lift natE)))

def run (g n x y q : Expr) := Expr.app (.app (apply₂ g n x) y) q

theorem codomain (Q n x y : Expr) :
    ((Q.lift.inst n 2).inst x 1).inst y = guard Q n x := by
  rw [Expr.lift,← Expr.liftN_inst_lo Q n 1 0 1 (by decide),
    ← Expr.liftN_inst_lo _ x 1 0 0 (by decide),Expr.inst_lift_self]
  rfl

theorem natural (ok : Basis t U s Γ) :
    Derives t U s Γ natE natE (.sort (.succ .zero)) :=
  .constDF ok.nat ⟨by nofun,by nofun⟩ (by constructor <;> trivial)
    (by simp) (by simp) rfl .nil

def Formed (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (Q : Expr) :=
  ∃ u, Derives t U s (.cdecl natE :: .cdecl natE :: Γ) Q Q (.sort u)

theorem at_bound (ok : Basis t U s Γ)
    (valid : Derives t U s (.cdecl natE :: .cdecl natE :: Γ) Q Q (.sort u))
    (given : Derives t U s Γ n n natE) :
    Derives t U s (.cdecl natE :: Γ) (Q.inst n 1) (Q.inst n 1) (.sort u) :=
  valid.supply (d := .cdecl natE) (base := Γ) (a := n) ok.closed given (.succ .zero)

/-- Substitution acts on the type of the proof argument. Changing
the bound or operand may change its syntax even if both changes
are definitional equalities. -/
theorem move_type (ok : Basis t U s Γ) (valid : Formed t U s Γ Q)
    (bound : Derives t U s Γ n n' natE)
    (arg : Derives t U s Γ x x' natE) :
    ∃ u, Derives t U s Γ (guard Q n x) (guard Q n' x') (.sort u) := by
  obtain ⟨u,h⟩ := valid
  have step := Derives.lamDF (natural ok.under) h
  have atN := bound.trans bound.symm
  have atN' := bound.symm.trans bound
  have lambdas : Derives t U s Γ (.lam natE (Q.inst n 1)) (.lam natE (Q.inst n' 1))
      (.forallE natE (.sort u)) :=
    .trans (.symm (.beta step atN))
      (.trans (.appDF (.lamDF (natural ok) step) bound) (.beta step atN'))
  refine ⟨u,?_⟩
  exact .trans (.symm (.beta (at_bound ok h atN) (arg.trans arg.symm)))
    (.trans (.appDF lambdas arg) (.beta (at_bound ok h atN') (arg.symm.trans arg)))

theorem congruent (typed : Derives t U s Γ g g (loopType Q))
    (bound : Derives t U s Γ n n' natE) (left : Derives t U s Γ x x' natE)
    (right : Derives t U s Γ y y' natE)
    (proof : Derives t U s Γ q q (guard Q n x)) :
    Derives t U s Γ (run g n x y q) (run g n' x' y' q) natE := by
  have calls := Derives.appDF (.appDF (.appDF typed bound) left) right
  change Derives _ _ _ _ _ _ (.forallE (((Q.lift.inst n 2).inst x 1).inst y) natE) at calls
  rw [codomain] at calls
  exact .appDF calls proof

/-- Both uses retain the very same proof term. Neither proof
irrelevance nor any restriction of the guard to Prop is required. -/
theorem move (ok : Basis t U s Γ) (valid : Formed t U s Γ Q)
    (typed : Derives t U s Γ g g (loopType Q))
    (bound : Derives t U s Γ n n' natE) (left : Derives t U s Γ x x' natE)
    (right : Derives t U s Γ y y' natE)
    (proof : Derives t U s Γ q q (guard Q n x)) :
    Derives t U s Γ q q (guard Q n' x') ∧
    Derives t U s Γ (run g n x y q) (run g n' x' y' q) natE := by
  obtain ⟨_,types⟩ := move_type ok valid bound left
  exact ⟨.defeqDF types proof,congruent typed bound left right proof⟩

/-- The wrapper can choose a representation of the initial bound
which takes a comparison to expose. -/
structure Entry (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (f g Q e R yes no : Expr) (bound : Expr → Expr) : Prop where
  signature : HasBinary t U s Γ f natName
  test : Cases t U s Γ e R yes no no
  valid : Formed t U s Γ Q
  worker : Derives t U s Γ g g (loopType Q)
  initial : ∀ {x}, Derives t U s Γ x x natE →
    Derives t U s Γ (apply₂ e (succE x) (succE x)) yes R →
    Derives t U s Γ (bound x) (succE x) natE
  start : ∀ {x y}, Derives t U s Γ x x natE → Derives t U s Γ y y natE →
    ∃ q, Derives t U s Γ q q (guard Q (bound x) x) ∧
      Derives t U s Γ (apply₂ f x y) (run g (bound x) x y q) natE

variable {W : Expr → Expr}

theorem begin_call (ok : Basis t U s Γ) (law : Entry t U s Γ f g Q e R yes no W) (i j : Nat) :
    ∃ q, Derives t U s Γ q q (guard Q (tally (i+1)) (tally i)) ∧
      Derives t U s Γ (apply₂ f (tally i) (tally j)) (run g (tally (i+1)) (tally i) (tally j) q) natE := by
  have initial := law.initial (formed ok i) (Counting.diagonal ok law.test (spelling ok (i+1)))
  obtain ⟨q,proof,step⟩ := law.start (formed ok i) (formed ok j)
  obtain ⟨new,change⟩ := move ok law.valid law.worker initial (formed ok i) (formed ok j) proof
  exact ⟨q,new,.trans step change⟩

end Mettapedia.Languages.Lean.Spec.Revision.CountingProofs
