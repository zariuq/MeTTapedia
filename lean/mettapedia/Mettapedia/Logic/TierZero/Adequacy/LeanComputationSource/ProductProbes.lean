module

public import Mettapedia.Languages.Lean.Spec.ShapeLogRelCore

/-!
# Requests retaining the actual argument of a dependent function

A row records the domain, an argument and the observations
required of that argument. The value side asks for an answer.
The type side checks that an answer has a type in the open
codomain at that argument. A request can contain a family of
subrequests indexed by expressions, including a different set
of inputs for each representative of a conversion class.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open NatWeakHead (TypePath)

namespace ProductObservation

structure Target where
  theory : Theory
  levels : Nat
  locals : List LocalDecl
  closed : EnvClosed theory.visible theory.equations

abbrev Target.typed (w : Target) := Revision.Derives w.theory w.levels .safe w.locals
abbrev Target.path (w : Target) := TypePath w.theory w.levels .safe w.locals
abbrev Target.under (w : Target) (A : Expr) := TypePath w.theory w.levels .safe (.cdecl A :: w.locals)

/-- The open body is compared in the context of the left domain. -/
def Parts (w : Target) (A B A' B' : Expr) := w.path A A' ∧ w.under A B B'

variable {w : Target} {A B A' B' A'' B'' : Expr}

theorem Parts.refl (w : Target) (A B : Expr) : Parts w A B A B := ⟨.same,.same⟩

theorem Parts.symm (p : Parts w A B A' B') : Parts w A' B' A B :=
  ⟨p.1.symm,p.1.change_cdecl_path w.closed p.2.symm⟩

theorem Parts.trans (p : Parts w A B A' B') (q : Parts w A' B' A'' B'') :
    Parts w A B A'' B'' :=
  ⟨p.1.trans q.1,p.2.trans (p.1.symm.change_cdecl_path w.closed q.2)⟩

inductive Index
  | root
  | term (e : Expr)
  | pair (left right : Index)

inductive Side
  | value
  | type

inductive Probe
  | level (positive : Bool)
  | product (domain body : Expr)
  | row (side : Side) (domain argument : Expr) (input : Index → Option Probe) (answer : Probe)

abbrev Inputs := Index → Option Probe
abbrev Data := Probe → Prop

def Inputs.member (I : Inputs) (p : Probe) := ∃ i, I i = some p

def Empty : Inputs := fun _ => none
def Single (p : Probe) : Inputs := fun _ => some p

variable {p q : Probe} {I : Inputs}

theorem not_empty : ¬ Inputs.member Empty p := by
  rintro ⟨_,bad⟩
  cases bad

theorem single : Inputs.member (Single p) q ↔ p = q :=
  ⟨fun ⟨_,h⟩ => Option.some.inj h,fun h => ⟨.root,congrArg some h⟩⟩

/-- A call and the corresponding request of its result type share
the very same actual argument and observations. -/
inductive Kind : Probe → Probe → Prop
  | level {k} : Kind (.level k) (.level true)
  | product {A B k} : Kind (.product A B) (.level k)
  | request {D a I p} : Kind (.row .type D a I p) (.level true)
  | call {D a I p} : Kind (.row .value D a I p) (.row .type D a I p)

theorem Kind.no_proof (val : Kind p q) (prop : Kind q (.level false)) : False := by
  cases prop
  cases val

def Supplies (values : Data) (I : Inputs) := ∀ ⦃p⦄, Inputs.member I p → values p

theorem empty (values : Data) : Supplies values Empty :=
  fun _ h => (not_empty h).elim

theorem Supplies.one {values : Data} : Supplies values (Single p) ↔ values p :=
  ⟨fun h => h (single.mpr rfl),by rintro h q seen; cases single.mp seen; exact h⟩

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
