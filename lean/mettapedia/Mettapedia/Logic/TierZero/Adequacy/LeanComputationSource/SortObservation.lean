module

public import Mettapedia.Languages.Lean.Spec.NatShapeLattice

/-!
# Observing the level of a sort

An observation follows the head of a term with a stack of
unapplied arguments. It records no type. In particular it may
observe the minor of equality transport without identifying
the index terms, and without asserting a typed reduction to
that minor. A computation need not produce an observation.

A product report carries the domain and open codomain.
The natural constructors and their recursor are kept distinct
so a level may be observed after a dependent natural case split.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open NatWeakHead (natRecName)
open Lean4Lean (VLevel recName)

namespace SortObservation

inductive Answer
  | level (u : VLevel)
  | zero
  | succ (previous : Expr)
  | product (domain body : Expr)

def natural (l : VLevel) (M z s n : Expr) :=
  (Expr.const natRecName [l]).appN [M,z,s,n]

inductive Report : Expr → List Expr → Answer → Prop
  | sort {l} : Report (.sort l) [] (.level l)
  | product {A B} : Report (.forallE A B) [] (.product A B)
  | zero : Report (.const natZeroName []) [] .zero
  | succ {k} : Report (.const natSuccName []) [k] (.succ k)
  | apply {M a args out} : Report M (a::args) out → Report (.app M a) args out
  | beta {A body a args out} : Report (body.inst a) args out →
      Report (.lam A body) (a::args) out
  | equality {v u A x M z y h args out} : Report z args out →
      Report (.const (recName eqName) [v,u]) (A::x::M::z::y::h::args) out
  | initial {l M z s n args out} : Report n [] .zero → Report z args out →
      Report (.const natRecName [l]) (M::z::s::n::args) out
  | step {l M z s n k args out} : Report n [] (.succ k) →
      Report s (k::natural l M z s k::args) out →
      Report (.const natRecName [l]) (M::z::s::n::args) out

variable {x y z a : Expr} {xs ys : List Expr} {out other : Answer}

theorem Report.determinate (left : Report x xs out) (right : Report x xs other) :
    out = other := by
  induction left generalizing other with
  | sort | product => cases right; rfl
  | zero => generalize natZeroName = name at right; cases right; rfl
  | succ => generalize natSuccName = name at right; cases right; rfl
  | apply _ ih => cases right with | apply h => exact ih h
  | beta _ ih => cases right with | beta h => exact ih h
  | equality _ ih =>
    generalize recName eqName = name at right
    cases right with | equality h => exact ih h
  | initial _ _ test body =>
    generalize natRecName = name at right
    cases right with
    | initial _ h => exact body h
    | step seen _ => cases test seen
  | step _ _ test body =>
    generalize natRecName = name at right
    cases right with
    | initial seen _ => cases test seen
    | step seen h => cases test seen; exact body h

theorem spine : Report (x.appN xs) ys out ↔ Report x (xs ++ ys) out := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih =>
    rw [Expr.appN,ih,List.cons_append]
    exact ⟨fun h => by cases h; assumption,.apply⟩

def Same (x y : Expr) := ∀ xs out, Report x xs out ↔ Report y xs out

theorem Same.apply (equal : Same x y) (a : Expr) : Same (.app x a) (.app y a) := by
  intro xs out
  rw [show Expr.app x a = x.appN [a] from rfl,show Expr.app y a = y.appN [a] from rfl,spine,spine]
  exact equal _ _

theorem Same.beta (A body a : Expr) : Same (.app (.lam A body) a) (body.inst a) := by
  intro xs out
  constructor
  · intro step
    cases step with
    | apply next => cases next; assumption
  exact fun result => .apply (.beta result)

theorem Same.equality (v u : VLevel) (A x M z y h : Expr) :
    Same ((Expr.const (recName eqName) [v,u]).appN [A,x,M,z,y,h]) z := by
  intro xs out
  rw [spine]
  refine ⟨?_,.equality⟩
  intro step
  generalize recName eqName = name at step
  cases step
  assumption

theorem Same.initial (l : VLevel) (M z s n : Expr) (seen : Report n [] .zero) :
    Same (natural l M z s n) z := by
  intro xs out
  rw [natural,spine]
  refine ⟨?_,.initial seen⟩
  intro step
  generalize natRecName = name at step
  cases step with
  | initial _ h => exact h
  | step found _ => cases seen.determinate found

theorem Same.step (l : VLevel) (M z s n k : Expr) (seen : Report n [] (.succ k)) :
    Same (natural l M z s n) (s.appN [k,natural l M z s k]) := by
  intro xs out
  rw [natural,spine,spine]
  refine ⟨?_,.step seen⟩
  intro step
  generalize natRecName = name at step
  cases step with
  | initial found _ => cases seen.determinate found
  | step found h => cases seen.determinate found; exact h

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
