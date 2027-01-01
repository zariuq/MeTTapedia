module

public import Mettapedia.GSLT.Parsing.ScopedGrammarLevels

/-!
# Directional precedence and strict operand contexts

A required bound is inclusive. A source admitting priorities strictly
below q uses a descending bound of q - 1 when q is positive. At zero
it has a separate atom-only mode. This also separates the absence of
all applications from the zero bound, which still permits juxtaposition.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.ScopedGrammar

open Mettapedia.GSLT.Readers.MM0.Math (Prec)

inductive Direction
  | ascending | descending
  deriving DecidableEq, Repr

namespace Direction

def permits : Direction → Prec → Prec → Bool
  | .ascending, bound, actual => bound.le actual
  | .descending, bound, actual => actual.le bound

/-- Strengthening by one level, when representable by a single
inclusive bound. There is no greatest finite precedence below max. -/
def tighter : Direction → Prec → Option Prec
  | .ascending,.num n => some (.num (n+1))
  | .descending,.num (n+1) => some (.num n)
  | _,_ => none

theorem tighter_none {dir : Direction} {p : Prec} :
    dir.tighter p = none ↔ p = .max ∨ (dir = .descending ∧ p = .num 0) := by
  cases dir <;> rcases p with (_ | _) | _ <;> simp [tighter]

theorem strict {dir : Direction} {p q : Prec} (step : dir.tighter p = some q) (x : Prec) :
    dir.permits q x = true ↔ dir.permits p x = true ∧ x ≠ p := by
  cases dir <;> rcases p with (_ | n) | _ <;> cases step <;> cases x <;>
    simp [permits,Prec.le] <;> omega

theorem no_last_finite :
    ¬ ∃ bound, ∀ x, descending.permits bound x = true ↔ x ≠ .max := by
  rintro ⟨(_ | _),all⟩
  · rename_i n
    have := (all (.num (n+1))).mpr (by nofun)
    simp [permits,Prec.le] at this
  · exact (all .max).mp rfl rfl

end Direction

inductive Threshold
  | atoms
  | through (level : Prec)
  deriving DecidableEq, Repr

def request : Nat → Threshold
  | 0 => .atoms
  | q+1 => .through (.num q)

inductive Item
  | atom
  | juxtaposition
  | operator (level : Prec)
  deriving DecidableEq, Repr

def Threshold.allows : Threshold → Item → Bool
  | _,.atom => true
  | .atoms,_ => false
  | .through _,.juxtaposition => true
  | .through q,.operator p => Direction.descending.permits q p

theorem atom (q : Nat) : (request q).allows .atom = true := by cases q <;> rfl

theorem juxtaposition (q : Nat) :
    (request q).allows .juxtaposition ↔ 0 < q := by cases q <;> simp [request,Threshold.allows]

theorem precision (q p : Nat) :
    (request q).allows (.operator (.num p)) ↔ p < q := by
  cases q <;> simp [request,Threshold.allows,Direction.permits,Prec.le]

theorem strict_max (q : Nat) : (request q).allows (.operator .max) = false := by cases q <;> rfl

/-- On finite arguments within the earlier inversion's range the
comparison gives exactly the same decision. The direct bound itself
has no finite cap. -/
theorem inverse_comparison {p q k : Nat} (op : p ≤ k) (limit : q ≤ k+1) :
    Levels.test k (.num p) (.num q) = some ((request q).allows (.operator (.num p))) := by
  rw [Levels.decision op limit,Option.some.injEq,Bool.eq_iff_iff,precision,decide_eq_true_eq]

structure Operands where
  left : Option Prec
  right : Option Prec
  deriving DecidableEq, Repr

/-- Megalodon's trailing step has already parsed the left operand.
Both infix forms retain its inclusive bound. Their right operands
have different recursive requests. -/
def operands (p : Prec) : Fixity → Option Operands
  | .pre => some ⟨none,some p⟩
  | .postfix => some ⟨some p,none⟩
  | .right => some ⟨some p,some p⟩
  | .plain | .left => do
    let tighter ← Direction.descending.tighter p
    return ⟨some p,some tighter⟩

def emit (g : Limits) (kind : Fixity) (p : Nat) : Option Operands :=
  if g.allows kind.owner p then operands (.num p) kind else none

variable {g : Limits} {p q : Nat} {kind : Fixity} {op : Operands}

theorem emit_iff : (emit g kind p).isSome ↔ g.allows kind.owner p := by
  by_cases ok : g.allows kind.owner p
  · obtain ⟨low,_,_⟩ := Limits.allows_iff.mp ok
    cases p with
    | zero => omega
    | succ p => cases kind <;> simp only [emit,ok,ite_true,iff_true] <;> rfl
  · simp [emit,ok]

theorem left_exact (sent : emit g kind p = some op) :
    op.left = if kind.phase = .trailing then some (.num p) else none := by
  have yes := emit_iff.mp (Option.isSome_iff_exists.mpr ⟨_,sent⟩)
  have low := (Limits.allows_iff.mp yes).1
  cases p with
  | zero => omega
  | succ p =>
    rw [emit,ite_eq_left yes] at sent
    cases kind <;> cases sent <;> rfl

theorem right_exact (sent : emit g kind p = some op) :
    op.right.map Threshold.through = (kind.operand p).map request := by
  have yes := emit_iff.mp (Option.isSome_iff_exists.mpr ⟨_,sent⟩)
  have low := (Limits.allows_iff.mp yes).1
  cases p with
  | zero => omega
  | succ p =>
    rw [emit,ite_eq_left yes] at sent
    cases kind <;> cases sent <;> rfl

theorem right_decision {level : Prec} (sent : emit g kind p = some op)
    (rhs : op.right = some level) (r : Nat) :
    Direction.descending.permits level (.num r) ↔
      r < p ∨ (r = p ∧ kind.owner ≠ .nonright) := by
  have yes := emit_iff.mp (Option.isSome_iff_exists.mpr ⟨_,sent⟩)
  have low := (Limits.allows_iff.mp yes).1
  cases p with
  | zero => omega
  | succ p =>
    rw [emit,ite_eq_left yes] at sent
    cases kind <;> cases sent <;> cases rhs <;>
      simp [Direction.permits,Prec.le,Fixity.owner] <;> omega

theorem no_zero (g : Limits) (op : Fixity) : emit g op 0 = none := by
  simp [emit,Limits.allows]

theorem zero_boundary :
    (request 0).allows .atom = true ∧ (request 0).allows .juxtaposition = false ∧
    (request 1).allows .juxtaposition = true ∧
    (∀ p, (request 1).allows (.operator (.num p)) = true ↔ p = 0) ∧
    emit megalodon .left 1 = some ⟨some (.num 1),some (.num 0)⟩ := by
  refine ⟨rfl,rfl,rfl,?_,rfl⟩
  intro p
  rw [precision]
  omega

end Mettapedia.GSLT.Parsing.ScopedGrammar
