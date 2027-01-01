module

public import Mettapedia.GSLT.Compilation.BottomUp.ColumnSelection
public import Mettapedia.Languages.MeTTa.PeTTa.DeclarativeSpec

/-!
# Shared list tests for the PeTTa pattern language

A constructor key is an observation of an argument. Nil, a nonempty
expression and a scalar value are disjoint. Both a fixed nonempty
expression pattern and the open pattern `(cons first rest)` have the
same first test. Their later tests differ. A whole argument vector is
never itself read through this list view.

The test does not bind variables. The ordinary matcher can still reject
a candidate, for example when it sees a different value for a variable
that a previous column bound. No binding may be inferred from a failed
or a skipped row.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Columns.PeTTa

open Mettapedia.GSLT.LanguageDef.OrderedPatternMatrixCompilation
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open SpaceSemantics (matchValue)

inductive View where
  | scalar (value : Atom)
  | nil
  | cons
  deriving DecidableEq

def contents : List (Subject View) → Subject View
  | [] => .node .nil []
  | first :: rest => .node .cons [first, contents rest]

def inspect : Atom → Subject View
  | .expression xs => contents (xs.map inspect)
  | t => .node (.scalar t) []

def fixed : List (Pattern View) → Pattern View
  | [] => .node .nil []
  | first :: rest => .node .cons [first, fixed rest]

def lower : Atom → Pattern View
  | .var _ => .wildcard
  | .expression [.symbol "cons", x, xs] => .node .cons [lower x, lower xs]
  | .expression xs => fixed (xs.map lower)
  | t => .node (.scalar t) []

theorem plain {ps : List Atom} (ordinary : ∀ a b, ps ≠ [.symbol "cons", a, b]) :
    lower (.expression ps) = fixed (ps.map lower) := by
  unfold lower
  split <;> simp_all

private theorem fixed_fields (ps : List (Pattern View)) (vs : List (Subject View)) :
    structuralMatch (fixed ps) (contents vs) = structuralMatchList ps vs := by
  induction ps generalizing vs with
  | nil => cases vs <;> simp [fixed, contents, structuralMatch, structuralMatchList]
  | cons p ps ih =>
    cases vs <;> simp [fixed, contents, structuralMatch, structuralMatchList, ih]

mutual

theorem successful {p : Atom} {env result : Subst} {x : Atom}
    (hit : matchValue env p x = some result) :
    structuralMatch (lower p) (inspect x) = true := by
  cases p with
  | var name => cases x <;> simp [lower, inspect, structuralMatch]
  | symbol s =>
    rw [SpaceSemantics.matchValue_literal (.symbol s)] at hit
    split at hit
    · subst x
      simp [inspect, lower, structuralMatch, structuralMatchList]
    · cases hit
  | grounded v =>
    rw [SpaceSemantics.matchValue_literal (.grounded v)] at hit
    split at hit
    · subst x
      simp [inspect, lower, structuralMatch, structuralMatchList]
    · cases hit
  | expression ps =>
    by_cases special : ∃ a b, ps = [.symbol "cons", a, b]
    · obtain ⟨a, b, rfl⟩ := special
      cases x with
      | expression xs =>
        cases xs with
        | nil => simp [matchValue] at hit
        | cons h t =>
          rw [matchValue] at hit
          obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp hit
          have head := successful (p := a) first
          have tail := successful (p := b) rest
          rw [inspect] at tail
          rw [lower, inspect, List.map_cons, contents]
          simp [structuralMatch, structuralMatchList, head, tail]
      | _ => simp [matchValue] at hit
    push Not at special
    cases x with
    | expression vs =>
      rw [SpaceSemantics.matchValue_expression_of_not_cons _ _ _ special] at hit
      rw [plain special, inspect, fixed_fields]
      exact successful_fields hit
    | _ => unfold matchValue at hit; split at hit <;> simp_all
termination_by sizeOf p

theorem successful_fields {ps vs : List Atom} {env result : Subst}
      (hit : matchValue.matchValues env ps vs = some result) :
      structuralMatchList (ps.map lower) (vs.map inspect) = true := by
    cases ps with
    | nil =>
      cases vs with
      | nil => rfl
      | cons => simp [matchValue.matchValues] at hit
    | cons p ps =>
      cases vs with
      | nil => simp [matchValue.matchValues] at hit
      | cons v vs =>
        rw [matchValue.matchValues] at hit
        obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp hit
        rw [List.map_cons, List.map_cons, structuralMatchList, successful first,
          successful_fields rest]
        rfl
termination_by sizeOf ps

end

end Mettapedia.GSLT.Compilation.BottomUp.Columns.PeTTa
