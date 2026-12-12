module

public import Mettapedia.Logic.FiniteGroundCongruence

/-!
# When a head prefilter is complete for whole-application equality

A language can define named dispatch independently of exact term matching.
If the intended matching relation is the whole-application congruence,
however, a head prefilter needs a coverage proof. In particular, a
declared equation between compound applications does not in general
give an equation between their operators.
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.AliasHeadProjection

open Mettapedia.Logic.FiniteGroundCongruence

variable {V K Clause : Type} [DecidableEq V]

/-- In the supported fragment, a nonempty application inherits the
observer of its operator. The empty application has the empty observation. -/
def InheritsHead (shape : Shape V) (key : V → Option K) : Prop :=
  ∀ a xs, shape a = some xs → key a = xs.head?.bind key

omit [DecidableEq V] in
theorem head_congruent (shape : Shape V) (equations : Finset (V × V)) (key : V → Option K)
    (inherits : InheritsHead shape key) (preserves : ∀ p ∈ equations, key p.1 = key p.2)
    {a b : V} (proof : Entails shape equations a b) : key a = key b := by
  apply entails_respects key preserves _ proof
  intro left right xs ys lx ry arity children
  rw [inherits _ _ lx, inherits _ _ ry]
  cases xs with
  | nil =>
    have empty : ys = [] := List.length_eq_zero_iff.mp (by simpa using arity.symm)
    simp [empty]
  | cons x tail =>
    cases ys with
    | nil => simp at arity
    | cons y rest =>
      exact children (x, y) (by simp)

theorem ordered_prefilter_complete [Fintype V] [DecidableEq K]
    (shape : Shape V) (equations : Finset (V × V)) (key : V → Option K)
    (inherits : InheritsHead shape key) (preserves : ∀ p ∈ equations, key p.1 = key p.2)
    (head : Clause → V) (call : V) (clauses : List Clause) :
    (clauses.filter (fun c => decide (key (head c) = key call))).filter
        (fun c => decide ((head c, call) ∈ decidePairs shape equations)) =
      clauses.filter (fun c => decide ((head c, call) ∈ decidePairs shape equations)) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro c _
  by_cases eligible : (head c, call) ∈ decidePairs shape equations
  · have agreement := head_congruent shape equations key inherits preserves
      ((decidePairs_iff shape equations (head c) call).mp eligible)
    simp [eligible, agreement]
  · simp [eligible]

/-- This negative control has different named heads and one explicit
application equation. Both copies of an exactly matching rule would be
lost by an unconstrained head prefilter. -/
theorem compound_equation_can_bypass_named_head :
    let shape : Shape (Fin 4) := fun v =>
      if v = 0 then some [2] else if v = 1 then some [3] else none
    let equations : Finset (Fin 4 × Fin 4) := {(0, 1)}
    let key : Fin 4 → Option Bool := fun v => some (v == 1 || v == 3)
    let clauses : List (Fin 4 × Nat) := [(1, 7), (1, 7)]
    clauses.filter (fun c => decide (key c.1 = key 0)) = [] ∧
      clauses.filter (fun c => decide ((c.1, 0) ∈ decidePairs shape equations)) = clauses := by
  intro shape equations key clauses
  have included : (1, 0) ∈ decidePairs shape equations :=
    (decidePairs_iff shape equations 1 0).mpr (.symm (.given (by decide)))
  exact ⟨rfl, by simp [clauses, included]⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.AliasHeadProjection
