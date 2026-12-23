module

public import Mettapedia.Machines.Cursor.ListCells
public import Mettapedia.Data.List.OrderedPrefilter

/-!
# A common index for bare tags and applied constructors

Index a rigid atom and an expression beginning with that atom under
one key. Keys represent distinct rigid literals. The input to the index
is the dereferenced argument at the time of selection. A logical cell,
a variable and an unknown first element all leave the search open.

An index hit is only a candidate. The original matching operation still
decides the shape, arity, arguments and any repeated variables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstructorIndex

open Cursor.ListCells
open Mettapedia.Data.List.OrderedPrefilter (filter_flatMap_eq_iff)

def key : Tm → Option ℕ
  | .sym n | .expr (.sym n :: _) => some n
  | _ => none

def keep (query row : Tm) : Bool :=
  match key query, key row with
  | some i, some j => i == j
  | _, _ => true

private def observed : PT → Option ℕ
  | .atom n | .cons (.atom n) _ => some n
  | _ => none

/-- Substitution can reveal a tag, but it cannot change one already
read from a rigid position. -/
private theorem stable {x : Tm} {p : PT} {n : ℕ} (θ : ℕ → PT)
    (visible : key x = some n) (read : x.denote = some p) :
    observed (p.subst θ) = some n := by
  cases x with
  | var | tag => contradiction
  | sym i =>
    cases Option.some.inj visible
    cases Option.some.inj read
    rfl
  | expr xs =>
    cases xs with
    | nil => contradiction
    | cons h tail =>
      cases h with
      | var | tag | expr => contradiction
      | sym i =>
        cases Option.some.inj visible
        rw [Tm.denote_expr (by simp [Tm.IsCell,Tm.cell]),Tm.denoteList_cons] at read
        obtain ⟨_,_,hd,_,rfl⟩ := PT.map₂_cons_eq_some read
        cases Option.some.inj hd
        rfl

theorem retained {query row : Tm} {θ : ℕ → PT} (matched : Unifies θ query row) :
    keep query row = true := by
  obtain ⟨p,q,left,right,equal⟩ := matched
  unfold keep
  split
  · rename_i i j hi hj
    have same := stable θ hi left
    rw [equal,stable θ hj right] at same
    exact beq_iff_eq.mpr (Option.some.inj same.symm)
  · rfl

/-- The order of answers, duplicates and multi-answer clauses are
preserved for any fixed producer that emits only on a matching head. -/
theorem ordered {Row Answer : Type} (query : Tm) (head : Row → Tm)
    (rows : List Row) (run : Row → List Answer)
    (sound : ∀ r ∈ rows, run r ≠ [] → ∃ θ, Unifies θ query (head r)) :
    (rows.filter fun r => keep query (head r)).flatMap run = rows.flatMap run := by
  apply (filter_flatMap_eq_iff _ _ _).mpr
  intro r mem answers
  obtain ⟨_,matched⟩ := sound r mem answers
  exact retained matched

theorem retained_after_substitution {ρ : ℕ → Tm} {ρ' θ : ℕ → PT}
    (env : Represents ρ ρ') {q r : Tm}
    (solution : Unifies (fun w => (ρ' w).subst θ) q r) :
    keep (q.subst ρ) (r.subst ρ) = true :=
  retained ((unifies_subst env θ q r).mpr solution)

example : keep (.sym 3) (.expr [.sym 4,.var 0]) = false := by decide
example : keep (.expr [.var 0]) (.sym 7) = true := by decide
example : keep (.cell (.sym 3) (.var 0)) (.expr [.sym 4]) = true := by decide

/-- A common key alone cannot witness unification. -/
example : keep (.sym 3) (.expr [.sym 3]) = true ∧
    ¬ ∃ θ, Unifies θ (.sym 3) (.expr [.sym 3]) := by
  refine ⟨by decide,?_⟩
  rintro ⟨θ,p,q,hp,hq,eq⟩
  have left : PT.atom 3 = p := Option.some.inj hp
  have right : PT.cons (.atom 3) .nil = q := Option.some.inj hq
  subst p q
  contradiction

end Mettapedia.Machines.ConstructorIndex
