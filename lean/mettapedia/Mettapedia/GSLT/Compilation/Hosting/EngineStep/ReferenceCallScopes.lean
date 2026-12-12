module

public import Mathlib.Data.Finset.Basic

/-!
# Lexical scope at a shared premise use

The matching request treats the active assumptions as a set. The proof
use sees the original order of declarations and the declarations opened
by that use. A matching reset changes the active assumptions. The
receiving checker can still type the terms in their lexical scope.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.ReferenceCallScopes

inductive Change (Decl Family : Type) where
  | openDecl (declaration : Decl)
  | reset (families : List Family)

structure Scope (Decl : Type) where
  lexical : List Decl
  matching : Finset Decl

variable {Decl Family : Type} [DecidableEq Decl] [DecidableEq Family]

def Scope.apply (family : Decl → Family) (scope : Scope Decl) : Change Decl Family → Scope Decl
  | .openDecl declaration => ⟨scope.lexical ++ [declaration], insert declaration scope.matching⟩
  | .reset families => ⟨scope.lexical, scope.matching.filter fun declaration => family declaration ∉ families⟩

def run (family : Decl → Family) (scope : Scope Decl) (program : List (Change Decl Family)) : Scope Decl :=
  program.foldl (Scope.apply family) scope

/-- The reference caller can build its matching context as a list first. -/
def matching (family : Decl → Family) (active : List Decl) (program : List (Change Decl Family)) : List Decl :=
  program.foldl (fun visible change => match change with
      | .openDecl declaration => declaration :: visible
      | .reset families => visible.filter fun declaration => family declaration ∉ families) active

theorem matching_canonical (family : Decl → Family) (scope : Scope Decl)
    (program : List (Change Decl Family)) (active : List Decl) (same : active.toFinset = scope.matching) :
    (matching family active program).toFinset = (run family scope program).matching := by
  induction program generalizing scope active with
  | nil => exact same
  | cons change later ih =>
    cases change with
    | openDecl declaration =>
      simp only [matching, run, List.foldl_cons, Scope.apply]
      exact ih _ _ (by simp [same])
    | reset families =>
      simp only [matching, run, List.foldl_cons, Scope.apply]
      exact ih _ _ (by ext d; simp [← same])

/-- The relative scope receipt records openings in their written order. -/
def openings (program : List (Change Decl Family)) : List Decl :=
  program.filterMap fun change => match change with
    | .openDecl declaration => some declaration
    | .reset _ => none

theorem lexical_replay (family : Decl → Family) (scope : Scope Decl) (program : List (Change Decl Family)) :
    (run family scope program).lexical = scope.lexical ++ openings program := by
  induction program generalizing scope with
  | nil => simp [run, openings]
  | cons change later ih =>
    change (run family (scope.apply family change) later).lexical = _
    rw [ih]
    cases change <;> simp [Scope.apply, openings, List.append_assoc]

def along (family : Decl → Family) (scope : Scope Decl) (path : List (List (Change Decl Family))) : Scope Decl :=
  path.foldl (run family) scope

/-- A checker following ordered parent slots needs only the root telescope
and each selected edge's relative declarations. A shared node can still be
checked in distinct scopes when it is visited by two different paths. -/
theorem lexical_path (family : Decl → Family) (scope : Scope Decl) (path : List (List (Change Decl Family))) :
    (along family scope path).lexical = scope.lexical ++ path.flatMap openings := by
  induction path generalizing scope with
  | nil => simp [along]
  | cons edge later ih =>
    change (along family (run family scope edge) later).lexical = _
    rw [ih, lexical_replay]
    simp [List.append_assoc]

section Controls

private def first : Nat × Nat := (2, 10)
private def second : Nat × Nat := (3, 11)
private def root : Scope (Nat × Nat) := ⟨[], ∅⟩

example :
    let a := run Prod.fst root [.openDecl first, .openDecl second]
    let b := run Prod.fst root [.openDecl second, .openDecl first]
    a.matching = b.matching ∧ a.lexical ≠ b.lexical := by decide

example :
    let after := along Prod.fst root [[.openDecl first], [.openDecl second, .reset [2, 3]]]
    after.matching = ∅ ∧ after.lexical = [first, second] := by decide

end Controls

#print axioms matching_canonical
#print axioms lexical_path

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.ReferenceCallScopes
