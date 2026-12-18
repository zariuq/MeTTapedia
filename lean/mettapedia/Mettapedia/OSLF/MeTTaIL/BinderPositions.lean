module

public import Mathlib.Data.List.Basic

/-!
# Argument selection for an implicit binder telescope

Scopes are listed inside out. A complete naming can express an exchange.
An anonymous argument supplied by an implicit function field uses its
local position. When names differ, the common outer telescope can be
used if every shared label stays at its position. Partial exchanges
cannot be completed by guessing.

Lexical occurrences of a bound variable are resolved earlier. Here a
name is a label on a dependency of a schematic parameter. The use of
a parameter and the recovery of its value are separate questions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.BinderPositions

abbrev Scope := List (Option String)

/-- Several anonymous slots have distinct positions. Shadowing concerns
only a repeated *name*. -/
def Unambiguous (xs : Scope) := xs.Pairwise fun x y => x = none ∨ x ≠ y

instance (xs : Scope) : Decidable (Unambiguous xs) :=
  inferInstanceAs (Decidable (xs.Pairwise fun x y => x = none ∨ x ≠ y))

def index (ys : Scope) (x : String) := ys.findIdx? (· == some x)

def slot (ys : Scope) (x : Option String) (i : Nat) : Option Nat :=
  (x.bind (index ys)).orElse fun _ => if ys[i]? = some none then some i else none

def named (xs ys : Scope) : Option (List Nat) :=
  xs.zipIdx.mapM fun v => slot ys v.1 v.2

def aligned (xs ys : Scope) : Bool :=
  xs.zipIdx.all fun v =>
    (v.1.bind (index ys)).all (· == ys.length - xs.length + v.2)

def positions (k d : Nat) := (List.range k).map fun i => d - k + i

def select (xs ys : Scope) : Option (List Nat) :=
  match named xs ys with
  | some args => some args
  | none =>
    if xs.length ≤ ys.length ∧ Unambiguous xs ∧ Unambiguous ys ∧ aligned xs ys
    then some (positions xs.length ys.length)
    else none

/-- A freshness projection can close only the named slots it has
retained. When the telescope is whole, alpha-renaming at a positional
use is also admissible. -/
def arguments (anchored : Bool) (xs ys : Scope) : Option (List Nat) :=
  if anchored then named xs ys else select xs ys

theorem selected {xs ys : Scope} {anchored : Bool} {js : List Nat} :
    arguments anchored xs ys = some js ↔
      select xs ys = some js ∧ (anchored → named xs ys = some js) := by
  cases anchored with
  | false => simp [arguments]
  | true =>
    simp [arguments]
    intro namedSite
    simp [select,namedSite]

end Mettapedia.OSLF.MeTTaIL.BinderPositions
