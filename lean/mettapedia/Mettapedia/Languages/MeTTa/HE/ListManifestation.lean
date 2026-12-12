module

public import Mettapedia.GSLT.LanguageDef.Collections.CoreList.Contract
public import Mettapedia.Languages.MeTTa.OSLFCore.Atom

/-!
# HE expressions manifest the core list

HE's sequence operators read the elements of an expression. Their list
contract does not require another dialect's term representation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.CoreList

open Mettapedia.Languages.MeTTa.OSLFCore

/-- HE's own sequence operations: `size-atom`, `index-atom`, `car-atom`,
`cdr-atom`, on expressions. -/
def he : Manifestation Atom where
  write := .expression
  read | .expression xs => some xs | _ => none
  length | .expression xs => some xs.length | _ => none
  nth | .expression xs, i => xs[i]? | _, _ => none
  head | .expression (x :: _) => some x | _ => none
  tail | .expression (_ :: xs) => some (.expression xs) | _ => none

theorem he_contract : Contract he where
  read_write _ := rfl
  write_read t xs accepted := by
    cases t <;> simp [he] at accepted
    rw [accepted]; rfl
  length_write _ := rfl
  nth_write _ _ := rfl
  head_write xs := by cases xs <;> rfl
  tail_write _ _ := rfl

mutual
/-- HE's printed form, as tokens. -/
def heTokens : Atom → List String
  | .symbol s => [s]
  | .var v => ["$" ++ v]
  | .grounded g => [toString g]
  | .expression xs => "(" :: heTokensList xs ++ [")"]

def heTokensList : List Atom → List String
  | [] => []
  | x :: xs => heTokens x ++ heTokensList xs
end

theorem heTokensList_eq (xs : List Atom) : heTokensList xs = (xs.map heTokens).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [heTokensList, ih]

/-- HE prints the elements in order, between parentheses. -/
theorem he_print (xs : List Atom) :
    heTokens (he.write xs) = "(" :: (xs.map heTokens).flatten ++ [")"] := by
  simp [he, heTokens, heTokensList_eq]

end Mettapedia.GSLT.LanguageDef.Collections.CoreList
