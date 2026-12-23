module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.TupleLookup

/-!
# Constructor fields followed by a fixed marker

Recover the leading fields and the value of the trailing literal
from a successful match, even in the presence of old bindings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open SpaceSemantics (matchValue matchBinding ValueMatches)

variable {b env : Subst} {head : String} {names : List String} {fields : List Atom}

variable {marker value : Atom}

theorem matched_marker (arity : names.length = fields.length)
    (literal : SpaceSemantics.Literal marker)
    (matched : ValueMatches b (names.map Atom.var ++ [marker]) (fields ++ [value]) env) :
    names.map env.lookup = fields.map some ∧ value = marker := by
  induction names generalizing b fields with
  | nil =>
    cases fields with
    | cons => cases arity
    | nil =>
      cases matched with
      | cons h _ => exact ⟨rfl,(match_literal literal (SpaceSemantics.matchValue_complete h)).1⟩
  | cons n ns ih =>
    cases fields with
    | nil => cases arity
    | cons v vs =>
      cases matched with
      | cons h t =>
        have here := t.lookupExtends _ _ (matched_variable (SpaceSemantics.matchValue_complete h))
        rw [List.map_cons,List.map_cons,here]
        have result := ih (Nat.succ.inj arity) t
        exact ⟨congrArg (some v :: ·) result.1,result.2⟩

theorem bound_marker (ordinary : head ≠ "cons") (data : head ≠ "quote")
    (arity : names.length = fields.length) (literal : SpaceSemantics.Literal marker)
    (matched : matchBinding b (form head (names.map Atom.var ++ [marker]))
      (form head (fields ++ [value])) = some env) :
    names.map env.lookup = fields.map some ∧ value = marker := by
  rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by simp [form,data]),
    match_tuple ordinary] at matched
  exact matched_marker arity literal (SpaceSemantics.matchValues_sound matched)

end Mettapedia.Languages.MeTTa.PeTTa.Serial

