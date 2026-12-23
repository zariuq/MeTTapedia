module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Constructors
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Bindings

/-!
# Looking up the fields of a matched record

After matching a tuple of variables, reading them in the final
environment recovers the fields in order. A repeated variable forces
an equality even when it was already bound before the match.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open SpaceSemantics (matchValue matchBinding ValueMatches)

variable {b env : Subst} {head : String} {names : List String} {fields : List Atom}

theorem matched_list (matched : ValueMatches b (names.map Atom.var) fields env) :
    names.map env.lookup = fields.map some := by
  induction names generalizing b fields with
  | nil => cases matched; rfl
  | cons n ns ih =>
    cases matched with
    | cons h t =>
      have here := t.lookupExtends _ _ (matched_variable (SpaceSemantics.matchValue_complete h))
      rw [List.map_cons,List.map_cons,here,ih t]

theorem matched_tuple (ordinary : head ≠ "cons")
    (matched : matchValue b (form head (names.map Atom.var)) (form head fields) = some env) :
    names.map env.lookup = fields.map some := by
  rw [match_tuple ordinary] at matched
  exact matched_list (SpaceSemantics.matchValues_sound matched)

theorem bound_tuple (ordinary : head ≠ "cons") (data : head ≠ "quote")
    (matched : matchBinding b (form head (names.map Atom.var)) (form head fields) = some env) :
    names.map env.lookup = fields.map some := by
  rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by simp [form,data])] at matched
  exact matched_tuple ordinary matched

theorem repeated_field {x y : Atom} {n : String}
    (matchAt : matchValue b (form "Edge" [.var n,.var n]) (form "Edge" [x,y]) = some env) :
    x = y := by
  have values := matched_tuple (names := [n,n]) (by decide) matchAt
  simp at values
  exact Option.some.inj (values.1.symm.trans values.2)

end Mettapedia.Languages.MeTTa.PeTTa.Serial

