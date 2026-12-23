module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.TupleLookup
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Inspection

/-!
# Recover a record from a successful binding

The fields of a matched record are the readings of the pattern names
in the resulting environment. Earlier bindings need not be fresh.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open SpaceSemantics (matchValue matchBinding)

variable {b env : Subst} {head x y : String} {names : List String} {v : Atom}

theorem matched_fields (ordinary : head ≠ "cons")
    (matched : matchValue b (form head (names.map Atom.var)) v = some env) :
    ∃ fields, v = form head fields ∧ names.map env.lookup = fields.map some := by
  obtain ⟨fields,rfl,_⟩ := matched_form ordinary matched
  exact ⟨_,rfl,matched_tuple ordinary matched⟩

theorem bound_fields (ordinary : head ≠ "cons") (data : head ≠ "quote")
    (matched : matchBinding b (form head (names.map Atom.var)) v = some env) :
    ∃ fields, v = form head fields ∧ names.map env.lookup = fields.map some := by
  rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by simp [form,data])] at matched
  exact matched_fields ordinary matched

theorem bound_pair (ordinary : head ≠ "cons") (data : head ≠ "quote")
    (matched : matchBinding b (form head [.var x,.var y]) v = some env) :
    ∃ a c, v = form head [a,c] ∧ env.lookup x = some a ∧ env.lookup y = some c := by
  obtain ⟨fields,rfl,observed⟩ := bound_fields (names := [x,y]) ordinary data matched
  have count : fields.length = 2 := by simpa using congrArg List.length observed.symm
  obtain _ | ⟨a,rest⟩ := fields
  · contradiction
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj count)
  exact ⟨a,c,rfl,by simpa using observed⟩

/-- Two successful bindings using the same final readings agree
on the entire record, including repeated fields. -/
theorem bound_unique {b' env' : Subst} {w : Atom} (ordinary : head ≠ "cons") (data : head ≠ "quote")
    (a : matchBinding b (form head (names.map Atom.var)) v = some env)
    (c : matchBinding b' (form head (names.map Atom.var)) w = some env')
    (same : ∀ k ∈ names, env.lookup k = env'.lookup k) : v = w := by
  obtain ⟨xs,rfl,l⟩ := bound_fields ordinary data a
  obtain ⟨ys,rfl,r⟩ := bound_fields ordinary data c
  have eq : xs.map some = ys.map some := l.symm.trans ((List.map_congr_left same).trans r)
  exact congrArg (form head) (List.map_injective_iff.mpr (fun _ _ h => Option.some.inj h) eq)

end Mettapedia.Languages.MeTTa.PeTTa.Serial
