module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StrategyReadFootprint
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressRelabeling

/-!
# Retain an occurrence address through authorized writes

Agreeing values at the endpoints do not prove continuous occurrence
identity. The optional history check instead uses the actual edit
word. A disjoint write is harmless; a write strictly below a protected
ancestor retains the ancestor, but can change its value. Replacing
or erasing the occurrence itself does not earn this licence.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OccurrenceRetention

open Publication StrategyReads

variable {O : Type} [DecidableEq O]

def retained (a : Address O) (edits : List (Write O)) : Bool :=
  edits.all (independent (a,.shape))

def allRetained (as_ : List (Address O)) (edits : List (Write O)) : Bool :=
  as_.all fun a => retained a edits

theorem retained_append (a : Address O) (left right : List (Write O)) :
    retained a (left++right) = (retained a left && retained a right) := by
  simp [retained,List.all_append]

theorem all_retained_append (as_ : List (Address O)) (left right : List (Write O)) :
    allRetained as_ (left++right) = (allRetained as_ left && allRetained as_ right) := by
  unfold allRetained
  induction as_ with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.all_cons]
    rw [ih,retained_append]
    ac_rfl

theorem retained_live {s t : Store O} {can : Write O → Bool} {edits : List (Write O)}
    (ran : Batch can s edits t) (a : Address O) (keep : retained a edits = true) :
    (t.read a).isSome = (s.read a).isSome := by
  have stable := read_batch_stable ran (a,.shape) (List.all_eq_true.mp keep)
  have live := congrArg Option.isSome stable
  simpa only [store,observe,Option.isSome_map] using live

theorem retained_prefix {s t : Store O} {can : Write O → Bool}
    {done rest : List (Write O)} (ran : Batch can s done t) (a : Address O)
    (keep : retained a (done++rest) = true) :
    (t.read a).isSome = (s.read a).isSome := by
  rw [retained_append] at keep
  exact retained_live ran a (Bool.and_eq_true_iff.mp keep).1

theorem does_not_keep {as_ : List (Address O)} {edits : List (Write O)} {a : Address O} {e : Write O}
    (tracked : a ∈ as_) (written : e ∈ edits) (crossed : independent (a,.shape) e = false) :
    allRetained as_ edits = false := by
  cases h : allRetained as_ edits with
  | false => rfl
  | true =>
    have yes := List.all_eq_true.mp (List.all_eq_true.mp h a tracked) e written
    rw [crossed] at yes
    cases yes

private theorem independent_relabel {P : Type} [DecidableEq P] (e : O ≃ P)
    (a : Address O) (w : Write O) :
    independent (AddressRelabeling.address e a,.shape) (AddressRelabeling.write e w) =
      independent (a,.shape) w := by
  unfold independent
  rw [AddressRelabeling.write_address,AddressRelabeling.separated_relabel]
  apply congrArg (fun b : Bool => separated w.address a || b)
  cases w with
  | erase _ | insert _ _ => rfl
  | put loc value =>
    change (decide (e loc.1 = e a.1) && below a.2 loc.2) =
      (decide (loc.1 = a.1) && below a.2 loc.2)
    simp

theorem retained_relabel {P : Type} [DecidableEq P] (e : O ≃ P)
    (a : Address O) (edits : List (Write O)) :
    retained (AddressRelabeling.address e a) (edits.map (AddressRelabeling.write e)) =
      retained a edits := by
  simp only [retained,List.all_map,Function.comp_def,independent_relabel]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OccurrenceRetention
