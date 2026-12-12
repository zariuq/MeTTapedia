module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Image

/-!
# A fixed named alias family observes appends at every member

The source step reads an ordered word of actual occurrences. For the
named, symbol-only region, the alias table supplies the literal heads
in the queried class, and wildcard heads are always examined. Separate
bucket clocks account for appended occurrences. The measurement of
clock agreement here is on natural numbers: the theorem does not
identify wraparound hashes or justify dropping a visibility check.
-/

set_option autoImplicit false
open scoped BigOperators

@[expose] public section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.NamedAliasFootprint

variable {Head Entry : Type} [DecidableEq Head]

def keys (family : Finset Head) : Finset (Option Head) :=
  insert none (family.image some)

def word (family : Finset Head) (head : Entry → Option Head)
    (catalogue : List Entry) : List Entry :=
  catalogue.filter (fun entry => decide (head entry ∈ keys family))

/-- Every key has its own clock, with None for wildcard rules.
The model here is the advance on append, not the current occupancy of
a mutable bucket. -/
def stamp (family : Finset Head) (head : Entry → Option Head)
    (appended : List Entry) : Nat :=
  ∑ key ∈ keys family, appended.countP (fun entry => decide (head entry = key))

theorem tracks_normalized_scan (family : Finset Head) (head : Entry → Option Head)
    (normalize : Head → Head) (query : Head) (exact_class : ∀ h, h ∈ family ↔ normalize h = normalize query)
    (catalogue : List Entry) :
    word family head catalogue =
      catalogue.filter (fun entry =>
        (head entry).elim true (fun h => decide (normalize h = normalize query))) := by
  apply List.filter_congr
  intro entry _
  cases head entry with
  | none => simp [keys]
  | some h => simp [keys, exact_class h]

theorem stamp_counts_word (family : Finset Head) (head : Entry → Option Head)
    (catalogue : List Entry) :
    stamp family head catalogue = (word family head catalogue).length := by
  induction catalogue with
  | nil => simp [stamp, word]
  | cons entry rest ih =>
    simp only [stamp, List.countP_cons, Finset.sum_add_distrib]
    rw [← stamp, ih]
    have count :
        (∑ key ∈ keys family, if decide (head entry = key) then 1 else 0) =
          if head entry ∈ keys family then 1 else 0 := by
      simp
    rw [count]
    by_cases hit : head entry ∈ keys family <;> simp [word, hit, Nat.add_comm]

/-- Within an unchanged alias family and an unchanged old prefix,
the new observation is the old ordered word exactly when no watched
bucket clock advances. An equal-looking appended copy still advances
its clock. -/
theorem reuse_iff_stamp_unchanged (family : Finset Head) (head : Entry → Option Head)
    (earlier appended : List Entry) :
    word family head (earlier ++ appended) = word family head earlier ↔
      stamp family head (earlier ++ appended) = stamp family head earlier := by
  rw [stamp_counts_word, stamp_counts_word]
  constructor
  · intro same
    exact congrArg List.length same
  · intro len
    have emptyLen : (word family head appended).length = 0 := by
      simp only [word, List.filter_append, List.length_append] at len
      exact Nat.add_left_cancel (len.trans (Nat.add_zero _).symm)
    have empty := List.length_eq_zero_iff.mp emptyLen
    have split : word family head (earlier ++ appended) =
        word family head earlier ++ word family head appended := List.filter_append earlier appended
    rw [split, empty, List.append_nil]

section Controls

theorem unrelated_append_preserves_word :
    let origin : List (Option Nat × Nat) := [(some 1, 10), (none, 30), (some 2, 20)]
    let family : Finset Nat := {1, 2}
    stamp family Prod.fst (origin ++ [(some 3, 99)]) = stamp family Prod.fst origin ∧
      word family Prod.fst (origin ++ [(some 3, 99)]) = origin := by
  decide_cbv

theorem alias_peer_and_wildcard_are_not_literal_only :
    let origin : List (Option Nat × Nat) := [(some 1, 10), (none, 30), (some 2, 20)]
    let family : Finset Nat := {1, 2}
    stamp ({1} : Finset Nat) Prod.fst (origin ++ [(some 2, 20)]) =
      stamp {1} Prod.fst origin ∧
      stamp family Prod.fst (origin ++ [(some 2, 20), (none, 30)]) ≠
        stamp family Prod.fst origin ∧
      word family Prod.fst (origin ++ [(some 2, 20), (none, 30)]) =
        origin ++ [(some 2, 20), (none, 30)] := by
  decide_cbv

end Controls
end Mettapedia.Languages.MeTTa.SpaceTheory.NamedAliasFootprint
