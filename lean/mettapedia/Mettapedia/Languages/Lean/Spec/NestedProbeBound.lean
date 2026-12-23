module

public import Mettapedia.Languages.Lean.Spec.NestedBudget
import Mettapedia.OSLF.MeTTaIL.DecimalNames
import Mathlib.Data.List.Nodup
import all Init.Meta.Defs
import all Init.Prelude

/-!
# Finite bounds for fresh nested names

Each individual probe examines a distinct candidate. This
remains true for numeric names and names with macro scopes.
A finite list covering the occupied names in that sequence
therefore gives a sufficient bound, even if it has duplicates
or includes irrelevant entries.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open _root_.Lean (Name MacroScopesView)
open Mettapedia.OSLF.MeTTaIL.DecimalNames (prefixed_injective)

private theorem append_left {x y : Name} (z : Name)
    (same : Name.appendCore x z = Name.appendCore y z) : x = y := by
  induction z with
  | anonymous => exact same
  | str _ _ ih => exact ih (Name.str.inj same).1
  | num _ _ ih => exact ih (Name.num.inj same).1

private theorem digits_left {x y : Name} (ds : List Lean.MacroScope)
    (same : ds.foldl Name.mkNum x = ds.foldl Name.mkNum y) : x = y := by
  induction ds generalizing x y with
  | nil => exact same
  | cons _ _ ih => exact (Name.num.inj (ih same)).1

private theorem restore_left (view : MacroScopesView) {x y : Name}
    (same : { view with name := x }.review = { view with name := y }.review) : x = y := by
  obtain ⟨_,before,context,scopes⟩ := view
  cases scopes with
  | nil => exact same
  | cons a rest =>
    have root := digits_left
      (x := Name.mkStr (Name.appendCore (Name.appendCore (Name.mkStr x "_@") before) context) "_hyg")
      (y := Name.mkStr (Name.appendCore (Name.appendCore (Name.mkStr y "_@") before) context) "_hyg")
      (a::rest) same
    exact (Name.str.inj (append_left before (append_left context (Name.str.inj root).1))).1

private def suffix (name : Name) (i : Nat) :=
  match name with
  | .str p s => Name.str p (s ++ "_" ++ toString i)
  | _ => Name.str name ("_" ++ toString i)

private theorem suffix_injective (name : Name) {i j : Nat}
    (equal : suffix name i = suffix name j) : i = j := by
  cases name with
  | str _ s => exact prefixed_injective (s ++ "_") (Name.str.inj equal).2
  | _ => exact prefixed_injective "_" (Name.str.inj equal).2

theorem candidate_injective (I : Name) : Function.Injective (candidate I) := by
  intro i j equal
  unfold candidate Name.modifyBase at equal
  split at equal
  · exact suffix_injective _ (restore_left _ equal)
  · exact suffix_injective _ equal

variable {E : Env} {I : Name} {start fuel : Nat}

theorem exhausted_iff :
    nextName E I fuel start = .error .exhausted ↔
      ∀ i < fuel, (E.lookup (candidate I (start+i))).isSome = true := by
  induction fuel generalizing start with
  | zero => simp [nextName]
  | succ k ih =>
    rw [nextName]
    cases found : E.lookup (candidate I start) with
    | none =>
      constructor
      · intro failed; cases failed
      · intro covered
        have present := covered 0 (Nat.zero_lt_succ k)
        rw [Nat.add_zero,found] at present
        cases present
    | some row =>
      rw [ih]
      constructor
      · intro rest i bound
        cases i with
        | zero => rw [Nat.add_zero,found];rfl
        | succ i =>
          rw [show start+(i+1) = start+1+i by omega]
          exact rest i (by omega)
      · intro full i bound
        rw [show start+1+i = start+(i+1) by omega]
        exact full (i+1) (by omega)

theorem probes_sufficient (occupied : List Name)
    (covers : ∀ i < fuel, (E.lookup (candidate I (start+i))).isSome = true →
      candidate I (start+i) ∈ occupied) (enough : occupied.length < fuel) :
    ∃ n k, nextName E I fuel start = .ok (n,k) := by
  have found : nextName E I fuel start ≠ .error .exhausted := by
    intro impossible
    have all := exhausted_iff.mp impossible
    have injective : Function.Injective (fun i => candidate I (start+i)) :=
      fun _ _ h => Nat.add_left_cancel (candidate_injective I h)
    have distinct : ((List.range fuel).map fun i => candidate I (start+i)).Nodup :=
      List.nodup_range.map injective
    have len := distinct.length_le_of_subset (l₂ := occupied) (by
      intro x member
      obtain ⟨i,inside,rfl⟩ := List.mem_map.mp member
      have bound := List.mem_range.mp inside
      exact covers i bound (all i bound))
    rw [List.length_map,List.length_range] at len
    omega
  suffices ∀ n k, nextName E I n k ≠ .error .exhausted →
      ∃ name j, nextName E I n k = .ok (name,j) from this fuel start found
  intro n
  induction n with
  | zero => exact fun _ neq => (neq rfl).elim
  | succ _ ih =>
    intro k neq
    rw [nextName] at neq ⊢
    split at neq
    · exact ⟨_,_,rfl⟩
    · exact ih _ neq

end Mettapedia.Languages.Lean.Spec.Nested
