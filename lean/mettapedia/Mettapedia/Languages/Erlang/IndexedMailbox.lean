module

public import Mettapedia.Languages.Erlang.MailboxSelection
public import Mettapedia.Machines.SelectiveReceive

/-!
# Indexed selective receive with the original residual mailbox

An index can classify an occurrence under a rigid key or leave it
unclassified. A request searches its own class and the unclassified
class, testing the full pattern and guard on each candidate. The earlier
successful occurrence wins. Its stamp identifies exactly what leaves.

The result includes the entire unconsumed sequence of payloads. Stamps
may have gaps, and equal payloads can have different stamps. This model
assumes a fixed selector during the observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Erlang.Mailbox
open Mettapedia.Machines.SelectiveReceive

universe u v w
variable {α : Type u} {β : Type v} {κ : Type w} [DecidableEq κ]

def commit (select : α → Option β) (rows : List (α × Nat))
    (hit : Option (α × Nat)) : Option (β × List α) :=
  match hit with
  | none => none
  | some chosen =>
    match select chosen.1 with
    | none => none
    | some value => some (value, (rows.filter fun row => row.2 != chosen.2).map Prod.fst)

def indexedReceive (key : α → Option κ) (want : κ) (select : α → Option β)
    (rows : List (α × Nat)) : Option (β × List α) :=
  let seek := fun k =>
    (rows.filter fun row => decide (key row.1 = k)).find? fun row => (select row.1).isSome
  commit select rows (earlier Prod.snd (seek (some want)) (seek none))

private theorem commit_first (select : α → Option β) (rows : List (α × Nat))
    (ordered : rows.Pairwise (fun a b => a.2 < b.2)) :
    commit select rows (rows.find? fun row => (select row.1).isSome) =
      selectFirst select (rows.map Prod.fst) := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨prior, tail⟩ := List.pairwise_cons.mp ordered
    have later (y : α × Nat) (hy : y ∈ xs) : x.2 < y.2 := prior y hy
    cases accepted : select x.1 with
    | some result =>
      have keep : (xs.filter fun y => y.2 != x.2) = xs := by
        apply List.filter_eq_self.mpr
        exact fun y hy => by simp [Ne.symm (Nat.ne_of_lt (later y hy))]
      simp [selectFirst, accepted, commit, keep]
    | none =>
      simp only [List.map_cons, selectFirst, accepted]
      rw [← ih tail]
      cases hit : xs.find? (fun row => (select row.1).isSome) with
      | none => simp [commit, accepted, hit]
      | some y =>
        have different := Nat.ne_of_lt (later y (List.mem_of_find?_eq_some hit))
        cases hy : select y.1 <;> simp [commit, accepted, hit, different, hy]

/-- Every successful match must be in the requested class or the
unclassified class. There is no converse requirement. -/
theorem indexedReceive_eq_selectFirst (key : α → Option κ) (want : κ) (select : α → Option β)
    (sound : ∀ x y, select x = some y → key x = some want ∨ key x = none)
    (rows : List (α × Nat)) (ordered : rows.Pairwise (fun a b => a.2 < b.2)) :
    indexedReceive key want select rows = selectFirst select (rows.map Prod.fst) := by
  have coverage (x : α × Nat) (hit : (select x.1).isSome = true) :
      key x.1 = some want ∨ key x.1 = none := by
    obtain ⟨y, h⟩ := Option.isSome_iff_exists.mp hit
    exact sound _ _ h
  dsimp only [indexedReceive]
  rw [classified_receive Prod.snd (fun x => key x.1) want (fun x => (select x.1).isSome)
    coverage rows ordered]
  exact commit_first select rows ordered

/-- Assigning fresh positions to an ordinary mailbox does not change
the chosen result or its residual, even after prefix rotation. -/
theorem indexed_contents (key : α → Option κ) (want : κ) (select : α → Option β)
    (sound : ∀ x y, select x = some y → key x = some want ∨ key x = none)
    (mailbox : Mailbox α) (start : Nat) :
    indexedReceive key want select (mailbox.contents.zipIdx start) =
      selectFirst select mailbox.contents := by
  have ordered : (mailbox.contents.zipIdx start).Pairwise (fun a b => a.2 < b.2) := by
    apply List.pairwise_map (f := Prod.snd) (R := (· < ·)) |>.mp
    rw [List.zipIdx_map_snd]
    exact List.pairwise_lt_range' 1
  rw [indexedReceive_eq_selectFirst key want select sound _ ordered, List.zipIdx_map_fst]

theorem duplicate_and_older_unknown :
    indexedReceive (fun x : Nat => if x = 0 then none else some x) 2
      (fun x => if x = 1 then none else some x) [(1,5),(0,7),(2,9),(0,12)] =
      some (0,[1,2,0]) := by decide

theorem hiding_a_hit_changes_the_residual :
    indexedReceive (fun x : Nat => some x) 2 some [(1,3),(2,4)] = some (2,[1]) ∧
    selectFirst (α := Nat) some [1,2] = some (1,[2]) := by decide

end Mettapedia.Languages.Erlang.Mailbox
