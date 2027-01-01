module

public import Mettapedia.Machines.AssignableArguments.PostponedLocations
public import Mathlib.Data.Fintype.Card

/-!
# What to retain when an argument location can wait

A constructor reserves a consecutive range when it is built. At a
position that owns a new variable the variable can refer to its own
number immediately. An initial value can instead stay with the
constructor until the first assignment or collection.

In the comparison model below the arity is given. If the first
location has n possible ranks, exactly n states are needed, even for
a reader limited to comparing just the last argument to other ages.
The retained first location supplies that information. The other
numbers can be recovered after compaction if the whole interval
participated in the ranking. The result uses the same relocation
and filling operations as AssignableArguments.PostponedLocations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReservedRanges

open CellHeapPacking (rank below_mark_iff)
open AssignableArguments

def places (base width : Nat) : List Nat :=
  (List.range width).map (base + ·)

theorem at_offset (base width i : Nat) (inside : i < width) :
    (places base width)[i]? = some (base + i) := by
  simp [places, inside]

theorem step (live : Finset Nat) (k : Nat) (kept : k ∈ live) :
    rank live (k + 1) = rank live k + 1 := by
  have eq : live.filter (· < k + 1) = insert k (live.filter (· < k)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨inLive, lt⟩
      rcases (Nat.le_of_lt_succ lt).eq_or_lt with h | h
      · exact .inl h
      · exact .inr ⟨inLive,h⟩
    · rintro (rfl | ⟨inLive,lt⟩)
      · exact ⟨kept, Nat.lt_succ_self _⟩
      · exact ⟨inLive, Nat.lt_succ_of_lt lt⟩
  simp [rank, eq]

theorem consecutive (live : Finset Nat) (base width : Nat)
    (keep : ∀ i < width, base + i ∈ live) (i : Nat) (inside : i ≤ width) :
    rank live (base + i) = rank live base + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← Nat.add_assoc, step _ _ (keep i inside), ih (Nat.le_of_succ_le inside), Nat.add_assoc]

/-- Every saved boundary makes the same decision at an unfilled
coordinate, even when some earlier cells have disappeared. -/
theorem retry (live : Finset Nat) (base width : Nat)
    (keep : ∀ i < width, base + i ∈ live) (i mark : Nat) (inside : i < width) :
    rank live base + i < rank live mark ↔ base + i < mark := by
  rw [← consecutive live base width keep i inside.le]
  exact below_mark_iff (keep i inside)

theorem moved (live : Finset Nat) (base width : Nat)
    (keep : ∀ i < width, base + i ∈ live) :
    (places base width).map (rank live) = places (rank live base) width := by
  unfold places
  rw [List.map_map]
  apply List.map_congr_left
  intro i mem
  exact consecutive _ _ _ keep i (List.mem_range.mp mem).le

theorem filled_after_move {F : Type} (symbol : F) (args : List (Ref (F × List Nat)))
    (base width : Nat) (nonempty : 0 < width)
    (live : Finset Nat) (keep : ∀ i < width, base + i ∈ live) :
    ((Ref.shared (symbol, places base width) args).moveNamed (rank live)).given
        Prod.snd Prod.fst = .located symbol (places (rank live base) width) := by
  have nz : places base width ≠ [] := by
    simp [places, Nat.ne_of_gt nonempty]
  rw [Ref.given_moveNamed, Ref.given_waits (show (symbol, places base width).2 ≠ [] from nz)]
  simp [Ref.move, moved _ _ _ keep]

/-- Read the old content from a materialised position, or from the
constructor if that position is still reserved. -/
def compact {A : Type} (visible : Nat → Bool) (content : Nat → A) (base width : Nat)
    (i : Nat) : Option A :=
  if base ≤ i ∧ i < base + width ∧ visible i then some (content i) else none

def recover {A : Type} (pending : List (Nat × A)) (current : Nat → Option A)
    (i : Nat) : Option A :=
  (pending.lookup i).or (current i)

def deferred {A : Type} (visible : Nat → Bool) (content : Nat → A) (slots : List Nat) :=
  (slots.filter fun k => !visible k).map fun k => (k, content k)

theorem lookup_deferred {A : Type} (visible : Nat → Bool) (content : Nat → A)
    (slots : List Nat) (i : Nat) :
    (deferred visible content slots).lookup i =
      if i ∈ slots ∧ !visible i then some (content i) else none := by
  induction slots with
  | nil => simp [deferred]
  | cons k ks ih =>
    unfold deferred at *
    by_cases h : k = i
    · subst k
      cases v : visible i <;> simp [v, ih]
    · have diff : (i == k) = false := by simp [Ne.symm h]
      cases v : visible k <;> simp [v, Ne.symm h, List.lookup, diff, ih]

theorem in_range (base width i : Nat) :
    i ∈ places base width ↔ base ≤ i ∧ i < base + width := by
  simp only [places, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, lt, rfl⟩
    omega
  · rintro ⟨le,lt⟩
    exact ⟨i-base, by omega, by omega⟩

theorem restore {A : Type} (visible : Nat → Bool) (content : Nat → A)
    (base width i : Nat) :
    recover (deferred visible content (places base width))
        (compact visible content base width) i =
      if base ≤ i ∧ i < base + width then some (content i) else none := by
  simp only [recover, lookup_deferred, in_range]
  by_cases inside : base ≤ i ∧ i < base + width <;>
    cases v : visible i <;> simp [compact, v, inside]

/-- Width is public. Observing only order, at one specified offset,
already distinguishes all possible first ranks. -/
def asks {n : Nat} (offset : Nat) (base : Fin n) (mark : Nat) : Bool :=
  decide (base.val + offset < mark)

theorem separates {n : Nat} (offset : Nat) (a b : Fin n) :
    (∀ mark, asks offset a mark = asks offset b mark) ↔ a = b := by
  refine ⟨?_, by rintro rfl; simp⟩
  intro eq
  have h := eq (a.val + offset)
  have k := eq (b.val + offset)
  simp [asks] at h k
  exact Fin.ext (by omega)

theorem minimum {n : Nat} (offset : Nat) {S : Type} [Fintype S]
    (store : Fin n → S) (check : S → Nat → Bool)
    (correct : ∀ base mark, check (store base) mark = asks offset base mark) :
    n ≤ Fintype.card S := by
  have injective : Function.Injective store := by
    intro a b eq
    apply (separates offset a b).mp
    intro mark
    rw [← correct, ← correct, eq]
  simpa using Fintype.card_le_of_injective store injective

theorem fits (n offset capacity : Nat) :
    (∃ (store : Fin n → Fin capacity) (check : Fin capacity → Nat → Bool),
      ∀ base mark, check (store base) mark = asks offset base mark) ↔ n ≤ capacity := by
  constructor
  · rintro ⟨store, check, correct⟩
    simpa using minimum offset store check correct
  · intro le
    exact ⟨Fin.castLE le, asks offset, fun _ _ => rfl⟩

theorem gap_changes_age :
    rank {3,5} 3 + 2 ≠ rank {3,5} 5 ∧
    rank {3,4,5} 3 + 2 = rank {3,4,5} 5 := by decide

end Mettapedia.Machines.ReservedRanges
