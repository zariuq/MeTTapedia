module

public import Mettapedia.Machines.AdmissionRewriting.SortBySelection
public import Mettapedia.Machines.SurvivingNames

/-!
# Ordering by keys while retaining the original occurrences

Positions in a stable sort are decided entirely by the keys. A record
can be carried by a reference, even if its payload contains shared or
unresolved variables. The projection commutes with the sort for an
arbitrary comparison. The tie theorem uses a linear order on keys.

For n distinguishable occurrences, the order can carry n! different
observations. The payload contributes no information about this order.
This says nothing about the cost of eventually reading a payload.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.KeyProjection

open AdmissionRewriting.SortBySelection

variable {I K V : Type}

/-- The full representation computes keys and payloads, sorts the
decorated rows, and returns their original references. -/
def materialized (le : K → K → Bool) (key : I → K) (value : I → V) (xs : List I) : List I :=
  ((xs.map fun i => (key i, value i, i)).mergeSort
    (fun a b => le a.1 b.1)).map fun row => row.2.2

def byKey (le : K → K → Bool) (key : I → K) (xs : List I) : List I :=
  xs.mergeSort fun i j => le (key i) (key j)

theorem projection (le : K → K → Bool) (key : I → K) (value : I → V) (xs : List I) :
    materialized le key value xs = byKey le key xs := by
  have place : (byKey le key xs).map (fun i => (key i, value i, i)) =
      (xs.map fun i => (key i, value i, i)).mergeSort (fun a b => le a.1 b.1) :=
    List.map_mergeSort (fun _ _ _ _ => rfl)
  unfold materialized
  rw [← place]
  simp [Function.comp_def]

theorem payload_independent {W : Type} (le : K → K → Bool) (key : I → K)
    (a : I → V) (b : I → W) (xs : List I) :
    materialized le key a xs = materialized le key b xs := by
  rw [projection, projection]

theorem ties [LinearOrder K] (key : I → K) (xs : List I) (k : K) :
    (byKey (fun x y => decide (x ≤ y)) key xs).filter (fun i => key i = k) =
      xs.filter (fun i => key i = k) :=
  mergeSort_blocks key xs k

variable {n : Nat}

/-- Two assignments of distinct ranks giving the same order of the
indices agree on every pair. -/
theorem recover_pair (p q : Equiv.Perm (Fin n)) (xs : List (Fin n))
    (hp : xs.Pairwise (fun i j => p i ≤ p j)) (hq : xs.Pairwise (fun i j => q i ≤ q j))
    (i j : Fin n) (a : i ∈ xs) (b : j ∈ xs) (lt : p i < p j) : q i < q j := by
  induction xs with
  | nil => simp at a
  | cons h t ih =>
    obtain ⟨ph,pt⟩ := List.pairwise_cons.mp hp
    obtain ⟨qh,qt⟩ := List.pairwise_cons.mp hq
    rcases List.mem_cons.mp b with rfl | bt
    · rcases List.mem_cons.mp a with rfl | atail
      · exact (lt_irrefl _ lt).elim
      · exact (not_le_of_gt lt (ph i atail)).elim
    · rcases List.mem_cons.mp a with rfl | atail
      · exact lt_of_le_of_ne (qh j bt) (q.injective.ne (p.injective.ne_iff.mp lt.ne))
      · exact ih pt qt atail bt

theorem order_injective (xs : List (Fin n)) (all : ∀ i, i ∈ xs) :
    Function.Injective (fun p : Equiv.Perm (Fin n) => byKey (fun a b => decide (a ≤ b)) p xs) := by
  intro p q eq
  have hp := sorted_mergeSort p xs
  have hq := sorted_mergeSort q xs
  dsimp only [byKey] at eq
  rw [← eq] at hq
  have seen (i : Fin n) : i ∈ xs.mergeSort (fun a b => decide (p a ≤ p b)) :=
    (List.mergeSort_perm xs _).mem_iff.mpr (all i)
  apply SurvivingNames.recover
  intro i j
  exact ⟨recover_pair p q _ hp hq i j (seen i) (seen j),
         recover_pair q p _ hq hp i j (seen i) (seen j)⟩

theorem required_states {Code : Type} [Fintype Code] (xs : List (Fin n)) (all : ∀ i, i ∈ xs)
    (encode : Equiv.Perm (Fin n) → Code) (read : Code → List (Fin n))
    (right : ∀ p, read (encode p) = byKey (fun a b => decide (a ≤ b)) p xs) :
    Nat.factorial n ≤ Fintype.card Code := by
  have inj : Function.Injective encode := by
    intro p q h
    apply order_injective xs all
    exact (right p).symm.trans ((congrArg read h).trans (right q))
  simpa [Fintype.card_perm] using Fintype.card_le_of_injective encode inj

theorem reordering_ties_changes_references :
    byKey (fun a b : Nat => decide (a ≤ b)) (fun _ : Bool => 0) [true,false] ≠
    byKey (fun a b : Nat => decide (a ≤ b)) (fun _ : Bool => 0) [false,true] := by
  intro eq
  have h := ties (fun _ : Bool => (0 : Nat)) [true,false] 0
  rw [eq, ties] at h
  simp at h

end Mettapedia.Machines.KeyProjection
