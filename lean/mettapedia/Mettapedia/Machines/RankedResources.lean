module

public import Mettapedia.Machines.ResourceExchange

/-!
# Choosing registers from ranked lists

One ordered traversal suffices when benefits are nonincreasing and
charges nondecreasing. Ties inside either list are unrestricted.
Stop before the first pair whose benefit does not cover its charge
strictly. There is an optimal assignment that leaves this pair out.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ResourceSelection

open Finset

variable {I S : Type*} [DecidableEq I] [DecidableEq S]
  {items : Finset I} {slots : Finset S} {gain : I → ℕ} {fee : S → ℕ}
  {p : Plan I S} {k : ℕ} {i : I} {j : S}

def Plan.add (i : I) (j : S) (p : Plan I S) : Plan I S :=
  ⟨insert i p.kept, insert j p.used⟩

theorem Feasible.add (ok : Feasible items slots p)
    (fresh : i ∉ items) (spare : j ∉ slots) :
    Feasible (insert i items) (insert j slots) (p.add i j) where
  values := insert_subset_insert i ok.values
  positions := insert_subset_insert j ok.positions
  count := by
    have a : i ∉ p.kept := fun h => fresh (ok.values h)
    have b : j ∉ p.used := fun h => spare (ok.positions h)
    rw [Plan.add, card_insert_of_notMem a, card_insert_of_notMem b, ok.count]

theorem Price.add (old : Price items slots gain fee p k) (ok : Feasible items slots p)
    (hot : ∀ a ∈ items, gain a ≤ gain i) (cheap : ∀ b ∈ slots, fee j ≤ fee b)
    (fits : fee j ≤ gain i) :
    Price (insert i items) (insert j slots) gain fee (p.add i j)
      (max (fee j) (min k (gain i))) := by
  constructor
  · intro a ha
    rcases mem_insert.mp ha with rfl | earlier
    · exact max_le fits (min_le_right ..)
    · have h := old.high a earlier
      have positive : 0 < p.kept.card := card_pos.mpr ⟨a, earlier⟩
      rw [ok.count] at positive
      obtain ⟨b, paid⟩ := card_pos.mp positive
      have := (cheap b (ok.positions paid)).trans (old.cheap b paid)
      omega
  · intro a ha outside
    have h := (not_or.mp (mt mem_insert.mpr outside))
    have before := (mem_insert.mp ha).resolve_left h.1
    exact (le_min (old.low a before h.2) (hot a before)).trans (le_max_right ..)
  · intro b hb
    rcases mem_insert.mp hb with rfl | earlier
    · exact le_max_left ..
    · have h := old.cheap b earlier
      have positive : 0 < p.used.card := card_pos.mpr ⟨b, earlier⟩
      rw [← ok.count] at positive
      obtain ⟨a, picked⟩ := card_pos.mp positive
      have := (old.high a picked).trans (hot a (ok.values picked))
      omega
  · intro b hb outside
    have h := not_or.mp (mt mem_insert.mpr outside)
    have before := (mem_insert.mp hb).resolve_left h.1
    exact max_le (cheap b before) ((min_le_left ..).trans (old.dear b before h.2))

def choose (gain : I → ℕ) (fee : S → ℕ) : List I → List S → Plan I S
  | i :: is, j :: js =>
    if fee j < gain i then (choose gain fee is js).add i j else empty
  | _, _ => empty

theorem ranked {is : List I} {js : List S}
    (values : is.Nodup) (positions : js.Nodup)
    (hot : is.Pairwise (fun a b => gain b ≤ gain a))
    (cheap : js.Pairwise (fun a b => fee a ≤ fee b)) :
    Best is.toFinset js.toFinset gain fee (choose gain fee is js) := by
  induction is generalizing js with
  | nil =>
    have price : Price (∅ : Finset I) js.toFinset gain fee empty 0 := by
      constructor <;> simp [empty]
    exact price.best (feasible_empty ..)
  | cons i is later =>
    cases js with
    | nil =>
      have price : Price (i :: is).toFinset (∅ : Finset S) gain fee empty
          ((i :: is).toFinset.sup gain) := by
        constructor
        · simp [empty]
        · exact fun a h _ => le_sup h
        · simp [empty]
        · simp
      exact price.best (feasible_empty ..)
    | cons j js =>
      obtain ⟨free, vi⟩ := List.nodup_cons.mp values
      obtain ⟨spare, vj⟩ := List.nodup_cons.mp positions
      obtain ⟨high, hi⟩ := List.pairwise_cons.mp hot
      obtain ⟨low, lo⟩ := List.pairwise_cons.mp cheap
      rw [choose, List.toFinset_cons, List.toFinset_cons]
      split
      · next good =>
        have best := later vi vj hi lo
        obtain ⟨_, price⟩ := best.balanced.price
        exact (price.add best.1 (fun _ m => high _ (List.mem_toFinset.mp m))
          (fun _ m => low _ (List.mem_toFinset.mp m)) good.le).best
          (best.1.add (by simpa using free) (by simpa using spare))
      · next bad =>
        have price : Price (insert i is.toFinset) (insert j js.toFinset) gain fee empty (fee j) := by
          constructor
          · simp [empty]
          · intro a m _
            rcases mem_insert.mp m with rfl | m
            · exact le_of_not_gt bad
            · exact (high _ (List.mem_toFinset.mp m)).trans (le_of_not_gt bad)
          · simp [empty]
          · intro b m _
            rcases mem_insert.mp m with rfl | m
            · exact le_rfl
            · exact low _ (List.mem_toFinset.mp m)
        exact price.best (feasible_empty ..)

end Mettapedia.Machines.ResourceSelection
