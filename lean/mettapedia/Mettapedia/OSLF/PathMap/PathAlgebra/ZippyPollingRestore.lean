module

public import Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPollingProduct
public import Mettapedia.Data.List.PositionedOccurrences

/-!
# Restoring occurrences after a path index

The index supplies distinct keys in an arbitrary order. A counter per
key suffices for a bag and a posting list with a source position per
occurrence suffices for the complete stream. In both cases the tests
are necessary as well as sufficient. All conditions concern the data
at individual keys, without running a consumer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling

open Mettapedia.GSLT.Compilation.AnswerSearch.PortUse (Preserves)
open Mettapedia.Data.List.PositionedOccurrences (readEnumeration readEnumeration_iff)

variable {A R : Type} [DecidableEq A] {keys : List A}

private theorem selected {key : R → A} {rows : A → List R}
    (correct : ∀ a, ∀ r ∈ rows a, key r = a) (distinct : keys.Nodup) (a : A) :
    (keys.flatMap rows).filter (fun r => key r == a) =
      if a ∈ keys then rows a else [] := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp distinct
    rw [List.flatMap_cons,List.filter_append,ih distinct]
    by_cases same : k = a
    · subst k
      have all : (rows a).filter (fun r => key r == a) = rows a :=
        List.filter_eq_self.mpr fun r hr => beq_iff_eq.mpr (correct _ _ hr)
      simp [all,absent]
    · have none : (rows k).filter (fun r => key r == a) = [] :=
        List.filter_eq_nil_iff.mpr fun r hr => by simp [correct _ _ hr,same]
      simp [none,Ne.symm same]

private theorem selected_count [DecidableEq R] (key : R → A) (x : R) (xs : List R) :
    (xs.filter (fun r => key r == key x)).count x = xs.count x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases same : key y = key x
    · simp [List.count_cons,same,ih]
    · have ne : y ≠ x := fun h => same (congrArg key h)
      simp [same,ne,ih]

/-- Every input occurrence is represented at exactly its own key.
Both the order of the keys and the order inside each group are free. -/
theorem postings_iff [DecidableEq R] {key : R → A} {rows : A → List R}
    (correct : ∀ a, ∀ r ∈ rows a, key r = a) (distinct : keys.Nodup) (xs : List R) :
    (keys.flatMap rows).Perm xs ↔
      (∀ r ∈ xs, key r ∈ keys) ∧
        ∀ a ∈ keys, (rows a).Perm (xs.filter (fun r => key r == a)) := by
  constructor
  · intro perm
    constructor
    · intro r hr
      obtain ⟨a,hit,mem⟩ := List.mem_flatMap.mp (perm.mem_iff.mpr hr)
      exact (correct _ _ mem).symm ▸ hit
    · intro a ha
      have part := perm.filter (fun r => key r == a)
      rwa [selected correct distinct,ite_eq_left ha] at part
  · rintro ⟨covered,entries⟩
    apply List.perm_iff_count.mpr
    intro x
    rw [← selected_count key x (keys.flatMap rows),selected correct distinct]
    split
    · rename_i hit
      exact ((entries _ hit).count_eq x).trans (selected_count key x xs)
    · rename_i miss
      exact (List.count_eq_zero_of_not_mem (fun h => miss (covered x h))).symm

/-- Each physical key is pulled once. The count at a missing key
is necessarily zero, including keys without an explicit posting list. -/
theorem counted_iff (distinct : keys.Nodup) (count : A → Nat) (xs : List A) :
    Preserves (offer xs) (offer (keys.flatMap fun a => List.replicate (count a) a)) .bag ↔
      ∀ a, (if a ∈ keys then count a else 0) = xs.count a := by
  let rows := fun a => List.replicate (count a) a
  have correct : ∀ a, ∀ x ∈ rows a, id x = a :=
    fun a x h => (List.mem_replicate.mp h).2
  have law (a : A) : (keys.flatMap rows).count a = if a ∈ keys then count a else 0 := by
    rw [← selected_count id a,selected correct distinct]
    by_cases hit : a ∈ keys <;> simp [hit,rows]
  rw [offer_bag,List.perm_comm,List.perm_iff_count]
  exact forall_congr' fun a => congrArg (· = xs.count a) (law a) |>.to_iff

/-- The factorization formula turns any enumeration of the set
product into a correct bag provider, even for an ambiguous product. -/
theorem counted_product {α : Type} [DecidableEq α] (xs ys keys : List (FreeMonoid α))
    (distinct : keys.Nodup) (indexed : keys.toFinset = Zippy.product xs.toFinset ys.toFinset) :
    let count := fun p => (xs.map fun x =>
      if Zippy.PathPrefix x p then ys.count (Zippy.dropPrefix x p) else 0).sum
    Preserves (offer (products xs ys))
      (offer (keys.flatMap fun p => List.replicate (count p) p)) .bag := by
  apply (counted_iff distinct ..).mpr
  intro p
  split
  · exact (products_count xs ys p).symm
  · rename_i miss
    refine (List.count_eq_zero_of_not_mem ?_).symm
    rw [← List.mem_toFinset,products_support,← indexed,List.mem_toFinset]
    exact miss

/-- Recording positions per word restores the original order in the
presence of repetitions. The key invariant is checked locally. -/
theorem positioned_iff (distinct : keys.Nodup) (xs : List A) (rows : A → List (A × Nat))
    (correct : ∀ a, ∀ r ∈ rows a, r.1 = a) :
    (∃ ys, readEnumeration (keys.flatMap rows) = some ys ∧
        Preserves (offer xs) (offer ys) .stream) ↔
      (∀ x ∈ xs, x ∈ keys) ∧
        ∀ a ∈ keys, (rows a).Perm (xs.zipIdx.filter (fun r => r.1 == a)) := by
  have cover :
      (∀ r ∈ xs.zipIdx, r.1 ∈ keys) ↔ (∀ x ∈ xs, x ∈ keys) := by
    constructor
    · intro ready x hx
      rw [← List.zipIdx_map_fst 0 xs] at hx
      obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hx
      exact ready _ mem
    · intro all r hr
      exact all _ (by rw [← List.zipIdx_map_fst 0 xs]; exact List.mem_map.mpr ⟨_,hr,rfl⟩)
  have decoded :
      (∃ ys, readEnumeration (keys.flatMap rows) = some ys ∧
        Preserves (offer xs) (offer ys) .stream) ↔
      readEnumeration (keys.flatMap rows) = some xs := by
    simp only [offer_stream]
    exact ⟨by rintro ⟨_,ok,rfl⟩; exact ok,fun ok => ⟨_,ok,rfl⟩⟩
  rw [decoded,readEnumeration_iff,postings_iff (key := Prod.fst) correct distinct,cover]

end Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling
