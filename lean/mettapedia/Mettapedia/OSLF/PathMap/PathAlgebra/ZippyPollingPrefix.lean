module

public import Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling

/-!
# Lifting prefix operations to answer occurrences

Wrapping a path is injective. Stripping the prefix of an admitted
occurrence inverts it. Restricting is stable filtering, including when
several selectors accept the same row. The side condition for discarding
a second summand depends on which observation the caller will make.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling

open FinLang (FinLanguage)
open Zippy (Allows PathPrefix)
open Mettapedia.GSLT.Compilation.AnswerSearch.PortUse (Preserves)

variable {α : Type}

def tagged (p : FreeMonoid α) (xs : List (FreeMonoid α)) := xs.map (p * ·)

theorem tagged_nodup (p : FreeMonoid α) (xs : List (FreeMonoid α)) :
    (tagged p xs).Nodup ↔ xs.Nodup :=
  List.nodup_map_iff (fun _ _ h => mul_left_cancel h)

variable [DecidableEq α]

def select (sel : FinLanguage α) (xs : List (FreeMonoid α)) :=
  xs.filter fun x => decide (Allows sel x)

def stripped (p : FreeMonoid α) (xs : List (FreeMonoid α)) :=
  (select {p} xs).map (Zippy.dropPrefix p)

theorem tagged_support (p : FreeMonoid α) (xs : List (FreeMonoid α)) :
    (tagged p xs).toFinset = Zippy.wrap p xs.toFinset := by
  ext x
  simp [tagged,Zippy.wrap,FinLang.mem_mul]

theorem select_support (sel : FinLanguage α) (xs : List (FreeMonoid α)) :
    (select sel xs).toFinset = Zippy.restrict xs.toFinset sel := by
  ext x
  simp [select]

theorem stripped_support (p : FreeMonoid α) (xs : List (FreeMonoid α)) :
    (stripped p xs).toFinset = Zippy.unwrap xs.toFinset p := by
  ext x
  simp [stripped,select,Zippy.unwrap]

theorem select_tagged (p : FreeMonoid α) (xs : List (FreeMonoid α)) :
    select {p} (tagged p xs) = tagged p xs := by
  apply List.filter_eq_self.mpr
  intro x mem
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
  simp

/-- Prefix cancellation preserves every duplicate, and also order. -/
theorem strip_tag (p : FreeMonoid α) (xs : List (FreeMonoid α)) :
    stripped p (tagged p xs) = xs := by
  rw [stripped,select_tagged,tagged,List.map_map]
  exact (List.map_congr_left (g := id) (fun x _ => Zippy.dropPrefix_mul p x)).trans (List.map_id _)

theorem tag_strip (p : FreeMonoid α) (xs : List (FreeMonoid α)) :
    tagged p (stripped p xs) = select {p} xs := by
  unfold tagged stripped
  rw [List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro a mem
  have h := (List.mem_filter.mp mem).2
  exact Zippy.mul_dropPrefix ((Zippy.allows_singleton _ _).mp (of_decide_eq_true h))

theorem select_empty_iff (sel : FinLanguage α) (xs : List (FreeMonoid α)) :
    select sel xs = [] ↔ ∀ x ∈ xs, ¬ Allows sel x := by
  simp [select,List.filter_eq_nil_iff]

theorem select_tag_append (p : FreeMonoid α) (xs ys : List (FreeMonoid α)) :
    select {p} (tagged p xs ++ ys) = tagged p xs ++ select {p} ys := by
  rw [select,List.filter_append]
  exact congrArg (· ++ select {p} ys) (select_tagged p xs)

theorem no_hits (p : FreeMonoid α) (ys : List (FreeMonoid α)) :
    select {p} ys = [] ↔ Zippy.PrefixFreeOf p ys.toFinset := by
  simp [select_empty_iff,Zippy.PrefixFreeOf]

/-- Every second-summand occurrence under the prefix counts, even
if it has the same word as an occurrence already retained. -/
theorem drop_bag_iff (p : FreeMonoid α) (xs ys : List (FreeMonoid α)) :
    Preserves (offer (select {p} (tagged p xs ++ ys))) (offer (tagged p xs)) .bag ↔
      Zippy.PrefixFreeOf p ys.toFinset := by
  rw [offer_bag,select_tag_append,← no_hits]
  constructor
  · intro perm
    have length := perm.length_eq
    rw [List.length_append] at length
    exact List.length_eq_zero_iff.mp (by omega)
  · intro h
    rw [h,List.append_nil]

theorem drop_first_iff (p : FreeMonoid α) (xs ys : List (FreeMonoid α)) :
    Preserves (offer (select {p} (tagged p xs ++ ys))) (offer (tagged p xs)) .first ↔
      xs ≠ [] ∨ Zippy.PrefixFreeOf p ys.toFinset := by
  rw [offer_first,select_tag_append]
  cases xs with
  | cons a xs => simp [tagged]
  | nil =>
    rw [← no_hits]
    cases select {p} ys <;> simp [tagged]

/-- A union of two occurrence producers can use a duplicate-free
enumerator of the union precisely under all three conditions. -/
theorem union_bag_iff {xs ys out : List (FreeMonoid α)} (unique : out.Nodup)
    (enumerates : out.toFinset = xs.toFinset ∪ ys.toFinset) :
    Preserves (offer (xs ++ ys)) (offer out) .bag ↔
      xs.Nodup ∧ ys.Nodup ∧ xs.Disjoint ys := by
  have same : out.toFinset = (xs ++ ys).toFinset := by simp [enumerates]
  rw [bag_of_support unique same,List.nodup_append']

end Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling
