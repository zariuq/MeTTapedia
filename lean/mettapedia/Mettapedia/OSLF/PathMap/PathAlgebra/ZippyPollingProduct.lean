module

public import Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling

/-!
# Multiplicities in a path product

The set product forgets both repeated inputs and distinct factorizations
of the same word. A collision of different splits occurs precisely when
a nonempty word can move across the boundary between the factors.
Prefix freedom is sufficient, and necessary if the other factor is
unrestricted. For a fixed pair of factors the boundary test is sharper.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling

open FinLang (FinLanguage)
open Zippy (PathPrefix pathPrefix_iff_isPrefix dropPrefix)
open Mettapedia.GSLT.Compilation.AnswerSearch.PortUse (Preserves)

variable {α : Type}

/-- Enumerate each pair of input occurrences, in left-to-right
nested-loop order. Equal paths remain separate answers. -/
def products (left right : List (FreeMonoid α)) : List (FreeMonoid α) :=
  (left ×ˢ right).map fun pair => pair.1 * pair.2

def UniqueSplit (s t : FinLanguage α) :=
  ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ s, ∀ d ∈ t, a * b = c * d → a = c

variable {s t : FinLanguage α} {xs ys out : List (FreeMonoid α)}

/-- In a free monoid the two left factors of the same word must
be comparable in the prefix order. -/
private theorem comparable {a b c d : FreeMonoid α} (eq : a * b = c * d) :
    PathPrefix a c ∨ PathPrefix c a := by
  have ha := Zippy.pathPrefix_mul a b
  rw [eq] at ha
  exact List.prefix_or_prefix_of_prefix ha (Zippy.pathPrefix_mul c d)

theorem unique_iff_no_shift :
    UniqueSplit s t ↔
      ∀ a ∈ s, ∀ u, a * u ∈ s → ∀ v ∈ t, u * v ∈ t → u = 1 := by
  constructor
  · intro split a ha u hu v hv huv
    have same := split a ha _ huv _ hu v hv (mul_assoc a u v).symm
    exact mul_left_cancel (same.symm.trans (mul_one a).symm)
  · intro noShift
    have step {a b c d : FreeMonoid α} (ha : a ∈ s) (hb : b ∈ t) (hc : c ∈ s)
        (hd : d ∈ t) (eq : a * b = c * d) (le : PathPrefix a c) : a = c := by
      obtain ⟨u,rfl⟩ := (pathPrefix_iff_isPrefix a c).mp le
      rw [mul_assoc] at eq
      have right : b = u * d := mul_left_cancel eq
      rw [noShift _ ha u hc _ hd (right ▸ hb),mul_one]
    intro a ha b hb c hc d hd eq
    rcases comparable eq with le|ge
    · exact step ha hb hc hd eq le
    · exact (step hc hd ha hb eq.symm ge).symm

theorem fixed_width (width : Nat) (fixed : ∀ a ∈ s, a.toList.length = width) : UniqueSplit s t := by
  apply unique_iff_no_shift.mpr
  intro a ha u hu _ _ _
  have both := (fixed _ hu).trans (fixed _ ha).symm
  rw [FreeMonoid.toList_mul,List.length_append] at both
  exact FreeMonoid.toListEquiv.injective
    (show u.toList = [] from List.length_eq_zero_iff.mp (by omega))

variable [DecidableEq α]

theorem prefix_free_iff :
    (∀ t, UniqueSplit s t) ↔ ∀ a ∈ s, ∀ b ∈ s, PathPrefix a b → a = b := by
  constructor
  · intro universal a ha b hb le
    obtain ⟨u,eq⟩ := (pathPrefix_iff_isPrefix _ _).mp le
    exact universal {u,1} a ha u (by simp) b hb 1 (by simp) (by rw [eq,mul_one])
  · intro noPrefix t
    apply unique_iff_no_shift.mpr
    intro a ha u hu _ _ _
    have same := noPrefix a ha _ hu (Zippy.pathPrefix_mul a u)
    exact mul_left_cancel (same.symm.trans (mul_one a).symm)

/-- Erasing occurrence information always yields the Zippy product. -/
theorem products_support (xs ys : List (FreeMonoid α)) :
    (products xs ys).toFinset = Zippy.product xs.toFinset ys.toFinset := by
  ext p
  simp [products,Zippy.product,FinLang.mem_mul,Prod.exists,and_assoc]

private theorem pair_injective (pairs : ((xs ×ˢ ys).map (fun p => p.1 * p.2)).Nodup) :
    UniqueSplit xs.toFinset ys.toFinset := by
  intro a ha b hb c hc d hd eq
  have left : (a,b) ∈ xs ×ˢ ys :=
    List.mem_product.mpr ⟨List.mem_toFinset.mp ha,List.mem_toFinset.mp hb⟩
  have right : (c,d) ∈ xs ×ˢ ys :=
    List.mem_product.mpr ⟨List.mem_toFinset.mp hc,List.mem_toFinset.mp hd⟩
  exact congrArg Prod.fst (List.inj_on_of_nodup_map pairs left right eq)

/-- This condition includes the empty-factor convention. No property
of the unvisited factor is needed when there are no pairs. -/
theorem products_nodup_iff :
    (products xs ys).Nodup ↔
      xs = [] ∨ ys = [] ∨ (xs.Nodup ∧ ys.Nodup ∧ UniqueSplit xs.toFinset ys.toFinset) := by
  constructor
  · intro unique
    by_cases empty : xs = []
    · exact .inl empty
    by_cases none : ys = []
    · exact .inr (.inl none)
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ empty
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ none
    have pairs : (xs.flatMap fun a => ys.map (fun b => (a,b))).Nodup :=
      unique.of_map (fun p : FreeMonoid α × FreeMonoid α => p.1 * p.2)
    obtain ⟨singles,separate⟩ := List.nodup_flatMap.mp pairs
    refine .inr (.inr ⟨?_,(singles x hx).of_map _,pair_injective unique⟩)
    refine separate.imp (S := Ne) ?_
    intro a b disjoint eq
    subst b
    have hit : (a,y) ∈ ys.map (fun z => (a,z)) := List.mem_map.mpr ⟨y,hy,rfl⟩
    exact disjoint hit hit
  · rintro (rfl|rfl|⟨left,right,split⟩)
    · simp [products]
    · simp [products]
    · apply (left.product right).map_on
      rintro ⟨a,b⟩ hit ⟨c,d⟩ other eq
      obtain ⟨ha,hb⟩ := List.mem_product.mp hit
      obtain ⟨hc,hd⟩ := List.mem_product.mp other
      have same := split a (List.mem_toFinset.mpr ha) b (List.mem_toFinset.mpr hb)
        c (List.mem_toFinset.mpr hc) d (List.mem_toFinset.mpr hd) eq
      subst c
      exact Prod.ext rfl (mul_left_cancel (show a * b = a * d from eq))

theorem product_bag_iff (distinct : out.Nodup)
    (enumerates : out.toFinset = Zippy.product xs.toFinset ys.toFinset) :
    Preserves (offer (products xs ys)) (offer out) .bag ↔
      xs = [] ∨ ys = [] ∨ (xs.Nodup ∧ ys.Nodup ∧ UniqueSplit xs.toFinset ys.toFinset) := by
  rw [bag_of_support distinct (enumerates.trans (products_support xs ys).symm),products_nodup_iff]

/-- Every occurrence on the left contributes the count of its exact
residual in the right factor. No uniqueness condition is needed. -/
theorem products_count (xs ys : List (FreeMonoid α)) (p : FreeMonoid α) :
    (products xs ys).count p =
      (xs.map fun x => if PathPrefix x p then ys.count (dropPrefix x p) else 0).sum := by
  induction xs with
  | nil => simp [products]
  | cons x xs ih =>
    have step : products (x::xs) ys = ys.map (x * ·) ++ products xs ys := by
      simp [products,List.map_map,Function.comp]
    rw [step,List.count_append,ih,List.map_cons,List.sum_cons]
    congr 1
    split
    · rename_i h
      have result := List.count_map_of_injective ys (x * ·)
        (fun _ _ eq => mul_left_cancel eq) (dropPrefix x p)
      rwa [Zippy.mul_dropPrefix h] at result
    · rename_i h
      apply List.count_eq_zero_of_not_mem
      intro hit
      obtain ⟨y,_,eq⟩ := List.mem_map.mp hit
      exact h ((pathPrefix_iff_isPrefix x p).mpr ⟨y,eq⟩)

end Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling
