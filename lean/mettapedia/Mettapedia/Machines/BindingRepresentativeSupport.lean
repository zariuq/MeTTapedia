module

public import Mettapedia.Machines.BindingRepresentative

/-!
# Exact image and recovery of a representative

The loose positions of the representative form an initial segment.
Its length is the least width sufficient for any readback. An inverse
renaming on these positions characterizes the representative without
mentioning the implementation of compression.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Representative
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting
open Thinnings.ContextualPatterns
open SharedTerms (freeAt fieldsFreeAt)
open Mettapedia.Machines.Places

variable {H : Type}

variable {d i j : Nat} {t u r : Term H} {xs ys : List Nat}

/-- A total extension of inverse rank. Its tail is exactly the
behavior of slots past a finite argument list. -/
def select (xs : List Nat) (i : Nat) := xs[i]?.getD (i-xs.length)

theorem select_live (xs : List Nat) (i : Nat) (within : i < xs.length) :
    select xs i = xs[i] := by simp [select,within]

theorem select_rank (used : i ∈ xs) : select xs (xs.idxOf i) = i := by
  simp [select,List.getElem?_idxOf used]

theorem rank_select (distinct : xs.Nodup) (within : i < xs.length) :
    xs.idxOf (select xs i) = i := by
  rw [select_live _ _ within,distinct.idxOf_getElem]

theorem order (sorted : xs.Pairwise (· < ·)) (a : i ∈ xs) (b : j ∈ xs) :
    xs.idxOf i < xs.idxOf j ↔ i < j := by
  have monotone {x y : Nat} (hx : x ∈ xs) (hy : y ∈ xs)
      (lt : xs.idxOf x < xs.idxOf y) : x < y := by
    have result := List.pairwise_iff_getElem.mp sorted _ _
      (List.idxOf_lt_length_iff.mpr hx) (List.idxOf_lt_length_iff.mpr hy) lt
    rwa [List.getElem_idxOf,List.getElem_idxOf] at result
  refine ⟨monotone a b,fun less => ?_⟩
  rcases Nat.lt_trichotomy (xs.idxOf i) (xs.idxOf j) with lt | eq | gt
  · exact lt
  · exact False.elim ((ne_of_lt less) ((List.idxOf_inj a).mp eq))
  · exact False.elim ((Nat.not_lt.mpr (Nat.le_of_lt less)) (monotone b a gt))

private theorem separates (f : Nat → Nat) (j : Nat) (t : Term H) :
    read 0 (fun i => .idx (if f i = j then 1 else 0)) t ≠ read 0 (fun _ => .idx 0) t ↔
      ∃ i, freeAt t i = true ∧ f i = j := by
  simp [ne_eq,read_equal]

/-- Pull a one-position observation back through any renaming. The
renaming need not be injective outside the term's live support. -/
theorem renamed (ρ : Nat → Nat) (t : Term H) (j : Nat) :
    freeAt (Term.renameMany ρ t) j = true ↔ ∃ i, freeAt t i = true ∧ ρ i = j := by
  have witness := separates id j (Term.renameMany ρ t)
  have original := separates ρ j t
  simp only [read,underBinders_zero,Term.substituteMany_rename,id_eq,
    exists_eq_right] at witness original
  exact witness.symm.trans original

theorem bound_iff (xs : List Nat) (t : Term H) (bound : j < d) :
    freeAt (compress xs d t) j = true ↔ freeAt t j = true := by
  rw [as_rename,renamed]
  constructor
  · rintro ⟨i,live,same⟩
    unfold index at same
    split at same
    · exact same ▸ live
    · omega
  · exact fun h => ⟨j,h,by rw [index,ite_eq_left bound]⟩

theorem loose_iff (xs : List Nat) (d : Nat) (t : Term H) (j : Nat) :
    freeAt (compress xs d t) (j+d) = true ↔
      ∃ i, freeAt t (i+d) = true ∧ xs.idxOf i = j := by
  rw [as_rename,renamed]
  constructor
  · rintro ⟨i,live,hit⟩
    unfold index at hit
    split at hit
    · omega
    · exact ⟨i-d,by rwa [Nat.sub_add_cancel (by omega)],by omega⟩
  · rintro ⟨i,live,rfl⟩
    exact ⟨i+d,live,by simp [index,Nat.add_comm]⟩

theorem Exact.dense (live : Exact d t xs) :
    Exact d (compress xs d t) (List.range xs.length) := by
  refine ⟨List.pairwise_lt_range,fun j => ?_⟩
  rw [List.mem_range,loose_iff]
  constructor
  · intro inside
    exact ⟨xs[j],(live.2 _).mp (List.getElem_mem inside),live.nodup.idxOf_getElem j inside⟩
  · rintro ⟨i,used,rfl⟩
    exact List.idxOf_lt_length_iff.mpr ((live.2 i).mpr used)

/-- Every active rank is needed, and no other rank is needed. -/
theorem dense_scope {m : Nat} (live : Exact d t (List.range m)) (n : Nat) :
    Term.supportedAt (d+n) t = true ↔ m ≤ n := by
  rw [SharedTerms.supportedAt_iff]
  constructor
  · intro fits
    apply Nat.le_of_not_gt
    intro low
    have := fits _ ((live.2 n).mp (List.mem_range.mpr low))
    omega
  · intro enough i used
    by_cases small : i < d
    · omega
    · have range := (live.2 (i-d)).mpr (by rwa [Nat.sub_add_cancel (by omega)])
      have := List.mem_range.mp range
      omega

theorem width_iff (live : Exact d t xs) (n : Nat) :
    Term.supportedAt (d+n) (compress xs d t) = true ↔ xs.length ≤ n :=
  dense_scope live.dense n

theorem dense_fixed {n : Nat} (live : Exact d t (List.range n)) :
    compress (List.range n) d t = t := by
  rw [compress,Plans.correct]
  refine Eq.trans ((read_equal _ _ _ Term.idx).mpr ?_) (identity d t)
  intro i used
  have within := List.mem_range.mp ((live.2 i).mpr used)
  have inside : i < (List.range n).length := by simpa
  have found := (List.nodup_range (n := n)).idxOf_getElem i inside
  rw [List.getElem_range] at found
  exact congrArg Term.idx found

theorem dense_width (left : Exact d t xs) (right : Exact d u ys)
    (same : compress xs d t = compress ys d u) : xs.length = ys.length := by
  have covered := left.dense
  rw [same] at covered
  simpa using congrArg List.length (covered.unique right.dense)

/-- Pulling a proposed representative back along the ordered slots
and compressing again is lossless on its entire finite scope. -/
theorem retraction (distinct : xs.Nodup)
    (fits : Term.supportedAt (d+xs.length) r = true) :
    compress xs d (fill (xs.map Term.idx) d r) = r := by
  rw [compress,Plans.correct,fill,Term.substituteMany_comp]
  refine Eq.trans (Term.substituteMany_congr_scoped (τ := Term.idx) ?_ r fits)
    (Term.substituteMany_ids r)
  intro k hk
  by_cases bound : k < d
  · simp [underBinders_eq,bound]
  · have within : k-d < xs.length := by omega
    have selected : slots (xs.map Term.idx) (k-d) = (.idx xs[k-d] : Term H) := by
      simp [slots,List.getElem?_eq_getElem within]
    rw [underBinders_eq,ite_eq_right bound,selected,Term.lift,
      ite_eq_right (Nat.not_lt_zero _),Term.substituteMany_idx,underBinders_eq,
      ite_eq_right (by omega),Nat.add_sub_cancel,distinct.idxOf_getElem,
      Term.lift,ite_eq_right (Nat.not_lt_zero _),Nat.sub_add_cancel (by omega)]

theorem representative_iff (live : Exact d t xs) :
    r = compress xs d t ↔
      Term.supportedAt (d+xs.length) r = true ∧ fill (xs.map Term.idx) d r = t := by
  constructor
  · rintro rfl
    exact ⟨(width_iff live _).mpr (Nat.le_refl _),restore live⟩
  · rintro ⟨fits,rfl⟩
    exact (retraction live.nodup fits).symm

theorem same_read_iff (left : Exact d t xs) (right : Exact d u ys)
    (same : compress xs d t = compress ys d u) (σ τ : Nat → Term H) :
    read d σ t = read d τ u ↔ xs.map σ = ys.map τ := by
  rw [← compact left σ,← compact right τ,same]
  constructor
  · intro h
    have size := dense_width left right same
    apply List.ext_getElem (by simp [size])
    intro i a b
    have within : i < ys.length := by simpa using b
    have eq := (Plans.reuse_iff _ _ _ _).mp h i
      ((right.dense.2 i).mp (List.mem_range.mpr within))
    simpa only [slots,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,Option.getD_some]
      using eq
  · intro h
    rw [h]

end Mettapedia.Machines.Delayed.BindingTrees.Representative
