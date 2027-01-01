module

public import Mettapedia.Machines.BindingRepresentativeDemand

/-!
# Which renamings preserve a representative?

Two binding trees have the same representative precisely when one is
obtained from the other by a renaming increasing on the live positions.
On those positions the map is unique. Requiring a globally increasing
map would forbid compression across gaps.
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

variable {xs ys : List Nat} {d : Nat} {t u : Term H} {ρ : Nat → Nat}

def Increasing (xs : List Nat) (ρ : Nat → Nat) :=
  ∀ i ∈ xs, ∀ j ∈ xs, i < j → ρ i < ρ j

theorem increasing_iff (sorted : xs.Pairwise (· < ·)) :
    Increasing xs ρ ↔ (xs.map ρ).Pairwise (· < ·) := by
  constructor
  · intro step
    exact List.pairwise_map.mpr (sorted.imp_of_mem (fun a b => step _ a _ b))
  · intro ordered i a j b lt
    have result := List.pairwise_iff_getElem.mp (List.pairwise_map.mp ordered)
      _ _ (List.idxOf_lt_length_iff.mpr a) (List.idxOf_lt_length_iff.mpr b)
      ((order sorted a b).mpr lt)
    rwa [List.getElem_idxOf,List.getElem_idxOf] at result

/-- The order on the original positions gives the unique increasing
enumeration of their dense names. -/
theorem rank_enumerates (ordered : xs.Pairwise (· < ·)) :
    xs.map xs.idxOf = List.range xs.length := by
  have unique : xs.Nodup := ordered.imp (fun lt => ne_of_lt lt)
  apply List.ext_getElem (by simp)
  intro i left right
  rw [List.getElem_map,List.getElem_range,unique.idxOf_getElem]

def transport (xs ys : List Nat) (i : Nat) := select ys (xs.idxOf i)

theorem reindex (unique : xs.Nodup) (same : xs.length = ys.length) :
    xs.map (transport xs ys) = ys := by
  apply List.ext_getElem (by simp [same])
  intro i left right
  rw [List.getElem_map,transport,unique.idxOf_getElem,select_live _ _ right]

theorem packed_at (live : Exact d t xs) :
    pack d t = ⟨xs,compress xs d t⟩ := by
  rw [pack,← exact_iff.mp live]

theorem along (live : Exact d t xs) (ord : Increasing xs ρ) :
    pack d (read d (fun i => .idx (ρ i)) t) = ⟨xs.map ρ,compress xs d t⟩ := by
  have dense : Exact d (compress xs d t) (List.range (xs.map ρ).length) := by
    rw [List.length_map]
    exact live.dense
  have good : Packed.Canonical d ⟨xs.map ρ,compress xs d t⟩ :=
    ⟨(increasing_iff live.1).mp ord,dense⟩
  have eq := good.repack
  simp only [Packed.decode,List.map_map,Function.comp_def] at eq
  rw [← compact live (fun i => .idx (ρ i))]
  exact eq

theorem transport_read (left : Exact d t xs) (right : Exact d u ys)
    (same : compress xs d t = compress ys d u) :
    read d (fun i => .idx (transport xs ys i)) t = u := by
  have ord : Increasing xs (transport xs ys) := by
    rw [increasing_iff left.1,reindex left.nodup (dense_width left right same)]
    exact right.1
  apply (Packed.injective d).mp
  rw [along left ord,packed_at right,reindex left.nodup (dense_width left right same),same]

/-- Every order-preserving placement of one body into the other must
agree with rank followed by selection at all live variables. -/
theorem transport_unique (left : Exact d t xs) (right : Exact d u ys) (ord : Increasing xs ρ)
    (placed : read d (fun i => .idx (ρ i)) t = u) :
    ∀ i ∈ xs, ρ i = transport xs ys i := by
  have eq := along left ord
  rw [placed,packed_at right,Packed.mk.injEq] at eq
  have same := dense_width left right eq.2.symm
  exact List.map_inj_left.mp (eq.1.symm.trans (reindex left.nodup same).symm)

theorem same_iff (left : Exact d t xs) (right : Exact d u ys) :
    compress xs d t = compress ys d u ↔
      ∃ ρ : Nat → Nat, Increasing xs ρ ∧ read d (fun i => .idx (ρ i)) t = u := by
  constructor
  · intro same
    refine ⟨transport xs ys,?_,transport_read left right same⟩
    rw [increasing_iff left.1,reindex left.nodup (dense_width left right same)]
    exact right.1
  · rintro ⟨ρ,ord,placed⟩
    have eq := along left ord
    rw [placed,packed_at right,Packed.mk.injEq] at eq
    exact eq.2.symm

/-- A map increasing only on the support can move the sole free
variable down to zero. A strictly monotone total map cannot. -/
theorem gap_placement :
    Increasing [9] (transport [9] [0]) ∧ transport [9] [0] 9 = 0 ∧
    ¬ ∃ ρ : Nat → Nat, StrictMono ρ ∧ ρ 9 = 0 := by
  refine ⟨(increasing_iff (List.pairwise_singleton ..)).mpr (by simp),rfl,?_⟩
  rintro ⟨ρ,strict,h⟩
  have := strict (by decide : 0 < 9)
  omega

end Mettapedia.Machines.Delayed.BindingTrees.Representative
