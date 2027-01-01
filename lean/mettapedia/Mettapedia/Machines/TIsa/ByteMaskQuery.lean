module

public import Mettapedia.Machines.TIsa.ByteMask
public import Mettapedia.GSLT.Core.RegionQueries

/-!
# Each mask bit answers a query on the original region

The store is unordered. Lane numbers come from the address selection,
never from a traversal order. The Boolean query is an independent
specification of the packed comparison, including the case in which a
source location is also the destination.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.ByteMask

open Cells CellEffects Mettapedia.GSLT.Core.RegionQueries

universe u

variable {K : Type u} [DecidableEq K]

def probe (k : K) (wanted : Byte) (c : Cell K) : Bool :=
  decide (c.key = k) && (byte c.value == wanted)

theorem read_one (keys : Finset K) (before : K → Word) {k : K} (member : k ∈ keys)
    (wanted : Byte) :
    existsQuery (probe k wanted) (encode keys before) = (byte (before k) == wanted) := by
  apply Bool.eq_iff_iff.mpr
  rw [existsQuery_eq_true_iff]
  constructor
  · rintro ⟨⟨j,value⟩,found,yes⟩
    obtain ⟨_,rfl⟩ := (mem_encode _ _ _ _).mp found
    simp only [probe, Bool.and_eq_true, decide_eq_true_eq] at yes
    exact yes.1 ▸ yes.2
  · intro yes
    exact ⟨⟨k,before k⟩,(mem_encode _ _ _ _).mpr ⟨member,rfl⟩,by simp [probe,yes]⟩

/-- All 64 bits have specified values. A bit beyond the active width
is zero. A missing input, in contrast, disables the step altogether. -/
def answers (src : List K) (wanted : Byte) (region : Multiset (Cell K)) (mask : Word) : Prop :=
  ∀ i : ℕ, mask.getLsbD i =
    if within : i < src.length then existsQuery (probe src[i] wanted) region else false

theorem mask_answers (src : List K) (wanted : Byte) (keys : Finset K) (before : K → Word)
    (fits : src.length ≤ 64) (present : src.toFinset ⊆ keys) :
    answers src wanted (encode keys before) (pack wanted (src.map before)) := by
  intro i
  split
  · rename_i h
    rw [bit src wanted before fits h, read_one keys before (present (List.mem_toFinset.mpr (List.getElem_mem h)))]
  · rename_i h
    exact above src wanted before (le_of_not_gt h)

theorem answers.unique {src : List K} {wanted : Byte} {region : Multiset (Cell K)}
    {mask other : Word} (left : answers src wanted region mask)
    (right : answers src wanted region other) : mask = other := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  exact (left i).trans (right i).symm

/-- Exactly one rewrite of the admitted operation implements the entire
family of queries. Every other cell retains its old contents. -/
theorem one_step_iff_queries (src : List K) (dst : K) (wanted : Byte) (keys : Finset K)
    (before : K → Word) (out : Multiset (Cell K)) :
    (profile [compare src dst wanted]).theory.rewrites (encode keys before) out ↔
      src.length ≤ 64 ∧ insert dst src.toFinset ⊆ keys ∧
        ∃ v, answers src wanted (encode keys before) v ∧
          out = encode keys (Function.update before dst v) := by
  rw [one_step]
  have ok : ∀ (_ : src.length ≤ 64) (_ : insert dst src.toFinset ⊆ keys),
      answers src wanted (encode keys before) (pack wanted (src.map before)) :=
    fun size live => mask_answers _ _ _ _ size (fun _ m => live (Finset.mem_insert_of_mem m))
  constructor
  · rintro ⟨size,live,rfl⟩
    exact ⟨size,live,_,ok size live,rfl⟩
  · rintro ⟨size,live,v,answer,rfl⟩
    rw [answer.unique (ok size live)]
    exact ⟨size,live,rfl⟩

end Mettapedia.Machines.TIsa.ByteMask
