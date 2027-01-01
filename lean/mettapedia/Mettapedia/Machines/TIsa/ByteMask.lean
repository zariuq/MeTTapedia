module

public import Mettapedia.Machines.TIsa.CellEffects

/-!
# Comparing bytes into a mask in one resource step

Read the low byte of each of a list of cells, compare to a broadcast
byte, and replace a single mask word. The first lane supplies the low
bit. The footprint counts *locations*, while the comparison counts
*positions*. Two lanes may name one location. The old destination may
even be an operand.

The operation uses the existing finite cell recipe and its one-step
rewrite relation. The statement says nothing about whether the source
locations lie in a single vector register or require a gather.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.ByteMask

open Cells CellEffects

abbrev Byte := BitVec 8

def byte (x : Word) : Byte := x.setWidth 8

/-- Pack the comparison results in increasing lane order. -/
def pack (wanted : Byte) (xs : List Word) : Word :=
  (BitVec.ofBoolListLE (xs.map (fun x => byte x == wanted))).setWidth 64

universe u

variable {K : Type u} [DecidableEq K] (src : List K) (dst : K) (wanted : Byte)

def compare : Recipe K where
  inputs := src
  outputs := [dst]
  guard xs ys := decide (xs.length ≤ 64) && ys == [pack wanted xs]

def write (before : K → Word) : K → Word :=
  Function.update before dst (pack wanted (src.map before))

omit [DecidableEq K] in
theorem bit (before : K → Word) (fits : src.length ≤ 64)
    {i : ℕ} (inside : i < src.length) :
    (pack wanted (src.map before)).getLsbD i = (byte (before src[i]) == wanted) := by
  have within : i < 64 := inside.trans_le fits
  simp [pack, within, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem inside]

omit [DecidableEq K] in
theorem above (before : K → Word) {i : ℕ} (outside : src.length ≤ i) :
    (pack wanted (src.map before)).getLsbD i = false := by
  simp [pack, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none outside]

theorem inputs : (compare src dst wanted).reads = src.toFinset \ {dst} := by
  simp [compare, Recipe.reads, Recipe.writes]

theorem support : (compare src dst wanted).support = insert dst src.toFinset := by
  simp [compare, Recipe.support, Recipe.writes]

theorem old_value (before : K → Word) (key : K) (other : key ≠ dst) :
    write src dst wanted before key = before key := Function.update_of_ne other _ _

/-- A single step exists precisely for an available footprint and a mask
wide enough for every lane. The entire result, including unmentioned
cells of the store, is determined. -/
theorem one_step (keys : Finset K) (before : K → Word) (out : Multiset (Cell K)) :
    (profile [compare src dst wanted]).theory.rewrites (encode keys before) out ↔
      src.length ≤ 64 ∧ insert dst src.toFinset ⊆ keys ∧
        out = encode keys (write src dst wanted before) := by
  rw [profile_rewrite_iff]
  constructor
  · rintro ⟨r,mem,after,within,required,rfl⟩
    obtain rfl := List.mem_singleton.mp mem
    rw [support] at within
    simp only [compare, List.map_cons, List.map_nil, List.length_map, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq, List.cons.injEq, and_true] at required
    refine ⟨required.1,within,encode_congr _ _ _ ?_⟩
    intro k _
    by_cases h : k = dst
    · subst k
      simp [overwrite, Recipe.writes, compare, write, required.2]
    · simp [overwrite, Recipe.writes, compare, write, h]
  · rintro ⟨fits,within,rfl⟩
    refine ⟨compare src dst wanted,List.mem_singleton_self _,write src dst wanted before,
      by rw [support]; exact within, ?_, ?_⟩
    · simp [compare, write, fits]
    · apply encode_congr
      intro k _
      by_cases h : k = dst <;> simp [h, overwrite, Recipe.writes, compare, write]

/-- Every input has a matching output, and a missing lane cannot silently
be interpreted as a zero bit. -/
theorem enabled (keys : Finset K) (before : K → Word) :
    (∃ out : Multiset (Cell K), (profile [compare src dst wanted]).theory.rewrites (encode keys before) out) ↔
      src.length ≤ 64 ∧ insert dst src.toFinset ⊆ keys := by
  constructor
  · rintro ⟨out,step⟩
    obtain ⟨fits,room,_⟩ := (one_step src dst wanted keys before out).mp step
    exact ⟨fits,room⟩
  · rintro ⟨fits,room⟩
    exact ⟨_,(one_step src dst wanted keys before _).mpr ⟨fits,room,rfl⟩⟩

end Mettapedia.Machines.TIsa.ByteMask
