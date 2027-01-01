module

public import Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPollingRestore

/-!
# Recording product positions without requiring a unique split

A path from the i-th occurrence of the first factor and the j-th
occurrence of the second factor has ordinal i times the right width
plus j. Store the ordinal alongside the path. Buckets can be visited
in any order and the full nested-loop result is reconstructible.
This counts pairs of occurrences, including equal factors at distinct
positions and distinct boundaries of the same serialized word.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling

open Mettapedia.GSLT.Compilation.AnswerSearch.PortUse (Preserves)
open Mettapedia.Data.List.PositionedOccurrences (readEnumeration)

variable {α : Type}

def located (width : Nat) (xy : (FreeMonoid α × Nat) × (FreeMonoid α × Nat)) :
    FreeMonoid α × Nat :=
  (xy.1.1 * xy.2.1,xy.1.2 * width + xy.2.2)

private theorem inner_positions (x : FreeMonoid α) (right : List (FreeMonoid α))
    (base j : Nat) :
    (right.zipIdx j).map (fun r => (x*r.1,base+r.2)) =
      (right.map (x * ·)).zipIdx (base+j) := by
  induction right generalizing j with
  | nil => rfl
  | cons y ys ih => simp [List.zipIdx_cons,ih,Nat.add_assoc]

/-- Row-major offsets compute the exact source position directly from
the two source ordinals. No traversal of the preceding rows is needed. -/
theorem positions (left right : List (FreeMonoid α)) (start : Nat) :
    ((left.zipIdx start) ×ˢ right.zipIdx).map (located right.length) =
      (products left right).zipIdx (start * right.length) := by
  induction left generalizing start with
  | nil => rfl
  | cons x xs ih =>
    have step : products (x::xs) right = right.map (x * ·) ++ products xs right := by
      simp [products,List.map_map,Function.comp]
    rw [List.zipIdx_cons,List.product_cons,List.map_append,List.map_map,ih,step,
      List.zipIdx_append,List.length_map,Nat.succ_mul]
    exact congrArg (· ++ (products xs right).zipIdx (start * right.length + right.length))
      (inner_positions x right (start * right.length) 0)

variable [DecidableEq α]

/-- Stream restoration can be checked bucket by bucket without an
ordered index. A repeated position or a missing factor choice prevents
an exact reconstruction. -/
theorem positioned_product_iff (xs ys keys : List (FreeMonoid α))
    (distinct : keys.Nodup) (indexed : keys.toFinset = Zippy.product xs.toFinset ys.toFinset)
    (rows : FreeMonoid α → List (FreeMonoid α × Nat)) (keyed : ∀ a, ∀ r ∈ rows a, r.1 = a) :
    (∃ result, readEnumeration (keys.flatMap rows) = some result ∧
        Preserves (offer (products xs ys)) (offer result) .stream) ↔
      ∀ p ∈ keys, (rows p).Perm
        (((xs.zipIdx ×ˢ ys.zipIdx).map (located ys.length)).filter (fun r => r.1 == p)) := by
  have covers (p) (hp : p ∈ products xs ys) : p ∈ keys := by
    rwa [← List.mem_toFinset,indexed,← products_support,List.mem_toFinset]
  rw [positioned_iff distinct _ _ keyed,and_iff_right covers,positions,Nat.zero_mul]

/-- Any two correct posting layouts yield exactly the same stream,
regardless of key order or local enumeration order. -/
theorem decode_positions (xs ys keys : List (FreeMonoid α))
    (distinct : keys.Nodup) (indexed : keys.toFinset = Zippy.product xs.toFinset ys.toFinset) :
    let posted := fun p =>
      ((xs.zipIdx ×ˢ ys.zipIdx).map (located ys.length)).filter (fun r => r.1 == p)
    readEnumeration (keys.flatMap posted) = some (products xs ys) := by
  intro posted
  have keyed (p) : ∀ r ∈ posted p, r.1 = p :=
    fun r h => beq_iff_eq.mp (List.mem_filter.mp h).2
  obtain ⟨result,got,obs⟩ :=
    (positioned_product_iff xs ys keys distinct indexed posted keyed).mpr fun _ _ => .refl _
  exact got.trans (congrArg some ((offer_stream ..).mp obs).symm)

end Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling
