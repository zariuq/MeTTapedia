module

public import Mettapedia.Machines.OccupancyGrowth
public import Mettapedia.Machines.RootRetirementLedger

/-!
# Table roots and separately retained owners

A cell contributes its identifier and address. Two identifiers may
protect the same address. Dropping one retires its own root and
leaves every external owner and other identifier unchanged. In a
fixed heap this gives the exact remaining reachability support.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SparseOccupancy.Retention

open ResourceOwnership

variable {A R V : Type} [DecidableEq A] [DecidableEq R]
    {x : Index} {n i : Nat} {read : Nat → Option A} {a : A}

abbrev Extra (R A : Type) := Roots R A
abbrev Owners (R A : Type) := Roots (Nat ⊕ R) A

def active (read : Nat → Option A) : Flags := fun i => (read i).isSome

def roots (x : Index) (n : Nat) (read : Nat → Option A) (other : Extra R A) :
    Owners R A :=
  ((x.scan n).filterMap fun i => (read i).map (fun addr => (Sum.inl i,addr))).toFinset ∪
  other.image (fun p => (Sum.inr p.1,p.2))

theorem table (other : Extra R A) :
    (Sum.inl i,a) ∈ roots x n read other ↔ i ∈ x.scan n ∧ read i = some a := by
  simp [roots,List.mem_filterMap,Option.map_eq_some_iff]

theorem external {other : Extra R A} {owner : R} :
    (Sum.inr owner,a) ∈ roots x n read other ↔ (owner,a) ∈ other := by
  simp [roots,List.mem_filterMap,Option.map_eq_some_iff]

theorem allocated (other : Extra R A) (ok : x.Valid n (active read)) :
    (Sum.inl i,a) ∈ roots x n read other ↔ read i = some a := by
  rw [table,Index.mem ok.correct]
  refine ⟨And.right,fun hit => ?_⟩
  have yes : active read i := by simp [active,hit]
  exact ⟨⟨ok.clear i yes,yes⟩,hit⟩

omit [DecidableEq A] in
theorem cleared (ok : x.Valid n (active read)) (inside : i < n) :
    (x.set i false).Valid n (active (Function.update read i none)) := by
  have eq : active (Function.update read i none) = Function.update (active read) i false := by
    funext j
    by_cases same : j = i <;> simp [same,active]
  rw [eq]
  exact ok.overwrite inside false

theorem after_drop (other : Extra R A) (ok : x.Valid n (active read))
    (hit : read i = some a) :
    roots (x.set i false) n (Function.update read i none) other =
      roots x n read other \ {(Sum.inl i,a)} := by
  have inside := ok.clear i (by simp [active,hit])
  ext ⟨j,b⟩
  rw [Finset.mem_sdiff,Finset.mem_singleton]
  cases j with
  | inl k =>
    rw [allocated _ (cleared ok inside),allocated _ ok]
    by_cases same : k = i
    · simp [same,hit]
      tauto
    · simp [same]
  | inr k => simp [external]

/-- Every separately held reference survives removal of a slot,
even if it holds exactly the retired slot's object. -/
theorem kept {other : Extra R A} (ok : x.Valid n (active read)) (hit : read i = some a)
    (heap : Heap A V) (valid : ValidRoots heap (roots x n read other)) {owner : R}
    (held : (owner,a) ∈ other) :
    Live heap (roots (x.set i false) n (Function.update read i none) other) a := by
  have old : (Sum.inr owner,a) ∈ roots x n read other := external.mpr held
  rw [after_drop other ok hit]
  exact live_of_root heap _ (Finset.mem_sdiff.mpr ⟨old,by simp⟩) (valid _ old)

/-- This is a fixed-graph statement. Mutations of the heap require a
new support or separate evidence that the old support is preserved. -/
theorem remaining {other : Extra R A} (ok : x.Valid n (active read)) (hit : read i = some a)
    (heap : Heap A V) (valid : ValidRoots heap (roots x n read other)) (b : A) :
    0 < (RootRetirementLedger.retire
      (RootRetirementLedger.Heap.begin heap (roots x n read other)) {(Sum.inl i,a)}).count b ↔
      Live heap (roots (x.set i false) n (Function.update read i none) other) b := by
  rw [after_drop other ok hit]
  exact RootRetirementLedger.Heap.retired_positive_iff_live heap _ _ valid _

end Mettapedia.Machines.SparseOccupancy.Retention
