module

public import Mettapedia.Machines.OccupancyLevels

/-!
# Exact traversal of sparse slots

The top row is enumerated in address order. All lower rows visit
only children named by a set bit of their parent. The independent
reference filters the full range of slot numbers. Its order matters
for clients that observe a stream rather than a set.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SparseOccupancy

open ProducerBitmapLayout

def reference (n : Nat) (live : Flags) := (List.range n).filter live

namespace Row

def entries (r : Row) (n j : Nat) :=
  ((r j).bits.map (64*j + ·)).filter fun i => i < n

theorem mem_entries (r : Row) (n j i : Nat) :
    i ∈ r.entries n j ↔ i < n ∧ i / 64 = j ∧ r.test i = true := by
  simp only [entries,List.mem_filter,List.mem_map,decide_eq_true_eq,Word.mem]
  constructor
  · rintro ⟨⟨k,hit,rfl⟩,size⟩
    have := Word.bound hit
    have word : (64*j+k)/64 = j := by omega
    refine ⟨size,word,?_⟩
    rwa [test,word,show (64*j+k)%64 = k by omega]
  · rintro ⟨size,rfl,yes⟩
    exact ⟨⟨i%64,yes,by omega⟩,size⟩

theorem mem_visit (r : Row) (n i : Nat) (words : List Nat) :
    i ∈ words.flatMap (r.entries n) ↔
      i < n ∧ i / 64 ∈ words ∧ r.test i = true := by
  simp only [List.mem_flatMap,mem_entries]
  constructor
  · rintro ⟨_,mem,bound,rfl,hit⟩
    exact ⟨bound,mem,hit⟩
  · rintro ⟨bound,mem,hit⟩
    exact ⟨_,mem,bound,rfl,hit⟩

theorem ordered (r : Row) (n : Nat) {words : List Nat} (sorted : words.Pairwise (· < ·)) :
    (words.flatMap (r.entries n)).Pairwise (· < ·) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j _
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact (r j).ordered.imp fun h => Nat.add_lt_add_left h _
  · apply sorted.imp
    intro i j lt a first b later
    have firstWord := ((mem_entries r n i a).mp first).2.1
    have laterWord := ((mem_entries r n j b).mp later).2.1
    omega

end Row

namespace Index

def scan (n : Nat) : Index → List Nat
  | .top r => (List.range (wordsFor n)).flatMap (r.entries n)
  | .layer r above => (above.scan (wordsFor n)).flatMap (r.entries n)

theorem ordered (x : Index) (n : Nat) : (x.scan n).Pairwise (· < ·) := by
  induction x generalizing n with
  | top => exact Row.ordered _ _ List.pairwise_lt_range
  | layer r _ ih => exact r.ordered _ (ih _)

theorem nodup (x : Index) (n : Nat) : (x.scan n).Nodup := (ordered x n).nodup

variable {x : Index} {f : Flags}

theorem mem (valid : x.Exact f) (n i : Nat) :
    i ∈ x.scan n ↔ i < n ∧ f i = true := by
  have bound : i < n → i / 64 < wordsFor n := by
    have := wordsFor_covers n
    omega
  induction x generalizing n i f with
  | top r =>
    rw [scan,Row.mem_visit,List.mem_range,show r.test = f from valid]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,bound h.1,h.2⟩⟩
  | layer r more ih =>
    obtain ⟨heads,above⟩ := valid
    have up : i/64 < wordsFor n → i/64/64 < wordsFor (wordsFor n) := by
      have := wordsFor_covers (wordsFor n)
      omega
    have child := ih above (wordsFor n) (i/64) up
    rw [scan,Row.mem_visit,propext child,
      Row.occupied_iff,heads]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,
      fun h => ⟨h.1,⟨bound h.1,i,rfl,h.2⟩,h.2⟩⟩

theorem exact_scan (valid : x.Exact f) (n : Nat) :
    x.scan n = reference n f := by
  apply (ordered x n).eq_of_mem_iff (List.pairwise_lt_range.filter _)
  intro i
  rw [mem valid,List.mem_filter,List.mem_range]

theorem same_order {α : Type*} (valid : x.Exact f) (n : Nat)
    (step : α → Nat → α) (init : α) :
    (x.scan n).foldl step init = (reference n f).foldl step init := by
  rw [exact_scan valid]

/-- At each layer only nonempty child words are visited. The number
of slots offered by a word can be less than 64 at the right edge. -/
theorem visited {r : Row} {above : Index} (valid : (layer r above).Exact f)
    (n j : Nat) :
    j ∈ above.scan (wordsFor n) ↔
      j < wordsFor n ∧ ∃ i, i / 64 = j ∧ f i = true := by
  obtain ⟨heads,upper⟩ := valid
  rw [mem upper,Row.occupied_iff,heads]

theorem after_write (valid : x.Exact f) (n i : Nat) (b : Bool) :
    (x.set i b).scan n = reference n (Function.update f i b) :=
  exact_scan (set_exact valid i b) _

end Index

end Mettapedia.Machines.SparseOccupancy
