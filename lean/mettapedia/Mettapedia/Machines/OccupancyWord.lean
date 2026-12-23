module

public import Mathlib.Data.List.Sort
public import Mettapedia.Machines.ProducerBitmapLayout

/-!
# Occupancy words

A cell contributes one bit. Scanning takes the lowest set bit,
clears it in a local copy and repeats. The limit of 64 steps is
proved sufficient even for a completely full word.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SparseOccupancy

abbrev Word := BitVec 64

namespace Word

def change (w : Word) (k : Nat) (b : Bool) : Word :=
  let mask := (1 : Word) <<< k
  if b then w ||| mask else w &&& ~~~mask

theorem test_change (w : Word) (k i : Nat) (b : Bool) (atBit : i < 64) :
    (change w k b).getLsbD i = if i = k then b else w.getLsbD i := by
  have one : ((1 : Word) <<< k).getLsbD i = decide (i = k) := by
    apply Bool.eq_iff_iff.mpr
    simp [atBit]
    omega
  by_cases same : i = k <;> cases b <;>
    simp only [change, Bool.false_eq_true, ite_false, ite_true, BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_not, one] <;> simp [same,atBit]

theorem bound {w : Word} {i : Nat} (yes : w.getLsbD i) : i < 64 := by
  by_contra outside
  rw [BitVec.getLsbD_of_ge _ _ (by omega)] at yes
  contradiction

def takeBits : Nat → Word → List Nat
  | 0,_ => []
  | n+1,w =>
    if w = 0 then []
    else
      let i := w.ctz.toNat
      i :: takeBits n (change w i false)

private theorem next {w : Word} (i k : Nat) (yes : (change w k false).getLsbD i) :
    i ≠ k ∧ w.getLsbD i := by
  rw [test_change _ _ _ _ (bound yes)] at yes
  split at yes
  · contradiction
  · exact ⟨by assumption,yes⟩

private theorem iterate (n : Nat) (w : Word)
    (room : ∀ i, w.getLsbD i → 64 ≤ i+n) :
    (takeBits n w).Pairwise (· < ·) ∧ ∀ i, i ∈ takeBits n w ↔ w.getLsbD i = true := by
  induction n generalizing w with
  | zero =>
    refine ⟨.nil,fun i => ⟨nofun,fun present => ?_⟩⟩
    have := bound present
    have := room i present
    omega
  | succ n ih =>
    rw [takeBits]
    split
    · rename_i none
      simp [none]
    rename_i nonempty
    let k := w.ctz.toNat
    have hit : w.getLsbD k := BitVec.getLsbD_true_ctz_of_ne_zero nonempty
    have after (i) (yes : (change w k false).getLsbD i) : k < i := by
      obtain ⟨ne,live⟩ := next i k yes
      have le : k ≤ i := by
        by_contra earlier
        rw [BitVec.getLsbD_false_of_lt_ctz (show i < w.ctz.toNat by exact Nat.lt_of_not_ge earlier)] at live
        contradiction
      omega
    obtain ⟨ordered,mem⟩ := ih (change w k false) fun i yes => by
      have := room k hit
      have := after i yes
      omega
    refine ⟨List.pairwise_cons.mpr ⟨fun i h => after i ((mem i).mp h),ordered⟩,?_⟩
    intro i
    rw [List.mem_cons,mem]
    constructor
    · rintro (rfl | m)
      · exact hit
      · exact (next _ _ m).2
    · intro yes
      by_cases same : i = k
      · exact .inl same
      · exact .inr (by rwa [test_change _ _ _ _ (bound yes),ite_eq_right same])

def bits (w : Word) := takeBits 64 w

theorem ordered (w : Word) : w.bits.Pairwise (· < ·) :=
  (iterate 64 w (fun _ _ => by omega)).1

theorem mem (w : Word) (i : Nat) : i ∈ w.bits ↔ w.getLsbD i = true :=
  (iterate 64 w (fun _ _ => by omega)).2 i

theorem scan (w : Word) :
    w.bits = (List.range 64).filter w.getLsbD := by
  apply (ordered w).eq_of_mem_iff (List.pairwise_lt_range.filter _)
  intro i
  rw [mem,List.mem_filter,List.mem_range]
  exact ⟨fun h => ⟨bound h,h⟩,And.right⟩

end Word

end Mettapedia.Machines.SparseOccupancy
