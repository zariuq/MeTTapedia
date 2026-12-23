module

public import Mettapedia.Machines.OccupancyGrowth
public import Mettapedia.Machines.ProducerSchedule

/-!
# Words consulted by a sparse traversal

Count each root word once, and one child-word read per enumerated
parent bit. This accounts only for the abstract lookup sequence.
Bit iteration, application callbacks and the representation cost of
the word store are separate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SparseOccupancy.Index

open ProducerBitmapLayout

def allocatedWords (n : Nat) : Index → Nat
  | .top _ => wordsFor n
  | .layer _ above => wordsFor n + above.allocatedWords (wordsFor n)

def reads (n : Nat) : Index → Nat
  | .top _ => wordsFor n
  | .layer _ above => above.reads (wordsFor n) + (above.scan (wordsFor n)).length

theorem allocation_bound (x : Index) (n : Nat) :
    63 * x.allocatedWords n ≤ n + 63 * x.height := by
  induction x generalizing n with
  | top r =>
    have := wordsFor_padding n
    rw [allocatedWords,height]
    omega
  | layer r above ih =>
    have := wordsFor_padding n
    have := ih (wordsFor n)
    rw [allocatedWords,height]
    omega

variable {x : Index} {f : Flags} {n : Nat} {r : Row} {above : Index}

theorem reads_le_allocated (valid : x.Exact f) (n : Nat) :
    x.reads n ≤ x.allocatedWords n := by
  induction x generalizing f n with
  | top => exact Nat.le_refl _
  | layer r above ih =>
    obtain ⟨_,upper⟩ := valid
    have := ih upper (wordsFor n)
    have count : (above.scan (wordsFor n)).length ≤ wordsFor n := by
      rw [exact_scan upper,reference]
      exact (List.length_filter_le _ _).trans (by simp)
    rw [reads,allocatedWords]
    omega

theorem Valid.upper (v : (layer r above).Valid n f) :
    above.Valid (wordsFor n) r.occupied := by
  obtain ⟨⟨heads,ok⟩,bound,space⟩ := v
  subst f
  refine ⟨ok,upper_bound bound,?_⟩
  rw [layer_capacity] at space
  unfold wordsFor
  omega

/-- This is exactly the bucket operation in the producer scheduler.
A partially occupied last word contributes at most one bucket. -/
theorem Valid.buckets (v : (layer r above).Valid n f) :
    (above.scan (wordsFor n)).toFinset =
      ProducerSchedule.buckets ((layer r above).scan n).toFinset := by
  ext j
  simp only [ProducerSchedule.buckets,Finset.mem_image,List.mem_toFinset,Valid.precise v]

theorem Valid.fewer (v : (layer r above).Valid n f) :
    (above.scan (wordsFor n)).length ≤ ((layer r above).scan n).length := by
  rw [← List.toFinset_card_of_nodup (above.nodup _),
    ← List.toFinset_card_of_nodup ((layer r above).nodup _),v.buckets]
  exact Finset.card_image_le

theorem Valid.read_bound (v : x.Valid n f) :
    x.reads n ≤ 1 + (x.height - 1) * (x.scan n).length := by
  induction x generalizing f n with
  | top r =>
    have cap := v.fits
    simp [capacity,height] at cap
    rw [reads,height]
    unfold wordsFor
    omega
  | layer r above ih =>
    have prior := ih v.upper
    have factor := Nat.mul_le_mul_left (above.height - 1) v.fewer
    have pos : 0 < above.height := by cases above <;> simp [height]
    rw [reads,height,Nat.add_sub_cancel]
    have split : above.height * ((layer r above).scan n).length =
        (above.height-1) * ((layer r above).scan n).length +
          ((layer r above).scan n).length := by
      rw [← Nat.succ_mul,show (above.height-1).succ = above.height by omega]
    rw [split]
    have := v.fewer
    omega

theorem root_width (x : Index) (six : x.height = 6) : x.capacity = 68719476736 := by
  rw [capacity,six]
  decide

theorem fits_stream_ids (x : Index) (six : x.height = 6) (n : Nat) (bound : n ≤ 2^32) :
    n ≤ x.capacity := by
  rw [root_width x six]
  omega

end Mettapedia.Machines.SparseOccupancy.Index
