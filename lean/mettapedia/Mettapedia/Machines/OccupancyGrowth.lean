module

public import Mettapedia.Machines.OccupancyScan

/-!
# Growth at a word boundary

When an additional slot no longer fits, the previous top word
becomes the only initialized child of a new root. Its presence bit
depends on its actual contents. Slots outside the extent must be
clear before extension. Merely ignoring those slots at scan time
would permit a stale bit to become visible after growth.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SparseOccupancy

open ProducerBitmapLayout

def Bounded (f : Flags) (n : Nat) : Prop := ∀ i, f i = true → i < n

theorem upper_bound {r : Row} {n : Nat} (bounded : Bounded r.test n) :
    Bounded r.occupied (wordsFor n) := by
  intro j hit
  obtain ⟨i,rfl,active⟩ := (r.occupied_iff j).mp hit
  have := bounded i active
  have := wordsFor_covers n
  omega

namespace Index

def capacity (x : Index) : Nat := 64 ^ x.height

def raise : Index → Index
  | .top r => .layer r (.top (Row.write (fun _ => 0) 0 (r.occupied 0)))
  | .layer r above => .layer r above.raise

theorem raised (x : Index) : x.raise.height = x.height + 1 := by
  induction x with
  | top => rfl
  | layer _ _ ih => rw [raise,height,height,ih]

theorem layer_capacity (r : Row) (x : Index) :
    (layer r x).capacity = x.capacity * 64 := by
  rw [capacity,height,pow_succ]
  rfl

variable {x : Index} {f : Flags} {n : Nat}

theorem raise_exact (valid : x.Exact f) (small : Bounded f x.capacity) :
    x.raise.Exact f := by
  induction x generalizing f with
  | top r =>
    change r.test = f at valid
    subst f
    refine ⟨rfl,?_⟩
    rw [Exact,Row.write_test]
    funext j
    by_cases zero : j = 0
    · simp [zero]
    · have only := upper_bound small
      have off : r.occupied j = false := by
        cases observed : r.occupied j with
        | false => rfl
        | true =>
          have lim : j < 1 := by
            simpa [capacity,height,wordsFor] using only j observed
          omega
      rw [Function.update_of_ne zero,off]
      simp [Row.test]
  | layer r above ih =>
    obtain ⟨leaf,mapped⟩ := valid
    subst f
    rw [layer_capacity] at small
    refine ⟨rfl,ih mapped ?_⟩
    intro j hit
    have := upper_bound small j hit
    unfold wordsFor at this
    omega

/-- The extra space can be preallocated. Insertions that fit do not
disturb the existing summary path until the actual slot is written. -/
def reserveOne (x : Index) (n : Nat) :=
  if n < x.capacity then x else x.raise

structure Valid (x : Index) (n : Nat) (f : Flags) : Prop where
  correct : x.Exact f
  clear : Bounded f n
  fits : n ≤ x.capacity

theorem start (height : Nat) : (empty height).Valid 0 (fun _ => false) :=
  ⟨empty_exact height,(fun _ bad => nomatch bad), Nat.zero_le _⟩

namespace Valid

theorem reserve (v : x.Valid n f) : (x.reserveOne n).Valid (n+1) f := by
  have cap := v.fits
  have spare : Bounded f (n+1) := fun i m => Nat.lt_succ_of_lt (v.clear i m)
  unfold reserveOne
  split
  · exact ⟨v.correct,spare,by omega⟩
  · refine ⟨raise_exact v.correct (fun i m => Nat.lt_of_lt_of_le (v.clear i m) cap),spare,?_⟩
    have pos : 0 < x.capacity := Nat.pow_pos (by decide)
    rw [capacity,raised,pow_succ]
    change n+1 ≤ x.capacity * 64
    omega

theorem overwrite (v : x.Valid n f) {i : Nat} (inside : i < n) (b : Bool) :
    (x.set i b).Valid n (Function.update f i b) := by
  refine ⟨set_exact v.correct i b,?_,by rw [capacity,set_height]; exact v.fits⟩
  intro j h
  by_cases same : j = i
  · exact same.symm ▸ inside
  · rw [Function.update_of_ne same] at h
    exact v.clear j h

theorem precise {r : Row} {above : Index} (h : (layer r above).Valid n f) (j : Nat) :
    j ∈ above.scan (wordsFor n) ↔ ∃ i ∈ (layer r above).scan n, i / 64 = j := by
  rw [visited h.correct]
  simp only [mem h.correct]
  constructor
  · rintro ⟨_,i,place,hit⟩
    exact ⟨i,⟨h.clear i hit,hit⟩,place⟩
  · rintro ⟨i,⟨lt,hit⟩,rfl⟩
    have := wordsFor_covers n
    exact ⟨by omega,i,rfl,hit⟩

end Valid

def push (x : Index) (n : Nat) (b : Bool) := (x.reserveOne n).set n b

theorem Valid.push (v : x.Valid n f) (b : Bool) :
    (x.push n b).Valid (n+1) (Function.update f n b) :=
  v.reserve.overwrite (Nat.lt_succ_self n) b

end Index

end Mettapedia.Machines.SparseOccupancy
