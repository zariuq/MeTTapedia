module

public import Mettapedia.Machines.TIsa.Address

/-!
# Checking a whole affine sweep at its endpoints

Offsets are relative to the beginning of a region. A window includes
the intermediate pointer, the displaced pointer and, for an access,
its exclusive end. The one-past offset is legal. The stride is a
natural number and the displacements are signed.

The criterion is exact for all iterations of a nonempty counted loop.
An exit can make some checks unnecessary. A rejected window is a
reason to run the ordinary checked program.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Hoisting

structure Span where
  lo : Int
  hi : Int
  sorted : lo ≤ hi

namespace Span

def pair (a b : Int) : Span := ⟨min a b, max a b, by omega⟩

def join (s t : Span) : Span :=
  ⟨min s.lo t.lo, max s.hi t.hi, by have := s.sorted; omega⟩

def Contains (s : Span) (x : Int) : Prop := s.lo ≤ x ∧ x ≤ s.hi

def atOffset (q k i : ℕ) (d : Int) : Int := (q : Int) + ↑(k*i) + d

def Inside (q k i len : ℕ) (d : Int) : Prop :=
  0 ≤ atOffset q k i d ∧ atOffset q k i d ≤ len

/-- All offsets, including partial sums, in every iteration. -/
def Safe (s : Span) (q k n len : ℕ) : Prop :=
  ∀ i < n, ∀ d, s.Contains d → Inside q k i len d

/-- Two comparisons independent of the number of iterations. -/
def Ends (s : Span) (q k n len : ℕ) : Prop :=
  0 ≤ (q : Int) + s.lo ∧ atOffset q k (n-1) s.hi ≤ len

variable {s t : Span} {q k n len i : ℕ}

theorem Ends.safe (h : s.Ends q k n len) : s.Safe q k n len := by
  intro i hi d hd
  have monotone := Nat.mul_le_mul_left k (show i ≤ n-1 by omega)
  unfold Ends atOffset at h
  unfold Contains at hd
  unfold Inside atOffset
  omega

theorem ends_iff (s : Span) (q k len : ℕ) (pos : 0 < n) :
    s.Ends q k n len ↔ s.Safe q k n len := by
  refine ⟨Ends.safe, fun h => ?_⟩
  have lo := (h 0 pos s.lo ⟨le_rfl, s.sorted⟩).1
  have hi := (h (n-1) (by omega) s.hi ⟨s.sorted,le_rfl⟩).2
  exact ⟨by simpa [atOffset] using lo,hi⟩

theorem joined (s t : Span) (q k n len : ℕ) :
    (s.join t).Ends q k n len ↔ s.Ends q k n len ∧ t.Ends q k n len := by
  unfold join Ends atOffset
  dsimp
  omega

/-- A proof at the entry remains sufficient when the actual execution
uses only a prefix, a subset of offsets or selected branch arms. -/
theorem Safe.restrict (h : s.Safe q k n len) (smaller : i ≤ n)
    (lo : s.lo ≤ t.lo) (hi : t.hi ≤ s.hi) :
    t.Safe q k i len :=
  fun j hj d hd => h j (lt_of_lt_of_le hj smaller) d ⟨lo.trans hd.1,hd.2.trans hi⟩

theorem Safe.pair {x y : Int} (h : (Span.pair x y).Safe q k n len) (now : i < n) :
    Inside q k i len x ∧ Inside q k i len y :=
  ⟨h i now x ⟨min_le_left .., le_max_left ..⟩,
   h i now y ⟨min_le_right .., le_max_right ..⟩⟩

/-- The window of a displaced read or write. -/
def access (c d : Int) (width : ℕ) : Span :=
  (pair c (c+d)).join (pair (c+d) (c+d+width))

theorem access_points {c d : Int} {w : ℕ}
    (h : (access c d w).Ends q k n len) (now : i < n) :
    Inside q k i len c ∧ Inside q k i len (c+d) ∧ Inside q k i len (c+d+w) := by
  have both := (joined _ _ _ _ _ _).mp h
  exact ⟨(both.1.safe.pair now).1, both.2.safe.pair now⟩

/-- Underestimating either extreme loses a required check. -/
theorem upper_needed :
    (pair 0 0).Ends 0 8 3 19 ∧ ¬ (access 0 0 8).Ends 0 8 3 19 := by
  simp [Ends,access,join,pair,atOffset]

theorem lower_needed :
    (pair 0 0).Ends 0 1 4 8 ∧ ¬ (pair (-1) 0).Ends 0 1 4 8 := by
  simp [Ends,pair,atOffset]

theorem empty : (pair (-1) 0).Safe 0 1 0 0 ∧ ¬ (pair (-1) 0).Ends 0 1 0 0 := by
  simp [Safe,Ends,pair]

end Span

end Mettapedia.Machines.TIsa.Hoisting
