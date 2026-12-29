module

public import Mathlib.Data.List.Basic
public import Lean.Elab.Tactic.Omega

/-!
# Compiling the initial part of a character class

The semantic class is the union of a list of inclusive intervals.
A program of successive comparisons can stop when the next lower
endpoint is too large. It can also omit an entire suffix of the table
when the input code has an upper bound. The order of the lower
endpoints is essential. Disjointness and canonical merging are not.

The lifted result includes the stopping position of a maximal prefix,
so a recognizer that returns the rest of the input can use the same test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.OrderedIntervals

abbrev Ranges := List (Nat × Nat)

def Covers (rs : Ranges) (n : Nat) : Prop :=
  ∃ r ∈ rs, r.1 ≤ n ∧ n ≤ r.2

def Ordered (rs : Ranges) : Prop :=
  rs.Pairwise (fun a b => a.1 ≤ b.1)

def cut (limit : Nat) : Ranges → Ranges
  | [] => []
  | (a,b) :: rs =>
    if a ≤ limit then (a, min b limit) :: cut limit rs else []

def branch (n : Nat) : Ranges → Bool
  | [] => false
  | (a,b) :: rs =>
    if n < a then false else if n ≤ b then true else branch n rs

theorem covers_cons (n a b : Nat) (rs : Ranges) :
    Covers ((a,b)::rs) n ↔ (a ≤ n ∧ n ≤ b) ∨ Covers rs n := by
  simp [Covers]

theorem below_first {n a b : Nat} {rs : Ranges}
    (ordered : Ordered ((a,b)::rs)) (low : n < a) : ¬ Covers ((a,b)::rs) n := by
  rw [covers_cons]
  rintro (⟨ge,_⟩ | ⟨r,hr,ge,_⟩)
  · omega
  · have le : a ≤ r.1 := (List.pairwise_cons.mp ordered).1 r hr
    omega

/-- Two comparisons per visited range and a guarded truncation decide
membership in the original, untruncated union. -/
theorem branch_exact {rs : Ranges} {n limit : Nat} (ordered : Ordered rs)
    (inside : n ≤ limit) : branch n (cut limit rs) = true ↔ Covers rs n := by
  induction rs with
  | nil => simp [Covers,cut,branch]
  | cons r rs ih =>
    obtain ⟨a,b⟩ := r
    by_cases low : n < a
    · have outside := below_first ordered low
      by_cases visible : a ≤ limit <;> simp [cut,visible,branch,low,outside]
    · have visible : a ≤ limit := by omega
      have tail := ih (List.pairwise_cons.mp ordered).2
      have ge : a ≤ n := by omega
      by_cases fits : n ≤ b
      · have clipped : n ≤ min b limit := by omega
        simp [cut,visible,branch,low,clipped,covers_cons,ge,fits]
      · have clipped : ¬ n ≤ min b limit := by omega
        simp [cut,visible,branch,low,clipped,covers_cons,fits,tail]

def fast (limit capacity : Nat) (rs : Ranges) (n : Int) : Option Bool :=
  if 0 ≤ n ∧ n ≤ (limit : Int) ∧ (cut limit rs).length ≤ capacity then
    some (branch n.toNat (cut limit rs))
  else none

theorem fast_sound {rs : Ranges} {limit capacity : Nat} {n : Int} {result : Bool}
    (ordered : Ordered rs) (answer : fast limit capacity rs n = some result) :
    0 ≤ n ∧ n ≤ (limit : Int) ∧ (result = true ↔ Covers rs n.toNat) := by
  unfold fast at answer
  split at answer
  next h =>
    obtain ⟨low,high,_⟩ := h
    rw [← Option.some.inj answer]
    exact ⟨low,high,branch_exact ordered (by omega)⟩
  next => contradiction

/-- Keep the full relation for every code outside the guarded region. -/
def dispatch (limit capacity : Nat) (rs : Ranges) (full : Int → Bool) (n : Int) : Bool :=
  (fast limit capacity rs n).getD (full n)

theorem dispatch_exact {rs : Ranges} {limit : Nat} (capacity : Nat) (ordered : Ordered rs)
    (full : Int → Bool)
    (rep : ∀ n : Int, 0 ≤ n → n ≤ (limit : Int) → (full n = true ↔ Covers rs n.toNat)) :
    dispatch limit capacity rs full = full := by
  funext n
  unfold dispatch
  cases h : fast limit capacity rs n with
  | none => rfl
  | some b =>
    obtain ⟨lo,hi,right⟩ := fast_sound ordered h
    have same := right.trans (rep n lo hi).symm
    change b = full n
    exact Bool.eq_iff_iff.mpr same

theorem split_prefix {rs : Ranges} {limit : Nat} (capacity : Nat) (ordered : Ordered rs)
    (full : Int → Bool)
    (rep : ∀ n : Int, 0 ≤ n → n ≤ (limit : Int) → (full n = true ↔ Covers rs n.toNat))
    (xs : List Int) :
    let test := dispatch limit capacity rs full
    (xs.takeWhile test, xs.dropWhile test) = (xs.takeWhile full, xs.dropWhile full) := by
  rw [dispatch_exact capacity ordered full rep]

theorem unsorted_misses :
    Covers [(32,32),(9,13)] 10 ∧ fast 127 2 [(32,32),(9,13)] 10 = some false := by
  constructor
  · exact ⟨(9,13),by simp,by decide,by decide⟩
  · decide

theorem clips_and_defers :
    fast 127 1 [(120,160)] 127 = some true ∧ fast 127 1 [(120,160)] 128 = none ∧
    fast 127 1 [(9,13),(32,32)] 32 = none ∧ fast 127 1 [(0,127)] (-1) = none := by
  decide

end Mettapedia.Machines.OrderedIntervals
