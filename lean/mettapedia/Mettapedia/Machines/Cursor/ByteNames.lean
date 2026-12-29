module

public import Mettapedia.Machines.RowIndex

/-!
# Comparing short-lived spellings by persistent prefix numbers

The final chunk contains a nonzero byte immediately after the spelling.
A string of exactly eight bytes therefore has two chunks. This permits a
terminal chunk of one word to be an ordinary chunk of another. The index
interns the pair consisting of the preceding number and the next chunk.
It reserves zero for the root. A tag collision makes no name equal.

Numbers can be compared after an extension or a bucket rearrangement
that has retained all the earlier associations. The spellings need no
uniqueness convention, encoding restriction, or global symbol table.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.ByteNames

abbrev Octet := Fin 256

/-- Least significant byte first, with an explicit high part. -/
def digits : List Octet → Nat → Nat
  | [], hi => hi
  | b :: rest, hi => b.val + 256 * digits rest hi

theorem digits_append (xs ys : List Octet) (hi : Nat) :
    digits (xs ++ ys) hi = digits xs 0 + 256 ^ xs.length * digits ys hi := by
  induction xs with
  | nil => simp [digits]
  | cons a xs ih =>
    rw [List.cons_append, digits, digits, ih, List.length_cons, pow_succ]
    ring

theorem digits_lt (xs : List Octet) (hi n : Nat) (fit : hi < 256 ^ n) :
    digits xs hi < 256 ^ (xs.length + n) := by
  induction xs with
  | nil => simpa [digits] using fit
  | cons a xs ih =>
    rw [digits,List.length_cons,Nat.succ_add,pow_succ]
    omega

theorem marked_pos (xs : List Octet) : 0 < digits xs 1 := by
  induction xs with
  | nil => decide
  | cons a xs ih => rw [digits]; omega

theorem marked_injective : Function.Injective (fun xs => digits xs 1) := by
  intro xs
  induction xs with
  | nil =>
    rintro (_|⟨b,ys⟩) eq
    · rfl
    · have h := marked_pos ys
      simp only [digits] at eq
      omega
  | cons a xs ih =>
    rintro (_|⟨b,ys⟩) eq
    · have h := marked_pos xs
      simp only [digits] at eq
      omega
    · simp only [digits] at eq
      exact congrArg₂ List.cons (Fin.ext (by omega)) (ih (show digits xs 1 = digits ys 1 by omega))

def chunks (xs : List Octet) : List Nat :=
  if _h : xs.length < 8 then [digits xs 1]
  else digits (xs.take 8) 0 :: chunks (xs.drop 8)
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

def recover : List Nat → Nat
  | [] => 0
  | w :: ws => w + 256 ^ 8 * recover ws

theorem recover_chunks (xs : List Octet) : recover (chunks xs) = digits xs 1 := by
  rw [chunks]
  split
  · simp [recover]
  · next long =>
    rw [recover, recover_chunks (xs.drop 8)]
    have width : (xs.take 8).length = 8 := by simp [Nat.le_of_not_gt long]
    simpa only [List.take_append_drop,width] using
      (digits_append (xs.take 8) (xs.drop 8) 1).symm
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

theorem chunks_injective : Function.Injective chunks := by
  intro xs ys eq
  apply marked_injective
  exact (recover_chunks xs).symm.trans ((congrArg recover eq).trans (recover_chunks ys))

/-- Each chunk has an exact representation by two 32-bit cells. -/
theorem fits (xs : List Octet) (w : Nat) (occurs : w ∈ chunks xs) : w < 2 ^ 64 := by
  rw [chunks] at occurs
  split at occurs
  · next short =>
    obtain rfl := List.mem_singleton.mp occurs
    apply (digits_lt xs 1 1 (by decide)).trans_le
    exact (Nat.pow_le_pow_right (by decide : 0 < 256) (show xs.length + 1 ≤ 8 by omega)).trans
      (by decide)
  · rcases List.mem_cons.mp occurs with rfl|hit
    · apply (digits_lt (xs.take 8) 0 0 (by decide)).trans_le
      exact (Nat.pow_le_pow_right (by decide : 0 < 256)
        (show (xs.take 8).length + 0 ≤ 8 by simp)).trans (by decide)
    · exact fits (xs.drop 8) w hit
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

open Mettapedia.Machines.BucketProbe

variable {B T : Type}
abbrev Index (B T : Type) := Layout B (Nat × Nat) Nat T

/-- Walk from the root, with the most recent block at the front. -/
def walk (p : Index B T) (t : Table B Nat T) : List Nat → Option Nat
  | [] => some 0
  | w :: ws => (walk p t ws).bind fun parent => lookup p t (parent,w)

def number (p : Index B T) (t : Table B Nat T) (xs : List Octet) :=
  walk p t (chunks xs).reverse

variable {p q : Index B T} {t u : Table B Nat T}

theorem cons_iff {ws : List Nat} {w i : Nat} :
    walk p t (w :: ws) = some i ↔
      ∃ parent, walk p t ws = some parent ∧ lookup p t (parent,w) = some i := by
  rw [walk,Option.bind_eq_some_iff]

theorem unroll {ws : List Nat} {w i : Nat} (hit : walk p t (w :: ws) = some i) :
    Stored t i ∧ (p.key i).2 = w ∧ walk p t ws = some (p.key i).1 := by
  obtain ⟨parent,prev,last⟩ := cons_iff.mp hit
  obtain ⟨seen,key⟩ := sound last
  exact ⟨seen, by rw [key], by simpa [key] using prev⟩

/-- The same result cannot name distinct words, even before proving
that the allocation algorithm finds every present row. -/
theorem distinct (root : ¬ Stored t 0) {xs ys : List Nat} {i : Nat}
    (a : walk p t xs = some i) (b : walk p t ys = some i) : xs = ys := by
  induction xs generalizing ys i with
  | nil =>
    cases ys with
    | nil => rfl
    | cons w ws =>
      have h := (unroll b).1
      rw [← Option.some.inj a] at h
      exact (root h).elim
  | cons v vs ih =>
    obtain ⟨seen,head,tail⟩ := unroll a
    cases ys with
    | nil =>
      rw [← Option.some.inj b] at seen
      exact (root seen).elim
    | cons w ws =>
      obtain ⟨_,head',tail'⟩ := unroll b
      exact congrArg₂ List.cons (head.symm.trans head') (ih tail tail')

/-- Incremental interning can move every bucket while it builds the
next name. The old addresses suffice, without retaining its bytes. -/
theorem preserve (vis : Visible q u) (uniq : Canonical q u)
    (keep : ∀ i, Stored t i → Stored u i ∧ q.key i = p.key i)
    {xs : List Nat} {i : Nat} (hit : walk p t xs = some i) :
    walk q u xs = some i := by
  induction xs generalizing i with
  | nil => exact hit
  | cons w ws ih =>
    obtain ⟨seen,head,tail⟩ := unroll hit
    obtain ⟨kept,same⟩ := keep _ seen
    refine cons_iff.mpr ⟨_,ih tail,(lookup_iff vis uniq).mpr ⟨kept,?_⟩⟩
    rw [same,← head]

theorem compare_iff (root : ¬ Stored u 0) (vis : Visible q u) (uniq : Canonical q u)
    (keep : ∀ i, Stored t i → Stored u i ∧ q.key i = p.key i)
    {xs ys : List Octet} {i j : Nat}
    (a : number p t xs = some i) (b : number q u ys = some j) :
    i = j ↔ xs = ys := by
  have final := preserve vis uniq keep a
  constructor
  · rintro rfl
    apply chunks_injective
    simpa using congrArg List.reverse (distinct root final b)
  · rintro rfl
    exact Option.some.inj (final.symm.trans b)

namespace Controls

theorem needs_marker : digits [] 0 = digits [0] 0 ∧ chunks [] ≠ chunks [0] :=
  ⟨rfl, by intro eq; cases chunks_injective eq⟩

theorem eight_has_terminal : chunks [1,2,3,4,5,6,7,8] = [578437695752307201,1] := by
  rw [chunks,dite_eq_right (by decide),chunks,dite_eq_left (by decide)]
  rfl

end Controls
end Mettapedia.Machines.Cursor.ByteNames
