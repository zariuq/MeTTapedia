module

public import Mettapedia.Logic.TierZero.QMetagraph.Views

/-!
# Selective access to independently stored segments

A directory records the number of logical events per segment. Seeking a
position consults those numbers and expands only the containing segment.
The extents count events after removing hints. They can differ from both
the number of items and the number of bytes.

The correspondence assumes that full expansion succeeds with the recorded
extents. A local lookup cannot establish that assumption. Neither an
integrity check nor a proof of a specific compression library is involved.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QMetagraph.Directory
open Views

structure Frame (C : Type) where
  count : Nat
  payload : C

variable {C E H : Type} (expand : C → Option (List (Item E H)))

def content (f : Frame C) : Option (List E) := do
  let xs ← expand f.payload
  let es := events xs
  if es.length = f.count then some es else none

def concatenate : List (Frame C) → Option (List E)
  | [] => some []
  | f :: fs => do
    let es ← content expand f
    let tail ← concatenate fs
    return es ++ tail

/-- This search does not call the expansion function. -/
def locate : List (Frame C) → Nat → Option (Frame C × Nat)
  | [], _ => none
  | f :: fs, i =>
    if i < f.count then some (f,i) else locate fs (i - f.count)

def lookup (fs : List (Frame C)) (i : Nat) : Option E := do
  let (f,offset) ← locate fs i
  let es ← content expand f
  es[offset]?

theorem extent {f : Frame C} {es : List E} (h : content expand f = some es) :
    es.length = f.count := by
  unfold content at h
  cases v : expand f.payload with
  | none => simp [v] at h
  | some items =>
    by_cases hlen : (events items).length = f.count <;> simp [v,hlen] at h
    exact h ▸ hlen

theorem seek_eq {fs : List (Frame C)} {es : List E} (ok : concatenate expand fs = some es)
    (i : Nat) : lookup expand fs i = es[i]? := by
  induction fs generalizing es i with
  | nil => simp [concatenate] at ok; subst es; simp [lookup,locate]
  | cons f fs ih =>
    simp [concatenate,Option.bind_eq_some_iff] at ok
    obtain ⟨xs,h,ys,t,rfl⟩ := ok
    have len := extent expand h
    by_cases inside : i < f.count
    · rw [List.getElem?_append_left (by omega : i < xs.length)]
      simp [lookup,locate,inside,h]
    · rw [List.getElem?_append_right (by omega : xs.length ≤ i),len,← ih t]
      simp [lookup,locate,inside]

/-- Record retrieval is exact even at positions selected by the indexed
execution view. One must still supply the correct entry world to run it. -/
theorem segment {fs : List (Frame C)} (before after : List E) (items : List (Item E H))
    (ok : concatenate expand fs = some (before ++ (events items ++ after)))
    {i : Nat} (inside : i < (events items).length) :
    lookup expand fs (before.length + i) = (events items)[i]? := by
  rw [seek_eq expand ok, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left inside]

/-- Skipping a corrupt first frame can still return a value. Selective
success alone therefore cannot license a whole proof archive. -/
theorem local_success_is_insufficient :
    let read : Bool → Option (List (Item Nat Unit)) :=
      fun ok => if ok then some [.event 7] else none
    let fs : List (Frame Bool) := [⟨1,false⟩,⟨1,true⟩]
    lookup read fs 1 = some 7 ∧ concatenate read fs = none := by
  exact ⟨rfl,rfl⟩

end Mettapedia.Logic.TierZero.QMetagraph.Directory
