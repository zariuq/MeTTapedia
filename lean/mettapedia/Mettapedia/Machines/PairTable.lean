module

public import Mettapedia.Machines.PairResults

/-!
# Reusing comparisons while a table grows

A suspended comparison can finish after a child has changed the number
of slots, or written a different answer to the very same slot. A lookup
uses both names. A replacement needs only the earlier address to remain
in range and the answer still to be valid. A stopped comparison has no
answer to store. These conditions apply to both possible Boolean results.

The addresses can depend arbitrarily on the size. In particular growth
can make an entry temporarily inaccessible. Resetting the table is the
one occasion when a value number can acquire a different meaning.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PairResults

variable {C : Type}

/-- An address in the old range can be retained across growth. -/
structure Table (C : Type) where
  size : Nat
  row : Nat → Option (Entry C Bool)

namespace Table

variable {s : Table C} {answer next : Request C → Bool} {i n : Nat}
  {q : Request C} {b : Bool}

def Sound (answer : Request C → Bool) (s : Table C) : Prop :=
  ∀ i e, s.row i = some e → i < s.size ∧ e.answer = answer e.origin

def empty (n : Nat) : Table C := ⟨n, fun _ => none⟩

theorem start (n : Nat) : (empty n : Table C).Sound answer := by
  simp [Sound, empty]

def grow (s : Table C) (n : Nat) : Table C := { s with size := max s.size n }

theorem Sound.grow (ok : s.Sound answer) (n : Nat) : (s.grow n).Sound answer := by
  intro i e found
  obtain ⟨lt, right⟩ := ok i e found
  exact ⟨lt_of_lt_of_le lt (Nat.le_max_left _ _), right⟩

/-- A changed interpretation need agree only on comparisons kept in the
table. In particular agreement on all potential requests is unnecessary. -/
theorem change_iff (ok : s.Sound answer) : s.Sound next ↔
    ∀ i e, s.row i = some e → answer e.origin = next e.origin := by
  constructor
  · intro good i e hit
    exact (ok i e hit).2.symm.trans (good i e hit).2
  · intro agree i e hit
    exact ⟨(ok i e hit).1, (ok i e hit).2.trans (agree i e hit)⟩

def save (s : Table C) (i : Nat) (q : Request C) : Option Bool → Table C
  | none => s
  | some b => { s with row := fun j => if j = i then some ⟨q,b⟩ else s.row j }

theorem save_iff (ok : s.Sound answer) :
    (s.save i q (some b)).Sound answer ↔ i < s.size ∧ b = answer q := by
  constructor
  · intro good
    exact good i ⟨q,b⟩ (by simp [save])
  · rintro ⟨lt, right⟩ j e hit
    by_cases atSlot : j = i
    · subst j
      simp only [save, ↓reduceIte, Option.some.injEq] at hit
      subst e
      exact ⟨lt,right⟩
    · simp only [save, atSlot, ↓reduceIte] at hit
      exact ok j e hit

/-- The caller remembers the address it chose before running its
children. The children can replace the entire contents. -/
theorem return_from {before : Table C} {result : Option Bool}
    (addr : i < before.size) (room : before.size ≤ s.size)
    (after : s.Sound answer) (valid : ∀ b, result = some b → b = answer q) :
    (s.save i q result).Sound answer := by
  cases result with
  | none => exact after
  | some b => exact (save_iff after).mpr ⟨lt_of_lt_of_le addr room, valid b rfl⟩

def probe [DecidableEq C] (s : Table C) (slot : Nat) (q : Request C) : Option Bool :=
  (s.row slot).bind fun e => fetch id e q

theorem hit [DecidableEq C] (ok : s.Sound answer)
    (symm : ∀ q, answer q = answer q.reverse)
    (found : s.probe i q = some b) : b = answer q := by
  unfold probe at found
  cases stored : s.row i with
  | none => simp [stored] at found
  | some e =>
    rw [stored, Option.bind_some] at found
    exact (precise (fun r b => b = answer r) id).mpr
      ((bool_iff answer).mpr symm) e (ok i e stored).2 q b found

theorem interrupted (s : Table C) (i j : Nat) (r : Request C) :
    (s.save i r none).row j = s.row j := by
  simp [save]

/-- At the end of one lifetime, clear a prefix and choose the
capacity of the new one. -/
def reset (s : Table C) (clear n : Nat) : Table C :=
  ⟨n, fun i => if i < clear then none else s.row i⟩

theorem reset_iff {clear : Nat} :
    s.reset clear n = empty n ↔ ∀ i, clear ≤ i → s.row i = none := by
  constructor
  · intro eq i ge
    have read := congrArg (fun t => t.row i) eq
    simpa [reset, empty, not_lt.mpr ge] using read
  · intro all
    unfold reset empty
    congr 1
    funext j
    split
    · rfl
    · next no => exact all j (le_of_not_gt no)

theorem reset_old (ok : s.Sound answer) (n : Nat) : s.reset s.size n = empty n := by
  apply reset_iff.mpr
  intro i ge
  cases r : s.row i with
  | none => rfl
  | some e => exact False.elim (not_lt.mpr ge (ok i e r).1)

/-- The old size is the least uniform prefix bound. A table with
known holes can use the more precise criterion above. -/
theorem least (answer : Request C → Bool) (p : Request C) (old clear n : Nat) :
    (∀ t : Table C, t.size = old → t.Sound answer → t.reset clear n = empty n) ↔
      old ≤ clear := by
  constructor
  · intro always
    by_contra tooShort
    let t := (empty old).save clear p (some (answer p))
    have valid : t.Sound answer := (save_iff (start _)).mpr ⟨lt_of_not_ge tooShort, rfl⟩
    have miss := reset_iff.mp (always t rfl valid) clear le_rfl
    simp [t, save] at miss
  · rintro tBound t rfl good
    apply reset_iff.mpr
    intro i hi
    exact reset_iff.mp (reset_old good n) i (tBound.trans hi)

end Table

end Mettapedia.Machines.PairResults
