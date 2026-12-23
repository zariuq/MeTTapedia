module

public import Mettapedia.Logic.TierZero.QMetagraph.Execution

/-!
# Sequential and indexed observations of the same events

After a frame has been decoded, the reader may encounter a symbolic step
or an advisory payload. Only symbolic steps advance the state. An indexed
image can instead be read at a nonzero offset in a larger array. The
correspondence is conditional on the actual entries at those offsets.

This concerns semantic outcomes. Physical decompression, resource limits
and integrity of the surrounding frame are separate obligations.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QMetagraph.Views
open Execution

variable {X E H : Type}

inductive Item (E H : Type) where
  | event (e : E)
  | hint (h : H)

def events : List (Item E H) → List E
  | [] => []
  | .event e :: rest => e :: events rest
  | .hint _ :: rest => events rest

theorem events_append (xs ys : List (Item E H)) :
    events (xs ++ ys) = events xs ++ events ys := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases i <;> simp [events,ih]

variable (step : X → E → X → Prop)

/-- Process the items as they arrive, without building an array. -/
def scan (x : X) : List (Item E H) → X → Prop
  | [], z => x = z
  | .event e :: rest, z => ∃ y, step x e y ∧ scan y rest z
  | .hint _ :: rest, z => scan x rest z

theorem scan_iff (xs : List (Item E H)) (x z : X) :
    scan step x xs z ↔ Run step x (events xs) z := by
  induction xs generalizing x with
  | nil =>
    constructor
    · intro h; cases h; exact .idle _
    · intro h; cases h; rfl
  | cons i xs ih =>
    cases i with
    | hint => exact ih x
    | event e =>
      constructor
      · rintro ⟨y,h,tail⟩
        exact .next h ((ih y).mp tail)
      · intro h
        cases h with
        | next first rest => exact ⟨_,first,(ih _).mpr rest⟩

theorem split (x z : X) (xs ys : List (Item E H)) :
    scan step x (xs ++ ys) z ↔ ∃ y, scan step x xs y ∧ scan step y ys z := by
  induction xs generalizing x with
  | nil => simp [scan]
  | cons i xs ih =>
    cases i with
    | hint => exact ih x
    | event e =>
      simp only [List.cons_append,scan,ih]
      constructor
      · rintro ⟨a,first,b,mid,last⟩
        exact ⟨b,⟨a,first,mid⟩,last⟩
      · rintro ⟨b,⟨a,first,mid⟩,last⟩
        exact ⟨a,first,b,mid,last⟩

/-- In particular, changing hint payloads, multiplicity or placement
cannot turn an unsuccessful trace into a successful one. -/
theorem hint_independent {H' : Type} {xs : List (Item E H)} {ys : List (Item E H')}
    (same : events xs = events ys) (x z : X) :
    scan step x xs z ↔ scan step x ys z := by
  rw [scan_iff, scan_iff, same]

def indexed (a : Array E) (i : Nat) : Nat → X → X → Prop
  | 0, x, z => x = z
  | n+1, x, z => ∃ e y, a[i]? = some e ∧ step x e y ∧ indexed a (i+1) n y z

theorem indexed_iff (a : Array E) (i : Nat) (xs : List E)
    (placed : ∀ j, j < xs.length → a[i+j]? = xs[j]?) (x z : X) :
    indexed step a i xs.length x z ↔ Run step x xs z := by
  induction xs generalizing i x with
  | nil =>
    constructor
    · intro h; cases h; exact .idle _
    · intro h; cases h; rfl
  | cons e xs ih =>
    have first : a[i]? = some e := placed 0 (by simp)
    have tail : ∀ j, j < xs.length → a[i+1+j]? = xs[j]? := by
      intro j hj
      rw [show i+1+j = i+(j+1) by omega]
      exact placed (j+1) (Nat.succ_lt_succ hj)
    constructor
    · rintro ⟨q,y,hit,h,rest⟩
      have eq := Option.some.inj (hit.symm.trans first)
      subst q
      exact .next h ((ih _ tail y).mp rest)
    · intro h
      cases h with
      | next h r => exact ⟨e,_,first,h,(ih _ tail _).mpr r⟩

theorem image_segment (before after : List E) (xs : List (Item E H)) (x z : X) :
    indexed step (before ++ (events xs ++ after)).toArray before.length (events xs).length x z ↔
      scan step x xs z := by
  rw [scan_iff]
  apply indexed_iff
  intro j hj
  rw [List.getElem?_toArray, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hj]

/-- A payload can advise a producer. The receiver can verify the recorded
path without requiring that advice or acting on it. -/
theorem scan_derivation (xs : List (Item E H)) (x z : X) :
    scan step x xs z ↔ Mettapedia.Logic.Derives (Rule step) ⟨x,events xs,z⟩ :=
  (scan_iff _ _ _ _).trans derives_iff.symm

end Mettapedia.Logic.TierZero.QMetagraph.Views
