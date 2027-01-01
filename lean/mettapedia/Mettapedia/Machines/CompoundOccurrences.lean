module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

/-!
# The cost of observable compound identity

A reference can name an incoming object or a constructor occurrence in
a particular activation. Reusing the incoming object preserves aliases.
A constructor in the clause is allocated anew even when its value is
closed. If an observer can update one object and read another, losing
this distinction changes an answer.

Two lower bounds concern different resources. An implementation which
chooses fixed locations needs one location per distinguishable object.
A more general store may compress individual states, but independently
writable fields still require every possible assignment to be
distinguishable. These statements concern simultaneous live identities.
There is no obligation to retain the identity of an unreachable object.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CompoundOccurrences

variable {Shared Call Site Value Cell : Type}

abbrev Object (shared call site : Type) := shared ⊕ (call × site)

/-- Return an existing object or evaluate a constructor at this call. -/
def origin (c : Call) : Shared ⊕ Site → Object Shared Call Site
  | .inl a => .inl a
  | .inr i => .inr (c,i)

theorem borrowed (x : Shared) (a b : Call) :
    origin (Site := Site) a (.inl x) = origin b (.inl x) := rfl

theorem private_iff (a b : Call) (i j : Site) :
    origin (Shared := Shared) a (.inr i) = origin b (.inr j) ↔ a = b ∧ i = j := by
  simp [origin]

theorem no_capture (x : Shared) (c : Call) (i : Site) :
    origin c (.inl x) ≠ origin c (.inr i) := by simp [origin]

variable {I : Type} [DecidableEq I] [DecidableEq Cell]

/-- The answer to a write followed by a read from a fixed-location store. -/
def probe (place : I → Cell) (i j : I) : Bool :=
  Function.update (fun _ => false) (place i) true (place j)

omit [DecidableEq I] in
theorem probe_iff (place : I → Cell) (i j : I) :
    probe place i j = true ↔ place i = place j := by
  by_cases same : place j = place i
  · simp [probe, Function.update, same]
  · simp [probe, Function.update, same, Ne.symm same]

theorem exact_iff (place : I → Cell) :
    (∀ i j, probe place i j = probe id i j) ↔ Function.Injective place := by
  constructor
  · intro h i j eq
    exact (probe_iff id _ _).mp ((h i j) ▸ (probe_iff place _ _).mpr eq)
  · intro h i j
    apply Bool.eq_iff_iff.mpr
    rw [probe_iff, probe_iff]
    exact h.eq_iff

/-- Simulation of any finite sequence of updates, allowing shared
inputs to be read again after a later call. -/
def write (place : I → Cell) (start : Cell → Value)
    (edits : List (I × Value)) : Cell → Value :=
  edits.foldl (fun state op => Function.update state (place op.1) op.2) start

theorem read_after (place : I → Cell) (sep : Function.Injective place)
    (start : Cell → Value) (edits : List (I × Value)) (i : I) :
    write place start edits (place i) = write id (start ∘ place) edits i := by
  induction edits generalizing start with
  | nil => rfl
  | cons op rest ih =>
    rcases op with ⟨j,v⟩
    have wait : Function.update start (place j) v ∘ place =
        Function.update (start ∘ place) j v := by
      funext k
      by_cases h : k = j
      · subst k
        simp
      · rw [Function.comp_apply, Function.update_of_ne (sep.ne h), Function.update_of_ne h]
        rfl
    simp only [write, List.foldl_cons]
    exact (ih (Function.update start (place j) v)).trans (by rw [wait]; rfl)

variable [Fintype Shared] [Fintype Call] [Fintype Site]

theorem minimum [DecidableEq Shared] [DecidableEq Call] [DecidableEq Site] [Fintype Cell]
    (place : Object Shared Call Site → Cell)
    (right : ∀ i j, probe place i j = probe id i j) :
    Fintype.card Shared + Fintype.card Call * Fintype.card Site ≤ Fintype.card Cell := by
  simpa [Object] using Fintype.card_le_of_injective place ((exact_iff place).mp right)

theorem store_states [DecidableEq Shared] [DecidableEq Call] [DecidableEq Site]
    {State : Type} [Fintype State] [Fintype Value]
    (save : (Object Shared Call Site → Value) → State)
    (read : State → Object Shared Call Site → Value)
    (faithful : ∀ w i, read (save w) i = w i) :
    Fintype.card Value ^ (Fintype.card Shared + Fintype.card Call * Fintype.card Site) ≤
      Fintype.card State := by
  have inj : Function.Injective save := by
    intro w v eq
    funext i
    rw [← faithful w, ← faithful v, eq]
  simpa [Fintype.card_fun, Object] using Fintype.card_le_of_injective save inj

/-- Sharing by literal position alone loses the distinction between calls. -/
theorem site_alone_fails :
    let a : Object Bool Bool Bool := .inr (true,false)
    let b : Object Bool Bool Bool := .inr (false,false)
    let collapse : Object Bool Bool Bool → Bool ⊕ Bool := Sum.map id Prod.snd
    probe collapse a b = true ∧ probe id a b = false := by
  decide

end Mettapedia.Machines.CompoundOccurrences
