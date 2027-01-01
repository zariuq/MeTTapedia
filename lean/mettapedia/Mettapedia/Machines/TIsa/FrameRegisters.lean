module

public import Mettapedia.Machines.TIsa.WordExecution

/-!
# Keeping immutable frame words in spare registers

The receipt at slot 21 changes on payment. Slot 20 reads the granted
budget. The other slots denote the original frame, independently of
the contents of the regions they describe.

The same register can hold several frame slots exactly when those
slots agree at this entry. This covers both a location assignment
that never aliases and a checked entry with coincident values.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FrameRegisters

open SourceSyntax WordExecution

abbrev Slot := Fin 24

structure Layout (P : Type) where
  place : Slot → Option P
  dynamic : place 21 = none

variable {P : Type} {L : Layout P} {s : State} {bank : P → Word}

def Holds (L : Layout P) (s : State) (bank : P → Word) : Prop :=
  ∀ i p, L.place i = some p → bank p = s.frameWord i

def Compatible (L : Layout P) (s : State) : Prop :=
  ∀ i j p, L.place i = some p → L.place j = some p → s.frameWord i = s.frameWord j

theorem Holds.compatible (h : Holds L s bank) : Compatible L s :=
  fun i j p a b => (h i p a).symm.trans (h j p b)

theorem Holds.again {u : State} (h : Holds L s bank) :
    Holds L u bank ↔ ∀ i p, L.place i = some p → s.frameWord i = u.frameWord i := by
  constructor
  · intro yes i p hit
    exact (h i p hit).symm.trans (yes _ _ hit)
  · intro same i p hit
    exact (h _ _ hit).trans (same _ _ hit)

theorem Holds.change {u : State} (h : Holds L s bank) (header : u.frame = s.frame)
    (budget : u.budget = s.budget) : Holds L u bank := by
  apply h.again.mpr
  intro i p hit
  have stable : i ≠ 21 := by
    rintro rfl
    rw [L.dynamic] at hit
    contradiction
  simp only [State.frameWord, stable, ite_false, header, budget]

section Filling

variable [DecidableEq P]

def fill (L : Layout P) (s : State) : List Slot → (P → Word) → P → Word
  | [], bank => bank
  | i :: is, bank =>
    let after := fill L s is bank
    match L.place i with
    | none => after
    | some p => Function.update after p (s.frameWord i)

theorem fill_at (agree : Compatible L s) {i : Slot} {p : P} (mapped : L.place i = some p)
    {is : List Slot} (mem : i ∈ is) :
    fill L s is bank p = s.frameWord i := by
  induction is with
  | nil => cases mem
  | cons j js ih =>
    rw [fill]
    cases here : L.place j with
    | none =>
      exact ih ((List.mem_cons.mp mem).resolve_left (by rintro rfl; rw [mapped] at here; contradiction))
    | some q =>
      by_cases same : p = q
      · subst q
        exact (Function.update_self ..).trans (agree j i p here mapped)
      · change Function.update (fill L s js bank) q (s.frameWord j) p = _
        rw [Function.update_of_ne same]
        apply ih
        exact (List.mem_cons.mp mem).resolve_left (by
          rintro rfl
          exact same (Option.some.inj (mapped.symm.trans here)))

theorem untouched (L : Layout P) (s : State) (bank : P → Word) (p : P)
    (free : ∀ i, L.place i ≠ some p) (is : List Slot) : fill L s is bank p = bank p := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [fill]
    cases hit : L.place i with
    | none => exact ih
    | some q =>
      have diff : p ≠ q := by rintro rfl; exact free _ hit
      exact (Function.update_of_ne diff _ _).trans ih

def preload (L : Layout P) (s : State) (bank : P → Word) :=
  fill L s (List.finRange 24) bank

theorem ready (h : Compatible L s) (bank : P → Word) : Holds L s (preload L s bank) :=
  fun i p found => fill_at h found (by simp)

theorem possible (L : Layout P) (s : State) :
    (∃ file, Holds L s file) ↔ Compatible L s :=
  ⟨fun ⟨_, h⟩ => h.compatible, fun h => ⟨_, ready h (fun _ => 0)⟩⟩

end Filling

/-- Selection outside the logical register bank. -/
def fetch (L : Layout P) (s : State) (bank : P → Word) (i : Slot) : Word :=
  match L.place i with
  | some p => bank p
  | none => s.frameWord i

theorem fetch_iff :
    (∀ i, fetch L s bank i = s.frameWord i) ↔ Holds L s bank := by
  constructor
  · intro use i p whereAt
    simpa [fetch, whereAt] using use i
  · intro h i
    rw [fetch]
    split
    · next p hit => exact h i p hit
    · rfl

theorem receipt (L : Layout P) (s : State) (bank : P → Word) :
    fetch L s bank 21 = s.spent := by
  simp [fetch, L.dynamic, State.frameWord]

end Mettapedia.Machines.TIsa.FrameRegisters
