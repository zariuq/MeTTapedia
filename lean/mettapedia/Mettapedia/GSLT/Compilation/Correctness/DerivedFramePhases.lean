module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameOrders

/-!
# Exact copies in an interleaved schedule

Project a schedule onto one receiving position. The result is the
whole ordered list of phase numbers for a descendant and the empty
list for every other position. This condition is also sufficient.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Origin

abbrev Step := Position × ℕ
abbrev Clock := Position → ℕ

def visit (r : Position) (clock : Clock) : Clock :=
  fun p => if p = r then clock p + 1 else clock p

def sequence : Order → Clock → List Step
  | [],_ => []
  | p :: ps,clock => (p, clock p) :: sequence ps (visit p clock)

def phases (xs : List Step) (q : Position) : List ℕ :=
  xs.filterMap fun s => if q = s.1 then some s.2 else none

theorem numbers (is : Order) (clock : Clock) (q : Position) :
    phases (sequence is clock) q = List.range' (clock q) (is.count q) := by
  induction is generalizing clock with
  | nil => simp [sequence,phases]
  | cons p ps ih =>
    rw [sequence,phases,List.filterMap_cons]
    by_cases same : q = p
    · subst p
      simp only [↓reduceIte,List.count_cons_self,List.range'_succ]
      exact congrArg (clock q :: ·) ((ih (visit q clock)).trans (by simp [visit]))
    · simp only [same,↓reduceIte]
      change phases (sequence ps (visit p clock)) q = _
      rw [ih,List.count_cons]
      simp [Ne.symm same,visit,same]

def phasesOf (is : Order) := sequence is (fun _ => 0)

theorem read_order (is : Order) (clock : Clock) :
    (sequence is clock).map Prod.fst = is := by
  induction is generalizing clock with
  | nil => rfl
  | cons p ps ih => rw [sequence,List.map_cons,ih]

theorem length (is : Order) : (phasesOf is).length = is.length := by
  simpa [phasesOf] using congrArg List.length (read_order is (fun _ => 0))

theorem list_eq (is : Order) (q : Position) :
    phases (phasesOf is) q = List.range (is.count q) := by
  rw [phasesOf,numbers,List.range'_eq_map_range]
  simp

theorem complete (term : Pattern → Pattern) (ss : Context A) (n : ℕ) (is : Order) :
    is ∈ orders (copies term ss) n ↔
      ∀ p, phases (phasesOf is) p = if p ∈ copies term ss then List.range n else [] := by
  have unique : (copies term ss).Nodup := no_duplicate ..
  rw [exact_orders _ unique]
  apply forall_congr'
  intro p
  rw [list_eq]
  split <;> constructor
  · intro h;rw [h]
  · intro eq;simpa using congrArg List.length eq
  · intro h;rw [h];rfl
  · intro eq;simpa using congrArg List.length eq

theorem lineage (term : Pattern → Pattern) (law : SyntaxAction term)
    (ss : Context A) (n : ℕ) (is : Order) :
    is ∈ orders (copies term ss) n ↔
      (∀ p, SyntaxAction.Occurrences.From term (shape ss) (address ss) p →
        phases (phasesOf is) p = List.range n) ∧
      (∀ p, ¬ SyntaxAction.Occurrences.From term (shape ss) (address ss) p →
        phases (phasesOf is) p = []) := by
  rw [complete]
  have yes (p : Position) : p ∈ copies term ss ↔
      SyntaxAction.Occurrences.From term (shape ss) (address ss) p := seen law _ _ _
  constructor
  · intro h
    exact ⟨fun p origin => (h p).trans (ite_eq_left ((yes p).mpr origin)),
      fun p missing => (h p).trans (ite_eq_right (mt (yes p).mp missing))⟩
  · rintro ⟨active,inactive⟩ p
    split
    · exact active _ ((yes _).mp (by assumption))
    exact inactive _ (mt (yes _).mpr (by assumption))

end Origin

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
