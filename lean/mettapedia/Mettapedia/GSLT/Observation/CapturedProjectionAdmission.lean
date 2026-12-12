module

public import Mathlib.Data.List.Basic

/-! A complete projection admits an exact captured occurrence list. A live
exact list can establish that fact while it still contains the captured prefix.
Otherwise admission reads the held list itself. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.Observation.CapturedProjectionAdmission

variable {Row : Type*}

def admitted (exact : Row → Bool) (prefixIntact : Bool) (held live : List Row) : Bool :=
  (prefixIntact && live.all exact) || held.all exact

theorem admitted_eq_held (exact : Row → Bool) (prefixIntact : Bool)
    (held live : List Row) (kept : prefixIntact = true → held <+: live) :
    admitted exact prefixIntact held live = held.all exact := by
  have liveImpliesHeld : prefixIntact = true → live.all exact = true → held.all exact = true := by
    intro current all
    obtain ⟨suffix, same⟩ := kept current
    rw [← same, List.all_append] at all
    simp only [Bool.and_eq_true] at all
    exact all.1
  cases h : prefixIntact <;> cases a : live.all exact <;>
    simp [admitted, h, a, liveImpliesHeld]

def read (exact selects : Row → Bool) (prefixIntact : Bool) (held live : List Row) :
    Option (List Row) :=
  if admitted exact prefixIntact held live then some (held.filter selects) else none

theorem read_eq_held (exact selects : Row → Bool) (prefixIntact : Bool)
    (held live : List Row) (kept : prefixIntact = true → held <+: live) :
    read exact selects prefixIntact held live =
      if held.all exact then some (held.filter selects) else none := by
  simp only [read, admitted_eq_held exact prefixIntact held live kept]

theorem read_after_edit (exact selects : Row → Bool) (held before after : List Row)
    (beforeIntact afterIntact : Bool)
    (old : beforeIntact = true → held <+: before)
    (new : afterIntact = true → held <+: after) :
    read exact selects beforeIntact held before = read exact selects afterIntact held after := by
  rw [read_eq_held exact selects _ _ _ old, read_eq_held exact selects _ _ _ new]

theorem completed_empty_iff (exact selects : Row → Bool) (prefixIntact : Bool)
    (held live : List Row) (kept : prefixIntact = true → held <+: live) :
    read exact selects prefixIntact held live = some [] ↔
      held.all exact = true ∧ ∀ row ∈ held, selects row = false := by
  rw [read_eq_held exact selects _ _ _ kept]
  cases held.all exact <;> simp [List.filter_eq_nil_iff]

private abbrev Fact := Nat × Option Nat

example : read (fun row : Fact => row.2.isSome) (fun row => row.2 == some 1) false
    [(0, some 1), (2, some 1)] [(0, some 9)] = some [(0, some 1), (2, some 1)] := by decide

example : read (fun row : Fact => row.2.isSome) (fun row => row.2 == some 9) false
    [(0, some 1), (2, some 1)] [(0, some 9)] = some [] := by decide

example : read (fun row : Fact => row.2.isSome) (fun row => row.2 == some 9) false
    [(0, none)] [(0, some 9)] = none := by decide

end Mettapedia.GSLT.Observation.CapturedProjectionAdmission
