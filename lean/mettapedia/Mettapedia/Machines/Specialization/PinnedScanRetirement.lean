module

public import Mettapedia.Data.List.OrderedOccurrenceCursor

/-!
# Retiring a pinned scan after its last physical candidate

For full scans the slots run to the captured ceiling. For flat lookups
they run to the end of the captured posting. Marks and failed unifications
can suppress candidates, never generate additional ones. Supplying the
same proof for a composite cursor requires covering its other sources.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.PinnedScanRetirement

open Mettapedia.Data.List.OrderedOccurrenceCursor

variable {α β : Type}

def pending (source : OrderedSpace α) (next : Nat)
    (keep : Occurrence α → Bool) : Cursor α :=
  Cursor.capture keep (source.drop next)

/-- The counter is a physical offset. In particular it need not equal
the number of matches accepted so far. -/
theorem position (source : OrderedSpace α) (next : Nat)
    (keep : Occurrence α → Bool) :
    (Cursor.capture keep source).drain =
      ((source.take next).filter keep) ++ (pending source next keep).drain := by
  simp only [pending, Cursor.drain_capture_exact, ← List.filter_append, List.take_append_drop]

theorem exhausted (source : OrderedSpace α) (next : Nat) :
    source.length ≤ next ↔ ∀ keep, (pending source next keep).step = none := by
  constructor
  · intro done keep
    simp [pending, List.drop_eq_nil_of_le done, Cursor.capture, Cursor.step]
  · intro closed
    have no := closed fun _ => true
    cases rest : source.drop next with
    | nil =>
      have len := congrArg List.length rest
      rw [List.length_drop, List.length_nil] at len
      exact Nat.sub_eq_zero_iff_le.mp len
    | cons o os => simp [pending, rest, Cursor.capture, Cursor.step] at no

/-- The selected branch keeps its entire answer stream. Its failure
falls through to the older alternatives, even under a consumer which
observes order and repeated occurrences. -/
theorem retire (source : OrderedSpace α) (next : Nat)
    (keep : Occurrence α → Bool) (atEnd : source.length ≤ next)
    (deliver : Occurrence α → List β) (branch older : List β) :
    branch ++ (pending source next keep).drain.flatMap deliver ++ older =
      branch ++ older := by
  simp [pending, List.drop_eq_nil_of_le atEnd, Cursor.capture]

/-- A second source can still contain the very same value. -/
theorem dependency_still_answers :
    let a : Occurrence Nat := ⟨7, 42⟩
    let b : Occurrence Nat := ⟨8, 42⟩
    (pending [a] 1 (fun _ => true)).step = none ∧
      (pending [a, b] 1 (fun _ => true)).drain = [b] := by
  simp [pending, Cursor.step, Cursor.capture, Cursor.drain]

end Mettapedia.Machines.Specialization.PinnedScanRetirement
