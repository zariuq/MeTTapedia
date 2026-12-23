module

public import Mathlib.Data.List.FinRange

/-! # Reading a table with a different result type at each position -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Direct

def collect {k : Nat} {A : Fin k → Type} (f : (i : Fin k) → Option (A i)) :
    Option ((i : Fin k) → A i) :=
  if all : (List.finRange k).all (fun i => (f i).isSome) then
    some fun i => (f i).get (List.all_eq_true.mp all i (List.mem_finRange _))
  else none

theorem collect_iff {k : Nat} {A : Fin k → Type} {f : (i : Fin k) → Option (A i)}
    {table : (i : Fin k) → A i} :
    collect f = some table ↔ ∀ i, f i = some (table i) := by
  unfold collect
  split
  · rw [Option.some.injEq]
    constructor
    · rintro rfl i
      exact (Option.some_get _).symm
    · intro seen
      funext i
      exact Option.some.inj ((Option.some_get _).trans (seen i))
  · rename_i missing
    exact iff_of_false (by intro eq; cases eq) fun seen =>
      missing (List.all_eq_true.mpr fun i _ => by simp [seen])

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Direct
