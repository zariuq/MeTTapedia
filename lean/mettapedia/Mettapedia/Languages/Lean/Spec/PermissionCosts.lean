module

public import Mettapedia.Languages.Lean.Spec.RetainedPermission
public import Mettapedia.Machines.ReadOnlyQuery.RequirementCosts

/-!
# Exact inspection cost of a retained access question

For ordinary and partial callers an absent name might acquire an
unsafe definition. An unsafe caller may use all three kinds, so it
only needs evidence of presence. This difference changes the optimal
number of reads of a still incomplete input.

The lower bound concerns readers presented with an arbitrary extension
of the original table. It counts individual name lookups. A stronger
index or a promise restricting possible extensions changes that model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source.Permission

open _root_.Lean (Name DefinitionSafety)
open Mettapedia.Machines.ReadOnlyQuery.Requirements

/-- The first observation for each distinct name is already available
to the resumed reader. Unavailable names form its remaining questions. -/
def minimumReads (E F : Env) (s : DefinitionSafety) (xs : List Name) : Nat :=
  match resolve E s xs with
  | .ready | .blocked => 0
  | .pending =>
    match resolve F s xs with
    | .ready => (holes E.lookup xs).length
    | .blocked => 1
    | .pending => if s = .unsafe then 1 else (holes E.lookup xs).length

theorem optimum (E F : Env) (more : E.LE F) (s : DefinitionSafety) (xs : List Name) :
    Optimum (allowed s) E.lookup xs F.lookup (minimumReads E F s xs) := by
  have grow : Grows E.lookup F.lookup := fun _ _ h => more.lookup h
  unfold minimumReads
  cases first : resolve E s xs with
  | ready | blocked =>
    apply zero
    unfold resolve at first
    simp [first]
  | pending =>
    cases now : resolve F s xs with
    | ready => exact complete_cost grow now
    | blocked => exact conflict_cost grow first now
    | pending =>
      by_cases wild : s = .unsafe
      · subst s
        simp only [ite_true]
        refine presence_cost first now ?_ ?_
        · intro n _
          exact ⟨.axiomInfo n 0 (.sort .zero) false, rfl⟩
        · intro n _ ci
          exact decide_eq_true ((required .unsafe ci).mpr (greatest ci))
      · simp only [ite_eq_right wild]
        refine pending_cost grow now ?_
        intro n _
        refine ⟨.axiomInfo n 0 (.sort .zero) true, ?_⟩
        cases s <;> first | rfl | contradiction

end Mettapedia.Languages.Lean.Spec.Source.Permission
