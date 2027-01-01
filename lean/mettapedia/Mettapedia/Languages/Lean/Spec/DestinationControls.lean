module

public import Mettapedia.Languages.Lean.Spec.DestinationOptimality
public import Mettapedia.Languages.Lean.Spec.SourceReplayControls

/-!
# A provider, a pair, and a collision

All three earlier names have to be absent on return. A collision
at the last name admits a one-read diagnosis. A second example
has just one member, which is allowed to see its own name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source.ReplayExamples

open Revision Revision.Theory Destination
open Controls (policy)
open Mettapedia.Machines.ReadOnlyQuery

theorem accepted : Admissible policy Theory.empty [first, rest] :=
  (closed_file checked History.empty).1.mp rfl

theorem names : destinations [first, rest] = [`provider, `start, `finish] := by rfl

theorem all_three : cost (scan (destinations [first, rest])) Theory.empty = 3 ∧
    ∀ r, Solves policy Theory.empty [first, rest] r → 3 ≤ cost r Theory.empty :=
  positive History.empty accepted History.empty (.refl _) accepted

theorem last_only :
    let later := occupy Theory.empty `finish
    History policy later ∧ ¬Admissible policy later [first, rest] ∧
      (∃ r, Solves policy Theory.empty [first, rest] r ∧ cost r later = 1) ∧
      ∀ r, Solves policy Theory.empty [first, rest] r → 0 < cost r later := by
  obtain ⟨step, more, no⟩ :=
    accepted.competing History.empty (n := `finish) (by rw [names]; simp)
  exact ⟨step, no, negative History.empty accepted step more no⟩

theorem cannot_always_be_first :
    ¬∃ r, Best policy Theory.empty [first, rest] r := by
  rw [simultaneous History.empty accepted, names]
  decide

theorem singleton_best : ∃ r, Best policy Theory.empty [joint] r :=
  (simultaneous History.empty checked_joint).2 (Nat.le_refl 1)

/-- This target contains a different provider. The empty initial
assumption list does not license overwriting its name. -/
theorem occupied_first : ¬Admissible policy (occupy Theory.empty `provider) [first, rest] :=
  (accepted.competing History.empty (by rw [names]; exact List.mem_cons_self)).2.2

end Mettapedia.Languages.Lean.Spec.Source.ReplayExamples
