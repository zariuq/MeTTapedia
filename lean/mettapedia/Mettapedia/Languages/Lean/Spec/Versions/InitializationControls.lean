module

public import Mettapedia.Languages.Lean.Spec.Versions.Initialization
public import Mettapedia.Languages.Lean.Spec.Versions.LayoutControls

/-!
# An initializer call and a second declaration are different requests
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Initialization.Examples

open Core Controls

def accepts (xs : List Event) : Bool :=
  (read AxiomPolicy.standard 60 Theory.empty [] [] xs).isSome

def soundAxiom (v : Revision) : Event :=
  .constant (.axiomInfo quotSoundName 1 v.soundType false)

set_option maxHeartbeats 2500000 in
/-- The equality family, the new quotient and its axiom may have a
repeat call before and after the axiom. Checked as five publications
instead, this is a duplicate. -/
theorem repeated_request :
    accepts [.family eqNew,.quotient,.quotient,soundAxiom .v438,.quotient] = true ∧
    replay AxiomPolicy.standard 60 Theory.empty []
      [.family eqNew,.quotient,.quotient,soundAxiom .v438,.quotient] = false := by
  decide +kernel

set_option maxHeartbeats 2500000 in
/-- An initializer cannot produce its own missing prerequisite, authorize
a statement from a different revision or coalesce an ordinary family. -/
theorem missing_or_changed :
    accepts [.quotient,.family eqNew,.quotient] = false ∧
    accepts [.family eqNew,.quotient,.quotient,soundAxiom .v436] = false ∧
    accepts [.family eqNew,.quotient,.family eqNew] = false := by
  decide +kernel

theorem flag_alone :
    let fake := { Theory.empty with env := { Env.empty with quotInit := true } }
    ¬ History AxiomPolicy.standard fake := by
  intro fake prior
  have law := (prior.quotient_iff.mp rfl).2
  obtain ⟨_,bad,_⟩ := law
  cases bad

end Mettapedia.Languages.Lean.Spec.Revision.Initialization.Examples
