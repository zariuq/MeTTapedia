module

public import Mettapedia.GSLT.Core.Reducts
public import Mettapedia.GSLT.Core.StructuralIsomorphism

/-!
# When two theories are the same up to their equations

A reading of the terms of one theory as terms of another that keeps and reflects equality and steps, and that reaches
every term up to the equations, is an isomorphism of the classes (`classIsomorphism`). Isomorphic theories have the same
runs (`multiStep_iff`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.dupNamespace false

namespace Mettapedia.GSLT.GSLT.StructuralIsomorphism

open Mettapedia.GSLT.IndexedOperational.Reducts (quotientTheory)

universe u v

/-- **Isomorphic theories have the same runs.** -/
theorem multiStep_iff {source target : GSLT} (isomorphism : StructuralIsomorphism source target)
    (first second : source.Term) :
    target.MultiStep (isomorphism.termEquiv first) (isomorphism.termEquiv second) ↔ source.MultiStep first second := by
  constructor
  · intro run
    generalize starts : isomorphism.termEquiv first = begins at run
    generalize ends : isomorphism.termEquiv second = finish at run
    induction run generalizing first with
    | refl _ => rw [isomorphism.termEquiv.injective (starts.trans ends.symm)]; exact .refl _
    | @step _ middle _ one _ later =>
      obtain ⟨middle, rfl⟩ := isomorphism.termEquiv.surjective middle
      subst starts
      exact .step ((isomorphism.step_iff _ _).mp one) (later middle rfl ends)
  · intro run
    induction run with
    | refl _ => exact .refl _
    | step one _ later => exact .step ((isomorphism.step_iff _ _).mpr one) later

variable {G : GSLT.{u}} {H : GSLT.{v}}

/-- **A reading that keeps and reflects equality and steps, and reaches every term, is an isomorphism of the classes.** -/
noncomputable def classIsomorphism (read : G.Term → H.Term)
    (equal : ∀ first second, G.equations.r first second ↔ H.equations.r (read first) (read second))
    (steps : ∀ first second, G.Step first second ↔ H.Step (read first) (read second))
    (onto : ∀ target, ∃ term, H.equations.r (read term) target) :
    StructuralIsomorphism (quotientTheory G) (quotientTheory H) :=
  let classes : (quotientTheory G).Term ≃ (quotientTheory H).Term := Equiv.ofBijective
    (Quotient.map read fun first second same => (equal first second).mp same) ⟨by
      rintro ⟨first⟩ ⟨second⟩ same
      exact Quotient.sound ((equal first second).mpr (Quotient.exact same)), by
      rintro ⟨target⟩
      obtain ⟨term, same⟩ := onto target
      exact ⟨Quotient.mk _ term, Quotient.sound same⟩⟩
  { termEquiv := classes
    equiv_iff := fun _ _ => classes.injective.eq_iff
    step_iff := by
      intro first second
      constructor
      · rintro ⟨source, target, starts, ends, step⟩
        obtain ⟨source', one⟩ := onto source
        obtain ⟨target', two⟩ := onto target
        obtain ⟨next, step, same⟩ := H.rewrites_resp_left (H.equations.symm one) step
        refine ⟨source', target', classes.injective ?_, classes.injective ?_, (steps source' target').mpr
          (H.rewrites_resp_right step (H.equations.trans (H.equations.symm same) (H.equations.symm two)))⟩
        · exact (Quotient.sound one).trans starts
        · exact (Quotient.sound two).trans ends
      · rintro ⟨source, target, rfl, rfl, step⟩
        exact ⟨_, _, rfl, rfl, (steps source target).mp step⟩ }

/-- It sends the class of a term to the class of its reading. -/
theorem classIsomorphism_mk {read : G.Term → H.Term}
    {equal : ∀ first second, G.equations.r first second ↔ H.equations.r (read first) (read second)}
    {steps : ∀ first second, G.Step first second ↔ H.Step (read first) (read second)}
    {onto : ∀ target, ∃ term, H.equations.r (read term) target} (term : G.Term) :
    (classIsomorphism read equal steps onto).termEquiv (Quotient.mk _ term) = Quotient.mk _ (read term) := rfl

end Mettapedia.GSLT.GSLT.StructuralIsomorphism
