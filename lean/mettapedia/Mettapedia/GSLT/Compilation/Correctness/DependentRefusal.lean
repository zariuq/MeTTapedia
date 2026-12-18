module

public import Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
public import Mettapedia.GSLT.Compilation.Correctness.DependentSeparation

/-!
# A finite refutation of a dependent declaration

One occurrence with two distinct rigid family indices precludes every
typing certificate for the selected declaration. An unresolved term,
or simply running out of search, does not produce this evidence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open DependentFormation (mismatchAt mismatchAt_refutes)

def incompatible (e : Entry) : Check → Bool
  | .scope _ => false
  | .field _ t a => mismatchAt e.registration t a

def refuted (L : Language) : Bool := L.declarations.any (incompatible L.entry)

theorem refutation {L : Language} (bad : refuted L) : ¬ Formed L := by
  intro formed
  obtain ⟨q,member,mismatch⟩ := List.any_eq_true.mp bad
  have valid := (formed_iff L).mpr formed q member
  cases q with
  | scope => contradiction
  | field Γ v t =>
    exact mismatchAt_refutes mismatch Γ
      ((DependentFormation.answers_iff (P := program L.entry) _).mp valid)

theorem no_receipt {L : Language} (bad : refuted L) :
    ¬ ∃ h, replay L.entry L.declarations h :=
  fun proof => refutation bad ((verified L).mp proof)

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.no_receipt
