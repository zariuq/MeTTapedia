module

public import MettaHyperonFull.Core.Matching

@[expose] public section

set_option autoImplicit false

namespace Metta

mutual

/-- Empty decomposition is exactly runtime equality at the atom boundary. -/
theorem decomposeEq_eq_some_nil_iff_equiv (first second : Atom) :
    Unify.decomposeEq first second = some [] ↔ first.equiv second = true := by
  cases first <;> cases second <;> simp [Unify.decomposeEq, Atom.equiv]
  case expr.expr left right => exact decomposeList_eq_some_nil_iff_equiv left right
termination_by 2 * (sizeOf first + sizeOf second)
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- A list emits no constraints exactly when every position agrees. -/
theorem decomposeList_eq_some_nil_iff_equiv (first second : List Atom) :
    Unify.decomposeList first second = some [] ↔ Atom.equivList first second = true := by
  cases first <;> cases second <;> simp [Unify.decomposeList, Atom.equivList]
  case cons.cons a left b right =>
    rw [← decomposeEq_eq_some_nil_iff_equiv a b,
      ← decomposeList_eq_some_nil_iff_equiv left right]
    cases Unify.decomposeEq a b <;> cases Unify.decomposeList left right <;> simp
termination_by 2 * (sizeOf first + sizeOf second) + 1
decreasing_by
  all_goals simp_wf
  all_goals omega

end

mutual

theorem equiv_self_eq_beq (atom : Atom) : atom.equiv atom = atom.beq atom := by
  cases atom with
  | sym name => rfl
  | var name => rfl
  | gnd value => cases value <;> rfl
  | expr args => exact equivList_self_eq_beqList args
termination_by 2 * sizeOf atom
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem equivList_self_eq_beqList (atoms : List Atom) :
    Atom.equivList atoms atoms = Atom.beqList atoms atoms := by
  cases atoms with
  | nil => rfl
  | cons head tail =>
      simp only [Atom.equivList, Atom.beqList, equiv_self_eq_beq head,
        equivList_self_eq_beqList tail]
termination_by 2 * sizeOf atoms + 1
decreasing_by
  all_goals simp_wf
  all_goals omega

end

/-- An equation with equal runtime values leaves the existing substitution intact. -/
theorem unifyRounds_single_of_equiv {first second : Atom} (same : first.equiv second = true)
    (fuel : Nat) (subst : Subst) : Unify.unifyRounds fuel [(first, second)] subst = some subst := by
  have noConstraints := (decomposeEq_eq_some_nil_iff_equiv first second).mpr same
  cases fuel <;> simp [Unify.unifyRounds, Unify.decomposeAll, noConstraints]

theorem unifyValues_pair_of_beq_self {atom : Atom} (same : (atom == atom) = true) :
    Bindings.unifyValues [atom, atom] = some [] := by
  have equal : atom.equiv atom = true := by
    rw [equiv_self_eq_beq]
    exact same
  exact unifyRounds_single_of_equiv equal _ []

example : Bindings.unifyValues [.expr [.sym "datum", .var "x"], .expr [.sym "datum", .var "x"]] =
    some [] := unifyValues_pair_of_beq_self rfl

example : Unify.decomposeEq (.var "x") (.sym "datum") ≠ some [] := by
  simp [Unify.decomposeEq]

example : Unify.decomposeEq (.sym "x") (.sym "datum") = none := rfl

end Metta
