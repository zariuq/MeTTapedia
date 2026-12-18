module

public import Mettapedia.GSLT.Compilation.Correctness.OccurrencePlugging
public import Mettapedia.OSLF.NativeTypes.Instances.Local.Structural
public import Mettapedia.OSLF.MeTTaIL.GeneralOccurrenceLocalControls

/-!
# Physical bag occurrences below a binder

Use the existing conditional acceptance language. The first two bag
members are identical. A third has an ambient variable under its binder.
The provider accepts zero, so closing the ambient variable can enable
another occurrence. This change requires a new coverage check.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.OccurrencePluggingControls

open Mettapedia.OSLF.MeTTaIL Syntax GeneralOccurrenceFrontier
open LocalEquationFree.Controls (term zero binder successor accept plan whole_profile_foundation
  whole_profile_equation_free whole_profile_generic queryRows)
open Mettapedia.GSLT.Compilation.Correctness.OccurrencePlugging
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.OSLF.Framework.RedexPosition (plug subtermAt)

def live := binder (successor zero)
def held := binder (successor (.bvar 1))
def result := binder (accept zero)
def input := Pattern.collection .hashBag [live,live,held] none
def close : ContextSubstitution.Assignment := fun _ => zero

def before : Request := ⟨plan,[term],.collection .hashBag term,input⟩
def after : Request := ⟨plan,[],.collection .hashBag term,ContextSubstitution.substitute close input⟩

def finished (q : Request) := LocalEquationFree.run q (LocalEquationFree.workBound q)

theorem admitted : Admitted before ∧ Admitted after := by
  constructor <;> refine ⟨rfl,whole_profile_foundation,checkOpenPatternWellSorted_sound ?_⟩ <;>
    decide +kernel

theorem exhaustive :
    checkCertificate before (finished before) ∧ checkCertificate after (finished after) :=
  ⟨LocalEquationFree.certificate_at_workBound admitted.1 whole_profile_equation_free whole_profile_generic,
    LocalEquationFree.certificate_at_workBound admitted.2 whole_profile_equation_free whole_profile_generic⟩

def trace {q : Request} (r : Answer q) :=
  let step := r.val.firing
  (step.job.declaration.declarationIndex,step.job.site.address,step.job.site.focusBound,
    queryRows step.premiseHistory,step.target)

/-- The two sites differ in the first component of their addresses.
The two declarations and the two answers to the guard are additional
and independent choices of proof. -/
def expected (i : Nat) (j : Nat) :=
  let target := Pattern.collection .hashBag ([live,live,held].set j result) none
  ([0,1] : List Nat).map fun row => (i,[j,0,0],[term,term],[row],target)

/-- Compare a finite observed run to the certified final state using
quiescence of the actual agenda, independent of the size of the bound. -/
private theorem observed (q : Request) (empty : q.plan.equations = []) (k : Nat)
    (idle : (LocalEquationFree.run q k).agenda.isEmpty) :
    finished q = LocalEquationFree.run q k := by
  let n := LocalEquationFree.workBound q
  exact (LocalEquationFree.run_stable empty (k+n) (Nat.le_add_left ..)).symm.trans
    ((LocalEquationFree.run_resume q k n).trans
      (LocalEquationFree.run_idle q n _ (List.isEmpty_iff.mp idle)))

private theorem observed_before : finished before = LocalEquationFree.run before 300 :=
  observed before whole_profile_equation_free _ (by decide +kernel)

private theorem observed_after : finished after = LocalEquationFree.run after 500 :=
  observed after whole_profile_equation_free _ (by decide +kernel)

theorem actual :
    (finished before).answers.map trace =
      expected 0 0 ++ expected 0 1 ++ expected 1 0 ++ expected 1 1 := by
  rw [observed_before]
  decide +kernel

/-- Deleting one of the checked proofs preserves both observed target
patterns. It invalidates the certificate for all physical occurrences. -/
theorem forgotten :
    let s := finished before
    let partialState := {s with answers := s.answers.drop 1}
    destinations partialState = destinations s ∧
    checkCertificate before partialState = false := by
  rw [observed_before]
  decide +kernel

/-- Here the old destinations indeed survive closure. This is a fact
about this particular guard and provider. -/
theorem retained :
    ∀ z ∈ (finished before).answers.filterMap (replay close), z ∈ destinations (finished after) := by
  intro z hit
  have known : ((finished before).answers.filterMap (replay close)).all
      ((destinations (finished after)).contains ·) := by
    rw [observed_before,observed_after]
    decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp known z hit)

def fresh := Pattern.collection .hashBag [live,live,result] none

theorem computed :
    (destinations (finished before)).length = 2 ∧
    ((finished before).answers.filterMap (replay close)).length = 8 ∧
    (finished after).answers.length = 12 ∧
    (destinations (finished after)).length = 3 ∧
    fresh ∈ destinations (finished after) ∧
    fresh ∉ (finished before).answers.filterMap (replay close) := by
  rw [observed_before,observed_after]
  decide +kernel

/-- All old positions still re-plug. They do not exhaust the new step
relation. The previously blocked third occurrence now satisfies its guard. -/
theorem gained :
    let T := GeneralOccurrenceSemantics.gslt after.plan after.bound after.expected
    T.Step after.root fresh ∧
    ¬ ∃ z ∈ (finished before).answers.filterMap (replay close), T.Equiv z fresh := by
  intro T
  obtain ⟨_,_,_,_,hit,miss⟩ := computed
  refine ⟨(certified admitted.2 exhaustive.2 _).mp ⟨fresh,hit,T.equations.iseqv.refl _⟩,?_⟩
  rintro ⟨z,inside,related⟩
  have same := (Mettapedia.OSLF.NativeTypes.Instances.Local.Structural.no_equation_iff_eq
    whole_profile_equation_free after.bound after.expected z fresh).mp related
  exact miss (same ▸ inside)

/-- Renaming ambient index zero to one must leave the local zero alone
and move the open index under the binder. -/
theorem shifted :
    let ρ := fun n => Pattern.bvar (n+1)
    subtermAt (ContextSubstitution.substitute ρ input) [2,0,0] =
      some (successor (.bvar 2)) ∧
    plug (ContextSubstitution.substitute ρ input) [2,0,0]
      (ContextSubstitution.substitute (ContextSubstitution.lift 1 ρ) (.bvar 0)) ≠
    plug (ContextSubstitution.substitute ρ input) [2,0,0]
      (ContextSubstitution.substitute ρ (.bvar 0)) := by
  decide +kernel

/-- Reusing the old position after moving the third element to the
front or deleting a duplicate changes the selected occurrence. -/
theorem stale :
    let rotated := Pattern.collection .hashBag [held,live,live] none
    let merged := Pattern.collection .hashBag [live,held] none
    subtermAt input [0,0,0] ≠ subtermAt rotated [0,0,0] ∧
    subtermAt input [1,0,0] ≠ subtermAt merged [1,0,0] ∧
    plug input [0,0,0] (accept zero) ≠ plug input [1,0,0] (accept zero) := by
  decide +kernel

#print axioms actual
#print axioms forgotten
#print axioms retained
#print axioms gained
#print axioms exhaustive
#print axioms shifted
#print axioms stale

end Mettapedia.Validation.GSLT.OccurrencePluggingControls
