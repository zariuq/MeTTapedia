module

public import Mettapedia.Languages.MeTTa.HE.Spec.Type.MatchModels
public import Mettapedia.Languages.MeTTa.HE.Spec.Type.Presentation.Completeness

/-!
# Root wildcard tests with open HE types

The three clauses of `heTypeFits` test the actual, the expected, or a
unified type. In the last clause the repeated head variable unifies the
inputs *before* the negative wildcard premise. Here the atoms are type
syntax, and ordinary unification is HE's existing finite presentation
relation. This is the type-comparison part of a call, with the candidate
types already chosen.

A check on two resolved operands has exactly the models of the HE source
comparison on those operands. Reading the operands through an earlier
substitution can expose a new root wildcard. We characterize exactly when
that change preserves the solutions of the original comparison.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.BasisFit

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type Spec.Type.MatchModels Spec.Type.RuntimeRefinement
open Spec.Type.Presentation Spec.Type.Presentation.Theory
open Spec.Type.Presentation.MatchSolutionTheory Spec.Type.Presentation.Completeness

/-- A test on an existing root. It never binds an open variable. -/
def Wild (t : Atom) : Prop := t = Atom.undefinedType ∨ t = Atom.atomType

@[simp] theorem var_not_wild (x : String) : ¬Wild (.var x) := by
  simp [Wild, Atom.undefinedType, Atom.atomType]

@[simp] theorem expression_not_wild (xs : List Atom) : ¬Wild (.expression xs) := by
  simp [Wild, Atom.undefinedType, Atom.atomType]

theorem widens_iff (a e : Atom) : Widens a e ↔ Wild a ∨ Wild e := by
  simp only [Widens, Wild, or_assoc]

theorem widens_apply {a e : Atom} (wild : Widens a e) (s : TypeSubst) :
    Widens (s.apply a) (s.apply e) := by
  rcases wild with rfl | rfl | rfl | rfl <;>
    simp [Widens, Atom.undefinedType, Atom.atomType, TypeSubst.apply]

/-- Root tests, then the repeated-variable head with its post-unification guard. -/
inductive Check (s : TypeSubst) (a e : Atom) : TypeSubst → Prop where
  | actual (wild : Wild (s.apply a)) : Check s a e s
  | expected (ordinary : ¬Wild (s.apply a)) (wild : Wild (s.apply e)) : Check s a e s
  | unified {t : TypeSubst} (matched : AppliedTypePresentationMatchRel s a e t)
      (guard : ¬Wild (t.apply a)) : Check s a e t

private theorem guard_resolved {s t : TypeSubst} {a e : Atom}
    (matched : AppliedReducedTypeMatchRel s a e t)
    (fa : s.apply a = a) (fe : s.apply e = e) (equal : t.apply a = t.apply e) :
    Wild (t.apply a) ↔ Widens a e := by
  rw [widens_iff]
  cases matched with
  | identical => simp [fa]
  | bindLeft => simp [TypeSubst.apply, TypeSubst.lookup_bind, fe]
  | bindRight => rw [equal]; simp [TypeSubst.apply, TypeSubst.lookup_bind, fa]
  | expression => simp [TypeSubst.apply]

/-- Ordinary unification cannot invent a wildcard at the common root.
This also covers the alias obtained by unifying two distinct variables. -/
theorem guard_iff {s t : TypeSubst} {a e : Atom}
    (normal : s.Normal) (matched : AppliedTypePresentationMatchRel s a e t) :
    Wild (t.apply a) ↔ Widens (s.apply a) (s.apply e) := by
  have self := normal_presentedValuation_satisfied (matched.output_normal normal)
  obtain ⟨prior, equal⟩ := (AppliedTypePresentationMatchRel.solutions matched normal _).mp self
  have absorb (x : Atom) : t.apply (s.apply x) = t.apply x := by
    simpa only [applyTypeValuation_presented_eq_apply] using prior.absorbs x
  simp only [applyTypeValuation_presented_eq_apply] at equal
  have resolved : AppliedReducedTypeMatchRel s (s.apply a) (s.apply e) t := by
    cases matched with
    | ordinary left right step => rw [left, right]; exact step
  rw [← absorb a]
  exact guard_resolved resolved (normal.apply_idempotent _) (normal.apply_idempotent _)
    (by rw [absorb, absorb, equal])

/-- An implementation can dispatch on the resolved roots before unification. -/
theorem check_iff {s t : TypeSubst} {a e : Atom} (normal : s.Normal) :
    Check s a e t ↔
      if Widens (s.apply a) (s.apply e) then t = s
      else AppliedTypePresentationMatchRel s a e t := by
  constructor
  · intro step
    cases step with
    | actual h => rw [ite_eq_left ((widens_iff _ _).mpr (.inl h))]
    | expected _ h => rw [ite_eq_left ((widens_iff _ _).mpr (.inr h))]
    | unified run guard =>
      rw [ite_eq_right (mt (guard_iff normal run).mpr guard)]
      exact run
  · split
    · rename_i h
      rintro rfl
      by_cases wild : Wild (t.apply a)
      · exact .actual wild
      · exact .expected wild (((widens_iff _ _).mp h).resolve_left wild)
    · rename_i h
      exact fun run => .unified run (mt (guard_iff normal run).mp h)

theorem Check.normal {s t : TypeSubst} {a e : Atom}
    (step : Check s a e t) (hs : s.Normal) : t.Normal := by
  cases step with
  | actual | expected => exact hs
  | unified run _ => exact run.output_normal hs

theorem Check.unique {s t u : TypeSubst} {a e : Atom}
    (first : Check s a e t) (second : Check s a e u) (hs : s.Normal) : t = u := by
  rw [check_iff hs] at first second
  split at first <;> rename_i h
  · rw [ite_eq_left h] at second
    exact first.trans second.symm
  · rw [ite_eq_right h] at second
    exact first.output_eq second

/-- A successful comparison preserves the old equations and adds exactly
the source fit on the currently visible types. -/
theorem Check.solutions {s t : TypeSubst} {a e : Atom}
    (step : Check s a e t) (hs : s.Normal) (v : String → Atom) :
    TypeSubstSatisfied v t ↔ TypeSubstSatisfied v s ∧ Fits v (s.apply a) (s.apply e) := by
  rw [check_iff hs] at step
  split at step <;> rename_i h
  · simp [step, Fits, h]
  · rw [AppliedTypePresentationMatchRel.solutions step hs v]
    refine and_congr_right fun prior => ?_
    simp only [Fits, h, false_or, prior.absorbs]

theorem check_model_iff {s : TypeSubst} {a e : Atom} {v : String → Atom} (hs : s.Normal) :
    (∃ t, Check s a e t ∧ TypeSubstSatisfied v t) ↔
      TypeSubstSatisfied v s ∧ Fits v (s.apply a) (s.apply e) := by
  constructor
  · rintro ⟨_, step, out⟩
    exact (step.solutions hs v).mp out
  · rintro ⟨prior, fits⟩
    by_cases h : Widens (s.apply a) (s.apply e)
    · exact ⟨s, (check_iff hs).mpr (by rw [ite_eq_left h]), prior⟩
    · have eq := fits.resolve_left h
      rw [prior.absorbs, prior.absorbs] at eq
      obtain ⟨t, run, _, holds⟩ :=
        AppliedTypePresentationMatchRel.exists_of_satisfied hs prior a e eq
      exact ⟨t, (check_iff hs).mpr (by rw [ite_eq_right h]; exact run), holds⟩

/-- Agreement with the independent HE binding-record semantics, for each
valuation shared by the incoming presentations. -/
theorem check_iff_source {s : TypeSubst} {b : Bindings} {v : String → Atom}
    (hs : s.Normal) (hb : Spec.Match.SolutionTheory.HEAssignmentsNonVariable b)
    (ps : TypeSubstSatisfied v s) (pb : TypeBindingSatisfied v b) (a e : Atom) :
    (∃ t, Check s a e t ∧ TypeSubstSatisfied v t) ↔
      ∃ out, TypeMatchRel (s.apply a) (s.apply e) b out ∧ TypeBindingSatisfied v out := by
  rw [check_model_iff hs, and_iff_right ps]
  constructor
  · exact MatchModels.of_valuation hb pb
  · rintro ⟨_, matched, out⟩
    exact ((MatchModels.solutions matched v).mp out).2

/-- `heParamFits` has only the skip-actual and equality branches.
The caller `heArrowSplitLast` first skips a wildcard parameter. -/
def Param (s : TypeSubst) (a e : Atom) (t : TypeSubst) : Prop :=
  (Wild (s.apply a) ∧ t = s) ∨ (AppliedTypePresentationMatchRel s a e t ∧ ¬Wild (t.apply a))

theorem check_iff_arrow {s t : TypeSubst} {a e : Atom} (hs : s.Normal) :
    Check s a e t ↔
      (Wild (s.apply e) ∧ t = s) ∨ (¬Wild (s.apply e) ∧ Param s a e t) := by
  by_cases wild : Wild (s.apply e)
  · rw [check_iff hs, ite_eq_left ((widens_iff _ _).mpr (.inr wild))]
    simp [wild]
  · simp only [wild, false_and, not_false_eq_true, true_and, false_or]
    constructor
    · intro step
      cases step with
      | actual w => exact .inl ⟨w, rfl⟩
      | expected _ w => exact (wild w).elim
      | unified run guard => exact .inr ⟨run, guard⟩
    · rintro (⟨w, rfl⟩ | ⟨run, guard⟩)
      · exact .actual w
      · exact .unified run guard

/-- Substitution can add solutions by exposing wildcards. It cannot
destroy a solution which already satisfies the substitution. -/
theorem fits_apply {s : TypeSubst} {a e : Atom} {v : String → Atom}
    (prior : TypeSubstSatisfied v s) (fits : Fits v a e) :
    Fits v (s.apply a) (s.apply e) := by
  rcases fits with wild | eq
  · exact .inl (widens_apply wild s)
  · exact .inr (by rw [prior.absorbs, prior.absorbs, eq])

/-- Exact condition for doing the wildcard tests after applying an
incoming substitution without changing the model set. -/
def Stable (s : TypeSubst) (a e : Atom) : Prop :=
  ∀ v, TypeSubstSatisfied v s → (Fits v (s.apply a) (s.apply e) ↔ Fits v a e)

theorem stable_iff {s : TypeSubst} (hs : s.Normal) (a e : Atom) :
    Stable s a e ↔ (Widens (s.apply a) (s.apply e) → Widens a e ∨ s.apply a = s.apply e) := by
  constructor
  · intro stable wide
    have old := (stable _ (normal_presentedValuation_satisfied hs)).mp (.inl wide)
    simpa only [Fits, applyTypeValuation_presented_eq_apply] using old
  · intro safe v prior
    refine ⟨?_, fits_apply prior⟩
    rintro (wild | same)
    · rcases safe wild with old | eq
      · exact .inl old
      · exact .inr (by rw [← prior.absorbs a, ← prior.absorbs e, eq])
    · exact .inr (by simpa only [prior.absorbs] using same)

/-- An unbound name or a variable-to-variable alias is safe. A whole
type variable resolved to either wildcard is the sole obstruction to
sound substitution for *all* pairs. -/
def Safe (s : TypeSubst) : Prop := ∀ x, ¬Wild (s.apply (.var x))

theorem Safe.reflects {s : TypeSubst} (safe : Safe s) {a : Atom}
    (h : Wild (s.apply a)) : Wild a := by
  cases a with
  | var x => exact (safe x h).elim
  | expression xs => simp [TypeSubst.apply] at h
  | symbol | grounded => simpa only [TypeSubst.apply] using h

theorem Safe.stable {s : TypeSubst} (safe : Safe s) (a e : Atom) : Stable s a e := by
  intro v prior
  refine ⟨?_, fits_apply prior⟩
  rintro (wide | same)
  · exact .inl ((widens_iff _ _).mpr (((widens_iff _ _).mp wide).imp safe.reflects safe.reflects))
  · exact .inr (by simpa only [prior.absorbs] using same)

theorem safe_iff_stable {s : TypeSubst} (hs : s.Normal) :
    Safe s ↔ ∀ a e, Stable s a e := by
  refine ⟨fun safe => safe.stable, ?_⟩
  intro stable x wild
  have bad := (stable_iff hs _ _).mp (stable (.var x) (.expression []))
    ((widens_iff _ _).mpr (.inl wild))
  rcases bad with wide | same
  · simp only [widens_iff, var_not_wild, expression_not_wild, or_self] at wide
  · rw [same] at wild
    simp [TypeSubst.apply] at wild

/-- In particular, fixing the guard on the original pair is valid
precisely on the stable fragment. -/
theorem check_source_solutions_iff {s t : TypeSubst} {a e : Atom}
    (hs : s.Normal) (step : Check s a e t) :
    (∀ v, TypeSubstSatisfied v t ↔ TypeSubstSatisfied v s ∧ Fits v a e) ↔ Stable s a e := by
  constructor
  · intro exactFit v prior
    have eq := (step.solutions hs v).symm.trans (exactFit v)
    rwa [and_iff_right prior, and_iff_right prior] at eq
  · intro stable v
    exact (step.solutions hs v).trans (and_congr_right (stable v))

end Mettapedia.Languages.MeTTa.HE.BasisFit
