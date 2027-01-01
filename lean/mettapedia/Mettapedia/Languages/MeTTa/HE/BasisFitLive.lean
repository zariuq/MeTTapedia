module

public import Mettapedia.Languages.MeTTa.HE.BasisFitParameter

/-!
# Resolving open HE types between sibling comparisons

An ordinary type comparison sees two visible roots. At a pair of
expressions it checks the first children and uses the resulting
presentation to expose the next two children. In particular, a variable
can become a compound containing a literal unknown before it is read a
second time. This differs from recursing on the two original raw trees.

The result below relates the two specifications for arbitrary nesting.
Every finite solution of the raw comparison is retained. The converse
has an exact test on the canonical output presentation. These statements
concern one pair of types and make no assumptions about candidate order,
evaluation, or success of any other part of a call.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.BasisFit.Live

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type.RuntimeRefinement
open Spec.Type.Presentation Spec.Type.Presentation.Theory
open Spec.Type.Presentation.MatchSolutionTheory Spec.Type.Presentation.Completeness

variable {s t u : TypeSubst} {a e : Atom} {as es : List Atom} {v w : String → Atom}

/-- Literal unknowns are accepted on either side at every depth. -/
theorem unknown_right (v : String → Atom) (a : Atom) :
    ReducedTypeConsistent v a Atom.undefinedType := by
  cases a with
  | symbol name =>
    by_cases h : name = "%Undefined%"
    · subst name; trivial
    · unfold ReducedTypeConsistent
      split <;> simp_all [Atom.undefinedType]
  | var | grounded | expression => trivial

mutual

/-- Syntactic agreement in a model always gives recursive consistency.
A model can also satisfy strictly weaker wildcard comparisons. -/
theorem consistent_of_eq (v : String → Atom) (a e : Atom)
    (eq : applyTypeValuation v a = applyTypeValuation v e) :
    ReducedTypeConsistent v a e := by
  by_cases left : a = Atom.undefinedType
  · subst a; trivial
  by_cases right : e = Atom.undefinedType
  · subst e; exact unknown_right _ _
  by_cases leaf : ReducedTypeLeafShape a e
  · exact (reducedTypeConsistent_iff_applied_eq_of_leaf v a e leaf left right).mpr eq
  cases a <;> cases e <;> try exact (leaf trivial).elim
  simp only [applyTypeValuation, Atom.expression.injEq] at eq
  exact list_consistent_of_eq v _ _ eq
termination_by 2 * sizeOf a

theorem list_consistent_of_eq (v : String → Atom) (as es : List Atom)
    (eq : as.map (applyTypeValuation v) = es.map (applyTypeValuation v)) :
    ReducedTypeListConsistent v as es := by
  cases as <;> cases es <;> simp only [List.map_nil, List.map_cons, List.cons.injEq,
    reduceCtorEq, ReducedTypeListConsistent] at *
  exact ⟨consistent_of_eq v _ _ eq.1, list_consistent_of_eq v _ _ eq.2⟩
termination_by 2 * sizeOf as + 1
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  omega

end

mutual

/-- Homomorphic replacement may expose new unknowns. Preservation in
the forward direction only requires preservation of ordinary equations. -/
theorem transport (s : TypeSubst) (v w : String → Atom)
    (equations : ∀ x y, applyTypeValuation v x = applyTypeValuation v y →
      applyTypeValuation w (s.apply x) = applyTypeValuation w (s.apply y))
    (a e : Atom) (old : ReducedTypeConsistent v a e) :
    ReducedTypeConsistent w (s.apply a) (s.apply e) := by
  by_cases left : a = Atom.undefinedType
  · subst a
    simp [Atom.undefinedType, TypeSubst.apply, ReducedTypeConsistent]
  by_cases right : e = Atom.undefinedType
  · subst e
    rw [show s.apply Atom.undefinedType = Atom.undefinedType by
      simp [Atom.undefinedType, TypeSubst.apply]]
    exact unknown_right _ _
  by_cases leaf : ReducedTypeLeafShape a e
  · have eq := (reducedTypeConsistent_iff_applied_eq_of_leaf v a e leaf left right).mp old
    exact consistent_of_eq w _ _ (equations a e eq)
  cases a <;> cases e <;> try exact (leaf trivial).elim
  simp only [TypeSubst.apply, ReducedTypeConsistent] at old ⊢
  exact transport_list s v w equations _ _ old
termination_by 2 * sizeOf a

theorem transport_list (s : TypeSubst) (v w : String → Atom)
    (equations : ∀ x y, applyTypeValuation v x = applyTypeValuation v y →
      applyTypeValuation w (s.apply x) = applyTypeValuation w (s.apply y))
    (as es : List Atom) (old : ReducedTypeListConsistent v as es) :
    ReducedTypeListConsistent w (as.map s.apply) (es.map s.apply) := by
  cases as <;> cases es <;> simp only [List.map_nil, List.map_cons, ReducedTypeListConsistent] at *
  exact ⟨transport s v w equations _ _ old.1, transport_list s v w equations _ _ old.2⟩
termination_by 2 * sizeOf as + 1
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  omega

end

theorem expose (prior : TypeSubstSatisfied v s) (h : ReducedTypeConsistent v a e) :
    ReducedTypeConsistent v (s.apply a) (s.apply e) :=
  transport s v v (fun _ _ he => by rw [prior.absorbs, prior.absorbs, he]) a e h

theorem specialize (model : TypeSubstSatisfied v t)
    (holds : ReducedTypeConsistent (presentedValuation t) a e) :
    ReducedTypeConsistent v a e := by
  have lift (x y : Atom)
      (eq : applyTypeValuation (presentedValuation t) x =
        applyTypeValuation (presentedValuation t) y) :
      applyTypeValuation v x = applyTypeValuation v y := by
    simp only [applyTypeValuation_presented_eq_apply] at eq
    rw [← model.absorbs x, ← model.absorbs y, eq]
  simpa only [TypeSubst.apply_empty] using
    transport [] (presentedValuation t) v (by simpa only [TypeSubst.apply_empty]) a e holds

mutual

/-- Roots are visible at entry. A variable facing a compound takes
one ordinary unification step, even if the compound contains unknowns. -/
inductive Compare : TypeSubst → Atom → Atom → TypeSubst → Prop where
  | left (s : TypeSubst) (e : Atom) : Compare s Atom.undefinedType e s
  | right {s : TypeSubst} {a : Atom} (ordinary : a ≠ Atom.undefinedType) :
      Compare s a Atom.undefinedType s
  | leaf {s t : TypeSubst} {a e : Atom} (left : a ≠ Atom.undefinedType)
      (right : e ≠ Atom.undefinedType) (shape : ReducedTypeLeafShape a e)
      (unify : AppliedTypePresentationMatchRel s a e t) : Compare s a e t
  | expr {s t : TypeSubst} {as es : List Atom} (children : Siblings s as es t) :
      Compare s (.expression as) (.expression es) t

/-- Resolve these two children only after the previous ones have
finished. No later sibling is inspected by an earlier comparison. -/
inductive Siblings : TypeSubst → List Atom → List Atom → TypeSubst → Prop where
  | nil (s : TypeSubst) : Siblings s [] [] s
  | cons {s t u : TypeSubst} {a e : Atom} {as es : List Atom}
      (head : Compare s (s.apply a) (s.apply e) t) (tail : Siblings t as es u) :
      Siblings s (a :: as) (e :: es) u

end

theorem Compare.unique (first : Compare s a e t) (second : Compare s a e u) : t = u := by
  induction first using Compare.rec
      (motive_2 := fun s as es t _ => ∀ {u}, Siblings s as es u → t = u)
      generalizing u with
  | left =>
    cases second with
    | left => rfl
    | right neq | leaf neq => exact (neq rfl).elim
  | right neq =>
    cases second with
    | left => exact (neq rfl).elim
    | right => rfl
    | leaf _ h => exact (h rfl).elim
  | leaf l r shape run =>
    cases second with
    | left => exact (l rfl).elim
    | right => exact (r rfl).elim
    | leaf _ _ _ other => exact run.output_eq other
    | expr => exact False.elim shape
  | expr _ ih =>
    cases second with
    | leaf _ _ shape => exact False.elim shape
    | expr other => exact ih other
  | nil => rename_i h; cases h; rfl
  | cons _ _ ih it =>
    rename_i other
    cases other with
    | cons h tail =>
      cases ih h
      exact it tail

theorem Siblings.unique (first : Siblings s as es t) (second : Siblings s as es u) : t = u :=
  (Compare.expr first).unique (.expr second)

theorem Compare.invariant (step : Compare s a e t) (hs : s.Normal) :
    t.Normal ∧ ∀ v, TypeSubstSatisfied v t → TypeSubstSatisfied v s := by
  induction step using Compare.rec
      (motive_2 := fun s _ _ t _ => s.Normal →
        t.Normal ∧ ∀ v, TypeSubstSatisfied v t → TypeSubstSatisfied v s) with
  | left | right => exact ⟨hs, fun _ h => h⟩
  | leaf _ _ _ run =>
    exact ⟨run.output_normal hs,
      fun v h => ((AppliedTypePresentationMatchRel.solutions run hs v).mp h).1⟩
  | expr _ ih => exact ih hs
  | nil => rename_i valid; exact ⟨valid, fun _ h => h⟩
  | cons _ _ ih it =>
    rename_i valid
    obtain ⟨mid, before⟩ := ih valid
    obtain ⟨last, after⟩ := it mid
    exact ⟨last, fun v h => before v (after v h)⟩

theorem Siblings.invariant (step : Siblings s as es t) (hs : s.Normal) :
    t.Normal ∧ ∀ v, TypeSubstSatisfied v t → TypeSubstSatisfied v s :=
  (Compare.expr step).invariant hs

mutual

/-- All solutions admitted by raw consistency have a finite live
presentation. The recursion decreases on the model image, since
substitution can increase the size of the written term. -/
theorem realize (v : String → Atom) {s : TypeSubst} (hs : s.Normal)
    (prior : TypeSubstSatisfied v s) (a e : Atom) (raw : ReducedTypeConsistent v a e) :
    ∃ t, Compare s a e t ∧ TypeSubstSatisfied v t := by
  by_cases left : a = Atom.undefinedType
  · subst a
    exact ⟨s, .left _ _, prior⟩
  by_cases right : e = Atom.undefinedType
  · subst e
    exact ⟨s, .right left, prior⟩
  by_cases leaf : ReducedTypeLeafShape a e
  · have eq := (reducedTypeConsistent_iff_applied_eq_of_leaf v a e leaf left right).mp raw
    obtain ⟨t, h, _, model⟩ :=
      AppliedTypePresentationMatchRel.exists_of_satisfied hs prior a e eq
    exact ⟨t, .leaf left right leaf h, model⟩
  · cases a <;> cases e <;> try exact (leaf trivial).elim
    simp only [ReducedTypeConsistent] at raw
    obtain ⟨t, run, model⟩ := realize_list v hs prior _ _ raw
    exact ⟨t, .expr run, model⟩
termination_by sizeOf (applyTypeValuation v a)
decreasing_by
  subst_vars
  simp [applyTypeValuation]

theorem realize_list (v : String → Atom) {s : TypeSubst} (hs : s.Normal)
    (prior : TypeSubstSatisfied v s) (as es : List Atom) (raw : ReducedTypeListConsistent v as es) :
    ∃ t, Siblings s as es t ∧ TypeSubstSatisfied v t := by
  cases as with
  | nil =>
    cases es with
    | nil => exact ⟨s, .nil _, prior⟩
    | cons => exact False.elim raw
  | cons a as =>
    cases es with
    | nil => exact False.elim raw
    | cons e es =>
      simp only [ReducedTypeListConsistent] at raw
      obtain ⟨mid, step, model⟩ :=
        realize v hs prior (s.apply a) (s.apply e) (expose prior raw.1)
      obtain ⟨last, tail, out⟩ :=
        realize_list v (step.invariant hs).1 model as es raw.2
      exact ⟨last, .cons step tail, out⟩
termination_by sizeOf (as.map (applyTypeValuation v))
decreasing_by
  all_goals subst_vars
  all_goals simp [prior.absorbs]
  omega

end

theorem Compare.retains (step : Compare s a e t) (hs : s.Normal)
    (prior : TypeSubstSatisfied v s) (raw : ReducedTypeConsistent v a e) :
    TypeSubstSatisfied v t := by
  obtain ⟨_, other, model⟩ := realize v hs prior _ _ raw
  rwa [step.unique other]

/-- Every solution of a successful live pass is a raw solution exactly
when the canonical residual assignment is. This tests all variable
assignments at once, including aliases left by an open comparison. -/
theorem Compare.exact_iff (step : Compare s a e t) (hs : s.Normal) :
    (∀ v, TypeSubstSatisfied v t ↔ TypeSubstSatisfied v s ∧ ReducedTypeConsistent v a e) ↔
      ReducedTypeConsistent (presentedValuation t) a e := by
  obtain ⟨valid, back⟩ := step.invariant hs
  constructor
  · intro models
    exact ((models _).mp (normal_presentedValuation_satisfied valid)).2
  · intro raw v
    exact ⟨fun out => ⟨back v out, specialize out raw⟩, fun h => step.retains hs h.1 h.2⟩

/-- Compare the two already visible types under one of the existing
top policies. Only the recursive branch changes. -/
inductive Candidate (policy : TopPolicy) (s : TypeSubst) (a e : Atom) : TypeSubst → Prop where
  | skip (top : Skip policy (s.apply a) (s.apply e)) : Candidate policy s a e s
  | compare {t : TypeSubst} (ordinary : ¬Skip policy (s.apply a) (s.apply e))
      (step : Compare s (s.apply a) (s.apply e) t) : Candidate policy s a e t

variable {policy : TopPolicy}

theorem Candidate.unique (one : Candidate policy s a e t)
    (two : Candidate policy s a e u) : t = u := by
  cases one with
  | skip top =>
    cases two with
    | skip => rfl
    | compare h => exact (h top).elim
  | compare no step =>
    cases two with
    | skip h => exact (no h).elim
    | compare _ other => exact step.unique other

theorem Candidate.invariant (step : Candidate policy s a e t) (hs : s.Normal) :
    t.Normal ∧ ∀ v, TypeSubstSatisfied v t → TypeSubstSatisfied v s := by
  cases step with
  | skip => exact ⟨hs, fun _ h => h⟩
  | compare _ run => exact run.invariant hs

theorem preserves_candidate (hs : s.Normal) (raw : BasisFit.Candidate policy s a e t)
    (model : TypeSubstSatisfied v t) : ∃ t', Candidate policy s a e t' ∧ TypeSubstSatisfied v t' := by
  obtain ⟨prior, fit⟩ := (raw.solutions hs v).mp model
  by_cases skip : Skip policy (s.apply a) (s.apply e)
  · exact ⟨s, .skip skip, prior⟩
  obtain ⟨_, run, out⟩ := realize v hs prior _ _ (fit.resolve_left skip)
  exact ⟨_, .compare skip run, out⟩

theorem Candidate.exact_iff (step : Candidate policy s a e t) (hs : s.Normal) :
    (∀ v, TypeSubstSatisfied v t ↔
      ∃ u, BasisFit.Candidate policy s a e u ∧ TypeSubstSatisfied v u) ↔
    Meets policy s (presentedValuation t) a e := by
  simp only [candidate_iff hs]
  cases step with
  | skip top => simp [Meets, top]
  | compare ordinary run =>
    simp only [Meets, ordinary, false_or]
    exact run.exact_iff hs

end Mettapedia.Languages.MeTTa.HE.BasisFit.Live
