module

public import Mettapedia.Languages.MeTTa.HE.BasisFitLiveKinds

/-!
# Static conditions for sharing HE type comparison

Three independent agreements are useful. Closed comparisons can contain
arbitrary wildcard literals. Strict comparisons can contain arbitrary
shared variables and run in a frame closed under rigidification. At proper
kinds the actual need only have a nonvariable root. The live comparison
preserves the same caller information on these fragments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.BasisFit.Live

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type.MatchModels Spec.Type.RuntimeRefinement
open Spec.Type.Presentation Spec.Type.Presentation.Theory
open Spec.Type.Presentation.MatchSolutionTheory

variable {s t : TypeSubst} {a e arg : Atom} {v : String → Atom}
  {policy : TopPolicy} {how : KindPolicy} {lookup : Atom → Atom → Prop}

theorem apply_ground (s : TypeSubst) (ha : TypeSubst.typeVars a = []) :
    s.apply a = a :=
  TypeSubst.apply_eq_self_of_variables_not_keys s a (by simp [ha])

/-- On closed terms an update has no variable to change, even when
the terms contain wildcard symbols at arbitrary depth. -/
theorem Compare.ground (step : Compare s a e t) (hs : s.Normal)
    (ha : TypeSubst.typeVars a = []) (he : TypeSubst.typeVars e = []) (v : String → Atom) :
    t = s ∧ ReducedTypeConsistent v a e := by
  induction step using Compare.rec
      (motive_2 := fun s as es t _ => s.Normal →
        TypeSubst.typeVarsList as = [] → TypeSubst.typeVarsList es = [] →
        t = s ∧ ReducedTypeListConsistent v as es) with
  | left => exact ⟨rfl, by trivial⟩
  | right => exact ⟨rfl, unknown_right _ _⟩
  | leaf _ _ _ run =>
    have out := normal_presentedValuation_satisfied (run.output_normal hs)
    have eq := ((AppliedTypePresentationMatchRel.solutions run hs _).mp out).2
    rw [applyTypeValuation_of_typeVars_eq_nil _ _ ha,
      applyTypeValuation_of_typeVars_eq_nil _ _ he] at eq
    exact ⟨run.reflexive_output eq, consistent_of_eq _ _ _ (by rw [eq])⟩
  | expr _ ih =>
    simp only [TypeSubst.typeVars] at ha he
    exact ih hs ha he
  | nil => exact ⟨rfl, by trivial⟩
  | @cons s mid last a e as es _ _ ih it =>
    rename_i valid left right
    simp only [TypeSubst.typeVarsList, List.append_eq_nil_iff] at left right
    rw [apply_ground s left.1, apply_ground s right.1] at ih
    obtain ⟨same, head⟩ := ih valid left.1 right.1
    subst mid
    obtain ⟨eq, rest⟩ := it valid left.2 right.2
    exact ⟨eq, head, rest⟩

theorem ground_iff (hs : s.Normal) (prior : TypeSubstSatisfied v s)
    (ha : TypeSubst.typeVars a = []) (he : TypeSubst.typeVars e = []) :
    Compare s a e t ↔ t = s ∧ ReducedTypeConsistent v a e := by
  refine ⟨fun step => step.ground hs ha he v, ?_⟩
  rintro ⟨rfl, raw⟩
  obtain ⟨_, step, _⟩ := realize v hs prior _ _ raw
  exact (step.ground hs ha he v).1 ▸ step

/-- A second sufficient condition allows nonlinear open types. Every
successful ordinary child adds its equation. Simultaneously, preservation
of the model invariant prevents exposing a wildcard at later children. -/
theorem Compare.strict (step : Compare s a e t) (hs : s.Normal) (hc : Closed s)
    (ha : rigidify a = a) (he : rigidify e = e) :
    Closed t ∧ ∀ v, TypeSubstSatisfied v t ↔ TypeSubstSatisfied v s ∧
      applyTypeValuation v a = applyTypeValuation v e := by
  induction step using Compare.rec
      (motive_2 := fun s as es t _ => s.Normal → Closed s →
        as.map rigidify = as → es.map rigidify = es → Closed t ∧
          ∀ v, TypeSubstSatisfied v t ↔ TypeSubstSatisfied v s ∧
            as.map (applyTypeValuation v) = es.map (applyTypeValuation v)) with
  | left => exact (rigidify_not_wild _ (.inl ha)).elim
  | right => exact (rigidify_not_wild _ (.inl he)).elim
  | leaf _ _ _ run =>
    have law := AppliedTypePresentationMatchRel.solutions run hs
    refine ⟨?_, law⟩
    intro w out
    obtain ⟨prior, eq⟩ := (law _).mp out
    have stays := congrArg rigidify eq
    rw [rigidify_apply, rigidify_apply, ha, he] at stays
    exact (law _).mpr ⟨hc _ prior, stays⟩
  | expr _ ih =>
    simp only [rigidify, Atom.expression.injEq] at ha he
    simpa only [applyTypeValuation, Atom.expression.injEq] using ih hs hc ha he
  | nil =>
    rename_i valid closed _ _
    exact ⟨closed, fun _ => by simp⟩
  | @cons s mid last a e as es head _ ih it =>
    rename_i valid closed left right
    simp only [List.map_cons, List.cons.injEq] at left right
    obtain ⟨next, first⟩ :=
      ih valid closed (closed.rigid valid a left.1) (closed.rigid valid e right.1)
    obtain ⟨final, rest⟩ := it (head.invariant valid).1 next left.2 right.2
    refine ⟨final, fun w => ?_⟩
    rw [rest, first, List.map_cons, List.map_cons, List.cons.injEq, and_assoc]
    exact and_congr_right (fun prior => by rw [prior.absorbs, prior.absorbs])

/-- In the common fragment the live update has the same solution
theory as the original comparison, and the next step stays in a
frame suitable for this optimization. -/
theorem Candidate.common (step : Candidate policy s a e t) (hs : s.Normal) (hc : Closed s)
    (ok : Common (a, e)) :
    Closed t ∧ ∀ v, TypeSubstSatisfied v t ↔ TypeSubstSatisfied v s ∧ Fits v a e := by
  have exactRaw : Meets policy s (presentedValuation t) a e := by
    cases step with
    | skip root => exact .inl root
    | @compare t ordinary run =>
      rcases ok with top | unknown | ⟨ha, he⟩
      · change Wild e at top
        apply False.elim
        apply ordinary
        left
        rcases top with rfl | rfl <;> simp [Wild, TypeSubst.apply, Atom.undefinedType, Atom.atomType]
      · change a = Atom.undefinedType at unknown
        subst a
        exact .inr (by simp [Atom.undefinedType, TypeSubst.apply, ReducedTypeConsistent])
      · have law := (run.strict hs hc (hc.rigid hs a ha) (hc.rigid hs e he)).2
        have model := normal_presentedValuation_satisfied (run.invariant hs).1
        exact .inr (consistent_of_eq _ _ _ (((law _).mp model).2))
  have models := (step.exact_iff hs).mpr exactRaw
  have final : ∀ v, TypeSubstSatisfied v t ↔ TypeSubstSatisfied v s ∧ Fits v a e := by
    intro w
    rw [models, candidate_iff hs]
    exact and_congr_right fun prior => meets_iff_fits hs hc prior ok
  refine ⟨?_, final⟩
  intro w model
  obtain ⟨prior, fits⟩ := (final w).mp model
  exact (final _).mpr ⟨hc _ prior, ok.admissible.preserve fits⟩

theorem candidate_agreement (hs : s.Normal) (hc : Closed s) (ok : Common (a, e)) :
    (∃ t, Candidate policy s a e t ∧ TypeSubstSatisfied v t) ↔
      ∃ t, BasisFit.Candidate policy s a e t ∧ TypeSubstSatisfied v t := by
  constructor
  · rintro ⟨_, step, model⟩
    obtain ⟨prior, fits⟩ := ((step.common hs hc ok).2 v).mp model
    exact (candidate_iff hs).mpr ⟨prior, (meets_iff_fits hs hc prior ok).mpr fits⟩
  · rintro ⟨_, raw, model⟩
    exact preserves_candidate hs raw model

/-- The two comparison optimizations have different guards. Metatype
evidence needs a fixed outer symbol or constructor. Ordinary candidate
types can be arbitrarily open under the shared strictness criterion. -/
theorem argument_agreement (hs : s.Normal) (hc : Closed s)
    (metatype : Kind (s.apply e) → ∀ a, lookup arg a → ∀ x, s.apply a ≠ .var x)
    (ordinary : ¬Kind (s.apply e) → ∀ a, lookup arg a → Common (a, e)) :
    (∃ t, Argument policy how lookup s arg e t ∧ TypeSubstSatisfied v t) ↔
      ∃ t, BasisFit.Argument policy how lookup s arg e t ∧ TypeSubstSatisfied v t := by
  by_cases kind : Kind (s.apply e)
  · exact kind_argument_agreement hs kind (metatype kind)
  constructor
  · rintro ⟨_, step, out⟩
    cases step with
    | held hold => exact ⟨s, .kind hold, out⟩
    | declared _ k => exact (kind k).elim
    | typed no _ found run =>
      obtain ⟨_, source, model⟩ :=
        (candidate_agreement hs hc (ordinary kind _ found)).mp ⟨_, run, out⟩
      exact ⟨_, .typed no kind found source, model⟩
  · rintro ⟨_, step, out⟩
    cases step with
    | kind hold => exact ⟨s, .held hold, out⟩
    | declared _ k => exact (kind k).elim
    | typed no _ found run =>
      obtain ⟨_, live, model⟩ := preserves_candidate hs run out
      exact ⟨_, .typed no kind found live, model⟩

end Mettapedia.Languages.MeTTa.HE.BasisFit.Live
