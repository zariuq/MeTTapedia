module

public import Mettapedia.Languages.MeTTa.HE.BasisFitParameter

/-!
# Where resolving HE type variables changes a comparison

These examples distinguish an open name, a skipped parameter, a literal
nested wildcard, and a wildcard exposed by an earlier equation. The
counterexample to exchange works for both wildcard symbols.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.BasisFit.Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type.MatchModels Spec.Type.RuntimeRefinement
open Spec.Type.Presentation Spec.Type.Presentation.Theory

variable {v : String → Atom} {w : Atom}

/-- Two open variables must alias. Neither can be treated as an
independent wildcard, even when both were fresh at the call site. -/
theorem variable_pair (x y : String) :
    (∃ t, Check [] (.var x) (.var y) t ∧ TypeSubstSatisfied v t) ↔ v x = v y := by
  rw [check_model_iff TypeSubst.normal_empty]
  simp [Fits, widens_iff, applyTypeValuation, TypeSubstSatisfied]

theorem alias_is_safe (x y : String) : Safe [(x, .var y)] := by
  intro z
  simp only [TypeSubst.apply, TypeSubst.lookup]
  split <;> simp

/-- A skipped actual leaves the variable unconstrained. -/
theorem skip_does_not_assign (wild : Wild w) (x : String) (s : TypeSubst) :
    Check [] w (.var x) s ↔ s = [] := by
  rw [check_iff TypeSubst.normal_empty]
  simp [widens_iff, wild]

/-- The expected-wildcard branch belongs to the caller of `heParamFits`.
Removing that branch drops a valid comparison. -/
theorem expected_skip_required (wild : Wild w) (x : String) :
    Check [] (.var x) w [] ∧ ¬∃ s, Param [] (.var x) w s := by
  refine ⟨.expected (by simp) (by simpa), ?_⟩
  rintro ⟨s, (⟨h, _⟩ | ⟨step, guard⟩)⟩
  · simp at h
  · exact guard ((guard_iff TypeSubst.normal_empty step).mpr (by simp [widens_iff, wild]))

/-- Root compatibility is neither transitive nor a congruence. -/
theorem wildcard_not_transitive (wild : Wild w) (v : String → Atom) :
    Fits v (.symbol "N") w ∧ Fits v w (.symbol "S") ∧ ¬Fits v (.symbol "N") (.symbol "S") := by
  refine ⟨.inl ((widens_iff _ _).mpr (.inr wild)), .inl ((widens_iff _ _).mpr (.inl wild)), ?_⟩
  simp [Fits, Widens, Atom.undefinedType, Atom.atomType, applyTypeValuation]

def box (a : Atom) : Atom := .expression [.symbol "Box", a]

theorem fits_box_iff (a e : Atom) :
    Fits v (box a) (box e) ↔ applyTypeValuation v a = applyTypeValuation v e := by
  simp [Fits, widens_iff, box, applyTypeValuation]

theorem box_breaks_compatibility (wild : Wild w) (v : String → Atom) :
    Fits v w (.symbol "N") ∧ ¬Fits v (box w) (box (.symbol "N")) := by
  refine ⟨.inl ((widens_iff _ _).mpr (.inl wild)), ?_⟩
  rw [fits_box_iff]
  rcases wild with rfl | rfl <;> simp [Atom.undefinedType, Atom.atomType, applyTypeValuation]

/-- The pair `Box w = Box x` binds x to w. Because the second occurrence
of x is at the root, a later check against N then skips. -/
def nested (w : Atom) : Atom × Atom := (box w, box (.var "x"))
def flat : Atom × Atom := (.symbol "N", .var "x")

theorem nested_first (wild : Wild w) :
    Accepts Check [] [nested w, flat] (fun _ => w) := by
  let v : String → Atom := fun _ => w
  have fit : Fits v (box w) (box (.var "x")) := by
    rw [fits_box_iff]
    rcases wild with rfl | rfl <;> simp [applyTypeValuation, v, Atom.undefinedType, Atom.atomType]
  obtain ⟨s, first, model⟩ := (check_model_iff (a := box w) (e := box (.var "x"))
    (v := v) TypeSubst.normal_empty).mpr ⟨by simp [TypeSubstSatisfied], by simpa⟩
  have solved := ((first.solutions TypeSubst.normal_empty _).mp
    (normal_presentedValuation_satisfied (first.normal TypeSubst.normal_empty))).2
  simp only [TypeSubst.apply_empty, fits_box_iff, applyTypeValuation_presented_eq_apply] at solved
  have fixed : s.apply w = w := by
    rcases wild with rfl | rfl <;> simp [Atom.undefinedType, Atom.atomType, TypeSubst.apply]
  have next : Check s (.symbol "N") (.var "x") s := by
    apply Check.expected
    · simp [TypeSubst.apply, Wild, Atom.undefinedType, Atom.atomType]
    · rw [← solved, fixed]
      exact wild
  exact ⟨s, .cons first (.cons next (.nil _)), model⟩

/-- Both original constraints cannot hold in any one model. -/
theorem no_joint_model (wild : Wild w) (v : String → Atom) :
    ¬∀ p ∈ [nested w, flat], Fits v p.1 p.2 := by
  intro h
  have boxFit := h (nested w) (by simp)
  have leafFit := h flat (by simp)
  simp only [nested, fits_box_iff] at boxFit
  have eq := leafFit.resolve_left
    (by simp [flat, widens_iff, Wild, Atom.undefinedType, Atom.atomType])
  change applyTypeValuation v (.symbol "N") = applyTypeValuation v (.var "x") at eq
  exact (box_breaks_compatibility wild v).2 ((fits_box_iff _ _).mpr (boxFit.trans eq.symm))

/-- If the root comparison runs first it binds x to N. Both remaining
roots are expressions, so this time no wildcard skip is possible. -/
theorem flat_first (wild : Wild w) : ¬∃ t, Batch Check [] [flat, nested w] t := by
  rintro ⟨t, run⟩
  cases run with | cons head more =>
  cases more with | cons tail completion =>
  cases completion
  have mid := head.normal TypeSubst.normal_empty
  have out := normal_presentedValuation_satisfied (tail.normal mid)
  obtain ⟨prior, second⟩ := (tail.solutions mid _).mp out
  have first := ((head.solutions TypeSubst.normal_empty _).mp prior).2
  apply no_joint_model wild (presentedValuation t)
  simp only [List.forall_mem_cons, nested, flat, List.not_mem_nil, false_implies, implies_true,
    and_true]
  refine ⟨?_, by simpa only [TypeSubst.apply_empty] using first⟩
  have same := second.resolve_left (by simp [widens_iff, box, TypeSubst.apply])
  exact .inr (by simpa only [prior.absorbs] using same)

/-- For recursive inference the nested literal `%Undefined%` places no
condition on x. The root comparison supplies its value in either order. -/
theorem recursive_undefined_iff :
    Accepts CorePlusR2TypePresentationMatchRel [] [nested Atom.undefinedType, flat] v ↔
      v "x" = .symbol "N" := by
  rw [inference_iff TypeSubst.normal_empty]
  simp [TypeSubstSatisfied, CorePlusR2TypeConsistent, ReducedTypeConsistent,
    ReducedTypeListConsistent, Atom.undefinedType, Atom.atomType, nested, flat, box,
    applyTypeValuation, eq_comm]

theorem recursive_atom_impossible :
    ¬Accepts CorePlusR2TypePresentationMatchRel [] [nested Atom.atomType, flat] v := by
  rw [inference_iff TypeSubst.normal_empty]
  simp [TypeSubstSatisfied, CorePlusR2TypeConsistent, ReducedTypeConsistent,
    ReducedTypeListConsistent, Atom.undefinedType, Atom.atomType, nested, flat, box,
    applyTypeValuation]
  intro h; rw [← h]; simp

variable {policy : TopPolicy} {how : KindPolicy}
/-! ## Directional candidate and kind controls -/

/-- A wildcard actual and a variable parameter distinguish the two policies:
the directional comparison binds the variable to `Atom`. -/
theorem learns_actual_atom (x : String) :
    Check [] Atom.atomType (.var x) [] ∧
      ((∃ t, Candidate policy [] Atom.atomType (.var x) t ∧ TypeSubstSatisfied v t) ↔
        v x = Atom.atomType) := by
  refine ⟨.actual (by simp [Wild]), ?_⟩
  rw [candidate_iff TypeSubst.normal_empty]
  simp [Meets, Skip, TypeSubstSatisfied, Atom.atomType, ReducedTypeConsistent, applyTypeValuation, eq_comm]

theorem actual_atom_not_top :
    Check [] Atom.atomType (.symbol "N") [] ∧ ¬∃ t, Candidate .expectedOnly [] Atom.atomType (.symbol "N") t := by
  refine ⟨.actual (by simp [Wild]), ?_⟩
  rintro ⟨t, check⟩
  have fit := ((check.solutions TypeSubst.normal_empty _).mp
    (normal_presentedValuation_satisfied (check.normal TypeSubst.normal_empty))).2
  simp [Meets, Skip, Wild, Atom.atomType, Atom.undefinedType, ReducedTypeConsistent] at fit

/-- At `Symbol` demand, a written symbol is enough even if its only declared
type is unrelated. Testing that type alone would discard the argument. -/
theorem kind_precedes_lookup (lookup : Atom → Atom → Prop) (name : String) :
    Argument policy how lookup [] (.symbol name) Atom.symbolType [] ∧
      ¬∃ t, Check [] (.symbol "N") Atom.symbolType t := by
  refine ⟨.kind (by rw [TypeSubst.apply_empty]; exact .inr .symbol), ?_⟩
  rintro ⟨t, check⟩
  have fit := ((check.solutions TypeSubst.normal_empty _).mp
    (normal_presentedValuation_satisfied (check.normal TypeSubst.normal_empty))).2
  simp [Fits, Widens, Atom.symbolType, Atom.atomType, Atom.undefinedType, applyTypeValuation] at fit

private theorem candidate_two_iff (p q : Atom × Atom) :
    Accepts (Candidate policy) [] [p, q] v ↔
      ∃ s, Candidate policy [] p.1 p.2 s ∧ TypeSubstSatisfied v s ∧ Meets policy s v q.1 q.2 := by
  obtain ⟨a, e⟩ := p
  obtain ⟨a', e'⟩ := q
  constructor
  · rintro ⟨_, run, out⟩
    cases run with | cons first tail =>
    cases tail with | cons second done =>
    cases done
    exact ⟨_, first, (second.solutions (first.normal TypeSubst.normal_empty) _).mp out⟩
  · rintro ⟨_, first, model⟩
    obtain ⟨_, second, out⟩ :=
      (candidate_iff (policy := policy) (a := a') (e := e') (first.normal TypeSubst.normal_empty)).mpr model
    exact ⟨_, .cons first (.cons second (.nil _)), out⟩

private theorem canonical {a e : Atom} {s : TypeSubst} (step : Candidate policy [] a e s) :
    Meets policy [] (presentedValuation s) a e :=
  ((step.solutions TypeSubst.normal_empty _).mp
    (normal_presentedValuation_satisfied (step.normal TypeSubst.normal_empty))).2

private theorem infer_leaf (v : String → Atom) :
    Meets policy [] v flat.1 flat.2 ↔ v "x" = .symbol "N" := by
  simp [flat, Meets, Skip, Atom.atomType, ReducedTypeConsistent, applyTypeValuation, eq_comm]

private theorem infer_nested (v : String → Atom) (wild : Wild w) :
    Meets policy [] v (nested w).1 (nested w).2 ↔ w = Atom.undefinedType ∨ v "x" = w := by
  rcases wild with rfl | rfl <;>
    simp [nested, box, Meets, Skip, ReducedTypeConsistent, ReducedTypeListConsistent,
      Atom.undefinedType, Atom.atomType, applyTypeValuation, eq_comm]

/-- At a strict position a literal unknown leaves the parameter free.
A literal `Atom` binds it, so the subsequent root test can skip. -/
theorem directional_nested_first (wild : Wild w) :
    Accepts (Candidate policy) [] [nested w, flat] v ↔
      v "x" = (if w = Atom.undefinedType then .symbol "N" else Atom.atomType) := by
  rw [candidate_two_iff (policy := policy)]
  have next {s : TypeSubst} (first : Candidate policy [] (nested w).1 (nested w).2 s)
      (model : TypeSubstSatisfied v s) :
      Meets policy s v flat.1 flat.2 ↔
        v "x" = (if w = Atom.undefinedType then .symbol "N" else Atom.atomType) := by
    rcases wild with rfl | rfl
    · have unchanged : s.apply (.var "x") = .var "x" := by
        have identity := (first.solutions TypeSubst.normal_empty (fun n => .var n)).mpr
          ⟨by simp [TypeSubstSatisfied], (infer_nested (policy := policy) _ (.inl rfl)).mpr (.inl rfl)⟩
        simpa only [applyTypeValuation_var_identity] using identity.absorbs (.var "x")
      simp only [flat, Meets, Skip, unchanged, TypeSubst.apply, ite_true]
      simp [TypeSubst.apply, ReducedTypeConsistent, applyTypeValuation, Wild,
        Atom.undefinedType, Atom.atomType, eq_comm] at *
    · have solved := (infer_nested (policy := policy) _ (Or.inr rfl)).mp (canonical first)
      have bound := (infer_nested (policy := policy) _ (Or.inr rfl)).mp
        (((first.solutions TypeSubst.normal_empty v).mp model).2)
      have diff : Atom.atomType ≠ Atom.undefinedType := by
        simp [Atom.atomType, Atom.undefinedType]
      have eq : s.apply (.var "x") = Atom.atomType := solved.resolve_left diff
      exact iff_of_true (.inl (.inl (.inr eq))) (by rw [ite_eq_right diff]; exact bound.resolve_left diff)
  constructor
  · rintro ⟨s, first, model, second⟩
    exact (next first model).mp second
  · intro terminal
    have root : Meets policy [] v (nested w).1 (nested w).2 := by
      rw [infer_nested (policy := policy) v wild]
      rcases wild with rfl | rfl
      · exact .inl rfl
      · exact .inr (by simpa [Atom.atomType, Atom.undefinedType] using terminal)
    obtain ⟨s, step, model⟩ := (candidate_iff (policy := policy) (a := (nested w).1) (e := (nested w).2)
      TypeSubst.normal_empty).mpr ⟨by simp [TypeSubstSatisfied], root⟩
    exact ⟨s, step, model, (next step model).mpr terminal⟩

theorem directional_flat_first (wild : Wild w) :
    Accepts (Candidate policy) [] [flat, nested w] v ↔
      w = Atom.undefinedType ∧ v "x" = .symbol "N" := by
  rw [candidate_two_iff (policy := policy)]
  have next {s : TypeSubst} (first : Candidate policy [] flat.1 flat.2 s) :
      Meets policy s v (nested w).1 (nested w).2 ↔ w = Atom.undefinedType := by
    have eq : s.apply (.var "x") = .symbol "N" := (infer_leaf (policy := policy) _).mp (canonical first)
    rcases wild with rfl | rfl <;>
      simp only [nested, box, Meets, Skip, TypeSubst.apply, List.map_cons, List.map_nil] <;>
      simp [TypeSubst.apply] at eq <;>
      simp [eq, TypeSubst.apply, ReducedTypeConsistent, ReducedTypeListConsistent, Atom.undefinedType, Atom.atomType]
  constructor
  · rintro ⟨_, first, model, second⟩
    exact ⟨(next first).mp second,
      (infer_leaf (policy := policy) v).mp (((first.solutions TypeSubst.normal_empty _).mp model).2)⟩
  · rintro ⟨unknown, bind⟩
    obtain ⟨_, step, model⟩ := (candidate_iff (policy := policy) (a := flat.1) (e := flat.2)
      TypeSubst.normal_empty).mpr ⟨by simp [TypeSubstSatisfied], (infer_leaf (policy := policy) v).mpr bind⟩
    exact ⟨_, step, model, (next step).mpr unknown⟩

/-- A fixed formal accepts an actual top in just one policy. -/
theorem atom_at_fixed_goal :
    (∃ t, Candidate policy [] Atom.atomType (.symbol "N") t ∧ TypeSubstSatisfied v t) ↔
      policy = .fixedExpected := by
  rw [candidate_iff TypeSubst.normal_empty]
  simp [TypeSubstSatisfied, Meets, Skip, Wild, Atom.atomType, Atom.undefinedType, ReducedTypeConsistent]

def anyValue : Atom × Atom := (Atom.atomType, .var "x")

private theorem learns_top (v : String → Atom) :
    Meets policy [] v anyValue.1 anyValue.2 ↔ v "x" = Atom.atomType := by
  simp [anyValue, Meets, Skip, Atom.atomType, ReducedTypeConsistent, applyTypeValuation, eq_comm]

/-- At the shared signature (x, x), an actual top in the first position
binds x and the next comparison skips in both policies. -/
theorem top_before_rigid :
    Accepts (Candidate policy) [] [anyValue, flat] v ↔ v "x" = Atom.atomType := by
  rw [candidate_two_iff]
  constructor
  · rintro ⟨_, first, model, _⟩
    exact (learns_top (policy := policy) _).mp
      (((first.solutions TypeSubst.normal_empty v).mp model).2)
  · intro bound
    obtain ⟨s, step, model⟩ :=
      (candidate_iff (policy := policy) (a := anyValue.1) (e := anyValue.2)
        TypeSubst.normal_empty).mpr ⟨by simp [TypeSubstSatisfied], (learns_top v).mpr bound⟩
    have eq : s.apply (.var "x") = Atom.atomType := (learns_top (policy := policy) _).mp (canonical step)
    exact ⟨s, step, model, .inl (.inl (.inr eq))⟩

/-- In the opposite order, x is already rigid when the actual top is read.
Only the policy permitting a top at a fixed formal admits the pair. -/
theorem rigid_before_top :
    Accepts (Candidate policy) [] [flat, anyValue] v ↔
      policy = .fixedExpected ∧ v "x" = .symbol "N" := by
  rw [candidate_two_iff]
  have next {s : TypeSubst} (first : Candidate policy [] flat.1 flat.2 s) :
      Meets policy s v anyValue.1 anyValue.2 ↔ policy = .fixedExpected := by
    have eq : s.apply (.var "x") = .symbol "N" := (infer_leaf (policy := policy) _).mp (canonical first)
    have atom : s.apply Atom.atomType = Atom.atomType := by simp [Atom.atomType, TypeSubst.apply]
    simp only [Meets, anyValue, eq, atom]
    simp [Skip, Wild, Atom.undefinedType, Atom.atomType, ReducedTypeConsistent]
  constructor
  · rintro ⟨_, first, model, second⟩
    exact ⟨(next first).mp second,
      (infer_leaf (policy := policy) v).mp (((first.solutions TypeSubst.normal_empty _).mp model).2)⟩
  · rintro ⟨permitted, bind⟩
    obtain ⟨_, step, model⟩ := (candidate_iff (policy := policy) (a := flat.1) (e := flat.2)
      TypeSubst.normal_empty).mpr ⟨by simp [TypeSubstSatisfied], (infer_leaf v).mpr bind⟩
    exact ⟨_, step, model, (next step).mpr permitted⟩

/-- A written expression can be supplied at Symbol demand by a declared
Symbol type. An unrelated value top alone cannot witness that kind. -/
theorem declared_kind_required (d : Atom) :
    Argument policy .exact (fun _ ty => ty = d) [] (.expression []) Atom.symbolType [] ↔
      d = Atom.symbolType := by
  have kind : Kind (TypeSubst.apply [] Atom.symbolType) :=
    (kind_iff _).mpr (.inl (by simp))
  rw [argument_kind_exact_iff kind]
  simp [getMetaType, Atom.symbolType, Atom.expressionType]

theorem unknown_without_lookup (arg : Atom) :
    Argument policy how (fun _ _ => False) [] arg Atom.undefinedType [] :=
  .kind (.inl (by simp))

/-- A symbol with no known type, supplied at a different argument kind,
separates the two readings of unknown evidence. -/
theorem unknown_at_different_kind :
    Argument policy how (fun _ ty => ty = Atom.undefinedType) []
      (.symbol "value") Atom.groundedType [] ↔ how = .allowUnknown := by
  have kind : Kind (TypeSubst.apply [] Atom.groundedType) :=
    (kind_iff _).mpr (.inr (.inr (.inl (by simp))))
  rw [argument_kind_iff kind]
  simp [getMetaType, Atom.symbolType, Atom.groundedType, Atom.undefinedType, KindPolicy.accepts]

/-- Combining the two permissive choices admits the unknown but still
excludes an actual top when the metatype differs. -/
theorem permissive_kind_separation :
    Argument .fixedExpected .allowUnknown (fun _ x => x = Atom.undefinedType) []
      (.symbol "value") Atom.groundedType [] ∧
    ¬Argument .fixedExpected .allowUnknown (fun _ x => x = Atom.atomType) []
      (.symbol "value") Atom.groundedType [] := by
  refine ⟨unknown_at_different_kind.mpr rfl, argument_top_not_kind ?_ ?_⟩
  · exact (kind_iff _).mpr (.inr (.inr (.inl (by simp))))
  · simp [getMetaType, Atom.groundedType, Atom.symbolType]

end Mettapedia.Languages.MeTTa.HE.BasisFit.Controls
