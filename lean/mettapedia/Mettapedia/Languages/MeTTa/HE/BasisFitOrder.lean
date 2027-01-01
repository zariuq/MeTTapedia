module

public import Mettapedia.Languages.MeTTa.HE.BasisFit

/-!
# Comparing a list of HE type constraints

A type variable solved while matching an argument is visible to the next
argument. For root wildcard tests this can introduce additional solutions.
The final substitution itself supplies a necessary and sufficient test for
exactness. A separate static criterion excludes wildcard literals in strict
positions and permits arbitrary variable sharing, open types, and root skips.

Recursive reduced-type comparison keeps literal wildcard provenance even
in a compound. Its finite solutions are permutation invariant without the
static restriction. All order results compare type models, with candidate
selection and evaluation of the operands held fixed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.BasisFit

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type.MatchModels Spec.Type.RuntimeRefinement
open Spec.Type.Presentation Spec.Type.Presentation.Theory
open Spec.Type.Presentation.MatchSolutionTheory Spec.Type.Presentation.Completeness

/-- Left-to-right comparison within a fixed signature. -/
inductive Batch (cmp : TypeSubst → Atom → Atom → TypeSubst → Prop) :
    TypeSubst → List (Atom × Atom) → TypeSubst → Prop where
  | nil (s) : Batch cmp s [] s
  | cons {s t u a e rest} (head : cmp s a e t) (tail : Batch cmp t rest u) :
      Batch cmp s ((a, e) :: rest) u

/-- A model of the final presentation, existentially hiding its particular
orientation of variable aliases. -/
def Accepts (cmp : TypeSubst → Atom → Atom → TypeSubst → Prop)
    (s : TypeSubst) (pairs : List (Atom × Atom)) (v : String → Atom) : Prop :=
  ∃ t, Batch cmp s pairs t ∧ TypeSubstSatisfied v t

variable {s t u : TypeSubst} {pairs : List (Atom × Atom)} {v : String → Atom}

theorem Batch.normal (run : Batch Check s pairs t) (hs : s.Normal) : t.Normal := by
  induction run with
  | nil => exact hs
  | cons head _ ih => exact ih (head.normal hs)

theorem Batch.unique (one : Batch Check s pairs t) (other : Batch Check s pairs u)
    (hs : s.Normal) : t = u := by
  induction one generalizing u with
  | nil => cases other; rfl
  | cons head _ ih =>
    cases other with
    | cons h steps =>
      cases head.unique h hs
      exact ih steps (head.normal hs)

theorem Batch.prior (run : Batch Check s pairs t) (hs : s.Normal)
    (out : TypeSubstSatisfied v t) : TypeSubstSatisfied v s := by
  induction run with
  | nil => exact out
  | cons head _ ih =>
    exact ((head.solutions hs v).mp (ih (head.normal hs) out)).1

/-- Every solution of the original comparisons survives every order.
A premature wildcard skip can only add models. -/
theorem accepts_of_fits (hs : s.Normal) (prior : TypeSubstSatisfied v s)
    (fits : ∀ p ∈ pairs, Fits v p.1 p.2) : Accepts Check s pairs v := by
  induction pairs generalizing s with
  | nil => exact ⟨s, .nil _, prior⟩
  | cons p rest ih =>
    obtain ⟨a, e⟩ := p
    obtain ⟨mid, step, model⟩ := (check_model_iff (a := a) (e := e) hs).mpr
      ⟨prior, fits_apply prior (fits _ List.mem_cons_self)⟩
    obtain ⟨last, tail, out⟩ :=
      ih (step.normal hs) model (fun p hp => fits p (List.mem_cons_of_mem _ hp))
    exact ⟨last, .cons step tail, out⟩

/-- The canonical valuation of the output detects every possible spurious
solution. It suffices to check this one valuation against the raw pairs. -/
theorem Batch.exact_iff (run : Batch Check s pairs t) (hs : s.Normal) :
    (∀ v, TypeSubstSatisfied v t ↔ TypeSubstSatisfied v s ∧ ∀ p ∈ pairs, Fits v p.1 p.2) ↔
      ∀ p ∈ pairs, Fits (presentedValuation t) p.1 p.2 := by
  constructor
  · intro models
    exact ((models _).mp (normal_presentedValuation_satisfied (run.normal hs))).2
  · intro test v
    constructor
    · intro out
      refine ⟨run.prior hs out, fun p hp => ?_⟩
      rcases test p hp with wide | eq
      · exact .inl wide
      · simp only [applyTypeValuation_presented_eq_apply] at eq
        exact .inr (by rw [← out.absorbs p.1, ← out.absorbs p.2, eq])
    · rintro ⟨prior, fits⟩
      obtain ⟨_, other, model⟩ := accepts_of_fits hs prior fits
      rwa [run.unique other hs]

/-! ## A static fragment with unrestricted variable sharing -/

/-- Uniform renaming of wildcard symbols to a rigid type, for constructing
an auxiliary model. This operation never enters a comparison. -/
def rigidify : Atom → Atom
  | .symbol x =>
      if x = "%Undefined%" ∨ x = "Atom" then .expression [] else .symbol x
  | .expression xs => .expression (xs.map rigidify)
  | .var x => .var x
  | .grounded x => .grounded x

theorem rigidify_not_wild (a : Atom) : ¬Wild (rigidify a) := by
  cases a with
  | symbol x =>
    simp only [rigidify]
    split
    · exact expression_not_wild _
    · rename_i h
      simpa only [Wild, Atom.undefinedType, Atom.atomType, Atom.symbol.injEq] using h
  | var | expression | grounded => simp [rigidify, Wild, Atom.undefinedType, Atom.atomType]

theorem rigidify_apply (v : String → Atom) (a : Atom) :
    rigidify (applyTypeValuation v a) = applyTypeValuation (rigidify ∘ v) (rigidify a) := by
  cases a with
  | symbol x =>
    simp only [applyTypeValuation, rigidify]
    split <;> simp [applyTypeValuation]
  | var | grounded => simp [applyTypeValuation, rigidify]
  | expression xs =>
    simp only [applyTypeValuation, rigidify, List.map_map, Atom.expression.injEq]
    apply List.map_congr_left
    intro x hx
    exact rigidify_apply v x
termination_by sizeOf a
decreasing_by
  have lt := List.sizeOf_lt_of_mem hx
  simp
  omega

/-- Every model stays a model after rigidifying its variable values. -/
def Closed (s : TypeSubst) : Prop :=
  ∀ v, TypeSubstSatisfied v s → TypeSubstSatisfied (rigidify ∘ v) s

theorem closed_empty : Closed [] := by simp [Closed, TypeSubstSatisfied]

theorem Closed.safe (hc : Closed s) (hs : s.Normal) : Safe s := by
  have model := hc _ (normal_presentedValuation_satisfied hs)
  intro x wild
  have eq := model.absorbs (.var x)
  rcases wild with h | h <;> rw [h] at eq
  · exact rigidify_not_wild _ (.inl (by simpa only [Atom.undefinedType,
      applyTypeValuation, Function.comp_apply] using eq.symm))
  · exact rigidify_not_wild _ (.inr (by simpa only [Atom.atomType,
      applyTypeValuation, Function.comp_apply] using eq.symm))

/-- The root-only test imposes no restrictions on a skipped pair. In
strict pairs, require that both types contain no wildcard symbol. -/
def Admissible (p : Atom × Atom) : Prop :=
  Widens p.1 p.2 ∨ (rigidify p.1 = p.1 ∧ rigidify p.2 = p.2)

theorem Admissible.preserve {p : Atom × Atom} (ok : Admissible p) (h : Fits v p.1 p.2) :
    Fits (rigidify ∘ v) p.1 p.2 := by
  rcases ok with wide | ⟨left, right⟩
  · exact .inl wide
  rcases h with wide | eq
  · exact .inl wide
  have rigid := congrArg rigidify eq
  rw [rigidify_apply, rigidify_apply, left, right] at rigid
  exact .inr rigid

theorem Check.closed {a e : Atom} (step : Check s a e t)
    (hs : s.Normal) (hc : Closed s) (ok : Admissible (a, e)) : Closed t := by
  have models := (check_source_solutions_iff hs step).mpr ((hc.safe hs).stable a e)
  intro v out
  obtain ⟨prior, fits⟩ := (models v).mp out
  exact (models _).mpr ⟨hc v prior, ok.preserve fits⟩

theorem accepts_iff (hs : s.Normal) (hc : Closed s) (ok : ∀ p ∈ pairs, Admissible p) :
    Accepts Check s pairs v ↔ TypeSubstSatisfied v s ∧ ∀ p ∈ pairs, Fits v p.1 p.2 := by
  refine ⟨?_, fun h => accepts_of_fits hs h.1 h.2⟩
  rintro ⟨t, run, out⟩
  induction run with
  | nil => exact ⟨out, by simp⟩
  | @cons s mid last a e rest head _ ih =>
    obtain ⟨model, all⟩ := ih (head.normal hs) (head.closed hs hc (ok _ List.mem_cons_self))
      (fun p hp => ok p (List.mem_cons_of_mem _ hp)) out
    obtain ⟨prior, fits⟩ :=
      ((check_source_solutions_iff hs head).mpr ((hc.safe hs).stable a e) v).mp model
    exact ⟨prior, by simpa only [List.forall_mem_cons] using And.intro fits all⟩

theorem accepts_perm {other : List (Atom × Atom)}
    (hs : s.Normal) (hc : Closed s) (ok : ∀ p ∈ pairs, Admissible p)
    (perm : pairs.Perm other) : Accepts Check s pairs v ↔ Accepts Check s other v := by
  rw [accepts_iff hs hc ok,
    accepts_iff hs hc (fun p hp => ok p (perm.mem_iff.mpr hp))]
  simp only [perm.mem_iff]

/-! ## Recursive inference with literal wildcard provenance -/

/-- The HE presentation for top-level `Atom` and recursive literal
`%Undefined%` has exactly the models of the original pairs, for any order.
In particular, each operation inspects the *raw* pair and uses the
substitution only on the ordinary unification path. -/
theorem inference_iff (hs : s.Normal) :
    Accepts CorePlusR2TypePresentationMatchRel s pairs v ↔
      TypeSubstSatisfied v s ∧ ∀ p ∈ pairs, CorePlusR2TypeConsistent v p.1 p.2 := by
  induction pairs generalizing s with
  | nil =>
    constructor
    · rintro ⟨_, run, out⟩
      cases run
      exact ⟨out, by simp⟩
    · exact fun h => ⟨s, .nil _, h.1⟩
  | cons p rest ih =>
    obtain ⟨a, e⟩ := p
    rw [List.forall_mem_cons]
    constructor
    · rintro ⟨t, run, out⟩
      cases run with
      | cons head tail =>
        obtain ⟨model, all⟩ := (ih (head.output_normal hs)).mp ⟨t, tail, out⟩
        obtain ⟨prior, fit⟩ :=
          (CorePlusR2TypePresentationMatchRel.solutions head hs v).mp model
        exact ⟨prior, fit, all⟩
    · rintro ⟨prior, fit, all⟩
      obtain ⟨mid, step, hm, model⟩ :=
        CorePlusR2TypePresentationMatchRel.exists_of_satisfied hs prior a e fit
      obtain ⟨last, tail, out⟩ := (ih hm).mpr ⟨model, all⟩
      exact ⟨last, .cons step tail, out⟩

theorem inference_perm {other : List (Atom × Atom)} (hs : s.Normal) (perm : pairs.Perm other) :
    Accepts CorePlusR2TypePresentationMatchRel s pairs v ↔
      Accepts CorePlusR2TypePresentationMatchRel s other v := by
  simp only [inference_iff hs, perm.mem_iff]

mutual

/-- On strict subterms containing no wildcard literals, the recursive
consistency test imposes exactly one ordinary equation. -/
theorem strict_iff {a e : Atom} (ha : rigidify a = a) (he : rigidify e = e) :
    ReducedTypeConsistent v a e ↔ applyTypeValuation v a = applyTypeValuation v e := by
  by_cases leaf : ReducedTypeLeafShape a e
  · exact reducedTypeConsistent_iff_applied_eq_of_leaf v a e leaf
      (fun h => rigidify_not_wild a (.inl (ha.trans h)))
      (fun h => rigidify_not_wild e (.inl (he.trans h)))
  · cases a <;> cases e <;> try exact (leaf trivial).elim
    simp only [rigidify, Atom.expression.injEq] at ha he
    simp only [ReducedTypeConsistent, applyTypeValuation, Atom.expression.injEq]
    exact strict_list_iff ha he
termination_by 2 * sizeOf a

theorem strict_list_iff {as es : List Atom}
    (ha : as.map rigidify = as) (he : es.map rigidify = es) :
    ReducedTypeListConsistent v as es ↔
      as.map (applyTypeValuation v) = es.map (applyTypeValuation v) := by
  cases as <;> cases es <;> simp only [ReducedTypeListConsistent, List.map_nil,
    List.map_cons, List.cons.injEq, reduceCtorEq, iff_self, eq_self] at *
  rw [strict_iff ha.1 he.1, strict_list_iff ha.2 he.2]
termination_by 2 * sizeOf as + 1
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  omega

end

theorem Admissible.fits_iff {p : Atom × Atom} (ok : Admissible p) :
    Fits v p.1 p.2 ↔ CorePlusR2TypeConsistent v p.1 p.2 := by
  unfold Fits Widens CorePlusR2TypeConsistent
  rcases ok with wide | ⟨a, e⟩
  · unfold Widens at wide
    tauto
  · rw [strict_iff a e]
    tauto

/-- The guarded check and recursive inference agree, even on open or
nonlinear types, throughout the stated static fragment. -/
theorem check_iff_inference (hs : s.Normal) (hc : Closed s)
    (ok : ∀ p ∈ pairs, Admissible p) :
    Accepts Check s pairs v ↔ Accepts CorePlusR2TypePresentationMatchRel s pairs v := by
  rw [accepts_iff hs hc ok, inference_iff hs]
  exact and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp => (ok p hp).fits_iff

end Mettapedia.Languages.MeTTa.HE.BasisFit
