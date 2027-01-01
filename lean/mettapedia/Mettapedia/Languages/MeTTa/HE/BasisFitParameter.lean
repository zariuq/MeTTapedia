module

public import Mettapedia.Languages.MeTTa.HE.BasisFitOrder

/-!
# Directional parameter inference and argument kinds

A directional policy can hold an argument at an expected `Atom`, yet
learn `Atom` as a value of an open parameter. Its ordinary comparison
uses recursive literal `%Undefined%` on the two currently presented types.
This differs both from a symmetric root check and from recursive matching
on the original raw pairs.

We compare one supplied candidate per argument. There is no assumption on
which declarations supply candidates, or on evaluation order between calls.
For the kind shortcut, the argument is supplied separately from its types.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.BasisFit

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type Spec.Type.MatchModels Spec.Type.RuntimeRefinement
open Spec.Type.Presentation Spec.Type.Presentation.Theory
open Spec.Type.Presentation.MatchSolutionTheory Spec.Type.Presentation.Completeness

variable {s t : TypeSubst} {a e : Atom} {v : String → Atom}

/-- Policies for an actual `Atom`. The latter permits it at a resolved
parameter with a nonvariable root, while both policies let an open
parameter learn the type `Atom`. -/
inductive TopPolicy where
  | expectedOnly
  | fixedExpected
  deriving DecidableEq

def Skip (policy : TopPolicy) (a e : Atom) : Prop :=
  Wild e ∨ (policy = .fixedExpected ∧ a = Atom.atomType ∧ ∀ x, e ≠ .var x)

variable {policy : TopPolicy}

/-- The expected top always permits skipping the comparison. -/
inductive Candidate (policy : TopPolicy) (s : TypeSubst) (a e : Atom) : TypeSubst → Prop where
  | skip (top : Skip policy (s.apply a) (s.apply e)) : Candidate policy s a e s
  | compare {t : TypeSubst} (ordinary : ¬Skip policy (s.apply a) (s.apply e))
      (matchTypes : ReducedTypePresentationMatchRel s (s.apply a) (s.apply e) t) :
      Candidate policy s a e t

/-- Solutions for directional inference at a single position. -/
def Meets (policy : TopPolicy) (s : TypeSubst) (v : String → Atom) (a e : Atom) : Prop :=
  Skip policy (s.apply a) (s.apply e) ∨ ReducedTypeConsistent v (s.apply a) (s.apply e)

theorem Candidate.normal (step : Candidate policy s a e t) (hs : s.Normal) : t.Normal := by
  cases step with
  | skip => exact hs
  | compare _ run => exact run.output_normal hs

theorem Candidate.solutions (step : Candidate policy s a e t) (hs : s.Normal) (v : String → Atom) :
    TypeSubstSatisfied v t ↔ TypeSubstSatisfied v s ∧ Meets policy s v a e := by
  cases step with
  | skip top => simp [Meets, top]
  | compare ordinary run =>
    simpa only [Meets, ordinary, false_or] using
      ReducedTypePresentationMatchRel.solutions run hs v

theorem candidate_iff (hs : s.Normal) :
    (∃ t, Candidate policy s a e t ∧ TypeSubstSatisfied v t) ↔
      TypeSubstSatisfied v s ∧ Meets policy s v a e := by
  constructor
  · rintro ⟨_, step, out⟩
    exact (step.solutions hs v).mp out
  · rintro ⟨prior, fit⟩
    by_cases h : Skip policy (s.apply a) (s.apply e)
    · exact ⟨s, .skip h, prior⟩
    · obtain ⟨out, step, _, model⟩ := ReducedTypePresentationMatchRel.exists_of_satisfied
        hs prior _ _ (fit.resolve_left h)
      exact ⟨out, .compare h step, model⟩

/-- Exactly where the more permissive top rule adds a solution. In
particular, changing policies has no effect on a variable-variable pair
and never converts an unassigned parameter into a skip. -/
theorem candidate_gap_iff (hs : s.Normal) :
    ((∃ t, Candidate .fixedExpected s a e t ∧ TypeSubstSatisfied v t) ∧
      ¬∃ t, Candidate .expectedOnly s a e t ∧ TypeSubstSatisfied v t) ↔
      TypeSubstSatisfied v s ∧ s.apply a = Atom.atomType ∧
        (∀ x, s.apply e ≠ .var x) ∧ ¬Wild (s.apply e) := by
  rw [candidate_iff hs, candidate_iff hs]
  simp only [Meets, Skip, true_and, false_and, reduceCtorEq, or_false]
  constructor
  · rintro ⟨⟨prior, fit⟩, no⟩
    rcases fit with (root | rigid) | eq
    · exact (no ⟨prior, .inl root⟩).elim
    · exact ⟨prior, rigid.1, rigid.2, fun wild => no ⟨prior, .inl wild⟩⟩
    · exact (no ⟨prior, .inr eq⟩).elim
  · rintro ⟨prior, atom, fixed, ordinary⟩
    refine ⟨⟨prior, .inl (.inr ⟨atom, fixed⟩)⟩, ?_⟩
    rintro ⟨_, wild | consistent⟩
    · exact ordinary wild
    · rw [atom] at consistent
      have eq := (reducedTypeConsistent_iff_applied_eq_of_leaf v Atom.atomType (s.apply e)
        (by simp [Atom.atomType, ReducedTypeLeafShape])
        (by simp [Atom.atomType, Atom.undefinedType]) (fun h => ordinary (.inl h))).mp consistent
      apply ordinary
      right
      generalize s.apply e = x at *
      cases x with
      | var n => exact (fixed n rfl).elim
      | symbol | expression | grounded =>
        simp only [Atom.atomType, applyTypeValuation] at eq ⊢
        first | exact eq.symm | contradiction

/-- The four proper argument kinds, excluding the unconstrained top. -/
def Kind (e : Atom) : Prop :=
  e ≠ Atom.atomType ∧ ArgumentKindCut e e

theorem kind_iff (e : Atom) :
    Kind e ↔ e = Atom.symbolType ∨ e = Atom.variableType ∨
      e = Atom.groundedType ∨ e = Atom.expressionType := by
  constructor
  · rintro ⟨hne, kind⟩
    cases kind <;> simp_all
  · rintro (rfl | rfl | rfl | rfl) <;> constructor
    all_goals first | constructor | simp [Atom.atomType, Atom.symbolType, Atom.variableType,
      Atom.groundedType, Atom.expressionType]

theorem Kind.not_wild (kind : Kind e) : ¬Wild e := by
  intro wild
  rcases wild with rfl | eq
  · simp [kind_iff, Atom.undefinedType, Atom.symbolType, Atom.variableType,
      Atom.groundedType, Atom.expressionType] at kind
  · exact kind.1 eq

/-- A wildcard formal or a written argument of the requested kind
needs no lookup, even when that lookup would produce no candidates. -/
def Hold (e arg : Atom) : Prop :=
  e = Atom.undefinedType ∨ ArgumentKindCut e (getMetaType arg)

theorem hold_iff (e arg : Atom) : Hold e arg ↔ Wild e ∨ e = getMetaType arg := by
  simp only [Hold, argumentKindCut_metaType_iff, Wild, or_assoc]

/-- Requiring positive kind evidence and allowing lack of type
information are independent of the policy for an actual `Atom`. -/
inductive KindPolicy where
  | exact
  | allowUnknown
  deriving DecidableEq

def KindPolicy.accepts (how : KindPolicy) (a e : Atom) : Prop :=
  a = e ∨ (how = .allowUnknown ∧ a = Atom.undefinedType)

variable {how : KindPolicy}

/-- Keep syntax and inferred type separate. A proper kind can also be
supplied by an exact type declaration. An unrelated value top does not
act as evidence of that kind. -/
inductive Argument (policy : TopPolicy) (how : KindPolicy) (lookup : Atom → Atom → Prop)
    (s : TypeSubst) (arg e : Atom) : TypeSubst → Prop where
  | kind (h : Hold (s.apply e) arg) : Argument policy how lookup s arg e s
  | declared {a : Atom} (ordinary : ¬Hold (s.apply e) arg)
      (kind : Kind (s.apply e)) (found : lookup arg a) (same : how.accepts (s.apply a) (s.apply e)) :
      Argument policy how lookup s arg e s
  | typed {t : TypeSubst} {a : Atom} (ordinary : ¬Hold (s.apply e) arg)
      (other : ¬Kind (s.apply e)) (found : lookup arg a) (step : Candidate policy s a e t) :
      Argument policy how lookup s arg e t

theorem argument_iff (hs : s.Normal) (lookup : Atom → Atom → Prop) (arg : Atom) :
    (∃ t, Argument policy how lookup s arg e t ∧ TypeSubstSatisfied v t) ↔
      TypeSubstSatisfied v s ∧ (Wild (s.apply e) ∨ s.apply e = getMetaType arg ∨
        ∃ a, lookup arg a ∧ ((Kind (s.apply e) ∧ how.accepts (s.apply a) (s.apply e)) ∨
          (¬Kind (s.apply e) ∧ Meets policy s v a e))) := by
  constructor
  · rintro ⟨_, step, out⟩
    cases step with
    | kind cut => exact ⟨out, ((hold_iff _ _).mp cut).imp_right Or.inl⟩
    | declared _ kind found same =>
      exact ⟨out, .inr (.inr ⟨_, found, .inl ⟨kind, same⟩⟩)⟩
    | typed _ other found candidate =>
      obtain ⟨prior, fit⟩ := (candidate.solutions hs v).mp out
      exact ⟨prior, .inr (.inr ⟨_, found, .inr ⟨other, fit⟩⟩)⟩
  · rintro ⟨prior, ok⟩
    by_cases cut : Hold (s.apply e) arg
    · exact ⟨s, .kind cut, prior⟩
    · have h := mt (hold_iff _ _).mpr cut
      obtain ⟨a, found, ⟨kind, same⟩ | ⟨other, fits⟩⟩ := (or_assoc.mpr ok).resolve_left h
      · exact ⟨s, .declared cut kind found same, prior⟩
      · obtain ⟨t, check, out⟩ :=
          (candidate_iff (policy := policy) (a := a) (e := e) hs).mpr ⟨prior, fits⟩
        exact ⟨t, .typed cut other found check, out⟩

/-- A metatype demand has exactly the written-kind and declared-kind
paths. Neither alters the presentation. -/
theorem argument_kind_iff {lookup : Atom → Atom → Prop} {arg : Atom}
    (kind : Kind (s.apply e)) :
    Argument policy how lookup s arg e t ↔ t = s ∧ (s.apply e = getMetaType arg ∨
      ∃ a, lookup arg a ∧ how.accepts (s.apply a) (s.apply e)) := by
  constructor
  · intro step
    cases step with
    | kind cut => exact ⟨rfl, .inl (((hold_iff _ _).mp cut).resolve_left kind.not_wild)⟩
    | declared _ _ found same => exact ⟨rfl, .inr ⟨_, found, same⟩⟩
    | typed _ other _ _ => exact (other kind).elim
  · rintro ⟨rfl, found⟩
    by_cases cut : Hold (t.apply e) arg
    · exact .kind cut
    obtain ⟨_, givenType, same⟩ :=
      found.resolve_left (fun eq => cut ((hold_iff _ _).mpr (.inr eq)))
    exact .declared cut kind givenType same

theorem argument_kind_exact_iff {lookup : Atom → Atom → Prop} {arg : Atom}
    (kind : Kind (s.apply e)) :
    Argument policy .exact lookup s arg e t ↔ t = s ∧ (s.apply e = getMetaType arg ∨
      ∃ a, lookup arg a ∧ s.apply a = s.apply e) := by
  simp [argument_kind_iff kind, KindPolicy.accepts]

/-- Rigidity of every stored value follows semantically: in the canonical
model, rigidifying values changes no free variable left in a resolved term. -/
theorem Closed.rigid {s : TypeSubst} (hc : Closed s) (hs : s.Normal)
    (x : Atom) (hx : rigidify x = x) : rigidify (s.apply x) = s.apply x := by
  let r := rigidify ∘ presentedValuation s
  have model : TypeSubstSatisfied r s := hc _ (normal_presentedValuation_satisfied hs)
  calc
    rigidify (s.apply x) = applyTypeValuation r x := by
      simpa only [hx, applyTypeValuation_presented_eq_apply] using
        rigidify_apply (presentedValuation s) x
    _ = applyTypeValuation r (s.apply x) := (model.absorbs x).symm
    _ = applyTypeValuation (fun n => .var n) (s.apply x) := by
      apply Spec.Bindings.ScopeObservation.applyTypeValuation_congr_of_typeVars
      intro n hn
      have free := TypeSubst.lookup_eq_none_of_not_mem_keys (hs.apply_variable_not_key x n hn)
      simp [r, presentedValuation, TypeSubst.apply, free, rigidify]
    _ = s.apply x := applyTypeValuation_var_identity _

/-- Shared fragment for the directional and symmetric policies. It
permits an expected wildcard, an actual unknown, or two strict operands. -/
def Common (p : Atom × Atom) : Prop :=
  Wild p.2 ∨ p.1 = Atom.undefinedType ∨ (rigidify p.1 = p.1 ∧ rigidify p.2 = p.2)

theorem Common.admissible {p : Atom × Atom} (ok : Common p) : Admissible p := by
  rcases ok with top | unknown | clean
  · exact .inl ((widens_iff _ _).mpr (.inr top))
  · exact .inl (.inl unknown)
  · exact .inr clean

theorem meets_iff_fits (hs : s.Normal) (hc : Closed s) (prior : TypeSubstSatisfied v s)
    (ok : Common (a, e)) : Meets policy s v a e ↔ Fits v a e := by
  rcases ok with top | unknown | ⟨ha, he⟩
  · change Wild e at top
    have skip : Wild (s.apply e) := by
      rcases top with rfl | rfl <;> simp [Wild, TypeSubst.apply, Atom.undefinedType, Atom.atomType]
    exact iff_of_true (.inl (.inl skip)) (.inl ((widens_iff _ _).mpr (.inr top)))
  · change a = Atom.undefinedType at unknown
    subst a
    exact iff_of_true (.inr (by simp [TypeSubst.apply, Atom.undefinedType, ReducedTypeConsistent]))
      (.inl (.inl rfl))
  · change rigidify a = a at ha
    change rigidify e = e at he
    have clear {x : Atom} (h : rigidify x = x) : ¬Wild x :=
      h ▸ rigidify_not_wild x
    have actualRigid : s.apply a ≠ Atom.atomType :=
      fun h => clear (hc.rigid hs a ha) (.inr h)
    simp only [Meets, Skip, actualRigid, and_false, false_and, clear (hc.rigid hs e he), false_or, Fits, widens_iff, clear ha, clear he,
      strict_iff (hc.rigid hs a ha) (hc.rigid hs e he), prior.absorbs]

/-- With common strict inputs a candidate update keeps the same model
invariant as a symmetric check. -/
theorem Candidate.common (step : Candidate policy s a e t) (hs : s.Normal) (hc : Closed s)
    (ok : Common (a, e)) :
    Closed t ∧ (∀ v, TypeSubstSatisfied v t ↔ TypeSubstSatisfied v s ∧ Fits v a e) := by
  have models : ∀ v, TypeSubstSatisfied v t ↔ TypeSubstSatisfied v s ∧ Fits v a e := by
    intro v
    exact (step.solutions hs v).trans
      (and_congr_right (fun prior => meets_iff_fits hs hc prior ok))
  refine ⟨?_, models⟩
  intro v out
  obtain ⟨prior, fits⟩ := (models v).mp out
  exact (models _).mpr ⟨hc v prior, ok.admissible.preserve fits⟩

/-- A sufficient criterion for sharing one comparison implementation
across a whole signature, independent of variable sharing and arity. -/
theorem candidate_iff_check {pairs : List (Atom × Atom)}
    (hs : s.Normal) (hc : Closed s) (ok : ∀ p ∈ pairs, Common p) :
    Accepts (Candidate policy) s pairs v ↔ Accepts Check s pairs v := by
  rw [accepts_iff hs hc (fun p h => (ok p h).admissible)]
  induction pairs generalizing s with
  | nil =>
    constructor
    · rintro ⟨_, run, model⟩
      cases run
      exact ⟨model, by simp⟩
    · exact fun h => ⟨s, .nil _, h.1⟩
  | cons p rest ih =>
    obtain ⟨a, e⟩ := p
    have head := ok _ List.mem_cons_self
    have tail : ∀ p ∈ rest, Common p := fun p hp => ok p (List.mem_cons_of_mem _ hp)
    rw [List.forall_mem_cons]
    constructor
    · rintro ⟨_, run, model⟩
      cases run with
      | cons step more =>
        obtain ⟨closed, sol⟩ := step.common hs hc head
        obtain ⟨mid, others⟩ := (ih (step.normal hs) closed tail).mp ⟨_, more, model⟩
        obtain ⟨prior, fits⟩ := (sol _).mp mid
        exact ⟨prior, fits, others⟩
    · rintro ⟨prior, fits, others⟩
      obtain ⟨_, step, mid⟩ := (candidate_iff (policy := policy) (a := a) (e := e) hs).mpr
        ⟨prior, (meets_iff_fits hs hc prior head).mpr fits⟩
      obtain ⟨_, more, model⟩ :=
        (ih (step.normal hs) (step.common hs hc head).1 tail).mpr ⟨mid, others⟩
      exact ⟨_, .cons step more, model⟩

/-- A proper kind never consults the ordinary top policy. The written
kind branch has priority, and the declared kind branch requires its
failure. The ordinary branch would require that this is not a kind. -/
theorem argument_kind_independent {lookup : Atom → Atom → Prop} {arg : Atom}
    (kind : Kind (s.apply e)) (left right : TopPolicy) :
    Argument left how lookup s arg e t ↔ Argument right how lookup s arg e t := by
  rw [argument_kind_iff kind, argument_kind_iff kind]

/-- At the wrong written kind, a declaration of `Atom` alone never
supplies a proper kind, even with both permissive options enabled. -/
theorem argument_top_not_kind {arg : Atom} (kind : Kind (s.apply e))
    (different : s.apply e ≠ getMetaType arg) :
    ¬Argument policy how (fun _ x => x = Atom.atomType) s arg e t := by
  rw [argument_kind_iff kind]
  rintro ⟨_, same | ⟨_, rfl, found⟩⟩
  · exact different same
  have fixed : s.apply Atom.atomType = Atom.atomType := by
    simp [TypeSubst.apply, Atom.atomType]
  rw [fixed] at found
  rcases found with eq | ⟨_, eq⟩
  · exact kind.1 eq.symm
  · simp [Atom.atomType, Atom.undefinedType] at eq

end Mettapedia.Languages.MeTTa.HE.BasisFit
