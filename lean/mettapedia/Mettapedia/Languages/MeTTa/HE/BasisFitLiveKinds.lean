module

public import Mettapedia.Languages.MeTTa.HE.BasisFitLive
public import Mettapedia.Languages.MeTTa.HE.BasisFitExecution

/-!
# Open actual types at a proper HE metatype

A written kind can answer the demand without consulting type declarations.
A declared candidate, however, can itself be an open variable. Unifying
that variable with the demand determines it. An equality test misses
exactly this additional possibility.

The two policies for unknown evidence are kept independent of the
ordinary argument policy. The final theorem relates the binding solutions
to the existing HE argument checker with a filtered lookup, for a
specified incoming valuation and adequate comparison depth.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.BasisFit.Live

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type Spec.Type.MatchModels Spec.Type.RuntimeRefinement
open Spec.Type.Presentation Spec.Type.Presentation.Theory
open Spec.Type.Presentation.MatchSolutionTheory Spec.Type.Presentation.Completeness
open Spec.Match.SolutionTheory (HEAssignmentsNonVariable)

variable {s t u : TypeSubst} {a e arg : Atom} {v : String → Atom}
  {policy : TopPolicy} {how : KindPolicy} {lookup : Atom → Atom → Prop}

/-- Only the explicitly permitted unknown skips the comparison.
All other evidence is unified with the demanded kind. -/
inductive KindFit (how : KindPolicy) (s : TypeSubst) (a e : Atom) : TypeSubst → Prop where
  | unknown (allowed : how = .allowUnknown ∧ s.apply a = Atom.undefinedType) : KindFit how s a e s
  | unify {t : TypeSubst} (strict : ¬(how = .allowUnknown ∧ s.apply a = Atom.undefinedType))
      (step : AppliedTypePresentationMatchRel s a e t) : KindFit how s a e t

theorem KindFit.unique (one : KindFit how s a e t) (two : KindFit how s a e u) : t = u := by
  cases one with
  | unknown allowed =>
    cases two with
    | unknown => rfl
    | unify strict => exact (strict allowed).elim
  | unify strict step =>
    cases two with
    | unknown allowed => exact (strict allowed).elim
    | unify _ other => exact step.output_eq other

theorem KindFit.normal (step : KindFit how s a e t) (hs : s.Normal) : t.Normal := by
  cases step with
  | unknown => exact hs
  | unify _ run => exact run.output_normal hs

theorem KindFit.solutions (step : KindFit how s a e t) (hs : s.Normal) (v : String → Atom) :
    TypeSubstSatisfied v t ↔ TypeSubstSatisfied v s ∧
      ((how = .allowUnknown ∧ s.apply a = Atom.undefinedType) ∨
        applyTypeValuation v a = applyTypeValuation v e) := by
  cases step with
  | unknown allowed => simp [allowed]
  | unify strict run =>
    rw [AppliedTypePresentationMatchRel.solutions run hs v, or_iff_right strict]

theorem kind_models (hs : s.Normal) :
    (∃ t, KindFit how s a e t ∧ TypeSubstSatisfied v t) ↔ TypeSubstSatisfied v s ∧
      ((how = .allowUnknown ∧ s.apply a = Atom.undefinedType) ∨
        applyTypeValuation v a = applyTypeValuation v e) := by
  constructor
  · rintro ⟨_, step, out⟩
    exact (step.solutions hs v).mp out
  · rintro ⟨prior, ok⟩
    by_cases h : how = .allowUnknown ∧ s.apply a = Atom.undefinedType
    · exact ⟨s, .unknown h, prior⟩
    obtain ⟨_, run, _, model⟩ :=
      AppliedTypePresentationMatchRel.exists_of_satisfied hs prior a e (ok.resolve_left h)
    exact ⟨_, .unify h run, model⟩

private theorem kind_read (kind : Kind e) (v : String → Atom) : applyTypeValuation v e = e := by
  rcases (kind_iff _).mp kind with rfl | rfl | rfl | rfl <;>
    simp [Atom.symbolType, Atom.groundedType, Atom.expressionType, Atom.variableType,
      applyTypeValuation]

private theorem reading_kind_iff (kind : Kind e) (v : String → Atom) (a : Atom) :
    applyTypeValuation v a = e ↔ a = e ∨ ∃ name, a = .var name ∧ v name = e := by
  rcases (kind_iff _).mp kind with rfl | rfl | rfl | rfl <;> cases a <;>
    simp [Atom.symbolType, Atom.groundedType, Atom.expressionType, Atom.variableType,
      applyTypeValuation]

/-- The extra alternative to literal evidence is an actual variable
whose model value is exactly the required kind. -/
theorem kind_fit_iff (hs : s.Normal) (kind : Kind (s.apply e)) :
    (∃ t, KindFit how s a e t ∧ TypeSubstSatisfied v t) ↔ TypeSubstSatisfied v s ∧
      (how.accepts (s.apply a) (s.apply e) ∨
        ∃ x, s.apply a = .var x ∧ v x = s.apply e) := by
  rw [kind_models hs]
  apply and_congr_right
  intro prior
  rw [← prior.absorbs a, ← prior.absorbs e, kind_read kind, reading_kind_iff kind]
  unfold KindPolicy.accepts
  tauto

/-- Applying any further valuation to a normal presentation gives a
model, even when the new valuation instantiates residual variables. -/
theorem post_model (hs : s.Normal) (v : String → Atom) :
    TypeSubstSatisfied (fun x => applyTypeValuation v (presentedValuation s x)) s := by
  intro x value found
  change applyTypeValuation v (presentedValuation s x) = _
  rw [normal_presentedValuation_satisfied hs x value found,
    Spec.Bindings.ScopeObservation.applyTypeValuation_comp]

/-- Necessary and sufficient guard for replacing a unifying kind
comparison on a supplied candidate by literal inspection. The guard
allows compounds with arbitrarily many open variables. -/
theorem kind_literal_iff (hs : s.Normal) (kind : Kind (s.apply e)) (how : KindPolicy) (a : Atom) :
    (∀ v, (∃ t, KindFit how s a e t ∧ TypeSubstSatisfied v t) ↔
      TypeSubstSatisfied v s ∧ how.accepts (s.apply a) (s.apply e)) ↔
    ∀ x, s.apply a ≠ .var x := by
  constructor
  · intro test x openActual
    let extension : String → Atom := fun _ => s.apply e
    let w : String → Atom := fun k => applyTypeValuation extension (presentedValuation s k)
    have prior := post_model hs extension
    have equality : applyTypeValuation w a = applyTypeValuation w e := by
      change applyTypeValuation (fun k => applyTypeValuation extension (presentedValuation s k)) a =
        applyTypeValuation (fun k => applyTypeValuation extension (presentedValuation s k)) e
      rw [← applyTypeValuation_presentedValuation, ← applyTypeValuation_presentedValuation,
        openActual, kind_read kind, applyTypeValuation]
    have answer := (kind_models (how := how) hs).mpr ⟨prior, .inr equality⟩
    have literal := ((test w).mp answer).2
    rw [openActual] at literal
    rcases (kind_iff _).mp kind with h | h | h | h <;>
      simp [KindPolicy.accepts, h, Atom.undefinedType, Atom.symbolType, Atom.variableType,
        Atom.groundedType, Atom.expressionType] at literal
  · intro rigid v
    rw [kind_fit_iff hs kind]
    exact and_congr_right fun _ => or_iff_left fun ⟨x, hit, _⟩ => rigid x hit

/-- The written-kind and declared-kind paths are disjoint. Only the
ordinary parameter path consults the policy for an actual top. -/
inductive Argument (policy : TopPolicy) (how : KindPolicy) (lookup : Atom → Atom → Prop)
    (s : TypeSubst) (arg e : Atom) : TypeSubst → Prop where
  | held (h : Hold (s.apply e) arg) : Argument policy how lookup s arg e s
  | declared {a : Atom} {t : TypeSubst} (ordinary : ¬Hold (s.apply e) arg)
      (kind : Kind (s.apply e)) (found : lookup arg a) (step : KindFit how s a e t) :
      Argument policy how lookup s arg e t
  | typed {t : TypeSubst} {a : Atom} (ordinary : ¬Hold (s.apply e) arg)
      (other : ¬Kind (s.apply e)) (found : lookup arg a) (step : Candidate policy s a e t) :
      Argument policy how lookup s arg e t

theorem argument_kind_models (hs : s.Normal) (kind : Kind (s.apply e)) :
    (∃ t, Argument policy how lookup s arg e t ∧ TypeSubstSatisfied v t) ↔
      TypeSubstSatisfied v s ∧ (s.apply e = getMetaType arg ∨
        ∃ a, lookup arg a ∧ (how.accepts (s.apply a) (s.apply e) ∨
          ∃ x, s.apply a = .var x ∧ v x = s.apply e)) := by
  constructor
  · rintro ⟨_, step, model⟩
    cases step with
    | held h => exact ⟨model, .inl (((hold_iff _ _).mp h).resolve_left kind.not_wild)⟩
    | declared _ _ found check =>
      obtain ⟨prior, ok⟩ := (kind_fit_iff hs kind).mp ⟨_, check, model⟩
      exact ⟨prior, .inr ⟨_, found, ok⟩⟩
    | typed _ other => exact (other kind).elim
  · rintro ⟨prior, ok⟩
    by_cases hold : Hold (s.apply e) arg
    · exact ⟨s, .held hold, prior⟩
    have missing : s.apply e ≠ getMetaType arg := fun eq => hold ((hold_iff _ _).mpr (.inr eq))
    obtain ⟨a, found, fits⟩ := ok.resolve_left missing
    obtain ⟨_, step, out⟩ := (kind_fit_iff (a := a) (how := how) hs kind).mpr ⟨prior, fits⟩
    exact ⟨_, .declared hold kind found step, out⟩

/-- When all the actual types have nonvariable roots, declaration
lookup on a kind demand has exactly the earlier solution set. -/
theorem kind_argument_agreement (hs : s.Normal) (kind : Kind (s.apply e))
    (rigid : ∀ a, lookup arg a → ∀ x, s.apply a ≠ .var x) :
    (∃ t, Argument policy how lookup s arg e t ∧ TypeSubstSatisfied v t) ↔
      ∃ t, BasisFit.Argument policy how lookup s arg e t ∧ TypeSubstSatisfied v t := by
  rw [argument_kind_models hs kind]
  simp only [argument_kind_iff kind, and_assoc, exists_eq_left]
  constructor
  · rintro ⟨prior, written | ⟨a, found, accepted | ⟨x, hit, _⟩⟩⟩
    · exact ⟨.inl written, prior⟩
    · exact ⟨.inr ⟨a, found, accepted⟩, prior⟩
    · exact (rigid a found x hit).elim
  · rintro ⟨written | ⟨a, found, ok⟩, prior⟩
    · exact ⟨prior, .inl written⟩
    · exact ⟨prior, .inr ⟨a, found, .inl ok⟩⟩

/-- Filter the ordinary HE matcher only at its two wildcard cases.
In particular, keep actual type variables for genuine unification. -/
def eligible (how : KindPolicy) (actual : Atom) : Bool :=
  decide (actual ≠ Atom.atomType ∧ (actual = Atom.undefinedType → how = .allowUnknown))

theorem eligible_iff (hs : s.Normal) (kind : Kind (s.apply e))
    (prior : TypeSubstSatisfied v s) :
    (∃ t, KindFit how s a e t ∧ TypeSubstSatisfied v t) ↔
    eligible how (s.apply a) = true ∧ Fits v (s.apply a) (s.apply e) := by
  rw [kind_models hs, and_iff_right prior, ← prior.absorbs a, ← prior.absorbs e,
    kind_read kind, eligible, decide_eq_true_eq]
  unfold Fits
  rw [kind_read kind]
  constructor
  · rintro (⟨allow, givenType⟩ | equal)
    · exact ⟨⟨by rw [givenType]; simp [Atom.undefinedType, Atom.atomType], fun _ => allow⟩,
        .inl (.inl givenType)⟩
    · have ordinary : ¬Wild (s.apply a) := by
        intro wild
        apply kind.not_wild
        rw [← equal]
        rcases wild with h | h <;> simp [h, Wild, Atom.undefinedType, Atom.atomType, applyTypeValuation]
      exact ⟨⟨fun h => ordinary (.inr h), fun h => (ordinary (.inl h)).elim⟩, .inr equal⟩
  · rintro ⟨⟨noTop, allowed⟩, wide | equality⟩
    · have unknown := (((widens_iff _ _).mp wide).resolve_right kind.not_wild).resolve_right noTop
      exact .inl ⟨allowed unknown, unknown⟩
    · exact .inr equality

def kindLookup (how : KindPolicy) (types : TypeLookup) : TypeLookup :=
  fun b arg e => (types b arg e).filter (eligible how)

/-- Under a proper kind demand and after the written-kind shortcut,
ordinary HE argument checking on the eligible candidates has exactly
the live finite solutions. Only the retained candidates need complete
depth coverage. No order or multiplicity claim follows from membership. -/
theorem check_kind_iff {b : Bindings} {depth : Nat}
    (hs : s.Normal) (kind : Kind (s.apply e)) (shape : HEAssignmentsNonVariable b)
    (ps : TypeSubstSatisfied v s) (pb : TypeBindingSatisfied v b)
    (space : Space) (arg : Atom) (types : TypeLookup)
    (resolved : ∀ a ∈ types b arg (s.apply e), s.apply a = a)
    (covered : ∀ a ∈ kindLookup how types b arg (s.apply e),
      matchTypesCovered (s.apply e) a b depth = true) :
    (∃ out, Sum.inr out ∈ checkArgumentType space arg (s.apply e) b depth (kindLookup how types) ∧
      TypeBindingSatisfied v out) ↔
    ∃ a ∈ types b arg (s.apply e), ∃ t, KindFit how s a e t ∧ TypeSubstSatisfied v t := by
  constructor
  · rintro ⟨out, selected, model⟩
    obtain ⟨a, found, hit⟩ := (argument_success ..).mp selected
    obtain ⟨member, gate⟩ := List.mem_filter.mp found
    refine ⟨a, member, (eligible_iff hs kind ps).mpr ?_⟩
    rw [resolved a member]
    exact ⟨gate, ((member_models hit _).mp model).2⟩
  · rintro ⟨a, member, live⟩
    have eq := (eligible_iff (a := a) (how := how) hs kind ps).mp live
    rw [resolved a member] at eq
    have found : a ∈ kindLookup how types b arg (s.apply e) := List.mem_filter.mpr ⟨member, eq.1⟩
    obtain ⟨out, hit, model⟩ := (solution_iff shape (covered _ found)).mpr ⟨pb, eq.2⟩
    exact ⟨out, (argument_success ..).mpr ⟨a, found, hit⟩, model⟩

end Mettapedia.Languages.MeTTa.HE.BasisFit.Live
