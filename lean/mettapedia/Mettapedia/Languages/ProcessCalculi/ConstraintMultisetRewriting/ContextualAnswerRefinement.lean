module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualFrameWorklist

/-!
# What can be forgotten between two rounds of contextual solving?

A row is interpreted at an assignment into a future family. Its observable
terms may have different sorts or binder contexts. They are read through
*one* assignment, even when the solver has introduced fresh helpers. A
refinement changes the admissible assignments, not this correlation.

For a fixed future family, a view suffices to filter individual solutions
by arbitrary later equations exactly when it determines the equality
relation induced on source observations. For closed solutions even one
equation can distinguish any two different assignments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualAnswerRefinement

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open ContextualResidual ContextualFrameWorklist

variable {S : Signature} {V W : Type} {source : V → MetaArity S} {next : W → MetaArity S}
  {past : Problem source}

/-- A solution reconstructed from an actual returned frame. -/
def Recovered (result : Result past) (candidate : Assignment source next) : Prop :=
  ∃ update, result = .residual update ∧
    ∃ residual : Assignment update.declaration next, Models residual update.remaining ∧
      candidate = Assignment.compose residual update.answer

theorem recovered_iff (result : Result past) (candidate : Assignment source next) :
    Recovered result candidate ↔ Models candidate past := by
  constructor
  · rintro ⟨update, _, residual, solved, rfl⟩
    exact update.valid.sound next residual solved
  · intro solved
    cases result with
    | refuted impossible => exact False.elim (impossible next candidate solved)
    | residual update =>
      obtain ⟨images, valid, same⟩ := update.factors next candidate solved
      exact ⟨update, rfl, images, valid, funext same⟩

/-- All columns of one conditional row, in order and with repetitions.
The stored columns live in the returned frame, not the input frame. -/
def Displays (result : Result past) (columns : List (Observation S source))
    (values : List (Observation S next)) : Prop :=
  ∃ update, result = .residual update ∧
    ∃ residual : Assignment update.declaration next, Models residual update.remaining ∧
      (columns.map (instantiateObservation update.answer)).map
        (instantiateObservation residual) = values

theorem displays_iff (result : Result past) (columns : List (Observation S source))
    (values : List (Observation S next)) :
    Displays result columns values ↔
      ∃ candidate : Assignment source next, Models candidate past ∧
        columns.map (instantiateObservation candidate) = values := by
  constructor
  · rintro ⟨update, _, residual, solved, rfl⟩
    refine ⟨Assignment.compose residual update.answer, update.valid.sound next residual solved, ?_⟩
    rw [List.map_map]
    exact List.map_congr_left fun obs _ => (instantiateObservation_comp update.answer residual obs).symm
  · rintro ⟨candidate, solved, rfl⟩
    obtain ⟨update, computed, residual, valid, rfl⟩ := (recovered_iff result candidate).mpr solved
    refine ⟨update, computed, residual, valid, ?_⟩
    rw [List.map_map]
    exact List.map_congr_left fun obs _ => instantiateObservation_comp update.answer residual obs

section Resume

variable [DecidableEq S.Srt] [∀ sort, DecidableEq (S.Op sort)]

theorem resume_iff (result : Result past) (fuel : Nat) (extra : Problem source)
    (candidate : Assignment source next) :
    Recovered (result.resume fuel extra) candidate ↔
      Recovered result candidate ∧ Models candidate extra := by
  rw [recovered_iff, recovered_iff, models_append]

/-- Every interleaving of solver work with two packets has the same
joint observations as solving from scratch. No closure test is required. -/
theorem staged_iff [DecidableEq V] (result : Result past) (n m k : Nat)
    (first second : Problem source) (columns : List (Observation S source))
    (values : List (Observation S next)) :
    Displays ((result.resume n first).resume m second) columns values ↔
      Displays (run k source (past ++ (second ++ first))) columns values := by
  rw [displays_iff, displays_iff]
  apply exists_congr
  intro candidate
  simp only [models_append, and_assoc, and_comm]

end Resume

/-- The equality information visible to all contextual equation tests.
This does not require the future family to be closed. -/
def diagram (candidate : Assignment source next) : Set (Observation S source × Observation S source) :=
  {e | instantiateObservation candidate e.1 = instantiateObservation candidate e.2}

variable {A : Type}

/-- Each future packet can be tested using the retained view alone.
This is a semantic factorization, not a decision procedure. -/
def Filters (result : Result past) (view : Assignment source next → A) : Prop :=
  ∀ extra : Problem source, ∃ keep : A → Prop,
    ∀ candidate, Recovered result candidate → (keep (view candidate) ↔ Models candidate extra)

theorem filters_iff (result : Result past) (view : Assignment source next → A) :
    Filters result view ↔
      ∀ a b, Recovered result a → Recovered result b → view a = view b →
        diagram a = diagram b := by
  constructor
  · intro filters a b ha hb equal
    ext e
    obtain ⟨keep, spec⟩ := filters [e]
    have same := (spec a ha).symm.trans ((iff_of_eq (congrArg keep equal)).trans (spec b hb))
    simpa only [Models, List.mem_singleton, forall_eq, diagram, Set.mem_ofPred_eq] using same
  · intro determines extra
    refine ⟨fun value => ∃ a, Recovered result a ∧ view a = value ∧ Models a extra, ?_⟩
    intro b hb
    constructor
    · rintro ⟨a, ha, equal, solved⟩ e mem
      change e ∈ diagram b
      rw [← determines a b ha hb equal]
      exact solved e mem
    · exact fun model => ⟨b, hb, rfl, model⟩

theorem diagram_filters (result : Result past) (next : W → MetaArity S) :
    Filters result (diagram (next := next)) :=
  (filters_iff _ _).mpr fun _ _ _ _ same => same

section Closed

variable {closed : Empty → MetaArity S}

private def includeClosed (source : V → MetaArity S) : Assignment closed source :=
  fun i => nomatch i

private theorem read_closed (candidate : Assignment source closed)
    {Γ : Ctx S} {sort : S.Srt} (term : Term (signature S closed) Γ sort) :
    instantiate candidate (instantiate (includeClosed source) term) = term := by
  rw [← Assignment.instantiate_compose]
  have h : Assignment.compose candidate (includeClosed source) = generator closed := by
    funext i
    exact nomatch i
  rw [h, instantiate_identity]

/-- At a closed solution a singleton equation can ask for the body of
any one hole, including a hole of nonzero arity. -/
theorem closed_diagram_injective :
    Function.Injective (diagram (source := source) (next := closed)) := by
  intro a b same
  funext i
  let rhs := instantiate (includeClosed source) (a i)
  let probe := (observe (generator source i), observe rhs)
  have hits (c : Assignment source closed) : probe ∈ diagram c ↔ c i = a i := by
    change observe (instantiate c (generator source i)) = observe (instantiate c rhs) ↔ _
    rw [instantiate_generator, show instantiate c rhs = a i from read_closed c (a i)]
    exact ⟨fun h => observe_injective h, congrArg observe⟩
  have yes := (hits a).mpr rfl
  rw [same] at yes
  exact ((hits b).mp yes).symm

theorem closed_filters_iff (result : Result past) (view : Assignment source closed → A) :
    Filters result view ↔ Set.InjOn view {a | Models a past} := by
  rw [filters_iff]
  constructor
  · intro h a ha b hb equal
    exact closed_diagram_injective
      (h a b ((recovered_iff _ _).mpr ha) ((recovered_iff _ _).mpr hb) equal)
  · intro injective a b ha hb equal
    exact congrArg diagram (injective ((recovered_iff _ _).mp ha) ((recovered_iff _ _).mp hb) equal)

end Closed

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualAnswerRefinement
