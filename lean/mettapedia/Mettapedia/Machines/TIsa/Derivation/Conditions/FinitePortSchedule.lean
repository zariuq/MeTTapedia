module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.FinitePortQueries
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSequence

/-!
# Scheduling a finite path across different condition offers

An individual firing is monotone in the available condition points. Its selection number
and source debit need not be. Thus local providers can be composed by adjoining their
licensed offers and constructing a new selection schedule for the same path of stores.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (RuleWithCondition Relations)

section Monotonicity

variable {F T V B : Type} [DecidableEq V] (matcher : Matcher T V B)
  {earlier later : Answers F T V B}

theorem solve_mono_points (sameShape : earlier.table = later.table)
    (extendsPoints : ∀ c θ, earlier.list c θ ⊆ later.list c θ)
    (store : Store V) (gs : List (Goal F T)) (input : PointedMatch V B) :
    solve matcher earlier store gs input ⊆ solve matcher later store gs input := by
  induction gs generalizing input with
  | nil => exact fun _ member => member
  | cons next tail ih =>
    intro result found
    cases next with
    | premise role pattern =>
      simp only [solve] at found ⊢
      obtain ⟨occ, present, completes⟩ := List.mem_flatMap.mp found
      cases bound : attempt matcher role pattern input.base occ with
      | none => simp [bound] at completes
      | some frame =>
        apply List.mem_flatMap.mpr
        exact ⟨occ, present, by simpa only [bound] using ih ⟨frame, input.points⟩ (by simpa only [bound] using completes)⟩
    | condition c =>
      simp only [solve] at found ⊢
      obtain ⟨point, present, completes⟩ := List.mem_flatMap.mp found
      have same : answer matcher earlier c input point = answer matcher later c input point := by
        simp only [answer, sameShape]
      cases bound : answer matcher later c input point with
      | none => simp [same, bound] at completes
      | some frame =>
        apply List.mem_flatMap.mpr
        exact ⟨point, extendsPoints _ _ present, by
          simpa only [bound] using ih frame (by simpa only [same, bound] using completes)⟩
    | determinate d =>
      simp only [solve] at found ⊢
      cases bound : d.apply matcher store input.base with
      | none => simp [bound] at found
      | some frame => exact ih ⟨frame, input.points⟩ (by simpa only [bound] using found)

theorem firing_mono_points (sameShape : earlier.table = later.table)
    (extendsPoints : ∀ c θ, earlier.list c θ ⊆ later.list c θ)
    {rules : List (RuleWithCondition F T)} {start finish : Store V}
    (fired : Fires matcher earlier rules start finish) : Fires matcher later rules start finish := by
  obtain ⟨witness, included, next⟩ := (fires_iff matcher earlier rules start finish).mp fired
  obtain ⟨rule, ruleListed, matched⟩ := List.mem_flatMap.mp included
  obtain ⟨choice, mayChoose, rfl⟩ := List.mem_map.mp matched
  exact (fires_iff matcher later rules start finish).mpr ⟨(rule, choice),
    List.mem_flatMap.mpr ⟨rule, ruleListed, List.mem_map.mpr ⟨choice,
      solve_mono_points matcher sameShape extendsPoints start _ _ mayChoose, rfl⟩⟩, next⟩

end Monotonicity

namespace FinitePortQueries

open NamesOnTheStep (Expr)
open Mettapedia.GSLT.IndexedOperational (ExecutionPath)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (nodes)
open FiringSchedule (Publication follow)

local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

theorem fires_mono_offers {authority : Relations} {localOffers all : List (Offer authority)}
    (includes : localOffers ⊆ all) {rules : List (RuleWithCondition Nat RTm)} {start finish : Store Expr}
    (fired : Fires Rows.matcher (Rows.answers (portPoints localOffers)) rules start finish) :
    Fires Rows.matcher (Rows.answers (portPoints all)) rules start finish := by
  apply firing_mono_points Rows.matcher (earlier := Rows.answers (portPoints localOffers))
    (later := Rows.answers (portPoints all)) rfl ?_ fired
  intro c _ point member
  obtain ⟨entry, filtered, rfl⟩ := List.mem_map.mp member
  have ⟨inside, port⟩ := List.mem_filter.mp filtered
  exact List.mem_map.mpr ⟨entry, List.mem_filter.mpr ⟨includes inside, port⟩, rfl⟩

/-- Each edge uses the offers computed at its own entry. `combined` keeps them all,
including offers that might never be selected by the particular path. -/
inductive Run (authority : Relations) (rules : List (RuleWithCondition Nat RTm)) : Store Expr → Store Expr → Type where
  | done (state : Store Expr) : Run authority rules state state
  | edge {before next finish : Store Expr} (localOffers : List (Offer authority)) :
      Fires Rows.matcher (Rows.answers (portPoints localOffers)) rules before next →
      Run authority rules next finish → Run authority rules before finish

namespace Run

variable {authority : Relations} {rules : List (RuleWithCondition Nat RTm)} {start finish : Store Expr}

def combined : {before after : Store Expr} → Run authority rules before after → List (Offer authority)
  | _, _, .done _ => []
  | _, _, .edge points _ rest => points ++ combined rest

def stores : {before after : Store Expr} → Run authority rules before after → List (Store Expr)
  | _, _, .done state => [state]
  | before, _, .edge _ _ rest => before :: stores rest

theorem lift (run : Run authority rules start finish) (all : List (Offer authority)) (includes : run.combined ⊆ all) :
    ∃ path : ExecutionPath (FiringSequence.system Rows.matcher (Rows.answers (portPoints all)) rules) start finish,
      nodes path = run.stores := by
  induction run with
  | done state => exact ⟨.refl state, rfl⟩
  | @edge before next finish points fired rest ih =>
    simp only [combined] at includes
    have leading : points ⊆ all := fun _ inside => includes (List.mem_append_left _ inside)
    have trailing : rest.combined ⊆ all := fun _ inside => includes (List.mem_append_right _ inside)
    obtain ⟨path, stores⟩ := ih trailing
    exact ⟨.cons ⟨fires_mono_offers leading fired⟩ path, congrArg (before :: ·) stores⟩

/-- The joined offers support a complete schedule for this finite path, with the same
ordered publications. No claim is made about the first firing picked by a fixed scheduler. -/
theorem schedule (run : Run authority rules start finish) :
    let service := Rows.answers (portPoints run.combined)
    ∃ capacity fuel choices, ∀ supply, fuel ≤ supply →
      let result := follow (FiringCursor.ordinary Rows.matcher service rules) supply (fun _ => true) choices (.run capacity start)
      result.rest = .run 0 finish ∧ result.todo = [] ∧ result.effects.map Publication.after = run.stores.drop 1 := by
  obtain ⟨path, same⟩ := run.lift run.combined (fun _ inside => inside)
  obtain ⟨choices, fuel, scheduled⟩ := FiringSequence.realizes_path_ordinary Rows.matcher _ rules path 0
  rw [same] at scheduled
  exact ⟨0 + path.length, fuel, choices, scheduled⟩

end Run

#print axioms solve_mono_points
#print axioms Run.schedule

end FinitePortQueries

end Mettapedia.Machines.TIsa.Derivation.Conditions
