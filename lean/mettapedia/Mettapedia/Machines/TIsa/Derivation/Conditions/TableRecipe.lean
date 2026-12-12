module

public import Mettapedia.GSLT.Dynamics.RegionRecipes
public import Mettapedia.Machines.TIsa.Derivation.Conditions.ConditionRegion

/-!
# A counted table in the recipe catalogue

A site is a reached condition segment, not an invented call key. The
private segment solves its goals to candidate firings. The surrounding
control, store, and publication authority are not replaced by a count.
An entry may reuse the counted table only after an actual repeated scoped
variant, the price check, and validation of the captured read.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe

open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand Result observe covers)
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.GSLT.Dynamics.ObservationQualified (Candidate Boundary)
open Mettapedia.GSLT.Dynamics.ObservationQualified.RegionRecipes (Report summarize boundary Recipe)
open Mettapedia.GSLT.Dynamics.PartialRegionPlan (Attempt)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Logic.LP
open RuleSyntax.ComputedConditions (Condition RuleWithCondition Tabulation)
open FirstOrderTerms (Bindings)
open TableRecipeGuard (State Budget eligible)
open ConditionRegion (Search Site ordinary Method)
open ScopedTableRetention (Captured)
open ScopedTableService (CoversCount selector)
open Mettapedia.Machines.VersionedValidation
open AnswerTable

variable {σ : LPSignature} {F V Scope : Type}
  [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
  [DecidableEq F] [DecidableEq V] [DecidableEq Scope]

variable {search : Search σ F V Scope}

section Versioned

variable {Key Cell Class : Type} {steps n : Nat} [DecidableEq Class]
  (query : Query F (Term σ) (Bindings σ) V Key Cell)
  (history : History steps Key Cell) (classOf : Key → Class) (version : Cut steps → Class → Nat)
  (table : Tabulation F (Term σ)) (before : Cut steps) (row : Fin n → V)

structure Counted (scope : Scope) where
  capture : Captured query history classOf version before
  entries : List (ScopedCallTable.Entry σ Scope F n)
  program : List (Clause n)
  height : Nat
  outcome : SnapshotMachine.Outcome (Vector Nat n)
  built : outcome = countMachine program height
  covered : CoversCount entries scope row (snapshotAnswers table query (history before)) program height

variable {query history classOf version table before row} {scope : Scope}

def Counted.count (saved : Counted query history classOf version table before row scope)
    (now : Cut steps) (site : Site search) : Option Nat :=
  ScopedTableRetention.offer saved.capture now saved.entries (search.scope site.cursor.state) row table
    search.matcher site.store site.condition site.matchState site.rest saved.outcome (.exhausted ∅) .count

def Counted.ready (saved : Counted query history classOf version table before row scope) : Bool :=
  match saved.outcome with
  | .quiescent _ => true
  | .exhausted _ => false

theorem Counted.count_sound (saved : Counted query history classOf version table before row scope)
    (law : IsVersioning history classOf version) (now : Cut steps) (site : Site search)
    (atScope : search.scope site.cursor.state = scope)
    {count : Nat} (returned : saved.count now site = some count) :
    count = (site.localPending (snapshotAnswers table query (history now))).length := by
  unfold Counted.count at returned
  rw [atScope] at returned
  cases h : saved.outcome with
  | exhausted unfinished =>
    rw [h, ScopedTableRetention.exhausted_counts_none] at returned
    cases returned
  | quiescent finished =>
    have done := saved.built.symm.trans h
    have permitted : saved.capture.accepts now (.ofCondition site.condition site.matchState.base.bindings) = true := by
      cases checked : saved.capture.accepts now (.ofCondition site.condition site.matchState.base.bindings)
      · rw [ScopedTableRetention.rejects _ _ _ _ _ _ _ _ _ _ _ _ _ checked] at returned
        cases returned
      · rfl
    cases hit : selector saved.entries scope site.condition site.matchState.base.bindings with
    | none =>
      rw [ScopedTableRetention.offer, if_pos permitted] at returned
      change ScopedTableService.count? saved.entries scope row (snapshotAnswers table query (history now))
        search.matcher site.store site.condition site.matchState site.rest saved.outcome = some count at returned
      rw [ScopedTableService.count?, hit, Option.bind_none] at returned
      cases returned
    | some keys =>
      have correct := ScopedTableRetention.offered_count saved.capture now saved.entries scope row table
        search.matcher site.store site.condition site.matchState site.rest saved.program law done (.exhausted ∅)
        permitted hit saved.covered
      rw [saved.built, correct] at returned
      rw [Site.localPending_eq]
      exact (Option.some.inj returned).symm

def project {Answer : Type} (demand : Demand) (licensed : covers .count demand = true) (count : Nat) :
    Result Answer demand := by
  cases demand
  case count => exact count
  case presence => exact count != 0
  case absence => exact count == 0
  all_goals cases licensed

theorem project_exact {Answer : Type} (demand : Demand) (licensed : covers .count demand = true)
    (answers : List Answer) :
    project demand licensed answers.length = observe demand [answers] := by
  cases demand
  all_goals first
    | change false = true at licensed; cases licensed
    | cases answers <;> simp [project, observe] <;> rfl

def attempt (saved : Counted query history classOf version table before row scope)
    (now : Cut steps) (demand : Demand) (licensed : covers .count demand = true)
    (site : Site search) :
    Attempt (Site search) (Report (PointedMatch V (Bindings σ)) (State σ F V) demand) :=
  if search.scope site.cursor.state = scope then
    match saved.count now site with
    | some count => .committed (project demand licensed count, site.cursor.state)
    | none => .declined site
  else .declined site

def candidate (saved : Counted query history classOf version table before row scope)
    (law : IsVersioning history classOf version) (budget : Budget)
    (now : Cut steps) (demand : Demand) (licensed : covers .count demand = true) :
    Candidate (boundary (ordinary (search := search) (snapshotAnswers table query (history now))) demand) Method where
  region :=
    { regime := .countTable
      Artifact := Report (PointedMatch V (Bindings σ)) (State σ F V) demand
      attempt := attempt saved now demand licensed
      decode := id
      restores := by
        intro site restored ran
        unfold attempt at ran
        split at ran
        · split at ran <;> cases ran; rfl
        · cases ran; rfl
      exact := by
        intro site artifact ran
        unfold attempt at ran
        split at ran
        · rename_i permitted
          split at ran
          · rename_i count found
            cases ran
            have counted := saved.count_sound law now site permitted found
            change (project demand licensed count, site.cursor.state) =
              (observe demand [site.localPending (snapshotAnswers table query (history now))], site.cursor.state)
            rw [counted, project_exact]
          · cases ran
        · cases ran }
  estimate site := ⟨budget.charged site.cursor.events.length 1, budget.prices.heldBytes⟩
  ordinal := 0

/-- All three checks remain at the actual call: preference for the recipe
cannot bypass the earlier occurrence, stamp, or terminal demand. -/
def recipe (saved : Counted query history classOf version table before row scope)
    (law : IsVersioning history classOf version) (budget : Budget) (now : Cut steps) :
    Recipe (ordinary (search := search) (snapshotAnswers table query (history now))) Method where
  licence := .count
  shape := fun site => (selector saved.entries (search.scope site.cursor.state) site.condition
    site.matchState.base.bindings).isSome
  side := fun site => eligible budget .count site.cursor &&
    decide (search.scope site.cursor.state = scope) &&
    saved.capture.accepts now (.ofCondition site.condition site.matchState.base.bindings) && saved.ready
  grade := none
  candidate := candidate saved law budget now

theorem offer_needs_repeat {Ticket : Type}
    {view : Ticket → Mettapedia.Machines.ReadOnlyQuery.Program Key Cell (Site search)}
    (saved : Counted query history classOf version table before row scope)
    (law : IsVersioning history classOf version) (budget : Budget) (now : Cut steps) (demand : Demand)
    (site : Mettapedia.GSLT.Dynamics.ObservationQualified.RegionRecipes.Prepared view history classOf version)
    (worker : Candidate (boundary (ordinary (search := search) (snapshotAnswers table query (history now))) demand) Method)
    (offered : (recipe saved law budget now).offer site now demand = some worker) :
    eligible budget .count site.input.cursor = true := by
  have gate := ((recipe saved law budget now).offered site now demand worker offered).2.2
  simp only [Recipe.eligible, recipe, Bool.and_true, Bool.and_eq_true] at gate
  exact gate.2.1.1.1

end Versioned

end Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe
