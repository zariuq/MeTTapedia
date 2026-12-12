module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipeGuard

/-!
# An entered condition region

The active goal segment can be observed separately from the enclosing
machine. Its answers are pending firings; it does not publish them.
The report keeps the entire entered state, including success and
retry frames, for clients that remain outside the segment.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.ConditionRegion

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Logic.LP
open RuleSyntax.ComputedConditions (Condition RuleWithCondition)
open FirstOrderTerms (Bindings)
open TableRecipeGuard (State Calls)

inductive Method where
  | countTable
  | register
  | specialize
  | indexed
  deriving DecidableEq

variable {σ : LPSignature} {F V Scope : Type} [DecidableEq V] [DecidableEq σ.vars]

/-- All steps of an observed prefix use this very same conditions machine. -/
structure Search (σ : LPSignature) (F V Scope : Type) where
  matcher : Matcher (Term σ) V (Bindings σ)
  answers : Answers F (Term σ) V (Bindings σ)
  rules : List (RuleWithCondition F (Term σ))
  scope : State σ F V → Scope
  entry : State σ F V

variable (search : Search σ F V Scope)

abbrev Search.Cursor := Calls search.matcher search.answers search.rules search.scope search.entry

structure Site where
  cursor : search.Cursor
  allowance : Nat
  store : Store V
  condition : Condition F (Term σ)
  matchState : PointedMatch V (Bindings σ)
  rest : List (Goal F (Term σ))
  success : Success F (Term σ)
  failure : Failure F (Term σ) V (Bindings σ)
  entered : cursor.state = .solve allowance store (.condition condition :: rest) matchState success failure

def Site.ofCursor (cursor : search.Cursor) : Option (Site search) :=
  match equal : cursor.state with
  | .solve allowance store (.condition c :: rest) m sk fk =>
    some ⟨cursor, allowance, store, c, m, rest, sk, fk, equal⟩
  | _ => none

variable {search}

def Site.goals (site : Site search) : List (Goal F (Term σ)) := .condition site.condition :: site.rest

def Site.localPending (site : Site search) (service : Answers F (Term σ) V (Bindings σ)) :
    List (PointedMatch V (Bindings σ)) :=
  (Config.solve site.allowance site.store site.goals site.matchState
    .fire .quiescent).pending search.matcher service search.rules

theorem Site.localPending_eq (site : Site search) (service : Answers F (Term σ) V (Bindings σ)) :
    site.localPending service = solve search.matcher service site.store site.goals site.matchState := by
  simp [Site.localPending, Config.pending, Success.all, Failure.all]

def ordinary (service : Answers F (Term σ) V (Bindings σ)) (site : Site search) :
    Mettapedia.GSLT.Contracts.OccurrenceObservers.Trace (PointedMatch V (Bindings σ)) × State σ F V :=
  ([site.localPending service], site.cursor.state)

end Mettapedia.Machines.TIsa.Derivation.Conditions.ConditionRegion
