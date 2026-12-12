module

public import Mettapedia.Languages.MeTTa.PeTTa.Eval
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ScopedPremiseLists
import Mathlib.Data.List.OfFn

/-!
# PeTTa let and case are scoped consumers of actual returns

The premise identities are positions of the evaluator's returned answer
stream. The exact ordered stream, including duplicates, is passed to the
original let matcher or case selector. Neither the held syntax nor the
enclosing program is evaluated by this selection.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.ScopedBindingReturns

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation
open Eval (Control Configuration)
open DeclarativeSpec (Transition)
open SpaceSemantics (Program Cases matchBinding selectCase)

abbrev returned (answers : List Atom) : Judgments where
  Context := Subst
  Claim _ := Fin answers.length
  Witness slot := {value : Atom // value = answers[slot]}

def calls (answers : List Atom) (scope : Scope Subst) : List (Request (returned answers)) :=
  (List.finRange answers.length).map (fun slot => ⟨scope, slot⟩)

def supply (answers : List Atom) (scope : Scope Subst) :
    (slots : List (Fin answers.length)) →
      Supplied (returned answers) (slots.map (fun slot => ⟨scope, slot⟩))
  | [] => .nil
  | slot :: rest => .cons ⟨answers[slot], rfl⟩ (supply answers scope rest)

def values {answers : List Atom} :
    {targets : List (Request (returned answers))} → Supplied (returned answers) targets → List Atom
  | _, .nil => []
  | _, .cons one rest => one.val :: values rest

theorem values_exact {answers : List Atom} {targets : List (Request (returned answers))}
    (actual : Supplied (returned answers) targets) :
    values actual = targets.map (fun request => answers[request.claim]) := by
  induction actual with
  | nil => rfl
  | cons one rest ih => exact congrArg₂ List.cons one.property ih

def deliver (answers : List Atom) (scope : Scope Subst) (consume : Atom → Option Control) :
    Agenda (returned answers) (List Control) :=
  .useAll (supply answers scope (List.finRange answers.length))
    (fun checked => .finish ((values checked).filterMap consume))

theorem deliver_conclusion (answers : List Atom) (scope : Scope Subst) (consume : Atom → Option Control) :
    (deliver answers scope consume).conclusion = answers.filterMap consume := by
  unfold deliver
  rw [Agenda.useAll_conclusion]
  change (values (supply answers scope (List.finRange answers.length))).filterMap consume = _
  rw [values_exact]
  have entry : (calls answers scope).map (fun request => answers[request.claim]) = answers := by
    change ((List.finRange answers.length).map (fun slot : Fin answers.length =>
        (⟨scope, slot⟩ : Request (returned answers)))).map (fun request => answers[request.claim]) = _
    rw [List.map_map, List.finRange, List.map_ofFn]
    exact List.ofFn_get answers
  exact congrArg (List.filterMap consume) entry

theorem deliver_read_order (answers : List Atom) (scope : Scope Subst) (consume : Atom → Option Control) :
    (deliver answers scope consume).requests.map (fun request => request.2) =
      List.finRange answers.length := by
  unfold deliver
  rw [Agenda.useAll_requests]
  simp [Agenda.requests, Request.indexed, List.map_map, Function.comp_def]

theorem deliver_when_live (answers : List Atom) (scope : Scope Subst) (consume : Atom → Option Control)
    (world : OpenScopes Subst) (live : scope.live world = true) :
    run world answers.length ⟨[], deliver answers scope consume⟩ = .finished (answers.filterMap consume) := by
  rw [← deliver_conclusion answers scope consume]
  apply run_completed
  · simp [deliver, Agenda.useAll_openings, Agenda.openings]
  · simp [deliver, Agenda.useAll_openings, Agenda.openings, live]

def letPlan (answers : List Atom) (scope : Scope Subst) (pattern body : Atom) :
    Agenda (returned answers) (List Control) :=
  deliver answers scope (fun value => (matchBinding scope.telescope pattern value).map
    (fun bound => .evaluate bound body))

def casePlan (answers : List Atom) (scope : Scope Subst) (arms : Cases) :
    Agenda (returned answers) (List Control) :=
  deliver answers scope (fun value => (selectCase scope.telescope value arms).map
    (fun (bound, body) => .evaluate bound body))

private theorem exact_target {program : Program} {source target : Configuration}
    (chosen : Transition program source target) (after : Configuration) :
    Transition program source after ↔ after = target := by
  constructor
  · intro step
    exact Option.some.inj ((Eval.transition_step step).symm.trans (Eval.transition_step chosen))
  · rintro rfl
    exact chosen

theorem let_step_exact (program : Program) (source target : Configuration) (scope : Scope Subst)
    (answers : List Atom) (pattern body : Atom) (rest : List Eval.Frame)
    (asked : source.control = .returned answers)
    (suspended : source.frames = .bind scope.telescope pattern body :: rest) :
    Transition program source target ↔ target = {source with
      control := .sequence (letPlan answers scope pattern body).conclusion [], frames := rest} := by
  unfold letPlan
  rw [deliver_conclusion]
  exact exact_target (.binding_return asked suspended) _

theorem case_step_exact (program : Program) (source target : Configuration) (scope : Scope Subst)
    (answers : List Atom) (arms : Cases) (rest : List Eval.Frame)
    (asked : source.control = .returned answers)
    (suspended : source.frames = .select scope.telescope arms :: rest) :
    Transition program source target ↔ target = {source with
      control := .sequence (casePlan answers scope arms).conclusion [], frames := rest} := by
  unfold casePlan
  rw [deliver_conclusion]
  exact exact_target (.case_return asked suspended) _

end Mettapedia.Languages.MeTTa.PeTTa.ScopedBindingReturns
