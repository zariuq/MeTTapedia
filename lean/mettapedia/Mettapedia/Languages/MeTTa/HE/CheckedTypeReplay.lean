module

public import Mettapedia.Languages.MeTTa.HE.CheckedTypeChoices

/-! Replay exact outcomes of a finite typed batch without exhausting
the other raw binding records. A request to reject a type still needs
a negative certificate; a depth limit never turns into an error. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.CheckedTypeReplay

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Completed (Policy Frame TypeCheckRel)

structure Query where
  before : Frame
  expected : Atom
  actual : Atom

abbrev Outcome (p : Policy) (q : Query) : Sum Atom Frame → Prop :=
  TypeCheckRel p q.expected q.before q.actual

/-- A record asks for that exact accepted outcome. No record asks for a
rejection with a checked proof that no permitted raw match exists. -/
def select (p : Policy) (depth allowance : Nat) (q : Query) :
    Option Bindings → Option { result : Sum Atom Frame // Outcome p q result }
  | some record => do
    let frame ← CheckedTypeChoices.select p q.before q.expected q.actual depth allowance record
    return ⟨.inr frame.val, .accepted frame.property.2⟩
  | none => do
    let compared ← CheckedTypeChoices.compare p.matching q.before q.expected q.actual depth allowance
    if empty : compared.permitted.values = [] then
      return ⟨.inl q.actual, .rejected (fun out legal => by
        have found := (compared.permitted.exact out).mpr legal
        rw [empty] at found
        cases found)⟩
    else none

theorem select_eventually {p : Policy} {q : Query} {out : Sum Atom Frame} (source : Outcome p q out) :
    ∃ choice readDepth work, ∀ depth allowance, readDepth ≤ depth → work ≤ allowance →
      ∃ seen, select p depth allowance q choice = some seen ∧ seen.val = out := by
  cases source with
  | @accepted after licensed =>
    obtain ⟨d, b, ready⟩ := CheckedTypeChoices.select_eventually p q.before after q.expected q.actual licensed
    refine ⟨some after.bindings, d, b, fun depth allowance reads budget => ?_⟩
    obtain ⟨frame, picked, exactFrame⟩ := ready depth allowance reads budget
    simp only [select, picked, bind, Option.bind_some]
    exact ⟨_, rfl, congrArg Sum.inr exactFrame⟩
  | rejected denied =>
    obtain ⟨d, b, ready⟩ := CheckedTypeChoices.compare_eventually_empty p.matching q.before q.expected q.actual denied
    refine ⟨none, d, b, fun depth allowance reads budget => ?_⟩
    obtain ⟨compared, checked, empty⟩ := ready depth allowance reads budget
    simp only [select, checked, bind, Option.bind_some, dif_pos empty]
    exact ⟨_, rfl, rfl⟩

def batch (p : Policy) (depth allowance : Nat) :
    (queries : List Query) → (choices : List (Option Bindings)) →
    Option { replies : List (Sum Atom Frame) // List.Forall₂ (Outcome p) queries replies }
  | [], [] => some ⟨[], .nil⟩
  | q :: qs, c :: cs => do
    let first ← select p depth allowance q c
    let remaining ← batch p depth allowance qs cs
    return ⟨first.val :: remaining.val, .cons first.property remaining.property⟩
  | _, _ => none

/-- Every licensed batch has one finite recipe and a common allowance.
Repeating an input does not combine its coordinates or their choices. -/
theorem batch_eventually {p : Policy} {queries : List Query} {out : List (Sum Atom Frame)}
    (source : List.Forall₂ (Outcome p) queries out) :
    ∃ choices readDepth work, ∀ depth allowance, readDepth ≤ depth → work ≤ allowance →
      ∃ seen, batch p depth allowance queries choices = some seen ∧ seen.val = out := by
  induction source with
  | nil => exact ⟨[], 0, 0, fun _ _ _ _ => ⟨_, rfl, rfl⟩⟩
  | cons first _ ih =>
    obtain ⟨choice, d, b, ready⟩ := select_eventually first
    obtain ⟨rest, e, c, tailReady⟩ := ih
    refine ⟨choice :: rest, max d e, max b c, fun depth allowance reads work => ?_⟩
    obtain ⟨head, picked, same⟩ := ready depth allowance (Nat.le_trans (Nat.le_max_left ..) reads)
      (Nat.le_trans (Nat.le_max_left ..) work)
    obtain ⟨tail, followed, remaining⟩ := tailReady depth allowance (Nat.le_trans (Nat.le_max_right ..) reads)
      (Nat.le_trans (Nat.le_max_right ..) work)
    simp only [batch, picked, followed, bind, Option.bind_some]
    exact ⟨_, rfl, congrArg₂ List.cons same remaining⟩

def inferred (p : Policy) (before : Frame) (expected : Atom) (actuals : List Atom) (depth allowance : Nat)
    (choices : List (Option Bindings)) :
    Option { replies : List (Sum Atom Frame) // List.Forall₂ (TypeCheckRel p expected before) actuals replies } :=
  (batch p depth allowance (actuals.map fun a => ⟨before, expected, a⟩) choices).map
    (fun seen => ⟨seen.val, (List.forall₂_map_left_iff (R := Outcome p)
      (f := fun a => ⟨before, expected, a⟩)).mp seen.property⟩)

def returned (p : Policy) (expected actual : Atom) (frames : List Frame) (depth allowance : Nat)
    (choices : List (Option Bindings)) :
    Option { replies : List (Sum Atom Frame) // List.Forall₂ (fun before => TypeCheckRel p expected before actual) frames replies } :=
  (batch p depth allowance (frames.map fun before => ⟨before, expected, actual⟩) choices).map
    (fun seen => ⟨seen.val, (List.forall₂_map_left_iff (R := Outcome p)
      (f := fun before => ⟨before, expected, actual⟩)).mp seen.property⟩)

theorem inferred_eventually {p : Policy} {before : Frame} {expected : Atom} {actuals : List Atom}
    {out : List (Sum Atom Frame)} (source : List.Forall₂ (TypeCheckRel p expected before) actuals out) :
    ∃ choices readDepth work, ∀ depth allowance, readDepth ≤ depth → work ≤ allowance →
      ∃ seen, inferred p before expected actuals depth allowance choices = some seen ∧ seen.val = out := by
  have checks : List.Forall₂ (Outcome p) (actuals.map fun a => ⟨before, expected, a⟩) out :=
    (List.forall₂_map_left_iff (R := Outcome p) (f := fun a => ⟨before, expected, a⟩)).mpr source
  obtain ⟨recipe, d, b, ready⟩ := batch_eventually checks
  refine ⟨recipe, d, b, fun depth allowance reads work => ?_⟩
  obtain ⟨_, picked, same⟩ := ready depth allowance reads work
  simp only [inferred, picked, Option.map_some]
  exact ⟨_, rfl, same⟩

theorem returned_eventually {p : Policy} {expected actual : Atom} {frames : List Frame}
    {out : List (Sum Atom Frame)} (source : List.Forall₂ (fun before => TypeCheckRel p expected before actual) frames out) :
    ∃ choices readDepth work, ∀ depth allowance, readDepth ≤ depth → work ≤ allowance →
      ∃ seen, returned p expected actual frames depth allowance choices = some seen ∧ seen.val = out := by
  have checks : List.Forall₂ (Outcome p) (frames.map fun before => ⟨before, expected, actual⟩) out :=
    (List.forall₂_map_left_iff (R := Outcome p) (f := fun before => ⟨before, expected, actual⟩)).mpr source
  obtain ⟨recipe, d, b, ready⟩ := batch_eventually checks
  refine ⟨recipe, d, b, fun depth allowance reads work => ?_⟩
  obtain ⟨_, picked, same⟩ := ready depth allowance reads work
  simp only [returned, picked, Option.map_some]
  exact ⟨_, rfl, same⟩

end Mettapedia.Languages.MeTTa.HE.CheckedTypeReplay
