module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationOrbitPort
public import Mettapedia.Languages.MeTTa.HE.CheckedPrimitiveUnify

/-! Select the raw binding records of a checked equation frontier. The
stored occurrences, chosen fresh instances and order are not inputs of
this selection. All remain exactly those of the base batch. A selected
record keeps HE's form: none of its values is a bare variable. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationRecordSelection

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open Spec.Eval.Steps (EquationWork EquationRowResultsRel EquationFrontierRel UnifyCandidateRel HEMergeRel)
open Spec.Match.SolutionTheory (HEAssignmentsNonVariable)
open EquationOrbitCatalogue (WorkAgrees)
open HEInvocationEntry (Input Mode)
open HECheckedLookupPort (Batch)
open CheckedAnnotatedUnification (frontier_candidate)

/-- A work item with the occurrence of `before` and a record that agrees with its record and keeps
HE's form. -/
structure Reselected (before after : EquationWork) : Prop where
  agrees : WorkAgrees before after
  nonVariable : HEAssignmentsNonVariable after.bindings

private theorem change_output {matched incoming before after : Bindings}
    (source : HEMergeRel matched incoming before) (same : BindingSourceAgreement before after)
    (shape : HEAssignmentsNonVariable after) :
    HEMergeRel matched incoming after := by
  obtain ⟨valuation, model⟩ := source.model
  exact ⟨⟨same.symm.trans source.logical.1, valuation, (same.solutions valuation).mp model⟩, shape⟩

private theorem replace_work {before after : EquationWork} (same : WorkAgrees before after) :
    {before with bindings := after.bindings} = after := by
  rcases before with ⟨_, _, _, _, _, _⟩
  rcases after with ⟨_, _, _, _, _, _⟩
  rcases same with ⟨rfl, rfl, rfl, rfl, rfl, _⟩
  rfl

theorem relates_update (work : EquationWork) (record : Bindings)
    (same : BindingSourceAgreement work.bindings record) : WorkAgrees work {work with bindings := record} :=
  ⟨rfl, rfl, rfl, rfl, rfl, same⟩

private theorem row {live : List Atom} {query stored : Atom} {incoming : Bindings} {pos : Nat}
    {before after : List EquationWork}
    (source : EquationRowResultsRel live query incoming pos stored before)
    (same : List.Forall₂ Reselected before after) :
    EquationRowResultsRel live query incoming pos stored after := by
  cases source with
  | irrelevant _ excluded =>
    cases same
    exact .irrelevant _ _ excluded
  | miss _ _ _ _ fresh denied =>
    cases same
    exact .miss _ _ _ _ _ fresh denied
  | hit left right pattern body matched output fresh found merged =>
    cases same with
    | cons unchanged suffix =>
      cases suffix
      rw [← replace_work unchanged.agrees]
      exact .hit pos left right pattern body matched _ fresh found
        (change_output merged unchanged.agrees.bindings unchanged.nonVariable)

private theorem split_related {A B : Type} {R : A → B → Prop}
    {front tail : List A} {whole : List B} (same : List.Forall₂ R (front ++ tail) whole) :
    ∃ first rest, whole = first ++ rest ∧ List.Forall₂ R front first ∧ List.Forall₂ R tail rest := by
  induction front generalizing whole with
  | nil => exact ⟨[], whole, rfl, .nil, same⟩
  | cons head suffix ih =>
    cases same with
    | cons matched cont =>
      obtain ⟨first, rest, rfl, kept, tail⟩ := ih cont
      exact ⟨_ :: first, rest, rfl, .cons matched kept, tail⟩

private theorem partition {live : List Atom} {query : Atom} {incoming : Bindings}
    {stored : List (Atom × Nat)} {blocks : List (List EquationWork)} {after : List EquationWork}
    (source : List.Forall₂ (fun (entry : Atom × Nat) work =>
      EquationRowResultsRel live query incoming entry.2 entry.1 work) stored blocks)
    (same : List.Forall₂ Reselected blocks.flatten after) :
    ∃ result, after = result.flatten ∧ List.Forall₂ (fun (entry : Atom × Nat) work =>
      EquationRowResultsRel live query incoming entry.2 entry.1 work) stored result := by
  induction source generalizing after with
  | nil =>
    cases same
    exact ⟨[], rfl, .nil⟩
  | cons derived rest ih =>
    obtain ⟨first, tail, rfl, here, later⟩ := split_related same
    obtain ⟨complete, rfl, proof⟩ := ih later
    exact ⟨first :: complete, rfl, .cons (row derived here) proof⟩

theorem frontier {space : Space} {live : List Atom} {query : Atom} {incoming : Bindings}
    {before after : List EquationWork}
    (source : EquationFrontierRel space live query incoming before)
    (same : List.Forall₂ Reselected before after) :
    EquationFrontierRel space live query incoming after := by
  cases source with
  | completed source =>
    obtain ⟨result, rfl, checked⟩ := partition source same
    exact .completed checked

/-- A selected record holds no bare variable as a value. -/
theorem selected_shape {p : Policy} {before : Frame} {target pattern : Entry.Value}
    {record : Bindings} (checked : CheckedPrimitiveUnify.Selected p before target pattern record) :
    HEAssignmentsNonVariable record := by
  obtain ⟨_, _, merged⟩ := checked.source
  exact checked.exactRecord ▸ merged.nonVariable

def selectAll (p : Policy) (input : Input) (allowance : Nat)
    {mode : Mode} {space : Space} (base : Batch space input mode) :
    (work : List EquationWork) → (∀ entry ∈ work, entry ∈ base.val) →
    List Bindings → Option {out : List EquationWork // List.Forall₂ Reselected work out}
  | [], _, [] => some ⟨[], .nil⟩
  | first :: rest, fromBase, record :: remaining => do
    let checked ← CheckedPrimitiveUnify.select p input.frame input.value (Entry.Value.ofAtom first.pattern) record allowance
    let continued ← selectAll p input allowance base rest
      (fun entry found => fromBase entry (List.mem_cons_of_mem _ found)) remaining
    let before := frontier_candidate base.property (fromBase first List.mem_cons_self)
    return ⟨{first with bindings := record} :: continued.val, .cons
      ⟨relates_update first record
        (checked.exactRecord ▸ CheckedPrimitiveUnify.candidates_agree before checked.source),
        selected_shape checked⟩
      continued.property⟩
  | _, _, _ => none

def select (p : Policy) (input : Input) {mode : Mode} {space : Space}
    (base : Batch space input mode) (records : List Bindings) (allowance : Nat) :
    Option (Batch space input mode) :=
  (selectAll p input allowance base base.val (fun _ h => h) records).map fun picked =>
    ⟨picked.val, frontier base.property picked.property⟩

theorem select_sound {p : Policy} {input : Input} {mode : Mode} {space : Space}
    {base after : Batch space input mode} {records : List Bindings} {allowance : Nat}
    (computed : select p input base records allowance = some after) :
    List.Forall₂ WorkAgrees base.val after.val := by
  obtain ⟨picked, _, rfl⟩ := Option.map_eq_some_iff.mp computed
  exact picked.property.imp fun _ _ same => same.agrees

private theorem selectAll_eventually (p : Policy) (input : Input) {mode : Mode} {space : Space}
    (base : Batch space input mode) {before after : List EquationWork} (fromBase : ∀ job ∈ before, job ∈ base.val)
    (same : List.Forall₂ Reselected before after) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ accepted,
      selectAll p input allowance base before fromBase (after.map EquationWork.bindings) = some accepted ∧
        accepted.val = after := by
  induction same with
  | nil => exact ⟨0, fun _ _ => ⟨_, rfl, rfl⟩⟩
  | @cons first second rest remaining paired tail ih =>
    obtain ⟨matched, chosen, combined⟩ := frontier_candidate base.property (fromBase first List.mem_cons_self)
    have licensed : UnifyCandidateRel input.value.erase (Entry.Value.ofAtom first.pattern).erase
        input.frame.bindings second.bindings :=
      ⟨matched, chosen, change_output combined paired.agrees.bindings paired.nonVariable⟩
    obtain ⟨headFuel, headReady⟩ := CheckedPrimitiveUnify.select_record_eventually p licensed
    obtain ⟨restFuel, restReady⟩ := ih (fun job member => fromBase job (List.mem_cons_of_mem _ member))
    refine ⟨max headFuel restFuel, fun allowance enough => ?_⟩
    obtain ⟨head, headMatch⟩ := headReady allowance ((Nat.le_max_left ..).trans enough)
    obtain ⟨tail, tailMatch, positions⟩ := restReady allowance ((Nat.le_max_right ..).trans enough)
    simp only [List.map_cons, selectAll, headMatch, tailMatch, Bind.bind, Option.bind, pure]
    exact ⟨_, rfl, congrArg₂ List.cons (replace_work paired.agrees) positions⟩

/-- Every exact raw presentation in HE's form of the chosen fresh
instances can be selected at sufficient fuel. The proof quantifies over
the whole occurrence list, without separating the fresh choices of each
hit. -/
theorem select_eventually (p : Policy) (input : Input) {mode : Mode} {space : Space}
    (base : Batch space input mode) {after : List EquationWork} (same : List.Forall₂ Reselected base.val after) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ accepted,
      select p input base (after.map EquationWork.bindings) allowance = some accepted ∧ accepted.val = after := by
  obtain ⟨lower, ready⟩ := selectAll_eventually p input base (fun _ h => h) same
  refine ⟨lower, fun allowance enough => ?_⟩
  obtain ⟨selected, found, record⟩ := ready allowance enough
  simp only [select, found, Option.map_some]
  exact ⟨_, rfl, record⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationRecordSelection
