module

public import Mettapedia.Languages.MeTTa.HE.CheckedAnnotatedDecision
public import Mettapedia.Languages.MeTTa.HE.CheckedRawRecord
public import Mettapedia.Languages.MeTTa.HE.QueryBindingProjection

/-!
# A checked primitive unification

Run annotated unification once in the caller's frame. On success, an ordinary
structural match supplies a record of the new constraints, including any
reflexive aliases. The record joins the caller's in HE's form: a variable value
becomes an equality.
Running out of allowance in either operation supplies no branch.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.CheckedPrimitiveUnify

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed Spec.Eval.Steps
open Spec.Type.RuntimeRefinement (TypeBindingSatisfied applyTypeValuation)
open Spec.Type.Presentation.TypeSubst (typeVars)
open Spec.Type.Presentation.Theory (presentedValuation normal_presentedValuation_satisfied)
open Spec.Bindings.ScopeObservation (LogicalMergeRel mem_specBindingVars_append specBindingVars)
open Spec.Bindings.ScopeObservation.ModelTransport
open Spec.Match.SolutionTheory (encodeModelAtom HEAtomEquationSatisfied matchRel_solution_iff)
open QueryBindingProjection.SourceSupport (match_support)

inductive Decision (p : Policy) (before : Frame) (target pattern : Entry.Value) where
  | matched (after : Frame) (candidate : UnifyCandidateRel target.erase pattern.erase before.bindings after.bindings)
      (annotated : Entry.Value.UnifyRel p.rebuilding before.environment target pattern after.environment)
  | missed (negative : UnifyNoMatchRel target.erase pattern.erase before.bindings)

private theorem record_theory {target pattern : Atom} {record : Bindings} {allowance : Nat}
    (selected : record ∈ matchAtoms target pattern allowance) (valuation : String → Atom) :
    TypeBindingSatisfied valuation record ↔ applyTypeValuation valuation target = applyTypeValuation valuation pattern := by
  rw [specTypeBindingSatisfied_iff_heBindingSatisfied_translated, BindingComposition.matchAtoms_solution_iff selected]
  change HEAtomEquationSatisfied (fun name => encodeModelAtom (valuation name)) target pattern ↔ _
  rw [HEAtomEquationSatisfied, ← encodeModelAtom_applyTypeValuation, ← encodeModelAtom_applyTypeValuation,
    Spec.Match.SolutionTheory.encodeModelAtom_injective.eq_iff]

def renew (p : Policy) (before : Frame) (target pattern : Entry.Value) (output : Entry.Value.Environment)
    (annotated : Entry.Value.UnifyRel p.rebuilding before.environment target pattern output)
    (record : Bindings) {allowance : Nat} (selected : record ∈ matchAtoms target.erase pattern.erase allowance) :
    Decision p before target pattern :=
  let combined : Bindings := Spec.Type.Presentation.BindingTheory.aliasConstraints
    ⟨record.assignments ++ before.bindings.assignments, record.equalities ++ before.bindings.equalities⟩
  have candidate : UnifyCandidateRel target.erase pattern.erase before.bindings combined := by
    let model := presentedValuation (Entry.Value.eraseEnvironment output)
    have oldAndNew := (annotated.solutions before.certified.normal model).mp
      (normal_presentedValuation_satisfied (annotated.output_normal before.certified.normal))
    have equation : HEAtomEquationSatisfied (fun name => encodeModelAtom (model name)) target.erase pattern.erase := by
      rw [HEAtomEquationSatisfied, ← encodeModelAtom_applyTypeValuation, ← encodeModelAtom_applyTypeValuation,
        oldAndNew.2]
    obtain ⟨matched, source, _⟩ := Spec.Match.Completeness.exists_specMatch_of_solution equation
    have exactRecord : BindingSourceAgreement record matched := by
      constructor
      · intro valuation
        rw [specTypeBindingSatisfied_iff_heBindingSatisfied_translated valuation record,
          specTypeBindingSatisfied_iff_heBindingSatisfied_translated valuation matched,
          BindingComposition.matchAtoms_solution_iff selected, matchRel_solution_iff source]
        rfl
      · intro name
        rw [FreshPrivateMerge.match_support_iff selected name, match_support source name]
    have common := LogicalMergeRel.append_of_common_model
      ⟨model, (record_theory selected model).mpr oldAndNew.2, (before.certified.theory model).mp oldAndNew.1⟩
    have logical := (LogicalMergeRel.congr_inputs exactRecord (.refl before.bindings)).mp common
    obtain ⟨valuation, satisfied⟩ := logical.2
    exact ⟨matched, source, ⟨⟨(HEMergeRel.alias_agreement _).trans logical.1, valuation,
        (Spec.Type.Presentation.BindingTheory.aliasConstraints_models _ valuation).mpr satisfied⟩,
      HEMergeRel.alias_nonVariable _⟩⟩
  .matched ⟨combined, output, annotated.certifies before.certified candidate⟩ candidate annotated

def check (p : Policy) (before : Frame) (target pattern : Entry.Value) (allowance : Nat) :
    Option (Decision p before target pattern) :=
  match CheckedAnnotatedDecision.check p.rebuilding allowance before.environment target pattern with
  | .deferred => none
  | .conflict blocked => some (.missed fun _ candidate => by
    obtain ⟨output, proof, _⟩ := Entry.Value.UnifyRel.of_source_candidate (policy := p.rebuilding) before.certified candidate
    exact blocked output proof)
  | .solved output annotated =>
    match selected : (matchAtoms target.erase pattern.erase allowance).head? with
    | none => none
    | some record => some (renew p before target pattern output annotated record (List.mem_of_head? selected))

private theorem annotated_has_candidate {p : Policy} {before : Frame} {target pattern : Entry.Value}
    {output : Entry.Value.Environment}
    (annotated : Entry.Value.UnifyRel p.rebuilding before.environment target pattern output) :
    ∃ record, UnifyCandidateRel target.erase pattern.erase before.bindings record := by
  let model := presentedValuation (Entry.Value.eraseEnvironment output)
  have conditions := (annotated.solutions before.certified.normal model).mp
    (normal_presentedValuation_satisfied (annotated.output_normal before.certified.normal))
  have equation : HEAtomEquationSatisfied (fun name => encodeModelAtom (model name)) target.erase pattern.erase := by
    rw [HEAtomEquationSatisfied, ← encodeModelAtom_applyTypeValuation, ← encodeModelAtom_applyTypeValuation,
      conditions.2]
  obtain ⟨matched, source, valid⟩ := Spec.Match.Completeness.exists_specMatch_of_solution equation
  obtain ⟨output, merged⟩ := (HEMergeRel.exists_iff_common_model matched before.bindings).mpr
    ⟨model, (specTypeBindingSatisfied_iff_heBindingSatisfied_translated model matched).mpr valid,
      (before.certified.theory model).mp conditions.1⟩
  exact ⟨output, matched, source, merged⟩

/-- A source no-match verdict reaches the negative branch, rather than
being inferred from exhaustion of the principal raw search. -/
theorem check_missed_eventually (p : Policy) (before : Frame) (target pattern : Entry.Value)
    (absent : UnifyNoMatchRel target.erase pattern.erase before.bindings) :
    ∃ lower, ∀ allowance, lower ≤ allowance → check p before target pattern allowance = some (.missed absent) := by
  obtain ⟨lower, ready⟩ := CheckedAnnotatedDecision.check_eventually p.rebuilding before.environment target pattern
    before.certified.normal
  refine ⟨lower, fun allowance enough => ?_⟩
  cases checked : CheckedAnnotatedDecision.check p.rebuilding allowance before.environment target pattern with
  | deferred => exact (ready allowance enough checked).elim
  | conflict blocked => simp only [check, checked]
  | solved _ annotated =>
    obtain ⟨record, allowed⟩ := annotated_has_candidate (p := p) (before := before) annotated
    exact (absent record allowed).elim

theorem candidates_agree {target pattern : Atom} {before left right : Bindings}
    (first : UnifyCandidateRel target pattern before left) (second : UnifyCandidateRel target pattern before right) :
    BindingSourceAgreement left right := by
  constructor
  · intro valuation
    rw [first.solutions, second.solutions]
  · intro name
    obtain ⟨_, found, merged⟩ := first
    obtain ⟨_, other, further⟩ := second
    rw [merged.support, further.support, match_support found, match_support other]

theorem reached_agree {p : Policy} {before first second : Frame} {target pattern : Entry.Value}
    (found : UnifyCandidateRel target.erase pattern.erase before.bindings first.bindings)
    (other : UnifyCandidateRel target.erase pattern.erase before.bindings second.bindings)
    (annotated : Entry.Value.UnifyRel p.rebuilding before.environment target pattern first.environment)
    (further : Entry.Value.UnifyRel p.rebuilding before.environment target pattern second.environment) :
    first.environment = second.environment ∧ BindingSourceAgreement first.bindings second.bindings :=
  ⟨CheckedAnnotatedUnification.environment_unique annotated further, candidates_agree found other⟩

/-! A selective lane for exact raw outcomes. The ordinary matcher need
not construct a principal raw record here: the annotated solution and
the operands determine the theory and name support independently. -/

def resultSupport (before : Frame) (target pattern : Entry.Value) : List String :=
  specBindingVars before.bindings ++ typeVars target.erase ++ typeVars pattern.erase

theorem candidate_support {before : Frame} {target pattern : Entry.Value} {record : Bindings}
    (source : UnifyCandidateRel target.erase pattern.erase before.bindings record) :
    ∀ name, name ∈ specBindingVars record ↔ name ∈ resultSupport before target pattern := by
  intro name
  obtain ⟨_, matched, merged⟩ := source
  simp only [merged.support, match_support matched, resultSupport, List.mem_append]
  tauto

/-- A record keeps HE's form when none of its values is a bare variable. -/
def heForm (record : Bindings) : Bool :=
  record.assignments.all fun entry => !Spec.Match.Merge.isVariableB entry.2

theorem heForm_sound {record : Bindings} (checked : heForm record = true) :
    Spec.Match.SolutionTheory.HEAssignmentsNonVariable record := by
  intro key target stored
  have value := List.all_eq_true.mp checked (key, .var target) stored
  simp [Spec.Match.Merge.isVariableB] at value

theorem heForm_complete {record : Bindings}
    (shape : Spec.Match.SolutionTheory.HEAssignmentsNonVariable record) : heForm record = true := by
  apply List.all_eq_true.mpr
  rintro ⟨key, value⟩ stored
  cases value with
  | var target => exact (shape key target stored).elim
  | symbol _ => rfl
  | grounded _ => rfl
  | expression _ => rfl

theorem source_of_checked {p : Policy} {before after : Frame} {target pattern : Entry.Value}
    (annotated : Entry.Value.UnifyRel p.rebuilding before.environment target pattern after.environment)
    (support : ∀ name, name ∈ specBindingVars after.bindings ↔ name ∈ resultSupport before target pattern)
    (shape : Spec.Match.SolutionTheory.HEAssignmentsNonVariable after.bindings) :
    UnifyCandidateRel target.erase pattern.erase before.bindings after.bindings := by
  obtain ⟨model, satisfies⟩ := after.certified.satisfiable
  have shared := (annotated.solutions before.certified.normal model).mp ((after.certified.theory model).mpr satisfies)
  have equation : HEAtomEquationSatisfied (fun name => encodeModelAtom (model name)) target.erase pattern.erase := by
    rw [HEAtomEquationSatisfied, ← encodeModelAtom_applyTypeValuation, ← encodeModelAtom_applyTypeValuation, shared.2]
  obtain ⟨record, matched, _⟩ := Spec.Match.Completeness.exists_specMatch_of_solution equation
  refine ⟨record, matched, ⟨⟨⟨?_, ?_⟩, model, satisfies⟩, shape⟩⟩
  · intro valuation
    rw [← after.certified.theory valuation, annotated.solutions before.certified.normal valuation,
      before.certified.theory valuation, Spec.Bindings.ScopeObservation.bindingSatisfied_append_iff]
    have same : TypeBindingSatisfied valuation record ↔
        applyTypeValuation valuation target.erase = applyTypeValuation valuation pattern.erase := by
      rw [specTypeBindingSatisfied_iff_heBindingSatisfied_translated, matchRel_solution_iff matched]
      change HEAtomEquationSatisfied (fun name => encodeModelAtom (valuation name)) target.erase pattern.erase ↔ _
      rw [HEAtomEquationSatisfied, ← encodeModelAtom_applyTypeValuation, ← encodeModelAtom_applyTypeValuation,
        Spec.Match.SolutionTheory.encodeModelAtom_injective.eq_iff]
    rw [same, and_comm]
  · intro name
    rw [support name, mem_specBindingVars_append, match_support matched]
    simp only [resultSupport, List.mem_append]
    tauto

structure Selected (p : Policy) (before : Frame) (target pattern : Entry.Value) (record : Bindings) where
  reached : Frame
  exactRecord : reached.bindings = record
  source : UnifyCandidateRel target.erase pattern.erase before.bindings reached.bindings
  annotated : Entry.Value.UnifyRel p.rebuilding before.environment target pattern reached.environment

def select (p : Policy) (before : Frame) (target pattern : Entry.Value) (record : Bindings) (allowance : Nat) :
    Option (Selected p before target pattern record) := do
  let solved ← (CheckedAnnotatedUnification.solve p.rebuilding allowance before.environment target pattern).attach
  let actual := CheckedAnnotatedUnification.solve_sound p.rebuilding allowance solved.property
  let normal := actual.output_normal before.certified.normal
  let checked ← CheckedRawRecord.checkAgainst (Entry.Value.eraseEnvironment solved.val) normal
    (resultSupport before target pattern) record allowance
  if shape : heForm record = true then
    let reached : Frame := ⟨record, solved.val, checked.down.certified⟩
    return ⟨reached, rfl, source_of_checked actual checked.down.support (heForm_sound shape), actual⟩
  else
    none

/-- Every finite source result can be selected with its exact raw
bindings and annotated values, not just up to agreement of models. -/
theorem select_eventually {p : Policy} {before after : Frame} {target pattern : Entry.Value}
    (licensed : UnifyCandidateRel target.erase pattern.erase before.bindings after.bindings)
    (annotated : Entry.Value.UnifyRel p.rebuilding before.environment target pattern after.environment) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ accepted,
      select p before target pattern after.bindings allowance = some accepted ∧ accepted.reached = after := by
  obtain ⟨solveFuel, solved⟩ := CheckedAnnotatedUnification.solve_eventually p.rebuilding annotated
  obtain ⟨checkFuel, checked⟩ := CheckedRawRecord.checkAgainst_eventually
    (Entry.Value.eraseEnvironment after.environment) after.certified.normal
    (resultSupport before target pattern) after.bindings ⟨after.certified, candidate_support licensed⟩
  refine ⟨max solveFuel checkFuel, fun allowance enough => ?_⟩
  obtain ⟨checkResult, checkedAt⟩ := checked allowance ((Nat.le_max_right ..).trans enough)
  unfold select
  rw [Option.attach_eq_some _ ⟨after.environment, solved allowance ((Nat.le_max_left ..).trans enough)⟩]
  dsimp only [Bind.bind, Option.bind]
  rw [checkedAt]
  have shape : heForm after.bindings = true := by
    obtain ⟨_, _, merged⟩ := licensed
    exact heForm_complete merged.nonVariable
  simp only [shape, dite_true]
  exact ⟨_, rfl, by cases after; rfl⟩

theorem select_record_eventually (p : Policy) {before : Frame} {target pattern : Entry.Value} {record : Bindings}
    (licensed : UnifyCandidateRel target.erase pattern.erase before.bindings record) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ accepted, select p before target pattern record allowance = some accepted := by
  obtain ⟨environment, annotated, certified⟩ :=
    Entry.Value.UnifyRel.of_source_candidate (policy := p.rebuilding) before.certified licensed
  let frame : Frame := ⟨record, environment, certified⟩
  obtain ⟨lower, reached⟩ := select_eventually (after := frame) licensed annotated
  refine ⟨lower, fun allowance enough => ?_⟩
  obtain ⟨chosen, executed, _⟩ := reached allowance enough
  exact ⟨chosen, executed⟩

end Mettapedia.Languages.MeTTa.HE.CheckedPrimitiveUnify
