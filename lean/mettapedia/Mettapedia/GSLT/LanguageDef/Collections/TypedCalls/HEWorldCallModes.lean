module

public import Mettapedia.Languages.MeTTa.HE.ArgumentAdmission

/-!
# Modes and early returns in stateful HE calls

Use the existing entry classifier and the completed source judgments:
delivery reads the retained value, casts use the ordered type service, and
only interpretation enters an expression's recursive call alternatives.
An empty completed equation frontier is not an expression return to evaluate
again. An argument's newly produced error stops only its own continuation.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEWorldCallModes

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed Spec.Type Spec.Type.Presentation
open Spec.Eval.Steps (EquationFrontierRel)

variable {Context World : Type}

abbrev Enters (policy : Policy) (frame : Frame) (value : Entry.Value) (expected : Atom)
    (mode : Entry.Action) : Prop :=
  Entry.Rel policy.reentry (frame.read policy value).status (frame.read policy value).erase expected mode

theorem kept_exact {env : WorldEnvironment Context World} {label : Context}
    {before after : World} {policy : Policy} {live : List Atom} {scope : List String}
    {planning : Option (CallPlanner Context World)}
    {value : Entry.Value} {frame : Frame} {expected : Atom} {results : List Result}
    (kept : Enters policy frame value expected .deliver) :
    Stateful.AtomRel env label before live scope value expected frame results after (policy := policy) (planning := planning) ↔
      results = [(frame.read policy value, frame)] ∧ after = before := by
  constructor
  · intro run
    cases run with
    | delivered => exact ⟨rfl, rfl⟩
    | cast entry => cases Entry.functional kept entry
    | plannedCast entry => cases Entry.functional kept entry
    | tuple entry => cases Entry.functional kept entry
    | function entry => cases Entry.functional kept entry
    | fallback entry => cases Entry.functional kept entry
    | selectionFailed entry => cases Entry.functional kept entry
    | planned entry => cases Entry.functional kept entry
  · rintro ⟨rfl, rfl⟩
    exact .delivered kept

def CastEvidence (env : WorldEnvironment Context World) (label : Context) (before : World)
    (policy : Policy) (live : List Atom) (scope : List String) (value : Entry.Value)
    (frame : Frame) (expected : Atom) (results : List Result) : Prop :=
  let observed := frame.read policy value
  let space := env.view before label
  let query := env.lookup (invocationTypeScope scope live observed.erase expected frame.bindings) space
  ∃ raw, TypeCastBatchRel space observed.erase expected frame.bindings raw
      (lookup := query) (matching := policy.matching.Rel) ∧
    List.Forall₂ (CastResultRel policy query frame observed expected) raw results

/-- A cast can renew a binding frame or report a mismatch, but it cannot
reduce an expression body or mutate the world. -/
theorem cast_exact {env : WorldEnvironment Context World} {label : Context}
    {before after : World} {policy : Policy} {live : List Atom} {scope : List String}
    {value : Entry.Value} {frame : Frame} {expected : Atom} {results : List Result}
    (casts : Enters policy frame value expected .cast) :
    Stateful.AtomRel env label before live scope value expected frame results after (policy := policy) ↔
      after = before ∧ CastEvidence env label before policy live scope value frame expected results := by
  constructor
  · intro run
    cases run with
    | delivered entry => cases Entry.functional casts entry
    | cast _ checks represented => exact ⟨rfl, _, checks, represented⟩
    | tuple entry => cases Entry.functional casts entry
    | function entry => cases Entry.functional casts entry
    | fallback entry => cases Entry.functional casts entry
    | selectionFailed entry => cases Entry.functional casts entry
  · rintro ⟨rfl, _, checks, represented⟩
    exact .cast casts checks represented

/-- In the planned profile a value cast has exactly the supplied cast
verdict. The complete-batch rule is not another possible derivation. -/
theorem planned_cast_exact {env : WorldEnvironment Context World} {label : Context}
    {before after : World} {policy : Policy} {live : List Atom} {scope : List String}
    {planner : CallPlanner Context World} {value : Entry.Value} {frame : Frame}
    {expected : Atom} {results : List Result}
    (casts : Enters policy frame value expected .cast) :
    Stateful.AtomRel env label before live scope value expected frame results after
        (policy := policy) (planning := some planner) ↔
      env.Casts planner label policy ⟨live, scope, frame.read policy value, expected, frame⟩ before results after := by
  constructor
  · intro evaluated
    cases evaluated with
    | delivered entry => cases Entry.functional casts entry
    | planned entry => cases Entry.functional casts entry
    | plannedCast _ checked => exact checked
  · exact Stateful.AtomRel.plannedCast casts

/-- In a completed argument check, the written parameter and argument
lists have the same length; there is no implicit truncation by zip. -/
theorem admission_lengths {checkOperand : ArgumentAdmission} {space : Space}
    {lookup : TypeLookupRel} {policy : Policy} {expression : Atom} {position : Nat}
    {arguments parameters : List Atom} {before after : List Frame} {errors : List Atom}
    (checked : AdmissionArgumentsRel checkOperand space lookup policy expression position
      arguments parameters before after errors) : arguments.length = parameters.length := by
  induction checked with
  | nil => rfl
  | cons _ _ later => simp only [List.length_cons, later]

theorem wrong_arity_exact (checkOperand : ArgumentAdmission) (space : Space) (lookup : TypeLookupRel)
    (policy : Policy) (operator expected : Atom) (arguments : List Atom) (signature : SelectedTypePolicy)
    (frame : Frame) (arity : arguments.length ≠ signature.argumentTypes.length)
    (frames : List Frame) (errors : List Atom) :
    AdmissionApplicationRel checkOperand space lookup policy (.expression (operator :: arguments))
      expected signature frame frames errors ↔
      frames = [] ∧ errors = [mkError (.expression (operator :: arguments)) .incorrectNumberOfArguments] := by
  constructor
  · intro source
    cases source with
    | wrongArity => exact ⟨rfl, rfl⟩
    | checked shape operands _ =>
      have same := (List.cons.inj (Atom.expression.inj shape)).2
      exact (arity (same ▸ admission_lengths operands)).elim
  · rintro ⟨rfl, rfl⟩
    exact .wrongArity rfl arity

/-- Newly produced errors bypass all later argument evaluation, including
its possible world effects. The source records an unchanged error as data. -/
theorem newly_stopped_argument {env : WorldEnvironment Context World} {label : Context}
    {before after : World} {policy : Policy} {live : List Atom} {scope : List String}
    {planning : Option (CallPlanner Context World)}
    {request : ArgumentRequest} {rest : List ArgumentRequest}
    {frame : Frame} {raised : Result}
    (operand : Stateful.AtomRel env label before (argumentScope rest ++ live) scope request.1 request.2
      frame [raised] after (policy := policy) (planning := planning)) (stopped : ArgumentStopped request.1 raised) :
    Stateful.ArgumentsRel env label before live scope (request :: rest) frame [raised] after
      (policy := policy) (planning := planning) := .cons operand (.stopped stopped .nil)

theorem unchanged_argument_is_not_stopped (original : Entry.Value) (result : Result)
    (identical : result.1.erase = original.erase) : ¬ArgumentStopped original result :=
  fun stopped => stopped.2 identical

/-- An ordinary invocation with a completed empty frontier has no return
continuation to invoke. It gives back the reached call and its frame. -/
theorem unmatched_exact {env : WorldEnvironment Context World} {label : Context}
    {before after : World} {policy : Policy} {live : List Atom} {scope : List String}
    {planning : Option (CallPlanner Context World)}
    {value : Entry.Value} {frame : Frame} {expected : Atom} {results : List Result}
    (clean : ¬IsErrorRel value.erase) (ordinary : NonGroundedCallRel env.dispatch value.erase)
    (empty : EquationFrontierRel (env.view before label) (expected :: live) value.erase frame.bindings []) :
    Stateful.CallRel env label before live scope value expected frame results after (policy := policy) (planning := planning) ↔
      results = [(value, frame)] ∧ after = before := by
  constructor
  · intro call
    cases call with
    | error fault => exact (clean fault).elim
    | embedded _ _ embedded _ _ =>
      rw [ordinary.2] at embedded
      cases embedded
    | absent => exact ⟨rfl, rfl⟩
    | equations _ _ found nonempty _ =>
      have none := empty.empty_iff_no_candidate.mp rfl
      exact (nonempty (found.empty_iff_no_candidate.mpr none)).elim
    | groundedDone shape active => exact (ordinary.1 ⟨_, _, shape, active⟩).elim
    | groundedResume shape active => exact (ordinary.1 ⟨_, _, shape, active⟩).elim
  · rintro ⟨rfl, rfl⟩
    exact .absent clean ordinary empty

/-- A matched, non-refused ordinary reply checks its range at entry. When
that entry delivers (in particular a ready expression under reuse), the
read value retains all its expression marks. -/
theorem kept_return_exact {env : WorldEnvironment Context World} {label : Context}
    {before after : World} {policy : Policy} {live : List Atom} {scope : List String}
    {planning : Option (CallPlanner Context World)}
    {original value : Entry.Value} {frame : Frame} {expected : Atom} {results : List Result}
    (notRefused : value.erase ≠ Atom.notReducible) (notStopped : ¬IsEmptyOrErrorRel value.erase)
    (kept : Enters policy frame value expected .deliver) :
    Stateful.ReturnRel env label before live scope original expected value frame results after (policy := policy) (planning := planning) ↔
      results = [(frame.read policy value, frame)] ∧ after = before := by
  constructor
  · intro returned
    cases returned with
    | notReducible refusal => exact (notRefused refusal).elim
    | stopped stopped => exact (notStopped stopped).elim
    | evaluate _ _ evaluated => exact (kept_exact kept).mp evaluated
  · intro returned
    exact .evaluate notRefused notStopped ((kept_exact kept).mpr returned)

namespace Examples

def literal : Entry.Value := Entry.Value.ofAtom (mkError (.symbol "written") .incorrectNumberOfArguments)

theorem a_literal_error_is_data_but_a_new_error_stops :
    IsErrorRel literal.erase ∧ ¬ArgumentStopped literal (literal, Frame.empty) ∧
      ArgumentStopped (.symbol "written") (literal, Frame.empty) := by
  simp [ArgumentStopped, literal, IsEmptyOrErrorRel, IsErrorRel, Entry.Value.erase, Atom.empty, mkError, Atom.error]

def retained : Entry.Value := .expression .held [.symbol "measure"]

theorem retained_return_has_no_reentry (env : WorldEnvironment Context World) (label : Context)
    (world : World) (original : Entry.Value) :
    Stateful.ReturnRel env label world [] [] original (.symbol "Number") retained Frame.empty
      [(retained, Frame.empty)] world (policy := Policy.ready) := by
  have entry : Enters Policy.ready Frame.empty retained (.symbol "Number") .deliver := by
    have held : Entry.Rel .reuse .held (.expression [.symbol "measure"]) (.symbol "Number") .deliver :=
      .held (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty]) (by decide) rfl rfl
    simpa [Enters, Frame.read_empty, Policy.ready, retained, Entry.Value.status, Entry.Value.erase] using held
  apply (kept_return_exact (value := retained) (expected := .symbol "Number")
    (by simp [retained, Entry.Value.erase, Atom.notReducible])
    (by simp [retained, Entry.Value.erase, IsEmptyOrErrorRel, IsErrorRel, Atom.empty]) entry).mpr
  simp [Frame.read_empty]

def missed := Spec.Eval.Completed.Controls.typedInvocation

theorem absent_typed_invocation_ignores_the_return_demand (services : Minimal.Services)
    (demand : Atom) (live : List Atom) (scope : List String) :
    let space := Spec.Eval.Completed.Controls.typedInvocationSpace
    let dispatch := Spec.Eval.Completed.Controls.typedDispatch
    Stateful.CallRel (WorldEnvironment.readOnly services dispatch rawLookup) space () live scope
      missed demand Frame.empty [(missed, Frame.empty)] () (policy := Policy.ready) := by
  apply (unmatched_exact
    (by simp [missed, Spec.Eval.Completed.Controls.typedInvocation, Entry.Value.erase, IsErrorRel])
    (by simp [NonGroundedCallRel, Minimal.HostCall, WorldEnvironment.readOnly,
      Spec.Eval.Completed.Controls.typedDispatch, missed, Spec.Eval.Completed.Controls.typedInvocation,
      Entry.Value.erase, Minimal.embeddedInstruction])
    (Spec.Eval.Completed.Controls.typed_invocation_frontier _)).mpr
  exact ⟨rfl, rfl⟩

end Examples

#print axioms kept_exact
#print axioms cast_exact
#print axioms planned_cast_exact
#print axioms wrong_arity_exact
#print axioms newly_stopped_argument
#print axioms unmatched_exact
#print axioms kept_return_exact
#print axioms Examples.retained_return_has_no_reentry
#print axioms Examples.absent_typed_invocation_ignores_the_return_demand

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEWorldCallModes
