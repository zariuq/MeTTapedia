module

public import Mettapedia.Languages.MeTTa.HE.CheckedTypeChecks
public import Mettapedia.Languages.MeTTa.HE.CheckedTypeChoices
public import Mettapedia.Languages.MeTTa.HE.KindArgumentCode
public import Mettapedia.Languages.MeTTa.HE.FirstSuccessRecursiveStrategy
public import Mettapedia.Algorithms.ExhaustiveSearch

/-!
# Checked invocation selection

Select the first viable arrow using the checked contextual type operations.
Each operand visits every incoming frame occurrence. An inferred operand
visits its complete ordered type family, while a structurally admitted
operand issues no inferred-type query. A refusal is not an empty batch.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.CheckedInvocationSelection

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type Spec.Eval Spec.Eval.Completed
open Mettapedia.Algorithms.ExhaustiveSearch (Cover)

structure Lookup (judgment : TypeLookupRel) where
  query : ∀ bindings subject expected, Cover (judgment bindings subject expected)

def Lookup.literal (space : Space) : Lookup (rawTypeLookupRel space) where
  query _ subject _ :=
    let seen := CheckedCastBatch.literal_query space subject
    Cover.singleton (getAtomTypes space subject) seen (fun _ other => other.unique seen)

inductive Profile where
  | historical | kind

def Profile.admission : Profile → ArgumentAdmission
  | .historical => queriedArgument
  | .kind => KindArgumentAdmissionRel

def Profile.service : Profile → ArgumentService
  | .historical => .historical
  | .kind => kindArgumentService

abbrev Batch := List Frame × List Atom

/-- A type checker supplies a complete cover at each ordered read. The
selector itself does not need to assume that the cover is a singleton. -/
structure TypeBatches where
  inferred : ∀ (p : Policy) (before : Frame) (expected : Atom), Nat → (actuals : List Atom) →
    Option (Cover (List.Forall₂ (TypeCheckRel p expected before) actuals))
  returned : ∀ (p : Policy) (expected actual : Atom), Nat → (frames : List Frame) →
    Option (Cover (List.Forall₂ (fun before => TypeCheckRel p expected before actual) frames))

def asCover {A : Type*} {P : A → Prop} (answer : CheckedTypeChecks.Exact P) : Cover P :=
  Cover.singleton answer.result answer.sound answer.unique

def TypeBatches.singleton : TypeBatches where
  inferred p before expected allowance actuals := (CheckedTypeChecks.inferred p before expected allowance actuals).map asCover
  returned p expected actual allowance frames := (CheckedTypeChecks.returned p expected actual allowance frames).map asCover

def TypeBatches.alternatives : TypeBatches where
  inferred p before expected allowance actuals :=
    (TypeBatches.singleton.inferred p before expected allowance actuals).orElse (fun _ =>
      CheckedTypeChoices.inferred p before expected actuals allowance allowance)
  returned p expected actual allowance frames :=
    (TypeBatches.singleton.returned p expected actual allowance frames).orElse (fun _ =>
      CheckedTypeChoices.returned p expected actual frames allowance allowance)

def argumentErrors (expression formal : Atom) (position : Nat)
    (checks : List (Sum Atom Frame)) : List Atom :=
  (checkedFailures checks).map (fun actual => mkError expression (.badArgType position formal actual))

def inferredWith {rel : TypeLookupRel} (batches : TypeBatches) (space : Space) (lookup : Lookup rel) (p : Policy)
    (expression subject formal : Atom) (position : Nat) (before : Frame) (allowance : Nat) :
    Option (Cover (fun batch : Batch =>
      queriedArgument space rel p expression subject formal position before batch.1 batch.2)) := do
  let types := lookup.query before.bindings subject formal
  let covered ← types.bindChecked fun actuals => do
    let batch ← batches.inferred p before formal allowance actuals
    return batch.map (fun checks => (checkedFrames checks, argumentErrors expression formal position checks))
  return covered.transport fun batch => by
    constructor
    · rintro ⟨actuals, queried, checks, paired, rfl⟩
      simpa only [queriedArgument, argumentErrors, List.append_nil] using
        (ArgumentChecksRel.cons (space := space) (expression := expression) (position := position)
          queried paired ArgumentChecksRel.nil)
    · rcases batch with ⟨frames, errors⟩
      intro seen
      change ArgumentChecksRel space rel p expression subject formal position [before] frames errors at seen
      cases seen with
      | @cons _ _ actuals checks _ _ queried paired last =>
        cases last
        exact ⟨actuals, queried, checks, paired, by simp only [argumentErrors, List.append_nil]⟩

abbrev inferred {rel : TypeLookupRel} := @inferredWith rel .singleton

abbrev Operand (admit : ArgumentAdmission) (space : Space) (rel : TypeLookupRel)
    (p : Policy) (expression : Atom) :=
  ∀ (subject formal : Atom) (position : Nat) (before : Frame), Option
    (Cover (fun batch : Batch => admit space rel p expression subject formal position before batch.1 batch.2))

def operandWith {rel : TypeLookupRel} (batches : TypeBatches) (profile : Profile) (space : Space) (lookup : Lookup rel) (p : Policy)
    (expression : Atom) (allowance : Nat) : Operand profile.admission space rel p expression :=
  match profile with
  | .historical => fun subject formal position before =>
    inferredWith batches space lookup p expression subject formal position before allowance
  | .kind => fun subject formal position before =>
    let law := KindArgumentCode.admission_iff space rel p expression subject formal position before
    if held : KindArgumentCode.hold subject formal = true then
      some (Cover.singleton ([before], []) ((law _ _).mpr (by simp [held])) (fun other seen => by
        rcases other with ⟨frames, errors⟩
        have same : frames = [before] ∧ errors = [] := by simpa only [held, if_true] using (law _ _).mp seen
        exact Prod.ext same.1 same.2))
    else do
      let result ← inferredWith batches space lookup p expression subject formal position before allowance
      return result.transport (fun batch => by
        simpa only [held, Bool.false_eq_true, if_false, queriedArgument, Profile.admission] using (law batch.1 batch.2).symm)

abbrev operand {rel : TypeLookupRel} := @operandWith rel .singleton

def frames {admit : ArgumentAdmission} {space : Space} {rel : TypeLookupRel} {p : Policy}
    {expression : Atom} (one : Operand admit space rel p expression)
    (subject formal : Atom) (position : Nat) : (incoming : List Frame) → Option
      (Cover (fun batch : Batch =>
        AdmissionFramesRel admit space rel p expression subject formal position incoming batch.1 batch.2))
  | [] => some (Cover.singleton ([], []) .nil (fun other seen => by
    rcases other with ⟨xs, errors⟩; cases seen; rfl))
  | before :: rest => do
    let head ← one subject formal position before
    let checked ← head.bindChecked fun first => do
      let tail ← frames one subject formal position rest
      return tail.map (fun later => (first.1 ++ later.1, first.2 ++ later.2))
    return checked.transport (fun other => by
      constructor
      · rintro ⟨first, admitted, later, continued, rfl⟩
        exact .cons admitted continued
      · rcases other with ⟨xs, errors⟩
        intro seen
        cases seen with
        | @cons _ _ first last earlier later joined continued =>
          exact ⟨(first, earlier), joined, (last, later), continued, rfl⟩)

def arguments {admit : ArgumentAdmission} {space : Space} {rel : TypeLookupRel} {p : Policy}
    {expression : Atom} (one : Operand admit space rel p expression) :
    (actuals formals : List Atom) → (position : Nat) → (incoming : List Frame) → Option
      (Cover (fun batch : Batch =>
        AdmissionArgumentsRel admit space rel p expression position actuals formals incoming batch.1 batch.2))
  | [], [], _, incoming => some (Cover.singleton (incoming, []) .nil (fun other seen => by
    rcases other with ⟨xs, errors⟩; cases seen; rfl))
  | subject :: rest, formal :: later, position, incoming => do
    let head ← frames one subject formal position incoming
    let checked ← head.bindChecked fun first => do
      let tail ← arguments one rest later (position + 1) first.1
      return tail.map (fun suffix => (suffix.1, first.2 ++ suffix.2))
    return checked.transport (fun other => by
      constructor
      · rintro ⟨first, admitted, tail, continued, rfl⟩
        exact .cons admitted continued
      · rcases other with ⟨xs, errors⟩
        intro seen
        cases seen with
        | @cons _ _ _ _ _ _ next _ earlier later admitted continuing =>
          exact ⟨(next, earlier), admitted, (xs, later), continuing, rfl⟩)
  | _, _, _, _ => none

private theorem arguments_arity {admit : ArgumentAdmission} {space : Space} {rel : TypeLookupRel} {p : Policy}
    {expression : Atom} {position : Nat} {actuals formals : List Atom} {incoming outputs : List Frame}
    {errors : List Atom}
    (source : AdmissionArgumentsRel admit space rel p expression position actuals formals incoming outputs errors) :
    actuals.length = formals.length := by
  induction source with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

def returnErrors (expression expected : Atom) (checks : List (Sum Atom Frame)) : List Atom :=
  (checkedFailures checks).map (fun actual => mkError expression (.badType expected actual))

def applicationWith {admit : ArgumentAdmission} {space : Space} {rel : TypeLookupRel} (batches : TypeBatches) (p : Policy)
    (operator : Atom) (actuals : List Atom) (expected : Atom) (before : Frame)
    (one : Operand admit space rel p (.expression (operator :: actuals))) (allowance : Nat)
    (signature : SelectedTypePolicy) :
    Option (Cover (fun batch : Batch =>
      AdmissionApplicationRel admit space rel p (.expression (operator :: actuals)) expected signature before
        batch.1 batch.2)) :=
  if arity : actuals.length = signature.argumentTypes.length then do
    let reached ← arguments one actuals signature.argumentTypes 1 [before]
    let choices ← reached.bindChecked fun beforeReturn => do
      let returned ← batches.returned p expected signature.returnType allowance beforeReturn.1
      return returned.map (fun checks =>
        (checkedFrames checks, beforeReturn.2 ++ returnErrors (.expression (operator :: actuals)) expected checks))
    return choices.transport (fun other => by
      constructor
      · rintro ⟨first, argumentsChecked, returns, returnCheck, rfl⟩
        exact .checked rfl argumentsChecked returnCheck
      · rcases other with ⟨xs, errors⟩
        intro seen
        cases seen with
        | wrongArity shaped different =>
          cases (List.cons.inj (Atom.expression.inj shaped)).2
          exact (different arity).elim
        | @checked actualOperator operands afterArguments earlier returnChecks shaped operandsChecked returnsChecked =>
          cases (List.cons.inj (Atom.expression.inj shaped)).2
          exact ⟨(afterArguments, earlier), operandsChecked, returnChecks, returnsChecked, rfl⟩)
  else some (Cover.singleton ([], [mkError (.expression (operator :: actuals)) .incorrectNumberOfArguments])
    (.wrongArity rfl arity) (fun other seen => by
      rcases other with ⟨xs, errors⟩
      cases seen with
      | wrongArity => rfl
      | checked shaped first _ =>
        cases (List.cons.inj (Atom.expression.inj shaped)).2
        exact (arity (arguments_arity first)).elim))

abbrev application {admit : ArgumentAdmission} {space : Space} {rel : TypeLookupRel} :=
  @applicationWith admit space rel .singleton

open FirstSuccessRecursiveStrategy (readPolicy readPolicy_complete readPolicy_none_iff readPolicy_sound)

theorem read_own_signature (signature : SelectedTypePolicy) :
    readPolicy signature.functionType = some signature := by
  obtain ⟨parsed, found, arrow, domains, returned⟩ := readPolicy_complete signature.isFunction
  have same : parsed = signature := by
    cases parsed
    cases signature
    cases arrow
    cases domains
    cases returned
    rfl
  exact same ▸ found

private theorem is_not_signature {candidate : Atom} {signature : SelectedTypePolicy}
    (found : readPolicy candidate = some signature)
    (absent : ¬∃ domains returned, FunctionTypeRel candidate domains returned) : False := by
  rw [(readPolicy_none_iff candidate).mpr absent] at found
  cases found

def nonArrow : InvocationSelection → InvocationSelection
  | .selected signature frames => .selected signature frames
  | .exhausted errors _ => .exhausted errors true

def rejectedArrow (earlier : List Atom) : InvocationSelection → InvocationSelection
  | .selected signature frames => .selected signature frames
  | .exhausted errors possible => .exhausted (earlier ++ errors) possible

abbrev Applications (admit : ArgumentAdmission) (space : Space) (rel : TypeLookupRel) (p : Policy)
    (expression expected : Atom) (before : Frame) :=
  ∀ signature, Option (Cover (fun batch : Batch =>
    AdmissionApplicationRel admit space rel p expression expected signature before batch.1 batch.2))

/-- The first viable arrow wins with its entire reached frame batch. Failed
arrows contribute their diagnostics only when the scan exhausts. -/
def scan {admit : ArgumentAdmission} {space : Space} {rel : TypeLookupRel} {p : Policy}
    {expression expected : Atom} {before : Frame}
    (run : Applications admit space rel p expression expected before) :
    (candidates : List Atom) → Option (Cover (AdmissionScanRel admit space rel p expression expected before candidates))
  | [] => some (Cover.singleton (.exhausted [] false) .nil (fun _ seen => by cases seen; rfl))
  | candidate :: rest =>
    match parsed : readPolicy candidate with
    | none => do
      let tail ← scan run rest
      return (tail.map nonArrow).transport (fun _ => by
        constructor
        · rintro ⟨_, continued, rfl⟩
          exact .nonFunction ((readPolicy_none_iff _).mp parsed) continued
        · intro seen
          cases seen with
          | nonFunction _ continued => exact ⟨_, continued, rfl⟩
          | @selected signature _ _ _ _ _ =>
            rw [read_own_signature] at parsed
            cases parsed
          | @rejected signature _ _ _ _ _ =>
            rw [read_own_signature] at parsed
            cases parsed)
    | some signature => do
      let head ← run signature
      let continuation := fun (batch : Batch) (result : InvocationSelection) =>
        if batch.1 = [] then
          ∃ later, AdmissionScanRel admit space rel p expression expected before rest later ∧
            rejectedArrow batch.2 later = result
        else result = .selected signature batch.1
      let choices ← head.bindChecked (Q := continuation) fun batch =>
        if empty : batch.1 = [] then do
          let tail ← scan run rest
          return (tail.map (rejectedArrow batch.2)).transport
            (fun result => by simp only [continuation, empty, if_true])
        else
          some (Cover.singleton (.selected signature batch.1)
            (by simp only [continuation, empty, if_false])
            (fun _ same => by simpa only [continuation, empty, if_false] using same))
      return choices.transport (fun _ => by
        constructor
        · rintro ⟨batch, admitted, next⟩
          have arrow := readPolicy_sound parsed
          by_cases empty : batch.1 = []
          · obtain ⟨later, scanned, rfl⟩ :=
              (show ∃ later, AdmissionScanRel admit space rel p expression expected before rest later ∧
                rejectedArrow batch.2 later = _ by simpa only [continuation, empty, if_true] using next)
            exact arrow ▸ AdmissionScanRel.rejected (empty ▸ admitted) scanned
          · simp only [continuation, empty, if_false] at next
            subst next
            exact arrow ▸ AdmissionScanRel.selected admitted empty
        · intro seen
          cases seen with
          | nonFunction absent _ => exact (is_not_signature parsed absent).elim
          | @selected other _ xs errors satisfied nonempty =>
            rw [read_own_signature] at parsed
            cases Option.some.inj parsed
            exact ⟨(xs, errors), satisfied, by simp [continuation, nonempty]⟩
          | @rejected other _ errors outcome failed scanned =>
            rw [read_own_signature] at parsed
            cases Option.some.inj parsed
            exact ⟨([], errors), failed, by
              simp only [continuation, if_true]
              exact ⟨outcome, scanned, rfl⟩⟩)

/-- Both profiles use their own operand judgment inside the same ordered scan. -/
theorem Profile.selection_iff (profile : Profile) (space : Space) (view : CastLookup) (p : Policy)
    (live : List Atom) (scope : List String) (expression operator expected : Atom) (before : Frame)
    (outcome : InvocationSelection) :
    profile.service.selection space view p live scope expression operator expected before outcome ↔
      ∃ candidates, view (invocationTypeScope scope live expression expected before.bindings) space
        before.bindings operator Atom.undefinedType candidates ∧
        AdmissionScanRel profile.admission space
          (view (invocationTypeScope scope live expression expected before.bindings) space)
          p expression expected before candidates outcome := by
  cases profile with
  | historical => exact queried_role_selection_iff.symm
  | kind => rfl

def selectWith (batches : TypeBatches) (profile : Profile) (space : Space) (view : CastLookup) (p : Policy)
    (live : List Atom) (scope : List String) (operator : Atom) (operands : List Atom) (expected : Atom)
    (before : Frame) (allowance : Nat)
    (lookup : Lookup (view (invocationTypeScope scope live (.expression (operator :: operands)) expected before.bindings) space)) :
    Option (Cover (profile.service.selection space view p live scope
      (.expression (operator :: operands)) operator expected before)) := do
  let candidates := lookup.query before.bindings operator Atom.undefinedType
  let found ← candidates.bindChecked
    (scan (applicationWith batches p operator operands expected before (operandWith batches profile space lookup p _ allowance) allowance))
  return found.transport (fun outcome =>
    (profile.selection_iff space view p live scope (.expression (operator :: operands)) operator expected before outcome).symm)

abbrev select := selectWith .singleton

def selectLiteral (profile : Profile) (space : Space) (p : Policy) (live : List Atom)
    (scope : List String) (operator : Atom) (operands : List Atom) (expected : Atom) (before : Frame) (allowance : Nat) :
    Option (Cover (profile.service.selection space rawLookup p live scope
      (.expression (operator :: operands)) operator expected before)) :=
  selectWith .alternatives profile space rawLookup p live scope operator operands expected before allowance (Lookup.literal space)

open Mettapedia.Algorithms.ExhaustiveSearch (project_bind)
open CheckedTypeChecks (Exact)

private theorem asCover_erases {A : Type*} {P Q : A → Prop} {first : Option (Exact P)} {second : Option (Exact Q)}
    (same : first.map Exact.result = second.map Exact.result) : Cover.Erases (first.map asCover) (second.map asCover) := by
  simpa only [Cover.Erases, Option.map_map, Function.comp_def, asCover, Cover.singleton] using
    congrArg (Option.map (fun record => [record])) same

private theorem inferred_erases {rel : TypeLookupRel} (space : Space) (lookup : Lookup rel) (p : Policy)
    (expression subject expected : Atom) (position : Nat) (before : Frame) (allowance : Nat) :
    Cover.Erases (inferred space lookup p expression subject expected position before allowance)
      (inferred space lookup {p with matching := .finite} expression subject expected position before allowance) := by
  unfold inferred inferredWith
  refine Cover.Erases.project ?_ (fun _ _ same => same)
  apply Cover.bindChecked_erases _ _ rfl
  intro family
  exact Cover.Erases.project (asCover_erases (CheckedTypeChecks.inferred_erases p before expected allowance family))
    (fun first second same => congrArg (List.map (fun checks =>
      (checkedFrames checks, argumentErrors expression expected position checks))) same)

private theorem operand_erases {rel : TypeLookupRel} (profile : Profile) (space : Space) (lookup : Lookup rel) (p : Policy)
    (expression : Atom) (allowance : Nat) (subject expected : Atom) (position : Nat) (before : Frame) :
    Cover.Erases (operand profile space lookup p expression allowance subject expected position before)
      (operand profile space lookup {p with matching := .finite} expression allowance subject expected position before) := by
  cases profile with
  | historical => exact inferred_erases space lookup p expression subject expected position before allowance
  | kind =>
    by_cases holds : KindArgumentCode.hold subject expected = true
    · simp only [operand, operandWith, dif_pos holds, Cover.Erases, Option.map_some, Cover.singleton]
    · simp only [operand, operandWith, dif_neg holds]
      refine Cover.Erases.project ?_ (fun _ _ same => same)
      exact inferred_erases space lookup p expression subject expected position before allowance

private theorem frames_erases {admit : ArgumentAdmission} {space : Space} {rel : TypeLookupRel} {p q : Policy} {expression : Atom}
    (first : Operand admit space rel p expression) (second : Operand admit space rel q expression)
    (each : ∀ subject expected position frame, Cover.Erases (first subject expected position frame) (second subject expected position frame))
    (subject expected : Atom) (position : Nat) (before : List Frame) :
    Cover.Erases (frames first subject expected position before) (frames second subject expected position before) := by
  induction before with
  | nil => rfl
  | cons a tail ih =>
    simp only [frames]
    apply Cover.Erases.bind (each subject expected position a)
    intro old new same
    refine Cover.Erases.project ?_ (fun _ _ values => values)
    apply Cover.bindChecked_erases old new same
    intro batch
    exact Cover.Erases.project ih (fun _ _ values =>
      congrArg (List.map (fun (next : Batch) => (batch.1 ++ next.1, batch.2 ++ next.2))) values)

private theorem arguments_erases {admit : ArgumentAdmission} {space : Space} {rel : TypeLookupRel} {p q : Policy} {expression : Atom}
    (first : Operand admit space rel p expression) (second : Operand admit space rel q expression)
    (each : ∀ subject expected position frame, Cover.Erases (first subject expected position frame) (second subject expected position frame))
    (subjects expecteds : List Atom) (position : Nat) (before : List Frame) :
    Cover.Erases (arguments first subjects expecteds position before) (arguments second subjects expecteds position before) := by
  induction subjects generalizing expecteds position before with
  | nil => cases expecteds <;> rfl
  | cons subject tail ih =>
    cases expecteds with
    | nil => rfl
    | cons expected remaining =>
      simp only [arguments]
      apply Cover.Erases.bind (frames_erases first second each subject expected position before)
      intro old new same
      refine Cover.Erases.project ?_ (fun _ _ values => values)
      apply Cover.bindChecked_erases old new same
      intro batch
      exact Cover.Erases.project (ih remaining (position + 1) batch.1)
        (fun _ _ values => congrArg (List.map (fun (next : Batch) => (next.1, batch.2 ++ next.2))) values)

private theorem application_erases {admit : ArgumentAdmission} {space : Space} {rel : TypeLookupRel} (p : Policy)
    (operator : Atom) (subjects : List Atom) (expected : Atom) (before : Frame)
    (first : Operand admit space rel p (.expression (operator :: subjects)))
    (second : Operand admit space rel {p with matching := .finite} (.expression (operator :: subjects)))
    (each : ∀ subject expected position frame, Cover.Erases (first subject expected position frame) (second subject expected position frame))
    (allowance : Nat) (signature : SelectedTypePolicy) :
    Cover.Erases (application p operator subjects expected before first allowance signature)
      (application {p with matching := .finite} operator subjects expected before second allowance signature) := by
  by_cases correct : subjects.length = signature.argumentTypes.length
  · simp only [application, applicationWith, dif_pos correct]
    apply Cover.Erases.bind (arguments_erases first second each subjects signature.argumentTypes 1 [before])
    intro old new same
    refine Cover.Erases.project ?_ (fun _ _ values => values)
    apply Cover.bindChecked_erases old new same
    intro batch
    exact Cover.Erases.project (asCover_erases (CheckedTypeChecks.returned_erases p expected signature.returnType allowance batch.1))
      (fun a b same => congrArg (List.map (fun checks =>
        (checkedFrames checks, batch.2 ++ returnErrors (.expression (operator :: subjects)) expected checks))) same)
  · simp only [application, applicationWith, dif_neg correct, Cover.Erases, Option.map_some, Cover.singleton]

private theorem scan_erases {admit : ArgumentAdmission} {space : Space} {rel : TypeLookupRel} {p q : Policy}
    {expression expected : Atom} {before : Frame}
    (first : Applications admit space rel p expression expected before)
    (second : Applications admit space rel q expression expected before)
    (each : ∀ signature, Cover.Erases (first signature) (second signature)) (candidates : List Atom) :
    Cover.Erases (scan first candidates) (scan second candidates) := by
  induction candidates with
  | nil => rfl
  | cons candidate rest ih =>
    simp only [scan]
    split
    · exact Cover.Erases.project ih (fun _ _ values => congrArg (List.map nonArrow) values)
    · rename_i signature left
      apply Cover.Erases.bind (each signature)
      intro old new same
      refine Cover.Erases.project ?_ (fun _ _ values => values)
      apply Cover.bindChecked_erases old new same
      intro batch
      by_cases empty : batch.1 = []
      · simp only [dif_pos empty]
        exact Cover.Erases.project ih (fun _ _ values => congrArg (List.map (rejectedArrow batch.2)) values)
      · simp only [dif_neg empty, Cover.Erases, Option.map_some, Cover.singleton]

/-- For the singleton checker, the matching policy affects the certificates,
not the scan's answers or its refusal. The general checker distinguishes
raw records without finite models and is not covered by this theorem. -/
theorem select_erases (profile : Profile) (space : Space) (view : CastLookup) (p : Policy)
    (live : List Atom) (scope : List String) (operator : Atom) (operands : List Atom) (expected : Atom)
    (before : Frame) (allowance : Nat)
    (lookup : Lookup (view (invocationTypeScope scope live (.expression (operator :: operands)) expected before.bindings) space)) :
    Cover.Erases (select profile space view p live scope operator operands expected before allowance lookup)
      (select profile space view {p with matching := .finite} live scope operator operands expected before allowance lookup) := by
  unfold select selectWith
  refine Cover.Erases.project ?_ (fun _ _ same => same)
  apply Cover.bindChecked_erases _ _ rfl
  intro candidates
  apply scan_erases _ _ _ candidates
  intro signature
  exact application_erases p operator operands expected before _ _
    (operand_erases profile space lookup p _ allowance) allowance signature

end Mettapedia.Languages.MeTTa.HE.CheckedInvocationSelection
