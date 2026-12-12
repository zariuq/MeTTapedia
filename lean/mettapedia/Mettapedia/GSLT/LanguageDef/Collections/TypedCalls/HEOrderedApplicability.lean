module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEWorldCallBoundary
public import Mettapedia.Languages.MeTTa.HE.ArgumentAdmission

/-!
# Ordered applicability in the HE call protocol

Type inference emits ordered occurrences, not just a set of types. A
successful candidate continues immediately in its reached frame; a failed
candidate emits its diagnostic at that position. Applicability is not the
evaluation of the arguments. The finite traversal below retains the order
of supplied inference and match streams, including duplicate occurrences.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEOrderedApplicability

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed Spec.Type

/-- An inference failure keeps the type at which the inference was attempted
as well as the diagnostic. Neither is an inferred type candidate. -/
inductive Inferred where
  | type (value : Atom)
  | failure (ascribed error : Atom)
  deriving DecidableEq

abbrev Lookup := Bindings → Atom → Atom → List Inferred → Prop

def successfulLookup (query : TypeLookupRel) : Lookup := fun bindings subject formal results =>
  ∃ actuals, query bindings subject formal actuals ∧ results = actuals.map .type

abbrev Diagnostic := Atom × Frame
abbrev Choice := Sum Diagnostic Frame

/-- The order and multiplicity of accepted frames belong to the supplied
match enumeration. A negative response excludes every compatible source
binding; every accepted occurrence has a real annotated renewal. -/
structure Readings (policy : Policy) where
  operator : Lookup
  infer : Lookup
  compare : Atom → Atom → Frame → List Frame → Prop
  negative {left right before} : compare left right before [] →
    ∀ output, ¬policy.matching.Rel left right before.bindings output
  positive {left right before frames} : compare left right before frames →
    ∀ after ∈ frames, Frame.TypeRenewRel policy left right before after

def singletonReadings (policy : Policy) (infer : Lookup) : Readings policy where
  operator := infer
  infer := infer
  compare := fun left right before frames =>
    ∃ answer, TypeCheckRel policy left before right answer ∧ frames = checkedFrames [answer]
  negative := by
    rintro left right before ⟨answer, checked, shape⟩
    cases checked with
    | rejected absent => exact absent
    | accepted _ => simp [checkedFrames] at shape
  positive := by
    rintro left right before frames ⟨answer, checked, rfl⟩ after present
    cases checked with
    | rejected _ => simp [checkedFrames] at present
    | accepted renewed =>
      obtain rfl := List.mem_singleton.mp (show after ∈ [_] from present)
      exact renewed

/-- The operator requests a complete family, while an operand consumes
the ordered iterator, possibly ending in a search-limit diagnostic after
offering earlier types. The match presentation is shared. -/
def separateReadings (policy : Policy) (operators operands : Lookup) : Readings policy :=
  { singletonReadings policy operands with operator := operators }

def argumentFailure (policy : Policy) (expression formal actual : Atom) (position : Nat)
    (before : Frame) : Diagnostic :=
  (mkError expression (.badArgType position (before.read policy (Entry.Value.ofAtom formal)).erase actual), before)

inductive CandidateChecks {policy : Policy} (reads : Readings policy) (expression formal : Atom)
    (position : Nat) (before : Frame) : List Inferred → List Choice → Prop where
  | nil : CandidateChecks reads expression formal position before [] []
  | inferredFailure {ascribed error rest later} :
      CandidateChecks reads expression formal position before rest later →
      CandidateChecks reads expression formal position before (.failure ascribed error :: rest)
        (.inl (error, before) :: later)
  | typeRejected {actual rest later} :
      reads.compare formal actual before [] →
      CandidateChecks reads expression formal position before rest later →
      CandidateChecks reads expression formal position before (.type actual :: rest)
        (.inl (argumentFailure policy expression formal actual position before) :: later)
  | typeAccepted {actual rest first frames later} :
      reads.compare formal actual before (first :: frames) →
      CandidateChecks reads expression formal position before rest later →
      CandidateChecks reads expression formal position before (.type actual :: rest)
        (((first :: frames).map Sum.inr) ++ later)

inductive Operand {policy : Policy} (reads : Readings policy) (expression subject formal : Atom)
    (position : Nat) (before : Frame) : List Choice → Prop where
  | kept {kind} : MetaTypeRel subject kind → ArgumentKindCut formal kind →
      Operand reads expression subject formal position before [.inr before]
  | checked {types results} :
      (∀ kind, MetaTypeRel subject kind → ¬ArgumentKindCut formal kind) →
      reads.infer before.bindings subject formal types →
      CandidateChecks reads expression formal position before types results →
      Operand reads expression subject formal position before results

mutual

inductive Arguments {policy : Policy} (reads : Readings policy) (expression expected range : Atom) :
    Nat → List (Atom × Atom) → Frame → List Choice → Prop where
  | returnRejected {position before} :
      reads.compare range expected before [] →
      Arguments reads expression expected range position [] before
        [.inl (mkError expression (.badType expected range), before)]
  | returnAccepted {position before first frames} :
      reads.compare range expected before (first :: frames) →
      Arguments reads expression expected range position [] before ((first :: frames).map Sum.inr)
  | argument {position subject formal parameters before checks results} :
      Operand reads expression subject formal position before checks →
      Continue reads expression expected range (position + 1) parameters checks results →
      Arguments reads expression expected range position ((subject, formal) :: parameters) before results

inductive Continue {policy : Policy} (reads : Readings policy) (expression expected range : Atom) :
    Nat → List (Atom × Atom) → List Choice → List Choice → Prop where
  | nil {position parameters} : Continue reads expression expected range position parameters [] []
  | failure {position parameters error rest later} :
      Continue reads expression expected range position parameters rest later →
      Continue reads expression expected range position parameters (.inl error :: rest) (.inl error :: later)
  | reached {position parameters frame rest here later} :
      Arguments reads expression expected range position parameters frame here →
      Continue reads expression expected range position parameters rest later →
      Continue reads expression expected range position parameters (.inr frame :: rest) (here ++ later)

end

inductive Application {policy : Policy} (reads : Readings policy) (expression expected : Atom)
    (signature : SelectedTypePolicy) (before : Frame) : List Choice → Prop where
  | wrongArity {operator arguments} :
      expression = .expression (operator :: arguments) → arguments.length ≠ signature.argumentTypes.length →
      Application reads expression expected signature before
        [.inl (mkError expression .incorrectNumberOfArguments, before)]
  | check {operator arguments results} :
      expression = .expression (operator :: arguments) → arguments.length = signature.argumentTypes.length →
      Arguments reads expression expected signature.returnType 1 (arguments.zip signature.argumentTypes) before results →
      Application reads expression expected signature before results

def firstFrame (choices : List Choice) : Option Frame :=
  choices.findSome? fun | .inr frame => some frame | .inl _ => none

def failures (choices : List Choice) : List Diagnostic :=
  choices.filterMap fun | .inl diagnostic => some diagnostic | .inr _ => none

def isTypeSearchLimit : Atom → Bool
  | .expression [.symbol "Error", _, .expression (.symbol "TypeSearchLimit" :: _)] => true
  | _ => false

def preferredDiagnostics {Presentation : Type} (diagnostics : List (Atom × Presentation)) : List (Atom × Presentation) :=
  if diagnostics.any (isTypeSearchLimit ∘ Prod.fst) then
    diagnostics.filter (isTypeSearchLimit ∘ Prod.fst)
  else diagnostics

def Inferred.error? : Inferred → Option Atom
  | .failure _ error => some error
  | .type _ => none

def Inferred.permitsTuple : Inferred → Bool
  | .failure ascribed _ => ascribed == Atom.undefinedType
  | .type value => (FirstSuccessRecursiveStrategy.readPolicy value).isNone

inductive Found where
  | selected (signature : SelectedTypePolicy) (frame : Frame)
  | exhausted (diagnostics : List Diagnostic)

def Found.prepend (earlier : List Diagnostic) : Found → Found
  | .selected signature frame => .selected signature frame
  | .exhausted rest => .exhausted (earlier ++ rest)

inductive Scan {policy : Policy} (reads : Readings policy) (expression expected : Atom) (before : Frame) :
    List Inferred → Found → Prop where
  | nil : Scan reads expression expected before [] (.exhausted [])
  | skipFailure {ascribed error rest result} :
      Scan reads expression expected before rest result →
      Scan reads expression expected before (.failure ascribed error :: rest) result
  | skipNonFunction {type rest result} :
      FirstSuccessRecursiveStrategy.readPolicy type = none →
      Scan reads expression expected before rest result →
      Scan reads expression expected before (.type type :: rest) result
  | selected {signature rest choices frame} :
      Application reads expression expected signature before choices → firstFrame choices = some frame →
      Scan reads expression expected before (.type signature.functionType :: rest) (.selected signature frame)
  | rejected {signature rest choices result} :
      Application reads expression expected signature before choices → firstFrame choices = none →
      Scan reads expression expected before rest result →
      Scan reads expression expected before (.type signature.functionType :: rest) (result.prepend (failures choices))

def diagnosticOffers {Presentation : Type} (diagnostics : List (Atom × Presentation)) : List (CallOffer Presentation) :=
  diagnostics.map fun (error, frame) => .diagnostic error frame

/-- Operator inference errors bypass applicability if there are no types.
Only a failed function scan goes on to consider the tuple fallback. -/
inductive Plan {policy : Policy} (reads : Readings policy) (expression operator expected : Atom)
    (before : Frame) : List (CallOffer Frame) → Prop where
  | operatorFailure {types} : reads.operator before.bindings operator Atom.undefinedType types →
      types.all (fun item => item.error?.isSome) = true →
      Plan reads expression operator expected before (diagnosticOffers ((types.filterMap Inferred.error?).map (·, before)))
  | selected {types signature frame} : reads.operator before.bindings operator Atom.undefinedType types →
      Scan reads expression expected before types (.selected signature frame) →
      Plan reads expression operator expected before [.invoke signature frame]
  | exhausted {types diagnostics} : reads.operator before.bindings operator Atom.undefinedType types →
      types.all (fun item => item.error?.isSome) = false →
      Scan reads expression expected before types (.exhausted diagnostics) →
      Plan reads expression operator expected before
        ((if types.any Inferred.permitsTuple then [.tuple] else []) ++ diagnosticOffers (preferredDiagnostics diagnostics))

/-- No instruction to evaluate a second branch remains once applicability
has chosen a function. This also holds when the chosen body later fails. -/
theorem Plan.commits {policy : Policy} {reads : Readings policy} {expression operator expected : Atom}
    {before : Frame} {offered : List (CallOffer Frame)} {signature : SelectedTypePolicy} {activation : Frame}
    (plan : Plan reads expression operator expected before offered) (chosen : CallOffer.invoke signature activation ∈ offered) :
    offered = [.invoke signature activation] := by
  cases plan with
  | operatorFailure _ _ => simp [diagnosticOffers, List.mem_map] at chosen
  | selected _ _ => exact (List.mem_singleton.mp chosen).symm ▸ rfl
  | @exhausted types diagnostics _ _ _ =>
      cases available : types.any Inferred.permitsTuple <;>
        simp [available, diagnosticOffers, List.mem_map] at chosen

open HEWorldCallBoundary (Completion Work completion_single_iff)
open Mettapedia.Machines.OrderedProtocol.Completion (SuccessPriorityRel)

/-- Resolution uses the entry space and the protected scope. Execution
consumes the resulting semantic offers through the same world judgement
used by the projected dispatcher, not a second argument evaluator. -/
def WorldRun {Context World : Type} {policy : Policy} (ports : List String → Space → Readings policy)
    (env : WorldEnvironment Context World) (label : Context) (site : CallSite) (value : Entry.Value)
    (before : World) (reports : List Result) (after : World) : Prop :=
  HEWorldCallModes.Enters policy site.caller value site.expected .interpret ∧
    (∃ readiness, site.caller.read policy value = .expression readiness (site.operator :: site.arguments)) ∧
    ∃ offered, Plan (ports site.typeScope (env.view before label)) site.expression site.operator.erase
      site.expected site.caller offered ∧ Completion env label policy site offered before reports after

theorem committed_reports {Context World : Type} {policy : Policy} (env : WorldEnvironment Context World)
    (label : Context) (site : CallSite) (before after : World) (reports : List Result) (reads : Readings policy)
    {offered : List (CallOffer Frame)} {signature : SelectedTypePolicy} {activation : Frame}
    (plan : Plan reads site.expression site.operator.erase site.expected site.caller offered)
    (chosen : CallOffer.invoke signature activation ∈ offered) :
    Completion env label policy site offered before reports after ↔
      ∃ raw selected, Work env label policy site (.invoke signature activation) before raw after ∧
        SuccessPriorityRel (fun result : Result => isErrorAtom result.1.erase) (raw.map (readResult policy)) selected ∧
        reports = selected.map (publishResult policy site.expression) := by
  rw [plan.commits chosen]
  exact completion_single_iff env label policy site _ before after reports

#print axioms Plan.commits
#print axioms committed_reports

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEOrderedApplicability
