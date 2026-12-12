module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HECallOffers
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEWorldCallModes

/-!
# Stateful completion of HE call offers

The offer list is captured before any alternative evaluates. A selected
invocation commits; exhaustion may run the tuple fallback before reporting
the captured diagnostics. Only the complete batch is filtered and published;
filtering a result has no effect on the reached world.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEWorldCallBoundary

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open Spec.Type (TypeLookupRel)
open Mettapedia.Machines.OrderedProtocol.Completion
open HECallOffers (withTuple tupleAllowed)
open HEWorldCallModes (Enters)

variable {Context World : Type}

/-- Expose the complete operator lookup used by the contextual selection
judgment. Only an exhausted scan consults the tuple types for fallback. -/
def CapturedPlan (env : WorldEnvironment Context World) (label : Context) (before : World)
    (policy : Policy) (site : CallSite) (candidates : List Atom) (chosen : InvocationSelection) : Prop :=
  let space := env.view before label
  let lookup := env.lookup site.typeScope space
  lookup site.caller.bindings site.operator.erase Atom.undefinedType candidates ∧
  match env.arguments with
  | .historical => InvocationScanRel space lookup policy site.expression site.expected site.caller candidates chosen
  | .role checkOperand => AdmissionScanRel checkOperand space lookup policy site.expression site.expected site.caller candidates chosen

theorem captured_iff_source_selection (env : WorldEnvironment Context World) (label : Context)
    (before : World) (policy : Policy) (site : CallSite) (chosen : InvocationSelection) :
    (∃ candidates, CapturedPlan env label before policy site candidates chosen) ↔
      env.arguments.selection (env.view before label) env.lookup policy site.live site.scope site.expression
        site.operator.erase site.expected site.caller chosen := by
  cases services : env.arguments <;>
    simp only [CapturedPlan, CallSite.typeScope, ArgumentService.selection, services, InvocationSelectionRel]

def offers (caller : Frame) (candidates : List Atom) : InvocationSelection → List (CallOffer Frame)
  | .selected signature frames => (frames.take 1).map (CallOffer.invoke signature)
  | .exhausted errors _ => withTuple candidates (errors.map (·, caller))

theorem offers_selected (caller : Frame) (candidates : List Atom) (signature : SelectedTypePolicy)
    (frame : Frame) (laterFrames : List Frame) :
    offers caller candidates (.selected signature (frame :: laterFrames)) = [.invoke signature frame] := rfl

/-- Offers consume the source judgments at the reached world. A stored
diagnostic uses its own frame and does not execute a body or change the world. -/
def Work (env : WorldEnvironment Context World) (label : Context) (policy : Policy) (site : CallSite)
    (offer : CallOffer Frame) (before : World) (results : List Result) (after : World)
    (planning : Option (CallPlanner Context World) := none) : Prop :=
  match offer with
  | .tuple =>
    ∃ rows middle,
      Stateful.TupleRel env label before (site.expected :: site.live) site.scope
        (site.operator :: site.arguments) site.caller rows middle (policy := policy) (planning := planning) ∧
      Stateful.CallsRel env label middle site.live site.scope site.expected rows results after
        (policy := policy) (planning := planning)
  | .invoke signature frame =>
    Stateful.InvocationsRel env label before site.live site.scope site.expected signature
      site.operator site.arguments [frame] results after (policy := policy) (planning := planning)
  | .diagnostic error frame =>
    results = [(Entry.Value.ofAtom error, frame)] ∧ after = before

def ReadStep (env : WorldEnvironment Context World) (label : Context) (policy : Policy) (site : CallSite)
    (planning : Option (CallPlanner Context World) := none) : CallOffer Frame → World → List Result → World → Prop :=
  fun offer before observed after =>
    ∃ raw, Work env label policy site offer before raw after planning ∧ observed = raw.map (readResult policy)

def Completion (env : WorldEnvironment Context World) (label : Context) (policy : Policy) (site : CallSite)
    (offered : List (CallOffer Frame)) (before : World) (reports : List Result) (after : World)
    (planning : Option (CallPlanner Context World) := none) : Prop :=
  ∃ selected, PublishedTraversalRel (ReadStep env label policy site planning) (fun row => isErrorAtom row.1.erase)
      offered before selected after ∧
    reports = selected.map (publishResult policy site.expression)

/-- The boundary traversal and the recursive offer fold visit the same
work in order. Readout distributes over the whole word of occurrences,
not over one selected result from each offer. -/
theorem read_traversal_iff (env : WorldEnvironment Context World) (label : Context)
    (policy : Policy) (site : CallSite) (offered : List (CallOffer Frame))
    (before after : World) (observed : List Result) (planning : Option (CallPlanner Context World) := none) :
    OrderedStateFlatMapRel (ReadStep env label policy site planning) offered before observed after ↔
      ∃ raw, Stateful.CallOffersRel env label policy site offered before raw after (planning := planning) ∧
        observed = raw.map (readResult policy) := by
  induction offered generalizing before after observed with
  | nil =>
    constructor
    · intro walked; cases walked; exact ⟨[], .nil, rfl⟩
    · rintro ⟨_, walked, rfl⟩; cases walked; exact .nil _
  | cons offer rest ih =>
    constructor
    · intro walked
      cases walked with
      | cons head tail =>
        obtain ⟨_, work, rfl⟩ := head
        obtain ⟨_, workRest, rfl⟩ := (ih _ _ _).mp tail
        cases offer with
        | diagnostic error frame =>
          obtain ⟨rfl, rfl⟩ := work
          exact ⟨_, .diagnostic workRest, rfl⟩
        | invoke signature frame =>
          exact ⟨_, .invoke work workRest, List.map_append.symm⟩
        | tuple =>
          obtain ⟨_, _, arguments, call⟩ := work
          exact ⟨_, .tuple arguments call workRest, List.map_append.symm⟩
    · rintro ⟨_, walked, rfl⟩
      cases walked with
      | diagnostic rest =>
        exact .cons (head := .diagnostic _ _) ⟨[_], ⟨rfl, rfl⟩, rfl⟩ ((ih _ _ _).mpr ⟨_, rest, rfl⟩)
      | invoke invocation rest =>
        rw [List.map_append]
        exact .cons ⟨_, invocation, rfl⟩ ((ih _ _ _).mpr ⟨_, rest, rfl⟩)
      | tuple arguments call rest =>
        rw [List.map_append]
        exact .cons ⟨_, ⟨_, _, arguments, call⟩, rfl⟩ ((ih _ _ _).mpr ⟨_, rest, rfl⟩)

theorem recursive_completion_iff (env : WorldEnvironment Context World) (label : Context)
    (policy : Policy) (site : CallSite) (offered : List (CallOffer Frame))
    (before after : World) (reports : List Result) (planning : Option (CallPlanner Context World) := none) :
    Completion env label policy site offered before reports after planning ↔
      ∃ raw selected, Stateful.CallOffersRel env label policy site offered before raw after (planning := planning) ∧
        SuccessPriorityRel (fun row : Result => isErrorAtom row.1.erase) (raw.map (readResult policy)) selected ∧
        reports = selected.map (publishResult policy site.expression) := by
  constructor
  · rintro ⟨selected, completed, published⟩
    obtain ⟨_, ordered, priority⟩ := completed.decompose
    obtain ⟨raw, walked, rfl⟩ := (read_traversal_iff env label policy site offered before after _ planning).mp ordered
    exact ⟨raw, selected, walked, priority, published⟩
  · rintro ⟨raw, selected, walked, priority, published⟩
    exact ⟨selected, .completed
      ((read_traversal_iff env label policy site offered before after _ planning).mpr ⟨raw, walked, rfl⟩) priority, published⟩

/-- With a planner present it is the only interpretation entry. The
recursive completion uses that same environment at every child, and
starts from the world reached by planning, not from its old supply. -/
theorem planned_entry_iff (env : WorldEnvironment Context World) (label : Context)
    (policy : Policy) (site : CallSite) (value : Entry.Value) (before after : World) (reports : List Result)
    (planner : CallPlanner Context World)
    (entry : Enters policy site.caller value site.expected .interpret)
    (shape : ∃ readiness, site.caller.read policy value = .expression readiness (site.operator :: site.arguments)) :
    Stateful.AtomRel env label before site.live site.scope value site.expected site.caller reports after
        (policy := policy) (planning := some planner) ↔
      ∃ offered reached, env.Plans planner label policy site before offered reached ∧
        Completion env label policy site offered reached reports after (some planner) := by
  obtain ⟨readiness, shape⟩ := shape
  have subject : (site.caller.read policy value).erase = site.expression := by
    simp [shape, CallSite.expression, Entry.Value.erase]
  constructor
  · intro evaluated
    cases evaluated with
    | delivered holds => cases Entry.functional entry holds
    | plannedCast casts => cases Entry.functional entry casts
    | planned _ derived selected walked priority =>
      have children := List.cons.inj (Entry.Value.expression.inj (shape.symm.trans derived)).2
      rcases site with ⟨live, scope, operator, arguments, expected, caller⟩
      obtain ⟨rfl, rfl⟩ := children
      refine ⟨_, _, selected, (recursive_completion_iff env label policy _ _ _ _ _ (some planner)).mpr
        ⟨_, _, walked, priority, ?_⟩⟩
      rw [subject]
  · rintro ⟨offered, reached, selected, completed⟩
    obtain ⟨raw, kept, walked, priority, rfl⟩ :=
      (recursive_completion_iff env label policy site offered reached after reports (some planner)).mp completed
    rw [← subject]
    exact .planned entry shape selected walked priority

/-- A prepared run begins with the ordinary expression-entry judgment and
the query/application scan at the entry world. Subsequent world changes
cannot change the set or order of offers for this call. -/
def ExpressionRun (env : WorldEnvironment Context World) (label : Context) (policy : Policy)
    (site : CallSite) (value : Entry.Value) (before : World) (reports : List Result) (after : World) : Prop :=
  Enters policy site.caller value site.expected .interpret ∧
  (∃ readiness, site.caller.read policy value = .expression readiness (site.operator :: site.arguments)) ∧
  ∃ candidates chosen, CapturedPlan env label before policy site candidates chosen ∧
    Completion env label policy site (offers site.caller candidates chosen) before reports after

theorem completion_single_iff (env : WorldEnvironment Context World) (label : Context) (policy : Policy)
    (site : CallSite) (offer : CallOffer Frame) (before after : World) (reports : List Result)
    (planning : Option (CallPlanner Context World) := none) :
    Completion env label policy site [offer] before reports after planning ↔
      ∃ raw selected, Work env label policy site offer before raw after planning ∧
        SuccessPriorityRel (fun row : Result => isErrorAtom row.1.erase) (raw.map (readResult policy)) selected ∧
        reports = selected.map (publishResult policy site.expression) := by
  constructor
  · rintro ⟨selected, closed, published⟩
    obtain ⟨_, traversed, priority⟩ := closed.decompose
    cases traversed with
    | cons step tail =>
      cases tail with
      | nil =>
        obtain ⟨_, work, rfl⟩ := step
        exact ⟨_, selected, work, by simpa only [List.append_nil] using priority, published⟩
  · rintro ⟨raw, selected, work, priority, published⟩
    exact ⟨selected, .completed (OrderedStateFlatMapRel.singleton ⟨raw, work, rfl⟩) priority, published⟩

/-- The existing selected-only source rule is the singleton-offer case.
This uses the actual typed invocation derivation, not an untyped callback.
The entry scan in this source rule must itself be the singleton scan. -/
theorem selected_source_of_completion (env : WorldEnvironment Context World) (label : Context)
    (policy : Policy) (site : CallSite) (value : Entry.Value) (before after : World) (reports : List Result)
    (signature : SelectedTypePolicy) (chosen : Frame) {candidates : List Atom}
    (entry : Enters policy site.caller value site.expected .interpret)
    (shape : ∃ readiness, site.caller.read policy value = .expression readiness (site.operator :: site.arguments))
    (plan : CapturedPlan env label before policy site candidates (.selected signature [chosen]))
    (ran : Completion env label policy site [.invoke signature chosen] before reports after) :
    Stateful.AtomRel env label before site.live site.scope value site.expected site.caller reports after
      (policy := policy) := by
  obtain ⟨_, shape⟩ := shape
  obtain ⟨raw, selected, worked, priority, rfl⟩ :=
    (completion_single_iff env label policy site (.invoke signature chosen) before after reports).mp ran
  have subject : (site.caller.read policy value).erase = site.expression := by
    simp [shape, CallSite.expression, Entry.Value.erase]
  have scanned := (captured_iff_source_selection env label before policy site (.selected signature [chosen])).mp ⟨_, plan⟩
  rw [← subject] at scanned ⊢
  exact .function entry shape scanned worked priority

def diagnosticReports (policy : Policy) (diagnostics : List (Atom × Frame)) : List Result :=
  diagnostics.map fun (error, frame) => readResult policy (Entry.Value.ofAtom error, frame)

theorem diagnostic_traversal_iff (env : WorldEnvironment Context World) (label : Context)
    (policy : Policy) (site : CallSite) (diagnostics : List (Atom × Frame))
    (before after : World) (reports : List Result) (planning : Option (CallPlanner Context World) := none) :
    OrderedStateFlatMapRel (ReadStep env label policy site planning)
      (diagnostics.map fun (error, frame) => .diagnostic error frame) before reports after ↔
      reports = diagnosticReports policy diagnostics ∧ after = before := by
  induction diagnostics generalizing before after reports with
  | nil =>
      constructor
      · intro walked; cases walked; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact .nil _
  | cons item remaining ih =>
      obtain ⟨error, frame⟩ := item
      constructor
      · intro walked
        cases walked with
        | cons worked rest =>
          obtain ⟨raw, ⟨rfl, rfl⟩, rfl⟩ := worked
          obtain ⟨rfl, rfl⟩ := (ih _ _ _).mp rest
          exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, unchanged⟩
        subst after
        have step : ReadStep env label policy site planning (.diagnostic error frame) before
            [readResult policy (Entry.Value.ofAtom error, frame)] before := ⟨[_], ⟨rfl, rfl⟩, rfl⟩
        exact .cons step ((ih _ _ _).mpr ⟨rfl, rfl⟩)

/-- On an exhausted mixed lookup only the tuple can change the world.
Its results are followed by the diagnostics in their own frames before
the common success-priority publication. -/
theorem tuple_before_diagnostics (env : WorldEnvironment Context World) (label : Context) (policy : Policy)
    (site : CallSite) (diagnostics : List (Atom × Frame)) (before after : World) (reports : List Result)
    (planning : Option (CallPlanner Context World) := none) :
    Completion env label policy site (.tuple :: diagnostics.map (fun (error, frame) => .diagnostic error frame))
        before reports after planning ↔
      ∃ tuples selected, Work env label policy site .tuple before tuples after planning ∧
        SuccessPriorityRel (fun row : Result => isErrorAtom row.1.erase)
          (tuples.map (readResult policy) ++ diagnosticReports policy diagnostics) selected ∧
        reports = selected.map (publishResult policy site.expression) := by
  constructor
  · rintro ⟨selected, closed, published⟩
    obtain ⟨_, walked, priority⟩ := closed.decompose
    cases walked with
    | cons step tail =>
      obtain ⟨tuples, tuple, rfl⟩ := step
      obtain ⟨rfl, rfl⟩ := (diagnostic_traversal_iff env label policy site diagnostics _ _ _ planning).mp tail
      exact ⟨tuples, selected, tuple, priority, published⟩
  · rintro ⟨tuples, selected, tuple, priority, published⟩
    exact ⟨selected, .completed (.cons ⟨tuples, tuple, rfl⟩
      ((diagnostic_traversal_iff env label policy site diagnostics _ _ _ planning).mpr ⟨rfl, rfl⟩)) priority, published⟩

private theorem role_selected_origin {checkOperand : ArgumentAdmission} {space : Space} {lookup : TypeLookupRel}
    {policy : Policy} {expression expected : Atom} {before : Frame} {candidates : List Atom}
    {outcome : InvocationSelection}
    (scan : AdmissionScanRel checkOperand space lookup policy expression expected before candidates outcome) :
    ∀ signature frames, outcome = .selected signature frames → signature.functionType ∈ candidates := by
  induction scan with
  | nil => intro _ _ selected; cases selected
  | @nonFunction candidate remaining outcome _ _ ih =>
      intro signature frames selected
      cases outcome with
      | selected _ _ => exact List.mem_cons_of_mem _ (ih _ _ selected)
      | exhausted _ _ => cases selected
  | selected _ _ =>
      intro _ _ selected
      cases selected
      exact List.mem_cons_self
  | @rejected candidate remaining _ outcome _ _ ih =>
      intro signature frames selected
      cases outcome with
      | selected _ _ => exact List.mem_cons_of_mem _ (ih _ _ selected)
      | exhausted _ _ => cases selected

/-- An invocation selected during a scan came from an actual candidate,
even when that scan is later resumed in a different world. -/
theorem CapturedPlan.selected_origin {env : WorldEnvironment Context World} {label : Context}
    {before : World} {policy : Policy} {site : CallSite} {candidates : List Atom}
    {signature : SelectedTypePolicy} {frames : List Frame}
    (plan : CapturedPlan env label before policy site candidates (.selected signature frames)) :
    signature.functionType ∈ candidates := by
  cases services : env.arguments with
  | historical =>
      simp only [CapturedPlan, services] at plan
      exact plan.2.selected_origin signature frames rfl
  | role checkOperand =>
      simp only [CapturedPlan, services] at plan
      exact role_selected_origin plan.2 signature frames rfl

#print axioms captured_iff_source_selection
#print axioms recursive_completion_iff
#print axioms planned_entry_iff
#print axioms offers_selected
#print axioms selected_source_of_completion
#print axioms diagnostic_traversal_iff
#print axioms tuple_before_diagnostics
#print axioms CapturedPlan.selected_origin

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEWorldCallBoundary
