module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEOrderedApplicability
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply
public import Mettapedia.Languages.MeTTa.HE.Spec.Type.MatchModels
public import Mettapedia.Machines.DepthFirstQuery

/-!
# Pull-based HE applicability

The completed operator family establishes which arrows can be tried.
Each arrow then pulls an operand type and a compatible binding presentation
only as needed. Its continuation always precedes the saved siblings.
The bindings belong to that branch; the private-name supply advances
through the actual search and is not rolled back with a rejected branch.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullApplicability

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines
open Spec.Eval Spec.Eval.Completed Spec.Type
open Spec.Type.Presentation.BindingTheory (ReadoutCertificate)
open HEOrderedApplicability (Inferred Diagnostic argumentFailure diagnosticOffers preferredDiagnostics)
open TypeReadSupply (Supply)

inductive Pull (Occurrence Cursor : Type) where
  | endOfStream
  | item (value : Occurrence) (later : Cursor)
  | unavailable

def pullList {Occurrence Key Reply : Type} (thread : Supply) :
    List Occurrence → Program Key Reply (Pull Occurrence (List Occurrence) × Supply)
  | [] => .pure (.endOfStream, thread)
  | first :: later => .pure (.item first later, thread)

structure Ports (TypeCursor MatchCursor Key Reply : Type) (Presentation : Type := Frame) where
  operators : Supply → Presentation → Atom → Program Key Reply (Option (List Inferred) × Supply)
  beginTypes : Supply → Presentation → Atom → Atom → Program Key Reply (Option TypeCursor × Supply)
  pullType : Supply → TypeCursor → Program Key Reply (Pull Inferred TypeCursor × Supply)
  beginMatches : Supply → Presentation → Atom → Atom → Program Key Reply (Option MatchCursor × Supply)
  pullMatch : Supply → MatchCursor → Program Key Reply (Pull Presentation MatchCursor × Supply)

def ModelledMatch (policy : Policy) (before : Frame) (left right : Atom) (output : Bindings) : Prop :=
  policy.matching.Rel left right before.bindings output ∧
    ∃ valuation : String → Atom, Spec.Type.RuntimeRefinement.TypeBindingSatisfied valuation output

/-- Synchronize an independent structural type match with the contextual
unification actually taken. The trace earns the output certificate; no
satisfiability oracle for a proposed constraint record is required. -/
def checkedStructuralFrame (policy : Policy) (before : Frame) (left right : Atom)
    (output : Bindings) (environment : Entry.Value.Environment)
    (matched : TypeMatchRel left right before.bindings output) (ordinary : ¬ MatchModels.Widens left right)
    (trace : Entry.Value.UnifyRel policy.rebuilding before.environment (.ofAtom left) (.ofAtom right) environment) :
    {after : Frame // Frame.TypeRenewRel policy left right before after ∧ after.bindings = output} := by
  let after : Frame := ⟨output, environment, by
    apply ReadoutCertificate.of_normal_theory (trace.output_normal before.certified.normal)
    intro valuation
    have walked := trace.solutions before.certified.normal valuation
    rw [Entry.Value.erase_ofAtom, Entry.Value.erase_ofAtom, before.certified.theory] at walked
    have source := MatchModels.solutions matched valuation
    simp only [MatchModels.Fits, ordinary, false_or] at source
    exact walked.trans source.symm⟩
  have accepted : policy.matching.Rel left right before.bindings after.bindings := by
    cases policy.matching with
    | raw => exact matched
    | finite => exact ⟨matched, after.certified.satisfiable⟩
  exact ⟨after, .unified accepted trace, rfl⟩

/-- A comparison can reach a contextual frame exactly when there is a
common valuation. This includes structural comparisons of two open types.
It does not equate an unmodelled raw derivation with a rejected raw check. -/
theorem reached_type_iff_model (policy : Policy) (before : Frame) (left right : Atom)
    (incoming : Spec.Match.SolutionTheory.HEAssignmentsNonVariable before.bindings) :
    (∃ after : Frame, Frame.TypeRenewRel policy left right before after) ↔
      ∃ valuation, Spec.Type.RuntimeRefinement.TypeBindingSatisfied valuation before.bindings ∧
        MatchModels.Fits valuation left right := by
  constructor
  · rintro ⟨after, reached⟩
    obtain ⟨valuation, model⟩ := after.certified.satisfiable
    exact ⟨valuation, (MatchModels.solutions reached.source valuation).mp model⟩
  · rintro ⟨valuation, prior, fits⟩
    obtain ⟨output, matched, model⟩ := MatchModels.of_valuation incoming prior fits
    have accepted : policy.matching.Rel left right before.bindings output := by
      cases policy.matching with
      | raw => exact matched
      | finite => exact ⟨matched, valuation, model⟩
    obtain ⟨after, _, renewed⟩ := Frame.TypeRenewRel.of_modelled_match before accepted ⟨valuation, model⟩
    exact ⟨after, renewed⟩

/-- Two contextual renewals of the same comparison agree on the theory and
the scope of its constraint records. The statement does not conflate this
with equality of their annotated contextual environments. -/
theorem reached_type_same_source {policy : Policy} {before one two : Frame} {left right : Atom}
    (first : Frame.TypeRenewRel policy left right before one)
    (second : Frame.TypeRenewRel policy left right before two) : BindingSourceAgreement one.bindings two.bindings :=
  MatchModels.same_source first.source second.source

theorem finite_rejection_iff_no_model (policy : Policy) (before : Frame) (left right : Atom)
    (finite : policy.matching = .finite)
    (incoming : Spec.Match.SolutionTheory.HEAssignmentsNonVariable before.bindings) :
    TypeCheckRel policy left before right (.inl right) ↔
      ¬ ∃ valuation, Spec.Type.RuntimeRefinement.TypeBindingSatisfied valuation before.bindings ∧
        MatchModels.Fits valuation left right := by
  constructor
  · intro checked common
    cases checked with
    | rejected absent =>
      obtain ⟨output, matched, model⟩ := (MatchModels.modelled_match_iff incoming).mpr common
      apply absent output
      rw [finite]
      exact ⟨matched, model⟩
  · intro noModel
    apply TypeCheckRel.rejected
    intro output matched
    rw [finite] at matched
    exact noModel ((MatchModels.modelled_match_iff incoming).mp ⟨output, matched.1, matched.2⟩)

/-- Renew each occurrence from its own source binding proof. The resulting
list projects to the identical ordered raw family, not just the same set.
This does not supply a missing enumeration or a model for an unchecked
binding record. -/
theorem renew_ordered_family (policy : Policy) (before : Frame) (left right : Atom)
    (outputs : List Bindings) (checked : ∀ output ∈ outputs, ModelledMatch policy before left right output) :
    ∃ frames : List Frame,
      List.Forall₂ (fun output frame =>
        frame.bindings = output ∧ Frame.TypeRenewRel policy left right before frame) outputs frames ∧
      frames.map Frame.bindings = outputs := by
  induction outputs with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons head tail ih =>
    obtain ⟨matched, model⟩ := checked head List.mem_cons_self
    obtain ⟨frame, raw, typed⟩ := Frame.TypeRenewRel.of_modelled_match before matched model
    obtain ⟨frames, walked, same⟩ := ih (fun output occurs => checked output (List.mem_cons_of_mem _ occurs))
    exact ⟨frame :: frames, .cons ⟨raw, typed⟩ walked, by simp only [List.map_cons, raw, same]⟩

#print axioms checkedStructuralFrame
#print axioms reached_type_iff_model
#print axioms reached_type_same_source
#print axioms finite_rejection_iff_no_model

def holdsByKind (subject formal : Atom) : Bool :=
  formal == Atom.atomType || formal == getMetaType subject

theorem holds_by_kind_exact (subject formal : Atom) :
    holdsByKind subject formal = true ↔ ArgumentKindCut formal (getMetaType subject) := by
  rw [argumentKindCut_metaType_iff]
  simp [holdsByKind]

abbrev Parameters := List (Atom × Atom)
abbrev Witness (Presentation : Type := Frame) := SelectedTypePolicy × Presentation

/-- Already entered syntax and the branch-local binding presentation.
Neither the scheduler nor its proof requires a finite valuation. -/
structure Input (Presentation : Type) where
  expression : Atom
  operator : Atom
  arguments : List Atom
  expected : Atom
  caller : Presentation

def Input.ofSite (site : CallSite) : Input Frame :=
  ⟨site.expression, site.operator.erase, site.arguments.map Entry.Value.erase, site.expected, site.caller⟩

abbrev ArgumentFailure (Presentation : Type) := Atom → Atom → Atom → Nat → Presentation → Atom × Presentation

inductive Follow where
  | checkArguments (signature : SelectedTypePolicy) (position : Nat) (remaining : Parameters)
  | publish (signature : SelectedTypePolicy)

inductive Task (TypeCursor MatchCursor : Type) (Presentation : Type := Frame) where
  | arrow (signature : SelectedTypePolicy)
  | arguments (signature : SelectedTypePolicy) (position : Nat) (remaining : Parameters) (before : Presentation)
  | types (signature : SelectedTypePolicy) (position : Nat) (formal : Atom) (remaining : Parameters)
      (before : Presentation) (cursor : TypeCursor)
  | matches (follow : Follow) (cursor : MatchCursor) (ifEmpty : Option (Atom × Presentation))
  | rejected (diagnostic : Atom × Presentation)
  | accepted (witness : Witness Presentation)

def Follow.resume {TypeCursor MatchCursor Presentation : Type} (follow : Follow) (frame : Presentation) :
    Task TypeCursor MatchCursor Presentation :=
  match follow with
  | .checkArguments signature position remaining => .arguments signature position remaining frame
  | .publish signature => .accepted (signature, frame)

variable {TypeCursor MatchCursor Key Reply Presentation : Type}

abbrev Step (TypeCursor MatchCursor : Type) (Presentation : Type := Frame) :=
  DepthFirstQuery.Expansion (Task TypeCursor MatchCursor Presentation) (Atom × Presentation) (Witness Presentation)

def beginComparison (ports : Ports TypeCursor MatchCursor Key Reply Presentation)
    (thread : Supply) (before : Presentation) (left right : Atom) (follow : Follow) (ifEmpty : Atom × Presentation)
    (saved : List (Task TypeCursor MatchCursor Presentation)) : Program Key Reply (Step TypeCursor MatchCursor Presentation × Supply) :=
  map (fun
    | (none, reached) => (.unavailable, reached)
    | (some cursor, reached) => (.children (.matches follow cursor (some ifEmpty) :: saved), reached))
    (ports.beginMatches thread before left right)

def inspectOn (failure : ArgumentFailure Presentation) (site : Input Presentation)
    (ports : Ports TypeCursor MatchCursor Key Reply Presentation) (thread : Supply) :
    Task TypeCursor MatchCursor Presentation → Program Key Reply (Step TypeCursor MatchCursor Presentation × Supply)
  | .arrow signature =>
    if site.arguments.length = signature.argumentTypes.length then
      .pure (.children [.arguments signature 1 (site.arguments.zip signature.argumentTypes)
        site.caller], thread)
    else .pure (.rejected (mkError site.expression .incorrectNumberOfArguments, site.caller), thread)
  | .arguments signature _ [] before =>
    beginComparison ports thread before signature.returnType site.expected (.publish signature)
      (mkError site.expression (.badType site.expected signature.returnType), before) []
  | .arguments signature position ((subject, formal) :: remaining) before =>
    if holdsByKind subject formal then
      .pure (.children [.arguments signature (position + 1) remaining before], thread)
    else map (fun
      | (none, reached) => (.unavailable, reached)
      | (some cursor, reached) =>
        (.children [.types signature position formal remaining before cursor], reached))
        (ports.beginTypes thread before subject formal)
  | .types signature position formal remaining before cursor =>
    bind (ports.pullType thread cursor) fun
      | (.endOfStream, reached) => .pure (.children [], reached)
      | (.unavailable, reached) => .pure (.unavailable, reached)
      | (.item (.failure _ error) later, reached) =>
        .pure (.children [.rejected (error, before), .types signature position formal remaining before later], reached)
      | (.item (.type actual) later, reached) =>
        beginComparison ports reached before formal actual (.checkArguments signature (position + 1) remaining)
          (failure site.expression formal actual position before)
          [.types signature position formal remaining before later]
  | .matches follow cursor ifEmpty =>
    map (fun
      | (.endOfStream, reached) =>
        ((match ifEmpty with | none => .children [] | some reason => .rejected reason), reached)
      | (.unavailable, reached) => (.unavailable, reached)
      | (.item reachedFrame later, reached) =>
        (.children [follow.resume reachedFrame, .matches follow later none], reached))
      (ports.pullMatch thread cursor)
  | .rejected reason => .pure (.rejected reason, thread)
  | .accepted witness => .pure (.accepted witness, thread)

def inspect (policy : Policy) (site : CallSite) (ports : Ports TypeCursor MatchCursor Key Reply) :=
  inspectOn (argumentFailure policy) (.ofSite site) ports

def arrows (operators : List Inferred) : List (Task TypeCursor MatchCursor Presentation) :=
  operators.filterMap fun
    | .type actual => (FirstSuccessRecursiveStrategy.readPolicy actual).map .arrow
    | .failure _ _ => none

def operatorFailuresFor (caller : Presentation) (operators : List Inferred) : List (CallOffer Presentation) :=
  diagnosticOffers ((operators.filterMap Inferred.error?).map (·, caller))

def operatorFailures (site : CallSite) (operators : List Inferred) : List (CallOffer Frame) :=
  operatorFailuresFor site.caller operators

def offers (operators : List Inferred) : DepthFirstQuery.Decision (Atom × Presentation) (Witness Presentation) → List (CallOffer Presentation)
  | .selected (signature, frame) => [.invoke signature frame]
  | .exhausted reasons =>
    (if operators.any Inferred.permitsTuple then [.tuple] else []) ++ diagnosticOffers (preferredDiagnostics reasons)

inductive PlanResult (Presentation : Type := Frame) where
  | decided (offers : List (CallOffer Presentation))
  | paused
  | unavailable

def package (operators : List Inferred) : DepthFirstQuery.Result (Atom × Presentation) (Witness Presentation) → PlanResult Presentation
  | .decided decision => .decided (offers operators decision)
  | .paused => .paused
  | .unavailable => .unavailable

def planOn (failure : ArgumentFailure Presentation) (site : Input Presentation)
    (ports : Ports TypeCursor MatchCursor Key Reply Presentation) (fuel : Nat) (thread : Supply) :
    Program Key Reply (PlanResult Presentation × Supply) :=
  bind (ports.operators thread site.caller site.operator) fun
    | (none, reached) => .pure (.unavailable, reached)
    | (some family, reached) =>
      if family.all (fun item => item.error?.isSome) then .pure (.decided (operatorFailuresFor site.caller family), reached)
      else map (fun (result, final) => (package family result, final))
        (DepthFirstQuery.seek (inspectOn failure site ports) fuel reached (arrows family))

def plan (policy : Policy) (site : CallSite) (ports : Ports TypeCursor MatchCursor Key Reply) :=
  planOn (argumentFailure policy) (.ofSite site) ports

/-- The trace of the complete operator lookup is retained. No proof about
an unused operand or match suffix is required to justify a commitment. -/
inductive Search (store : Key → Reply) (failure : ArgumentFailure Presentation) (site : Input Presentation)
    (ports : Ports TypeCursor MatchCursor Key Reply Presentation) (thread : Supply) : List (CallOffer Presentation) → Supply → Prop where
  | operatorFailure {family reached} :
    (run store (ports.operators thread site.caller site.operator)).answer = (some family, reached) →
    family.all (fun item => item.error?.isSome) = true →
    Search store failure site ports thread (operatorFailuresFor site.caller family) reached
  | searched {family reached final decision} :
    (run store (ports.operators thread site.caller site.operator)).answer = (some family, reached) →
    family.all (fun item => item.error?.isSome) = false →
    DepthFirstQuery.First (fun thread task => (run store (inspectOn failure site ports thread task)).answer)
      reached (arrows family) decision final →
    Search store failure site ports thread (offers family decision) final

abbrev Selection (store : Key → Reply) (policy : Policy) (site : CallSite)
    (ports : Ports TypeCursor MatchCursor Key Reply) := Search store (argumentFailure policy) (.ofSite site) ports

theorem Search.unique {store : Key → Reply} {failure : ArgumentFailure Presentation} {site : Input Presentation}
    {ports : Ports TypeCursor MatchCursor Key Reply Presentation} {thread final final' : Supply}
    {offered offered' : List (CallOffer Presentation)}
    (first : Search store failure site ports thread offered final)
    (second : Search store failure site ports thread offered' final') :
    offered = offered' ∧ final = final' := by
  cases first with
  | operatorFailure read failed =>
    cases second with
    | operatorFailure also _ =>
      have same := read.symm.trans also
      simp only [Prod.mk.injEq, Option.some.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact ⟨rfl, rfl⟩
    | searched also live _ =>
      have same := read.symm.trans also
      simp only [Prod.mk.injEq, Option.some.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      rw [failed] at live
      cases live
  | searched read live found =>
    cases second with
    | operatorFailure also failed =>
      have same := read.symm.trans also
      simp only [Prod.mk.injEq, Option.some.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      rw [failed] at live
      cases live
    | searched also _ found' =>
      have same := read.symm.trans also
      simp only [Prod.mk.injEq, Option.some.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      obtain ⟨rfl, rfl⟩ := found.unique found'
      exact ⟨rfl, rfl⟩

theorem Search.commits {store : Key → Reply} {failure : ArgumentFailure Presentation} {site : Input Presentation}
    {ports : Ports TypeCursor MatchCursor Key Reply Presentation} {thread final : Supply}
    {offered : List (CallOffer Presentation)} {signature : SelectedTypePolicy} {activation : Presentation}
    (selected : Search store failure site ports thread offered final)
    (invocation : CallOffer.invoke signature activation ∈ offered) :
    offered = [.invoke signature activation] := by
  cases selected with
  | operatorFailure _ _ =>
    simp [operatorFailuresFor, diagnosticOffers, List.mem_map] at invocation
  | @searched family reached final decision _ _ _ =>
    cases decision with
    | selected witness =>
      rcases witness with ⟨chosen, frame⟩
      exact (List.mem_singleton.mp invocation).symm ▸ rfl
    | exhausted _ =>
      cases tuple : family.any Inferred.permitsTuple <;>
        simp [offers, tuple, diagnosticOffers, List.mem_map] at invocation

theorem planOn_exact (store : Key → Reply) (failure : ArgumentFailure Presentation) (site : Input Presentation)
    (ports : Ports TypeCursor MatchCursor Key Reply Presentation) (thread final : Supply) (offered : List (CallOffer Presentation)) :
    (∃ fuel, (run store (planOn failure site ports fuel thread)).answer = (.decided offered, final)) ↔
      Search store failure site ports thread offered final := by
  constructor
  · rintro ⟨fuel, observed⟩
    simp only [planOn, run_bind] at observed
    cases read : (run store (ports.operators thread site.caller site.operator)).answer with
    | mk family reached =>
      cases family with
      | none => simp [read, run] at observed
      | some family =>
        cases errors : family.all (fun item => item.error?.isSome) with
        | true =>
          simp only [read, errors, ↓reduceIte, run, Prod.mk.injEq, PlanResult.decided.injEq] at observed
          obtain ⟨rfl, rfl⟩ := observed
          exact .operatorFailure read errors
        | false =>
          simp only [read, errors, Bool.false_eq_true, ↓reduceIte, run_map] at observed
          cases searched : (run store (DepthFirstQuery.seek (inspectOn failure site ports) fuel reached
            (arrows family))).answer with
          | mk result finished =>
            cases result with
            | paused => simp [searched, package] at observed
            | unavailable => simp [searched, package] at observed
            | decided found =>
              simp only [searched, package, Prod.mk.injEq, PlanResult.decided.injEq] at observed
              obtain ⟨rfl, rfl⟩ := observed
              exact .searched read errors (DepthFirstQuery.reflect store _ fuel reached _ searched)
  · intro selected
    cases selected with
    | operatorFailure read errors =>
      exact ⟨0, by simp only [planOn, run_bind, read, errors, ↓reduceIte, run]⟩
    | searched read errors searched =>
      obtain ⟨fuel, searched⟩ := DepthFirstQuery.realize store _ searched
      exact ⟨fuel, by simp only [planOn, run_bind, read, errors, Bool.false_eq_true, ↓reduceIte, run_map, searched, package]⟩

theorem plan_exact (store : Key → Reply) (policy : Policy) (site : CallSite)
    (ports : Ports TypeCursor MatchCursor Key Reply) (thread final : Supply) (offered : List (CallOffer Frame)) :
    (∃ fuel, (run store (plan policy site ports fuel thread)).answer = (.decided offered, final)) ↔
      Selection store policy site ports thread offered final :=
  planOn_exact store (argumentFailure policy) (.ofSite site) ports thread final offered

theorem kept_arguments_do_not_read (store : Key → Reply) (policy : Policy) (site : CallSite)
    (ports : Ports TypeCursor MatchCursor Key Reply) (thread : Supply) (signature : SelectedTypePolicy)
    (position : Nat) (subject formal : Atom) (remaining : Parameters) (before : Frame)
    (kept : ArgumentKindCut formal (getMetaType subject)) :
    run store (inspect policy site ports thread (.arguments signature position ((subject, formal) :: remaining) before)) =
      ⟨(.children [.arguments signature (position + 1) remaining before], thread), []⟩ := by
  simp only [inspect, inspectOn, (holds_by_kind_exact subject formal).mpr kept, ↓reduceIte, run]

#print axioms holds_by_kind_exact
#print axioms renew_ordered_family
#print axioms Search.unique
#print axioms Search.commits
#print axioms planOn_exact
#print axioms plan_exact
#print axioms kept_arguments_do_not_read

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullApplicability
