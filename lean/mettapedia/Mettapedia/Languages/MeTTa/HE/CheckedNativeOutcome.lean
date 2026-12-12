module

public import Mettapedia.Languages.MeTTa.HE.CheckedAnnotatedDecision
public import Mettapedia.Languages.MeTTa.HE.CheckedRawRecord

/-!
# Checked preparation of grounded outcomes

One annotated unifier checks each producer occurrence's conjunction with
the caller. The chosen binding record is the concatenation of the two
constraint records. The certificate proves its theory and name support;
it is not supplied by the host. A proved incompatibility filters the
occurrence, but insufficient allowance declines the whole plan.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.CheckedNativeOutcome

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open Spec.Type.Presentation.BindingTheory
open Spec.Bindings.ScopeObservation (LogicalMergeRel bindingSatisfied_append_iff)

def conjoined (native caller : Bindings) : Bindings :=
  ⟨native.assignments ++ caller.assignments, native.equalities ++ caller.equalities⟩

def renewed (p : Policy) (native : Bindings) (before : Frame) (reached : Entry.Value.Environment)
    (proof : Entry.Value.UnifyRel p.rebuilding before.environment
      (Entry.Value.ofAtom (bindingLeftPacket native)) (Entry.Value.ofAtom (bindingRightPacket native)) reached) :
    { after : Frame // Frame.NativeRenewRel p native before after } :=
  let output := conjoined native before.bindings
  let certified : ReadoutCertificate output (Entry.Value.eraseEnvironment reached) := by
    apply ReadoutCertificate.of_normal_theory (proof.output_normal before.certified.normal)
    intro valuation
    rw [proof.solutions before.certified.normal valuation, before.certified.theory valuation,
      Entry.Value.erase_ofAtom, Entry.Value.erase_ofAtom, bindingPacket_equation_iff]
    exact and_comm.trans (bindingSatisfied_append_iff valuation native before.bindings).symm
  let merged : LogicalMergeRel native before.bindings output := ⟨BindingSourceAgreement.refl _, certified.satisfiable⟩
  ⟨⟨output, reached, certified⟩, .merged merged proof⟩

inductive Renewal (p : Policy) (native : Bindings) (before : Frame) where
  | kept (after : Frame) (valid : Frame.NativeRenewRel p native before after)
  | rejected (conflict : ¬∃ output, LogicalMergeRel native before.bindings output)

def renew (p : Policy) (native : Bindings) (before : Frame) (allowance : Nat) :
    Option (Renewal p native before) :=
  match CheckedAnnotatedDecision.check p.rebuilding allowance before.environment
    (Entry.Value.ofAtom (bindingLeftPacket native)) (Entry.Value.ofAtom (bindingRightPacket native)) with
  | .deferred => none
  | .solved output proof =>
    let answer := renewed p native before output proof
    some (.kept answer.val answer.property)
  | .conflict impossible =>
    some (.rejected (fun ⟨_, merged⟩ => by
      obtain ⟨after, _, proof⟩ := Frame.NativeRenewRel.of_logical_merge (policy := p) before merged
      cases proof with
      | merged _ unified => exact impossible _ unified))

def rows (p : Policy) (dispatch : Spec.Eval.GroundedDispatch) (operator : Atom)
    (arguments : List Atom) (before : Frame) (allowance : Nat) :
    (produced : List (Entry.Value × Bindings)) →
      Option { results : List Result // NativeRowsRel p dispatch operator arguments before produced results }
  | [] => some ⟨[], .nil⟩
  | first :: rest => do
    let updated ← renew p first.2 before allowance
    let later ← rows p dispatch operator arguments before allowance rest
    match updated with
    | .kept after valid =>
      some ⟨(nativeValue p dispatch operator arguments after first.1, after) :: later.val, .cons valid later.property⟩
    | .rejected impossible => some ⟨later.val, .rejected impossible later.property⟩

def plan (p : Policy) (dispatch : Spec.Eval.GroundedDispatch) (operator : Atom) (arguments : List Atom)
    (original : Entry.Value) (expected : Option Atom) (before : Frame) (allowance : Nat) :
    (outcome : GroundedResult Entry.Value) →
      Option { reply : NativeReplyPlan // NativeOutcomeRel p dispatch operator arguments original expected before outcome reply }
  | .ok [] => some ⟨_, .empty⟩
  | .ok (first :: rest) => do
    let checked ← rows p dispatch operator arguments before allowance (first :: rest)
    return ⟨NativeReplyPlan.afterRows before checked.val, .success checked.property⟩
  | .runtimeError message => some ⟨_, .runtimeError message⟩
  | .noReduce => some ⟨_, .noReduce⟩
  | .incorrectArgument => some ⟨_, .incorrectArgument⟩

theorem renew_eventually (p : Policy) (native : Bindings) (before : Frame) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ verdict, renew p native before allowance = some verdict := by
  let lhs := Entry.Value.ofAtom (bindingLeftPacket native)
  let rhs := Entry.Value.ofAtom (bindingRightPacket native)
  obtain ⟨lower, ready⟩ := CheckedAnnotatedDecision.check_eventually p.rebuilding before.environment lhs rhs before.certified.normal
  refine ⟨lower, fun allowance enough => ?_⟩
  have decided := ready allowance enough
  cases checked : CheckedAnnotatedDecision.check p.rebuilding allowance before.environment lhs rhs with
  | deferred => exact (decided checked).elim
  | solved _ _ | conflict _ =>
    have verdict := checked
    dsimp only [lhs, rhs] at verdict
    simp only [renew, verdict]
    exact ⟨_, rfl⟩

theorem rows_eventually (p : Policy) (dispatch : Spec.Eval.GroundedDispatch) (operator : Atom)
    (arguments : List Atom) (before : Frame) (produced : List (Entry.Value × Bindings)) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ checked, rows p dispatch operator arguments before allowance produced = some checked := by
  induction produced with
  | nil => exact ⟨0, fun _ _ => ⟨_, rfl⟩⟩
  | cons first rest ih =>
    obtain ⟨m, front⟩ := renew_eventually p first.2 before
    obtain ⟨n, back⟩ := ih
    refine ⟨max m n, fun allowance enough => ?_⟩
    obtain ⟨verdict, computed⟩ := front allowance ((Nat.le_max_left _ _).trans enough)
    obtain ⟨checked, remaining⟩ := back allowance ((Nat.le_max_right _ _).trans enough)
    cases verdict <;> simp only [rows, computed, remaining, bind, Option.bind_some] <;> exact ⟨_, rfl⟩

/-- The entire finite producer batch can be planned, even when deciding it
requires rejecting an inconsistent occurrence. -/
theorem plan_eventually (p : Policy) (dispatch : Spec.Eval.GroundedDispatch) (operator : Atom) (arguments : List Atom)
    (original : Entry.Value) (expected : Option Atom) (before : Frame) (outcome : GroundedResult Entry.Value) :
    ∃ lower, ∀ allowance, lower ≤ allowance →
      ∃ checked, plan p dispatch operator arguments original expected before allowance outcome = some checked := by
  cases outcome with
  | ok produced =>
    cases produced with
    | nil => exact ⟨0, fun _ _ => ⟨_, rfl⟩⟩
    | cons first rest =>
      obtain ⟨lower, ready⟩ := rows_eventually p dispatch operator arguments before (first :: rest)
      refine ⟨lower, fun allowance enough => ?_⟩
      obtain ⟨checked, computed⟩ := ready allowance enough
      simp only [plan, computed, bind, Option.bind_some]
      exact ⟨_, rfl⟩
  | runtimeError _ | noReduce | incorrectArgument => exact ⟨0, fun _ _ => ⟨_, rfl⟩⟩

/-- All freedoms in a renewed frame are binding-record presentations. The
reached annotated environment is exact, and the support as well as the
solution theory is preserved. -/
theorem renew_agrees {p : Policy} {native : Bindings} {before left right : Frame}
    (first : Frame.NativeRenewRel p native before left) (second : Frame.NativeRenewRel p native before right) :
    left.environment = right.environment ∧ BindingSourceAgreement left.bindings right.bindings := by
  cases first with
  | merged firstBinding firstRead =>
    cases second with
    | merged secondBinding secondRead =>
      exact ⟨CheckedAnnotatedUnification.environment_unique firstRead secondRead,
        firstBinding.1.trans secondBinding.1.symm⟩

abbrev ResultAgreement (left right : Result) : Prop :=
  left.1 = right.1 ∧ left.2.environment = right.2.environment ∧ BindingSourceAgreement left.2.bindings right.2.bindings

abbrev PlanAgreement (first second : NativeReplyPlan) : Prop :=
  match first, second with
  | .done left, .done right | .resume left, .resume right => List.Forall₂ ResultAgreement left right
  | _, _ => False

theorem result_same (value : Result) : ResultAgreement value value :=
  ⟨rfl, rfl, BindingSourceAgreement.refl _⟩

theorem rows_agree {p : Policy} {dispatch : Spec.Eval.GroundedDispatch} {operator : Atom}
    {arguments : List Atom} {before : Frame} {produced : List (Entry.Value × Bindings)} {left right : List Result}
    (source : NativeRowsRel p dispatch operator arguments before produced left)
    (compiled : NativeRowsRel p dispatch operator arguments before produced right) :
    List.Forall₂ ResultAgreement left right := by
  induction source generalizing right with
  | nil => cases compiled; exact .nil
  | cons earlier _ ih =>
    cases compiled with
    | cons later rest =>
      have agree := renew_agrees earlier later
      apply List.Forall₂.cons _ (ih rest)
      refine ⟨?_, agree.1, agree.2⟩
      unfold nativeValue
      cases dispatch.bindingMode operator arguments <;> simp only [Frame.read, agree.1]
    | rejected impossible _ =>
      cases earlier with
      | merged existsMerge _ => exact (impossible ⟨_, existsMerge⟩).elim
  | rejected impossible _ ih =>
    cases compiled with
    | cons legal _ =>
      cases legal with
      | merged existsMerge _ => exact (impossible ⟨_, existsMerge⟩).elim
    | rejected _ rest => exact ih rest

private theorem afterRows_agree {before other : Frame} {left right : List Result}
    (frames : before.environment = other.environment ∧ BindingSourceAgreement before.bindings other.bindings)
    (rowsAgree : List.Forall₂ ResultAgreement left right) :
    PlanAgreement (NativeReplyPlan.afterRows before left) (NativeReplyPlan.afterRows other right) := by
  cases rowsAgree with
  | nil => exact .cons ⟨rfl, frames⟩ .nil
  | cons first rest => exact .cons first rest

/-- Once the host has returned the same primitive outcome, contextual
preparation respects a different presentation of the caller's bindings.
This law does not assert that the host itself ignores representation. -/
theorem plans_agree_before {p : Policy} {dispatch : Spec.Eval.GroundedDispatch} {operator : Atom}
    {arguments : List Atom} {before other : Frame} {original : Entry.Value} {expected : Option Atom}
    {outcome : GroundedResult Entry.Value} {left right : NativeReplyPlan}
    (environment : before.environment = other.environment)
    (bindings : BindingSourceAgreement before.bindings other.bindings)
    (source : NativeOutcomeRel p dispatch operator arguments original expected before outcome left)
    (compiled : NativeOutcomeRel p dispatch operator arguments original expected other outcome right) :
    PlanAgreement left right := by
  cases outcome with
  | ok _ =>
    obtain ⟨_, walked, rfl⟩ := NativeOutcomeRel.ok_iff_rows.mp source
    obtain ⟨_, computed, rfl⟩ := NativeOutcomeRel.ok_iff_rows.mp compiled
    have representation : before.represent other.bindings bindings = other := by
      cases before
      cases other
      simp only [Frame.represent, Frame.mk.injEq, true_and]
      exact environment
    have sameInput := (NativeRowsRel.represent_before_iff bindings).mp (representation.symm ▸ computed)
    exact afterRows_agree ⟨environment, bindings⟩ (rows_agree walked sameInput)
  | runtimeError _ | noReduce | incorrectArgument =>
    cases source
    cases compiled
    exact .cons ⟨rfl, environment, bindings⟩ .nil

theorem plans_agree {p : Policy} {dispatch : Spec.Eval.GroundedDispatch} {operator : Atom}
    {arguments : List Atom} {before : Frame} {original : Entry.Value} {expected : Option Atom}
    {outcome : GroundedResult Entry.Value} {left right : NativeReplyPlan}
    (source : NativeOutcomeRel p dispatch operator arguments original expected before outcome left)
    (compiled : NativeOutcomeRel p dispatch operator arguments original expected before outcome right) :
    PlanAgreement left right :=
  plans_agree_before rfl (BindingSourceAgreement.refl _) source compiled

def planRecords : NativeReplyPlan → List Bindings
  | .done results | .resume results => results.map (fun result => result.2.bindings)

private theorem rows_represented {p : Policy} {dispatch : Spec.Eval.GroundedDispatch} {operator : Atom}
    {arguments : List Atom} {before : Frame} {produced : List (Entry.Value × Bindings)} {first second : List Result}
    (source : NativeRowsRel p dispatch operator arguments before produced first)
    (paired : List.Forall₂ ResultAgreement first second) :
    NativeRowsRel p dispatch operator arguments before produced second := by
  induction source generalizing second with
  | nil => cases paired; exact .nil
  | @cons head heads after tail renewed rows ih =>
    cases paired with
    | @cons _ selected _ suffix same related =>
      have lifted : Frame.NativeRenewRel p head.2 before selected.2 := by
        cases renewed with
        | merged logical annotated =>
          exact .merged ⟨same.2.2.symm.trans logical.1, selected.2.certified.satisfiable⟩ (same.2.1 ▸ annotated)
      have value : nativeValue p dispatch operator arguments selected.2 head.1 = selected.1 := by
        have environment : after.environment = selected.2.environment := same.2.1
        rw [← same.1]
        unfold nativeValue
        cases dispatch.bindingMode operator arguments with
        | raw => rfl
        | materialized => simp only [Frame.read, environment]
      have result : (nativeValue p dispatch operator arguments selected.2 head.1, selected.2) = selected :=
        Prod.ext value rfl
      exact result ▸ .cons lifted (ih related)
  | rejected absent _ ih => exact .rejected absent (ih paired)

theorem resumed_represented {p : Policy} {dispatch : Spec.Eval.GroundedDispatch} {operator : Atom}
    {arguments : List Atom} {original : Entry.Value} {expected : Option Atom} {before : Frame}
    {outcome : GroundedResult Entry.Value} {first second : List Result}
    (source : NativeOutcomeRel p dispatch operator arguments original expected before outcome (.resume first))
    (paired : List.Forall₂ ResultAgreement first second) :
    NativeOutcomeRel p dispatch operator arguments original expected before outcome (.resume second) := by
  cases outcome with
  | ok produced =>
    obtain ⟨kept, checked, shape⟩ := NativeOutcomeRel.ok_iff_rows.mp source
    cases kept with
    | nil => cases shape
    | cons head tail =>
      obtain rfl := NativeReplyPlan.resume.inj shape
      cases paired with
      | cons entry rest =>
        exact NativeOutcomeRel.ok_iff_rows.mpr ⟨_, rows_represented checked (.cons entry rest), rfl⟩
  | runtimeError _ | noReduce | incorrectArgument => cases source

private theorem done_unchanged {p : Policy} {dispatch : Spec.Eval.GroundedDispatch} {operator : Atom}
    {arguments : List Atom} {original : Entry.Value} {expected : Option Atom} {before : Frame}
    {outcome : GroundedResult Entry.Value} {results : List Result}
    (source : NativeOutcomeRel p dispatch operator arguments original expected before outcome (.done results)) :
    ∃ value, results = [(value, before)] := by
  cases outcome with
  | ok produced =>
    obtain ⟨kept, _, shape⟩ := NativeOutcomeRel.ok_iff_rows.mp source
    cases kept with
    | nil => exact ⟨_, NativeReplyPlan.done.inj shape⟩
    | cons _ _ => cases shape
  | runtimeError _ | noReduce | incorrectArgument => cases source; exact ⟨_, rfl⟩

def selectResults (allowance : Nat) :
    (before : List Result) → (records : List Bindings) →
      Option {after : List Result // after.map (fun result => result.2.bindings) = records ∧
        List.Forall₂ ResultAgreement before after}
  | [], [] => some ⟨[], rfl, .nil⟩
  | first :: rest, record :: records => do
    let after ← CheckedRawRecord.select first.2 record allowance
    let tail ← selectResults allowance rest records
    return ⟨(first.1, after.val) :: tail.val, congrArg₂ List.cons after.property.1 tail.property.1,
      .cons ⟨rfl, after.property.2.environment, after.property.2.bindings⟩ tail.property.2⟩
  | _, _ => none

private theorem exact_frame {first second : Frame} (bindings : first.bindings = second.bindings)
    (environment : first.environment = second.environment) : first = second := by
  cases first
  cases second
  cases bindings
  cases environment
  rfl

private theorem selectResults_eventually {before after : List Result}
    (same : List.Forall₂ ResultAgreement before after) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ accepted,
      selectResults allowance before (after.map (fun item => item.2.bindings)) = some accepted ∧ accepted.val = after := by
  induction same with
  | nil => exact ⟨0, fun _ _ => ⟨_, rfl, rfl⟩⟩
  | @cons old new earlier later agreed tail ih =>
    obtain ⟨headFuel, headReady⟩ := CheckedRawRecord.select_eventually old.2 new.2.bindings agreed.2.2
    obtain ⟨restFuel, restReady⟩ := ih
    refine ⟨max headFuel restFuel, fun allowance enough => ?_⟩
    obtain ⟨head, computed⟩ := headReady allowance ((Nat.le_max_left ..).trans enough)
    obtain ⟨tail, done, remaining⟩ := restReady allowance ((Nat.le_max_right ..).trans enough)
    have environment := head.property.2.environment.symm.trans agreed.2.1
    have frame : head.val = new.2 := exact_frame head.property.1 environment
    let assembled := (old.1, head.val) :: tail.val
    have exactRecords : assembled.map (fun item => item.2.bindings) =
        (new :: later).map (fun item => item.2.bindings) :=
      congrArg₂ List.cons head.property.1 tail.property.1
    have agrees : List.Forall₂ ResultAgreement (old :: earlier) assembled :=
      .cons ⟨rfl, head.property.2.environment, head.property.2.bindings⟩ tail.property.2
    refine ⟨⟨assembled, exactRecords, agrees⟩, ?_, congrArg₂ List.cons (Prod.ext agreed.1 frame) remaining⟩
    change selectResults allowance (old :: earlier) (new.2.bindings :: later.map (fun item => item.2.bindings)) = _
    simp only [selectResults, computed, done, Bind.bind, Option.bind, pure, assembled]

/-- A proposal only re-presents surviving rows of the very same
primitive result. Terminal fallback/error values carry the caller
unchanged and do not admit a new record. -/
def selectPlan {p : Policy} {dispatch : Spec.Eval.GroundedDispatch} {operator : Atom} {arguments : List Atom}
    {original : Entry.Value} {expected : Option Atom} {before : Frame} {outcome : GroundedResult Entry.Value}
    (allowance : Nat) (records : List Bindings) :
    (base : NativeReplyPlan) → NativeOutcomeRel p dispatch operator arguments original expected before outcome base →
      Option {chosen : NativeReplyPlan // NativeOutcomeRel p dispatch operator arguments original expected before outcome chosen ∧
        planRecords chosen = records}
  | .done results, permitted =>
    if holds : planRecords (.done results) = records then some ⟨_, permitted, holds⟩ else none
  | .resume results, permitted => do
    let new ← selectResults allowance results records
    return ⟨.resume new.val, resumed_represented permitted new.property.2, new.property.1⟩

/-- Once the producer batch has been checked at this request, every
legal presentation of its continuations is reachable with finite fuel. -/
theorem selectPlan_eventually {p : Policy} {dispatch : Spec.Eval.GroundedDispatch} {operator : Atom} {arguments : List Atom}
    {original : Entry.Value} {expected : Option Atom} {before : Frame} {outcome : GroundedResult Entry.Value}
    {first second : NativeReplyPlan}
    (base : NativeOutcomeRel p dispatch operator arguments original expected before outcome first)
    (source : NativeOutcomeRel p dispatch operator arguments original expected before outcome second) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ accepted,
      selectPlan allowance (planRecords second) first base = some accepted ∧ accepted.val = second := by
  have same := plans_agree base source
  cases first <;> cases second
  case done.resume => exact same.elim
  case resume.done => exact same.elim
  case done.done old new =>
    obtain ⟨originalValue, rfl⟩ := done_unchanged base
    obtain ⟨actualValue, rfl⟩ := done_unchanged source
    cases same with
    | cons value _ =>
      have payload : originalValue = actualValue := value.1
      subst actualValue
      refine ⟨0, fun _ _ => ⟨⟨.done [(originalValue, before)], base, rfl⟩, ?_, rfl⟩⟩
      simp [selectPlan]
  case resume.resume old new =>
    obtain ⟨lower, ready⟩ := selectResults_eventually same
    refine ⟨lower, fun allowance enough => ?_⟩
    obtain ⟨accepted, found, same⟩ := ready allowance enough
    simp only [selectPlan, planRecords, found, Bind.bind, Option.bind, pure]
    exact ⟨_, rfl, congrArg NativeReplyPlan.resume same⟩

end Mettapedia.Languages.MeTTa.HE.CheckedNativeOutcome
