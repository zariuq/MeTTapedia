import Mettapedia.Languages.MeTTa.HE.CheckedPrimitiveUnify
import Mettapedia.Languages.MeTTa.HE.RawAliasPresentation
import Mettapedia.Languages.MeTTa.HE.CheckedNativeOutcome
import Mettapedia.Languages.MeTTa.SpaceTheory.HEExecutablePorts

/-! The minimal instruction chooses its immediate continuation. It neither
evaluates its operands nor handles a context, snapshot or host request.
Unification offers the principal record and the certified single-edge
alternatives. Later raw type comparisons still see the selected record. -/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEMinimalOffers

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE.RawAliasPresentation (alternatives candidate_transport)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps (UnifyNoMatchRel UnifyCandidateRel)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Task Continuation)
open HEFocused (Focus Leaf Parent NativeRequest)
open HEMinimalEntry (Plan)
open HENativeOnTransform (Presentation atom workFields)
open Mettapedia.Languages.MeTTa.HE.ContextualData (taskData)
open HEBodyReturnOnTransform (replyData scheduleRead schedule_read_exact ambient frameData outcome_exact)
open HEControlOnTransform (PrimitiveFamily primitiveRule encodeFocus rules operations)
open Mettapedia.Languages.MeTTa.HE.CheckedNativeOutcome (ResultAgreement)
open Mettapedia.Languages.MeTTa.HE.CheckedPrimitiveUnify (check candidates_agree)
open Mettapedia.Languages.MeTTa.HE.CheckedAnnotatedUnification (environment_unique)
open Mettapedia.GSLT.Compilation.Uniform
open PureContinuationRules (Width)
open StateRulesOnTheStep (packet fields)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (Offer listedRelation)

inductive LeafAgreement : Leaf → Leaf → Prop where
  | exact (work : Leaf) : LeafAgreement work work
  | returning {first second : List Result} : List.Forall₂ ResultAgreement first second →
      LeafAgreement (.returning first) (.returning second)

structure Candidate (dispatch : GroundedDispatch) (p : Policy) (task : Task) where
  body : Leaf
  front : List Continuation
  licensed : Plan dispatch p task body front

structure Catalogue (dispatch : GroundedDispatch) (p : Policy) (task : Task) where
  body : Leaf
  front : List Continuation
  licensed : Plan dispatch p task body front
  covers : ∀ other frames, Plan dispatch p task other frames → LeafAgreement other body ∧ frames = front
  alternatives : List (Candidate dispatch p task)

def Catalogue.primary {dispatch : GroundedDispatch} {p : Policy} {task : Task}
    (catalogue : Catalogue dispatch p task) : Candidate dispatch p task :=
  ⟨catalogue.body, catalogue.front, catalogue.licensed⟩

def Catalogue.candidates {dispatch : GroundedDispatch} {p : Policy} {task : Task}
    (catalogue : Catalogue dispatch p task) : List (Candidate dispatch p task) :=
  catalogue.primary :: catalogue.alternatives

private theorem read_agrees (p : Policy) (value : Entry.Value) {first second : Frame}
    (environment : first.environment = second.environment) : first.read p value = second.read p value := by
  simp only [Frame.read, environment]

private theorem ordered {dispatch : GroundedDispatch} {p : Policy} {a b : Task} {body other : Leaf}
    {front frames : List Continuation} (licensed : Plan dispatch p a body front)
    (planned : Plan dispatch p b other frames) (same : b = a) : LeafAgreement other body ∧ frames = front := by
  cases licensed <;> cases planned
  all_goals
    simp only [Task.minimal.injEq, Entry.Value.expression.injEq, List.cons.injEq,
      Entry.Value.symbol.injEq, Entry.Value.var.injEq, reduceCtorEq, String.reduceEq,
      true_and, and_true, false_and, and_false] at same
  all_goals
    rcases same with ⟨rfl, rfl, rfl, syntaxEq, rfl⟩
    repeat rcases syntaxEq with ⟨_, syntaxEq⟩
    subst_vars
    try exact ⟨.exact _, rfl⟩
  all_goals first
    | exact False.elim (show False from ‹UnifyNoMatchRel _ _ _› _ ‹UnifyCandidateRel _ _ _ _›)
    | exact False.elim (show False from ‹_ ≠ 4› rfl)
    | exfalso
      have stopped := ‹Minimal.embeddedInstruction _ = false›
      simp [Minimal.embeddedInstruction, Entry.Value.erase] at stopped
    | refine ⟨.returning (.cons ⟨?_, ?_, ?_⟩ .nil), rfl⟩
      · exact read_agrees p _ (environment_unique (by assumption) (by assumption))
      · exact environment_unique (by assumption) (by assumption)
      · exact candidates_agree (by assumption) (by assumption)

private def single {dispatch : GroundedDispatch} {p : Policy} {task : Task} {body : Leaf} {front : List Continuation}
    (licensed : Plan dispatch p task body front) : Catalogue dispatch p task :=
  ⟨body, front, licensed, fun _ _ plan => ordered licensed plan rfl, []⟩

private def unifyOffer (dispatch : GroundedDispatch) (p : Policy) (live : List Atom) (scope : List String)
    (caller : Option Atom) (status : Entry.Status) (activation : Frame) (allowance : Nat) (tail : List Entry.Value) :
    Option (Catalogue dispatch p (.minimal live scope caller (.expression status (.symbol "unify" :: tail)) activation)) :=
  if bad : tail.length ≠ 4 then some (single (.badArity bad))
  else match tail with
    | [target, pattern, yes, no] => do
      let checked ← check p activation target pattern allowance
      match checked with
      | .missed negative => return single (.noMatch negative)
      | .matched after positive annotated =>
        let canonical := single (.unify (yes := yes) (no := no) positive annotated)
        return { canonical with alternatives := (alternatives after).map fun alternate =>
          ⟨_, _, .unify (candidate_transport alternate.property positive)
            (by simpa only [← alternate.property.environment] using annotated)⟩ }
    | _ => none

private def instruction (dispatch : GroundedDispatch) (p : Policy) (live : List Atom) (scope : List String)
    (caller : Option Atom) (activation : Frame) (allowance : Nat) : (value : Entry.Value) →
    Option (Catalogue dispatch p (.minimal live scope caller value activation))
  | .expression _ [.symbol "eval", _] => some (single .eval)
  | .expression _ [.symbol "chain", _, .var _, _] => some (single .chain)
  | .expression status (.symbol "unify" :: tail) => unifyOffer dispatch p live scope caller status activation allowance tail
  | .expression _ [.symbol "cons-atom", _, .expression _ _] => some (single .cons)
  | .expression _ [.symbol "decons-atom", .expression _ (_ :: _)] => some (single .decons)
  | .expression _ [.symbol "function", .expression _ _] => some (single (.function rfl))
  | _ => none

def compile (dispatch : GroundedDispatch) (p : Policy) (allowance : Nat) :
    (task : Task) → Option (Catalogue dispatch p task)
  | .minimal live scope caller value activation =>
    if bare : Minimal.embeddedInstruction value.erase = false then
      some (single (.data bare))
    else instruction dispatch p live scope caller activation allowance value
  | _ => none

/-- A concrete selection is checked only at the primitive that can
produce it. No other instruction ignores a proposed raw record. -/
def compileSelected (dispatch : GroundedDispatch) (p : Policy) (allowance : Nat)
    (record : Mettapedia.Languages.MeTTa.HE.Bindings) :
    (task : Task) → Option (Catalogue dispatch p task)
  | .minimal _ _ _ (.expression _ [.symbol "unify", target, pattern, _, _]) before =>
    (Mettapedia.Languages.MeTTa.HE.CheckedPrimitiveUnify.select p before target pattern record allowance).map
      (fun accepted => single (.unify accepted.source accepted.annotated))
  | _ => none

theorem compileSelected_eventually (dispatch : GroundedDispatch) (p : Policy)
    (live : List Atom) (scope : List String) (caller : Option Atom) (status : Entry.Status)
    (target pattern yes no : Entry.Value) (before after : Frame)
    (source : UnifyCandidateRel target.erase pattern.erase before.bindings after.bindings)
    (annotated : Entry.Value.UnifyRel p.rebuilding before.environment target pattern after.environment) :
    let task := Task.minimal live scope caller (.expression status [.symbol "unify", target, pattern, yes, no]) before
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ catalogue,
      compileSelected dispatch p allowance after.bindings task = some catalogue ∧
      catalogue.body = .returning [(after.read p yes, after)] ∧ catalogue.front = [] := by
  obtain ⟨lower, finished⟩ := Mettapedia.Languages.MeTTa.HE.CheckedPrimitiveUnify.select_eventually source annotated
  refine ⟨lower, fun allowance enough => ?_⟩
  obtain ⟨accepted, selected, reached⟩ := finished allowance enough
  simp only [compileSelected, selected, Option.map_some]
  exact ⟨_, rfl, by simp only [single, reached], rfl⟩

/-- Each basic plan can be compiled with its exact output. A successful
unification proposes its raw record; a negative one proves absence. -/
theorem compile_plan (dispatch : GroundedDispatch) (p : Policy) {task : Task} {body : Leaf}
    {front : List Continuation} (planned : Plan dispatch p task body front) :
    ∃ proposed : Option Mettapedia.Languages.MeTTa.HE.Bindings, ∃ fuel catalogue,
      (match proposed with
      | none => compile dispatch p fuel task
      | some record => compileSelected dispatch p fuel record task) = some catalogue ∧
      catalogue.body = body ∧ catalogue.front = front := by
  cases planned with
  | data bare =>
    refine ⟨none, 0, ?_⟩
    simp only [compile, dif_pos bare]
    exact ⟨_, rfl, rfl, rfl⟩
  | @unify live scope caller status target pattern yes no before after allowed annotated =>
    obtain ⟨lower, ready⟩ := compileSelected_eventually dispatch p live scope caller status target pattern yes no before after
      allowed annotated
    exact ⟨some after.bindings, lower, ready lower le_rfl⟩
  | @noMatch live scope caller status target pattern yes no before absent =>
    obtain ⟨fuel, ready⟩ := Mettapedia.Languages.MeTTa.HE.CheckedPrimitiveUnify.check_missed_eventually
      p before target pattern absent
    refine ⟨none, fuel, ?_⟩
    simp only [compile, Entry.Value.erase, List.map_cons, List.map_nil]
    have embedded : Minimal.embeddedInstruction
        (.expression [.symbol "unify", target.erase, pattern.erase, yes.erase, no.erase]) ≠ false := by
      simp [Minimal.embeddedInstruction]
    simp only [dif_neg embedded, instruction, unifyOffer]
    have arity : ¬([target, pattern, yes, no].length ≠ 4) := by simp
    simp only [dif_neg arity, ready fuel le_rfl, bind, Option.bind_some]
    exact ⟨_, rfl, rfl, rfl⟩
  | badArity wrong =>
    refine ⟨none, 0, ?_⟩
    simp only [compile, Entry.Value.erase, List.map_cons]
    have embedded : ∀ rest, Minimal.embeddedInstruction (.expression (.symbol "unify" :: rest)) ≠ false := by
      intro rest
      simp [Minimal.embeddedInstruction]
    simp only [dif_neg (embedded _), instruction, unifyOffer, dif_pos wrong]
    exact ⟨_, rfl, rfl, rfl⟩
  | function shape =>
    subst_vars
    exact ⟨none, 0, single (.function rfl), by simp [compile, instruction, Entry.Value.erase, Minimal.embeddedInstruction],
      rfl, rfl⟩
  | eval => exact ⟨none, 0, single .eval, by simp [compile, instruction, Entry.Value.erase, Minimal.embeddedInstruction], rfl, rfl⟩
  | chain => exact ⟨none, 0, single .chain, by simp [compile, instruction, Entry.Value.erase, Minimal.embeddedInstruction], rfl, rfl⟩
  | cons => exact ⟨none, 0, single .cons, by simp [compile, instruction, Entry.Value.erase, Minimal.embeddedInstruction], rfl, rfl⟩
  | decons => exact ⟨none, 0, single .decons, by simp [compile, instruction, Entry.Value.erase, Minimal.embeddedInstruction], rfl, rfl⟩

variable {Context World : Type}

private def family : PrimitiveFamily := .plain

private def offerAt (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (task : Task) (candidate : Candidate env.dispatch p task) (width : Width)
    (size : candidate.front.length = width.slots.length) : Offer (operations code env p) :=
  ⟨family.port width, [atom (taskData task)], replyData candidate.body candidate.front, by
    have read := (schedule_read_exact (Plan env.dispatch p) width task (replyData candidate.body candidate.front)).mpr
      ⟨candidate.body, candidate.front, candidate.licensed, size, rfl⟩
    cases width <;> exact read⟩

def offers (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (task : Task) (catalogue : Catalogue env.dispatch p task) : List (Offer (operations code env p)) :=
  catalogue.candidates.flatMap fun candidate => ([.direct, .one] : List Width).filterMap fun width =>
    if size : candidate.front.length = width.slots.length then some (offerAt code env p task candidate width size) else none

private theorem request_tag (code : Presentation Context World) {dispatch : GroundedDispatch} {p : Policy}
    {task : Task} {body : Leaf} {front : List Continuation} (plan : Plan dispatch p task body front)
    (notNative : NativeRequest.recognize task = none) (notScoped : HEContextEntry.Request.recognize task = none)
    (notSnapshot : HESnapshotEntry.covered task = false) (world : World) (scope : Context)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result) :
    encodeFocus code ⟨world, scope, .work task, stack, parents, emitted⟩ =
      packet family.tag (workFields code task world scope stack parents emitted) := by
  rw [HEControlOnTransform.encode_ordinary code task world scope stack parents emitted notNative notScoped]
  cases plan <;> simp only [HENativeOnTransform.ordinaryAtom, HENativeOnTransform.ordinaryTag,
    notSnapshot, Bool.false_eq_true, if_false, family, PrimitiveFamily.tag]

theorem fires_member (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (task : Task) (catalogue : Catalogue env.dispatch p task)
    {candidate : Candidate env.dispatch p task} (present : candidate ∈ catalogue.candidates)
    (notNative : NativeRequest.recognize task = none) (notScoped : HEContextEntry.Request.recognize task = none)
    (notSnapshot : HESnapshotEntry.covered task = false) (world : World) (scope : Context)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    {physical : Store Expr} (ready : physical.WellFormed)
    (shown : Rows.bagOf physical = {encodeFocus code ⟨world, scope, .work task, stack, parents, emitted⟩}) :
    HEExecutablePorts.EncodedFiring code (offers code env p task catalogue) physical
      ⟨world, scope, candidate.body, candidate.front ++ stack, parents, emitted⟩ := by
  obtain ⟨width, size⟩ := PureContinuationRules.width_of_length candidate.licensed.frames_bound
  have short : width.slots.length ≤ 1 := size ▸ candidate.licensed.frames_bound
  have uses : width ∈ ([.direct, .one] : List Width) := by cases width <;> simp_all [Width.slots]
  have fragment : Rows.Fragment rules :=
    ⟨fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).1,
      fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).2.1,
      fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).2.2⟩
  have contains : primitiveRule family width ∈ rules := by
    cases width <;> simp_all [rules, HEControlOnTransform.primitiveRules, family]
  let one := offerAt code env p task candidate width size
  have listed : listedRelation (offers code env p task catalogue) (family.port width)
      [atom (taskData task)] (replyData candidate.body candidate.front) :=
    ⟨one, List.mem_flatMap.mpr ⟨candidate, present, List.mem_filterMap.mpr ⟨width, uses, dif_pos size⟩⟩,
      rfl, rfl, rfl⟩
  apply FinitePortQueries.realizes_listed_step _ fragment ready contains
  rw [shown, request_tag code candidate.licensed notNative notScoped notSnapshot world scope stack parents emitted]
  let here := ambient code world scope stack parents emitted (atom (taskData task))
  apply (PureContinuationRules.step_exact _ (.schedule family.tag) (family.port width) width here _).mpr
  refine ⟨.sym (HEWorkView.leafView candidate.body).1, fields (HEWorkView.leafView candidate.body).2,
    frameData candidate.front, (List.length_map _).trans size, listed, ?_⟩
  rw [outcome_exact]
  cases candidate.body <;> rfl

theorem fires (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (task : Task) (catalogue : Catalogue env.dispatch p task)
    (notNative : NativeRequest.recognize task = none) (notScoped : HEContextEntry.Request.recognize task = none)
    (notSnapshot : HESnapshotEntry.covered task = false) (world : World) (scope : Context)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    {physical : Store Expr} (ready : physical.WellFormed)
    (shown : Rows.bagOf physical = {encodeFocus code ⟨world, scope, .work task, stack, parents, emitted⟩}) :
    HEExecutablePorts.EncodedFiring code (offers code env p task catalogue) physical
      ⟨world, scope, catalogue.body, catalogue.front ++ stack, parents, emitted⟩ :=
  fires_member code env p task catalogue (candidate := catalogue.primary) List.mem_cons_self
    notNative notScoped notSnapshot world scope stack parents emitted ready shown

/-- At the reached request, every licensed branch has a firing; any change
of presentation is confined to the newly solved frame. -/
theorem realizes_move (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (task : Task) (catalogue : Catalogue env.dispatch p task)
    (notNative : NativeRequest.recognize task = none) (notScoped : HEContextEntry.Request.recognize task = none)
    (notSnapshot : HESnapshotEntry.covered task = false) (world : World) (scope : Context)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result) {source : Focus Context World}
    (stepped : HEExecutablePorts.Move env p ⟨world, scope, .work task, stack, parents, emitted⟩ source)
    {physical : Store Expr} (ready : physical.WellFormed)
    (shown : Rows.bagOf physical = {encodeFocus code ⟨world, scope, .work task, stack, parents, emitted⟩}) :
    ∃ body, source = ⟨world, scope, body, catalogue.front ++ stack, parents, emitted⟩ ∧
      LeafAgreement body catalogue.body ∧ HEExecutablePorts.EncodedFiring code (offers code env p task catalogue) physical
        ⟨world, scope, catalogue.body, catalogue.front ++ stack, parents, emitted⟩ := by
  obtain ⟨body, front, planned, rfl⟩ := (HEMinimalEntry.step_iff env p task catalogue.licensed.covered
    notNative notScoped notSnapshot world scope stack parents emitted source).mp stepped
  obtain ⟨agrees, rfl⟩ := catalogue.covers body front planned
  exact ⟨body, rfl, agrees, fires code env p task catalogue notNative notScoped notSnapshot world scope stack parents emitted ready shown⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HEMinimalOffers
