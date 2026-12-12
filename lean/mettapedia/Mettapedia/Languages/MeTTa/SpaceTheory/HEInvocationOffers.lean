module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEGroundedInvocationPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationOrbitPort

/-! Choose the source invocation authority before querying it. A typed
error is already a value; a host takes priority over embedded syntax;
only ordinary invocations may ask the current space for equations. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEInvocationOffers

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps (EquationWork)
open Mettapedia.Languages.MeTTa.HE.Spec.Type.Conformance (isErrorRel_iff_isErrorAtom)
open Mettapedia.Languages.MeTTa.HE.EquationOrbitCatalogue (WorkAgrees)
open Mettapedia.Languages.MeTTa.HE.CheckedNativeOutcome (PlanAgreement)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Continuation)
open HEInvocationEntry (Input Mode Request Reply Licensed continuation)
open HEGroundedInvocationPort (Call Reader recognize recognizes_host)
open HECheckedLookupPort (Batch ReplyPlan)
open HENativeOnTransform (Presentation)
open HEFocused (Focus Leaf Parent)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open Mettapedia.Machines.TIsa.Derivation.Conditions.FinitePortQueries (Offer)

inductive Lane where
  | error | embedded | grounded | equations

def replyLane : Reply → Option Lane
  | .error => some .error
  | .embedded => some .embedded
  | .native .. => some .grounded
  | .query .. => some .equations
  | .use .. | .exhausted => none

inductive Route (dispatch : GroundedDispatch) (input : Input) : Mode → Type where
  | error (expected : Atom) (failed : IsErrorRel input.value.erase) : Route dispatch input (.typed expected)
  | embedded {mode : Mode} (safe : mode.mayInvoke input) (notHost : ¬ Minimal.HostCall dispatch input.value.erase)
      (primitive : Minimal.embeddedInstruction input.value.erase = true) : Route dispatch input mode
  | grounded {mode : Mode} (call : Call dispatch input mode) : Route dispatch input mode
  | equations {mode : Mode} (safe : mode.mayInvoke input) (ordinary : NonGroundedCallRel dispatch input.value.erase) :
      Route dispatch input mode

def chooseSafe (dispatch : GroundedDispatch) (available : ∀ op, Decidable (dispatch.executable op))
    (input : Input) (mode : Mode) (safe : mode.mayInvoke input) : Route dispatch input mode :=
  match checked : recognize dispatch available input mode with
  | some hosted => .grounded hosted
  | none =>
    have notHost : ¬ Minimal.HostCall dispatch input.value.erase := fun host => by
      obtain ⟨_, recognized⟩ := recognizes_host dispatch available input mode safe host
      cases checked.symm.trans recognized
    if primitive : Minimal.embeddedInstruction input.value.erase = true then .embedded safe notHost primitive
    else .equations safe ⟨notHost, by simpa using primitive⟩

def choose (dispatch : GroundedDispatch) (available : ∀ op, Decidable (dispatch.executable op))
    (input : Input) : (mode : Mode) → Route dispatch input mode
  | .raw caller => chooseSafe dispatch available input (.raw caller) (fun _ equal => by cases equal)
  | .typed expected =>
    letI : Decidable (IsErrorRel input.value.erase) :=
      decidable_of_iff _ (isErrorRel_iff_isErrorAtom input.value.erase).symm
    if failed : IsErrorRel input.value.erase then .error expected failed
    else chooseSafe dispatch available input (.typed expected) (fun _ _ => failed)

def Route.lane {dispatch : GroundedDispatch} {input : Input} {mode : Mode} : Route dispatch input mode → Lane
  | .error .. => .error
  | .embedded .. => .embedded
  | .grounded .. => .grounded
  | .equations .. => .equations

theorem Route.grounded_of_lane {dispatch : GroundedDispatch} {input : Input} {mode : Mode}
    (route : Route dispatch input mode) (grounded : route.lane = .grounded) :
    ∃ call, route = .grounded call := by
  cases route with
  | grounded call => exact ⟨call, rfl⟩
  | error _ _ | embedded _ _ _ | equations _ _ => cases grounded

variable {Context World : Type}

theorem Route.covers_lane {env : WorldEnvironment Context World} {p : Policy} {world next : World} {scope : Context}
    {input : Input} {mode : Mode} (chosen : Route env.dispatch input mode) {reply : Reply}
    (source : Licensed env p world scope (.invoke input mode) reply next) : replyLane reply = some chosen.lane := by
  cases chosen with
  | error expected failed =>
    cases reply with
    | error => rfl
    | embedded => exact (source.2.1 expected rfl failed).elim
    | query _ => exact (source.2.1 expected rfl failed).elim
    | native _ _ _ => exact (source.1 expected rfl failed).elim
    | exhausted | use _ _ _ => exact source.elim
  | embedded safe notHost primitive =>
    cases reply with
    | error => cases mode with
      | raw _ => exact source.elim
      | typed expected => exact (safe expected rfl source.2).elim
    | embedded => rfl
    | query _ => cases primitive.symm.trans source.2.2.1.2
    | native operator args _ => exact (notHost ⟨operator, args, source.2.1, source.2.2.1⟩).elim
    | exhausted | use _ _ _ => exact source.elim
  | grounded call =>
    have host : Minimal.HostCall env.dispatch input.value.erase := ⟨call.operator, call.arguments, call.shape, call.executable⟩
    cases reply with
    | error => cases mode with
      | raw _ => exact source.elim
      | typed expected => exact (call.safe expected rfl source.2).elim
    | embedded => exact (source.2.2.1 host).elim
    | query _ => exact (source.2.2.1.1 host).elim
    | native _ _ _ => rfl
    | exhausted | use _ _ _ => exact source.elim
  | equations safe ordinary =>
    cases reply with
    | error => cases mode with
      | raw _ => exact source.elim
      | typed expected => exact (safe expected rfl source.2).elim
    | embedded => cases ordinary.2.symm.trans source.2.2.2
    | query _ => rfl
    | native operator args _ => exact (ordinary.1 ⟨operator, args, source.2.1, source.2.2.1⟩).elim
    | exhausted | use _ _ _ => exact source.elim

inductive Catalogue (env : WorldEnvironment Context World) (p : Policy) (world : World) (scope : Context)
    (input : Input) (history : List String) (allowance : Nat) : Mode → Type where
  | error (expected : Atom) (failed : IsErrorRel input.value.erase) :
      Catalogue env p world scope input history allowance (.typed expected)
  | embedded {mode : Mode} (safe : mode.mayInvoke input) (notHost : ¬ Minimal.HostCall env.dispatch input.value.erase)
      (primitive : Minimal.embeddedInstruction input.value.erase = true) : Catalogue env p world scope input history allowance mode
  | grounded {mode : Mode} (call : Call env.dispatch input mode)
      (compiled : HEGroundedInvocationPort.Catalogue env.services env.dispatch p world scope input mode call) :
      Catalogue env p world scope input history allowance mode
  | equations {mode : Mode} (safe : mode.mayInvoke input) (ordinary : NonGroundedCallRel env.dispatch input.value.erase)
      (batches : List (Batch (env.view world scope) input mode))
      (compiled : HEEquationOrbitPort.compile (env.view world scope) input mode history allowance = some batches) :
      Catalogue env p world scope input history allowance mode

def compile (env : WorldEnvironment Context World) (reader : HEGroundedInvocationPort.Reader env.services)
    (p : Policy) (world : World) (scope : Context) (input : Input) (history : List String) (allowance : Nat)
    {mode : Mode} (route : Route env.dispatch input mode) : Option (Catalogue env p world scope input history allowance mode) :=
  match route with
  | .error expected failed => some (.error expected failed)
  | .embedded safe notHost primitive => some (.embedded safe notHost primitive)
  | .grounded call => (HEGroundedInvocationPort.compile env.services env.dispatch reader p world scope input mode call allowance).map
      (.grounded call)
  | .equations safe ordinary => match checked : HEEquationOrbitPort.compile (env.view world scope) input mode history allowance with
    | none => none
    | some batches => some (.equations safe ordinary batches checked)

def Catalogue.route {env : WorldEnvironment Context World} {p : Policy} {world : World} {scope : Context}
    {input : Input} {mode : Mode} {history : List String} {allowance : Nat}
    (compiled : Catalogue env p world scope input history allowance mode) : Route env.dispatch input mode :=
  match compiled with
  | .error expected failed => .error expected failed
  | .embedded safe notHost primitive => .embedded safe notHost primitive
  | .grounded call _ => .grounded call
  | .equations safe ordinary _ _ => .equations safe ordinary

def Catalogue.plans {env : WorldEnvironment Context World} {p : Policy} {world : World} {scope : Context}
    {input : Input} {mode : Mode} {history : List String} {allowance : Nat}
    (compiled : Catalogue env p world scope input history allowance mode) : List (ReplyPlan env p world scope (.invoke input mode)) := by
  cases compiled with
  | error _ failed => exact [⟨.error, world, rfl, failed⟩]
  | embedded safe notHost primitive => exact [⟨.embedded, world, rfl, safe, notHost, primitive⟩]
  | grounded _ result => exact result.packets.map HEGroundedInvocationPort.Packet.reply
  | equations safe ordinary batches _ =>
    exact batches.map fun batch => HECheckedLookupPort.enter env p world scope input mode batch safe ordinary

def Catalogue.offers {env : WorldEnvironment Context World} {p : Policy} {world : World} {scope : Context}
    {input : Input} {mode : Mode} {history : List String} {allowance : Nat}
    (code : Presentation Context World) (compiled : Catalogue env p world scope input history allowance mode) :
    List (Offer (HEControlOnTransform.operations code env p)) :=
  compiled.plans.flatMap (fun plan => plan.offers code)

theorem compile_immediate (env : WorldEnvironment Context World) (reader : Reader env.services)
    (p : Policy) (world : World) (scope : Context) (input : Input) (history : List String)
    {mode : Mode} (route : Route env.dispatch input mode) {reply : Reply} {next : World}
    (immediate : reply = .error ∨ reply = .embedded)
    (licensed : Licensed env p world scope (.invoke input mode) reply next) :
    ∃ checked, compile env reader p world scope input history 0 route = some checked ∧
      (⟨reply, next, licensed⟩ : ReplyPlan env p world scope (.invoke input mode)) ∈ checked.plans := by
  have laneProof := route.covers_lane licensed
  cases route <;> rcases immediate with rfl | rfl <;>
    simp only [replyLane, Route.lane, Option.some.injEq, reduceCtorEq] at laneProof
  all_goals
    have stable : next = world := licensed.1
    subst next
    exact ⟨_, rfl, List.mem_singleton_self _⟩

inductive ReplyAgreement (space : Mettapedia.Languages.MeTTa.HE.Space) (input : Input) (mode : Mode) (history : List String) :
    Reply → Reply → Prop where
  | same (reply : Reply) : ReplyAgreement space input mode history reply reply
  | grounded {op : Atom} {arguments : List Atom} {before after : NativeReplyPlan} : PlanAgreement before after →
      ReplyAgreement space input mode history (.native op arguments before) (.native op arguments after)
  | equations {before after : List EquationWork} (names : Equiv.Perm String) :
      Fixes (HEEquationOrbitPort.problem space input mode history).fixedNames names →
      List.Forall₂ WorkAgrees (before.map (EquationWork.rename names)) after →
      ReplyAgreement space input mode history (.query before) (.query after)

theorem Catalogue.covers {env : WorldEnvironment Context World} {p : Policy} {world next : World} {scope : Context}
    {input : Input} {mode : Mode} {history : List String} {allowance : Nat}
    (compiled : Catalogue env p world scope input history allowance mode) {reply : Reply}
    (source : Licensed env p world scope (.invoke input mode) reply next) :
    ∃ plan ∈ compiled.plans, plan.next = next ∧ ReplyAgreement (env.view world scope) input mode history reply plan.reply := by
  have lane := compiled.route.covers_lane source
  cases compiled with
  | error expected failed =>
    cases reply <;> simp only [Catalogue.route, Route.lane, replyLane, Option.some.injEq, reduceCtorEq] at lane
    exact ⟨_, List.mem_singleton_self _, source.1.symm, .same _⟩
  | embedded safe notHost primitive =>
    cases reply <;> simp only [Catalogue.route, Route.lane, replyLane, Option.some.injEq, reduceCtorEq] at lane
    let plan : ReplyPlan env p world scope (.invoke input mode) := ⟨.embedded, world, rfl, safe, notHost, primitive⟩
    exact ⟨plan, List.mem_singleton_self _, source.1.symm, .same _⟩
  | grounded call ready =>
    cases reply <;> simp only [Catalogue.route, Route.lane, replyLane, Option.some.injEq, reduceCtorEq] at lane
    case native op arguments logical =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj (Atom.expression.inj (source.2.1.symm.trans call.shape))
      obtain ⟨output, present, reached, preserves⟩ := ready.plan_present source
      exact ⟨output.reply, List.mem_map_of_mem present, reached, .grounded preserves⟩
  | equations safe ordinary batches ready =>
    cases reply <;> simp only [Catalogue.route, Route.lane, replyLane, Option.some.injEq, reduceCtorEq] at lane
    case query frontier =>
      obtain ⟨names, fixed, output, present, represents⟩ := HEEquationOrbitPort.compile_covers ready source.2.2.2
      exact ⟨HECheckedLookupPort.enter env p world scope input mode output safe ordinary,
        List.mem_map_of_mem present, source.1.symm, .equations names fixed represents⟩

/-- The same reached-world rule executes any of the four certified lanes. -/
theorem Catalogue.fires {env : WorldEnvironment Context World} {p : Policy} {world : World} {scope : Context}
    {input : Input} {mode : Mode} {history : List String} {allowance : Nat}
    (compiled : Catalogue env p world scope input history allowance mode) (code : Presentation Context World)
    {plan : ReplyPlan env p world scope (.invoke input mode)} (member : plan ∈ compiled.plans)
    {body : Leaf} {front : List Continuation}
    (scheduled : continuation p env.dispatch (.invoke input mode) plan.reply = some (body, front))
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    {physical : Store Expr} (ready : physical.WellFormed)
    (shown : Rows.bagOf physical = {(HEControlOnTransform.encodeFocus code
      ⟨world, scope, .work (Request.invoke input mode).task, stack, parents, emitted⟩)}) :
    HEExecutablePorts.EncodedFiring code (compiled.offers code) physical ⟨plan.next, scope, body, front ++ stack, parents, emitted⟩ :=
  plan.fires_in code scheduled stack parents emitted _ (fun _ found => List.mem_flatMap.mpr ⟨plan, member, found⟩) ready shown

/-- A source invocation always has a representative firing of the computed
catalogue. The relation records the single permutation of the whole
equation batch or the frame agreement of the whole grounded reply. -/
theorem Catalogue.realizes_move {env : WorldEnvironment Context World} {p : Policy} {world : World} {scope : Context}
    {input : Input} {mode : Mode} {history : List String} {allowance : Nat}
    (compiled : Catalogue env p world scope input history allowance mode) (code : Presentation Context World)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    {physical : Store Expr} (ready : physical.WellFormed)
    (shown : Rows.bagOf physical = {(HEControlOnTransform.encodeFocus code
      ⟨world, scope, .work (Request.invoke input mode).task, stack, parents, emitted⟩)})
    {target : Focus Context World}
    (source : HEExecutablePorts.Move env p ⟨world, scope, .work (Request.invoke input mode).task, stack, parents, emitted⟩ target) :
    ∃ reply sourceBody sourceFront, continuation p env.dispatch (.invoke input mode) reply = some (sourceBody, sourceFront) ∧
      ∃ plan ∈ compiled.plans, ReplyAgreement (env.view world scope) input mode history reply plan.reply ∧
        target = ⟨plan.next, scope, sourceBody, sourceFront ++ stack, parents, emitted⟩ ∧
        ∃ body front, continuation p env.dispatch (.invoke input mode) plan.reply = some (body, front) ∧
          HEExecutablePorts.EncodedFiring code (compiled.offers code) physical ⟨plan.next, scope, body, front ++ stack, parents, emitted⟩ := by
  obtain ⟨reply, next, sourceBody, sourceFront, licensed, sourcePlan, rfl⟩ :=
    (HEInvocationEntry.step_iff env p (.invoke input mode) world scope stack parents emitted target).mp source
  obtain ⟨plan, member, sameWorld, agrees⟩ := compiled.covers licensed
  obtain ⟨body, front, scheduled⟩ := plan.schedules
  exact ⟨reply, sourceBody, sourceFront, sourcePlan, plan, member, agrees, by rw [sameWorld],
    body, front, scheduled, compiled.fires code member scheduled stack parents emitted ready shown⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HEInvocationOffers
