module

public import Mettapedia.Languages.MeTTa.HE.CheckedNativeOutcome
public import Mettapedia.Languages.MeTTa.HE.Spec.Type.Conformance
public import Mettapedia.Languages.MeTTa.HE.WorldNativeRenaming
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedLookupPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEExecutablePorts
public import Mettapedia.Data.List.OptionMapM
public import Mettapedia.Algorithms.ExhaustiveSearch

/-!
# Executable grounded invocation at the shared condition port

The host enumerates primitive outcomes with their reached worlds. HE
prepares each annotated binding conjunction, independently of evaluation
of the emitted code. The checked catalogue makes no claim to enumerate
the redundant syntactic presentations of a binding theory.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEGroundedInvocationPort

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open Spec.Type.Conformance (isErrorRel_iff_isErrorAtom)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open HEInvocationEntry (Input Mode Request Reply Licensed continuation)
open HECheckedLookupPort (ReplyPlan)
open HENativeOnTransform (Presentation atom)
open HEFocused (Focus Leaf Parent)
open RecursiveTasks.Contextual (Continuation)
open Mettapedia.Algorithms.ExhaustiveSearch (Cover)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (Offer portPoints listedRelation)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.GSLT.Compilation.Uniform.StateRulesOnTheStep (fields)
open ContextualData (taskData)
open CheckedNativeOutcome (PlanAgreement)

abbrev GroundedReply (World : Type) := GroundedResult Entry.Value × World

abbrev GroundedList (Context World : Type) :=
  Context → World → List Atom → List String → Frame → Entry.Value → List (GroundedReply World)

variable {Context World : Type}

def listService (base : WorldServices Context World) (fetch : GroundedList Context World) : WorldServices Context World :=
  { base with scopedGroundedCall := some fun label world live scope activation value outcome next =>
    (outcome, next) ∈ fetch label world live scope activation value }

def listEnvironment (base : WorldEnvironment Context World) (fetch : GroundedList Context World) :
    WorldEnvironment Context World :=
  { base with services := listService base.services fetch }

structure Reader (services : WorldServices Context World) where
  read : ∀ label world live scope frame value, Option (Cover (fun answer : GroundedReply World =>
    services.groundedAt label world live scope frame value answer.1 answer.2))

def Reader.Available {services : WorldServices Context World} (reader : Reader services) : Prop :=
  ∀ {label world live scope frame value outcome next},
    services.groundedAt label world live scope frame value outcome next →
    ∃ cover, reader.read label world live scope frame value = some cover

def Reader.ofList (base : WorldServices Context World) (fetch : GroundedList Context World) :
    Reader (listService base fetch) where
  read label world live scope frame value :=
    some ⟨fetch label world live scope frame value, fun reply => by cases reply; rfl⟩

theorem Reader.ofList_available (base : WorldServices Context World) (fetch : GroundedList Context World) :
    (Reader.ofList base fetch).Available := by
  intro _ _ _ _ _ _ _ _ _
  exact ⟨_, rfl⟩

def renameList (names : Equiv.Perm String) (worlds : Equiv.Perm World) (fetch : GroundedList Context World) :
    GroundedList Context World := fun label world live scope frame value =>
  (fetch label (worlds.symm world) (live.map (renameTypeVars names.symm)) (scope.map names.symm)
    (frame.rename names.symm) (value.rename names.symm)).map (fun answer =>
      (renameProducer names answer.1, worlds answer.2))

/-- Renaming transports the primitive outcome and the world edge together.
It does not guess a law for an arbitrary untransported host. -/
theorem renamed_read_iff (names : Equiv.Perm String) (worlds : Equiv.Perm World)
    (base : WorldServices Context World) (fetch : GroundedList Context World)
    (label : Context) (world : World) (live : List Atom) (scope : List String) (frame : Frame)
    (value : Entry.Value) (outcome : GroundedResult Entry.Value) (next : World) :
    (listService base (renameList names worlds fetch)).groundedAt label (worlds world)
      (live.map (renameTypeVars names)) (scope.map names) (frame.rename names) (value.rename names)
      (renameProducer names outcome) (worlds next) ↔
    (listService base fetch).groundedAt label world live scope frame value outcome next := by
  change (renameProducer names outcome, worlds next) ∈ renameList names worlds fetch label (worlds world)
      (live.map (renameTypeVars names)) (scope.map names) (frame.rename names) (value.rename names) ↔
    (outcome, next) ∈ fetch label world live scope frame value
  have scopeEq : (scope.map names).map names.symm = scope := by
    rw [List.map_map, show names.symm ∘ names = id from funext names.symm_apply_apply, List.map_id]
  simp only [renameList, scopeEq, Renaming.atoms_inverse, Equiv.symm_apply_apply, Frame.rename_cancel,
    Entry.Value.rename_cancel_simp]
  constructor
  · intro member
    obtain ⟨⟨primitive, reached⟩, produced, eq⟩ := List.mem_map.mp member
    have same : primitive = outcome := by
      simpa only [renameProducer_cancel] using congrArg (renameProducer names.symm) (congrArg Prod.fst eq)
    have worldEq : reached = next := worlds.injective (congrArg Prod.snd eq)
    simpa only [same, worldEq] using produced
  · intro source
    exact List.mem_map.mpr ⟨(outcome, next), source, rfl⟩

structure Call (dispatch : Spec.Eval.GroundedDispatch) (input : Input) (mode : Mode) where
  operator : Atom
  arguments : List Atom
  shape : input.value.erase = .expression (operator :: arguments)
  executable : dispatch.executable operator
  safe : mode.mayInvoke input

def compareMode (mode : Mode) (input : Input) : Decidable (mode.mayInvoke input) :=
  match mode with
  | .raw _ => .isTrue (fun _ impossible => by cases impossible)
  | .typed expected =>
    letI : Decidable (IsErrorRel input.value.erase) :=
      decidable_of_iff _ (isErrorRel_iff_isErrorAtom input.value.erase).symm
    decidable_of_iff (¬IsErrorRel input.value.erase) (by
      constructor
      · intro safe _ equals
        cases Option.some.inj equals
        exact safe
      · exact fun valid => valid expected rfl)

def recognize (dispatch : Spec.Eval.GroundedDispatch) (executable : ∀ op, Decidable (dispatch.executable op))
    (input : Input) (mode : Mode) : Option (Call dispatch input mode) :=
  match read : input.value.erase with
  | .expression (op :: args) =>
    match executable op, compareMode mode input with
    | .isTrue selected, .isTrue safe => some ⟨op, args, read, selected, safe⟩
    | _, _ => none
  | _ => none

theorem recognizes_host (dispatch : Spec.Eval.GroundedDispatch) (executable : ∀ op, Decidable (dispatch.executable op))
    (input : Input) (mode : Mode) (safe : mode.mayInvoke input) (host : Minimal.HostCall dispatch input.value.erase) :
    ∃ call, recognize dispatch executable input mode = some call := by
  obtain ⟨operator, arguments, shape, legal⟩ := host
  unfold recognize
  split
  · rename_i op args exactInput
    obtain ⟨rfl, rfl⟩ := List.cons.inj (Atom.expression.inj (shape.symm.trans exactInput))
    cases decided : executable operator with
    | isFalse forbidden => exact (forbidden legal).elim
    | isTrue ready =>
      cases allowed : compareMode mode input with
      | isFalse forbidden => exact (forbidden safe).elim
      | isTrue accepts => exact ⟨_, rfl⟩
  · exact (‹∀ op args, input.value.erase ≠ .expression (op :: args)› operator arguments shape).elim

structure Packet (services : WorldServices Context World) (dispatch : Spec.Eval.GroundedDispatch) (p : Policy)
    (world : World) (scope : Context) (input : Input) (mode : Mode) (call : Call dispatch input mode) where
  raw : GroundedReply World
  plan : NativeReplyPlan
  produced : services.groundedAt scope world input.live input.scope input.frame input.value raw.1 raw.2
  prepared : NativeOutcomeRel p dispatch call.operator call.arguments input.value mode.expected input.frame raw.1 plan

structure Catalogue (services : WorldServices Context World) (dispatch : Spec.Eval.GroundedDispatch) (p : Policy)
    (world : World) (scope : Context) (input : Input) (mode : Mode) (call : Call dispatch input mode) where
  packets : List (Packet services dispatch p world scope input mode call)
  covers : ∀ outcome next, services.groundedAt scope world input.live input.scope input.frame input.value outcome next →
    ∃ entry ∈ packets, entry.raw = (outcome, next)

def compile (services : WorldServices Context World) (dispatch : Spec.Eval.GroundedDispatch) (reader : Reader services)
    (p : Policy) (world : World) (scope : Context) (input : Input) (mode : Mode)
    (call : Call dispatch input mode) (allowance : Nat) :
    Option (Catalogue services dispatch p world scope input mode call) := do
  let found ← reader.read scope world input.live input.scope input.frame input.value
  let build : {reply // reply ∈ found.values} → Option (Packet services dispatch p world scope input mode call) :=
    fun item => do
      let checked ← CheckedNativeOutcome.plan p dispatch call.operator call.arguments input.value mode.expected
        input.frame allowance item.val.1
      return ⟨item.val, checked.val, (found.exact _).mp item.property, checked.property⟩
  match done : found.values.attach.mapM build with
  | none => none
  | some packets => some ⟨packets, fun outcome next legal => by
    have projections : packets.map Packet.raw = found.values.attach.map Subtype.val :=
      Mettapedia.Data.List.option_mapM_projection build _ packets Subtype.val Packet.raw done (fun present answer built => by
        simp only [build] at built
        cases ran : CheckedNativeOutcome.plan p dispatch call.operator call.arguments input.value mode.expected
          input.frame allowance present.val.1 with
        | none => simp [ran] at built
        | some planned =>
          simp only [ran, bind, Option.bind_some, pure, Option.some.injEq] at built
          rw [← built])
    have fetched : (outcome, next) ∈ found.values.attach.map Subtype.val :=
      List.mem_map.mpr ⟨⟨(outcome,next), (found.exact _).mpr legal⟩, List.mem_attach _ _, rfl⟩
    rw [← projections] at fetched
    exact List.mem_map.mp fetched⟩

/-- Once a finite producer read is available, preparation accepts the whole
catalogue at sufficient allowance. This includes producer occurrences with
inconsistent bindings, not just replies for which a plan is already known. -/
theorem compile_eventually (services : WorldServices Context World) (dispatch : Spec.Eval.GroundedDispatch)
    (reader : Reader services) (p : Policy) (world : World) (scope : Context) (input : Input) (mode : Mode)
    (call : Call dispatch input mode)
    {found : Cover (fun reply : GroundedReply World =>
      services.groundedAt scope world input.live input.scope input.frame input.value reply.1 reply.2)}
    (observed : reader.read scope world input.live input.scope input.frame input.value = some found) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ catalogue,
      compile services dispatch reader p world scope input mode call allowance = some catalogue := by
  let build (allowance : Nat) (item : {reply // reply ∈ found.values}) :
      Option (Packet services dispatch p world scope input mode call) := do
    let checked ← CheckedNativeOutcome.plan p dispatch call.operator call.arguments input.value mode.expected
      input.frame allowance item.val.1
    return ⟨item.val, checked.val, (found.exact _).mp item.property, checked.property⟩
  have each (item : {reply // reply ∈ found.values}) :
      ∃ lower, ∀ allowance, lower ≤ allowance → ∃ packet, build allowance item = some packet := by
    obtain ⟨lower, ready⟩ := CheckedNativeOutcome.plan_eventually p dispatch call.operator call.arguments
      input.value mode.expected input.frame item.val.1
    refine ⟨lower, fun allowance enough => ?_⟩
    obtain ⟨checked, done⟩ := ready allowance enough
    simp only [build, done, bind, Option.bind_some]
    exact ⟨_, rfl⟩
  obtain ⟨lower, ready⟩ := Mettapedia.Data.List.option_mapM_eventually build found.values.attach (fun item _ => each item)
  refine ⟨lower, fun allowance enough => ?_⟩
  obtain ⟨packets, assembled⟩ := ready allowance enough
  simp only [compile, observed, bind, Option.bind_some]
  split
  · rename_i no
    change found.values.attach.mapM (build allowance) = none at no
    cases no.symm.trans assembled
  · exact ⟨_, rfl⟩

def Packet.reply {env : WorldEnvironment Context World} {p : Policy} {world : World} {scope : Context}
    {input : Input} {mode : Mode} {call : Call env.dispatch input mode}
    (entry : Packet env.services env.dispatch p world scope input mode call) :
    ReplyPlan env p world scope (.invoke input mode) :=
  ⟨.native call.operator call.arguments entry.plan, entry.raw.2,
    ⟨call.safe, call.shape, call.executable, entry.raw.1, entry.produced, entry.prepared⟩⟩

def Packet.select {services : WorldServices Context World} {dispatch : Spec.Eval.GroundedDispatch} {p : Policy}
    {world : World} {scope : Context} {input : Input} {mode : Mode} {call : Call dispatch input mode}
    (entry : Packet services dispatch p world scope input mode call) (allowance : Nat)
    (records : List Bindings) : Option (Packet services dispatch p world scope input mode call) :=
  (CheckedNativeOutcome.selectPlan allowance records entry.plan entry.prepared).map fun accepted =>
    ⟨entry.raw, accepted.val, entry.produced, accepted.property.1⟩

theorem Packet.select_eventually {services : WorldServices Context World} {dispatch : Spec.Eval.GroundedDispatch} {p : Policy}
    {world : World} {scope : Context} {input : Input} {mode : Mode} {call : Call dispatch input mode}
    (entry : Packet services dispatch p world scope input mode call) {plan : NativeReplyPlan}
    (licensed : NativeOutcomeRel p dispatch call.operator call.arguments input.value mode.expected input.frame entry.raw.1 plan) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ picked,
      entry.select allowance (CheckedNativeOutcome.planRecords plan) = some picked ∧
      picked.raw = entry.raw ∧ picked.plan = plan := by
  obtain ⟨lower, ready⟩ := CheckedNativeOutcome.selectPlan_eventually entry.prepared licensed
  refine ⟨lower, fun allowance enough => ?_⟩
  obtain ⟨answer, checked, exactPlan⟩ := ready allowance enough
  simp only [Packet.select, checked, Option.map_some]
  exact ⟨_, rfl, rfl, exactPlan⟩

theorem Catalogue.plan_present {env : WorldEnvironment Context World} {p : Policy} {world : World} {scope : Context}
    {input : Input} {mode : Mode} {call : Call env.dispatch input mode}
    (compiled : Catalogue env.services env.dispatch p world scope input mode call)
    {operator : Atom} {arguments : List Atom} {plan : NativeReplyPlan} {next : World}
    (source : Licensed env p world scope (.invoke input mode) (.native operator arguments plan) next) :
    ∃ packet ∈ compiled.packets, packet.raw.2 = next ∧ PlanAgreement plan packet.plan := by
  obtain ⟨_, shape, _, outcome, produced, scheduled⟩ := source
  obtain ⟨rfl, rfl⟩ := List.cons.inj (Atom.expression.inj (shape.symm.trans call.shape))
  obtain ⟨entry, present, equal⟩ := compiled.covers outcome next produced
  have sourceOutcome : entry.raw.1 = outcome := congrArg Prod.fst equal
  exact ⟨entry, present, congrArg Prod.snd equal,
    CheckedNativeOutcome.plans_agree (sourceOutcome.symm ▸ scheduled) entry.prepared⟩

def nextLeaf (dispatch : Spec.Eval.GroundedDispatch) (input : Input) (mode : Mode)
    (call : Call dispatch input mode) : NativeReplyPlan → Leaf
  | .done results => .returning results
  | .resume results => .work (.boundaryBatch input.live input.scope mode.caller
      (.native input.value mode.expected (dispatch.valueProvenance call.operator call.arguments)) results)

theorem native_continuation (p : Policy) (dispatch : Spec.Eval.GroundedDispatch) (input : Input) (mode : Mode)
    (call : Call dispatch input mode) (plan : NativeReplyPlan) :
    continuation p dispatch (.invoke input mode) (.native call.operator call.arguments plan) =
      some (nextLeaf dispatch input mode call plan, []) := by
  cases mode <;> cases plan <;> rfl

def arguments (code : Presentation Context World) (world : World) (scope : Context) (input : Input) (mode : Mode) :
    List Expr := [atom (code.world world), atom (code.context scope), atom (taskData (Request.invoke input mode).task)]

def entry (world : World) (scope : Context) (input : Input) (mode : Mode) (stack : List Continuation)
    (parents : List (Parent Context)) (published : List Result) : Focus Context World :=
  ⟨world, scope, .work (Request.invoke input mode).task, stack, parents, published⟩

def reached (dispatch : Spec.Eval.GroundedDispatch) (world : World) (scope : Context) (input : Input)
    (mode : Mode) (call : Call dispatch input mode) (plan : NativeReplyPlan) (stack : List Continuation)
    (parents : List (Parent Context)) (published : List Result) : Focus Context World :=
  ⟨world, scope, nextLeaf dispatch input mode call plan, stack, parents, published⟩

def offers (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (world : World) (scope : Context) (input : Input) (mode : Mode) (call : Call env.dispatch input mode)
    (catalogue : Catalogue env.services env.dispatch p world scope input mode call) :
    List (Offer (HEControlOnTransform.operations code env p)) :=
  catalogue.packets.flatMap fun prepare =>
    prepare.reply.offersAt code .direct

theorem offered (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (world : World) (scope : Context) (input : Input) (mode : Mode) (call : Call env.dispatch input mode)
    (catalogue : Catalogue env.services env.dispatch p world scope input mode call)
    {selected : Packet env.services env.dispatch p world scope input mode call} (present : selected ∈ catalogue.packets) :
    listedRelation (offers code env p world scope input mode call catalogue) 9 (arguments code world scope input mode)
      (fields (HEInvocationOnTransform.replyFields code selected.raw.2 (nextLeaf env.dispatch input mode call selected.plan) [])) := by
  let data := fields (HEInvocationOnTransform.replyFields code selected.raw.2 (nextLeaf env.dispatch input mode call selected.plan) [])
  have encoded : data ∈ selected.reply.wire code .direct := by
    change data ∈ HETypedPlanPorts.invocationReplies code env p .direct (.invoke input mode)
      [(.native call.operator call.arguments selected.plan, selected.raw.2)]
    simp [HETypedPlanPorts.invocationReplies, native_continuation, HEInvocationOnTransform.Shape.slots, data]
  let member : { answer // answer ∈ selected.reply.wire code .direct } := ⟨data, encoded⟩
  let offer : Offer (HEControlOnTransform.operations code env p) :=
    ⟨9, arguments code world scope input mode, data, selected.reply.wire_sound code .direct _ encoded⟩
  refine ⟨offer, List.mem_flatMap.mpr ⟨selected, present, ?_⟩, rfl, rfl, rfl⟩
  exact List.mem_map.mpr ⟨member, List.mem_attach _ _, rfl⟩

theorem fires_member (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (world : World) (scope : Context) (input : Input) (mode : Mode) (call : Call env.dispatch input mode)
    (catalogue : Catalogue env.services env.dispatch p world scope input mode call)
    (stack : List Continuation) (parents : List (Parent Context)) (published : List Result)
    {current : Store Expr} (ready : current.WellFormed)
    (encoded : Rows.bagOf current = {HEControlOnTransform.encodeFocus code (entry world scope input mode stack parents published)})
    {selected : Packet env.services env.dispatch p world scope input mode call} (present : selected ∈ catalogue.packets) :
    HEExecutablePorts.EncodedFiring code (offers code env p world scope input mode call catalogue) current
      (reached env.dispatch selected.raw.2 scope input mode call selected.plan stack parents published) := by
  have fragment : Rows.Fragment HEControlOnTransform.rules :=
    ⟨fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).1,
      fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).2.1,
      fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).2.2⟩
  have member : HEInvocationOnTransform.rule .direct ∈ HEControlOnTransform.rules := by
    simp [HEControlOnTransform.rules, HEInvocationOnTransform.rules, HEInvocationOnTransform.shapes]
  apply FinitePortQueries.realizes_listed_step _ fragment ready member
  rw [encoded, entry, HEControlOnTransform.encode_invocation, reached]
  have target := HEControlOnTransform.invocation_outcome code selected.raw.2 scope
    (nextLeaf env.dispatch input mode call selected.plan) [] stack parents published
  rw [List.nil_append] at target
  rw [← target]
  apply HEInvocationOnTransform.rule_of_point _ code .direct (.invoke input mode) world selected.raw.2 scope
    _ [] stack parents published rfl
  exact offered code env p world scope input mode call catalogue present

theorem licensed_is_native (env : WorldEnvironment Context World) (p : Policy)
    (world : World) (scope : Context) (input : Input) (mode : Mode) (call : Call env.dispatch input mode)
    {reply : Reply} {next : World} (source : Licensed env p world scope (.invoke input mode) reply next) :
    ∃ plan, reply = .native call.operator call.arguments plan := by
  have host : Minimal.HostCall env.dispatch input.value.erase := ⟨_, _, call.shape, call.executable⟩
  cases reply with
  | error =>
    cases mode with
    | raw _ => exact False.elim source
    | typed expected => exact (call.safe expected rfl source.2).elim
  | embedded => exact (source.2.2.1 host).elim
  | query _ => exact (source.2.2.1.1 host).elim
  | exhausted | use _ _ _ => exact False.elim source
  | native op args plan =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj (Atom.expression.inj (source.2.1.symm.trans call.shape))
    exact ⟨plan, rfl⟩

/-- Every actual source step of this grounded call has a firing with the
same reached world, plan shape, annotated values, and binding theories.
The original focus and its publication history are never supplied by the
host, and the existing machine decides how to run any remaining rows. -/
theorem realizes_move (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (world : World) (scope : Context) (input : Input) (mode : Mode) (call : Call env.dispatch input mode)
    (catalogue : Catalogue env.services env.dispatch p world scope input mode call)
    (stack : List Continuation) (parents : List (Parent Context)) (published : List Result)
    {sourceTarget : Focus Context World}
    (source : HEExecutablePorts.Move env p (entry world scope input mode stack parents published) sourceTarget)
    {current : Store Expr} (ready : current.WellFormed)
    (encoded : Rows.bagOf current = {HEControlOnTransform.encodeFocus code (entry world scope input mode stack parents published)}) :
    ∃ plan, ∃ selected ∈ catalogue.packets,
      sourceTarget = reached env.dispatch selected.raw.2 scope input mode call plan stack parents published ∧
      PlanAgreement plan selected.plan ∧
      HEExecutablePorts.EncodedFiring code (offers code env p world scope input mode call catalogue) current
        (reached env.dispatch selected.raw.2 scope input mode call selected.plan stack parents published) := by
  obtain ⟨reply, next, body, frames, legal, planned, rfl⟩ :=
    (HEInvocationEntry.step_iff env p (.invoke input mode) world scope stack parents published sourceTarget).mp source
  obtain ⟨plan, rfl⟩ := licensed_is_native env p world scope input mode call legal
  obtain ⟨selected, member, worldEq, related⟩ := catalogue.plan_present legal
  have samePlan := Option.some.inj ((native_continuation p env.dispatch input mode call plan).symm.trans planned)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj samePlan
  exact ⟨plan, selected, member, by rw [worldEq]; rfl, related,
    fires_member code env p world scope input mode call catalogue stack parents published ready encoded member⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HEGroundedInvocationPort
