module

public import Mettapedia.Languages.MeTTa.HE.CheckedSnapshotFrames
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEExecutablePorts
public import Mettapedia.Data.List.OptionMapM

/-!
# Checked snapshot plans at the shared Transform port

The snapshot reader supplies the exact primitive choices. The local
checker bounds only the annotated frame merge; a deferred merge cannot
be mistaken for a rejected result. Reached worlds remain explicit.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotOffers

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Spec.Eval Spec.Eval.Completed
open RecursiveTasks.Contextual (Task Continuation)
open HESnapshotEntry (Plan)
open CheckedSnapshotFrames (Reader)
open HEFocused (Leaf Parent)
open HENativeOnTransform (Presentation atom workFields)
open ContextualData (taskData)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (Offer portPoints listedRelation)
open Mettapedia.Algorithms.ExhaustiveSearch (Cover)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.GSLT.Compilation.Uniform
open PureContinuationRules (Width)
open StateRulesOnTheStep (packet fields)
open HEControlOnTransform (PrimitiveFamily primitiveRule)

variable {Context World : Type}

structure Provider (services : WorldServices Context World) where
  model : SnapshotServices Context World
  enabled : services.snapshots = some model
  reader : Reader model

inductive LeafAgreement : Leaf → Leaf → Prop where
  | same (body : Leaf) : LeafAgreement body body
  | restored {rest : List Entry.Value} {saved : List Result} {value : Entry.Value}
      {caller first second : Frame} :
      first.environment = second.environment →
      BindingSourceAgreement first.bindings second.bindings →
      LeafAgreement (.work (.restore rest ((value, first) :: saved) caller))
        (.work (.restore rest ((value, second) :: saved) caller))

structure Packet (services : WorldServices Context World) (p : Policy) (world : World) (scope : Context) (task : Task) where
  next : World
  body : Leaf
  front : List Continuation
  valid : Plan services p world scope task next body front

structure Catalogue (services : WorldServices Context World) (p : Policy)
    (world : World) (scope : Context) (task : Task) where
  packets : List (Packet services p world scope task)
  covers : ∀ next body front, Plan services p world scope task next body front →
    ∃ selected ∈ packets, selected.next = next ∧ LeafAgreement body selected.body ∧ selected.front = front

def single {services : WorldServices Context World} {p : Policy} {world : World}
    {scope : Context} {task : Task} (target : Packet services p world scope task)
    (correct : ∀ next body front, Plan services p world scope task next body front →
      next = target.next ∧ body = target.body ∧ front = target.front) : Catalogue services p world scope task :=
  ⟨[target], fun next body front plan => by
    obtain ⟨rfl, rfl, rfl⟩ := correct next body front plan
    exact ⟨target, List.mem_singleton_self _, rfl, .same _, rfl⟩⟩

def capturing {services : WorldServices Context World} (provided : Provider services) (p : Policy)
    (world : World) (scope : Context) (first : Result) (rest : List Result) (saved : List Entry.Value) (caller : Frame)
    (nonempty : first.1.erase ≠ Atom.empty) :
    Option (Catalogue services p world scope (.capture (first :: rest) saved caller)) := do
  let ready ← provided.reader.capture scope world first.2
  let build := fun pair : { reply : GroundedValue × World // reply ∈ ready.values } =>
    (⟨pair.val.2, .work (.capture rest (.expression .active [first.1, .grounded pair.val.1] :: saved) caller),
      [], .capture provided.enabled nonempty ((ready.exact _).mp pair.property)⟩ :
      Packet services p world scope (.capture (first :: rest) saved caller))
  return ⟨ready.values.attach.map build, fun next _ _ plan => by
    cases plan with
    | skipEmpty _ empty => exact (nonempty empty).elim
    | @capture _ _ _ _ service payload _ enabled _ accepted =>
      have same := Option.some.inj (enabled.symm.trans provided.enabled)
      have legal := same ▸ accepted
      let answer := (payload, next)
      let witness : { reply // reply ∈ ready.values } := ⟨answer, (ready.exact _).mpr legal⟩
      exact ⟨build witness, List.mem_map.mpr ⟨witness, List.mem_attach _ _, rfl⟩,
        rfl, .same _, rfl⟩⟩

structure Probed {services : WorldServices Context World} (model : SnapshotServices Context World)
    (p : Policy) (world : World) (scope : Context) (payload : GroundedValue) (caller : Frame) where
  frame : Frame
  read : model.restore scope world payload frame
  tested : CheckedSnapshotFrames.Merge p frame caller

def retaining {services : WorldServices Context World} (provided : Provider services) (p : Policy)
    (world : World) (scope : Context) (status : Entry.Status) (value : Entry.Value) (payload : GroundedValue)
    (rest : List Entry.Value) (saved : List Result) (caller : Frame)
    (checked : Probed (services := services) provided.model p world scope payload caller) :
    Packet services p world scope (.restore (.expression status [value, .grounded payload] :: rest) saved caller) :=
  match checked.tested with
  | .restored frame merged =>
    ⟨world, .work (.restore rest ((value, frame) :: saved) caller), [], .restore provided.enabled checked.read merged⟩
  | .rejected absent =>
    ⟨world, .work (.restore rest saved caller), [], .reject provided.enabled checked.read absent⟩

def scanRestore {services : WorldServices Context World} (provided : Provider services) (p : Policy)
    (world : World) (scope : Context) (status : Entry.Status) (value : Entry.Value) (payload : GroundedValue)
    (rest : List Entry.Value) (saved : List Result) (caller : Frame) (allowance : Nat) :
    Option (Catalogue services p world scope (.restore (.expression status [value, .grounded payload] :: rest) saved caller)) := do
  let read ← provided.reader.restore scope world payload
  let process : {entry // entry ∈ read.values} → Option (Probed (services := services) provided.model p world scope payload caller) :=
    fun entry => do
      let merge ← CheckedSnapshotFrames.merge p entry.val caller allowance
      return ⟨entry.val, (read.exact _).mp entry.property, merge⟩
  match complete : read.values.attach.mapM process with
  | none => none
  | some probes => some ⟨probes.map (retaining provided p world scope status value payload rest saved caller),
    fun _ _ _ ruling => by
      have aligned : probes.map Probed.frame = read.values.attach.map Subtype.val :=
        Mettapedia.Data.List.option_mapM_projection process _ probes Subtype.val Probed.frame complete
          (fun entry built checked => by
            simp only [process] at checked
            cases ran : CheckedSnapshotFrames.merge p entry.val caller allowance with
            | none => simp [ran] at checked
            | some merged =>
              simp only [ran, bind, Option.bind_some, pure, Option.some.injEq] at checked
              rw [← checked])
      have fetch (frame : Frame) (legal : provided.model.restore scope world payload frame) :
          ∃ item ∈ probes, item.frame = frame := by
        have available : frame ∈ read.values.attach.map Subtype.val :=
          List.mem_map.mpr ⟨⟨frame, (read.exact _).mpr legal⟩, List.mem_attach _ _, rfl⟩
        rw [← aligned] at available
        exact List.mem_map.mp available
      cases ruling with
      | restore enabled loaded union =>
        have same := Option.some.inj (enabled.symm.trans provided.enabled)
        obtain ⟨item, available, agrees⟩ := fetch _ (same ▸ loaded)
        let target := retaining provided p world scope status value payload rest saved caller item
        have member : target ∈ probes.map (retaining provided p world scope status value payload rest saved caller) :=
          List.mem_map.mpr ⟨item, available, rfl⟩
        cases chosen : item.tested with
        | restored frame confirmed =>
          have compared := CheckedSnapshotFrames.restored_agrees union (agrees ▸ confirmed)
          exact ⟨target, member, by simp [target, retaining, chosen],
            by simpa only [target, retaining, chosen] using LeafAgreement.restored compared.1 compared.2,
            by simp [target, retaining, chosen]⟩
        | rejected impossible =>
          cases union with
          | merged actual _ => exact (impossible ⟨_, agrees.symm ▸ actual⟩).elim
      | reject enabled loaded impossible =>
        have same := Option.some.inj (enabled.symm.trans provided.enabled)
        obtain ⟨item, available, agrees⟩ := fetch _ (same ▸ loaded)
        let target := retaining provided p world scope status value payload rest saved caller item
        have member : target ∈ probes.map (retaining provided p world scope status value payload rest saved caller) :=
          List.mem_map.mpr ⟨item, available, rfl⟩
        cases chosen : item.tested with
        | restored frame merged =>
          cases merged with
          | merged actual _ => exact (impossible ⟨_, agrees ▸ actual⟩).elim
        | rejected _ =>
          exact ⟨target, member, by simp [target, retaining, chosen],
            by simpa only [target, retaining, chosen] using LeafAgreement.same (.work (.restore rest saved caller)),
            by simp [target, retaining, chosen]⟩⟩

def compile {services : WorldServices Context World} (provided : Provider services) (p : Policy)
    (world : World) (scope : Context) (allowance : Nat) :
    (task : Task) → Option (Catalogue services p world scope task)
  | .minimal live names caller (.expression status [.symbol "collapse-bind", operand]) frame =>
    some (single ⟨world, .work (.minimal live names caller operand frame), [.collect frame], .openCollapse provided.enabled⟩
      (fun next body front answer => by
        change next = world ∧ body = .work (.minimal live names caller operand frame) ∧ front = [.collect frame]
        generalize eq : Entry.Value.expression status [.symbol "collapse-bind", operand] = expr at answer
        cases answer with
        | openCollapse _ =>
          have same := (List.cons.inj (List.cons.inj (Entry.Value.expression.inj eq).2).2).1
          cases same
          exact ⟨rfl, rfl, rfl⟩
        | openSuperpose _ =>
          exact (by decide : ("collapse-bind" : String) ≠ "superpose-bind")
            (Entry.Value.symbol.inj (List.cons.inj (Entry.Value.expression.inj eq).2).1) |>.elim))
  | .minimal _ _ _ (.expression status [.symbol "superpose-bind", .expression tupleStatus pairs]) frame =>
    some (single ⟨world, .work (.restore pairs [] frame), [], .openSuperpose provided.enabled⟩
      (fun next body front answer => by
        change next = world ∧ body = .work (.restore pairs [] frame) ∧ front = []
        generalize eq : Entry.Value.expression status [.symbol "superpose-bind", .expression tupleStatus pairs] = expr at answer
        cases answer with
        | openSuperpose _ =>
          have same := (Entry.Value.expression.inj (List.cons.inj (List.cons.inj (Entry.Value.expression.inj eq).2).2).1).2
          cases same
          exact ⟨rfl, rfl, rfl⟩
        | openCollapse _ =>
          exact (by decide : ("superpose-bind" : String) ≠ "collapse-bind")
            (Entry.Value.symbol.inj (List.cons.inj (Entry.Value.expression.inj eq).2).1) |>.elim))
  | .capture [] saved frame =>
    some (single ⟨world, .returning [(.expression .active saved.reverse, frame)], [], .packed provided.enabled⟩
      (fun _ _ _ answer => by cases answer; exact ⟨rfl, rfl, rfl⟩))
  | .capture (first :: rest) saved frame =>
    if empty : first.1.erase = Atom.empty then
      some (single ⟨world, .work (.capture rest saved frame), [], .skipEmpty provided.enabled empty⟩
        (fun _ _ _ answer => by
          cases answer with
          | skipEmpty => exact ⟨rfl, rfl, rfl⟩
          | capture _ other _ => exact (other empty).elim))
    else capturing provided p world scope first rest saved frame empty
  | .restore [] saved frame =>
    some (single ⟨world, .returning saved.reverse, [], .exhausted provided.enabled⟩
      (fun _ _ _ answer => by cases answer; exact ⟨rfl, rfl, rfl⟩))
  | .restore (.expression status [value, .grounded payload] :: rest) saved frame =>
    scanRestore provided p world scope status value payload rest saved frame allowance
  | _ => none

/-- An exact restoration chooses one actual read reply. Its proposed
record can change neither the snapshot handle nor the reached world. -/
def select {services : WorldServices Context World} (provided : Provider services) (p : Policy)
    (world : World) (scope : Context) (choice : Nat) (record : Option Bindings) (allowance : Nat) :
    (task : Task) → Option (Packet services p world scope task)
  | .restore (.expression _ [value, .grounded payload] :: rest) saved caller => do
    let fetched ← provided.reader.restore scope world payload
    let captured ← (fetched.values[choice]?).attach
    let loaded := (fetched.exact _).mp (List.mem_of_getElem? captured.property)
    match record with
    | some wanted =>
      let restored ← CheckedSnapshotFrames.select p captured.val caller wanted allowance
      return ⟨world, .work (.restore rest ((value, restored.val) :: saved) caller), [],
        .restore provided.enabled loaded restored.property.2⟩
    | none =>
      match CheckedSnapshotFrames.merge p captured.val caller allowance with
      | some (.rejected conflict) => return ⟨world, .work (.restore rest saved caller), [], .reject provided.enabled loaded conflict⟩
      | _ => none
  | _ => none

theorem select_eventually {services : WorldServices Context World} (provided : Provider services) (p : Policy)
    (world : World) (scope : Context) (status : Entry.Status) (value : Entry.Value) (payload : GroundedValue)
    (rest : List Entry.Value) (saved : List Result) (caller captured after : Frame)
    {fetched : Cover (provided.model.restore scope world payload)}
    (observed : provided.reader.restore scope world payload = some fetched)
    (loaded : provided.model.restore scope world payload captured)
    (valid : Frame.SnapshotMergeRel p captured caller after) :
    let task := Task.restore (.expression status [value, .grounded payload] :: rest) saved caller
    ∃ choice lower, ∀ allowance, lower ≤ allowance → ∃ packet,
      select provided p world scope choice (some after.bindings) allowance task = some packet ∧
      packet.next = world ∧ packet.body = .work (.restore rest ((value, after) :: saved) caller) ∧ packet.front = [] := by
  obtain ⟨choice, indexed⟩ := List.mem_iff_getElem?.mp ((fetched.exact _).mpr loaded)
  obtain ⟨lower, ready⟩ := CheckedSnapshotFrames.select_eventually p captured caller after valid
  refine ⟨choice, lower, fun allowance enough => ?_⟩
  obtain ⟨restored, computed, exactFrame⟩ := ready allowance enough
  simp only [select, observed, Bind.bind, Option.bind]
  rw [Option.attach_eq_some _ ⟨captured, indexed⟩]
  simp only [computed, pure]
  exact ⟨_, rfl, rfl, congrArg (fun frame => Leaf.work (.restore rest ((value, frame) :: saved) caller)) exactFrame, rfl⟩

theorem select_rejected_eventually {services : WorldServices Context World} (provided : Provider services) (p : Policy)
    (world : World) (scope : Context) (status : Entry.Status) (value : Entry.Value) (payload : GroundedValue)
    (rest : List Entry.Value) (saved : List Result) (caller captured : Frame)
    {fetched : Cover (provided.model.restore scope world payload)}
    (observed : provided.reader.restore scope world payload = some fetched)
    (loaded : provided.model.restore scope world payload captured)
    (conflict : ¬∃ out, Spec.Bindings.ScopeObservation.LogicalMergeRel captured.bindings caller.bindings out) :
    let task := Task.restore (.expression status [value, .grounded payload] :: rest) saved caller
    ∃ choice lower, ∀ allowance, lower ≤ allowance → ∃ packet,
      select provided p world scope choice none allowance task = some packet ∧
      packet.next = world ∧ packet.body = .work (.restore rest saved caller) ∧ packet.front = [] := by
  obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp ((fetched.exact _).mpr loaded)
  obtain ⟨lower, ready⟩ := CheckedSnapshotFrames.merge_rejected_eventually p captured caller conflict
  refine ⟨index, lower, fun allowance enough => ?_⟩
  simp only [select, observed, Bind.bind, Option.bind]
  rw [Option.attach_eq_some _ ⟨captured, atIndex⟩]
  simp only [ready allowance enough]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

inductive Choice where
  | packet (index : Nat)
  | restore (index : Nat) (record : Option Bindings)

def replay {services : WorldServices Context World} (provided : Provider services) (p : Policy)
    (world : World) (scope : Context) (allowance : Nat) (task : Task) :
    Choice → Option (Packet services p world scope task)
  | .packet index => (compile provided p world scope allowance task).bind fun ready => ready.packets[index]?
  | .restore index record => select provided p world scope index record allowance task

private abbrev Restoration (task : Task) : Prop :=
  ∃ status value payload rest saved caller, task = Task.restore (.expression status [value, .grounded payload] :: rest) saved caller

private theorem compile_other {services : WorldServices Context World} (provided : Provider services) (p : Policy)
    (world : World) (scope : Context) (available : CheckedSnapshotFrames.Reader.Available provided.reader)
    {task : Task} {next : World} {body : Leaf} {front : List Continuation}
    (planned : Plan services p world scope task next body front) (other : ¬Restoration task) :
    ∃ catalogue, compile provided p world scope 0 task = some catalogue := by
  cases planned with
  | openCollapse | openSuperpose | packed | exhausted => exact ⟨_, rfl⟩
  | skipEmpty _ empty =>
    simp only [compile, dif_pos empty]
    exact ⟨_, rfl⟩
  | capture enabled nonempty saves =>
    have model := Option.some.inj (enabled.symm.trans provided.enabled)
    obtain ⟨cover, observed⟩ := available.capture (model ▸ saves)
    simp only [compile, dif_neg nonempty, capturing, observed, bind, Option.bind_some]
    exact ⟨_, rfl⟩
  | restore | reject => exact (other ⟨_, _, _, _, _, _, rfl⟩).elim

private theorem other_body_exact {services : WorldServices Context World} {p : Policy}
    {world : World} {scope : Context} {task : Task} {next : World} {body actual : Leaf} {front : List Continuation}
    (planned : Plan services p world scope task next body front) (other : ¬Restoration task)
    (agrees : LeafAgreement body actual) : actual = body := by
  cases planned with
  | restore | reject => exact (other ⟨_, _, _, _, _, _, rfl⟩).elim
  | openCollapse | openSuperpose | packed | exhausted | skipEmpty | capture => cases agrees; rfl

/-- Build the exact authorized snapshot packet from the host's read.
Neither the chosen record nor the packet index authorizes a world edit. -/
theorem replay_plan {services : WorldServices Context World} (provided : Provider services) (p : Policy)
    (world : World) (scope : Context) (available : CheckedSnapshotFrames.Reader.Available provided.reader)
    {task : Task} {next : World} {body : Leaf} {front : List Continuation}
    (planned : Plan services p world scope task next body front) :
    ∃ choice fuel packet, replay provided p world scope fuel task choice = some packet ∧
      packet.next = next ∧ packet.body = body ∧ packet.front = front := by
  classical
  by_cases restoring : Restoration task
  · obtain ⟨status, value, payload, rest, saved, caller, rfl⟩ := restoring
    cases planned with
    | restore enabled loaded merged =>
      have model := Option.some.inj (enabled.symm.trans provided.enabled)
      have legal := model ▸ loaded
      obtain ⟨_, observed⟩ := available.restore legal
      obtain ⟨index, lower, ready⟩ := select_eventually provided p world scope status value payload rest saved caller
        _ _ observed legal merged
      obtain ⟨packet, chosen, exactWorld, exactBody, exactFront⟩ := ready lower le_rfl
      exact ⟨.restore index (some _), lower, packet, chosen, exactWorld, exactBody, exactFront⟩
    | reject enabled loaded conflict =>
      have model := Option.some.inj (enabled.symm.trans provided.enabled)
      have legal := model ▸ loaded
      obtain ⟨_, observed⟩ := available.restore legal
      obtain ⟨index, lower, ready⟩ := select_rejected_eventually provided p world scope status value payload
        rest saved caller _ observed legal conflict
      exact ⟨.restore index none, lower, ready lower le_rfl⟩
  · obtain ⟨catalogue, compiled⟩ := compile_other provided p world scope available planned restoring
    obtain ⟨packet, listed, exactWorld, agreement, exactFront⟩ := catalogue.covers next body front planned
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp listed
    refine ⟨.packet index, 0, packet, ?_, exactWorld, other_body_exact planned restoring agreement, exactFront⟩
    simp only [replay, compiled, Option.bind_some, found]

def family : PrimitiveFamily := .bindings

def offersAt (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (world : World) (scope : Context) (task : Task) (packets : List (Packet env.services p world scope task))
    (width : Width) : List (Offer (HEControlOnTransform.operations code env p)) :=
  packets.filterMap fun outcome =>
    if exactWidth : outcome.front.length = width.slots.length then
      let data := .app (atom (code.world outcome.next)) (HEBodyReturnOnTransform.replyData outcome.body outcome.front)
      some ⟨family.port width, [atom (code.world world), atom (code.context scope), atom (taskData task)], data, by
        have authority : HEBodyReturnOnTransform.worldRead code (family.plan env p) width _ data :=
          ⟨world, scope, task, outcome.next, outcome.body, outcome.front, rfl, outcome.valid, exactWidth, rfl⟩
        cases width <;> exact authority⟩
    else none

def packetOffers (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (world : World) (scope : Context) (task : Task) (packets : List (Packet env.services p world scope task)) :
    List (Offer (HEControlOnTransform.operations code env p)) :=
  ([.direct, .one] : List Width).flatMap (offersAt code env p world scope task packets)

def offers (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (world : World) (scope : Context) (task : Task) (catalogue : Catalogue env.services p world scope task) :
    List (Offer (HEControlOnTransform.operations code env p)) :=
  packetOffers code env p world scope task catalogue.packets

private theorem request_tag (code : Presentation Context World) {services : WorldServices Context World}
    {p : Policy} {world next : World} {scope : Context} {task : Task} {body : Leaf} {front : List Continuation}
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    (plan : Plan services p world scope task next body front) :
    HEControlOnTransform.encodeFocus code ⟨world, scope, .work task, stack, parents, emitted⟩ =
      packet family.tag (workFields code task world scope stack parents emitted) := by
  cases plan <;> rfl

theorem fires_packet (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (world : World) (scope : Context) (task : Task) (packets : List (Packet env.services p world scope task))
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    {current : Store Expr} (ready : current.WellFormed)
    (encoded : Rows.bagOf current = {HEControlOnTransform.encodeFocus code ⟨world, scope, .work task, stack, parents, emitted⟩})
    {outcome : Packet env.services p world scope task} (present : outcome ∈ packets) :
    HEExecutablePorts.EncodedFiring code (packetOffers code env p world scope task packets) current
      ⟨outcome.next, scope, outcome.body, outcome.front ++ stack, parents, emitted⟩ := by
  obtain ⟨width, size⟩ := PureContinuationRules.width_of_length outcome.valid.frames_bound
  have short : width.slots.length ≤ 1 := size ▸ outcome.valid.frames_bound
  have uses : width ∈ ([.direct, .one] : List Width) := by
    cases width <;> simp_all [Width.slots]
  have fragment : Rows.Fragment HEControlOnTransform.rules :=
    ⟨fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).1,
      fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).2.1,
      fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).2.2⟩
  have listed : primitiveRule family width ∈ HEControlOnTransform.rules := by
    cases width <;> simp_all [HEControlOnTransform.rules, HEControlOnTransform.primitiveRules, family]
  have requested := request_tag code stack parents emitted outcome.valid
  let data := Expr.app (atom (code.world outcome.next)) (HEBodyReturnOnTransform.replyData outcome.body outcome.front)
  have answered : listedRelation (packetOffers code env p world scope task packets) (family.port width)
      [atom (code.world world), atom (code.context scope), atom (taskData task)] data := by
    have authority : HEBodyReturnOnTransform.worldRead code (family.plan env p) width _ data :=
      ⟨world, scope, task, outcome.next, outcome.body, outcome.front, rfl, outcome.valid, size, rfl⟩
    let point : Offer (HEControlOnTransform.operations code env p) :=
      ⟨family.port width, [atom (code.world world), atom (code.context scope), atom (taskData task)], data,
        by cases width <;> exact authority⟩
    exact ⟨point, List.mem_flatMap.mpr ⟨width, uses, List.mem_filterMap.mpr
      ⟨outcome, present, by simp [point, size, data]⟩⟩, rfl, rfl, rfl⟩
  apply FinitePortQueries.realizes_listed_step _ fragment ready listed
  rw [encoded, requested]
  let a := HEBodyReturnOnTransform.ambient code world scope stack parents emitted (atom (taskData task))
  apply (PureContinuationRules.world_step_exact _ (.work family.tag) (family.port width) width a _).mpr
  refine ⟨atom (code.world outcome.next), .sym (HEWorkView.leafView outcome.body).1,
    fields (HEWorkView.leafView outcome.body).2, HEBodyReturnOnTransform.frameData outcome.front,
    (List.length_map _).trans size, answered, ?_⟩
  change _ = {(PureContinuationRules.outcome
    (HEBodyReturnOnTransform.ambient code outcome.next scope stack parents emitted (atom (taskData task)))
    (.sym (HEWorkView.leafView outcome.body).1) (fields (HEWorkView.leafView outcome.body).2)
    (HEBodyReturnOnTransform.frameData outcome.front))}
  rw [HEBodyReturnOnTransform.outcome_exact]
  cases outcome.body <;> rfl

theorem fires_member (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (world : World) (scope : Context) (task : Task) (catalogue : Catalogue env.services p world scope task)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    {current : Store Expr} (ready : current.WellFormed)
    (encoded : Rows.bagOf current = {HEControlOnTransform.encodeFocus code ⟨world, scope, .work task, stack, parents, emitted⟩})
    {outcome : Packet env.services p world scope task} (present : outcome ∈ catalogue.packets) :
    HEExecutablePorts.EncodedFiring code (offers code env p world scope task catalogue) current
      ⟨outcome.next, scope, outcome.body, outcome.front ++ stack, parents, emitted⟩ :=
  fires_packet code env p world scope task catalogue.packets stack parents emitted ready encoded present

/-- The world edge and retained stack are exact. Only the newly restored
frame may use another binding-record presentation. -/
theorem realizes_move (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (world : World) (scope : Context) (task : Task) (supported : HESnapshotEntry.covered task = true)
    (catalogue : Catalogue env.services p world scope task) (stack : List Continuation)
    (parents : List (Parent Context)) (emitted : List Result) {sourceTarget : HEFocused.Focus Context World}
    (source : HEExecutablePorts.Move env p ⟨world, scope, .work task, stack, parents, emitted⟩ sourceTarget)
    {current : Store Expr} (ready : current.WellFormed)
    (encoded : Rows.bagOf current = {HEControlOnTransform.encodeFocus code ⟨world, scope, .work task, stack, parents, emitted⟩}) :
    ∃ outcome ∈ catalogue.packets, ∃ originalBody,
      sourceTarget = ⟨outcome.next, scope, originalBody, outcome.front ++ stack, parents, emitted⟩ ∧
      LeafAgreement originalBody outcome.body ∧
      HEExecutablePorts.EncodedFiring code (offers code env p world scope task catalogue) current
        ⟨outcome.next, scope, outcome.body, outcome.front ++ stack, parents, emitted⟩ := by
  obtain ⟨next, old, front, plan, rfl⟩ :=
    (HESnapshotEntry.step_iff env p task supported world scope stack parents emitted sourceTarget).mp source
  obtain ⟨out, member, worldEq, bodyEq, framesEq⟩ := catalogue.covers next old front plan
  exact ⟨out, member, old, by rw [worldEq, framesEq], bodyEq,
    fires_member code env p world scope task catalogue stack parents emitted ready encoded member⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotOffers
