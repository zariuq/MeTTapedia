module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationTickets
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationRecordSelection
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEInvocationOffers
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedAtomPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEBodyOffers
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotOffers
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEMinimalOffers
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEApplicationOffers
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEReturnOffers

/-! Select the condition catalogue of the reached HE instruction. These
catalogues authorize replies to the shared Transform rules; they do not
perform the transition. A failed catalogue is distinct from an available
catalogue whose list is empty. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedOffers

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open Spec.Eval.Steps (EquationWork)
open RecursiveTasks.Contextual (Task Continuation)
open HEFocused (Focus Leaf Parent NativeRequest)
open HEInvocationEntry (Input Mode Request)
open HECheckedLookupPort (ReplyPlan Batch)
open HECoherentEquationReplay (nameFence)
open HENativeOnTransform (Presentation)
open HEEquationTickets (Ticket Book)
open CheckedInvocationSelection (Profile)
open ScopedInvocationSupport (boundedLookup)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open Mettapedia.Machines.TIsa.Derivation.Conditions.FinitePortQueries (Offer)

variable {Context World : Type}

structure Provider (Context World : Type) where
  base : WorldEnvironment Context World
  native : HEFinitePorts.NativeList Context World
  profile : Profile
  arguments : base.arguments = profile.service
  lookup : base.lookup = scopedLookup
  callable : ∀ operator, Decidable (base.dispatch.executable operator)
  grounded : HEGroundedInvocationPort.Reader (HEExecutablePorts.listEnvironment base native).services
  snapshots : Option (HESnapshotOffers.Provider (HEExecutablePorts.listEnvironment base native).services)
  contexts : List Context
  context_complete : ∀ label, label ∈ contexts

def Provider.environment (source : Provider Context World) : WorldEnvironment Context World :=
  HEExecutablePorts.listEnvironment source.base source.native

abbrev Offers (code : Presentation Context World) (source : Provider Context World) (p : Policy) :=
  List (Offer (HEControlOnTransform.operations code source.environment p))

/-- An explicit presentation choice must match the reached instruction.
It never authorizes a world reply or a publication. -/
inductive RecordChoice where
  | unify (record : Bindings)
  | equations (batchIndex : Nat) (records : List Bindings)
  | snapshot (choice : HESnapshotOffers.Choice)
  | grounded (replyIndex : Nat) (recordFuel : Nat) (records : List Bindings)
  | cast (familyIndex : Nat) (choice : CheckedCastChoices.FamilyChoice)
  | interpret (route : HEScopedApplicationPort.Selection)
  | body (choice : HEBodyOffers.Choice)

inductive Work (source : Provider Context World) (p : Policy) (world : World) (label : Context)
    (retained : List String) (allowance : Nat) : Task → Type where
  | native (request : NativeRequest) : Work source p world label retained allowance request.task
  | scoped (request : HEContextEntry.Request) : Work source p world label retained allowance request.task
  | atom (request : HEAtomEntry.Request) (checked :
      HEScopedAtomPort.Prepared retained source.profile (source.environment.view world label) p request) :
      Work source p world label retained allowance request.task
  | selectedAtom (request : HEAtomEntry.Request)
      (compiled : HEAtomCatalogue.CheckedReply source.environment world label p request) :
      Work source p world label retained allowance request.task
  | enter (input : Input) (mode : Mode) (checked :
      HEInvocationOffers.Catalogue source.environment p world label input retained allowance mode) :
      Work source p world label retained allowance (Request.invoke input mode).task
  | selectedEquation (input : Input) (mode : Mode) (safe : mode.mayInvoke input)
      (ordinary : NonGroundedCallRel source.environment.dispatch input.value.erase)
      (batch : Batch (source.environment.view world label) input mode) :
      Work source p world label retained allowance (Request.invoke input mode).task
  | selectedGrounded (input : Input) (mode : Mode)
      {call : HEGroundedInvocationPort.Call source.environment.dispatch input mode}
      (packet : HEGroundedInvocationPort.Packet source.environment.services source.environment.dispatch
        p world label input mode call) :
      Work source p world label retained allowance (Request.invoke input mode).task
  | retry (input : Input) (expected : Option Atom) (work : List EquationWork)
      (checked : ReplyPlan source.environment p world label (.retained input expected work)) :
      Work source p world label retained allowance (Request.retained input expected work).task
  | application {task : Task} (checked : HEApplicationOffers.Prepared task) :
      Work source p world label retained allowance task
  | snapshot {task : Task} (checked : HESnapshotOffers.Catalogue source.environment.services p world label task) :
      Work source p world label retained allowance task
  | selectedSnapshot {task : Task} (checked : HESnapshotOffers.Packet source.environment.services p world label task) :
      Work source p world label retained allowance task
  | minimal {task : Task} (checked : HEMinimalOffers.Catalogue source.environment.dispatch p task) :
      Work source p world label retained allowance task
  | body {task : Task} (checked : HEBodyOffers.Catalogue (source.environment.view world label)
      (boundedLookup (HEBodyOffers.alphabetFor retained (source.environment.view world label) task)) p task) :
      Work source p world label retained allowance task
  | selectedBody {task : Task} (checked : HEBodyOffers.Selected retained (source.environment.view world label) p task) :
      Work source p world label retained allowance task

protected def ordinaryWork (source : Provider Context World) (p : Policy) (world : World) (label : Context)
    (retained : List String) (allowance : Nat) (book : Book) (task : Task) :
    Option (Work source p world label retained allowance task) := do
  let env := source.environment
  match native : NativeRequest.recognize task with
  | some request => return NativeRequest.recognize_exact native ▸ .native request
  | none =>
    match scopeRead : HEContextEntry.Request.recognize task with
    | some request => return HEContextEntry.Request.recognize_exact scopeRead ▸ .scoped request
    | none =>
      match invoke : Request.recognize task with
      | some (.invoke input mode) =>
        let route := HEInvocationOffers.choose env.dispatch source.callable input mode
        let checked ← HEInvocationOffers.compile env source.grounded p world label input retained allowance route
        return Request.recognize_exact invoke ▸ .enter input mode checked
      | some (.retained input expected pending) =>
        let saved ← HEEquationTickets.recover book input pending
        let checked ← HECheckedLookupPort.resume env p world label input expected pending saved.down allowance
        return Request.recognize_exact invoke ▸ .retry input expected pending checked
      | none =>
        match atom : HEAtomEntry.Request.recognize task with
        | some request =>
          let checked ← HEScopedAtomPort.prepare retained source.profile (env.view world label) p request allowance
          return HEAtomEntry.Request.recognize_exact atom ▸ .atom request checked
        | none =>
          if HESnapshotEntry.covered task then
            let provider ← source.snapshots
            (HESnapshotOffers.compile provider p world label allowance task).map Work.snapshot
          else if HEBodyEntry.covered task then
            (HEBodyOffers.compile retained (env.view world label) p task allowance).map Work.body
          else if HEMinimalEntry.covered task then
            (HEMinimalOffers.compile env.dispatch p allowance task).map Work.minimal
          else
            (HEApplicationOffers.prepare task).map Work.application
open Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedOffers (ordinaryWork)

def prepareWork (source : Provider Context World) (p : Policy) (world : World) (label : Context)
    (retained : List String) (allowance : Nat) (book : Book) (task : Task)
    (selection : Option RecordChoice := none) : Option (Work source p world label retained allowance task) :=
  match selection with
  | none => ordinaryWork source p world label retained allowance book task
  | some (.unify record) => (HEMinimalOffers.compileSelected source.environment.dispatch p allowance record task).map Work.minimal
  | some (.equations index records) =>
    match route : Request.recognize task with
    | some (.invoke input mode) =>
      match HEInvocationOffers.choose source.environment.dispatch source.callable input mode with
      | .equations safe ordinary => do
        let space := source.environment.view world label
        let catalog ← HEEquationOrbitPort.compile space input mode retained allowance
        let base ← catalog[index]?
        let chosen ← HEEquationRecordSelection.select p input base records allowance
        return Request.recognize_exact route ▸ .selectedEquation input mode safe ordinary chosen
      | _ => none
    | _ => none
  | some (.snapshot choice) => do
    let provider ← source.snapshots
    (HESnapshotOffers.replay provider p world label allowance task choice).map Work.selectedSnapshot
  | some (.grounded index recordFuel records) =>
    match route : Request.recognize task with
    | some (.invoke input mode) =>
      match HEInvocationOffers.choose source.environment.dispatch source.callable input mode with
      | .grounded call => do
        let env := source.environment
        let offered ← HEGroundedInvocationPort.compile env.services env.dispatch source.grounded p world label input mode call allowance
        let reply ← offered.packets[index]?
        let chosen ← reply.select recordFuel records
        return Request.recognize_exact route ▸ .selectedGrounded input mode chosen
      | _ => none
    | _ => none
  | some (.cast familyIndex choice) =>
    match atom : HEAtomEntry.Request.recognize task with
    | some request => do
      let chosen ← HEScopedCastPort.select source.environment source.lookup world label p request retained
        allowance familyIndex choice
      return HEAtomEntry.Request.recognize_exact atom ▸ .selectedAtom request ⟨.cast chosen.values, chosen.allowed⟩
    | none => none
  | some (.interpret route) =>
    match atom : HEAtomEntry.Request.recognize task with
    | some request => do
      let chosen ← HEScopedApplicationPort.select source.environment source.profile source.arguments source.lookup
        world label p request retained allowance route
      return HEAtomEntry.Request.recognize_exact atom ▸ .selectedAtom request chosen
    | none => none
  | some (.body choice) =>
    (HEBodyOffers.select retained (source.environment.view world label) p task allowance choice).map Work.selectedBody

theorem prepare_selectedBody (source : Provider Context World) (p : Policy) (world : World) (label : Context)
    (retained : List String) (allowance : Nat) (book : Book) (task : Task)
    (choice : HEBodyOffers.Choice) {checked : HEBodyOffers.Selected retained (source.environment.view world label) p task}
    (ready : HEBodyOffers.select retained (source.environment.view world label) p task allowance choice = some checked) :
    prepareWork source p world label retained allowance book task (some (.body choice)) =
      some (.selectedBody checked) :=
  congrArg (Option.map Work.selectedBody) ready

theorem prepare_minimal (source : Provider Context World) (p : Policy) (world : World) (label : Context)
    (retained : List String) (allowance : Nat) (book : Book) (task : Task)
    (supported : HEMinimalEntry.covered task = true)
    (native : NativeRequest.recognize task = none) (noScope : HEContextEntry.Request.recognize task = none)
    (noSnapshot : HESnapshotEntry.covered task = false)
    {checked : HEMinimalOffers.Catalogue source.environment.dispatch p task}
    (ready : HEMinimalOffers.compile source.environment.dispatch p allowance task = some checked) :
    prepareWork source p world label retained allowance book task = some (.minimal checked) := by
  cases task <;> simp only [HEMinimalEntry.covered, Bool.false_eq_true] at supported
  case offers => cases ready
  case minimal =>
    simp only [prepareWork, ordinaryWork, Request.recognize, HEAtomEntry.Request.recognize,
      noSnapshot, Bool.false_eq_true, if_false, HEBodyEntry.covered, HEMinimalEntry.covered, if_true, ready, Option.map_some]
    split
    · rename_i request recognized
      rw [native] at recognized
      cases recognized
    · split
      · rename_i request recognized
        rw [noScope] at recognized
        cases recognized
      · rfl

theorem prepare_enter (source : Provider Context World) (p : Policy) (world : World) (label : Context)
    (retained : List String) (allowance : Nat) (book : Book) (input : Input) (mode : Mode)
    {checked : HEInvocationOffers.Catalogue source.environment p world label input retained allowance mode}
    (ready : HEInvocationOffers.compile source.environment source.grounded p world label input retained allowance
      (HEInvocationOffers.choose source.environment.dispatch source.callable input mode) = some checked) :
    prepareWork source p world label retained allowance book (Request.invoke input mode).task = some (.enter input mode checked) := by
  cases mode <;> exact congrArg (fun computed => computed.bind (fun catalogue => some (Work.enter input _ catalogue))) ready

theorem prepare_selectedCast (source : Provider Context World) (p : Policy) (world : World) (label : Context)
    (retained : List String) (allowance : Nat) (book : Book) (request : HEAtomEntry.Request)
    (familyIndex : Nat) (choice : CheckedCastChoices.FamilyChoice)
    {checked : HECheckedCastPort.Compiled source.environment world label p request}
    (ready : HEScopedCastPort.select source.environment source.lookup world label p request retained allowance
      familyIndex choice = some checked) :
    prepareWork source p world label retained allowance book request.task (some (.cast familyIndex choice)) =
      some (.selectedAtom request ⟨.cast checked.values, checked.allowed⟩) := by
  cases request with
  | mk live scope value expected frame =>
    let atom : HEAtomEntry.Request := ⟨live, scope, value, expected, frame⟩
    let work (compiled : HECheckedCastPort.Compiled source.environment world label p atom) :=
      Work.selectedAtom (source := source) (p := p) (world := world) (label := label)
        (retained := retained) (allowance := allowance) atom ⟨.cast compiled.values, compiled.allowed⟩
    change (HEScopedCastPort.select source.environment source.lookup world label p atom
      retained allowance familyIndex choice).bind (fun result => some (work result)) = some (work checked)
    exact congrArg (fun selected => selected.bind (fun result => some (work result))) ready

theorem prepare_selectedApplication (source : Provider Context World) (p : Policy) (world : World) (label : Context)
    (retained : List String) (allowance : Nat) (book : Book) (request : HEAtomEntry.Request)
    (route : HEScopedApplicationPort.Selection) {checked : HEAtomCatalogue.CheckedReply source.environment world label p request}
    (ready : HEScopedApplicationPort.select source.environment source.profile source.arguments source.lookup
      world label p request retained allowance route = some checked) :
    prepareWork source p world label retained allowance book request.task (some (.interpret route)) =
      some (.selectedAtom request checked) := by
  cases request with
  | mk live scope value expected frame =>
    let atom : HEAtomEntry.Request := ⟨live, scope, value, expected, frame⟩
    let work := Work.selectedAtom (source := source) (p := p) (world := world) (label := label)
      (retained := retained) (allowance := allowance) atom
    change (HEScopedApplicationPort.select source.environment source.profile source.arguments source.lookup
      world label p atom retained allowance route).bind (fun result => some (work result)) = some (work checked)
    exact congrArg (fun selected => selected.bind (fun result => some (work result))) ready

theorem prepare_atom (source : Provider Context World) (p : Policy) (world : World) (label : Context)
    (retained : List String) (allowance : Nat) (book : Book) (request : HEAtomEntry.Request)
    {ready : HEScopedAtomPort.Prepared retained source.profile (source.environment.view world label) p request}
    (computed : HEScopedAtomPort.prepare retained source.profile (source.environment.view world label) p request allowance = some ready) :
    prepareWork source p world label retained allowance book request.task = some (.atom request ready) := by
  cases request with
  | mk live scope value expected frame =>
    let atom : HEAtomEntry.Request := ⟨live, scope, value, expected, frame⟩
    let work := Work.atom (source := source) (p := p) (world := world) (label := label)
      (retained := retained) (allowance := allowance) atom
    change (HEScopedAtomPort.prepare retained source.profile (source.environment.view world label) p
      atom allowance).bind (fun result => some (work result)) = some (work ready)
    exact congrArg (fun selected => selected.bind (fun result => some (work result))) computed

theorem prepare_selectedEquation (source : Provider Context World) (p : Policy) (world : World) (label : Context)
    (retained : List String) (allowance : Nat) (book : Book) (input : Input) (mode : Mode)
    (safe : mode.mayInvoke input) (ordinary : NonGroundedCallRel source.environment.dispatch input.value.erase)
    (route : HEInvocationOffers.choose source.environment.dispatch source.callable input mode = .equations safe ordinary)
    {batches : List (Batch (source.environment.view world label) input mode)}
    (built : HEEquationOrbitPort.compile (source.environment.view world label) input mode retained allowance = some batches)
    (index : Nat) {base chosen : Batch (source.environment.view world label) input mode} (atIndex : batches[index]? = some base)
    (records : List Bindings) (picked : HEEquationRecordSelection.select p input base records allowance = some chosen) :
    prepareWork source p world label retained allowance book (Request.invoke input mode).task (some (.equations index records)) =
      some (.selectedEquation input mode safe ordinary chosen) := by
  cases mode <;>
    simp [prepareWork, Request.task, Request.recognize, route, built, atIndex, picked, Bind.bind, Option.bind, pure]

theorem prepare_retry (source : Provider Context World) (p : Policy) (world : World) (label : Context)
    (retained : List String) (allowance : Nat) (book : Book) (input : Input) (expected : Option Atom) (work : List EquationWork)
    {saved : PLift (HEEquationTickets.Evidence input work)} (cached : HEEquationTickets.recover book input work = some saved)
    {plan : ReplyPlan source.environment p world label (.retained input expected work)}
    (checked : HECheckedLookupPort.resume source.environment p world label input expected work saved.down allowance = some plan) :
    prepareWork source p world label retained allowance book (Request.retained input expected work).task =
      some (.retry input expected work plan) := by
  cases expected <;> simp [prepareWork, ordinaryWork, Request.task, Request.recognize,
    NativeRequest.recognize, HEContextEntry.Request.recognize, cached, checked, Bind.bind, Option.bind, pure]

theorem prepare_selectedSnapshot (source : Provider Context World) (p : Policy) (world : World) (label : Context)
    (retained : List String) (allowance : Nat) (book : Book) (task : Task) (choice : HESnapshotOffers.Choice)
    {provider : HESnapshotOffers.Provider source.environment.services}
    (usable : source.snapshots = some provider)
    {packet : HESnapshotOffers.Packet source.environment.services p world label task}
    (built : HESnapshotOffers.replay provider p world label allowance task choice = some packet) :
    prepareWork source p world label retained allowance book task (some (.snapshot choice)) =
      some (.selectedSnapshot packet) := by
  simp only [prepareWork, usable, Bind.bind, Option.bind]
  exact congrArg (Option.map Work.selectedSnapshot) built

theorem prepare_selectedGrounded (source : Provider Context World) (p : Policy) (world : World) (label : Context)
    (retained : List String) (allowance : Nat) (book : Book) (input : Input) (mode : Mode)
    {call : HEGroundedInvocationPort.Call source.environment.dispatch input mode}
    (route : HEInvocationOffers.choose source.environment.dispatch source.callable input mode = .grounded call)
    {catalogue : HEGroundedInvocationPort.Catalogue source.environment.services source.environment.dispatch p world label input mode call}
    (built : HEGroundedInvocationPort.compile source.environment.services source.environment.dispatch source.grounded
      p world label input mode call allowance = some catalogue)
    (index recordFuel : Nat) (records : List Bindings)
    {entry picked : HEGroundedInvocationPort.Packet source.environment.services source.environment.dispatch p world label input mode call}
    (indexed : catalogue.packets[index]? = some entry) (selected : entry.select recordFuel records = some picked) :
    prepareWork source p world label retained allowance book (Request.invoke input mode).task
      (some (.grounded index recordFuel records)) = some (.selectedGrounded input mode picked) := by
  cases mode <;> simp [prepareWork, Request.task, Request.recognize, route, built, indexed, selected, Bind.bind, Option.bind, pure]

theorem prepare_application (source : Provider Context World) (p : Policy) (world : World) (label : Context)
    (retained : List String) (allowance : Nat) (book : Book) {task : Task} {body : Leaf}
    {front : List Continuation} (planned : HEApplicationEntry.Plan task body front) :
    prepareWork source p world label retained allowance book task = some (.application ⟨(body, front), planned⟩) := by
  have ⟨snapshots, bodyPort, minimal⟩ : HESnapshotEntry.covered task = false ∧
      HEBodyEntry.covered task = false ∧ HEMinimalEntry.covered task = false := by
    cases planned <;> exact ⟨rfl, rfl, rfl⟩
  simp only [prepareWork, ordinaryWork, snapshots, bodyPort, minimal, Bool.false_eq_true, if_false,
    HEApplicationOffers.prepare_plan planned, Option.map_some]
  cases planned <;> rfl

def Work.offers (code : Presentation Context World) {source : Provider Context World} {p : Policy}
    {world : World} {label : Context} {retained : List String} {allowance : Nat} {task : Task}
    (checked : Work source p world label retained allowance task) : Offers code source p :=
  let env := source.environment
  match checked with
  | .native request => HEExecutablePorts.nativeOffers code source.base source.native p request world label
  | .scoped request => HEExecutablePorts.contextOffers code env p source.contexts label request
  | .atom request catalogue => HEScopedAtomPort.offers code env source.profile source.arguments source.lookup
      p request world label catalogue
  | .selectedAtom _ compiled => [compiled.offer code]
  | .enter _ _ catalogue => catalogue.offers code
  | .selectedEquation input mode safe ordinary batch =>
    (HECheckedLookupPort.enter env p world label input mode batch safe ordinary).offers code
  | .selectedGrounded _ _ packet => packet.reply.offers code
  | .retry _ _ _ reply => reply.offers code
  | .application _ => HEApplicationOffers.offers code env p task
  | .snapshot catalogue => HESnapshotOffers.offers code env p world label task catalogue
  | .selectedSnapshot packet => HESnapshotOffers.packetOffers code env p world label task [packet]
  | .minimal catalogue => HEMinimalOffers.offers code env p task catalogue
  | .body catalogue => HEBodyOffers.offers code env source.lookup p task world label catalogue
  | .selectedBody checked => HEBodyOffers.chosenOffers code env source.lookup p task world label checked

structure Destination (Context World : Type) where
  focus : Focus Context World
  captured : List Ticket := []

def atPlan {env : WorldEnvironment Context World} {p : Policy} {world : World} {label : Context}
    {request : Request} (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    (plan : ReplyPlan env p world label request) (captured : List Ticket := []) :
    Option (Destination Context World) :=
  (HEInvocationEntry.continuation p env.dispatch request plan.reply).map fun (body, front) =>
    ⟨⟨plan.next, label, body, front ++ stack, parents, emitted⟩, captured⟩

/-- The replies also give a finite readback alphabet. A caller may use a
destination only if the machine actually publishes its exact encoding.
Each equation destination carries only the frontier it selected. -/
def Work.destinations {source : Provider Context World} {p : Policy} {world : World} {label : Context}
    {retained : List String} {allowance : Nat} {task : Task}
    (checked : Work source p world label retained allowance task)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result) :
    List (Destination Context World) :=
  let localTarget := fun body front =>
    Destination.mk (⟨world, label, body, front ++ stack, parents, emitted⟩ : Focus Context World) []
  match checked with
  | .native request =>
    (source.native label world request.name.erase request.operation.erase request.argument.erase request.frame).map fun (results, next) =>
      ⟨⟨next, label, .returning results, stack, parents, emitted⟩, []⟩
  | .scoped request =>
    match request.childTask p with
    | none => [localTarget (.returning [(.grounded (source.environment.services.contextPayload label), request.frame)]) []]
    | some (handle, childTask) => source.contexts.filterMap fun child =>
      if source.environment.services.contextPayload child = handle then
        some ⟨⟨world, child, .work childTask, [], ⟨label, stack⟩ :: parents, emitted⟩, []⟩
      else none
  | .atom request catalogue =>
    catalogue.replies.map fun reply => ⟨HEAtomCatalogue.resumed world label p request reply stack parents emitted, []⟩
  | .selectedAtom request compiled =>
    [⟨HEAtomCatalogue.resumed world label p request compiled.val stack parents emitted, []⟩]
  | .enter input mode compiled =>
    match compiled with
    | .equations safe ordinary batches _ => batches.filterMap fun batch =>
      atPlan stack parents emitted (HECheckedLookupPort.enter source.environment p world label input mode batch safe ordinary)
        [HEEquationTickets.capture batch]
    | other => other.plans.filterMap fun plan => atPlan stack parents emitted plan
  | .selectedEquation input mode _ _ batch =>
    [⟨⟨world, label, HEEquationOrbitPort.nextLeaf input mode batch.val, stack, parents, emitted⟩,
      [HEEquationTickets.capture batch]⟩]
  | .selectedGrounded _ _ packet => (atPlan stack parents emitted packet.reply).toList
  | .retry _ _ _ plan => (atPlan stack parents emitted plan).toList
  | .application plan => [localTarget plan.val.1 plan.val.2]
  | .snapshot catalogue => catalogue.packets.map fun plan =>
    ⟨⟨plan.next, label, plan.body, plan.front ++ stack, parents, emitted⟩, []⟩
  | .selectedSnapshot plan =>
    [⟨⟨plan.next, label, plan.body, plan.front ++ stack, parents, emitted⟩, []⟩]
  | .minimal catalogue => catalogue.candidates.map fun selected => localTarget selected.body selected.front
  | .body catalogue => catalogue.values.map fun (nextLeaf, front) => localTarget nextLeaf front
  | .selectedBody checked => [localTarget checked.val.1 checked.val.2]

theorem Work.enter_destination {source : Provider Context World} {p : Policy} {world : World} {label : Context}
    {retained : List String} {allowance : Nat} {input : Input} {mode : Mode}
    (checked : HEInvocationOffers.Catalogue source.environment p world label input retained allowance mode)
    {plan : ReplyPlan source.environment p world label (.invoke input mode)} (chosen : plan ∈ checked.plans)
    {body : Leaf} {front : List Continuation}
    (scheduled : HEInvocationEntry.continuation p source.environment.dispatch (.invoke input mode) plan.reply = some (body, front))
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result) :
    ∃ captured, ⟨⟨plan.next, label, body, front ++ stack, parents, emitted⟩, captured⟩ ∈
      (Work.enter input mode checked).destinations stack parents emitted := by
  cases checked with
  | equations safe ordinary batches _ =>
    obtain ⟨batch, present, rfl⟩ := List.mem_map.mp chosen
    exact ⟨[HEEquationTickets.capture batch], List.mem_filterMap.mpr ⟨batch, present, by simp [atPlan, scheduled]⟩⟩
  | error | embedded | grounded =>
    exact ⟨[], List.mem_filterMap.mpr ⟨plan, chosen, by simp [atPlan, scheduled]⟩⟩

theorem Work.retry_destination {source : Provider Context World} {p : Policy} {world : World} {label : Context}
    {retained : List String} {allowance : Nat} {input : Input} {expected : Option Atom} {work : List EquationWork}
    (plan : ReplyPlan source.environment p world label (.retained input expected work))
    {body : Leaf} {front : List Continuation}
    (scheduled : HEInvocationEntry.continuation p source.environment.dispatch (.retained input expected work) plan.reply =
      some (body, front))
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result) :
    ⟨⟨plan.next, label, body, front ++ stack, parents, emitted⟩, []⟩ ∈
      (Work.retry (retained := retained) (allowance := allowance) input expected work plan).destinations stack parents emitted := by
  simp [Work.destinations, atPlan, scheduled]

theorem Work.selectedGrounded_destination {source : Provider Context World} {p : Policy} {world : World} {label : Context}
    {retained : List String} {allowance : Nat} {input : Input} {mode : Mode}
    {call : HEGroundedInvocationPort.Call source.environment.dispatch input mode}
    (packet : HEGroundedInvocationPort.Packet source.environment.services source.environment.dispatch p world label input mode call)
    {body : Leaf} {front : List Continuation}
    (scheduled : HEInvocationEntry.continuation p source.environment.dispatch (.invoke input mode) packet.reply.reply =
      some (body, front))
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result) :
    ⟨⟨packet.reply.next, label, body, front ++ stack, parents, emitted⟩, []⟩ ∈
      (Work.selectedGrounded (source := source) (retained := retained) (allowance := allowance) input mode packet).destinations stack parents emitted := by
  simp [Work.destinations, atPlan, scheduled]

structure Read (code : Presentation Context World) (source : Provider Context World) (p : Policy) where
  offers : Offers code source p
  destinations : List (Destination Context World)

/-- Read exactly the active request. In particular the current space is
never consulted for a saved equation suffix. -/
def prepare (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (past : Trace Result) (allowance : Nat) (book : Book)
    (reached : Focus Context World) (selection : Option RecordChoice := none) : Option (Read code source p) :=
  match reached.leaf, reached.stack, selection with
  | .returning _, _, some _ => none
  | .returning results, [], none =>
    some ⟨[], (HEFocused.returnNext reached.world reached.scope results reached.parents reached.emitted).toList.map
      (fun next => ⟨next, []⟩)⟩
  | .returning results, frame :: older, none =>
    (HEReturnOffers.compile source.environment.services p results frame).map fun next =>
      ⟨HEReturnOffers.offers code source.environment p frame results,
        [⟨⟨reached.world, reached.scope, next.val.1, next.val.2 ++ older, reached.parents, reached.emitted⟩, []⟩]⟩
  | .work task, stack, selection =>
    (prepareWork source p reached.world reached.scope (nameFence reached past visible) allowance book task selection).map
      fun checked => ⟨checked.offers code, checked.destinations stack reached.parents reached.emitted⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedOffers
