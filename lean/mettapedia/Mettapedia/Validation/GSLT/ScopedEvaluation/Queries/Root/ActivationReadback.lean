module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Agenda
public import Mettapedia.Validation.GSLT.ScopedEvaluation.CallScheduleJournal
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Root.Journal
public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallScheduleRefinement

/-! # Source readback of native root activations

The scheduler handles are aligned with the decoded demand and publication
journal. Each activation has a source input and an earlier answer table.
Its complete scan accounts for the source premise reads, including
repeated reads, and for all source replies. Interrupted activations still
justify the reads and publications already recorded.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.ActivationReadback

open Lean (Json)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Hosting.Premises CallTableReplay
open PrivateCalls.Source.RootCalls (Answer program source_occurrence_iff_walk)
open PrivateCalls.Queries.Root (Journal JournalEntry WireAnswer observeAnswer plan)
open PrivateCalls.Schedule (Event)

local instance : DecidableEq Witness := ReferenceStep.witnessEq

abbrev Table := Snapshot Pattern Answer

protected inductive LinkedEntry where
  | demand (handle : Nat) (subject : Pattern)
  | publish (handle answer : Nat) (subject : Pattern) (reply : WireAnswer)
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.ActivationReadback (LinkedEntry)

protected def link : List JournalEntry → List (Nat × Option Nat) → Except String (List LinkedEntry)
  | [], [] => pure []
  | entry :: entries, (handle,answer) :: identities => do
    let linked ← match entry, answer with
      | .demand q,none => pure (.demand handle q)
      | .publish q reply,some id => pure (.publish handle id q reply)
      | _,_ => throw "root journal entry has the wrong identity shape"
    return linked :: (← Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.ActivationReadback.link entries identities)
  | _,_ => throw "root journal and identity list have different lengths"
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.ActivationReadback (link)

structure Model where
  program : PrivateCalls.Source.RootCalls.RootProgram
  plan : SharedCalls.Effective program
  observe : Answer → Option WireAnswer

def ordinary (language : LanguageDef.Source) : Model :=
  ⟨program (EvaluationPremiseMachine.table language),plan language,observeAnswer⟩

protected structure Active (model : Model) where
  input : Pattern
  before : Table
  supported : Supported model.program before
  registry : before.Registry
  reads : List Pattern := []
  ticks : Nat := 0
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.ActivationReadback (Active)

structure Charge (model : Model) where
  input : Pattern
  before : Table
  ticks : Nat
  supported : Supported model.program before
  registry : before.Registry
  bounded : ticks ≤ scanWork model.plan before.read input

structure Activation (model : Model) extends Charge model where
  reads : List Pattern
  replies : List Answer
  readback : reads.Perm (scan model.plan before.read input).requests
  returns : ∀ answer ∈ (scan model.plan before.read input).replies, answer ∈ replies
  charged : ticks = scanWork model.plan before.read input

structure ScanState (model : Model) where
  table : Table
  supported : Supported model.program table
  registry : table.Registry
  active : Option (Active model) := none
  completed : List (Activation model) := []

def ScanState.empty (model : Model) : ScanState model :=
  { table := .empty
    supported := by intro _ _ present; simp [Snapshot.read,Snapshot.empty] at present
    registry := Snapshot.empty_registry }

protected def ScanState.add {model : Model} (state : ScanState model) (entry : Entry Pattern Answer) :
    Except String (ScanState model) := do
  match admitted : accept model.plan state.table entry with
  | none => throw "invalid root demand or publication in the activation"
  | some table => return {state with
      table
      supported := accept_supported model.plan state.supported admitted
      registry := accept_registry model.plan state.registry admitted}

def ScanState.demand {model : Model} (state : ScanState model) (subject : Pattern) :
    Except String (ScanState model) := state.add (.demand subject)

def ScanState.isActive {model : Model} (state : ScanState model) : Bool := state.active.isSome

def ScanState.listen {model : Model} (state : ScanState model) (subject : Pattern) : Except String (ScanState model) := do
  let some active := state.active | throw "premise read outside an active root scan"
  unless subject ∈ (scan model.plan active.before.read active.input).requests do
    throw "native premise read is absent from the source scan"
  unless active.before.read subject = state.table.read subject do
    throw "native premise read changed during its root activation"
  return {state with active := some {active with reads := subject :: active.reads}}

def ScanState.finishScan {model : Model} (state : ScanState model) : Except String (ScanState model) := do
  match state.active with
  | none => pure state
  | some active =>
    let observed := active.reads.reverse
    let expected := scan model.plan active.before.read active.input
    if readback : observed.Perm expected.requests then
      let replies := state.table.read active.input
      if returns : ∀ answer ∈ expected.replies, answer ∈ replies then
        if charged : active.ticks = scanWork model.plan active.before.read active.input then
          return { state with
            active := none
            completed := ⟨⟨active.input,active.before,active.ticks,active.supported,active.registry,charged.le⟩,
              observed,replies,readback,returns,charged⟩ :: state.completed }
        else throw "completed root activation has the wrong premise work charge"
      else throw "completed root activation skips a source reply"
    else throw "completed root activation has the wrong premise reads"

def ScanState.poll {model : Model} (state : ScanState model) (subject : Option Pattern) :
    Except String (ScanState model) := do
  let next ← state.finishScan
  return {next with active := subject.map fun input =>
    {input, before := next.table, supported := next.supported, registry := next.registry}}

def ScanState.publish {model : Model} (state : ScanState model) (subject : Pattern) (reply : WireAnswer) :
    Except String (ScanState model) := do
  let some active := state.active | throw "publication outside an active root scan"
  unless active.input == subject do throw "native publication has a different owning activation"
  let some value := (scan model.plan active.before.read subject).replies.find? (fun answer =>
      model.observe answer == some reply)
    | throw "publication has no source producer among the earlier replies"
  state.add (.publish subject value)

def ScanState.tick {model : Model} (state : ScanState model) : ScanState model :=
  {state with active := state.active.map fun active => {active with ticks := active.ticks + 1}}

protected def ScanState.activeCharge {model : Model} (state : ScanState model) : Except String (Option (Charge model)) := do
  let some active := state.active | return none
  if bounded : active.ticks ≤ scanWork model.plan active.before.read active.input then
    return some ⟨active.input,active.before,active.ticks,active.supported,active.registry,bounded⟩
  else throw "interrupted root activation exceeds its source work charge"

def ScanState.cut {model : Model} (state : ScanState model) : Except String (ScanState model) :=
  state.activeCharge.map fun _ => state

/-- Include the selected activation at a cut, even if its first charge
    was denied. Each such poll contributes one charge to the accounting. -/
def ScanState.charges {model : Model} (state : ScanState model) : Except String (List (Charge model)) := do
  let interrupted ← state.activeCharge
  return state.completed.map Activation.toCharge ++ interrupted.toList

protected structure State (language : LanguageDef.Source) where
  scans : ScanState (ordinary language)
  pending : List LinkedEntry
  slots : Array (Nat × Pattern) := #[]
  rootMode : Option Nat := none
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.ActivationReadback (State)

protected def step {language : LanguageDef.Source} (asked : Pattern) (state : State language) :
    Event → Except String (State language)
  | .request slot key => do
    let [handle] := key.arguments | throw "root scan requires one ordinary request argument"
    unless key.context == 0 && slot == state.slots.size do throw "wrong scope or slot in root demand"
    let .demand expected subject :: rest := state.pending | throw "native request has no decoded demand"
    unless handle == expected do throw "native demand has the wrong subject identity"
    let next ← state.scans.demand subject
    let entered := {state with scans := next, pending := rest, slots := state.slots.push (handle,subject)}
    if slot = 0 then
      unless subject == asked do throw "first scheduled demand differs from the requested root"
      return {entered with rootMode := some key.mode}
    else
      unless state.rootMode == some key.mode do throw "premise read uses a different root relation"
      return {entered with scans := ← next.listen subject}
  | .read slot seen => do
    let some (_,subject) := state.slots[slot]? | throw "native read has no decoded subject"
    unless (state.scans.table.read subject).length == seen do throw "native read count differs from the source replay"
    return {state with scans := ← state.scans.listen subject}
  | .poll slot => do
    let some (_,subject) := state.slots[slot]? | throw "native poll has no decoded subject"
    return {state with scans := ← state.scans.poll (some subject)}
  | .yield slot answer => do
    let some (handle,subject) := state.slots[slot]? | throw "native reply has no decoded subject"
    let .publish expected expectedAnswer q reply :: rest := state.pending
      | throw "native reply has no decoded publication"
    unless handle == expected && answer == expectedAnswer && q == subject do
      throw "native publication has the wrong reply identity"
    return {state with scans := ← state.scans.publish subject reply, pending := rest}
  | .drain => return {state with scans := ← state.scans.finishScan}
  | .tick true => do
    unless state.scans.isActive do throw "work tick without a root activation"
    return {state with scans := state.scans.tick}
  | .finish .. => return {state with scans := ← state.scans.cut}
  | .openTable | .tick false => pure state
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.ActivationReadback (step)

protected def Activation.Stable {model : Model} (table : Table) (activation : Activation model) : Prop :=
  (∀ sub ∈ activation.reads, sub ∈ table.requests ∧
    (table.read sub).take (activation.before.read sub).length = activation.before.read sub ∧
    (table.read sub).length = (activation.before.read sub).length) ∧
      ∀ value ∈ activation.replies, value ∈ table.read activation.input

protected instance {model : Model} (table : Table) (activation : Activation model) :
    Decidable (Activation.Stable table activation) := by
  unfold Activation.Stable
  infer_instance

protected def latest {model : Model} (finished : List (Activation model)) (q : Pattern) : Option (Activation model) :=
  finished.find? fun activation => activation.input == q
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.ActivationReadback (latest)

protected def Current {model : Model} (state : ScanState model) (q : Pattern) : Prop :=
  match latest state.completed q with
  | some scanned => scanned.Stable state.table
  | none => False
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.ActivationReadback (Current)

protected instance {model : Model} (state : ScanState model) (q : Pattern) : Decidable (Current state q) := by
  unfold Current
  split <;> infer_instance

protected def lastScan {model : Model} {state : ScanState model} {q : Pattern} (checked : Current state q) :
    LastScan model.plan state.table q := by
  cases found : latest state.completed q with
  | none => simp [Current,found] at checked
  | some scanned =>
    have same : scanned.input = q := by simpa using List.find?_some found
    subst q
    have stable : scanned.Stable state.table := by simpa [Current,found] using checked
    have reads sub seen := stable.1 sub (scanned.readback.mem_iff.mpr seen)
    refine ⟨scanned.before.read, fun sub seen => (reads sub seen).1, ?_, ?_, ?_⟩
    · intro sub seen
      let tail := (state.table.read sub).drop (scanned.before.read sub).length
      exact ⟨tail, (congrArg (· ++ tail) (reads sub seen).2.1.symm).trans (List.take_append_drop ..)⟩
    · exact fun sub seen => (reads sub seen).2.2
    · exact fun value seen => stable.2 value (scanned.returns value seen)
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.ActivationReadback (lastScan)

def ScanState.checkClosed {model : Model} (state : ScanState model) (closed : Bool) :
    Except String (PLift (closed = true → ∀ q ∈ state.table.requests, Nonempty (LastScan model.plan state.table q))) :=
  if current : closed = true → ∀ q ∈ state.table.requests, Current state q then
    .ok ⟨fun finished q present => ⟨lastScan (current finished q present)⟩⟩
  else .error "closed root activation has a missing or stale final scan"

structure Checked (language : LanguageDef.Source) (asked : Pattern) (limit : Nat) where
  canonical : asked.hasCanonicalBinderMetadata
  journal : Journal
  work : Nat
  schedule : PrivateCalls.Schedule.Journal limit work
  table : Table
  supported : Supported (program (EvaluationPremiseMachine.table language)) table
  registry : table.Registry
  observed : (table.read asked).mapM observeAnswer = some journal.replies
  activations : List (Activation (ordinary language))
  activeCharge : Option (Charge (ordinary language))
  workAccounted : journal.closed = true → (activations.map (·.ticks)).sum = work
  chargedWork : ((activations.map Activation.toCharge ++ activeCharge.toList).map (·.ticks)).sum = work
  chargedPolls : (activations.map Activation.toCharge ++ activeCharge.toList).length ≤ (schedule.events.map Event.polls).sum
  isolated : schedule.state.finished.length ≤ 1
  nativeRequests : (schedule.state.finished.map (·.table.entries.size)).sum = table.requests.length
  nativePublications : (schedule.state.finished.map (·.table.publicationCount)).sum = table.publications.length
  closed : journal.closed = true → asked ∈ table.requests ∧
    ∀ q ∈ table.requests, Nonempty (LastScan (plan language) table q)

def Checked.charges {language asked limit} (checked : Checked language asked limit) : List (Charge (ordinary language)) :=
  checked.activations.map Activation.toCharge ++ checked.activeCharge.toList

theorem Checked.polls_le {language asked limit} (checked : Checked language asked limit) :
    (checked.schedule.events.map Event.polls).sum ≤ checked.table.requests.length * (checked.table.publications.length + 1) := by
  have requests := checked.nativeRequests
  have publications := checked.nativePublications
  have agenda := checked.schedule.polls_with_pending_le
  rcases tables : checked.schedule.state.finished with _ | ⟨root,others⟩
  · simp [tables,List.sum_nil] at agenda ⊢
    omega
  · cases others with
    | nil =>
      simp [tables] at requests publications agenda
      simp only [← requests,← publications]
      exact (Nat.le_add_right ..).trans agenda
    | cons next rest =>
      have isolated := checked.isolated
      simp [tables] at isolated

protected def require (statement : Prop) [Decidable statement] (why : String) : Except String (PLift statement) :=
  if valid : statement then pure ⟨valid⟩ else throw why
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.ActivationReadback (require)

def verifyTable (language : LanguageDef.Source) (asked : Pattern) {limit work : Nat}
    (journal : Journal) (schedule : PrivateCalls.Schedule.Journal limit work)
    (identities : List (Nat × Option Nat)) : Except String (Checked language asked limit) := do
  unless schedule.prior + work ≤ limit do throw "root activation journal exceeds its allowance"
  let ⟨canonical⟩ ← require (asked.hasCanonicalBinderMetadata = true) "the constructor menu compares canonical inputs"
  unless journal.subject = asked do throw "root activation journal answers a different subject"
  if limit = 0 then
    unless schedule.events.isEmpty && !journal.closed do throw "zero-work root journal contains execution"
  else
    let [root] := schedule.state.finished | throw "root activation journal must describe one table"
    unless root.closed == journal.closed && root.root.answers.length == journal.replies.length do
      throw "root journal disposition or reply count differs from its schedule"
  let entries ← link journal.entries identities
  let replayed ← schedule.events.foldlM (step asked) (⟨.empty (ordinary language),entries,#[],none⟩ : State language)
  unless replayed.pending.isEmpty do throw "decoded root entries are absent from the native schedule"
  let state := replayed.scans
  let interrupted ← state.activeCharge
  let charges := state.completed.map Activation.toCharge ++ interrupted.toList
  if observed : (state.table.read asked).mapM observeAnswer = some journal.replies then
    let scopes ← state.checkClosed journal.closed
    let ⟨present⟩ ← require (journal.closed = true → asked ∈ state.table.requests)
      "closed root activation omits the requested root"
    let ⟨accounted⟩ ← require (journal.closed = true → (state.completed.map (·.ticks)).sum = work)
      "root work count differs from the completed activation charges"
    let ⟨charged⟩ ← require ((charges.map (·.ticks)).sum = work)
      "root work count differs from the complete and interrupted activation charges"
    let ⟨polls⟩ ← require (charges.length ≤ (schedule.events.map Event.polls).sum)
      "more root activations than native polls"
    let ⟨isolated⟩ ← require (schedule.state.finished.length ≤ 1) "root probes require one private table"
    let ⟨keys⟩ ← require ((schedule.state.finished.map (·.table.entries.size)).sum = state.table.requests.length)
      "root table has different logical and native request counts"
    let ⟨publications⟩ ← require ((schedule.state.finished.map (·.table.publicationCount)).sum = state.table.publications.length)
      "root table has different logical and native publication counts"
    return ⟨canonical,journal,work,schedule,state.table,state.supported,state.registry,observed,state.completed,
      interrupted,accounted,charged,polls,isolated,keys,publications,fun closed => ⟨present closed,scopes.down closed⟩⟩
  else throw "published root replies differ from their active scans"

def verify (language : LanguageDef.Source) (asked : Pattern) (limit : Nat) (wire : Json) :
    Except String (Checked language asked limit) := do
  let report ← PrivateCalls.Queries.Root.readActivationReport language wire
  let schedule ← PrivateCalls.Schedule.checkJournal limit report.work report.events
  verifyTable language asked report.journal schedule report.identities

theorem Checked.reply_sound {language asked limit} (checked : Checked language asked limit)
    (source : ClosedPremises.Program language) {reply : WireAnswer} (published : reply ∈ checked.journal.replies)
    (env : Engine.RelationEnv) :
    ∃ proof value, StepValid env language asked proof value ∧ observeAnswer (proof,value) = some reply := by
  obtain ⟨⟨proof,value⟩,seen,readback⟩ :=
    (Mettapedia.Data.List.mem_option_mapM checked.observed reply).mp published
  obtain ⟨trace,ran⟩ := checked.supported asked (proof,value) seen
  exact ⟨proof,value,(source_occurrence_iff_walk source asked value proof env checked.canonical).mp
    ⟨trace,(Hosting.Premises.CallReturn.walk_iff _).mpr ran⟩,readback⟩

theorem Checked.closed_step_iff {language asked limit} (checked : Checked language asked limit)
    (source : ClosedPremises.Program language) (closed : checked.journal.closed = true)
    (proof : Witness) (value : Pattern) (env : Engine.RelationEnv) :
    (proof,value) ∈ checked.table.read asked ↔ StepValid env language asked proof value := by
  obtain ⟨root,scans⟩ := checked.closed closed
  let final := fun (q : Pattern) (present : q ∈ checked.table.requests) => (scans q present).some
  exact (exact_supported_at_last_scans (plan language) checked.supported final root (proof,value)).trans
    (source_occurrence_iff_walk source asked value proof env checked.canonical)

theorem Checked.closed_work {language asked limit} (checked : Checked language asked limit)
    (closed : checked.journal.closed = true) :
    (checked.activations.map fun scan_ => scanWork (plan language) scan_.before.read scan_.input).sum =
      checked.work := by
  have localCharges : (checked.activations.map fun scan_ => scanWork (plan language) scan_.before.read scan_.input) =
      checked.activations.map (·.ticks) := by
    apply List.map_congr_left
    intro scan_ _
    exact scan_.charged.symm
  rw [localCharges,checked.workAccounted closed]

theorem Checked.closed_exact {language asked limit} (checked : Checked language asked limit)
    (source : ClosedPremises.Program language) (closed : checked.journal.closed = true) (reply : WireAnswer)
    (env : Engine.RelationEnv) : reply ∈ checked.journal.replies ↔
      ∃ proof value, StepValid env language asked proof value ∧ observeAnswer (proof,value) = some reply := by
  refine ⟨checked.reply_sound source (env := env), ?_⟩
  rintro ⟨proof,value,valid,readback⟩
  have seen := (checked.closed_step_iff source closed proof value env).mpr valid
  exact (Mettapedia.Data.List.mem_option_mapM checked.observed reply).mpr ⟨(proof,value),seen,readback⟩

/-- The drained activation certificate supplies the negative branch of
the constructor-local root selector. -/
theorem Checked.root_miss_exact (p : EvaluationLocalWords.Program) (source : ClosedPremises.Program p.presentation)
    {asked limit} (checked : Checked p.presentation asked limit) (closed : checked.journal.closed = true) :
    checked.journal.replies = [] ↔ p.interface.roots asked = [] := by
  rw [← PrivateCalls.Queries.Root.root_empty_iff p asked source checked.canonical]
  constructor
  · intro empty outcome
    obtain ⟨proof,value,valid⟩ := outcome
    have seen := (checked.closed_step_iff source closed proof value .empty).mpr valid
    obtain ⟨reply,observed⟩ := List.exists_mapM_eq_some_iff.mp ⟨_,checked.observed⟩ _ seen
    have present := (Mettapedia.Data.List.mem_option_mapM checked.observed reply).mpr ⟨_,seen,observed⟩
    simp [empty] at present
  · intro missed
    cases reported : checked.journal.replies with
    | nil => rfl
    | cons reply rest =>
      exact False.elim (missed (by
        obtain ⟨proof,value,valid,_⟩ := checked.reply_sound source (reported ▸ List.mem_cons_self) .empty
        exact ⟨proof,value,valid⟩))

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.ActivationReadback
