module

public import Mettapedia.Languages.MeTTa.PeTTa.BridgeTransport
public import Mettapedia.Languages.MeTTa.PeTTa.AppendAgreement
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.GeneralProgramResumptionExecution
public import Mettapedia.OSLF.MeTTaIL.GeneralOccurrenceLocalCompletion
public import Mettapedia.Machines.ResumableSearchRunner

@[expose] public section

/-!
# Whole runs of an admitted plan through the PeTTa driver

`gslt_live_runner.metta` runs a source term of any admitted plan step after
step. A running machine keeps the whole program observation of its state. A
tick gives every job more work and resumes it, so no search is restarted. When
the publication releases a receipt, the first released receipt is committed
whole and a new search begins at its target. A complete, empty publication ends
the run as normal; a drained job with unresolved obligations ends it as blocked;
otherwise the machine keeps running.

The model below is that machine: the generic machine of
`Mettapedia.Machines.ResumableSearchRunner` over the driver search `Spec.search`.
Its theorems hold for every number of ticks; none assumes that the source
program terminates.

- `Reached`: every machine reached from `begin` keeps the retained run of its
  current state, `programOf state k` for the work `k` done there, and a history
  whose every committed receipt is valid at the state before it;
- `History.isChain_step`: for an equation-free, stratified plan the history is a
  reduction sequence of the plan's GSLT;
- `done_no_step`: a normal ending is exact, the state has no step;
- `tick_commit_stable`: the committed receipt does not depend on how much more
  work is given; publication only grows by prefix;
- `tick_not_pending_of_saturates`, `progress`: work that covers a state's
  searches never leaves it pending, so every running machine commits or ends
  within finitely many ticks;
- `tick_commits_of_step`: for a statically admitted plan, a state with a step
  commits under such work;
- `begin_returns`, `tick_returns`, `advance_returns`, `trace_returns`: the actual
  PeTTa execution of the authored operations is this model.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.GeneralLiveRunnerExecution

open Mettapedia.OSLF.MeTTaIL Syntax
open GeneralProgramResumptionExecution (JobRun ProgramRun)
open GeneralProgramDriverExecution (Invocation LicensedRequest invocations receipts)
open Mettapedia.Machines

/-! ## The model -/

/-- An admitted plan, with the context and sort of its source terms. -/
structure Spec where
  plan : GeneralExecutionAdmission.Plan
  bound : List TypeExpr
  expected : TypeExpr

namespace Spec

variable (spec : Spec)

/-- The driver's run of the plan on a state, with one budget for every job. -/
def programOf (state : Pattern) (budget : Nat) : ProgramRun :=
  ProgramRun.ofInvocations (invocations spec.plan spec.bound spec.expected state fun _ => budget)

/-- The plan's GSLT. -/
abbrev Step (source target : Pattern) : Prop :=
  (GeneralOccurrenceSemantics.gslt spec.plan spec.bound spec.expected).Step source target

/-- The cost of a job's whole search. -/
def jobCost (job : GeneralRuleJobs.Job) : Nat :=
  (GeneralPremise.Execution.treeStart (GeneralPlanEnvironment.environment spec.plan)
    (.root job.site.focusBound job.site.focusType job.site.focus job.ordinal)).cost

/-- A budget saturates a state when it covers the whole search of every job there. -/
def Saturates (budget : Nat) (state : Pattern) : Prop :=
  ∀ job ∈ GeneralRuleJobs.jobs spec.plan spec.bound spec.expected state, spec.jobCost job ≤ budget

theorem programOf_resume (state : Pattern) (first extra : Nat) :
    (spec.programOf state first).resume extra = spec.programOf state (first + extra) := by
  unfold programOf
  rw [ProgramRun.ofInvocations_resume]
  congr 1
  simp only [invocations, List.map_map, Function.comp_def]

theorem programOf_reachable (state : Pattern) (budget : Nat) :
    ∀ job ∈ spec.programOf state budget, job.Reachable :=
  ProgramRun.ofInvocations_reachable _

/-- Every receipt the driver reads out on a state is a valid receipt of the plan there. -/
theorem valid_of_mem_aggregate {state : Pattern} {budget : Nat} {receipt : GeneralRuleJobs.Receipt}
    (member : receipt ∈ (spec.programOf state budget).aggregate) :
    receipt.Valid spec.plan spec.bound spec.expected state := by
  rw [programOf, ProgramRun.ofInvocations_aggregate] at member
  obtain ⟨invocation, present, found⟩ := List.mem_flatMap.mp member
  obtain ⟨item, _, rfl⟩ := List.mem_map.mp present
  obtain ⟨answer, _, rfl⟩ := List.mem_map.mp found
  exact answer.property

theorem mem_aggregate_of_mem_publication {program : ProgramRun} {receipt : GeneralRuleJobs.Receipt}
    (member : receipt ∈ program.publication) : receipt ∈ program.aggregate := by
  induction program with
  | nil => simp [ProgramRun.publication] at member
  | cons job rest ih =>
    simp only [ProgramRun.aggregate, List.flatMap_cons, List.mem_append] at ih ⊢
    simp only [ProgramRun.publication] at member
    split at member
    · rcases List.mem_append.mp member with here | later
      · exact .inl here
      · exact .inr (ih later)
    · exact .inl member

theorem valid_of_mem_publication {state : Pattern} {budget : Nat} {receipt : GeneralRuleJobs.Receipt}
    (member : receipt ∈ (spec.programOf state budget).publication) :
    receipt.Valid spec.plan spec.bound spec.expected state :=
  spec.valid_of_mem_aggregate (mem_aggregate_of_mem_publication member)

/-- For an equation-free, stratified plan, a valid receipt is a step of the plan's GSLT. -/
theorem step_of_valid (empty : spec.plan.equations = [])
    (checked : GeneralPremise.checkStepStratification
      (GeneralPlanEnvironment.environment spec.plan).language = true)
    {state : Pattern} {receipt : GeneralRuleJobs.Receipt}
    (valid : receipt.Valid spec.plan spec.bound spec.expected state) :
    spec.Step state receipt.target := by
  apply (GeneralOccurrenceFrontier.LocalEquationFree.completedReceipts_targets_iff_step spec.plan spec.bound
    spec.expected state receipt.target empty checked).mp
  exact List.mem_map.mpr ⟨receipt,
    (GeneralRuleJobExecution.mem_completedReceipts_iff spec.plan spec.bound spec.expected state checked
      receipt).mpr valid, rfl⟩

/-- When every job of the run is complete, its readout is the whole completed readout. -/
theorem aggregate_eq_completed {state : Pattern} {budget : Nat}
    (complete : ∀ job ∈ spec.programOf state budget, job.complete = true) :
    (spec.programOf state budget).aggregate =
      GeneralRuleJobExecution.completedReceipts spec.plan spec.bound spec.expected state := by
  rw [← GeneralProgramDriverExecution.saturated_receipts_eq_completed spec.plan spec.bound spec.expected state
    (fun job => budget + spec.jobCost job) (fun job _ => Nat.le_add_left _ _)]
  rw [programOf, ProgramRun.ofInvocations_aggregate]
  unfold invocations
  simp only [List.flatMap_map]
  apply List.flatMap_congr
  intro item member
  symm
  have settled := JobRun.settled_of_complete (complete _
    (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨item, member, rfl⟩, rfl⟩))
  have same := JobRun.resume_settled (JobRun.begin _ budget) settled (spec.jobCost item.val)
  rw [JobRun.begin_resume] at same
  exact congrArg JobRun.receipts same

/-- A complete, empty publication leaves no step: every valid receipt would have been released. -/
theorem no_step_of_complete {state : Pattern} {budget : Nat}
    (checked : GeneralPremise.checkStepStratification
      (GeneralPlanEnvironment.environment spec.plan).language = true)
    (published : (spec.programOf state budget).publication = [])
    (complete : (spec.programOf state budget).status = .complete) :
    ∀ receipt : GeneralRuleJobs.Receipt, ¬ receipt.Valid spec.plan spec.bound spec.expected state := by
  intro receipt valid
  have completed := (GeneralRuleJobExecution.mem_completedReceipts_iff spec.plan spec.bound spec.expected state
    checked receipt).mpr valid
  have allComplete := (ProgramRun.status_complete_iff _).mp complete
  rw [← spec.aggregate_eq_completed allComplete, ← ProgramRun.publication_complete _ allComplete,
    published] at completed
  cases completed

/-- A drained job's state is the finished search. -/
theorem begin_state_eq (request : LicensedRequest) (budget : Nat)
    (saturated : (GeneralPremise.Execution.treeStart request.val.environment request.val.goal).cost ≤ budget) :
    (JobRun.begin request budget).state =
      GeneralPremise.Execution.finish request.val.environment request.val.goal :=
  GeneralPremise.Execution.run_eq_finish_of_cost_le _ _ _ saturated

/-- Under a saturating budget every job has drained its agenda. -/
theorem settled_of_saturates {state : Pattern} {budget : Nat} (saturates : spec.Saturates budget state) :
    ∀ job ∈ spec.programOf state budget, job.state.agenda = [] := by
  intro job member
  obtain ⟨invocation, present, rfl⟩ := List.mem_map.mp member
  obtain ⟨item, _, rfl⟩ := List.mem_map.mp present
  have licensed := (GeneralRuleJobs.jobs_spec spec.plan spec.bound spec.expected state item.val).mp item.property
  rw [begin_state_eq ⟨⟨spec.plan, spec.bound, spec.expected, state, item.val⟩, licensed⟩ budget
    (saturates item.val item.property)]
  exact GeneralPremise.Execution.finish_settled _ _

end Spec

/-- When every job has drained its agenda, publication has stopped: complete or blocked. -/
theorem status_ne_pending_of_settled {program : ProgramRun}
    (settled : ∀ job ∈ program, job.state.agenda = []) : program.status ≠ .pending := by
  induction program with
  | nil => simp [ProgramRun.status]
  | cons job rest ih =>
    have idle := settled job List.mem_cons_self
    simp only [ProgramRun.status]
    split
    · exact ih fun later member => settled later (List.mem_cons_of_mem _ member)
    · simp [idle]

/-! ## The driver as a resumable search -/

/-- The driver's status as a search status. -/
def statusOf : ProgramRun.Status → ResumableSearchRunner.Status
  | .complete => .complete
  | .blocked => .blocked
  | .pending => .pending

namespace Spec

variable (spec : Spec)

/-- The program driver as a resumable search: the run of the plan at a state, resumed job by job,
with its ordered publication and status. A receipt is valid when it is a valid receipt of the plan. -/
def search : ResumableSearchRunner.Search Pattern ProgramRun GeneralRuleJobs.Receipt where
  run := spec.programOf
  resume := ProgramRun.resume
  publication := ProgramRun.publication
  status program := statusOf program.status
  target := GeneralRuleJobs.Receipt.target
  Valid state receipt := receipt.Valid spec.plan spec.bound spec.expected state

theorem search_lawful : spec.search.Lawful where
  resume_run := spec.programOf_resume
  publication_prefix state first extra := by
    change (spec.programOf state first).publication <+: (spec.programOf state (first + extra)).publication
    rw [← spec.programOf_resume]
    exact ProgramRun.publication_prefix _ extra
  sound _ _ _ member := spec.valid_of_mem_publication member

end Spec

/-- What a machine is doing. -/
abbrev Phase := ResumableSearchRunner.Phase

/-- A live machine of the driver search: its phase, current state, the retained run there, and
its history, newest first. -/
abbrev Machine := ResumableSearchRunner.Machine Pattern ProgramRun GeneralRuleJobs.Receipt

/-- The phase a run without released receipts stops in. -/
abbrev phaseOf (status : ProgramRun.Status) : Phase := ResumableSearchRunner.phaseOf (statusOf status)

namespace Machine

variable (spec : Spec)

/-- A machine at the source, before any work. -/
abbrev begin (source : Pattern) : Machine := ResumableSearchRunner.Machine.begin spec.search source

/-- One tick: more work for every job of the retained run, then the publication decides. -/
abbrev tick (machine : Machine) (quantum : Nat) : Machine :=
  ResumableSearchRunner.Machine.tick spec.search machine quantum

/-- A page of ticks. -/
abbrev advance (ticks quantum : Nat) (machine : Machine) : Machine :=
  ResumableSearchRunner.Machine.advance spec.search ticks quantum machine

theorem advance_zero (quantum : Nat) (machine : Machine) : advance spec 0 quantum machine = machine := rfl

theorem advance_succ (ticks quantum : Nat) (machine : Machine) :
    advance spec (ticks + 1) quantum machine = advance spec ticks quantum (tick spec machine quantum) := rfl

theorem advance_add (first extra quantum : Nat) (machine : Machine) :
    advance spec (first + extra) quantum machine = advance spec extra quantum (advance spec first quantum machine) :=
  ResumableSearchRunner.Machine.advance_add spec.search first extra quantum machine

/-- A running tick that releases a receipt commits the first one. -/
theorem tick_running_cons {machine : Machine} (running : machine.phase = .running) (quantum : Nat)
    {receipt : GeneralRuleJobs.Receipt} {rest : List GeneralRuleJobs.Receipt}
    (published : (machine.program.resume quantum).publication = receipt :: rest) :
    tick spec machine quantum = ⟨.running, receipt.target, spec.programOf receipt.target 0,
      receipt.target :: machine.states, receipt :: machine.receipts⟩ := by
  have released : spec.search.publication (spec.search.resume machine.program quantum) = receipt :: rest :=
    published
  simp only [tick, ResumableSearchRunner.Machine.tick, running, released]
  rfl

/-- A running tick that releases nothing keeps the resumed run, and its status sets the phase. -/
theorem tick_running_nil {machine : Machine} (running : machine.phase = .running) (quantum : Nat)
    (published : (machine.program.resume quantum).publication = []) :
    tick spec machine quantum =
      { machine with phase := phaseOf (machine.program.resume quantum).status,
                     program := machine.program.resume quantum } := by
  have released : spec.search.publication (spec.search.resume machine.program quantum) = [] := published
  simp only [tick, ResumableSearchRunner.Machine.tick, running, released]
  rfl

theorem tick_done {machine : Machine} (phase : machine.phase = .done) (quantum : Nat) :
    tick spec machine quantum = machine :=
  ResumableSearchRunner.Machine.tick_done spec.search phase quantum

theorem tick_blocked {machine : Machine} (phase : machine.phase = .blocked) (quantum : Nat) :
    tick spec machine quantum = machine :=
  ResumableSearchRunner.Machine.tick_blocked spec.search phase quantum

end Machine

/-! ## Reached machines -/

namespace Spec

variable (spec : Spec)

/-- A chronological history, newest first: it starts at one state and every
committed receipt is valid at the state before it. -/
abbrev History : List Pattern → List GeneralRuleJobs.Receipt → Prop :=
  ResumableSearchRunner.History spec.search

/-- What every machine reached from `begin` satisfies. -/
abbrev Reached (machine : Machine) : Prop := ResumableSearchRunner.Reached spec.search machine

theorem begin_reached (source : Pattern) : spec.Reached (Machine.begin spec source) :=
  ResumableSearchRunner.begin_reached source

theorem tick_reached {machine : Machine} (reached : spec.Reached machine) (quantum : Nat) :
    spec.Reached (Machine.tick spec machine quantum) :=
  ResumableSearchRunner.tick_reached spec.search_lawful reached quantum

theorem advance_reached (ticks quantum : Nat) {machine : Machine} (reached : spec.Reached machine) :
    spec.Reached (Machine.advance spec ticks quantum machine) :=
  ResumableSearchRunner.advance_reached spec.search_lawful ticks quantum reached

/-- **Every finite prefix.** For every number of ticks and every quantum, the
machine reached from the source satisfies the invariant. No termination is assumed. -/
theorem run_reached (source : Pattern) (ticks quantum : Nat) :
    spec.Reached (Machine.advance spec ticks quantum (Machine.begin spec source)) :=
  ResumableSearchRunner.run_reached spec.search_lawful source ticks quantum

/-- The history only grows: a tick keeps every earlier state and receipt. -/
theorem tick_history_suffix (machine : Machine) (quantum : Nat) :
    machine.states <:+ (Machine.tick spec machine quantum).states ∧
      machine.receipts <:+ (Machine.tick spec machine quantum).receipts :=
  ResumableSearchRunner.tick_history_suffix machine quantum

theorem advance_history_suffix (ticks quantum : Nat) (machine : Machine) :
    machine.states <:+ (Machine.advance spec ticks quantum machine).states ∧
      machine.receipts <:+ (Machine.advance spec ticks quantum machine).receipts :=
  ResumableSearchRunner.advance_history_suffix ticks quantum machine

/-- The history is a reduction sequence of the plan's GSLT, read newest first. -/
theorem History.isChain_step (empty : spec.plan.equations = [])
    (checked : GeneralPremise.checkStepStratification
      (GeneralPlanEnvironment.environment spec.plan).language = true)
    {states : List Pattern} {receipts : List GeneralRuleJobs.Receipt}
    (history : spec.History states receipts) :
    states.IsChain (fun newer older => spec.Step older newer) :=
  ResumableSearchRunner.History.isChain (fun valid => spec.step_of_valid empty checked valid) history

/-- **The run is a reduction sequence.** In chronological order, the states of every
reached machine start at the source and each one steps to the next in the plan's GSLT. -/
theorem run_chain (empty : spec.plan.equations = [])
    (checked : GeneralPremise.checkStepStratification
      (GeneralPlanEnvironment.environment spec.plan).language = true)
    (source : Pattern) (ticks quantum : Nat) :
    let machine := Machine.advance spec ticks quantum (Machine.begin spec source)
    machine.states.reverse.head? = some source ∧ machine.states.reverse.IsChain spec.Step :=
  ResumableSearchRunner.run_chain spec.search_lawful (fun valid => spec.step_of_valid empty checked valid)
    source ticks quantum

/-- A complete, empty search leaves no step at its state. -/
theorem exact_of_complete (empty : spec.plan.equations = [])
    (checked : GeneralPremise.checkStepStratification
      (GeneralPlanEnvironment.environment spec.plan).language = true)
    (state : Pattern) (work : Nat)
    (complete : spec.search.status (spec.search.run state work) = .complete)
    (published : spec.search.publication (spec.search.run state work) = []) :
    ∀ target, ¬ spec.Step state target := by
  intro target step
  have status : (spec.programOf state work).status = .complete := by
    change statusOf (spec.programOf state work).status = .complete at complete
    cases equation : (spec.programOf state work).status <;> simp_all [statusOf]
  have member := (GeneralOccurrenceFrontier.LocalEquationFree.completedReceipts_targets_iff_step spec.plan
    spec.bound spec.expected state target empty checked).mpr step
  obtain ⟨receipt, completed, _⟩ := List.mem_map.mp member
  exact spec.no_step_of_complete checked published status receipt
    ((GeneralRuleJobExecution.mem_completedReceipts_iff spec.plan spec.bound spec.expected state
      checked receipt).mp completed)

/-- **A normal ending is exact.** A reached machine that is done has no step at its state. -/
theorem done_no_step (empty : spec.plan.equations = [])
    (checked : GeneralPremise.checkStepStratification
      (GeneralPlanEnvironment.environment spec.plan).language = true)
    {machine : Machine} (reached : spec.Reached machine) (done : machine.phase = .done) :
    ∀ target, ¬ spec.Step machine.state target :=
  ResumableSearchRunner.done_no_step (spec.exact_of_complete empty checked) reached done

theorem exists_blocked_of_status {program : ProgramRun} (status : program.status = .blocked) :
    ∃ job ∈ program, job.state.agenda = [] ∧ job.complete = false := by
  induction program with
  | nil => simp [ProgramRun.status] at status
  | cons job rest ih =>
    simp only [ProgramRun.status] at status
    by_cases complete : job.complete = true
    · rw [ite_eq_left complete] at status
      obtain ⟨later, member, idle, unfinished⟩ := ih status
      exact ⟨later, List.mem_cons_of_mem _ member, idle, unfinished⟩
    · rw [ite_eq_right complete] at status
      by_cases idle : job.state.agenda.isEmpty = true
      · exact ⟨job, List.mem_cons_self, List.isEmpty_iff.mp idle, by simpa using complete⟩
      · rw [ite_eq_right idle] at status
        cases status

/-- A blocked machine stopped at a drained job that left obligations unresolved. -/
theorem blocked_unresolved {machine : Machine} (reached : spec.Reached machine)
    (blocked : machine.phase = .blocked) :
    ∃ job ∈ machine.program, job.state.agenda = [] ∧ job.complete = false := by
  obtain ⟨_, phase⟩ := reached.stopped (by rw [blocked]; decide)
  rw [blocked] at phase
  apply exists_blocked_of_status
  change ResumableSearchRunner.phaseOf (statusOf machine.program.status) = .blocked at phase
  cases equation : machine.program.status <;>
    simp_all [statusOf, ResumableSearchRunner.phaseOf]

/-! ## The committed receipt is stable -/

/-- **The first released receipt does not change with more work.** -/
theorem first_receipt_stable (program : ProgramRun) (quantum extra : Nat) {receipt : GeneralRuleJobs.Receipt}
    {rest : List GeneralRuleJobs.Receipt} (released : (program.resume quantum).publication = receipt :: rest) :
    ∃ more, (program.resume (quantum + extra)).publication = receipt :: more := by
  have grown := ProgramRun.publication_prefix (program.resume quantum) extra
  rw [ProgramRun.resume_add, released] at grown
  obtain ⟨tail, joined⟩ := grown
  exact ⟨rest ++ tail, by rw [← joined]; rfl⟩

/-- A tick that commits a receipt commits the same one under any larger quantum. -/
theorem tick_commit_stable {machine : Machine} (running : machine.phase = .running) (quantum extra : Nat)
    {receipt : GeneralRuleJobs.Receipt} {rest : List GeneralRuleJobs.Receipt}
    (released : (machine.program.resume quantum).publication = receipt :: rest) :
    Machine.tick spec machine (quantum + extra) = Machine.tick spec machine quantum := by
  obtain ⟨more, later⟩ := first_receipt_stable machine.program quantum extra released
  rw [Machine.tick_running_cons spec running _ later, Machine.tick_running_cons spec running _ released]

/-! ## Progress -/

/-- Work that saturates the state never leaves the run pending. -/
theorem tick_not_pending_of_saturates {machine : Machine} {work : Nat}
    (exact : machine.program = spec.programOf machine.state work) (quantum : Nat)
    (saturates : spec.Saturates (work + quantum) machine.state) :
    (machine.program.resume quantum).status ≠ .pending := by
  rw [exact, spec.programOf_resume]
  exact status_ne_pending_of_settled (spec.settled_of_saturates saturates)

/-- The work a state needs: the largest cost of its jobs. -/
def stateCost (state : Pattern) : Nat :=
  ((GeneralRuleJobs.jobs spec.plan spec.bound spec.expected state).map spec.jobCost).foldr max 0

theorem saturates_stateCost (state : Pattern) {budget : Nat} (enough : spec.stateCost state ≤ budget) :
    spec.Saturates budget state := by
  intro job member
  have bounded : spec.jobCost job ≤ spec.stateCost state := by
    unfold stateCost
    have present := List.mem_map_of_mem (f := spec.jobCost) member
    generalize (GeneralRuleJobs.jobs spec.plan spec.bound spec.expected state).map spec.jobCost = costs at present
    induction costs with
    | nil => cases present
    | cons cost costs ih =>
      rcases List.mem_cons.mp present with rfl | later
      · exact Nat.le_max_left _ _
      · exact (ih later).trans (Nat.le_max_right _ _)
  exact bounded.trans enough

/-- Work that covers a state's cost settles its search. -/
theorem settles (state : Pattern) (work : Nat) (_ : True) (enough : spec.stateCost state ≤ work) :
    spec.search.status (spec.search.run state work) ≠ .pending := by
  change statusOf (spec.programOf state work).status ≠ .pending
  have stopped := status_ne_pending_of_settled (spec.settled_of_saturates (spec.saturates_stateCost state enough))
  cases equation : (spec.programOf state work).status <;> simp_all [statusOf]

/-- Under saturating work a running machine commits a receipt or stops. -/
theorem tick_decides {machine : Machine} (reached : spec.Reached machine) (running : machine.phase = .running)
    (quantum : Nat) {work : Nat} (exact : machine.program = spec.programOf machine.state work)
    (saturates : spec.Saturates (work + quantum) machine.state) :
    (Machine.tick spec machine quantum).receipts.length = machine.receipts.length + 1 ∨
      (Machine.tick spec machine quantum).phase ≠ .running := by
  have _ := reached
  have stopped := spec.tick_not_pending_of_saturates exact quantum saturates
  cases published : (machine.program.resume quantum).publication with
  | cons receipt rest =>
    exact .inl (by rw [Machine.tick_running_cons spec running quantum published]; rfl)
  | nil =>
    refine .inr ?_
    rw [Machine.tick_running_nil spec running quantum published]
    change ResumableSearchRunner.phaseOf (statusOf (machine.program.resume quantum).status) ≠ .running
    cases status : (machine.program.resume quantum).status with
    | complete | blocked => simp [statusOf, ResumableSearchRunner.phaseOf]
    | pending => exact absurd status stopped

/-- **Every search is finite.** With a positive quantum, a running reached machine commits a
receipt or stops within `stateCost` ticks of its state. -/
theorem progress {machine : Machine} (reached : spec.Reached machine) (running : machine.phase = .running)
    {quantum : Nat} (positive : 0 < quantum) :
    ∃ ticks ≤ spec.stateCost machine.state + 1,
      machine.receipts.length < (Machine.advance spec ticks quantum machine).receipts.length ∨
        (Machine.advance spec ticks quantum machine).phase ≠ .running :=
  ResumableSearchRunner.progress (Settles := fun _ => True) spec.settles spec.search_lawful reached trivial
    running positive

/-- **A state with a step commits.** For a statically admitted plan, under work that
saturates a canonical state with a step, the tick commits a receipt. -/
theorem tick_commits_of_step (empty : spec.plan.equations = [])
    (stratified : GeneralPremise.checkStepStratification
      (GeneralPlanEnvironment.environment spec.plan).language = true)
    (static : GeneralPremise.Static.checkLanguage (GeneralPlanEnvironment.environment spec.plan) = true)
    (finiteProvider : spec.plan.snapshot.provider.dynamicRelations = [])
    {machine : Machine} (reached : spec.Reached machine) (running : machine.phase = .running)
    (canonical : machine.state.hasCanonicalBinderMetadata = true) {target : Pattern}
    (step : spec.Step machine.state target) (quantum : Nat) {work : Nat}
    (exact : machine.program = spec.programOf machine.state work)
    (saturates : spec.Saturates (work + quantum) machine.state) :
    ∃ receipt rest, (machine.program.resume quantum).publication = receipt :: rest ∧
      Machine.tick spec machine quantum = ⟨.running, receipt.target, spec.programOf receipt.target 0,
        receipt.target :: machine.states, receipt :: machine.receipts⟩ := by
  have _ := reached
  have complete := ProgramRun.ofInvocations_complete_of_static spec.plan spec.bound spec.expected machine.state
    static finiteProvider canonical (fun _ => work + quantum) saturates
  cases published : (machine.program.resume quantum).publication with
  | cons receipt rest =>
    exact ⟨receipt, rest, rfl, Machine.tick_running_cons spec running quantum published⟩
  | nil =>
    rw [exact, spec.programOf_resume] at published
    have status : (spec.programOf machine.state (work + quantum)).status = .complete :=
      (ProgramRun.status_complete_iff _).mpr complete
    have member := (GeneralOccurrenceFrontier.LocalEquationFree.completedReceipts_targets_iff_step spec.plan
      spec.bound spec.expected machine.state target empty stratified).mpr step
    obtain ⟨receipt, completed, _⟩ := List.mem_map.mp member
    exact absurd ((GeneralRuleJobExecution.mem_completedReceipts_iff spec.plan spec.bound spec.expected
      machine.state stratified receipt).mp completed)
      (spec.no_step_of_complete stratified published status receipt)

/-! ## Commits along a run -/

/-- What one tick does to the history: nothing, or it commits one receipt that is valid at the state. -/
theorem tick_commit_or_keep {machine : Machine} (reached : spec.Reached machine) (quantum : Nat) :
    ((Machine.tick spec machine quantum).state = machine.state ∧
      (Machine.tick spec machine quantum).states = machine.states ∧
      (Machine.tick spec machine quantum).receipts = machine.receipts) ∨
    ∃ receipt : GeneralRuleJobs.Receipt, receipt.Valid spec.plan spec.bound spec.expected machine.state ∧
      Machine.tick spec machine quantum = ⟨.running, receipt.target, spec.programOf receipt.target 0,
        receipt.target :: machine.states, receipt :: machine.receipts⟩ :=
  ResumableSearchRunner.tick_commit_or_keep spec.search_lawful reached quantum

/-- **The first commit of a page.** If a page of ticks commits anything, then after some shorter
page the machine is still at its state, unchanged in history, and the next tick commits a
receipt that is valid at that state. -/
theorem exists_first_commit (quantum : Nat) : ∀ (ticks : Nat) (machine : Machine), spec.Reached machine →
    machine.receipts.length < (Machine.advance spec ticks quantum machine).receipts.length →
    ∃ before ≤ ticks, ∃ receipt : GeneralRuleJobs.Receipt,
      receipt.Valid spec.plan spec.bound spec.expected machine.state ∧
      (Machine.advance spec before quantum machine).state = machine.state ∧
      (Machine.advance spec before quantum machine).states = machine.states ∧
      (Machine.advance spec before quantum machine).receipts = machine.receipts ∧
      spec.Reached (Machine.advance spec before quantum machine) ∧
      Machine.tick spec (Machine.advance spec before quantum machine) quantum =
        ⟨.running, receipt.target, spec.programOf receipt.target 0, receipt.target :: machine.states,
          receipt :: machine.receipts⟩ :=
  ResumableSearchRunner.exists_first_commit spec.search_lawful quantum

/-- Without a commit, a page leaves the state and the history as they were. -/
theorem advance_keep_of_no_commit (quantum : Nat) : ∀ (ticks : Nat) {machine : Machine}, spec.Reached machine →
    (Machine.advance spec ticks quantum machine).receipts.length ≤ machine.receipts.length →
    (Machine.advance spec ticks quantum machine).state = machine.state :=
  ResumableSearchRunner.advance_keep_of_no_commit spec.search_lawful quantum

/-- **Stop or commit.** Under a positive quantum, a running reached machine either stops at its own
state after some page, or after some page has committed one receipt valid at that state. -/
theorem stop_or_commit {machine : Machine} (reached : spec.Reached machine) (running : machine.phase = .running)
    {quantum : Nat} (positive : 0 < quantum) :
    (∃ ticks, (Machine.advance spec ticks quantum machine).phase ≠ .running ∧
      (Machine.advance spec ticks quantum machine).state = machine.state) ∨
    ∃ ticks, ∃ receipt : GeneralRuleJobs.Receipt, receipt.Valid spec.plan spec.bound spec.expected machine.state ∧
      Machine.advance spec ticks quantum machine = ⟨.running, receipt.target, spec.programOf receipt.target 0,
        receipt.target :: machine.states, receipt :: machine.receipts⟩ :=
  ResumableSearchRunner.stop_or_commit (Settles := fun _ => True) spec.settles spec.search_lawful reached trivial
    running positive

/-- A state is well-sorted for the plan. -/
def Typed (state : Pattern) : Prop :=
  Mettapedia.GSLT.LanguageDef.WellSorted.OpenPatternWellSorted spec.plan.snapshot.language
    spec.plan.snapshot.free spec.bound spec.expected state

/-- A committed target is well-sorted. -/
theorem typed_of_valid {state : Pattern} {receipt : GeneralRuleJobs.Receipt}
    (valid : receipt.Valid spec.plan spec.bound spec.expected state) : spec.Typed receipt.target :=
  (GeneralPlanEnvironment.typing_iff spec.plan spec.bound spec.expected receipt.target).mp valid.2.2.2.2

/-- Every tick keeps a well-sorted state well-sorted. -/
theorem tick_typed {machine : Machine} (reached : spec.Reached machine) (typed : spec.Typed machine.state)
    (quantum : Nat) : spec.Typed (Machine.tick spec machine quantum).state := by
  rcases spec.tick_commit_or_keep reached quantum with ⟨same, _, _⟩ | ⟨receipt, valid, committed⟩
  · rw [same]; exact typed
  · rw [committed]; exact spec.typed_of_valid valid

/-- **Runs stay well-sorted.** -/
theorem advance_typed (quantum : Nat) : ∀ (ticks : Nat) {machine : Machine}, spec.Reached machine →
    spec.Typed machine.state → spec.Typed (Machine.advance spec ticks quantum machine).state :=
  ResumableSearchRunner.advance_preserves spec.search_lawful (fun valid => spec.typed_of_valid valid) quantum

/-- **Runs follow any relation that valid receipts imply.** -/
theorem advance_reaches {Reduces : Pattern → Pattern → Prop}
    (sound : ∀ {state : Pattern} {receipt : GeneralRuleJobs.Receipt},
      receipt.Valid spec.plan spec.bound spec.expected state → Reduces state receipt.target)
    (quantum : Nat) : ∀ (ticks : Nat) {machine : Machine}, spec.Reached machine →
    Relation.ReflTransGen Reduces machine.state (Machine.advance spec ticks quantum machine).state :=
  ResumableSearchRunner.advance_reaches spec.search_lawful sound quantum

/-- A run stops only by ending its phase: a stopped machine is fixed by every page. -/
theorem advance_stopped {machine : Machine} (stopped : machine.phase ≠ .running) (quantum : Nat) :
    ∀ ticks, Machine.advance spec ticks quantum machine = machine :=
  ResumableSearchRunner.advance_stopped stopped quantum

/-- For a statically admitted plan, a reached machine at a canonical state is never blocked. -/
theorem not_blocked_of_static
    (static : GeneralPremise.Static.checkLanguage (GeneralPlanEnvironment.environment spec.plan) = true)
    (finiteProvider : spec.plan.snapshot.provider.dynamicRelations = [])
    {machine : Machine} (reached : spec.Reached machine)
    (canonical : machine.state.hasCanonicalBinderMetadata = true) : machine.phase ≠ .blocked := by
  intro blocked
  obtain ⟨job, member, idle, unfinished⟩ := spec.blocked_unresolved reached blocked
  obtain ⟨work, exact⟩ := reached.budget
  change machine.program = spec.programOf machine.state work at exact
  rw [exact] at member
  have reachable := spec.programOf_reachable machine.state work job member
  obtain ⟨invocation, present, rfl⟩ := List.mem_map.mp member
  obtain ⟨item, _, rfl⟩ := List.mem_map.mp present
  have done := JobRun.complete_of_settled_static reachable static finiteProvider canonical idle
  rw [done] at unfinished
  cases unfinished

end Spec

/-! ## The authored runner -/

section Authored

open Mettapedia.GSLT.LanguageDef CettaWire
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst matchAtom)
open Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open SpaceSemantics (Program Equation)
open Eval
open scoped ProgramQuotation

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def source : ProgramQuotation.QuotedProgram :=
  petta_source_file%
    "../../../../../../../../metta/gslt/lib/gslt_live_runner.metta"
    sha256 "b91410165033be6c512507e33e5afb32471fefc5269d14b62fcbd8d50fb5a27c"

/-- The driver with its resumption, then the runner. -/
def runtime : Program := GeneralProgramResumptionExecution.runtime.append source.program

protected abbrev a (head : String) (arguments : List Atom) : Atom := .expression (.symbol head :: arguments)
private abbrev v (name : String) : Atom := .var name
protected abbrev encoded (term : Term) : Atom := CettaWireAtom.encode term
protected abbrev number (value : Nat) : Atom := GeneralLiveRunnerExecution.encoded (.natural value)
protected abbrev terms (values : List Term) : Atom := GeneralLiveRunnerExecution.encoded (encodeList id values)
protected abbrev names (values : List String) : Atom := GeneralLiveRunnerExecution.terms (values.map Term.string)
protected abbrev patternValue (pattern : Pattern) : Atom := GeneralLiveRunnerExecution.encoded (InferenceCettaWire.encodePattern pattern)
private abbrev patternsValue (patterns : List Pattern) : Atom := GeneralLiveRunnerExecution.encoded (InferenceCettaWire.encodePatterns patterns)
protected abbrev tableValue (table : List (String × TypeExpr)) : Atom :=
  GeneralLiveRunnerExecution.encoded (PremiseOperationsExecution.DeclarationTyping.freeContextTerm table)

/-! ### The code beneath the runner -/

private def localHeads : List String :=
  ["gslt:live:append", "gslt:live:rest-names", "gslt:live:free-names", "gslt:live:free-names-list",
   "gslt:live:lookup", "gslt:live:entries-on", "gslt:live:execute", "gslt:live:begin", "gslt:live:tick",
   "gslt:live:advance", "gslt:live:reverse-onto", "gslt:live:trace"]

/-- Every head except the runner's own. -/
private def resumptionHeads (head : String) : Bool := !localHeads.contains head

private theorem resumption_closed : ProgramClosed resumptionHeads GeneralProgramResumptionExecution.runtime := by
  exact BridgeKit.closed_of_all _ _ (by decide +kernel) (by decide +kernel)

private theorem resumption_agreement :
    ProgramAgreementOn resumptionHeads GeneralProgramResumptionExecution.runtime runtime := by
  exact appended_program_agreement_of_all _ _ _ (by decide +kernel) (by decide +kernel)

/-- The driver and the resumption run unchanged beneath the runner. -/
private theorem resumption_returns {caller : Subst} {before after : State} {code answer : Atom}
    (supported : codeWithin resumptionHeads code = true)
    (returned : PureReturns GeneralProgramResumptionExecution.runtime caller before code after answer) :
    PureReturns runtime caller before code after answer :=
  path_of_closed_agreement resumption_closed resumption_agreement ⟨supported, rfl⟩ returned

private theorem closed_arguments (values : List Atom) : values.map (applySubst []) = values := by
  have unchanged : applySubst [] = id := by
    funext value
    exact Mettapedia.Languages.ProcessCalculi.MORK.applySubst_nil value
  simp only [unchanged, List.map_id]

/-! ### The runner's equations -/

private inductive Helper where
  | append | restNames | freeNames | freeNamesList | lookup | entriesOn | execute | begin | tick | advance
  | reverseOnto | trace

private def Helper.head : Helper → String
  | .append => "gslt:live:append"
  | .restNames => "gslt:live:rest-names"
  | .freeNames => "gslt:live:free-names"
  | .freeNamesList => "gslt:live:free-names-list"
  | .lookup => "gslt:live:lookup"
  | .entriesOn => "gslt:live:entries-on"
  | .execute => "gslt:live:execute"
  | .begin => "gslt:live:begin"
  | .tick => "gslt:live:tick"
  | .advance => "gslt:live:advance"
  | .reverseOnto => "gslt:live:reverse-onto"
  | .trace => "gslt:live:trace"

private def Helper.names : Helper → List String
  | .append => ["left", "right"]
  | .restNames => ["rest"]
  | .freeNames => ["pattern"]
  | .freeNamesList => ["patterns"]
  | .lookup => ["name", "table"]
  | .entriesOn => ["table", "names"]
  | .execute => ["plan", "source", "budget"]
  | .begin => ["plan", "source"]
  | .tick => ["machine", "quantum"]
  | .advance => ["machine", "ticks", "quantum"]
  | .reverseOnto => ["items", "tail"]
  | .trace => ["machine"]

private def equation (helper : Helper) : SpaceSemantics.Equation :=
  (source.program.equations.filter (fun equation => equation.head == helper.head))[0]'(by
    cases helper <;> decide +kernel)

private def bindings (helper : Helper) (values : List Atom) : Subst :=
  (helper.names.zip values).reverse

/-- Only the runner's source defines its heads. -/
private theorem runner_equations (helper : Helper) :
    runtime.equations.filter (fun row => row.head == helper.head) = [equation helper] := by
  have owned : localHeads.contains helper.head = true := by cases helper <;> decide
  have below : GeneralProgramResumptionExecution.runtime.equations.filter
      (fun row => row.head == helper.head) = [] := by
    rw [List.filter_eq_nil_iff]
    intro row member same
    have checked : GeneralProgramResumptionExecution.runtime.equations.all
        (fun row => !localHeads.contains row.head) = true := by decide +kernel
    have fresh := List.all_eq_true.mp checked row member
    rw [beq_iff_eq.mp same, owned] at fresh
    cases fresh
  have own : source.program.equations.filter (fun row => row.head == helper.head) = [equation helper] := by
    cases helper <;> rfl
  simp only [runtime, SpaceSemantics.Program.append, List.filter_append, below, own, List.nil_append]

private theorem helper_clause (helper : Helper) (values : List Atom)
    (length : values.length = helper.names.length) :
    clauses runtime helper.head values = [.evaluate (bindings helper values) (equation helper).body] :=
  PureData.named_equation_clause runtime helper.head (equation helper) helper.names values
    (runner_equations helper) (by cases helper <;> rfl) (by cases helper <;> decide) length

private theorem helper_raw (helper : Helper) (index : Nat) (bounded : index < helper.names.length) :
    argumentIsRaw runtime helper.head index = true := by
  have checked : (List.range helper.names.length).all
      (fun index => argumentIsRaw runtime helper.head index) = true := by
    cases helper <;> decide +kernel
  exact List.all_eq_true.mp checked index (List.mem_range.mpr bounded)

private theorem helper_call (helper : Helper) (caller : Subst) (state : State)
    (arguments values : List Atom) (answer : Atom)
    (length : values.length = helper.names.length)
    (captured : arguments.map (applySubst caller) = values)
    (returned : PureReturns runtime (bindings helper values) state (equation helper).body state answer) :
    PureReturns runtime caller state (GeneralLiveRunnerExecution.a helper.head arguments) state answer := by
  apply PureData.raw_authored_call_return runtime caller (bindings helper values) state state
    helper.head arguments (equation helper).body answer
    (by cases helper <;> decide) (by cases helper <;> decide) (by cases helper <;> decide)
  · cases helper <;> decide +kernel
  · intro index bounded
    apply helper_raw helper index
    have same : arguments.length = values.length := by simpa using congrArg List.length captured
    omega
  · rw [captured]
    exact helper_clause helper values length
  · exact returned

private theorem helper_capture (helper : Helper) (caller : Subst) (state : State)
    (arguments values : List Atom) (answer : Atom)
    (length : values.length = helper.names.length)
    (captured : arguments.map (applySubst caller) = values)
    (returned : PureReturns runtime [] state (GeneralLiveRunnerExecution.a helper.head values) state answer) :
    PureReturns runtime caller state (GeneralLiveRunnerExecution.a helper.head arguments) state answer := by
  apply PureData.raw_capture_returns runtime [] caller state state helper.head values arguments answer
  · cases helper <;> decide +kernel
  · intro index bounded
    apply helper_raw helper index
    have same : arguments.length = values.length := by simpa using congrArg List.length captured
    omega
  · cases helper <;> decide
  · rw [closed_arguments]
    exact captured.symm
  · exact returned

private theorem branch_returns (caller selected : Subst) (state : State)
    (expression value : Atom) (rows : SpaceSemantics.Cases) (body answer : Atom)
    (computed : PureReturns runtime caller state expression state value)
    (matched : SpaceSemantics.selectCase caller value rows = some (selected, body))
    (continued : PureReturns runtime selected state body state answer) :
    PureReturns runtime caller state
      (GeneralLiveRunnerExecution.a "case" [expression, .expression (rows.map fun row => .expression [row.1, row.2])]) state answer :=
  case_returns runtime caller selected state state state expression value body answer _ rows
    (read_cases_encoded _) computed matched continued

private theorem named_let_returns (caller : Subst) (state : State)
    (name : String) (expression value body answer : Atom)
    (fresh : caller.lookup name = none)
    (computed : PureReturns runtime caller state expression state value)
    (continued : PureReturns runtime ((name, value) :: caller) state body state answer) :
    PureReturns runtime caller state (GeneralLiveRunnerExecution.a "let" [v name, expression, body]) state answer := by
  apply let_returns runtime caller ((name, value) :: caller) state state state
    (v name) expression body value answer computed
  · simp [SpaceSemantics.matchBinding, SpaceSemantics.matchValue, matchAtom, fresh]
  · exact continued

private theorem template_constructor (head : String) (arguments : List Atom)
    (constructor : head ∈ ["LCons", "Binding", "Some", "PremiseEnvironment", "RuleJobReceipt", "LiveRunning",
      "LiveDone", "LiveBlocked", "LiveTrace"])
    (children : ∀ child ∈ arguments, PureData.Template runtime child) :
    PureData.Template runtime (GeneralLiveRunnerExecution.a head arguments) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at constructor
  rcases constructor with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals exact PureData.Template.constructor _ _ (by decide +kernel) (by decide) children

local macro "live_template" : tactic => `(tactic|
  repeat' first
  | exact PureData.Template.captured _
  | exact PureData.Template.grounded _
  | exact PureData.Template.symbol _
  | (apply template_constructor _ _ (by decide)
     intro child member
     simp only [List.mem_cons, List.not_mem_nil, or_false] at member)
  | (rcases member with rfl | member)
  | subst child)

/-! ### Lists -/

private def appendCases : SpaceSemantics.Cases :=
  [(.symbol "LNil", v "right"),
   (GeneralLiveRunnerExecution.a "LCons" [v "first", v "rest"],
    GeneralLiveRunnerExecution.a "let" [v "tail", GeneralLiveRunnerExecution.a "gslt:live:append" [v "rest", v "right"], GeneralLiveRunnerExecution.a "LCons" [v "first", v "tail"]])]

private theorem append_shape : (equation .append).body =
    GeneralLiveRunnerExecution.a "case" [v "left", .expression (appendCases.map fun row => .expression [row.1, row.2])] := by
  decide +kernel

/-- List concatenation keeps every element in order. -/
theorem append_returns (state : State) (left right : List Term) :
    PureReturns runtime [] state (GeneralLiveRunnerExecution.a "gslt:live:append" [GeneralLiveRunnerExecution.terms left, GeneralLiveRunnerExecution.terms right]) state (GeneralLiveRunnerExecution.terms (left ++ right)) := by
  induction left with
  | nil =>
      let caller := bindings .append [GeneralLiveRunnerExecution.terms [], GeneralLiveRunnerExecution.terms right]
      apply helper_call .append [] state _ [GeneralLiveRunnerExecution.terms [], GeneralLiveRunnerExecution.terms right] _ rfl (closed_arguments _)
      rw [append_shape]
      apply branch_returns caller caller state _ (.symbol "LNil") appendCases (v "right") _
      · simpa [caller, bindings, Helper.names, GeneralLiveRunnerExecution.terms, encodeList, CettaWireAtom.encode, applySubst,
          Subst.lookup] using variable_returns runtime caller state "left"
      · simp [caller, bindings, Helper.names, appendCases, SpaceSemantics.selectCase,
          SpaceSemantics.matchValue, matchAtom]
      · simpa [caller, bindings, Helper.names, applySubst, Subst.lookup] using
          variable_returns runtime caller state "right"
  | cons first rest ih =>
      let value := GeneralLiveRunnerExecution.terms (first :: rest)
      let caller := bindings .append [value, GeneralLiveRunnerExecution.terms right]
      let selected := [("rest", GeneralLiveRunnerExecution.terms rest), ("first", GeneralLiveRunnerExecution.encoded first)] ++ caller
      let finished := ("tail", GeneralLiveRunnerExecution.terms (rest ++ right)) :: selected
      apply helper_call .append [] state _ [value, GeneralLiveRunnerExecution.terms right] _ rfl (closed_arguments _)
      rw [append_shape]
      apply branch_returns caller selected state _ value appendCases
        (GeneralLiveRunnerExecution.a "let" [v "tail", GeneralLiveRunnerExecution.a "gslt:live:append" [v "rest", v "right"], GeneralLiveRunnerExecution.a "LCons" [v "first", v "tail"]]) _
      · exact variable_returns runtime caller state "left"
      · simp [selected, caller, value, bindings, Helper.names, appendCases, GeneralLiveRunnerExecution.terms,
          SpaceSemantics.selectCase, SpaceSemantics.matchValue, SpaceSemantics.matchValue.matchValues,
          matchAtom, Subst.lookup, GeneralLiveRunnerExecution.encoded]
      · apply named_let_returns selected state "tail" _ (GeneralLiveRunnerExecution.terms (rest ++ right))
        · simp [selected, caller, bindings, Helper.names, Subst.lookup]
        · apply helper_capture .append selected state [v "rest", v "right"] [GeneralLiveRunnerExecution.terms rest, GeneralLiveRunnerExecution.terms right] _ rfl
          · simp [selected, caller, bindings, Helper.names, applySubst, Subst.lookup]
          · exact ih
        · have template : PureData.Template runtime (GeneralLiveRunnerExecution.a "LCons" [v "first", v "tail"]) := by live_template
          simpa [finished, selected, caller, bindings, Helper.names, GeneralLiveRunnerExecution.terms, encodeList, CettaWireAtom.encode,
            CettaWireAtom.encodeMany, applySubst, applySubst.applySubstList, Subst.lookup] using
            PureData.template_return runtime finished state _ template

private theorem append_names_captured (caller : Subst) (state : State) (left right : List String)
    (one two : Atom) (captured : [one, two].map (applySubst caller) = [GeneralLiveRunnerExecution.names left, GeneralLiveRunnerExecution.names right]) :
    PureReturns runtime caller state (GeneralLiveRunnerExecution.a "gslt:live:append" [one, two]) state (GeneralLiveRunnerExecution.names (left ++ right)) := by
  have joined := helper_capture .append caller state [one, two] [GeneralLiveRunnerExecution.names left, GeneralLiveRunnerExecution.names right] _ rfl captured
    (append_returns state (left.map Term.string) (right.map Term.string))
  simpa only [GeneralLiveRunnerExecution.names, List.map_append, Helper.head] using joined

private def restCases : SpaceSemantics.Cases :=
  [(.symbol "RNone", .symbol "LNil"), (GeneralLiveRunnerExecution.a "RSome" [v "name"], GeneralLiveRunnerExecution.a "LCons" [v "name", .symbol "LNil"])]

private theorem rest_shape : (equation .restNames).body =
    GeneralLiveRunnerExecution.a "case" [v "rest", .expression (restCases.map fun row => .expression [row.1, row.2])] := by
  decide +kernel

theorem rest_names_returns (state : State) (rest : Option String) :
    PureReturns runtime [] state
      (GeneralLiveRunnerExecution.a "gslt:live:rest-names" [GeneralLiveRunnerExecution.encoded (InferenceCettaWire.encodeRest rest)]) state (GeneralLiveRunnerExecution.names rest.toList) := by
  let caller := bindings .restNames [GeneralLiveRunnerExecution.encoded (InferenceCettaWire.encodeRest rest)]
  apply helper_call .restNames [] state _ [GeneralLiveRunnerExecution.encoded (InferenceCettaWire.encodeRest rest)] _ rfl (closed_arguments _)
  rw [rest_shape]
  cases rest with
  | none =>
    apply branch_returns caller caller state _ _ restCases (.symbol "LNil") _
      (variable_returns runtime caller state "rest")
    · simp [caller, bindings, Helper.names, restCases, InferenceCettaWire.encodeRest, CettaWireAtom.encode,
        SpaceSemantics.selectCase, SpaceSemantics.matchValue, matchAtom, Subst.lookup, applySubst]
    · have template : PureData.Template runtime (.symbol "LNil") := PureData.Template.symbol _
      simpa [GeneralLiveRunnerExecution.names, GeneralLiveRunnerExecution.terms, encodeList, CettaWireAtom.encode, applySubst] using
        PureData.template_return runtime caller state _ template
  | some name =>
    let selected := ("name", GeneralLiveRunnerExecution.encoded (.string name)) :: caller
    apply branch_returns caller selected state _ _ restCases (GeneralLiveRunnerExecution.a "LCons" [v "name", .symbol "LNil"]) _
      (variable_returns runtime caller state "rest")
    · simp [selected, caller, bindings, Helper.names, restCases, InferenceCettaWire.encodeRest,
        CettaWireAtom.encode, CettaWireAtom.encodeMany, SpaceSemantics.selectCase, SpaceSemantics.matchValue,
        SpaceSemantics.matchValue.matchValues, matchAtom, Subst.lookup, applySubst]
    · have template : PureData.Template runtime (GeneralLiveRunnerExecution.a "LCons" [v "name", .symbol "LNil"]) := by live_template
      simpa [selected, GeneralLiveRunnerExecution.names, GeneralLiveRunnerExecution.terms, encodeList, CettaWireAtom.encode, CettaWireAtom.encodeMany, applySubst,
        applySubst.applySubstList, Subst.lookup] using PureData.template_return runtime selected state _ template

/-! ### Free names -/

private def substCases : Atom :=
  GeneralLiveRunnerExecution.a "let" [v "left", GeneralLiveRunnerExecution.a "gslt:live:free-names" [v "body"],
    GeneralLiveRunnerExecution.a "let" [v "right", GeneralLiveRunnerExecution.a "gslt:live:free-names" [v "replacement"],
      GeneralLiveRunnerExecution.a "gslt:live:append" [v "left", v "right"]]]

private def collectionCases : Atom :=
  GeneralLiveRunnerExecution.a "let" [v "inner", GeneralLiveRunnerExecution.a "gslt:live:free-names-list" [v "elements"],
    GeneralLiveRunnerExecution.a "let" [v "tail", GeneralLiveRunnerExecution.a "gslt:live:rest-names" [v "rest"],
      GeneralLiveRunnerExecution.a "gslt:live:append" [v "inner", v "tail"]]]

private def freeCases : SpaceSemantics.Cases :=
  [(GeneralLiveRunnerExecution.a "Var" [v "index"], .symbol "LNil"),
   (GeneralLiveRunnerExecution.a "FVar" [v "name"], GeneralLiveRunnerExecution.a "LCons" [v "name", .symbol "LNil"]),
   (GeneralLiveRunnerExecution.a "PApp" [v "label", v "arguments"], GeneralLiveRunnerExecution.a "gslt:live:free-names-list" [v "arguments"]),
   (GeneralLiveRunnerExecution.a "PLam" [v "binder", v "body"], GeneralLiveRunnerExecution.a "gslt:live:free-names" [v "body"]),
   (GeneralLiveRunnerExecution.a "PMultiLam" [v "arity", v "binders", v "body"], GeneralLiveRunnerExecution.a "gslt:live:free-names" [v "body"]),
   (GeneralLiveRunnerExecution.a "PSubst" [v "body", v "replacement"], substCases),
   (GeneralLiveRunnerExecution.a "PCollection" [v "kind", v "elements", v "rest"], collectionCases)]

private theorem free_shape : (equation .freeNames).body =
    GeneralLiveRunnerExecution.a "case" [v "pattern", .expression (freeCases.map fun row => .expression [row.1, row.2])] := by
  decide +kernel

private def freeListBody : Atom :=
  GeneralLiveRunnerExecution.a "let" [v "head", GeneralLiveRunnerExecution.a "gslt:live:free-names" [v "pattern"],
    GeneralLiveRunnerExecution.a "let" [v "tail", GeneralLiveRunnerExecution.a "gslt:live:free-names-list" [v "rest"],
      GeneralLiveRunnerExecution.a "gslt:live:append" [v "head", v "tail"]]]

private def freeListCases : SpaceSemantics.Cases :=
  [(.symbol "LNil", .symbol "LNil"), (GeneralLiveRunnerExecution.a "LCons" [v "pattern", v "rest"], freeListBody)]

private theorem free_list_shape : (equation .freeNamesList).body =
    GeneralLiveRunnerExecution.a "case" [v "patterns", .expression (freeListCases.map fun row => .expression [row.1, row.2])] := by
  decide +kernel

private theorem free_list_of (state : State) (patterns : List Pattern)
    (elements : ∀ pattern ∈ patterns, PureReturns runtime [] state
      (GeneralLiveRunnerExecution.a "gslt:live:free-names" [GeneralLiveRunnerExecution.patternValue pattern]) state (GeneralLiveRunnerExecution.names pattern.freeFvarNames)) :
    PureReturns runtime [] state (GeneralLiveRunnerExecution.a "gslt:live:free-names-list" [patternsValue patterns]) state
      (GeneralLiveRunnerExecution.names (patterns.flatMap Pattern.freeFvarNames)) := by
  induction patterns with
  | nil =>
    let caller := bindings .freeNamesList [patternsValue []]
    apply helper_call .freeNamesList [] state _ [patternsValue []] _ rfl (closed_arguments _)
    rw [free_list_shape]
    apply branch_returns caller caller state _ _ freeListCases (.symbol "LNil") _
      (variable_returns runtime caller state "patterns")
    · simp [caller, bindings, Helper.names, freeListCases, patternsValue, InferenceCettaWire.encodePatterns,
        CettaWireAtom.encode, SpaceSemantics.selectCase, SpaceSemantics.matchValue, matchAtom, Subst.lookup,
        applySubst]
    · simpa [GeneralLiveRunnerExecution.names, GeneralLiveRunnerExecution.terms, encodeList, CettaWireAtom.encode, applySubst] using
        PureData.template_return runtime caller state _ (PureData.Template.symbol "LNil")
  | cons pattern rest ih =>
    let caller := bindings .freeNamesList [patternsValue (pattern :: rest)]
    let selected := [("rest", patternsValue rest), ("pattern", GeneralLiveRunnerExecution.patternValue pattern)] ++ caller
    let withHead := ("head", GeneralLiveRunnerExecution.names pattern.freeFvarNames) :: selected
    let final := ("tail", GeneralLiveRunnerExecution.names (rest.flatMap Pattern.freeFvarNames)) :: withHead
    apply helper_call .freeNamesList [] state _ [patternsValue (pattern :: rest)] _ rfl (closed_arguments _)
    rw [free_list_shape]
    apply branch_returns caller selected state _ _ freeListCases freeListBody _
      (variable_returns runtime caller state "patterns")
    · simp [selected, caller, bindings, Helper.names, freeListCases, patternsValue, GeneralLiveRunnerExecution.patternValue,
        InferenceCettaWire.encodePatterns, CettaWireAtom.encode, CettaWireAtom.encodeMany,
        SpaceSemantics.selectCase, SpaceSemantics.matchValue, SpaceSemantics.matchValue.matchValues, matchAtom,
        Subst.lookup, applySubst]
    · unfold freeListBody
      apply named_let_returns selected state "head" _ (GeneralLiveRunnerExecution.names pattern.freeFvarNames)
      · simp [selected, caller, bindings, Helper.names, Subst.lookup]
      · exact helper_capture .freeNames selected state [v "pattern"] [GeneralLiveRunnerExecution.patternValue pattern] _ rfl
          (by simp [selected, caller, bindings, Helper.names, applySubst, Subst.lookup])
          (elements pattern List.mem_cons_self)
      · apply named_let_returns withHead state "tail" _ (GeneralLiveRunnerExecution.names (rest.flatMap Pattern.freeFvarNames))
        · simp [withHead, selected, caller, bindings, Helper.names, Subst.lookup]
        · exact helper_capture .freeNamesList withHead state [v "rest"] [patternsValue rest] _ rfl
            (by simp [withHead, selected, caller, bindings, Helper.names, applySubst, Subst.lookup])
            (ih fun later member => elements later (List.mem_cons_of_mem _ member))
        · simpa only [List.flatMap_cons] using append_names_captured final state pattern.freeFvarNames
            (rest.flatMap Pattern.freeFvarNames) (v "head") (v "tail")
            (by simp [final, withHead, applySubst, Subst.lookup])

/-- **Free names.** The authored walk lists the free variables of every pattern, in order and
with repetitions, exactly as `Pattern.freeFvarNames`. -/
theorem free_names_returns (state : State) (pattern : Pattern) :
    PureReturns runtime [] state (GeneralLiveRunnerExecution.a "gslt:live:free-names" [GeneralLiveRunnerExecution.patternValue pattern]) state
      (GeneralLiveRunnerExecution.names pattern.freeFvarNames) := by
  induction pattern using Pattern.inductionOn with
  | hbvar index =>
    let caller := bindings .freeNames [GeneralLiveRunnerExecution.patternValue (.bvar index)]
    let selected := ("index", GeneralLiveRunnerExecution.number index) :: caller
    apply helper_call .freeNames [] state _ [GeneralLiveRunnerExecution.patternValue (.bvar index)] _ rfl (closed_arguments _)
    rw [free_shape]
    apply branch_returns caller selected state _ _ freeCases (.symbol "LNil") _
      (variable_returns runtime caller state "pattern")
    · simp [selected, caller, bindings, Helper.names, freeCases, GeneralLiveRunnerExecution.patternValue, InferenceCettaWire.encodePattern,
        CettaWireAtom.encode, CettaWireAtom.encodeMany, SpaceSemantics.selectCase, SpaceSemantics.matchValue,
        SpaceSemantics.matchValue.matchValues, matchAtom, Subst.lookup, applySubst]
    · simpa [GeneralLiveRunnerExecution.names, GeneralLiveRunnerExecution.terms, encodeList, CettaWireAtom.encode, Pattern.freeFvarNames, applySubst] using
        PureData.template_return runtime selected state _ (PureData.Template.symbol "LNil")
  | hfvar name =>
    let caller := bindings .freeNames [GeneralLiveRunnerExecution.patternValue (.fvar name)]
    let selected := ("name", GeneralLiveRunnerExecution.encoded (.string name)) :: caller
    apply helper_call .freeNames [] state _ [GeneralLiveRunnerExecution.patternValue (.fvar name)] _ rfl (closed_arguments _)
    rw [free_shape]
    apply branch_returns caller selected state _ _ freeCases (GeneralLiveRunnerExecution.a "LCons" [v "name", .symbol "LNil"]) _
      (variable_returns runtime caller state "pattern")
    · simp [selected, caller, bindings, Helper.names, freeCases, GeneralLiveRunnerExecution.patternValue, InferenceCettaWire.encodePattern,
        CettaWireAtom.encode, CettaWireAtom.encodeMany, SpaceSemantics.selectCase, SpaceSemantics.matchValue,
        SpaceSemantics.matchValue.matchValues, matchAtom, Subst.lookup, applySubst]
    · have template : PureData.Template runtime (GeneralLiveRunnerExecution.a "LCons" [v "name", .symbol "LNil"]) := by live_template
      simpa [selected, GeneralLiveRunnerExecution.names, GeneralLiveRunnerExecution.terms, encodeList, CettaWireAtom.encode, CettaWireAtom.encodeMany, applySubst,
        applySubst.applySubstList, Subst.lookup, Pattern.freeFvarNames] using
        PureData.template_return runtime selected state _ template
  | happly label arguments ih =>
    let caller := bindings .freeNames [GeneralLiveRunnerExecution.patternValue (.apply label arguments)]
    let selected := [("arguments", patternsValue arguments), ("label", GeneralLiveRunnerExecution.encoded (.string label))] ++ caller
    apply helper_call .freeNames [] state _ [GeneralLiveRunnerExecution.patternValue (.apply label arguments)] _ rfl (closed_arguments _)
    rw [free_shape]
    apply branch_returns caller selected state _ _ freeCases (GeneralLiveRunnerExecution.a "gslt:live:free-names-list" [v "arguments"]) _
      (variable_returns runtime caller state "pattern")
    · simp [selected, caller, bindings, Helper.names, freeCases, GeneralLiveRunnerExecution.patternValue, patternsValue,
        InferenceCettaWire.encodePattern, CettaWireAtom.encode, CettaWireAtom.encodeMany,
        SpaceSemantics.selectCase, SpaceSemantics.matchValue, SpaceSemantics.matchValue.matchValues, matchAtom,
        Subst.lookup, applySubst]
    · have listed := helper_capture .freeNamesList selected state [v "arguments"] [patternsValue arguments] _ rfl
        (by simp [selected, caller, bindings, Helper.names, applySubst, Subst.lookup])
        (free_list_of state arguments ih)
      simpa only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap, Helper.head] using listed
  | hlambda binder body ih =>
    let caller := bindings .freeNames [GeneralLiveRunnerExecution.patternValue (.lambda binder body)]
    let selected := [("body", GeneralLiveRunnerExecution.patternValue body),
      ("binder", GeneralLiveRunnerExecution.encoded (InferenceCettaWire.encodeBinder binder))] ++ caller
    apply helper_call .freeNames [] state _ [GeneralLiveRunnerExecution.patternValue (.lambda binder body)] _ rfl (closed_arguments _)
    rw [free_shape]
    apply branch_returns caller selected state _ _ freeCases (GeneralLiveRunnerExecution.a "gslt:live:free-names" [v "body"]) _
      (variable_returns runtime caller state "pattern")
    · simp [selected, caller, bindings, Helper.names, freeCases, GeneralLiveRunnerExecution.patternValue,
        InferenceCettaWire.encodePattern, CettaWireAtom.encode, CettaWireAtom.encodeMany,
        SpaceSemantics.selectCase, SpaceSemantics.matchValue, SpaceSemantics.matchValue.matchValues, matchAtom,
        Subst.lookup, applySubst]
    · simpa only [Pattern.freeFvarNames, Helper.head] using helper_capture .freeNames selected state [v "body"]
        [GeneralLiveRunnerExecution.patternValue body] _ rfl (by simp [selected, caller, bindings, Helper.names, applySubst, Subst.lookup]) ih
  | hmultiLambda arity binders body ih =>
    let caller := bindings .freeNames [GeneralLiveRunnerExecution.patternValue (.multiLambda arity binders body)]
    let selected := [("body", GeneralLiveRunnerExecution.patternValue body),
      ("binders", GeneralLiveRunnerExecution.encoded (InferenceCettaWire.encodeList InferenceCettaWire.CettaTerm.string binders)), ("arity", GeneralLiveRunnerExecution.number arity)] ++ caller
    apply helper_call .freeNames [] state _ [GeneralLiveRunnerExecution.patternValue (.multiLambda arity binders body)] _ rfl
      (closed_arguments _)
    rw [free_shape]
    apply branch_returns caller selected state _ _ freeCases (GeneralLiveRunnerExecution.a "gslt:live:free-names" [v "body"]) _
      (variable_returns runtime caller state "pattern")
    · simp [selected, caller, bindings, Helper.names, freeCases, GeneralLiveRunnerExecution.patternValue,
        InferenceCettaWire.encodePattern, CettaWireAtom.encode, CettaWireAtom.encodeMany,
        SpaceSemantics.selectCase, SpaceSemantics.matchValue, SpaceSemantics.matchValue.matchValues, matchAtom,
        Subst.lookup, applySubst]
    · simpa only [Pattern.freeFvarNames, Helper.head] using helper_capture .freeNames selected state [v "body"]
        [GeneralLiveRunnerExecution.patternValue body] _ rfl (by simp [selected, caller, bindings, Helper.names, applySubst, Subst.lookup]) ih
  | hsubst body replacement bodyIh replacementIh =>
    let caller := bindings .freeNames [GeneralLiveRunnerExecution.patternValue (.subst body replacement)]
    let selected := [("replacement", GeneralLiveRunnerExecution.patternValue replacement), ("body", GeneralLiveRunnerExecution.patternValue body)] ++ caller
    let withLeft := ("left", GeneralLiveRunnerExecution.names body.freeFvarNames) :: selected
    let final := ("right", GeneralLiveRunnerExecution.names replacement.freeFvarNames) :: withLeft
    apply helper_call .freeNames [] state _ [GeneralLiveRunnerExecution.patternValue (.subst body replacement)] _ rfl (closed_arguments _)
    rw [free_shape]
    apply branch_returns caller selected state _ _ freeCases substCases _
      (variable_returns runtime caller state "pattern")
    · simp [selected, caller, bindings, Helper.names, freeCases, GeneralLiveRunnerExecution.patternValue,
        InferenceCettaWire.encodePattern, CettaWireAtom.encode, CettaWireAtom.encodeMany,
        SpaceSemantics.selectCase, SpaceSemantics.matchValue, SpaceSemantics.matchValue.matchValues, matchAtom,
        Subst.lookup, applySubst]
    · unfold substCases
      apply named_let_returns selected state "left" _ (GeneralLiveRunnerExecution.names body.freeFvarNames)
      · simp [selected, caller, bindings, Helper.names, Subst.lookup]
      · exact helper_capture .freeNames selected state [v "body"] [GeneralLiveRunnerExecution.patternValue body] _ rfl
          (by simp [selected, caller, bindings, Helper.names, applySubst, Subst.lookup]) bodyIh
      · apply named_let_returns withLeft state "right" _ (GeneralLiveRunnerExecution.names replacement.freeFvarNames)
        · simp [withLeft, selected, caller, bindings, Helper.names, Subst.lookup]
        · exact helper_capture .freeNames withLeft state [v "replacement"] [GeneralLiveRunnerExecution.patternValue replacement] _ rfl
            (by simp [withLeft, selected, caller, bindings, Helper.names, applySubst, Subst.lookup]) replacementIh
        · simpa only [Pattern.freeFvarNames] using append_names_captured final state body.freeFvarNames
            replacement.freeFvarNames (v "left") (v "right") (by simp [final, withLeft, applySubst, Subst.lookup])
  | hcollection kind elements rest ih =>
    let caller := bindings .freeNames [GeneralLiveRunnerExecution.patternValue (.collection kind elements rest)]
    let selected := [("rest", GeneralLiveRunnerExecution.encoded (InferenceCettaWire.encodeRest rest)), ("elements", patternsValue elements),
      ("kind", GeneralLiveRunnerExecution.encoded (InferenceCettaWire.encodeCollectionType kind))] ++ caller
    let withInner := ("inner", GeneralLiveRunnerExecution.names (elements.flatMap Pattern.freeFvarNames)) :: selected
    let final := ("tail", GeneralLiveRunnerExecution.names rest.toList) :: withInner
    apply helper_call .freeNames [] state _ [GeneralLiveRunnerExecution.patternValue (.collection kind elements rest)] _ rfl
      (closed_arguments _)
    rw [free_shape]
    apply branch_returns caller selected state _ _ freeCases collectionCases _
      (variable_returns runtime caller state "pattern")
    · simp [selected, caller, bindings, Helper.names, freeCases, GeneralLiveRunnerExecution.patternValue, patternsValue,
        InferenceCettaWire.encodePattern, CettaWireAtom.encode, CettaWireAtom.encodeMany,
        SpaceSemantics.selectCase, SpaceSemantics.matchValue, SpaceSemantics.matchValue.matchValues, matchAtom,
        Subst.lookup, applySubst]
    · unfold collectionCases
      apply named_let_returns selected state "inner" _ (GeneralLiveRunnerExecution.names (elements.flatMap Pattern.freeFvarNames))
      · simp [selected, caller, bindings, Helper.names, Subst.lookup]
      · exact helper_capture .freeNamesList selected state [v "elements"] [patternsValue elements] _ rfl
          (by simp [selected, caller, bindings, Helper.names, applySubst, Subst.lookup])
          (free_list_of state elements ih)
      · apply named_let_returns withInner state "tail" _ (GeneralLiveRunnerExecution.names rest.toList)
        · simp [withInner, selected, caller, bindings, Helper.names, Subst.lookup]
        · exact helper_capture .restNames withInner state [v "rest"]
            [GeneralLiveRunnerExecution.encoded (InferenceCettaWire.encodeRest rest)] _ rfl
            (by simp [withInner, selected, caller, bindings, Helper.names, applySubst, Subst.lookup])
            (rest_names_returns state rest)
        · simpa only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap] using
            append_names_captured final state
              (elements.flatMap Pattern.freeFvarNames) rest.toList (v "inner") (v "tail")
              (by simp [final, withInner, applySubst, Subst.lookup])

/-! ### The free context of a state -/

open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)

/-- What a table lookup prints. -/
def lookupTerm : Option TypeExpr → Term
  | none => .symbol "None"
  | some type => .application "Some" [InferenceCettaWire.AuthoredRule.typeTerm type]

private def lookupFound : Atom :=
  GeneralLiveRunnerExecution.a "if" [GeneralLiveRunnerExecution.a "==" [v "key", v "name"], GeneralLiveRunnerExecution.a "Some" [v "type"], GeneralLiveRunnerExecution.a "gslt:live:lookup" [v "name", v "rest"]]

private def lookupCases : SpaceSemantics.Cases :=
  [(.symbol "LNil", .symbol "None"),
   (GeneralLiveRunnerExecution.a "LCons" [GeneralLiveRunnerExecution.a "Binding" [v "key", v "type"], v "rest"], lookupFound)]

private theorem lookup_shape : (equation .lookup).body =
    GeneralLiveRunnerExecution.a "case" [v "table", .expression (lookupCases.map fun row => .expression [row.1, row.2])] := by
  decide +kernel

/-- The authored lookup is the first-match lookup of the free table. -/
theorem lookup_returns (state : State) (name : String) (table : List (String × TypeExpr)) :
    PureReturns runtime [] state (GeneralLiveRunnerExecution.a "gslt:live:lookup" [GeneralLiveRunnerExecution.encoded (.string name), GeneralLiveRunnerExecution.tableValue table]) state
      (GeneralLiveRunnerExecution.encoded (lookupTerm (FreeTypeContext.ofList table name))) := by
  induction table with
  | nil =>
    let caller := bindings .lookup [GeneralLiveRunnerExecution.encoded (.string name), GeneralLiveRunnerExecution.tableValue []]
    apply helper_call .lookup [] state _ [GeneralLiveRunnerExecution.encoded (.string name), GeneralLiveRunnerExecution.tableValue []] _ rfl (closed_arguments _)
    rw [lookup_shape]
    apply branch_returns caller caller state _ _ lookupCases (.symbol "None") _
      (variable_returns runtime caller state "table")
    · simp [caller, bindings, Helper.names, lookupCases, GeneralLiveRunnerExecution.tableValue,
        PremiseOperationsExecution.DeclarationTyping.freeContextTerm,
        MatchAutomataBindingExecution.payloadBindingsTerm, encodeList, CettaWireAtom.encode,
        SpaceSemantics.selectCase, SpaceSemantics.matchValue, matchAtom, Subst.lookup, applySubst]
    · simpa [lookupTerm, FreeTypeContext.ofList, CettaWireAtom.encode, applySubst] using
        PureData.template_return runtime caller state _ (PureData.Template.symbol "None")
  | cons entry rest ih =>
    obtain ⟨key, type⟩ := entry
    let caller := bindings .lookup [GeneralLiveRunnerExecution.encoded (.string name), GeneralLiveRunnerExecution.tableValue ((key, type) :: rest)]
    let selected := [("rest", GeneralLiveRunnerExecution.tableValue rest), ("type", GeneralLiveRunnerExecution.encoded (InferenceCettaWire.AuthoredRule.typeTerm type)),
      ("key", GeneralLiveRunnerExecution.encoded (.string key))] ++ caller
    apply helper_call .lookup [] state _ [GeneralLiveRunnerExecution.encoded (.string name), GeneralLiveRunnerExecution.tableValue ((key, type) :: rest)] _ rfl
      (closed_arguments _)
    rw [lookup_shape]
    apply branch_returns caller selected state _ _ lookupCases lookupFound _
      (variable_returns runtime caller state "table")
    · simp [selected, caller, bindings, Helper.names, lookupCases, GeneralLiveRunnerExecution.tableValue,
        PremiseOperationsExecution.DeclarationTyping.freeContextTerm,
        MatchAutomataBindingExecution.payloadBindingsTerm, MatchAutomataBindingExecution.payloadBindingTerm,
        encodeList, CettaWireAtom.encode, CettaWireAtom.encodeMany, SpaceSemantics.selectCase,
        SpaceSemantics.matchValue, SpaceSemantics.matchValue.matchValues, matchAtom, Subst.lookup, applySubst]
    · unfold lookupFound
      have tested := CettaWireAtom.equality_evaluated_returns runtime selected state (.string key) (.string name)
        (v "key") (v "name") (by decide +kernel) (by decide +kernel)
        (by simpa [selected, applySubst, Subst.lookup] using variable_returns runtime selected state "key")
        (by simpa [selected, caller, bindings, Helper.names, applySubst, Subst.lookup] using
          variable_returns runtime selected state "name")
      apply PremiseOperationsExecution.GeneralExecution.EnvironmentExecution.bool_if_returns runtime selected
        state _ (decide (key = name)) _ _ _ (by simpa only [Term.string.injEq] using tested)
      by_cases same : key = name
      · subst same
        have template : PureData.Template runtime (GeneralLiveRunnerExecution.a "Some" [v "type"]) := by live_template
        simpa [selected, lookupTerm, FreeTypeContext.ofList, CettaWireAtom.encode,
          CettaWireAtom.encodeMany, applySubst, applySubst.applySubstList, Subst.lookup] using
          PureData.template_return runtime selected state _ template
      · have found := helper_capture .lookup selected state [v "name", v "rest"]
          [GeneralLiveRunnerExecution.encoded (.string name), GeneralLiveRunnerExecution.tableValue rest] _ rfl
          (by simp [selected, caller, bindings, Helper.names, applySubst, Subst.lookup]) ih
        simpa [same, FreeTypeContext.ofList, Helper.head] using found

private def entriesFound : Atom :=
  GeneralLiveRunnerExecution.a "case" [v "found", .expression ([(.symbol "None", v "tail"),
    (GeneralLiveRunnerExecution.a "Some" [v "type"], GeneralLiveRunnerExecution.a "LCons" [GeneralLiveRunnerExecution.a "Binding" [v "name", v "type"], v "tail"])].map
      fun row => .expression [row.1, row.2])]

private def entriesBody : Atom :=
  GeneralLiveRunnerExecution.a "let" [v "tail", GeneralLiveRunnerExecution.a "gslt:live:entries-on" [v "table", v "rest"],
    GeneralLiveRunnerExecution.a "let" [v "found", GeneralLiveRunnerExecution.a "gslt:live:lookup" [v "name", v "table"], entriesFound]]

private def entriesCases : SpaceSemantics.Cases :=
  [(.symbol "LNil", .symbol "LNil"), (GeneralLiveRunnerExecution.a "LCons" [v "name", v "rest"], entriesBody)]

private theorem entries_shape : (equation .entriesOn).body =
    GeneralLiveRunnerExecution.a "case" [v "names", .expression (entriesCases.map fun row => .expression [row.1, row.2])] := by
  decide +kernel

/-- The authored restriction of the table to a list of names is `entriesOn`. -/
theorem entries_on_returns (state : State) (table : List (String × TypeExpr)) (listed : List String) :
    PureReturns runtime [] state (GeneralLiveRunnerExecution.a "gslt:live:entries-on" [GeneralLiveRunnerExecution.tableValue table, GeneralLiveRunnerExecution.names listed]) state
      (GeneralLiveRunnerExecution.tableValue ((FreeTypeContext.ofList table).entriesOn listed)) := by
  induction listed with
  | nil =>
    let caller := bindings .entriesOn [GeneralLiveRunnerExecution.tableValue table, GeneralLiveRunnerExecution.names []]
    apply helper_call .entriesOn [] state _ [GeneralLiveRunnerExecution.tableValue table, GeneralLiveRunnerExecution.names []] _ rfl (closed_arguments _)
    rw [entries_shape]
    apply branch_returns caller caller state _ _ entriesCases (.symbol "LNil") _
      (variable_returns runtime caller state "names")
    · simp [caller, bindings, Helper.names, entriesCases, GeneralLiveRunnerExecution.names, GeneralLiveRunnerExecution.terms, encodeList, CettaWireAtom.encode,
        SpaceSemantics.selectCase, SpaceSemantics.matchValue, matchAtom, Subst.lookup, applySubst]
    · simpa [GeneralLiveRunnerExecution.tableValue, FreeTypeContext.entriesOn, PremiseOperationsExecution.DeclarationTyping.freeContextTerm,
        MatchAutomataBindingExecution.payloadBindingsTerm, encodeList, CettaWireAtom.encode, applySubst] using
        PureData.template_return runtime caller state _ (PureData.Template.symbol "LNil")
  | cons name rest ih =>
    let caller := bindings .entriesOn [GeneralLiveRunnerExecution.tableValue table, GeneralLiveRunnerExecution.names (name :: rest)]
    let selected := [("rest", GeneralLiveRunnerExecution.names rest), ("name", GeneralLiveRunnerExecution.encoded (.string name))] ++ caller
    let tailValue := GeneralLiveRunnerExecution.tableValue ((FreeTypeContext.ofList table).entriesOn rest)
    let withTail := ("tail", tailValue) :: selected
    apply helper_call .entriesOn [] state _ [GeneralLiveRunnerExecution.tableValue table, GeneralLiveRunnerExecution.names (name :: rest)] _ rfl (closed_arguments _)
    rw [entries_shape]
    apply branch_returns caller selected state _ _ entriesCases entriesBody _
      (variable_returns runtime caller state "names")
    · simp [selected, caller, bindings, Helper.names, entriesCases, GeneralLiveRunnerExecution.names, GeneralLiveRunnerExecution.terms, encodeList,
        CettaWireAtom.encode, CettaWireAtom.encodeMany, SpaceSemantics.selectCase, SpaceSemantics.matchValue,
        SpaceSemantics.matchValue.matchValues, matchAtom, Subst.lookup, applySubst]
    · unfold entriesBody
      apply named_let_returns selected state "tail" _ tailValue
      · simp [selected, caller, bindings, Helper.names, Subst.lookup]
      · exact helper_capture .entriesOn selected state [v "table", v "rest"] [GeneralLiveRunnerExecution.tableValue table, GeneralLiveRunnerExecution.names rest] _ rfl
          (by simp [selected, caller, bindings, Helper.names, applySubst, Subst.lookup]) ih
      · apply named_let_returns withTail state "found" _ (GeneralLiveRunnerExecution.encoded (lookupTerm (FreeTypeContext.ofList table name)))
        · simp [withTail, selected, caller, bindings, Helper.names, Subst.lookup]
        · exact helper_capture .lookup withTail state [v "name", v "table"]
            [GeneralLiveRunnerExecution.encoded (.string name), GeneralLiveRunnerExecution.tableValue table] _ rfl
            (by simp [withTail, selected, caller, bindings, Helper.names, applySubst, Subst.lookup])
            (lookup_returns state name table)
        · unfold entriesFound
          cases lookedUp : FreeTypeContext.ofList table name with
          | none =>
            let here := ("found", GeneralLiveRunnerExecution.encoded (lookupTerm none)) :: withTail
            have printed : PureReturns runtime here state (v "found") state (GeneralLiveRunnerExecution.encoded (lookupTerm none)) := by
              simpa [here, applySubst, Subst.lookup] using variable_returns runtime here state "found"
            apply branch_returns here here state _ _ _ (v "tail") _ printed
            · simp [lookupTerm, CettaWireAtom.encode, SpaceSemantics.selectCase,
                SpaceSemantics.matchValue, matchAtom]
            · have unfolded : (FreeTypeContext.ofList table).entriesOn (name :: rest) =
                  (FreeTypeContext.ofList table).entriesOn rest := by
                simp [FreeTypeContext.entriesOn, lookedUp]
              rw [unfolded]
              simpa [here, withTail, applySubst, Subst.lookup] using variable_returns runtime here state "tail"
          | some type =>
            let here := ("found", GeneralLiveRunnerExecution.encoded (lookupTerm (some type))) :: withTail
            have printed : PureReturns runtime here state (v "found") state (GeneralLiveRunnerExecution.encoded (lookupTerm (some type))) := by
              simpa [here, applySubst, Subst.lookup] using variable_returns runtime here state "found"
            let chosen := ("type", GeneralLiveRunnerExecution.encoded (InferenceCettaWire.AuthoredRule.typeTerm type)) :: here
            apply branch_returns here chosen state _ _ _
              (GeneralLiveRunnerExecution.a "LCons" [GeneralLiveRunnerExecution.a "Binding" [v "name", v "type"], v "tail"]) _ printed
            · simp [chosen, here, withTail, selected, caller, bindings, Helper.names, lookupTerm,
                CettaWireAtom.encode, CettaWireAtom.encodeMany, SpaceSemantics.selectCase, SpaceSemantics.matchValue, SpaceSemantics.matchValue.matchValues,
                matchAtom, Subst.lookup]
            · have unfolded : (FreeTypeContext.ofList table).entriesOn (name :: rest) =
                  (name, type) :: (FreeTypeContext.ofList table).entriesOn rest := by
                simp [FreeTypeContext.entriesOn, lookedUp]
              rw [unfolded]
              have template : PureData.Template runtime
                  (GeneralLiveRunnerExecution.a "LCons" [GeneralLiveRunnerExecution.a "Binding" [v "name", v "type"], v "tail"]) := by live_template
              simpa [chosen, here, withTail, selected, caller, bindings, Helper.names, tailValue, GeneralLiveRunnerExecution.tableValue,
                PremiseOperationsExecution.DeclarationTyping.freeContextTerm,
                MatchAutomataBindingExecution.payloadBindingsTerm, MatchAutomataBindingExecution.payloadBindingTerm,
                encodeList, CettaWireAtom.encode, CettaWireAtom.encodeMany, applySubst, applySubst.applySubstList,
                Subst.lookup] using PureData.template_return runtime chosen state _ template

/-! ### Running the driver on a state -/

/-- The plan as the runner receives it: the environment over the whole free table, the free
names of the provider rows, and the plan's data. -/
def planTerm (spec : Spec) (table : List (String × TypeExpr)) : Term :=
  .application "LivePlan"
    [PremiseOperationsExecution.GeneralExecution.environmentTerm (GeneralPlanEnvironment.environment spec.plan)
      table,
     encodeList id ((GeneralPremise.providerFreeNames
      (GeneralPlanEnvironment.environment spec.plan).provider).map Term.string),
     InferenceCettaWire.ContextObservation.permissionsTerm spec.plan.permissions.sites,
     encodeList InferenceCettaWire.AuthoredRule.typeTerm spec.bound,
     InferenceCettaWire.AuthoredRule.typeTerm spec.expected,
     encodeList ScopedRuleJobReadoutExecution.rulePlanTerm spec.plan.rules]

/-- The table lists the plan's free context. -/
def Tabled (spec : Spec) (table : List (String × TypeExpr)) : Prop :=
  (GeneralPlanEnvironment.environment spec.plan).free = FreeTypeContext.ofList table

/-- Every plan's own free types are such a table. -/
theorem tabled_freeTypes (spec : Spec) : Tabled spec spec.plan.snapshot.freeTypes := by
  unfold Tabled
  change spec.plan.snapshot.free = _
  funext name
  unfold GeneralExecutionAdmission.Snapshot.free
  induction spec.plan.snapshot.freeTypes with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨key, type⟩ := entry
    by_cases same : key = name
    · subst same
      simp [FreeTypeContext.ofList]
    · simp [FreeTypeContext.ofList, same, ih]

def executeQuery (spec : Spec) (table : List (String × TypeExpr)) (state : Pattern) (budget : Nat) : Atom :=
  GeneralLiveRunnerExecution.a "gslt:live:execute" [GeneralLiveRunnerExecution.encoded (planTerm spec table), GeneralLiveRunnerExecution.patternValue state, GeneralLiveRunnerExecution.number budget]

private def driverArguments : List Atom :=
  [GeneralLiveRunnerExecution.a "PremiseEnvironment"
    [v "declarations", v "rewrites", v "specifications", v "provider", v "reflection", v "free"],
   v "permissions", v "bound", v "expected", v "source", v "rules", v "budget"]

private def executeBody : Atom :=
  GeneralLiveRunnerExecution.a "let" [v "own", GeneralLiveRunnerExecution.a "gslt:live:free-names" [v "source"],
    GeneralLiveRunnerExecution.a "let" [v "footprint", GeneralLiveRunnerExecution.a "gslt:live:append" [v "own", v "names"],
      GeneralLiveRunnerExecution.a "let" [v "free", GeneralLiveRunnerExecution.a "gslt:live:entries-on" [v "table", v "footprint"],
        GeneralLiveRunnerExecution.a "gslt:program:execute" driverArguments]]]

private def executeCases : SpaceSemantics.Cases :=
  [(GeneralLiveRunnerExecution.a "LivePlan"
    [GeneralLiveRunnerExecution.a "PremiseEnvironment"
      [v "declarations", v "rewrites", v "specifications", v "provider", v "reflection", v "table"],
     v "names", v "permissions", v "bound", v "expected", v "rules"], executeBody)]

private theorem execute_shape : (equation .execute).body =
    GeneralLiveRunnerExecution.a "case" [v "plan", .expression (executeCases.map fun row => .expression [row.1, row.2])] := by
  decide +kernel

private theorem driver_captured (spec : Spec) (finiteProvider : spec.plan.snapshot.provider.dynamicRelations = []) (caller : Subst) (state : State) (source : Pattern)
    (budget : Nat)
    (captured : driverArguments.map (applySubst caller) =
      (GeneralProgramDriverExecution.executeArguments spec.plan spec.bound spec.expected source budget).map
        GeneralLiveRunnerExecution.encoded) :
    PureReturns runtime caller state (GeneralLiveRunnerExecution.a "gslt:program:execute" driverArguments) state
      (GeneralLiveRunnerExecution.encoded (spec.programOf source budget).term) := by
  apply resumption_returns (by decide)
  apply GeneralProgramResumptionExecution.driver_returns (by decide)
  apply PureData.raw_capture_returns GeneralProgramDriverExecution.runtime [] caller state state
    "gslt:program:execute" ((GeneralProgramDriverExecution.executeArguments spec.plan spec.bound spec.expected
      source budget).map GeneralLiveRunnerExecution.encoded) driverArguments _ (by decide +kernel) _ (by decide)
  · rw [closed_arguments, captured]
  · rw [Spec.programOf, ProgramRun.ofInvocations_term]
    exact GeneralProgramDriverExecution.execute_returns state spec.plan finiteProvider spec.bound spec.expected source
      budget
  · intro index bounded
    have checked : (List.range 7).all
        (fun index => argumentIsRaw GeneralProgramDriverExecution.runtime "gslt:program:execute" index) = true := by
      decide +kernel
    apply List.all_eq_true.mp checked index
    simp only [GeneralProgramDriverExecution.executeArguments, List.length_map, List.length_cons,
      List.length_nil] at bounded
    exact List.mem_range.mpr bounded

/-- **The driver on a state's own environment.** The authored call restricts the free table to
the state's free names and the provider's, then runs the presentation entry: its result is the
driver's run of the plan on that state. -/
theorem execute_returns (spec : Spec) {table : List (String × TypeExpr)} (tabled : Tabled spec table)
    (finiteProvider : spec.plan.snapshot.provider.dynamicRelations = [])
    (state : State) (source : Pattern) (budget : Nat) :
    PureReturns runtime [] state (executeQuery spec table source budget) state
      (GeneralLiveRunnerExecution.encoded (spec.programOf source budget).term) := by
  let environment := GeneralPlanEnvironment.environment spec.plan
  let provided := GeneralPremise.providerFreeNames environment.provider
  let caller := bindings .execute [GeneralLiveRunnerExecution.encoded (planTerm spec table), GeneralLiveRunnerExecution.patternValue source, GeneralLiveRunnerExecution.number budget]
  let selected :=
    [("rules", GeneralLiveRunnerExecution.encoded (encodeList ScopedRuleJobReadoutExecution.rulePlanTerm spec.plan.rules)),
     ("expected", GeneralLiveRunnerExecution.encoded (InferenceCettaWire.AuthoredRule.typeTerm spec.expected)),
     ("bound", GeneralLiveRunnerExecution.encoded (encodeList InferenceCettaWire.AuthoredRule.typeTerm spec.bound)),
     ("permissions", GeneralLiveRunnerExecution.encoded (InferenceCettaWire.ContextObservation.permissionsTerm spec.plan.permissions.sites)),
     ("names", GeneralLiveRunnerExecution.names provided),
     ("table", GeneralLiveRunnerExecution.tableValue table),
     ("reflection", GeneralLiveRunnerExecution.encoded (PremiseOperationsExecution.GeneralExecution.reflectionTerm environment.reflection)),
     ("provider", GeneralLiveRunnerExecution.encoded (PremiseOperationsExecution.GeneralExecution.providerTerm environment.provider)),
     ("specifications", GeneralLiveRunnerExecution.encoded (encodeList PremiseOperationsExecution.GeneralExecution.specificationTerm
       environment.specifications)),
     ("rewrites", GeneralLiveRunnerExecution.encoded (encodeList InferenceCettaWire.AuthoredRule.rewriteTerm environment.language.rewrites)),
     ("declarations", GeneralLiveRunnerExecution.encoded (PremiseOperationsExecution.DeclarationTyping.declarationsTerm
       environment.language.terms))] ++ caller
  let withOwn := ("own", GeneralLiveRunnerExecution.names source.freeFvarNames) :: selected
  let withFootprint := ("footprint", GeneralLiveRunnerExecution.names (source.freeFvarNames ++ provided)) :: withOwn
  let final := ("free", GeneralLiveRunnerExecution.tableValue ((FreeTypeContext.ofList table).entriesOn (source.freeFvarNames ++ provided)))
    :: withFootprint
  apply helper_call .execute [] state _ [GeneralLiveRunnerExecution.encoded (planTerm spec table), GeneralLiveRunnerExecution.patternValue source, GeneralLiveRunnerExecution.number budget] _ rfl
    (closed_arguments _)
  rw [execute_shape]
  apply branch_returns caller selected state _ (GeneralLiveRunnerExecution.encoded (planTerm spec table)) executeCases executeBody _
    (variable_returns runtime caller state "plan")
  · simp [executeCases, selected, caller, bindings, Helper.names, planTerm, environment, provided, GeneralLiveRunnerExecution.names, GeneralLiveRunnerExecution.terms,
      GeneralLiveRunnerExecution.tableValue, PremiseOperationsExecution.GeneralExecution.environmentTerm,
      PremiseOperationsExecution.DeclarationTyping.declarationsTerm, encodeList_map,
      CettaWireAtom.encode, CettaWireAtom.encodeMany, SpaceSemantics.selectCase, SpaceSemantics.matchValue,
      SpaceSemantics.matchValue.matchValues, matchAtom, Subst.lookup]
  · unfold executeBody
    apply named_let_returns selected state "own" _ (GeneralLiveRunnerExecution.names source.freeFvarNames)
    · simp [selected, caller, bindings, Helper.names, Subst.lookup]
    · exact helper_capture .freeNames selected state [v "source"] [GeneralLiveRunnerExecution.patternValue source] _ rfl
        (by simp [selected, caller, bindings, Helper.names, applySubst, Subst.lookup])
        (free_names_returns state source)
    · apply named_let_returns withOwn state "footprint" _ (GeneralLiveRunnerExecution.names (source.freeFvarNames ++ provided))
      · simp [withOwn, selected, caller, bindings, Helper.names, Subst.lookup]
      · exact append_names_captured withOwn state source.freeFvarNames provided (v "own") (v "names")
          (by simp [withOwn, selected, applySubst, Subst.lookup])
      · apply named_let_returns withFootprint state "free" _
          (GeneralLiveRunnerExecution.tableValue ((FreeTypeContext.ofList table).entriesOn (source.freeFvarNames ++ provided)))
        · simp [withFootprint, withOwn, selected, caller, bindings, Helper.names, Subst.lookup]
        · exact helper_capture .entriesOn withFootprint state [v "table", v "footprint"]
            [GeneralLiveRunnerExecution.tableValue table, GeneralLiveRunnerExecution.names (source.freeFvarNames ++ provided)] _ rfl
            (by simp [withFootprint, withOwn, selected, applySubst, Subst.lookup])
            (entries_on_returns state table _)
        · apply driver_captured spec finiteProvider final state source budget
          have environmentEq : GeneralProgramDriverExecution.environmentTerm spec.plan source =
              PremiseOperationsExecution.GeneralExecution.environmentTerm environment
                ((FreeTypeContext.ofList table).entriesOn (source.freeFvarNames ++ provided)) := by
            simp only [GeneralProgramDriverExecution.environmentTerm, environment, provided]
            rw [tabled]
          simp [driverArguments, final, withFootprint, withOwn, selected, caller, bindings, Helper.names,
            GeneralProgramDriverExecution.executeArguments, environmentEq, GeneralLiveRunnerExecution.tableValue,
            PremiseOperationsExecution.GeneralExecution.environmentTerm,
            PremiseOperationsExecution.DeclarationTyping.declarationsTerm, CettaWireAtom.encode,
            CettaWireAtom.encodeMany, applySubst, applySubst.applySubstList, Subst.lookup]

/-! ### Machines on the wire -/

def phaseHead : Phase → String
  | .running => "LiveRunning"
  | .done => "LiveDone"
  | .blocked => "LiveBlocked"

/-- A machine as the runner prints it, with the whole retained run of its state. -/
def Machine.term (spec : Spec) (table : List (String × TypeExpr)) (machine : Machine) : Term :=
  .application (phaseHead machine.phase)
    [planTerm spec table, InferenceCettaWire.encodePattern machine.state, machine.program.term,
     encodeList InferenceCettaWire.encodePattern machine.states,
     encodeList ScopedRuleJobReadoutExecution.receiptTerm machine.receipts]

def beginQuery (spec : Spec) (table : List (String × TypeExpr)) (source : Pattern) : Atom :=
  GeneralLiveRunnerExecution.a "gslt:live:begin" [GeneralLiveRunnerExecution.encoded (planTerm spec table), GeneralLiveRunnerExecution.patternValue source]

private def beginBody : Atom :=
  GeneralLiveRunnerExecution.a "let" [v "observation", GeneralLiveRunnerExecution.a "gslt:live:execute" [v "plan", v "source", GeneralLiveRunnerExecution.number 0],
    GeneralLiveRunnerExecution.a "LiveRunning" [v "plan", v "source", v "observation", GeneralLiveRunnerExecution.a "LCons" [v "source", .symbol "LNil"], .symbol "LNil"]]

private theorem begin_shape : (equation .begin).body = beginBody := by
  decide +kernel

/-- **Begin.** The authored start is the machine at the source, before any work. -/
theorem begin_returns (spec : Spec) {table : List (String × TypeExpr)} (tabled : Tabled spec table)
    (finiteProvider : spec.plan.snapshot.provider.dynamicRelations = [])
    (state : State) (source : Pattern) :
    PureReturns runtime [] state (beginQuery spec table source) state
      (GeneralLiveRunnerExecution.encoded ((Machine.begin spec source).term spec table)) := by
  let caller := bindings .begin [GeneralLiveRunnerExecution.encoded (planTerm spec table), GeneralLiveRunnerExecution.patternValue source]
  let final := ("observation", GeneralLiveRunnerExecution.encoded (spec.programOf source 0).term) :: caller
  apply helper_call .begin [] state _ [GeneralLiveRunnerExecution.encoded (planTerm spec table), GeneralLiveRunnerExecution.patternValue source] _ rfl
    (closed_arguments _)
  rw [begin_shape]
  unfold beginBody
  apply named_let_returns caller state "observation" _ (GeneralLiveRunnerExecution.encoded (spec.programOf source 0).term)
  · simp [caller, bindings, Helper.names, Subst.lookup]
  · exact helper_capture .execute caller state [v "plan", v "source", GeneralLiveRunnerExecution.number 0]
      [GeneralLiveRunnerExecution.encoded (planTerm spec table), GeneralLiveRunnerExecution.patternValue source, GeneralLiveRunnerExecution.number 0] _ rfl
      (by simp [caller, bindings, Helper.names, applySubst, Subst.lookup, GeneralLiveRunnerExecution.number, CettaWireAtom.encode])
      (execute_returns spec tabled finiteProvider state source 0)
  · have template : PureData.Template runtime
        (GeneralLiveRunnerExecution.a "LiveRunning" [v "plan", v "source", v "observation", GeneralLiveRunnerExecution.a "LCons" [v "source", .symbol "LNil"],
          .symbol "LNil"]) := by live_template
    simpa [final, caller, bindings, Helper.names, Machine.term, Machine.begin, ResumableSearchRunner.Machine.begin,
      Spec.search, phaseHead, encodeList,
      CettaWireAtom.encode, CettaWireAtom.encodeMany, applySubst, applySubst.applySubstList, Subst.lookup] using
      PureData.template_return runtime final state _ template

/-! ### One tick -/

def tickQuery (spec : Spec) (table : List (String × TypeExpr)) (machine : Machine) (quantum : Nat) : Atom :=
  GeneralLiveRunnerExecution.a "gslt:live:tick" [GeneralLiveRunnerExecution.encoded (machine.term spec table), GeneralLiveRunnerExecution.number quantum]

private def receiptPattern : Atom :=
  GeneralLiveRunnerExecution.a "RuleJobReceipt" [v "job", v "trace", v "captured", v "completed", v "history", v "local", v "target"]

private def commitBody : Atom :=
  GeneralLiveRunnerExecution.a "let" [v "next", GeneralLiveRunnerExecution.a "gslt:live:execute" [v "plan", v "target", GeneralLiveRunnerExecution.number 0],
    GeneralLiveRunnerExecution.a "LiveRunning" [v "plan", v "target", v "next", GeneralLiveRunnerExecution.a "LCons" [v "target", v "states"],
      GeneralLiveRunnerExecution.a "LCons" [receiptPattern, v "receipts"]]]

private def stopped (head : String) : Atom :=
  GeneralLiveRunnerExecution.a head [v "plan", v "source", v "resumed", v "states", v "receipts"]

private def publishedCases : SpaceSemantics.Cases :=
  [(GeneralLiveRunnerExecution.a "ProgramPublication" [GeneralLiveRunnerExecution.a "LCons" [receiptPattern, v "others"], v "status"], commitBody),
   (GeneralLiveRunnerExecution.a "ProgramPublication" [.symbol "LNil", .symbol "ProgramPublicationComplete"], stopped "LiveDone"),
   (GeneralLiveRunnerExecution.a "ProgramPublication" [.symbol "LNil", .symbol "ProgramPublicationBlocked"], stopped "LiveBlocked"),
   (GeneralLiveRunnerExecution.a "ProgramPublication" [.symbol "LNil", .symbol "ProgramPublicationPending"], stopped "LiveRunning")]

private def runningBody : Atom :=
  GeneralLiveRunnerExecution.a "let" [v "resumed", GeneralLiveRunnerExecution.a "gslt:program:resume" [v "observation", v "quantum"],
    GeneralLiveRunnerExecution.a "let" [v "published", GeneralLiveRunnerExecution.a "gslt:program:publication" [v "resumed"],
      GeneralLiveRunnerExecution.a "case" [v "published", .expression (publishedCases.map fun row => .expression [row.1, row.2])]]]

private def tickCases : SpaceSemantics.Cases :=
  [(GeneralLiveRunnerExecution.a "LiveRunning" [v "plan", v "source", v "observation", v "states", v "receipts"], runningBody),
   (v "finished", v "finished")]

private theorem tick_shape : (equation .tick).body =
    GeneralLiveRunnerExecution.a "case" [v "machine", .expression (tickCases.map fun row => .expression [row.1, row.2])] := by
  decide +kernel

private theorem resume_captured (caller : Subst) (state : State) (program : ProgramRun)
    (finite : ∀ job ∈ program, job.request.val.environment.provider.dynamicRelations = [])
    (reachable : ∀ job ∈ program, job.Reachable) (extra : Nat)
    (captured : [v "observation", v "quantum"].map (applySubst caller) = [GeneralLiveRunnerExecution.encoded program.term, GeneralLiveRunnerExecution.number extra]) :
    PureReturns runtime caller state (GeneralLiveRunnerExecution.a "gslt:program:resume" [v "observation", v "quantum"]) state
      (GeneralLiveRunnerExecution.encoded (program.resume extra).term) := by
  apply resumption_returns (by decide)
  apply PureData.raw_capture_returns GeneralProgramResumptionExecution.runtime [] caller state state
    "gslt:program:resume" [GeneralLiveRunnerExecution.encoded program.term, GeneralLiveRunnerExecution.number extra] [v "observation", v "quantum"] _
    (by decide +kernel) _ (by decide)
  · rw [closed_arguments, captured]
  · exact GeneralProgramResumptionExecution.resume_returns state program finite reachable extra
  · intro index bounded
    have checked : (List.range 2).all
        (fun index => argumentIsRaw GeneralProgramResumptionExecution.runtime "gslt:program:resume" index) = true := by
      decide +kernel
    exact List.all_eq_true.mp checked index (List.mem_range.mpr bounded)

private theorem publication_captured (caller : Subst) (state : State) (program : ProgramRun)
    (captured : applySubst caller (v "resumed") = GeneralLiveRunnerExecution.encoded program.term) :
    PureReturns runtime caller state (GeneralLiveRunnerExecution.a "gslt:program:publication" [v "resumed"]) state
      (GeneralLiveRunnerExecution.encoded program.publicationTerm) := by
  apply resumption_returns (by decide)
  apply PureData.raw_capture_returns GeneralProgramResumptionExecution.runtime [] caller state state
    "gslt:program:publication" [GeneralLiveRunnerExecution.encoded program.term] [v "resumed"] _ (by decide +kernel) _ (by decide)
  · simp [captured]
  · exact GeneralProgramResumptionExecution.publication_returns state program
  · intro index bounded
    have zero : index = 0 := by simpa using bounded
    subst zero
    decide +kernel

/-- **One tick of the authored runner** is the model's tick, on every reached machine. -/
theorem tick_returns (spec : Spec) {table : List (String × TypeExpr)} (tabled : Tabled spec table)
    (finiteProvider : spec.plan.snapshot.provider.dynamicRelations = [])
    (state : State) (machine : Machine) (reached : spec.Reached machine) (quantum : Nat) :
    PureReturns runtime [] state (tickQuery spec table machine quantum) state
      (GeneralLiveRunnerExecution.encoded ((Machine.tick spec machine quantum).term spec table)) := by
  obtain ⟨phase, current, program, states, receipts⟩ := machine
  let value := GeneralLiveRunnerExecution.encoded (Machine.term spec table ⟨phase, current, program, states, receipts⟩)
  let caller := bindings .tick [value, GeneralLiveRunnerExecution.number quantum]
  apply helper_call .tick [] state _ [value, GeneralLiveRunnerExecution.number quantum] _ rfl (closed_arguments _)
  rw [tick_shape]
  cases phase with
  | done | blocked =>
    let selected := ("finished", value) :: caller
    apply branch_returns caller selected state _ value tickCases (v "finished") _
      (variable_returns runtime caller state "machine")
    · simp [selected, caller, value, bindings, Helper.names, tickCases, Machine.term, phaseHead,
        CettaWireAtom.encode, CettaWireAtom.encodeMany, SpaceSemantics.selectCase, SpaceSemantics.matchValue,
        SpaceSemantics.matchValue.matchValues, matchAtom, Subst.lookup]
    · simpa [selected, value, Machine.tick, ResumableSearchRunner.Machine.tick, applySubst, Subst.lookup] using
        variable_returns runtime selected state "finished"
  | running =>
    obtain ⟨work, exact⟩ := reached.budget
    change program = spec.programOf current work at exact
    have reachable : ∀ job ∈ program, job.Reachable := by
      rw [exact]
      exact spec.programOf_reachable _ _
    have finite : ∀ job ∈ program, job.request.val.environment.provider.dynamicRelations = [] := by
      rw [exact]
      intro job member
      obtain ⟨invocation, present, rfl⟩ := List.mem_map.mp member
      obtain ⟨item, _, rfl⟩ := List.mem_map.mp present
      exact finiteProvider
    let resumed := program.resume quantum
    let selected := [("receipts", GeneralLiveRunnerExecution.encoded (encodeList ScopedRuleJobReadoutExecution.receiptTerm receipts)),
      ("states", GeneralLiveRunnerExecution.encoded (encodeList InferenceCettaWire.encodePattern states)),
      ("observation", GeneralLiveRunnerExecution.encoded program.term), ("source", GeneralLiveRunnerExecution.patternValue current),
      ("plan", GeneralLiveRunnerExecution.encoded (planTerm spec table))] ++ caller
    let withResumed := ("resumed", GeneralLiveRunnerExecution.encoded resumed.term) :: selected
    let final := ("published", GeneralLiveRunnerExecution.encoded resumed.publicationTerm) :: withResumed
    apply branch_returns caller selected state _ value tickCases runningBody _
      (variable_returns runtime caller state "machine")
    · simp [selected, caller, value, bindings, Helper.names, tickCases, Machine.term, phaseHead,
        CettaWireAtom.encode, CettaWireAtom.encodeMany, SpaceSemantics.selectCase, SpaceSemantics.matchValue,
        SpaceSemantics.matchValue.matchValues, matchAtom, Subst.lookup]
    · unfold runningBody
      apply named_let_returns selected state "resumed" _ (GeneralLiveRunnerExecution.encoded resumed.term)
      · simp [selected, caller, bindings, Helper.names, Subst.lookup]
      · exact resume_captured selected state program finite reachable quantum
          (by simp [selected, caller, bindings, Helper.names, applySubst, Subst.lookup])
      · apply named_let_returns withResumed state "published" _ (GeneralLiveRunnerExecution.encoded resumed.publicationTerm)
        · simp [withResumed, selected, caller, bindings, Helper.names, Subst.lookup]
        · exact publication_captured withResumed state resumed (by simp [withResumed, applySubst, Subst.lookup])
        · have printed : PureReturns runtime final state (v "published") state (GeneralLiveRunnerExecution.encoded resumed.publicationTerm) := by
            simpa [final, applySubst, Subst.lookup] using variable_returns runtime final state "published"
          cases published : resumed.publication with
          | cons receipt rest =>
            have model : Machine.tick spec ⟨.running, current, program, states, receipts⟩ quantum =
                ⟨.running, receipt.target, spec.programOf receipt.target 0, receipt.target :: states,
                  receipt :: receipts⟩ := by
              exact Machine.tick_running_cons spec rfl quantum published
            rw [model]
            have shape : ∃ job trace captured completed history localTarget : Term,
                ScopedRuleJobReadoutExecution.receiptTerm receipt =
                  .application "RuleJobReceipt" [job, trace, captured, completed, history, localTarget,
                    InferenceCettaWire.encodePattern receipt.target] := ⟨_, _, _, _, _, _, rfl⟩
            obtain ⟨job, trace, captured, completed, history, localTarget, receiptShape⟩ := shape
            let chosen := [("status", GeneralLiveRunnerExecution.encoded (ProgramRun.statusTerm resumed.status)),
              ("others", GeneralLiveRunnerExecution.encoded (encodeList ScopedRuleJobReadoutExecution.receiptTerm rest)),
              ("target", GeneralLiveRunnerExecution.patternValue receipt.target), ("local", GeneralLiveRunnerExecution.encoded localTarget),
              ("history", GeneralLiveRunnerExecution.encoded history), ("completed", GeneralLiveRunnerExecution.encoded completed), ("captured", GeneralLiveRunnerExecution.encoded captured),
              ("trace", GeneralLiveRunnerExecution.encoded trace), ("job", GeneralLiveRunnerExecution.encoded job)] ++ final
            let committed := ("next", GeneralLiveRunnerExecution.encoded (spec.programOf receipt.target 0).term) :: chosen
            apply branch_returns final chosen state _ _ publishedCases commitBody _ printed
            · cases status : resumed.status <;>
                simp [publishedCases, receiptPattern, chosen, final, withResumed, selected, caller, bindings,
                  Helper.names, ProgramRun.publicationTerm, published, status, ProgramRun.statusTerm, encodeList,
                  receiptShape, CettaWireAtom.encode, CettaWireAtom.encodeMany, SpaceSemantics.selectCase,
                  SpaceSemantics.matchValue, SpaceSemantics.matchValue.matchValues, matchAtom, Subst.lookup]
            · unfold commitBody
              apply named_let_returns chosen state "next" _ (GeneralLiveRunnerExecution.encoded (spec.programOf receipt.target 0).term)
              · simp [chosen, final, withResumed, selected, caller, bindings, Helper.names, Subst.lookup]
              · exact helper_capture .execute chosen state [v "plan", v "target", GeneralLiveRunnerExecution.number 0]
                  [GeneralLiveRunnerExecution.encoded (planTerm spec table), GeneralLiveRunnerExecution.patternValue receipt.target, GeneralLiveRunnerExecution.number 0] _ rfl
                  (by simp [chosen, final, withResumed, selected, caller, bindings, Helper.names, applySubst,
                    Subst.lookup, GeneralLiveRunnerExecution.number, CettaWireAtom.encode])
                  (execute_returns spec tabled finiteProvider state receipt.target 0)
              · have template : PureData.Template runtime
                    (GeneralLiveRunnerExecution.a "LiveRunning" [v "plan", v "target", v "next", GeneralLiveRunnerExecution.a "LCons" [v "target", v "states"],
                      GeneralLiveRunnerExecution.a "LCons" [receiptPattern, v "receipts"]]) := by
                  unfold receiptPattern
                  live_template
                simpa [committed, chosen, final, withResumed, selected, caller, bindings, Helper.names,
                  Machine.term, phaseHead, receiptPattern, receiptShape, encodeList, CettaWireAtom.encode,
                  CettaWireAtom.encodeMany, applySubst, applySubst.applySubstList, Subst.lookup] using
                  PureData.template_return runtime committed state _ template
          | nil =>
            have model : Machine.tick spec ⟨.running, current, program, states, receipts⟩ quantum =
                ⟨phaseOf resumed.status, current, resumed, states, receipts⟩ := by
              exact Machine.tick_running_nil spec rfl quantum published
            rw [model]
            cases status : resumed.status with
            | complete =>
              apply branch_returns final final state _ _ publishedCases (stopped "LiveDone") _ printed
              · simp [publishedCases, receiptPattern, ProgramRun.publicationTerm, published, status,
                  ProgramRun.statusTerm, encodeList, CettaWireAtom.encode, CettaWireAtom.encodeMany,
                  SpaceSemantics.selectCase, SpaceSemantics.matchValue, SpaceSemantics.matchValue.matchValues,
                  matchAtom]
              · have template : PureData.Template runtime (stopped "LiveDone") := by
                  unfold stopped
                  live_template
                simpa [final, withResumed, selected, caller, bindings, Helper.names, stopped, Machine.term,
                  phaseHead, phaseOf, statusOf, ResumableSearchRunner.phaseOf, encodeList, CettaWireAtom.encode, CettaWireAtom.encodeMany, applySubst,
                  applySubst.applySubstList, Subst.lookup] using PureData.template_return runtime final state _ template
            | blocked =>
              apply branch_returns final final state _ _ publishedCases (stopped "LiveBlocked") _ printed
              · simp [publishedCases, receiptPattern, ProgramRun.publicationTerm, published, status,
                  ProgramRun.statusTerm, encodeList, CettaWireAtom.encode, CettaWireAtom.encodeMany,
                  SpaceSemantics.selectCase, SpaceSemantics.matchValue, SpaceSemantics.matchValue.matchValues,
                  matchAtom]
              · have template : PureData.Template runtime (stopped "LiveBlocked") := by
                  unfold stopped
                  live_template
                simpa [final, withResumed, selected, caller, bindings, Helper.names, stopped, Machine.term,
                  phaseHead, phaseOf, statusOf, ResumableSearchRunner.phaseOf, encodeList, CettaWireAtom.encode, CettaWireAtom.encodeMany, applySubst,
                  applySubst.applySubstList, Subst.lookup] using PureData.template_return runtime final state _ template
            | pending =>
              apply branch_returns final final state _ _ publishedCases (stopped "LiveRunning") _ printed
              · simp [publishedCases, receiptPattern, ProgramRun.publicationTerm, published, status,
                  ProgramRun.statusTerm, encodeList, CettaWireAtom.encode, CettaWireAtom.encodeMany,
                  SpaceSemantics.selectCase, SpaceSemantics.matchValue, SpaceSemantics.matchValue.matchValues,
                  matchAtom]
              · have template : PureData.Template runtime (stopped "LiveRunning") := by
                  unfold stopped
                  live_template
                simpa [final, withResumed, selected, caller, bindings, Helper.names, stopped, Machine.term,
                  phaseHead, phaseOf, statusOf, ResumableSearchRunner.phaseOf, encodeList, CettaWireAtom.encode, CettaWireAtom.encodeMany, applySubst,
                  applySubst.applySubstList, Subst.lookup] using PureData.template_return runtime final state _ template

/-! ### Pages of ticks -/

def advanceQuery (spec : Spec) (table : List (String × TypeExpr)) (machine : Machine) (ticks quantum : Nat) :
    Atom :=
  GeneralLiveRunnerExecution.a "gslt:live:advance" [GeneralLiveRunnerExecution.encoded (machine.term spec table), GeneralLiveRunnerExecution.number ticks, GeneralLiveRunnerExecution.number quantum]

private def advanceBody : Atom :=
  GeneralLiveRunnerExecution.a "if" [GeneralLiveRunnerExecution.a "==" [v "ticks", GeneralLiveRunnerExecution.number 0], v "machine",
    GeneralLiveRunnerExecution.a "let" [v "next", GeneralLiveRunnerExecution.a "gslt:live:tick" [v "machine", v "quantum"],
      GeneralLiveRunnerExecution.a "let" [v "remaining", GeneralLiveRunnerExecution.a "-" [v "ticks", GeneralLiveRunnerExecution.number 1],
        GeneralLiveRunnerExecution.a "gslt:live:advance" [v "next", v "remaining", v "quantum"]]]]

private theorem advance_shape : (equation .advance).body = advanceBody := by
  decide +kernel

private theorem ticks_test_returns (caller : Subst) (state : State) (ticks : Nat)
    (captured : applySubst caller (v "ticks") = GeneralLiveRunnerExecution.number ticks) :
    PureReturns runtime caller state (GeneralLiveRunnerExecution.a "==" [v "ticks", GeneralLiveRunnerExecution.number 0]) state
      (Effects.boolean (decide (ticks = 0))) := by
  have tested := CettaWireAtom.equality_evaluated_returns runtime caller state (.natural ticks) (.natural 0)
    (v "ticks") (GeneralLiveRunnerExecution.number 0) (by decide +kernel) (by decide +kernel)
    (by simpa only [captured] using variable_returns runtime caller state "ticks")
    (grounded_returns runtime caller state (.int 0))
  simpa only [Term.natural.injEq] using tested

private theorem predecessor_returns (caller : Subst) (state : State) (ticks : Nat)
    (captured : applySubst caller (v "ticks") = GeneralLiveRunnerExecution.number (ticks + 1)) :
    PureReturns runtime caller state (GeneralLiveRunnerExecution.a "-" [v "ticks", GeneralLiveRunnerExecution.number 1]) state (GeneralLiveRunnerExecution.number ticks) := by
  apply native_binary_call_returns runtime caller state state state state "-"
    (v "ticks") (GeneralLiveRunnerExecution.number 1) (GeneralLiveRunnerExecution.number (ticks + 1)) (GeneralLiveRunnerExecution.number 1) _
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) _ _ _ (by decide)
  · simpa only [captured] using variable_returns runtime caller state "ticks"
  · exact grounded_returns runtime caller state (.int 1)
  · have casts : ((ticks + 1 : Nat) : Int) - 1 = (ticks : Int) := by omega
    simpa only [GeneralLiveRunnerExecution.number, GeneralLiveRunnerExecution.encoded, CettaWireAtom.encode, casts, Int.natCast_one] using
      StdLib.integer_subtraction state ((ticks + 1 : Nat) : Int) 1

/-- **A page of ticks** is the model's page, from every reached machine. -/
theorem advance_returns (spec : Spec) {table : List (String × TypeExpr)} (tabled : Tabled spec table)
    (finiteProvider : spec.plan.snapshot.provider.dynamicRelations = [])
    (state : State) (ticks : Nat) : ∀ (machine : Machine), spec.Reached machine → ∀ quantum : Nat,
    PureReturns runtime [] state (advanceQuery spec table machine ticks quantum) state
      (GeneralLiveRunnerExecution.encoded ((Machine.advance spec ticks quantum machine).term spec table)) := by
  induction ticks with
  | zero =>
    intro machine _ quantum
    let caller := bindings .advance [GeneralLiveRunnerExecution.encoded (machine.term spec table), GeneralLiveRunnerExecution.number 0, GeneralLiveRunnerExecution.number quantum]
    apply helper_call .advance [] state _ [GeneralLiveRunnerExecution.encoded (machine.term spec table), GeneralLiveRunnerExecution.number 0, GeneralLiveRunnerExecution.number quantum] _ rfl
      (closed_arguments _)
    rw [advance_shape]
    unfold advanceBody
    apply PremiseOperationsExecution.GeneralExecution.EnvironmentExecution.bool_if_returns runtime caller state _ true
    · simpa using ticks_test_returns caller state 0
        (by simp [caller, bindings, Helper.names, applySubst, Subst.lookup])
    · simpa [caller, bindings, Helper.names, Machine.advance, ResumableSearchRunner.Machine.advance, applySubst,
        Subst.lookup] using
        variable_returns runtime caller state "machine"
  | succ ticks ih =>
    intro machine reached quantum
    let caller := bindings .advance [GeneralLiveRunnerExecution.encoded (machine.term spec table), GeneralLiveRunnerExecution.number (ticks + 1), GeneralLiveRunnerExecution.number quantum]
    let withNext := ("next", GeneralLiveRunnerExecution.encoded ((Machine.tick spec machine quantum).term spec table)) :: caller
    let final := ("remaining", GeneralLiveRunnerExecution.number ticks) :: withNext
    apply helper_call .advance [] state _
      [GeneralLiveRunnerExecution.encoded (machine.term spec table), GeneralLiveRunnerExecution.number (ticks + 1), GeneralLiveRunnerExecution.number quantum] _ rfl (closed_arguments _)
    rw [advance_shape]
    unfold advanceBody
    apply PremiseOperationsExecution.GeneralExecution.EnvironmentExecution.bool_if_returns runtime caller state _
      false
    · simpa using ticks_test_returns caller state (ticks + 1)
        (by simp [caller, bindings, Helper.names, applySubst, Subst.lookup])
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply named_let_returns caller state "next" _ (GeneralLiveRunnerExecution.encoded ((Machine.tick spec machine quantum).term spec table))
      · simp [caller, bindings, Helper.names, Subst.lookup]
      · exact helper_capture .tick caller state [v "machine", v "quantum"]
          [GeneralLiveRunnerExecution.encoded (machine.term spec table), GeneralLiveRunnerExecution.number quantum] _ rfl
          (by simp [caller, bindings, Helper.names, applySubst, Subst.lookup])
          (tick_returns spec tabled finiteProvider state machine reached quantum)
      · apply named_let_returns withNext state "remaining" _ (GeneralLiveRunnerExecution.number ticks)
        · simp [withNext, caller, bindings, Helper.names, Subst.lookup]
        · exact predecessor_returns withNext state ticks
            (by simp [withNext, caller, bindings, Helper.names, applySubst, Subst.lookup])
        · have continued := helper_capture .advance final state [v "next", v "remaining", v "quantum"]
            [GeneralLiveRunnerExecution.encoded ((Machine.tick spec machine quantum).term spec table), GeneralLiveRunnerExecution.number ticks, GeneralLiveRunnerExecution.number quantum] _ rfl
            (by simp [final, withNext, caller, bindings, Helper.names, applySubst, Subst.lookup])
            (ih (Machine.tick spec machine quantum) (spec.tick_reached reached quantum) quantum)
          simpa only [Machine.advance, ResumableSearchRunner.Machine.advance, Helper.head] using continued

/-! ### The trace in chronological order -/

private def reverseCases : SpaceSemantics.Cases :=
  [(.symbol "LNil", v "tail"),
   (GeneralLiveRunnerExecution.a "LCons" [v "first", v "rest"],
    GeneralLiveRunnerExecution.a "let" [v "longer", GeneralLiveRunnerExecution.a "LCons" [v "first", v "tail"], GeneralLiveRunnerExecution.a "gslt:live:reverse-onto" [v "rest", v "longer"]])]

private theorem reverse_shape : (equation .reverseOnto).body =
    GeneralLiveRunnerExecution.a "case" [v "items", .expression (reverseCases.map fun row => .expression [row.1, row.2])] := by
  decide +kernel

theorem reverse_onto_returns (state : State) (items tail : List Term) :
    PureReturns runtime [] state (GeneralLiveRunnerExecution.a "gslt:live:reverse-onto" [GeneralLiveRunnerExecution.terms items, GeneralLiveRunnerExecution.terms tail]) state
      (GeneralLiveRunnerExecution.terms (items.reverseAux tail)) := by
  induction items generalizing tail with
  | nil =>
    let caller := bindings .reverseOnto [GeneralLiveRunnerExecution.terms [], GeneralLiveRunnerExecution.terms tail]
    apply helper_call .reverseOnto [] state _ [GeneralLiveRunnerExecution.terms [], GeneralLiveRunnerExecution.terms tail] _ rfl (closed_arguments _)
    rw [reverse_shape]
    apply branch_returns caller caller state _ _ reverseCases (v "tail") _
      (variable_returns runtime caller state "items")
    · simp [caller, bindings, Helper.names, reverseCases, GeneralLiveRunnerExecution.terms, encodeList, CettaWireAtom.encode,
        SpaceSemantics.selectCase, SpaceSemantics.matchValue, matchAtom, Subst.lookup, applySubst]
    · simpa [caller, bindings, Helper.names, List.reverseAux, applySubst, Subst.lookup] using
        variable_returns runtime caller state "tail"
  | cons first rest ih =>
    let caller := bindings .reverseOnto [GeneralLiveRunnerExecution.terms (first :: rest), GeneralLiveRunnerExecution.terms tail]
    let selected := [("rest", GeneralLiveRunnerExecution.terms rest), ("first", GeneralLiveRunnerExecution.encoded first)] ++ caller
    let final := ("longer", GeneralLiveRunnerExecution.terms (first :: tail)) :: selected
    apply helper_call .reverseOnto [] state _ [GeneralLiveRunnerExecution.terms (first :: rest), GeneralLiveRunnerExecution.terms tail] _ rfl (closed_arguments _)
    rw [reverse_shape]
    apply branch_returns caller selected state _ _ reverseCases
      (GeneralLiveRunnerExecution.a "let" [v "longer", GeneralLiveRunnerExecution.a "LCons" [v "first", v "tail"], GeneralLiveRunnerExecution.a "gslt:live:reverse-onto" [v "rest", v "longer"]]) _
      (variable_returns runtime caller state "items")
    · simp [selected, caller, bindings, Helper.names, reverseCases, GeneralLiveRunnerExecution.terms, encodeList, CettaWireAtom.encode,
        CettaWireAtom.encodeMany, SpaceSemantics.selectCase, SpaceSemantics.matchValue,
        SpaceSemantics.matchValue.matchValues, matchAtom, Subst.lookup, applySubst, GeneralLiveRunnerExecution.encoded]
    · apply named_let_returns selected state "longer" _ (GeneralLiveRunnerExecution.terms (first :: tail))
      · simp [selected, caller, bindings, Helper.names, Subst.lookup]
      · have template : PureData.Template runtime (GeneralLiveRunnerExecution.a "LCons" [v "first", v "tail"]) := by live_template
        simpa [selected, caller, bindings, Helper.names, GeneralLiveRunnerExecution.terms, encodeList, CettaWireAtom.encode,
          CettaWireAtom.encodeMany, applySubst, applySubst.applySubstList, Subst.lookup] using
          PureData.template_return runtime selected state _ template
      · have continued := helper_capture .reverseOnto final state [v "rest", v "longer"]
          [GeneralLiveRunnerExecution.terms rest, GeneralLiveRunnerExecution.terms (first :: tail)] _ rfl
          (by simp [final, selected, caller, bindings, Helper.names, applySubst, Subst.lookup]) (ih (first :: tail))
        simpa only [List.reverseAux, Helper.head] using continued

def statusSymbol : Phase → String
  | .running => "LivePending"
  | .done => "LiveNormal"
  | .blocked => "LiveUnresolved"

/-- The trace: the status, then the states and committed receipts in chronological order. -/
def Machine.traceTerm (machine : Machine) : Term :=
  .application "LiveTrace"
    [.symbol (statusSymbol machine.phase), encodeList InferenceCettaWire.encodePattern machine.states.reverse,
     encodeList ScopedRuleJobReadoutExecution.receiptTerm machine.receipts.reverse]

def traceQuery (spec : Spec) (table : List (String × TypeExpr)) (machine : Machine) : Atom :=
  GeneralLiveRunnerExecution.a "gslt:live:trace" [GeneralLiveRunnerExecution.encoded (machine.term spec table)]

private def traceBody (status : String) : Atom :=
  GeneralLiveRunnerExecution.a "let" [v "ordered", GeneralLiveRunnerExecution.a "gslt:live:reverse-onto" [v "states", .symbol "LNil"],
    GeneralLiveRunnerExecution.a "let" [v "committed", GeneralLiveRunnerExecution.a "gslt:live:reverse-onto" [v "receipts", .symbol "LNil"],
      GeneralLiveRunnerExecution.a "LiveTrace" [.symbol status, v "ordered", v "committed"]]]

private def traceCases : SpaceSemantics.Cases :=
  [(GeneralLiveRunnerExecution.a "LiveRunning" [v "plan", v "source", v "observation", v "states", v "receipts"], traceBody "LivePending"),
   (GeneralLiveRunnerExecution.a "LiveDone" [v "plan", v "source", v "observation", v "states", v "receipts"], traceBody "LiveNormal"),
   (GeneralLiveRunnerExecution.a "LiveBlocked" [v "plan", v "source", v "observation", v "states", v "receipts"], traceBody "LiveUnresolved")]

private theorem trace_shape : (equation .trace).body =
    GeneralLiveRunnerExecution.a "case" [v "machine", .expression (traceCases.map fun row => .expression [row.1, row.2])] := by
  decide +kernel

private theorem reversed_captured (caller : Subst) (state : State) {α : Type} (encode : α → Term)
    (items : List α) (name : String)
    (captured : applySubst caller (v name) = GeneralLiveRunnerExecution.encoded (encodeList encode items)) :
    PureReturns runtime caller state (GeneralLiveRunnerExecution.a "gslt:live:reverse-onto" [v name, .symbol "LNil"]) state
      (GeneralLiveRunnerExecution.encoded (encodeList encode items.reverse)) := by
  have first : applySubst caller (v name) = GeneralLiveRunnerExecution.terms (items.map encode) := by
    rw [captured]
    simp only [GeneralLiveRunnerExecution.terms, encodeList_map, Function.id_comp]
  have reversed := helper_capture .reverseOnto caller state [v name, .symbol "LNil"]
    [GeneralLiveRunnerExecution.terms (items.map encode), GeneralLiveRunnerExecution.terms []] _ rfl
    (by simp only [List.map_cons, List.map_nil, first]; rfl)
    (reverse_onto_returns state (items.map encode) [])
  have same : GeneralLiveRunnerExecution.terms ((items.map encode).reverseAux []) = GeneralLiveRunnerExecution.encoded (encodeList encode items.reverse) := by
    rw [List.reverseAux_eq, List.append_nil, show (items.map encode).reverse = items.reverse.map encode by simp]
    simp only [GeneralLiveRunnerExecution.terms, encodeList_map, Function.id_comp]
  rw [same] at reversed
  simpa only [Helper.head] using reversed

/-- **The trace view.** -/
theorem trace_returns (spec : Spec) (table : List (String × TypeExpr)) (state : State) (machine : Machine) :
    PureReturns runtime [] state (traceQuery spec table machine) state (GeneralLiveRunnerExecution.encoded machine.traceTerm) := by
  obtain ⟨phase, current, program, states, receipts⟩ := machine
  let value := GeneralLiveRunnerExecution.encoded (Machine.term spec table ⟨phase, current, program, states, receipts⟩)
  let caller := bindings .trace [value]
  let selected := [("receipts", GeneralLiveRunnerExecution.encoded (encodeList ScopedRuleJobReadoutExecution.receiptTerm receipts)),
    ("states", GeneralLiveRunnerExecution.encoded (encodeList InferenceCettaWire.encodePattern states)),
    ("observation", GeneralLiveRunnerExecution.encoded program.term), ("source", GeneralLiveRunnerExecution.patternValue current),
    ("plan", GeneralLiveRunnerExecution.encoded (planTerm spec table))] ++ caller
  let withOrdered := ("ordered", GeneralLiveRunnerExecution.encoded (encodeList InferenceCettaWire.encodePattern states.reverse)) :: selected
  let final := ("committed", GeneralLiveRunnerExecution.encoded (encodeList ScopedRuleJobReadoutExecution.receiptTerm receipts.reverse))
    :: withOrdered
  apply helper_call .trace [] state _ [value] _ rfl (closed_arguments _)
  rw [trace_shape]
  apply branch_returns caller selected state _ value traceCases (traceBody (statusSymbol phase)) _
    (variable_returns runtime caller state "machine")
  · cases phase <;>
      simp [selected, caller, value, bindings, Helper.names, traceCases, statusSymbol, Machine.term, phaseHead,
        CettaWireAtom.encode, CettaWireAtom.encodeMany, SpaceSemantics.selectCase, SpaceSemantics.matchValue,
        SpaceSemantics.matchValue.matchValues, matchAtom, Subst.lookup]
  · unfold traceBody
    apply named_let_returns selected state "ordered" _ (GeneralLiveRunnerExecution.encoded (encodeList InferenceCettaWire.encodePattern states.reverse))
    · simp [selected, caller, bindings, Helper.names, Subst.lookup]
    · exact reversed_captured selected state _ states "states"
        (by simp [selected, applySubst, Subst.lookup])
    · apply named_let_returns withOrdered state "committed" _
        (GeneralLiveRunnerExecution.encoded (encodeList ScopedRuleJobReadoutExecution.receiptTerm receipts.reverse))
      · simp [withOrdered, selected, caller, bindings, Helper.names, Subst.lookup]
      · exact reversed_captured withOrdered state _ receipts "receipts"
          (by simp [withOrdered, selected, applySubst, Subst.lookup])
      · have template : PureData.Template runtime
            (GeneralLiveRunnerExecution.a "LiveTrace" [.symbol (statusSymbol phase), v "ordered", v "committed"]) := by live_template
        simpa [final, withOrdered, Machine.traceTerm, CettaWireAtom.encode, CettaWireAtom.encodeMany, applySubst,
          applySubst.applySubstList, Subst.lookup] using PureData.template_return runtime final state _ template

/-! ### Whole runs -/

/-- **The authored whole run.** Beginning at a source and running any page of ticks, the actual
PeTTa execution prints the model's machine. Its chronological states are a reduction sequence
of the plan's GSLT from the source, every committed receipt is kept whole, and a normal ending
means the last state has no step. No termination of the source program is assumed. -/
theorem authored_run (spec : Spec) {table : List (String × TypeExpr)} (tabled : Tabled spec table)
    (finiteProvider : spec.plan.snapshot.provider.dynamicRelations = [])
    (empty : spec.plan.equations = [])
    (checked : GeneralPremise.checkStepStratification
      (GeneralPlanEnvironment.environment spec.plan).language = true)
    (state : State) (source : Pattern) (ticks quantum : Nat) :
    let machine := Machine.advance spec ticks quantum (Machine.begin spec source)
    PureReturns runtime [] state (beginQuery spec table source) state
        (GeneralLiveRunnerExecution.encoded ((Machine.begin spec source).term spec table)) ∧
      PureReturns runtime [] state (advanceQuery spec table (Machine.begin spec source) ticks quantum) state
        (GeneralLiveRunnerExecution.encoded (machine.term spec table)) ∧
      machine.states.reverse.head? = some source ∧ machine.states.reverse.IsChain spec.Step ∧
      spec.History machine.states machine.receipts ∧
      (machine.phase = .done → ∀ target, ¬ spec.Step machine.state target) := by
  intro machine
  have reached := spec.run_reached source ticks quantum
  obtain ⟨starts, chained⟩ := spec.run_chain empty checked source ticks quantum
  exact ⟨begin_returns spec tabled finiteProvider state source,
    advance_returns spec tabled finiteProvider state ticks _ (spec.begin_reached source) quantum, starts, chained,
    reached.history, spec.done_no_step empty checked reached⟩

end Authored

end Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.GeneralLiveRunnerExecution

end
