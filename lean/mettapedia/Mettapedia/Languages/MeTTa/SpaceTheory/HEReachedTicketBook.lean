module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedStepCoverage

/-! Availability of a retry is propagated by the reached book, not
reestablished from the current space. Resuming a saved task transfers
its ticket, and advancing an entered equation uses a suffix of it. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedTicketBook

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Completed
open Spec.Eval.Steps (EquationWork)
open RecursiveTasks.Contextual (Task Continuation)
open HEFocused (Focus Leaf Parent)
open HEExecutablePorts (Move)
open HENativeOnTransform (Presentation)
open HEReachedExecution (Cursor Advance start executeWith)
open HEReachedStepCoverage (TicketsReady)
open HEReachedOffers (Provider Work Destination atPlan prepare)
open HEInvocationEntry (Input Mode Request Reply continuation)
open HECheckedLookupPort (ReplyPlan Batch)
open HEEquationTickets (Book Retry retained awaiting savedTasks recover sweep capture)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule (Publication)

variable {Context World : Type}

theorem start_ready {code : Presentation Context World} (state : Focus Context World) (noRetries : retained state = []) :
    TicketsReady (start code state) := by
  intro retry live
  change retry ∈ retained state at live
  rw [noRetries] at live
  cases live

/-- Each retry in the successor either owns a freshly captured ticket
or uses an unchanged input and a suffix of a previous frontier. -/
def Supported (previous : List Retry) (captured : Book) (retry : Retry) : Prop :=
  (∃ ticket ∈ captured, ticket.matches retry.1 retry.2) ∨
    ∃ old ∈ previous, retry.1 = old.1 ∧ retry.2 <:+ old.2

theorem supported_old {previous : List Retry} {captured : Book} {retry : Retry} (live : retry ∈ previous) :
    Supported previous captured retry :=
  .inr ⟨retry, live, rfl, List.suffix_rfl⟩

private theorem recover_new {book captured : Book} {retry : Retry}
    (new : ∃ ticket ∈ captured, ticket.matches retry.1 retry.2) :
    (recover (captured ++ book) retry.1 retry.2).isSome = true := by
  obtain ⟨input, work⟩ := retry
  cases work with
  | nil => rfl
  | cons first rest =>
    obtain ⟨ticket, present, sound⟩ := new
    exact (HEEquationTickets.recover_nonempty_iff ..).mpr ⟨ticket, List.mem_append_left _ present, sound⟩

theorem after_install {code : Presentation Context World} {source : Provider Context World} {p : Policy}
    {visible : List String} {grant : Publication Expr → Bool} {command : HEReachedExecution.Command} {before : Cursor code}
    (step : Advance code source p visible grant command before) (old : TicketsReady before)
    (sources : ∀ dest ∈ step.read.destinations, step.after.focus = dest.focus →
      ∀ retry ∈ retained dest.focus, Supported (retained before.focus) dest.captured retry) :
    TicketsReady step.after := by
  obtain ⟨dest, offered, exactFocus, installed⟩ := step.installed
  intro retry still
  have query := sources dest offered exactFocus retry (exactFocus ▸ still)
  rw [installed, HEEquationTickets.sweep_preserves _ _ (show (retry.1, retry.2) ∈ retained step.after.focus from still)]
  rcases query with fresh | ⟨prior, present, inputEq, suffix⟩
  · exact recover_new fresh
  · rw [inputEq]
    exact HEEquationTickets.recover_of_suffix (fun _ known => List.mem_append_right _ known) suffix (old prior present)

private theorem return_plan_subset {services : WorldServices Context World} {p : Policy}
    (world : World) (scope : Context) (older : List RecursiveTasks.Contextual.Continuation)
    (parents : List (HEFocused.Parent Context)) (emitted : List Result)
    {frame answers body front} (planned : HESnapshotEntry.ReturnPlan services p frame answers body front) :
    retained ⟨world, scope, body, front ++ older, parents, emitted⟩ ⊆
      retained ⟨world, scope, .returning answers, frame :: older, parents, emitted⟩ := by
  cases planned with
  | collect _ =>
    simp [retained, awaiting, savedTasks, Request.recognize]
  | ordinary scheduled =>
    cases scheduled <;> simp [retained, awaiting, savedTasks, Request.recognize]

theorem returning_subset (env : WorldEnvironment Context World) (p : Policy)
    {before after : Focus Context World} {batch : List Result} (entered : before.leaf = .returning batch)
    (moved : Move env p before after) : retained after ⊆ retained before := by
  rcases before with ⟨world, scope, leaf, stack, parents, emitted⟩
  change leaf = .returning batch at entered
  subst leaf
  cases stack with
  | cons frame older =>
    obtain ⟨_, _, plan, rfl⟩ := (HESnapshotEntry.return_iff env p frame batch world scope older parents emitted after).mp moved
    exact return_plan_subset world scope older parents emitted plan
  | nil =>
    have ready := (HEFocused.return_step_iff world scope batch parents emitted after).mp moved
    cases parents with
    | nil =>
      cases batch with
      | nil => cases ready
      | cons first rest =>
        cases ready
        simp [retained, savedTasks]
    | cons parent outer =>
      cases ready
      simp [retained, savedTasks]

theorem returning_ready {code : Presentation Context World} {source : Provider Context World} {p : Policy}
    {visible : List String} {grant : Publication Expr → Bool} {command : HEReachedExecution.Command} {before : Cursor code}
    (step : Advance code source p visible grant command before) (old : TicketsReady before)
    {batch : List Result} (entered : before.focus.leaf = .returning batch) : TicketsReady step.after := by
  have continues := returning_subset source.environment p entered step.move
  apply after_install step old
  intro dest _ same retry found
  exact supported_old (continues (same.symm ▸ found))

private theorem suspended {state : Focus Context World} {retry : Retry}
    (known : retry ∈ savedTasks state.stack ++ state.parents.flatMap (fun parent => savedTasks parent.stack)) :
    retry ∈ retained state := by
  unfold retained
  rw [List.append_assoc]
  exact List.mem_append_right _ known

private def localRetries (leaf : Leaf) (front : List Continuation) : List Retry :=
  (match leaf with | .work task => awaiting task | .returning _ => []) ++ savedTasks front

private theorem inherited (before : Focus Context World) (world : World) (leaf : Leaf) (front : List Continuation)
    (noNew : localRetries leaf front = []) :
    retained ⟨world, before.scope, leaf, front ++ before.stack, before.parents, before.emitted⟩ ⊆ retained before := by
  intro retry active
  have split : retained ⟨world, before.scope, leaf, front ++ before.stack, before.parents, before.emitted⟩ =
      localRetries leaf front ++ (savedTasks before.stack ++ before.parents.flatMap (fun parent => savedTasks parent.stack)) := by
    cases leaf <;> simp [retained, localRetries, savedTasks, List.flatMap_append, List.append_assoc]
  rw [split, noNew, List.nil_append] at active
  exact suspended active

theorem atom_inherits (before : Focus Context World) (p : Policy) (request : HEAtomEntry.Request)
    (reply : HEAtomEntry.Reply) :
    retained (HEAtomCatalogue.resumed before.world before.scope p request reply before.stack before.parents before.emitted) ⊆
      retained before :=
  inherited before before.world _ _ (by cases reply <;> rfl)

theorem body_inherits (before : Focus Context World) {space : Space} {lookup : CastLookup} {p : Policy}
    {task : Task} {body : Leaf} {front : List Continuation} (plan : HEBodyEntry.Plan space lookup p task body front) :
    retained ⟨before.world, before.scope, body, front ++ before.stack, before.parents, before.emitted⟩ ⊆ retained before :=
  inherited before before.world _ _ (by cases plan <;> rfl)

theorem application_inherits (before : Focus Context World) {task : Task} {body : Leaf} {front : List Continuation}
    (plan : HEApplicationEntry.Plan task body front) :
    retained ⟨before.world, before.scope, body, front ++ before.stack, before.parents, before.emitted⟩ ⊆ retained before :=
  inherited before before.world _ _ (by cases plan <;> rfl)

theorem minimal_inherits (before : Focus Context World) {dispatch : Spec.Eval.GroundedDispatch} {p : Policy}
    {task : Task} {body : Leaf} {front : List Continuation} (plan : HEMinimalEntry.Plan dispatch p task body front) :
    retained ⟨before.world, before.scope, body, front ++ before.stack, before.parents, before.emitted⟩ ⊆ retained before :=
  inherited before before.world _ _ (by cases plan <;> rfl)

theorem snapshot_inherits (before : Focus Context World) {services : WorldServices Context World} {p : Policy}
    {next : World} {task : Task} {body : Leaf} {front : List Continuation}
    (plan : HESnapshotEntry.Plan services p before.world before.scope task next body front) :
    retained ⟨next, before.scope, body, front ++ before.stack, before.parents, before.emitted⟩ ⊆ retained before :=
  inherited before next _ _ (by cases plan <;> rfl)

/-- The next clause saves only the untried suffix. The input and all
older suspension points are unchanged even if the world has been edited
since the frontier was captured. -/
theorem retry_subsumed (env : WorldEnvironment Context World) (p : Policy)
    {before after : Focus Context World} (input : Input) (expected : Option Mettapedia.Languages.MeTTa.OSLFCore.Atom)
    (work : List EquationWork) (entered : before.leaf = .work (Request.retained input expected work).task)
    (moved : Move env p before after) :
    ∀ retry ∈ retained after,
      ∃ old ∈ retained before, retry.1 = old.1 ∧ retry.2 <:+ old.2 := by
  obtain ⟨reply, next, body, front, legal, scheduled, rfl⟩ :=
    (HEInvocationEntry.step_iff env p (.retained input expected work) before.world before.scope before.stack
      before.parents before.emitted after).mp (by rw [← HEReachedPortReplay.task_eq before entered]; exact moved)
  cases reply with
  | exhausted =>
    cases scheduled
    intro retry live
    have known : retry ∈ retained before := suspended (by
      simpa only [retained, List.nil_append] using live)
    exact ⟨retry, known, rfl, List.suffix_rfl⟩
  | use chosen pending reached =>
    have order : work = chosen :: pending := legal.2.1
    subst work
    have available : (input, chosen :: pending) ∈ retained before := HEEquationTickets.retained_active entered
    intro retry live
    have reads : retry ∈ awaiting (Request.retained input expected pending).task ++
        (savedTasks before.stack ++ before.parents.flatMap (fun parent => savedTasks parent.stack)) := by
      cases expected <;> cases scheduled <;>
        simpa [retained, savedTasks, awaiting, Request.task, Request.recognize, List.flatMap_append, List.append_assoc] using live
    rcases List.mem_append.mp reads with nextRetry | older
    · cases pending with
      | nil =>
        simp [awaiting] at nextRetry
      | cons first rest =>
        have atHead : retry ∈ [(input, first :: rest)] := by simpa [awaiting] using nextRetry
        obtain rfl := List.mem_singleton.mp atHead
        exact ⟨(input, chosen :: first :: rest), available, rfl, ⟨[chosen], rfl⟩⟩
    · exact ⟨retry, suspended older, rfl, List.suffix_rfl⟩
  | error | embedded | native _ _ _ | query _ => cases legal

theorem retry_ready {code : Presentation Context World} {source : Provider Context World} {p : Policy}
    {visible : List String} {grant : Publication Expr → Bool} {command : HEReachedExecution.Command} {before : Cursor code}
    (step : Advance code source p visible grant command before) (old : TicketsReady before)
    {input : Input} {expected : Option Mettapedia.Languages.MeTTa.OSLFCore.Atom} {work : List EquationWork}
    (entered : before.focus.leaf = .work (Request.retained input expected work).task) : TicketsReady step.after := by
  apply after_install step old
  intro dest _ same retry found
  exact .inr (retry_subsumed source.environment p input expected work entered step.move retry (same.symm ▸ found))

private theorem planned_destination {env : WorldEnvironment Context World} {p : Policy}
    (before : Focus Context World) {request : Request}
    (plan : ReplyPlan env p before.world before.scope request) (captured : Book)
    {dest : Destination Context World}
    (computed : atPlan before.stack before.parents before.emitted plan captured = some dest) :
    ∃ body front, continuation p env.dispatch request plan.reply = some (body, front) ∧
      dest = ⟨⟨plan.next, before.scope, body, front ++ before.stack, before.parents, before.emitted⟩, captured⟩ := by
  obtain ⟨⟨body, front⟩, chosen, exactDest⟩ := Option.map_eq_some_iff.mp computed
  exact ⟨body, front, chosen, exactDest.symm⟩

private theorem invoke_without_query {env : WorldEnvironment Context World} {p : Policy}
    (before : Focus Context World) {input : Input} {mode : Mode}
    (plan : ReplyPlan env p before.world before.scope (.invoke input mode))
    (noQuery : ∀ work, plan.reply ≠ .query work) {dest : Destination Context World}
    (computed : atPlan before.stack before.parents before.emitted plan = some dest) :
    retained dest.focus ⊆ retained before := by
  obtain ⟨body, front, scheduled, rfl⟩ := planned_destination before plan [] computed
  apply inherited
  cases reply : plan.reply with
  | query work => exact (noQuery work reply).elim
  | native _ _ result =>
    rw [reply] at scheduled
    cases mode <;> cases result <;> cases scheduled <;> rfl
  | error | embedded | exhausted | use _ _ _ =>
    rw [reply] at scheduled
    cases mode <;> cases scheduled <;> rfl

private theorem frontier_issued (before : Focus Context World) {space : Space}
    (input : Input) (mode : Mode) (batch : Batch space input mode) :
    ∀ retry ∈ retained { before with leaf := HEEquationOrbitPort.nextLeaf input mode batch.val },
      Supported (retained before) [capture batch] retry := by
  intro retry present
  cases frontier : batch.val with
  | nil =>
    have older : retry ∈ savedTasks before.stack ++ before.parents.flatMap (fun parent => savedTasks parent.stack) := by
      cases mode <;> simpa [retained, HEEquationOrbitPort.nextLeaf, frontier] using present
    exact supported_old (suspended older)
  | cons first rest =>
    have available : retry = (input, first :: rest) ∨
        retry ∈ savedTasks before.stack ++ before.parents.flatMap (fun parent => savedTasks parent.stack) := by
      simpa [retained, HEEquationOrbitPort.nextLeaf, frontier, awaiting, List.append_assoc, List.mem_cons] using present
    rcases available with rfl | older
    · exact .inl ⟨capture batch, List.mem_cons_self, rfl, frontier ▸ List.suffix_rfl⟩
    · exact supported_old (suspended older)

private theorem context_child_no_retry (p : Policy) (request : HEContextEntry.Request) {handle} {task : Task}
    (descent : request.childTask p = some (handle, task)) : awaiting task = [] := by
  obtain ⟨_, _, _, _, instruction, _⟩ := request
  cases instruction <;> cases descent <;> rfl

/-- Ticket sources are read from the same computed destination that the
machine will install. Only query replies can introduce a new frontier. -/
theorem destinations_supported {source : Provider Context World} {p : Policy} {world : World} {label : Context}
    {fence : List String} {allowance : Nat} {task : Task}
    (checked : Work source p world label fence allowance task)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    {dest : Destination Context World} (published : dest ∈ checked.destinations stack parents emitted) :
    ∀ retry ∈ retained dest.focus,
      Supported (retained ⟨world, label, .work task, stack, parents, emitted⟩) dest.captured retry := by
  cases checked <;> simp only [Work.destinations] at published
  case native request =>
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp published
    intro retry live
    exact supported_old (inherited _ _ _ [] rfl live)
  case «scoped» request =>
    split at published
    · obtain rfl := List.mem_singleton.mp published
      intro retry live
      exact supported_old (inherited _ _ _ [] rfl live)
    · rename_i handle task descent
      obtain ⟨child, _, located⟩ := List.mem_filterMap.mp published
      split at located
      · cases located
        intro retry live
        have older : retry ∈ savedTasks stack ++ parents.flatMap (fun parent => savedTasks parent.stack) := by
          simpa [retained, context_child_no_retry p request descent, savedTasks] using live
        exact supported_old (suspended older)
      · cases located
  case atom request catalogue =>
    obtain ⟨reply, _, rfl⟩ := List.mem_map.mp published
    intro retry live
    exact supported_old (atom_inherits _ p request reply live)
  case selectedAtom request chosen =>
    obtain rfl := List.mem_singleton.mp published
    intro retry live
    exact supported_old (atom_inherits _ p request chosen.val live)
  case selectedEquation input mode _ _ batch =>
    obtain rfl := List.mem_singleton.mp published
    exact frontier_issued ⟨world, label, .work (Request.invoke input mode).task, stack, parents, emitted⟩ input mode batch
  case enter input mode catalogue =>
    cases catalogue
    case error expected failed =>
      obtain ⟨plan, member, computed⟩ := List.mem_filterMap.mp published
      obtain rfl := List.mem_singleton.mp member
      let ordinary : ReplyPlan source.environment p world label (.invoke input (.typed expected)) := ⟨.error, world, rfl, failed⟩
      intro retry live
      exact supported_old (invoke_without_query _ ordinary (by intro _ impossible; cases impossible) computed live)
    case embedded =>
      obtain ⟨plan, member, computed⟩ := List.mem_filterMap.mp published
      obtain rfl := List.mem_singleton.mp member
      let ordinary : ReplyPlan source.environment p world label (.invoke input mode) :=
        ⟨.embedded, world, rfl, by assumption, by assumption, by assumption⟩
      intro retry live
      exact supported_old (invoke_without_query _ ordinary (by intro _ impossible; cases impossible) computed live)
    case grounded call receipts =>
      obtain ⟨plan, member, computed⟩ := List.mem_filterMap.mp published
      obtain ⟨packet, _, rfl⟩ := List.mem_map.mp member
      intro retry live
      exact supported_old (invoke_without_query _ packet.reply (by intro _ impossible; cases impossible) computed live)
    case equations safe ordinary batches checked =>
      obtain ⟨batch, _, computed⟩ := List.mem_filterMap.mp published
      have scanned := HEEquationOrbitPort.query_continuation source.environment p input mode batch.val
      simp only [atPlan, HECheckedLookupPort.enter, scanned, Option.map_some, List.nil_append, Option.some.injEq] at computed
      cases computed
      exact frontier_issued ⟨world, label, .work (Request.invoke input mode).task, stack, parents, emitted⟩ input mode batch
  case selectedGrounded input mode call packet =>
    intro retry live
    exact supported_old (invoke_without_query _ packet.reply (by intro _ impossible; cases impossible)
      (Option.mem_toList.mp published) live)
  case retry input expected work plan =>
    let before : Focus Context World := ⟨world, label, .work (Request.retained input expected work).task, stack, parents, emitted⟩
    obtain ⟨body, front, scheduled, rfl⟩ := planned_destination before plan [] (Option.mem_toList.mp published)
    have moved := (HEInvocationEntry.step_iff source.environment p (.retained input expected work) world label
      stack parents emitted _).mpr ⟨plan.reply, plan.next, body, front, plan.permitted, scheduled, rfl⟩
    intro retry live
    exact .inr (retry_subsumed source.environment p input expected work rfl moved retry live)
  case application plan =>
    obtain rfl := List.mem_singleton.mp published
    intro retry live
    exact supported_old (application_inherits _ plan.property live)
  case snapshot catalogue =>
    obtain ⟨packet, _, rfl⟩ := List.mem_map.mp published
    intro retry live
    exact supported_old (snapshot_inherits _ packet.valid live)
  case selectedSnapshot packet =>
    obtain rfl := List.mem_singleton.mp published
    intro retry live
    exact supported_old (snapshot_inherits _ packet.valid live)
  case minimal catalogue =>
    obtain ⟨selected, _, rfl⟩ := List.mem_map.mp published
    intro retry live
    exact supported_old (minimal_inherits _ selected.licensed live)
  case body catalogue =>
    obtain ⟨⟨leaf, front⟩, listed, rfl⟩ := List.mem_map.mp published
    intro retry live
    exact supported_old (body_inherits _ ((catalogue.exact (leaf, front)).mp listed) live)
  case selectedBody selected =>
    obtain rfl := List.mem_singleton.mp published
    intro retry live
    exact supported_old (body_inherits _ selected.property live)

/-- Every accepted command preserves readiness. This uses the installed
readback and its captured tickets, not a repeat of any world read. -/
theorem advance_ready {code : Presentation Context World} {source : Provider Context World} {p : Policy}
    {visible : List String} {grant : Publication Expr → Bool} {command : HEReachedExecution.Command} {before : Cursor code}
    (step : Advance code source p visible grant command before) (old : TicketsReady before) :
    TicketsReady step.after := by
  cases active : before.focus.leaf with
  | returning answers => exact returning_ready step old active
  | work task =>
    have read := step.prepared
    simp only [prepare, active] at read
    obtain ⟨checked, _, decoded⟩ := Option.map_eq_some_iff.mp read
    apply after_install step old
    intro dest listed _ retry live
    rw [← decoded] at listed
    have support := destinations_supported checked _ _ _ listed retry live
    simpa only [← HEReachedPortReplay.task_eq before.focus active] using support

theorem execute_ready (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : Cursor code → List String) (grant : Publication Expr → Bool)
    (commands : List HEReachedExecution.Command) {before after : Cursor code}
    (ran : executeWith code source p visible grant commands before = some after)
    (old : TicketsReady before) : TicketsReady after := by
  induction commands generalizing before with
  | nil => exact (Option.some.inj ran) ▸ old
  | cons command more ih =>
    obtain ⟨step, _, remaining⟩ := Option.bind_eq_some_iff.mp ran
    exact ih remaining (advance_ready step old)

end Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedTicketBook
