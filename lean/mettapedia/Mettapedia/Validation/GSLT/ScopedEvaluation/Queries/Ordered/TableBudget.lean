module

public import Mettapedia.Data.List.NatSums
public import Mettapedia.GSLT.Compilation.EvaluationLocalMeteredSupport
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Ordered.CallerScans
public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Progress
import all Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Root.ActivationReadback

/-! # A source budget for a compiled private table

The authored request graph supplies the possible caller slots, with
scope inherited through field calls. Guest slots for ordinary roots
range over captured subterms. Scoped beta uses the rigid reading of
the caller's terms. A depth-free native key can also be evaluated in
a smaller scope, so activation budgets include those lowered views.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.TableBudget

open Mettapedia.Data.List (sum_map_le_of_mem sum_map_le_of_subset)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (lowerBVars?)
open Mettapedia.OSLF.NativeTypes.Generation.Occurrences (subterms)
open EvaluationLocalWords (Program)
open PrivateCalls.Queries.Ordered.GuestDepth (ScopeView betaNames)
open PrivateCalls.Queries.Ordered.CallerReadback (Frame Reader Output)
open PrivateCalls.Queries.Ordered.CallerPlan (sourceCallerReplies sourceGuestReplies checkReplyOccurrences)
open PrivateCalls.Queries.Ordered.CallerScans (TableWork ActivationInput)
open PrivateCalls.Schedule (Event Finished Key Request State replay)
open PrivateCalls.Schedule.Progress (Bounds Cursor Provider TablePlan closeTables openAfter)
open Control.AuthoredEvaluation.Named (parameters)
open Control.LocalStrategy (Place namedSlot)
open Mettapedia.Data.List (mapM_success_forall₂)
open PrivateCalls.Queries.Root.ActivationReadback (require)

abbrev SourceRequest := EvaluationLocalMeteredCalls.Request Pattern String String

def openedBy (p : Program) (subject : Pattern) (field : String) : Nat :=
  let arity : Option Nat := do
    let .apply head arguments := subject | none
    let fields ← (parameters p.presentation head).toOption
    let slot ← namedSlot fields field
    match fields.get slot with
    | .simple .. => some 0
    | .abstractionNamed .. => some 1
    | .multiAbstractionNamed .. =>
      let some (.multiLambda count _ _) := arguments[slot.val]? | none
      some count
  arity.getD 0

private theorem refill_word (p : Program) {subject : Pattern} {field : String}
    {position : Place Pattern} (located : p.interface.locate subject field = some position)
    (mode : String) (value : Pattern) :
    p.interface.word mode (position.put value) = p.interface.word mode subject := by
  obtain ⟨placed,found,rfl⟩ := Option.map_eq_some_iff.mp located
  change EvaluationLocalWords.place p.presentation subject field = some placed at found
  cases subject with
  | apply head args =>
    cases parsed : (parameters p.presentation head).toOption with
    | none => simp [EvaluationLocalWords.place,parsed] at found
    | some fields =>
      cases named : namedSlot fields field with
      | none => simp [EvaluationLocalWords.place,parsed,named] at found
      | some slot =>
        by_cases index : slot.val < args.length
        · simp only [EvaluationLocalWords.place,parsed,named,bind,Option.bind_some,dite_eq_left index] at found
          split at found
          · cases found; rfl
          all_goals
            split at found <;> try contradiction
            cases found
            rfl
        · simp [EvaluationLocalWords.place,parsed,named,index] at found
  | _ => contradiction

def sourceFrame (p : Program) (arrived : SourceRequest × Nat) : Frame :=
  let (q,depth) := arrived
  let suffix := (p.interface.word q.mode q.term).length - q.word.length
  Frame.mk q.mode q.term q.fuel suffix depth

private theorem sourceFrame_request (p : Program) (arrived : SourceRequest × Nat)
    (authored : EvaluationLocalMeteredCalls.HasStrategySuffix p.interface arrived.1) :
    (sourceFrame p arrived).sourceRequest p = arrived.1 := by
  obtain ⟨⟨fuel,mode,subject,suffix⟩,depth⟩ := arrived
  obtain ⟨offset,word⟩ := authored
  let base := p.interface.word mode subject
  change base.drop offset = suffix at word
  change (⟨fuel,mode,subject,base.drop (base.length-suffix.length)⟩ : SourceRequest) =
    ⟨fuel,mode,subject,suffix⟩
  have normalized : base.length - suffix.length = min offset base.length := by
    rw [← word,List.length_drop]
    omega
  rw [normalized,← List.drop_eq_drop_min,word]

@[noinline] def declaredFrames (p : Program) (initial : Frame) : List Frame :=
  let arrivals := EvaluationLocalMeteredCalls.scopedRequestSupport p.interface sizeOf
    (EvaluationLocalWords.Readback.field_smaller p) (openedBy p) (initial.sourceRequest p,initial.depth)
  (arrivals.map (sourceFrame p)).eraseDups

/-- Every scope reached in the authored call graph has a frame with the
    same source word and depth. Its suffix offset is read from the word length. -/
theorem declaredFrame_covers (p : Program) (initial : Frame) {arrived : SourceRequest × Nat}
    (reached : Relation.ReflTransGen (EvaluationLocalMeteredCalls.ScopedSupportStep p.interface sizeOf
      (EvaluationLocalWords.Readback.field_smaller p) (openedBy p)) (initial.sourceRequest p,initial.depth) arrived) :
    ∃ frame ∈ declaredFrames p initial, frame.sourceRequest p = arrived.1 ∧ frame.depth = arrived.2 := by
  let smaller := EvaluationLocalWords.Readback.field_smaller p
  have present := (EvaluationLocalMeteredCalls.scopedRequestSupport_exact p.interface sizeOf
    smaller (openedBy p) ..).mpr reached
  have authored := EvaluationLocalMeteredCalls.scopedRequestSupport_hasSuffix p.interface sizeOf
    smaller (refill_word p) present ⟨initial.suffix,rfl⟩
  exact ⟨sourceFrame p arrived,by
    simpa only [declaredFrames,List.mem_eraseDups] using List.mem_map_of_mem present,
    sourceFrame_request p arrived authored,by cases arrived; rfl⟩

def loweredViews (frame : Frame) : List Frame :=
  (List.range (frame.depth+1)).filterMap fun depth =>
    (lowerBVars? 0 (frame.depth-depth) frame.subject).map fun subject => {frame with subject,depth}

structure Catalogue where
  callers : List Frame
  guests : List Pattern
  deriving Repr

def catalogue (p : Program) (initial : Frame) : Catalogue := Id.run do
  let callers := declaredFrames p initial
  let guests :=
    if (betaNames p).isSome then callers.map (fun frame => ScopeView.rigidify frame.depth 0 frame.subject)
    else callers.flatMap (fun frame => subterms frame.subject)
  return {callers,guests := guests.eraseDups}

def Catalogue.requests (catalogue : Catalogue) : List ActivationInput :=
  catalogue.callers.map .caller ++ catalogue.guests.map .guest

def Catalogue.activationInputs (catalogue : Catalogue) : List ActivationInput :=
  ((catalogue.callers.flatMap loweredViews).map ActivationInput.caller).eraseDups ++ catalogue.guests.map .guest

/-- Both views refer to the same native subject. Reading the key at a
    shallower scope uses an activation already budgeted by the caller. -/
theorem Catalogue.lowered_caller {p : Program} {support : Catalogue}
    {frame : Frame} {depth : Nat} {raw subject : Pattern}
    (declared : frame ∈ support.callers) (lower : depth ≤ frame.depth)
    (wide : PrivateCalls.Queries.Ordered.GuestDepth.subjectAt p (.indices frame.depth) false raw = .ok frame.subject)
    (narrow : PrivateCalls.Queries.Ordered.GuestDepth.subjectAt p (.indices depth) false raw = .ok subject) :
    .caller {frame with depth,subject} ∈ support.activationInputs := by
  have lowered := PrivateCalls.Queries.Ordered.GuestDepth.subject_lower lower wide narrow
  have present : {frame with depth,subject} ∈ loweredViews frame := by
    apply List.mem_filterMap.mpr
    refine ⟨depth,List.mem_range.mpr (Nat.lt_succ_of_le lower),?_⟩
    simp only [lowered,Option.map_some]
  have among := List.mem_flatMap.mpr ⟨frame,declared,present⟩
  exact List.mem_append_left _ (List.mem_eraseDups.mpr (List.mem_map_of_mem among))

theorem catalogue_rigid_guest {p : Program} {initial frame : Frame} {raw subject : Pattern}
    (usesBinders : (betaNames p).isSome = true) (declared : frame ∈ (catalogue p initial).callers)
    (atScope : PrivateCalls.Queries.Ordered.GuestDepth.subjectAt p (.indices frame.depth) false raw = .ok frame.subject)
    (rigid : PrivateCalls.Queries.Ordered.GuestDepth.subjectAt p .rigid false raw = .ok subject) :
    subject ∈ (catalogue p initial).guests := by
  have same := (Except.ok.inj ((PrivateCalls.Queries.Ordered.GuestDepth.subject_rigid atScope).symm.trans rigid)).symm
  subst subject
  change frame ∈ declaredFrames p initial at declared
  change ScopeView.rigidify frame.depth 0 frame.subject ∈
    (if (betaNames p).isSome then
      (declaredFrames p initial).map (fun caller => ScopeView.rigidify caller.depth 0 caller.subject)
    else (declaredFrames p initial).flatMap (fun caller => subterms caller.subject)).eraseDups
  rw [ite_eq_left usesBinders,List.mem_eraseDups]
  exact List.mem_map_of_mem declared

def publicationCap (p : Program) : ActivationInput → Nat
  | .caller frame => (sourceCallerReplies p frame).length
  | .guest subject => (sourceGuestReplies p subject).length

def Catalogue.budget (p : Program) (support : Catalogue) : Bounds :=
  ⟨support.requests.length,(support.requests.map (publicationCap p)).sum,
    ((support.activationInputs.filterMap (fun input => (input.workCap p).toOption)).max?).getD 0⟩

/-- This budget is a function of the selected authored question. The
    only activation costs counted are those of qualified clause plans. -/
def startupBudget (p : Program) (initial : Frame) : Bounds :=
  (catalogue p initial).budget p

structure CoveredRow (p : Program) where
  input : ActivationInput
  replies : Nat
  covered : replies ≤ publicationCap p input

def checkCallerAt (p : Program) (reader : Reader) (entry : Request) (frame : Frame) :
    Except String (CoveredRow p) := do
  unless (reader.frame p frame.depth entry.key).toOption == some frame do
    throw "native evaluator key differs from the authored call"
  match decoded : entry.answers.mapM (reader.output p frame.depth) with
  | .error reason => throw reason
  | .ok replies =>
    let included ← checkReplyOccurrences (replies.map Output.answer) (sourceCallerReplies p frame)
    have same := (mapM_success_forall₂ _ _ _ decoded).length_eq
    have bounded : entry.answers.length ≤ publicationCap p (.caller frame) := by
      rw [same]
      simpa only [publicationCap,List.length_map] using included.down.length_le
    return ⟨.caller frame,entry.answers.length,bounded⟩

def checkCaller (p : Program) (reader : Reader) (entry : Request) :
    List Frame → Except String (CoveredRow p)
  | [] => .error "native evaluator slot or its publications lie outside the scoped source catalogue"
  | frame :: later =>
    match checkCallerAt p reader entry frame with
    | .ok row => .ok row
    | .error _ => checkCaller p reader entry later

def checkGuest {p : Program} {meaning : PrivateCalls.Queries.Root.SharedTable.Meaning p}
    (table : PrivateCalls.Queries.Root.SharedTable.TableCheck meaning) (slot : Nat) (entry : Request) :
    Except String (CoveredRow p) := do
  let some root := table.requests.find? (fun row => row.slot == slot && row.native.key == entry.key)
    | throw "native guest slot has no checked rigid reading"
  if same : root.native.answers = entry.answers then
    let included ← checkReplyOccurrences root.replies (sourceGuestReplies p root.subject)
    have bounded : entry.answers.length ≤ publicationCap p (.guest root.subject) := by
      rw [← same,← root.replyCount]
      exact included.down.length_le
    return ⟨.guest root.subject,entry.answers.length,bounded⟩
  else throw "checked guest reply list differs from the scheduled slot"

theorem rise {p : Program} {support : Catalogue} (rows : List (CoveredRow p))
    (unique : (rows.map CoveredRow.input).Nodup)
    (included : ∀ row ∈ rows, row.input ∈ support.requests) :
    (rows.map CoveredRow.replies).sum ≤ (support.budget p).publications := by
  have charged := sum_map_le_of_mem rows (fun row _ => row.covered)
  have represented : rows.map CoveredRow.input ⊆ support.requests := by
    intro input found
    obtain ⟨row,present,rfl⟩ := List.mem_map.mp found
    exact included row present
  have bound := sum_map_le_of_subset (publicationCap p) unique represented
  rw [List.map_map] at bound
  exact charged.trans bound

structure CertifiedBudget (p : Program) (initial : Frame) (native : TableWork p) where
  source : Bounds
  computed : startupBudget p initial = source
  registered : native.run.table.entries.size ≤ source.requests
  published : native.run.table.publicationCount ≤ source.publications
  perPoll : native.activationCap ≤ source.activationWork

theorem CertifiedBudget.work_le {p : Program} {initial : Frame} {native : TableWork p}
    (checked : CertifiedBudget p initial native) : native.spent ≤ checked.source.work :=
  native.work_le_of_caps checked.registered checked.published checked.perPoll

/-- Check the finite transport of the physical registry, its replies
    and all replayed activation inputs into the source catalogue. -/
def certify {p : Program} {meaning : PrivateCalls.Queries.Root.SharedTable.Meaning p}
    (initial : Frame) (reader : Reader) (guest : PrivateCalls.Queries.Root.SharedTable.TableCheck meaning)
    (native : TableWork p) : Except String (CertifiedBudget p initial native) := do
  let entered ← reader.frame p initial.depth native.run.root.key
  unless entered == initial do throw "private table has a different authored root request"
  let support := catalogue p initial
  let mut rows : Array (CoveredRow p) := #[]
  for (entry,slot) in native.run.table.entries.toList.zipIdx do
    let covered ←
      if entry.key.mode == reader.guest then checkGuest guest slot entry
      else checkCaller p reader entry support.callers
    rows := rows.push covered
  let linked := rows.toList
  let inputs := linked.map CoveredRow.input
  let declared := support.requests
  let activations := support.activationInputs
  let ⟨unique⟩ ← require inputs.Nodup "native slots reuse one scoped source request"
  let ⟨represented⟩ ← require (∀ row ∈ linked, row.input ∈ declared)
    "a table slot has no source request in the startup catalogue"
  let ⟨registered⟩ ← require (inputs.length = native.run.table.entries.size)
    "source requests do not cover the physical registry"
  let ⟨published⟩ ← require ((linked.map CoveredRow.replies).sum = native.run.table.publicationCount)
    "source replies do not cover the physical publication count"
  let ⟨covered⟩ ← require (∀ activation ∈ native.activations, activation.input ∈ activations)
    "an activation input has no authored scope view"
  have nativeKeys : inputs ⊆ declared := by
    intro input present
    obtain ⟨row,known,rfl⟩ := List.mem_map.mp present
    exact represented row known
  have calls : native.run.table.entries.size ≤ (support.budget p).requests :=
    registered ▸ unique.length_le_of_subset nativeKeys
  have replies : native.run.table.publicationCount ≤ (support.budget p).publications :=
    published ▸ rise linked unique represented
  have perPoll : native.activationCap ≤ (support.budget p).activationWork :=
    native.activationCap_le fun activation present bound calc' =>
      List.le_max?_getD_of_mem (List.mem_filterMap.mpr
        ⟨activation.input,covered activation present,by simp only [calc',Except.toOption]⟩)
  return ⟨support.budget p,rfl,calls,replies,perPoll⟩

/-- Add the source budgets of consecutive guest depths. The first
    depth and count specify the horizon before the journal is produced. -/
def horizonBudget (p : Program) (mode : String) (start : Pattern) : Nat → Nat → Nat
  | _,0 => 0
  | depth,count+1 =>
    (startupBudget p ⟨mode,start,depth,0,0⟩).work + horizonBudget p mode start (depth+1) count

theorem horizonBudget_mono (p : Program) (mode : String) (start : Pattern) {first m n : Nat}
    (le : m ≤ n) : horizonBudget p mode start first m ≤ horizonBudget p mode start first n := by
  induction m generalizing first n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    cases n with
    | zero => cases le
    | succ n => exact Nat.add_le_add_left (ih (Nat.le_of_succ_le_succ le)) _

/-- A provider for each selected depth can run every outer table in a
finite source horizon on one work clock. Each depth has a distinct
outer receipt in the resulting chronological list of completed depths. -/
theorem reaches_horizon (p : Program) (mode : String) (start : Pattern) (limit : Nat)
    (keyAt : Nat → Key)
    (registered : ∀ depth, 0 < (startupBudget p ⟨mode,start,depth,0,0⟩).requests)
    (positive : ∀ depth, 0 < (startupBudget p ⟨mode,start,depth,0,0⟩).activationWork)
    (admitted : ∀ depth prior, Cursor (startupBudget p ⟨mode,start,depth,0,0⟩) limit prior → Prop)
    (entry : ∀ (depth : Nat) {events : List Event} {state : State}
      (replayed : replay limit events = .ok state) (empty : state.tables = []) (uncut : state.denied = false),
      admitted depth (Event.work events) (openAfter _ (keyAt depth) (registered depth) replayed empty uncut))
    (provide : ∀ depth prior, Provider (admitted depth prior))
    {events : List Event} {state : State} {depth count : Nat}
    (replayed : replay limit events = .ok state) (empty : state.tables = []) (uncut : state.denied = false)
    (enough : Event.work events + horizonBudget p mode start depth count ≤ limit) :
    ∃ (later : List Event) (after : State) (roots : List Finished),
      events <+: later ∧ replay limit later = .ok after ∧ after.tables = [] ∧ after.denied = false ∧
      Event.work later ≤ Event.work events + horizonBudget p mode start depth count ∧
      roots.map (·.root.key) = (List.range' depth count).map keyAt ∧
      roots.Pairwise (fun left right => left.endEvent < right.endEvent) ∧
      (∀ root ∈ roots, root ∈ after.finished ∧ root.closed = true ∧ root.outermost = true ∧
        events.length ≤ root.endEvent) := by
  let planAt : Nat → TablePlan := fun d => ⟨keyAt d,startupBudget p ⟨mode,start,d,0,0⟩⟩
  have budgets (first size : Nat) : ((List.range' first size).map fun d => (planAt d).bounds.work).sum =
      horizonBudget p mode start first size := by
    induction size generalizing first with
    | zero => rfl
    | succ n ih => simp [List.range'_succ,planAt,horizonBudget,ih]
  have covered : Event.work events + ((List.range' depth count).map fun d => (planAt d).bounds.work).sum ≤ limit := by
    rwa [budgets]
  have reached := closeTables (List.range' depth count) planAt limit (fun d _ => registered d)
    (fun d _ => positive d) admitted (fun d _ {trail} {current} ran ready clean =>
      entry d (events := trail) (state := current) ran ready clean)
    (fun d _ => provide d) replayed empty uncut covered
  rw [budgets] at reached
  exact reached

structure CheckedDepths (p : Program) (mode : String) (start : Pattern)
    (first : Nat) (tables : List (TableWork p)) where
  allowance : Nat
  computed : horizonBudget p mode start first tables.length = allowance
  work_le : (tables.map TableWork.spent).sum ≤ allowance

def certifyDepths {p : Program} {meaning : PrivateCalls.Queries.Root.SharedTable.Meaning p}
    (reader : Reader) (guests : List (PrivateCalls.Queries.Root.SharedTable.TableCheck meaning))
    (mode : String) (start : Pattern) :
    (depth : Nat) → (tables : List (TableWork p)) → Except String (CheckedDepths p mode start depth tables)
  | _,[] => pure ⟨0,rfl,Nat.le_refl _⟩
  | depth,table :: rest => do
    let some guest := guests.find? (fun row => row.run.table.beginEvent == table.run.table.beginEvent)
      | throw "no checked guest table for the source budget"
    let here ← (certify ⟨mode,start,depth,0,0⟩ reader guest table).mapError fun why => s!"guest depth {depth}: {why}"
    let later ← certifyDepths reader guests mode start (depth+1) rest
    return ⟨here.source.work + later.allowance,
      by rw [List.length_cons,horizonBudget,here.computed,later.computed],
      Nat.add_le_add here.work_le later.work_le⟩

structure JournalCertificate {p mode start demand limit}
    (native : PrivateCalls.Queries.Ordered.CallerScans.Checked p mode start demand limit) where
  allowance : Nat
  computed : horizonBudget p mode start 0 native.work.length = allowance
  work_le : native.deliveries.roots.evaluation.answer.work ≤ allowance

def certifyJournal {p mode start demand limit}
    (native : PrivateCalls.Queries.Ordered.CallerScans.Checked p mode start demand limit) :
    Except String (JournalCertificate native) := do
  let phases ← certifyDepths native.reader native.deliveries.roots.tables mode start 0 native.work
  return ⟨phases.allowance,phases.computed,native.journalClock ▸ phases.work_le⟩

theorem JournalCertificate.work_le_at_horizon {p mode start demand limit}
    {native : PrivateCalls.Queries.Ordered.CallerScans.Checked p mode start demand limit}
    (certificate : JournalCertificate native) {count : Nat} (covers : native.work.length ≤ count) :
    native.deliveries.roots.evaluation.answer.work ≤ horizonBudget p mode start 0 count :=
  certificate.work_le.trans (certificate.computed ▸ horizonBudget_mono p mode start covers)

/-- Every finish in an accepted journal is a drain when the allowance
    has strict slack above a source horizon enclosing its outer tables. -/
theorem JournalCertificate.finished_with_slack {p mode start demand limit}
    {native : PrivateCalls.Queries.Ordered.CallerScans.Checked p mode start demand limit}
    (certificate : JournalCertificate native) {count : Nat} (covers : native.work.length ≤ count)
    (initial : native.deliveries.roots.evaluation.schedule.inheritedCut = false)
    (slack : native.deliveries.roots.evaluation.schedule.prior + horizonBudget p mode start 0 count < limit)
    {run : Finished} (reported : run ∈ native.deliveries.roots.evaluation.state.finished) :
    run.closed = true :=
  native.deliveries.roots.evaluation.schedule.finished_with_slack initial
    ((Nat.add_le_add_left (certificate.work_le_at_horizon covers) _).trans_lt slack) reported

section AnswerDelivery

open Control.AuthoredEvaluation (AnswerDemand)
open PrivateCalls.Queries.Ordered.Publication (Returns guestDepthCount nextDepth)
open PrivateCalls.Queries.Ordered.GuestDepth (Answer)

/-- For an admitted native journal, strict slack above a source
horizon rules out a premature pending result. The number of tables is
derived from the reported checkpoint and its interrupted depth. -/
theorem JournalCertificate.reaches_or_finishes {p mode start demand limit}
    {native : PrivateCalls.Queries.Ordered.CallerScans.Checked p mode start demand limit}
    (certificate : JournalCertificate native) {depth : Nat}
    (representable : depth < guestDepthCount) (slack : horizonBudget p mode start 0 (depth + 1) < limit) :
    native.deliveries.roots.evaluation.answer.report.status ≠ .pending ∨
      depth < nextDepth native.deliveries.roots.evaluation.answer.checkpoint := by
  let eval := native.deliveries.roots.evaluation
  change eval.answer.report.status ≠ .pending ∨ depth < nextDepth eval.answer.checkpoint
  by_cases pending : eval.answer.report.status = .pending
  · by_cases reached : depth < nextDepth eval.answer.checkpoint
    · exact Or.inr reached
    · exfalso
      have earlier : nextDepth eval.answer.checkpoint ≤ depth := Nat.le_of_not_gt reached
      have cut := eval.answer.pending_interrupted pending (Nat.zero_lt_of_lt slack) (earlier.trans_lt representable)
      have covered : native.work.length ≤ depth + 1 := by
        rw [native.countedDepths]
        change (PrivateCalls.Schedule.State.outermostReceipts eval.schedule.state).length ≤ depth + 1
        rw [eval.depths.count,cut]
        simpa using Nat.add_le_add_right earlier 1
      obtain ⟨run,member,unfinished⟩ := eval.interrupted_table cut
      have atLimit := eval.schedule.work_exhausted_of_unfinished eval.startsUncut
        (by rw [eval.startsAtZero]; exact Nat.zero_le _) member unfinished
      rw [eval.startsAtZero,Nat.zero_add] at atLimit
      have bound := certificate.work_le_at_horizon covered
      change eval.answer.work ≤ horizonBudget p mode start 0 (depth + 1) at bound
      rw [atLimit] at bound
      exact (Nat.not_lt_of_ge bound) slack
  · exact Or.inl pending

/-- A finite derivation appears in the ordered all-answer result under
a sufficient source work allowance, even while later search continues. -/
theorem JournalCertificate.delivers_all {p mode start limit}
    {native : PrivateCalls.Queries.Ordered.CallerScans.Checked p mode start .all limit}
    (certificate : JournalCertificate native) {answer : Answer}
    (source : Returns p mode start answer) (representable : answer.1.length < guestDepthCount)
    (slack : horizonBudget p mode start 0 (answer.1.length + 1) < limit) :
    answer ∈ native.deliveries.roots.evaluation.answer.report.answers := by
  let evaluated := native.deliveries.roots.evaluation.answer
  rcases certificate.reaches_or_finishes representable slack with finished | reached
  · have exhausted : evaluated.report.status = .exhausted := by
      cases status : evaluated.report.status
      · exact (evaluated.all_unsatisfied status).elim
      · rfl
      · exact (finished status).elim
    exact (evaluated.exhausted_all exhausted answer).mpr source
  · exact evaluated.all_at_depth source reached

theorem JournalCertificate.delivers_quota {p mode start limit quota depth}
    {native : PrivateCalls.Queries.Ordered.CallerScans.Checked p mode start (.take quota) limit}
    (certificate : JournalCertificate native)
    (representable : depth < guestDepthCount) (slack : horizonBudget p mode start 0 (depth + 1) < limit)
    (answers : List Answer) (distinct : answers.Nodup) (enough : quota ≤ answers.length)
    (source : ∀ answer ∈ answers, Returns p mode start answer ∧ answer.1.length ≤ depth) :
    native.deliveries.roots.evaluation.answer.report.status = .satisfied ∧
      native.deliveries.roots.evaluation.answer.report.answers.length = quota :=
  native.deliveries.roots.evaluation.answer.take_from_horizon
    (certificate.reaches_or_finishes representable slack) answers distinct enough source

end AnswerDelivery

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.TableBudget
