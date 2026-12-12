module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.ReadinessWork
public import Mettapedia.Data.List.NatSums
import Batteries.Tactic.OpenPrivate
public import Mettapedia.Tools.Formats.GSLT.CallerTrace
public import Mettapedia.GSLT.Compilation.PrivateCalls.Compile
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Root.IsolatedProbe
public import Mettapedia.OSLF.MeTTaIL.PatternTreeSize
public import Mettapedia.Data.List.ExceptMapM
import all Mettapedia.Tools.Formats.GSLT.CallerTrace
import all Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Root.IsolatedProbe

/-! # Scanning a compiled caller's source-derived clauses

The paper emitter and this scan use the same constructor-local clause
plans. The scan starts with the visible table prefix and visits every
candidate of every clause. A closed-miss probe has its own table and
work ledger. The caller charges each candidate and its deterministic
value, head and debit calls.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.CallerPlan

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.OSLF.MeTTaIL.PatternTreeSize (nodes listNodes)
open EvaluationLocalWords (Program)
open PrivateCalls.Queries.Ordered.CallerReadback (Frame Output Reader)
open PrivateCalls.Compile (Visit BodyPlan meteredPlans)
open PrivateCalls.Queries.Ordered.GuestDepth (Receipt Reply)
open PrivateCalls.Schedule (Request Key)

inductive Action where
  | tick
  | eval (frame : Frame) (replies : List Nat)
  | guest (depth : Nat) (subject : Pattern) (replies : List Nat)
  | probe (depth : Nat) (subject : Pattern) (empty : Bool)
  | publish (output : Output)
  deriving Repr, DecidableEq

def Action.callerWork : Action → Nat
  | .tick => 1
  | _ => 0

def Action.workBound (p : Program) : Action → Nat
  | .tick => 1
  | .probe _ subject _ => PrivateCalls.Queries.Root.IsolatedProbe.workCap p subject
  | _ => 0

structure Snapshot where
  entries : Array Request
  counts : Array Nat

def Snapshot.read (snapshot : Snapshot) (select : Key → Bool) : Except String (List Nat) := do
  let candidates := snapshot.entries.toList.zipIdx.filter (fun (request,_) => select request.key)
  match candidates with
  | [] => pure []
  | [(request,slot)] => pure (request.answers.take (snapshot.counts[slot]?.getD 0))
  | _ => throw "more than one native key represents a source premise"

structure Context where
  program : Program
  reader : Reader
  snapshot : Snapshot

inductive Question where
  | eval (frame : Frame)
  | root (depth : Nat) (subject : Pattern)

abbrev Question.Payload : Question → Type
  | .eval _ => Output
  | .root .. => Pattern × Pattern

abbrev Question.Key : Question → Type
  | .eval _ => Reply
  | .root .. => Pattern × Pattern

def Question.key (question : Question) : question.Payload → question.Key :=
  match question with
  | .eval _ => Output.answer
  | .root .. => id

def Question.payload (question : Question) : question.Key → question.Payload :=
  match question with
  | .eval _ => fun reply =>
    ⟨reply.subject, reply.history.foldr Receipt.root .empty, reply.remaining, reply.pending⟩
  | .root .. => id

def Question.action (question : Question) (ids : List Nat) : Action :=
  match question with
  | .eval frame => .eval frame ids
  | .root depth subject => .guest depth subject ids

def Context.ids (context : Context) : Question → Except String (List Nat)
  | .eval frame => context.snapshot.read (fun key =>
      (context.reader.frame context.program frame.depth key).toOption == some frame)
  | .root depth subject => context.snapshot.read (fun key =>
      (context.reader.rootInput context.program depth key).toOption == some subject)

def Context.decode (context : Context) (question : Question) (id : Nat) :
    Except String question.Payload :=
  match question with
  | .eval frame => context.reader.output context.program frame.depth id
  | .root depth _ => context.reader.root context.program depth id

/-- One authored clause with explicit premise and deterministic actions.
    Its trace interpreter retains receipts. Its work interpreter can
    inspect every source reply before any native reply is present. -/
inductive ClauseScan where
  | done (actions : List Action)
  | fail (reason : String)
  | emit (actions : List Action) (next : ClauseScan)
  | read (question : Question) (body : question.Payload → ClauseScan)

def ClauseScan.run (context : Context) : ClauseScan → Except String (List Action)
  | .done actions => pure actions
  | .fail reason => throw reason
  | .emit actions next => return actions ++ (← next.run context)
  | .read question body => do
    let ids ← context.ids question
    let branches ← ids.mapM fun id => do
      let payload ← context.decode question id
      return Action.tick :: (← (body payload).run context)
    return question.action ids :: branches.flatten

abbrev Menus := (question : Question) → List question.Key

def paid (p : Program) (actions : List Action) : Nat :=
  (actions.map (Action.workBound p)).sum

def ClauseScan.cost (p : Program) (menus : Menus) : ClauseScan → Nat
  | .done actions => paid p actions
  | .fail _ => 0
  | .emit actions next => paid p actions + next.cost p menus
  | .read question body =>
    ((menus question).map fun reply => 1 + (body (question.payload reply)).cost p menus).sum

/-- The proof key does not retain the nesting of evaluator receipts.
    A clause pays the same when a decoded reply is rebuilt from its key. -/
private def ClauseScan.receiptIndependent (p : Program) (menus : Menus) : ClauseScan → Prop
  | .done _ | .fail _ => True
  | .emit _ next => next.receiptIndependent p menus
  | .read question body =>
    (∀ out, (body out).receiptIndependent p menus) ∧
      ∀ out, (body out).cost p menus = (body (question.payload (question.key out))).cost p menus

structure Prefix where
  frame : Frame
  visits : List (String × Receipt) := []

def Prefix.finish (prefix_ : Prefix) (out : Output) : Action :=
  let receipt := prefix_.visits.foldl (fun rest (port,child) => .visit port child rest) out.receipt
  .publish {out with receipt}

private structure StablePrefix (p : Program) (menus : Menus) (body : Prefix → ClauseScan) : Prop where
  replies : ∀ prefix_, (body prefix_).receiptIndependent p menus
  sameFrame : ∀ a b, a.frame = b.frame → (body a).cost p menus = (body b).cost p menus

private theorem StablePrefix.emit {p : Program} {menus : Menus} {body : Prefix → ClauseScan}
    (stable : StablePrefix p menus body) (actions : Frame → List Action) :
    StablePrefix p menus (fun prefix_ => .emit (actions prefix_.frame) (body prefix_)) := by
  constructor
  · exact stable.replies
  · intro a b same
    rw [ClauseScan.cost,ClauseScan.cost,same,stable.sameFrame a b same]

@[simp] private theorem paid_finish (p : Program) (prefix_ : Prefix) (out : Output) :
    paid p [prefix_.finish out] = 0 := rfl

private theorem paid_append (p : Program) (a b : List Action) :
    paid p (a ++ b) = paid p a + paid p b := by simp [paid]

def Context.covers (context : Context) (menus : Menus) (question : Question) (ids : List Nat) : Prop :=
  ∀ payloads, ids.mapM (context.decode question) = .ok payloads →
    (payloads.map question.key).Subperm (menus question)

def Context.coversAction (context : Context) (menus : Menus) : Action → Prop
  | .eval frame ids => context.covers menus (.eval frame) ids
  | .guest depth subject ids => context.covers menus (.root depth subject) ids
  | _ => True

private theorem Context.covers_request {context : Context} {menus : Menus}
    (question : Question) (ids : List Nat)
    (covered : context.coversAction menus (question.action ids)) :
    context.covers menus question ids := by
  cases question <;> exact covered

private theorem Question.free (p : Program) (question : Question) (ids : List Nat) :
    (question.action ids).workBound p = 0 := by
  cases question <;> rfl

private theorem mapM_bind_ok {A B C : Type} (decode : A → Except String B)
    (run : B → Except String C) {inputs : List A} {outputs : List C}
    (completed : inputs.mapM (fun x => decode x >>= run) = .ok outputs) :
    ∃ values, inputs.mapM decode = .ok values ∧
      List.Forall₂ (fun x o => run x = .ok o) values outputs := by
  have decoded := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ completed
  clear completed
  induction decoded with
  | nil => exact ⟨[],rfl,.nil⟩
  | @cons input output rest outputs step _ ih =>
    cases found : decode input with
    | error why => simp only [found,bind,Except.bind] at step; cases step
    | ok value =>
      obtain ⟨values,later,paired⟩ := ih
      exact ⟨value :: values,by simp only [List.mapM_cons,found,bind,Except.bind,later,pure,Except.pure],
        .cons (by simpa only [found,bind,Except.bind] using step) paired⟩

private theorem ClauseScan.work_le (context : Context) (menus : Menus) (code : ClauseScan)
    (stable : code.receiptIndependent context.program menus) {actions : List Action}
    (ran : code.run context = .ok actions)
    (covered : ∀ action ∈ actions, context.coversAction menus action) :
    paid context.program actions ≤ code.cost context.program menus := by
  induction code generalizing actions with
  | done expected =>
    have same : expected = actions := by
      simpa only [ClauseScan.run,pure,Except.pure,Except.ok.injEq] using ran
    subst actions
    exact Nat.le_refl _
  | fail why => cases ran
  | emit before next ih =>
    cases later : next.run context with
    | error why => simp only [ClauseScan.run,later,bind,Except.bind] at ran; cases ran
    | ok rest =>
      obtain rfl : before ++ rest = actions := by
        simpa only [ClauseScan.run,later,bind,Except.bind,pure,Except.pure,Except.ok.injEq] using ran
      rw [paid_append,ClauseScan.cost]
      exact Nat.add_le_add_left (ih stable later (fun a h => covered a (List.mem_append_right _ h))) _
  | read question body ih =>
    rcases stable with ⟨clean,keyCost⟩
    let scanReply := fun out : question.Payload => do
      return Action.tick :: (← (body out).run context)
    cases registered : context.ids question with
    | error why => simp only [ClauseScan.run,registered,bind,Except.bind] at ran; cases ran
    | ok ids =>
      cases rows : ids.mapM (fun id => context.decode question id >>= scanReply) with
      | error why =>
        simp only [ClauseScan.run,registered,bind,Except.bind] at ran
        change (ids.mapM (fun id => context.decode question id >>= scanReply) >>= _) = .ok actions at ran
        rw [rows] at ran
        cases ran
      | ok branches =>
        obtain rfl : question.action ids :: branches.flatten = actions := by
          simp only [ClauseScan.run,registered,bind,Except.bind] at ran
          change (ids.mapM (fun id => context.decode question id >>= scanReply) >>= _) = .ok actions at ran
          rw [rows] at ran
          simpa only [bind,Except.bind,pure,Except.pure,Except.ok.injEq] using ran
        obtain ⟨outputs,decoded,paired⟩ := mapM_bind_ok (context.decode question) scanReply rows
        have included := Context.covers_request question ids
          (covered (question.action ids) List.mem_cons_self) outputs decoded
        let weight := fun key : question.Key =>
          1 + (body (question.payload key)).cost context.program menus
        have below : ∀ {xs ys}, List.Forall₂ (fun out script => scanReply out = .ok script) xs ys →
            (∀ action ∈ ys.flatten, context.coversAction menus action) →
            paid context.program ys.flatten ≤ ((xs.map question.key).map weight).sum := by
          intro xs ys paired
          induction paired with
          | nil => intro _; exact Nat.le_refl _
          | @cons output script others scripts step rest ih' =>
            intro covered'
            cases ranBody : (body output).run context with
            | error why => simp only [scanReply,ranBody,bind,Except.bind] at step; cases step
            | ok bodyActions =>
              obtain rfl : .tick :: bodyActions = script := by
                simpa only [scanReply,ranBody,bind,Except.bind,pure,Except.pure,Except.ok.injEq] using step
              have bodyBound := ih output (clean output) ranBody
                (fun a h => covered' a (List.mem_append_left _ (List.mem_cons_of_mem _ h)))
              have restBound := ih' (fun a h => covered' a (List.mem_append_right _ h))
              simp only [List.flatten_cons,List.map_cons,List.sum_cons,paid_append]
              have tick : paid context.program (.tick :: bodyActions) = 1 + paid context.program bodyActions := rfl
              rw [tick]
              dsimp only [weight]
              rw [← keyCost output]
              exact Nat.add_le_add (Nat.add_le_add_left bodyBound 1) restBound
        have total := below paired (fun a h => covered a (List.mem_cons_of_mem _ h))
        have sumBound := Mettapedia.Data.List.sum_subperm weight included
        have free : paid context.program (question.action ids :: branches.flatten) =
            paid context.program branches.flatten := by
          unfold paid
          rw [List.map_cons,List.sum_cons,Question.free,Nat.zero_add]
        rw [free,ClauseScan.cost]
        exact total.trans sumBound

def visit {g : GrammarRule} (p : Program) (ordinal : Nat) (prefix_ : Prefix)
    (site : Visit g) (resumeWith : Option (Prefix → ClauseScan)) : ClauseScan :=
  let field := g.params.get site.port.index
  match p.interface.locate prefix_.frame.subject field.bodyName with
  | none => .fail "planned visit has no source operand"
  | some place =>
    let binds := match field with | .abstractionNamed .. => true | _ => false
    let child : Frame := ⟨site.mode,place.child,prefix_.frame.fuel,0,prefix_.frame.depth + (if binds then 1 else 0)⟩
    let tag := s!"PcPort{ordinal}_{site.port.index.val}"
    .read (.eval child) fun out =>
      if out.pending != resumeWith.isNone then .done [] else
        let receipt := if binds then Receipt.binder out.receipt else out.receipt
        let frame := {prefix_.frame with subject := place.put out.subject, fuel := out.remaining}
        let next := Prefix.mk frame ((tag,receipt) :: prefix_.visits)
        match resumeWith with
        | none => .done [next.finish {out with receipt := .empty}]
        | some body => body next

private theorem visit_stable {g : GrammarRule} (p : Program) (menus : Menus) (ordinal : Nat)
    (site : Visit g) {resumeWith : Option (Prefix → ClauseScan)}
    (stable : ∀ body, resumeWith = some body → StablePrefix p menus body) :
    StablePrefix p menus (fun prefix_ => visit p ordinal prefix_ site resumeWith) := by
  constructor
  · intro prefix_
    cases located : p.interface.locate prefix_.frame.subject (g.params.get site.port.index).bodyName with
    | none => simp only [visit,located,ClauseScan.receiptIndependent]
    | some place =>
      simp only [visit,located,ClauseScan.receiptIndependent]
      refine ⟨?_,?_⟩
      · intro out
        by_cases pending : (out.pending != resumeWith.isNone) = true
        · simp only [ite_eq_left pending,ClauseScan.receiptIndependent]
        · simp only [ite_eq_right pending]
          cases resumeWith with
          | none => trivial
          | some body => exact (stable body rfl).replies _
      · rintro ⟨subject,receipt,remaining,pending_⟩
        cases resumeWith with
        | none => cases pending_ <;> rfl
        | some body =>
          cases pending_
          · exact (stable body rfl).sameFrame _ _ rfl
          · rfl
  · rintro ⟨frame,left⟩ ⟨other,right⟩ same
    change frame = other at same
    subst other
    cases located : p.interface.locate frame.subject (g.params.get site.port.index).bodyName with
    | none => simp only [visit,located]
    | some place =>
      simp only [visit,located,ClauseScan.cost]
      apply congrArg List.sum
      apply List.map_congr_left
      rintro ⟨subject,history,remaining,pending_⟩ _
      apply congrArg (1 + ·)
      cases resumeWith with
      | none => cases pending_ <;> rfl
      | some body =>
        cases pending_
        · exact (stable body rfl).sameFrame _ _ rfl
        · rfl


def readiness (p : Program) (frame : Frame) : Except String (List Action × Bool) := do
  let some strategy := p.catalogue.lookup frame.mode | throw "unknown value judgment"
  let fields := fun head => match strategy.values with | none => some [] | some code => code.fields head
  let (work,ready) := readyWork fields frame.subject
  unless ready == p.interface.accepts frame.mode frame.subject do
    throw "value check differs from its source grammar"
  return (List.replicate work .tick,ready)

def readyOutput (prefix_ : Prefix) : Action :=
  prefix_.finish ⟨prefix_.frame.subject,.empty,prefix_.frame.fuel,false⟩

def resume (p : Program) (prefix_ : Prefix) (next : Nat) (last : Bool) : ClauseScan :=
  if last then
    match readiness p prefix_.frame with
    | .error reason => .fail reason
    | .ok (work,ready) => .done (work ++ (if ready then [readyOutput prefix_] else []))
  else
    .read (.eval {prefix_.frame with suffix := next}) (fun out => .done [prefix_.finish out])

private theorem resume_stable (p : Program) (menus : Menus) (next : Nat) (last : Bool) :
    StablePrefix p menus (fun prefix_ => resume p prefix_ next last) := by
  constructor
  · intro prefix_
    cases last
    · simp [resume,ClauseScan.receiptIndependent,ClauseScan.cost]
    · cases ready : readiness p prefix_.frame <;> simp [resume,ready,ClauseScan.receiptIndependent]
  · rintro ⟨frame,a⟩ ⟨other,b⟩ same
    change frame = other at same
    subst other
    cases last
    · simp [resume,ClauseScan.cost]
    · cases ready : readiness p frame with
      | error reason => simp [resume,ready]
      | ok parts =>
        obtain ⟨work,found⟩ := parts
        cases found <;> simp [resume,ready,ClauseScan.cost,paid_append,readyOutput]

def guardBranch {g : GrammarRule} (p : Program) (ordinal : Nat)
    (guard : PrivateCalls.Compile.Guard g) (arm : PrivateCalls.Compile.GuardArm)
    (holds : Bool) (prefix_ : Prefix) : ClauseScan :=
  match arm with
  | .cut =>
    .emit [.tick] (if holds then visit p ordinal prefix_ guard.visit none else .done [])
  | .taken =>
    .emit [.tick] (if holds then
      visit p ordinal prefix_ guard.visit
        (some fun entered => resume p entered (guard.visit.index+1) guard.last)
    else .done [])
  | .skipped =>
    if guard.last then
      -- The ready check has its inputs before the head call and can
      -- preempt it in the emitted clause.
      match readiness p prefix_.frame with
      | .error reason => .fail reason
      | .ok (work,ready) =>
        .done (work ++ (if ready then .tick :: (if holds then [] else [readyOutput prefix_]) else []))
    else
      .emit [.tick] (if holds then .done [] else resume p prefix_ (guard.visit.index+1) false)

private theorem guardBranch_stable {g : GrammarRule} (p : Program) (menus : Menus)
    (ordinal : Nat) (guard : PrivateCalls.Compile.Guard g)
    (arm : PrivateCalls.Compile.GuardArm) (holds : Bool) :
    StablePrefix p menus (guardBranch p ordinal guard arm holds) := by
  have zero : StablePrefix p menus (fun _ => .done []) := ⟨fun _ => trivial,fun _ _ _ => rfl⟩
  have cut := visit_stable p menus ordinal guard.visit (resumeWith := none) (by simp)
  have taken := visit_stable p menus ordinal guard.visit (resumeWith :=
    some (fun entered => resume p entered (guard.visit.index+1) guard.last)) (by
      intro body same
      cases same
      exact resume_stable p menus _ _)
  cases arm
  · cases holds
    · exact zero.emit (fun _ => [.tick])
    · exact cut.emit (fun _ => [.tick])
  · cases holds
    · exact zero.emit (fun _ => [.tick])
    · exact taken.emit (fun _ => [.tick])
  · by_cases last : guard.last = true
    · constructor
      · intro prefix_
        cases ready : readiness p prefix_.frame with
        | error reason => simp [guardBranch,last,ready,ClauseScan.receiptIndependent]
        | ok parts => obtain ⟨work,value⟩ := parts; simp [guardBranch,last,ready,ClauseScan.receiptIndependent]
      · rintro ⟨frame,a⟩ ⟨other,b⟩ same
        change frame = other at same
        subst other
        cases ready : readiness p frame with
        | error reason => simp [guardBranch,last,ready]
        | ok parts =>
          obtain ⟨work,value⟩ := parts
          cases holds <;> cases value <;>
            simp [guardBranch,last,ready,ClauseScan.cost,readyOutput,paid,Prefix.finish,Action.workBound]
    · cases holds
      · change StablePrefix p menus (fun prefix_ => guardBranch p ordinal guard .skipped false prefix_)
        simpa [guardBranch,last] using (resume_stable p menus (guard.visit.index+1) false).emit
          (fun _ => [.tick])
      · change StablePrefix p menus (fun prefix_ => guardBranch p ordinal guard .skipped true prefix_)
        simpa [guardBranch,last] using zero.emit (fun _ => [.tick])

def finish {g : GrammarRule} (p : Program) (ordinal : Nat) (tail : PrivateCalls.Compile.BodyEnd g)
    (prefix_ : Prefix) : ClauseScan :=
  let frame := prefix_.frame
  match tail with
  | .value => resume p prefix_ 0 true
  | .visitCut site =>
    visit p ordinal prefix_ site none
  | .rootCut =>
    if frame.fuel != 0 then .done [] else
      .read (.root frame.depth frame.subject)
        (fun _ => .done [prefix_.finish ⟨frame.subject,.empty,frame.fuel,true⟩])
  | .rootHit =>
    .emit [.tick] (if frame.fuel == 0 then .done [] else
      .read (.root frame.depth frame.subject) fun (value,proof) =>
        .read (.eval {frame with fuel := frame.fuel - 1, subject := value, suffix := 0}) fun out =>
          .done [prefix_.finish {out with receipt := .root proof out.receipt}])
  | .rootMiss next last =>
    let empty := (p.interface.roots frame.subject).isEmpty
    .emit [.probe frame.depth frame.subject empty] (if empty then resume p prefix_ next last else .done [])
  | .guarded guard arm =>
    let probe := (g.params.get guard.probe.index).bodyName
    match p.interface.locate frame.subject probe with
    | none => .fail "planned guard has no operand"
    | some found =>
      guardBranch p ordinal guard arm (p.interface.hasHead found.child guard.head == guard.positive) prefix_

private theorem finish_stable {g : GrammarRule} (p : Program) (menus : Menus) (ordinal : Nat)
    (tail : PrivateCalls.Compile.BodyEnd g) : StablePrefix p menus (finish p ordinal tail) := by
  cases tail with
  | value => exact resume_stable p menus 0 true
  | visitCut site => exact visit_stable p menus ordinal site (by simp)
  | rootCut =>
    constructor
    · intro prefix_
      by_cases zero : prefix_.frame.fuel = 0 <;>
        simp [finish,zero,ClauseScan.receiptIndependent,ClauseScan.cost]
    · rintro ⟨frame,a⟩ ⟨other,b⟩ same
      change frame = other at same
      subst other
      by_cases zero : frame.fuel = 0 <;> simp [finish,zero,ClauseScan.cost]
  | rootHit =>
    constructor
    · intro prefix_
      by_cases zero : prefix_.frame.fuel = 0 <;>
        simp [finish,zero,ClauseScan.receiptIndependent,ClauseScan.cost,Question.key,Question.payload]
    · rintro ⟨frame,a⟩ ⟨other,b⟩ same
      change frame = other at same
      subst other
      by_cases zero : frame.fuel = 0 <;> simp [finish,zero,ClauseScan.cost]
  | rootMiss next last =>
    have resumed := resume_stable p menus next last
    constructor
    · intro prefix_
      by_cases empty : (p.interface.roots prefix_.frame.subject).isEmpty = true
      · simpa [finish,empty,ClauseScan.receiptIndependent] using resumed.replies prefix_
      · simp [finish,empty,ClauseScan.receiptIndependent]
    · rintro ⟨frame,a⟩ ⟨other,b⟩ same
      change frame = other at same
      subst other
      by_cases empty : (p.interface.roots frame.subject).isEmpty = true
      · simp only [finish,empty,ite_true,ClauseScan.cost]
        rw [resumed.sameFrame ⟨frame,a⟩ ⟨frame,b⟩ rfl]
      · simp [finish,empty]
  | guarded guard arm =>
    constructor
    · intro prefix_
      cases found : p.interface.locate prefix_.frame.subject (g.params.get guard.probe.index).bodyName with
      | none => simp only [finish,found,ClauseScan.receiptIndependent]
      | some place =>
        simpa only [finish,found] using
          (guardBranch_stable p menus ordinal guard arm
            (p.interface.hasHead place.child guard.head == guard.positive)).replies prefix_
    · rintro ⟨frame,a⟩ ⟨other,b⟩ same
      change frame = other at same
      subst other
      cases found : p.interface.locate frame.subject (g.params.get guard.probe.index).bodyName with
      | none => simp only [finish,found]
      | some place =>
        simp only [finish,found]
        exact (guardBranch_stable p menus ordinal guard arm
          (p.interface.hasHead place.child guard.head == guard.positive)).sameFrame _ _ rfl

def scanPrefix {g : GrammarRule} (p : Program) (ordinal : Nat)
    (tail : PrivateCalls.Compile.BodyEnd g) : List (Visit g) → Prefix → ClauseScan
  | [],prefix_ => finish p ordinal tail prefix_
  | first :: rest,prefix_ =>
    visit p ordinal prefix_ first (some (scanPrefix p ordinal tail rest))

private theorem scanPrefix_stable {g : GrammarRule} (p : Program) (menus : Menus) (ordinal : Nat)
    (tail : PrivateCalls.Compile.BodyEnd g) (visits : List (Visit g)) :
    StablePrefix p menus (scanPrefix p ordinal tail visits) := by
  induction visits with
  | nil => exact finish_stable p menus ordinal tail
  | cons first rest stable =>
    apply visit_stable
    intro body same
    cases same
    exact stable

def plan {g : GrammarRule} (p : Program) (ordinal : Nat) (body : BodyPlan g)
    (frame : Frame) : ClauseScan :=
  scanPrefix p ordinal body.finish body.visits ⟨frame,[]⟩

def clauses (p : Program) (frame : Frame) : Except String (List ClauseScan) :=
  match frame.subject with
  | .apply head _ => do
    let some (constructor,ordinal) := p.presentation.terms.zipIdx.find? (fun row => row.1.label == head)
      | throw "unknown caller constructor"
    let plans ← meteredPlans p frame.mode constructor
    return (plans.filter (·.start == frame.suffix)).map (fun body => plan p ordinal body frame)
  | .bvar _ | .fvar _ =>
    if PrivateCalls.Queries.Ordered.CallerReadback.variableReturn p frame then
      pure [.done [.publish ⟨frame.subject,.empty,frame.fuel,false⟩]]
    else pure []
  | _ => throw "unqualified caller input for a clause scan"

def scan (context : Context) (frame : Frame) : Except String (List Action) := do
  let scripts ← clauses context.program frame
  let actions ← scripts.mapM (ClauseScan.run context)
  return .tick :: actions.flatten

def Context.retainsRead (context : Context) : Action → Prop
  | .eval frame ids => context.ids (.eval frame) = .ok ids
  | .guest depth subject ids => context.ids (.root depth subject) = .ok ids
  | _ => True

@[no_expose] instance (context : Context) (action : Action) : Decidable (context.retainsRead action) := by
  cases action <;> unfold Context.retainsRead <;> infer_instance

private theorem Context.retainsRead_ids {context : Context} (question : Question) (ids : List Nat)
    (same : context.retainsRead (question.action ids)) : context.ids question = .ok ids := by
  cases question <;> exact same

private theorem reuseMap {A B : Type} {before after : A → Except String B} {inputs : List A} {rows : List B}
    (ran : inputs.mapM before = .ok rows)
    (same : ∀ input row, before input = .ok row → row ∈ rows → after input = .ok row) :
    inputs.mapM after = .ok rows := by
  have pair := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ ran
  clear ran
  induction pair with
  | nil => rfl
  | @cons input row inputs rows head paired ih =>
    have restarted := same input row head List.mem_cons_self
    have later := ih fun i result completed present => same i result completed (List.mem_cons_of_mem _ present)
    simp only [List.mapM_cons,restarted,bind,Except.bind,later,pure,Except.pure]

private theorem ClauseScan.retained {context : Context} (snapshot : Snapshot) (code : ClauseScan)
    {actions : List Action} (ran : code.run context = .ok actions)
    (same : ∀ action ∈ actions, ({context with snapshot} : Context).retainsRead action) :
    code.run {context with snapshot} = .ok actions := by
  induction code generalizing actions with
  | done expected => exact ran
  | fail why => cases ran
  | emit before next ih =>
    cases later : next.run context with
    | error why => simp only [ClauseScan.run,later,bind,Except.bind] at ran; cases ran
    | ok rest =>
      have continued := ih later (fun action present => same action (by
        have exactTrace : before ++ rest = actions := by
          simpa only [ClauseScan.run,later,bind,Except.bind,pure,Except.pure,Except.ok.injEq] using ran
        rw [← exactTrace]
        exact List.mem_append_right _ present))
      simpa only [ClauseScan.run,continued,later,bind,Except.bind,pure,Except.pure] using ran
  | read question body ih =>
    let act := fun out : question.Payload => do return Action.tick :: (← (body out).run context)
    let resumed := fun out : question.Payload => do
      return Action.tick :: (← (body out).run {context with snapshot})
    cases keys : context.ids question with
    | error why => simp only [ClauseScan.run,keys,bind,Except.bind] at ran; cases ran
    | ok ids =>
      cases rows : ids.mapM (fun id => context.decode question id >>= act) with
      | error why =>
        simp only [ClauseScan.run,keys,bind,Except.bind] at ran
        change (ids.mapM (fun id => context.decode question id >>= act) >>= _) = .ok actions at ran
        rw [rows] at ran
        cases ran
      | ok branches =>
        obtain rfl : question.action ids :: branches.flatten = actions := by
          simp only [ClauseScan.run,keys,bind,Except.bind] at ran
          change (ids.mapM (fun id => context.decode question id >>= act) >>= _) = .ok actions at ran
          rw [rows] at ran
          exact Except.ok.inj ran
        have retainedIds := Context.retainsRead_ids question ids (same _ List.mem_cons_self)
        have exactBranches : ids.mapM (fun id => context.decode question id >>= resumed) = .ok branches := by
          apply reuseMap rows
          intro id branch used present
          cases decoded : context.decode question id with
          | error why => simp only [decoded,bind,Except.bind] at used; cases used
          | ok value =>
            cases branchRan : (body value).run context with
            | error why => simp only [decoded,act,branchRan,bind,Except.bind] at used; cases used
            | ok tail =>
              obtain rfl : .tick :: tail = branch := by
                simpa only [decoded,act,branchRan,bind,Except.bind,pure,Except.pure,Except.ok.injEq] using used
              have reused := ih value branchRan (fun action inTail =>
                same action (List.mem_cons_of_mem _ (List.mem_flatten.mpr
                  ⟨_,present,List.mem_cons_of_mem _ inTail⟩)))
              simp only [resumed,reused,bind,Except.bind,pure,Except.pure]
        simp only [ClauseScan.run,retainedIds,bind,Except.bind]
        change (ids.mapM (fun id => context.decode question id >>= resumed) >>= _) = .ok _
        rw [exactBranches]
        rfl

/-- A completed clause scan is unchanged when every reply list it read
is retained. Other slots can grow without repeating the scan. -/
theorem scan_retained {context : Context} (snapshot : Snapshot) {frame : Frame} {trace : List Action}
    (ran : scan context frame = .ok trace)
    (same : ∀ action ∈ trace, ({context with snapshot} : Context).retainsRead action) :
    scan {context with snapshot} frame = .ok trace := by
  cases built : clauses context.program frame with
  | error why => simp only [scan,built,bind,Except.bind] at ran; cases ran
  | ok scripts =>
    cases runs : scripts.mapM (ClauseScan.run context) with
    | error why => simp only [scan,built,runs,bind,Except.bind] at ran; cases ran
    | ok rows =>
      obtain rfl : .tick :: rows.flatten = trace := by
        simpa only [scan,built,runs,bind,Except.bind,pure,Except.pure,Except.ok.injEq] using ran
      have transferred : scripts.mapM (ClauseScan.run {context with snapshot}) = .ok rows := by
        exact reuseMap runs (fun code emitted started present => code.retained snapshot started
          (fun action inside => same action (List.mem_cons_of_mem _
            (List.mem_flatten.mpr ⟨emitted,present,inside⟩))))
      simp only [scan,built,transferred,bind,Except.bind,pure,Except.pure]

private theorem clauses_stable (p : Program) (menus : Menus) {frame : Frame}
    {scripts : List ClauseScan} (constructed : clauses p frame = .ok scripts) :
    ∀ script ∈ scripts, script.receiptIndependent p menus := by
  intro script included
  cases subject : frame.subject with
  | apply head args =>
    cases found : p.presentation.terms.zipIdx.find? (fun row => row.1.label == head) with
    | none => simp only [clauses,subject,found] at constructed; cases constructed
    | some row =>
      obtain ⟨ctor,ordinal⟩ := row
      cases plans : meteredPlans p frame.mode ctor with
      | error why =>
        simp only [clauses,subject,found,plans,bind,Except.bind] at constructed
        cases constructed
      | ok bodies =>
        have same : ((bodies.filter (·.start == frame.suffix)).map fun body => plan p ordinal body frame) =
            scripts := by
          simpa only [clauses,subject,found,plans,bind,Except.bind,pure,Except.pure,Except.ok.injEq] using constructed
        subst scripts
        obtain ⟨body,_,rfl⟩ := List.mem_map.mp included
        exact (scanPrefix_stable p menus ordinal body.finish body.visits).replies ⟨frame,[]⟩
  | bvar _ | fvar _ =>
    by_cases returns : PrivateCalls.Queries.Ordered.CallerReadback.variableReturn p frame = true
    · obtain rfl : [.done [.publish ⟨frame.subject,.empty,frame.fuel,false⟩]] = scripts := by
        simpa only [clauses,subject,returns,ite_true,pure,Except.pure,Except.ok.injEq] using constructed
      obtain rfl := List.mem_singleton.mp included
      trivial
    · obtain rfl : [] = scripts := by
        simpa only [clauses,subject,ite_eq_right returns,pure,Except.pure,Except.ok.injEq] using constructed
      cases included
  | _ =>
    simp only [clauses,subject] at constructed
    cases constructed

private theorem script_work_le (context : Context) (menus : Menus) {scripts : List ClauseScan}
    {rows : List (List Action)}
    (paired : List.Forall₂ (fun script emitted => script.run context = .ok emitted) scripts rows)
    (stable : ∀ script ∈ scripts, script.receiptIndependent context.program menus)
    (covered : ∀ action ∈ rows.flatten, context.coversAction menus action) :
    paid context.program rows.flatten ≤ (scripts.map (ClauseScan.cost context.program menus)).sum := by
  induction paired with
  | nil => exact Nat.le_refl _
  | @cons script emitted scripts rows read paired ih =>
    have head := script.work_le context menus (stable script List.mem_cons_self) read
      (fun a h => covered a (List.mem_append_left _ h))
    have rest := ih (fun s h => stable s (List.mem_cons_of_mem _ h))
      (fun a h => covered a (List.mem_append_right _ h))
    rw [List.flatten_cons,paid_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add head rest

@[noinline] def sourceCallerReplies (p : Program) (frame : Frame) : List Reply :=
  let full := EvaluationLocalMeteredCalls.enumerate p.interface sizeOf
    (EvaluationLocalWords.Readback.field_smaller p) frame.fuel frame.mode frame.subject (frame.word p)
  full.replies.filterMap (PrivateCalls.Queries.Ordered.GuestDepth.project p frame.fuel)

def sourceGuestReplies (p : Program) (subject : Pattern) : List (Pattern × Pattern) :=
  (p.interface.roots subject).filterMap (PrivateCalls.Queries.Ordered.GuestDepth.rootReplyKey p)

def sourceMenus (p : Program) : Menus
  | .eval frame => sourceCallerReplies p frame
  | .root _ subject => sourceGuestReplies p subject

/-- Bound the work of the caller's clauses using the
    source reply menus and source caps of its isolated root probes. -/
def sourceWorkBound (p : Program) (frame : Frame) : Except String Nat := do
  let scripts ← clauses p frame
  return 1 + (scripts.map (ClauseScan.cost p (sourceMenus p))).sum

theorem scan_work_le (context : Context) {frame : Frame} {trace : List Action}
    (planned : scan context frame = .ok trace)
    (covered : ∀ action ∈ trace, context.coversAction (sourceMenus context.program) action) :
    ∃ bound, sourceWorkBound context.program frame = .ok bound ∧ paid context.program trace ≤ bound := by
  let menus := sourceMenus context.program
  cases constructed : clauses context.program frame with
  | error why => simp only [scan,constructed,bind,Except.bind] at planned; cases planned
  | ok scripts =>
    cases evaluated : scripts.mapM (ClauseScan.run context) with
    | error why => simp only [scan,constructed,evaluated,bind,Except.bind] at planned; cases planned
    | ok rows =>
      obtain rfl : .tick :: rows.flatten = trace := by
        simpa only [scan,constructed,evaluated,bind,Except.bind,pure,Except.pure,Except.ok.injEq] using planned
      have paired := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ evaluated
      have bound := script_work_le context menus paired (clauses_stable _ _ constructed)
        (fun a h => covered a (List.mem_cons_of_mem _ h))
      refine ⟨1 + (scripts.map (ClauseScan.cost context.program menus)).sum,?_,?_⟩
      · simp only [sourceWorkBound,constructed,bind,Except.bind,pure,Except.pure]; rfl
      · exact Nat.add_le_add_left bound 1

def Question.keyDecEq (question : Question) : DecidableEq question.Key :=
  match question with
  | .eval _ => inferInstanceAs (DecidableEq Reply)
  | .root .. => inferInstanceAs (DecidableEq (Pattern × Pattern))

def fits {A : Type} [DecidableEq A] : List A → List A → Bool
  | [],_ => true
  | key :: rest,full => decide (key ∈ full) && fits rest (full.erase key)

theorem fits_sound {A : Type} [DecidableEq A] {used full : List A}
    (admitted : fits used full = true) : used.Subperm full := by
  induction used generalizing full with
  | nil => exact List.nil_subperm
  | cons key rest ih =>
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at admitted
    obtain ⟨middle,order,included⟩ := ih admitted.2
    have withKey : (key :: rest).Subperm (key :: full.erase key) :=
      ⟨key :: middle,order.cons key,included.cons_cons key⟩
    exact withKey.trans (List.perm_cons_erase admitted.1).symm.subperm

def checkReplyOccurrences {A : Type} [DecidableEq A] (observed source : List A) :
    Except String (PLift (observed.Subperm source)) :=
  if covered : fits observed source = true then .ok ⟨fits_sound covered⟩
  else .error "native reply multiplicity exceeds the source menu"

def Context.checkRead (context : Context) (menus : Menus) (question : Question) (ids : List Nat) :
    Except String (PLift (context.covers menus question ids)) := do
  letI : DecidableEq question.Key := question.keyDecEq
  match read : ids.mapM (context.decode question) with
  | .error why => throw why
  | .ok payloads => do
    let covered ← (checkReplyOccurrences (payloads.map question.key) (menus question)).mapError
      fun _ => "caller read uses more copies of a reply than the source menu"
    return ⟨fun others found => by
      obtain rfl : payloads = others := Except.ok.inj (read.symm.trans found)
      exact covered.down⟩

def Context.checkAction (context : Context) (menus : Menus) :
    (action : Action) → Except String (PLift (context.coversAction menus action))
  | .eval frame ids => context.checkRead menus (.eval frame) ids
  | .guest depth subject ids => context.checkRead menus (.root depth subject) ids
  | .tick | .probe .. | .publish _ => pure ⟨trivial⟩

def Context.checkActions (context : Context) (menus : Menus) :
    (actions : List Action) → Except String (PLift (∀ a ∈ actions, context.coversAction menus a))
  | [] => pure ⟨fun _ h => by cases h⟩
  | head :: rest => do
    let first ← context.checkAction menus head
    let later ← context.checkActions menus rest
    return ⟨fun a h => by
      rcases List.mem_cons.mp h with rfl | inRest
      · exact first.down
      · exact later.down a inRest⟩

structure WorkCertificate (p : Program) (frame : Frame) (script : List Action) where
  bound : Nat
  source : sourceWorkBound p frame = .ok bound
  work_le : (script.map (Action.workBound p)).sum ≤ bound

/-- Every reply in the observed reads must spend an occurrence from the
    corresponding source menu. Complete and partial scans can then use
    the same budget computed from the caller alone. -/
def certifySourceWork (context : Context) {frame : Frame} {trace : List Action}
    (scanned : scan context frame = .ok trace) : Except String (WorkCertificate context.program frame trace) := do
  let covered ← context.checkActions (sourceMenus context.program) trace
  match source : sourceWorkBound context.program frame with
  | .error why => throw why
  | .ok bound =>
    have work_le : paid context.program trace ≤ bound := by
      obtain ⟨_,expected,work⟩ := scan_work_le context scanned covered.down
      obtain rfl := Except.ok.inj (source.symm.trans expected)
      exact work
    return ⟨bound,source,work_le⟩

/-- Answers are a set of interned tuples. Suppress the publication event
for an answer that is already in the table or was yielded by an earlier
clause in this activation. The scans that tried it keep their work. -/
def visiblePublications (before : List Output) : List Action → List Action
  | [] => []
  | .publish output :: rest =>
    if output ∈ before then visiblePublications before rest
    else .publish output :: visiblePublications (output :: before) rest
  | action :: rest => action :: visiblePublications before rest

theorem visibleWeight (weight : Action → Nat) (free : ∀ output, weight (.publish output) = 0)
    (before : List Output) (actions : List Action) :
    ((visiblePublications before actions).map weight).sum = (actions.map weight).sum := by
  induction actions generalizing before with
  | nil => rfl
  | cons action rest ih =>
    cases action <;> simp [visiblePublications,free,ih]
    split <;> simp [free,ih]

theorem visibleWork (before : List Output) (actions : List Action) :
    ((visiblePublications before actions).map Action.callerWork).sum = (actions.map Action.callerWork).sum :=
  visibleWeight _ (fun _ => rfl) before actions

theorem publicationMem (before : List Output) (actions : List Action) (output : Output) :
    output ∈ before ∨ .publish output ∈ actions ↔
      output ∈ before ∨ .publish output ∈ visiblePublications before actions := by
  induction actions generalizing before with
  | nil => rfl
  | cons action rest ih =>
    cases action <;> simp [visiblePublications,ih]
    case publish value =>
      by_cases seen : value ∈ before
      · simp only [seen, ↓reduceIte]
        rw [← ih before]
        constructor
        · rintro (earlier | rfl | requested)
          · exact Or.inl earlier
          · exact Or.inl seen
          · exact Or.inr requested
        · rintro (earlier | requested)
          · exact Or.inl earlier
          · exact Or.inr (Or.inr requested)
      · simpa [seen,or_assoc,or_left_comm,or_comm] using ih (value :: before)

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.CallerPlan
