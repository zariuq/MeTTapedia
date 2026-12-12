module

public import Mettapedia.Tools.Formats.GSLT.OrderedReplyReport
import Batteries.Tactic.OpenPrivate
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Ordered.GuestDepth
public import Mettapedia.GSLT.Control.FairOccurrenceKeys
public import Mettapedia.GSLT.LanguageDef.LabeledTreeOrder
import all Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Ordered.GuestDepth

/-! # Checking ordered publication from a complete guest depth

The source observations are complete returns of the authored strategy.
A checkpoint supplies the entire last completed depth before the native
observer sorts or takes a quota. Its answers are checked against the
source returns and only then put in source order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.Publication

open Mettapedia.Tools.Formats.GSLT

open Lean (Json)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.LocalStrategy (Config Path)
open Control.LocalStrategy.Budget (answer_iff)
open Control.AuthoredEvaluation (AnswerDemand AnswerResult)
open Control.FairOccurrenceEnumeration (Status)
open EvaluationLocalWords (Program)
open PrivateCalls.Queries.Ordered.GuestDepth (Answer Reply Packet answerKey answerKey_length project_answer projected_answer)
open LanguageDef.LabeledTreeOrder (LabeledTree)

/-- Source returns observed by answer queries. The path is independent of
the physical budget, memo tables and native discovery order. -/
def Returns (p : Program) (mode : String) (start : Pattern) (answer : Answer) : Prop :=
  ∃ (history : List Witness) (value : Pattern),
    Path p.interface (.search (.eval (kind := mode) start .nil)) history (.search (.ret value .nil)) ∧
      answerKey p history value = some answer

protected def doneAnswers (packet : Packet) : List Answer :=
  packet.replies.filterMap fun reply => if reply.pending then none else some reply.answer
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.Publication (doneAnswers)

protected theorem done_iff {p depth mode start limit} (checked : PrivateCalls.Queries.Ordered.GuestDepth.Checked p depth mode start limit)
    (closed : checked.packet.closed = true) (answer : Answer) :
    answer ∈ doneAnswers checked.packet ↔ Returns p mode start answer ∧ answer.1.length ≤ depth := by
  rw [doneAnswers, List.mem_filterMap]
  constructor
  · rintro ⟨reply,present,read⟩
    cases done_ : reply.pending with
    | true => simp [done_] at read
    | false =>
      have same : reply.answer = answer := by simpa [done_] using read
      subst answer
      obtain ⟨outcome,ran,written⟩ := checked.sound reply present
      obtain ⟨value,result,key⟩ := projected_answer written done_
      rw [result] at ran
      have reached := (answer_iff ..).mp ran
      exact ⟨⟨outcome.1,value,reached.1,key⟩, by rw [answerKey_length key]; exact reached.2⟩
  · rintro ⟨⟨history,value,path,key⟩,within⟩
    have ran := (answer_iff depth _ history value).mpr ⟨path, by rwa [answerKey_length key] at within⟩
    let reply : Reply := ⟨answer.2,answer.1,depth - history.length,false⟩
    exact ⟨reply,checked.complete closed reply ⟨(history,.answer value),ran,project_answer key⟩,
      by simp [reply,Reply.answer]⟩
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.Publication (done_iff)

/-- Rule ordinals compare numerically. A rule compares its premise
count and then its premise keys in port order. Beta has one ordinal. -/
protected def proofOrderKey (proof : Pattern) : Option LabeledTree := do
  match proof with
  | .apply "PcBeta" [_,_] => return .node 0 []
  | .apply label children =>
    let ordinal ← TermGraph.taggedOrdinal "PcProof" label
    let premises ← children.attach.mapM fun child => Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.Publication.proofOrderKey child.val
    return .node ordinal (.node children.length [] :: premises)
  | _ => none
termination_by sizeOf proof
decreasing_by
  have smaller := List.sizeOf_lt_of_mem child.property
  simp_wf
  omega
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.Publication (proofOrderKey)

def orderKey (answer : Answer) : Option LabeledTree :=
  (answer.1.mapM proofOrderKey).map (.node answer.1.length)

/-- Shortlex in chronological proof keys, using the number of guest
contractions as the leading key. -/
def Precedes (left right : Answer) : Prop :=
  match orderKey left, orderKey right with
  | some a, some b => a < b
  | _, _ => False

@[no_expose] instance : DecidableRel Precedes := by
  intro a b
  unfold Precedes
  split <;> infer_instance

private theorem precedes_irrefl (a : Answer) : ¬ Precedes a a := by
  cases key : orderKey a <;> simp [Precedes,key]

private theorem precedes_asymm {a b : Answer} (ab : Precedes a b) (ba : Precedes b a) : False := by
  cases aKey : orderKey a <;> cases bKey : orderKey b <;> simp [Precedes,aKey,bKey] at ab ba
  exact lt_asymm ab ba

private def rootLabel : LabeledTree → Nat
  | .node label _ => label

private theorem rootLabel_mono {a b : LabeledTree} (before : a < b) : rootLabel a ≤ rootLabel b := by
  cases before with
  | label lower => exact lower.le
  | children => exact le_rfl

private theorem depth_le {a b : Answer} (before : Precedes a b) : a.1.length ≤ b.1.length := by
  cases aKey : orderKey a with
  | none => simp [Precedes,aKey] at before
  | some aTree =>
    cases bKey : orderKey b with
    | none => simp [Precedes,aKey,bKey] at before
    | some bTree =>
      obtain ⟨left,_,rfl⟩ := Option.map_eq_some_iff.mp aKey
      obtain ⟨right,_,rfl⟩ := Option.map_eq_some_iff.mp bKey
      simp only [Precedes,aKey,bKey] at before
      exact rootLabel_mono before

abbrev Longer (p : Program) (mode : String) (start : Pattern) (depth : Nat) :=
  ∃ (history : List Witness) (target : Config Pattern String String Witness mode),
    depth < history.length ∧ Path p.interface (.search (.eval (kind := mode) start .nil)) history target

structure Prefix (p : Program) (mode : String) (start : Pattern) (depth : Nat) where
  answers : List Answer
  more : Bool
  ordered : answers.Pairwise Precedes
  exact : ∀ answer, answer ∈ answers ↔ Returns p mode start answer ∧ answer.1.length ≤ depth
  more_iff : more = true ↔ Longer p mode start depth

def Prefix.status {p mode start depth} (prefix_ : Prefix p mode start depth) : Status :=
  if prefix_.more then .pending else .complete

protected def attachKey (answer : Answer) : Option (LabeledTree × Answer) :=
  (orderKey answer).map (·, answer)
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.Publication (attachKey)

private theorem keyed_projection {answers : List Answer} {keys : List (LabeledTree × Answer)}
    (encoded : answers.mapM attachKey = some keys) : keys.map Prod.snd = answers := by
  rw [Mettapedia.Data.List.option_mapM_iff_forall₂] at encoded
  induction encoded with
  | nil => rfl
  | cons head _ ih =>
    obtain ⟨key,_,rfl⟩ := Option.map_eq_some_iff.mp head
    simp [ih]

structure OrderedAnswers (submitted : List Answer) where
  answers : List Answer
  ordered : answers.Pairwise Precedes
  permuted : answers.Perm submitted

def orderAnswers (answers : List Answer) : Except String (OrderedAnswers answers) := do
  match encoded : answers.mapM attachKey with
  | none => throw "private answer has no chronological proof key"
  | some keys =>
    let sorted := (Core.KeyOrder.ordered Prod.fst keys).map Prod.snd
    if ordered : sorted.Pairwise Precedes then
      have perm : sorted.Perm answers := by
        simpa only [sorted,keyed_projection encoded] using (Core.KeyOrder.ordered_perm Prod.fst keys).map Prod.snd
      return ⟨sorted,ordered,perm⟩
    else throw "private answer order keys must distinguish every returned occurrence"

def completePrefix {p depth mode start limit} (checked : PrivateCalls.Queries.Ordered.GuestDepth.Checked p depth mode start limit)
    (closed : checked.packet.closed = true) : Except String (Prefix p mode start depth) := do
  let ordered ← orderAnswers (doneAnswers checked.packet)
  return ⟨ordered.answers,checked.packet.replies.any (·.pending),ordered.ordered,
    fun answer => ordered.permuted.mem_iff.trans (done_iff checked closed answer),
    by simpa only [List.any_eq_true] using checked.guest_cut_iff closed⟩

private theorem order_unique {left right : List Answer} (l : left.Pairwise Precedes) (r : right.Pairwise Precedes)
    (same : ∀ a, a ∈ left ↔ a ∈ right) : left = right := by
  have unique {rows : List Answer} (order : rows.Pairwise Precedes) : rows.Nodup := by
    apply order.imp
    intro a b before equal
    subst b
    exact precedes_irrefl a before
  have perm := (List.perm_ext_iff_of_nodup (unique l) (unique r)).mpr same
  apply List.Perm.eq_of_pairwise _ l r perm
  intro _ _ _ _ ab ba
  exact False.elim (precedes_asymm ab ba)

private theorem filter_prefix (rows : List Answer) (depth : Nat)
    (ordered : rows.Pairwise fun a b => a.1.length ≤ b.1.length) :
    rows.filter (fun a => decide (a.1.length ≤ depth)) <+: rows := by
  induction rows with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨bounds,sorted⟩ := List.pairwise_cons.mp ordered
    by_cases fits : a.1.length ≤ depth
    · obtain ⟨tail,extension⟩ := ih sorted
      exact ⟨tail,by simp [fits,extension]⟩
    · have noneFit : rest.filter (fun b => decide (b.1.length ≤ depth)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b present allowed
        exact fits ((bounds b present).trans (of_decide_eq_true allowed))
      simp [fits,noneFit]

/-- Completion at a deeper guest allowance may append occurrences but
cannot change the published order before the earlier allowance. -/
theorem Prefix.extends {p mode start low high} (early : Prefix p mode start low) (late : Prefix p mode start high)
    (depths : low ≤ high) : early.answers <+: late.answers := by
  let fits : Answer → Bool := fun a => decide (a.1.length ≤ low)
  have same : early.answers = late.answers.filter fits := by
    apply order_unique early.ordered (late.ordered.filter fits)
    intro a
    rw [early.exact, List.mem_filter, late.exact]
    simp only [fits,decide_eq_true_eq]
    exact ⟨fun h => ⟨⟨h.1,h.2.trans depths⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
  rw [same]
  exact filter_prefix late.answers low (late.ordered.imp depth_le)

theorem Prefix.quota_stays {p mode start low high} (early : Prefix p mode start low) (late : Prefix p mode start high)
    (depths : low ≤ high) (quota : Nat) (enough : quota ≤ early.answers.length) :
    (AnswerDemand.take quota).observe late.answers late.status =
      (AnswerDemand.take quota).observe early.answers early.status := by
  obtain ⟨tail,extension⟩ := early.extends late depths
  rw [← extension]
  have enoughLater : quota ≤ (early.answers ++ tail).length := by simp; omega
  simp only [AnswerDemand.observe,ite_eq_left enough,ite_eq_left enoughLater,List.take_append_of_le_length enough]

/-- Every source answer is present when the completed search has no
remaining guest path beyond the checked depth. -/
theorem Prefix.all_answers {p mode start depth} (prefix_ : Prefix p mode start depth)
    (closed : prefix_.status = .complete) (answer : Answer) :
    answer ∈ prefix_.answers ↔ Returns p mode start answer := by
  rw [prefix_.exact]
  refine ⟨And.left,fun found => ⟨found,?_⟩⟩
  obtain ⟨history,value,path,key⟩ := found
  rw [answerKey_length key]
  by_contra later
  have cut := prefix_.more_iff.mpr ⟨history,_,Nat.lt_of_not_ge later,path⟩
  simp [Prefix.status,cut] at closed

abbrev Checkpoint (p : Program) (mode : String) (start : Pattern) := Σ depth, Prefix p mode start depth

def nextDepth {p mode start} (last : Option (Checkpoint p mode start)) : Nat :=
  last.elim 0 (fun saved => saved.1 + 1)

def expected {p mode start} (last : Option (Checkpoint p mode start)) (demand : AnswerDemand) : AnswerResult Answer :=
  match last with
  | none => demand.observe [] .pending
  | some ⟨_,prefix_⟩ => demand.observe prefix_.answers prefix_.status

structure Checked (p : Program) (mode : String) (start : Pattern) (demand : AnswerDemand) (limit : Nat) where
  work : Nat
  within : work ≤ limit
  checkpoint : Option (Checkpoint p mode start)
  interrupted : Option {wave : PrivateCalls.Queries.Ordered.GuestDepth.Checked p (nextDepth checkpoint) mode start limit //
    wave.packet.closed = false}
  report : AnswerResult Answer
  exact : report = expected checkpoint demand
  pending_interrupted : report.status = .pending → 0 < limit →
    nextDepth checkpoint < guestDepthCount → interrupted.isSome = true

theorem Checked.exhausted_all {p mode start limit} (checked : Checked p mode start .all limit)
    (exhausted : checked.report.status = .exhausted) (answer : Answer) :
    answer ∈ checked.report.answers ↔ Returns p mode start answer := by
  rw [checked.exact] at exhausted ⊢
  cases saved : checked.checkpoint with
  | none =>
    rw [saved] at exhausted
    cases exhausted
  | some checkpoint =>
    obtain ⟨depth,prefix_⟩ := checkpoint
    cases more : prefix_.more with
    | true =>
      simp [saved,expected,AnswerDemand.observe,Prefix.status,more] at exhausted
      cases exhausted
    | false =>
      simpa [saved,expected,AnswerDemand.observe] using
        prefix_.all_answers (by simp [Prefix.status,more]) answer

theorem Checked.all_sound {p mode start limit} (checked : Checked p mode start .all limit)
    {answer : Answer} (present : answer ∈ checked.report.answers) : Returns p mode start answer := by
  rw [checked.exact] at present
  cases saved : checked.checkpoint with
  | none => simp [saved,expected,AnswerDemand.observe] at present
  | some checkpoint =>
    have listed : answer ∈ checkpoint.2.answers := by
      simpa [saved,expected,AnswerDemand.observe] using present
    exact ((checkpoint.2.exact answer).mp listed).1

theorem Checked.all_at_depth {p mode start limit} (checked : Checked p mode start .all limit)
    {answer : Answer} (source : Returns p mode start answer)
    (reached : answer.1.length < nextDepth checked.checkpoint) : answer ∈ checked.report.answers := by
  cases saved : checked.checkpoint with
  | none => simp [saved,nextDepth] at reached
  | some checkpoint =>
    have within : answer.1.length ≤ checkpoint.1 := by
      simpa [saved,nextDepth,Nat.lt_succ_iff] using reached
    have found := (checkpoint.2.exact answer).mpr ⟨source,within⟩
    rw [checked.exact]
    simpa [saved,expected,AnswerDemand.observe] using found

theorem Checked.all_unsatisfied {p mode start limit} (checked : Checked p mode start .all limit) :
    checked.report.status ≠ .satisfied := by
  rw [checked.exact]
  cases saved : checked.checkpoint with
  | none => simp [expected,AnswerDemand.observe,AnswerDemand.finish]
  | some checkpoint =>
    cases more : checkpoint.2.more <;> simp [expected,AnswerDemand.observe,Prefix.status,more,AnswerDemand.finish]

/-- A quota becomes satisfied when enough distinct source answers lie
in the checked horizon. An exhausted prefix already includes every
source answer, even when it closes before that horizon. -/
theorem Checked.take_from_horizon {p mode start limit quota depth}
    (checked : Checked p mode start (.take quota) limit)
    (reached : checked.report.status ≠ .pending ∨ depth < nextDepth checked.checkpoint)
    (answers : List Answer) (distinct : answers.Nodup) (enough : quota ≤ answers.length)
    (source : ∀ answer ∈ answers, Returns p mode start answer ∧ answer.1.length ≤ depth) :
    checked.report.status = .satisfied ∧ checked.report.answers.length = quota := by
  by_cases zero : quota = 0
  · subst quota
    rw [checked.exact]
    cases saved : checked.checkpoint <;> simp [expected,AnswerDemand.observe]
  cases saved : checked.checkpoint with
  | none =>
    have pending : checked.report.status = .pending := by
      rw [checked.exact]
      simp [saved,expected,AnswerDemand.observe,zero,AnswerDemand.finish]
    have beyond := reached.resolve_left (by simp [pending])
    simp [saved,nextDepth] at beyond
  | some checkpoint =>
    obtain ⟨here,prefix_⟩ := checkpoint
    have available : quota ≤ prefix_.answers.length := by
      by_contra short
      have includes : ∀ answer ∈ answers, answer ∈ prefix_.answers := by
        intro answer member
        obtain ⟨returns,within⟩ := source answer member
        cases more : prefix_.more with
        | false =>
          exact (prefix_.all_answers (by simp [Prefix.status,more]) answer).mpr returns
        | true =>
          have pending : checked.report.status = .pending := by
            rw [checked.exact]
            simp [saved,expected,AnswerDemand.observe,short,Prefix.status,more,AnswerDemand.finish]
          have later := reached.resolve_left (by simp [pending])
          have depth_le : depth ≤ here := by
            simpa [saved,nextDepth,Nat.lt_succ_iff] using later
          exact (prefix_.exact answer).mpr ⟨returns,within.trans depth_le⟩
      exact short (enough.trans (distinct.length_le_of_subset includes))
    rw [checked.exact]
    simp [saved,expected,AnswerDemand.observe,available,List.length_take]

def check (p : Program) (mode : String) (start : Pattern) (demand : AnswerDemand) (limit : Nat)
    (observed : Observation) : Except String (Checked p mode start demand limit) := do
  unless (p.catalogue.lookup mode).isSome do throw s!"unknown selected strategy {mode}"
  let work := observed.work
  let published := observed.result
  let status := published.status
  if within : work ≤ limit then
    let last ← match observed.completed with
      | none => do
        let expectedWork := if demand = .take 0 then 0 else limit
        unless work == expectedWork do throw "ordered work count disagrees with an absent checkpoint"
        pure none
      | some completed => do
        let depth := completed.depth
        let completedWork := completed.work
        unless depth < guestDepthCount do throw "completed guest depth lies outside the native representation"
        unless demand != .take 0 && limit > 0 && completedWork ≤ work && (status == .pending || completedWork == work) do
          throw "ordered work count disagrees with the completed checkpoint"
        let packet : Packet := ⟨completed.replies,completedWork,true⟩
        let wave ← PrivateCalls.Queries.Ordered.GuestDepth.verifyPacket p depth mode start work packet
        let prefix_ ← completePrefix wave.val (by rw [wave.property])
        pure (some ⟨depth,prefix_⟩)
    let cut ← match observed.interrupted with
      | none => pure none
      | some interrupted => do
        let depth := interrupted.depth
        unless depth == nextDepth last && depth < guestDepthCount do
          throw "interrupted depth must follow the completed checkpoint"
        unless status == .pending && work == limit && limit > 0 do
          throw "interrupted depth must accompany a native work cut"
        let packet : Packet := ⟨interrupted.replies,work,false⟩
        let wave ← PrivateCalls.Queries.Ordered.GuestDepth.verifyPacket p (nextDepth last) mode start limit packet
        pure (some ⟨wave.val,by rw [wave.property]⟩)
    if exact : published = expected last demand then
      if progress : published.status = .pending → 0 < limit → nextDepth last < guestDepthCount →
          cut.isSome = true then
        return ⟨work,within,last,cut,published,exact,progress⟩
      else throw "ordered work cut is missing its interrupted depth"
    else throw "ordered publication differs from the checked source prefix"
  else throw "ordered private report exceeds its declared native allowance"

def verify (p : Program) (mode : String) (start : Pattern) (demand : AnswerDemand) (limit : Nat) (wire : Json) :
    Except String (Checked p mode start demand limit) := do
  check p mode start demand limit (← readReport p wire)

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.Publication
