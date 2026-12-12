module

public import Mettapedia.GSLT.Control.LocalStrategyMust
public import Mettapedia.GSLT.Compilation.FiniteMustQuery
meta import Mettapedia.GSLT.Compilation.FiniteMustQuery
meta import Mettapedia.GSLT.Control.LocalStrategyMust
meta import Mettapedia.GSLT.Core.PrefixVerdicts

/-! # A finite call table for universal value queries

The table first computes possible returned values. It can close recursive
calls with finitely many values even if their proof histories are unbounded.
Once sealed, the table gives the operands and resumptions owed by each call.
The existing finite all-path decision applies to those obligations.
-/
public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalCallMust

open Control.LocalStrategy (Language Evaluates Offers inspect inspect_iff)
open Control.LocalStrategy.Must
open InevitableObservation (Inevitable)
open PrefixVerdicts (Verdict)

variable {T M F E X : Type} [Fintype X] [DecidableEq X]
variable [DecidableEq T] [DecidableEq M] [DecidableEq F]

abbrev Replies (X : Type) := Finset (X × X)

private def untilFixed {A : Type} [DecidableEq A] (f : A → A) : Nat → A → A
  | 0,state => state
  | n+1,state =>
    let updated := f state
    if updated = state then state else untilFixed f n updated

private theorem untilFixed_eq {A : Type} [DecidableEq A] (f : A → A) (n : Nat) (state : A) :
    untilFixed f n state = f^[n] state := by
  induction n generalizing state with
  | zero => rfl
  | succ n ih =>
    rw [untilFixed,Function.iterate_succ_apply]
    by_cases stopped : f state = state
    · rw [ite_eq_left stopped,stopped]
      exact (Mettapedia.Logic.StableIteration.stable_of_fixed f (n := 0) stopped n (Nat.zero_le n)).symm
    · rw [ite_eq_right stopped,ih]

variable (l : Language T M F E) (read : X → Call T M F)

private def offer (i : X) := inspect l (read i).mode (read i).term (read i).word

private def replyRule (known : Replies X) (i j : X) : Prop :=
  match offer l read i with
  | .value => (read i).term = (read j).term
  | .root c cs => ∃ arm ∈ c :: cs, ∃ next, read next = Call.entry l (read i).mode arm.2 ∧ (next,j) ∈ known
  | .child sub x rest => ∃ child v next,
      read child = Call.entry l sub x.child ∧ (child,v) ∈ known ∧
      read next = ⟨(read i).mode,x.put (read v).term,rest⟩ ∧ (next,j) ∈ known
  | .stuck | .pending => False

private instance (known : Replies X) (i j : X) : Decidable (replyRule l read known i j) := by
  unfold replyRule
  split <;> infer_instance

private def replyRound (known : Replies X) : Replies X := Finset.univ.filter fun p => replyRule l read known p.1 p.2

private theorem mem_round {known : Replies X} {i j : X} :
    (i,j) ∈ replyRound l read known ↔ replyRule l read known i j := by simp [replyRound]

private theorem round_mono : Monotone (replyRound l read) := by
  intro a b grows ij h
  obtain ⟨i,j⟩ := ij
  rw [mem_round] at h ⊢
  cases o : offer l read i <;> simp only [replyRule,o] at h ⊢
  case value => exact h
  case root =>
    obtain ⟨c,offered,next,readNext,replied⟩ := h
    exact ⟨c,offered,next,readNext,grows replied⟩
  case child =>
    obtain ⟨child,v,next,readChild,first,readNext,last⟩ := h
    exact ⟨child,v,next,readChild,grows first,readNext,grows last⟩

def replies : Replies X := untilFixed (replyRound l read) (Fintype.card (X × X)) ∅

private theorem fixed : replyRound l read (replies l read) = replies l read := by
  rw [replies,untilFixed_eq]
  exact Mettapedia.Logic.ASP.Finset.iterate_card_fixed (round_mono l read) Finset.univ (fun _ => Finset.subset_univ _)

private theorem mem_replies {i j : X} :
    (i,j) ∈ replies l read ↔ replyRule l read (replies l read) i j := by
  calc
    _ ↔ (i,j) ∈ replyRound l read (replies l read) := by rw [fixed]
    _ ↔ _ := mem_round l read

theorem replies_sound {i j : X} (found : (i,j) ∈ replies l read) :
    ∃ w, Evaluates l (read i).mode (read i).term (read i).word w (read j).term := by
  suffices each : ∀ n i j, (i,j) ∈ (replyRound l read)^[n] ∅ →
      ∃ w, Evaluates l (read i).mode (read i).term (read i).word w (read j).term from
    each _ i j (by simpa only [replies,untilFixed_eq] using found)
  intro n
  induction n with
  | zero => intro i j h; simp at h
  | succ n ih =>
    intro i j h
    rw [Function.iterate_succ_apply',mem_round] at h
    unfold replyRule at h
    cases o : offer l read i with
    | value =>
      rw [o] at h
      exact ⟨[],h ▸ .value ((inspect_iff ..).mp o)⟩
    | stuck | pending => rw [o] at h; contradiction
    | root c cs =>
      rw [o] at h
      obtain ⟨⟨e,v⟩,atRoot,next,readNext,replied⟩ := h
      obtain ⟨w,ev⟩ := ih _ _ replied
      rw [readNext] at ev
      exact ⟨e :: w,.contract ((inspect_iff ..).mp o) atRoot ev⟩
    | child sub p rest =>
      rw [o] at h
      obtain ⟨child,v,next,readChild,first,readNext,last⟩ := h
      obtain ⟨w,subRun⟩ := ih _ _ first
      obtain ⟨z,resumed⟩ := ih _ _ last
      rw [readChild] at subRun
      rw [readNext] at resumed
      exact ⟨w ++ z,.field ((inspect_iff ..).mp o) subRun resumed⟩

private def covered (q : Call T M F) := ∃ i, read i = q

private def sealedAt (known : Replies X) (i : X) : Prop :=
  match offer l read i with
  | .root c cs => ∀ arm ∈ c :: cs, covered read (Call.entry l (read i).mode arm.2)
  | .child sub p rest =>
      covered read (Call.entry l sub p.child) ∧
      ∀ child v, read child = Call.entry l sub p.child → (child,v) ∈ known →
        covered read ⟨(read i).mode,p.put (read v).term,rest⟩
  | .value | .stuck => True
  | .pending => False

private instance (known : Replies X) (i : X) : Decidable (sealedAt l read known i) := by
  unfold sealedAt covered
  split <;> infer_instance

def Sealed : Prop := ∀ i, sealedAt l read (replies l read) i

@[no_expose] instance : Decidable (Sealed l read) := by unfold Sealed; infer_instance

theorem replies_complete (closed : Sealed l read) {m t word w v} (run : Evaluates l m t word w v) :
    ∀ i, read i = ⟨m,t,word⟩ → ∃ j, (i,j) ∈ replies l read ∧ (read j).term = v := by
  induction run with
  | @value m t word found =>
    intro i same
    have o : offer l read i = .value := by simpa [offer,same] using (inspect_iff ..).mpr found
    refine ⟨i,(mem_replies l read).mpr ?_,by simp [same]⟩
    simp [replyRule,o]
  | @contract m t word event v first more w a found chosen _ ih =>
    intro i same
    have o : offer l read i = .root first more := by simpa [offer,same] using (inspect_iff ..).mpr found
    have output := closed i
    simp only [sealedAt,o,same] at output
    obtain ⟨next,hnext⟩ := output (event,v) chosen
    obtain ⟨j,replied,term⟩ := ih next hnext
    refine ⟨j,(mem_replies l read).mpr ?_,term⟩
    simp only [replyRule,o,same]
    exact ⟨(event,v),chosen,next,hnext,replied⟩
  | @field m t word sub p rest w v z a found _ _ child suffix =>
    intro i same
    have o : offer l read i = .child sub p rest := by simpa [offer,same] using (inspect_iff ..).mpr found
    have output := closed i
    simp only [sealedAt,o,same] at output
    obtain ⟨k,hk⟩ := output.1
    obtain ⟨r,first,term⟩ := child k hk
    obtain ⟨next,hnext⟩ := output.2 k r hk first
    obtain ⟨j,last,value⟩ := suffix next (by simpa only [term] using hnext)
    refine ⟨j,(mem_replies l read).mpr ?_,value⟩
    simp only [replyRule,o,same]
    exact ⟨k,r,next,hk,first,hnext,last⟩

private def obligation (i : X) (q : Call T M F) : Prop :=
  match offer l read i with
  | .root c cs => ∃ arm ∈ c :: cs, q = Call.entry l (read i).mode arm.2
  | .child sub x rest => q = Call.entry l sub x.child ∨
      ∃ child v, read child = Call.entry l sub x.child ∧ (child,v) ∈ replies l read ∧
        q = ⟨(read i).mode,x.put (read v).term,rest⟩
  | .value | .stuck | .pending => False

def requested (i : X) : Finset (Call T M F) :=
  match offer l read i with
  | .root c cs => ((c :: cs).map fun arm => Call.entry l (read i).mode arm.2).toFinset
  | .child sub x rest =>
    let child := Call.entry l sub x.child
    let returned := (replies l read).filter fun p => read p.1 = child
    insert child (returned.image fun p => ⟨(read i).mode,x.put (read p.2).term,rest⟩)
  | .value | .stuck | .pending => ∅

private theorem mem_requested {i : X} {q : Call T M F} : q ∈ requested l read i ↔ obligation l read i q := by
  cases o : offer l read i with
  | stuck | pending | value => simp [requested,obligation,o]
  | root c cs =>
    simp only [requested,obligation,o,List.mem_toFinset,List.mem_map]
    exact ⟨fun ⟨arm,atRoot,eq⟩ => ⟨arm,atRoot,eq.symm⟩,fun ⟨arm,atRoot,eq⟩ => ⟨arm,atRoot,eq.symm⟩⟩
  | child sub p rest =>
    simp only [requested,obligation,o,Finset.mem_insert,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro (eq | ⟨⟨k,v⟩,⟨replied,encoded⟩,eq⟩)
      · exact .inl eq
      · exact .inr ⟨k,v,encoded,replied,eq.symm⟩
    · rintro (eq | ⟨k,v,encoded,replied,eq⟩)
      · exact .inl eq
      · exact .inr ⟨(k,v),⟨replied,encoded⟩,eq.symm⟩

def graph : FiniteMustQuery.Graph X := fun i =>
  let next := requested l read i
  Finset.univ.filter fun j => read j ∈ next

private def valueOffer (l : Language T M F E) (q : Call T M F) : Bool :=
  match inspect l q.mode q.term q.word with | .value => true | _ => false

def goals : Finset X := Finset.univ.filter fun i => valueOffer l (read i)

omit [DecidableEq T] [DecidableEq M] [DecidableEq F] in
theorem goal_iff (i : X) : i ∈ goals l read ↔ Call.IsValue l (read i) := by
  rw [Call.IsValue,← inspect_iff]
  unfold goals valueOffer
  cases h : inspect l (read i).mode (read i).term (read i).word <;> simp [h]

private theorem requested_sound {i : X} {q : Call T M F} (h : q ∈ requested l read i) : Needs l (read i) q := by
  rw [mem_requested,obligation] at h
  generalize e : read i = current at h
  obtain ⟨m,t,word⟩ := current
  cases o : offer l read i with
  | value | stuck | pending => rw [o] at h; contradiction
  | root c cs =>
    rw [o] at h
    obtain ⟨arm,chosen,readNext⟩ := h
    rw [readNext]
    exact .root ((inspect_iff ..).mp (by simpa only [offer,e] using o)) chosen
  | child sub p rest =>
    rw [o] at h
    have chosen : Offers l m t word (.child sub p rest) := (inspect_iff ..).mp (by simpa only [offer,e] using o)
    rcases h with readChild | ⟨k,v,readChild,first,readResume⟩
    · rw [readChild]; exact .operand chosen
    · obtain ⟨w,run⟩ := replies_sound l read first
      rw [readChild] at run
      rw [readResume]
      exact .resume chosen run

theorem graph_sound {i j : X} (h : j ∈ graph l read i) : Needs l (read i) (read j) := by
  simp only [graph,Finset.mem_filter,Finset.mem_univ,true_and] at h
  exact requested_sound l read h

theorem graph_complete (closed : Sealed l read) {i : X} {q : Call T M F} (h : Needs l (read i) q) :
    ∃ j, j ∈ graph l read i ∧ read j = q := by
  generalize e : read i = current at h
  have localClosed := closed i
  cases h with
  | @root m t word first more c found chosen =>
    have o : offer l read i = .root first more := by simpa only [offer,e] using (inspect_iff ..).mpr found
    simp only [sealedAt,o,e] at localClosed
    obtain ⟨j,encoded⟩ := localClosed _ chosen
    refine ⟨j,?_,encoded⟩
    simp only [graph,Finset.mem_filter,Finset.mem_univ,true_and,mem_requested,obligation,o,e]
    exact ⟨_,chosen,encoded⟩
  | @operand m t word sub p rest found =>
    have o : offer l read i = .child sub p rest := by simpa only [offer,e] using (inspect_iff ..).mpr found
    simp only [sealedAt,o,e] at localClosed
    obtain ⟨j,encoded⟩ := localClosed.1
    refine ⟨j,?_,encoded⟩
    simp only [graph,Finset.mem_filter,Finset.mem_univ,true_and,mem_requested,obligation,o,e]
    exact .inl encoded
  | @resume m t word sub p rest history v found run =>
    have o : offer l read i = .child sub p rest := by simpa only [offer,e] using (inspect_iff ..).mpr found
    simp only [sealedAt,o,e] at localClosed
    obtain ⟨child,encoded⟩ := localClosed.1
    obtain ⟨v,replied,value⟩ := replies_complete l read closed run child encoded
    obtain ⟨j,readNext⟩ := localClosed.2 child v encoded replied
    refine ⟨j,?_,by simpa only [value] using readNext⟩
    simp only [graph,Finset.mem_filter,Finset.mem_univ,true_and,mem_requested,obligation,o,e]
    exact .inr ⟨child,v,encoded,replied,readNext⟩

omit [DecidableEq T] [DecidableEq M] [DecidableEq F] in
private theorem winning_iff_exact (edges : FiniteMustQuery.Graph X) (marked : Finset X)
    (labels : ∀ i, i ∈ marked ↔ Call.IsValue l (read i))
    (sound : ∀ {i j}, j ∈ edges i → Needs l (read i) (read j))
    (complete : ∀ {i q}, Needs l (read i) q → ∃ j, j ∈ edges i ∧ read j = q) (i : X) :
    i ∈ FiniteMustQuery.winning edges marked ↔
      Inevitable (Needs l) (Call.IsValue l) (read i) := by
  rw [FiniteMustQuery.winning_iff]
  constructor
  · intro win
    induction win with
    | hit yes => exact .hit ((labels _).mp yes)
    | progress live _ ih =>
      obtain ⟨j,h⟩ := live
      refine .progress ⟨read j,sound h⟩ fun q e => ?_
      obtain ⟨k,found,rfl⟩ := complete e
      exact ih k found
  · suffices all : ∀ q, Inevitable (Needs l) (Call.IsValue l) q →
        ∀ j, read j = q → Inevitable (fun a b => b ∈ edges a) (· ∈ marked) j from
      fun h => all _ h _ rfl
    intro q h
    induction h with
    | hit yes => exact fun _ same => .hit ((labels _).mpr (same ▸ yes))
    | progress live _ ih =>
      intro k eq
      obtain ⟨q,e⟩ := live
      obtain ⟨j,h,_⟩ := complete (eq ▸ e)
      exact .progress ⟨j,h⟩ fun u h => ih (read u) (eq ▸ sound h) u rfl

theorem winning_iff (closed : Sealed l read) (i : X) :
    i ∈ FiniteMustQuery.winning (graph l read) (goals l read) ↔
      Inevitable (Needs l) (Call.IsValue l) (read i) :=
  winning_iff_exact l read _ _ (goal_iff l read) (graph_sound l read) (graph_complete l read closed) i

/-! A provider may represent a source call by several keys. Compare the
decoded successor sets and let the supplied graph retain the original keys. -/

structure CheckedGraph (edges : FiniteMustQuery.Graph X) (marked : Finset X) where
  closed : Sealed l read
  marks : marked = goals l read
  links : ∀ i, (edges i).image read = requested l read i

def checkGraph (edges : FiniteMustQuery.Graph X) (marked : Finset X) :
    Except String (PLift (CheckedGraph l read edges marked)) :=
  if closed : Sealed l read then
    if marks : marked = goals l read then
      if links : ∀ i, (edges i).image read = requested l read i then .ok ⟨⟨closed,marks,links⟩⟩
      else .error "call graph has a different successor set"
    else .error "call graph has an incorrect value mark"
  else .error "call graph is missing an obligation"

theorem CheckedGraph.winning_iff {edges : FiniteMustQuery.Graph X} {marked : Finset X}
    (checked : CheckedGraph l read edges marked) (i : X) :
    i ∈ FiniteMustQuery.winning edges marked ↔ Inevitable (Needs l) (Call.IsValue l) (read i) := by
  refine winning_iff_exact l read edges marked (fun j => ?_) (fun {a b} edge => ?_) (fun {a q} need => ?_) i
  · rw [checked.marks,goal_iff]
  · have listed : read b ∈ (edges a).image read := Finset.mem_image_of_mem read edge
    rw [checked.links] at listed
    exact requested_sound l read listed
  · obtain ⟨j,linked,same⟩ := graph_complete l read checked.closed need
    simp only [graph,Finset.mem_filter,Finset.mem_univ,true_and] at linked
    rw [same,← checked.links,Finset.mem_image] at linked
    exact linked

private theorem seal_of_covered
    (coveredNeeds : ∀ i q, Needs l (read i) q → covered read q)
    (available : ∀ i, inspect l (read i).mode (read i).term (read i).word ≠ .pending) :
    Sealed l read := by
  intro i
  cases found : offer l read i with
  | value | stuck => simp [sealedAt,found]
  | pending => exact (available i found).elim
  | root first more =>
    rw [sealedAt,found]
    intro arm eligible
    exact coveredNeeds i _ (.root ((inspect_iff ..).mp found) eligible)
  | child mode place remaining =>
    rw [sealedAt,found]
    have selected := (inspect_iff ..).mp found
    refine ⟨coveredNeeds i _ (.operand selected),?_⟩
    intro child value encoded returned
    obtain ⟨history,finite⟩ := replies_sound l read returned
    rw [encoded] at finite
    exact coveredNeeds i _ (.resume selected finite)

/-- Exact decoded menus on a finite region suffice for acceptance. The
value saturation over the submitted region recovers all finite returns
needed to check the menus, including resumptions. -/
theorem checkGraph_complete (edges : FiniteMustQuery.Graph X) (marked : Finset X)
    (values : ∀ i, i ∈ marked ↔ Call.IsValue l (read i))
    (successors : ∀ i q, Needs l (read i) q ↔ ∃ j, j ∈ edges i ∧ read j = q)
    (available : ∀ i, inspect l (read i).mode (read i).term (read i).word ≠ .pending) :
    ∃ checked, checkGraph l read edges marked = .ok ⟨checked⟩ := by
  have sealed := seal_of_covered l read (fun i q obligation => by
    obtain ⟨j,_,same⟩ := (successors i q).mp obligation
    exact ⟨j,same⟩) available
  have marks : marked = goals l read := by
    ext i
    exact (values i).trans (goal_iff l read i).symm
  have links (i : X) : (edges i).image read = requested l read i := by
    ext q
    rw [Finset.mem_image,← successors]
    constructor
    · intro need
      obtain ⟨j,linked,same⟩ := graph_complete l read sealed need
      simp only [graph,Finset.mem_filter,Finset.mem_univ,true_and,same] at linked
      exact linked
    · exact requested_sound l read
  exact ⟨⟨sealed,marks,links⟩,by simp [checkGraph,sealed,marks,links]⟩

def ask (i : X) : Verdict :=
  if Sealed l read then
    if i ∈ FiniteMustQuery.winning (graph l read) (goals l read) then .yes else .no
  else .pending

/-- Positive and negative verdicts require closure of the finite call
table. An unknown guest frontier or a missing call leaves the query pending. -/
theorem verdict (i : X) (closed : Sealed l read) :
    (ask l read i = .yes ↔ Inevitable (Needs l) (Call.IsValue l) (read i)) ∧
    (ask l read i = .no ↔ ¬ Inevitable (Needs l) (Call.IsValue l) (read i)) := by
  rw [ask,ite_eq_left closed]
  by_cases wins : i ∈ FiniteMustQuery.winning (graph l read) (goals l read) <;>
    simp [wins,← winning_iff l read closed]

theorem pending_iff (i : X) : ask l read i = .pending ↔ ¬ Sealed l read := by
  unfold ask
  split <;> simp_all
  split <;> simp_all

open Mettapedia.Machines.Refocusing in
theorem entry_verdict {i : X} {m : M} {t : T} (input : read i = Call.entry l m t)
    (closed : Sealed l read) :
    let succeeds := Inevitable (move l) (returned fun _ => True)
      (.search (.eval t (.nil : Control.LocalStrategy.Stack T M F E m m)))
    (ask l read i = .yes ↔ succeeds) ∧ (ask l read i = .no ↔ ¬ succeeds) := by
  have exact_ := verdict l read i closed
  rw [input,call_entry_iff] at exact_
  exact exact_

private def widen (region : Finset (Call T M F)) : Finset (Call T M F) :=
  region ∪ region.attach.biUnion (requested l Subtype.val)

private def regionAt (start : Call T M F) (rounds : Nat) := untilFixed (widen l) rounds {start}

private theorem regionAt_eq (start : Call T M F) (rounds : Nat) :
    regionAt l start rounds = (widen l)^[rounds] {start} := untilFixed_eq ..

private theorem start_in_region (start : Call T M F) (rounds : Nat) : start ∈ regionAt l start rounds := by
  induction rounds with
  | zero => exact Finset.mem_singleton_self _
  | succ n ih =>
    rw [regionAt_eq,Function.iterate_succ_apply']
    exact Finset.mem_union_left _ (regionAt_eq l start n ▸ ih)

/-- Discover calls from one entry. The allowance counts expansion rounds.
Each round closes the return table on the calls discovered so far. -/
def explore (start : Call T M F) (rounds : Nat) : Verdict :=
  ask l Subtype.val ⟨start,start_in_region l start rounds⟩

theorem explore_verdict {start : Call T M F} {rounds : Nat} (decided : explore l start rounds ≠ .pending) :
    (explore l start rounds = .yes ↔ Inevitable (Needs l) (Call.IsValue l) start) ∧
    (explore l start rounds = .no ↔ ¬ Inevitable (Needs l) (Call.IsValue l) start) := by
  let region := regionAt l start rounds
  let i : region := ⟨start,start_in_region l start rounds⟩
  by_cases complete : Sealed l (Subtype.val : region → Call T M F)
  · exact verdict l Subtype.val i complete
  · exact (decided ((pending_iff l Subtype.val i).mpr complete)).elim

open Mettapedia.Machines.Refocusing in
theorem explore_entry {m : M} {t : T} {rounds : Nat}
    (decided : explore l (Call.entry l m t) rounds ≠ .pending) :
    let succeeds := Inevitable (move l) (returned fun _ => True)
      (.search (.eval t (.nil : Control.LocalStrategy.Stack T M F E m m)))
    (explore l (Call.entry l m t) rounds = .yes ↔ succeeds) ∧
    (explore l (Call.entry l m t) rounds = .no ↔ ¬ succeeds) := by
  have decided_ := explore_verdict l decided
  rw [call_entry_iff] at decided_
  exact decided_

private theorem region_reachable (start : Call T M F) (rounds : Nat) :
    ∀ q ∈ regionAt l start rounds, Relation.ReflTransGen (Needs l) start q := by
  induction rounds with
  | zero =>
    intro q found
    obtain rfl : q = start := Finset.mem_singleton.mp found
    exact .refl
  | succ n ih =>
    intro q found
    rw [regionAt_eq,Function.iterate_succ_apply',widen,Finset.mem_union] at found
    rcases found with existing | new
    · exact ih q ((regionAt_eq l start n).symm ▸ existing)
    · obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp new
      exact (ih i.val ((regionAt_eq l start n).symm ▸ i.property)).tail (requested_sound l Subtype.val h)

private theorem sealed_of_fixed (region : Finset (Call T M F)) (fixed : widen l region = region)
    (available : ∀ i : region, offer l Subtype.val i ≠ .pending) : Sealed l (Subtype.val : region → Call T M F) := by
  have listed (i : region) (q : Call T M F) (h : obligation l Subtype.val i q) :
      covered (Subtype.val : region → Call T M F) q := by
    have ins : q ∈ widen l region := Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_attach _ _,(mem_requested l Subtype.val).mpr h⟩)
    exact ⟨⟨q,fixed ▸ ins⟩,rfl⟩
  intro i
  cases o : offer l Subtype.val i with
  | value | stuck => simp [sealedAt,o]
  | pending => exact (available i o).elim
  | root c cs =>
    simp only [sealedAt,o]
    intro arm found
    refine listed i _ ?_
    simp only [obligation,o]
    exact ⟨arm,found,rfl⟩
  | child sub p rest =>
    simp only [sealedAt,o]
    refine ⟨listed i _ ?_,fun k v encoded replied => listed i _ ?_⟩
    · simp [obligation,o]
    · simp only [obligation,o]
      exact .inr ⟨k,v,encoded,replied,rfl⟩

/-- A finite region of genuine call obligations suffices even when no
finite region of explicit return stacks suffices. The bound is on calls,
and the implementation discovers the region from the entry. -/
theorem explore_decides (start : Call T M F) (bound : Finset (Call T M F))
    (within : ∀ q, Relation.ReflTransGen (Needs l) start q → q ∈ bound)
    (available : ∀ q, Relation.ReflTransGen (Needs l) start q → inspect l q.mode q.term q.word ≠ .pending) :
    explore l start bound.card ≠ .pending := by
  let region := regionAt l start bound.card
  have stopped : widen l region = region := by
    dsimp only [region]
    rw [regionAt_eq]
    exact Mettapedia.Logic.StableIteration.finset_fixed
      (Mettapedia.Logic.StableIteration.ascends_of_inflationary (fun _ => Finset.subset_union_left) {start})
      bound (fun n q found => within q (region_reachable l start n q ((regionAt_eq l start n).symm ▸ found)))
  have complete := sealed_of_fixed l region stopped (fun i => available i.val
    (region_reachable l start bound.card i.val i.property))
  exact fun pending => (pending_iff l Subtype.val ⟨start,start_in_region l start bound.card⟩).mp pending complete

namespace Controls

open Mettapedia.Machines.Refocusing
open Control.LocalStrategy (Stack Path signature)

private inductive Term where
  | value | spin | stuck
  | box (body : Term)
  deriving DecidableEq

private def language : Language Term Unit Unit Nat where
  word _
    | .spin => [.root]
    | .box _ => [.field () none,.root]
    | _ => []
  locate t _ := match t with | .box body => some ⟨body,.box⟩ | _ => none
  readback := by intro t f p atBox; cases t <;> cases atBox; rfl
  hasHead _ _ := false
  roots
    | .spin => [(0,.box .spin),(1,.value)]
    | .box .value => [(2,.value)]
    | _ => []
  closed _ := true
  accepts _ t := decide (t = .value)

private def calls (i : Fin 6) : Call Term Unit Unit :=
  match i.val with
  | 0 => Call.entry language () .spin
  | 1 => Call.entry language () (.box .spin)
  | 2 => Call.entry language () .value
  | 3 => ⟨(),.box .value,[.root]⟩
  | 4 => Call.entry language () (.box .value)
  | _ => Call.entry language () .stuck

-- Entries 3 and 4 have the same term and different remaining words.
#eval (do
  unless graph language calls 3 = ({2} : Finset (Fin 6)) ∧ graph language calls 4 = {2,3} do
    throw (IO.userError "entry and resumption have different obligations")
  unless ask language calls 0 = Verdict.no ∧ ask language calls 4 = Verdict.yes ∧
      ask language calls 5 = Verdict.no do
    throw (IO.userError "expected a recursive loop, a finite return and a stuck call")
  unless ask language (fun _ : Fin 1 => Call.entry language () .spin) 0 = Verdict.pending do
    throw (IO.userError "missing recursive calls must leave the query pending")
  unless explore language (Call.entry language () .spin) 0 = Verdict.pending ∧
      explore language (Call.entry language () .spin) 4 = Verdict.no ∧
      explore language (Call.entry language () (.box .value)) 4 = Verdict.yes do
    throw (IO.userError "call discovery must distinguish a partial table, a loop and a returning operand")
  let aliases : Fin 4 → Call Term Unit Unit := fun i =>
    match i.val with | 0 => calls 4 | 2 => calls 3 | _ => calls 2
  let edges : FiniteMustQuery.Graph (Fin 4) := fun i =>
    match i.val with | 0 => {1,2} | 2 => {3} | _ => ∅
  match checkGraph language aliases edges {1,3} with
  | .ok _ => pure ()
  | .error reason => throw (IO.userError reason)
  : IO Unit)

/-- The finite table decides the query despite arbitrarily long returning
histories. Each extra recursive visit contributes two guest contractions. -/
private theorem longer_returns (n : Nat) :
    ∃ history, history.length = 2*n+1 ∧ Evaluates language () .spin [.root] history .value := by
  have root := (inspect_iff language () .spin [.root] (.root (0,.box .spin) [(1,.value)])).mp rfl
  have ready : Evaluates language () .value [] [] .value := .value ((inspect_iff ..).mp rfl)
  induction n with
  | zero => exact ⟨[1],rfl,.contract root (by simp) ready⟩
  | succ n ih =>
    obtain ⟨w,length,child⟩ := ih
    have resume : Evaluates language () (.box .value) [.root] [2] .value :=
      .contract ((inspect_iff language () (.box .value) [.root] (.root (2,.value) [])).mp rfl) (by simp) ready
    have visit : Evaluates language () (.box .spin) [.field () none,.root] (w ++ [2]) .value :=
      .field ((inspect_iff language () (.box .spin) [.field () none,.root]
        (.child () ⟨.spin,.box⟩ [.root])).mp rfl) child resume
    refine ⟨0 :: w ++ [2],?_,.contract root (by simp) visit⟩
    simp only [List.length_cons,List.length_append,List.length_nil]
    omega

private def boxFrame : (signature Term Unit Unit Nat).Frame () () := ⟨.box,[.root]⟩

private theorem push_box (stack : Stack Term Unit Unit Nat () ()) :
    Path language (.search (.eval .spin stack)) [0] (.search (.eval .spin (stack.cons boxFrame))) := by
  refine .cons (r := .focus stack (.spin,(0,.box .spin),[(1,.value)])) List.mem_cons_self ?_
  refine .cons (r := .attempt stack (.spin,(0,.box .spin),[(1,.value)]) (0,.box .spin))
    (List.mem_map_of_mem List.mem_cons_self) ?_
  refine .cons (r := .search (.eval (.box .spin) stack)) List.mem_cons_self ?_
  exact .cons List.mem_cons_self .nil

private theorem reaches_stack_depth (n : Nat) : ∃ k : Stack Term Unit Unit Nat () (),
    k.length = n ∧ ∃ history, Path language
      (.search (.eval .spin .nil)) history (.search (.eval .spin k)) := by
  induction n with
  | zero => exact ⟨.nil,rfl,[],.nil⟩
  | succ n ih =>
    obtain ⟨stack,length,w,ran⟩ := ih
    exact ⟨stack.cons boxFrame,congrArg (· + 1) length,w ++ [0],ran.append (push_box stack)⟩

end Controls

end Mettapedia.GSLT.Compilation.EvaluationLocalCallMust
