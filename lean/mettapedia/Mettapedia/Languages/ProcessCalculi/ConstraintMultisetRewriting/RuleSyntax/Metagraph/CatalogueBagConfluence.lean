module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBagSteps
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceAppend
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PositiveBagOverlaps

/-! # Critical pairs at a live catalogue selection
Only entries at the same source catalogue can compete. A minimal peak
contains the larger multiplicity of each needed data atom and one active
catalogue, not two. A path from that peak lifts through its untouched
data frame even if it changes catalogue. Termination of this check is
separate from what it says about programs without a decreasing rank. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBag
open GroundBagConfluence (Bag score decreasesBy minimum issue joinableBy joinable_exact)
open BagJoinWitnesses (single fire?)
open Mettapedia.Logic.Relation (Confluent confluent_of_accessible_forks)
open _root_.Relation
variable {P A : Type}

def extendData (x : World P A) (z : Bag A) : World P A := (x.1,x.2+z)

theorem frame_step {rs : List (Entry P A)} {s t : World P A} (h : Step rs s t) (z : Bag A) :
    Step rs (extendData s z) (extendData t z) := by
  obtain ⟨e,member,src,dst,res,x,y⟩ := h
  exact ⟨e,member,src,dst,res+z,by simp [extendData,x,add_assoc],by simp [extendData,y,add_assoc]⟩

theorem frame_run {rs : List (Entry P A)} {s t : World P A} (h : ReflTransGen (Step rs) s t) (z : Bag A) :
    ReflTransGen (Step rs) (extendData s z) (extendData t z) :=
  ReflTransGen.lift (fun x => extendData x z) (fun _ _ h => frame_step h z) _ _ h

variable [DecidableEq A]

def branch (e : Entry P A) (m : Bag A) : World P A := (e.dst,issue e.body m)

theorem enabled {e : Entry P A} {rs : List (Entry P A)} (mem : e∈rs) (s : Bag A)
    (enough : (e.body.1 : Bag A) ≤ s) : Step rs (e.src,s) (branch e s) := by
  obtain ⟨z,left,right⟩ := (single ..).mp (show fire? e.body s=some (issue e.body s) by simp [fire?,enough])
  exact ⟨e,mem,rfl,rfl,z,left,right⟩

def Minimal (rs : List (Entry P A)) :=
  ∀ u ∈ rs, ∀ v ∈ rs, u.src=v.src →
    let m := minimum u.body v.body
    Join (ReflTransGen (Step rs)) (branch u m) (branch v m)

theorem necessary {rs : List (Entry P A)} (conf : Confluent (Step rs)) : Minimal rs := by
  intro u hu v hv same
  let m := minimum u.body v.body
  exact conf (u.src,m) _ _ (.single (enabled hu m le_sup_left))
    (.single (same.symm ▸ enabled hv m le_sup_right))

theorem reduce_fork {rs : List (Entry P A)} (small : Minimal rs)
    (s x y : World P A) (left : Step rs s x) (right : Step rs s y) :
    Join (ReflTransGen (Step rs)) x y := by
  obtain ⟨u,hu,srcU,dstU,ru,su,xu⟩ := left
  obtain ⟨v,hv,srcV,dstV,rv,sv,yv⟩ := right
  let m := minimum u.body v.body
  have large : m≤s.2 := sup_le (Multiset.le_iff_exists_add.mpr ⟨ru,su⟩)
                               (Multiset.le_iff_exists_add.mpr ⟨rv,sv⟩)
  obtain ⟨z,frame⟩ := Multiset.le_iff_exists_add.mp large
  have lifts (e : Entry P A) (r : Bag A) (target : World P A)
      (source : s.2 = (e.body.1 : Bag A)+r) (data_ : target.2=(e.body.2 : Bag A)+r)
      (phase : target.1=e.dst) (minimum_ : (e.body.1 : Bag A)≤m) :
      extendData (branch e m) z=target := by
    obtain ⟨pad,pads⟩ := Multiset.le_iff_exists_add.mp minimum_
    have split : r=pad+z := add_left_cancel (a := (e.body.1 : Bag A)) (by
      rw [← add_assoc,← pads,← frame,← source])
    apply Prod.ext phase.symm
    change issue e.body m+z=target.2
    simp [issue,pads,data_,split,add_assoc]
  obtain ⟨t,l,r⟩ := small u hu v hv (srcU.symm.trans srcV)
  exact ⟨extendData t z,lifts u ru x su xu dstU le_sup_left ▸ frame_run l z,
    lifts v rv y sv yv dstV le_sup_right ▸ frame_run r z⟩

def rate (p : P → Nat) (w : A → Nat) (s : World P A) := p s.1+score w s.2
omit [DecidableEq A] in
theorem pack_rate (p : P → Nat) (w : A → Nat) (s : World P A) :
    score (Sum.elim p w) (pack s.1 s.2)=rate p w s := by
  simp [pack,score,rate,Multiset.map_map,Function.comp_def]

variable [DecidableEq P]
def decreases (p : P → Nat) (w : A → Nat) (rs : List (Entry P A)) :=
  rs.all fun e => decide (rate p w (e.dst,e.body.2)<rate p w (e.src,e.body.1))

omit [DecidableEq A] [DecidableEq P] in
theorem rank_exact (p : P → Nat) (w : A → Nat) (rs : List (Entry P A)) :
    decreases p w rs=decreasesBy (Sum.elim p w) (rs.map toRule) := by
  unfold decreases decreasesBy
  rw [List.all_map]
  apply congrArg rs.all; funext e
  change decide (_ < _)=decide (score (Sum.elim p w) (pack e.dst e.body.2)<
    score (Sum.elim p w) (pack e.src e.body.1))
  rw [← pack_rate,← pack_rate]

omit [DecidableEq A] [DecidableEq P] in
theorem descent {p : P → Nat} {w : A → Nat} {rs : List (Entry P A)} (rank : decreases p w rs=true)
    {s t : World P A} (h : Step rs s t) : rate p w t<rate p w s := by
  rw [rank_exact] at rank
  simpa only [pack_rate] using GroundBagConfluence.reduces_score rank
    ((one rs s _).mpr ⟨t,h,rfl⟩)

omit [DecidableEq P] in
theorem confluence_iff {p : P → Nat} {w : A → Nat} {rs : List (Entry P A)} (rank : decreases p w rs=true) :
    Confluent (Step rs) ↔ Minimal rs :=
  ⟨necessary,fun h => confluent_of_accessible_forks
    (fun s => (Subrelation.wf (fun h => descent rank h) (measure (rate p w)).wf).apply s)
    (reduce_fork h)⟩

/-- Joins are searched on the full edited history; only the two first
moves must start under the same catalogue. Bound the search using the
additive rank on data plus the rank of the selected catalogue. -/
def pair (p : P → Nat) (w : A → Nat) (rs : List (Entry P A)) (u v : Entry P A) :=
  let m := minimum u.body v.body
  let x := branch u m
  let y := branch v m
  joinableBy (Sum.elim p w) (rs.map toRule) (pack x.1 x.2) (pack y.1 y.2)

theorem pair_exact {p : P → Nat} {w : A → Nat} {rs : List (Entry P A)} (rank : decreases p w rs=true)
    (u v : Entry P A) :
    pair p w rs u v=true ↔
      let m := minimum u.body v.body
      Join (ReflTransGen (Step rs)) (branch u m) (branch v m) := by
  rw [rank_exact] at rank
  unfold pair
  rw [joinable_exact _ rank,join_exact]

def atSource (rs : List (Entry P A)) (k : P) := rs.filter fun e => e.src==k
def sources (rs : List (Entry P A)) := (rs.map Entry.src).eraseDups

omit [DecidableEq A] in
theorem in_source {rs : List (Entry P A)} {e : Entry P A} {k : P} :
    e∈atSource rs k ↔ e∈rs ∧ e.src=k := by simp [atSource]
omit [DecidableEq A] in
theorem source_present {rs : List (Entry P A)} {e : Entry P A} (h : e∈rs) :
    e.src∈sources rs := by simp [sources]; exact ⟨e,h,rfl⟩

theorem pair_reflexive {p : P → Nat} {w : A → Nat} {rs : List (Entry P A)} (rank : decreases p w rs=true)
    (u : Entry P A) : pair p w rs u u=true :=
  (pair_exact rank u u).mpr ⟨_,.refl,.refl⟩

theorem pair_exchange {p : P → Nat} {w : A → Nat} {rs : List (Entry P A)} (rank : decreases p w rs=true)
    (u v : Entry P A) (yes : pair p w rs u v=true) : pair p w rs v u=true := by
  obtain ⟨z,left,right⟩ := (pair_exact rank u v).mp yes
  apply (pair_exact rank v u).mpr
  rw [minimum,sup_comm]
  exact ⟨z,right,left⟩

/-- Group the critical-pair questions by source. Within a group check
only one orientation of two distinct positions. Source discovery and
filtering still have a cost; this is not a bound for hash lookup. -/
def check (p : P → Nat) (w : A → Nat) (rs : List (Entry P A)) :=
  decreases p w rs && (sources rs).all fun k =>
    BagConfluenceEdits.visit (pair p w rs) [] (atSource rs k)

theorem check_exact (p : P → Nat) (w : A → Nat) (rs : List (Entry P A)) :
    check p w rs=true ↔ decreases p w rs=true ∧ Confluent (Step rs) := by
  simp only [check,Bool.and_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨rank,all_⟩
    refine ⟨rank,(confluence_iff rank).mpr ?_⟩
    intro u hu v hv same
    have qualifies := (BagConfluenceEdits.visit_fresh_iff _ (pair_reflexive rank) (pair_exchange rank) _).mp
      (all_ u.src (source_present hu))
    exact (pair_exact rank u v).mp
      (qualifies u (in_source.mpr ⟨hu,rfl⟩) v (in_source.mpr ⟨hv,same.symm⟩))
  · rintro ⟨rank,conf⟩
    refine ⟨rank,fun k _ => (BagConfluenceEdits.visit_fresh_iff _ (pair_reflexive rank) (pair_exchange rank) _).mpr ?_⟩
    intro u uh v vh
    obtain ⟨um,uk⟩ := in_source.mp uh
    obtain ⟨vm,vk⟩ := in_source.mp vh
    exact (pair_exact rank u v).mpr (necessary conf u um v vm (uk.trans vk.symm))

/-- The worst-case agenda for a single source is its unordered pairs;
the short-circuiting checker need not ask them all. -/
def questions (rs : List (Entry P A)) (k : P) :=
    (BagConfluenceEdits.agenda [] (atSource rs k)).length

omit [DecidableEq A] in
theorem questions_exact (rs : List (Entry P A)) (k : P) :
    2 * questions rs k + (atSource rs k).length = (atSource rs k).length ^ 2 := by
  simpa [questions] using BagConfluenceEdits.questions [] (atSource rs k)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBag
