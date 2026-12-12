module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleSearchInputs

/-! # Discover and run stored ground clauses
Per-pattern matching returns occurrences. Takes, reads, placements and
capture spans are combined as bags of choices. Collect witnesses are
computed from the entry state. Only fresh output identities need a
supplied finite pool; any particular firing uses finitely many of them.
The code atom is decoded once for each selected occurrence, not per join
answer. No total order on occurrence identities is needed. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleSearch
open Publication RulePositions RuleDomains RuleData GroundLiveDispatcher LiveRuleDispatch RuleDomains.ClosedValues
open GroundRuleAdmission (Ext)
variable {C O : Type} [DecidableEq O] [DecidableEq C]

def plansWith (probe : Mettapedia.Algorithms.Compression.FramedTree.Tree → Finset (Slot O))
    (fresh : Finset O) (m : Policy) (sym : Option SymbolCodec) (s : State T O) (c : Clause Unit) : Multiset (Request O) :=
  let seen := c.core.collect.map probe
  (choices (fun v => (probe v).val) c.core.body.take).bind fun take =>
    (choices (fun v => (probe v).val) c.core.body.read).bind fun read =>
      (choices (sitesFor fresh take) c.outputs).bind fun made =>
        let sel : Selection (Slot O) := ⟨take,read,made⟩
        (choices (captures m sym s sel) c.captures).map (fun cs => ⟨sel,seen,cs⟩)

def plans (fresh : Finset O) (m : Policy) (sym : Option SymbolCodec) (s : State T O) (c : Clause Unit) :=
  let v := expose m s
  plansWith (GroundRuleAdmission.hits v.present v.label) fresh m sym s c

theorem plans_exact (fresh : Finset O) (m : Policy) (sym : Option SymbolCodec)
    (s : State T O) (c : Clause Unit) (r : Request O) :
    r ∈ plans fresh m sym s c ↔
      r.selection.taken ∈ chooseInputs m s c.core.body.take ∧ r.selection.read ∈ chooseInputs m s c.core.body.read ∧
      placed r.selection.taken c.outputs r.selection.made = true ∧ Within fresh r.selection.made ∧
      List.Forall₂ (RuleRouteAdmission.matchesCapture m sym s r.selection) c.captures r.captures ∧ gather m s c = r.seen := by
  obtain ⟨⟨tk,rd,wr⟩,seen,cs⟩ := r
  change _ ∈ plansWith _ _ _ _ _ _ ↔ _
  simp only [plansWith,Multiset.mem_bind,Multiset.mem_map,placements_exact]
  simp only [chooseInputs,choices_exact,captures_exact]
  constructor
  · rintro ⟨a,ma,b,mb,d,⟨legal,pool⟩,chosen,valid,eq⟩
    cases eq; exact ⟨ma,mb,legal,pool,valid,rfl⟩
  · rintro ⟨ma,mb,legal,pool,valid,eq⟩
    exact ⟨tk,ma,rd,mb,wr,⟨legal,pool⟩,cs,valid,by cases eq; rfl⟩

theorem plan_of_success (fresh : Finset O) (m : Policy) (sym : Option SymbolCodec)
    (can : Write O → Bool) (s t : State T O) (c : Clause Unit) (r : Request O)
    (ok : issueClause? m sym can s c r = some t) (pool : Within fresh r.selection.made) : r ∈ plans fresh m sym s c := by
  cases a : allowed m sym s c r with
  | false => simp [issueClause?,a] at ok
  | true =>
    obtain ⟨tk,rd,seen⟩ := input_evidence m sym s c r a
    have admission := (allowed_exact ..).mp a
    have place : placed r.selection.taken c.outputs r.selection.made = true := by
      cases h : placed r.selection.taken c.outputs r.selection.made with
      | true => rfl
      | false => simp [issueClause?,a,RuleDispatch.issue?,GroundLiveDispatcher.proposal,h] at ok
    exact (plans_exact ..).mpr ⟨tk,rd,place,pool,admission.1.2,seen⟩

def clauseResults (fresh : Finset O) (m : Policy) (sym : Option SymbolCodec) (can : Write O → Bool) (s : State T O)
    (c : Clause Unit) : Multiset (Request O × State T O) :=
  (plans fresh m sym s c).filterMap fun r => (issueClause? m sym can s c r).map (fun out => (r,out))

theorem clause_results_exact (fresh : Finset O) (m : Policy) (sym : Option SymbolCodec)
    (can : Write O → Bool) (s t : State T O) (c : Clause Unit) (r : Request O) :
    (r,t) ∈ clauseResults fresh m sym can s c ↔ issueClause? m sym can s c r = some t ∧ Within fresh r.selection.made := by
  constructor
  · intro h; obtain ⟨p,hp,at_⟩ := (Multiset.mem_filterMap ..).mp h
    obtain ⟨out,issued,eq⟩ := Option.map_eq_some_iff.mp at_
    cases eq; exact ⟨issued,((plans_exact ..).mp hp).2.2.2.1⟩
  · rintro ⟨hit,within⟩
    exact (Multiset.mem_filterMap ..).mpr ⟨r,plan_of_success fresh m sym can s t c r hit within,by simp [hit]⟩

def enumerate (fresh : Finset O) (bank : Store C) (access : Address C → Bool) (sites : List (Address C))
    (m : Policy) (sym : Option SymbolCodec) (can : Write O → Bool) (s : State T O) :
    Multiset (Address C × Request O × State T O) :=
  (Multiset.ofList (entries unit bank access sites)).bind fun ac =>
    (clauseResults fresh m sym can s ac.2).map (fun pair => (ac.1,pair))

theorem labelled_results (fresh : Finset O) (bank : Store C) (access : Address C → Bool) (sites : List (Address C))
    (m : Policy) (sym : Option SymbolCodec) (can : Write O → Bool) (s t : State T O) (a : Address C) (r : Request O) :
    (a,r,t) ∈ enumerate fresh bank access sites m sym can s ↔
      a ∈ sites ∧ run? bank access a m sym can s r = some t ∧ Within fresh r.selection.made := by
  constructor
  · intro h
    obtain ⟨⟨at_,c⟩,mem,below⟩ := Multiset.mem_bind.mp h
    obtain ⟨pair,member,eq⟩ := Multiset.mem_map.mp below
    cases eq
    obtain ⟨inside,allowed,read⟩ := (entries_exact ..).mp mem
    obtain ⟨ok,within⟩ := (clause_results_exact ..).mp member
    exact ⟨inside,Option.bind_eq_some_iff.mpr ⟨c,(read_exact ..).mpr ⟨allowed,read⟩,ok⟩,within⟩
  · rintro ⟨inside,done_,within⟩
    obtain ⟨c,read,ok⟩ := Option.bind_eq_some_iff.mp done_
    exact Multiset.mem_bind.mpr ⟨(a,c),(entries_exact ..).mpr ⟨inside,(read_exact ..).mp read⟩,
      Multiset.mem_map.mpr ⟨(r,t),(clause_results_exact ..).mpr ⟨ok,within⟩,rfl⟩⟩

def newRoots (r : Request O) : Finset O :=
  (r.selection.made.filterMap (fun | .site (o,[]) => some o | _ => none)).toFinset

theorem finite_supply (r : Request O) : Within (newRoots r) r.selection.made := by
  intro o member
  exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,member,rfl⟩)

theorem enumerates_step (bank : Store C) (access : Address C → Bool) (sites : List (Address C))
    (m : Policy) (sym : Option SymbolCodec) (can : Write O → Bool) (s t : State T O) :
    (∃ (supply : Finset O) (a : Address C) (r : Request O), (a,r,t) ∈ enumerate supply bank access sites m sym can s) ↔
      Fires (E := Ext) (.parts m (displayed unit sym bank access sites)) ground s t can := by
  rw [← kernel_exact]; constructor
  · rintro ⟨_,a,r,h⟩; obtain ⟨inside,done_,_⟩ := (labelled_results ..).mp h
    exact ⟨a,inside,r,done_⟩
  · rintro ⟨a,inside,r,go⟩; exact ⟨newRoots r,a,r,(labelled_results ..).mpr ⟨inside,go,finite_supply r⟩⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleSearch
