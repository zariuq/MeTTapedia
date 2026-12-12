module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeHostedSoundness
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservationPrimitives

/-! A completed graph publication and the corresponding source LCF event.
The source journal is a proof witness. Native execution stores addresses and
never constructs or rechecks this journal. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeHistory
open Mettapedia.Logic Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph HOLNativeInference

/-- All three occurrences of an address have different roles: theorem, syntax
and grant ports. A missing grant cannot become valid by a later graph append. -/
def closedParts (g : Graph) (grants : Array Id) (p : Parts) : Bool :=
  closedB g p.conclusion && p.hypotheses.all (closedB g) &&
    p.grants.all (fun i => (grants[i]?).any (closedB g))

theorem input_of_checked {w : Symbols} {g : Graph} {grants : Array Id} {p : Parts} {t : Theorem}
    {summaries : Array Summary} (checked : checkTerms g = some summaries) (world : DecodesTypes w g)
    (rep : Represents w g grants p t) (ok : closedParts g grants p = true) : Input w g grants p t := by
  obtain ⟨⟨c,hs⟩,gs⟩ := (show (closedB g p.conclusion = true ∧
    (∀ i ∈ p.hypotheses, closedB g i = true)) ∧ ∀ k ∈ p.grants, ∃ i, grants[k]? = some i ∧ closedB g i = true by
      simpa [closedParts,List.all_eq_true,Option.any_eq_true] using ok)
  refine ⟨rep,⟨?_,?_⟩,c,hs,?_⟩
  · intro i m
    obtain ⟨x,operand,_⟩ := checked_operand checked world i (hs i m)
    exact ⟨x,operand.term⟩
  · intro k m
    obtain ⟨i,atI,closed⟩ := gs k m
    obtain ⟨x,operand,_⟩ := checked_operand checked world i closed
    exact ⟨⟨∅,x⟩,rfl,i,atI,operand.term⟩
  · intro k m i got
    obtain ⟨j,hj,h⟩ := gs k m
    cases Option.some.inj (hj.symm.trans got)
    exact h

theorem closed_later (e : Extends g h) (closed : closedB g i = true) : closedB h i = true := by
  obtain ⟨r,old,ok⟩ := (Option.any_eq_true ..).mp closed
  exact (Option.any_eq_true ..).mpr ⟨r,e.terms old,ok⟩

theorem input_later {w : Symbols} {g h : Graph} {grants : Array Id} {p : Parts} {t : Theorem}
    (a : Input w g grants p t) (e : Extends g h) : Input w h grants p t where
  represents := a.represents.later a.live e
  live := ⟨fun i hi => (a.live.hypotheses i hi).imp (fun _ x => x.later e),
    fun i hi => (a.live.support i hi).imp (fun _ x => x.later e)⟩
  conclusionClosed := closed_later e a.conclusionClosed
  hypothesesClosed _ hi := closed_later e (a.hypothesesClosed _ hi)
  grantsClosed k hk i f := closed_later e (a.grantsClosed k hk i f)

theorem source_later (a : SourceOf w g gs op request) (e : Extends g h)
    (names : ∀ (i : Id) (row : NamedNode), g.named[i]? = some row → h.named[i]? = some row) :
    SourceOf w h gs op request := by
  cases a with
  | refl read => exact .refl (read.later e)
  | assume read => exact .assume (read.later e)
  | «axiom» allowed => exact .axiom (allowed.later e)
  | beta s read => exact .beta s (read.later e names)
  | inst p used =>
    apply SourceOf.inst p
    induction used with
    | nil => exact .nil
    | cons key live value typed _ ih =>
      exact .cons (e.terms key) (lt_of_lt_of_le live e.types_size_le) (value.later e) typed ih
  | trans p q => exact .trans p q
  | mkComb p q => exact .mkComb p q
  | eqMp p q => exact .eqMp p q
  | deductAntisym p q => exact .deductAntisym p q
  | abs n ty p => exact .abs n ty p
  | instType es p => exact .instType es p

/-- A finite correspondence between physical proof slots and independently
issued source theorems, retaining exact origins and all ordered parent uses. -/
structure Related (w : Symbols) (grants : Array Id) (n : State) (s : ProofExecution.State) : Prop where
  size : n.proofs.size = s.cache.size
  logSize : s.receipts.size = s.cache.size
  slot : ∀ (i : Id) (th : Theorem), s.cache[i]? = some th →
    ∃ p, view n i = some p ∧ Input w n.graph grants p th
  event : ∀ i, i < n.proofs.size → ∃ e r, n.proofs[i]? = some e ∧ s.receipts[i]? = some r ∧
    r.parents = e.parents ∧ r.origin = e.origin ∧ SourceOf w n.graph grants e.rule r.witness

theorem initial (w : Symbols) (gs : Array Id) (g : Graph) :
    Related w gs ⟨g,#[],#[]⟩ ProofExecution.empty := by
  exact ⟨rfl,rfl,by simp [ProofExecution.empty],by simp⟩

private theorem view_bound {s : State} (h : view s i = some p) : i < s.proofs.size := by
  obtain ⟨node,read,_⟩ := Option.bind_eq_some_iff.mp h
  exact (Array.getElem?_eq_some_iff.mp read).1

private theorem view_stays {s : State} (g : Graph) (parts : Parts) (cmd : Instruction)
    {i : Id} {p : Parts} (seen : view s i = some p) : view (publish s g parts cmd) i = some p := by
  obtain ⟨e,he,h⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨q,hq,out⟩ := Option.bind_eq_some_iff.mp h
  have old := internBy_retains id s.sequents (⟨canonicalSet parts.hypotheses,parts.conclusion⟩ : SequentNode) hq
  have lt := (Array.getElem?_eq_some_iff.mp he).1
  unfold view publish
  rw [Array.getElem?_push_lt lt, (Array.getElem?_eq_some_iff.mp he).2]
  simp only [bind,Option.bind_some,intern,old]
  exact out

theorem related_parents (link : Related w gs n s) (ids : List Id) (ps : List Parts)
    (seen : ids.mapM (view n) = some ps) :
    ∃ ts, DerivationGraph.lookupPremises s.cache ids = some ts ∧ List.Forall₂ (Input w n.graph gs) ps ts := by
  induction ids generalizing ps with
  | nil => cases Option.some.inj seen; exact ⟨[],rfl,.nil⟩
  | cons i rest ih =>
    obtain ⟨p,h,qs,hq,eq⟩ := (by simpa [List.mapM_cons,Option.bind_eq_some_iff] using seen)
    subst ps
    have lt := (view_bound h).trans_eq link.size
    let th := s.cache[i]
    have atTh : s.cache[i]? = some th := Array.getElem?_eq_getElem lt
    obtain ⟨u,hu,inp⟩ := link.slot _ _ atTh
    cases Option.some.inj (hu.symm.trans h)
    obtain ⟨ts,got,aligned⟩ := ih qs hq
    exact ⟨th::ts,by simp [DerivationGraph.lookupPremises,atTh,got],.cons inp aligned⟩

/-- One observed inference. Internal syntax allocations do not count as HOL
events; both newly minted occurrences occupy the same chronological slot. -/
theorem forward (policy : AxiomPolicy) [DecidablePred policy]
    (link : Related w gs n s) (cmd : Instruction) (ps : List Parts)
    (parents : cmd.parents.mapM (view n) = some ps) (ran : step gs n cmd = some out)
    (stages : CheckedStages w n.graph cmd.rule ps out.graph)
    (licensed : ∀ i q, GrantAt w n.graph gs i q → policy q)
    (outputBank : ∃ cs, checkTerms out.graph = some cs)
    (outputClosed : (view out n.proofs.size).any (closedParts out.graph gs) = true) :
    ∃ next, ProofExecution.Step policy s next ∧ Related w gs out next := by
  obtain ⟨ts,look,inputs⟩ := related_parents link _ ps parents
  obtain ⟨e,num,req,th,p,event,kind,args,valid,atP,rep,atEvent,op,used,origin⟩ :=
    step_refines policy stages licensed parents inputs ran
  let receipt : ProofExecution.Receipt := ⟨th,req,cmd.parents,cmd.origin⟩
  let next : ProofExecution.State := ⟨s.cache.push th,s.receipts.push receipt⟩
  have source : ProofExecution.Step policy s next := by
    refine ⟨receipt,(ProofSystem.node_replay_iff policy ..).mpr ⟨?_,valid,rfl⟩,rfl⟩
    exact look.trans (congrArg some args.symm)
  obtain ⟨summary,checked⟩ := outputBank
  have newInput := input_of_checked checked stages.final rep (by simpa [atP] using outputClosed)
  obtain ⟨⟨g,data⟩,fired,pub⟩ := Option.bind_eq_some_iff.mp (Option.bind_eq_some_iff.mp ran).choose_spec.2
  have outEq : publish n g data cmd = out := Option.some.inj pub
  have names : n.graph.named = out.graph.named := outEq ▸ (HOLNativePreservation.fire_interns fired).names
  refine ⟨next,source,⟨by simpa [next,link.size] using num,by simp [next,link.logSize],?_,?_⟩⟩
  · intro i fact atFact
    change (s.cache.push th)[i]? = some fact at atFact
    by_cases last : i = s.cache.size
    · subst i
      cases Option.some.inj (Array.getElem?_push_size.symm.trans atFact)
      exact ⟨p,by simpa [link.size] using atP,newInput⟩
    · have old : s.cache[i]? = some fact := by simpa [Array.getElem?_push,last] using atFact
      obtain ⟨prev,read,ok⟩ := link.slot i fact old
      exact ⟨prev,outEq ▸ view_stays g data cmd read,input_later ok e⟩
  · intro i bound
    by_cases last : i = n.proofs.size
    · subst i
      exact ⟨event,receipt,atEvent,by change (s.receipts.push receipt)[n.proofs.size]? = some receipt; rw [link.size,← link.logSize]; exact Array.getElem?_push_size,used.symm,origin.symm,op ▸ source_later kind e (fun _ _ read => names ▸ read)⟩
    · have old : i < n.proofs.size := by omega
      obtain ⟨ep,r,atE,atR,ed,org,sourceOp⟩ := link.event i old
      have preserved : out.proofs[i]? = some ep := by rw [← outEq]; unfold publish; rw [Array.getElem?_push_lt old]; exact congrArg some (Array.getElem?_eq_some_iff.mp atE).2
      exact ⟨ep,r,preserved,by change (s.receipts.push receipt)[i]? = some r; rw [Array.getElem?_push_lt (show i<s.receipts.size by
        simpa [link.logSize,← link.size] using old)]; exact congrArg some (Array.getElem?_eq_some_iff.mp atR).2,ed,org,source_later sourceOp e (fun _ _ read => names ▸ read)⟩

#print axioms forward
end Mettapedia.Logic.TierZero.Adequacy.HOLNativeHistory
