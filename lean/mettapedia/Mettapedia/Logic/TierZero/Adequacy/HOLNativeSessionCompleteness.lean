module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeViews
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessLink
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCheckedHealth
-- kernel evaluation of the Controls below, which reduce Array.all and List.mergeSort;
-- neither body is exposed upstream
import all Init.Data.Array.Basic
import all Init.Data.List.Sort.Basic

/-! # Constructing public fixed-world HOL sessions from accepted source receipts

The independent admission evidence concerns only native syntax rows and the
receiver's declaration registry. The source proof supplies the closed result,
its hypotheses and the support of every published handle.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeSessionCompleteness
open Mettapedia.Logic.DerivationGraph Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph HOLNativeInference HOLNativeCompleteness

open HOLNativeHosted (World)
open Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservation (result_on)

/-- Only new type operators and constant occurrences can introduce a
declaration check. The latter must match the receiver's actual type scheme. -/
structure NewRows (reg : HOLNativeSignature.Registry) (before after : Graph) : Prop where
  typeRow : ∀ i row, before.types.size ≤ i → after.types[i]? = some row →
    HOLNativeSignature.typeLicensed reg row = true
  termRow : ∀ i row, before.terms.size ≤ i → after.terms[i]? = some row →
    HOLNativeSignature.termLicensed reg after row = true

theorem newRows_iff (reg : HOLNativeSignature.Registry) (g h : Graph) (growth : Extends g h) :
    NewRows reg g h ↔ HOLNativeHosted.licensedSince reg g.types.size g.terms.size h = true := by
  simp only [HOLNativeHosted.licensedSince,Bool.and_eq_true,HOLNativeHosted.segment_iff]
  constructor
  · intro rows
    exact ⟨⟨growth.types_size_le,fun i older hi => by
      have atRow := Array.getElem?_eq_getElem (xs := h.types) hi
      simp only [atRow,Option.any_some]
      exact rows.typeRow i _ older atRow⟩,
      ⟨growth.terms_size_le,fun i older hi => by
        have atRow := Array.getElem?_eq_getElem (xs := h.terms) hi
        simp only [atRow,Option.any_some]
        exact rows.termRow i _ older atRow⟩⟩
  · rintro ⟨⟨_,types⟩,_,terms⟩
    exact ⟨fun i _ lo atRow => by simpa [atRow] using types i lo (Array.getElem?_eq_some_iff.mp atRow).1,
      fun i _ lo atRow => by simpa [atRow] using terms i lo (Array.getElem?_eq_some_iff.mp atRow).1⟩

/-- A cold inspector can run on the raw address program without a session,
theorem authority or a successful public execution. The only internal stages
are the actual application and abstraction states of the composite rules. -/
structure GraphAdmission (reg : HOLNativeSignature.Registry) (g : Graph) (op : Primitive)
    (ps : List Parts) (h : Graph) : Prop where
  resultRows : (checkTerms h).isSome = true
  stageRows : ∀ k, Stage g op ps k → (checkTerms k).isSome = true
  declarations : NewRows reg g h

/-- Admission evidence can be accumulated from a raw run independently of
the source derivation. A refused raw instruction contributes no proof event. -/
def Admissions (w : World) : State → List Instruction → Prop
  | _, [] => True
  | s, c :: cs => ∀ ps g p, c.parents.mapM (view s) = some ps →
      fireWith graphBinding w.grants s.graph c.rule ps = some (g,p) →
      GraphAdmission w.registry s.graph c.rule ps g ∧ Admissions w (publish s g p c) cs

def applicationStage (g : Graph) (p q : Parts) : Option Graph := do
  let (l,r) ← destEq? g p.conclusion
  let (x,y) ← destEq? g q.conclusion
  let (g',_) ← mkApp g l x
  let (out,_) ← mkApp g' r y
  return out

def abstractionStages (g : Graph) (n : Name) (ty : Id) (p : Parts) : List Graph :=
  match destEq? g p.conclusion with
  | none => []
  | some (l,r) =>
    match HOLNativeTermGraph.abstract g n ty l with
    | none => []
    | some (first,_) => first :: ((HOLNativeTermGraph.abstract first n ty r).map Prod.fst).toList

/-- All internal stages are obtained by running graph operations on actual
operand IDs. The input is also a checkpoint for a primitive with no writes. -/
def checkpoints (g : Graph) (op : Primitive) (ps : List Parts) : List Graph :=
  g :: (match op,ps with
    | .mkComb,[p,q] => (applicationStage g p q).toList
    | .abs n ty,[p] => abstractionStages g n ty p
    | _,_ => [])

theorem stage_mem {g k : Graph} {op : Primitive} {ps : List Parts}
    (stage : Stage g op ps k) : k ∈ checkpoints g op ps := by
  cases stage with
  | start => simp [checkpoints]
  | applications fn arg left right => simp [checkpoints,applicationStage,fn,arg,left,right]
  | abstractLeft eq left => simp [checkpoints,abstractionStages,eq,left]
  | abstractions eq left right => simp [checkpoints,abstractionStages,eq,left,right]

theorem mem_stage {g k : Graph} {op : Primitive} {ps : List Parts}
    (seen : k ∈ checkpoints g op ps) : Stage g op ps k := by
  unfold checkpoints at seen
  rcases List.mem_cons.mp seen with rfl | inside
  · exact .start .. 
  · split at inside
    next p q =>
      have produced : applicationStage g p q = some k := by simpa using inside
      obtain ⟨⟨f,f'⟩,fn,tail⟩ := Option.bind_eq_some_iff.mp produced
      obtain ⟨⟨x,x'⟩,arg,tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨⟨_,_⟩,left,tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨⟨_,_⟩,right,last⟩ := Option.bind_eq_some_iff.mp tail
      cases Option.some.inj last
      exact .applications fn arg left right
    next n ty p =>
      unfold abstractionStages at inside
      split at inside
      · contradiction
      next l r eq =>
        split at inside
        · contradiction
        next first u left =>
          rcases List.mem_cons.mp inside with rfl | tail
          · exact .abstractLeft eq left
          · cases right : HOLNativeTermGraph.abstract first n ty r with
            | none => simp [right] at tail
            | some out =>
              obtain ⟨g2,v⟩ := out
              have same : k = g2 := by simpa [right] using tail
              subst k
              exact .abstractions eq left right
    next => contradiction

/-- Independently replay the finite raw stages with a cold syntax checker and
a receiving registry. This inspector has no public session or certificate
handle and does not compute a source HOL derivation. -/
def coldAudit (w : World) : State → List Instruction → Option State
  | s,[] => some s
  | s,c::cs => do
    let ps ← c.parents.mapM (view s)
    let (h,p) ← fireWith graphBinding w.grants s.graph c.rule ps
    guard ((checkTerms h).isSome && (checkpoints s.graph c.rule ps).all (fun k => (checkTerms k).isSome))
    guard (HOLNativeHosted.licensedSince w.registry s.graph.types.size s.graph.terms.size h)
    coldAudit w (publish s h p c) cs

theorem audit_admits {w : World} {s out : State} {codes : List Instruction}
    (ok : coldAudit w s codes = some out) :
    Admissions w s codes ∧ runDAG w.grants s codes = some out := by
  induction codes generalizing s with
  | nil => exact ⟨trivial,ok⟩
  | cons c cs ih =>
    obtain ⟨ps,parents,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨g,p⟩,raw,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_,syntaxOK,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_,license,rest⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨rows,stages⟩ := Bool.and_eq_true_iff.mp (SummaryChecker.guard_true syntaxOK)
    obtain ⟨types,terms⟩ := Bool.and_eq_true_iff.mp (SummaryChecker.guard_true license)
    have cert : GraphAdmission w.registry s.graph c.rule ps g := ⟨rows,
      fun k stage => List.all_eq_true.mp stages k (stage_mem stage),
      ⟨fun i _ lo read => by
          have seen := ((HOLNativeHosted.segment_iff ..).mp types).2 i lo (Array.getElem?_eq_some_iff.mp read).1
          simpa [read] using seen,
        fun i _ lo read => by
          have seen := ((HOLNativeHosted.segment_iff ..).mp terms).2 i lo (Array.getElem?_eq_some_iff.mp read).1
          simpa [read] using seen⟩⟩
    obtain ⟨admitted,ran⟩ := ih rest
    refine ⟨?_,?_⟩
    · intro qs h q get run
      cases Option.some.inj (get.symm.trans parents)
      cases Option.some.inj (run.symm.trans raw)
      exact ⟨cert,admitted⟩
    · change (_ :: _).foldlM (step _) s = _
      rw [List.foldlM_cons]
      have fired : step w.grants s c = some (publish s g p c) := by simp [step,stepWith,parents,raw]
      rw [fired]
      exact ran

private theorem address_closed (a : Address v g i t) : closedB g i = true := by
  obtain ⟨r⟩ := a
  simp [closedB,r.closed.row]

/-- Every conclusion and hypothesis has an actual closed readback. Every
listed grant is in the receiving bank originally sealed by the session. -/
theorem exact_closed {s : HOLNativeSession.Session w} {ms : Array Sequent} (extent : ms.size ≤ w.grants.size)
    (e : Extends s.store.graph g) (x : Exact v g ms p t) :
    HOLNativeHistory.closedParts g w.grants p = true := by
  simp only [HOLNativeHistory.closedParts,Bool.and_eq_true,List.all_eq_true]
  refine ⟨⟨address_closed x.conclusion,?_⟩,?_⟩
  · intro i member
    obtain ⟨_,_,a⟩ := x.hypotheses.1 i member
    exact address_closed a
  · intro i member
    obtain ⟨_,_,seen⟩ := x.support.1 i member
    have live := lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp seen).1 extent
    have atGrant := Array.getElem?_eq_getElem (xs := w.grants) live
    exact (Option.any_eq_true ..).mpr ⟨_,atGrant,TermInstantiation.receiver_grant_closed w.grants
      s.sealedGrants (s.ancestry.trans e) atGrant⟩

private theorem prepare_on {s : HOLNativeSession.Session w} {code : Instruction} (parents : code.parents.mapM (view s.store) = some ps)
    (raw : fireWith graphBinding w.grants s.store.graph code.rule ps = some (g,p))
    (certificate : GraphAdmission w.registry s.store.graph code.rule ps g) :
    ∃ tx, HOLNativePreservation.prepare s.machine w.grants code = some tx ∧
      tx.next.store = publish s.store g p code ∧ Extends s.store.graph g := by
  have cold := (HOLNativePreservation.issue_accepts_iff s.machine.cache raw).2
    ⟨certificate.resultRows,certificate.stageRows⟩
  obtain ⟨i,issued⟩ := Option.isSome_iff_exists.mp cold
  have stores := Prod.mk.inj (Option.some.inj (i.native.symm.trans raw))
  let tx : HOLNativePreservation.Transition s.machine w.grants code := ⟨ps,parents,i⟩
  refine ⟨tx,?_,?_,stores.1 ▸ i.evolution.grows⟩
  · change code.parents.mapM (view s.machine.store) = some ps at parents
    simp [HOLNativePreservation.prepare,result_on parents,issued,tx]
  · change publish s.store i.graph i.parts code = _
    rw [stores.1,stores.2]

/-- Actual cached issuance from a raw primitive and its independently
represented source result. Agreement includes the published occurrence. -/
theorem issue_of_source {s : HOLNativeSession.Session w} {ms : Array Sequent} {c : Instruction}
    (extent : ms.size ≤ w.grants.size) (parents : c.parents.mapM (view s.store) = some ps)
    (raw : fireWith graphBinding w.grants s.store.graph c.rule ps = some (g,p))
    (certificate : GraphAdmission w.registry s.store.graph c.rule ps g)
    (source : Exact v g ms p t) :
    ∃ out, s.issue c = some out ∧ out.store = publish s.store g p c ∧ out.frames = s.frames := by
  obtain ⟨tx,prepared,store,e⟩ := prepare_on parents raw certificate
  have license := (newRows_iff _ _ _ e).1 certificate.declarations
  have canon : Exact v g ms ⟨canonicalSet p.hypotheses,p.conclusion,canonicalSet p.grants⟩ t :=
    ⟨source.conclusion,source.hypotheses.canonical,source.support.canonical⟩
  have closed := exact_closed extent e canon
  have usable : (view tx.next.store s.store.proofs.size).any
      (HOLNativeHistory.closedParts tx.next.store.graph w.grants) = true := by
    rw [store,viewNewest]
    exact closed
  have licensed : HOLNativeHosted.licensedSince w.registry s.store.graph.types.size s.store.graph.terms.size
      tx.next.store.graph = true := by rw [store]; exact license
  unfold HOLNativeSession.Session.issue
  change HOLNativeHosted.licensedSince w.registry s.machine.store.graph.types.size s.machine.store.graph.terms.size
    tx.next.store.graph = true at licensed
  change (view tx.next.store s.machine.store.proofs.size).any _ = true at usable
  simp only [prepared,bind,Option.bind_some,licensed,guard_true,usable]
  exact ⟨_,rfl,store,rfl⟩

private theorem cache_keys (s : HOLNativeSession.Session w) : checkTypeKeys s.store.graph = true := by
  obtain ⟨_,keys,_⟩ := Option.bind_eq_some_iff.mp s.machine.cache.checked
  exact (Bool.and_eq_true_iff.mp (SummaryChecker.guard_true keys)).1

/-- Acceptance starts at an arbitrary admitted prefix. The source executor
constructs each primitive. The independent graph checks authorize the real
receiver, and its actual store records precisely the submitted new journal. -/
theorem source_history {s : HOLNativeSession.Session w} {ms : Array Sequent} {policy : AxiomPolicy}
    [DecidablePred policy] (extent : ms.size ≤ w.grants.size)
    (roles : Roles v s.store.graph) (prefixRows : Aligned v ms s.store initial)
    (link : List.Forall₂ (RowLink v s.store.graph ms w.grants) codes receipts)
    (source : replayFrom (ruleWitness policy) initial receipts = some final)
    (admission : Admissions w s.store codes) :
    ∃ out, codes.foldlM HOLNativeSession.Session.issue s = some out ∧
      Aligned v ms out.store final ∧ identityOf out.store = identityOf s.store ++ codes ∧
      out.frames = s.frames := by
  induction receipts generalizing s initial codes with
  | nil =>
    cases link; cases Option.some.inj source
    exact ⟨s,rfl,prefixRows,by simp,rfl⟩
  | cons r rs ih =>
    cases link with | @cons c _ cs _ link remaining =>
      obtain ⟨next,run,remainingSource⟩ := Option.bind_eq_some_iff.mp source
      obtain ⟨parents,accept,rfl⟩ := (ProofSystem.node_replay_iff policy initial next r).mp run
      obtain ⟨ps,selected,matched⟩ := lookup_exact prefixRows parents
      have actual : c.parents.mapM (view s.store) = some ps := link.parents ▸ selected
      obtain ⟨g,p,raw,_,e,meaning⟩ := event_complete (checked_healthy s.machine.cache.checked).1
        (cache_keys s) roles link.operation matched accept
      obtain ⟨cert,more⟩ := admission ps g p actual raw
      obtain ⟨mid,fired,state,stack⟩ := issue_of_source extent actual raw cert meaning
      have later : List.Forall₂ (RowLink v mid.store.graph ms w.grants) cs rs := by
        rw [state]
        exact remaining.imp (fun _ _ row => ⟨row.operation.later e (prepared_named_stable link.operation raw),
          row.parents,row.origin⟩)
      have observed : Aligned v ms mid.store (initial.push r.conclusion) := by
        rw [state]
        exact prefixRows.publish e meaning c
      have roles' : Roles v mid.store.graph := by rw [state]; exact roles.later e
      have rest : Admissions w mid.store cs := state ▸ more
      obtain ⟨out,finish,aligned,log,frames⟩ := ih roles' observed later remainingSource rest
      refine ⟨out,?_,aligned,?_,frames.trans stack⟩
      · rw [List.foldlM_cons,fired]
        exact finish
      · rw [log,state]
        simp [identityOf,publish,List.append_assoc]

private theorem issued_observation {s out : HOLNativeSession.Session w} {c : Instruction}
    (issued : s.issue c = some out) :
    step w.grants s.store c = some out.store ∧ out.frames = s.frames := by
  obtain ⟨tx,_,more⟩ := Option.bind_eq_some_iff.mp issued
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
  split at more
  · cases Option.some.inj more
    exact ⟨tx.native,rfl⟩
  · contradiction

/-- The independent inspector accepts every actual public publication.
Both the internal stages and the final cold bank are reconstructed from the
cached issuer's measured growth, including when a cached result is reused. -/
theorem public_audited {s out : HOLNativeSession.Session w} {cs : List Instruction}
    (publicRun : cs.foldlM HOLNativeSession.Session.issue s = some out) :
    coldAudit w s.store cs = some out.store := by
  induction cs generalizing s with
  | nil => cases Option.some.inj publicRun; rfl
  | cons c cs ih =>
    obtain ⟨mid,fired,rest⟩ := Option.bind_eq_some_iff.mp publicRun
    obtain ⟨tx,_,more⟩ := Option.bind_eq_some_iff.mp fired
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
    split at more
    · cases Option.some.inj more
      have last : (checkTerms tx.issued.graph).isSome = true := by rw [tx.issued.cache.checked]; rfl
      have banks : (checkpoints s.store.graph c.rule tx.parents).all (fun k => (checkTerms k).isSome) = true := by
        apply List.all_eq_true.mpr
        intro k member
        obtain ⟨rows,done,_⟩ := tx.issued.stages k (mem_stage member)
        rw [done]; rfl
      have license := HOLNativeSession.issue_licensed s c fired
      change HOLNativeHosted.licensedSince w.registry s.store.graph.types.size s.store.graph.terms.size
        tx.issued.graph = true at license
      have tail := ih rest
      change coldAudit w (publish s.store tx.issued.graph tx.issued.parts c) cs = some out.store at tail
      unfold coldAudit
      simp only [tx.found,tx.issued.native,bind,Option.bind_some,last,banks,
        Bool.and_self,license,guard_true,pure]
      exact tail
    · contradiction

protected theorem program_projects {s out : HOLNativeSession.Session w} {cs : List Instruction}
    (issued : cs.foldlM HOLNativeSession.Session.issue s = some out) :
    runDAG w.grants s.store cs = some out.store := by
  induction cs generalizing s with
  | nil => cases Option.some.inj issued; rfl
  | cons c cs ih =>
    obtain ⟨next,ok,more⟩ := Option.bind_eq_some_iff.mp issued
    change (_ :: _).foldlM (step _) _ = _
    rw [List.foldlM_cons,(issued_observation ok).1]
    exact ih more
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeSessionCompleteness (program_projects)

private theorem flat_program (linked : Linked keys fs cs) (s : HOLNativeSession.Session w) :
    fs.foldlM (fun t r => HOLNativeSession.Session.flat t keys r) s =
      cs.foldlM HOLNativeSession.Session.issue s := by
  induction linked generalizing s with
  | nil => rfl
  | @cons f k fs cs selected _ ih =>
    simp only [List.foldlM_cons,HOLNativeSession.flat_dag s keys f k selected]
    change (s.issue _).bind _ = (s.issue _).bind _
    cases s.issue ⟨k,f.parents,f.origin⟩ with
    | none => rfl
    | some mid => exact ih mid

private theorem reset (s : HOLNativeSession.Session w) (empty : s.frames = []) : s.withFrames [] = s := by
  cases s; cases empty; rfl

private theorem frames_program {s : HOLNativeSession.Session w} {cs : List Instruction}
    (empty : s.frames = []) :
    HOLNativeSession.frameRun s (cs.flatMap frameBlock) = cs.foldlM HOLNativeSession.Session.issue s := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    change ((c::cs).flatMap frameBlock).foldlM _ s = _
    rw [List.flatMap_cons,List.foldlM_append,List.foldlM_cons]
    change (HOLNativeSession.frameRun s (frameBlock c)).bind _ = (s.issue c).bind _
    rw [HOLNativeSession.completed_frame,empty]
    cases fired : s.issue c with
    | none => rfl
    | some mid =>
      have nextEmpty := (issued_observation fired).2.trans empty
      change HOLNativeSession.frameRun (mid.withFrames []) _ = _
      rw [reset mid nextEmpty]
      exact ih nextEmpty

/-- All three public programs, the independent cold inspector and the bare
native program agree on the complete physical store. The source's ordered
occurrence log and every theorem in the final cache are retained. -/
theorem source_triangle {s : HOLNativeSession.Session w} {ms : Array Sequent} {policy : AxiomPolicy}
    [DecidablePred policy] (extent : ms.size ≤ w.grants.size) (empty : s.frames = [])
    (roles : Roles v s.store.graph) (prefixRows : Aligned v ms s.store initial)
    (link : List.Forall₂ (RowLink v s.store.graph ms w.grants) codes receipts)
    (source : replayFrom (ruleWitness policy) initial receipts = some final)
    (audit : coldAudit w s.store codes = some audited)
    (flat : Linked keys fs codes) :
    ∃ out, codes.foldlM HOLNativeSession.Session.issue s = some out ∧
      fs.foldlM (fun t r => HOLNativeSession.Session.flat t keys r) s = some out ∧
      HOLNativeSession.frameRun s (codes.flatMap frameBlock) = some out ∧
      out.store = audited ∧ Aligned v ms out.store final ∧
      identityOf out.store = identityOf s.store ++ codes ∧ out.frames = [] := by
  obtain ⟨admit,raw⟩ := audit_admits audit
  obtain ⟨out,run,h,ids,frames⟩ := source_history extent roles prefixRows link source admit
  exact ⟨out,run,(flat_program flat s).trans run,(frames_program empty).trans run,
    Option.some.inj ((program_projects run).symm.trans raw),h,ids,frames.trans empty⟩

/-- On statically linked, accepted source histories the independent cold
inspector gives the exact success and refusal domain of public issuance. -/
theorem source_domain {s : HOLNativeSession.Session w} {ms : Array Sequent} {policy : AxiomPolicy}
    [DecidablePred policy] (extent : ms.size ≤ w.grants.size)
    (roles : Roles v s.store.graph) (prefixRows : Aligned v ms s.store initial)
    (link : List.Forall₂ (RowLink v s.store.graph ms w.grants) codes receipts)
    (source : replayFrom (ruleWitness policy) initial receipts = some final) :
    (codes.foldlM HOLNativeSession.Session.issue s).isSome = (coldAudit w s.store codes).isSome := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    obtain ⟨out,run⟩ := Option.isSome_iff_exists.mp yes
    exact Option.isSome_iff_exists.mpr ⟨_,public_audited run⟩
  · intro yes
    obtain ⟨out,run⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨next,accepted,_⟩ := source_history extent roles prefixRows link source (audit_admits run).1
    exact Option.isSome_iff_exists.mpr ⟨next,accepted⟩

protected theorem fresh_session (w : World) (licensed : HOLNativeHosted.licensedGraph w.registry w.initial = true)
    (admitted : (admitSyntax w.initial).isSome = true) (sealedRows : w.grants.all (isBoolean w.initial) = true) :
    ∃ s, HOLNativeSession.start w = some s ∧ s.store = ⟨w.initial,#[],#[]⟩ ∧ s.frames = [] := by
  have cold := (HOLNativePreservation.start_iff w.initial).trans admitted
  obtain ⟨cache,ok⟩ := Option.isSome_iff_exists.mp cold
  unfold HOLNativeSession.start
  simp [licensed,sealedRows,ok]
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeSessionCompleteness (fresh_session)

/-- A proof-producing static link at the submitted initial syntax, the
independent HOL source checker and a cold graph audit suffice at the public
entry point. The receiving registry and sealed grant vector are explicit. -/
theorem linked_triangle {v ms cert} {policy : AxiomPolicy} [DecidablePred policy]
    (x : Link.Checked v ms cert) (reg : HOLNativeSignature.Registry)
    (extent : ms.size ≤ x.image.grants.size)
    (licensed : HOLNativeHosted.licensedGraph reg x.image.graph = true)
    (admitted : (admitSyntax x.image.graph).isSome = true)
    (sealedRows : x.image.grants.all (isBoolean x.image.graph) = true)
    (source : (ProofSystem.checker policy).check claim cert = true)
    (audit : coldAudit ⟨reg,x.image.graph,x.image.grants⟩ ⟨x.image.graph,#[],#[]⟩
      (x.image.events.map Compiler.Event.code) = some observed)
    (flat : Linked keys fs (x.image.events.map Compiler.Event.code)) :
    let cs := x.image.events.map Compiler.Event.code
    let w : World := ⟨reg,x.image.graph,x.image.grants⟩
    ∃ s out parts, HOLNativeSession.start w = some s ∧
      cs.foldlM HOLNativeSession.Session.issue s = some out ∧
      fs.foldlM (fun t r => HOLNativeSession.Session.flat t keys r) s = some out ∧
      HOLNativeSession.frameRun s (cs.flatMap frameBlock) = some out ∧
      out.store = observed ∧ view observed x.image.root = some parts ∧
      Exact v observed.graph ms parts claim ∧ identityOf observed = cs ∧ out.frames = [] := by
  dsimp only
  let w : World := ⟨reg,x.image.graph,x.image.grants⟩
  obtain ⟨s,start,st,em⟩ := fresh_session w licensed admitted sealedRows
  obtain ⟨cache,ran,root⟩ := (ProofSystem.checker_check_iff policy ..).mp source
  have initial : Aligned v ms s.store #[] := by rw [st]; exact ⟨rfl,by simp⟩
  have roles : Roles v s.store.graph := by rw [st]; exact x.roles
  have rows : List.Forall₂ (RowLink v s.store.graph ms w.grants) (x.image.events.map Compiler.Event.code)
      cert.1 := by rw [st]; exact x.rows
  obtain ⟨out,dag,fl,fr,same,aligned,journal,empty⟩ := source_triangle (w := w) extent em roles initial rows
    ran (st ▸ audit) flat
  obtain ⟨p,seen,meaning⟩ := aligned.row cert.2 claim root
  refine ⟨s,out,p,start,dag,fl,fr,same,?_,?_,?_,empty⟩
  · rw [←same,x.root]; exact seen
  · rw [←same]; exact meaning
  · rw [←same,journal,st]; rfl

namespace Controls

def x := Name.global "x"

def testWorld : World :=
  { registry := ⟨#[2,0],#[3]⟩
    initial := {
      types := #[.var (.global "A"),.op 1 [],.op 0 [0,1],.op 0 [0,2]]
      terms := #[⟨.free x 1,1,0⟩] }
    grants := #[] }

def script : List Instruction :=
  [⟨.assume 0,[],("public",0)⟩,⟨.refl 0,[],("public",1)⟩,
   ⟨.trans,[1,1],("public",2)⟩,⟨.abs x 1,[2],("public",3)⟩]

def publicTrace : Option Bool := do
  let s ← HOLNativeSession.start testWorld
  let cold ← coldAudit testWorld s.store script
  let hot ← script.foldlM HOLNativeSession.Session.issue s
  let tape ← HOLNativeSession.frameRun s (script.flatMap frameBlock)
  let root ← view cold 3
  return hot.store.proofs == cold.proofs && tape.store.sequents == cold.sequents &&
    tape.store.graph.terms == cold.graph.terms && root.hypotheses.isEmpty &&
    (← cold.proofs[2]?).parents == [1,1] && (← cold.proofs[3]?).origin == ("public",3)

theorem shared_and_scoped_publication : publicTrace = some true := by decide +kernel

/-- Two independent refusals. The weak raw proof lookup succeeds in both
examples. In the first, the receiver refuses the type of the newly allocated
equality constant. In the second, an uncited row lies about its binder depth. -/
def boundaries : Option Bool := do
  let s ← HOLNativeSession.start testWorld
  let forged := {testWorld with registry := {testWorld.registry with schemes := #[1]}}
  let corrupt : Graph := {testWorld.initial with terms := testWorld.initial.terms.push ⟨.bound 0 1,1,0⟩}
  let poisoned := {s.store with graph := corrupt}
  let a := [⟨Primitive.refl 0,[],("registry",0)⟩]
  let b := [⟨Primitive.assume 0,[],("unused-row",0)⟩]
  return (runDAG forged.grants s.store a).isSome && (coldAudit forged s.store a).isNone &&
    (runDAG testWorld.grants poisoned b).isSome && (coldAudit testWorld poisoned b).isNone &&
    (HOLNativeSession.start {testWorld with initial := corrupt}).isNone &&
    (s.issue ⟨.axiom 0,[],("missing-grant",0)⟩).isNone

theorem raw_acceptance_requires_graph_and_registry_checks : boundaries = some true := by decide +kernel

end Controls

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeSessionCompleteness
