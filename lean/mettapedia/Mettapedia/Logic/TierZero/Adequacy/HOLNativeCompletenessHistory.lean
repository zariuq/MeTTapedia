module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessEvent
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservationPrimitives

/-! # Constructive completeness for finite prepared HOL proof histories

The source proof executor supplies the only acceptance premise. The static
link describes syntax, provenance, ordered citations and grant identity at
the initial graph. Every theorem handle, including all intermediate handles
and repeated references, is constructed during native replay.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight Mettapedia.Logic.DerivationGraph
open HOLNativeTermGraph HOLNativeInference Compiler

structure RowLink (v : Vocabulary) (g : Graph) (ms : Array Sequent) (gs : Array Id)
    (code : Instruction) (r : ProofExecution.Receipt) : Prop where
  operation : Prepared v g ms gs code.rule r.witness
  parents : code.parents = r.parents
  origin : code.origin = r.origin

structure Aligned (v : Vocabulary) (ms : Array Sequent) (s : State) (cache : Array Theorem) : Prop where
  size : s.proofs.size = cache.size
  row : ∀ (i : Nat) t, cache[i]? = some t → ∃ p, view s i = some p ∧ Exact v s.graph ms p t

def identityOf (s : State) : List Instruction :=
  s.proofs.toList.map fun row => ⟨row.rule,row.parents,row.origin⟩

theorem fire_growth {gs g op ps out q}
    (ok : fireWith graphBinding gs g op ps = some (out,q)) : Interns g out := by
  cases op <;> try exact HOLNativePreservation.simpleGrowth (by trivial) ok
  case abs =>
    cases ps <;> try contradiction
    rename_i p tail
    cases tail <;> try contradiction
    obtain ⟨_,_,p1⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_⟩,_,p2⟩ := Option.bind_eq_some_iff.mp p1
    obtain ⟨⟨_,_⟩,l,p3⟩ := Option.bind_eq_some_iff.mp p2
    obtain ⟨⟨_,_⟩,r,p4⟩ := Option.bind_eq_some_iff.mp p3
    obtain ⟨⟨_,_⟩,eq,p5⟩ := Option.bind_eq_some_iff.mp p4
    cases Option.some.inj p5
    exact (((HOLNativePreservation.intern_abstract l).trans (HOLNativePreservation.intern_abstract r)).trans (intern_mkEq eq))
  cases ps <;> try contradiction
  rename_i p ps
  cases ps <;> try contradiction
  rename_i a ps
  cases ps <;> try contradiction
  obtain ⟨⟨_,_⟩,_,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨_,_⟩,l,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨_,_⟩,r,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨_,_⟩,eq,next⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj next
  exact (((intern_mkApp l).trans (intern_mkApp r)).trans (intern_mkEq eq))

theorem prepared_named_stable {v ms gs g op req ps out q} (_ready : Prepared v g ms gs op req)
    (ok : fireWith graphBinding gs g op ps = some (out,q)) : g.named = out.named := (fire_growth ok).names

theorem lookup_exact {v ms s cache ids ts} (r : Aligned v ms s cache)
    (read : lookupPremises cache ids = some ts) :
    ∃ ps, ids.mapM (view s) = some ps ∧ List.Forall₂ (Exact v s.graph ms) ps ts := by
  induction ids generalizing ts with
  | nil => cases Option.some.inj read; exact ⟨[],rfl,.nil⟩
  | cons i is ih =>
    obtain ⟨t,here,next⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨rest,rr,last⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj last
    obtain ⟨p,h,rel⟩ := r.row i t here
    obtain ⟨ps,tail,all⟩ := ih rr
    exact ⟨p :: ps,by simp [List.mapM_cons,h,tail],.cons rel all⟩

theorem viewOlder {s : State} {i : Id} {p : Parts} (seen : view s i = some p)
    (g : Graph) (new : Parts) (c : Instruction) : view (publish s g new c) i = some p := by
  obtain ⟨node,r,tail⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨st,k,endp⟩ := Option.bind_eq_some_iff.mp tail
  have early := (Array.getElem?_eq_some_iff.mp r).1
  let row : SequentNode := ⟨canonicalSet new.hypotheses,new.conclusion⟩
  have valid := internBy_retains id s.sequents row k
  have old : (publish s g new c).proofs[i]? = some node := by
    change (s.proofs.push _)[i]? = some node
    rw [Array.getElem?_push_lt early]
    simpa [Array.getElem?_eq_getElem early] using r
  have stRead : (publish s g new c).sequents[node.statement]? = some st := valid
  simpa [view,old,stRead] using (Option.some.inj endp)

theorem viewNewest (s : State) (g : Graph) (p : Parts) (c : Instruction) :
    view (publish s g p c) s.proofs.size = some ⟨canonicalSet p.hypotheses,p.conclusion,canonicalSet p.grants⟩ := by
  let row : SequentNode := ⟨canonicalSet p.hypotheses,p.conclusion⟩
  have read : (intern s.sequents row).1[(intern s.sequents row).2]? = some row := by
    simpa [intern] using internBy_key id s.sequents row
  dsimp only [row] at read
  simp [view,publish,read]

theorem Aligned.publish {v ms s cache g p th} (rel : Aligned v ms s cache) (e : Extends s.graph g)
    (x : Exact v g ms p th) (code : Instruction) : Aligned v ms (publish s g p code) (cache.push th) := by
  refine ⟨by simp [HOLNativeInference.publish,rel.size],?_⟩
  intro i t read
  by_cases last : i = cache.size
  · subst i
    have same : th = t := by simpa using read
    subst t
    exact ⟨⟨canonicalSet p.hypotheses,p.conclusion,canonicalSet p.grants⟩,rel.size ▸ viewNewest s g p code,
      x.conclusion,x.hypotheses.canonical,x.support.canonical⟩
  · obtain ⟨r,old,rt⟩ := rel.row i t (by simpa [Array.getElem?_push,last] using read)
    exact ⟨r,viewOlder old g p code,rt.later e⟩

/-- All source events from an arbitrary verified prefix have actual native
successors. The resulting proof store retains the complete occurrence log. -/
theorem history_complete {v ms gs s cache final codes receipts} {policy : AxiomPolicy} [DecidablePred policy]
    (h : Healthy s.graph) (typeKeys : checkTypeKeys s.graph = true) (roles : Roles v s.graph) (rel : Aligned v ms s cache)
    (link : List.Forall₂ (RowLink v s.graph ms gs) codes receipts)
    (source : replayFrom (ruleWitness policy) cache receipts = some final) :
    ∃ out, runDAG gs s codes = some out ∧ Aligned v ms out final ∧ Healthy out.graph ∧
      identityOf out = identityOf s ++ codes := by
  induction receipts generalizing s cache codes with
  | nil =>
    cases link; cases Option.some.inj source
    exact ⟨s,rfl,rel,h,by simp⟩
  | cons r rs ih =>
    cases link with | @cons c _ cs _ link more =>
      obtain ⟨next,run,remaining⟩ := Option.bind_eq_some_iff.mp source
      obtain ⟨parents,accept,rfl⟩ := (ProofSystem.node_replay_iff policy cache next r).mp run
      obtain ⟨ps,selected,matched⟩ := lookup_exact rel parents
      obtain ⟨g,p,issued,healthy,ext,meaning⟩ := event_complete h typeKeys roles link.operation matched accept
      have names := prepared_named_stable link.operation issued
      let mid := publish s g p c
      have raw : step gs s c = some mid := by simp [step,stepWith,link.parents,selected,issued,mid]
      have linked : List.Forall₂ (RowLink v mid.graph ms gs) cs rs := more.imp
        (fun _ _ row => ⟨row.operation.later ext names,row.parents,row.origin⟩)
      obtain ⟨out,finish,result,hend,ids⟩ := ih healthy (HOLNativePreservation.fire_typeKeys h.canonical typeKeys issued) (roles.later ext) (rel.publish ext meaning c) linked remaining
      refine ⟨out,?_,result,hend,?_⟩
      · change (_ :: _).foldlM (step gs) s = some out
        rw [List.foldlM_cons,raw]
        exact finish
      · simpa [identityOf,mid,publish,List.append_assoc] using ids

/-- Root, hypotheses and exact axiom support carry across all three evaluators.
The native program is linked through actual operands, parents and origins. -/
theorem triangle_complete {v ms gs g codes receipts claim root keys fs} {policy : AxiomPolicy} [DecidablePred policy]
    (h : Healthy g) (typeKeys : checkTypeKeys g = true) (roles : Roles v g) (rows : List.Forall₂ (RowLink v g ms gs) codes receipts)
    (flat : HOLNativeInference.Linked keys fs codes)
    (source : (ProofSystem.checker policy).check claim (receipts,root) = true) :
    ∃ out p, runDAG gs ⟨g,#[],#[]⟩ codes = some out ∧ runFlat gs keys ⟨g,#[],#[]⟩ fs = some out ∧
      runFrames gs ⟨g,#[],#[]⟩ (codes.flatMap frameBlock) = some out ∧
      view out root = some p ∧ Exact v out.graph ms p claim ∧ identityOf out = codes := by
  obtain ⟨final,run,accepted⟩ := (ProofSystem.checker_check_iff policy ..).mp source
  have initial : Aligned v ms ⟨g,#[],#[]⟩ #[] := ⟨rfl,by simp⟩
  obtain ⟨out,dag,aligned,_,log⟩ := history_complete h typeKeys roles initial rows run
  obtain ⟨p,seen,proof⟩ := aligned.row root claim accepted
  obtain ⟨first,last⟩ := concrete_triangle gs flat ⟨g,#[],#[]⟩
  exact ⟨out,p,dag,first.trans dag,last.symm.trans dag,seen,proof,by simpa [identityOf] using log⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
