module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessSource

/-! # Exact acceptance by the native receiver's intermediate claim guards

Every source assertion and the independently supplied final claim are compared
against the actual issued handles, even for an unused suffix. Sharing remains
observable through the ordered physical occurrence log. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight Mettapedia.Logic.DerivationGraph
open HOLNativeTermGraph HOLNativeInference Compiler

private theorem strict_dedup (xs : List Nat) (sorted : xs.Pairwise (· ≤ ·)) : xs.eraseDups.Pairwise (· < ·) := by
  match xs with
  | [] => simp
  | x :: rest =>
    rw [List.eraseDups_cons,List.pairwise_cons]
    obtain ⟨lower,tail⟩ := List.pairwise_cons.mp sorted
    refine ⟨?_,strict_dedup _ (tail.sublist (List.filter_sublist ..))⟩
    intro y member
    have old : y ∈ rest.filter (fun b => !(b == x)) := by simpa using member
    obtain ⟨present,ne⟩ := List.mem_filter.mp old
    have neq : y ≠ x := by simpa using ne
    exact lt_of_le_of_ne (lower _ present) (Ne.symm neq)
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem canonical_sorted (xs : List Id) : (canonicalSet xs).SortedLT :=
  (strict_dedup _ (List.sortedLE_mergeSort (l := xs)).pairwise).sortedLT

private theorem canon_eq {xs ys : List Id} (same : ∀ i, i ∈ xs ↔ i ∈ ys) : canonicalSet xs = canonicalSet ys :=
  (canonical_sorted xs).eq_of_mem_iff (canonical_sorted ys) (by simpa using same)

private theorem sameMembers {T : Type} {R : Id → T → Prop} {xs ys : List Id} {ts : Finset T}
    (l : Correspond R xs ts) (r : Correspond R ys ts) (unique : ∀ {i j t}, R i t → R j t → i = j) :
    ∀ i, i ∈ xs ↔ i ∈ ys := by
  intro i
  constructor
  · intro hi
    obtain ⟨t,mt,lt⟩ := l.1 i hi
    obtain ⟨j,mj,rt⟩ := r.2 t mt
    exact (unique lt rt).symm ▸ mj
  · intro hi
    obtain ⟨t,mt,rt⟩ := r.1 i hi
    obtain ⟨j,mj,lt⟩ := l.2 t mt
    exact (unique rt lt).symm ▸ mj

private theorem exact_fields {v g ms p q t} (h : Healthy g) (uniqueGrants : ms.toList.Nodup)
    (l : Exact v g ms p t) (r : Exact v g ms q t) :
    p.conclusion = q.conclusion ∧ canonicalSet p.hypotheses = canonicalSet q.hypotheses ∧ canonicalSet p.grants = canonicalSet q.grants := by
  refine ⟨(Address.iff h l.conclusion r.conclusion).mpr rfl,
    canon_eq (sameMembers l.hypotheses r.hypotheses (fun x y => (Address.iff h x y).mpr rfl)),?_⟩
  apply canon_eq (sameMembers l.support r.support ?_)
  intro i j s a b
  have ra : ms.toList[i]? = some s := by simpa using a
  have rb : ms.toList[j]? = some s := by simpa using b
  obtain ⟨_,ia⟩ := List.getElem?_eq_some_iff.mp ra
  obtain ⟨_,ib⟩ := List.getElem?_eq_some_iff.mp rb
  exact uniqueGrants.getElem_inj_iff.mp (ia.trans ib.symm)

private def Normal (s : State) : Prop := ∀ i < s.proofs.size, ∃ p, view s i = some p ∧
  p.hypotheses = canonicalSet p.hypotheses ∧ p.grants = canonicalSet p.grants

private theorem canon_again (xs : List Id) : canonicalSet xs = canonicalSet (canonicalSet xs) :=
  canon_eq (by simp)

private theorem Normal.publish (old : Normal s) (g : Graph) (p : Parts) (c : Instruction) :
    Normal (publish s g p c) := by
  intro i live
  by_cases earlier : i < s.proofs.size
  · obtain ⟨x,seen,hh,hg⟩ := old i earlier
    exact ⟨_,viewOlder seen g p c,hh,hg⟩
  · have eq : i = s.proofs.size := by
      have bound : i < s.proofs.size+1 := by simpa [HOLNativeInference.publish] using live
      omega
    subst i
    exact ⟨_,viewNewest s g p c,canon_again _,canon_again _⟩

private theorem execution_preserves {gs s es out} (old : Normal s) (run : runDAG gs s es = some out) :
    Interns s.graph out.graph ∧ Normal out := by
  induction es generalizing s with
  | nil => cases Option.some.inj run; exact ⟨.refl,old⟩
  | cons c cs ih =>
    obtain ⟨middle,one,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨parents,_,next⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨⟨g,p⟩,fire,done⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj done
    obtain ⟨ext,valid⟩ := ih (old.publish g p c) rest
    exact ⟨(fire_growth fire).trans ext,valid⟩

private theorem accept_agreement {v ms s t i actual expected} (h : Healthy s.graph) (grants : ms.toList.Nodup)
    (normal : Normal s) (live : i < s.proofs.size) (seen : view s i = some actual)
    (got : Exact v s.graph ms actual t) (wanted : Exact v s.graph ms expected t) : accepts s i expected = true := by
  obtain ⟨p,found,hs,gs⟩ := normal i live
  cases Option.some.inj (found.symm.trans seen)
  obtain ⟨c,hyp,ax⟩ := exact_fields h grants got wanted
  unfold accepts
  rw [found]
  simp [← hyp,← ax,← c,← hs,← gs]

/-- Strict comparison against every submitted claim is independent of later
schema-only allocations at the receiver. It also checks unused occurrences. -/
theorem AuthoredImage.guards {v ms claim cert} {policy : AxiomPolicy} [DecidablePred policy]
    (x : AuthoredImage v ms claim cert) (uniqueGrants : ms.toList.Nodup)
    (source : (ProofSystem.checker policy).check claim cert = true)
    (performed : runDAG x.linked.image.grants ⟨x.linked.image.graph,#[],#[]⟩
      (x.linked.image.events.map Event.code) = some target) :
    x.linked.image.events.zipIdx.all (fun e => accepts target e.2 e.1.expected) = true ∧
    accepts target x.linked.image.root x.linked.image.expected = true := by
  let img := x.linked.image
  obtain ⟨final,sourceRun,root⟩ := (ProofSystem.checker_check_iff policy ..).mp source
  have start : Aligned v ms ⟨img.graph,#[],#[]⟩ #[] := ⟨rfl,by simp⟩
  obtain ⟨out,run,aligned,good,log⟩ := history_complete x.linked.healthy x.linked.keys x.linked.roles start x.linked.rows sourceRun
  have sameOut : out = target := Option.some.inj (run.symm.trans performed)
  subst target
  have emptyNorm : Normal (⟨img.graph,#[],#[]⟩ : State) := by simp [Normal]
  obtain ⟨growth,normalized⟩ := execution_preserves emptyNorm run
  have cache : final.toList = cert.1.map (fun row : ProofExecution.Receipt => row.conclusion) := by
    have fact := replayFrom_toList (ruleWitness policy) (cache := #[]) (nodes := cert.1) sourceRun
    exact fact.trans (List.nil_append _)
  have guardAll : img.events.zipIdx.all (fun (ev,i) => accepts out i ev.expected) = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    have found := List.mem_zipIdx_iff_getElem?.mp mem
    obtain ⟨r,rr,emitted⟩ := atPair x.emitted.flip (i := entry.2) found
    have src : final[entry.2]? = some r.conclusion := by
      have inList : final.toList[entry.2]? = some r.conclusion := by rw [cache]; simp [rr]
      simpa using inList
    obtain ⟨p,seen,rep⟩ := aligned.row _ _ src
    exact accept_agreement good uniqueGrants normalized (aligned.size.symm ▸ (Array.getElem?_eq_some_iff.mp src).1)
      seen rep (emitted.expected.later growth.grows)
  obtain ⟨p,seen,rep⟩ := aligned.row _ _ root
  have rootGuard := accept_agreement good uniqueGrants normalized (aligned.size.symm ▸ (Array.getElem?_eq_some_iff.mp root).1)
    seen rep (x.expectation.later growth.grows)
  exact ⟨guardAll,x.linked.root.symm ▸ rootGuard⟩

/-- End-to-end source acceptance constructs the concrete compiled packet and
passes every guard of the strict executable receiver. -/
theorem source_replay {v ms claim cert ops} {policy : AxiomPolicy} [DecidablePred policy]
    (domain : SourceDomain v ms claim cert ops) (source : (ProofSystem.checker policy).check claim cert = true) :
    ∃ img out p, Compiler.compile v ms claim cert = some img ∧ Compiler.replay img = some out ∧
      view out img.root = some p ∧ Exact v out.graph ms p claim ∧ identityOf out = img.events.map Event.code := by
  obtain ⟨x,compiled⟩ := compile_complete domain source
  obtain ⟨out,p,run,_,_,found,meaning,ids⟩ := x.linked.transport source
  obtain ⟨all,root⟩ := x.guards domain.grants source run
  exact ⟨x.linked.image,out,p,compiled,by simp [Compiler.replay,run,all,root,guard],found,meaning,ids⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
