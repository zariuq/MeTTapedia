module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessAuthored

/-! # Constructing the native image of an accepted source proof history

The domain contains only source judgments, the selected symbol vocabulary
and a finite receiver grant manifest. It has no graph addresses, native
instruction success, warmed tables, or target-side proof obligations.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight Mettapedia.Logic.DerivationGraph
open Mettapedia.OSLF.Binding.WireCodec.Binary
open HOLNativeTermGraph HOLNativeInference Compiler

structure ClaimForm (v : Vocabulary) (ops : Builtins) (ms : Array Sequent) (t : Theorem) : Prop where
  conclusion : ClosedForm v ops t.sequent.concl
  hypotheses : ∀ s ∈ t.sequent.hyp, ClosedForm v ops s
  support : ∀ q ∈ t.axioms, q ∈ ms.toList

def GrantForm (v : Vocabulary) (ops : Builtins) (q : Sequent) :=
  q.hyp = ∅ ∧ q.concl.IsBool ∧ ClosedForm v ops q.concl

private theorem corresponding {I T : Type} [DecidableEq T] {R : I → T → Prop} {ids ts}
    (pairs : List.Forall₂ R ids ts) : Correspond R ids ts.toFinset := by
  induction pairs with
  | nil => simp [Correspond]
  | cons h _ ih =>
    obtain ⟨toT,toI⟩ := ih
    constructor
    · intro i mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact ⟨_,by simp,h⟩
      · obtain ⟨t,tin,rt⟩ := toT i m
        exact ⟨t,by simp [List.mem_toFinset.mp tin],rt⟩
    · intro t mem
      rcases List.mem_cons.mp (List.mem_toFinset.mp mem) with rfl | m
      · exact ⟨_,List.mem_cons_self,h⟩
      · obtain ⟨i,ii,rt⟩ := toI t (List.mem_toFinset.mpr m)
        exact ⟨i,List.mem_cons_of_mem _ ii,rt⟩

theorem atPair {A B : Type} {R : A → B → Prop} {xs ys} (pairs : List.Forall₂ R xs ys)
    {i : Nat} {b : B} (found : ys[i]? = some b) : ∃ a, xs[i]? = some a ∧ R a b := by
  induction pairs generalizing i with
  | nil => simp at found
  | cons h t ih =>
    cases i with
    | zero => simp at found; subst b; exact ⟨_,rfl,h⟩
    | succ i => exact ih (by simpa using found)

private theorem aligned_grants (pairs : List.Forall₂ (fun id q => Address v g id q.concl) ids ms.toList) :
    Granted v g ms ids.toArray := by
  intro i s read
  obtain ⟨id,atId,r⟩ := atPair pairs (i := i) (b := s) (by simpa using read)
  exact ⟨id,by simpa using atId,r⟩

theorem emit_grants (a : Author v g) (ms : Array Sequent) (forms : ∀ q ∈ ms.toList, GrantForm v g.ops q) :
    ∃ ids out, ((ms.toList.mapM (emitGrant v)).run g) = some (ids,out) ∧ Author v out ∧ Growth g out ∧
      Granted v out ms ids.toArray ∧ ids.length = ms.size := by
  obtain ⟨ids,out,run,good,ext,paired⟩ := batch (v := v) (emitGrant v) (GrantForm v g.ops)
    (fun h id q => Address v h id q.concl) g.ops
    (fun old e => old.elim fun r => ⟨r.later e.graph⟩) (fun {h q} domain author eq => by
      obtain ⟨closed,isBool,form⟩ := domain
      obtain ⟨i,next,ri,an,en,⟨r⟩⟩ := author_term author (eq.symm ▸ form)
      have yes := r.isBoolean an.roles isBool
      simp only [StateT.run] at ri
      have state : (get : Build Graph) next = some (next,next) := rfl
      exact ⟨i,next,by simp [emitGrant,closed,StateT.run,bind,StateT.bind,pure,StateT.pure,guard,ri,yes,state],
        an,en,⟨r⟩⟩) ms.toList forms a rfl
  exact ⟨ids,out,run,good,ext,aligned_grants paired,by simpa using paired.length_eq⟩

theorem emit_observation (author : Author v g) (formed : ClaimForm v g.ops ms t) :
    ∃ p out, (observe v ms t).run g = some (p,out) ∧ Author v out ∧ Growth g out ∧ Exact v out ms p t := by
  obtain ⟨c,m,rc,am,em,⟨cRep⟩⟩ := author_term author formed.conclusion
  let hs := t.sequent.hyp.sort (encodedLe SyntaxEncoding.canonicalCodec)
  obtain ⟨ids,h,ri,ah,eh,paired⟩ := batch (v := v) (fun s : CanonicalTerm => emitTerm v [] s.term) (ClosedForm v g.ops)
    (Address v) g.ops (fun old e => old.elim fun x => ⟨x.later e.graph⟩)
    (fun f a eq => author_term a (eq.symm ▸ f)) hs (fun x mem => formed.hypotheses x (by simpa [hs] using mem))
    am em.graph.ops.symm
  let ax := t.axioms.sort (encodedLe SyntaxEncoding.sequentCodec)
  obtain ⟨refs,out,rr,ao,eo,gpairs⟩ := batch (v := v) (fun q : Sequent => fetch (ms.findIdx? (· == q)))
    (fun q => q ∈ ms.toList) (fun _ i q => ms[i]? = some q) g.ops (fun old _ => old)
    (fun {h q} m state _ => by
      obtain ⟨i,found,ok⟩ := selected_slot ms q m
      exact ⟨i,h,by simp [StateT.run,fetch,found],state,.refl _,ok⟩) ax (fun x mem => formed.support x (by simpa [ax] using mem))
    ah (em.graph.trans eh.graph).ops.symm
  simp only [StateT.run] at rc ri rr
  have hyps : Correspond (Address v out) ids t.sequent.hyp := by
    simpa [hs] using (corresponding paired).map (S := Address v out) (fun _ _ rc => rc.elim fun x => ⟨x.later eo.graph⟩)
  have deps : Correspond (fun i s => ms[i]? = some s) refs t.axioms := by simpa [ax] using corresponding gpairs
  dsimp only [hs] at ri
  dsimp only [ax] at rr
  exact ⟨⟨canonicalSet ids,c,canonicalSet refs⟩,out,by simp [observe,
    StateT.run,bind,StateT.bind,pure,StateT.pure,rc,ri,rr],ao,(em.trans eh).trans eo,
    ⟨cRep.later (eh.graph.trans eo.graph)⟩,hyps.canonical,deps.canonical⟩

structure Emitted (v : Vocabulary) (g : Graph) (ms : Array Sequent) (gs : Array Id) (e : Event) (r : ProofExecution.Receipt) : Prop where
  link : RowLink v g ms gs e.code r
  expected : Exact v g ms e.expected r.conclusion

theorem Emitted.later (x : Emitted v g ms gs e r) (growth : Growth g h) : Emitted v h ms gs e r :=
  ⟨⟨x.link.operation.grow growth,x.link.parents,x.link.origin⟩,x.expected.later growth.graph⟩

private theorem lookup_indices (cache : Array Theorem) (indices : List Id) :
    indices.mapM (fun i => cache[i]?) = lookupPremises cache indices := by
  induction indices with
  | nil => rfl
  | cons i is ih => simp [List.mapM_cons,lookupPremises,ih]

theorem emit_events {policy : AxiomPolicy} [DecidablePred policy] (author : Author v g) (grants : Granted v g ms gs)
    (rs : List ProofExecution.Receipt)
    (formed : ∀ r ∈ rs, RequestForm v g.ops ms r.witness ∧ ClaimForm v g.ops ms r.conclusion)
    (source : replayFrom (ruleWitness policy) before rs = some after) :
    ∃ es out, (events v ms before rs).run g = some (es,out) ∧ Author v out ∧ Growth g out ∧
      List.Forall₂ (Emitted v out ms gs) es rs := by
  induction rs generalizing g before with
  | nil => exact ⟨[],g,rfl,author,.refl _,.nil⟩
  | cons r rs ih =>
    obtain ⟨next,src,rest⟩ := Option.bind_eq_some_iff.mp source
    obtain ⟨parents,_,rfl⟩ := (ProofSystem.node_replay_iff policy ..).mp src
    obtain ⟨request,claim⟩ := formed r List.mem_cons_self
    obtain ⟨op,m,ro,am,em,ready⟩ := author_primitive author grants request
    obtain ⟨p,h,rp,ah,eh,correct⟩ := emit_observation am (em.graph.ops ▸ claim)
    let e := em.trans eh
    obtain ⟨es,out,rs',ao,eo,links⟩ := ih ah (grants.later e.graph)
      (fun r mem => e.graph.ops ▸ formed r (List.mem_cons_of_mem _ mem)) rest
    simp only [StateT.run] at ro rp rs'
    have linked := (lookup_indices before r.parents).trans parents
    exact ⟨⟨⟨op,r.parents,r.origin⟩,p⟩ :: es,out,by simp [events,fetch,StateT.run,bind,StateT.bind,pure,StateT.pure,
      linked,guard,ro,rp,rs'],ao,e.trans eo,
      .cons ⟨⟨ready.grow (eh.trans eo),rfl,rfl⟩,correct.later eo.graph⟩ links⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
