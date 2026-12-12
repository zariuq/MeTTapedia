module

public import Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadFrameAlignment

/-! # What aligning a reached body means for the two binding frames
One name correspondence transports term values and their input keys.
The numeric opening bases need not coincide. No relation is imposed on
holes in the allocation or unobserved values of either substitution. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadFrameAgreement
open Mettapedia.Logic.LP
open UnificationRenaming (rename)
open IntrinsicTypeFacts (TypeTerm signature)
open MainlineOpenTypeGuard (Bindings)
open MainlineBodyPlanning (Clause)
open MainlineClauseExecution (support Session matchingHead)
open ClauseHeadFrameAlignment
open ClauseHeadEvidence (Event event)
variable {C W G Eta : Type}

def localTerms (base : Nat) (c : Clause G Eta) := (support c).map (rename (base + ·))

def body (call : Invocation) (i base : Nat) (c : Clause G Eta) (b : Bindings) (cut : Cut C) : Packet C :=
  let locals := localTerms base c
  ⟨call.ancestors++[call.ticket],⟨(i,.beforeBody,cut.rigid),
    [[call.head],call.args,call.destination.toList,call.retained,locals,cut.terms,call.observed.map b.applyTerm,locals.map b.applyTerm]⟩⟩

theorem reached (lookup : Nat → Option (Clause G Eta)) (call : Invocation) (i base : Nat)
    (c : Clause G Eta) (located : lookup i = some c) (matched : matchingHead call.head call.args.length c = true)
    (b : Bindings) (view : W → Cut C) (s : Session W) :
    packet lookup call (event view call.observed (base+·) i (support c) .beforeBody (some b) s) =
      some (body call i base c b (view s.world)) := by
  simp [packet,event,located,matched,body,localTerms,List.map_map,Function.comp_def]

private theorem left_apply (v : Equiv.Perm Nat) (b : Bindings) (t : TypeTerm) :
    rename v (b.applyTerm t) = Subst.applyTerm (σ:=signature) (fun x => rename v (b x)) t := by
  induction t with
  | var | const => rfl
  | app _ _ ih => simp only [Subst.applyTerm_app,UnificationRenaming.rename_app,ih]; rfl

private theorem right_apply (v : Equiv.Perm Nat) (b : Bindings) (t : TypeTerm) :
    b.applyTerm (rename v t) = Subst.applyTerm (σ:=signature) (fun x => b (v x)) t := by
  induction t with
  | var | const => rfl
  | app _ _ ih => simp only [Subst.applyTerm_app,UnificationRenaming.rename_app,ih]; rfl

def Commutes (p : Equiv.Perm Nat) (a b : Bindings) (xs : List TypeTerm) :=
  ∀ t ∈ xs, ∀ n ∈ t.freeVars, rename p (a n) = b (p n)

theorem values_iff (p : Equiv.Perm Nat) (a b : Bindings) (xs ys : List TypeTerm)
    (inputs : xs.map (rename p) = ys) :
    (xs.map a.applyTerm).map (rename p) = ys.map b.applyTerm ↔ Commutes p a b xs := by
  subst ys
  simp only [List.map_map,Function.comp_def,List.map_inj_left,left_apply,right_apply,Commutes]
  constructor
  · intro h t ht; exact ContextualGuardVariants.bindings_agree_of_term_agreement (h t ht)
  · intro h t ht; exact Subst.applyTerm_congr (h t ht)

theorem local_iff (p : Equiv.Perm Nat) (first next : Nat) (c : Clause G Eta) :
    (localTerms first c).map (rename p) = localTerms next c ↔
      ∀ t ∈ support c, ∀ n ∈ t.freeVars, p (first+n) = next+n := by
  simp only [localTerms,List.map_map,Function.comp_def,List.map_inj_left,UnificationRenaming.rename_comp]
  constructor
  · intro h t ht n used
    exact Term.var.inj (σ:=signature) (ContextualGuardVariants.bindings_agree_of_term_agreement (h t ht) n used)
  · intro h t ht
    apply Subst.applyTerm_congr
    intro n used
    exact congrArg Term.var (h t ht n used)

/-- Names already exposed in the common external interface may not move.
For a nested caller from another namespace, retain the earlier table instead
of protecting its private argument numbers as though they were external. -/
def protect (s : State) (external_ : List TypeTerm) : Option State :=
  (IncrementalVariantMatching.check s.vars [external_] [external_]).map (fun next => {s with vars:=next})

theorem protect_exact {s next : State} {vs cs : Mettapedia.Util.IncrementalNameAlignment.Links Nat}
    (old : Known s vs cs) (external_ : List TypeTerm) (ok : protect s external_ = some next) :
    ∃ delta, Known next (delta++vs) cs ∧ ∀ p : Equiv.Perm Nat,
      Mettapedia.Util.IncrementalNameAlignment.Obeys p delta ↔
        ∀ t ∈ external_, ∀ x ∈ t.freeVars, p x = x := by
  obtain ⟨tab,checked,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨delta,rep,exact_⟩ := IncrementalVariantMatching.extended old.terms checked
  refine ⟨delta,⟨rep,old.tickets⟩,fun p => ?_⟩
  rw [exact_]
  simp only [IncrementalVariantMatching.act,List.map_cons,List.map_nil,List.cons.injEq,and_true]
  have refl_ : external_.map (rename id) = external_ := List.map_id'' UnificationRenaming.rename_id _
  constructor
  · intro h t ht x hx
    have eq := List.map_inj_left.mp (h.trans refl_.symm) t ht
    exact Term.var.inj (σ:=signature) (ContextualGuardVariants.bindings_agree_of_term_agreement eq x hx)
  · intro h
    apply Eq.trans _ refl_
    apply List.map_inj_left.mpr
    intro t ht
    apply Subst.applyTerm_congr
    intro x hx
    exact congrArg Term.var (h t ht x hx)

structure BodyAgreement (v k : Equiv.Perm Nat) (l r : Invocation) (i j first next : Nat)
    (c : Clause G Eta) (a b : Bindings) (x y : Cut C) : Prop where
  occurrence : i=j
  world : x.rigid=y.rigid
  worldTerms : x.terms.map (rename v) = y.terms
  lineage : (l.ancestors++[l.ticket]).map k = r.ancestors++[r.ticket]
  head : rename v l.head = r.head
  caller : l.args.map (rename v) = r.args
  destination : l.destination.toList.map (rename v) = r.destination.toList
  retained : l.retained.map (rename v) = r.retained
  schema : ∀ t ∈ support c, ∀ n ∈ t.freeVars, v (first+n) = next+n
  callerValues : Commutes v a b l.observed
  localValues : Commutes v a b (localTerms first c)

theorem body_iff (v k : Equiv.Perm Nat) (l r : Invocation) (i j first next : Nat)
    (c : Clause G Eta) (a b : Bindings) (x y : Cut C) :
    same v k (body l i first c a x) (body r j next c b y) ↔
      BodyAgreement v k l r i j first next c a b x y := by
  simp only [same,VariantObservationWord.Related,body,IncrementalVariantMatching.act,
    Prod.mk.injEq,List.map_cons,List.map_nil,List.cons.injEq,and_true,true_and]
  have inputs (args : l.args.map (rename v) = r.args) (dst : l.destination.toList.map (rename v) = r.destination.toList)
      (held : l.retained.map (rename v) = r.retained) : l.observed.map (rename v) = r.observed := by
    simp only [Invocation.observed,List.map_append,args,dst,held]
  constructor
  · rintro ⟨⟨⟨occ,world⟩,hd,args,dst,held,locals,cut,lv,rv⟩,calls⟩
    exact ⟨occ,world,cut,calls,hd,args,dst,held,(local_iff ..).mp locals,
      (values_iff _ _ _ _ _ (inputs args dst held)).mp lv,(values_iff _ _ _ _ _ locals).mp rv⟩
  · intro h
    have locals := (local_iff ..).mpr h.schema
    exact ⟨⟨⟨h.occurrence,h.world⟩,h.head,h.caller,h.destination,h.retained,locals,h.worldTerms,
      (values_iff _ _ _ _ _ (inputs h.caller h.destination h.retained)).mpr h.callerValues,
      (values_iff _ _ _ _ _ locals).mpr h.localValues⟩,h.lineage⟩

end Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadFrameAgreement

