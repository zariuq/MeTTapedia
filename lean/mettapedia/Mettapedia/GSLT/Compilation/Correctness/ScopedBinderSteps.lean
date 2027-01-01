module

public import Mettapedia.GSLT.Compilation.Correctness.BinderSimulation

/-!
# Lifting a complete proof tree across binder spellings

A matching rule is found at the same index, with the same choices of
occurrences. After every premise it is the actual returned assignment
that enters the next one. Quantified members instead share only the
enclosing assignment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderProjection

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Pattern (eraseBinderMetadata)
open MatchProjection (project)
open Engine (RelationEnv)

variable {env : RelationEnv} {l k : LanguageDef.Source} {E F : Setoid Pattern}

theorem matchAt {r r' : RewriteRule} {s s' : Pattern} {a : Bindings}
    (hr : rule r = rule r') (hs : s.eraseBinderMetadata = s'.eraseBinderMetadata)
    (got : a ∈ Inputs.schematic.matchLeft r s) :
    ∃ b ∈ Inputs.schematic.matchLeft r' s', project a = project b := by
  refine liftMember ?_ got
  rw [← initial,← initial,hr,hs]

theorem produceAt {r r' : RewriteRule} {a a' : Bindings} {t : Pattern}
    (hr : rule r = rule r') (ha : project a = project a')
    (got : ruleReduct? r a .schematic = some t) :
    ∃ u, ruleReduct? r' a' .schematic = some u ∧ t.eraseBinderMetadata = u.eraseBinderMetadata := by
  refine liftSome ?_ got
  rw [← reduct,← reduct,hr,ha]

theorem carrier {a b : Bindings} {x : String} {k : CollType} {xs : List Pattern}
    (ha : project a = project b) (read : a.lookup x = some (.collection k xs none)) :
    ∃ ys, b.lookup x = some (.collection k ys none) ∧ tuple xs = tuple ys := by
  have eq : (a.lookup x).map eraseBinderMetadata = (b.lookup x).map eraseBinderMetadata := by
    rw [← look,← look,ha]
  obtain ⟨v,hv,same⟩ := liftSome eq read
  cases v <;> simp only [eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,
    Pattern.collection.injEq,reduceCtorEq] at same
  obtain ⟨rfl,mem,rfl⟩ := same
  exact ⟨_,hv,mem⟩

namespace Simulation

theorem site (sim : Simulation env l k E F) {i : Nat} {r : RewriteRule}
    (found : l.rewrites[i]? = some r) :
    ∃ r', k.rewrites[i]? = some r' ∧ rule r = rule r' := by
  refine liftSome ?_ found
  rw [← List.getElem?_map,← List.getElem?_map,sim.rules]

mutual
theorem fires (sim : Simulation env l k E F) {s u t : Pattern}
    (hs : s.eraseBinderMetadata = u.eraseBinderMetadata) (w : Witness)
    (ok : StepValid env l s w t (.equational E)) :
    ∃ w' t', StepValid env k u w' t' (.equational F) ∧
      witness w = witness w' ∧ t.eraseBinderMetadata = t'.eraseBinderMetadata := by
  cases ok with
  | @equationalRule _ _ _ i r a b ws found hit premiseOK output =>
    obtain ⟨r',atSite,hr⟩ := sim.site found
    obtain ⟨a',initial,ha⟩ := matchAt hr hs hit
    have beginAt : frame (Inputs.schematic.start r) = frame (Inputs.schematic.start r') := by
      rw [← start,← start,hr]
    have guards : r.premises.map Premise.eraseBinderMetadata = r'.premises.map Premise.eraseBinderMetadata :=
      congrArg RewriteRule.premises hr
    obtain ⟨ws',b',ps,hws,hb⟩ := premises sim beginAt ha guards ws premiseOK
    obtain ⟨t',out,ht⟩ := produceAt hr hb output
    exact ⟨_,_,.equationalRule atSite initial ps out, by rw [witness,witness,ha,hws], ht⟩
termination_by sizeOf w

theorem premise (sim : Simulation env l k E F) {f g : Frame} {a c b : Bindings} {p q : Premise}
    (hf : frame f = frame g) (ha : project a = project c)
    (hp : p.eraseBinderMetadata = q.eraseBinderMetadata) (w : Witness)
    (ok : PremiseValid env l f a p w b (.equational E)) :
    ∃ w' d, PremiseValid env k g c q w' d (.equational F) ∧
      witness w = witness w' ∧ project b = project d := by
  cases ok with
  | @equationalFreshness _ _ _ _ cond valid =>
    cases q <;> simp only [Premise.eraseBinderMetadata,reduceCtorEq,Premise.freshness.injEq] at hp
    rename_i cond'
    have eq : (Guard.fresh (some f) a cond).map project = (Guard.fresh (some g) c cond').map project := by
      rw [← fresh,← fresh,hf,ha,hp]
    rw [Inputs.scope,Guard.read_fresh] at valid
    obtain ⟨d,seen,hd⟩ := liftMember eq valid
    exact ⟨_,_,.equationalFreshness (by rw [Inputs.scope,Guard.read_fresh]; exact seen),
      by rw [witness,witness,hd],hd⟩
  | @equationalQuery _ _ _ _ n args valid =>
    cases q <;> simp only [Premise.eraseBinderMetadata,reduceCtorEq,Premise.relationQuery.injEq] at hp
    obtain ⟨rfl,ps⟩ := hp
    obtain ⟨d,seen,hd⟩ := relation sim hf ha ps valid
    exact ⟨_,_,.equationalQuery seen,by rw [witness,witness,hd],hd⟩
  | @equationalStep _ _ _ matched _ _ source target actual first last candidate child ends moved pre step post accepted merged =>
    obtain ⟨u,v,ends',hs,ht⟩ := endpoints hp ends
    obtain ⟨other,sent,hother⟩ := input hf ha hp hs moved
    obtain ⟨focus,before,hfocus⟩ := sim.equations pre hother
    obtain ⟨w',result,ran,hw,hres⟩ := fires sim hfocus child step
    obtain ⟨answer,after,ha'⟩ := sim.equations post hres
    obtain ⟨shown,view,output⟩ := accepted
    obtain ⟨y,view',hy⟩ := sim.equations view ha'
    obtain ⟨n,d,done,inputs,found,hn,hd⟩ := outputAt hf ha hp hs ht hy output merged
    have moved' : Inputs.schematic.request? g c (Inputs.schematic.level g q) u d = some other := by
      unfold Inputs.request? at sent ⊢
      rw [← inputs]
      exact sent
    exact ⟨_,_,.equationalStep ends' moved' before ran after ⟨_,view',found⟩ done,
      by rw [witness,witness,hw,ha',hn,hd],hd⟩
  | @equationalForAll _ _ _ collection parameter body kind xs ws read runs =>
    cases q <;> simp only [Premise.eraseBinderMetadata,reduceCtorEq,Premise.forAll.injEq] at hp
    rename_i ys y p'
    obtain ⟨rfl,rfl,bodyEq⟩ := hp
    obtain ⟨items,read',values⟩ := carrier ha read
    have inside : frame (Inputs.schematic.localSites f collection parameter body) =
        frame (Inputs.schematic.localSites g collection parameter p') := by
      rw [← member,← member,hf,bodyEq]
    obtain ⟨ws',all,hws⟩ := members sim inside ha bodyEq values ws runs
    exact ⟨_,_,.equationalForAll read' all,by rw [witness,witness,hws],ha⟩
termination_by sizeOf w

theorem premises (sim : Simulation env l k E F) {f g : Frame} {a c b : Bindings} {ps qs : List Premise}
    (hf : frame f = frame g) (ha : project a = project c)
    (hp : ps.map Premise.eraseBinderMetadata = qs.map Premise.eraseBinderMetadata) (ws : List Witness)
    (ok : PremisesValid env l f a ps ws b (.equational E)) :
    ∃ ws' d, PremisesValid env k g c qs ws' d (.equational F) ∧
      ws.map witness = ws'.map witness ∧ project b = project d := by
  cases ok with
  | equationalNil => cases qs <;> first | exact ⟨[],_,.equationalNil _,rfl,ha⟩ | contradiction
  | equationalCons h rest =>
    cases qs with
    | nil => contradiction
    | cons q qs =>
      obtain ⟨headEq,tailEq⟩ := List.cons.inj hp
      obtain ⟨w',m,valid,hw,hm⟩ := premise sim hf ha headEq _ h
      have hf' : frame (Inputs.schematic.next f) = frame (Inputs.schematic.next g) := by
        rw [← advance,← advance,hf]
      obtain ⟨tail,d,done,ht,hd⟩ := premises sim hf' hm tailEq _ rest
      exact ⟨_,_,.equationalCons valid done,congrArg₂ List.cons hw ht,hd⟩
termination_by sizeOf ws

theorem members (sim : Simulation env l k E F) {f g : Frame} {a c : Bindings} {p q : Premise}
    {xs ys : List Pattern} {x : String} (hf : frame f = frame g) (ha : project a = project c)
    (hp : p.eraseBinderMetadata = q.eraseBinderMetadata) (hx : tuple xs = tuple ys) (ws : List Witness)
    (ok : ForAllValid env l f a x p xs ws (.equational E)) :
    ∃ ws', ForAllValid env k g c x q ys ws' (.equational F) ∧ ws.map witness = ws'.map witness := by
  cases ok with
  | equationalNil => cases ys <;> first | exact ⟨[],.equationalNil,rfl⟩ | contradiction
  | equationalCons h rest =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨first,tail⟩ := List.cons.inj hx
      have hlocal := congrArg₂ (bindParameter · x ·) ha first
      rw [localValue,localValue] at hlocal
      obtain ⟨w',_,valid,hw,_⟩ := premise sim hf hlocal hp _ h
      obtain ⟨ts,done,ht⟩ := members sim hf ha hp tail _ rest
      exact ⟨_,.equationalCons valid done,congrArg₂ List.cons hw ht⟩
termination_by sizeOf ws
end

end Simulation

#print axioms Simulation.fires

end Mettapedia.GSLT.Compilation.Correctness.BinderProjection
