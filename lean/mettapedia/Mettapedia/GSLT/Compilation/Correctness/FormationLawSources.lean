module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLaws
public import Mettapedia.Data.List.ExceptMapM

/-!
# Source and guard provenance of formation inferences
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ModuleGrammar.Proofs (Assembly)
open AuthoredCompilation (Family)
open LbnfDecode (Decode)
open Judgments (Declaration Inference Call Blocks)

variable {s : Assembly} {a : Family} {v : a.LawVisit} {r : Record}

theorem source_agrees (ok : sameSource s a) :
    s.entry.name = a.source.name ∧ s.entry.value = a.source.value ∧
    s.family.objects = s.entry.value ∧ s.entry.language = a.source.language := by
  obtain ⟨⟨owner,values⟩,objects⟩ := by
    simpa only [sameSource,Bool.and_eq_true,beq_iff_eq,Owned.same_iff] using ok
  have written : s.entry.toAssembled.written = a.source.toAssembled.written := by
    simp only [ModuleGrammar.Assembled.written,owner,values]
  have first := s.entry.checked
  rw [written] at first
  exact ⟨owner,values,objects,Except.ok.inj (first.symm.trans a.source.checked)⟩

theorem header_read {ds : List Declaration} {p : String × String} {h : Header}
    (ok : header ds p = .ok h) :
    h.carrier = p.1 ∧ h.declaration.name = p.2 ∧ h.declaration ∈ ds ∧ h.valid ∧
      (∀ d ∈ ds, d.name = h.declaration.name → d = h.declaration) := by
  unfold header at ok
  dsimp only at ok
  split at ok
  · rename_i d filter
    have mem : d ∈ ds.filter (·.name == p.2) := by rw [filter]; exact List.mem_cons_self
    obtain ⟨inside,name⟩ := List.mem_filter.mp mem
    split at ok
    · cases ok
      refine ⟨rfl,beq_iff_eq.mp name,inside,by assumption,?_⟩
      intro other seen equal
      have present : other ∈ ds.filter (·.name == p.2) :=
        List.mem_filter.mpr ⟨seen,beq_iff_eq.mpr (equal.trans (beq_iff_eq.mp name))⟩
      rw [filter] at present
      exact List.mem_singleton.mp present
    · cases ok
  · cases ok

theorem headers_read {hs : List Header} (ok : headers s = .ok hs) :
    hs.map (fun h => (h.carrier,h.declaration.name)) = annotations s ∧
    (∀ h ∈ hs, h.declaration ∈ declarations s ∧ h.valid ∧
      (∀ d ∈ declarations s, d.name = h.declaration.name → d = h.declaration)) := by
  unfold headers at ok
  dsimp only at ok
  split at ok
  swap
  · cases ok
  have pairs := Mettapedia.Data.List.mapM_success_forall₂ (header (declarations s))
    (annotations s) hs ok
  clear ok
  generalize annotations s = xs at pairs ⊢
  induction pairs with
  | nil => exact ⟨rfl,fun _ h => nomatch h⟩
  | cons first _ ih =>
    obtain ⟨label,name,member,good⟩ := header_read first
    refine ⟨congrArg₂ List.cons (Prod.ext label name) ih.1,?_⟩
    exact List.forall_mem_cons.mpr ⟨⟨member,good⟩,ih.2⟩

theorem demands_length (a : Family) (v : a.LawVisit) :
    (demands a v).length = v.law.premises.length := by
  unfold demands
  split
  · rename_i present
    obtain ⟨_,enabled⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨length,aligned⟩ := v.guards .forward enabled
    exact aligned.length_eq.symm.trans length
  · rename_i absent
    obtain ⟨side,tests,enabled⟩ := v.submitted.2.2
    cases side with
    | forward => exact (absent (Option.isSome_iff_exists.mpr ⟨_,enabled⟩)).elim
    | reverse =>
      obtain ⟨length,aligned⟩ := v.guards .reverse enabled
      exact aligned.length_eq.symm.trans length

theorem guard_order {ps : List Premise} {ds : List TypedOccurrences.Demand}
    {gs : List Judgments.Premise} (ok : guards ps ds = .ok gs) :
    ps.length = ds.length ∧ gs.length = ds.length ∧
    List.Forall₂ (fun p g => guardAt p.1 p.2 = .ok g) (ps.zip ds) gs := by
  induction ps generalizing ds gs with
  | nil => cases ds <;> cases ok; exact ⟨rfl,rfl,.nil⟩
  | cons p ps ih =>
    cases ds with
    | nil => cases ok
    | cons d ds =>
      rw [guards] at ok
      obtain ⟨first,typed,later⟩ := Except.bind_eq_ok ok
      obtain ⟨rest,seen,done⟩ := Except.bind_eq_ok later
      cases done
      obtain ⟨l,r,order⟩ := ih seen
      exact ⟨congrArg Nat.succ l,congrArg Nat.succ r,.cons typed order⟩

theorem explicit_uses {p : DeclaredApplications.Prepared}
    (ok : explicit a v = .ok p) :
    ∃ b, BinderArguments.equation v.formation = .ok b ∧
      let f := match v.first with
        | .forward => b
        | .reverse => ScopedEquationExecution.exchangeBindings b
      ∀ o ∈ f.occurrences, o ∈ p.uses := by
  unfold explicit at ok
  obtain ⟨b,read,done⟩ := Except.bind_eq_ok ok
  exact ⟨b,read,(DeclaredApplications.prepared_uses _ rfl done).2⟩

private theorem next {α β : Type} {m : DeclaredApplications.Read α}
    {k : α → DeclaredApplications.Read β} {x before last}
    (ok : (m >>= k).run before = .ok (x,last)) :
    ∃ y mid, m.run before = .ok (y,mid) ∧ (k y).run mid = .ok (x,last) := by
  obtain ⟨⟨y,mid⟩,first,rest⟩ := Except.bind_eq_ok
    (step := m before) (next := fun z => k z.1 z.2) ok
  exact ⟨y,mid,first,rest⟩

private theorem chosen_name {p : DeclaredApplications.Prepared} {r : RewriteRule}
    (ok : DeclaredApplications.prepare r = .ok p) : p.rule.name = r.name := by
  unfold DeclaredApplications.prepare at ok
  split at ok
  · cases ok
    rfl
  · split at ok
    swap
    · cases ok
    obtain ⟨⟨record,used⟩,action,rest⟩ := Except.bind_eq_ok ok
    dsimp only at rest
    split at rest
    swap
    · cases rest
    cases rest
    unfold DeclaredApplications.action at action
    obtain ⟨_,_,_,read⟩ := next action
    obtain ⟨_,_,_,read⟩ := next read
    obtain ⟨_,_,_,read⟩ := next read
    obtain ⟨_,_,_,end_⟩ := next read
    cases end_
    rfl

theorem explicit_name {p : DeclaredApplications.Prepared} (ok : explicit a v = .ok p) :
    p.rule.name = v.law.name := by
  unfold explicit at ok
  obtain ⟨_,_,done⟩ := Except.bind_eq_ok ok
  exact chosen_name done

structure Issued (s : Assembly) (a : Family) (v : a.LawVisit) (r : Record) : Prop where
  objects : s.family.objects = a.source.value
  language : s.entry.language = a.source.language
  origin : r.position = v.offer.position.val
  label : r.inference.name = v.law.name
  carrier : ResolvedEquations.Use.endpoint v = .ok (.base r.carrier)
  annotated : (r.carrier,r.declaration.name) ∈ annotations s
  declaration : r.declaration ∈ declarations s
  unique : ∀ d ∈ declarations s, d.name = r.declaration.name → d = r.declaration
  ordinary : r.declaration.observation = .ordinary
  fields : r.declaration.inputs ++ r.declaration.outputs =
    .base r.carrier :: .base r.carrier :: r.indices.map Prod.snd
  indexed : r.indices ≠ []
  distinct : (r.inference.context.map Prod.fst).Nodup
  supplied : ∃ p, explicit a v = .ok p ∧ p.rule = r.rule
  conditions : guards r.rule.premises (demands a v) = .ok r.guards

theorem issued {h : Header} (ok : issue a v h = .ok r) :
    ∃ p, explicit a v = .ok p ∧ (p.rule.typeContext.map Prod.fst).Nodup ∧
      guards p.rule.premises (demands a v) = .ok r.guards ∧
      r = ⟨v.offer.position.val,h.carrier,h.declaration,
        formals (p.rule.typeContext.map Prod.fst) 0 h.indices,p.rule,r.guards⟩ := by
  unfold issue at ok
  obtain ⟨p,seen,rest⟩ := Except.bind_eq_ok ok
  dsimp only at rest
  split at rest
  · obtain ⟨_,checked,done⟩ := Except.bind_eq_ok rest
    cases done
    exact ⟨p,seen,by assumption,checked,rfl⟩
  · cases rest

theorem projected (ok : project s a v = .ok (some r)) : Issued s a v r := by
  unfold project at ok
  split at ok
  swap
  · cases ok
  rename_i matched
  obtain ⟨_,inputs,objects,language⟩ := source_agrees matched
  obtain ⟨hs,verified,rest⟩ := Except.bind_eq_ok ok
  obtain ⟨t,endpoint,last⟩ := Except.bind_eq_ok rest
  split at last
  · cases last
  · rename_i h selected
    obtain ⟨out,compiled,returned⟩ := Except.bind_eq_ok last
    cases returned
    obtain ⟨p,read,names,checked,shape⟩ := issued compiled
    cases t <;> try contradiction
    rename_i sort
    rw [select] at selected
    have located := List.mem_of_find?_eq_some selected
    have same : h.carrier = sort := by simpa using List.find?_some selected
    have headers := headers_read verified
    have annotated := List.mem_map_of_mem (f := fun z => (z.carrier,z.declaration.name)) located
    rw [headers.1] at annotated
    obtain ⟨included,shapeOK,unique⟩ := headers.2 h located
    obtain ⟨ordinary,slots,more⟩ := h.valid_iff.mp shapeOK
    rw [shape]
    refine ⟨objects.trans inputs,language,rfl,explicit_name read,?_,annotated,included,
      unique,ordinary,?_,?_,?_,⟨p,read,rfl⟩,checked⟩
    · exact same.symm ▸ endpoint
    · simpa only [formal_sorts,Header.fields] using slots
    · intro none
      exact more ((formal_sorts _ 0 h.indices).symm.trans (congrArg (List.map Prod.snd) none))
    · rw [Record.inference,List.map_append]
      exact formal_fresh _ _ _ names

theorem Issued.order (h : Issued s a v r) :
    r.guards.length = v.law.premises.length ∧
    r.inference.premises.length = v.law.premises.length + 2 ∧
    List.Forall₂ (fun p g => guardAt p.1 p.2 = .ok g)
      (r.rule.premises.zip (demands a v)) r.guards := by
  obtain ⟨_,len,order⟩ := guard_order h.conditions
  have count := len.trans (demands_length a v)
  exact ⟨count,by simp [Record.inference,count],order⟩

theorem structural_only {x : String} (ok : project s a v = .ok none)
    (carrier : ResolvedEquations.Use.endpoint v = .ok (.base x)) :
    ∀ j, (x,j) ∉ annotations s := by
  unfold project at ok
  split at ok
  swap
  · cases ok
  obtain ⟨hs,read,rest⟩ := Except.bind_eq_ok ok
  rw [carrier] at rest
  simp only [bind,Except.bind,select] at rest
  split at rest
  · rename_i none
    rw [← (headers_read read).1]
    intro j h
    obtain ⟨p,mem,eq⟩ := List.mem_map.mp h
    exact List.find?_eq_none.mp none _ mem (beq_iff_eq.mpr (Prod.mk.inj eq).1)
  · split at rest <;> cases rest

#print axioms projected
#print axioms Issued.order
#print axioms explicit_uses
#print axioms structural_only

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
