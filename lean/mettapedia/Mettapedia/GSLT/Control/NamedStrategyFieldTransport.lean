module

public import Mettapedia.GSLT.Control.StrategyBlockMeaning

/-! # Rebinding every demanded field in a named strategy -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Named
open Mettapedia.OSLF.MeTTaIL.Syntax

/-- Both signatures identify one constructor at the head. The translation
supplies a bijection of its fields preserving each full parameter, including
its name, type and binder information. -/
def FieldLayout (src dst : LanguageDef.Source) (head : String) : Prop :=
  ∃ ps qs, parameters src head = .ok ps ∧ parameters dst head = .ok qs ∧
    ∃ e : Fin ps.length ≃ Fin qs.length, ∀ i, qs.get (e i) = ps.get i

def moveSlot (head : String) (ps qs : List TermParam) (i : Nat) : Option Nat := do
  let p ← ps[i]?
  let old ← (field head ps p.bodyName).toOption
  let next ← (field head qs p.bodyName).toOption
  guard (old.val == i && decide (qs.get next = p))
  return next.val

def moveOrder (src dst : LanguageDef.Source) (o : Order) : Option Order := do
  let ps ← (parameters src o.head).toOption
  let qs ← (parameters dst o.head).toOption
  return ⟨o.head, ← o.positions.mapM (moveSlot o.head ps qs)⟩

def sameValueArity (src dst : LanguageDef.Source) (head : String) : Bool :=
  match parameters src head, parameters dst head with
  | .ok ps, .ok qs => ps.length == qs.length
  | _, _ => false

/-- Rebind a resolved demand table without numeric-position guesses. The
destination's own validation and placement checks apply when it is compiled. -/
def rebind (src dst : LanguageDef.Source) (s : Spec) : Option Spec := do
  guard (s.values.all (sameValueArity src dst))
  let orders ← s.orders.mapM (moveOrder src dst)
  return ⟨s.values,orders⟩

private theorem slot_moved {head x : String} {ps qs : List TermParam} (e : Fin ps.length ≃ Fin qs.length)
    (fields : ∀ i, qs.get (e i) = ps.get i) {i : Fin ps.length} (ok : field head ps x = .ok i) :
    moveSlot head ps qs i.val = some (e i).val := by
  obtain ⟨⟨ty,p⟩,_⟩ := field_sound ok
  have nameEq : (ps.get i).bodyName = x := by rw [p]; rfl
  have dst := (field_reindex e fields i).mp ok
  have get : ps[i.val]? = some (ps.get i) := List.getElem?_eq_getElem i.isLt
  simp only [moveSlot,get,nameEq,ok,dst,Except.toOption,fields,beq_self_eq_true,
    decide_true,Bool.and_self,guard,bind,pure,Option.bind,ite_true]

private theorem transfer_fields {head : String} {ps qs : List TermParam} (e : Fin ps.length ≃ Fin qs.length)
    (fields : ∀ i, qs.get (e i) = ps.get i) {names : List String} {slots : List (Fin ps.length)}
    (ok : names.mapM (field head ps) = .ok slots) :
    names.mapM (field head qs) = .ok (slots.map e) ∧
    (slots.map Fin.val).mapM (moveSlot head ps qs) = some ((slots.map e).map Fin.val) := by
  have pairs := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ ok
  clear ok
  induction pairs with
  | nil => exact ⟨rfl,rfl⟩
  | @cons x i xs is step _ ih =>
    obtain ⟨read,moved⟩ := ih
    simp [List.mapM_cons,(field_reindex e fields i).mp step,slot_moved e fields step,
      read,moved,bind,pure,Except.bind,Except.pure]

private theorem transfer_seq {src dst : LanguageDef.Source} {row : String × List String} {o : Order}
    (layout : FieldLayout src dst row.1) (checked : namedOrder src row = .ok o) :
    ∃ next, namedOrder dst row = .ok next ∧ moveOrder src dst o = some next := by
  obtain ⟨ps,qs,left,right,e,fields⟩ := layout
  obtain ⟨head,names⟩ := row
  have desc := (namedOrder_iff ..).mp checked
  obtain ⟨headEq,distinct,g,found,slots,typed,positions⟩ := desc
  obtain rfl : g.params = ps := Except.ok.inj (((parameters_iff ..).mpr ⟨g,found,rfl⟩).symm.trans left)
  have read := (traversal_iff (field head g.params) (NamesField g.params) (fun _ _ => field_iff) _ _).mpr typed
  obtain ⟨target,rebuilt⟩ := transfer_fields e fields read
  refine ⟨⟨head,(slots.map e).map Fin.val⟩,?_,?_⟩
  · simp [namedOrder,right,distinct,target,bind,Except.bind,pure,Except.pure]
  · simp only [moveOrder,headEq,positions,left,right,Except.toOption,bind,Option.bind,rebuilt,pure]

private theorem value_transport {src dst : LanguageDef.Source} {v : String × Nat} {h : String} (ok : ValueHead src v h)
    (layout : FieldLayout src dst v.1) : ValueHead dst v h := by
  obtain ⟨g,old,size,nameEq⟩ := ok
  obtain ⟨ps,qs,left,right,e,_⟩ := layout
  obtain ⟨target,found,rfl⟩ := (parameters_iff ..).mp right
  have original := Except.ok.inj (((parameters_iff ..).mpr ⟨g,old,rfl⟩).symm.trans left)
  have len : ps.length = target.params.length := by simpa using Fintype.card_congr e
  exact ⟨target,found,len ▸ original ▸ size,nameEq⟩

private theorem same_arities {src dst : LanguageDef.Source} {heads : List (String × Nat)} {names : List String}
    (read : List.Forall₂ (ValueHead src) heads names)
    (layouts : ∀ h ∈ heads, FieldLayout src dst h.1) : names.all (sameValueArity src dst) = true := by
  induction read with
  | nil => rfl
  | @cons v head rest tail row _ ih =>
    obtain ⟨_,_,_,eq⟩ := row
    obtain ⟨ps,qs,source,target,e,_⟩ := layouts v List.mem_cons_self
    have length : ps.length = qs.length := by simpa using Fintype.card_congr e
    have others := ih (fun h mem => layouts h (List.mem_cons_of_mem _ mem))
    simpa [sameValueArity,←eq,source,target,length] using others

/-- All named demand rows are transported together. The effective algorithm
reads its target slots from parameter names. The permutation is needed only
in the proof. Value-head arities and the order of every row are retained. -/
theorem rebind_named {src dst : LanguageDef.Source} {b : Block} {s : Spec}
    (meaning : SeqSpec src b s)
    (values : ∀ v ∈ b.values, FieldLayout src dst v.1)
    (fields : ∀ row ∈ b.sequences, FieldLayout src dst row.1) :
    ∃ t, rebind src dst s = some t ∧ SeqSpec dst b t := by
  obtain ⟨vs,seqs⟩ := meaning
  have newValues : List.Forall₂ (ValueHead dst) b.values s.values := by
    revert values
    generalize b.values = roots at vs ⊢
    generalize s.values = names at vs ⊢
    induction vs with
    | nil => intro _; exact .nil
    | @cons v h _ _ here _ ih =>
      intro layouts
      exact .cons (value_transport here (layouts v List.mem_cons_self)) (ih (fun x mem => layouts x (List.mem_cons_of_mem _ mem)))
  have rows : ∃ os, s.orders.mapM (moveOrder src dst) = some os ∧ List.Forall₂ (SeqRow dst) b.sequences os := by
    revert fields
    generalize b.sequences = roots at seqs ⊢
    generalize s.orders = os at seqs ⊢
    induction seqs with
    | nil => intro _; exact ⟨[],rfl,.nil⟩
    | @cons r o _ _ here _ ih =>
      intro layouts
      obtain ⟨next,read,moved⟩ := transfer_seq (layouts r List.mem_cons_self) ((namedOrder_iff ..).mpr here)
      obtain ⟨rest,tail,decl⟩ := ih (fun x mem => layouts x (List.mem_cons_of_mem _ mem))
      exact ⟨next :: rest,by simp [List.mapM_cons,moved,tail],.cons ((namedOrder_iff ..).mp read) decl⟩
  obtain ⟨os,checked,well⟩ := rows
  exact ⟨⟨s.values,os⟩,by simp [rebind,same_arities vs values,checked,guard],newValues,well⟩

theorem FieldLayout.trans {a b c : LanguageDef.Source} {h : String} (first : FieldLayout a b h)
    (second : FieldLayout b c h) : FieldLayout a c h := by
  obtain ⟨ps,qs,left,middle,e,one⟩ := first
  obtain ⟨qs',rs,middle',right,k,two⟩ := second
  obtain rfl : qs' = qs := Except.ok.inj (middle'.symm.trans middle)
  exact ⟨ps,rs,left,right,e.trans k,fun i => (two (e i)).trans (one i)⟩

private theorem fixed_layout {l : LanguageDef.Source} {h : String} {g : GrammarRule}
    (found : l.terms.filter (fun row => row.label == h) = [g]) : FieldLayout l l h := by
  have ps := (parameters_iff ..).mpr ⟨g,found,rfl⟩
  exact ⟨_,_,ps,ps,Equiv.refl _,fun _ => rfl⟩

private theorem associated {α β : Type} {rel : α → β → Prop} {as : List α} {bs : List β}
    (pairs : List.Forall₂ rel as bs) {x : α} (member : x ∈ as) : ∃ y, rel x y := by
  induction pairs with
  | nil => cases member
  | cons h _ ih =>
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨_,h⟩
    · exact ih rest

private theorem unique_spec {l : LanguageDef.Source} {b : Block} {s t : Spec}
    (a : SeqSpec l b s) (z : SeqSpec l b t) : s = t :=
  let check := resolve_iff_means b.theoryName l (.named b)
  Except.ok.inj (((check s).mpr ⟨rfl,a⟩).symm.trans ((check t).mpr ⟨rfl,z⟩))

theorem rebind_id {l : LanguageDef.Source} {b : Block} {s : Spec} (source : SeqSpec l b s) :
    rebind l l s = some s := by
  have values v (mem : v ∈ b.values) : FieldLayout l l v.1 := by
    obtain ⟨_,g,found,_,_⟩ := associated source.1 mem
    exact fixed_layout found
  have fields r (mem : r ∈ b.sequences) : FieldLayout l l r.1 := by
    obtain ⟨_,_,_,g,found,_⟩ := associated source.2 mem
    exact fixed_layout found
  obtain ⟨target,rebuilt,checked⟩ := rebind_named source values fields
  exact rebuilt.trans (congrArg some (unique_spec checked source))

/-- Transport through two signatures gives the same concrete demand table
as going directly, for every named strategy in the common layout class. -/
theorem rebind_comp {a b c : LanguageDef.Source} {block : Block} {s : Spec} (source : SeqSpec a block s)
    (values : ∀ v ∈ block.values, FieldLayout a b v.1 ∧ FieldLayout b c v.1)
    (fields : ∀ r ∈ block.sequences, FieldLayout a b r.1 ∧ FieldLayout b c r.1) :
    (rebind a b s).bind (rebind b c) = rebind a c s := by
  obtain ⟨middle,step,good⟩ := rebind_named source (fun v mem => (values v mem).1) (fun r mem => (fields r mem).1)
  obtain ⟨last,next,well⟩ := rebind_named good (fun v mem => (values v mem).2) (fun r mem => (fields r mem).2)
  obtain ⟨direct,ac,well'⟩ := rebind_named source
    (fun v mem => (values v mem).1.trans (values v mem).2)
    (fun r mem => (fields r mem).1.trans (fields r mem).2)
  rw [step,Option.bind_some,next,ac,unique_spec well well']

end Mettapedia.GSLT.Control.AuthoredEvaluation.Named
