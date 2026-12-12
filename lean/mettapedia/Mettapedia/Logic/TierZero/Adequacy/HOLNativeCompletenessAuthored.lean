module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessNamedEmitter

/-! # Constructing native instruction operands for every source primitive -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeTermGraph HOLNativeInference Compiler

theorem batch {α β : Type} (op : α → Build β) (domain : α → Prop) (R : Graph → β → α → Prop) (ops : Builtins)
    (later : ∀ {g out b a}, R g b a → Growth g out → R out b a)
    (one : ∀ {g a}, domain a → Author v g → g.ops = ops →
      ∃ (i : β) (out : Graph), (op a).run g = some (i,out) ∧ Author v out ∧ Growth g out ∧ R out i a)
    (xs : List α) (all : ∀ x ∈ xs, domain x) (author : Author v g) (roles : g.ops = ops) :
    ∃ (ids : List β) (out : Graph), (xs.mapM op).run g = some (ids,out) ∧ Author v out ∧ Growth g out ∧
      List.Forall₂ (R out) ids xs := by
  induction xs generalizing g with
  | nil => exact ⟨[],g,rfl,author,.refl _,.nil⟩
  | cons x xs ih =>
    obtain ⟨i,m,ri,hm,em,old⟩ := one (all x List.mem_cons_self) author roles
    obtain ⟨is,out,rj,ho,eo,rels⟩ := ih (fun a h => all a (List.mem_cons_of_mem _ h)) hm (em.graph.ops.symm.trans roles)
    simp only [StateT.run] at ri rj
    exact ⟨i::is,out,by simp [List.mapM_cons,StateT.run,bind,StateT.bind,pure,StateT.pure,ri,rj],
      ho,em.trans eo,.cons (later old eo) rels⟩

abbrev ClosedForm (v : Vocabulary) (ops : Builtins) (t : CanonicalTerm) := Formed v ops [] t.term t.ty

def EntryForm (v : Vocabulary) (ops : Builtins) (e : SourceSubstitution.TermMaplet) : Prop :=
  ClosedForm v ops e.1.canonical ∧ ∃ n t, e.2 = .var n t ∧ SourceType v ops t

def TypeEntryForm (v : Vocabulary) (ops : Builtins) (e : Ty × Ty) := SourceType v ops e.1 ∧ SourceType v ops e.2

inductive RequestForm (v : Vocabulary) (ops : Builtins) (manifest : Array Sequent) : RuleRequest → Prop
  | refl (formed : ClosedForm v ops t) : RequestForm v ops manifest (.inference (.refl t))
  | assume (formed : ClosedForm v ops t) : RequestForm v ops manifest (.inference (.assume t))
  | abs (formed : SourceType v ops x.ty) : RequestForm v ops manifest (.inference (.abs x a))
  | beta (formed : NamesFormed v ops t.source t.ty) : RequestForm v ops manifest (.inference (.beta t))
  | inst (formed : ∀ e ∈ ss, EntryForm v ops e) : RequestForm v ops manifest (.inference (.inst ss a))
  | instType (formed : ∀ e ∈ ss, TypeEntryForm v ops e) : RequestForm v ops manifest (.inference (.instType ss a))
  | grant (selected : q ∈ manifest.toList) : RequestForm v ops manifest (.axiom q)
  | trans : RequestForm v ops manifest (.inference (.trans a b))
  | mkComb : RequestForm v ops manifest (.inference (.mkComb a b))
  | deduct : RequestForm v ops manifest (.inference (.deductAntisym a b))
  | eqMp : RequestForm v ops manifest (.inference (.eqMp a b))

def Granted (v : Vocabulary) (g : Graph) (ms : Array Sequent) (gs : Array Id) :=
  ∀ (k : Id) (s : Sequent), ms[k]? = some s → ∃ i, gs[k]? = some i ∧ Address v g i s.concl

theorem Granted.later (a : Granted v g ms gs) (e : Extends g h) : Granted v h ms gs := by
  intro k s seen; obtain ⟨i,r,⟨x⟩⟩ := a k s seen
  exact ⟨i,r,⟨x.later e⟩⟩

private abbrev TypePair (v : Vocabulary) (g : Graph) (p : Id × Id) (s : Ty × Ty) :=
  TypeAt v g p.1 s.1 ∧ TypeAt v g p.2 s.2

private theorem type_entry {a : Author v g} (f : TypeEntryForm v g.ops e) :
    ∃ p out, (typeEntry v e).run g = some (p,out) ∧ Author v out ∧ Growth g out ∧ TypePair v out p e := by
  obtain ⟨i,m,ri,am,em,ty⟩ := author_type a f.1
  obtain ⟨j,out,rj,ao,eo,key⟩ := author_type am (em.graph.ops ▸ f.2)
  simp only [StateT.run] at ri rj
  exact ⟨(i,j),out,by simp [typeEntry,StateT.run,bind,StateT.bind,pure,StateT.pure,ri,rj],
    ao,em.trans eo,ty.later eo.graph,key⟩

private inductive TermPair (v : Vocabulary) (g : Graph) : Id × Id → SourceSubstitution.TermMaplet → Prop
  | var (r : Address v g i replacement.canonical) (k : Address v g j (CanonicalTerm.free ⟨n,t⟩)) :
      TermPair v g (i,j) (replacement,.var n t)

private theorem term_entry {a : Author v g} (f : EntryForm v g.ops e) :
    ∃ p out, (termEntry v e).run g = some (p,out) ∧ Author v out ∧ Growth g out ∧ TermPair v out p e := by
  obtain ⟨val,k⟩ := e
  obtain ⟨form,n,t,eq,ft⟩ := f
  change k = _ at eq
  subst k
  obtain ⟨i,m,ri,am,em,⟨x⟩⟩ := author_term a form
  let key := CanonicalTerm.free ⟨n,t⟩
  have good : Formed v m.ops [] key.term key.ty := Formed.free (em.graph.ops ▸ ft)
  obtain ⟨j,out,rj,ao,eo,k⟩ := author_term am good
  have scanned : (SourceTerm.var n t).check = some key := by
    apply (SourceTerm.check_eq_some_iff ..).mpr
    simp [SourceTerm.toDB,boundIndex,key,CanonicalTerm.free]
  simp only [StateT.run] at ri rj
  exact ⟨(i,j),out,by simp [termEntry,StateT.run,bind,StateT.bind,pure,StateT.pure,fetch,ri,rj,scanned],
    ao,em.trans eo,.var ⟨x.later eo.graph⟩ k⟩

theorem selected_slot (ms : Array Sequent) (q : Sequent) (sel : q ∈ ms.toList) :
    ∃ i, ms.findIdx? (· == q) = some i ∧ ms[i]? = some q := by
  have yes : (ms.findIdx? (· == q)).isSome := by
    obtain ⟨i,hi,read⟩ := List.getElem_of_mem sel
    simpa using (show ∃ i, ∃ h : i < ms.size, ms[i] = q from ⟨i,by simpa using hi,by simpa using read⟩)
  obtain ⟨i,h⟩ := Option.isSome_iff_exists.mp yes
  obtain ⟨lt,hit,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp h
  exact ⟨i,h,by simpa [beq_iff_eq.mp hit] using Array.getElem?_eq_getElem (xs := ms) lt⟩

theorem author_primitive (a : Author v g) (grants : Granted v g ms gs) (f : RequestForm v g.ops ms req) :
    ∃ op out, (primitive v ms req).run g = some (op,out) ∧ Author v out ∧ Growth g out ∧ Prepared v out ms gs op req := by
  cases f with
  | refl form | assume form =>
    obtain ⟨i,out,run,good,ext,⟨r⟩⟩ := author_term a form
    simp only [StateT.run] at run
    first
    | exact ⟨.refl i,out,by simp [primitive,StateT.run,bind,StateT.bind,pure,StateT.pure,run],good,ext,.refl r⟩
    | exact ⟨.assume i,out,by simp [primitive,StateT.run,bind,StateT.bind,pure,StateT.pure,run],good,ext,.assume r⟩
  | abs form =>
    obtain ⟨i,out,run,good,ext,r⟩ := author_type a form
    simp only [StateT.run] at run
    exact ⟨.abs _ i,out,by simp [primitive,StateT.run,bind,StateT.bind,pure,StateT.pure,run],good,ext,.abs r⟩
  | beta form =>
    obtain ⟨i,out,run,good,ext,r⟩ := author_named a form
    simp only [StateT.run] at run
    exact ⟨.beta i,out,by simp [primitive,StateT.run,bind,StateT.bind,pure,StateT.pure,run],good,ext,.beta r⟩
  | grant sel =>
    obtain ⟨i,found,r⟩ := selected_slot ms _ sel
    obtain ⟨j,slot,⟨x⟩⟩ := grants _ _ r
    exact ⟨.axiom i,g,by simp [primitive,StateT.run,bind,StateT.bind,pure,StateT.pure,fetch,found],a,.refl _,.grant r slot x⟩
  | @instType ss t formed =>
    obtain ⟨ids,out,run,good,ext,pairs⟩ := batch (v := v) (typeEntry v) (TypeEntryForm v g.ops) (TypePair v) g.ops
      (fun z e => ⟨z.1.later e.graph,z.2.later e.graph⟩)
      (fun h a eq => type_entry (a := a) (eq.symm ▸ h)) ss formed a rfl
    simp only [StateT.run] at run
    exact ⟨.instType ids,out,by simp [primitive,StateT.run,bind,StateT.bind,pure,StateT.pure,run],good,ext,.instType pairs⟩
  | @inst ss t formed =>
    obtain ⟨ids,out,run,good,ext,pairs⟩ := batch (v := v) (termEntry v) (EntryForm v g.ops) (TermPair v) g.ops
      (fun z e => by cases z with | var x k =>
        exact .var (x.elim fun r => ⟨r.later e.graph⟩) (k.elim fun r => ⟨r.later e.graph⟩))
      (fun h a eq => term_entry (a := a) (eq.symm ▸ h)) ss formed a rfl
    have result : Ordinary.SourceMaplets v out ids ss := by
      clear run formed
      induction pairs with | nil => exact .nil | cons p _ ih => cases p; exact .cons (by assumption) (by assumption) ih
    simp only [StateT.run] at run
    exact ⟨.inst ids,out,by simp [primitive,StateT.run,bind,StateT.bind,pure,StateT.pure,run],good,ext,.inst result⟩
  | trans => exact ⟨_,g,rfl,a,.refl _,.trans⟩
  | mkComb => exact ⟨_,g,rfl,a,.refl _,.mkComb⟩
  | eqMp => exact ⟨_,g,rfl,a,.refl _,.eqMp⟩
  | deduct => exact ⟨_,g,rfl,a,.refl _,.deduct⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
