module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessLink
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeAuthoredAdmissionTerms

/-! # Constructing linked native syntax while compiling a source certificate

The authored emitter retains every pre-existing term, type and named origin.
Type-key validity follows from the actual guarded allocation operations.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeTermGraph HOLNativeInference Compiler

structure Growth (g h : Graph) : Prop where
  graph : Extends g h
  names : ∀ (i : Id) (row : NamedNode), g.named[i]? = some row → h.named[i]? = some row

theorem Growth.refl (g : Graph) : Growth g g := ⟨.refl _,fun _ _ x => x⟩
theorem Growth.trans (ab : Growth a b) (bc : Growth b c) : Growth a c :=
  ⟨ab.graph.trans bc.graph, fun i r x => bc.names i r (ab.names i r x)⟩

theorem Growth.of_interns (e : Interns g h) : Growth g h :=
  ⟨e.grows,fun _ _ seen => e.names ▸ seen⟩

structure Author (v : Vocabulary) (g : Graph) : Prop where
  healthy : Healthy g
  keys : checkTypeKeys g = true
  roles : Roles v g
  names : ∀ (i : Id) (row : NamedNode), g.named[i]? = some row → ∃ t, NamedLayout v g i t
  formation : HOLNativeAuthoredAdmission.Formation g

theorem Author.admitted (a : Author v g) : (admitSyntax g).isSome = true :=
  a.formation.admitted a.healthy

private def NameCell.grow {v g h i k t} (n : NameCell v g i k t) (e : Growth g h) :
    NameCell v h i k t := ⟨n.id,e.names _ _ n.row,n.term,n.source,n.resident.later e.graph⟩

theorem NamedLayout.grow (n : NamedLayout v g i t) (e : Growth g h) : NamedLayout v h i t := by
  induction n with
  | var ty row => exact .var (ty.later e.graph) (row.grow e)
  | const f ty row => exact .const f (ty.later e.graph) (row.grow e)
  | app _ _ row l r => exact .app l r (row.grow e)
  | abs ty _ row b => exact .abs (ty.later e.graph) b (row.grow e)

theorem Prepared.grow (p : Prepared v g ms gs op src) (e : Growth g h) : Prepared v h ms gs op src := by
  cases p with
  | refl x => exact .refl (x.later e.graph)
  | assume x => exact .assume (x.later e.graph)
  | grant s slot x => exact .grant s slot (x.later e.graph)
  | abs ty => exact .abs (ty.later e.graph)
  | beta x => exact .beta (x.grow e)
  | inst m => exact .inst (m.later e.graph)
  | instType m => exact .instType (m.later e.graph)
  | trans => exact .trans
  | mkComb => exact .mkComb
  | eqMp => exact .eqMp
  | deduct => exact .deduct

theorem Author.interns (a : Author v g) (e : Interns g h) (hh : Healthy h)
    (fresh : ∀ i, g.terms.size ≤ i → i < h.terms.size → HOLNativeDemandFormation.Scoped h i) : Author v h :=
  ⟨hh,e.typeKeys a.healthy.canonical a.keys,a.roles.later e.grows,fun i r seen => by
    obtain ⟨t,old⟩ := a.names i r (e.names.symm ▸ seen)
    exact ⟨t,old.grow (Growth.of_interns e)⟩,a.formation.interns e hh fresh⟩

mutual
  theorem emitType_interns (v : Vocabulary) (t : Ty) (g out : Graph) (i : Id)
      (run : (emitType v t).run g = some (i,out)) : Interns g out := by
    cases t with
    | var n =>
      change (mkType g (.var n)).map (fun p => (p.2,p.1)) = some (i,out) at run
      obtain ⟨⟨h,k⟩,ok,eq⟩ := Option.map_eq_some_iff.mp run
      cases eq
      exact intern_mkType ok
    | op sym args =>
      simp only [emitType,StateT.run,bind,StateT.bind,fetch,issue] at run
      obtain ⟨⟨k,before⟩,find,next⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨tag,f,eq⟩ := Option.map_eq_some_iff.mp find
      cases eq
      obtain ⟨⟨xs,mid⟩,built,last⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨⟨h,j⟩,one,eq⟩ := Option.map_eq_some_iff.mp last
      cases eq
      exact (emitTypes_interns v args g mid xs built).trans (intern_mkType one)
  theorem emitTypes_interns (v : Vocabulary) (ts : List Ty) (g out : Graph) (is : List Id)
      (run : (emitTypes v ts).run g = some (is,out)) : Interns g out := by
    cases ts with
    | nil => cases Option.some.inj run; exact .refl
    | cons t ts =>
      obtain ⟨⟨i,m⟩,a,rest⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨ks,h⟩,b,done⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj done
      exact (emitType_interns v t g m i a).trans (emitTypes_interns v ts m _ ks b)
end

theorem emitTerm_interns (v : Vocabulary) (t : DBTerm) (g out : Graph) (env : List Id) (i : Id)
    (run : (emitTerm v env t).run g = some (i,out)) : Interns g out := by
  induction t generalizing g out env i with
  | const c ty =>
    obtain ⟨⟨_,before⟩,f,r⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp f
    cases eq
    obtain ⟨⟨d,m⟩,ts,last⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨⟨_,_⟩,issued,eq⟩ := Option.map_eq_some_iff.mp last
    cases eq
    exact (emitType_interns v _ _ _ _ ts).trans (intern_mkConst issued)
  | free x =>
    obtain ⟨⟨d,m⟩,ts,last⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨_,_⟩,issued,eq⟩ := Option.map_eq_some_iff.mp last
    cases eq
    exact (emitType_interns v _ _ _ _ ts).trans (intern_mkFree issued)
  | bound n =>
    obtain ⟨⟨d,m⟩,rs,ret⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp rs
    cases eq
    cases Option.some.inj ret
    exact .termRow .refl _
  | app f x left right =>
    obtain ⟨⟨a,m⟩,l,more⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨b,h⟩,r,last⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨_,_⟩,issued,eq⟩ := Option.map_eq_some_iff.mp last
    cases eq
    exact ((left _ _ _ _ l).trans (right _ _ _ _ r)).trans (intern_appCode issued)
  | abs t b child =>
    obtain ⟨⟨d,m⟩,ts,more⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨b0,h⟩,r,last⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨_,_⟩,issued,eq⟩ := Option.map_eq_some_iff.mp last
    cases eq
    exact ((emitType_interns v _ _ _ _ ts).trans (child _ _ _ _ r)).trans (intern_lambdaCode issued)

theorem author_type (a : Author v g) (f : SourceType v g.ops t) :
    ∃ i out, (emitType v t).run g = some (i,out) ∧ Author v out ∧ Growth g out ∧ TypeAt v out i t := by
  obtain ⟨i,h,run,ok,_,found⟩ := emitType_complete f _ a.healthy rfl
  have e := emitType_interns v t g h i run
  have noTerms := HOLNativeAuthoredAdmission.emitType_terms v t g h i run
  exact ⟨i,h,run,a.interns e ok (fun j lo hi => (not_lt_of_ge lo (noTerms ▸ hi)).elim),Growth.of_interns e,found⟩

theorem author_term (a : Author v g) {t : CanonicalTerm} (f : Formed v g.ops [] t.term t.ty) :
    ∃ i out, (emitTerm v [] t.term).run g = some (i,out) ∧ Author v out ∧ Growth g out ∧ Address v out i t := by
  obtain ⟨i,h,run,ok,_,found⟩ := emitClosed_complete f a.roles a.healthy
  have e := emitTerm_interns v t.term g h [] i run
  obtain ⟨r⟩ := found
  have coverage := HOLNativeAuthoredAdmission.emitTerm_covered v (emitTerm_interns v) t.term g h [] i run
  exact ⟨i,h,run,a.interns e ok (fun j lo hi =>
    (coverage j lo hi).in_scope (HOLNativeDemandFormation.scope_of_source r.source)),Growth.of_interns e,⟨r⟩⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
