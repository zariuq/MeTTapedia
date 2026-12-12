module

public import Mettapedia.Languages.Megalodon.ComparisonDirectedSteps
public import Mettapedia.Languages.Megalodon.ComparisonSourceObjects

@[expose] public section

/-! # Source interpretation of the directed comparison derivation

A forward evaluation preserves representability at its start's placement.
When two such evaluations meet, only their ends are compared. Congruence
is transported in the child placement of each observed constructor.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.SourceFirings
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Substitution (instantiateBVar liftBVars)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.Compilation
open EvaluationLocalWords.Payload (raw raw_injective)
open RuleModuleBindings (Tm Tp)
open RuleModuleLazyConv
open AuthoredTerms (Spelling typeOf termOf)
open AuthoredConversion (Places)
open ConversionEvidence (MegRule)
open DirectedTrace (Evidence Eval Agreement)
open TermDecoder (Vocabulary coversTerm coversType)
open TypedSearch (Lifts SourceFrame)

structure Interprets (s : Spelling) (tt : TermTrie) (rows : List Atom) (R : Evidence) : Prop where
  law {k x y} : R k x y → Recording.Instance s tt k x y
  offer {k p q} : R k (raw p) (raw q) → Offered rows k p q

private theorem singletonPath {s tt w v rows a b} (one : ∃ h, TypedSearch.Permitted s tt w v rows a h b) : Path s tt w v rows a b := by
  obtain ⟨h,step⟩ := one
  exact ⟨[h],.cons step (.nil _)⟩

private theorem Path.chain {s tt w v rows a b c} (p : Path s tt w v rows a b) (q : Path s tt w v rows b c) :
    Path s tt w v rows a c := by
  obtain ⟨_,p⟩ := p; obtain ⟨_,q⟩ := q; exact ⟨_,p.trans q⟩

private theorem Path.wrap {s tt w v rows a b} (f : SourceFrame) (support : f.support v)
    (p : Path s tt (f.inside w) (f.dictionary v) rows a b) : Path s tt w v rows (f.plug a) (f.plug b) := by
  obtain ⟨_,p⟩ := p; exact ⟨_,p.under f support⟩

variable {s : Spelling} {tt : TermTrie} {rows : List Atom} {R : Evidence}

/-- Read the native weak-head path in the given term/type placement, with
all intermediate redexes justified by their original recorded firings. -/
theorem eval_source (interpret : Interprets s tt rows R) (closed : ClosedProtDefs tt) (w : Places) (v : Vocabulary)
    (globals : Globals tt v) {a b} (path : Eval R a b) : ∀ t, Ready v t → a = written s w t →
      ∃ u, b = written s w u ∧ Ready v u ∧ Path s tt w v rows t u := by
  induction path with
  | same a => intro t ready eq; exact ⟨t,eq,ready,[],.nil _⟩
  | trans _ _ left right =>
    intro t good eq
    obtain ⟨u,wire,gu,one⟩ := left t good eq
    obtain ⟨z,end_,gz,two⟩ := right u gu wire
    exact ⟨z,end_,gz,one.chain two⟩
  | beta record =>
    intro t good start
    cases interpret.law record with
    | beta dom b x =>
      obtain ⟨f,arg,rfl,fn,hx⟩ := read_app.mp start
      obtain ⟨domain_,body,rfl,hd,hb⟩ := read_lam.mp fn
      obtain rfl : dom = typeOf s w.types domain_ := raw_injective hd
      obtain rfl : b = w.underTerm.write s body := raw_injective hb
      obtain rfl : x = w.write s arg := raw_injective hx
      have issued := interpret.offer (p := w.write s (.app (.lam domain_ body) arg)) record
      obtain ⟨ready,permitted⟩ := term_beta good issued
      have bodyClosed := (Bool.and_eq_true_iff.mp good.2).1
      exact ⟨_,congrArg raw (AuthoredTerms.instantiate_term (s := s) (ρ := w.terms) (τ := w.types) (x := arg) bodyClosed),ready,singletonPath permitted⟩
  | typeBeta record =>
    intro t good start
    cases interpret.law record with
    | typeBeta b x =>
      obtain ⟨f,arg,rfl,fn,hx⟩ := read_typeApp.mp start
      obtain ⟨body,rfl,hb⟩ := read_typeLam.mp fn
      obtain rfl : b = w.underType.write s body := raw_injective hb
      obtain rfl : x = typeOf s w.types arg := raw_injective hx
      obtain ⟨ready,permitted⟩ := type_beta good (interpret.offer (p := w.write s (.typeApp (.typeLam body) arg)) record)
      exact ⟨_,congrArg raw (AuthoredTerms.instantiate_type (s := s) (ρ := w.terms) (τ := w.types) arg body),ready,singletonPath permitted⟩
  | unfold record =>
    intro t _ start
    cases interpret.law record with
    | unfold n i body found =>
      obtain rfl := read_named start
      cases eq : ttGetRankedFn tt n with
      | defn rank ty target =>
        rw [eq] at found
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj found)
        obtain ⟨ready,permitted⟩ := unfold_name closed globals eq (interpret.offer (p := w.write s (.named n)) record)
        obtain ⟨terms,types,_⟩ := closed n ty target (ttGetRankedFn_def_imp_ttGetFn eq)
        exact ⟨target,congrArg raw (AuthoredTerms.termOf_closed terms types),ready,singletonPath permitted⟩
      | _ => simp [eq,DerivedComparison.unfolding] at found
  | function _ _ ih =>
    intro t good eq
    obtain ⟨fn,arg,rfl,head_,rfl⟩ := read_app.mp eq
    obtain ⟨g,fg,ready,path⟩ := ih fn (ready_app.mp good).1 head_
    exact ⟨.app g arg,fg ▸ rfl,ready_app.mpr ⟨ready,(ready_app.mp good).2⟩,path.wrap (.function arg) (ready_app.mp good).2.readable⟩
  | typeFunction _ _ ih =>
    intro t good eq
    obtain ⟨fn,arg,rfl,head_,rfl⟩ := read_typeApp.mp eq
    obtain ⟨g,fg,ready,path⟩ := ih fn (ready_typeApp.mp good).1 head_
    exact ⟨.typeApp g arg,fg ▸ rfl,ready_typeApp.mpr ⟨ready,(ready_typeApp.mp good).2⟩,path.wrap (.typeFunction arg) (ready_typeApp.mp good).2⟩

private theorem Path.back {s tt w v rows a b} (p : Path s tt w v rows a b) (covered : coversTerm v v.bound a) : Path s tt w v rows b a := by
  obtain ⟨_,p⟩ := p; exact ⟨_,p.reverse covered⟩

private theorem material_eta {w : Places} {d x v' t} (law : Recording.Instance s tt .eta (lam d x) v') (source : v' = written s (w := w) t) :
    ∃ a : Pattern, d = raw a ∧ x = written s w.underTerm (termEtaBody t) := by
  generalize equation : lam d x = left at law
  cases law with
  | eta domain neutral =>
    have same := raw_injective source
    subst neutral
    have shape : d = raw domain ∧ x = app (raw (liftBVars 0 1 (w.write s t))) (bv ProgramText.Scope.zero) := by
      simpa [lam,con,ap,EvaluationLocalWords.PortRules.cells,form_eq] using equation
    refine ⟨_,shape.1,shape.2.trans ?_⟩
    apply congrArg raw (show Pattern.apply "App" [liftBVars 0 1 (w.write s t),.bvar 0] = _ from ?_)
    simp [Places.write,Places.underTerm,termEtaBody,termOf,AuthoredTerms.lift_term,AuthoredTerms.under]

private theorem material_typeEta {w : Places} {x v' t} (law : Recording.Instance s tt .teta (typeLam x) v') (source : v' = written s (w := w) t) :
    x = written s w.underType (typeEtaBody t) := by
  generalize equation : typeLam x = left at law
  cases law with
  | typeEta neutral =>
    have same := raw_injective source
    subst neutral
    have shape : x = typeApp (raw (liftBVars 0 1 (w.write s t))) (bv ProgramText.Scope.zero) := by
      simpa [typeLam,con,ap,EvaluationLocalWords.PortRules.cells,form_eq] using equation
    apply shape.trans
    apply congrArg raw (show Pattern.apply "TypeApp" [liftBVars 0 1 (w.write s t),.bvar 0] = _ from ?_)
    simp [Places.write,Places.underType,typeEtaBody,termOf,typeOf,AuthoredTerms.lift_type,AuthoredTerms.under]

private theorem eta_at {w : Places} {v rows dom expanded t} (interpret : Interprets s tt rows R)
    (ready : Ready v t) (support : coversType v v.bound dom)
    (record : R .eta (lam (writtenType s w dom) expanded) (written s w t)) :
    expanded = written s w.underTerm (termEtaBody t) ∧ Ready (deeper v) (termEtaBody t) ∧
      coversTerm v v.bound (.lam dom (termEtaBody t)) ∧ Path s tt w v rows (.lam dom (termEtaBody t)) t := by
  obtain ⟨_,_,wire⟩ := material_eta (interpret.law record) (s := s) (w := w) (t := t) rfl
  have exp : expanded = raw (AuthoredConversion.EtaQualification.expand .term (w.write s t)) := by
    rw [wire]; apply congrArg raw
    simp [Places.write,Places.underTerm,termEtaBody,termOf,AuthoredConversion.EtaQualification.expand,
      AuthoredConversion.EtaQualification.Family.application,AuthoredTerms.under,AuthoredTerms.lift_term]
  rw [exp] at record
  have issued := interpret.offer (p := .apply "Lam" [typeOf s w.types dom,.lambda none (AuthoredConversion.EtaQualification.expand .term (w.write s t))]) (q := w.write s t) record
  obtain ⟨child,enclosing,step⟩ := term_eta ready support issued
  exact ⟨wire,child,enclosing,singletonPath step⟩

private theorem type_eta_at {w : Places} {v rows expanded t} (interpret : Interprets s tt rows R)
    (ready : Ready v t) (record : R .teta (typeLam expanded) (written s w t)) :
    expanded = written s w.underType (typeEtaBody t) ∧ Ready (deeper v) (typeEtaBody t) ∧
      coversTerm v v.bound (.typeLam (typeEtaBody t)) ∧ Path s tt w v rows (.typeLam (typeEtaBody t)) t := by
  have wire := material_typeEta (interpret.law record) (s := s) (w := w) (t := t) rfl
  have exp : expanded = raw (AuthoredConversion.EtaQualification.expand .type (w.write s t)) := by
    rw [wire]; apply congrArg raw
    simp [Places.write,Places.underType,typeEtaBody,termOf,typeOf,AuthoredConversion.EtaQualification.expand,
      AuthoredConversion.EtaQualification.Family.application,AuthoredTerms.under,AuthoredTerms.lift_type]
  rw [exp] at record
  have issued := interpret.offer (p := .apply "TypeLam" [.lambda none (AuthoredConversion.EtaQualification.expand .type (w.write s t))]) (q := w.write s t) record
  obtain ⟨child,enclosing,step⟩ := type_eta ready issued
  exact ⟨wire,child,enclosing,singletonPath step⟩

/-- Source realization of the native proof tree. The induction moves the
scope into the matching child, including the body of an eta expansion. -/
theorem agreement_source (interpret : Interprets s tt rows R) (closed : ClosedProtDefs tt) {a b} (path : Agreement R a b) :
    ∀ (w : Places) (v : Vocabulary), Globals tt v → ∀ x y, Ready v x → Ready v y →
      a = written s w x → b = written s w y → Path s tt w v rows x y := by
  induction path with
  | same a =>
    intro w v _ x y _ _ hx hy
    obtain rfl := written_injective s w (hx.symm.trans hy)
    exact ⟨[],.nil _⟩
  | meet first second _ ih =>
    intro w v globals x y gx gy hx hy
    obtain ⟨x',one,goodX,left⟩ := eval_source interpret closed w v globals first x gx hx
    obtain ⟨y',two,goodY,right⟩ := eval_source interpret closed w v globals second y gy hy
    exact (left.chain (ih w v globals _ _ goodX goodY one two)).chain (right.back gy.readable)
  | app _ _ fn arg =>
    intro w v g x y gx gy hx hy
    obtain ⟨f,a,rfl,hf,ha⟩ := read_app.mp hx
    obtain ⟨k,b,rfl,hk,hb⟩ := read_app.mp hy
    obtain ⟨gf,ga⟩ := ready_app.mp gx; obtain ⟨gk,gb⟩ := ready_app.mp gy
    have left := fn w v g _ _ gf gk hf hk
    have right := arg w v g _ _ ga gb ha hb
    exact (left.wrap (.function a) ga.readable).chain (right.wrap (.argument k) gk.readable)
  | imp _ _ first second =>
    intro w v g x y gx gy hx hy
    obtain ⟨p,a,rfl,hp,ha⟩ := read_imp.mp hx
    obtain ⟨q,b,rfl,hq,hb⟩ := read_imp.mp hy
    obtain ⟨gp,ga⟩ := ready_imp.mp gx; obtain ⟨gq,gb⟩ := ready_imp.mp gy
    exact ((first w v g _ _ gp gq hp hq).wrap (.antecedent a) ga.readable).chain
      ((second w v g _ _ ga gb ha hb).wrap (.consequent q) gq.readable)
  | typeApp _ _ ih =>
    intro w v g x y gx gy hx hy
    obtain ⟨f,d,rfl,hf,hd⟩ := read_typeApp.mp hx
    obtain ⟨g',d',rfl,hg,hd'⟩ := read_typeApp.mp hy
    obtain rfl := writtenType_injective s w (hd.symm.trans hd')
    exact (ih w v g _ _ (ready_typeApp.mp gx).1 (ready_typeApp.mp gy).1 hf hg).wrap (.typeFunction d) (ready_typeApp.mp gx).2
  | lam _ _ ih =>
    intro w v g x y gx gy hx hy
    obtain ⟨d,p,rfl,hd,hp⟩ := read_lam.mp hx
    obtain ⟨d',q,rfl,hd',hq⟩ := read_lam.mp hy
    obtain rfl := writtenType_injective s w (hd.symm.trans hd')
    exact (ih w.underTerm (deeper v) (g.under (.lambdaBody d)) _ _ (ready_lam gx).2 (ready_lam gy).2 hp hq).wrap (.lambdaBody d) (ready_lam gx).1
  | all _ _ ih =>
    intro w v g x y gx gy hx hy
    obtain ⟨d,p,rfl,hd,hp⟩ := read_all.mp hx
    obtain ⟨d',q,rfl,hd',hq⟩ := read_all.mp hy
    obtain rfl := writtenType_injective s w (hd.symm.trans hd')
    exact (ih w.underTerm (deeper v) (g.under (.forallBody d)) _ _ (ready_all gx).2 (ready_all gy).2 hp hq).wrap (.forallBody d) (ready_all gx).1
  | typeLam _ ih =>
    intro w v g x y gx gy hx hy
    obtain ⟨p,rfl,hp⟩ := read_typeLam.mp hx; obtain ⟨q,rfl,hq⟩ := read_typeLam.mp hy
    exact (ih w.underType (deeper v) (g.under .typeLambdaBody) _ _ (ready_typeLam gx) (ready_typeLam gy) hp hq).wrap .typeLambdaBody trivial
  | typeAll _ ih =>
    intro w v g x y gx gy hx hy
    obtain ⟨p,rfl,hp⟩ := read_typeAll.mp hx; obtain ⟨q,rfl,hq⟩ := read_typeAll.mp hy
    exact (ih w.underType (deeper v) (g.under .typeForallBody) _ _ (ready_typeAll gx) (ready_typeAll gy) hp hq).wrap .typeForallBody trivial
  | etaLeft record _ ih =>
    intro w v g x y gx gy hx rfl
    obtain ⟨d,p,rfl,hd,hp⟩ := read_lam.mp hx
    rw [hd] at record
    obtain ⟨wire,inner,_,eta⟩ := eta_at interpret gy (ready_lam gx).1 record
    exact ((ih w.underTerm (deeper v) (g.under (.lambdaBody d)) _ _ (ready_lam gx).2 inner hp wire).wrap (.lambdaBody d) (ready_lam gx).1).chain eta
  | etaRight record _ ih =>
    intro w v g x y gx gy rfl hy
    obtain ⟨d,q,rfl,hd,hq⟩ := read_lam.mp hy
    rw [hd] at record
    obtain ⟨wire,inner,expanded,eta⟩ := eta_at interpret gx (ready_lam gy).1 record
    exact (eta.back expanded).chain ((ih w.underTerm (deeper v) (g.under (.lambdaBody d)) _ _ inner (ready_lam gy).2 wire hq).wrap (.lambdaBody d) (ready_lam gy).1)
  | typeEtaLeft record _ ih =>
    intro w v g x y gx gy hx rfl
    obtain ⟨p,rfl,hp⟩ := read_typeLam.mp hx
    obtain ⟨wire,inner,_,eta⟩ := type_eta_at interpret gy record
    exact ((ih w.underType (deeper v) (g.under .typeLambdaBody) _ _ (ready_typeLam gx) inner hp wire).wrap .typeLambdaBody trivial).chain eta
  | typeEtaRight record _ ih =>
    intro w v g x y gx gy rfl hy
    obtain ⟨q,rfl,hq⟩ := read_typeLam.mp hy
    obtain ⟨wire,inner,expanded,eta⟩ := type_eta_at interpret gx record
    exact (eta.back expanded).chain ((ih w.underType (deeper v) (g.under .typeLambdaBody) _ _ inner (ready_typeLam gy) wire hq).wrap .typeLambdaBody trivial)
end Mettapedia.Languages.Megalodon.ComparisonText.SourceFirings
