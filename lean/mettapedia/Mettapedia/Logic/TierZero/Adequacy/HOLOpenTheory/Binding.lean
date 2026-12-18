module

public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Formation
public import Mettapedia.Logic.TierZero.Adequacy.HOLOps
public import Mettapedia.Languages.HOLLight.PrimitiveTransport

/-! Binding rules of the article presentation, interpreted on canonical OpenTheory terms. -/


@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleBinding

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open Mettapedia.Logic.TierZero.LogicalFramework

abbrev ArticleDerives (fr : Frame) (lib : List Tm) (j : Tm) :=
  Derivable (presOf (articleEnv 4) fr) lib j

private theorem consume {fr : Frame} {σ : Subst Nat Tm} {p : Pat} {ks : List Kind}
    {v : Tm} {vs : List Tm} (hp : p.inst σ = some v) (hs : instKinds fr σ ks = some vs) :
    instKinds fr σ (.consume p :: ks) = some (v :: vs) := by
  simp [instKinds,hp,hs]

private theorem compute {fr : Frame} {σ : Subst Nat Tm} {p : Pat} {args : List Pat}
    {f : List Tm → Option Tm} {ks : List Kind} {v : Tm} {xs vs : List Tm}
    (hi : instAll σ args = some xs) (hp : p.inst σ = some v) (hf : f xs = some v)
    (hs : instKinds fr σ ks = some vs) :
    instKinds fr σ (.compute p args f :: ks) = some vs := by simp [instKinds,hi,hp,hf,hs]

private theorem guard_ {fr : Frame} {σ : Subst Nat Tm} {args : List Pat} {ok : Frame → List Tm → Bool}
    {ks : List Kind} {xs vs : List Tm} (hi : instAll σ args = some xs) (hg : ok fr xs = true)
    (hs : instKinds fr σ ks = some vs) :
    instKinds fr σ (.check args ok :: ks) = some vs := by simp [instKinds,hi,hg,hs]

private theorem licensed {fr : Frame} {rule : Rule} {args ps : List Tm} {c : Tm}
    (hl : args.length = rule.nformals)
    (hc : rule.concl.inst (substOf args) = some c)
    (hp : instKinds fr (substOf args) rule.kinds = some ps) :
    rule.instance fr args = some (ps,c) := by simp [Rule.instance,hl,hc,hp]

theorem beta_instance (fr : Frame) (a b : Tm) (n : String) (u r : Tm)
    (opened : openVal u (varT n a) = some r) :
    betaRule.instance fr [a,u,str n,b,r] =
      some ([jd "hol.tm" [combT (bnd a u) (varT n a), b]],
        jd "hol.thm" [setT [], eqT b (combT (bnd a u) (varT n a)) r]) := by
  apply licensed rfl rfl
  apply consume rfl
  exact compute rfl rfl opened rfl

private theorem actual_abs (fr : Frame) (g b s t : Tm) (n : String) (a su tu : Tm)
    (fresh : absentOk (varT n a) g = true)
    (abss : abstractVal (varT n a) s = some su) (abst : abstractVal (varT n a) t = some tu) :
    absRule.instance fr [g,b,s,t,str n,a,su,tu] =
      some ([jd "hol.thm" [g,eqT b s t], jd "hol.tm" [varT n a,a]],
        jd "hol.thm" [g, eqT (funT a b) (bnd a su) (bnd a tu)]) := by
  apply licensed rfl rfl
  apply consume rfl
  apply consume rfl
  apply guard_ rfl fresh
  apply compute rfl rfl abss
  exact compute rfl rfl abst rfl

theorem derive_instance {fr : Frame} {lib ps : List Tm} {c : Tm} {ru : Rule} {name : String}
    {args : List Tm} (lookup : articleEnv 4 name = some ru)
    (hi : ru.instance fr args = some (ps, c)) (hs : ∀ p ∈ ps, ArticleDerives fr lib p) : ArticleDerives fr lib c := by
  apply Derivable.rule (r := name) (a := args)
  · simpa [presOf,lookup] using hi
  · intro j hj _
    exact hs j hj

private theorem beta_sem {t : CanonicalTerm} {out : Theorem}
    (h : PrimitiveStep (.binding (.betaConv t)) out) : BetaConvSemantics t out := by
  obtain ⟨step⟩ := h
  cases step with
  | binding e => exact (betaConvSemantics_iff_bindingStep t out).mpr ⟨e⟩

private theorem abs_sem {v : SourceVar} {p out : Theorem}
    (h : PrimitiveStep (.binding (.abs v p)) out) : AbsSemantics v p out := by
  obtain ⟨step⟩ := h
  cases step with
  | binding e => exact (absSemantics_iff_bindingStep v p out).mpr ⟨e⟩

/-- Direct LogicalFramework BETA for every pinned beta step whose argument is a variable.
Its formation premise may itself have a derivation of any length. -/
theorem beta_variable {fr : Frame} {lib : List Tm} {redex : CanonicalTerm} {out : Theorem}
    (v : SourceVar) (body : DBTerm)
    (shape : redex.term = .app (.abs v.ty body) (.free v))
    (step : PrimitiveStep (.binding (.betaConv redex)) out)
    (formation : ArticleDerives fr lib (jd "hol.tm" [encCT redex, encTy redex.ty])) :
    ArticleDerives fr lib (jd "hol.thm" [setT [], encCT out.sequent.concl]) ∧
      out.sequent.hyp = ∅ ∧ out.axioms = ∅ := by
  obtain ⟨reduced,equality,⟨dom,src,arg,sourceShape,resultShape⟩,eqn,parts⟩ := beta_sem step
  rw [shape] at sourceShape
  injection sourceShape with absEq argEq
  injection absEq with domEq srcEq
  subst dom src
  rw [← argEq] at resultShape
  have checked := redex.checked
  rw [shape] at checked
  cases ht : body.inferType [v.ty] with
  | none => simp [DBTerm.inferType, ht] at checked
  | some b =>
    have hb : Term.supportedAt 1 (encDB body) = true := encDB_supported body [v.ty] b ht
    have hv := encVar_supported v 0
    have ho : openVal (encDB body) (encVar v) = some (encDB reduced.term) := by
      rw [resultShape,openVal,ite_eq_left (by simp [hb,hv])]
      exact congrArg some (openT_encDB body (.free v) hb hv)
    refine ⟨?_,parts.2.1,parts.1⟩
    have eqbody := eqn.2
    rw [parts.2.2]
    simp only [encCT, eqbody, encDB_equalityDB, shape, encDB]
    apply derive_instance (name := "hol:BETA") (ru := betaRule) rfl
      (beta_instance fr (encTy v.ty) (encTy redex.ty) v.name.component (encDB body)
        (encDB reduced.term) ho)
    intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    simpa only [encCT,shape,encDB] using formation

private theorem absent_set (op : String → TypeOp) (v : SourceVar) (hv : VarOverSig op v)
    (hs : List CanonicalTerm) (sig : ∀ t ∈ hs, FreeOverSig op t.term)
    (fresh : ∀ t ∈ hs, ¬ DBTerm.FreeOccurrence v t.term) :
    absentOk (encVar v) (setT (hs.map encCT)) = true := by
  have noField : ∀ ts : List CanonicalTerm, (∀ t ∈ ts, FreeOverSig op t.term) →
      (∀ t ∈ ts, ¬ DBTerm.FreeOccurrence v t.term) →
      occursFields (encVar v) 0 (flds (ts.map encCT)) = false := by
    intro ts
    induction ts with
    | nil => simp [flds,occursFields]
    | cons hd tl ih =>
      intro sg fr
      have head : occursAt (encVar v) 0 (encCT hd) = false := by
        apply Bool.eq_false_iff.mpr
        exact fun h => fr hd (by simp) ((occursAt_encDB_iff op v hv hd.term 0 (sg hd (by simp))).mp h)
      simpa only [List.map_cons, flds, occursFields, Nat.add_zero,head,Bool.false_or] using
        ih (fun t h => sg t (.tail _ h)) (fun t h => fr t (.tail _ h))
  simp [absentOk, occursIn, setT, ex, flds, occursAt, occursFields, lift_encVar,
    encVar_ne_sym_head v "set" (by decide), occursAt_encVar_sym, noField hs sig fresh]

/-- The article matcher recovers an open binder template from the typing child. -/
theorem beta_recovers_body (fr : Frame) (a b : Tm) (name : String) (u r : Tm)
    (opened : openVal u (varT name a) = some r) :
    betaRule.solve fr [jd "hol.tm" [combT (bnd a u) (varT name a),b]] =
      some [a,u,str name,b,r] :=
  solve_instance fr (by decide : betaRule.determinedB = true)
    (beta_instance fr a b name u r opened)

private theorem abstract_encoded (op : String → TypeOp) (v : SourceVar) (hv : VarOverSig op v)
    (t : CanonicalTerm) (ht : FreeOverSig op t.term) :
    abstractVal (encVar v) (encCT t) = some (encDB (DBTerm.closeFreeAt v 0 t.term)) := by
  simp only [abstractVal,encVar_supported,encCT_supported,Bool.and_self,ite_true]
  exact congrArg some (encDB_closeFreeAt op v hv t.term 0 ht (encCT_supported t)).symm

/-- Both operand abstractions are computed by the installed rule. -/
theorem abs_instance_of_source {fr : Frame} {v : SourceVar} {p out : Theorem}
    (op : String → TypeOp) (hv : VarOverSig op v) (sig : FreeOverSig op p.sequent.concl.term)
    (hyps : List CanonicalTerm) (members : ∀ t, t ∈ hyps ↔ t ∈ p.sequent.hyp)
    (hypSig : ∀ t ∈ hyps, FreeOverSig op t.term)
    (step : PrimitiveStep (.binding (.abs v p)) out)
    : (∃ args, absRule.instance fr args = some
        ([jd "hol.thm" [setT (hyps.map encCT),encCT p.sequent.concl],jd "hol.tm" [encVar v,encTy v.ty]],
          jd "hol.thm" [setT (hyps.map encCT),encCT out.sequent.concl])) ∧
        out.sequent.hyp = p.sequent.hyp ∧ out.axioms = p.axioms := by
  obtain ⟨fresh,l,r,la,ra,e,view,absL,absR,eqn,parts⟩ := abs_sem step
  have fresh' := absent_set op v hv hyps hypSig fun t ht hocc => fresh ⟨t,(members t).mp ht,hocc⟩
  have lrsig : (True ∧ FreeOverSig op l.term) ∧ FreeOverSig op r.term := by
    simpa only [view.2,CanonicalTerm.equalityDB,FreeOverSig] using sig
  obtain rfl := (CanonicalTerm.abstractFree_eq_iff v l la).mpr absL
  obtain rfl := (CanonicalTerm.abstractFree_eq_iff v r ra).mpr absR
  refine ⟨?_,parts.2.1,parts.1⟩
  rw [parts.2.2]
  simp only [encCT,view.2,eqn.2,encDB_equalityDB,CanonicalTerm.abstractFree,encDB,encTy_function]
  exact ⟨_,actual_abs fr _ _ _ _ v.name.component (encTy v.ty) _ _ fresh'
    (abstract_encoded op v hv l lrsig.1.2) (abstract_encoded op v hv r lrsig.2)⟩

/-- A pinned ABS inference over a faithful signature gives a LogicalFramework derivation.
The finite list enumerating the hypotheses may reorder or repeat them. -/
theorem abs_source {fr : Frame} {lib : List Tm} {v : SourceVar} {p out : Theorem}
    (op : String → TypeOp) (hv : VarOverSig op v) (sig : FreeOverSig op p.sequent.concl.term)
    (hyps : List CanonicalTerm) (members : ∀ t, t ∈ hyps ↔ t ∈ p.sequent.hyp)
    (hypSig : ∀ t ∈ hyps, FreeOverSig op t.term)
    (step : PrimitiveStep (.binding (.abs v p)) out)
    (prem : ArticleDerives fr lib (jd "hol.thm" [setT (hyps.map encCT), encCT p.sequent.concl]))
    (variableFormation : ArticleDerives fr lib (jd "hol.tm" [encVar v, encTy v.ty])) :
    ArticleDerives fr lib (jd "hol.thm" [setT (hyps.map encCT), encCT out.sequent.concl]) ∧
      out.sequent.hyp = p.sequent.hyp ∧ out.axioms = p.axioms := by
  obtain ⟨⟨args,h⟩,hp,ha⟩ := abs_instance_of_source (fr := fr) op hv sig hyps members hypSig step
  refine ⟨derive_instance (name := "hol:ABS") rfl h ?_,hp,ha⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl
  · exact prem
  · exact variableFormation

namespace Controls

def frame : Frame := ⟨0,[]⟩
abbrev M := matcherOf (articleEnv 4) frame article_rules_determined
def z := varT "z" boolT
def p := varT "p" boolT
def idb := bnd boolT (.idx 0)
def compound := combT idb p
def hyps := [givenTm (str "z"), givenTm (str "p"),
  givenTm (ex [ex [z,compound]]), givenTm (setT [])]

def operand : CanonicalTerm :=
  ⟨.app (.abs Ty.bool (.bound 0)) (.free ⟨Name.global "p",Ty.bool⟩),Ty.bool,by
    simp [DBTerm.inferType,Ty.destFunction?_function]⟩

/-- Identity applied to an application, a legal general OpenTheory beta redex. -/
def compoundRedex : CanonicalTerm := ⟨.app (.abs Ty.bool (.bound 0)) operand.term,Ty.bool,by
  simp [DBTerm.inferType,Ty.destFunction?_function,operand]⟩

def eqResult : CanonicalTerm := ⟨CanonicalTerm.equalityDB Ty.bool compoundRedex.term operand.term,
  Ty.bool,by simp [CanonicalTerm.equalityDB,DBTerm.inferType, Ty.equality,
    Ty.destFunction?_function, compoundRedex,operand]⟩

def compoundResult := Theorem.emptyResult ∅ eqResult

theorem general_beta_source : PrimitiveStep (.binding (.betaConv compoundRedex)) compoundResult :=
  ⟨.binding (.betaConv operand eqResult ⟨Ty.bool,.bound 0,operand,rfl,by simp⟩
    ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl⟩)⟩

/-- LogicalFramework constructs an identity at bool, contracts it at a fresh variable,
then instantiates that variable with the compound operand. -/
def steps : List (ProofReconstruction.ImplicitNode (presOf (articleEnv 4) frame)) :=
  [("hol:ty.bool",[]), ("hol:tm.var",[.hyp 0,.node 0]), ("hol:tm.var",[.hyp 1,.node 0]),
   ("hol:tm.abs",[.node 1,.node 1]), ("hol:tm.comb",[.node 3,.node 1]),
   ("hol:BETA",[.node 4]), ("hol:tm.comb",[.node 3,.node 2]),
   ("hol:inst-pair",[.node 1,.node 6]), ("hol:INST",[.node 5,.hyp 2,.node 7,.hyp 3])]

theorem nonvariable_via_beta_inst :
    ProofReconstruction.checkImplicit M hyps steps (.node 8)
      (jd "hol.thm" [setT [], encCT compoundResult.sequent.concl]) = true := by decide +kernel

theorem nonvariable_direct_refused :
    betaRule.solve frame [jd "hol.tm" [encCT compoundRedex,boolT]] = none := by decide +kernel

/-- An unrelated root cannot be reported after the successful nine-step program. -/
theorem wrong_reduct_refused :
    ProofReconstruction.checkImplicit M hyps steps (.node 8)
      (jd "hol.thm" [setT [],eqT boolT (encCT compoundRedex) z]) = false := by decide +kernel

/-- Reusing the variable being abstracted in an assumption blocks the actual ABS matcher. -/
theorem abs_free_hyp_refused :
    absRule.solve frame [jd "hol.thm" [setT [z],eqT boolT z z], jd "hol.tm" [z,boolT]] = none := by
  decide +kernel

end Controls
end Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleBinding
