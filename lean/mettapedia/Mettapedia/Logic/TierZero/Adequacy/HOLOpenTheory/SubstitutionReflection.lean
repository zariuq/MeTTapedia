module

public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.SubstitutionReader
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Signature

/-! Reconstruction of an independently typed source substitution from an
accepted LogicalFramework rule and the interpretations of its actual children. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOL.OpenTheorySubstitution.Reflection
open Mettapedia.Languages.OpenTheory
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources

private theorem fields_read {fs : Fields Head} {ns : List Tm} (h : fieldsAtZero fs = some ns) :
    fs = flds ns := by
  cases fs with
  | nil => cases h; rfl
  | cons d t fs =>
    cases d with
    | succ => cases h
    | zero =>
      cases e : fieldsAtZero fs with
      | none => simp [fieldsAtZero,e] at h
      | some ts =>
        simp only [fieldsAtZero,e,Option.map_some,Option.some.injEq] at h
        cases h
        exact congrArg (Fields.cons 0 t) (fields_read e)

termination_by structural fs

private theorem list_read {s : Tm} {ns : List Tm} (h : listElems s = some ns) : s = ex ns := by
  unfold listElems at h
  split at h
  · rw [fields_read h]; rfl
  · cases h

private theorem each_read (tag : String) (s : Tm) (ns : List Tm) (h : listElems s = some ns)
    (σ : Subst Nat Tm) : eachJudgments s 5 (pjd tag [pv 5]) σ = some (ns.map fun n => jd tag [n]) := by
  simp only [eachJudgments,h,Option.bind_some]
  clear h
  induction ns with
  | nil => rfl
  | cons a xs ih => simp only [List.mapM_cons, List.map_cons,ih]; rfl

/-- All five operands and the ordered judgments that the raw rule demanded.
The last two fields record both computations extracted from acceptance. -/
structure Raw (isType : Bool) (args kids : List Tm) (goal : Tm) where
  inputSet : Tm
  inputConcl : Tm
  nodes : List Tm
  outputSet : Tm
  outputConcl : Tm
  arguments : args = [inputSet,inputConcl,ex nodes,outputSet,outputConcl]
  children : kids = [jd "hol.thm" [inputSet,inputConcl],givenTm (ex nodes)] ++
    nodes.map (fun n => jd (pairTag isType) [n]) ++ [givenTm outputSet]
  conclusion : goal = jd "hol.thm" [outputSet,outputConcl]
  image : imageOfOk outputSet (ex nodes) inputSet = true
  computed : substVal (ex nodes) inputConcl = some outputConcl

/-- The prior theorem is the sole theorem-shaped child. Data and maplet
children cannot be mistaken for an additional assumption. -/
theorem Raw.theorem_child {b : Bool} {args kids : List Tm} {j : Tm}
    (r : Raw b args kids j) (g p : Tm) :
    jd "hol.thm" [g,p] ∈ kids ↔ g = r.inputSet ∧ p = r.inputConcl := by
  have e := congrArg (fun ks : List Tm => jd "hol.thm" [g,p] ∈ ks) r.children
  apply Iff.trans (Iff.of_eq e)
  cases b <;> simp [pairTag,jd,givenTm,ex,flds,sym]

private theorem raw_five (isType : Bool) (fr : Frame) (g p s g' p' : Tm) {kids : List Tm} {goal : Tm}
    (h : (phaseRule isType).instance fr [g,p,s,g',p'] = some (kids,goal)) :
    Nonempty (Raw isType [g,p,s,g',p'] kids goal) := by
  let σ := substOf [g,p,s,g',p']
  have v0 : (pv 0).inst σ = some g := rfl
  have v1 : (pv 1).inst σ = some p := rfl
  have v2 : (pv 2).inst σ = some s := rfl
  have v3 : (pv 3).inst σ = some g' := rfl
  have v4 : (pv 4).inst σ = some p' := rfl
  have j0 : (thmJ (pv 0) (pv 1)).inst σ = some (jd "hol.thm" [g,p]) := rfl
  have j1 : (thmJ (pv 3) (pv 4)).inst σ = some (jd "hol.thm" [g',p']) := rfl
  have s2 : (givenPat (pv 2)).inst σ = some (givenTm s) := rfl
  have s3 : (givenPat (pv 3)).inst σ = some (givenTm g') := rfl
  dsimp only [σ] at v0 v1 v2 v3 v4 j0 j1 s2 s3
  have reduced : (phaseRule isType).instance fr [g,p,s,g',p'] =
      (match eachJudgments s 5 (pjd (pairTag isType) [pv 5]) σ with
       | some ns => if imageOfOk g' s g && decide (substVal s p = some p') then
           some (([jd "hol.thm" [g,p], givenTm s] ++ ns ++ [givenTm g']),jd "hol.thm" [g',p']) else none
       | none => none) := by
    cases he : eachJudgments s 5 (pjd (pairTag isType) [pv 5]) σ <;> cases isType <;>
      simp only [pairTag,σ,Bool.false_eq_true,ite_false,ite_true] at he <;> cases a : imageOfOk g' s g <;> by_cases b : substVal s p = some p' <;>
      simp only [phaseRule, instTypeRule, instRule, Rule.instance, Rule.kinds, Premise.kind,
        List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.reduceAdd,
        Bool.false_eq_true, ite_false, ite_true, instKinds, instAll, j0, j1, v0, v1, v2, v3,
        v4, s2, s3, a,b,Option.bind_some, instPairJ, typePairJ,he] <;> rfl
  rw [reduced] at h
  cases hs : listElems s with
  | none => simp [eachJudgments,hs] at h
  | some ns =>
    rw [each_read _ s ns hs σ] at h
    by_cases hi : imageOfOk g' s g = true
    · by_cases hc : substVal s p = some p'
      · simp only [hi,hc,decide_true,Bool.and_self,ite_true,Option.some.injEq,Prod.mk.injEq] at h
        obtain rfl := list_read hs
        exact ⟨⟨g,p,ns,g',p',rfl,h.1.symm,h.2.symm,hi,hc⟩⟩
      · simp [hc] at h
    · simp [hi] at h

/-- No operand shape is required of the submitted instance. -/
theorem raw_instance {isType : Bool} {fr : Frame} {args kids : List Tm} {goal : Tm}
    (ok : (phaseRule isType).instance fr args = some (kids,goal)) :
    Nonempty (Raw isType args kids goal) := by
  have len : args.length = 5 := by
    have := ok
    unfold Rule.instance at this
    split at this
    · rename_i n; cases isType <;> exact n
    · cases this
  obtain ⟨a,b,c,d,e,rfl⟩ : ∃ a b c d e, args = [a,b,c,d,e] := by
    cases args with | nil => simp at len | cons a xs =>
    cases xs with | nil => simp at len | cons b xs =>
    cases xs with | nil => simp at len | cons c xs =>
    cases xs with | nil => simp at len | cons d xs =>
    cases xs with | nil => simp at len | cons e xs =>
    cases xs with | nil => exact ⟨a,b,c,d,e,rfl⟩ | cons => simp at len
  exact raw_five isType fr a b c d e ok

/-- The receiving interpretation of a type-pair child. -/
structure TypeEntry (sig : ArticleSignature) where
  name : Name
  value : Ty
  global : NameGlobal name
  inSignature : TyOverSig sig.operator value

/-- The receiving interpretation of a term-pair child includes both typing
premises of the installed pair rule and the identity of its variable key. -/
structure TermEntry (sig : ArticleSignature) where
  var : SourceVar
  value : CheckedSourceTerm
  keyOver : VarOverSig sig.operator var
  valueOver : DBOver sig value.canonical.term
  typed : value.ty = var.ty

def Entry (sig : ArticleSignature) : Bool → Type
  | true => TypeEntry sig
  | false => TermEntry sig

def encoded {sig : ArticleSignature} : (b : Bool) → Entry sig b → Tm × Tm
  | true, e => (tyvarT e.name.component, encTy e.value)
  | false, e => (encVar e.var, encCT e.value.canonical)

def readSubst {sig : ArticleSignature} : (b : Bool) → List (Entry sig b) → TypeCorrectTermSubstitution
  | true, es => .ofTypes ⟨es.map fun e => (e.name,e.value)⟩
  | false, es => ⟨⟨TypeSubst.empty, es.map fun e => (e.var,e.value)⟩, by
      intro p hp
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
      exact e.typed⟩

private theorem rule_arity {rule : Rule} {fr : Frame} {args kids : List Tm} {j : Tm}
    (h : rule.instance fr args = some (kids,j)) : args.length = rule.nformals := by
  unfold Rule.instance at h
  split at h
  · assumption
  · cases h

private theorem typeVar_shape (t : Ty) (n : Tm) (h : encTy t = ex [sym "hol:tyvar",n]) :
    ∃ k, t = .var k ∧ n = str k.component := by
  cases t with
  | var k =>
    refine ⟨k,rfl,?_⟩
    simpa [encTy,tyvarT,ex,flds] using h.symm
  | op k args => simp [encTy,tyappT,ex,flds,sym] at h

private theorem var_shape (t : DBTerm) (n a : Tm) (h : encDB t = ex [sym "hol:var",n,a]) :
    ∃ x, t = .free x ∧ n = str x.name.component ∧ a = encTy x.ty := by
  cases t with
  | free x =>
    refine ⟨x,rfl,?_⟩
    simpa [encDB,varT,ex,flds] using h.symm
  | const _ _ => simp [encDB,constT,ex,flds,sym] at h
  | app _ _ => simp [encDB,combT,ex,flds,sym] at h
  | abs _ _ => simp [encDB,bnd,ex] at h
  | bound _ => simp [encDB,ex] at h

/-- A raw type-pair child can itself be interpreted from its two actual
type-formation children. The source variable name is recovered from the
first child's shape. -/
theorem type_pair_of_formation (sig : ArticleSignature) (fr : Frame) (args kids : List Tm) (j : Tm)
    (accepted : typePairRule.instance fr args = some (kids,j))
    (formation : ∀ t, jd "hol.ty" [t] ∈ kids → ∃ a, encTy a = t ∧ TyOverSig sig.operator a) :
    ∃ e : Entry sig true, j = jd (pairTag true) [pairNode (encoded true e)] := by
  have n : args.length = 2 := rule_arity accepted
  obtain ⟨key,value,rfl⟩ : ∃ key value, args = [key,value] := by
    cases args with | nil => simp at n | cons key xs =>
    cases xs with | nil => simp at n | cons val xs =>
    cases xs with | nil => exact ⟨key,val,rfl⟩ | cons => simp at n
  let k := ex [sym "hol:tyvar",key]
  change some ([jd "hol.ty" [k],jd "hol.ty" [value]],jd "hol.type-pair" [ex [k,value]]) = _ at accepted
  cases Option.some.inj accepted
  obtain ⟨a,ha,oa⟩ := formation k (by simp)
  obtain ⟨v,hv,ov⟩ := formation value (by simp)
  obtain ⟨name,rfl,ek⟩ := typeVar_shape a key ha
  exact ⟨⟨name,v,oa,ov⟩,by simp [pairTag,pairNode,encoded,k,tyvarT,ek,hv]⟩

/-- A raw term-pair child's two independent formation witnesses determine
its key and replacement. The receiver's type identity theorem supplies the
source typing side condition. -/
theorem term_pair_of_formation (sig : ArticleSignature) (fr : Frame) (args kids : List Tm) (j : Tm)
    (accepted : instPairRule.instance fr args = some (kids,j))
    (formation : ∀ t a, jd "hol.tm" [t,a] ∈ kids → ∃ z : CheckedSourceTerm,
      encCT z.canonical = t ∧ encTy z.ty = a ∧ DBOver sig z.canonical.term ∧ TyOverSig sig.operator z.ty) :
    ∃ e : Entry sig false, j = jd (pairTag false) [pairNode (encoded false e)] := by
  have n : args.length = 3 := rule_arity accepted
  obtain ⟨name,a,val,rfl⟩ : ∃ name a val, args = [name,a,val] := by
    cases args with | nil => simp at n | cons k xs =>
    cases xs with | nil => simp at n | cons a xs =>
    cases xs with | nil => simp at n | cons v xs =>
    cases xs with | nil => exact ⟨k,a,v,rfl⟩ | cons => simp at n
  let k := ex [sym "hol:var",name,a]
  change some ([jd "hol.tm" [k,a],jd "hol.tm" [val,a]],jd "hol.inst-pair" [ex [k,val]]) = _ at accepted
  cases Option.some.inj accepted
  obtain ⟨z,hz,_,ko,_⟩ := formation k a (by simp)
  obtain ⟨r,hr,tr,ro,rt⟩ := formation val a (by simp)
  obtain ⟨v,et,en,ea⟩ := var_shape _ name a hz
  rw [et] at ko
  have typed := encTy_inj sig.operator rt ko.2 (tr.trans ea)
  exact ⟨⟨v,r,ko,ro,typed⟩,by simp [pairTag,pairNode,encoded,encVar,varT,k,en,ea,hr]⟩

private theorem read_list {sig : ArticleSignature} (b : Bool) (ns : List Tm)
    (licensed : ∀ n ∈ ns, ∃ e : Entry sig b, pairNode (encoded b e) = n) :
    ∃ es : List (Entry sig b), ns = (es.map (encoded b)).map pairNode := by
  induction ns with
  | nil => exact ⟨[],rfl⟩
  | cons n ns ih =>
    obtain ⟨e,he⟩ := licensed n (by simp)
    obtain ⟨tail,ht⟩ := ih (fun x hx => licensed x (by simp [hx]))
    exact ⟨e :: tail, by rw [← he,ht]; rfl⟩

mutual
private theorem type_closed (sig : ArticleSignature) (s : TypeSubst)
    (vals : ∀ p ∈ s.entries, TyOverSig sig.operator p.2) : ∀ t,
    TyOverSig sig.operator t → TyOverSig sig.operator (s.apply t)
  | .var n, hn => by
    rw [TypeSubst.apply_var]
    cases hl : s.lookup n with
    | none => exact hn
    | some t =>
      obtain ⟨l,r,he,_⟩ := List.lookup_eq_some_iff.mp hl
      exact vals (n,t) (by simp [he])
  | .op o args, ⟨ho,ha⟩ => by
    rw [TypeSubst.apply_op]
    exact ⟨ho,types_closed sig s vals args ha⟩
private theorem types_closed (sig : ArticleSignature) (s : TypeSubst)
    (vals : ∀ p ∈ s.entries, TyOverSig sig.operator p.2) : ∀ ts,
    TysOverSig sig.operator ts → TysOverSig sig.operator (ts.map s.apply)
  | [],_ => trivial
  | t :: ts,⟨h,hs⟩ => ⟨type_closed sig s vals t h,types_closed sig s vals ts hs⟩
end

private theorem term_closed (sig : ArticleSignature) (s : TermSubst)
    (ts : ∀ p ∈ s.types.entries, TyOverSig sig.operator p.2)
    (vs : ∀ p ∈ s.entries, DBOver sig p.2.canonical.term) :
    ∀ t, DBOver sig t → DBOver sig (s.applyDB t)
  | .const c a, ⟨hc,ha⟩ => by rw [TermSubst.applyDB_const]; exact ⟨hc,type_closed sig _ ts _ ha⟩
  | .free x, hx => by
    cases h : s.lookup (s.types.applyVar x) with
    | none =>
      rw [TermSubst.applyDB_free_of_lookup_none _ _ h]
      exact ⟨hx.1,type_closed sig _ ts _ hx.2⟩
    | some v =>
      rw [TermSubst.applyDB_free_of_lookup_some _ _ _ h]
      obtain ⟨p,hp,_,rfl⟩ := TermSubst.lookup_mem h
      exact vs p hp
  | .bound _, _ => by rw [TermSubst.applyDB_bound]; trivial
  | .app f x, ⟨hf,hx⟩ => by
    rw [TermSubst.applyDB_app]; exact ⟨term_closed sig s ts vs f hf,term_closed sig s ts vs x hx⟩
  | .abs ty t, ⟨ht,hb⟩ => by
    rw [TermSubst.applyDB_abs]; exact ⟨type_closed sig _ ts _ ht,term_closed sig s ts vs t hb⟩

private theorem annotated (sig : ArticleSignature) : ∀ t, DBOver sig t → AnnotOverSig sig.operator t
  | .const _ _, h => h.2
  | .free _, h => h.2
  | .bound _, _ => trivial
  | .app f x, ⟨hf,hx⟩ => ⟨annotated sig f hf,annotated sig x hx⟩
  | .abs _ t, ⟨ht,hb⟩ => ⟨ht,annotated sig t hb⟩

private theorem emptyPost (sig : ArticleSignature) : ∀ t, DBOver sig t → PostVars sig.operator TypeSubst.empty t
  | .const .., _ | .bound _, _ => trivial
  | .free ⟨n,ty⟩, h => by simpa [PostVars,DBOver,TypeSubst.applyVar] using h
  | .app f x, ⟨hf,hx⟩ => ⟨emptyPost sig f hf,emptyPost sig x hx⟩
  | .abs _ b, hb => emptyPost sig b hb.2

private theorem read_action (sig : ArticleSignature) (b : Bool) (es : List (Entry sig b))
    (t : CanonicalTerm) (htm : DBOver sig t.term) :
    substT (es.map (encoded b)) (encCT t) = encCT ((readSubst b es).apply t) ∧
    DBOver sig ((readSubst b es).apply t).term := by
  cases b with
  | true =>
    let s : TypeSubst := ⟨es.map fun e => (e.name,e.value)⟩
    have vals : ∀ e ∈ s.entries, TyOverSig sig.operator e.2 := by
      intro e he; obtain ⟨p,_,rfl⟩ := List.mem_map.mp he; exact p.inSignature
    have keys : TypeSubstGlobal s := by
      intro e he; obtain ⟨p,_,rfl⟩ := List.mem_map.mp he; exact p.global
    have ht := substAt_encDB_types sig.operator s keys t.term 0 (annotated sig _ htm)
    refine ⟨?_,term_closed sig ⟨s,[]⟩ vals (by simp) _ htm⟩
    rw [show @encoded sig true = (fun e => (tyvarT e.name.component, encTy e.value)) from funext (fun _ => rfl)]
    simpa only [s,encTypeSubst,List.map_map,Function.comp_def,readSubst,
      TypeCorrectTermSubstitution.apply,TermSubst.applyChecked,encCT,substT,TypeCorrectTermSubstitution.ofTypes] using ht
  | false =>
    let s : TermSubst := (readSubst false es).raw
    have keys : KeysOver sig.operator s.entries := by
      intro e he; obtain ⟨p,_,rfl⟩ := List.mem_map.mp he; exact p.keyOver
    have vals : ∀ e ∈ s.entries, DBOver sig e.2.canonical.term := by
      intro e he; obtain ⟨p,_,rfl⟩ := List.mem_map.mp he; exact p.valueOver
    have ht := termPhase sig.operator s keys t.term 0 (emptyPost sig _ htm)
    change substAt (termPairs s.entries) 0 (encDB ((TermSubst.mk TypeSubst.empty []).applyDB t.term)) = _ at ht
    rw [TermSubst.typeInstance_identity] at ht
    refine ⟨?_,term_closed sig s (by simp [s,readSubst,TypeSubst.empty]) vals _ htm⟩
    rw [show @encoded sig false = (fun e => (encVar e.var, encCT e.value.canonical)) from funext (fun _ => rfl)]
    simpa only [s,readSubst,termPairs,List.map_map,Function.comp_def,
      TypeCorrectTermSubstitution.apply,TermSubst.applyChecked,encCT,substT] using ht

/-- The receiving interpretation of a theorem judgment, including enough
signature closure for the theorem to be consumed by another inference. -/
structure Represents (sig : ArticleSignature) (g p : Tm) (th : Theorem) : Prop where
  conclusion : encCT th.sequent.concl = p
  hypotheses : EncSet g th.sequent.hyp
  conclusionOver : DBOver sig th.sequent.concl.term
  hypothesesOver : ∀ t ∈ th.sequent.hyp, DBOver sig t.term

private theorem image_reflect {s : TypeCorrectTermSubstitution} {ps : List (Tm × Tm)}
    {g g' : Tm} {hs : Finset CanonicalTerm} (hg : EncSet g hs)
    (action : ∀ t ∈ hs, substT ps (encCT t) = encCT (s.apply t))
    (h : imageOfOk g' (pairsValue ps) g = true) : EncSet g' (s.applyHypotheses hs) := by
  obtain ⟨xs,initial,represented⟩ := hg
  cases h' : setMembers g' with
  | none => simp [imageOfOk,h'] at h
  | some ys =>
    simp only [imageOfOk,h',decode_pairsValue,initial,Bool.and_eq_true,List.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨_,forward,back⟩ := h
    refine ⟨ys,h',?_⟩
    intro m
    constructor
    · intro hm
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (back m hm)
      obtain ⟨t,ht,rfl⟩ := (represented x).mp hx
      exact ⟨s.apply t,Finset.mem_image_of_mem _ ht,(action t ht).symm⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      apply forward
      exact List.mem_map.mpr ⟨encCT t,(represented _).mpr ⟨t,ht,rfl⟩,action t ht⟩

/-- An accepted raw kernel inference has a source primitive step under a
represented parent and the receiver's interpretation of its pair judgments.
Every list and source output is recovered; hypothesis order and repetition
remain free. Any policy satisfied by the parent's grants is inherited. -/
theorem reflect_instance (sig : ArticleSignature) (b : Bool) (fr : Frame)
    (args kids : List Tm) (j : Tm) (input : Theorem) (permits : Sequent → Prop)
    (policy : ∀ ax ∈ input.axioms, permits ax)
    (success : (phaseRule b).instance fr args = some (kids,j))
    (prior : ∀ g p, jd "hol.thm" [g,p] ∈ kids → Represents sig g p input)
    (licensed : ∀ n, jd (pairTag b) [n] ∈ kids →
      ∃ e : Entry sig b, pairNode (encoded b e) = n) :
    ∃ (r : Raw b args kids j) (es : List (Entry sig b)) (out : Theorem),
      r.nodes = (es.map (encoded b)).map pairNode ∧
      checkPrimitive (.subst (readSubst b es) input) = some out ∧
      PrimitiveStep (.subst (readSubst b es) input) out ∧
      Represents sig r.outputSet r.outputConcl out ∧
      out.axioms = input.axioms ∧ ∀ ax ∈ out.axioms, permits ax := by
  obtain ⟨r⟩ := raw_instance success
  have child (k : Tm) := congrArg (fun ks : List Tm => k ∈ ks) r.children
  have parent := prior r.inputSet r.inputConcl ((child _).mpr (by simp))
  have covers (n : Tm) (hn : n ∈ r.nodes) : ∃ e : Entry sig b, pairNode (encoded b e) = n :=
    licensed n ((child _).mpr (by
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨n,hn,rfl⟩))
  obtain ⟨es,he⟩ := read_list b r.nodes covers
  let S := readSubst b es
  let out := substituteTheorem S input
  have wire : ex r.nodes = pairsValue (es.map (encoded b)) := by rw [he]; rfl
  have accepted : checkPrimitive (.subst S input) = some out := rfl
  refine ⟨r,es,out,he,accepted,(checkPrimitive_eq_some_iff _ _).mp accepted,?_,rfl,policy⟩
  have comp := r.computed
  simp only [wire,← parent.conclusion,substVal,decode_pairsValue] at comp
  split at comp
  · have c := Option.some.inj comp
    have acts := read_action sig b es input.sequent.concl parent.conclusionOver
    refine ⟨acts.1.symm.trans c,?_,acts.2,?_⟩
    · apply image_reflect parent.hypotheses (fun t ht => (read_action sig b es t (parent.hypothesesOver t ht)).1)
      simpa only [wire] using r.image
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
      exact (read_action sig b es x (parent.hypothesesOver x hx)).2
  · cases comp

/-- The witness may be serialized using stock source map constructors. The
raw kernel keeps the first match, so the reconstructed source article writes
the raw keys in reverse order before the stock parser normalizes them. -/
theorem reflect_stock_instance (sig : ArticleSignature) (b : Bool) (fr : Frame)
    (args kids : List Tm) (j : Tm) (input : Theorem) (permits : Sequent → Prop)
    (policy : ∀ ax ∈ input.axioms, permits ax)
    (success : (phaseRule b).instance fr args = some (kids,j))
    (prior : ∀ g p, jd "hol.thm" [g,p] ∈ kids → Represents sig g p input)
    (licensed : ∀ n, jd (pairTag b) [n] ∈ kids →
      ∃ e : Entry sig b, pairNode (encoded b e) = n) :
    ∃ (r : Raw b args kids j) (es : List (Entry sig b)) (out : Theorem),
      r.nodes = (es.map (encoded b)).map pairNode ∧
      checkPrimitive (.subst (Reader.articleSubst (readSubst b es)) input) = some out ∧
      Represents sig r.outputSet r.outputConcl out ∧
      out.axioms = input.axioms ∧ ∀ ax ∈ out.axioms, permits ax := by
  obtain ⟨r,es,out,h,accepted,_,rep,grants,permitted⟩ :=
    reflect_instance sig b fr args kids j input permits policy success prior licensed
  exact ⟨r,es,out,h,(Reader.articleSubst_checks _ _).trans accepted,rep,grants,permitted⟩

/-- Two represented source readings of the same output judgment agree on
their sequents. The surrounding occurrence supplies grant support. -/
theorem Represents.unique {sig : ArticleSignature} {g p : Tm} {a b : Theorem}
    (ha : Represents sig g p a) (hb : Represents sig g p b) : a.sequent = b.sequent := by
  apply Sequent.ext
  · exact encSet_reflects sig ha.hypothesesOver hb.hypothesesOver ha.hypotheses hb.hypotheses
  · exact encCT_injectiveOn sig ha.conclusionOver hb.conclusionOver (ha.conclusion.trans hb.conclusion.symm)

end Mettapedia.Logic.TierZero.Adequacy.HOL.OpenTheorySubstitution.Reflection
