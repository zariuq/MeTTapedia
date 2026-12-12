module

public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.BindingGeneral
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Core
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Signature
public import Mettapedia.Languages.OpenTheory.CanonicalTyping
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Meaning

/-! Reconstruction of pinned binding steps from successful local LogicalFramework
instances and independently represented children. -/


@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleBinding

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.HOLLight.PrimitiveTransport

private theorem invert_instance {fr : Frame} {ru : Rule} {args ps : List Tm} {c : Tm}
    (h : ru.instance fr args = some (ps,c)) :
    args.length = ru.nformals ∧ instKinds fr (substOf args) ru.kinds = some ps := by
  unfold Rule.instance at h
  split at h
  · rename_i len
    cases hp : instKinds fr (substOf args) ru.kinds with
    | none => simp [hp] at h
    | some ps' =>
      cases hc : ru.concl.inst (substOf args) with
      | none => simp [hp,hc] at h
      | some c' => simp [hp,hc] at h; exact ⟨len,congrArg some h.1⟩
  · contradiction

private theorem head_of_length {xs : List Tm} {k : Nat} (h : xs.length = k+1) :
    ∃ x rest, xs = x :: rest ∧ rest.length = k := by
  cases xs with
  | nil => simp at h
  | cons x rest => exact ⟨x,rest,rfl,by simpa using h⟩

private theorem consume_raw {fr : Frame} {σ : Subst Nat Tm} {pat : Pat} {ks : List Kind}
    {v : Tm} {ps : List Tm} (hp : pat.inst σ = some v)
    (h : instKinds fr σ (.consume pat :: ks) = some ps) :
    ∃ qs, ps = v :: qs ∧ instKinds fr σ ks = some qs := by
  cases hk : instKinds fr σ ks with
  | none => simp [instKinds,hp,hk] at h
  | some rest => simp [instKinds,hp,hk] at h; exact ⟨rest,h.symm,rfl⟩

private def testOnly : Kind → Bool
  | .check .. | .compute .. => true
  | _ => false

private theorem no_children {fr : Frame} {σ : Subst Nat Tm} {ps : List Tm}
    {ks : List Kind} (hk : ks.all testOnly = true) (h : instKinds fr σ ks = some ps) : ps = [] := by
  induction ks with
  | nil => exact (Option.some.inj h).symm
  | cons k ks ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hk
    cases k with
    | consume | each => simp [testOnly] at hk
    | check ins ok =>
      cases hx : instAll σ ins with
      | none => simp [instKinds,hx] at h
      | some x =>
        by_cases test : ok fr x
        · exact ih hk.2 (by simpa [instKinds,hx,test] using h)
        · simp [instKinds,hx,test] at h
    | compute r ins f =>
      cases hx : instAll σ ins with
      | none => simp [instKinds,hx] at h
      | some x =>
        cases hr : r.inst σ with
        | none => simp [instKinds,hx,hr] at h
        | some y =>
          by_cases test : f x = some y
          · exact ih hk.2 (by simpa [instKinds,hx,hr,test] using h)
          · simp [instKinds,hx,hr,test] at h

private theorem popGuard {fr : Frame} {σ : Subst Nat Tm} {pat : List Pat} {ks : List Kind}
    {guardFn : Frame → List Tm → Bool} {v ps : List Tm} (hp : instAll σ pat = some v)
    (h : instKinds fr σ (.check pat guardFn :: ks) = some ps) : guardFn fr v = true := by
  by_contra hn
  simp [instKinds,hp,hn] at h

private def rawVar (n a : Tm) := ex [sym "hol:var",n,a]

private theorem beta_ports {fr : Frame} {args kids : List Tm} {out : Tm}
    (h : betaRule.instance fr args = some (kids,out)) :
    ∃ a body n b, kids = [jd "hol.tm" [combT (bnd a body) (rawVar n a),b]] := by
  obtain ⟨len,raw⟩ := invert_instance h
  obtain ⟨a,as1,rfl,l1⟩ := head_of_length (xs:=args) (k:=4) len
  obtain ⟨body,as2,rfl,l2⟩ := head_of_length (xs:=as1) (k:=3) l1
  obtain ⟨n,as3,rfl,l3⟩ := head_of_length (xs:=as2) (k:=2) l2
  obtain ⟨b,as4,rfl,l4⟩ := head_of_length (xs:=as3) (k:=1) l3
  obtain ⟨r,as5,rfl,l5⟩ := head_of_length (xs:=as4) (k:=0) l4
  obtain rfl := List.length_eq_zero_iff.mp l5
  obtain ⟨rest,rfl,k⟩ := consume_raw (v:=jd "hol.tm" [combT (bnd a body) (rawVar n a),b]) rfl raw
  obtain rfl := no_children (by rfl) k
  exact ⟨a,body,n,b,rfl⟩

private theorem raw_beta {fr : Frame} {args : List Tm} {t ty out : Tm}
    (h : betaRule.instance fr args = some ([jd "hol.tm" [t,ty]],out)) :
    ∃ a body n, t = combT (bnd a body) (rawVar n a) := by
  obtain ⟨a,body,n,b,k⟩ := beta_ports h
  have e : t = combT (bnd a body) (rawVar n a) ∧ ty = b := by simpa [jd,ex,flds,sym] using k
  exact ⟨a,body,n,e.1⟩

private theorem abs_ports {fr : Frame} {args kids : List Tm} {out : Tm}
    (h : absRule.instance fr args = some (kids,out)) :
    ∃ g b s t n a, kids = [jd "hol.thm" [g,eqT b s t],jd "hol.tm" [rawVar n a,a]] ∧
      absentOk (rawVar n a) g = true := by
  obtain ⟨len,raw⟩ := invert_instance h
  obtain ⟨g',as1,rfl,l1⟩ := head_of_length (xs:=args) (k:=7) len
  obtain ⟨b,as2,rfl,l2⟩ := head_of_length (xs:=as1) (k:=6) l1
  obtain ⟨s,as3,rfl,l3⟩ := head_of_length (xs:=as2) (k:=5) l2
  obtain ⟨t,as4,rfl,l4⟩ := head_of_length (xs:=as3) (k:=4) l3
  obtain ⟨n,as5,rfl,l5⟩ := head_of_length (xs:=as4) (k:=3) l4
  obtain ⟨a,as6,rfl,l6⟩ := head_of_length (xs:=as5) (k:=2) l5
  obtain ⟨u,as7,rfl,l7⟩ := head_of_length (xs:=as6) (k:=1) l6
  obtain ⟨w,as8,rfl,l8⟩ := head_of_length (xs:=as7) (k:=0) l7
  obtain rfl := List.length_eq_zero_iff.mp l8
  obtain ⟨rest,rfl,next1⟩ := consume_raw (v:=jd "hol.thm" [g',eqT b s t]) rfl raw
  obtain ⟨tail,rfl,next2⟩ := consume_raw (v:=jd "hol.tm" [rawVar n a,a]) rfl next1
  have hf : absentOk (rawVar n a) g' = true := by
    exact popGuard (guardFn := fun _ xs => match xs with | [x,y] => absentOk x y | _ => false)
      (v := [rawVar n a,g']) rfl next2
  obtain rfl := no_children (by rfl) next2
  exact ⟨g',b,s,t,n,a,rfl,hf⟩

private theorem raw_abs {fr : Frame} {args : List Tm} {g p v ty out : Tm}
    (h : absRule.instance fr args = some ([jd "hol.thm" [g,p],jd "hol.tm" [v,ty]],out)) :
    ∃ b s t n a, p = eqT b s t ∧ v = rawVar n a ∧ absentOk v g = true := by
  obtain ⟨g',b,s,t,n,a,k,hf⟩ := abs_ports h
  have e : (g = g' ∧ p = eqT b s t) ∧ v = rawVar n a ∧ ty = a := by
    simpa [jd,ex,flds,sym] using k
  exact ⟨b,s,t,n,a,e.1.2,e.2.1,by simpa only [e.2.1,e.1.1] using hf⟩

private theorem comb_form {t : DBTerm} {f x : Tm} (h : encDB t = combT f x) :
    ∃ a b, t = .app a b ∧ encDB a = f ∧ encDB b = x := by
  cases t <;> simp [encDB,constT,varT,combT,bnd,ex,flds,sym,str] at h
  exact ⟨_,_,rfl,h⟩

private theorem abs_form {t : DBTerm} {a b : Tm} (h : encDB t = bnd a b) :
    ∃ A B, t = .abs A B ∧ encTy A = a ∧ encDB B = b := by
  cases t <;> simp [encDB,constT,varT,combT,bnd,ex,flds,sym,str] at h
  exact ⟨_,_,rfl,h⟩

private theorem var_form {t : DBTerm} {n a : Tm} (h : encDB t = rawVar n a) :
    ∃ v, t = .free v := by
  cases t <;> simp [encDB,constT,varT,combT,bnd,rawVar,ex,flds,sym,str] at h
  exact ⟨_,rfl⟩

private theorem same_instance {ru : Rule} {fr : Frame} {ps args args' : List Tm} {x y : Tm}
    (det : ru.determinedB = true)
    (left : ru.instance fr args = some (ps,x)) (right : ru.instance fr args' = some (ps,y)) : x = y := by
  have ea := solve_instance fr det left
  have eb := solve_instance fr det right
  obtain rfl := Option.some.inj (ea.symm.trans eb)
  simpa only [Option.some.injEq,Prod.mk.injEq,true_and] using left.symm.trans right

/-- Pinning a source term as the only formation child suffices. The accepted
rule itself reveals whether the term is a beta redex and which variable it uses. -/
theorem beta_reflects {fr : Frame} {args : List Tm} {result : Tm} (t : CanonicalTerm)
    (accepted : betaRule.instance fr args = some ([jd "hol.tm" [encCT t,encTy t.ty]],result)) :
    ∃ out, PrimitiveStep (.binding (.betaConv t)) out ∧
      result = jd "hol.thm" [setT [],encCT out.sequent.concl] ∧ out.sequent.hyp = ∅ ∧ out.axioms = ∅ := by
  obtain ⟨a,u,n,mat⟩ := raw_beta accepted
  obtain ⟨f,dbarg,hf,ef,ex⟩ := comb_form mat
  obtain ⟨A,B,habs,ea,eb⟩ := abs_form ef
  obtain ⟨v,hv⟩ := var_form ex
  rw [habs,hv] at hf
  have h := t.checked
  rw [hf] at h
  obtain ⟨argTy,tf,tx⟩ := DBTerm.inferType_app_eq_some_iff.mp h
  obtain ⟨cod,tb,ty⟩ := DBTerm.inferType_abs_eq_some_iff.mp tf
  obtain ⟨rfl,rfl⟩ := Ty.function_inj ty
  have va : v.ty = argTy := by simpa only [DBTerm.inferType,Option.some.injEq] using tx
  subst argTy
  let sourceArg : CanonicalTerm := ⟨.free v,v.ty,by simp⟩
  have same : t = betaRedex v.ty B t.ty tb sourceArg rfl := CanonicalTerm.ext_term hf
  let o := betaTheorem v.ty t.ty B tb sourceArg rfl
  have step : PrimitiveStep (.binding (.betaConv t)) o :=
    (congrArg (fun q => PrimitiveStep (.binding (.betaConv q)) o) same).mpr
      (betaTheorem_step _ _ _ _ _ _)
  have sup : Term.supportedAt 1 (encDB B) = true := encDB_supported B [v.ty] t.ty tb
  have openEq : openVal (encDB B) (encVar v) = some (encDB (DBTerm.instantiateAt (.free v) 0 B)) := by
    simp only [openVal,sup,encVar_supported,Bool.and_self,ite_true]
    exact congrArg some (openT_encDB B (.free v) sup (encVar_supported v 0))
  have inst := beta_instance fr (encTy v.ty) (encTy t.ty) v.name.component (encDB B) _ openEq
  have eqJ : encCT o.sequent.concl = eqT (encTy t.ty)
      (combT (bnd (encTy v.ty) (encDB B)) (encVar v)) (encDB (DBTerm.instantiateAt (.free v) 0 B)) :=
    encDB_equalityDB t.ty _ _
  refine ⟨o,step,?_,rfl,rfl⟩
  apply same_instance (by decide : betaRule.determinedB = true) accepted
  rw [eqJ]
  simpa only [encCT,hf,encDB,encVar] using inst

private theorem fields_parse : ∀ (fs : Fields Head) {xs : List Tm}, fieldsAtZero fs = some xs → fs = flds xs
  | .nil, _, h => by cases h; rfl
  | .cons 0 a fs, xs, h => by
    cases hf : fieldsAtZero fs with
    | none => simp [fieldsAtZero,hf] at h
    | some vals =>
      simp [fieldsAtZero,hf] at h
      subst xs
      rw [fields_parse fs hf]
      rfl
  | .cons (_+1) .., _, h => by simp [fieldsAtZero] at h

private theorem set_parse {g : Tm} {xs : List Tm} (h : setMembers g = some xs) : g = setT xs := by
  unfold setMembers at h
  split at h
  · rw [fields_parse _ h]
    rfl
  · contradiction

private theorem represented_list {g : Tm} {H : Finset CanonicalTerm}
    (sig : ArticleSignature) (scope : ∀ t ∈ H, DBOver sig t.term) (rep : EncSet g H) :
    ∃ hs : List CanonicalTerm, g = setT (hs.map encCT) ∧ ∀ t, t ∈ hs ↔ t ∈ H := by
  classical
  obtain ⟨xs,parsed,members⟩ := rep
  let f (x : {m // m ∈ xs}) : CanonicalTerm := Classical.choose ((members x).mp x.property)
  have f_prop (x : {m // m ∈ xs}) : f x ∈ H ∧ encCT (f x) = x :=
    Classical.choose_spec ((members x).mp x.property)
  let hs := xs.attach.map f
  refine ⟨hs,?_,?_⟩
  · have eq : hs.map encCT = xs := by
      change (xs.attach.map f).map encCT = xs
      rw [List.map_map]
      calc
        _ = xs.attach.map Subtype.val := List.map_congr_left fun x _ => (f_prop x).2
        _ = _ := by simp
    rw [eq]
    exact set_parse parsed
  · intro t
    constructor
    · intro mem
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
      exact (f_prop x).1
    · intro mem
      let x : {m // m ∈ xs} := ⟨encCT t,(members _).mpr ⟨t,mem,rfl⟩⟩
      apply List.mem_map.mpr
      refine ⟨x,by simp,?_⟩
      exact encCT_injectiveOn sig (scope _ (f_prop x).1) (scope _ mem) (f_prop x).2

private theorem free_sig (sig : ArticleSignature) : ∀ t : DBTerm, DBOver sig t → FreeOverSig sig.operator t
  | .const .., _ | .bound _, _ => trivial
  | .free _, h => h
  | .abs _ b, h => free_sig sig b h.2
  | .app f x, h => ⟨free_sig sig f h.1,free_sig sig x h.2⟩

private theorem field_occurs (v : SourceVar) (t : CanonicalTerm)
    (occ : occursAt (encVar v) 0 (encCT t) = true) :
    ∀ ts : List CanonicalTerm, t ∈ ts → occursFields (encVar v) 0 (flds (ts.map encCT)) = true
  | x :: xs, mem => by
    rcases List.mem_cons.mp mem with rfl | m
    · simp [flds,occursFields,occ]
    · simp [flds,occursFields,field_occurs v t occ xs m]

private theorem actual_fresh (sig : ArticleSignature) (v : SourceVar) (hv : VarOverSig sig.operator v)
    {g : Tm} {H : Finset CanonicalTerm} (sc : ∀ t ∈ H, DBOver sig t.term) (rep : EncSet g H)
    (h : absentOk (encVar v) g = true) : ¬ FreeInHypotheses v H := by
  obtain ⟨hs,rfl,mem⟩ := represented_list sig sc rep
  rintro ⟨t,ht,occ⟩
  have inside := (occursAt_encDB_iff sig.operator v hv _ 0 (free_sig sig _ (sc _ ht))).mpr occ
  have hit := field_occurs v t inside hs ((mem t).mpr ht)
  simp [absentOk,occursIn,setT,ex,flds,occursAt,occursFields,hit] at h

/-- An accepted local ABS instance has a pinned source step. Its two inputs
are an independent theorem and a checked term; the arm of the source syntax,
the equality operands, and freshness are reconstructed from the firing. -/
theorem abs_reflects {fr : Frame} {args : List Tm} {result g : Tm}
    (sig : ArticleSignature) (heads : LogicalHeads sig)
    (p : Theorem) (varTerm : CanonicalTerm)
    (sc : DBOver sig p.sequent.concl.term) (vs : DBOver sig varTerm.term)
    (hypScope : ∀ t ∈ p.sequent.hyp, DBOver sig t.term) (rep : EncSet g p.sequent.hyp)
    (accepted : absRule.instance fr args = some
      ([jd "hol.thm" [g,encCT p.sequent.concl],jd "hol.tm" [encCT varTerm,encTy varTerm.ty]],result)) :
    ∃ v out, varTerm.term = .free v ∧ PrimitiveStep (.binding (.abs v p)) out ∧
      result = jd "hol.thm" [g,encCT out.sequent.concl] ∧
      EncSet g out.sequent.hyp ∧ out.sequent.hyp = p.sequent.hyp ∧ out.axioms = p.axioms := by
  obtain ⟨b,s,t,n,a,eq,var,absent⟩ := raw_abs accepted
  obtain ⟨v,hv⟩ := var_form var
  have vt := varTerm.checked
  rw [hv] at vs vt
  have vty : v.ty = varTerm.ty := by simpa [DBTerm.inferType] using vt
  have ev : encCT varTerm = encVar v := by simp [encCT,hv,encDB_free]
  rw [ev] at absent
  obtain ⟨l,r,view,_⟩ := reflect_equality_shape sig heads p.sequent.concl b s t sc eq
  have fresh := actual_fresh sig v vs hypScope rep absent
  let la := l.abstractFree v
  let ra := r.abstractFree v
  have same : la.ty = ra.ty := congrArg (Ty.function v.ty) view.1
  let z := CanonicalTerm.equalityOfSameType la ra same
  let out := Theorem.preserveAxiomsResult p p.sequent.hyp z
  have step : PrimitiveStep (.binding (.abs v p)) out :=
    ⟨.binding (.abs fresh l r la ra z view rfl rfl ⟨same,rfl⟩ ⟨rfl,rfl,rfl⟩)⟩
  obtain ⟨hs,hg,hm⟩ := represented_list sig hypScope rep
  have hf : ∀ t ∈ hs, FreeOverSig sig.operator t.term := fun t ht => free_sig sig _ (hypScope _ ((hm _).mp ht))
  obtain ⟨⟨d,licensed⟩,_,_⟩ := abs_instance_of_source (fr:=fr) sig.operator vs (free_sig sig _ sc) hs hm hf step
  refine ⟨v,out,hv,step,?_,rep,rfl,rfl⟩
  apply same_instance (by decide : absRule.determinedB = true) accepted
  rw [hg,ev,← vty]
  exact licensed

/-- The reconstruction supplies the derivability induction's no-parent case. -/
theorem beta_derives_from_instance (policy : AxiomPolicy)
    {fr : Frame} {args : List Tm} {result : Tm} (t : CanonicalTerm)
    (accepted : betaRule.instance fr args = some ([jd "hol.tm" [encCT t,encTy t.ty]],result)) :
    ∃ out, Mettapedia.Logic.Derives (PolicyPrimitiveRule policy) out ∧
      result = jd "hol.thm" [setT [],encCT out.sequent.concl] ∧ out.sequent.hyp = ∅ ∧ out.axioms = ∅ := by
  obtain ⟨out,step,root,hyp,support⟩ := beta_reflects t accepted
  exact ⟨out, ArticleCore.source_derives (req := .binding (.betaConv t)) ⟨trivial,step⟩
    (by simp [PrimitiveRequest.premises]),root,hyp,support⟩

/-- An already-derived represented premise supplies ABS's only logical parent. -/
theorem abs_derives_from_instance (policy : AxiomPolicy)
    {fr : Frame} {args : List Tm} {result g : Tm} (sig : ArticleSignature) (heads : LogicalHeads sig)
    (p : Theorem) (varTerm : CanonicalTerm) (derived : Mettapedia.Logic.Derives (PolicyPrimitiveRule policy) p)
    (sc : DBOver sig p.sequent.concl.term) (vs : DBOver sig varTerm.term)
    (hypScope : ∀ t ∈ p.sequent.hyp, DBOver sig t.term) (rep : EncSet g p.sequent.hyp)
    (accepted : absRule.instance fr args = some
      ([jd "hol.thm" [g,encCT p.sequent.concl],jd "hol.tm" [encCT varTerm,encTy varTerm.ty]],result)) :
    ∃ v out, varTerm.term = .free v ∧ Mettapedia.Logic.Derives (PolicyPrimitiveRule policy) out ∧
      result = jd "hol.thm" [g,encCT out.sequent.concl] ∧ EncSet g out.sequent.hyp ∧
      out.sequent.hyp = p.sequent.hyp ∧ out.axioms = p.axioms := by
  obtain ⟨v,out,var,step,root,represented,hyp,support⟩ := abs_reflects sig heads p varTerm sc vs hypScope rep accepted
  refine ⟨v,out,var,ArticleCore.source_derives (req := .binding (.abs v p))
    ⟨derives_only_authorized_axioms policy derived,step⟩ ?_,root,represented,hyp,support⟩
  intro t ht
  simp only [PrimitiveRequest.premises,List.mem_singleton] at ht
  subst t
  exact derived

private theorem fn_over (sig : ArticleSignature) (heads : LogicalHeads sig) {a b : Ty}
    (sa : TyOverSig sig.operator a) (sb : TyOverSig sig.operator b) :
    TyOverSig sig.operator (Ty.function a b) := by
  refine ⟨?_,sa,sb,trivial⟩
  have nm : opName TypeOp.function = "fun" :=
    congrArg Name.component Mettapedia.Languages.HOLLight.DefinitionAdapters.sourceOperatorName_arrow
  rw [nm]
  exact heads.functionType.symm

private theorem eq_over (sig : ArticleSignature) (heads : LogicalHeads sig) {a : Ty} {x y : DBTerm}
    (st : TyOverSig sig.operator a) (sx : DBOver sig x) (sy : DBOver sig y) :
    DBOver sig (CanonicalTerm.equalityDB a x y) := by
  have bh : TyOverSig sig.operator Ty.bool := by
    refine ⟨?_,trivial⟩
    have nm : opName TypeOp.bool = "bool" := congrArg Name.component sourceOperatorName_bool
    rw [nm]
    exact heads.boolType.symm
  exact ⟨⟨⟨heads.equality.symm,fn_over sig heads st (fn_over sig heads st bh)⟩,sx⟩,sy⟩

private theorem open_over (sig : ArticleSignature) {r : DBTerm} (hr : DBOver sig r) :
    ∀ (t : DBTerm) (depth : Nat), DBOver sig t → DBOver sig (DBTerm.instantiateAt r depth t)
  | .const .., _, h | .free _, _, h => by simpa only [DBTerm.instantiateAt] using h
  | .bound i,d, _ => by by_cases hi : i = d <;> simp [DBTerm.instantiateAt,hi,hr,DBOver]
  | .app f x, d, h => by
    simpa only [DBTerm.instantiateAt,DBOver] using And.intro (open_over sig hr f d h.1) (open_over sig hr x d h.2)
  | .abs ty u, d, h => by
    simpa only [DBTerm.instantiateAt,DBOver] using And.intro h.1 (open_over sig hr u (d+1) h.2)

private theorem close_over (sig : ArticleSignature) (v : SourceVar) :
    ∀ (t : DBTerm) (depth : Nat), DBOver sig t → DBOver sig (DBTerm.closeFreeAt v depth t)
  | .const .., _, h | .bound _, _, h => by simpa only [DBTerm.closeFreeAt] using h
  | .free w,d,h => by
    rw [DBTerm.closeFreeAt]
    split <;> first | exact h | trivial
  | .app f x, d, h => by
    simpa only [DBTerm.closeFreeAt,DBOver] using And.intro (close_over sig v f d h.1) (close_over sig v x d h.2)
  | .abs ty u, d, h => by
    simpa only [DBTerm.closeFreeAt,DBOver] using And.intro h.1 (close_over sig v u (d+1) h.2)

private theorem beta_clean {t : CanonicalTerm} {out : Theorem} (sig : ArticleSignature) (heads : LogicalHeads sig)
    (ht : DBOver sig t.term) (ha : TyOverSig sig.operator t.ty)
    (step : PrimitiveStep (.binding (.betaConv t)) out) : DBOver sig out.sequent.concl.term := by
  have src : BetaConvSemantics t out := by
    obtain ⟨ev⟩ := step
    cases ev with | binding e => exact (betaConvSemantics_iff_bindingStep t out).mpr ⟨e⟩
  obtain ⟨reduced,eq,⟨a,u,r,shape,resultShape⟩,eqn,parts⟩ := src
  rw [parts.2.2,eqn.2,resultShape]
  apply eq_over sig heads ha ht
  rw [shape] at ht
  exact open_over sig ht.2 u 0 ht.1.2

private theorem abs_clean {v : SourceVar} {p out : Theorem} (sig : ArticleSignature) (heads : LogicalHeads sig)
    (ht : DBOver sig p.sequent.concl.term) (hv : TyOverSig sig.operator v.ty)
    (step : PrimitiveStep (.binding (.abs v p)) out) : DBOver sig out.sequent.concl.term := by
  have src : AbsSemantics v p out := by
    obtain ⟨ev⟩ := step
    cases ev with | binding e => exact (absSemantics_iff_bindingStep v p out).mpr ⟨e⟩
  obtain ⟨_,l,r,la,ra,e,view,hl,hr,he,parts⟩ := src
  obtain rfl := (CanonicalTerm.abstractFree_eq_iff v l la).mpr hl
  obtain rfl := (CanonicalTerm.abstractFree_eq_iff v r ra).mpr hr
  rw [view.2] at ht
  rw [parts.2.2,he.2]
  apply eq_over sig heads (fn_over sig heads hv ht.1.1.2.2.1)
  · exact ⟨hv,close_over sig v _ 0 ht.1.2⟩
  · exact ⟨hv,close_over sig v _ 0 ht.2⟩

/-- The actual BETA rule preserves the interpreted board for every instance
and every possible list of children. -/
theorem beta_preserves_atoms (sig : ArticleSignature) (heads : LogicalHeads sig) (policy : AxiomPolicy) :
    PreservesAtoms sig policy betaRule := by
  intro fr args kids j call children
  obtain ⟨a,body,n,b,rfl⟩ := beta_ports call
  obtain ⟨t,tm,ty,scope,sty⟩ := (children _ (List.mem_singleton_self _)).tm_inv
  rw [←tm,←ty] at call
  obtain ⟨out,step,rfl,hyps,_⟩ := beta_reflects t call
  apply SourceAtom.thm _ out
  · exact ArticleCore.source_derives (req := .binding (.betaConv t)) ⟨trivial,step⟩
      (by simp [PrimitiveRequest.premises])
  · rw [hyps]; exact ⟨[],rfl,by simp⟩
  · exact beta_clean sig heads scope sty step
  · simp [hyps]

/-- The actual ABS rule preserves source derivability, logical identities and
the extensional meaning of the hypothesis set for any of its local firings. -/
theorem abs_preserves_atoms (sig : ArticleSignature) (heads : LogicalHeads sig) (policy : AxiomPolicy) :
    PreservesAtoms sig policy absRule := by
  intro fr args kids j call children
  obtain ⟨g,b,s,t,n,a,rfl,_⟩ := abs_ports call
  obtain ⟨p,hp,e,rep,sc,hs⟩ := (children _ (List.mem_cons_self ..)).thm_inv
  obtain ⟨z,ve,te,vs,_⟩ := (children _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))).tm_inv
  rw [←e,←ve,←te] at call
  obtain ⟨v,out,hv,step,rfl,rep',hyp,_⟩ := abs_reflects sig heads p z sc vs hs rep call
  rw [hv] at vs
  apply SourceAtom.thm _ out
  · apply ArticleCore.source_derives (req := .binding (.abs v p)) ⟨derives_only_authorized_axioms policy hp,step⟩
    intro t ht
    simp only [PrimitiveRequest.premises,List.mem_singleton] at ht
    exact ht ▸ hp
  · exact rep'
  · exact abs_clean sig heads sc vs.2 step
  · exact hyp ▸ hs

namespace Controls

/-- No hidden argument vector can make the variable-only primitive consume
the compound-argument child of the nine-instruction positive example. -/
theorem compound_beta_has_no_single_instance (args : List Tm) (j : Tm) :
    betaRule.instance ⟨0,[]⟩ args ≠ some ([jd "hol.tm" [encCT compoundRedex,boolT]],j) := by
  intro hi
  have found := solve_instance ⟨0,[]⟩ (by decide : betaRule.determinedB = true) hi
  have refused : betaRule.solve ⟨0,[]⟩ [jd "hol.tm" [encCT compoundRedex,boolT]] = none :=
    nonvariable_direct_refused
  rw [refused] at found
  contradiction

/-- Interchanging the proof and term children of ABS cannot be repaired by
choosing different values of the hidden rule formals. -/
theorem swapped_abs_has_no_instance (fr : Frame) (args : List Tm) (g p x ty j : Tm) :
    absRule.instance fr args ≠ some ([jd "hol.tm" [x,ty],jd "hol.thm" [g,p]],j) := by
  intro hi
  obtain ⟨_,_,_,_,_,_,shape,_⟩ := abs_ports hi
  simp [jd,ex,flds,sym] at shape

/-- The receiving primitive checks the source theorem reconstructed from a
successful variable BETA on a typed identity, without a proposed output. -/
theorem variable_beta_reconstructed :
    let v : SourceVar := ⟨Name.global "a",Ty.bool⟩
    let x : CanonicalTerm := ⟨.free v,Ty.bool,by simp [v]⟩
    let t := betaRedex Ty.bool (.bound 0) Ty.bool (by simp) x rfl
    ∃ out, checkPrimitive (.binding (.betaConv t)) = some out ∧
      encCT out.sequent.concl = eqT boolT (encCT t) (encVar v) ∧ out.sequent.hyp = ∅ ∧ out.axioms = ∅ := by
  dsimp only
  let v : SourceVar := ⟨Name.global "a",Ty.bool⟩
  let x : CanonicalTerm := ⟨.free v,Ty.bool,by simp [v]⟩
  let t := betaRedex Ty.bool (.bound 0) Ty.bool (by simp) x rfl
  have hi : betaRule.instance ⟨0,[]⟩ [boolT,.idx 0,str "a",boolT,encVar v] =
    some ([jd "hol.tm" [encCT t,encTy t.ty]],jd "hol.thm" [setT [],eqT boolT (encCT t) (encVar v)]) := by decide +kernel
  obtain ⟨out,step,same,hyp,sc⟩ := beta_reflects t hi
  exact ⟨out,(checkPrimitive_eq_some_iff _ _).mpr step,by simpa [jd,ex,flds,sym] using same.symm,hyp,sc⟩

end Controls
end Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleBinding
