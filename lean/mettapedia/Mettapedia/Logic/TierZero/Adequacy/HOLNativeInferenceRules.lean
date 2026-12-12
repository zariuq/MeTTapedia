module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceEquality
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphCanonical

/-! Address identity, premise transport across allocations, and the inference
rules that combine assumptions or retain distinct physical axiom occurrences. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph

theorem grant_unique {w : Symbols} {g : Graph} {grants : Array Id} {i : Id} {s t : Sequent}
    (a : GrantAt w g grants i s) (b : GrantAt w g grants i t) : s = t := by
  obtain ⟨hs,x,atX,sx⟩ := a
  obtain ⟨ht,y,atY,sy⟩ := b
  cases Option.some.inj (atX.symm.trans atY)
  exact Sequent.ext (hs.trans ht.symm) (term_unique sx sy)

theorem GrantAt.later {w : Symbols} {g h : Graph} {grants : Array Id} {i : Id} {s : Sequent}
    (a : GrantAt w g grants i s) (ext : Extends g h) : GrantAt w h grants i s :=
  ⟨a.1,let ⟨j,r,hj⟩ := a.2; ⟨j,r,hj.later ext⟩⟩

/-- An old handle must be live before the store grows. This excludes a
dangling hypothesis or provenance ID becoming valid through a later append. -/
structure LiveParts (w : Symbols) (g : Graph) (allowed : Array Id) (p : Parts) : Prop where
  hypotheses : ∀ i ∈ p.hypotheses, ∃ t, HasTerm w g i t
  support : ∀ i ∈ p.grants, ∃ s, GrantAt w g allowed i s

theorem Represents.later {w : Symbols} {g h : Graph} {allowed : Array Id} {p : Parts} {th : Theorem}
    (r : Represents w g allowed p th) (live : LiveParts w g allowed p) (e : Extends g h) :
    Represents w h allowed p th := by
  refine ⟨r.conclusion.later e,?_,?_⟩
  · intro x; rw [r.hypotheses]
    constructor
    · rintro ⟨i,m,v⟩; exact ⟨i,m,v.later e⟩
    · rintro ⟨i,m,v⟩
      obtain ⟨z,old⟩ := live.hypotheses i m
      have eq := term_unique (old.later e) v
      exact ⟨i,m,eq ▸ old⟩
  · intro x; rw [r.support]
    constructor
    · rintro ⟨i,m,v⟩; exact ⟨i,m,v.later e⟩
    · rintro ⟨i,m,v⟩
      obtain ⟨z,old⟩ := live.support i m
      have eq := grant_unique (old.later e) v
      exact ⟨i,m,eq ▸ old⟩

theorem binaryRep {w : Symbols} {g : Graph} {gs : Array Id} {p q : Parts} {a b : Theorem}
    (rp : Represents w g gs p a) (rq : Represents w g gs q b) {i : Id} {c : CanonicalTerm}
    (concl : HasTerm w g i c) :
    Represents w g gs (binaryParts p q i) (Theorem.unionResult a b (a.sequent.hyp ∪ b.sequent.hyp) c) := by
  refine ⟨concl,?_,?_⟩
  · intro x; simp only [binaryParts,unionParts,Theorem.unionResult,Finset.mem_union,rp.hypotheses,rq.hypotheses,
      List.mem_append,or_and_right,exists_or]
  · intro x; simp only [binaryParts,unionParts,Theorem.unionResult,Finset.mem_union,rp.support,rq.support,
      List.mem_append,or_and_right,exists_or]

theorem axiom_refines {w : Symbols} {g : Graph} (types : DecodesTypes w g) (ops : BindingOps)
    {allowed : Array Id} {i term : Id} {t : CanonicalTerm} (read : allowed[i]? = some term)
    (rep : Operand w g term t) (policy : AxiomPolicy) [DecidablePred policy] (grant : policy ⟨∅,t⟩) :
    (fireWith ops allowed g (.axiom i) []).isSome =
      ((RuleRequest.axiom ⟨∅,t⟩).check policy).isSome ∧
    ∀ g' p out, fireWith ops allowed g (.axiom i) [] = some (g',p) →
      (RuleRequest.axiom ⟨∅,t⟩).check policy = some out → Represents w g' allowed p out := by
  by_cases boolean : t.IsBool
  · have yes := (bool_iff types rep).mpr boolean
    have accepted : (⟨∅,t⟩ : Sequent).IsBool := ⟨boolean, by simp⟩
    have valid := (Sequent.isBoolB_eq_true_iff _).mpr accepted
    have gn : fireWith ops allowed g (.axiom i) [] = some (g,⟨[],term,[i]⟩) := by simp [fireWith,read,yes]
    have hn : (RuleRequest.axiom ⟨∅,t⟩).check policy = some (Theorem.axiomResult ⟨∅,t⟩ accepted) := by
      simp [RuleRequest.check,grant,checkAxiom,valid]
    rw [gn,hn]; refine ⟨rfl,?_⟩
    rintro g' p out eq ep
    cases Option.some.inj eq; cases Option.some.inj ep
    refine ⟨rep.term,by simp [Theorem.axiomResult],?_⟩
    intro x; simp only [Theorem.axiomResult,Finset.mem_singleton,List.mem_singleton,exists_eq_left]
    have here : GrantAt w g allowed i ⟨∅,t⟩ := ⟨rfl,term,read,rep.term⟩
    exact ⟨fun eq => eq ▸ here,fun x => grant_unique x here⟩
  · have no : isBoolean g term = false := Bool.eq_false_iff.mpr (fun k => boolean ((bool_iff types rep).mp k))
    have no' : (⟨∅,t⟩ : Sequent).isBoolB = false := Bool.eq_false_iff.mpr
      (fun h => boolean (((Sequent.isBoolB_eq_true_iff _).mp h).1))
    simp [fireWith,read,no,RuleRequest.check,grant,checkAxiom,no']

theorem trans_refines {w : Symbols} {g out : Graph} (types : DecodesTypes w g) (types' : DecodesTypes w out)
    (terms : ClosedOperands w g) (ops : BindingOps) {allowed : Array Id} {p q result : Parts} {a b : Theorem}
    (pRep : Represents w g allowed p a) (qRep : Represents w g allowed q b)
    (pLive : LiveParts w g allowed p) (qLive : LiveParts w g allowed q)
    (ran : fireWith ops allowed g .trans [p,q] = some (out,result)) :
    Extends g out ∧ ∃ th, checkTrans a b = some th ∧ Represents w out allowed result th := by
  obtain ⟨⟨l,m⟩,first,part⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨m',r⟩,second,part2⟩ := Option.bind_eq_some_iff.mp part
  obtain ⟨_,yes,part3⟩ := Option.bind_eq_some_iff.mp part2
  obtain ⟨⟨g',c⟩,built,shape⟩ := Option.bind_eq_some_iff.mp part3
  have shared : m = m' := by simpa [guard] using congrArg Option.isSome yes
  subst m'
  cases Option.some.inj shape
  obtain ⟨ls⟩ := equality_spine first
  obtain ⟨rs⟩ := equality_spine second
  obtain ⟨x,lx⟩ := terms l ls.leftClosed
  obtain ⟨mid,hm⟩ := terms m ls.rightClosed
  obtain ⟨y,ry⟩ := terms r rs.rightClosed
  have pEq := destEq_refines types pRep.conclusion lx hm first
  have qEq := destEq_refines types qRep.conclusion hm ry second
  obtain ⟨ext,z,obs,did⟩ := eq_result built types' lx ry
  exact ⟨ext,_,by simp [checkTrans,pEq,qEq,did],binaryRep (pRep.later pLive ext) (qRep.later qLive ext) obs⟩

/-- Once a real equality has been selected, native EQ_MP's remaining guard
has exactly the source decision in either direction. Canonicality and typed
locations explain why ID comparison is valid even under binders. -/
theorem eqMp_middle_exact {w : Symbols} {g : Graph} {allowed : Array Id} {p q : Parts} {a b : Theorem}
    {l r : Id} {x y : CanonicalTerm} (ops : BindingOps) (world : DecodesTypes w g)
    (native : destEq? g p.conclusion = some (l,r)) (pRep : Represents w g allowed p a)
    (xl : Operand w g l x) (yr : Operand w g r y) (canon : Canonical g)
    (types : FaithfulTypes g w.type) (consts : Function.Injective w.constant)
    (leftLoc : Located w.type w.constant g [] l x.term)
    (rightLoc : Located w.type w.constant g [] q.conclusion b.sequent.concl.term) :
    (fireWith ops allowed g .eqMp [p,q]).isSome = (checkEqMp a b).isSome := by
  have spine := destEq_refines world pRep.conclusion xl yr native
  have same := Located.id_iff canon types consts leftLoc rightLoc
  by_cases h : l = q.conclusion
  · have s := CanonicalTerm.ext_term (same.mp h)
    simp [fireWith,native,h,checkEqMp,spine,s]
  · have ne : x ≠ b.sequent.concl := fun equal => h (same.mpr (congrArg CanonicalTerm.term equal))
    simp [fireWith,native,h,checkEqMp,spine,ne]

/-- Removal by native handle agrees with erasing the corresponding source
hypothesis. The backwards implication uses both canonical interning and the
typed lexical location of the compared terms. -/
private theorem eraseView {w : Symbols} {g : Graph} (canon : Canonical g)
    (types : FaithfulTypes g w.type) (consts : Function.Injective w.constant)
    {ids : List Id} {hs : Finset CanonicalTerm} {target : Id} {value : CanonicalTerm}
    (contains : ∀ t, t ∈ hs ↔ ∃ i ∈ ids, HasTerm w g i t)
    (known : ∀ i ∈ ids, ∀ t, HasTerm w g i t → Located w.type w.constant g [] i t.term)
    (other : Located w.type w.constant g [] target value.term) (x : CanonicalTerm) :
    x ∈ hs.erase value ↔ ∃ i ∈ ids.filter (· != target), HasTerm w g i x := by
  simp only [Finset.mem_erase,contains,List.mem_filter,bne_iff_ne]
  constructor
  · rintro ⟨neq,i,mem,rep⟩
    exact ⟨i,⟨mem,fun same => neq (term_unique (same ▸ rep) other.raw)⟩,rep⟩
  · rintro ⟨i,⟨mem,neq⟩,rep⟩
    have exactId := Located.id_iff canon types consts (known i mem x rep) other
    exact ⟨fun h => neq (exactId.mpr (congrArg CanonicalTerm.term h)),i,mem,rep⟩

theorem deductAntisym_refines {w : Symbols} {g out : Graph} (ops : BindingOps) {allowed : Array Id}
    {p q result : Parts} {a b : Theorem} (world : DecodesTypes w out)
    (canon : Canonical g) (types : FaithfulTypes g w.type) (consts : Function.Injective w.constant)
    (pr : Represents w g allowed p a) (qr : Represents w g allowed q b)
    (plive : LiveParts w g allowed p) (qlive : LiveParts w g allowed q)
    (xp : Operand w g p.conclusion a.sequent.concl) (xq : Operand w g q.conclusion b.sequent.concl)
    (lp : Located w.type w.constant g [] p.conclusion a.sequent.concl.term)
    (lq : Located w.type w.constant g [] q.conclusion b.sequent.concl.term)
    (hypLocated : ∀ i ∈ p.hypotheses ++ q.hypotheses, ∀ t, HasTerm w g i t → Located w.type w.constant g [] i t.term)
    (ran : fireWith ops allowed g .deductAntisym [p,q] = some (out,result)) :
    Extends g out ∧ ∃ th, checkDeductAntisym a b = some th ∧ Represents w out allowed result th := by
  obtain ⟨⟨h,i⟩,made,shape⟩ := Option.bind_eq_some_iff.mp ran
  cases Option.some.inj shape
  obtain ⟨ext,c,meaning,src⟩ := eq_result made world xp xq
  let ps := p.hypotheses.filter (· != q.conclusion)
  let qs := q.hypotheses.filter (· != p.conclusion)
  let all := ps ++ qs
  let eraseA := a.sequent.hyp.erase b.sequent.concl
  let eraseB := b.sequent.hyp.erase a.sequent.concl
  have ha := eraseView canon types consts pr.hypotheses
    (fun i m => hypLocated i (List.mem_append_left _ m)) lq
  have hb := eraseView canon types consts qr.hypotheses
    (fun i m => hypLocated i (List.mem_append_right _ m)) lp
  have smaller (t : CanonicalTerm) : t ∈ eraseA ∪ eraseB ↔ ∃ j ∈ all, HasTerm w g j t := by
    simp only [eraseA,eraseB,Finset.mem_union,ha,hb,all,ps,qs,List.mem_append,or_and_right,exists_or]
  have keep (j : Id) (m : j ∈ all) : ∃ t, HasTerm w g j t := by
    rcases List.mem_append.mp m with aa | bb
    · exact plive.hypotheses _ (List.mem_filter.mp aa).1
    · exact qlive.hypotheses _ (List.mem_filter.mp bb).1
  let th := Theorem.unionResult a b (eraseA ∪ eraseB) c
  have p' := pr.later plive ext
  have q' := qr.later qlive ext
  refine ⟨ext,th,by simp [checkDeductAntisym,src,th,eraseA,eraseB],meaning,?_,?_⟩
  · intro t; change t ∈ eraseA ∪ eraseB ↔ ∃ i ∈ all, HasTerm w _ i t
    rw [smaller]
    constructor
    · rintro ⟨j,m,old⟩; exact ⟨j,m,old.later ext⟩
    · rintro ⟨j,m,v⟩
      obtain ⟨t',old⟩ := keep j m
      have eq := term_unique (old.later ext) v
      exact ⟨j,m,eq ▸ old⟩
  · intro t
    simp only [th,unionParts,Theorem.unionResult,Finset.mem_union,p'.support,q'.support,
      List.mem_append,or_and_right,exists_or]

theorem Operand.later {w : Symbols} {g h : Graph} {i : Id} {t : CanonicalTerm}
    (p : Operand w g i t) (e : Extends g h) : Operand w h i t := by
  obtain ⟨n,k,r,ty,correct⟩ := p.typed
  exact ⟨p.term.later e,by simpa [closedB,e.terms r,r] using p.closed,
    n,k,e.terms r,e.types ty,correct⟩

theorem app_refines {w : Symbols} {g out : Graph} {f x r : Id} {fn arg : CanonicalTerm}
    (types : DecodesTypes w g) (fRep : Operand w g f fn) (xRep : Operand w g x arg)
    (ran : mkApp g f x = some (out,r)) :
    Extends g out ∧ ∃ c, HasTerm w out r c ∧ fn.apply? arg = some c := by
  obtain ⟨_,_,call⟩ := Option.bind_eq_some_iff.mp ran
  unfold appCode at call
  obtain ⟨fnode,getF,part⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨anode,getX,part2⟩ := Option.bind_eq_some_iff.mp part
  obtain ⟨key,read,typing⟩ := Option.bind_eq_some_iff.mp part2
  split at typing <;> try contradiction
  rename_i sym domain codomain
  obtain ⟨_,guards,_⟩ := Option.bind_eq_some_iff.mp typing
  have ⟨fnOp,same⟩ : sym = g.ops.fnOp ∧ domain = anode.ty := by simpa [guard] using congrArg Option.isSome guards
  have mf : w.type fnode.ty = fn.ty := fRep.metadata (by simp [typeOf?,getF])
  have ma : w.type anode.ty = arg.ty := xRep.metadata (by simp [typeOf?,getX])
  have fnType : fn.ty = Ty.function arg.ty (w.type codomain) := by
    simpa [mf,fnOp,types.fnName,same,ma,Ty.function] using types.applyOp _ _ _ read
  have success := Ty.destFunction?_function arg.ty (w.type codomain)
  rw [← fnType] at success
  let c : CanonicalTerm := ⟨.app fn.term arg.term,w.type codomain,by simp [DBTerm.inferType,fn.checked,arg.checked,success]⟩
  exact ⟨(mkApp_result ran).1,c,mkApp_correct ran fRep.term xRep.term,
    (CanonicalTerm.apply?_eq_some_iff ..).mpr ⟨_,_,success,rfl,rfl⟩⟩

theorem DecodesTypes.earlier {w : Symbols} {g h : Graph} (world : DecodesTypes w h)
    (e : Extends g h) : DecodesTypes w g where
  boolName := e.ops ▸ world.boolName
  onlyBool i hyp := e.ops ▸ world.onlyBool i hyp
  fnName := e.ops ▸ world.fnName
  equality := e.ops ▸ world.equality
  varType _ _ atType := world.varType _ _ (e.types atType)
  applyOp _ _ _ atType := world.applyOp _ _ _ (e.types atType)

theorem nativeEq_valid_inputs {g out : Graph} {x y result : Id} (ok : mkEq g x y = some (out,result)) :
    Extends g out ∧ closedB g x = true ∧ closedB g y = true := by
  unfold mkEq at ok
  obtain ⟨ty,leftTy,p1⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,rightTy,p2⟩ := Option.bind_eq_some_iff.mp p1
  obtain ⟨_,_,p3⟩ := Option.bind_eq_some_iff.mp p2
  rw [show boolTy g = ((boolTy g).1,(boolTy g).2) from rfl] at p3
  obtain ⟨⟨g1,_⟩,arrow,p4⟩ := Option.bind_eq_some_iff.mp p3
  obtain ⟨⟨g2,_⟩,headTy,p5⟩ := Option.bind_eq_some_iff.mp p4
  obtain ⟨⟨g3,_⟩,head,p6⟩ := Option.bind_eq_some_iff.mp p5
  obtain ⟨⟨g4,_⟩,part,last⟩ := Option.bind_eq_some_iff.mp p6
  have toHead := (putType_extends g _).trans ((mkType_extends arrow).trans ((mkType_extends headTy).trans (mkConst_result head).1))
  have toHalf := toHead.trans (mkApp_result part).1
  obtain ⟨_,hL,_⟩ := Option.bind_eq_some_iff.mp part
  obtain ⟨_,hR,_⟩ := Option.bind_eq_some_iff.mp last
  have leftClosed : closedB g3 x = true := (show _ ∧ _ by simpa [guard, Bool.and_eq_true] using congrArg Option.isSome hL).2
  have rightClosed : closedB g4 y = true := (show _ ∧ _ by simpa [guard, Bool.and_eq_true] using congrArg Option.isSome hR).2
  obtain ⟨lx,readL,_⟩ := Option.map_eq_some_iff.mp leftTy
  obtain ⟨ry,readR,_⟩ := Option.map_eq_some_iff.mp rightTy
  exact ⟨toHalf.trans (mkApp_result last).1,
    by simpa [closedB,readL,toHead.terms readL] using leftClosed,
    by simpa [closedB,readR,toHalf.terms readR] using rightClosed⟩

theorem nativeEq_extends {g out : Graph} {x y result : Id} (ok : mkEq g x y = some (out,result)) :
    Extends g out := (nativeEq_valid_inputs ok).1

/-- Actual intermediate graphs on composite native calls. This restricts
metadata obligations to states the corresponding instruction reaches. -/
inductive Stage (g : Graph) : Primitive → List Parts → Graph → Prop where
  | start (op : Primitive) (ps : List Parts) : Stage g op ps g
  | applications {p q : Parts} {f f' x x' u v : Id} {g1 g2 : Graph} :
      destEq? g p.conclusion = some (f,f') → destEq? g q.conclusion = some (x,x') →
      mkApp g f x = some (g1,u) → mkApp g1 f' x' = some (g2,v) → Stage g .mkComb [p,q] g2
  | abstractLeft {p : Parts} {n : Name} {ty l r u : Id} {g1 : Graph} :
      destEq? g p.conclusion = some (l,r) → HOLNativeTermGraph.abstract g n ty l = some (g1,u) →
      Stage g (.abs n ty) [p] g1
  | abstractions {p : Parts} {n : Name} {ty l r u v : Id} {g1 g2 : Graph} :
      destEq? g p.conclusion = some (l,r) → HOLNativeTermGraph.abstract g n ty l = some (g1,u) →
      HOLNativeTermGraph.abstract g1 n ty r = some (g2,v) → Stage g (.abs n ty) [p] g2

/-- Only term-store metadata is required at intermediate allocations. The
reference rule's two applications and equality construction all follow from
the native execution. -/
theorem mkComb_refines {w : Symbols} {g out : Graph} (ops : BindingOps) {allowed : Array Id}
    {p q result : Parts} {a b : Theorem} (types : DecodesTypes w g) (types' : DecodesTypes w out)
    (terms : ClosedOperands w g)
    (metadata : ∀ h, Stage g .mkComb [p,q] h → ∀ i t, closedB h i = true → HasTerm w h i t → Operand w h i t)
    (pr : Represents w g allowed p a) (qr : Represents w g allowed q b)
    (plive : LiveParts w g allowed p) (qlive : LiveParts w g allowed q)
    (ran : fireWith ops allowed g .mkComb [p,q] = some (out,result)) :
    Extends g out ∧ ∃ th, checkApp a b = some th ∧ Represents w out allowed result th := by
  obtain ⟨⟨lf,rf⟩,fn,phaseA⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨la,ra⟩,arg,phaseL⟩ := Option.bind_eq_some_iff.mp phaseA
  obtain ⟨⟨g1,lid⟩,appL,phaseR⟩ := Option.bind_eq_some_iff.mp phaseL
  obtain ⟨⟨g2,rid⟩,appR,phaseOut⟩ := Option.bind_eq_some_iff.mp phaseR
  obtain ⟨⟨h,res⟩,built,shape⟩ := Option.bind_eq_some_iff.mp phaseOut
  cases Option.some.inj shape
  obtain ⟨fs⟩ := equality_spine fn
  obtain ⟨as'⟩ := equality_spine arg
  obtain ⟨f,tf⟩ := terms lf fs.leftClosed
  obtain ⟨f',tf'⟩ := terms rf fs.rightClosed
  obtain ⟨x,tx⟩ := terms la as'.leftClosed
  obtain ⟨x',tx'⟩ := terms ra as'.rightClosed
  have srcF := destEq_refines types pr.conclusion tf tf' fn
  have srcA := destEq_refines types qr.conclusion tx tx' arg
  obtain ⟨e1,c,dc,srcL⟩ := app_refines types tf tx appL
  have e2 := (mkApp_result appR).1
  have fin := nativeEq_extends built
  have w1 : DecodesTypes w g1 := types'.earlier (e2.trans fin)
  obtain ⟨_,c',dc',srcR⟩ := app_refines w1 (tf'.later e1) (tx'.later e1) appR
  have start := e1.trans e2
  have stage := Stage.applications fn arg appL appR
  have closed := (nativeEq_valid_inputs built).2
  obtain ⟨end',eq,concl,srcE⟩ := eq_result built types' (metadata g2 stage _ _ closed.1 (dc.later e2))
    (metadata g2 stage _ _ closed.2 dc')
  have all := start.trans end'
  exact ⟨all,_,by simp [checkApp,srcF,srcA,srcL,srcR,srcE],binaryRep (pr.later plive all) (qr.later qlive all) concl⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
