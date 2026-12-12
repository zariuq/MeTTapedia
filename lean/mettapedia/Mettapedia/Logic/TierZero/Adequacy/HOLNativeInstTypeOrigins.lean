module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeSignature
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTypeSubstitution

/-! # Declaration origins throughout native HOL type instantiation

The type sweep preserves the declared arity of every emitted operator. A
constant appended by the term sweep comes from an actual source constant
row and a transformed type annotation. The invariant covers all allocated
rows, including intermediate rows which are absent from the returned roots.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInstTypeOrigins
open HOLNativeTermGraph HOLNativeSignature HOLNativeInference HOLNativeInference.TypeInstantiation

def AllArities (reg : Registry) (g : Graph) := ∀ (i : Id) (k : TyKey), g.types[i]? = some k → typeLicensed reg k = true

structure Origins (reg : Registry) (src : Graph) (es : Maplets) (g : Graph) : Prop where
  growth : Extends src g
  arities : AllArities reg g
  constants : ∀ (j c ty : Id), src.terms.size ≤ j → keyAt? g j = some (.const c ty) →
    ∃ (i oldTy : Id), keyAt? src i = some (.const c oldTy) ∧ TyImage es g oldTy ty

protected theorem from_rows {A B : Type} [DecidableEq B] (f : A → B) (old : Array A) (a : A)
    {i : Id} {row : A} (read : (internBy f old a).1[i]? = some row) : old[i]? = some row ∨ row = a := by
  unfold internBy at read
  split at read
  · exact Or.inl read
  · by_cases eq : i = old.size
    · subst i; exact Or.inr (by simpa using read.symm)
    · exact Or.inl (by simpa [Array.getElem?_push,eq] using read)
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeInstTypeOrigins (from_rows)

theorem Origins.start (a : AllArities reg src) : Origins reg src es src := by
  refine ⟨.refl _,a,?_⟩
  intro j c t after read
  obtain ⟨n,row,_⟩ := Option.map_eq_some_iff.mp read
  exact False.elim (Nat.not_lt_of_le after (Array.getElem?_eq_some_iff.mp row).1)

private theorem Origins.putType (h : Origins reg src es g) (k : TyKey) (correct : typeLicensed reg k = true) :
    Origins reg src es (putType g k).1 := by
  let e := putType_extends g k
  refine ⟨h.growth.trans e,?_,?_⟩
  · intro i row r
    rcases from_rows id g.types k r with old | same
    · exact h.arities _ _ old
    · exact same.symm ▸ correct
  · intro j c ty after seen
    obtain ⟨i,t,row,action⟩ := h.constants _ _ _ after seen
    exact ⟨i,t,row,action.later e⟩

private theorem Origins.putTerm (h : Origins reg src es g) (n : TermNode)
    (source : ∀ c ty, n.key = .const c ty → ∃ (i t : Id), keyAt? src i = some (.const c t) ∧ TyImage es g t ty) :
    Origins reg src es (putNode g n).1 := by
  let e := putNode_extends g n
  refine ⟨h.growth.trans e,h.arities,?_⟩
  intro j c ty after seen
  obtain ⟨node,r,k⟩ := Option.map_eq_some_iff.mp seen
  rcases from_rows TermNode.key g.terms n r with prior | same
  · obtain ⟨i,t,row,action⟩ := h.constants j c ty after (by simp [keyAt?,prior,k])
    exact ⟨i,t,row,action.later e⟩
  · obtain ⟨i,t,row,action⟩ := source _ _ (same ▸ k)
    exact ⟨i,t,row,action.later e⟩

private theorem writeOrigins (h : Origins reg src es g) (allowed : typeLicensed reg k = true)
    (actual : TypeInstantiation.writeType g reuse k = some w) : Origins reg src es w.graph := by
  unfold TypeInstantiation.writeType at actual
  split at actual
  · cases actual; exact h
  · split at actual <;> try contradiction
    rename_i out i yes
    cases actual
    unfold mkType at yes; split at yes <;> try contradiction
    cases Option.some.inj yes
    exact h.putType _ allowed

private theorem mappedLength {A B : Type} (f : A → Option B) (xs : List A) {ys : List B}
    (read : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases read; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at read
    obtain ⟨y,_,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨ys,tail,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    simp [ih tail]

private theorem oneOrigins (source : AllArities reg src) {m next : Ledger src (TyImage es)}
    (inv : Origins reg src es m.graph) (step : oneType src es valid m = some next) : Origins reg src es next.graph := by
  unfold oneType at step
  split at step <;> try contradiction
  · cases Option.some.inj step; exact inv
  · rename_i op args seen
    split at step <;> try contradiction
    rename_i ys acceptedArgs
    obtain ⟨w,wr,ret⟩ := Option.bind_eq_some_iff.mp step
    cases Option.some.inj ret
    have length := mappedLength _ _ acceptedArgs
    have allowed := source _ _ seen
    exact writeOrigins inv (by simpa [typeLicensed,length] using allowed) wr

private theorem typesOrigins (src : Graph) {es : Maplets} {keep : Array Bool} {final : Ledger src (TyImage es)} (source : AllArities reg src)
    (run : types src es keep = some final) : Origins reg src es final.graph := by
  unfold types at run; split at run <;> try contradiction
  rename_i valid
  suffices H : ∀ fuel (m out : Ledger src (TyImage es)), Origins reg src es m.graph →
      typeRows src es valid keep fuel m = some out → Origins reg src es out.graph by
    exact H _ _ _ (.start source) run
  intro fuel
  induction fuel with
  | zero => intro m out before step; cases step; exact before
  | succ n ih =>
    intro m out before step
    simp only [typeRows] at step
    split at step
    · obtain ⟨next,one,rest⟩ := Option.bind_eq_some_iff.mp step
      exact ih next out (oneOrigins source before one) rest
    · exact ih m.skip out before step

private theorem app_origins (h : Origins reg src es g) (run : appCode g f a = some (out,i)) : Origins reg src es out := by
  obtain ⟨fn,_,r1⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨arg,_,r2⟩ := Option.bind_eq_some_iff.mp r1
  obtain ⟨k,_,r3⟩ := Option.bind_eq_some_iff.mp r2
  split at r3 <;> try contradiction
  obtain ⟨_,_,endp⟩ := Option.bind_eq_some_iff.mp r3
  cases Option.some.inj endp
  exact h.putTerm _ (by simp)

private theorem lam_origins (h : Origins reg src es g) (fn : reg.arities[src.ops.fnOp]? = some 2)
    (run : lambdaCode g d b = some (out,i)) : Origins reg src es out := by
  obtain ⟨body,_,r1⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨mid,ty⟩,arrow,r2⟩ := Option.bind_eq_some_iff.mp r1
  unfold mkArrow mkType at arrow
  split at arrow <;> try contradiction
  cases Option.some.inj arrow; cases Option.some.inj r2
  have formed : typeLicensed reg (.op g.ops.fnOp [d,body.ty]) = true := by simp [typeLicensed,← h.growth.ops,fn]
  exact (h.putType _ formed).putTerm _ (by simp)

private theorem rewritten (m : Ledger src (TyImage es)) (old : Origins reg src es cur)
    (earlier : Extends m.graph cur) (fn : reg.arities[src.ops.fnOp]? = some 2) (seen : src.terms[pc]? = some row)
    (run : rewriteNode src cur (mapped m.ids) [] ids pc row = some (out,j)) :
    Extends cur out ∧ Origins reg src es out := by
  cases shape : row.key with
  | free name oldTy =>
    simp only [rewriteNode,shape,firstTerm,List.findSome?_nil] at run
    obtain ⟨ty,_,last⟩ := Option.bind_eq_some_iff.mp run
    split at last <;> rename_i eq
    · cases Option.some.inj last; exact ⟨.refl _,old⟩
    · obtain ⟨_,_,endp⟩ := Option.bind_eq_some_iff.mp last
      cases Option.some.inj endp
      exact ⟨putNode_extends ..,old.putTerm _ (by simp)⟩
  | const symbol oldTy =>
    simp only [rewriteNode,shape] at run
    obtain ⟨ty,hit,last⟩ := Option.bind_eq_some_iff.mp run
    split at last
    · cases Option.some.inj last; exact ⟨.refl _,old⟩
    · obtain ⟨_,_,endp⟩ := Option.bind_eq_some_iff.mp last
      cases Option.some.inj endp
      refine ⟨putNode_extends ..,old.putTerm _ ?_⟩
      intro c t same; cases same
      exact ⟨pc,oldTy,by simp [keyAt?,seen,shape],(m.correct _ _ ((mapped_iff ..).mp hit)).later earlier⟩
  | bound pos oldTy =>
    simp only [rewriteNode,shape] at run
    obtain ⟨ty,_,last⟩ := Option.bind_eq_some_iff.mp run
    split at last <;> cases Option.some.inj last
    · exact ⟨.refl _,old⟩
    · exact ⟨putNode_extends ..,old.putTerm _ (by simp)⟩
  | app f a =>
    simp only [rewriteNode,shape] at run
    obtain ⟨_,_,r1⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp r1
    split at last
    · cases Option.some.inj last; exact ⟨.refl _,old⟩
    · exact ⟨(appCode_result last).1,app_origins old last⟩
  | lam d b =>
    simp only [rewriteNode,shape] at run
    obtain ⟨_,_,r1⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp r1
    split at last
    · cases Option.some.inj last; exact ⟨.refl _,old⟩
    · exact ⟨(lambdaCode_result last).1,lam_origins old fn last⟩

private theorem termOrigins (m : Ledger src (TyImage es)) (before : Origins reg src es m.graph)
    (fn : reg.arities[src.ops.fnOp]? = some 2)
    (done : rewriteTerms src m.graph (mapped m.ids) [] live = some (out,ids)) : Origins reg src es out := by
  let P := fun (pc : Nat) (g : Graph) (ids : Array Id) => ids.size = pc ∧ Extends m.graph g ∧ Origins reg src es g
  apply (rewriteTerms_induct P ⟨rfl,.refl _,before⟩ _ done).2.2
  intro pc cur ids row next ids' read inv step
  simp only [rewriteRow,inv.1] at step
  split at step
  · cases Option.some.inj step; exact ⟨by simp [inv.1],inv.2⟩
  · obtain ⟨⟨g,i⟩,one,ret⟩ := Option.bind_eq_some_iff.mp step
    cases Option.some.inj ret
    have both := rewritten m inv.2.2 inv.2.1 fn read one
    exact ⟨by simp [inv.1],inv.2.1.trans both.1,both.2⟩

/-- All fresh rows of an actual native INST_TYPE carry the original constant
identity and a genuine simultaneous type-instance relation. -/
theorem substituteTypes_origins (arity : AllArities reg src) (fn : reg.arities[src.ops.fnOp]? = some 2)
    (ran : substituteTypes src es roots = some (out,result)) : Origins reg src es out := by
  obtain ⟨_,_,r1⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,r2⟩ := Option.bind_eq_some_iff.mp r1
  by_cases empty : es = []
  · subst es; have eq : (src,roots) = (out,result) := by simpa using r2
    cases eq; exact .start arity
  · have active : es.isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
    simp only [active,Bool.false_eq_true,↓reduceIte] at r2
    obtain ⟨live,_,r3⟩ := Option.bind_eq_some_iff.mp r2
    obtain ⟨keep,_,r4⟩ := Option.bind_eq_some_iff.mp r3
    obtain ⟨m,typesDone,r5⟩ := Option.bind_eq_some_iff.mp r4
    obtain ⟨⟨g,ids⟩,termsDone,ret⟩ := Option.bind_eq_some_iff.mp r5
    obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp ret
    cases Option.some.inj last
    exact termOrigins m (typesOrigins src arity typesDone) fn termsDone

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInstTypeOrigins
