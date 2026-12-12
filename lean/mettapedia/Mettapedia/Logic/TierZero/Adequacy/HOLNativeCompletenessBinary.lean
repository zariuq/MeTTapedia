module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessElimination

/-! # Constructive reverse simulation for binary HOL primitives

All four operations start from the independently accepted source inference
and concrete residents for its two premise conclusions. Each conclusion is
constructed by the native issuer. Ordered parents themselves are checked at
the enclosing step; the exact numeric hypothesis and grant updates are shown.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeTermGraph HOLNativeInference Compiler

private theorem eqOutput {v g i j} {a b d : CanonicalTerm} (h : Healthy g) (roles : Roles v g)
    (x : Resident v g i a) (y : Resident v g j b) (source : CanonicalTerm.EqualityConstructionSemantics a b d) :
    ∃ out k, mkEq g i j = some (out,k) ∧ Healthy out ∧ Extends g out ∧ Nonempty (Resident v out k d) := by
  obtain ⟨eq,shape⟩ := source
  have same : d = CanonicalTerm.equalityOfSameType a b eq := CanonicalTerm.ext_term shape
  obtain ⟨out,k,run,ext,health,_,result⟩ := equal_source roles h x y eq
  exact ⟨out,k,run,health,ext,same.symm ▸ result⟩

theorem app_complete {v g i j} {fn arg result : CanonicalTerm} (h : Healthy g) (roles : Roles v g)
    (f : Resident v g i fn) (x : Resident v g j arg) (source : CanonicalTerm.ApplicationSemantics fn arg result) :
    ∃ out k, mkApp g i j = some (out,k) ∧ Healthy out ∧ Extends g out ∧ Nonempty (Resident v out k result) := by
  have ft := Ty.eq_function_of_destFunction? source.functionType
  obtain ⟨a,b,row,dom,cod⟩ := (show TypeAt v g f.typeId (Ty.function arg.ty result.ty) from ft ▸ f.typed).arrow roles.fn
  have ad := x.typed.unique h.canonical dom
  let node := closedApp h f.closed (ad ▸ x.closed) row cod.live
  obtain ⟨_,_,_,_,shape⟩ := source
  have rd : keyAt? node.graph node.id = some (.app i j) := by simp [keyAt?,node.read]
  have actual : Reads v node.graph [] node.id (.app fn.term arg.term) :=
    .app rd (f.source.later node.grows) (x.source.later node.grows)
  exact ⟨node.graph,node.id,closedApp_run h f.closed (ad ▸ x.closed) row cod.live,node.healthy,node.grows,
    ⟨⟨b,⟨_,node.read⟩,cod.later node.grows,shape.symm ▸ actual⟩⟩⟩

theorem eqMp_complete {v g} {p q : Parts} {a b c : Theorem} (h : Healthy g) (roles : Roles v g)
    (x : Resident v g p.conclusion a.sequent.concl) (y : Resident v g q.conclusion b.sequent.concl)
    (source : checkEqMp a b = some c) (allowed : Array Id) :
    ∃ k, fireWith graphBinding allowed g .eqMp [p,q] = some (g,binaryParts p q k) ∧
      Nonempty (Resident v g k c.sequent.concl) := by
  obtain ⟨l,r,src,mid,parts⟩ := (checkEqMp_eq_some_iff ..).mp source
  obtain ⟨li,ri,des,⟨left⟩,⟨right⟩⟩ := dest_complete h roles x ((CanonicalTerm.destEquality?_eq_some_iff ..).mpr src)
  have iid := left.source.unique h.canonical (mid.symm ▸ y.source)
  exact ⟨ri,by simp [fireWith,des,iid],parts.2.2.symm ▸ ⟨right⟩⟩

theorem trans_complete {v g} {p q : Parts} {a b c : Theorem} (h : Healthy g) (roles : Roles v g)
    (x : Resident v g p.conclusion a.sequent.concl) (y : Resident v g q.conclusion b.sequent.concl)
    (source : checkTrans a b = some c) (allowed : Array Id) :
    ∃ out k, fireWith graphBinding allowed g .trans [p,q] = some (out,binaryParts p q k) ∧
      Healthy out ∧ Extends g out ∧ Nonempty (Resident v out k c.sequent.concl) := by
  obtain ⟨l,m,m',r,result,one,two,mid,eq,parts⟩ := (checkTrans_eq_some_iff ..).mp source
  obtain ⟨i,j,des,⟨left⟩,⟨middle⟩⟩ := dest_complete h roles x ((CanonicalTerm.destEquality?_eq_some_iff ..).mpr one)
  obtain ⟨j',k,des',⟨middle'⟩,⟨right⟩⟩ := dest_complete h roles y ((CanonicalTerm.destEquality?_eq_some_iff ..).mpr two)
  have mids := middle.source.unique h.canonical (mid.symm ▸ middle'.source)
  obtain ⟨out,id,run,healthy,ext,rep⟩ := eqOutput h roles left right eq
  exact ⟨out,id,by simp [fireWith,des,des',mids,run],healthy,ext,parts.2.2.symm ▸ rep⟩

theorem deduct_complete {v g} {p q : Parts} {a b c : Theorem} (h : Healthy g) (roles : Roles v g)
    (x : Resident v g p.conclusion a.sequent.concl) (y : Resident v g q.conclusion b.sequent.concl)
    (source : checkDeductAntisym a b = some c) (allowed : Array Id) :
    ∃ out k, fireWith graphBinding allowed g .deductAntisym [p,q] = some (out,unionParts p q
        (p.hypotheses.filter (· != q.conclusion) ++ q.hypotheses.filter (· != p.conclusion)) k) ∧
      Healthy out ∧ Extends g out ∧ Nonempty (Resident v out k c.sequent.concl) := by
  obtain ⟨d,eq,parts⟩ := (checkDeductAntisym_eq_some_iff ..).mp source
  obtain ⟨out,id,run,healthy,ext,rep⟩ := eqOutput h roles x y eq
  exact ⟨out,id,by simp [fireWith,run],healthy,ext,parts.2.2.symm ▸ rep⟩

theorem mkComb_complete {v g} {p q : Parts} {a b c : Theorem} (h : Healthy g) (roles : Roles v g)
    (x : Resident v g p.conclusion a.sequent.concl) (y : Resident v g q.conclusion b.sequent.concl)
    (source : checkApp a b = some c) (allowed : Array Id) :
    ∃ out k, fireWith graphBinding allowed g .mkComb [p,q] = some (out,binaryParts p q k) ∧
      Healthy out ∧ Extends g out ∧ Nonempty (Resident v out k c.sequent.concl) := by
  obtain ⟨l,r,s,t,ls,rt,e,fg,xy,appL,appR,eq,parts⟩ := (checkApp_eq_some_iff ..).mp source
  obtain ⟨li,ri,des,⟨left⟩,⟨right⟩⟩ := dest_complete h roles x ((CanonicalTerm.destEquality?_eq_some_iff ..).mpr fg)
  obtain ⟨si,ti,des',⟨f⟩,⟨s'⟩⟩ := dest_complete h roles y ((CanonicalTerm.destEquality?_eq_some_iff ..).mpr xy)
  obtain ⟨mid,j,rl,hm,em,⟨lr⟩⟩ := app_complete h roles left f appL
  obtain ⟨last,k,rr,hh,eh,⟨rr'⟩⟩ := app_complete hm (roles.later em) (right.later em) (s'.later em) appR
  obtain ⟨out,id,run,healthy,ext,rep⟩ := eqOutput hh (roles.later (em.trans eh)) (lr.later eh) rr' eq
  exact ⟨out,id,by simp [fireWith,des,des',rl,rr,run],healthy,(em.trans eh).trans ext,parts.2.2.symm ▸ rep⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
