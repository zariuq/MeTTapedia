module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphBinding


@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
open Mettapedia.Languages.OpenTheory

theorem mkType_result (ok : mkType g k = some (h,i)) : h.types[i]? = some k := by
  unfold mkType at ok
  split at ok
  · have eq := Option.some.inj ok
    simpa [eq] using putType_read g k
  · contradiction

theorem mkConst_result (ok : mkConst g c ty = some (out,i)) :
    Extends g out ∧ keyAt? out i = some (.const c ty) := by
  obtain ⟨_,_,p⟩ := Option.bind_eq_some_iff.mp ok
  have eq := Option.some.inj p
  exact ⟨by simpa [eq] using putNode_extends g ⟨.const c ty,ty,0⟩,
    by simpa [eq] using putNode_key g ⟨.const c ty,ty,0⟩⟩

theorem mkFree_result (ok : mkFree g n ty = some (out,i)) :
    Extends g out ∧ keyAt? out i = some (.free n ty) := by
  obtain ⟨_,_,p⟩ := Option.bind_eq_some_iff.mp ok
  have eq := Option.some.inj p
  exact ⟨by simpa [eq] using putNode_extends g ⟨.free n ty,ty,0⟩,
    by simpa [eq] using putNode_key g ⟨.free n ty,ty,0⟩⟩

theorem appCode_result (ok : appCode g f a = some (out,i)) :
    Extends g out ∧ keyAt? out i = some (.app f a) := by
  unfold appCode at ok
  obtain ⟨fn,hf,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨arg,ha,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨key,ht,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  rename_i symbol domain codomain
  obtain ⟨_,_,p⟩ := Option.bind_eq_some_iff.mp rest
  have eq := Option.some.inj p
  exact ⟨by simpa [eq] using putNode_extends g ⟨.app f a,codomain,max fn.need arg.need⟩,
    by simpa [eq] using putNode_key g ⟨.app f a,codomain,max fn.need arg.need⟩⟩

theorem mkApp_result (ok : mkApp g f a = some (out,i)) :
    Extends g out ∧ keyAt? out i = some (.app f a) := by
  obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp ok
  exact appCode_result step

theorem mkApp_correct (ok : mkApp g f a = some (out,i)) (left : TermAt τ κ g f l)
    (right : TermAt τ κ g a r) : TermAt τ κ out i (.app l r) :=
  .app (mkApp_result ok).2 (left.later (mkApp_result ok).1) (right.later (mkApp_result ok).1)

theorem lambdaCode_result (ok : lambdaCode g d b = some (out,i)) :
    Extends g out ∧ keyAt? out i = some (.lam d b) := by
  obtain ⟨body,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨g',t⟩,arrow,p⟩ := Option.bind_eq_some_iff.mp rest
  have eq := Option.some.inj p
  have ext := (mkType_extends arrow).trans (putNode_extends g' ⟨.lam d b,t,body.need-1⟩)
  exact ⟨by simpa [eq] using ext,by simpa [eq] using putNode_key g' ⟨.lam d b,t,body.need-1⟩⟩

theorem abstract_extends (ok : «abstract» g n ty body = some (out,i)) : Extends g out := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,_,last⟩ := Option.bind_eq_some_iff.mp rest
  exact v.extendsGraph.trans (lambdaCode_result last).1

theorem abstract_correct (ok : «abstract» g n ty body = some (out,i))
    (faithful : FaithfulTypes g τ) (atBody : TermAt τ κ g body t) :
    TermAt τ κ out i (.abs (τ ty) (t.closeFreeAt ⟨n,τ ty⟩ 0)) := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,_,last⟩ := Option.bind_eq_some_iff.mp rest
  exact .lam (lambdaCode_result last).2 ((v.correct τ κ faithful t atBody).later (lambdaCode_result last).1)

theorem closeBody_live (ok : closeBody g n ty body = some v) : ty < g.types.size := by
  by_contra! bad
  simp [closeBody,Nat.not_lt.mpr bad] at ok

theorem abstract_located (ok : «abstract» g n ty body = some (out,i))
    (faithful : FaithfulTypes g τ) (atBody : Located τ κ g [] body t) :
    Located τ κ out [] i (.abs (τ ty) (t.closeFreeAt ⟨n,τ ty⟩ 0)) := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,got,last⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨e,node⟩ := lambdaCode_result last
  apply Located.lam node (lt_of_lt_of_le (closeBody_live got) (v.extendsGraph.trans e).types_size_le)
  exact (v.located τ κ faithful [] t rfl atBody).later e

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
