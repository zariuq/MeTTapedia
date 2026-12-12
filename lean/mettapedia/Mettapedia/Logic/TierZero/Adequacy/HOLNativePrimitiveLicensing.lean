module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInstTypeLicensing
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeAuthoredAdmissionFreezing
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessWalk

/-! # Formation and registration of generated HOL syntax

The receiver's old constants retain their declaration match as the syntax
bank grows. New constructor rows are checked at the point where they are
actually built. The verified binder traversal retains all type rows and
every previously allocated constant.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativePrimitiveLicensing
open Mettapedia.Languages.OpenTheory HOLNativeTermGraph HOLNativeSignature HOLNativeInference
open HOLNativeCompleteness HOLNativeInstTypeOrigins HOLNativeInstTypeLicensing HOLNativeTypeTotal
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness (opTag opTag_inj)
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeInstTypeOrigins (from_rows)
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeInstTypeLicensing (matchBounds)

structure Bank (reg : Registry) (g : Graph) : Prop where
  healthy : Healthy g
  keys : checkTypeKeys g = true
  arities : AllArities reg g
  terms : AllTerms reg g

/-- A previously accepted occurrence stays licensed when the matched type
bank is extended. The target matcher still returns an actual assignment. -/
theorem term_later (h : Extends g out) (healthy : Healthy out) (order : TypeOrder out)
    (registered : termLicensed reg g row = true) : termLicensed reg out row = true := by
  cases key : row.key with
  | free | bound | app | lam => simp [termLicensed,key]
  | const c t =>
    obtain ⟨s,rs,p,m⟩ : ∃ s, reg.schemes[c]? = some s ∧ ∃ p, matchType g s t = some p := by
      simpa [termLicensed,key,Option.any_eq_true,Option.isSome_iff_exists] using registered
    let τ := interpretType out order opTag
    have model : TypeModel out opTag τ := interpretType_model out order opTag 
    have same := matched_instance τ opTag (TypeInstantiation.model_earlier model h) m
    obtain ⟨sLive,tLive⟩ := matchBounds m
    obtain ⟨q,newMatch⟩ := HOLNativeMatchInstance.matchType_complete model order healthy.canonical opTag_inj _
      (lt_of_lt_of_le sLive h.types_size_le) (lt_of_lt_of_le tLive h.types_size_le) same
    simp [termLicensed,key,rs,newMatch]

theorem Bank.putType (b : Bank reg g) (k : TyKey) (valid : typeKeyOK g k = true) (permit : typeLicensed reg k = true) :
    Bank reg (putType g k).1 := by
  have healthy := b.healthy.putType k
  have keys := typeKeys_put b.healthy.canonical b.keys valid
  refine ⟨healthy,keys,?_,?_⟩
  · intro i row rr
    rcases from_rows id g.types k rr with old | same
    · exact b.arities _ _ old
    · exact same.symm ▸ permit
  · intro i n r
    exact term_later (putType_extends g k) healthy (checkTypeKeys_order keys) (b.terms _ _ r)

theorem Bank.putTerm (b : Bank reg g) (n : TermNode) (formed : Annotated g n) (permit : termLicensed reg g n = true) :
    Bank reg (putNode g n).1 := by
  have healthy := b.healthy.putNode n formed
  have keys : checkTypeKeys (putNode g n).1 = true := b.keys
  refine ⟨healthy,keys,b.arities,?_⟩
  intro i row r
  apply term_later (putNode_extends g n) healthy (checkTypeKeys_order keys)
  rcases from_rows TermNode.key g.terms n r with old | same
  · exact b.terms _ _ old
  · exact same.symm ▸ permit

theorem Bank.arrow (bank : Bank reg g) {d b : Id} (fn : reg.arities[g.ops.fnOp]? = some 2)
    (run : mkArrow g d b = some (out,i)) : Bank reg out := by
  unfold mkArrow mkType at run
  split at run <;> try contradiction
  rename_i valid
  cases Option.some.inj run
  exact bank.putType _ valid (by simp [typeLicensed,fn])

theorem Bank.bool (b : Bank reg g) (bool : reg.arities[g.ops.boolOp]? = some 0) : Bank reg (boolTy g).1 :=
  b.putType _ (by simp [typeKeyOK,Ne.symm b.healthy.different]) (by simp [typeLicensed,bool])

theorem Bank.constant (b : Bank reg g) (run : mkConst g c t = some (out,i))
    (licensed : termLicensed reg g ⟨.const c t,t,0⟩ = true) : Bank reg out := by
  obtain ⟨_,valid,ret⟩ := Option.bind_eq_some_iff.mp run
  cases Option.some.inj ret
  exact b.putTerm _ (.const _ _ (SummaryChecker.guard_true valid)) licensed

theorem Bank.application (b : Bank reg g) (run : appCode g f a = some (out,i)) : Bank reg out := by
  obtain ⟨fn,rf,m⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨arg,ra,m⟩ := Option.bind_eq_some_iff.mp m
  obtain ⟨shape,arrow,m⟩ := Option.bind_eq_some_iff.mp m
  split at m <;> try contradiction
  rename_i op dom cod
  obtain ⟨_,ok,ret⟩ := Option.bind_eq_some_iff.mp m
  obtain ⟨rfl,same⟩ : op = g.ops.fnOp ∧ dom = arg.ty := SummaryChecker.guard_true ok
  cases Option.some.inj ret
  have live := lt_trans (checkTypeKeys_order b.keys _ _ _ arrow cod (by simp)) (type_live (b.healthy.rows _ _ rf))
  exact b.putTerm _ (.app _ _ _ _ rf ra arrow same live) (by simp [termLicensed])

theorem Bank.mkApp (b : Bank reg g) (run : mkApp g f a = some (out,i)) : Bank reg out := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp run
  exact b.application rest

theorem Bank.lambda (b : Bank reg g) (fn : reg.arities[g.ops.fnOp]? = some 2)
    (run : lambdaCode g d body = some (out,i)) : Bank reg out := by
  obtain ⟨n,atBody,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨mid,ty⟩,arrow,result⟩ := Option.bind_eq_some_iff.mp rest
  have valid := b.arrow fn arrow
  have ext := mkType_extends arrow
  cases Option.some.inj result
  have row : mid.types[ty]? = some (.op mid.ops.fnOp [d,n.ty]) := by simpa [← ext.ops] using mkType_result arrow
  exact valid.putTerm _ (.lam _ _ _ (ext.terms atBody) row) (by simp [termLicensed])

theorem Bank.closeBody (b : Bank reg g) (live : body < g.terms.size) (run : closeBody g n d body = some v) : Bank reg v.graph := by
  have limit := closeBody_live run
  obtain ⟨w,ok,good,_,_,_,_⟩ := closeBody_total b.healthy (Array.getElem?_eq_getElem live) n d limit
  have same : v = w := Option.some.inj (run.symm.trans ok)
  subst v
  have types := HOLNativeAuthoredAdmission.close_types ok
  have keys : checkTypeKeys w.graph = true := by simpa [checkTypeKeys,types,← w.extendsGraph.ops] using b.keys
  refine ⟨good,keys,fun i r seen => b.arities _ _ (by simpa [types] using seen),?_⟩
  intro i row seen
  cases key : row.key with
  | free | bound | app | lam => simp [termLicensed,key]
  | const c t =>
    have initial := HOLNativeAuthoredAdmission.close_constants ok (show keyAt? w.graph i = some (.const c t) by simp [keyAt?,seen,key])
    obtain ⟨original,rr,sk⟩ := Option.map_eq_some_iff.mp initial
    have licensed := term_later w.extendsGraph good (checkTypeKeys_order keys) (b.terms _ _ rr)
    simpa [termLicensed,key,sk] using licensed

theorem Bank.abstract (b : Bank reg g) (fn : reg.arities[g.ops.fnOp]? = some 2)
    (run : HOLNativeTermGraph.abstract g n d body = some (out,i)) : Bank reg out := by
  obtain ⟨_,valid,tail⟩ := Option.bind_eq_some_iff.mp run
  have shut : closedB g body = true := SummaryChecker.guard_true valid
  obtain ⟨node,seen,_⟩ := (Option.any_eq_true ..).mp shut
  obtain ⟨v,closed,built⟩ := Option.bind_eq_some_iff.mp tail
  have h := b.closeBody (Array.getElem?_eq_some_iff.mp seen).1 closed
  exact h.lambda (by simpa [←v.extendsGraph.ops] using fn) built

end Mettapedia.Logic.TierZero.Adequacy.HOLNativePrimitiveLicensing
