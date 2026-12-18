module

public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Formation
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Signature
public import Mettapedia.Languages.OpenTheory.DerivedRulesEquality

/-! Local rule instances and proof walks for the nonbinding article fragment.
Set-valued intermediates are ordinary, explicit given children of the kernel. -/


@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleCore

open Mettapedia.Logic.TierZero
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Logic.TierZero.LogicalFramework

abbrev Provable (fr : Frame) (hs : List Tm) (j : Tm) :=
  Derivable (presOf (articleEnv 4) fr) hs j

def typing (t a : Tm) : Tm := jd "hol.tm" [t,a]
def assertion (g p : Tm) : Tm := jd "hol.thm" [g,p]

theorem walk_iff (fr : Frame) (hs : List Tm) (goal : Tm) :
    (∃ (proof : List (String × List Kid)) (root : Kid) (done : List Tm),
      runT (articleEnv 4) fr hs [] proof = some done ∧ lookupT hs done root = some goal) ↔
      Provable fr hs goal := by
  unfold Provable
  rw [← accepts_iff_derivable (articleEnv 4) fr article_rules_determined hs goal]
  constructor
  · rintro ⟨pf, root, done, hw, hr⟩
    exact ⟨pf,root,by rw [Claim.checkImplicit_eq_runT,hw]; simpa using hr⟩
  · rintro ⟨pf,root,h⟩
    rw [Claim.checkImplicit_eq_runT] at h
    cases hw : runT (articleEnv 4) fr hs [] pf with
    | none => simp [hw] at h
    | some done => exact ⟨pf,root,done,hw,by simpa [hw] using h⟩

theorem refl_instance (fr : Frame) (t a : Tm) :
    reflRule.instance fr [t,a] = some ([typing t a], assertion (setT []) (eqT a t t)) := rfl

section
attribute [local simp] Rule.instance Rule.kinds Premise.kind instKinds instAll substOf
  tmJ thmJ boolP tyappP eqP eqTyP combP constP funP givenPat pv pex pjd psym pstr pflds
  TreePat.inst TreePatFields.inst givenTm jd boolT tyappT ex flds sym str typing assertion
  eqT constT funT combT

theorem assume_instance (fr : Frame) (p g : Tm) :
    assumeRule.instance fr [p,g] =
      if singletonOfOk g p then some ([typing p boolT, givenTm g], assertion g p) else none := by
  cases h0 : singletonOfOk g p <;>
    simp_all [assumeRule]

theorem trans_instance (fr : Frame) (g a s t d v u : Tm) :
    transRule.instance fr [g,a,s,t,d,v,u] = if unionOfOk u g d then
      some ([assertion g (eqT a s t), assertion d (eqT a t v), givenTm u], assertion u (eqT a s v))
      else none := by
  cases h0 : unionOfOk u g d <;>
    simp_all [transRule]

theorem app_instance (fr : Frame) (g a b f f' d x y u : Tm) :
    mkCombRule.instance fr [g,a,b,f,f',d,x,y,u] = if unionOfOk u g d then
      some ([assertion g (eqT (funT a b) f f'), assertion d (eqT a x y), givenTm u],
        assertion u (eqT b (combT f x) (combT f' y))) else none := by
  cases h0 : unionOfOk u g d <;>
    simp_all [mkCombRule]

theorem eqMp_instance (fr : Frame) (g p q d u : Tm) :
    eqMpRule.instance fr [g,p,q,d,u] = if unionOfOk u g d then
      some ([assertion g (eqT boolT p q), assertion d p, givenTm u], assertion u q) else none := by
  cases h0 : unionOfOk u g d <;>
    simp_all [eqMpRule]

theorem deduct_instance (fr : Frame) (g p d q r t u : Tm) :
    deductAntisymRule.instance fr [g,p,d,q,r,t,u] =
    if removeOfOk r q g && removeOfOk t p d && unionOfOk u r t then
      some ([assertion g p, assertion d q, givenTm r, givenTm t, givenTm u],
        assertion u (eqT boolT p q)) else none := by
  cases h0 : removeOfOk r q g <;> cases h1 : removeOfOk t p d <;> cases h2 : unionOfOk u r t <;>
    simp_all [deductAntisymRule]

end

end Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleCore

/-! Interpretation of checked nonbinding OpenTheory steps by HOL rule instances.
Each local instruction specifies its exact ordered children, given values and
conclusion. A frozen axiom grant enters as a library hypothesis. -/

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleCore

open Mettapedia.Logic Mettapedia.Logic.TierZero Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory

def Projects (fr : Frame) (label : String) (children : List Tm) (goal : Tm) : Prop :=
  ∃ args, (presOf (articleEnv 4) fr).inst label args = some (children,goal)

theorem Projects.compose {fr : Frame} {label : String} {ps hs : List Tm} {goal : Tm}
    (step : Projects fr label ps goal) (parents : ∀ j ∈ ps, Provable fr hs j) : Provable fr hs goal := by
  obtain ⟨args,h⟩ := step
  exact Derivable.rule h fun j m _ => parents j m

theorem Projects.walk {fr : Frame} {label : String} {ps : List Tm} {goal : Tm}
    (step : Projects fr label ps goal) :
    ∃ (proof : List (String × List Kid)) (root : Kid) (done : List Tm),
      runT (articleEnv 4) fr ps [] proof = some done ∧ lookupT ps done root = some goal :=
  (walk_iff fr ps goal).2 (step.compose fun _ h => .hyp h)

private theorem installed {fr : Frame} {label : String} {ru : Rule} {args ps : List Tm} {c : Tm}
    (findRule : articleEnv 4 label = some ru)
    (instance_ok : ru.instance fr args = some (ps,c)) : Projects fr label ps c := by
  refine ⟨args,?_⟩
  simpa only [presOf, findRule] using instance_ok

private theorem asCore {req : CoreRequest} {out : Theorem}
    (h : PrimitiveStep (.core req) out) : CoreStep req out := by
  obtain ⟨e⟩ := h
  cases e with | core e => exact ⟨e⟩

/-- Compose a primitive step with actual proof trees for all its source operands. -/
theorem source_derives {policy : AxiomPolicy} {req : PrimitiveRequest} {out : Theorem}
    (step : PolicyQualifiedPrimitiveStep policy req out)
    (parents : ∀ t ∈ req.premises, Derives (PolicyPrimitiveRule policy) t) :
    Derives (PolicyPrimitiveRule policy) out :=
  .node req.premises out ⟨req,rfl,step⟩ parents

/-- A policy-authorized source axiom imports its complete sequent. Its one-element
    axiom ledger is preserved separately from the LogicalFramework judgment. -/
theorem axiom_grant {policy : AxiomPolicy} {sq : Sequent} {out : Theorem} (fr : Frame)
    (step : PolicyQualifiedPrimitiveStep policy (.core (.axiom sq)) out)
    (g : Tm) (hg : EncSet g sq.hyp) :
    policy sq ∧ out.axioms = {sq} ∧ EncSet g out.sequent.hyp ∧
    Derives (PolicyPrimitiveRule policy) out ∧
    Provable fr [assertion g (encCT sq.concl)] (assertion g (encCT out.sequent.concl)) := by
  obtain ⟨_,h⟩ := (axiomSemantics_iff_coreStep sq out).2 (asCore step.2)
  exact ⟨step.1,h.1,h.2.1 ▸ hg,source_derives step (by simp [PrimitiveRequest.premises]),
    .hyp (by simp [h.2.2])⟩

theorem refl {t : CanonicalTerm} {out : Theorem} (fr : Frame)
    (step : PrimitiveStep (.core (.refl t)) out) :
    out.axioms = ∅ ∧ out.sequent.hyp = ∅ ∧
    Projects fr "hol:REFL" [typing (encCT t) (encTy t.ty)] (assertion (setT []) (encCT out.sequent.concl)) := by
  obtain ⟨eq, heq, h⟩ := (reflSemantics_iff_coreStep t out).2 (asCore step)
  refine ⟨h.1,h.2.1,?_⟩
  have key : encCT eq = eqT (encTy t.ty) (encCT t) (encCT t) := by
    simp only [encCT, heq.2, encDB_equalityDB]
  rw [h.2.2,key]
  exact installed (ru := reflRule) rfl (refl_instance fr _ _)

theorem assumeRule_projects {t : CanonicalTerm} {out : Theorem} (fr : Frame) (g : Tm)
    (step : PrimitiveStep (.core (.assume t)) out) (rep : EncSet g {t}) :
    out.axioms = ∅ ∧ EncSet g out.sequent.hyp ∧
    Projects fr "hol:ASSUME" [typing (encCT t) boolT, givenTm g] (assertion g (encCT out.sequent.concl)) := by
  obtain ⟨_,h⟩ := (assumeSemantics_iff_coreStep t out).2 (asCore step)
  refine ⟨h.1,h.2.1 ▸ rep,?_⟩
  rw [h.2.2]
  apply installed (ru:=assumeRule) rfl (args:=[encCT t,g])
  rw [assume_instance,(encSet_singleton_iff g t).2 rep]
  rfl

theorem eqMp {a b out : Theorem} (fr : Frame) (g d u : Tm)
    (step : PrimitiveStep (.core (.eqMp a b)) out)
    (hb : b.sequent.concl.IsBool) (hg : EncSet g a.sequent.hyp) (hd : EncSet d b.sequent.hyp)
    (hu : EncSet u (a.sequent.hyp ∪ b.sequent.hyp)) :
    out.axioms = a.axioms ∪ b.axioms ∧ EncSet u out.sequent.hyp ∧
    Projects fr "hol:EQ_MP" [assertion g (encCT a.sequent.concl),assertion d (encCT b.sequent.concl),givenTm u]
      (assertion u (encCT out.sequent.concl)) := by
  obtain ⟨l,r,he,hm,h⟩ := (eqMpSemantics_iff_coreStep a b out).2 (asCore step)
  subst l
  refine ⟨h.1,h.2.1 ▸ hu,?_⟩
  have aeq : encCT a.sequent.concl = eqT boolT (encCT b.sequent.concl) (encCT r) := by
    change encDB _ = _
    rw [he.2,encDB_equalityDB,hb,encTy_bool]; rfl
  rw [aeq,h.2.2]
  apply installed (ru:=eqMpRule) rfl (args:=[g,encCT b.sequent.concl,encCT r,d,u])
  rw [eqMp_instance,(encSet_union_iff hg hd u).2 hu]
  rfl

theorem deduct {a b out : Theorem} (fr : Frame) (g d r s u : Tm)
    (step : PrimitiveStep (.core (.deductAntisym a b)) out) (ha : a.sequent.concl.IsBool)
    (hg : EncSet g a.sequent.hyp) (hd : EncSet d b.sequent.hyp)
    (cross_a : ∀ y ∈ a.sequent.hyp, encCT y = encCT b.sequent.concl → y = b.sequent.concl)
    (cross_b : ∀ y ∈ b.sequent.hyp, encCT y = encCT a.sequent.concl → y = a.sequent.concl)
    (hr : EncSet r (a.sequent.hyp.erase b.sequent.concl))
    (hs : EncSet s (b.sequent.hyp.erase a.sequent.concl))
    (hu : EncSet u ((a.sequent.hyp.erase b.sequent.concl) ∪ (b.sequent.hyp.erase a.sequent.concl))) :
    out.axioms = a.axioms ∪ b.axioms ∧ EncSet u out.sequent.hyp ∧
    Projects fr "hol:DEDUCT_ANTISYM_RULE"
      [assertion g (encCT a.sequent.concl),assertion d (encCT b.sequent.concl),givenTm r,givenTm s,givenTm u]
      (assertion u (encCT out.sequent.concl)) := by
  obtain ⟨eq,he,h⟩ := (deductAntisymSemantics_iff_coreStep a b out).2 (asCore step)
  refine ⟨h.1,h.2.1 ▸ hu,?_⟩
  have heq : encCT eq = eqT boolT (encCT a.sequent.concl) (encCT b.sequent.concl) := by
    change encDB _ = _
    rw [he.2,encDB_equalityDB,ha,encTy_bool]; rfl
  rw [h.2.2,heq]
  apply installed (ru:=deductAntisymRule) rfl (args:=[g,encCT a.sequent.concl,d,encCT b.sequent.concl,r,s,u])
  rw [deduct_instance,(encSet_remove_iff hg _ cross_a r).2 hr,(encSet_remove_iff hd _ cross_b s).2 hs,
    (encSet_union_iff hr hs u).2 hu]
  rfl

theorem app {a b out : Theorem} (fr : Frame) (g d u : Tm)
    (step : PrimitiveStep (.core (.app a b)) out)
    (hg : EncSet g a.sequent.hyp) (hd : EncSet d b.sequent.hyp)
    (hu : EncSet u (a.sequent.hyp ∪ b.sequent.hyp)) :
    out.axioms = a.axioms ∪ b.axioms ∧ EncSet u out.sequent.hyp ∧
    Projects fr "hol:MK_COMB" [assertion g (encCT a.sequent.concl),assertion d (encCT b.sequent.concl),givenTm u]
      (assertion u (encCT out.sequent.concl)) := by
  obtain ⟨f,f',x,y,fx,fy,eq,hf,hx,⟨dom,cod,ft,domX,leftShape⟩,rightApp,he,h⟩ :=
    (appSemantics_iff_coreStep a b out).2 (asCore step)
  have fty := Ty.eq_function_of_destFunction? ft
  have appTy : fx.ty = cod := by
    have lhs := fx.checked
    rw [leftShape] at lhs
    have rhs := DBTerm.inferType_app_of (f.checked.trans (congrArg some fty))
      (x.checked.trans (congrArg some domX.symm))
    exact Option.some.inj (lhs.symm.trans rhs)
  obtain ⟨_,_,_,_,rightShape⟩ := rightApp
  have feq : encCT a.sequent.concl = eqT (funT (encTy dom) (encTy cod)) (encCT f) (encCT f') := by
    simp only [encCT,hf.2,encDB_equalityDB,fty,encTy_function]
  have xeq : encCT b.sequent.concl = eqT (encTy dom) (encCT x) (encCT y) := by
    simp only [encCT,hx.2,encDB_equalityDB,domX]
  have result : encCT eq = eqT (encTy cod) (combT (encCT f) (encCT x)) (combT (encCT f') (encCT y)) := by
    simp only [encCT,he.2,encDB_equalityDB,appTy,leftShape,rightShape,encDB]
  refine ⟨h.1,h.2.1 ▸ hu,?_⟩
  rw [feq,xeq,h.2.2,result]
  apply installed (ru:=mkCombRule) rfl
    (args:=[g,encTy dom,encTy cod,encCT f,encCT f',d,encCT x,encCT y,u])
  rw [app_instance,(encSet_union_iff hg hd u).2 hu]
  rfl

/-- LogicalFramework TRANS is one primitive instruction. On the OpenTheory side,
    its two *derived* source premises compose by the derived equality rule.
    This sequent-level crossing preserves the union of hypotheses. -/
theorem trans_cross (policy : AxiomPolicy) {a b : Theorem} {ty : Ty} {x y z : DBTerm}
    (da : Derives (PolicyPrimitiveRule policy) a) (db : Derives (PolicyPrimitiveRule policy) b)
    (ha : a.sequent.concl.term = CanonicalTerm.equalityDB ty x y)
    (hb : b.sequent.concl.term = CanonicalTerm.equalityDB ty y z)
    (fr : Frame) {g d u : Tm} (hg : EncSet g a.sequent.hyp) (hd : EncSet d b.sequent.hyp)
    (hu : EncSet u (a.sequent.hyp ∪ b.sequent.hyp)) :
    ∃ out : Theorem, Derives (PolicyPrimitiveRule policy) out ∧
      out.sequent.hyp = a.sequent.hyp ∪ b.sequent.hyp ∧
      out.sequent.concl.term = CanonicalTerm.equalityDB ty x z ∧
      Projects fr "hol:TRANS" [assertion g (encCT a.sequent.concl),assertion d (encCT b.sequent.concl),givenTm u]
        (assertion u (encCT out.sequent.concl)) := by
  have left : KernelProvable policy a.sequent.hyp (CanonicalTerm.equalityDB ty x y) := ⟨a,da,rfl,ha⟩
  have right : KernelProvable policy b.sequent.hyp (CanonicalTerm.equalityDB ty y z) := ⟨b,db,rfl,hb⟩
  obtain ⟨out,proof,hs,hc⟩ := left.trans right
  refine ⟨out,proof,hs,hc,?_⟩
  simp only [encCT,ha,hb,hc,encDB_equalityDB]
  apply installed (ru:=transRule) rfl
    (args:=[g,encTy ty,encDB x,encDB y,d,encDB z,u])
  rw [trans_instance,(encSet_union_iff hg hd u).2 hu]
  rfl

end Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleCore
