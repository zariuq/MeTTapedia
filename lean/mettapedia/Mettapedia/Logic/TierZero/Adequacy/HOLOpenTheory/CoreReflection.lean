module

public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Core
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Signature

/-! Reflection at a typed source instruction. The input recipe states operand
shapes and typing independently of either kernel. Output hypotheses and axiom
identities travel alongside the proof judgment, which carries no provenance
field of its own. -/


@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleCore

open Mettapedia.Logic Mettapedia.Logic.TierZero Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory

def equality (x y : CanonicalTerm) (ty : x.ty = y.ty) : CanonicalTerm :=
  ⟨CanonicalTerm.equalityDB x.ty x.term y.term, Ty.bool,
   DBTerm.inferType_equalityDB x.checked (y.checked.trans (congrArg some ty.symm))⟩

def applied (f x : CanonicalTerm) (cod : Ty) (fn : f.ty = .function x.ty cod) : CanonicalTerm :=
  ⟨.app f.term x.term, cod, DBTerm.inferType_app_of (f.checked.trans (congrArg some fn)) x.checked⟩

/-- The immediate source data of each nonbinding core operation. Shapes here
    concern source operands only. Both binary premises are retained in order. -/
inductive Instruction where
  | assumption (p : CanonicalTerm) (bool : p.IsBool)
  | reflexive (x : CanonicalTerm)
  | application (a b : Theorem) (f f' x y : CanonicalTerm) (cod : Ty)
      (functions : CanonicalTerm.EqualityViewSemantics a.sequent.concl f f')
      (arguments : CanonicalTerm.EqualityViewSemantics b.sequent.concl x y)
      (fn : f.ty = .function x.ty cod)
  | elimination (a b : Theorem) (q : CanonicalTerm)
      (view : CanonicalTerm.EqualityViewSemantics a.sequent.concl b.sequent.concl q)
      (bool : b.sequent.concl.IsBool)
  | discharge (a b : Theorem) (leftBool : a.sequent.concl.IsBool) (rightBool : b.sequent.concl.IsBool)

def Instruction.request : Instruction → CoreRequest
  | .assumption p _ => .assume p
  | .reflexive x => .refl x
  | .application a b .. => .app a b
  | .elimination a b .. => .eqMp a b
  | .discharge a b .. => .deductAntisym a b

def Instruction.output : Instruction → Theorem
  | .assumption p _ => Theorem.emptyResult {p} p
  | .reflexive x => Theorem.emptyResult ∅ (equality x x rfl)
  | .application a b f f' x y cod hf hx fn =>
    let fy : f'.ty = .function y.ty cod := hf.1.symm.trans (fn.trans (congrArg (fun t => Ty.function t cod) hx.1))
    Theorem.unionResult a b (a.sequent.hyp ∪ b.sequent.hyp)
      (equality (applied f x cod fn) (applied f' y cod fy) rfl)
  | .elimination a b q .. => Theorem.unionResult a b (a.sequent.hyp ∪ b.sequent.hyp) q
  | .discharge a b ha hb =>
    Theorem.unionResult a b (a.sequent.hyp.erase b.sequent.concl ∪ b.sequent.hyp.erase a.sequent.concl)
      (equality a.sequent.concl b.sequent.concl (ha.trans hb.symm))

theorem Instruction.source (i : Instruction) : PrimitiveStep (.core i.request) i.output := by
  cases i with
  | assumption p hp => exact ⟨.core (.assume hp ⟨rfl,rfl,rfl⟩)⟩
  | reflexive x =>
    exact ⟨.core (.refl (equality x x rfl) ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl⟩)⟩
  | application a b f f' x y cod hf hx fn =>
    let fy : f'.ty = .function y.ty cod := hf.1.symm.trans (fn.trans (congrArg (fun t => Ty.function t cod) hx.1))
    let l := applied f x cod fn
    let r := applied f' y cod fy
    exact ⟨.core (.app f f' x y l r (equality l r rfl) hf hx
      ⟨x.ty,cod,(Ty.destFunction?_eq_some_iff _ _ _).2 fn,rfl,rfl⟩ ⟨y.ty,cod,(Ty.destFunction?_eq_some_iff _ _ _).2 fy,rfl,rfl⟩
      ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl⟩)⟩
  | elimination a b q hv _ =>
    exact ⟨.core (.eqMp b.sequent.concl q hv rfl ⟨rfl,rfl,rfl⟩)⟩
  | discharge a b ha hb =>
    exact ⟨.core (.deductAntisym (equality _ _ (ha.trans hb.symm)) ⟨ha.trans hb.symm,rfl⟩ ⟨rfl,rfl,rfl⟩)⟩

def Instruction.label : Instruction → String
  | .assumption .. => "hol:ASSUME"
  | .reflexive .. => "hol:REFL"
  | .application .. => "hol:MK_COMB"
  | .elimination .. => "hol:EQ_MP"
  | .discharge .. => "hol:DEDUCT_ANTISYM_RULE"

/-- The caller's encodings of the parents and output; discharge also supplies
    the two intermediate set differences used by the matcher. -/
structure Sets where
  left : Tm
  right : Tm
  firstDiff : Tm
  secondDiff : Tm
  result : Tm

def Instruction.children (s : Sets) : Instruction → List Tm
  | .assumption p _ => [typing (encCT p) boolT, givenTm s.result]
  | .reflexive x => [typing (encCT x) (encTy x.ty)]
  | .application a b .. | .elimination a b .. =>
    [assertion s.left (encCT a.sequent.concl), assertion s.right (encCT b.sequent.concl), givenTm s.result]
  | .discharge a b .. =>
    [assertion s.left (encCT a.sequent.concl), assertion s.right (encCT b.sequent.concl),
     givenTm s.firstDiff,givenTm s.secondDiff,givenTm s.result]

def Instruction.layout (s : Sets) : Instruction → Prop
  | .assumption p _ => EncSet s.result {p}
  | .reflexive _ => s.result = setT []
  | .application a b .. | .elimination a b .. =>
    EncSet s.left a.sequent.hyp ∧ EncSet s.right b.sequent.hyp ∧ EncSet s.result (a.sequent.hyp ∪ b.sequent.hyp)
  | .discharge a b .. =>
    EncSet s.left a.sequent.hyp ∧ EncSet s.right b.sequent.hyp ∧
    EncSet s.firstDiff (a.sequent.hyp.erase b.sequent.concl) ∧ EncSet s.secondDiff (b.sequent.hyp.erase a.sequent.concl) ∧
    EncSet s.result (a.sequent.hyp.erase b.sequent.concl ∪ b.sequent.hyp.erase a.sequent.concl) ∧
    (∀ y ∈ a.sequent.hyp, encCT y = encCT b.sequent.concl → y = b.sequent.concl) ∧
    (∀ y ∈ b.sequent.hyp, encCT y = encCT a.sequent.concl → y = a.sequent.concl)

theorem Instruction.kernel (i : Instruction) (s : Sets) (fr : Frame) (shape : i.layout s) :
    EncSet s.result i.output.sequent.hyp ∧
    Projects fr i.label (i.children s) (assertion s.result (encCT i.output.sequent.concl)) := by
  have source := i.source
  cases i with
  | assumption p hp => exact (assumeRule_projects fr s.result source shape).2
  | reflexive x =>
    change s.result = setT [] at shape
    rw [shape]
    refine ⟨?_,(refl fr source).2.2⟩
    exact ⟨[],setMembers_setT _, by simp [Instruction.output,Theorem.emptyResult]⟩
  | application => exact (app fr s.left s.right s.result source shape.1 shape.2.1 shape.2.2).2
  | elimination a b q _ hb => exact (eqMp fr s.left s.right s.result source hb shape.1 shape.2.1 shape.2.2).2
  | discharge a b ha hb =>
    obtain ⟨hg,hd,hr,ht,hu,ca,cb⟩ := shape
    exact (deduct fr s.left s.right s.firstDiff s.secondDiff s.result source ha hg hd ca cb hr ht hu).2

theorem Projects.determined {fr : Frame} {label : String} {ps : List Tm} {c d : Tm}
    (l : Projects fr label ps c) (r : Projects fr label ps d) : c = d := by
  obtain ⟨x,hx⟩ := l
  obtain ⟨y,hy⟩ := r
  exact ((matcherOf (articleEnv 4) fr article_rules_determined).determined label x y ps c ps d hx hy rfl).2

/-- Against a candidate theorem on a coherent signature, the actual rule
    matcher succeeds with its encoded conclusion iff the source derives that
    exact primitive return. A candidate's support is compared independently. -/
theorem Instruction.reflects (i : Instruction) (s : Sets) (fr : Frame) (shape : i.layout s)
    (sig : ArticleSignature) (candidate : Theorem)
    (leftNames : DBOver sig i.output.sequent.concl.term) (rightNames : DBOver sig candidate.sequent.concl.term)
    (leftHyps : ∀ t ∈ i.output.sequent.hyp, DBOver sig t.term)
    (rightHyps : ∀ t ∈ candidate.sequent.hyp, DBOver sig t.term)
    (represented : EncSet s.result candidate.sequent.hyp)
    (support : candidate.axioms = i.output.axioms) :
    Projects fr i.label (i.children s) (assertion s.result (encCT candidate.sequent.concl)) ↔
      PrimitiveStep (.core i.request) candidate := by
  obtain ⟨hs,reference⟩ := i.kernel s fr shape
  constructor
  · intro returned
    have same := reference.determined returned
    have terms : encCT i.output.sequent.concl = encCT candidate.sequent.concl := by
      simpa [assertion,jd,ex,flds,sym] using same
    have th : i.output = candidate := by
      apply Theorem.ext support.symm
      exact Sequent.ext (encSet_reflects sig leftHyps rightHyps hs represented)
        (encCT_injectiveOn sig leftNames rightNames terms)
    exact th ▸ i.source
  · intro step
    have eq := (checkPrimitive_eq_some_iff _ _).2 step
    have model := (checkPrimitive_eq_some_iff _ _).2 i.source
    cases Option.some.inj (eq.symm.trans model)
    exact reference

/-- Source rule composition retains all its input axiom grants. The policy
    is supplied only for genuinely axiomatic steps. -/
theorem Instruction.derives (i : Instruction) (policy : AxiomPolicy)
    (parents : ∀ t ∈ (PrimitiveRequest.core i.request).premises, Derives (PolicyPrimitiveRule policy) t) :
    Derives (PolicyPrimitiveRule policy) i.output := by
  apply source_derives (req:=.core i.request) _ parents
  refine ⟨?_,i.source⟩
  cases i with
  | assumption | reflexive => trivial
  | application a b | elimination a b | discharge a b =>
    exact ⟨derives_only_authorized_axioms policy (parents a (by simp [Instruction.request,PrimitiveRequest.premises])),
           derives_only_authorized_axioms policy (parents b (by simp [Instruction.request,PrimitiveRequest.premises]))⟩

/-- A registered axiom is the receiver's exact source grant. Its hypotheses
    may be nonempty and the singleton tag is checked independently. -/
theorem axiom_reflects (policy : AxiomPolicy) (sq : Sequent) (b : sq.IsBool)
    (sig : ArticleSignature) (t : Theorem) (g : Tm) (left : EncSet g sq.hyp) (right : EncSet g t.sequent.hyp)
    (sqNames : DBOver sig sq.concl.term) (tNames : DBOver sig t.sequent.concl.term)
    (sqHyps : ∀ x ∈ sq.hyp, DBOver sig x.term) (tHyps : ∀ x ∈ t.sequent.hyp, DBOver sig x.term) :
    (policy sq ∧ t.axioms = {sq} ∧ assertion g (encCT sq.concl) = assertion g (encCT t.sequent.concl)) ↔
    PolicyQualifiedPrimitiveStep policy (.core (.axiom sq)) t := by
  constructor
  · rintro ⟨ok,tag,expr⟩
    have equality : encCT sq.concl = encCT t.sequent.concl := by simpa [assertion,jd,ex,flds,sym] using expr
    exact ⟨ok,⟨.core (.axiom b ⟨tag,(encSet_reflects sig sqHyps tHyps left right).symm,
      (encCT_injectiveOn sig sqNames tNames equality).symm⟩)⟩⟩
  · rintro ⟨ok,⟨step⟩⟩
    cases step with
    | core e =>
      cases e with
      | «axiom» _ parts => exact ⟨ok,parts.1,by rw [parts.2.2]⟩

end Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleCore

/-! The OpenTheory implementation of a single LogicalFramework TRANS is REFL on the
partially applied equality predicate, followed by app and eqMp. Each step
carries the union of the axiom tags of its actual premises. -/

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleCore

open Mettapedia.Logic Mettapedia.Logic.TierZero Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory

/-- Both routes derive one sequent with the exact union of the source grants. -/
theorem trans_history (policy : AxiomPolicy) {a b : Theorem} {ty : Ty} {x y z : DBTerm}
    (da : Derives (PolicyPrimitiveRule policy) a) (db : Derives (PolicyPrimitiveRule policy) b)
    (ha : a.sequent.concl.term = CanonicalTerm.equalityDB ty x y)
    (hb : b.sequent.concl.term = CanonicalTerm.equalityDB ty y z)
    (fr : Frame) {g d u : Tm} (hg : EncSet g a.sequent.hyp) (hd : EncSet d b.sequent.hyp)
    (hu : EncSet u (a.sequent.hyp ∪ b.sequent.hyp)) :
    ∃ out : Theorem, Derives (PolicyPrimitiveRule policy) out ∧
      out.axioms = a.axioms ∪ b.axioms ∧ out.sequent.hyp = a.sequent.hyp ∪ b.sequent.hyp ∧
      out.sequent.concl.term = CanonicalTerm.equalityDB ty x z ∧
      Projects fr "hol:TRANS" [assertion g (encCT a.sequent.concl),assertion d (encCT b.sequent.concl),givenTm u]
        (assertion u (encCT out.sequent.concl)) := by
  have h1 : KernelProvable policy a.sequent.hyp (CanonicalTerm.equalityDB ty x y) := ⟨a,da,rfl,ha⟩
  have h2 : KernelProvable policy b.sequent.hyp (CanonicalTerm.equalityDB ty y z) := ⟨b,db,rfl,hb⟩
  obtain ⟨xx,yy⟩ := h1.inferType_equality_operands
  have zz := h2.inferType_equality_operands.2
  let first : CanonicalTerm := ⟨x,ty,xx⟩
  let middle : CanonicalTerm := ⟨y,ty,yy⟩
  let last : CanonicalTerm := ⟨z,ty,zz⟩
  let context : CanonicalTerm := ⟨.app (.const .equality (Ty.equality ty)) x, .function ty Ty.bool,
      DBTerm.inferType_app_of (DBTerm.inferType_equality_const [] ty) xx⟩
  let identity := Instruction.reflexive context
  have identityProof := identity.derives policy (by simp [identity,Instruction.request,PrimitiveRequest.premises])
  let congruence := Instruction.application identity.output b context context middle last Ty.bool
    ⟨rfl,rfl⟩ ⟨rfl,hb⟩ rfl
  have congruenceProof := congruence.derives policy (by
    intro t ht
    simp only [congruence,Instruction.request,PrimitiveRequest.premises,List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl
    · exact identityProof
    · exact db)
  let result := equality first last rfl
  have ba : a.sequent.concl.IsBool := (derives_isBool da).1
  have ve : CanonicalTerm.EqualityViewSemantics congruence.output.sequent.concl a.sequent.concl result := by
    refine ⟨ba,?_⟩
    rw [ha,ba]
    rfl
  let elimination := Instruction.elimination congruence.output a result ve ba
  have finalProof := elimination.derives policy (by
    intro t ht
    simp only [elimination,Instruction.request,PrimitiveRequest.premises,List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl
    · exact congruenceProof
    · exact da)
  refine ⟨elimination.output,finalProof,?_,?_,rfl,?_⟩
  · change (∅ ∪ b.axioms) ∪ a.axioms = _
    simp [Finset.union_comm]
  · change (∅ ∪ b.sequent.hyp) ∪ a.sequent.hyp = _
    simp [Finset.union_comm]
  obtain ⟨old,_,_,oldShape,projection⟩ := trans_cross policy da db ha hb fr hg hd hu
  have lastShape : elimination.output.sequent.concl.term = CanonicalTerm.equalityDB ty x z := rfl
  simpa only [encCT,oldShape,lastShape] using projection

end Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleCore
