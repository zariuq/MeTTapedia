module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphOperations
public import Mettapedia.Languages.HOLLight.Rules

/-! # Mathematical observations of constructed HOL theorem handles

Only this specification layer uses canonical tree terms. It ties primitive
type and constant tokens to a receiving signature and interprets the actual
term graph rows via `TermAt`. Native inference imports no definitions here.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph

structure Symbols where
  operator : Id → TypeOp
  constant : Id → Const
  type : Id → Ty

/-- Type interpretation is fixed by the graph's actual type keys and by
the receiving signature's identities for Boolean, function and equality. -/
structure DecodesTypes (w : Symbols) (g : Graph) : Prop where
  boolName : w.operator g.ops.boolOp = TypeOp.bool
  onlyBool : ∀ i, w.operator i = TypeOp.bool → i = g.ops.boolOp
  fnName : w.operator g.ops.fnOp = TypeOp.function
  equality : w.constant g.ops.eqConst = Const.equality
  varType : ∀ i n, g.types[i]? = some (.var n) → w.type i = .var n
  applyOp : ∀ i op ks, g.types[i]? = some (.op op ks) → w.type i = .op (w.operator op) (ks.map w.type)

abbrev HasTerm (w : Symbols) (g : Graph) (i : Id) (t : CanonicalTerm) :=
  TermAt w.type w.constant g i t.term

/-- A closed typed graph operand. In particular its cached type is an
existing type handle denoting the independently checked canonical type. -/
structure Operand (w : Symbols) (g : Graph) (i : Id) (t : CanonicalTerm) : Prop where
  term : HasTerm w g i t
  closed : closedB g i = true
  typed : ∃ n k, g.terms[i]? = some n ∧ g.types[n.ty]? = some k ∧ w.type n.ty = t.ty

theorem term_unique {w : Symbols} {g : Graph} {i : Id} {x y : CanonicalTerm}
    (a : HasTerm w g i x) (b : HasTerm w g i y) : x = y := CanonicalTerm.ext_term (a.unique b)

theorem bool_iff {w : Symbols} {g : Graph} (types : DecodesTypes w g) {i : Id} {t : CanonicalTerm}
    (rep : Operand w g i t) : isBoolean g i = true ↔ t.IsBool := by
  obtain ⟨node,k,atNode,atType,ty⟩ := rep.typed
  have closed : node.need = 0 := by simpa [closedB,atNode] using rep.closed
  obtain ⟨nodeKey,nodeTy,nodeNeed⟩ := node
  dsimp only at closed ty atType
  subst nodeNeed
  cases h : k with
  | var n =>
    subst k
    simp [isBoolean, atNode, atType, CanonicalTerm.IsBool, ← ty, types.varType _ _ atType, Ty.bool]
  | op op args =>
    subst k
    have read := types.applyOp _ _ _ atType
    cases args with
    | nil =>
      simp only [isBoolean,atNode,atType,Id.run,pure,CanonicalTerm.IsBool,← ty,read,
        List.map_nil,Ty.bool,Ty.op.injEq,and_true]
      constructor
      · intro same
        have h : op = g.ops.boolOp := by simpa using same
        simpa [h] using types.boolName
      · intro eq
        exact decide_eq_true (types.onlyBool op eq)
    | cons a rest =>
      simp [isBoolean, atNode, atType, CanonicalTerm.IsBool, ← ty, read, Ty.bool]

/-- An empty hypothesis list and the external grant's selected closed
proposition together denote one primitive axiom sequent. -/
def GrantAt (w : Symbols) (g : Graph) (allowed : Array Id) (i : Id) (s : Sequent) : Prop :=
  s.hyp = ∅ ∧ ∃ t, allowed[i]? = some t ∧ HasTerm w g t s.concl

structure Represents (w : Symbols) (g : Graph) (allowed : Array Id) (p : Parts) (th : Theorem) : Prop where
  conclusion : HasTerm w g p.conclusion th.sequent.concl
  hypotheses : ∀ x, x ∈ th.sequent.hyp ↔ ∃ i ∈ p.hypotheses, HasTerm w g i x
  support : ∀ x, x ∈ th.axioms ↔ ∃ i ∈ p.grants, GrantAt w g allowed i x

theorem assume_refines {w : Symbols} {g : Graph} (types : DecodesTypes w g) {i : Id} {t : CanonicalTerm}
    (rep : Operand w g i t) (ops : BindingOps) (allowed : Array Id) :
    (fireWith ops allowed g (.assume i) []).isSome = (checkAssume t).isSome ∧
    ∀ g' p out, fireWith ops allowed g (.assume i) [] = some (g',p) →
      checkAssume t = some out → Represents w g' allowed p out := by
  by_cases boolean : t.IsBool
  · have yes := (bool_iff types rep).mpr boolean
    have h := (CanonicalTerm.isBoolB_eq_true_iff t).mpr boolean
    have native : fireWith ops allowed g (.assume i) [] = some (g,⟨[i],i,[]⟩) := by simp [fireWith,yes]
    have source : checkAssume t = some (Theorem.emptyResult {t} t) := by simp [checkAssume,h]
    rw [native,source]
    refine ⟨rfl,?_⟩
    rintro g' p out eq e
    cases Option.some.inj eq; cases Option.some.inj e
    refine ⟨rep.term, ?_, ?_⟩
    · intro x
      simp only [Theorem.emptyResult, Finset.mem_singleton, List.mem_singleton, exists_eq_left]
      exact ⟨fun h => h ▸ rep.term, fun h => term_unique h rep.term⟩
    · simp [Theorem.emptyResult]
  · have no : isBoolean g i = false := Bool.eq_false_iff.mpr (fun h => boolean ((bool_iff types rep).mp h))
    have no' : t.isBoolB = false := Bool.eq_false_iff.mpr (fun h => boolean ((CanonicalTerm.isBoolB_eq_true_iff _).mp h))
    simp [fireWith,no,checkAssume,no']

theorem Operand.metadata {w : Symbols} {g : Graph} {i ty : Id} {t : CanonicalTerm}
    (rep : Operand w g i t) (read : typeOf? g i = some ty) : w.type ty = t.ty := by
  obtain ⟨n,k,r,_,e⟩ := rep.typed
  have eq : n.ty = ty := by simpa [typeOf?,r] using read
  simpa [← eq] using e

theorem eq_result {w : Symbols} {g out : Graph} {l r result : Id} {x y : CanonicalTerm}
    (ran : mkEq g l r = some (out,result)) (types : DecodesTypes w out)
    (left : Operand w g l x) (right : Operand w g r y) :
    Extends g out ∧ ∃ c, HasTerm w out result c ∧ x.mkEquality? y = some c := by
  unfold mkEq at ran
  obtain ⟨ty,ls,phaseRight⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨ty',rs,phaseCheck⟩ := Option.bind_eq_some_iff.mp phaseRight
  obtain ⟨_,same,phaseBool⟩ := Option.bind_eq_some_iff.mp phaseCheck
  have eqt : ty' = ty := by simpa [guard] using congrArg Option.isSome same
  subst ty'
  have lx := left.metadata ls
  have rx := right.metadata rs
  let gb := (boolTy g).1
  let b := (boolTy g).2
  have extB : Extends g gb := putType_extends g _
  have boolRow : gb.types[b]? = some (.op g.ops.boolOp []) := putType_read g _
  rw [show boolTy g = (gb,b) from rfl] at phaseBool
  obtain ⟨⟨g1,f⟩,arrow,phaseHeadTy⟩ := Option.bind_eq_some_iff.mp phaseBool
  obtain ⟨⟨g2,ft⟩,headTy,phaseConst⟩ := Option.bind_eq_some_iff.mp phaseHeadTy
  obtain ⟨⟨g3,e⟩,head,phaseApp⟩ := Option.bind_eq_some_iff.mp phaseConst
  obtain ⟨⟨g4,h⟩,part,whole⟩ := Option.bind_eq_some_iff.mp phaseApp
  have extF : Extends gb g1 := mkType_extends arrow
  have extFT := mkType_extends headTy
  obtain ⟨extC,keyC⟩ := mkConst_result head
  obtain ⟨extL,keyL⟩ := mkApp_result part
  obtain ⟨extR,keyR⟩ := mkApp_result whole
  have laterC := extL.trans extR
  have laterFT := extC.trans laterC
  have laterF := extFT.trans laterFT
  have laterB := extF.trans laterF
  have all := extB.trans laterB
  have bty : w.type b = Ty.bool := by
    have e := types.applyOp _ _ _ (laterB.types boolRow)
    simpa [all.ops,types.boolName,Ty.bool] using e
  have fty : w.type f = Ty.function x.ty Ty.bool := by
    have e := types.applyOp _ _ _ (laterF.types (mkType_result arrow))
    change w.type f = Ty.op (w.operator gb.ops.fnOp) [w.type ty,w.type b] at e
    simpa [laterB.ops,types.fnName,lx,bty,Ty.function] using e
  have headEq : w.type ft = Ty.equality x.ty := by
    have e := types.applyOp _ _ _ (laterFT.types (mkType_result headTy))
    simpa [laterF.ops,types.fnName,lx,fty,Ty.equality,Ty.function] using e
  have actual : TermAt w.type w.constant out e (.const Const.equality (Ty.equality x.ty)) := by
    have raw := TermAt.const (τ := w.type) (κ := w.constant) (laterC.key keyC)
    simpa [laterFT.ops,types.equality,headEq] using raw
  have sameType := lx.symm.trans rx
  let c := CanonicalTerm.equalityOfSameType x y sameType
  have physical : HasTerm w out result c :=
    .app keyR (.app (extR.key keyL) actual (left.term.later all)) (right.term.later all)
  refine ⟨all,c,physical,(CanonicalTerm.mkEquality?_eq_some_iff ..).mpr ?_⟩
  exact CanonicalTerm.equalityOfSameType_semantics x y sameType

theorem unequal_types_refused {w : Symbols} {g : Graph} {i j : Id} {a b : CanonicalTerm}
    (l : Operand w g i a) (r : Operand w g j b) (different : a.ty ≠ b.ty) :
    mkEq g i j = none ∧ a.mkEquality? b = none := by
  obtain ⟨na,_,ia,_,ta⟩ := l.typed
  obtain ⟨nb,_,ib,_,tb⟩ := r.typed
  have ne : nb.ty ≠ na.ty := fun same => different (ta.symm.trans ((congrArg w.type same.symm).trans tb))
  constructor
  · simp [mkEq,typeOf?,ia,ib,ne]
  · simp [CanonicalTerm.mkEquality?, different]

theorem refl_refines {w : Symbols} {g out : Graph} {i : Id} {t : CanonicalTerm}
    (ops : BindingOps) (allowed : Array Id) (operand : Operand w g i t)
    {p : Parts} (ran : fireWith ops allowed g (.refl i) [] = some (out,p)) (types : DecodesTypes w out) :
    Extends g out ∧ ∃ th, checkRefl t = some th ∧ Represents w out allowed p th := by
  obtain ⟨⟨g',c⟩,made,shape⟩ := Option.bind_eq_some_iff.mp ran
  cases Option.some.inj shape
  obtain ⟨ext,d,denotes,h⟩ := eq_result made types operand operand
  exact ⟨ext, Theorem.emptyResult ∅ d, by simp [checkRefl,h],
    denotes, by simp [Theorem.emptyResult], by simp [Theorem.emptyResult]⟩

private theorem pushView (s : State) (g : Graph) (p : Parts) (code : Instruction) :
    view (publish s g p code) s.proofs.size =
      some ⟨canonicalSet p.hypotheses,p.conclusion,canonicalSet p.grants⟩ := by
  let stmt : SequentNode := ⟨canonicalSet p.hypotheses,p.conclusion⟩
  have lookup : (intern s.sequents stmt).1[(intern s.sequents stmt).2]? = some stmt := by
    simpa [intern] using internBy_key id s.sequents stmt
  dsimp [stmt] at lookup
  simp [view,publish,lookup]

@[simp] theorem canonicalSet_mem (i : Id) (xs : List Id) : i ∈ canonicalSet xs ↔ i ∈ xs := by
  simp [canonicalSet]

theorem publish_represents {w : Symbols} {s : State} {g : Graph} {allowed : Array Id} {p : Parts}
    {out : Theorem} (code : Instruction) (result : Represents w g allowed p out) :
    ∃ row, view (publish s g p code) s.proofs.size = some row ∧ Represents w g allowed row out := by
  refine ⟨_,pushView s g p code,result.conclusion,?_,?_⟩
  · intro x; simpa using result.hypotheses x
  · intro x; simpa using result.support x

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
