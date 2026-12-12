module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceMeaning

/-! Inspect the designated typed equality spine in the native graph and
transport the actual addresses to the independent HOL equality destructor. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph

structure EqualitySpine (g : Graph) (root l r : Id) where
  half : Id
  head : Id
  dom : Id
  mid : Id
  outer : Id
  boolean : Id
  pairKey : keyAt? g root = some (.app half r)
  leftKey : keyAt? g half = some (.app head l)
  eqKey : keyAt? g head = some (.const g.ops.eqConst outer)
  eqType : g.types[outer]? = some (.op g.ops.fnOp [dom,mid])
  middleType : g.types[mid]? = some (.op g.ops.fnOp [dom,boolean])
  resultType : g.types[boolean]? = some (.op g.ops.boolOp [])
  leftType : typeOf? g l = some dom
  rightType : typeOf? g r = some dom
  leftClosed : closedB g l = true
  rightClosed : closedB g r = true

theorem equality_spine {g : Graph} {root l r : Id} (ok : destEq? g root = some (l,r)) :
    Nonempty (EqualitySpine g root l r) := by
  unfold destEq? at ok
  obtain ⟨parent,rParent,start⟩ := Option.bind_eq_some_iff.mp ok
  cases parentKey : parent.key <;> simp only [parentKey] at start <;> try contradiction
  rename_i half right
  obtain ⟨hnode,rHalf,second⟩ := Option.bind_eq_some_iff.mp start
  cases halfKey : hnode.key <;> simp only [halfKey] at second <;> try contradiction
  rename_i head left
  obtain ⟨cnode,rConst,third⟩ := Option.bind_eq_some_iff.mp second
  cases constKey : cnode.key <;> simp only [constKey] at third <;> try contradiction
  rename_i symbol outer
  obtain ⟨key,rOuter,more1⟩ := Option.bind_eq_some_iff.mp third
  split at more1 <;> try contradiction
  rename_i fn dom mid
  obtain ⟨key2,rMid,more2⟩ := Option.bind_eq_some_iff.mp more1
  split at more2 <;> try contradiction
  rename_i fn' dom' boolean
  obtain ⟨key3,rBool,more3⟩ := Option.bind_eq_some_iff.mp more2
  split at more3 <;> try contradiction
  rename_i bool
  obtain ⟨ln,rl,more4⟩ := Option.bind_eq_some_iff.mp more3
  obtain ⟨rn,rr,more5⟩ := Option.bind_eq_some_iff.mp more4
  obtain ⟨_,guards,more6⟩ := Option.bind_eq_some_iff.mp more5
  obtain ⟨_,types,more7⟩ := Option.bind_eq_some_iff.mp more6
  obtain ⟨_,closed,ends⟩ := Option.bind_eq_some_iff.mp more7
  cases Option.some.inj ends
  have ⟨sEq,fEq,fEq',bEq⟩ : symbol = g.ops.eqConst ∧ fn = g.ops.fnOp ∧ fn' = fn ∧ bool = g.ops.boolOp := by
    simpa [guard] using congrArg Option.isSome guards
  have ⟨_,_,_,lt,rt,dd⟩ : cnode.ty = outer ∧ hnode.ty = mid ∧ parent.ty = boolean ∧
      ln.ty = dom ∧ rn.ty = dom ∧ dom' = dom := by simpa [guard] using congrArg Option.isSome types
  have ⟨lc,rc⟩ : ln.need = 0 ∧ rn.need = 0 := by simpa [guard] using congrArg Option.isSome closed
  exact ⟨⟨half,head,dom,mid,outer,boolean,
    by simp [keyAt?,rParent,parentKey], by simp [keyAt?,rHalf,halfKey], by simp [keyAt?,rConst,constKey,sEq],
    by simpa [fEq] using rOuter, by simpa [fEq',fEq,dd] using rMid, by simpa [bEq] using rBool,
    by simp [typeOf?,rl,lt], by simp [typeOf?,rr,rt], by simp [closedB,rl,lc], by simp [closedB,rr,rc]⟩⟩

theorem destEq_refines {w : Symbols} {g : Graph} (types : DecodesTypes w g) {root l r : Id}
    {whole x y : CanonicalTerm} (actual : HasTerm w g root whole) (left : Operand w g l x)
    (right : Operand w g r y) (native : destEq? g root = some (l,r)) :
    whole.destEquality? = some (x,y) := by
  obtain ⟨s⟩ := equality_spine native
  have lx := left.metadata s.leftType
  have rx := right.metadata s.rightType
  have bty : w.type s.boolean = Ty.bool := by
    simpa [types.boolName,Ty.bool] using types.applyOp _ _ _ s.resultType
  have mid : w.type s.mid = Ty.function x.ty Ty.bool := by
    simpa [types.fnName,lx,bty,Ty.function] using types.applyOp _ _ _ s.middleType
  have annotation : w.type s.outer = Ty.equality x.ty := by
    simpa [types.fnName,lx,mid,Ty.equality,Ty.function] using types.applyOp _ _ _ s.eqType
  have head : TermAt w.type w.constant g s.head (.const Const.equality (Ty.equality x.ty)) := by
    have read := TermAt.const (τ := w.type) (κ := w.constant) s.eqKey
    simpa [types.equality,annotation] using read
  have shape : TermAt w.type w.constant g root (CanonicalTerm.equalityDB x.ty x.term y.term) :=
    .app s.pairKey (.app s.leftKey head left.term) right.term
  exact (CanonicalTerm.destEquality?_eq_some_iff ..).mpr ⟨lx.symm.trans rx, actual.unique shape⟩

private theorem represents_binary {w : Symbols} {g : Graph} {grants : Array Id} {p q : Parts} {a b : Theorem}
    {id : Id} {c : CanonicalTerm} (left : Represents w g grants p a) (right : Represents w g grants q b)
    (result : HasTerm w g id c) :
    Represents w g grants (binaryParts p q id) (Theorem.unionResult a b (a.sequent.hyp ∪ b.sequent.hyp) c) := by
  refine ⟨result,?_,?_⟩
  · intro x
    simp only [binaryParts,unionParts,Theorem.unionResult,Finset.mem_union,left.hypotheses,right.hypotheses,
      List.mem_append,or_and_right,exists_or]
  · intro x
    simp only [binaryParts,unionParts,Theorem.unionResult,Finset.mem_union,left.support,right.support,
      List.mem_append,or_and_right,exists_or]

/-- Every closed issued term in the modeled graph has a typed, source-canonical
meaning. This is a term-store invariant, independent of proof evidence. -/
def ClosedOperands (w : Symbols) (g : Graph) : Prop :=
  ∀ i, closedB g i = true → ∃ t, Operand w g i t

theorem eqMp_refines {w : Symbols} {g out : Graph} (types : DecodesTypes w g) (terms : ClosedOperands w g)
    (ops : BindingOps) (allowed : Array Id) {p q result : Parts} {a b : Theorem}
    (left : Represents w g allowed p a) (right : Represents w g allowed q b)
    (ran : fireWith ops allowed g .eqMp [p,q] = some (out,result)) :
    ∃ th, checkEqMp a b = some th ∧ Represents w out allowed result th := by
  obtain ⟨⟨l,r⟩,eqg,next⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,guardEq,shape⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨spine⟩ := equality_spine eqg
  obtain ⟨x,lx⟩ := terms l spine.leftClosed
  obtain ⟨y,ry⟩ := terms r spine.rightClosed
  have eq := destEq_refines types left.conclusion lx ry eqg
  have address : l = q.conclusion := by simpa [guard] using congrArg Option.isSome guardEq
  have same := term_unique (address ▸ lx.term) right.conclusion
  cases Option.some.inj shape
  exact ⟨_,by simp [checkEqMp,eq,same],represents_binary left right ry.term⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
