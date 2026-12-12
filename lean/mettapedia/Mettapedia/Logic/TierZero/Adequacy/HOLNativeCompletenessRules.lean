module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessTerms
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceMeaning

/-! # Constructive source-to-native primitive inferences

The roles are read from the receiving vocabulary. A resident operand exposes
the independently typed source term under the empty context as well as its
actual type and node. Rule existence below allocates the result directly.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeTermGraph HOLNativeInference Compiler

structure Roles (v : Vocabulary) (g : Graph) : Prop where
  fn : v.operators.findIdx? (TypeOp.same · TypeOp.function) = some g.ops.fnOp
  boolean : v.operators.findIdx? (TypeOp.same · TypeOp.bool) = some g.ops.boolOp
  equality : v.constants.findIdx? (Const.same · Const.equality) = some g.ops.eqConst

theorem Roles.later {v g h} (r : Roles v g) (e : Extends g h) : Roles v h := by
  obtain ⟨l,m,r⟩ := r
  exact ⟨by simpa [← e.ops] using l,by simpa [← e.ops] using m,by simpa [← e.ops] using r⟩

theorem Roles.of_vocabulary {v : Vocabulary} {ops : Builtins} (found : v.builtins = some ops) :
    Roles v {ops := ops} := by
  obtain ⟨f,rf,rr⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨b,rb,rr⟩ := Option.bind_eq_some_iff.mp rr
  obtain ⟨c,rc,rr⟩ := Option.bind_eq_some_iff.mp rr
  cases Option.some.inj rr
  exact ⟨rf,rb,rc⟩

structure Resident (v : Vocabulary) (g : Graph) (i : Id) (t : CanonicalTerm) where
  typeId : Id
  closed : Closed g i typeId
  typed : TypeAt v g typeId t.ty
  source : Reads v g [] i t.term

def Resident.later {v g h i t} (x : Resident v g i t) (e : Extends g h) : Resident v h i t :=
  ⟨x.typeId,x.closed.later e,x.typed.later e,x.source.later e⟩

theorem emitClosed_complete {v g} {t : CanonicalTerm} (wf : Formed v g.ops [] t.term t.ty)
    (roles : Roles v g) (h : Healthy g) :
    ∃ i out, (emitTerm v [] t.term).run g = some (i,out) ∧ Healthy out ∧ Extends g out ∧
      Nonempty (Resident v out i t) := by
  obtain ⟨i,out,⟨k,d,n⟩,ran,ho,ext,row,ty,need,src⟩ := emitTerm_complete wf roles.fn h rfl .nil
  change n ≤ 0 at need
  cases Nat.eq_zero_of_le_zero need
  exact ⟨i,out,ran,ho,ext,⟨⟨d,⟨k,row⟩,ty,src⟩⟩⟩

private theorem asKey {g : Graph} {i : Id} {row : TermNode} (r : g.terms[i]? = some row) :
    keyAt? g i = some row.key := by simp [keyAt?,r]

private theorem commonType {g : Graph} {i a b : Id} (x : Closed g i a) (y : Closed g i b) : a = b :=
  congrArg TermNode.ty (Option.some.inj (x.row.symm.trans y.row))

private theorem type_bool {v g d} (r : Roles v g) (z : g.types[d]? = some (.op g.ops.boolOp [])) :
    TypeAt v g d Ty.bool := .op r.boolean z .nil

private theorem type_arrow {v g d a b t u} (r : Roles v g) (z : g.types[d]? = some (.op g.ops.fnOp [a,b]))
    (l : TypeAt v g a t) (m : TypeAt v g b u) : TypeAt v g d (Ty.function t u) :=
  .op r.fn z (.cons l (.cons m .nil))

theorem Equation.source {v g i j k} {a b : CanonicalTerm} (roles : Roles v g)
    (q : Equation g i j k) (x : Resident v g i a) (y : Resident v g j b) (same : a.ty = b.ty) :
    Nonempty (Resident v g k (CanonicalTerm.equalityOfSameType a b same)) := by
  have td : TypeAt v g q.ty a.ty := commonType x.closed q.left ▸ x.typed
  have tb := type_bool roles q.boolean
  have tm := type_arrow roles q.middle td tb
  have tq := type_arrow roles q.outer td tm
  exact ⟨⟨q.boolTy,⟨_,q.root⟩,tb,
    .app (asKey q.root) (.app (asKey q.first) (.const roles.equality (asKey q.symbol) tq) x.source) y.source⟩⟩

/-- Synthesize the exact source equality on any two represented operands of the same type. -/
theorem equal_source {v g i j} {a b : CanonicalTerm} (roles : Roles v g) (h : Healthy g)
    (x : Resident v g i a) (y : Resident v g j b) (same : a.ty = b.ty) :
    ∃ out k, mkEq g i j = some (out,k) ∧ Extends g out ∧ Healthy out ∧
      Nonempty (Equation out i j k) ∧ Nonempty (Resident v out k (CanonicalTerm.equalityOfSameType a b same)) := by
  have d : x.typeId = y.typeId := x.typed.unique h.canonical (same.symm ▸ y.typed)
  obtain ⟨w⟩ := equality h x.closed (d.symm ▸ y.closed)
  exact ⟨w.graph,w.id,w.run,w.grows,w.healthy,⟨w.equation⟩,
    w.equation.source (roles.later w.grows) (x.later w.grows) (y.later w.grows) same⟩

/-- End-to-end REFL. The only operands are a source term and its independent
formation derivation; equality, native result, and published occurrence are outputs. -/
theorem refl_complete {v g} {t : CanonicalTerm} (roles : Roles v g) (h : Healthy g)
    (wf : Formed v g.ops [] t.term t.ty) (grants : Array Id) (origin : Origin) :
    let eq := CanonicalTerm.equalityOfSameType t t rfl
    checkRefl t = some (Theorem.emptyResult ∅ eq) ∧
    ∃ i start after k, (emitTerm v [] t.term).run g = some (i,start) ∧
      step grants ⟨start,#[],#[]⟩ ⟨.refl i,[],origin⟩ = some after ∧
      after.proofs.size = 1 ∧ accepts after 0 ⟨[],k,[]⟩ = true ∧
      Nonempty (Resident v after.graph k eq) := by
  dsimp only
  constructor
  · have eq := (CanonicalTerm.mkEquality?_eq_some_iff ..).mpr (CanonicalTerm.equalityOfSameType_semantics t t rfl)
    simp [checkRefl,eq]
  · obtain ⟨i,start,ri,hs,es,⟨r⟩⟩ := emitClosed_complete wf roles h
    obtain ⟨out,k,run,_,_,_,outR⟩ := equal_source (roles.later es) hs r r rfl
    let s : State := ⟨start,#[],#[]⟩
    let c : Instruction := ⟨.refl i,[],origin⟩
    let after := publish s out ⟨[],k,[]⟩ c
    exact ⟨i,start,after,k,ri,by simp [step,stepWith,fireWith,run,after,s,c],
      by simp [after,s,publish],by simp [accepts,view,after,publish,s,intern,internBy,canonicalSet],outR⟩

theorem Resident.isBoolean {v g i} {t : CanonicalTerm} (roles : Roles v g) (r : Resident v g i t)
    (ok : t.IsBool) : isBoolean g i = true := by
  have b : TypeAt v g r.typeId Ty.bool := ok ▸ r.typed
  cases b with | op find rt args =>
    cases args
    have eq := Option.some.inj (find.symm.trans roles.boolean)
    simp [HOLNativeInference.isBoolean,r.closed.row,rt,eq]

/-- End-to-end ASSUME preserves the very same operand as conclusion and sole hypothesis. -/
theorem assume_complete {v g} {t : CanonicalTerm} (roles : Roles v g) (h : Healthy g)
    (wf : Formed v g.ops [] t.term t.ty) (ok : t.IsBool) (grants : Array Id) (origin : Origin) :
    checkAssume t = some (Theorem.emptyResult {t} t) ∧
    ∃ i start after, (emitTerm v [] t.term).run g = some (i,start) ∧
      step grants ⟨start,#[],#[]⟩ ⟨.assume i,[],origin⟩ = some after ∧
      after.proofs.size = 1 ∧ accepts after 0 ⟨[i],i,[]⟩ = true ∧ Nonempty (Resident v after.graph i t) := by
  refine ⟨by simp [checkAssume,(CanonicalTerm.isBoolB_eq_true_iff t).mpr ok],?_⟩
  obtain ⟨i,start,ri,_,es,⟨r⟩⟩ := emitClosed_complete wf roles h
  have boolean := r.isBoolean (roles.later es) ok
  let s : State := ⟨start,#[],#[]⟩
  let c : Instruction := ⟨.assume i,[],origin⟩
  let after := publish s start ⟨[i],i,[]⟩ c
  exact ⟨i,start,after,ri,by simp [step,stepWith,fireWith,boolean,after,s,c],
    by simp [after,s,publish],by simp [accepts,view,after,publish,s,intern,internBy,canonicalSet],⟨r⟩⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
