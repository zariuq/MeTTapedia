module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInstTypeLicensing

/-! Positive and refusal controls for native schema matching and generated
constant occurrences under simultaneous type instantiation. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeMatchInstanceControls
open Mettapedia.Languages.OpenTheory HOLNativeTermGraph HOLNativeSignature HOLNativeInference

/-- Two parameters, a repeated operator subtree, and another equal-arity
operator exercise independent conditions of the actual native matcher. -/
def sharedSchema : Bool := (do
  let (g,a) ← mkType {} (.var (.global "A"))
  let (g,b) ← mkType g (.var (.global "B"))
  let (g,boolean) := boolTy g
  let (g,f) ← mkArrow g boolean boolean
  let (g,p) ← mkArrow g a b
  let (g,q) ← mkArrow g boolean f
  let (g,schema) ← mkType g (.op 2 [p,a,p])
  let (g,actual) ← mkType g (.op 2 [q,boolean,q])
  let (g,repeated) ← mkType g (.op 2 [q,boolean,f])
  let (g,wrongParameter) ← mkType g (.op 2 [q,f,q])
  let (g,otherOp) ← mkType g (.op 3 [q,boolean,q])
  let (g,wrongArity) ← mkType g (.op 2 [q,boolean])
  let proof ← matchType g schema actual
  return proof.target schema == some actual && proof.target p == some q &&
    proof.bindings.lookup (Name.global "A") == some boolean && proof.bindings.lookup (Name.global "B") == some f &&
    (matchType g schema repeated).isNone && (matchType g schema wrongParameter).isNone &&
    (matchType g schema otherOp).isNone && (matchType g schema wrongArity).isNone &&
    (matchType g schema g.types.size).isNone).getD false

/-- The returned root is an application. Its internal polymorphic function
acquires a fresh type and remains licensed by its original declaration. -/
def instantiatedConstant : Bool := (do
  let (g,a) ← mkType {} (.var (.global "A"))
  let (g,b) ← mkType g (.var (.global "B"))
  let (g,boolean) := boolTy g
  let (g,schema) ← mkArrow g a a
  let (g,occurrence) ← mkArrow g b b
  let (g,fn) ← mkConst g 1 occurrence
  let (g,x) ← mkFree g (.global "x") b
  let (g,root) ← mkApp g fn x
  let (g,eqInner) ← mkArrow g a boolean
  let (g,eqSchema) ← mkArrow g a eqInner
  let reg : Registry := ⟨#[2,0],#[eqSchema,schema]⟩
  let pos := g.types.all (typeLicensed reg) && g.terms.all (termLicensed reg g)
  let (out,[result]) ← TypeInstantiation.substituteTypes g [(boolean,b)] [root] | none
  let some ⟨.app copied _,outTy,0⟩ := out.terms[result]? | none
  let some ⟨.const 1 instanceTy,_,0⟩ := out.terms[copied]? | none
  let (bad,wrong) ← mkArrow g b boolean
  let (bad,forged) ← mkConst bad 1 wrong
  let badRow ← bad.terms[forged]?
  return pos && out.terms.size > g.terms.size && copied >= g.terms.size && outTy == boolean &&
    out.types[instanceTy]? == some (TyKey.op out.ops.fnOp [boolean,boolean]) &&
    out.types.all (typeLicensed reg) && out.terms.all (termLicensed reg out) &&
    (matchType out schema instanceTy).isSome && !termLicensed reg bad badRow).getD false

#guard sharedSchema
#guard instantiatedConstant

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeMatchInstanceControls
