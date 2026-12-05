import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphIngress
import Mettapedia.Logic.TierZero.Adequacy.HOLLightBinderPublication
import Mettapedia.Languages.HOLLight.PrimitiveTransport

/-! Compare the named and physically scoped translations of the five
BINDER_PUBLICATION conclusions. Both programs use the same receiver-issued
symbol table. Comparing canonical addresses needs no term-tree expansion. -/
namespace NativeTermGraphBinderPublication
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.Logic.TierZero.Adequacy HOLNativeTermGraph

abbrev Emit := StateT Graph Option

private def issue (op : Graph → Option (Graph × Id)) : Emit Id := fun g =>
  (op g).map Prod.swap

private def symbol (c : Const) : Option Id :=
  if Const.same c Const.equality then some 0
  else if Const.same c (.mk (.global "cross_pred") .undefined) then some 1
  else none

mutual
  private def putTy : Ty → Emit Id
    | .var n => issue (fun g => mkType g (.var n))
    | .op k args => do
      let code ← liftM (if TypeOp.same k TypeOp.function then some 0
        else if TypeOp.same k TypeOp.bool then some 1 else none : Option Nat)
      let children ← putTys args
      issue (fun g => mkType g (.op code children))
  termination_by t => sizeOf t

  private def putTys : List Ty → Emit (List Id)
    | [] => pure []
    | a :: as => do
      let x ← putTy a
      return x :: (← putTys as)
  termination_by ts => sizeOf ts
end

private def named : SourceTerm → Emit Id
  | .var n ty => do
    let i ← putTy ty
    issue (fun g => pushNamed g (.var n i))
  | .const c ty => do
    let k ← liftM (symbol c)
    let i ← putTy ty
    issue (fun g => pushNamed g (.const k i))
  | .app f x => do
    let fc ← named f
    let xc ← named x
    issue (fun g => pushNamed g (.app fc xc))
  | .abs n t b => do
    let tc ← putTy t
    let bc ← named b
    issue (fun g => pushNamed g (.abs n tc bc))
termination_by t => sizeOf t

private def owner (stack : List Id) : Id := stack.head?.getD 0

private def canonical (stack : List Id) : DBTerm → Emit Id
  | .free x => do
    let t ← putTy x.ty
    let atom ← issue (fun g => mkFree g x.name t)
    issue (fun g => closedUse g (owner stack) atom)
  | .const c ty => do
    let k ← liftM (symbol c)
    let t ← putTy ty
    let atom ← issue (fun g => mkConst g k t)
    issue (fun g => closedUse g (owner stack) atom)
  | .bound i => do
    let binder ← liftM stack[i]?
    issue (fun g => boundUse g (owner stack) binder)
  | .app f x => do
    let fc ← canonical stack f
    let xc ← canonical stack x
    issue (fun g => appUse g fc xc)
  | .abs ty body => do
    let t ← putTy ty
    let child ← issue (fun g => pushScope g (owner stack) t)
    let b ← canonical (child::stack) body
    issue (fun g => absUse g child b)
termination_by t => sizeOf t

private def sample : Emit (Array Id) := do
  let mut roots := #[]
  for receipt in HOLLightBinderPublication.certificate.1 do
    let term := receipt.conclusion.sequent.concl
    let fromName ← named (PrimitiveTransport.checkedSource term).source
    let fromScope ← canonical [] term.term
    let type ← putTy term.ty
    let g ← get
    let n ← liftM g.named[fromName]?
    let s ← liftM g.uses[fromScope]?
    guard (s.scope == 0 && n.term == s.term && typeOf? g s.term == some type)
    roots := roots.push n.term
  return roots

def run : IO Unit := do
  let some (roots,g) := sample.run {} | throw (IO.userError "the named and scoped roots disagree")
  let some checked := admitSyntax g | throw (IO.userError "submitted syntax did not pass cold admission")
  IO.println s!"BINDER_PUBLICATION roots={roots} types={g.types.size} terms={checked.size} named={g.named.size} binders={g.scopes.size} uses={g.uses.size}"

end NativeTermGraphBinderPublication

def main : IO Unit := NativeTermGraphBinderPublication.run
