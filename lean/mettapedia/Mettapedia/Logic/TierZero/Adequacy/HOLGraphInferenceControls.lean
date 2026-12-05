import Mettapedia.Logic.TierZero.Adequacy.HOLGraphInference

/-! Addressed proof fixtures over the real scope-indexed HOL syntax arena. -/
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLGraphInference.Controls
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight

private structure Builder where
  atoms : Array HOLSyntaxArena.Row := #[]
  tables : Array TableRow := #[]
  nodes : Array Node := #[]
  named : Nat := 0
  seqs : Nat := 0
  assertions : Nat := 0

private abbrev Build := StateM Builder

private def atom (head : HOLSyntaxArena.Head) (refs : List Nat := []) : Build Nat :=
  modifyGet fun b => (b.atoms.size, {b with atoms := b.atoms.push ⟨head,refs⟩})

private def named (r : NamedRow) : Build Nat :=
  modifyGet fun b => (b.named, {b with named := b.named+1, tables := b.tables.push (.named r)})

private def seq (hyps : List Nat) (c : Nat) : Build Nat :=
  modifyGet fun b => (b.seqs, {b with seqs := b.seqs+1, tables := b.tables.push (.sequent ⟨hyps,c⟩)})

private def assertion (s : Nat) (deps : List Nat := []) : Build Nat :=
  modifyGet fun b => (b.assertions,
    {b with assertions := b.assertions+1, tables := b.tables.push (.theoremRow ⟨s,deps⟩)})

private def infer (op : Op) (result : Nat) : Build Nat :=
  modifyGet fun b => (b.nodes.size, {b with nodes := b.nodes.push ⟨op,result,("hol.graph",b.nodes.size)⟩})

private structure Vocabulary where
  scope : Nat
  bool : Nat
  arrow : Nat
  equality : Nat

private def eqn (v : Vocabulary) (ty lhs rhs : Nat) : Build Nat := do
  let tail ← atom .tyApp [v.arrow,ty,v.bool]
  let schema ← atom .tyApp [v.arrow,ty,tail]
  let eq ← atom .constant [v.scope,v.equality,schema]
  let left ← atom .app [eq,lhs]
  atom .app [left,rhs]

inductive Change where
  | none | reverseParents | wrongSupport | forgedHyp | duplicateHyp | danglingResult | nonvariableKey
  | alphaBeta | badShadow | reverseTypeMap | forwardProof | openAssumption | extraAxiom | nonBoolSupport
  deriving DecidableEq, Repr

private def fixture (change : Change) : Build (Nat × Nat) := do
  let root ← atom .rootScope
  let boolTy ← atom .tyApp [← atom (.opSymbol (.mk (.global "bool") .undefined))]
  let v : Vocabulary := ⟨root,boolTy, ← atom (.opSymbol TypeOp.function), ← atom (.constSymbol Const.equality)⟩
  let a ← atom (.tyVar (.global "A"))
  let p ← atom (.free (.global "p")) [root,boolTy]
  let q ← atom (.free (.global "q")) [root,boolTy]
  let x ← atom (.free (.global "x")) [root,a]
  let xBool ← atom (.free (.global "x")) [root,boolTy]
  let namedP ← named (.var (.global "p") boolTy)
  let namedQ ← named (.var (.global "q") boolTy)
  let namedX ← named (.var (.global "x") a)
  let namedId ← named (.abs (.global "p") boolTy namedP)
  let renamedId ← named (.abs (.global "q") boolTy namedQ)
  let namedRedex ← named (.app (if change = .alphaBeta then renamedId else namedId) namedP)
  let aRefl ← assertion (← seq [] (← eqn v a x x))
  let p0 ← infer (.refl x) aRefl
  let boolRefl ← assertion (← seq [] (← eqn v boolTy xBool xBool))
  let tm := if change = .reverseTypeMap then [(a,a),(boolTy,a)] else [(a,boolTy),(boolTy,a),(a,a)]
  let _ ← infer (.instType tm p0) boolRefl
  let sameP ← atom (.free (.global "p")) [root,boolTy]
  let ps ← seq (if change = .duplicateHyp then [p,sameP] else [p]) p
  let assP ← assertion ps
  let gP ← infer (.assume p) assP
  let assQ ← assertion (← seq (if change = .forgedHyp then [] else [q]) q)
  let tmap := if change = .nonvariableKey then [(namedQ,namedId)] else
    if change = .badShadow then [(namedQ,namedP),(namedX,namedP)] else [(namedQ,namedP),(namedP,namedP)]
  let gQ ← infer (.inst tmap gP) assQ
  let pRefl ← assertion (← seq [] (← eqn v boolTy p p))
  let gRefl ← infer (.refl p) pRefl
  let gTrans ← infer (.trans gRefl gRefl) pRefl
  let _ ← infer (if change = .reverseParents then .eqMp gP gTrans else .eqMp gTrans gP) assP
  let pq ← assertion (← seq [p,q] (← eqn v boolTy p q))
  let _ ← infer (.deductAntisym gP gQ) pq
  let fnType ← atom .tyApp [v.arrow,boolTy,boolTy]
  let fn ← atom (.free (.global "F")) [root,fnType]
  let fg ← infer (.refl fn) (← assertion (← seq [] (← eqn v fnType fn fn)))
  let fp ← atom .app [fn,p]
  let _ ← infer (.mkComb fg gRefl) (← assertion (← seq [] (← eqn v boolTy fp fp)))
  let binder ← atom .binder [root,boolTy]
  let localVar ← atom (.bound binder) [binder]
  let idTerm ← atom .abs [binder,localVar]
  let _ ← infer (.abs (.global "p") boolTy gRefl) (← assertion (← seq [] (← eqn v fnType idTerm idTerm)))
  let betaEq ← assertion (← seq [] (← eqn v boolTy (← atom .app [idTerm,p]) p))
  let k ← infer (.beta namedRedex) betaEq
  if change = .forwardProof then
    let _ ← infer (.trans 999 999) pRefl
  if change = .openAssumption then
    let _ ← infer (.assume localVar) assP
  if change = .extraAxiom || change = .wrongSupport then
    let ax ← seq [] p
    let _ ← infer (.axiom ax) (← assertion ax (if change = .wrongSupport then [] else [ax]))
  if change = .nonBoolSupport then
    let bad ← seq [] x
    let _ ← assertion ps [bad]
  return (k,if change = .danglingResult then 999 else betaEq)

def exampleGraph (c : Change) : List HOLSyntaxArena.Row × Certificate :=
  let (pair, b) := (fixture c).run {}
  (b.atoms.toList, ⟨b.tables.toList,b.nodes.toList,pair.1,pair.2⟩)

def verify (policy : AxiomPolicy) [DecidablePred policy] (c : Change) : Bool :=
  let (rows,g) := exampleGraph c
  (HOLSyntaxArena.replay rows).any (fun cache => check policy cache g)

private abbrev allow : AxiomPolicy := fun _ => True

set_option maxHeartbeats 1500000 in
theorem all_primitives : verify emptyAxiomPolicy .none = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem explicit_axiom : verify allow .extraAxiom = true ∧ verify emptyAxiomPolicy .extraAxiom = false ∧
    verify allow .wrongSupport = false ∧ verify allow .nonBoolSupport = false := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem order_identity_and_scope :
    ([.reverseParents, .forgedHyp, .duplicateHyp, .danglingResult, .forwardProof, .openAssumption] : List Change).all
      (fun c => !verify emptyAxiomPolicy c) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem source_sensitive_requests :
    ([.nonvariableKey, .alphaBeta, .badShadow, .reverseTypeMap] : List Change).all
      (fun c => !verify emptyAxiomPolicy c) = true := by decide +kernel

end Mettapedia.Logic.TierZero.Adequacy.HOLGraphInference.Controls
