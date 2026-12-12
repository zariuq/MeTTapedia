module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceSubst

/-! # Constructing theorem handles directly in the HOL term graph

Primitive instructions carry term or type addresses, and premise addresses
select earlier proof occurrences. Each successful inference constructs its own
conclusion, interns the sequent, and issues one new theorem occurrence. The
grant vector is supplied by the receiver and is never writable by a proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
open Mettapedia.Languages.OpenTheory (Name)
open HOLNativeTermGraph (Id Graph)

abbrev Origin := String × Nat

inductive Primitive where
  | refl (term : Id)
  | trans | mkComb
  | abs (name : Name) (ty : Id)
  | beta (named : Id)
  | assume (term : Id)
  | eqMp | deductAntisym
  | instType (entries : Maplets)
  | inst (entries : Maplets)
  | axiom (grant : Id)
  deriving DecidableEq, Repr

structure SequentNode where
  hypotheses : List Id
  conclusion : Id
  deriving DecidableEq, Repr

structure Occurrence (cause : Type) where
  statement : Id
  grants : List Id
  rule : cause
  parents : List Id
  origin : Origin
  deriving DecidableEq, Repr

abbrev ProofNode := Occurrence Primitive

structure TheoremStore (cause : Type) where
  graph : Graph
  sequents : Array SequentNode := #[]
  proofs : Array (Occurrence cause) := #[]

abbrev State := TheoremStore Primitive

/-- An operation on named source syntax returns both endpoints of the checked
HOL Light trivial redex. The relation between names is observable to BETA. -/
structure BindingOps where
  abstract : Graph → Name → Id → Id → Option (Graph × Id)
  beta : Graph → Id → Option (Graph × Id × Id)

/-- An ephemeral view of a live theorem occurrence, containing numeric IDs only. -/
structure Parts where
  hypotheses : List Id
  conclusion : Id
  grants : List Id
  deriving DecidableEq, Repr

def view {cause : Type} (s : TheoremStore cause) (i : Id) : Option Parts := do
  let p ← s.proofs[i]?
  let stmt ← s.sequents[p.statement]?
  return ⟨stmt.hypotheses,stmt.conclusion,p.grants⟩

def canonicalSet (xs : List Id) : List Id := (xs.mergeSort (· ≤ ·)).eraseDups

def isBoolean (g : Graph) (t : Id) : Bool := Id.run do
  let some ⟨_,ty,0⟩ := g.terms[t]? | return false
  let some (.op k []) := g.types[ty]? | return false
  return k == g.ops.boolOp

def unionParts (p q : Parts) (hypotheses : List Id) (c : Id) : Parts :=
  ⟨hypotheses,c,p.grants ++ q.grants⟩

def binaryParts (p q : Parts) (c : Id) : Parts :=
  unionParts p q (p.hypotheses ++ q.hypotheses) c

def instantiated (types : Bool) (g : Graph) (entries : Maplets) (p : Parts) : Option (Graph × Parts) := do
  let (g', roots) ← substitute types g entries (p.conclusion :: p.hypotheses)
  let c :: hs := roots | none
  return (g',⟨hs,c,p.grants⟩)

/-- The computational path operates on graph addresses throughout. Proof
arity is checked before any theorem is issued. -/
def fireWith (ops : BindingOps) (grantTable : Array Id) (g : Graph) :
    Primitive → List Parts → Option (Graph × Parts)
  | .refl t, [] => do
    let (g',c) ← HOLNativeTermGraph.mkEq g t t
    return (g',⟨[],c,[]⟩)
  | .assume t, [] => do
    guard (isBoolean g t)
    return (g,⟨[t],t,[]⟩)
  | .axiom i, [] => do
    let t ← grantTable[i]?
    guard (isBoolean g t)
    return (g,⟨[],t,[i]⟩)
  | .eqMp, [p,q] => do
    let (left,right) ← HOLNativeTermGraph.destEq? g p.conclusion
    guard (left = q.conclusion)
    return (g,binaryParts p q right)
  | .trans, [p,q] => do
    let (left,mid) ← HOLNativeTermGraph.destEq? g p.conclusion
    let (mid',right) ← HOLNativeTermGraph.destEq? g q.conclusion
    guard (mid = mid')
    let (g',c) ← HOLNativeTermGraph.mkEq g left right
    return (g',binaryParts p q c)
  | .mkComb, [p,q] => do
    let (left,right) ← HOLNativeTermGraph.destEq? g p.conclusion
    let (arg,arg') ← HOLNativeTermGraph.destEq? g q.conclusion
    let (g,l) ← HOLNativeTermGraph.mkApp g left arg
    let (g,r) ← HOLNativeTermGraph.mkApp g right arg'
    let (g,c) ← HOLNativeTermGraph.mkEq g l r
    return (g,binaryParts p q c)
  | .deductAntisym, [p,q] => do
    let (g',c) ← HOLNativeTermGraph.mkEq g p.conclusion q.conclusion
    let hs := p.hypotheses.filter (· != q.conclusion) ++ q.hypotheses.filter (· != p.conclusion)
    return (g',unionParts p q hs c)
  | .abs name ty, [p] => do
    let free := occurrences g name ty
    guard (!p.hypotheses.any (fun h => free[h]?.getD true))
    let (left,right) ← HOLNativeTermGraph.destEq? g p.conclusion
    let (g,l) ← ops.abstract g name ty left
    let (g,r) ← ops.abstract g name ty right
    let (g,c) ← HOLNativeTermGraph.mkEq g l r
    return (g,⟨p.hypotheses,c,p.grants⟩)
  | .beta named, [] => do
    let (g,redex,reduct) ← ops.beta g named
    let (g,c) ← HOLNativeTermGraph.mkEq g redex reduct
    return (g,⟨[],c,[]⟩)
  | .inst es, [p] => instantiated false g es p
  | .instType es, [p] => instantiated true g es p
  | _, _ => none

structure Instruction where
  rule : Primitive
  parents : List Id
  origin : Origin
  deriving DecidableEq, Repr

/-- The receiving kernel attaches its actual authority to each occurrence.
A sequent may be shared while its separate issuances retain ordered parents. -/
@[inline] abbrev publishOccurrence {cause : Type} (s : TheoremStore cause) (g : Graph)
    (p : Parts) (rule : cause) (parents : List Id) (origin : Origin) : TheoremStore cause :=
  let (table,id) := HOLNativeTermGraph.intern s.sequents ⟨canonicalSet p.hypotheses,p.conclusion⟩
  let out := ⟨id,canonicalSet p.grants,rule,parents,origin⟩
  ⟨g,table,s.proofs.push out⟩

def publish (s : State) (g : Graph) (p : Parts) (code : Instruction) : State :=
  publishOccurrence s g p code.rule code.parents code.origin

def stepWith (ops : BindingOps) (grants : Array Id) (s : State) (code : Instruction) : Option State := do
  let inputs ← code.parents.mapM (view s)
  let (g',output) ← fireWith ops grants s.graph code.rule inputs
  return publish s g' output code

/-- Root acceptance compares all observations against the independently
supplied term and grant IDs. A matching sequent alone cannot confer extra grants. -/
def accepts (s : State) (id : Id) (expected : Parts) : Bool :=
  view s id == some ⟨canonicalSet expected.hypotheses,expected.conclusion,canonicalSet expected.grants⟩

def runDAGWith (ops : BindingOps) (grants : Array Id) (s : State) (code : List Instruction) : Option State :=
  code.foldlM (stepWith ops grants) s

structure FlatOp where
  key : Id
  parents : List Id
  origin : Origin
  deriving DecidableEq, Repr

def flatStepWith (ops : BindingOps) (grants : Array Id) (keys : Array Primitive)
    (s : State) (code : FlatOp) : Option State := do
  let op ← keys[code.key]?
  stepWith ops grants s ⟨op,code.parents,code.origin⟩

/-- Nested frames may use a checked child directly as their next premise.
A citation in a fresh frame can reuse any already published occurrence. -/
inductive Command where
  | enter (op : Primitive) (origin : Origin)
  | cite (parent : Id)
  | ret
  deriving DecidableEq, Repr

structure Frame where
  rule : Primitive
  revParents : List Id
  origin : Origin
  deriving DecidableEq, Repr

def frameStepWith (ops : BindingOps) (grants : Array Id) (m : State × List Frame) : Command →
    Option (State × List Frame)
  | .enter op o => some (m.1, ⟨op,[],o⟩ :: m.2)
  | .cite id => do
    let f :: rest := m.2 | none
    guard (id < m.1.proofs.size)
    return (m.1,{f with revParents := id :: f.revParents} :: rest)
  | .ret => do
    let f :: rest := m.2 | none
    let s ← stepWith ops grants m.1 ⟨f.rule,f.revParents.reverse,f.origin⟩
    let id := m.1.proofs.size
    let next := match rest with
      | [] => []
      | parent :: more => {parent with revParents := id :: parent.revParents} :: more
    return (s,next)

def frameBlock (i : Instruction) : List Command := .enter i.rule i.origin :: i.parents.map .cite ++ [.ret]

theorem publish_count (s : State) (g : Graph) (p : Parts) (code : Instruction) :
    (publish s g p code).proofs.size = s.proofs.size+1 := by simp [publish]

theorem step_publishes (ops : BindingOps) (grants : Array Id) {s after : State} {code : Instruction}
    (ran : stepWith ops grants s code = some after) :
    after.proofs.size = s.proofs.size+1 ∧
    ∃ node, after.proofs[s.proofs.size]? = some node ∧
      node.rule = code.rule ∧ node.parents = code.parents ∧ node.origin = code.origin := by
  obtain ⟨inputs,_,more⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨g,out⟩,_,eq⟩ := Option.bind_eq_some_iff.mp more
  cases Option.some.inj eq
  let id := (HOLNativeTermGraph.intern s.sequents ⟨canonicalSet out.hypotheses,out.conclusion⟩).2
  exact ⟨publish_count .., ⟨id,canonicalSet out.grants,code.rule,code.parents,code.origin⟩,
    by simp [publish,id], rfl,rfl,rfl⟩

theorem selected_flat_step (ops : BindingOps) (grants : Array Id) (s : State) (keys : Array Primitive)
    (op : Primitive) (code : FlatOp) (atKey : keys[code.key]? = some op) :
    flatStepWith ops grants keys s code = stepWith ops grants s ⟨op,code.parents,code.origin⟩ := by
  simp [flatStepWith,atKey]

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
