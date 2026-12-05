import Mettapedia.Languages.Megalodon.ComparisonReceipt

/-! # Explaining a comparison by its recorded primitive equations

The finite universe consists of the endpoints, the ground contractions
reported by the native rules, and their term subexpressions. Union by size
retains a proof forest. Constructors with equivalent children can join the
same class. Expanding the resulting forest path gives directed primitive
firings at explicit positions, including repeated uses of a shared fact.
The proof kernel independently replays the result.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.Explanation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open ConversionEvidence (MegRule MegDir MegPos)

structure Event where
  rule : MegRule
  source : Pattern
  target : Pattern
  deriving DecidableEq, Repr

structure Use where
  event : Event
  backwards : Bool
  position : MegPos
  deriving DecidableEq, Repr

/-- Fixed type fields and binder annotations are part of a constructor's
identity. The children listed here are exactly the positions of `fireAt`. -/
inductive Shape where
  | leaf (t : Pattern)
  | app | typeApp (tp : Pattern) | lam (tp : Pattern) (name : Option String)
  | typeLam (name : Option String) | imp | all (tp : Pattern) (name : Option String) | typeAll (name : Option String)
  deriving DecidableEq

def parts : Pattern → Shape × List Pattern
  | .apply "App" [f,a] => (.app,[f,a])
  | .apply "TypeApp" [f,a] => (.typeApp a,[f])
  | .apply "Lam" [a,.lambda d b] => (.lam a d,[b])
  | .apply "TypeLam" [.lambda d b] => (.typeLam d,[b])
  | .apply "Imp" [p,q] => (.imp,[p,q])
  | .apply "All" [a,.lambda d b] => (.all a d,[b])
  | .apply "TypeAll" [.lambda d b] => (.typeAll d,[b])
  | t => (.leaf t,[])

def shapeDirs : Shape → List MegDir
  | .app => [.appL,.appR] | .typeApp _ => [.typeApp] | .lam .. => [.lam]
  | .typeLam _ => [.typeLam] | .imp => [.impL,.impR] | .all .. => [.all]
  | .typeAll _ => [.typeAll] | .leaf _ => []

def rebuild : Shape → List Pattern → Option Pattern
  | .app,[f,a] => some (.apply "App" [f,a])
  | .typeApp a,[f] => some (.apply "TypeApp" [f,a])
  | .lam a d,[b] => some (.apply "Lam" [a,.lambda d b])
  | .typeLam d,[b] => some (.apply "TypeLam" [.lambda d b])
  | .imp,[p,q] => some (.apply "Imp" [p,q])
  | .all a d,[b] => some (.apply "All" [a,.lambda d b])
  | .typeAll d,[b] => some (.apply "TypeAll" [.lambda d b])
  | .leaf p,[] => some p
  | _,_ => none

/-- Replace only the named occurrence and check its old content. -/
def replaceAt (old new : Pattern) : MegPos → Pattern → Option Pattern
  | [],p => if p = old then some new else none
  | d :: ds,p => do
    let (shape,kids) := parts p
    let i := (shapeDirs shape).idxOf d
    let kid ← kids[i]?
    let after_ ← replaceAt old new ds kid
    rebuild shape (kids.set i after_)

def Use.apply (u : Use) (t : Pattern) : Option Pattern :=
  if u.backwards then replaceAt u.event.target u.event.source u.position t
  else replaceAt u.event.source u.event.target u.position t

private inductive Reason where
  | refl | fire (e : Event) | reverse (r : Reason) | compose (p q : Reason) | child (d : MegDir) (p : Reason)
  deriving Inhabited

private def flip : Reason → Reason
  | .refl => .refl | .reverse p => p | p => .reverse p

private def join : Reason → Reason → Reason
  | .refl,q => q | p,.refl => p | p,q => .compose p q

private def Reason.appendUses (r : Reason) (rev : Bool) (inner : MegPos) (rest : List Use) : List Use :=
  match r with
  | .refl => rest
  | .fire e => ⟨e,rev,inner.reverse⟩ :: rest
  | .reverse p => p.appendUses (!rev) inner rest
  | .compose p q => if rev then q.appendUses true inner (p.appendUses true inner rest)
    else p.appendUses false inner (q.appendUses false inner rest)
  | .child d p => p.appendUses rev (d :: inner) rest

private structure Node where
  parent : Nat
  size : Nat
  path : Reason
  deriving Inhabited

private structure Forest where
  terms : Array Pattern
  nodes : Array Node

private def Forest.root (f : Forest) (i : Nat) : Nat × Reason :=
  let rec go : Nat → Nat → Reason → Nat × Reason
    | 0,j,p => (j,p)
    | fuel+1,j,p =>
      let n := f.nodes[j]!
      if n.parent = j then (j,p) else go fuel n.parent (join p n.path)
  go f.nodes.size i .refl

private def Forest.merge (f : Forest) (i j : Nat) (reason : Reason) : Forest := Id.run do
  let (l,p) := f.root i
  let (r,q) := f.root j
  if l = r then return f
  let proof := join (flip p) (join reason q)
  let a := f.nodes[l]!
  let b := f.nodes[r]!
  let nodes := if a.size ≤ b.size then
      (f.nodes.set! l ⟨r,a.size,proof⟩).set! r {b with size := a.size+b.size}
    else (f.nodes.set! r ⟨l,b.size,flip proof⟩).set! l {a with size := a.size+b.size}
  return {f with nodes}

private def addTerm (nodes : Array Pattern) (t : Pattern) : Array Pattern :=
  if nodes.contains t then nodes else
    let ns := nodes.push t
    match t with
    | .apply "App" [p,q] | .apply "Imp" [p,q] => addTerm (addTerm ns p) q
    | .apply "TypeApp" [f,_] => addTerm ns f
    | .apply "Lam" [_,.lambda _ b] | .apply "All" [_,.lambda _ b]
    | .apply "TypeLam" [.lambda _ b] | .apply "TypeAll" [.lambda _ b] => addTerm ns b
    | _ => ns
termination_by sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals omega

private structure Vertex where
  shape : Shape
  kids : List Nat

private instance : Inhabited Vertex := ⟨⟨.app,[]⟩⟩

private def vertex (terms : Array Pattern) (t : Pattern) : Vertex :=
  ⟨(parts t).1,(parts t).2.map (fun k => terms.idxOf k)⟩

private def Forest.explain (f : Forest) (i j : Nat) : Option Reason :=
  if i = j then some .refl else
  let (l,p) := f.root i
  let (r,q) := f.root j
  if l = r then some (join p (flip q)) else none

private def congruence (f : Forest) (left right : Vertex) : Option Reason := do
  guard (left.shape = right.shape)
  let pairs := (shapeDirs left.shape).zip (left.kids.zip right.kids)
  let children ← pairs.mapM fun (d,i,j) => do
    let proof ← f.explain i j
    return Reason.child d proof
  return children.foldl join .refl

private def saturate (vs : Array Vertex) (f : Forest) : Nat → Forest
  | 0 => f
  | more+1 => Id.run do
    let mut forest := f
    let mut changed := false
    for i in [:vs.size] do
      for j in [:i] do
        if (forest.root i).1 != (forest.root j).1 then
          if let some proof := congruence forest vs[i]! vs[j]! then
            forest := forest.merge i j proof
            changed := true
    if changed then return saturate vs forest more else return forest

private def propose (events : List Event) (left right : Pattern) : Option (List Use) := do
  if left = right then return []
  let terms := events.foldl (fun acc e => addTerm (addTerm acc e.source) e.target) (addTerm (addTerm #[] left) right)
  let nodes := (Array.range terms.size).map (fun i => (⟨i,1,.refl⟩ : Node))
  let forest := events.foldl (fun (f : Forest) e => f.merge (terms.idxOf e.source) (terms.idxOf e.target) (.fire e)) ⟨terms,nodes⟩
  let done_ := saturate (terms.map (vertex terms)) forest terms.size
  let proof ← done_.explain (terms.idxOf left) (terms.idxOf right)
  return proof.appendUses false [] []

def follows (left : Pattern) (uses : List Use) := uses.foldlM (fun t u => u.apply t) left

/-- Each reference names a recorded event. Replacing the occurrence at its
path must take the original term through the proposed chain to its goal. -/
def derive (events : List Event) (left right : Pattern) : Option (List Use) := do
  let uses ← propose events left right
  if uses.all (fun u => events.contains u.event) && follows left uses == some right then some uses else none

theorem derive_valid {events left right uses} (ok : derive events left right = some uses) :
    (∀ u ∈ uses, u.event ∈ events) ∧ follows left uses = some right := by
  obtain ⟨us,_,valid⟩ := Option.bind_eq_some_iff.mp ok
  split at valid <;> try contradiction
  rename_i checked
  cases valid
  simpa [List.all_eq_true] using checked

end Mettapedia.Languages.Megalodon.ComparisonText.Explanation
