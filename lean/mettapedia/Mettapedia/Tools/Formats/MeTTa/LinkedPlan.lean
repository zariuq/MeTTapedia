module

public import Mettapedia.Tools.Formats.MeTTa.EquationMethod
public import Mettapedia.Validation.MeTTa.Relay.LinkedPlan

/-!
# Reading a numerical claim about linked recursive equations

Resolve each helper against the preceding signature, not the sender's
summary. Require every arithmetic declaration to match the methods reconstructed
from both clauses. Other signatures reserve names but contribute no
operations. Their proof bodies and any final opaque theorem are neither
premises nor conclusions of this numerical reading.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.MeTTa.LinkedPlan

open EquationMethod
open Mettapedia.Languages.MeTTa.Relay.LinkedEquations
open Mettapedia.Validation.MeTTa.Relay.EquationMethod (Block)

structure Source where
  size : ℕ
  names : Fin size → String
  curried : Fin size → Bool
  lib : Library size

def Source.empty : Source := ⟨0, Fin.elim0, Fin.elim0, .empty⟩

def Source.find (s : Source) (name : String) : Option (Fin s.size) :=
  (List.finRange s.size).find? fun i => s.names i == name

def Source.extend (s : Source) (name : String) (held : Bool) (p : Clauses s.size) : Source :=
  ⟨s.size + 1, Fin.cases name s.names, Fin.cases held s.curried, s.lib.extend p⟩

/-- A direct call enters both arguments together. A curried call
enters through App. Only in a held body is its head a checked Ref. -/
def callParts (held : Bool) : List J → Option (String × Bool × J × J)
  | [.str "App", head, arg] => do
    match held, ← fields head with
    | true, [.str "Ref",.str name,first]
    | false, [.str name,first] => return (name,true,first,arg)
    | _,_ => none
  | [.str "Ref",.str name,first,arg] => do
    guard held
    return (name,false,first,arg)
  | [.str name,first,arg] => do
    guard (!held)
    return (name,false,first,arg)
  | _ => none

/-- Both clause forms give slot zero to the last argument. In the
induction method the predecessor moves from one to two, past the IH.
Retain the written mode of each earlier definition separately. -/
def body (s : Source) (name : String) (held step : Bool) :
    ℕ → J → Option (Expr s.size step × J)
  | 0, _ => none
  | fuel+1, j => do
    if j == .str "zero" then return (.act .zero .input, .str "zero")
    if j == idx 0 then return (.input, idx 0)
    if j == idx 1 then
      match (dependent := true) step with
      | false => none
      | true => return (.act .previous .input, idx 2)
    else
      match ← fields j with
      | [.str "succ", t] =>
        let (u, a) ← body s name held step fuel t
        return (.act (.succ .argument) u, form "succ" [a])
      | args =>
        let (f,curried,first,second) ← callParts held args
        let (v, b) ← body s name held step fuel second
        if f == name then
          guard (curried == held && first == idx 1)
          match (dependent := true) step with
          | false => none
          | true => return (.act (.call .argument) v, form "App" [idx 1,b])
        else
          let i ← s.find f
          guard (curried == s.curried i)
          let (u, a) ← body s name held step fuel first
          let target := if curried then form "App" [form "Ref" [.str f,a],b]
                        else form "Ref" [.str f,a,b]
          return (.invoke i u v, target)

/-- Return the unbound last argument as a position in the body.
The input clause may have specified its domain or left it to the Pi. -/
def clauseBody (name : String) (step held : Bool) (row : J) : Option (J × Bool) := do
  if !held then return (← rhs name step row, false)
  let [.str "Contextual", w, raw] ← fields row | none
  guard (nat w == some step.toNat)
  let equation ← if step then do
      let [.str "lam", e] ← fields raw | none
      pure e
    else pure raw
  let [.str "=",left,right] ← fields equation | none
  let first := if step then form "succ" [idx 0] else .str "zero"
  guard (left == form name [first])
  match ← fields right with
  | [.str "Lam", t] => return (t, false)
  | [.str "Lam", .str "Nat", t] => return (t, true)
  | _ => none

def required (name : String) (z t : J) (zDomain tDomain : Bool) : J :=
  let lam := fun u => form "Lam" [u]
  let last := fun (typed : Bool) u => if typed then form "Lam" [.str "Nat",u] else lam u
  let cases := form "Cases" [form "Case" [.str "zero",last zDomain z],
    form "Case" [.str "succ",lam (lam (last tDomain t))]]
  let recursor := form "IndG" [.str "Nat",form "Params" [],
    lam (form "Pi" [.str "Nat",.str "Nat"]),cases,form "Indices" [],idx 0]
  bind 0 (form ":" [.str name,form "Definition" [signature,lam recursor]])

def group (fuel : ℕ) (s : Source) (header a b decl : J) : Option Source := do
  let [.str "Contextual",_,spec] ← fields header | none
  let [.str ":",.str name,_] ← fields spec | none
  guard (name.startsWith "rec." && header == bind 0 (form ":" [.str name,signature]))
  guard (s.find name).isNone
  let pair := fun (held : Bool) (l r : J) => do
    return (held, ← clauseBody name false held l, ← clauseBody name true held r)
  let (held, (base,dz), (step,dt)) ←
    pair false a b <|> pair false b a <|> pair true a b <|> pair true b a
  let (z, start) ← body s name held false fuel base
  let (t, next) ← body s name held true fuel step
  guard (decl == required name start next dz dt)
  return s.extend name held ⟨z,t⟩

/-- Check the name and argument pattern even for a declaration whose
body does not contribute to any arithmetic proof. In particular no
discarded clause can define a retained name. -/
def patternWidth (name : String) (step : Bool) (row : J) : Option ℕ := do
  let [.str "Contextual", w, term] ← fields row | none
  let count ← nat w
  guard (count ≥ step.toNat)
  let mut eqn := term
  for _ in [:count] do
    let [.str "lam", nested] ← fields eqn | none
    eqn := nested
  let [.str "=", lhs, _] ← fields eqn | none
  let width := count - step.toNat
  let first := if step then form "succ" [idx width] else .str "zero"
  guard (lhs == form name (first :: (List.range width).reverse.map idx))
  return width

def enclosed (name : String) (ty a b decl : J) : Option Unit := do
  let [.str "Pi",.str "Nat",_] ← fields ty | none
  let pair := fun l r => do
    let k ← patternWidth name false l
    guard ((← patternWidth name true r) == k)
  pair a b <|> pair b a
  let [.str "Contextual",w,raw] ← fields decl | none
  let [.str ":",.str owner,definition] ← fields raw | none
  let [.str "Definition",domain,_] ← fields definition | none
  guard (nat w == some 0 && owner == name && domain == ty)

def groups (fuel : ℕ) (s : Source) (other : List String) : List J → List J → Option Source
  | [], [] => some s
  | [], [j] => do
    let [.str "Contextual", w, spec] ← fields j | none
    guard (nat w == some 0)
    let [.str ":",.str name, judgment] ← fields spec | none
    guard ((s.find name).isNone && !other.contains name)
    let [.str "Opaque",_,_] ← fields judgment | none
    return s
  | header :: a :: b :: rest, decl :: tail => do
    let [.str "Contextual", w, spec] ← fields header | none
    let [.str ":",.str name,ty] ← fields spec | none
    guard (nat w == some 0 && name.startsWith "rec." && !other.contains name)
    if ty == signature then
      let next ← group fuel s header a b decl
      groups fuel next other rest tail
    else
      guard (s.find name).isNone
      enclosed name ty a b decl
      groups fuel s (name :: other) rest tail
  | _, _ => none

def readLibrary (fuel : ℕ) (records : J) : Option Source := do
  let .str "ScopedRecords" :: rows ← fields records | none
  let n := rows.length / 4
  guard (0 < n && rows.length % 4 ≤ 1)
  groups fuel .empty [] (rows.take (3*n)) (rows.drop (3*n))

def readPlan (input : J) : Option Block := do
  let [.str "IntegerMethod",reads,root] ← fields input | none
  let dependencies ← fields reads
  let .str "Entry" :: arity :: start :: code ← fields root | none
  guard (nat arity == some 1 && nat start == some 0)
  let result ← block code
  let .result _ := result.leave | none
  guard (result.writes.all fun w => w.op == .add || w.op == .mul)
  let plus := result.writes.any fun w => w.op == .add
  let times := result.writes.any fun w => w.op == .mul
  guard (dependencies.length == plus.toNat + times.toNat &&
    dependencies.contains (.str "+") == plus && dependencies.contains (.str "*") == times)
  return result

def fixedInput (input : J) : Option Fixed := do
  if let some x := nat input then return .parameter x
  let [.str "Depth", n] ← fields input | none
  return .depth (← nat n)

end Mettapedia.Tools.Formats.MeTTa.LinkedPlan
