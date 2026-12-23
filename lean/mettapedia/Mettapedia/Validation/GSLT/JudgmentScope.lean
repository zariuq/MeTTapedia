module

public import Mettapedia.Validation.GSLT.SharedReceipt
public import Mettapedia.Validation.GSLT.MovementParameters

/-!
# Judgment calls in a receipt

A sequent carries its own local binders and assumptions. Read the
context from outside in. Its entries are numbered from inside out,
including binders when counting the position of a hypothesis. A call
can only use the rigid arguments of the request and its local names.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ReceiptGraph

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.MeTTaIL Syntax
open DependentJudgments
open IndCompiler.Contextual
open LbnfDecode (Decode)
open MovementReceipt (natural arguments)
open MovementParameters (Parameters Key)

abbrev Layout := List (Option String)

def assumes : Judgments.Premise → List String
  | .fresh _ _ ps => ps.flatMap assumes
  | .assuming h ps => h.head :: ps.flatMap assumes
  | _ => []

/- A scoped test for apartness allocates its local names but does
not contribute an edge to the graph. -/
mutual
def layout (first : Nat) (scope : Layout) : Judgments.Premise → Nat × List Layout
  | .fresh _ _ ps => layouts (first+1) (some s!"@{first}" :: scope) ps
  | .assuming _ ps => layouts first (none :: scope) ps
  | .proving .apart .. => (first,[])
  | _ => (first,[scope])
termination_by structural p => p

def layouts (first : Nat) (scope : Layout) : List Judgments.Premise → Nat × List Layout
  | [] => (first,[])
  | p :: ps =>
    let (a,xs) := layout first scope p
    let (b,ys) := layouts a scope ps
    (b,xs ++ ys)
termination_by structural ps => ps
end

variable (P : Program)

def families : List String :=
  (P.root.source.sites.flatMap fun s => match s.statement with
    | .inference r => r.premises.flatMap assumes
    | _ => []).eraseDups

def splitAtSlot (slot : Nat) (fields : List Atom) : Decode (List Atom × List Atom) := do
  if slot == P.root.judgments.length then
    let [ins,.symbol "arguments"] := fields | throw "wrong computation fields"
    return (← arguments ins,[])
  let some d := P.root.judgments[slot]? | throw "unknown judgment number"
  let (xs,ys) ← MovementReceipt.fieldsAt P.root slot (fields ++ [.expression [.symbol "context"]])
  unless xs.length == d.header.inputs.length && ys.length == d.header.outputs.length do
    throw "the judgment has different input or output arity"
  return (xs,ys)

def assertion (env : Parameters) (slot : Nat) (args : List Atom) :
    Decode (Call P.root.judgments env.size × List Pattern) := do
  let some d := P.root.judgments[slot]? | throw "unknown judgment position"
  let vs ← MovementReceipt.values P.root env.size env.names args
  let ps := vs.map Prod.fst
  let some q := readCall P.root.entry P.root.judgments (n := env.size) (fun _ => none)
      ⟨d.header.name,ps⟩ | throw s!"ill-formed {d.header.name} call"
  unless q.index.val = slot ∧ forward q.values = vs.map Prod.snd do
    throw "wrong predicate or argument annotation"
  return (q,ps)

structure Scope where
  env : Parameters
  shape : Layout
  facts : List (Call P.root.judgments env.size)

variable (keys : List Key)

def exposeAt (s : Scope P) (x : Atom) :=
  MovementParameters.opened P.root keys (s.env.size - keys.length) x

abbrev Supplied := List (String × List Atom)

def extendWith (extra : Supplied) (s : Scope P) : Atom → Decode (Scope P)
  | .expression [.symbol "binding",.symbol key,sort] => do
    let some index := (key.drop 1).toString.toNat? | throw "invalid fresh name"
    unless key == s!"@{index}" && index < UInt32.size && !s.shape.contains (some key) do
      throw "repeated or invalid local name"
    let ty ← MovementReceipt.typeOf P.root s.env.size s.env.names (← exposeAt P keys s sort)
    return ⟨⟨s.env.size+1,s.env.context.snoc ty,some key :: s.env.names⟩,
      some key :: s.shape,s.facts.map Call.weaken⟩
  | .expression [.symbol "given",.expression (.symbol label :: args)] => do
    let some slot := P.root.judgments.findIdx? (fun d => d.header.name == label)
      | throw "undeclared hypothesis"
    unless (families P).contains label || extra.contains (label,args) do
      throw "unknown assumption family"
    let (call,_) ← assertion P s.env slot (← args.mapM (exposeAt P keys s))
    return ⟨s.env,none :: s.shape,call :: s.facts⟩
  | .expression (.symbol "hypothesis" :: j :: k :: fields) => do
    let slot ← MovementReceipt.mode P.root (← natural k)
    let (xs,ys) ← splitAtSlot P slot fields
    let (call,_) ← assertion P s.env slot (← (xs ++ ys).mapM (exposeAt P keys s))
    let pos ← natural j
    let name := (P.root.judgments.get call.index).header.name
    let declared := families P
    if pos < declared.length then
      unless declared[pos]? == some name do throw "hypothesis belongs to a different family"
    else
      let some (label,args) := extra[pos - declared.length]? | throw "undeclared caller hypothesis"
      unless label == name do throw "changed caller predicate"
      let (expected,_) ← assertion P s.env slot (← args.mapM (exposeAt P keys s))
      unless call = expected do throw "changed caller arguments"
    return ⟨s.env,none :: s.shape,call :: s.facts⟩
  | _ => throw "malformed local context"

def extend := extendWith P keys []

structure View where
  scope : Scope P
  slot : Nat
  args : List Pattern
  claim : Motion.Query P.root

def readGoal (s : Scope P) (slot : Nat) (args : List Atom) : Decode (View P) := do
  if slot == P.root.judgments.length then
    let [t,l,op,r] := args | throw "malformed movement sequent"
    let ⟨n,Γ,_,goal⟩ ← MovementParameters.query P s.env t l op r
    if eq : n = s.env.size then
      return ⟨s,slot,[],⟨n,Γ,eq.symm ▸ s.facts,goal⟩⟩
    throw "wrong movement depth"
  let (q,ps) ← assertion P s.env slot args
  return ⟨s,slot,ps,⟨s.env.size,s.env.context,s.facts,.judgment q⟩⟩

def ambient : Decode (Scope P) := do return ⟨← MovementParameters.parameters P keys,[],[]⟩

/-- A wire context is a set. Binder order comes from the scope of the
use that requested the proof. Keep positions for numeric hypothesis
references, including the intervening binding slots. -/
def bindingName : Atom → Option String
  | .expression [.symbol "binding",.symbol k,_] => some k
  | _ => none

def scopeAt (hs : List Atom) (order : Option (List String)) (extra : Supplied := []) : Decode (Scope P) := do
  let names := hs.filterMap bindingName
  let opened := order.getD names
  unless names.Perm opened do throw "the local context has different names"
  let mut s ← ambient P keys
  for x in opened.reverse do
    let some field := hs.find? (fun a => bindingName a == some x) | throw "missing binding"
    s ← extend P keys s field
  for fact in hs.reverse do
    if (bindingName fact).isNone then s ← extendWith P keys extra s fact
  let mut rest := opened
  let mut shape := #[]
  for field in hs do
    if (bindingName field).isSome then
      shape := shape.push rest.head?
      rest := rest.tail
    else shape := shape.push none
  return {s with shape := shape.toList}

def sequent (raw : Atom) (order : Option (List String) := none) : Decode (View P) := do
  let .expression (.symbol "sequent" :: k :: fields) := raw | throw "missing judgment sequent"
  let some (.expression (.symbol "context" :: hs)) := fields.getLast?
    | throw "missing local context"
  let s ← scopeAt P keys hs order
  let i ← MovementReceipt.mode P.root (← natural k)
  let (xs,ys) ← splitAtSlot P i fields.dropLast
  readGoal P s i (← (xs ++ ys).mapM (exposeAt P keys s))

def ordinal (label : String) : Decode Nat := do
  if label == "prove" then return P.root.judgments.length
  let some i := P.root.judgments.findIdx? (fun d => d.header.name == label)
    | throw s!"unknown judgment {label}"
  return i

def expected (label : String) (inputs outputs : List Atom) : Decode (View P) := do
  let s ← ambient P keys
  let i ← ordinal P label
  if let some d := P.root.judgments[i]? then
    unless inputs.length == d.header.inputs.length && outputs.length == d.header.outputs.length do
      throw "wrong requested input or answer arity"
  else unless outputs.isEmpty do throw "unexpected movement output"
  readGoal P s i (← (inputs ++ outputs).mapM (exposeAt P keys s))

end Mettapedia.Validation.GSLT.ReceiptGraph
