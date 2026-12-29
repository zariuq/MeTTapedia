module

public import Mettapedia.Validation.GSLT.SharedFirings
public import Mettapedia.Validation.GSLT.MovementReceipt

/-!
# Reading a shared proof in declaration order

References in the serialized table are one-based. A proof node can
refer only to earlier objects and derivations in the very same table.
An application, a label and a step carry different evidence. No
expansion of a shared operand is needed to compare two endpoints.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.SharedFirings

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open DependentJudgments Motion
open MovementReceipt (natural)

variable (T : Theory)

inductive Cell where
  | word (name : String)
  | object (x : SharedFields.Object T.entry)
  | form (tag : String) (indices : List Nat)
  | step (p : Row T)
  | proved (p : Row T)

structure Table where
  entries : Array (Cell T) := #[]
  objects : SharedFields.Known T.entry := []
  count : Nat := 0

def cell (t : Table T) (i : Nat) : Decode (Cell T) := do
  let k+1 := i | throw "references start at one"
  let some x := t.entries[k]? | throw "missing or forward reference"
  return x

def object (t : Table T) (i : Nat) : Decode (SharedFields.Object T.entry) := do
  let .object x ← cell T t i | throw s!"expected an object at {i}"
  return x

def parent (t : Table T) (i : Nat) : Decode (Row T) := do
  let .step p ← cell T t i | throw s!"expected a previous premise at {i}"
  return p

def domain (t : Table T) (i : Nat) : Decode (Term 0) := do
  match ← cell T t i with
  | .word s => MovementReceipt.typeOf T 0 [] (.grounded (.string s))
  | .object v => return v.value
  | _ => throw s!"expected an endpoint sort at {i}"

def subjects (t : Table T) (ty x y : Nat) : Decode Pair := do
  let (l,r) ← match ← cell T t ty with
    | .form "sorts" [a,b] => pure (← domain T t a,← domain T t b)
    | _ => do
      let a ← domain T t ty
      pure (a,a)
  return ⟨⟨l,(← object T t x).value⟩,⟨r,(← object T t y).value⟩⟩

def sites : List (String × T.Index) :=
  ((List.finRange T.source.sites.length).zip T.source.sites).filterMap fun (i,site) => do
    let .movement m := site.statement | none
    guard (!m.producesEquation)
    return (m.label,i)

def firing (rules : List (String × T.Index)) (t : Table T) (p : Pair)
    (witness : Nat) : Decode (Row T) := do
  let .form "witness" [j] ← cell T t witness | throw "expected a single firing"
  let .form "rewrite" (atName :: atPlace :: result :: more) ← cell T t j
    | throw "expected a directed rewrite"
  let .word label ← cell T t atName | throw "missing rule name"
  let .form "," [key] ← cell T t atPlace | throw "expected a root firing"
  let .form "at" [] ← cell T t key | throw "expected a root address"
  let .isTrue _ := SharedFields.sameTerm p.rhs.value (← object T t result).value
    | throw "changed result at a shared firing"
  let parents ← match more with
    | [] => pure []
    | [k] => do
      let .form "premises" refs ← cell T t k | throw "missing premise list"
      refs.mapM (parent T t)
    | _ => throw "malformed firing"
  let candidates := rules.filterMap fun (name,i) =>
    if label == name then check T t.objects i p parents else none
  let [verified] := candidates | throw s!"no unique checked firing of {label}"
  return verified

def insert (rules : List (String × T.Index)) (t : Table T) (node : Atom) :
    Decode (Table T) := do
  let c ← match node with
    | .grounded (.string s) => pure (Cell.word s)
    | .expression (.symbol "app" :: .grounded (.string label) :: args) => do
      let refs ← args.mapM natural
      for i in refs do
        let _ ← cell T t i
      match label,refs with
      | ",",j :: others =>
        match ← cell T t j with
        | .word key => do
          let vs ← others.mapM (object T t)
          let some v := SharedFields.call T.entry (allowance T.entry) (Pattern.literalHead key) vs
            | throw s!"cannot form the application {key}"
          pure (.object v)
        | .form "at" [] =>
          unless others.isEmpty do throw "expected a root address"
          pure (.form label refs)
        | _ => throw "unknown object head"
      | "step",[a,x,y,w] =>
        pure (.step (← firing T rules t (← subjects T t a x y) w))
      | "prove",[a,x,r,y,w] =>
        let .form "~>" [] ← cell T t r | throw "expected a single proper step"
        pure (.proved (← firing T rules t (← subjects T t a x y) w))
      | "witness",_ | "rewrite",_ | "premises",_ | "at",[] | "~>",[] | "sorts",[_,_] =>
        pure (.form label refs)
      | _,_ => throw s!"unexpected shared node {label}"
    | _ => throw "expected an application or a name"
  let values := match c with
    | .object v => v :: t.objects
    | _ => t.objects
  let count := match c with
    | .step _ | .proved _ => t.count+1
    | _ => t.count
  return ⟨t.entries.push c,values,count⟩

/-- Use the closed row reader only for an entire submission in its
format. Open or positioned steps still use their surrounding scope. -/
def closed : Atom → Bool
  | .expression [.symbol "check-proof",.expression [.symbol "shared",
      .expression (.symbol "terms" :: nodes),_]] =>
    nodes.all fun
      | .grounded (.string _) => true
      | .expression [.symbol "app",.grounded (.string "at")] => true
      | .expression (.symbol "app" :: .grounded (.string op) :: _) =>
        [",","step","prove","~>","sorts","witness","premises","rewrite"].contains op
      | _ => false
  | _ => false

def root (request : Atom) : Decode (Row T × Nat) := do
  let .expression [.symbol "check-proof",.expression [.symbol "shared",
      .expression (.symbol "terms" :: nodes),last]] := request
    | throw "expected a shared proof request"
  let destination ← natural last
  unless destination == nodes.length do throw "the proof must end at its root"
  let rules := sites T
  let mut table : Table T := {}
  for node in nodes do
    match insert T rules table node with
    | .error msg => throw s!"shared row {table.entries.size+1}: {msg}"
    | .ok next => table := next
  let .proved row ← cell T table destination | throw "missing proof root"
  return (row,table.count)

end Mettapedia.Validation.GSLT.SharedFirings
