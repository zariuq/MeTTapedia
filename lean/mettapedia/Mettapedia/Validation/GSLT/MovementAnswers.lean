module

public import Mettapedia.Validation.GSLT.ReceiptFrontier
public import Mettapedia.Validation.GSLT.ReceiptAbstractions

/-!
# Individual claims in a native movement observation

Restore explicit and shared proofs at the original inputs. When the
runner returns expanded syntax both the submitted and displayed proof
must check. A finite list of checked rows makes no completeness claim
about a frontier. Preserve the order, multiplicities and stop status.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.MovementAnswers

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open IndCompiler.Contextual
open MovementParameters (OpenProof)
open ReceiptFrontier (givenAt premise)

def expand : Atom → Decode Atom
  | .expression [.symbol "shared",entries,i] => do
    let table ← SharedReceipt.table entries
    unless (← MovementReceipt.natural i) == table.size do throw "shared root is not the final term"
    SharedReceipt.resolve table i
  | x => pure x

structure Submitted where
  operation : String
  sort : Atom
  lhs : Atom
  rel : Atom
  rhs : Atom
  proof : Atom
  scope : Option (List Atom × List String) := none

def Submitted.request (s : Submitted) (hs : Option Atom) : Atom :=
  let goal := Atom.expression [.symbol "prove",s.sort,s.lhs,s.rel,s.rhs]
  givenAt hs (match s.scope with
    | none => goal
    | some (sorts,names) => .expression [.symbol "scope",.expression (.symbol "sorts" :: sorts),
        names.foldr (fun x p => .expression [.symbol x,p]) goal])

def submitted (op : String) (written : Atom) : Decode Submitted := do
  let (scope,body) ← match written with
    | .expression [.symbol "scope",.expression (.symbol "sorts" :: sorts),row] => do
      let mut names := []
      let mut term := row
      for _ in sorts do
        let .expression [.symbol x,b] := term | throw "missing binder in proof"
        let _ ← MovementReceipt.binder x
        names := x :: names
        term := b
      pure (some (sorts,names.reverse),term)
    | _ => pure (none,written)
  let .expression [.symbol "prove",s,x,r,y,p] := body | throw "expected a submitted proof"
  let depth := (scope.map (fun v => v.1.length)).getD 0
  return ⟨op,s,x,r,y,← ReceiptAbstractions.openProof p depth,scope⟩

def projection : List Atom → Bool
  | [] | [.symbol "occurrences"] | [.symbol "selections"]
  | [.symbol "occurrences",.symbol "selections"] => true
  | [.expression (.symbol "selections" :: h :: xs)]
  | [.symbol "occurrences",.expression (.symbol "selections" :: h :: xs)] =>
    (h :: xs).all (fun x => (MovementReceipt.freeText x).isSome)
  | _ => false

/-- A converted table fact displays its children in place. The citation
table also records the declaration positions used by those children.
Compare only the position annotation of an actual addressed event.
The annotated row itself is replayed, including its position. -/
def withoutOrdinals : Atom → Atom
  | .expression (.symbol kind :: .expression [.symbol "occurrence",i,name] ::
      .expression (.symbol "at" :: route) :: rest) =>
    let key := if ["rewrite","forward","reverse"].contains kind then name
               else .expression [.symbol "occurrence",i,name]
    .expression (.symbol kind :: key :: .expression (.symbol "at" :: route) ::
      rest.map withoutOrdinals)
  | .expression xs => .expression (xs.map withoutOrdinals)
  | x => x

def presentedChild (known : Array Atom) (x : Atom) : Decode (Atom × Nat) := do
  if let .expression [.symbol "proof-ref",i] := x then
    let j ← MovementReceipt.natural i
    let some value := known[j]? | throw "missing fact projection"
    return (value,j)
  let hits := known.toList.zipIdx.filter fun (row,_) => row == x || withoutOrdinals row == x
  let [(value,j)] := hits | throw "no unique earlier citation of this presented field"
  return (value,j)

/-- Citation numbers start at zero. At each row only its predecessors
are available. Repeated references retain their positions. -/
def resolveRefs (known : Array Atom) : Atom → Decode (Atom × List Nat)
  | .expression (.symbol "presented-fact" :: values) => do
    let children ← values.mapM (presentedChild known)
    return (.expression (.symbol "presented-fact" :: children.map Prod.fst),children.map Prod.snd)
  | .expression [.symbol "proof-ref",i] => do
    let j ← MovementReceipt.natural i
    let some x := known[j]? | throw "missing or forward proof reference"
    return (x,[j])
  | .expression xs => do
    let values ← xs.mapM (resolveRefs known)
    return (.expression (values.map Prod.fst),values.flatMap Prod.snd)
  | x => return (x,[])

def unfoldGraph : Atom → Decode Atom
  | .expression [.symbol "proof-graph",.expression (.symbol "citations" :: rows),body] => do
    let mut known := #[]
    let mut used := []
    for row in rows do
      let (x,refs) ← resolveRefs known row
      known := known.push x
      used := refs ++ used
    let (result,last) ← resolveRefs known body
    unless (last ++ used).eraseDups.length == rows.length do throw "unused proof citation"
    return result
  | _ => throw "expected a proof graph"

def read (request : Atom) : Decode Submitted := do
  let .expression (.symbol op :: args) := request | throw "expected a request"
  unless ["check-proof","read-proof","prove"].contains op do throw "expected a proof request"
  let body ← match args with
    | [a] => expand a
    | [a,.expression (.symbol "citations" :: options)] => do
      unless op == "read-proof" && projection options do throw "bad citation request"
      expand a
    | _ => pure (.expression (.symbol "prove" :: args))
  submitted op body

def ended (name : String) : Atom → Decode String
  | .expression [.symbol label,.symbol state,.expression [.symbol "work",i]] => do
    unless label == name do throw s!"unexpected status for {label}"
    let _ ← MovementReceipt.natural i
    return state
  | _ => throw "malformed movement status"

variable (P : Program)

def replay (tables : List Atom) (request : Atom) (trace : List Atom) : Decode (OpenProof P) := do
  let (hs,q) := premise request
  let s ← read q
  let goal := s.request hs
  let original ← ReceiptGraph.checkMovement P tables goal s.proof
  let some status := trace.getLast? | throw "no answer status"
  unless (← ended (if hs.isSome then "conditional-proof" else "proof") status) == "checked" do
    throw "the runner did not check this proof"
  if s.operation != "read-proof" then
    unless trace.length == 1 do throw "extra output on a proof check"
    return original
  let [shown] := trace.dropLast | throw "missing expanded reading"
  let graph := match q with
    | .expression [.symbol "read-proof",_,.expression (.symbol "citations" :: _)] => true
    | _ => false
  let out ← match shown with
    | .expression [.symbol "proof-reading",a,b,p] => do
      if hs.isSome || graph then throw "wrong reading mode"
      pure { s with lhs := a, rhs := b, proof := p }
    | .expression [.symbol tag,val] => do
      unless tag == (if hs.isSome then "conditional-proof-reading" else "proof-reading") do
        throw "wrong reading mode"
      let raw ← if graph then unfoldGraph val else pure val
      match raw with
      | .expression (.symbol "derivation" :: _) => pure { s with proof := raw }
      | _ => submitted "prove" raw
    | _ => throw "expected a movement reading"
  unless s.rel == out.rel do throw "a reading changed the movement relation"
  let shown ← ReceiptGraph.checkMovement P tables (out.request hs) out.proof
  unless original.hypotheses = shown.hypotheses ∧ original.claim = shown.claim do
    throw "the returned reading changed the submitted claim"
  return original

structure Listing where
  complete : Bool
  proofs : List (OpenProof P)

def listed (tables : List Atom) (request : Atom) (trace : List Atom) : Decode (Listing P) := do
  let (hs,body) := premise request
  let .expression [.symbol op,ss,x] := body | throw "expected a movement listing"
  unless ["outgoing","successors","derivations","reachable"].contains op do
    throw "unknown movement listing"
  let some status := trace.getLast? | throw "missing listing status"
  let state ← ended (if hs.isSome then "conditional-" ++ op else op) status
  unless ["complete","unfinished"].contains state do throw "no listing to check"
  let src : Atom → Atom := fun
    | .expression [.symbol "sorts",t,_] => t
    | a => a
  let checked ← trace.dropLast.mapM fun row => do
    let claim ← match row with
      | .expression [.symbol "successor",b,p] => do
        unless op == "successors" do throw "a successor outside a successor list"
        pure (Submitted.mk "prove" ss x (.symbol "~>") b p none)
      | .expression [.symbol kind,q] => do
        unless (op == "reachable" && kind == "reached") ||
            (["outgoing","derivations"].contains op && kind == "edge") do
          throw "a row belongs to another kind of listing"
        read (← expand q)
      | _ => throw "malformed frontier row"
    unless claim.scope.isNone do throw "a listing added a scope"
    unless claim.rel == .symbol (if op == "reachable" then "~>*" else "~>") do
      throw "a row has the wrong grade"
    let keys := MovementParameters.freshNames P.root (.expression (request :: claim.rhs :: tables))
    let env ← MovementParameters.parameters P keys
    let enter := MovementParameters.opened P.root keys 0
    let left ← enter x
    let t ← MovementReceipt.typeOf P.root env.size env.names
      (← MovementReceipt.specialize (← enter (src ss)) left)
    let (_,wanted) ← MovementReceipt.endpoint P.root env.context env.names t left
    let (a,_) ← ReceiptFrontier.endpoints P keys env claim.sort claim.lhs claim.rhs
    unless wanted = a do throw "the row starts at another point"
    let goal := givenAt hs (.expression [.symbol "prove",claim.sort,claim.lhs,claim.rel,claim.rhs])
    ReceiptGraph.checkMovement P tables goal claim.proof
  return ⟨state == "complete",checked⟩

universe u
variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)

theorem executes (answers : Listing P) :
    ∀ q ∈ answers.proofs, (∃ n, P.code.issue (q.hypotheses,q.claim) n = some q.lines) ∧
      RuleExecution.proves P.system X a prior q.hypotheses q.claim ∧
      P.consequence (· ∈ q.hypotheses) q.claim.val :=
  fun q _ => MovementParameters.under_executes P X a prior q

#print axioms executes

end Mettapedia.Validation.GSLT.MovementAnswers
