module

public import Mettapedia.Validation.GSLT.MovementReceiptJudgments

/-!
# Shared syntax in judgment receipts

Terms, declaration slots, parent positions and fresh names have different
numbering schemes. Expand only term positions. Each edge in a term table
must designate an earlier entry. The resulting atoms are subsequently
read at the local scope and sort of each occurrence.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.SharedReceipt

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open MovementReceipt (natural)

abbrev Terms := Array Atom

def resolve (terms : Terms) (index : Atom) : Decode Atom := do
  let i+1 ← natural index | throw "term numbers start at one"
  let some x := terms[i]? | throw "missing or forward term reference"
  return x

def expand (ts : Terms) : Atom → Decode Atom
  | s@(.grounded (.string _)) => pure s
  | .expression [.symbol "bound",i] => do return .symbol s!"^{← natural i}"
  | .expression [.symbol "name",i] => do return .symbol s!"@{← natural i}"
  | .expression [.symbol "lam",i] => do return .expression [.symbol "lam",← resolve ts i]
  | .expression (.symbol "app" :: .grounded (.string head) :: refs) => do
    let fields ← refs.mapM (resolve ts)
    if head == "," then
      if fields.isEmpty then throw "missing constructor head"
      return .expression fields
    if fields.isEmpty then return .symbol head
    return .expression (.symbol head :: fields)
  | _ => throw "malformed shared term"

def table : Atom → Decode Terms
  | .expression (.symbol "terms" :: entries) =>
    entries.foldlM (fun ts x => do return ts.push (← expand ts x)) #[]
  | _ => throw "expected a term table"

def ports (ts : Terms) : List Atom → Decode (List Atom)
  | [.expression (.symbol "arguments" :: refs)] => do
    return [.expression (.symbol "arguments" :: (← refs.mapM (resolve ts)))]
  | [i,o] => do return [← resolve ts i,← resolve ts o]
  | _ => throw "malformed fields in shared sequent"

def field (ts : Terms) : Atom → Decode Atom
  | .expression [.symbol "binding",i,t] => do
    return .expression [.symbol "binding",← resolve ts i,← resolve ts t]
  | .expression (.symbol "hypothesis" :: j :: k :: fields) => do
    return .expression (.symbol "hypothesis" :: j :: k :: (← ports ts fields))
  | _ => throw "malformed shared context"

def sequent (ts : Terms) : Atom → Decode Atom
  | .expression (.symbol "sequent" :: j :: fields) => do
    let some (.expression (.symbol "context" :: hs)) := fields.getLast?
      | throw "missing context"
    let ctx := Atom.expression (.symbol "context" :: (← hs.mapM (field ts)))
    return .expression (.symbol "sequent" :: j :: ((← ports ts fields.dropLast) ++ [ctx]))
  | _ => throw "expected shared sequent"

def assignment (ts : Terms) : Atom → Decode Atom
  | .expression [key,i] => do return .expression [key,← resolve ts i]
  | _ => throw "missing parameter value"

def node (ts : Terms) : Atom → Decode Atom
  | .expression (.symbol "inference" :: s ::
      .expression (.symbol "instance" :: i :: args) :: rest) => do
    let inst := Atom.expression (.symbol "instance" :: i :: (← args.mapM (assignment ts)))
    return .expression (.symbol "inference" :: (← sequent ts s) :: inst :: rest)
  | .expression (label :: s :: rest) => do
    return .expression (label :: (← sequent ts s) :: rest)
  | _ => throw "missing proof node"

def unpack : Atom → Decode (List Atom)
  | .expression (.symbol "derivation" :: ts@(.expression (.symbol "terms" :: _)) :: entries) => do
    entries.mapM (node (← table ts))
  | .expression (.symbol "derivation" :: entries) => pure entries
  | _ => throw "expected a derivation"

end Mettapedia.Validation.GSLT.SharedReceipt
