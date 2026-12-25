module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionNative
public import Mettapedia.GSLT.Compilation.Correctness.LiteralHeads
public import Mettapedia.Validation.GSLT.DependentMovement
public import Mettapedia.Validation.GSLT.ReceiptAssignment
public import Mettapedia.GSLT.Compilation.Correctness.Binding.SourceOperands
public import Mettapedia.Tools.Formats.GSLT.SourceFiles

/-!
# Typed operands of an emitted movement receipt

Read closed constructor applications, including typed collection literals,
against the selected dependent registration. A literal carries its own
element type. Its dependent value must agree with the one independently
read from the constructor telescope, even for an empty collection.

A rewrite supplies a name and a root address. Match both displayed
endpoints, then ask the native declaration reader to check the resulting
substitution and the full sequent. An ambiguous citation is rejected.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.MovementReceipt

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open DependentJudgments
open LbnfDecode (Decode)
open Motion (Theory Query Record Ticket)

variable (T : Motion.Theory)

export Mettapedia.Tools.Formats.GSLT.SourceFiles (parse)
export SourceOperands (natural kind binder group carrier boundName freeText nominal scalar
  universeLevel sortName wireKind Wire wire wireOrder wireFields sortedMembers sorted_perm
  orderedWire Member membersAt bag_positions value values typeOf ends specialize endsAt endpoint form)

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation (Tm liftClosed rename wk)

/-- Use the same slot order as the scoped collection reader. Each
application consumes one binder of the recovered argument. -/
def openedMembers {n : Nat} (actual : List (String × Term n)) (v : Term n) :
    Option (CollType × Term n × List (Term n)) := do
  let mut term := v
  for i in [:n] do
    let .lam b := term | break
    let x ← actual.lookup (scopeSlot i)
    term := Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.inst0 x b
  ConstructorNames.unfoldCollLit term

/-- The displayed operand can close over binders of the caller.
Reconstruct each domain before trusting any occurrence address. -/
def scopedValue {n : Nat} (Γ : Context n) : Atom → Decode (Term n)
  | .expression [.symbol "scope",.expression (.symbol "sorts" :: sorts),body] => do
    if sorts.isEmpty then throw "empty citation scope"
    let mut names := []
    let mut term := body
    for (t,k) in sorts.zipIdx do
      let j := sorts.length - 1 - k
      if h : j < n then
        unless Γ.lookup ⟨j,h⟩ = (← typeOf T n [] t) do throw "changed citation domain"
      else throw "citation escapes the surrounding telescope"
      let .expression [.symbol tag,w] := term | throw "missing citation binder"
      names := (← binder tag) :: names
      term := w
    return (← value T n names term).2
  | v => return (← value T n [] v).2

/-- The indicated membership groups must be present in their own
positions. Native calls will also compare every typed child in order. -/
def port {n : Nat} (Γ : Context n) (actual : List (String × Term n)) :
    ParametricDecode.Hypothesis TypeExpr → Atom → Decode (List Atom)
  | .call _,proof@(.expression [.symbol "judgment",_]) => return [proof]
  | .call _,proof@(.expression [.symbol "fact",_,_,_]) => return [proof]
  | .call _,proof@(.expression [.symbol "member-proof",_]) => return [proof]
  | .call _,proof@(.expression [.symbol "member-at",_,_]) => return [proof]
  | .call _,proof@(.expression (.symbol "presented-fact" :: _)) => return [proof]
  | .call _,proof@(.expression [.symbol "scope",_,_]) => return [proof]
  | .call _,proof@(.expression [.symbol "step",_,_,_,_]) => return [proof]
  | .proving ..,proof@(.expression [.symbol "hypothesis",_]) => return [proof]
  | .proving ..,proof@(.expression [.symbol "scope",_,_]) =>
    return [proof]
  | .proving (.holds .step) [] _ _ _,.expression [.symbol "step",sort,x,y,witness] =>
    -- An inline step uses the same witness as a top-level step.
    -- The caller still checks the opened sequent at this exact position.
    return [.expression [.symbol "prove",sort,x,.symbol "~>",y,witness]]
  | .proving k [] _ _ _,proof@(.expression [.symbol "prove",_,_,.symbol op,_,_]) => do
    unless (k == .path && op == "~>*") || (k == .holds .step && op == "~>") do
      throw "wrong computation at a premise"
    return [proof]
  | .fresh x a [body],proof => do
    let sorts := fun y => actual.lookup y <|> (types T.entry y).map liftClosed
    let here : Motion.Scope n := ⟨Γ,fun y => actual.lookup y,sorts,fun _ => 0⟩
    let some ty := here.sort a | throw "unknown local collection scope"
    let xs := actual.map fun (name,v) => (name,rename wk v)
    port (Γ.snoc ty) ((x,.var 0) :: xs) body proof
  | .absent ..,p@(.expression [.symbol "fresh-proof"]) => return [p]
  | .each c name body,.expression (.symbol tag :: args) => do
    let some v := actual.lookup c | throw "unbound collection"
    let some (k,a,xs) := openedMembers actual v | throw "unresolved collection"
    let ps ← match tag,args with
      | "each-proof",ps => pure ps
      | "each-at",shown :: ps => do
        unless (← scopedValue T Γ shown) = ConstructorNames.collLit k a xs do
          throw "the displayed collection differs from the premise"
        pure ps
      | _,_ => throw "missing membership group"
    -- A set shows equal members once. The premise asks at each of their places.
    let visits := PremiseValues.Classes.equality.visits k xs
    unless visits.length = ps.length do throw "wrong number of member proofs"
    let chunks ← (visits.zip ps).mapM fun (x,p) => port Γ ((name,x) :: actual) body p
    if visits.length = xs.length then return chunks.flatten
    return xs.flatMap fun x => ((visits.zip chunks).lookup x).getD []
  | _,_ => throw "unsupported or misplaced premise evidence"
termination_by structural p _ => p

def ports {n : Nat} (Γ : Context n) (actual : List (String × Term n)) (ps : List (ParametricDecode.Hypothesis TypeExpr))
    (rows : List Atom) : Decode (List Atom) := do
  unless ps.length = rows.length do throw "wrong number of premise records"
  return (← (ps.zip rows).mapM fun (p,row) => port T Γ actual p row).flatten

/-- The extra citations after the last premise supply the remaining
domains of the rule. A scoped citation records the types and abstracts
over its local binders. Opening never introduces a new free object. -/
def inhabitant {n : Nat} (Γ : Context n) : Atom → Decode (Term n)
  | .expression [.symbol "inhabitant",v] => scopedValue T Γ v
  | _ => throw "expected an inhabitant citation"

def omitted {n : Nat} (Γ : Context n) (row : MovementTelescopes.Movement)
    (rows : List Atom) (hints : ReceiptAssignment.Clues n) : Option (List (Term n)) := do
  let values ← (rows.drop row.premises.length).mapM fun a => (inhabitant T Γ a).toOption
  ReceiptAssignment.complete T row hints values

def candidates {n : Nat} (Γ : Context n) (q : Query T) (equation : Bool) (label : String)
    (s t : Pattern) (rows : List Atom) :
    List (Ticket T × List (String × Term n) × List (ParametricDecode.Hypothesis TypeExpr)) :=
  ((List.finRange T.source.sites.length).zip T.source.sites).flatMap fun (i,site) =>
    match site.statement with
    | .movement m =>
      if m.producesEquation != equation || m.label != label then [] else
      let names := m.context.map Prod.fst
      let assignments := if ReceiptAssignment.hasOmissions m then
          if h : q.depth = n then
            (omitted T Γ m rows (ReceiptAssignment.inputs (T.atIndex i) (h ▸ q.goal) [])).toList
          else []
        else if rows.length != m.premises.length then []
        else (Match.matchArgs [m.left,m.right] [s,t]).filterMap fun bs => do
          let args ← names.mapM (Match.Bindings.lookup bs)
          readTelescope T.entry (n := n) (fun _ => none)
            (T.atIndex i).telescope Fin.elim0 args
      assignments.filterMap fun xs => do
        let ticket ← ReceiptAssignment.ticket T i Γ [] xs
        guard ((Motion.activate T ticket.citation).result = q)
        return (ticket,names.zip xs,m.premises)
    | .inference _ => []

def rewrite {n : Nat} (Γ : Context n) (q : Query T) (s t : Pattern) (target proof : Atom)
    (direction : String := "rewrite") :
    Decode (Ticket T × List Atom) := do
  let .expression [.symbol "witness",.expression
    (.symbol op :: .grounded (.string label) :: .expression [.symbol "at"] :: out :: rest)] :=
      proof | throw "expected one root rewrite"
  unless op == direction do throw "wrong orientation or kind of rule"
  unless out = target do throw "witness changes the displayed result"
  let rows ← match rest with
    | [] => pure []
    | [.expression (.symbol "premises" :: rows)] => pure rows
    | _ => throw "invalid premise list"
  let [(ticket,assignment,premises)] := candidates T Γ q (direction != "rewrite") label s t rows
    | throw s!"no unique issued occurrence of {label}"
  return (ticket,← ports T Γ assignment premises (rows.take premises.length))

end Mettapedia.Validation.GSLT.MovementReceipt
