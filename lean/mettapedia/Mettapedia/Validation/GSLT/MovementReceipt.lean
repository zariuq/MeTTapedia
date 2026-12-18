module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionNative
public import Mettapedia.Validation.GSLT.DependentMovement
public import Mettapedia.Validation.GSLT.ModuleTree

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

def parse (text : String) : Decode (List Atom) := do
  let forms ← Mettapedia.Languages.MeTTa.PLeaTTa.Source.Runtime.parseProgram text
  forms.mapM CheckJudgmentSources.importAtom

def natural : Atom → Decode Nat
  | .grounded (.int i) => if i < 0 then throw "negative position" else return i.toNat
  | _ => throw "expected a position"

def kind : String → Decode CollType
  | "Vec" => return .vec
  | "HashSet" => return .hashSet
  | "HashBag" => return .hashBag
  | _ => throw "unknown collection family"

def typeOf : Atom → Decode (Term 0)
  | .grounded (.string name) => do
    let some a := types T.entry name | throw s!"unknown sort {name}"
    return a
  | .expression [.symbol k,a] => return ConstructorNames.collTy (← kind k) (← typeOf a)
  | _ => throw "expected a closed sort"
termination_by structural a => a

def ends : Atom → Decode (Term 0 × Term 0)
  | .expression [.symbol "sorts",a,b] => return (← typeOf T a,← typeOf T b)
  | a => do
    let t ← typeOf T a
    return (t,t)

mutual
def value : Atom → Decode (Pattern × Term 0)
  | .expression (.grounded (.string label) :: args) => do
    let fields ← values args
    let some v := readHead T.entry label (fields.map Prod.snd)
      | throw s!"invalid constructor application {label}"
    return (.apply label (fields.map Prod.fst),v)
  | .expression (.expression [.symbol label,elem] :: args) => do
    let k ← kind label
    let a ← typeOf T elem
    let fields ← values args
    return (.collection k (fields.map Prod.fst) none,ConstructorNames.collLit k a (fields.map Prod.snd))
  | _ => throw "expected a closed object"
termination_by structural t => t

def values : List Atom → Decode (List (Pattern × Term 0))
  | [] => return []
  | x :: xs => return (← value x) :: (← values xs)
termination_by structural ts => ts
end

def endpoint (a : Term 0) (v : Atom) : Decode (Pattern × Motion.Endpoint 0) := do
  let (p,x) ← value T v
  let some formed := Objects.admitWith T.entry .nil p a (propose T.entry (Motion.allowance T.entry))
    | throw "ill-typed displayed endpoint"
  unless formed.value = x do throw "displayed annotation disagrees with its receiving telescope"
  return (p,⟨a,x⟩)

/-- The indicated membership groups must be present in their own
positions. Native calls will also compare every typed child in order. -/
def port (actual : List (String × Term 0)) :
    ParametricDecode.Hypothesis TypeExpr → Atom → Decode (List Atom)
  | .proving k [] _ _ _,proof@(.expression [.symbol "prove",_,_,.symbol op,_,_]) => do
    unless (k == .path && op == "~>*") || (k == .holds .step && op == "~>") do
      throw "wrong computation at a premise"
    return [proof]
  | .each c name body,.expression (.symbol "each-proof" :: ps) => do
    let some v := actual.lookup c | throw "unbound collection"
    let some (k,_,xs) := ConstructorNames.unfoldCollLit v | throw "unresolved collection"
    let visits := PremiseValues.Classes.equality.visits k xs
    unless visits.length = ps.length do throw "wrong number of member proofs"
    let chunks ← (visits.zip ps).mapM fun (x,p) => port ((name,x) :: actual) body p
    return chunks.flatten
  | _,_ => throw "unsupported or misplaced premise evidence"
termination_by structural p _ => p

def ports (actual : List (String × Term 0)) (ps : List (ParametricDecode.Hypothesis TypeExpr))
    (rows : List Atom) : Decode (List Atom) := do
  unless ps.length = rows.length do throw "wrong number of premise records"
  return (← (ps.zip rows).mapM fun (p,row) => port actual p row).flatten

def candidates (q : Query T) (label : String) (s t : Pattern) :
    List (Ticket T × List (String × Term 0) × List (ParametricDecode.Hypothesis TypeExpr)) :=
  (List.finRange T.source.sites.length).flatMap fun i =>
    match (T.original i).statement with
    | .movement m =>
      if m.producesEquation || m.label != label then [] else
      (Match.matchArgs [m.left,m.right] [s,t]).filterMap fun bs => do
        let names := m.context.map Prod.fst
        let args ← names.mapM (Match.Bindings.lookup bs)
        let xs ← readTelescope T.entry (n := 0) (fun _ => none)
          (T.atIndex i).telescope Fin.elim0 args
        let ticket ← Motion.issue T (Motion.allowance T.entry) i .nil [] xs
        guard ((Motion.activate T ticket.citation).result = q)
        return (ticket,names.zip xs,m.premises)
    | .inference _ => []

def rewrite (q : Query T) (s t : Pattern) (target proof : Atom) :
    Decode (Ticket T × List Atom) := do
  let .expression [.symbol "witness",.expression
    (.symbol "rewrite" :: .grounded (.string label) :: .expression [.symbol "at"] :: out :: rest)] :=
      proof | throw "expected one root rewrite"
  unless out = target do throw "witness changes the displayed result"
  let [(ticket,assignment,premises)] := candidates T q label s t
    | throw s!"no unique issued occurrence of {label}"
  let rows ← match rest with
    | [] => pure []
    | [.expression (.symbol "premises" :: rows)] => pure rows
    | _ => throw "invalid premise list"
  return (ticket,← ports assignment premises rows)

end Mettapedia.Validation.GSLT.MovementReceipt
