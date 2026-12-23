module

public import Mettapedia.Tools.Formats.MeTTa.Induction
public import Mettapedia.Validation.MeTTa.Relay.TransparentComparison

/-!
# Reading a family block

Use the receiver's natural-number basis. A supplied induction report
must refer to the exact declaration, including constructor order.
A bare declaration needs no report: the reader computes the path
proposal and submits it to the same validation judgment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.MeTTa.SignatureFormation

open Mettapedia.Languages.MeTTa.Relay.InductionArticle
open Mettapedia.Languages.MeTTa.Relay.SignatureFormation
open Mettapedia.Validation.MeTTa.Relay.SignatureFormation
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily.Paths
open Mettapedia.Tools.Formats.MeTTa.Induction

inductive Verdict where
  | formed
  | checked
  | abstracted
  | interpreted
  | computes
  | agrees
  | expansionLimit
  | conflict
  | malformed
  | tooLarge
  | outside
  | unknown
  | unresolved

inductive Use where
  | operator (n : Nat)
  | reference

abbrev Sizes := String → Option Use

def base : Sizes
  | "Nat" | "zero" => some (.operator 0)
  | "succ" => some (.operator 1)
  | _ => none

def extend (s : Sizes) (x : String) (role : Use) : Sizes :=
  fun y => if y == x then some role else s y

def reserved (x : String) : Bool :=
  ["Pi","Sigma","Lam","Pair","App","Ann","Id","Refl","Fst","Snd","J","IndG","Ref",
   "Definition","Opaque","idx","Sort","Number","String","Bool","Unit","Code","quote",
   "CodeApp","Unquote","fn","Closure","ctx","Contextual","Params","Indices","Cases",
   "Case","Inductive","Constructors"].contains x

def width : {n : Nat} → Term n → Nat
  | _, .pi _ b => width b + 1
  | _, _ => 0

def requireSome {A : Type} (why : Verdict) : Option A → Except Verdict A
  | none => .error why
  | some a => .ok a

def readOptions (value : J) : Except Verdict ReviewOptions := do
  if let some [.str "Levels",limit,recursion,carrier,motive] := items value then
    let level (j : J) : Except Verdict Nat := do
      let i ← requireSome .outside j.getNat?.toOption
      if i >= 2^63-1 then throw .outside
      return i
    return ⟨← requireSome .outside limit.getNat?.toOption,
      ⟨.const (← level recursion), .const (← level carrier), .const (← level motive)⟩⟩
  return ⟨← requireSome .outside value.getNat?.toOption,⟨.const 0,.const 0,.const 0⟩⟩

/-- The dependent syntax uses curried applications, whereas a named
constructor in the source must have its entire spine. Check that
distinction before lowering, including partial applications of a
higher-order argument. -/
def surfaceUsing (ground : Bool) (eliminate : Elimination) (s : Sizes) : Nat → J → Except Verdict Unit
  | 0,_ => .error .outside
  | _,.bool _ => if ground then .ok () else .error .outside
  | _,.str x =>
    if ground && (x == "Unit" || x == "Bool") then .ok () else if reserved x then .error .outside else
    match s x with
    | some (.operator 0) => .ok ()
    | some _ => .error .malformed
    | none => .error .unknown
  | fuel+1,input => do
    if ground && input == .arr #[] then return ()
    let .str tag :: args ← requireSome .outside (items input) | throw .outside
    match tag,args with
    | "idx",[i] => discard (requireSome .outside i.getNat?.toOption)
    | "Sort",[i] =>
      let level ← requireSome .outside i.getNat?.toOption
      if level >= 2^63-1 then throw .outside
    | "IndG",_ =>
      let (_,ordered) ← requireSome .outside (primitive eliminate args)
      ordered.forM (surfaceUsing ground eliminate s fuel)
    | "Ref", .str name :: operands =>
      match s name with
      | some .reference => operands.forM (surfaceUsing ground eliminate s fuel)
      | some (.operator _) => throw .malformed
      | none => throw .unknown
    | "Pi",[_,_] | "Sigma",[_,_] | "App",[_,_] | "Ann",[_,_] | "Pair",[_,_] | "Id",[_,_,_]
    | "J",[_,_,_,_,_,_] | "Fst",[_] | "Snd",[_] | "Refl",[_] | "Lam",[_] | "Lam",[_,_] =>
      args.forM (surfaceUsing ground eliminate s fuel)
    | _,_ => do
      if reserved tag || args.isEmpty then throw .outside
      let .operator k ← requireSome .unknown (s tag) | throw .malformed
      if k != args.length then throw .malformed
      args.forM (surfaceUsing ground eliminate s fuel)

def surfaceWith := surfaceUsing false

def surface := surfaceWith (fun _ => none)

def telescopeTerm (fuel : Nat) (body : J) : Option (Term 0) :=
  ATm.erase <$> readAnnotated false true fuel 0 body

def familyRow (fuel : Nat) (s : Sizes) (family : DeclName)
    (arity params : Nat) (j : J) : Except Verdict (String × Entry) := do
  let [.str label,body] ← requireSome .outside (items j) | throw .outside
  if reserved label then throw .conflict
  surface s fuel body
  let T ← requireSome .outside (telescopeTerm fuel body)
  let plan ← requireSome .malformed (fields family arity params T)
  return (label,⟨Lean.Name.mkSimple label,T,plan.drop params⟩)

/-- Compare scoped telescopes, not the spelling of an application
spine. Both surfaces are checked in the same context. In particular
a bare name is not allowed in place of a reference. No definition
is unfolded and no two merely convertible terms are identified. -/
def report (fuel : Nat) (s withType : Sizes) (x : String) (params : J)
    (kind : Term 0) (rows : List (String × Entry)) (j : J) : Except Verdict (List Entry) := do
  let [.str "Induction",.str name,value] ← requireSome .outside (items j) | throw .outside
  let [.str "Inductive",p,K,c] ← requireSome .outside (items value) | throw .outside
  let .str "Constructors" :: entries ← requireSome .outside (items c) | throw .outside
  if name != x || params != p || entries.length != rows.length then throw .conflict
  if !(surface s fuel K).isOk || telescopeTerm fuel K != some kind then throw .conflict
  (rows.zip entries).mapM fun ((label,row),b) => do
    let [.str n,T,printed] ← requireSome .outside (items b) | throw .outside
    if label != n then throw .conflict
    if !(surface withType fuel T).isOk || telescopeTerm fuel T != some row.body then throw .conflict
    let .str "Fields" :: qs ← requireSome .outside (items printed) | throw .outside
    return {row with printed := ← requireSome .outside (qs.mapM (position fuel))}

def declaration (fuel : Nat) (s : Sizes) (entry : J) : Except Verdict (Sizes × Article) := do
  let (source,attached) := match items entry with
    | some [.str "WithPaths",d,j] => (d,some j)
    | _ => (entry,none)
  let [.str ":",.str name,value] ← requireSome .outside (items source) | throw .outside
  if reserved name || (s name).isSome then throw .conflict
  let [.str "Inductive",k,kind,c] ← requireSome .outside (items value) | throw .outside
  let .str "Constructors" :: rows ← requireSome .outside (items c) | throw .outside
  let params ← requireSome .outside k.getNat?.toOption
  let label := Lean.Name.mkSimple name
  surface s fuel kind
  let K ← requireSome .outside (telescopeTerm fuel kind)
  let n ← requireSome .malformed (arity K)
  if params > n then throw .malformed
  let withType := extend s name (.operator n)
  let entries ← rows.mapM (familyRow fuel withType label n params)
  let visible ← entries.foldlM (fun prior (x,e) => do
    if (prior x).isSome then throw .conflict
    return extend prior x (.operator (width e.body))) withType
  let claims ← match attached with
    | none => pure (entries.map Prod.snd)
    | some r => report fuel s withType name k K entries r
  return (visible,⟨label,params,K,claims⟩)

def written (fuel : Nat) (s : Sizes) (a : J) : Except Verdict (ATm Nat 0) := do
  surface s fuel a
  requireSome .outside (readAnnotated true true fuel 0 a)

def lineItem (fuel : Nat) (s : Sizes) (j : J) : Except Verdict (Sizes × Item) := do
  if let some [.str ":",.str name,value] := items j then
    if let some [.str tag,T,t] := items value then
      if tag == "Definition" || tag == "Opaque" then
        if reserved name || (s name).isSome then throw .conflict
        let b : Mettapedia.Languages.MeTTa.Relay.SignatureFormation.Binding :=
          ⟨Lean.Name.mkSimple name,← written fuel s T,← written fuel s t,tag == "Opaque"⟩
        return (extend s name .reference, .definition b)
  let (next,d) ← declaration fuel s j
  return (next,.family d)

def block (fuel : Nat) : Sizes → List J → Except Verdict (Sizes × List Item)
  | s,[] => .ok (s,[])
  | s,j::js => do
    let (t,d) ← lineItem fuel s j
    let (v,ds) ← block fuel t js
    return (v,d::ds)

def failed : Stop → Verdict
  | .query | .body _ | .kind _ | .fields _ => .unresolved
  | .clash _ => .conflict
  | .shape _ => .malformed
  | .large _ => .tooLarge
  | .unknown _ => .unknown

def bindings : Item → Except Verdict Mettapedia.Languages.MeTTa.Relay.SignatureFormation.Binding
  | .family _ => .error .outside
  | .definition b => .ok b

def examine (fuel : Nat) (args : List J) : Except Verdict Verdict := do
  let [n,m,input,defs,lhs,rhs,T] := args | throw .outside
  let budget ← readOptions n
  let space ← requireSome .outside m.getNat?.toOption
  let .str "Declarations" :: frozen ← requireSome .outside (items input) | throw .outside
  let .str "Declarations" :: rows ← requireSome .outside (items defs) | throw .outside
  if rows.isEmpty then throw .outside
  let (s,ds) ← block fuel base frozen
  let (t,body) ← block fuel s rows
  let bs ← body.mapM bindings
  let c : Mettapedia.Languages.MeTTa.Relay.TransparentComparison.Comparison :=
    ⟨← written fuel t lhs,← written fuel t rhs,← written fuel t T⟩
  let bill := Mettapedia.Languages.MeTTa.Relay.ExpansionCost.charge c (fun _ => 1) bs
  if space < bill then throw .expansionLimit
  match Mettapedia.Validation.MeTTa.Relay.TransparentComparison.replay budget ds bs c with
  | .ok _ => return .agrees
  | .error e => throw (failed e)

def reviewInput (fuel : Nat) (j : J) : Except Verdict Verdict := do
  if let some (.str "CompareDefinitions" :: args) := items j then
    return ← examine fuel args
  let .str "Formation" :: limit :: input :: extra ← requireSome .outside (items j) | throw .outside
  let budget ← readOptions limit
  let .str "Declarations" :: rows ← requireSome .outside (items input) | throw .outside
  if rows.isEmpty && extra.isEmpty then throw .outside
  let (s,ds) ← block fuel base rows
  let queries ← extra.mapM fun request => do
    let [.str "Has",t,T] ← requireSome .outside (items request) | throw .outside
    return Claim.mk (← written fuel s T) (← written fuel s t)
  match Mettapedia.Validation.MeTTa.Relay.SignatureFormation.replay budget ds queries with
  | .ok _ => return if queries.isEmpty then .formed else .checked
  | .error why => throw (failed why)

def Verdict.print : Verdict → String
  | .formed => "Formed"
  | .checked => "Checked"
  | .abstracted => "Abstracted"
  | .interpreted => "Interpreted"
  | .computes => "Computes"
  | .agrees => "Agrees"
  | .expansionLimit => "ExpansionLimit"
  | .conflict => "Conflict"
  | .malformed => "BadShape"
  | .tooLarge => "TooLarge"
  | .unknown => "UnknownName"
  | .unresolved => "Unresolved"
  | .outside => "Outside"

end Mettapedia.Tools.Formats.MeTTa.SignatureFormation
