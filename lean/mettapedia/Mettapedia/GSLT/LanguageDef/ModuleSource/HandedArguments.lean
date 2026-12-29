module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentNotation

/-!
# Passing omitted judgment arguments through an inference

A field such as `[W:World]` may be left out when its value is
determined by the clause. All omitted inputs of its sort use the
initial value. With no change the conclusion returns that value.
With one change it returns the value given by the changing premise.
A second change, a later implicit read, or mixing the two spellings
requires the fields to be written out.

Collect the omitted positions over the whole clause, including nested
premises, before inserting any arguments. This also keeps local names
from capturing an inserted variable.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Handed

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token packItems subterms elements)
open Notation (makeNode makeList signature Form)
open Notation.Short (span label)

structure Field where
  name : String
  sort : String
  output : Bool
  deriving DecidableEq

structure Entry where
  name : String
  head : Atom
  inputs : List (Option Field)
  outputs : List (Option Field)
  forms : List Form

/-- A structural key for a sort, independent of the source spans. -/
def sortKey (raw : Atom) : Decode String := do
  match ← subterms raw with
  | ("TyBase",[x]) => token x
  | ("TyArrow",[x,y]) => return "(" ++ (← sortKey x) ++ " -> " ++ (← sortKey y) ++ ")"
  | ("TyMultiArrow",[x,y]) => return "(" ++ (← token x) ++ "* -> " ++ (← sortKey y) ++ ")"
  | ("TyColl",[c,x]) => return (← token c) ++ "(" ++ (← sortKey x) ++ ")"
  | ("TyApp",[c,x,more]) =>
    let rest ← (← elements more).mapM fun p => sortKey p.val
    return (← token c) ++ "(" ++ Printer.commas ((← sortKey x) :: rest) ++ ")"
  | ("TyArg",[x]) => sortKey x
  | _ => throw "malformed sort of a judgment field"
termination_by sizeOf raw
decreasing_by all_goals first | exact x.property | exact y.property | exact lt_trans p.property more.property

def field (output : Bool) (arg : Atom) : Decode (Option Field) := do
  match ← node arg with
  | ("JHanded",[name,ty]) => return some ⟨← token name,← sortKey ty,output⟩
  | ("JHanded",_) => throw "malformed implicit judgment field"
  | _ => return none

/-- All optional groups present, or all omitted. The actual field
positions come from the declaration, never from a sign in isolation. -/
def items (full : Bool) (arg : Atom) : Decode (List Notation.Item) := do
  match ← subterms arg with
  | ("JOptional",[inner]) =>
    if !full then return []
    return (← (← elements inner).mapM fun x => items full x.val).flatten
  | ("JNamed",[_]) => return [.place]
  | _ => return [← Notation.item arg]
termination_by sizeOf arg
decreasing_by exact lt_trans x.property inner.property

def entry (row : Atom) : Decode Entry := do
  let (tag, head :: args) ← node (← signature row) | throw "expected a judgment name"
  let fields := match tag with
    | "JInputsPoly" | "JOutputsPoly" | "JStepPoly" | "JPathPoly" | "JEquationPoly" => args.drop 1
    | _ => args
  let (ins,outs) ← match fields with
    | [ins] => pure (← list ins,[])
    | [ins,outs] => pure (← list ins,← list outs)
    | _ => throw "expected the fields of a judgment"
  let inputs ← ins.mapM (field false)
  let outputs ← outs.mapM (field true)
  let forms ← match ← node row with
    | ("JWritten",[_,words]) => do
      let raw ← list words
      let full := Form.mk (← raw.mapM (items true)).flatten
      let short := Form.mk (← raw.mapM (items false)).flatten
      unless full.arity = ins.length + outs.length do throw "wrong number of judgment places"
      if full = short then pure [full] else do
        unless short.arity = ((inputs ++ outputs).filter Option.isNone).length do
          throw "the omitted places of a judgment do not match its implicit fields"
        pure [full,short]
    | _ => pure []
  return ⟨← token head,head,inputs,outputs,forms⟩

def read (rows : List Atom) : Decode (List Entry) := rows.mapM entry

def byForm (known : List Entry) (form : Form) : Decode Atom :=
  match known.filter (fun row => row.forms.contains form) with
  | first :: more =>
    if more.all (·.name == first.name) then .ok first.head
    else .error "several judgments are written with this sign"
  | [] => .error "undeclared judgment notation"

def signed (known : List Entry) (raw : Atom) : Decode Atom := do
  let call ← match ← node raw with
    | ("JSigned",[inner]) => pure inner
    | _ => pure raw
  match ← node call with
  | ("JBinary",[x,op,y]) =>
    return Notation.application (span raw) (← byForm known (.binary (← Notation.sign op))) [x,y]
  | ("JAscribed",[x,op,y,t]) =>
    return Notation.application (span raw) (← byForm known (.ascribed (← Notation.sign op))) [x,y,t]
  | ("JApply",_) => pure call
  | _ => throw "expected a judgment call"

structure Choice where
  sort : String
  before : String
  after : String

/-- Select the only implicit reading for one sort. -/
def choose (asked told supplied : List Field) (names : List String) (sort : String) : Decode Choice := do
  let goals := told.filter (·.sort == sort)
  let tests := asked.filter (·.sort == sort)
  let some input := goals.find? (!·.output)
    | throw "a condition leaves out what the conclusion does not hand on to it"
  let changes := tests.filter (·.output)
  if supplied.any (·.sort == sort) || names.contains input.name || changes.any (names.contains ·.name) then
    throw "a clause that mentions a part writes it everywhere"
  match changes with
  | [] => return ⟨sort,input.name,input.name⟩
  | [out] =>
    unless tests.getLast? = some out do throw "a condition changes what a later one leaves out"
    unless goals.any (·.output) do throw "a condition changes what the conclusion does not hand on"
    return ⟨sort,input.name,out.name⟩
  | _ => throw "several conditions change an omitted part"

abbrev Fill := Field → String

structure Pending where
  omitted : List Field := []
  supplied : List Field := []
  write : Fill → Atom

def exactRow (raw : Atom) : Pending := {write := fun _ => raw}

def assemble (build : List Atom → Atom) (xs : List Pending) : Pending where
  omitted := xs.flatMap Pending.omitted
  supplied := xs.flatMap Pending.supplied
  write fill := build (xs.map (·.write fill))

def insert (site : Atom) (fill : Fill) : List (Option Field) → List Atom → List Atom
  | [],xs => xs
  | none :: rest,x :: xs => x :: insert site fill rest xs
  | none :: _,[] => []
  | some field :: rest,xs =>
    makeNode "CallArg" "CArg" site [makeNode "Pattern" "PVar" site [label site (fill field)]] ::
      insert site fill rest xs

/-- Every field consumes one written argument or one inherited name.
An explicit argument keeps its source tree, including its position. -/
inductive Assignment (site : Atom) (fill : Fill) :
    List (Option Field) → List Atom → List Atom → Prop where
  | empty : Assignment site fill [] [] []
  | written {fs xs ys} (x : Atom) : Assignment site fill fs xs ys →
      Assignment site fill (none :: fs) (x :: xs) (x :: ys)
  | passed {fs xs ys} (f : Field) : Assignment site fill fs xs ys →
      Assignment site fill (some f :: fs) xs
        (makeNode "CallArg" "CArg" site [makeNode "Pattern" "PVar" site [label site (fill f)]] :: ys)

theorem insert_correct (site : Atom) (fill : Fill) (fields : List (Option Field)) (xs : List Atom)
    (width : xs.length + (fields.filterMap id).length = fields.length) :
    Assignment site fill fields xs (insert site fill fields xs) := by
  induction fields generalizing xs with
  | nil =>
    obtain rfl : xs = [] := by simpa using width
    exact .empty
  | cons field fs ih =>
    cases field with
    | none =>
      have bound := List.length_filterMap_le (f := id) (l := fs)
      change xs.length + (fs.filterMap id).length = fs.length + 1 at width
      cases xs with
      | nil => rw [List.length_nil,Nat.zero_add] at width; omega
      | cons x xs =>
        exact .written x (ih xs (by rw [List.length_cons] at width; omega))
    | some field =>
      change xs.length + ((fs.filterMap id).length + 1) = fs.length + 1 at width
      exact .passed field (ih xs (by omega))

theorem Assignment.unique {site : Atom} {fill : Fill} {fields : List (Option Field)} {xs ys : List Atom}
    (ok : Assignment site fill fields xs ys) : ys = insert site fill fields xs := by
  induction ok with
  | empty => rfl
  | written _ _ ih | passed _ _ ih => rw [insert,ih]

#print axioms insert_correct
#print axioms Assignment.unique

def blank (raw : Atom) : Bool := Id.run do
  let .ok ("CArg",[p]) := node raw | return false
  let .ok ("PVar",[x]) := node p | return false
  return (token x).toOption == some "_"

def call (known : List Entry) (negative : Bool) (raw : Atom) : Decode Pending := do
  let normalized ← signed known raw
  let ("JApply",[name,args]) ← node normalized | throw "expected judgment fields"
  let head ← token name
  let some decl := known.find? (·.name == head) | return exactRow normalized
  let fields := if negative then decl.inputs else decl.inputs ++ decl.outputs
  let available := fields.filterMap id
  if available.isEmpty then return exactRow normalized
  let given ← list args
  let given := if negative then (given.reverse.dropWhile blank).reverse else given
  if given.length + available.length != fields.length then
    return {supplied := available, write := fun _ => normalized}
  let write := fun fill => makeNode "JudgmentCall" "JApply" (span raw)
        [name,makeList "[CallArg]" (span args) (insert (span raw) fill fields given)]
  return {omitted := available,write}

def identify : Atom → List String
  | .expression [.symbol "LbnfAstTokenV1",.grounded (.string "Ident"),_,text,_,_,_] =>
    (LbnfDecode.text text).toOption.toList
  | .expression xs => xs.flatMap identify
  | _ => []

/-- A movement premise is a call with the same fields as a judgment. -/
def query (known : List Entry) (raw : Atom) (tag : String) (args : List Atom) : Decode Pending := do
  let (word,body) ← match tag,args with
    | "PrSigned",[c] => pure (none,c)
    | "PrAbsentSigned",[word,c] => pure (some word,c)
    | "PrAbsent",[word,n,xs] => pure (some word,makeNode "JudgmentCall" "JApply" (span raw) [n,xs])
    | _,[n,xs] => pure (none,makeNode "JudgmentCall" "JApply" (span raw) [n,xs])
    | _,_ => throw "malformed movement premise"
  let use ← call known word.isSome body
  if !use.omitted.isEmpty then throw "a condition leaves out what nothing hands on to it"
  let ("JApply",fields) ← node (use.write Field.name) | throw "expected a judgment call"
  let head := if word.isSome then "PrAbsent" else if tag = "PrQuery" then "PrQuery" else "PrNamedQuery"
  return exactRow (makeNode "Premise" head (span raw) (word.toList ++ fields))

def collect (known : List Entry) (raw : Atom) : Decode Pending := do
  match raw with
  | .expression [.symbol "LbnfAstNodeV1",cat,.grounded (.string tag),site,children] =>
    let (_,args) ← subterms (.expression [.symbol "LbnfAstNodeV1",cat,.grounded (.string tag),site,children])
    if tag ∈ ["JApply","JSigned","JBinary","JAscribed"] then return ← call known false raw
    if tag = "JPAbsent" then
      let [word,c] := args | throw "malformed negative premise"
      let use ← call known true c
      return {use with write := fun fill => makeNode "JudgmentPremise" tag site [word,use.write fill]}
    if tag ∈ ["PrSigned","PrAbsentSigned","PrNamedQuery","PrQuery","PrAbsent"] then
      return ← query known raw tag (args.map Subtype.val)
    if tag ∈ ["JPCall","JPWith","JPFresh","JPFreshWith","PrForAll"] then
      return assemble (fun xs => .expression [.symbol "LbnfAstNodeV1",cat,.grounded (.string tag),site,
        packItems xs]) (← args.mapM fun x => collect known x.val)
    return exactRow raw
  | .expression [.symbol "LbnfAstListV1",cat,site,children] =>
    let args ← elements (.expression [.symbol "LbnfAstListV1",cat,site,children])
    return assemble (fun xs => .expression [.symbol "LbnfAstListV1",cat,site,packItems xs])
      (← args.mapM fun x => collect known x.val)
  | _ => return exactRow raw
termination_by sizeOf raw
decreasing_by all_goals exact x.property

def inference (known : List Entry) (row : Atom) : Decode Atom := do
  let (tag,args) ← node row
  let some goal := args.getLast? | throw "inference without a conclusion"
  let told ← call known false goal
  let asked ← args.dropLast.mapM (collect known)
  let need := asked.flatMap Pending.omitted
  let supplied := told.supplied ++ asked.flatMap Pending.supplied
  let sorts := ((told.omitted ++ need).map Field.sort).eraseDups
  let choices ← sorts.mapM (choose need told.omitted supplied (args.tail.flatMap identify))
  let fill : Fill := fun field =>
    match choices.find? (·.sort == field.sort) with
    | some c => if field.output then c.after else c.before
    | none => field.name
  return makeNode "InferenceRow" tag (span row) (asked.map (·.write fill) ++ [told.write fill])

def movement (known : List Entry) (row : Atom) : Decode Atom := do
  let (tag,args) ← node row
  let parts ← args.mapM (collect known)
  if parts.any (fun p => !p.omitted.isEmpty) then throw "a condition leaves out what nothing hands on to it"
  let kind := match tag.toList with
    | 'E' :: 'q' :: _ => "EquationRow"
    | _ => "RewriteRow"
  return makeNode kind tag (span row)
    (parts.map (·.write Field.name))

end Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Handed
