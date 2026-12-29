module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.HandedArguments
public import Mettapedia.GSLT.LanguageDef.ModuleSource.DefinitionSyntax

/-!
# Judgment spellings in the scope of a theory

An operator sign refers to a declaration in a selected base or the
current block. A clause with several heads is expanded before resolving
its spelling so that even an unnamed clause has a stable source label.
Local spelling declarations take precedence inside their own block.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseScope

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token subterms elements)
open Judgments.Notation (makeNode makeList inferenceRows)
open Judgments.Notation.Short (span)

structure Visible where
  judgments : List Judgments.Handed.Entry := []
  constructors : List (String × Nat) := []

abbrev Environment := List (String × Visible)

def inferences (known : List Judgments.Handed.Entry) (rows : Atom) : Decode (List Atom) := do
  let mut forms := []
  let mut result := #[]
  for raw in ← list rows do
    match ← Judgments.Notation.declaration raw with
    | some (head,form) =>
      unless result.isEmpty do throw "judgment notation must precede the inferences using it"
      forms ← Judgments.Notation.register forms form head
    | none =>
      for row in ← inferenceRows raw do
        let normalized ← if forms.isEmpty then pure row else Judgments.Notation.lower forms row
        result := result.push (← Judgments.Handed.inference known normalized)
  return result.toList

/-- Resolve a list notation using the names of the current application.
Only the syntax of a clause can use the delimiters. The constructor
telescope is the same with or without the notation. -/
def terms (known : Visible) (rows : Atom) : Decode (Visible × List Atom) := do
  let mut names := known.constructors
  let mut out := #[]
  let mut uses := #[]
  for row in ← list rows do
    let (tag,args) ← node row
    if tag == "TLists" || tag == "TListsSep" then
      let word :: _ :: cons :: nil :: _ := args | throw "malformed list notation"
      unless (← token word) == "lists" do throw "expected lists"
      uses := uses.push (← LbnfDecode.priorityName cons,2)
      uses := uses.push (← LbnfDecode.priorityName nil,0)
    else
      out := out.push row
      if tag.startsWith "TDecl" || tag.startsWith "TPoly" then
        let label :: rest := args | throw "constructor missing its label"
        let some params := rest[if tag.startsWith "TPoly" then 1 else 0]? | throw "missing constructor fields"
        names := (← LbnfDecode.operator label,(← list params).length) :: names
  for (key,n) in uses do
    let some arity := names.lookup key | throw s!"lists name a constructor that the theory does not have: {key}"
    unless arity == n do throw s!"the list constructor {key} needs {n} fields"
  return ({known with constructors := names},out.toList)

def sectionOf (known : Visible) (entry : Atom) : Decode (Visible × Atom) := do
  let site := span entry
  let write := fun tag kind rows => makeNode "Block" tag site [makeList kind site rows]
  match ← node entry with
  | ("BTerms",[rows]) =>
    let (visible,entries) ← terms known rows
    return (visible,write "BTerms" "[TermDecl]" entries)
  | ("BJudgments",[rows]) =>
    let declarations ← Judgments.Handed.read (← list rows)
    return ({known with judgments := declarations ++ known.judgments},entry)
  | ("BInferences",[rows]) =>
    return (known,write "BInferences" "[InferenceRow]" (← inferences known.judgments rows))
  | ("BRewrites",[rows]) =>
    return (known,write "BRewrites" "[RewriteRow]" (← (← list rows).mapM (Judgments.Handed.movement known.judgments)))
  | ("BEquations",[rows]) =>
    return (known,write "BEquations" "[EquationRow]" (← (← list rows).mapM (Judgments.Handed.movement known.judgments)))
  | _ => return (known,entry)

def sections (initial : Visible) (first more : Atom) : Decode (Visible × List Atom) := do
  let mut known := initial
  let mut result := #[]
  for item in first :: (← list more) do
    let (after,out) ← sectionOf known item
    known := after
    result := result.push out
  let head :: tail := result.toList | throw "missing first declaration"
  return (known,[head,makeList "[Block]" (span more) tail])

/-- Environments follow the edges of the expression. They do not
accumulate the notation of unrelated siblings. A let binding is local
to the body, while a join inherits the spellings of both components. -/
def expression (lib vars : Environment) (raw : Atom) : Decode (Visible × Atom) := do
  let make := fun tag fields => makeNode "Expr" tag (span raw) fields
  match ← subterms raw with
  | ("MRef",[x]) => return ((vars.lookup (← token x)).getD {},raw)
  | ("MApply",[path,args]) =>
    let rows ← (← elements args).mapM (fun arg => expression lib vars arg.val)
    let declarations ← match ← node path with
      | ("MPathOne",[x]) => pure ((lib.lookup (← token x)).getD {})
      | _ => pure {}
    return (declarations,make "MApply" [path,makeList "[Expr]" (span args) (rows.map Prod.snd)])
  | ("MJoin",[l,r]) =>
    let (lhs,x) ← expression lib vars l
    let (rhs,y) ← expression lib vars r
    return (⟨lhs.judgments ++ rhs.judgments,lhs.constructors ++ rhs.constructors⟩,make "MJoin" [x,y])
  | ("MLet",[name,value,body]) =>
    let (given,v) ← expression lib vars value
    let (output,b) ← expression lib ((← token name,given) :: vars) body
    return (output,make "MLet" [name,v,b])
  | ("MExtend",[parent,first,more]) =>
    let (base,e) ← expression lib vars parent
    let (seen,blocks) ← sections base first more
    return (seen,make "MExtend" (e :: blocks))
  | ("MBlocks",[first,more]) =>
    let (seen,blocks) ← sections {} first more
    return (seen,make "MBlocks" blocks)
  | (tag,_) => throw s!"unexpected expression {tag}"
termination_by sizeOf raw
decreasing_by
  all_goals
    first
    | exact lt_trans arg.property args.property
    | exact l.property
    | exact r.property
    | exact value.property
    | exact body.property
    | exact parent.property

def theories (items : List Atom) : Decode (List Atom) := do
  let mut lib : Environment := []
  let mut result := #[]
  for item in items do
    let ("MTheory",[name,params,body]) ← node (← DefinitionSyntax.theory item)
      | throw "expected a theory declaration"
    let vars ← (← list params).mapM fun p => do
      let ("MParam",[key,path]) ← node p | throw "expected a theory parameter"
      let signature ← match ← node path with
        | ("MPathOne",[x]) => pure ((lib.lookup (← token x)).getD {})
        | _ => pure {}
      return (← token key,signature)
    let (known,normalized) ← expression lib vars body
    lib := (← token name,known) :: lib
    result := result.push (makeNode "TheoryDecl" "MTheory" (span item) [name,params,normalized])
  return result.toList

end Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseScope
