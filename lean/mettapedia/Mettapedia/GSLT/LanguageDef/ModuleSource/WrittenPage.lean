module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseReadings
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseReadings

/-!
# Resolving the notation of a page before checking its declarations

Keep the original order of the sections. Only the syntax of an
earlier theory used by the current one is inherited. A malformed
clause invalidates its owner and every use of it. An unrelated
theory in the same file can still be selected.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseWords
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token)

def Part.rows (p : Part) : List Words := (divide ";" p.body).filter (!·.isEmpty)

def Part.isLayer (p : Part) := p.header.contains "Layer" && p.header.contains "::="

def Part.kind (p : Part) : Option Section :=
  if p.isLayer then some .rewrites else
  match p.header.getLast? with
  | some "Rewrites" => some .rewrites
  | some "Equations" => some .equations
  | some "Inferences" => some .inferences
  | _ => none

def braced (header : Words) (contents : String) := code header ++ " { " ++ contents ++ " }"

def rowText (xs : List String) : String := String.intercalate " " (xs.map (· ++ ";"))

def spelling (row : Words) := row.contains "::="

def Part.notation (p : Part) : String := Id.run do
  let some word := p.header.getLast? | return ""
  if word == "Terms" || word == "Judgments" then return braced [word] (code p.body)
  return ""

def Part.localForms (p : Part) (v : Vocabulary) : Decode Vocabulary := do
  let mut js := v.judgments
  for row in p.rows.filter spelling do
    let head :: "::=" :: fields := row | throw "expected a local judgment spelling"
    let items := fields.map fun x =>
      if x == "_" then Judgments.Notation.Item.place else
      Judgments.Notation.Item.word ((Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Notation.quotedLiteral x).getD x)
    let f := Judgments.Notation.Form.mk items
    let some j := js.find? (·.head == head) | throw s!"no judgment {head}"
    unless (j.columns f.arity).isSome do throw s!"incorrect number of places in {head}"
    js := js.map fun a => if a.head == head then {a with forms := f :: a.forms} else a
  return {v with judgments := js}

def Part.references (p : Part) : Words :=
  if p.isLayer then p.header.takeWhile (· != "Layer") else p.header.dropLast

structure Owner where
  label : String
  source : Part
  parts : List Part
  deriving Repr

structure Page where
  header : Words
  theories : List Owner
  entry : Words
  attachments : List Part := []
  deriving Repr

def page (text : String) : Decode Page := do
  let [file] ← sections (← scan text) | throw "expected a module"
  unless file.header.contains "Module" do throw "missing module name"
  let mut owners := #[]
  let mut entry := []
  let mut attachments := #[]
  for piece in ← sections file.body do
    match piece.header with
    | "Theory" :: key :: _ =>
      unless attachments.isEmpty do throw "a theory must precede the module's strategies and families"
      owners := owners.push ⟨key,piece,← sections piece.body⟩
    | "Strategy" :: _ | "Family" :: _ =>
      -- These declarations are independent of the vocabulary pass. Keep
      -- their original scope, order and tokens for the full grammar.
      attachments := attachments.push piece
    | _ =>
      unless piece.body.isEmpty do throw s!"unexpected section {code piece.header}"
      entry := piece.header
  return ⟨file.header,owners.toList,entry,attachments.toList⟩

def Page.trailing (p : Page) : List String :=
  p.attachments.map (fun x => braced x.header (code x.body)) ++ [code p.entry]

#guard ((page "Module M { Theory T {} Strategy A for T { Given { a(_); } } Family D { i = 3; } theory T }").toOption.map
  Page.trailing) == some ["Strategy A for T { Given { a ( _ ) ; } }","Family D { i = 3 ; }","theory T"]
#guard (page "Module M { Family D {} Theory T {} }").toOption.isNone

/-- Only notation declarations enter the first pass. Their constructors,
parameters and signs are read by the core grammar. -/
def Page.notation (p : Page) : String :=
  let declarations := p.theories.filterMap fun owner =>
    let rows := (owner.parts.map Part.notation).filter (!·.isEmpty)
    if rows.isEmpty then none else
      some (braced ["Theory",owner.label] (String.intercalate " " rows))
  braced p.header (String.intercalate " " declarations)

def sectionsOf (tree : Atom) : Decode (List (String × List Atom)) := do
  let (_,_,ts,_,_) ← LbnfDecode.fileFields tree
  (← list ts).mapM fun theory => do
    let ("MTheory",[key,_,expr]) ← node theory | throw "expected theory"
    let ("MBlocks",[first,more]) ← node expr | throw "expected notation declarations"
    return (← token key, first :: (← list more))

def Vocabulary.join (l r : Vocabulary) : Vocabulary :=
  ⟨(l.constructors ++ r.constructors).eraseDups,l.judgments ++ r.judgments,
    l.ranks ++ r.ranks,l.sequences ++ r.sequences,none⟩

/-- The context of each rewrite belongs to that name. A toll on a
different rewrite must not inherit its variables. -/
abbrev Contexts := List (String × Types)

def Part.held (p : Part) : Types := Id.run do
  unless p.isLayer do return []
  let words := (p.header.dropWhile (· != "::=")).drop 1
  -- The second field names the purse. A name on the first field
  -- belongs only to the syntax of the pair.
  let some i := (positions ":" words).getLast? | return []
  if i == 0 then return []
  let some key := words[i-1]? | return []
  let some ty := words[i+1]? | return []
  return if name key && name ty then [(key,ty)] else []

def declarations (row : Words) : Contexts := Id.run do
  let some h := (headers row).head? | return []
  let heads := if h.turnstile then [h.before] else divide "," h.before
  return heads.filterMap fun xs => do
    let key ← xs.head?
    return (key,explicit xs)

def Part.declared (p : Part) (earlier : Contexts) : Contexts :=
  if p.isLayer then earlier.map fun (x,fields) => (x,p.held ++ fields)
  else if p.kind == some .rewrites then earlier ++ p.rows.flatMap declarations
  else earlier

def Part.contextFor (p : Part) (known : Contexts) (row : Words) : Types := Id.run do
  unless p.isLayer do return []
  let scopes := (declarations row).filterMap fun (x,_) => known.lookup x
  let common := (scopes.head?.getD []).filter fun x => scopes.all (·.contains x)
  return p.held ++ common

section
private def paying : Part :=
  ⟨["Layer","Paid",".","Account","::=","Task","R",":","Purse"],[]⟩

#guard paying.contextFor [("Buy",[("n","Number")]),("List",[("n","Item")])]
  ["Buy",":","n","and","R","~>","R"] == [("R","Purse"),("n","Number")]
#guard paying.contextFor [("List",[("n","Item")])]
  ["Buy",":","n","and","R","~>","R"] == [("R","Purse")]
#guard (Part.mk ["Layer","Paid",".","Account","::=","x",":","Task","R",":","Purse"] []).held ==
  [("R","Purse")]
#guard paying.contextFor [("Buy",[("n","Number")]),("List",[("n","Item")])]
  ["Buy",",","List",":","R","~>","R"] == [("R","Purse")]
end

def Part.render (p : Part) (v : Vocabulary) (known : Contexts) : Decode String := do
  match p.kind with
  | some kind =>
    let v ← if kind == .inferences then p.localForms v else pure v
    let lines ← (p.rows.filter (!spelling ·)).mapM fun row => clause v kind (p.contextFor known row) row
    return braced p.header (rowText lines)
  | none =>
    if p.header.getLast? == some "Terms" then
      let constructors := p.rows.filter (fun row => row.head? != some "lists")
      return braced p.header (rowText (constructors.map code))
    return braced p.header (code p.body)

def parentNames : Words → Words
  | q :: "." :: t :: rest => (q ++ "." ++ t) :: parentNames rest
  | x :: rest => if name x then x :: parentNames rest else parentNames rest
  | [] => []

def Owner.parents (o : Owner) : Words :=
  o.parts.flatMap (fun p => parentNames p.references)

abbrev SyntaxScope := List (String × Vocabulary)

/-- Assemble the visible vocabulary in declaration order. A qualified
reference selects one imported theory without adding sibling syntax. -/
def Page.vocabularies (p : Page) (tree : Atom) (imports : SyntaxScope) : Decode SyntaxScope := do
  let rows ← sectionsOf tree
  let mut seen : SyntaxScope := []
  for owner in p.theories do
    let parents := owner.parents.filterMap fun n => (seen ++ imports).lookup n
    let v ← ((rows.lookup owner.label).getD []).foldlM extend (parents.foldl Vocabulary.join {})
    seen := (owner.label,v) :: seen
  return seen

structure Output where
  text : String
  errors : List (String × String)
  entry : Option String
  deriving Repr

def Output.accept (o : Output) (pick : Option String) : Decode String := do
  if let some owner := pick <|> o.entry then
    if let some err := o.errors.lookup owner then throw err
  return o.text

theorem Output.unchanged {o : Output} {pick data} (ok : o.accept pick = .ok data) : data = o.text := by
  unfold accept at ok
  split at ok
  · split at ok
    · contradiction
    · cases ok; rfl
  · cases ok; rfl

/-- A clause is elaborated before the grammar of any sibling can
contribute words. An inherited error is carried with the scope.
The reduced text is submitted to the ordinary grammar only for
selections which passed all of these checks. -/
def Page.read (p : Page) (tree : Atom) (imports : SyntaxScope := []) : Decode Output := do
  let seen ← p.vocabularies tree imports
  let mut scopes : List (String × Contexts) := []
  let mut errors : List (String × String) := []
  let mut out := #[]
  for owner in p.theories do
    let some v := seen.lookup owner.label | throw s!"missing vocabulary of {owner.label}"
    let v := {v with priorities := some ⟨Priorities.ofDeclaration v.ranks,rfl⟩}
    let inherited := owner.parents.findSome? (fun n => errors.lookup n)
    let mut lines := #[]
    let mut failed := inherited
    let mut contexts := (owner.parents.filterMap (fun n => scopes.lookup n)).flatten
    for part in owner.parts do
      match part.render v contexts with
      | .ok text => lines := lines.push text
      | .error problem =>
        if failed.isNone then failed := some problem
        lines := lines.push (braced part.header "")
      contexts := part.declared contexts
    scopes := (owner.label,contexts) :: scopes
    if let some problem := failed then errors := (owner.label,problem) :: errors
    out := out.push (braced owner.source.header (String.intercalate " " lines.toList))
  let entry := if p.entry.head? == some "theory" then p.entry[1]? else none
  return ⟨braced p.header (String.intercalate " " (out.toList ++ p.trailing)),errors,entry⟩

end Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseWords
