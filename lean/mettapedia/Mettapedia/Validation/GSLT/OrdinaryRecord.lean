module

public import Mettapedia.Validation.GSLT.OrdinaryRecordOrigins
public import Mettapedia.Validation.GSLT.InferenceOrder
public import Mettapedia.Validation.GSLT.TelescopeRecordSignature

/-!
# Constructor and judgment signatures of ordinary modules

Each constructor has one row at its source ordinal. The argument
columns pair the written binder hints with the checked domains. The
congruence flag belongs to the individual column. A marked result
sort blocks every raw congruence, while a marked argument blocks only
its own port. A bare operation keeps its own algebra separately from
the structural collection in its argument.

Judgments retain their two lists of fields. Local assumption families
are recorded in order of first introduction, including nested scopes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.OrdinaryRecord

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted (parameterType?)
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open AuthoredCompilation (Family)
open ModuleGrammar
open ParametricDecode (heads)
open LbnfDecode (Decode)
open FamilyRecord (array kind sort)
open Lean (Json toJson)
open FormationLaws (Program Header)

def annotations (a : Family) : Option Program → Decode (List Header)
  | none => .ok []
  | some p => do
    unless FormationLaws.sameSource p.input.proof a do
      throw "the formation declarations and operations belong to different applications"
    FormationLaws.headers p.input.proof

def marked (hs : List Header) (name : String) : Bool := hs.any (·.carrier == name)

def guarded (hs : List Header) (p : TermParam) :=
  (baseSorts p.typeExpr).any (marked hs)

def form (hs : List Header) (r : GrammarRule) : String :=
  if (CollectionViews.kind r).isSome then "collection"
  else if marked hs r.category || r.params.any (guarded hs) then "telescope"
  else "result-sort"

def congruence (hs : List Header) (r : GrammarRule) (p : TermParam) :=
  (CollectionViews.kind r).isNone && !marked hs r.category && !guarded hs p

def role : TermParam → String
  | .simple .. => "argument"
  | .abstractionNamed .. => "binder"
  | .multiAbstractionNamed .. => "multiple"

def hint : TermParam → Json
  | .simple .. => .null
  | .abstractionNamed name .. => toJson name
  | .multiAbstractionNamed names .. => toJson names

variable {H : Sorts} {ns : List String}

def field (hs : List Header) (r : GrammarRule) (p : TermParam) (u : Column H (Parameter ns)) : Json :=
  let q := (CoreReduction.canonicalParam p).1
  array [.str u.name,.str (role q),hint p,sort Subtype.val (domain u),toJson (congruence hs r q)]

/-- Check the two finite declaration conditions for a flattening or
unit law at the operation which actually owns it. -/
def licensed (l : LanguageDef.Source) (r : GrammarRule) : Bool :=
  match r.algebra? with
  | none => true
  | some law =>
    (CollectionViews.kind r).any fun k =>
      (CollectionSearch.carrier r k).run 0 && (CollectionSearch.declaredUnit l r law).run 0

def collection (r : GrammarRule) (s : Scheme H Constructor) : Json :=
  match CollectionViews.kind r, s.body.fields with
  | some k,[u] =>
    let unit := (r.algebra?.bind (·.unit)).map Pattern.displayHead
    array [.str (kind k),sort Subtype.val u.body,toJson (r.algebra?.any (·.flatten)),toJson unit]
  | _,_ => .null

def profile (hs : List Header) (names : List String) (i : Nat)
    (r : GrammarRule) (s : Scheme H Constructor) : Json :=
  let shown := visible names r
  let fields := (r.params.zip s.body.fields).map fun (p,u) => field hs shown p u
  array [toJson i,.str (Pattern.displayHead s.body.label),sort Subtype.val s.body.result,
    .str (form hs shown),array fields,collection shown s]

def profiles (a : Family) (hs : List Header) : List Json :=
  let names := labels a
  ((written a).zip a.reading.source.signature.constructors).zipIdx.map fun ((r,s),i) =>
    profile hs names i r s

/-- Character and sequence literals retain their decoded text. Punctuation
and character classes are distinct from literal occurrences of those words. -/
def tokenItem : PresentationRows.RegexItem → Json
  | .character c => array [.str "character", .str (String.singleton c)]
  | .stringLit text => array [.str "string", .str text]
  | .name name | .punctuation name => .str name

/-- Each lexical expression belongs to its sort. A join may contribute
additional productions but cannot silently replace a sort's carrier. -/
def literalCarriers (a : Family) : Decode Json := do
  let writtenTypes := (flattenRaw a.source.name a.source.value).typeNames
  let mut rows := []
  for d in a.signature.types do
    let entry (k : String) := array [.str k,.str d.name]
    let token (items : List Json) := array [.str "Token",.str d.name,array items]
    let rules : List (List PresentationRows.RegexItem) := a.source.value.lexical.filterMap fun e =>
      match e.row with
      | .token name items => if name == d.name then some items else none
      | _ => none
    match rules.eraseDups with
    | [] =>
      match d.carrier with
      | .builtinString => rows := entry "String" :: rows
      | .builtinInt => rows := entry "Integer" :: rows
      | .builtinBool => rows := entry "Bool" :: rows
      | .tokenRaw =>
        unless writtenTypes.contains d.name do
          if ["String","Integer","Double"].contains d.name then
            rows := entry d.name :: rows
          else if d.name == "Char" then
            rows := token [.str "char"] :: rows
          else if d.name == "Ident" then
            rows := token [.str "ident"] :: rows
      | _ => pure ()
    | [items] =>
      unless d.carrier == .tokenRaw do
        throw s!"conflicting carriers at {d.name}"
      rows := token (items.map tokenItem) :: rows
    | _ => throw s!"conflicting token declarations at {d.name}"
  return array rows.reverse

def object (owner : String) (a : Family) (hs : List Header) (literals : Json) : Json :=
  Json.mkObj [("owner",.str owner),("kind",.str "ordinary-constructors"),
    ("literalCarriers",literals),("sorts",toJson a.signature.typeNames),
    ("constructors",array (profiles a hs)),
    ("formations",array (hs.map fun h => array [.str h.carrier,.str h.declaration.name]))]

def constructors (owner : String) (a : Family) (proof : Option Program := none) :
    Decode String := do
  let hs ← annotations a proof
  let notationLanguage := a.source.literals
  unless notationLanguage.terms.all (licensed notationLanguage) do
    throw "a collection algebra lacks a bare homogeneous operation or its declared unit"
  return (object owner a hs (← literalCarriers a)).compress

def mode (i : Nat) (s : Scheme H ParametricDecode.Judgment) : Json :=
  let p := s.body.form
  let args := fun (xs : List (Column H (Parameter s.names))) =>
    array (xs.map fun x => sort Subtype.val x.body)
  array [toJson i,.str p.label,.str (TelescopeRecord.observation s.body.observation),
    args p.inputs,args p.outputs]

def modes (s : Proofs.Assembly) : List Json :=
  s.typed.context.signature.judgments.zipIdx.map fun (j,i) => mode i j

def families (s : Proofs.Assembly) :=
  (s.inferences.flatMap fun r => r.premises.flatMap InferenceReceipt.assumptions).eraseDups

def judgments (owner : String) (s : Proofs.Assembly) : Decode String := do
  unless (FormationLaws.declarations s).length == s.typed.context.signature.judgments.length do
    throw "the selected judgment signature changed its number of declarations"
  return (Json.mkObj [("owner",.str owner),("kind",.str "ordinary-judgments"),
    ("judgments",array (modes s)),("families",toJson (families s))]).compress

end Mettapedia.Validation.GSLT.OrdinaryRecord
