module

public import Mettapedia.GSLT.Compilation.Correctness.LiteralAmbiguity
meta import Mettapedia.GSLT.Compilation.Correctness.LiteralAmbiguity

/-! # Declaration scope of an unqualified collection -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.DeclarationScope

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ModuleGrammar (Entry)

def op (label category : String) (params : List TermParam := []) : GrammarRule where
  label := label
  category := category
  params := params
  syntaxPattern := []

def carrier (label category : String) :=
  op label category [.simple "xs" (.collection .hashBag (.base "P"))]

def contents (label : String) := Pattern.collection .hashBag [.apply label []] none

def comm : RewriteRule :=
  ⟨"Comm",[],[],contents "A",contents "B",none⟩

def document (earlier : Bool) : Document :=
  let add := Block.terms [carrier "Store" "D"] ["Store"]
  let rules := Block.rewrites [comm]
  let blocks : List Block :=
    [.types [.plain "P",.plain "D"],
     .terms [op "A" "P",op "B" "P",carrier "Par" "P"] ["Par"]] ++
      if earlier then [add,rules] else [rules,add]
  Document.mk ⟨[],"Storage",[⟨"Sig",[],.extend none blocks⟩],some (["Sig"],[])⟩ []

def joined (reverse marked : Bool) : Document :=
  let base : Expr := .extend none [.types [.plain "P", .plain "D"],.terms [op "A" "P",op "B" "P"]]
  let left : Expr := .extend (some (.ref "base"))
    [.terms [carrier "Par" "P"] (if marked then ["Par"] else []),.rewrites [comm]]
  let right : Expr := .extend (some (.ref "base"))
    [.terms [carrier "Store" (if marked then "D" else "P")] (if marked then ["Store"] else [])]
  let body := Expr.letIn "base" base (if reverse then .join right left else .join left right)
  Document.mk ⟨[],"Storage",[⟨"Sig",[],body⟩],some (["Sig"],[])⟩ []

def inspect (doc : Document) : Option (List (Option String) × List (Option String)) := do
  let e ← Entry.choose ⟨[],doc⟩ .nominal
  let a ← (Family.read e []).toOption
  let raw ← (TypedOccurrenceReader.read a.signature []).toOption
  let heads (r : TypedOccurrenceReader.Reading a.signature) :=
    (ResolvedCollections.table a.source.literals r 0).map fun v =>
      ResolvedCollections.carrierHead v.result.source.left
  return (heads a.reading, heads raw)

def owned : List (Option String) := [none, some "Par"]
def allHeads := owned ++ [some "Store"]

#guard inspect (document false) == some (owned, allHeads)
#guard inspect (document true) == some (allHeads, allHeads)

#guard inspect (joined true false) == some (owned, owned)
#guard inspect (joined false false) == some (owned, owned)
#guard inspect (joined true true) == some (owned, [none, some "Store", some "Par"])
#guard inspect (joined false true) == some (owned, allHeads)

def competing (marked : List String) : Document :=
  let law : Equation := ⟨"Change",[],[],contents "A",contents "B",none⟩
  let blocks : List Block :=
    [.types [.plain "P", .plain "D"],
     .terms [op "A" "P",op "B" "P",carrier "Par" "P",carrier "Store" "D"] marked,
     .rewrites [comm], .equations [law]]
  Document.mk ⟨[],"Storage",[⟨"Sig",[],.extend none blocks⟩],some (["Sig"],[])⟩ []

open LiteralAmbiguity

def conflicts (marked : List String) : Option (List (Side × List String)) := do
  let e ← Entry.choose ⟨[],competing marked⟩ .nominal
  let a ← (Family.read e []).toOption
  let [(_,rs)] := DeclarationFamilies.rewrites a.source.literals a.reading 0 | none
  let [(_,es)] := DeclarationFamilies.equations a.source.literals a.reading 0 | none
  guard (!rs.isEmpty && !es.isEmpty)
  return [endpoints (rewriteHead a) rs, endpoints (equationHead a) es].filterMap id

#guard conflicts [] == some [(.left,["Par","Store"]),(.left,["Par","Store"])]
#guard conflicts ["Par"] == some []
#guard conflicts ["Par","Store"] == some []

#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.literalScopes_join
#print axioms Lexical.Collections.marked_visible
#print axioms Lexical.Collections.shadowed
#print axioms CollectionViews.mem_choicesAt
#print axioms ResolvedCollections.Visit.in_scope
#print axioms ResolvedCollections.eventually
#print axioms AuthoredCompilation.typed_from_source

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.DeclarationScope
