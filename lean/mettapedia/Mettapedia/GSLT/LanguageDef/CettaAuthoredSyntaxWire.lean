module

public import Mettapedia.GSLT.LanguageDef.CettaWireTerm
public import Mettapedia.OSLF.MeTTaIL.Syntax
public import Mettapedia.OSLF.MeTTaIL.DerivedContexts

/-!
# Exact physical wire codecs for authored syntax

Patterns, types, parameters, and context frames retain their syntax, including
the collection kind and authored binder structure. These codecs need no
inference engine, proof-term format, or certificate checker.
-/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.InferenceCettaWire

open Mettapedia.OSLF.MeTTaIL.Syntax

/-! ## Shared physical carrier and algebraic-list compatibility surface -/

abbrev CettaTerm := Mettapedia.GSLT.LanguageDef.CettaWire.Term

namespace CettaTerm

abbrev symbol := Mettapedia.GSLT.LanguageDef.CettaWire.Term.symbol
abbrev string := Mettapedia.GSLT.LanguageDef.CettaWire.Term.string
abbrev natural := Mettapedia.GSLT.LanguageDef.CettaWire.Term.natural
abbrev application := Mettapedia.GSLT.LanguageDef.CettaWire.Term.application
abbrev render := Mettapedia.GSLT.LanguageDef.CettaWire.Term.render

end CettaTerm

def encodeList (encode : α → CettaTerm) (values : List α) : CettaTerm :=
  Mettapedia.GSLT.LanguageDef.CettaWire.encodeList encode values

def decodeList (decode : CettaTerm → Option α)
    (term : CettaTerm) : Option (List α) :=
  Mettapedia.GSLT.LanguageDef.CettaWire.decodeList decode term

theorem decodeList_encodeList (decode : CettaTerm → Option α)
    (encode : α → CettaTerm)
    (roundTrip : ∀ value, decode (encode value) = some value)
    (values : List α) :
    decodeList decode (encodeList encode values) = some values :=
  Mettapedia.GSLT.LanguageDef.CettaWire.decodeList_encodeList
    decode encode roundTrip values

/-! ## Exact Pattern carrier -/

def encodeBinder : Option String → CettaTerm
  | none => .symbol "BNone"
  | some name => .application "BSome" [.string name]

def decodeBinder : CettaTerm → Option (Option String)
  | .symbol "BNone" => some none
  | .application "BSome" [.string name] => some (some name)
  | _ => none

def encodeRest : Option String → CettaTerm
  | none => .symbol "RNone"
  | some name => .application "RSome" [.string name]

def decodeRest : CettaTerm → Option (Option String)
  | .symbol "RNone" => some none
  | .application "RSome" [.string name] => some (some name)
  | _ => none

def encodeCollectionType : CollType → CettaTerm
  | .vec =>
      .string "Mettapedia.OSLF.MeTTaIL.Syntax.CollType.vec"
  | .hashBag =>
      .string "Mettapedia.OSLF.MeTTaIL.Syntax.CollType.hashBag"
  | .hashSet =>
      .string "Mettapedia.OSLF.MeTTaIL.Syntax.CollType.hashSet"

def decodeCollectionType : CettaTerm → Option CollType
  | .string "Mettapedia.OSLF.MeTTaIL.Syntax.CollType.vec" => some .vec
  | .string "Mettapedia.OSLF.MeTTaIL.Syntax.CollType.hashBag" =>
      some .hashBag
  | .string "Mettapedia.OSLF.MeTTaIL.Syntax.CollType.hashSet" =>
      some .hashSet
  | _ => none

mutual

def encodePattern : Pattern → CettaTerm
  | .bvar index => .application "Var" [.natural index]
  | .fvar name => .application "FVar" [.string name]
  | .apply head arguments =>
      .application "PApp" [.string head, encodePatterns arguments]
  | .lambda binder body =>
      .application "PLam" [encodeBinder binder, encodePattern body]
  | .multiLambda arity binders body =>
      .application "PMultiLam"
        [.natural arity, encodeList CettaTerm.string binders,
          encodePattern body]
  | .subst body replacement =>
      .application "PSubst"
        [encodePattern body, encodePattern replacement]
  | .collection collectionType elements rest =>
      .application "PCollection"
        [encodeCollectionType collectionType, encodePatterns elements,
          encodeRest rest]
termination_by pattern => sizeOf pattern

def encodePatterns : List Pattern → CettaTerm
  | [] => .symbol "LNil"
  | pattern :: patterns =>
      .application "LCons" [encodePattern pattern, encodePatterns patterns]
termination_by patterns => sizeOf patterns

end

/-- Canonical pattern rows use the shared ordered algebraic-list carrier. -/
theorem encodePatterns_eq_encodeList (patterns : List Pattern) :
    encodePatterns patterns =
      Mettapedia.GSLT.LanguageDef.CettaWire.encodeList encodePattern patterns := by
  induction patterns with
  | nil => simp [encodePatterns, Mettapedia.GSLT.LanguageDef.CettaWire.encodeList]
  | cons pattern patterns ih =>
      simp [encodePatterns, Mettapedia.GSLT.LanguageDef.CettaWire.encodeList, ih]

mutual

def decodePattern : CettaTerm → Option Pattern
  | .application "Var" [.natural index] => some (.bvar index)
  | .application "FVar" [.string name] => some (.fvar name)
  | .application "PApp" [.string head, arguments] => do
      let decodedArguments ← decodePatterns arguments
      some (.apply head decodedArguments)
  | .application "PLam" [binder, body] => do
      let decodedBinder ← decodeBinder binder
      let decodedBody ← decodePattern body
      some (.lambda decodedBinder decodedBody)
  | .application "PMultiLam" [.natural arity, binders, body] => do
      let decodedBinders ← decodeList
        (fun term => match term with
          | .string value => some value
          | _ => none) binders
      let decodedBody ← decodePattern body
      some (.multiLambda arity decodedBinders decodedBody)
  | .application "PSubst" [body, replacement] => do
      let decodedBody ← decodePattern body
      let decodedReplacement ← decodePattern replacement
      some (.subst decodedBody decodedReplacement)
  | .application "PCollection" [collectionType, elements, rest] => do
      let decodedType ← decodeCollectionType collectionType
      let decodedElements ← decodePatterns elements
      let decodedRest ← decodeRest rest
      some (.collection decodedType decodedElements decodedRest)
  | _ => none
termination_by term => sizeOf term

def decodePatterns : CettaTerm → Option (List Pattern)
  | .symbol "LNil" => some []
  | .application "LCons" [pattern, patterns] => do
      let decodedPattern ← decodePattern pattern
      let decodedPatterns ← decodePatterns patterns
      some (decodedPattern :: decodedPatterns)
  | _ => none
termination_by term => sizeOf term

end

@[simp] theorem decodeBinder_encodeBinder (binder : Option String) :
    decodeBinder (encodeBinder binder) = some binder := by
  cases binder <;> rfl

@[simp] theorem decodeRest_encodeRest (rest : Option String) :
    decodeRest (encodeRest rest) = some rest := by
  cases rest <;> rfl

@[simp] theorem decodeCollectionType_encodeCollectionType
    (collectionType : CollType) :
    decodeCollectionType (encodeCollectionType collectionType) =
      some collectionType := by
  cases collectionType <;> simp [encodeCollectionType, decodeCollectionType]

mutual

@[simp] theorem decodePattern_encodePattern (pattern : Pattern) :
    decodePattern (encodePattern pattern) = some pattern := by
  cases pattern with
  | bvar index => simp [encodePattern, decodePattern]
  | fvar name => simp [encodePattern, decodePattern]
  | apply head arguments =>
      simp [encodePattern, decodePattern,
        decodePatterns_encodePatterns arguments]
  | lambda binder body =>
      simp [encodePattern, decodePattern, decodePattern_encodePattern body]
  | multiLambda arity binders body =>
      simp [encodePattern, decodePattern, decodeList_encodeList,
        decodePattern_encodePattern body]
  | subst body replacement =>
      simp [encodePattern, decodePattern,
        decodePattern_encodePattern body,
        decodePattern_encodePattern replacement]
  | collection collectionType elements rest =>
      simp [encodePattern, decodePattern,
        decodePatterns_encodePatterns elements]

@[simp] theorem decodePatterns_encodePatterns (patterns : List Pattern) :
    decodePatterns (encodePatterns patterns) = some patterns := by
  cases patterns with
  | nil => simp [encodePatterns, decodePatterns]
  | cons pattern patterns =>
      simp [encodePatterns, decodePatterns, decodePattern_encodePattern,
        decodePatterns_encodePatterns]

end

/-- Canonical Pattern encoding is collision-free. -/
theorem encodePattern_injective : Function.Injective encodePattern := by
  intro left right equality
  have decoded := congrArg decodePattern equality
  simpa using decoded

/-- Canonical ordered Pattern-list encoding is collision-free. -/
theorem encodePatterns_injective : Function.Injective encodePatterns := by
  intro left right equality
  have decoded := congrArg decodePatterns equality
  simpa using decoded

namespace AuthoredRule

def typeTerm : TypeExpr → CettaTerm
  | .base name => .application "TBase" [.string name]
  | .arrow domain codomain => .application "TArrow" [typeTerm domain, typeTerm codomain]
  | .multiBinder body => .application "TMultiBinder" [typeTerm body]
  | .collection kind element =>
      .application "TCollection" [encodeCollectionType kind, typeTerm element]

def decodeType? : CettaTerm → Option TypeExpr
  | .application "TBase" [.string name] => some (.base name)
  | .application "TArrow" [domain, codomain] => do
      pure (.arrow (← decodeType? domain) (← decodeType? codomain))
  | .application "TMultiBinder" [body] => do
      pure (.multiBinder (← decodeType? body))
  | .application "TCollection" [kind, element] => do
      pure (.collection (← decodeCollectionType kind) (← decodeType? element))
  | _ => none
termination_by term => sizeOf term

@[simp] theorem decodeType?_typeTerm (type : TypeExpr) :
    decodeType? (typeTerm type) = some type := by
  induction type with
  | base name => simp [typeTerm, decodeType?]
  | arrow domain codomain hd hc => simp [typeTerm, decodeType?, hd, hc]
  | multiBinder body ih => simp [typeTerm, decodeType?, ih]
  | collection kind element ih => simp [typeTerm, decodeType?, ih]


/-- Lossless constructor-parameter data. The simple case uses the established
first-order tag; binder cases retain authored display names and body names. -/
def parameterTerm : TermParam → CettaTerm
  | .simple name type => .application "TermSimple" [.string name, typeTerm type]
  | .abstractionNamed binder name type =>
      .application "TermAbstraction" [encodeBinder binder, .string name, typeTerm type]
  | .multiAbstractionNamed binders name type =>
      .application "TermMultiAbstraction" [encodeList .string binders, .string name, typeTerm type]

def decodeParameter? : CettaTerm → Option TermParam
  | .application "TermSimple" [.string name, type] => do
      pure (.simple name (← decodeType? type))
  | .application "TermAbstraction" [binder, .string name, type] => do
      pure (.abstractionNamed (← decodeBinder binder) name (← decodeType? type))
  | .application "TermMultiAbstraction" [binders, .string name, type] => do
      let names ← decodeList
        (fun term => match term with | .string name => some name | _ => none) binders
      pure (.multiAbstractionNamed names name (← decodeType? type))
  | _ => none

@[simp] theorem decodeParameter?_parameterTerm (parameter : TermParam) :
    decodeParameter? (parameterTerm parameter) = some parameter := by
  cases parameter with
  | simple name type => simp [parameterTerm, decodeParameter?]
  | abstractionNamed binder name type => simp [parameterTerm, decodeParameter?]
  | multiAbstractionNamed binders name type =>
      simp only [parameterTerm, decodeParameter?, decodeType?_typeTerm]
      have names : decodeList
          (fun term => match term with | .string name => some name | _ => none)
          (encodeList CettaTerm.string binders) = some binders :=
        decodeList_encodeList
          (fun term => match term with | .string name => some name | _ => none)
          CettaTerm.string (fun (name : String) => rfl) binders
      erw [names]
      rfl

theorem parameterTerm_injective : Function.Injective parameterTerm := by
  intro first second same
  have decoded := congrArg decodeParameter? same
  simpa only [decodeParameter?_parameterTerm, Option.some.injEq] using decoded

end AuthoredRule

namespace ContextObservation

open Mettapedia.OSLF.MeTTaIL.DerivedContexts

/-- Encode the original structural zipper, including binder display metadata,
ordered siblings, collection rest metadata and explicit-substitution frames. -/
def contextTerm : OneHoleContext → CettaTerm
  | .hole => .symbol "ContextHole"
  | .apply constructor before inner after =>
      .application "ContextApp"
        [.string constructor, encodePatterns before, contextTerm inner, encodePatterns after]
  | .lambda binder inner => .application "ContextLam" [encodeBinder binder, contextTerm inner]
  | .multiLambda arity binders inner =>
      .application "ContextMultiLam" [.natural arity, encodeList CettaTerm.string binders, contextTerm inner]
  | .substBody inner replacement =>
      .application "ContextSubstBody" [contextTerm inner, encodePattern replacement]
  | .substReplacement body inner =>
      .application "ContextSubstReplacement" [encodePattern body, contextTerm inner]
  | .collection kind before inner after rest =>
      .application "ContextCollection"
        [encodeCollectionType kind, encodePatterns before, contextTerm inner, encodePatterns after, encodeRest rest]

def decodeContext? : CettaTerm → Option OneHoleContext
  | .symbol "ContextHole" => some .hole
  | .application "ContextApp" [.string constructor, before, inner, after] => do
      pure (.apply constructor (← decodePatterns before) (← decodeContext? inner) (← decodePatterns after))
  | .application "ContextLam" [binder, inner] => do
      pure (.lambda (← decodeBinder binder) (← decodeContext? inner))
  | .application "ContextMultiLam" [.natural arity, binders, inner] => do
      pure (.multiLambda arity (← decodeList (fun term => match term with
        | .string name => some name | _ => none) binders) (← decodeContext? inner))
  | .application "ContextSubstBody" [inner, replacement] => do
      pure (.substBody (← decodeContext? inner) (← decodePattern replacement))
  | .application "ContextSubstReplacement" [body, inner] => do
      pure (.substReplacement (← decodePattern body) (← decodeContext? inner))
  | .application "ContextCollection" [kind, before, inner, after, rest] => do
      pure (.collection (← decodeCollectionType kind) (← decodePatterns before)
        (← decodeContext? inner) (← decodePatterns after) (← decodeRest rest))
  | _ => none
termination_by term => sizeOf term

@[simp] theorem decodeContext?_contextTerm (context : OneHoleContext) :
    decodeContext? (contextTerm context) = some context := by
  induction context <;> simp [contextTerm, decodeContext?, *, decodeList_encodeList]

theorem contextTerm_injective : Function.Injective contextTerm := by
  intro left right same
  simpa using congrArg decodeContext? same

end ContextObservation

end Mettapedia.GSLT.LanguageDef.InferenceCettaWire
