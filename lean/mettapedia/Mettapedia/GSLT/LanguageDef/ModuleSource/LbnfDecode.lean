module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.FamilySyntax
public import Mettapedia.GSLT.LanguageDef.ModuleSource.DefinitionSyntax
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StrategyLbnfDecode
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Syntax
public import Mettapedia.GSLT.LanguageDef.ModuleSource.QuotedIdentifier
public import Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics
public import Mettapedia.OSLF.MeTTaIL.BinderApplications

/-!
# `.module` data from a grammar-driven parse

The `.module` grammar (`metta/gslt/module/module_v1.cf`) is LBNF data. CeTTa's grammar library
lowers it and parses `.module` files to labelled syntax trees: a node names its category and
production, a list carries its items, a token its decoded text. `decode` reads such a tree as
`ModuleSource.Module`, the data the Lean commands produce. Both readers keep authored names
for core elaboration. The explicitly scoped endpoints resolve variable occurrences to indices
while retaining their binder annotations. Equations are named `Theory:equation:i` in order.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)

def path (atom : Atom) : Decode Path := do
  match ← subterms atom with
  | ("MPathOne", [name]) => pure [← token name]
  | ("MPathMore", [name, rest]) => pure ((← token name) :: (← path rest))
  | (label, _) => throw s!"unexpected path {label}"
termination_by sizeOf atom

/-! ## Rows -/

def inductiveTerm (atom : Atom) : Decode InductiveSyntax.Term := do
  match ← subterms atom with
  | ("ITName", [name]) => pure (.name (← token name))
  | ("ITApp", [function, argument]) => pure (.app (← inductiveTerm function) (← inductiveTerm argument))
  | ("ITArrow", [domain, codomain]) => pure (.arrow (← inductiveTerm domain) (← inductiveTerm codomain))
  | (label, _) => throw s!"unexpected inductive term {label}"
termination_by sizeOf atom

def inductiveBinder (atom : Atom) : Decode InductiveSyntax.Binder := do
  match ← node atom with
  | ("IBinder", [name, type]) => pure ⟨← token name, ← inductiveTerm type⟩
  | (label, _) => throw s!"unexpected inductive binder {label}"

def inductiveConstructor (atom : Atom) : Decode InductiveSyntax.Constructor := do
  match ← node atom with
  | ("IConstructor", [name, fields, result]) =>
      pure ⟨← token name, ← (← list fields).mapM inductiveBinder, ← inductiveTerm result⟩
  | (label, _) => throw s!"unexpected inductive constructor {label}"

def inductiveFamily (atom : Atom) : Decode InductiveSyntax.Family := do
  match ← node atom with
  | ("IFamily", [name, parameters, indices, sort, constructors]) =>
      pure ⟨← token name, ← (← list parameters).mapM inductiveBinder,
        ← (← list indices).mapM inductiveBinder, ← inductiveTerm sort,
        ← (← list constructors).mapM inductiveConstructor⟩
  | (label, _) => throw s!"unexpected inductive family {label}"

def operationParam (atom : Atom) : Decode ContextualOperationDeclarations.Argument := do
  match ← node atom with
  | ("OPSimple", [row]) =>
      let binder ← inductiveBinder row
      pure ⟨binder.name, [], binder.type⟩
  | ("OPLocals", [name, binders, result]) =>
      pure ⟨← token name, ← (← list binders).mapM inductiveBinder, ← inductiveTerm result⟩
  | (label, _) => throw s!"unexpected operation argument {label}"

def operationRow (atom : Atom) : Decode ContextualOperationDeclarations.Operation := do
  match ← node atom with
  | ("ORow", [name, fields, result]) =>
      pure ⟨← token name, ← (← list fields).mapM operationParam, ← inductiveTerm result⟩
  | (label, _) => throw s!"unexpected operation declaration {label}"

def typeExpr (atom : Atom) : Decode TypeExpr := do
  match ← subterms atom with
  | ("TyBase", [name]) => pure (.base (← token name))
  | ("TyColl", [kind, element]) =>
      let kind ← match ← token kind with
        | "HashBag" => pure CollType.hashBag
        | "HashSet" => pure CollType.hashSet
        | "Vec" => pure CollType.vec
        | other => throw s!"unknown collection {other}"
      pure (.collection kind (← typeExpr element))
  | ("TyMultiArrow", [name, codomain]) =>
      return .arrow (.multiBinder (.base (← token name))) (← typeExpr codomain)
  | ("TyArrow", [domain, codomain]) => pure (.arrow (← typeExpr domain) (← typeExpr codomain))
  | (label, _) => throw s!"unexpected type {label}"
termination_by sizeOf atom

def termParam (atom : Atom) : Decode TermParam := do
  match ← node atom with
  | ("TPSimple", [name, type]) => pure (.simple (← token name) (← typeExpr type))
  | ("TPBinder", [binder, name, type]) => pure (.abstractionNamed (some (← token binder)) (← token name) (← typeExpr type))
  | ("TPMulti", [binders, name, type]) =>
      return .multiAbstractionNamed (← (← list binders).mapM token) (← token name) (← typeExpr type)
  | ("TPMultiEmpty", [name, type]) =>
      return .multiAbstractionNamed [] (← token name) (← typeExpr type)
  | ("TPAnon", [name, type]) => pure (.abstractionNamed none (← token name) (← typeExpr type))
  | (label, _) => throw s!"unexpected parameter {label}"

def syntaxItem (atom : Atom) : Decode SyntaxItem := do
  match ← node atom with
  | ("SITerminal", [lexeme]) => pure (.terminal (← token lexeme))
  | ("SIVariable", [name]) => pure (.nonTerminal (← token name))
  | ("SISep", [name, separator]) => pure (.op (.sep (← token name) (← token separator) none))
  | ("SISepItem", [separator]) => pure (.separator (← token separator))
  | (label, _) => throw s!"unexpected syntax item {label}"

/-- A constructor's syntax items: `n.*delim("(", ")")` is the nonterminal followed by its delimiters. -/
def syntaxItemsOf (atoms : List Atom) : Decode (List SyntaxItem) := do
  let items ← atoms.mapM fun item => do
    match ← node item with
    | ("SIDelim", [name, left, right]) =>
        pure [SyntaxItem.nonTerminal (← token name), .delimiter (← token left) (← token right)]
    | _ => pure [← syntaxItem item]
  pure items.flatten

/-- A rule row's items: each category becomes the next parameter, `argument:0`, `argument:1`, …, as `languageDef!`
names them. -/
def presentationPart (atom : Atom) : Decode PresentationRows.Part := do
  match ← node atom with
  | ("RITerminal", [v]) => return .literal (← token v)
  | ("RICategory", [c]) => return .category (← token c)
  | ("RIList", [c]) => return .listCategory (← token c)
  | (label, _) => throw s!"unexpected rule item {label}"

def ruleItems (atoms : List Atom) : Decode (List TermParam × List SyntaxItem) := do
  let row := PresentationRows.production "" "" (← atoms.mapM presentationPart)
  pure (row.params, row.syntaxPattern)

def evalPolicy (atom : Atom) : Decode TermEvalPolicy := do
  match ← node atom with
  | ("EPRewrite", []) => pure .rewrite
  | ("EPFold", []) => pure .fold
  | ("EPOracle", []) => pure .oracle
  | (label, _) => throw s!"unexpected evaluation policy {label}"

/-- Constructor identifiers and variable names inhabit separate namespaces. -/
def operator (atom : Atom) : Decode String := Pattern.literalHead <$> token atom

def termDecl (atom : Atom) : Decode GrammarRule := do
  match ← node atom with
  | ("TDecl", [label, params, items, category])
  | ("TDeclQuoted", [label, params, items, category]) =>
      pure { label := ← operator label, category := ← token category,
             params := ← (← list params).mapM termParam, syntaxPattern := ← syntaxItemsOf (← list items) }
  | ("TDeclCore", [label, params, items, category]) =>
      pure { label := ← operator label, category := ← token category,
             params := ← (← list params).mapM termParam, syntaxPattern := ← syntaxItemsOf (← list items) }
  | ("TDeclWrapped", [label, params, items, category])
  | ("TDeclCoreWrapped", [label, params, items, category]) =>
      pure { label := ← operator label, category := ← token category,
             params := ← (← list params).mapM termParam, syntaxPattern := ← syntaxItemsOf (← list items),
             collectionRepresentation := .wrapped }
  | ("TDeclPolicy", [label, params, items, category, policy])
  | ("TDeclCorePolicy", [label, params, items, category, policy]) =>
      pure { label := ← operator label, category := ← token category,
             params := ← (← list params).mapM termParam, syntaxPattern := ← syntaxItemsOf (← list items),
             evalPolicy? := some (← evalPolicy policy) }
  | ("TDeclPolicyWrapped", [label, params, items, category, policy])
  | ("TDeclCorePolicyWrapped", [label, params, items, category, policy]) =>
      pure { label := ← operator label, category := ← token category,
             params := ← (← list params).mapM termParam, syntaxPattern := ← syntaxItemsOf (← list items),
             evalPolicy? := some (← evalPolicy policy), collectionRepresentation := .wrapped }
  | ("TRule", [label, category, items]) =>
      let (params, syntaxPattern) ← ruleItems (← list items)
      pure { label := ← operator label, category := ← token category, params, syntaxPattern }
  | (label, _) => throw s!"unexpected constructor {label}"

/-- A collection constructor's algebra from its words, as `languageDef!` reads them: `flatten`, `unit` with the
unit's label, and `bare`, which alone states no algebra. -/
def algebraOf (words : List String) (unit : Option String) : Decode (Option CollectionAlgebra) := do
  for word in words do
    unless ["flatten", "unit", "bare"].contains word do throw s!"unexpected constructor word {word}"
  if words.contains "bare" && !words.contains "flatten" && !words.contains "unit" && unit.isNone then
    return none
  match words.contains "unit", unit with
  | true, some label => pure (some { flatten := words.contains "flatten", unit := some label })
  | false, none => pure (some { flatten := words.contains "flatten", unit := none })
  | _, _ => throw "`unit` takes the unit's label"

/-- A constructor, and whether it is declared bare. -/
def termDeclWithBare (atom : Atom) : Decode (GrammarRule × Bool) := do
  let modified (label params items category words : Atom) (unit : Option Atom) : Decode (GrammarRule × Bool) := do
    let words ← (← list words).mapM fun word => do
      match ← node word with
      | ("MWord", [name]) => token name
      | (other, _) => throw s!"unexpected constructor word {other}"
    let unit ← unit.mapM operator
    let ruleLabel ← operator label
    let ruleCategory ← token category
    let ruleParams ← (← list params).mapM termParam
    let ruleSyntax ← syntaxItemsOf (← list items)
    let ruleAlgebra ← algebraOf words unit
    let rule : GrammarRule :=
      { label := ruleLabel, category := ruleCategory, params := ruleParams, syntaxPattern := ruleSyntax,
        algebra? := ruleAlgebra }
    pure (rule, words.contains "bare")
  match ← node atom with
  | ("TDeclMod", [label, params, items, category, words])
  | ("TDeclCoreMod", [label, params, items, category, words]) =>
      modified label params items category words none
  | ("TDeclModUnit", [label, params, items, category, words, unit])
  | ("TDeclCoreModUnit", [label, params, items, category, words, unit]) =>
      modified label params items category words (some unit)
  | _ => pure (← termDecl atom, false)

open Mettapedia.OSLF.MeTTaIL.CoreReduction (Applications applicationDepths bodyNames)

/-- The authored pattern retains names until the same binding read used
by the Lean syntax elaborator. -/
def patternAt (φ : Applications) (atom : Atom) : Decode Pattern := do
  match ← subterms atom with
  | ("PVar", [name]) | ("PQuotedVar", [name]) => pure (.fvar (← token name))
  | ("PApp", [label, arguments])
  | ("PAppQuoted", [label, arguments]) =>
      let arguments ← (← elements arguments).mapM fun (argument : Child arguments) => do
        match ← subterms argument with
        | ("AArg", [inner]) => patternAt φ inner
        | (label, _) => throw s!"unexpected argument {label}"
      -- `(One)` is the name `One`, resolved against the nullary constructors where the theory is
      -- elaborated, as `languageDef!` reads it.
      let label ← token label
      let head := Pattern.literalHead label
      pure (if arguments.isEmpty && head == label then .fvar label else φ.object head arguments)
  | ("PSubst", [body, argument]) => pure (φ.apply (← patternAt φ body) (← patternAt φ argument))
  | ("PBag", [elements]) => pure (.collection .hashBag (← elementsOf elements) none)
  | ("PBagRest", [elements, rest]) => pure (.collection .hashBag (← elementsOf elements) (some (← token rest)))
  | ("PRestOnly", [rest]) => pure (.collection .hashBag [] (some (← token rest)))
  | ("PEmpty", []) => pure (.collection .hashBag [] none)
  | ("PVec", [elements]) => pure (.collection .vec (← elementsOf elements) none)
  | ("PVecRest", [elements, rest]) => pure (.collection .vec (← elementsOf elements) (some (← token rest)))
  | ("PVecRestOnly", [rest]) => pure (.collection .vec [] (some (← token rest)))
  | ("PVecEmpty", []) => pure (.collection .vec [] none)
  | ("PSet", [elements]) => pure (.collection .hashSet (← elementsOf elements) none)
  | ("PSetRest", [elements, rest]) => pure (.collection .hashSet (← elementsOf elements) (some (← token rest)))
  | ("PSetRestOnly", [rest]) => pure (.collection .hashSet [] (some (← token rest)))
  | ("PSetEmpty", []) => pure (.collection .hashSet [] none)
  | ("PBinder", [binder, body]) =>
      let x ← token binder
      pure (.lambda (some x) (← patternAt (φ.under 1 [x]) body))
  | ("PMulti", [binders, body]) =>
      let names ← (← list binders).mapM token
      return .multiLambda names.length names (← patternAt (φ.under names.length names) body)
  | ("PMultiEmpty", [body]) => return .multiLambda 0 [] (← patternAt φ body)
  | ("PMultiAnon", [count, body]) =>
      let some n := (← token count).toNat? | throw "a binder arity must be a natural number"
      return .multiLambda n [] (← patternAt (φ.under n) body)
  | ("PBinderAnon", [body]) => pure (.lambda none (← patternAt (φ.under 1) body))
  | ("PIndex", [index]) =>
      match (← token index).toNat? with
      | some index => pure (.bvar index)
      | none => throw "an index is a number"
  | ("PInstantiate", [replacement, index, body]) =>
      unless (← token index) == "0" do throw "a substitution replaces the bound variable #0 of its body"
      pure (.subst (← patternAt (φ.under 1) body) (← patternAt φ replacement))
  | ("PApplyFormal", [name, arguments]) =>
      φ.formal (← token name) (← callArguments arguments)
  | ("PRewrite", [left, right]) =>
      pure (φ.object "~>" [← patternAt φ left, ← patternAt φ right])
  | ("PCall", [label, arguments]) =>
      pure (φ.object (← operator label) (← callArguments arguments))
  | ("PConst", [label]) => pure (.apply (← operator label) [])
  | (label, _) => throw s!"unexpected pattern {label}"
termination_by sizeOf atom
where
  callArguments (atom : Atom) : Decode (List Pattern) := do
    (← elements atom).mapM fun (argument : Child atom) => do
      match ← subterms argument with
      | ("CArg", [inner]) => patternAt φ inner
      | (label, _) => throw s!"unexpected argument {label}"
  termination_by sizeOf atom
  elementsOf (atom : Atom) : Decode (List Pattern) := do
    (← elements atom).mapM fun (element : Child atom) => do
      match ← subterms element with
      | ("EElem", [inner]) => patternAt φ inner
      | (label, _) => throw s!"unexpected element {label}"
  termination_by sizeOf atom

def pattern := patternAt {}
def pattern.callArguments := patternAt.callArguments {}
def pattern.elementsOf := patternAt.elementsOf {}

/-- Binding sites for a rewrite belong to its input, while an equation
can be used from either side. A lexical bound variable contributes no
site for an identically spelled free name. -/
def applicationSites (bodies : List String) (sources : List Atom)
    (slots : List (String × List Nat) := []) : Applications :=
  { bodies, slots, captured := fun name =>
    let inputs := sources.filterMap fun atom => (patternAt {slots} atom).toOption
    (inputs.flatMap (applicationDepths name)).min?.getD 0 }

def applications (context : List (String × TypeExpr)) (sources : List Atom) : Applications :=
  applicationSites (bodyNames context) sources

def premiseAt (φ : Applications) (atom : Atom) : Decode Premise := do
  match ← subterms atom with
  | ("PrFresh", [name, term]) => pure (.freshness ⟨← token name, ← patternAt φ term⟩)
  | ("PrStep", [source, target]) => pure (.congruence (← patternAt φ source) (← patternAt φ target))
  | ("PrScopedStep", [binders, result, source, target]) =>
      let context ← (← list binders).mapM typeExpr
      let sort ← typeExpr result
      let left := Mettapedia.OSLF.MeTTaIL.CoreReduction.bindNames [] (← patternAt (φ.under context.length) source)
      let right := Mettapedia.OSLF.MeTTaIL.CoreReduction.bindNames [] (← patternAt (φ.under context.length) target)
      pure (.scopedStep ⟨context,sort,left,right⟩)
  | ("PrQuery", [relation, arguments]) =>
      pure (.relationQuery (← token relation) (← patternAt.callArguments φ arguments))
  | ("PrNamedQuery", [relation, arguments]) =>
      pure (.relationQuery (← token relation) (← patternAt.callArguments φ arguments))
  | ("PrForAll", [collection, parameter, body]) =>
      let x ← token parameter
      pure (.forAll (← token collection) x (← premiseAt (φ.shadow x) body))
  | (label, _) => throw s!"unexpected premise {label}"
termination_by sizeOf atom

def premise := premiseAt {}

/-- A typed context of a core row. -/
def bindings (atom : Atom) : Decode (List (String × TypeExpr)) := do
  (← list atom).mapM fun binding => do
    match ← node binding with
    | ("CBinding", [name, type]) => pure (← token name, ← typeExpr type)
    | (label, _) => throw s!"unexpected binding {label}"

/-- All positions of a declaration use the same formal context. The
argument list of a quantified member is scoped to the nested premise. -/
def typedClause (equation : Bool) (label context left right : Atom) (guards : Option Atom) :
    Decode RewriteRule := do
  let types ← bindings context
  let φ := applications types (if equation then [left,right] else [left])
  let premises ← match guards with
    | none => pure []
    | some ps => (← list ps).mapM (premiseAt φ)
  return { name := ← token label, typeContext := types, premises,
           left := ← patternAt φ left, right := ← patternAt φ right }

def typedEquation (label context left right : Atom) (guards : Option Atom) : Decode Equation := do
  let r ← typedClause true label context left right guards
  return ⟨r.name,r.typeContext,r.premises,r.left,r.right,r.bindings⟩

/-! ## Theories -/

/-- Equations are numbered within their theory. -/
abbrev Numbered := StateT (String × Nat) Decode

def nextEquation : Numbered String := do
  let (owner, count) ← get
  set (owner, count + 1)
  pure s!"{owner}:equation:{count}"

def equationRow (atom : Atom) : Numbered Equation := do
  match ← node atom with
  | ("EqPlain", [left, right]) =>
      pure { name := ← nextEquation, typeContext := [], premises := [],
             left := ← pattern left, right := ← pattern right }
  | ("EqIf", [premises, left, right]) =>
      let premises ← ((← list premises).mapM premise : Decode _)
      pure { name := ← nextEquation, typeContext := [], premises,
             left := ← pattern left, right := ← pattern right }
  | ("EqCore", [label, context, left, right])
  | ("EqNamedCore", [label, context, left, right]) =>
      typedEquation label context left right none
  | ("EqCoreIf", [label, context, premises, left, right])
  | ("EqNamedCoreIf", [label, context, premises, left, right]) =>
      typedEquation label context left right (some premises)
  | (label, _) => throw s!"unexpected equation {label}"

def rewriteRow (atom : Atom) : Decode RewriteRule := do
  match ← node atom with
  | ("RwPlain", [label, left, right]) =>
      pure { name := ← token label, typeContext := [], premises := [],
             left := ← pattern left, right := ← pattern right }
  | ("RwLet", [label, source, target, left, right]) =>
      pure { name := ← token label, typeContext := [],
             premises := [.congruence (← pattern source) (← pattern target)],
             left := ← pattern left, right := ← pattern right }
  | ("RwIf", [label, premises, left, right]) =>
      pure { name := ← token label, typeContext := [], premises := ← (← list premises).mapM premise,
             left := ← pattern left, right := ← pattern right }
  | ("RwCore", [label, context, left, right])
  | ("RwNamedCore", [label, context, left, right]) =>
      typedClause false label context left right none
  | ("RwCoreIf", [label, context, premises, left, right])
  | ("RwNamedCoreIf", [label, context, premises, left, right]) =>
      typedClause false label context left right (some premises)
  | (label, _) => throw s!"unexpected rewrite {label}"

def regexItem (atom : Atom) : Decode PresentationRows.RegexItem := do
  match ← node atom with
  | ("RegChar", [c]) =>
      let [value] := (← token c).toList | throw "expected one regex character"
      return .character value
  | ("RegString", [t]) => return .stringLit (← token t)
  | ("RegName", [n]) => return .name (← token n)
  | ("RegOpen", []) => return .punctuation "("
  | ("RegClose", []) => return .punctuation ")"
  | ("RegBar", []) => return .punctuation "|"
  | ("RegMinus", []) => return .punctuation "-"
  | ("RegStar", []) => return .punctuation "*"
  | ("RegPlus", []) => return .punctuation "+"
  | ("RegOption", []) => return .punctuation "?"
  | ("RegSetOpen", []) => return .punctuation "["
  | ("RegSetClose", []) => return .punctuation "]"
  | ("RegSeqOpen", []) => return .punctuation "{"
  | ("RegSeqClose", []) => return .punctuation "}"
  | (label,_) => throw s!"unexpected regex item {label}"

def nonempty (atom : Atom) : Decode Bool := do
  match ← node atom with
  | ("MEmpty", []) => pure false
  | ("MNonempty", []) => pure true
  | (label,_) => throw s!"unexpected list minimum {label}"

/-- An operator in a priorities line, named as a constructor row names it. -/
def priorityName (atom : Atom) : Decode String := do
  match ← node atom with
  | ("PName", [name]) => Pattern.literalHead <$> Control.AuthoredEvaluation.Named.sourceName name
  | ("PCore", [name]) => operator name
  | (label, _) => throw s!"unexpected operator name {label}"

/-- The operators of one level. The words of a priorities line are identifiers of the grammar, so that
a page can use them as names; here they are checked. -/
def priorityGroup (atom : Atom) : Decode (PriorityOrder.Group String) := do
  match ← node atom with
  | ("PGroup", [members]) => return ⟨none, ← (← list members).mapM priorityName⟩
  | ("PSided", [word, members]) =>
      let side ← match ← token word with
        | "left" => pure PriorityOrder.Side.left
        | "right" => pure PriorityOrder.Side.right
        | other => throw s!"a group of operators repeats from the left or from the right, not from {other}"
      return ⟨some side, ← (← list members).mapM priorityName⟩
  | (label, _) => throw s!"unexpected group of operators {label}"

/-- A line `priorities left Mul > left Add;`, the tightest group first. -/
def priorities (word groups : Atom) : Decode (PriorityOrder.Line String) := do
  let word ← token word
  unless word == "priorities" do throw s!"a declaration of Terms is a constructor or priorities, not {word}"
  (← list groups).mapM priorityGroup

def presentationRow (atom : Atom) : Decode PresentationRows.Row := do
  match ← node atom with
  | ("TPriorities", [word, groups]) => return .priorities (← priorities word groups)
  | ("TRule", [name,category,rhs]) => return .production (← operator name) (← token category) (← (← list rhs).mapM presentationPart)
  | ("TComment", [start]) => return .directive (.comment (← token start) none)
  | ("TComments", [start,stop]) => return .directive (.comment (← token start) (some (← token stop)))
  | ("TToken", [n,items]) => return .directive (.token (← token n) (← (← list items).mapM regexItem))
  | ("TSeparator", [min,c,sep]) => return .directive (.separator (← nonempty min) (← token c) (← token sep))
  | ("TTerminator", [min,c,sep]) => return .directive (.terminator (← nonempty min) (← token c) (← token sep))
  | ("TCoercions", [c,k]) =>
      let some levels := (← token k).toNat? | throw "expected a natural coercion level"
      return .directive (.coercions (← token c) levels)
  | ("TLayout", [words]) => return .directive (.layout (← (← list words).mapM token))
  | ("TLayoutStop", [words]) => return .directive (.layoutStop (← (← list words).mapM token))
  | ("TLayoutTop", []) => return .directive .layoutToplevel
  | _ =>
      let (r,bare) ← termDeclWithBare atom
      return .constructor r bare

def block (atom : Atom) : Numbered Block := do
  match ← node atom with
  | ("BOperations", [keyword, rows]) =>
      let word ← token keyword
      unless word == "Operations" do throw s!"expected Operations, found {word}"
      pure (.operations (← ((← list rows).mapM operationRow : Decode _)))
  | ("BTypes", [rows]) =>
      pure (.types (← (← list rows).mapM fun row => do
        match ← node row with
        | ("SRow", [name]) => do pure (TypeDecl.plain (← token name))
        | ("SCarrier", [name, carrier]) => do
            let kind ← match ← token carrier with
              | "String" => pure CarrierKind.builtinString
              | "Int" => pure CarrierKind.builtinInt
              | "Bool" => pure CarrierKind.builtinBool
              | "label" => pure CarrierKind.tokenLabel
              | "raw" => pure CarrierKind.tokenRaw
              | "proofTok" => pure CarrierKind.tokenProof
              | "path" => pure CarrierKind.tokenPath
              | other => throw s!"the carrier `{other}` needs an explicit interpretation"
            pure ⟨← token name, kind⟩
        | (label, _) => throw s!"unexpected sort {label}"))
  | ("BExports", [rows]) =>
      pure (.exports (← (← list rows).mapM fun row => do
        match ← node row with
        | ("ERow", [name]) => pure ⟨← token name, none⟩
        | ("ERename", [name, target]) => pure ⟨← token name, some (← token target)⟩
        | (label, _) => throw s!"unexpected export {label}"))
  | ("BTerms", [rows]) =>
      let rows ← ((← list rows).mapM presentationRow : Decode _)
      if rows.any PresentationRows.Row.specific then return .presentation rows
      return .terms (rows.filterMap PresentationRows.Row.rule?) (rows.filterMap PresentationRows.Row.bare?)
        (rows.filterMap PresentationRows.Row.priorities?)
  | ("BReplacements", [rows]) =>
      pure (.replacements (← (← list rows).mapM fun row => do
        match ← node row with
        | ("RRow", [old, rule]) =>
            let (replacement, _) ← termDeclWithBare rule
            pure ⟨← operator old, replacement⟩
        | (label, _) => throw s!"unexpected replacement {label}"))
  | ("BEquations", [rows]) => pure (.equations (← (← list rows).mapM equationRow))
  | ("BRewrites", [rows]) => pure (.rewrites (← ((← list rows).mapM rewriteRow : Decode _)))
  | ("BInductives", [rows]) => pure (.inductives (← ((← list rows).mapM inductiveFamily : Decode _)))
  | (label, _) => throw s!"unexpected block {label}"

def expr (atom : Atom) : Numbered Expr := do
  match ← subterms atom with
  | ("MRef", [name]) =>
      -- `Empty` is the empty theory, as the Lean commands read it.
      let name ← token name
      pure (if name == "Empty" then .extend none [] else .ref name)
  | ("MApply", [target, args]) => pure (.apply (← path target) (← (← elements args).mapM (fun (arg : Child args) => expr arg)))
  | ("MJoin", [left, right]) => pure (.join (← expr left) (← expr right))
  | ("MLet", [name, value, body]) => pure (.letIn (← token name) (← expr value) (← expr body))
  | ("MExtend", [base, first, rest]) =>
      pure (.extend (some (← expr base)) ((← block first) :: (← (← list rest).mapM block)))
  | ("MBlocks", [first, rest]) => pure (.extend none ((← block first) :: (← (← list rest).mapM block)))
  | (label, _) => throw s!"unexpected expression {label}"
termination_by sizeOf atom

def theory (atom : Atom) : Decode Theory := do
  match ← node atom with
  | ("MTheory", [name, params, body]) =>
      let name ← token name
      let params ← (← list params).mapM fun param => do
        match ← node param with
        | ("MParam", [paramName, target]) => pure ⟨← token paramName, ← path target⟩
        | (label, _) => throw s!"unexpected parameter {label}"
      let (body, _) ← (expr body).run (name, 0)
      pure { name, params, body }
  | (label, _) => throw s!"unexpected theory {label}"

/-- The selected theory is the same for all the clients in this file. -/
def entryTarget (entry : Atom) : Decode (Option (Path × List Expr)) := do
  let (_,root) ← FamilySyntax.splitEntry entry
  match ← node root with
    | ("MEntry", [target, args]) => do
        let (args, _) ← ((← list args).mapM expr).run ("entry", 0)
        pure (some (← path target, args))
    | ("MNoEntry", []) => pure none
    | (label, _) => throw s!"unexpected entry {label}"

/-- The presentation fields, shared by bare and strategy-bearing files. -/
def decodePresentation (imports name theories entry : Atom) : Decode Module := do
  let imports ← (← list imports).mapM fun item => do
    match ← node item with
    | ("MImport", [file, qualifier]) => pure ⟨← token file, ← token qualifier⟩
    | (label, _) => throw s!"unexpected import {label}"
  let entry ← entryTarget entry
  pure { imports, name := ← token name, theories := ← (← list theories).mapM theory, entry }

/-- All theory readers share the same application and declaration
positions. Strategies are checked in their own lexical scope, including
when a client selects only the underlying rule theory. -/
def fileFields (tree : Atom) : Decode (Atom × Atom × Atom × List Atom × Atom) := do
  match ← node tree with
  | ("MFile",[im,n,ts,entry]) =>
    return (im,n,← DefinitionSyntax.theories ts,[],← DefinitionSyntax.entry entry)
  | ("MFileAttached",[im,n,ts,first,rest,entry]) =>
    return (im,n,← DefinitionSyntax.theories ts,first :: (← list rest),← DefinitionSyntax.entry entry)
  | (tag,_) => throw s!"unexpected module file {tag}"

def checkedFields (tree : Atom) :
    Decode (Atom × Atom × Atom × List Control.AuthoredEvaluation.Named.StrategyBlock × Atom) := do
  let (im,n,ts,blocks,entry) ← fileFields tree
  return (im,n,ts,← blocks.mapM Control.AuthoredEvaluation.Named.decodeAttached,entry)

def documentParts (atom : Atom) : Decode (Module × List Atom) := do
  let (im,n,ts,blocks,entry) ← fileFields atom
  return (← decodePresentation im n ts entry,blocks)

def decodeDocument (atom : Atom) : Decode Document := do
  let (im,n,ts,blocks,entry) ← checkedFields atom
  return ⟨← decodePresentation im n ts entry,blocks⟩

def decode (atom : Atom) : Decode Module := (decodeDocument atom).map Document.presentation

/-- The trees of a `(LangDef:AuthoredParseAccepted …)` result. -/
def acceptedTrees : Atom → Decode (List Atom)
  | .expression (.symbol "LangDef:AuthoredParseAccepted" :: rest) =>
      match rest.getLast? with
      | some (.expression trees) => pure trees
      | _ => throw "no trees in the accepted parse"
  | other => throw s!"not an accepted parse: {repr other}"

end Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
