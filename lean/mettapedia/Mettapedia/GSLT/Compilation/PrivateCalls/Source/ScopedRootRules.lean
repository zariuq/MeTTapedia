module

public import Mettapedia.GSLT.Compilation.PrivateCalls.ReceiptLayout

public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.PortScopes
public import Mettapedia.GSLT.LanguageDef.WellSortedChecker
public import Mettapedia.OSLF.MeTTaIL.GeneralPremiseSchemaTyping
public import Mettapedia.OSLF.MeTTaIL.ReferenceStep
public import Lean.Data.Json.Printer
public import Lean.Data.Json.FromToJson.Basic

/-!
# Lowering scoped root rules

The source constructor declarations determine the sorts of every field and
the ordered context of every capture. The paper writer uses the lexical
variables of that context as higher-order arguments. Rule identity is the
source occurrence ordinal.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Source.ScopedRootRules

open Mettapedia.OSLF.MeTTaIL Syntax
open LanguageDef.WellSorted (HasType checkHasType checkHasType_sound FreeTypeContext
  matchesParameterRepresentation? bareCollectionElementType?)
open GeneralPremise.SchemaTyping (checkSchemaType checkSchemaType_sound)

structure Capture where
  name : String
  context : List TypeExpr
  sort : TypeExpr
  deriving Repr, DecidableEq

/-- A scoped operand retains the binder domain. Selections index the authored
constructor or capture inventory. Captures take explicit lexical arguments. -/
inductive Operand where
  | ctor (ordinal : Nat) (fields : List Operand)
  | vector (elements : List Operand)
  | set (elements : List Operand)
  | setUnion (elements : List Operand) (rest : Operand)
  | bound (index : Nat)
  | external (name : String) (sort : TypeExpr)
  | capture (ordinal : Nat) (arguments : List Operand)
  | abstraction (domain : TypeExpr) (body : Operand) (display : Option String := none)
  | application (function argument : Operand)

structure Side where
  term : Operand
  captures : List Capture

inductive Reading where
  | left
  | right
  | object
  deriving DecidableEq

def form (head : String) (children : List String) : String :=
  if children.isEmpty then head else "(" ++ String.intercalate " " (head :: children) ++ ")"

def constructor (index : Nat) : String := s!"PcCtor{index}"

def hexDigit (digit : Nat) : Char :=
  Char.ofNat (if digit < 10 then 48 + digit else 87 + digit)

def externalName (name : String) : String :=
  String.ofList (name.toUTF8.toList.flatMap fun byte =>
    [hexDigit (byte.toNat / 16),hexDigit (byte.toNat % 16)])

def captureToken (index : Nat) : String := s!"$g{index}"

def localName (level : Nat) : String := s!"x{level}"

def abstraction (depth : Nat) (body : String) : String :=
  "(" ++ localName depth ++ ". " ++ body ++ ")"

def binderName (display : Option String) (fallback : String) : String :=
  match display with
  | some name =>
    if !name.startsWith "Pc" && (name.toList.head?.any fun c => c.isAlpha || c == '_') &&
        name.toList.all (fun c => c.isAlphanum || c == '_') then name else fallback
  | none => fallback

def renderBound (reading : Reading) (names : Nat → String) (depth index : Nat) : String :=
  let level := depth - 1 - index
  let name := names level
  if reading == .object || (List.range' (level + 1) index).any (fun other => names other == name) then
    s!"^{index}"
  else name

mutual
def renderWith (reading : Reading) (names : Nat → String) (depth : Nat) : Operand → String
  | .ctor ordinal fields => form (constructor ordinal) (renderListWith reading names depth fields)
  | .vector elements => form "PcVector" (renderListWith reading names depth elements)
  | .set elements => form "set" (renderListWith reading names depth elements)
  | .setUnion elements rest => form "union-of"
      [form "set" (renderListWith reading names depth elements),renderWith reading names depth rest]
  | .bound index => renderBound reading names depth index
  | .external name _ => form "PcFree" [(Lean.toJson (externalName name)).compress]
  | .capture ordinal arguments => form (captureToken ordinal) (renderListWith reading names depth arguments)
  | .application function argument => form "@apply"
      [renderWith reading names depth function, renderWith reading names depth argument]
  | .abstraction _ body display =>
    let name := binderName display (names depth)
    let text := renderWith reading (fun i => if i == depth then name else names i) (depth + 1) body
    if reading == .object then form "lam" [text] else "(" ++ name ++ ". " ++ text ++ ")"

def renderListWith (reading : Reading) (names : Nat → String) (depth : Nat) : List Operand → List String
  | [] => []
  | first :: rest => renderWith reading names depth first :: renderListWith reading names depth rest
end

def render (reading : Reading) (depth : Nat) : Operand → String := renderWith reading localName depth

structure Assembly where
  goals : List String
  value : String

def Assembly.node (head : String) (children : List Assembly) : Assembly :=
  ⟨children.flatMap Assembly.goals, form head (children.map Assembly.value)⟩

def Assembly.buildSet (path : List Nat) (parts : Assembly) (rest : Option Assembly) : Assembly :=
  let name := "$set" ++ String.intercalate "_" (path.reverse.map toString)
  match rest with
  | none => ⟨parts.goals ++ [form "set-of" [parts.value,name]],name⟩
  | some tail => ⟨parts.goals ++ tail.goals ++ [form "union-of" [parts.value,tail.value,name]],name⟩

mutual
/-- Construct an output from its operands. Collection construction uses the
same value operations as an ordinary premise at this scope. -/
def assemble (path : List Nat) : Operand → Assembly
  | .ctor index fields => Assembly.node (constructor index) (assembleFields path 0 fields)
  | .vector fields => Assembly.node "PcVector" (assembleFields path 0 fields)
  | .set elements => Assembly.buildSet path (Assembly.node "set" (assembleFields path 0 elements)) none
  | .setUnion elements rest =>
    Assembly.buildSet path (Assembly.node "set" (assembleFields (0 :: path) 0 elements))
      (some (assemble (1 :: path) rest))
  | .capture index arguments => Assembly.node (captureToken index) (assembleFields path 0 arguments)
  | .application function argument =>
    Assembly.node "@apply" [assemble (0 :: path) function,assemble (1 :: path) argument]
  | operand => ⟨[],render .right 0 operand⟩

def assembleFields (path : List Nat) (index : Nat) : List Operand → List Assembly
  | [] => []
  | operand :: rest => assemble (index :: path) operand :: assembleFields path (index + 1) rest
end

def readConstructor (language : LanguageDef.Source) (label : String) :
    Except String (Nat × GrammarRule) :=
  match language.terms.zipIdx.filter (fun entry => entry.1.label == label) with
  | [(declaration, index)] => .ok (index, declaration)
  | _ => .error s!"{label}: expected exactly one constructor declaration"

def captureIndex (captures : List Capture) (name : String) : Option Nat :=
  (captures.map Capture.name).idxOf? name

/-- Source capture instantiation lifts a body by the number of newly
introduced binders. The outer suffix supplies its lexical arguments. -/
def captureLocals (context : List TypeExpr) (saved : List TypeExpr) : Option (List Nat) :=
  let added := context.length - saved.length
  if context.drop added = saved then
    some ((List.range saved.length).reverse.map (added + ·))
  else none

theorem captureLocals_exact {context saved : List TypeExpr} {positions : List Nat}
    (read : captureLocals context saved = some positions) :
    positions.reverse.map (fun index => context[index]?) = saved.map some := by
  by_cases suffix : context.drop (context.length - saved.length) = saved
  · have samePositions : positions = (List.range saved.length).reverse.map
        ((context.length - saved.length) + ·) := by simpa [captureLocals,suffix] using read.symm
    subst positions
    simp only [← List.map_reverse, List.reverse_reverse, List.map_map]
    apply List.ext_getElem?
    intro index
    by_cases valid : index < saved.length
    · simp [valid]
      have selected := congrArg (fun sorts : List TypeExpr => sorts[index]?) suffix
      simpa [List.getElem?_drop, List.getElem?_eq_getElem valid, Nat.add_comm] using selected
    · simp [valid]
  · simp [captureLocals,suffix] at read

theorem captured_substitution (sites : Pattern) (bindings : Match.Bindings) (depth : Nat)
    {name : String} {body replacement : Pattern}
    (capture : Match.captureDepth name 0 sites = some (depth + 1))
    (found : bindings.find? (·.1 == name) = some (name, body)) :
    Match.applyBindingsScoped sites bindings depth (.subst (.fvar name) replacement) =
      Substitution.instantiateBVar (Match.applyBindingsScoped sites bindings depth replacement) body := by
  simp [Match.applyBindingsScoped, found, capture, Substitution.liftBVars_zero]

/-- Substitution consumes the innermost binder of the captured body. -/
theorem root_substitution {source : RewriteRule} {bindings : Match.Bindings}
    {name : String} {body replacement : Pattern}
    (reads : ReferenceStep.readsByCapture source = true)
    (right : source.right = .subst (.fvar name) replacement)
    (depth : Match.captureDepth name 0 (ReferenceStep.captureSites source) = some 1)
    (found : bindings.find? (·.1 == name) = some (name, body)) :
    ReferenceStep.ruleReduct? source bindings = some
      (Substitution.instantiateBVar
        (Match.applyBindingsScoped (ReferenceStep.captureSites source) bindings 0 replacement) body) := by
  rw [ReferenceStep.ruleReduct?_of_readsByCapture reads, right]
  exact congrArg some (captured_substitution (ReferenceStep.captureSites source) bindings 0 depth found)

def readVariable (reading : Reading) (captures : List Capture) (name : String)
    (context : List TypeExpr) (sort : TypeExpr) : Except String Side := do
  let (index, actual, captures) ← match captureIndex captures name with
    | some index =>
      let some actual := captures[index]? | throw "invalid capture index"
      pure (index,actual,captures)
    | none =>
      unless reading == .left do throw s!"{name}: no capture at this occurrence"
      let actual : Capture := ⟨name,context,sort⟩
      pure (captures.length,actual,captures ++ [actual])
  unless actual.sort == sort do throw s!"{name}: conflicting capture sorts"
  if reading == .left && actual.context != context then
    throw s!"{name}: captures disagree on their ordered local context"
  let some locals := captureLocals context actual.context
    | throw s!"{name}: use does not supply the capture's context"
  return ⟨.capture index (locals.map Operand.bound), captures⟩

/-- Constructor fields require the binder shape of their declaration.
Names on a binder annotate that shape for printing. -/
def matchesField (parameter : TermParam) (term : Pattern) : Bool :=
  match parameter, term with
  | .simple .., _ => true
  | .abstractionNamed .., .lambda .. => true
  | .multiAbstractionNamed .., .multiLambda .. => true
  | _, _ => false

theorem matchesField_iff (parameter : TermParam) (term : Pattern) :
    matchesField parameter term = matchesParameterRepresentation? parameter term.eraseBinderMetadata := by
  cases parameter <;> cases term <;> rfl

abbrev ReadCapture :=
  List Nat → List Capture → String → List TypeExpr → TypeExpr → Except String Side

def collectionField (language : LanguageDef.Source) (kind : CollType) (sort : TypeExpr) :
    Option (TypeExpr × Option Nat) :=
  match sort with
  | .collection actual element => if kind == actual then some (element, none) else none
  | _ =>
    match language.terms.zipIdx.filterMap (fun (rule, ordinal) =>
        (bareCollectionElementType? rule kind sort).map fun element => (element, some ordinal)) with
    | [field] => some field
    | _ => none

mutual
def lowerAt (language : LanguageDef.Source) (reading : Reading) (free : FreeTypeContext)
    (read : ReadCapture) (domains : Option (List TypeExpr → List TypeExpr))
    (path : List Nat) (context : List TypeExpr)
    (sort : TypeExpr) (captures : List Capture) (source : Pattern) : Except String Side := do
  match source with
  | .fvar name =>
    if reading == .object then
      unless free name == some sort do throw s!"{name}: expected an external declaration at this sort"
      return ⟨.external name sort, captures⟩
    else read path captures name context sort
  | .bvar index =>
    unless context[index]? == some sort do throw s!"bound variable {index} has the wrong sort or scope"
    return ⟨.bound index,captures⟩
  | .apply head children =>
    let (index, declaration) ← readConstructor language head
    unless sort == .base declaration.category && children.length == declaration.params.length do
      throw s!"{head}: constructor sort or arity disagrees with its declaration"
    let (args,accumulated) ← lowerArguments language reading free read domains path 0 context
      captures children declaration.params
    return ⟨.ctor index args, accumulated⟩
  | .lambda display body =>
    let .arrow domain result := sort | throw "an abstraction needs an arrow field type"
    let part ← lowerAt language reading free read domains (path ++ [0]) (domain :: context) result captures body
    return { part with term := .abstraction domain part.term display }
  | .multiLambda count displays body =>
    let .arrow (.multiBinder domain) result := sort | throw "a multiple abstraction needs a binder field type"
    let binders := List.replicate count domain
    let part ← lowerAt language reading free read domains (path ++ [0]) (binders ++ context) result captures body
    let abstracted := (List.range count).foldr (fun i tail => .abstraction domain tail displays[i]?) part.term
    return { part with term := abstracted }
  | .subst body replacement =>
    unless reading == .right do throw "a substitution is an output computation"
    if let some choices := domains then
      let some result := (choices context).findSome? fun domain => do
        let function ← (lowerAt language reading free read domains (path ++ [0])
          (domain :: context) sort captures body).toOption
        let argument ← (lowerAt language reading free read domains (path ++ [1])
          context domain function.captures replacement).toOption
        return (⟨.application (.abstraction domain function.term) argument.term, argument.captures⟩ : Side)
        | throw "the substitution does not have a declared domain"
      return result
    else
      let .fvar name := body | throw "a substitution requires the type of its binder"
      let some index := captureIndex captures name | throw s!"{name}: substitution has no captured body"
      let some actual := captures[index]? | throw "invalid substitution capture"
      let domain :: surrounding := actual.context | throw s!"{name}: substitution needs a captured binder"
      unless surrounding == context do
        throw s!"{name}: substitution does not eliminate the captured binder in this context"
      unless actual.sort == sort do throw s!"{name}: substitution result has the wrong sort"
      let argument ← lowerAt language reading free read domains (path ++ [1]) context domain captures replacement
      let outer := (List.range context.length).reverse.map Operand.bound
      return ⟨.capture index (outer ++ [argument.term]), argument.captures⟩
  | .collection kind elements rest =>
    unless kind == .vec || kind == .hashSet do throw "this collection needs its declared matching rules"
    let some (element, constructor) := collectionField language kind sort
      | throw "the collection has the wrong element sort"
    let wrap := fun value => constructor.elim value (fun index => Operand.ctor index [value])
    if reading == .left && !elements.isEmpty && (kind == .hashSet || rest.isSome) then
      throw "a nonempty collection selection needs its scoped remainder"
    let parameters := List.replicate elements.length (TermParam.simple "" element)
    let (values, captures) ← lowerArguments language reading free read domains path 0 context
      captures elements parameters
    match rest with
    | none =>
      if kind == .hashSet && reading == .right && !context.isEmpty then
        throw "a set assembly under a binder needs scoped output premises"
      return ⟨wrap (if kind == .vec then .vector values else .set values), captures⟩
    | some name =>
      unless reading != .object do throw "a collection object has no rest metavariable"
      let tail ← read (path ++ [elements.length]) captures name context (.collection kind element)
      if values.isEmpty then return {tail with term := wrap tail.term}
      if kind == .hashSet then
        unless context.isEmpty do throw "a set assembly under a binder needs scoped output premises"
        return {tail with term := wrap (.setUnion values tail.term)}
      throw "a vector splice needs an ordered assembly"
termination_by sizeOf source

def lowerArguments (language : LanguageDef.Source) (reading : Reading) (free : FreeTypeContext)
    (read : ReadCapture) (domains : Option (List TypeExpr → List TypeExpr))
    (path : List Nat) (index : Nat) (context : List TypeExpr)
    (captures : List Capture) (children : List Pattern) (parameters : List TermParam) :
    Except String (List Operand × List Capture) := do
  match children, parameters with
  | [], [] => return ([], captures)
  | child :: more, parameter :: remaining =>
    let some port := PortScopes.read? parameter | throw s!"{parameter.bodyName}: invalid field type"
    unless matchesField parameter child do
      throw s!"{parameter.bodyName}: incorrect binder representation"
    let front ← lowerAt language reading free read domains (path ++ [index]) context port.parameterType captures child
    let (tail,accumulated) ← lowerArguments language reading free read domains path (index + 1) context
      front.captures more remaining
    return (front.term :: tail, accumulated)
  | _, _ => throw "constructor arguments disagree with its declared parameters"
termination_by sizeOf children
end

def lower (language : LanguageDef.Source) (reading : Reading) (free : FreeTypeContext) (context : List TypeExpr)
    (sort : TypeExpr) (captures : List Capture) (source : Pattern) : Except String Side :=
  lowerAt language reading free (fun _ => readVariable reading) none [] context sort captures source

def declaredUse (language : LanguageDef.Source) (source : RewriteRule) (specification : RuleBindingSpec)
    (site : RulePatternSite) : ReadCapture := fun path captures name context sort => do
  let some dependencies := RuleBinding.dependencies? specification name
    | throw s!"{name}: no declared dependency types"
  let (index, capture, captures) ← match captureIndex captures name with
    | some index =>
      let some known := captures[index]? | throw "invalid capture index"
      pure (index, known, captures)
    | none =>
      unless site == .left do throw s!"{name}: no binding at this occurrence"
      let opened : Capture := ⟨name, dependencies, sort⟩
      pure (captures.length, opened, captures ++ [opened])
  unless capture.sort == sort && capture.context == dependencies do
    throw s!"{name}: occurrence does not have the type of its captured abstraction"
  let some arguments := RuleBinding.arguments? source specification name site path
    | throw s!"{name}: no declared substitution at this occurrence"
  if site == .left then
    unless (RuleBinding.variableSpine? context.length arguments).isSome do
      throw s!"{name}: a matching occurrence expects distinct bound arguments"
  let operands ← (arguments.zip dependencies).reverse.mapM fun (argument, type) =>
    (·.term) <$> lower language .object .empty context type [] argument
  return ⟨.capture index operands, captures⟩

/-- Instantiate the authored occurrence arguments in dependency order.
The abstraction in the target notation accepts the outermost argument
first. The declaration, rather than lexical depth, chooses those terms. -/
def conclusion (language : LanguageDef.Source) (source : RewriteRule) (sort : TypeExpr)
    (captures : List Capture) : Except String Side := do
  if ReferenceStep.leftByCapture source && ReferenceStep.readsByCapture source then
    lower language .right .empty [] sort captures source.right
  else
    let some spec := source.bindings | throw s!"{source.name}: a moved capture needs an explicit substitution"
    lowerAt language .right .empty (declaredUse language source spec .right)
      (some (GeneralPremise.SchemaTyping.declaredDomains language source)) [] [] sort captures source.right

structure InputPlan (language : LanguageDef.Source) (source : RewriteRule) where
  sort : TypeExpr
  captures : List Capture
  typed : HasType language (FreeTypeContext.ofList (captures.map fun c => (c.name,c.sort))) []
    source.left.eraseBinderMetadata sort
  term : Operand

def compileInput (language : LanguageDef.Source) (source : RewriteRule) : Except String (InputPlan language source) := do
  let sort ← match source.left with
    | .apply head _ => do
      let (_, declaration) ← readConstructor language head
      pure (.base declaration.category)
    | .collection kind .. => do
      let sorts := (language.types.map (fun d => TypeExpr.base d.name)).filter
        (fun sort => (collectionField language kind sort).isSome)
      let [sort] := sorts | throw s!"{source.name}: the bare collection needs a unique declared result sort"
      pure sort
    | _ => throw s!"{source.name}: expected a constructor-rooted rule"
  let left ← if ReferenceStep.leftByCapture source then
    lower language .left .empty [] sort [] source.left
  else do
    let some spec := source.bindings
      | throw s!"{source.name}: the contextual pattern needs declared arguments"
    unless RuleBinding.admittedFor source spec do
      throw s!"{source.name}: the binding declaration does not address the authored occurrences"
    unless source.premises.isEmpty do
      throw s!"{source.name}: declared input spines with premises require scoped premise instantiation"
    lowerAt language .left .empty (declaredUse language source spec .left) none [] [] sort [] source.left
  let claims := left.captures.map fun capture => (capture.name, capture.sort)
  if checked : checkSchemaType [] language (FreeTypeContext.ofList claims) [] source.left.eraseBinderMetadata sort = true then
    return ⟨sort,left.captures,checkSchemaType_sound checked,left.term⟩
  else throw s!"{source.name}: the input does not check at its declared sort"

structure Plan (language : LanguageDef.Source) (source : RewriteRule) where
  sort : TypeExpr
  captures : List Capture
  premiseFree : source.premises = []
  inputTyped : HasType language (FreeTypeContext.ofList (captures.map fun c => (c.name,c.sort))) []
    source.left.eraseBinderMetadata sort
  input : Operand
  result : Operand

/-- Each plan is checked against the actual constructor inventory of the
source theory. Premises with their own outcomes are handled by the enclosing
premised rule compiler. -/
def compile (language : LanguageDef.Source) (source : RewriteRule) : Except String (Plan language source) := do
  if empty : source.premises = [] then
    let input ← compileInput language source
    let claims := input.captures.map fun capture => (capture.name, capture.sort)
    unless source.typeContext.all (fun declared => claims.contains declared) do
      throw s!"{source.name}: captures disagree with declared source types"
    let rhs ← conclusion language source input.sort input.captures
    return ⟨input.sort,input.captures,empty,input.typed,input.term,rhs.term⟩
  else throw s!"{source.name}: this root compiler requires an unconditional rule"

def objectOperand (language : LanguageDef.Source) (sort : TypeExpr) (source : Pattern)
    (free : FreeTypeContext := .empty) :
    Except String (Subtype fun _ : Operand => HasType language free [] source sort) := do
  if checked : checkHasType language free [] source sort = true then
    let result ← lower language .object free [] sort [] source
    return ⟨result.term,checkHasType_sound checked⟩
  else throw "the root call input is ill-sorted"

def input (language : LanguageDef.Source) (sort : TypeExpr) (source : Pattern)
    (free : FreeTypeContext := .empty) : Except String String :=
  (fun encoded => render .object 0 encoded.val) <$> objectOperand language sort source free

def captureTerm (capture : Capture) (index : Nat) : Operand :=
  let slots := (List.range capture.context.length).reverse.map Operand.bound
  capture.context.foldl (fun body domain => .abstraction domain body) (.capture index slots)

def carrierChecks (captures : List Capture) : List String :=
  captures.zipIdx.filterMap fun (capture,index) =>
    match capture.sort, capture.context with
    | .collection .hashSet _, [] => some (form "set-of" [captureToken index,"$_"])
    | _, _ => none

def Plan.captureFields {language : LanguageDef.Source} {source : RewriteRule}
    (plan : Plan language source) : List (String × String) :=
  plan.captures.zipIdx.map fun (c,i) => (c.name, render .right 0 (captureTerm c i))

def Plan.clause {language : LanguageDef.Source} {source : RewriteRule} (plan : Plan language source)
    (ordinal : Nat) (judgment evidence : String) : String :=
  let result := assemble [] plan.result
  form "infer" ([guestRuleLabel ordinal] ++ carrierChecks plan.captures ++ result.goals ++ ["---",
    form judgment [render .left 0 plan.input, result.value, evidence]])

def Plan.paper {language : LanguageDef.Source} {source : RewriteRule} (plan : Plan language source)
    (ordinal : Nat) (judgment : String := "guest-step") : String :=
  plan.clause ordinal judgment (form (guestProofTag ordinal) (plan.captureFields.map Prod.snd))

/-- Select named captures for a caller's declared receipt constructor. -/
def Plan.paperWithReceipt {language : LanguageDef.Source} {source : RewriteRule} (plan : Plan language source)
    (ordinal : Nat) (tag : String) (names : List String) (judgment : String := "guest-step") :
    Except String String := do
  let fields := plan.captureFields
  let arguments ← names.mapM fun name => do
    let some value := fields.lookup name | throw s!"{source.name}: no witness field named {name}"
    return value
  return plan.clause ordinal judgment (form tag arguments)

/-- Close each capture over its own binders in source order. The surrounding
context stays available to the resulting abstraction. -/
def captureOperands (language : LanguageDef.Source) (source : RewriteRule)
    (captures : List Capture) (bindings : Match.Bindings)
    (free : FreeTypeContext := .empty) (bound : List TypeExpr := []) : Except String (List Operand) :=
  captures.mapM fun capture => do
    let some (_, matched) := bindings.find? (·.1 == capture.name)
      | throw s!"{capture.name}: missing source capture in the witness"
    let body ← if ReferenceStep.leftByCapture source then pure matched else do
      let some spec := source.bindings | throw "missing binding declaration"
      let some value := DeclaredInstantiation.contextualValue? source spec
        (ReferenceStep.captureSites source) bound.length capture.name matched
        | throw s!"{capture.name}: the match does not instantiate the declared capture"
      unless value.dependencies == capture.context do throw "the capture has a different dependency context"
      pure value.body
    let context := capture.context ++ bound
    unless checkHasType language free context body.eraseBinderMetadata capture.sort do
      throw s!"{capture.name}: source capture has the wrong context or sort"
    let result ← lower language .object free context capture.sort [] body
    pure (capture.context.foldl (fun term domain => .abstraction domain term) result.term)

def Plan.evidenceOperands {language : LanguageDef.Source} {source : RewriteRule} (plan : Plan language source)
    (bindings : Match.Bindings) (free : FreeTypeContext := .empty) : Except String (List Operand) :=
  captureOperands language source plan.captures bindings free

def Plan.expectedEvidence {language : LanguageDef.Source} {source : RewriteRule} (plan : Plan language source)
    (ordinal : Nat) (bindings : Match.Bindings) (free : FreeTypeContext := .empty) : Except String String := do
  return form s!"PcProof{ordinal}" ((← plan.evidenceOperands bindings free).map (render .object 0))

def paperProgram (clauses : List String) : String :=
  String.intercalate "\n" (["(space set)", "(native-binder lam)",
    "(mode guest-step (in $subject) (out $changed $proof))"] ++ clauses) ++ "\n"

def rootProgram (language : LanguageDef.Source) : Except String String :=
  paperProgram <$> language.rewrites.zipIdx.mapM fun (source,ordinal) => do
    let plan ← compile language source
    return plan.paper ordinal

#guard render .left 0
    (.abstraction (.base "Term") (.abstraction (.base "Term") (.bound 1) (some "inner")) (some "outer")) ==
    "(outer. (inner. outer))"

#guard render .left 0
    (.abstraction (.base "Term") (.abstraction (.base "Term") (.bound 1) (some "x")) (some "x")) ==
    "(x. (x. ^1))"

end Mettapedia.GSLT.Compilation.PrivateCalls.Source.ScopedRootRules
