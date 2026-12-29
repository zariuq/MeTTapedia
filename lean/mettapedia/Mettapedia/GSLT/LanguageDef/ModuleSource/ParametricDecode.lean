module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricSpelling
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentNotation

/-!
# Sort parameters in the labelled module grammar

`Types { Pair(A,B); }` binds names at the declaration of a family. Each
constructor, rule and judgment introduces an independent list of parameters
in square brackets. A parameter used as a sort denotes a variable in this
list. The same spelling may name a term variable in the context. Arrow
domains, binder positions, conditional claims and collections all use this
one reading of sorts.

The input consists of the common LBNF trees. A lexical block supplies
the written declarations to the module assembly. All branches share
one sort environment after the import and export choices are resolved.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDecode

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token operator pattern syntaxItemsOf Child elements subterms packItems)

def collection? : String → Option CollType
  | "Vec" => some .vec
  | "HashSet" => some .hashSet
  | "HashBag" => some .hashBag
  | _ => none

def parameters (atom : Atom) : Decode (List String) := do
  let names ← (← list atom).mapM token
  if names.isEmpty then throw "expected a sort parameter"
  unless names.Nodup do throw "repeated sort parameter"
  return names

def family (atom : Atom) : Decode Family := do
  match ← node atom with
  | ("SRow", [name]) => return ⟨.plain (← token name), []⟩
  | ("SCarrier", [name, carrier]) =>
    let k ← match ← token carrier with
      | "String" => pure CarrierKind.builtinString
      | "Int" => pure CarrierKind.builtinInt
      | "Bool" => pure CarrierKind.builtinBool
      | "label" => pure CarrierKind.tokenLabel
      | "raw" => pure CarrierKind.tokenRaw
      | "proofTok" => pure CarrierKind.tokenProof
      | "path" => pure CarrierKind.tokenPath
      | name => throw s!"unknown carrier {name}"
    return ⟨⟨← token name, k⟩, []⟩
  | ("SFamily", [name, vars]) =>
    let head ← token name
    if (collection? head).isSome then throw s!"{head} is a built-in collection"
    return ⟨.plain head, ← parameters vars⟩
  | (tag, _) => throw s!"unexpected sort declaration {tag}"

abbrev Tokens := List (String × List PresentationRows.RegexItem)

def tokenRow (b : Atom) : Decode (Option (String × List PresentationRows.RegexItem)) := do
  let ("TToken",_) ← node b | return none
  let .directive (.token name items) ← LbnfDecode.presentationRow b
    | throw "expected a token declaration"
  return some (name,items)

/-- A line which orders the operators of the notation. It declares no constructor. -/
def priorityRow (b : Atom) : Decode (Option (PriorityOrder.Line String)) := do
  let ("TPriorities",[word,groups]) ← node b | return none
  return some (← LbnfDecode.priorities word groups)

/-- A token introduces one nullary family. Its recognizer remains in
the written section. An explicit type declaration keeps its carrier. -/
def addTokens (families : List Family) (tokens : Tokens) : List Family :=
  let fresh := (tokens.map Prod.fst).eraseDups.filter (fun x => (heads families x).isNone)
  families ++ fresh.map fun x => ⟨⟨x,.tokenRaw⟩,[]⟩

/-- The declarations in scope determine arities independently of term names. -/
def extend (base : List Family) (blocks : List Atom) : Decode (List Family) := do
  let mut result := base
  let mut tokens := []
  for block in blocks do
    if let ("BTypes", [entries]) := ← node block then
      for entry in ← list entries do
        let f ← family entry
        if (heads result f.head.name).isSome then
          throw s!"duplicate sort declaration {f.head.name}"
        result := result ++ [f]
    if let ("BTerms", [entries]) := ← node block then
      for entry in ← list entries do
        if let some lex ← tokenRow entry then tokens := lex :: tokens
  return addTokens result tokens.reverse

open ParametricDeclarations (Written)
open Mettapedia.OSLF.MeTTaIL

abbrev Scoped (xs : List String) := SortExpr (Parameter xs)
variable (xs : List String)

/-- Parameters bind locally. A global head may arrive through a different
arm of a join and is resolved in the common signature. -/
def head (name : String) (args : List (Scoped xs)) : Decode (Scoped xs) := do
  if h : name ∈ xs then
    unless args.isEmpty do throw s!"sort parameter {name} has no arguments"
    return .param ⟨name,h⟩
  if let some k := collection? name then
    if let [a] := args then return .collection k a
    unless args.isEmpty do throw s!"expected one argument of {name}"
  return .con name args

/-- Check a single application against a given sort signature. -/
def applyHead (H : Sorts) (xs : List String) (name : String)
    (args : List (InScope H xs)) : Decode (InScope H xs) := do
  ParametricDeclarations.confirm H (← head xs name (args.map Ty.expr))

def typeArguments (tree : Atom) : Decode (List (Child tree)) := do
  (← elements tree).mapM fun (arg : Child tree) => do
    let ("TyArg", [t]) ← subterms arg | throw "expected a sort argument"
    return ⟨t, lt_trans t.property arg.property⟩

def sort (tree : Atom) : Decode (Scoped xs) := do
  match ← subterms tree with
  | ("TyBase", [x]) => head xs (← token x) []
  | ("TyColl", [c,a]) => head xs (← token c) [← sort a]
  | ("TyApp", [c,a,more]) =>
    let rest ← (← typeArguments more).mapM fun t => sort t.val
    head xs (← token c) ((← sort a) :: rest)
  | ("TyArrow", [a,b]) => return .arrow (← sort a) (← sort b)
  | ("TyMultiArrow", [a,b]) => return .arrow (.multiBinder (← head xs (← token a) [])) (← sort b)
  | (tag, _) => throw s!"unexpected sort expression {tag}"
termination_by sizeOf tree


def bindings (tree : Atom) : Decode (List (String × Scoped xs)) := do
  let ctx ← (← list tree).mapM fun entry => do
    let ("CBinding", [name,ty]) ← node entry | throw "expected a binding"
    return (← token name, ← sort xs ty)
  unless (ctx.map Prod.fst).Nodup do throw "duplicate term variable"
  return ctx

/-- A fixed block introduces one local at each arrow. A variadic
field keeps the entire abstraction as its argument until a use
determines its width. -/
def blockField (id : String) (names : List String) (t : Scoped xs) : Decode (Field (Scoped xs)) := do
  unless names.Nodup do throw "duplicate binder name"
  match t with
  | .arrow (.multiBinder _) _ => return ⟨id,[],t⟩
  | .con _ [] | .param _ => return ⟨id,[],.arrow (.multiBinder t) t⟩
  | _ =>
    if names.isEmpty then throw "a fixed block needs a binder"
    let mut body := t
    let mut locals := #[]
    for x in names do
      let .arrow a b := body | throw "a binding field has fewer domains than binders"
      locals := locals.push (some x,a)
      body := b
    return ⟨id,locals.toList.reverse,body⟩

def field (tree : Atom) : Decode (Field (Scoped xs)) := do
  match ← node tree with
  | ("TPSimple", [name,ty]) => return ⟨← token name, [], ← sort xs ty⟩
  | ("TPBinder", [binder,name,ty]) => abstraction (some (← token binder)) name ty
  | ("TPAnon", [name,ty]) => abstraction none name ty
  | ("TPMulti", [binders,name,ty]) =>
    blockField xs (← token name) (← (← list binders).mapM token) (← sort xs ty)
  | ("TPMultiEmpty", [name,ty]) => blockField xs (← token name) [] (← sort xs ty)
  | (tag, _) => throw s!"unexpected term parameter {tag}"
where
  abstraction (binder : Option String) (name ty : Atom) : Decode (Field (Scoped xs)) := do
    let id ← token name
    match ← node ty with
    | ("TyMultiArrow", _) => blockField xs id binder.toList (← sort xs ty)
    | ("TyArrow", [a,b]) => return ⟨id, [(binder, ← sort xs a)], ← sort xs b⟩
    | _ =>
      let a ← sort xs ty
      if let .collection .. := a then throw "a collection binder needs an arrow sort"
      return ⟨id, [(binder,a)], a⟩

/-- All schemata introduce variables before the context. Neither the result
nor a premise can add a variable to this scope. -/
def quantify {F : Type → Type} (vars : List String)
    (read : Decode (F (Scoped vars))) : Decode (Written F) := do
  if h : vars.Nodup then return ⟨vars, h, ← read⟩
  throw "repeated sort parameter"

/-- The grammar preserves the old labels for ordinary and monomorphic
constructors. Both enter the same set of declarations. -/
def constructor (tree : Atom) : Decode (Written Constructor) := do
  match ← node tree with
  | ("TPoly", [name,vars,params,items,ty]) | ("TPolyCore", [name,vars,params,items,ty]) =>
    let names ← parameters vars
    read names name params items (sort names ty)
  | ("TApplied", [name,params,items,c,args]) | ("TAppliedCore", [name,params,items,c,args]) =>
    read [] name params items (head [] (← token c) (← (← typeArguments args).mapM fun t => sort [] t.val))
  | ("TDeclMod", [name,params,items,c,_]) | ("TDeclCoreMod", [name,params,items,c,_]) =>
    let (row,marked) ← LbnfDecode.termDeclWithBare tree
    unless marked && row.algebra?.isNone do throw "expected a bare collection declaration"
    read [] name params items (head [] (← token c) [])
  | ("TDecl", [name,params,items,c]) | ("TDeclCore", [name,params,items,c])
  | ("TDeclQuoted", [name,params,items,c]) =>
    read [] name params items (head [] (← token c) [])
  | ("TDeclPolicy", [name,params,items,c,policy]) | ("TDeclCorePolicy", [name,params,items,c,policy]) =>
    let _ ← LbnfDecode.evalPolicy policy
    read [] name params items (head [] (← token c) [])
  | (tag, _) => throw s!"unexpected constructor {tag}"
where
  read (vars : List String) (name params items : Atom) (result : Decode (Scoped vars)) :=
    quantify (F := Constructor) vars do
      let args ← (← list params).mapM (field vars)
      unless (args.map Field.name).Nodup do throw "duplicate term parameter"
      return ⟨← operator name, args, ← result, ← syntaxItemsOf (← list items)⟩

/-- Separate the optional sort telescope from a named declaration. -/
def named (atom : Atom) : Decode (String × String × List String × List Atom) := do
  let (tag, name :: args) ← node atom | throw "expected a named declaration"
  if tag.endsWith "Poly" then
    let vars :: rest := args | throw "missing sort parameters"
    return ((tag.dropEnd 4).toString, ← token name, ← parameters vars, rest)
  return (tag, ← token name, [], args)

def judgment (tree : Atom) : Decode (Written Judgment) := do
  let (tag, id, names, args) ← named (← Judgments.Notation.signature tree)
  quantify names do
    let (ins, outs, mode) ← match tag, args with
      | "JInputs", [ins] => pure (ins, none, Judgments.Observation.ordinary)
      | "JOutputs", [ins,outs] => pure (ins, some outs, Judgments.Observation.ordinary)
      | "JStep", [ins,outs] => pure (ins, some outs, Judgments.Observation.step)
      | "JPath", [ins,outs] => pure (ins, some outs, Judgments.Observation.path)
      | "JEquation", [ins,outs] => pure (ins, some outs, Judgments.Observation.equation)
      | _, _ => throw s!"unexpected judgment declaration {tag}"
    let argument := fun field => do sort names (← Judgments.Notation.argumentType field)
    let inputs ← (← list ins).mapM argument
    let outputs ← match outs with
      | none => pure []
      | some args => (← list args).mapM argument
    return ⟨⟨id, slots 0 inputs, slots inputs.length outputs⟩, mode⟩
where
  slots {S : Type} (start : Nat) (sorts : List S) : List (Field S) :=
    sorts.mapIdx (fun i s => ⟨s!"argument:{start+i}", [], s⟩)

/-- Sort parameters specialize the enclosing declaration. Projecting
an explicit occurrence leaves an ordinary operation at the term level. -/
def readApplications (raw : Atom) :
    StateT (Applications (Scoped xs)) (Except String) Atom := do
  match raw with
  | .expression [.symbol "LbnfAstNodeV1", category, .grounded (.string tag), span, children] =>
    let (production,args) ← subterms (.expression [.symbol "LbnfAstNodeV1", category, .grounded (.string tag), span, children])
    let rebuild := fun (name : String) (items : List Atom) =>
      Atom.expression [.symbol "LbnfAstNodeV1",category,.grounded (.string name),span,
        packItems items]
    match production, args with
    | "PInstance", [head,types,fields] =>
      let label ← operator head
      let explicit ← ((← list types).mapM (sort xs) : Decode _)
      modify (·.add label (some explicit))
      return rebuild "PCall" [head, ← readApplications fields]
    | "PInstantiate", [replacement,index,body] =>
      let b ← readApplications body
      return rebuild tag [← readApplications replacement,index,b]
    | _, _ =>
      match production, args with
      | "PRewrite", [_,_] => modify (·.add "~>" none)
      | "PCall", [head,_] | "PConst", [head] =>
        let label ← operator head
        modify (·.add label none)
      | "PApp", [head,fields] | "PAppQuoted", [head,fields] =>
        unless (← list fields).isEmpty do
          let label ← operator head
          modify (·.add label none)
      | _, _ => pure ()
      return rebuild tag (← args.mapM (fun x => readApplications x.val))
  | .expression [.symbol "LbnfAstListV1",category,span,children] =>
    let args ← elements (.expression [.symbol "LbnfAstListV1",category,span,children])
    return .expression [.symbol "LbnfAstListV1",category,span,
      packItems (← args.mapM (fun x => readApplications x.val))]
  | _ => return raw
termination_by sizeOf raw
decreasing_by
  all_goals first | exact fields.property | exact body.property | exact replacement.property | exact x.property


def callAt (φ : CoreReduction.Applications) (atom : Atom) : Decode Judgments.Call := do
  let ("JApply",[name,args]) ← node atom | throw "expected a judgment call"
  return ⟨← token name, ← LbnfDecode.patternAt.callArguments φ args⟩

set_option maxHeartbeats 400000 in
def hypothesis (φ : CoreReduction.Applications) (atom : Atom) : Decode (Hypothesis (Scoped xs)) := do
  let (tag,args) ← subterms atom
  match tag,args with
  | "JPCall",[fact] => return .call (← callAt φ fact)
  | "JPAbsent",[word,fact] => return .call (← Judgments.Notation.absence word (← callAt φ fact))
  | "JPFresh",[word,name,ty,body] =>
    unless (← token word) = "fresh" do throw "expected fresh"
    let x ← token name
    return .fresh x (← sort xs ty) (← (← elements body).mapM fun p => hypothesis (φ.shadow x) p.val)
  | "JPWith",[word,fact,body] =>
    unless (← token word) = "with" do throw "expected with"
    return .assuming (← callAt φ fact) (← (← elements body).mapM fun p => hypothesis φ p.val)
  | "JPApart",[s,l,r] | "PrApart",[s,l,r] => claim .apart [] s s l r
  | "JPEquation",[s,l,r] | "PrEquation",[s,l,r] | "JPStep",[s,l,r] | "JPPath",[s,l,r] =>
    let mode := if tag == "JPEquation" || tag == "PrEquation" then Judgments.Claim.holds .equation
      else if tag == "JPStep" then .holds .step else .path
    claim mode [] s s l r
  | "JPStepBetween",[a,b,l,r] | "JPPathBetween",[a,b,l,r] =>
    claim (if tag == "JPStepBetween" then .holds .step else .path) [] a b l r
  | "PrFresh",[name,term] => return .absent (← token name) (← LbnfDecode.patternAt φ term)
  | "PrStep",[l,r] | "PrPath",[l,r] =>
    return .proving (if tag == "PrStep" then .holds .step else .path) [] none
      (← LbnfDecode.patternAt φ l) (← LbnfDecode.patternAt φ r)
  | "PrScopedStep",[bs,s,l,r] | "PrScopedPath",[bs,s,l,r] =>
    claim (if tag == "PrScopedStep" then .holds .step else .path)
      (← (← list bs).mapM (sort xs)) s s l r
  | "PrScopedPathBetween",[bs,a,b,l,r] =>
    claim .path (← (← list bs).mapM (sort xs)) a b l r
  | "PrQuery",[name,args] | "PrNamedQuery",[name,args] =>
    return .call ⟨← token name, ← LbnfDecode.patternAt.callArguments φ args⟩
  | "PrAbsent",[word,name,args] =>
    return .call (← Judgments.Notation.absence word ⟨← token name, ← LbnfDecode.patternAt.callArguments φ args⟩)
  | "PrForAll",[xs,x,p] =>
    let variableName ← token x
    return .each (← token xs) variableName (← hypothesis (φ.shadow variableName) p)
  | _, _ => throw s!"unexpected premise {tag}"
termination_by sizeOf atom

where
  claim (mode : Judgments.Claim) (bs : List (Scoped xs))
      (s t l r : Atom) : Decode (Hypothesis (Scoped xs)) := do
    return .proving mode bs (some (← sort xs s, ← sort xs t)) (← LbnfDecode.patternAt φ l) (← LbnfDecode.patternAt φ r)

/-- An inference, equation or rewrite under its own sort variables.
The same telescope covers the context, hypotheses and answer. -/
def rule (tree : Atom) : Decode (Written Rule) := do
  let (tag,id,names,args) ← named tree
  quantify names do
    let (args,annotations) ← (args.mapM (readApplications names)).run {}
    let (context,rest) ← match tag,args with
      | "RwPlain",_ | "RwIf",_ | "RwLet",_ => pure ([],args)
      | _,ctx :: rest => pure (← bindings names ctx,rest)
      | _,[] => throw s!"expected a context in {id}"
    let bodies := context.filterMap fun (x,t) =>
      match t with | .arrow .. => none | _ => some x
    let reading : CoreReduction.Applications := {bodies}
    let endpoint := LbnfDecode.patternAt reading
    let (pre,conclusion) ← match tag,rest with
      | "IConclusion",[j] => pure ([], Goal.judgment (← callAt reading j))
      | "IConditional",[ps,j] => pure (← list ps, Goal.judgment (← callAt reading j))
      | "RwPlain",[l,r] | "RwCore",[l,r] | "RwNamedCore",[l,r] =>
        pure ([], Goal.rewriting (← endpoint l) (← endpoint r))
      | "RwIf",[ps,l,r] | "RwCoreIf",[ps,l,r] | "RwNamedCoreIf",[ps,l,r] =>
        pure (← list ps, Goal.rewriting (← endpoint l) (← endpoint r))
      | "RwLet",[_,_,l,r] => pure ([], Goal.rewriting (← endpoint l) (← endpoint r))
      | "EqCore",[l,r] | "EqNamedCore",[l,r] =>
        pure ([], Goal.equation (← endpoint l) (← endpoint r))
      | "EqCoreIf",[ps,l,r] | "EqNamedCoreIf",[ps,l,r] =>
        pure (← list ps, Goal.equation (← endpoint l) (← endpoint r))
      | _, _ => throw s!"unexpected rule {tag}"
    let guards ← match tag,rest with
      | "RwLet",[l,r,_,_] => pure [Hypothesis.proving (.holds .step) [] none (← endpoint l) (← endpoint r)]
      | _,_ => pre.mapM (hypothesis names reading)
    return ⟨id,context,guards,conclusion,annotations.written.reverse,none,[]⟩

/-- Spell the declarations of one lexical group, resolving its sort
parameters before checking the application-wide sort vocabulary. -/
def spell (blocks : List Atom) : Decode ParametricDeclarations.Block := do
  let mut d : ParametricDeclarations.Block := ⟨← extend [] blocks,[],[],[]⟩
  for block in blocks do
    match ← node block with
    | ("BTypes", [_]) => pure ()
    | ("BTerms", [items]) =>
      let xs ← (← list items).filterM fun row =>
        return (← tokenRow row).isNone && (← priorityRow row).isNone
      d := {d with constructors := d.constructors ++ (← xs.mapM constructor)}
    | ("BJudgments", [items]) =>
      d := {d with judgments := d.judgments ++ (← (← list items).mapM judgment)}
    | ("BInferences",[items]) =>
      d := {d with rules := d.rules ++ (← (← Judgments.Notation.inferences items).mapM rule)}
    | ("BRewrites", [items]) | ("BEquations", [items]) =>
      d := {d with rules := d.rules ++ (← (← list items).mapM rule)}
    | (tag,_) => throw s!"unexpected declaration block {tag}"
  return d

/-- A local block in a supplied environment. Both notations now resolve
binder arguments over the same list of binding fields. -/
def declarations (H : Sorts) (blocks : List Atom) (inherited : List (String × List Nat) := []) :
    Decode (Declarations H) := do
  let d := ParametricDeclarations.activate inherited (← spell blocks)
  return ⟨← d.constructors.mapM (ParametricDeclarations.check H ParametricDeclarations.constructor),
    ← d.judgments.mapM (ParametricDeclarations.check H ParametricDeclarations.judgment),
    ← d.rules.mapM (ParametricDeclarations.check H ParametricDeclarations.rule)⟩

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDecode
