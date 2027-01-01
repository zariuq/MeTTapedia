module

public import Mettapedia.GSLT.LanguageDef.LogicExtension

/-!
# MeTTaIL Macro Export

Render a Lean `LanguageDef.Source` into Rust `language! { ... }` macro text so Lean can
act as the source-of-truth for language definitions consumed by `mettail-rust`.
-/

@[expose] public section

namespace Mettapedia.OSLF.MeTTaIL.Export

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.LogicExtension

protected def quote (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

/-- Sanitize an identifier for Rust compatibility.
    Replaces Unicode semantic operators with ASCII prefixes. -/
protected def sanitizeForRust (s : String) : String :=
  s.replace "⊛" "sem_"

protected def ctorName (raw : String) : String :=
  Export.sanitizeForRust (Pattern.displayHead raw)

protected def renderCollType : CollType → String
  | .vec => "Vec"
  | .hashBag => "HashBag"
  | .hashSet => "HashSet"

protected def renderTypeDecl (typeDecl : TypeDecl) : String :=
  match typeDecl.carrier with
  | .ast => typeDecl.name
  | .tokenLabel => s!"![label] as {typeDecl.name}"
  | .tokenRaw => s!"![raw] as {typeDecl.name}"
  | .tokenProof => s!"![proofTok] as {typeDecl.name}"
  | .tokenPath => s!"![path] as {typeDecl.name}"
  -- CarrierKind models "builtin integer" abstractly; Rust export picks i64 as default.
  | .builtinInt => s!"![i64] as {typeDecl.name}"
  | .builtinString => s!"![str] as {typeDecl.name}"
  | .builtinBool => s!"![bool] as {typeDecl.name}"

def renderTypeExpr : TypeExpr → String
  | .base n => n
  | .arrow d c => s!"[{renderTypeExpr d} -> {renderTypeExpr c}]"
  | .multiBinder t => s!"{renderTypeExpr t}*"
  | .collection ct t => s!"{Export.renderCollType ct}({renderTypeExpr t})"

protected def renderParamSyntaxTokens (idx : Nat) : TermParam → List String
  | .simple n _ => [n]
  | .abstractionNamed binder? n _ =>
      let binder := binder?.getD s!"x{idx}"
      [Export.quote "^", binder, Export.quote ".", n]
  | .multiAbstractionNamed binders n _ =>
      let renderedBinders :=
        if binders.isEmpty then
          s!"xs{idx}"
        else
          String.intercalate "," binders
      [Export.quote s!"^[{renderedBinders}].", n]

protected def renderTermParam (idx : Nat) : TermParam → String
  | .simple n t => s!"{n}:{renderTypeExpr t}"
  | .abstractionNamed binder? n t =>
      let binder := binder?.getD s!"x{idx}"
      s!"^{binder}.{n}:{renderTypeExpr t}"
  | .multiAbstractionNamed binders n t =>
      let renderedBinders :=
        if binders.isEmpty then
          s!"xs{idx}"
        else
          String.intercalate "," binders
      s!"^[{renderedBinders}].{n}:{renderTypeExpr t}"

protected def indexed {α : Type} (xs : List α) : List (Nat × α) :=
  let rec go (i : Nat) : List α → List (Nat × α)
    | [] => []
    | x :: rest => (i, x) :: go (i + 1) rest
  go 0 xs

protected def commaJoin (parts : List (List String)) : List String :=
  match parts with
  | [] => []
  | first :: rest =>
      rest.foldl (fun acc p => acc ++ [Export.quote ","] ++ p) first

protected def renderCtorSyntax (label : String) (params : List TermParam) : String :=
  let paramTokens := (Export.indexed params).map fun (idx, p) => Export.renderParamSyntaxTokens idx p
  match paramTokens with
  | [] => Export.quote (Export.ctorName label)
  | _ =>
      let args := Export.commaJoin paramTokens
      String.intercalate " " ([Export.quote (Export.ctorName label), Export.quote "("] ++ args ++ [Export.quote ")"])

mutual

protected def renderSyntaxOp : SyntaxPatternOp → String
  | .var name => name
  | .sep collection separator none => s!"{collection}.*sep({Export.quote separator})"
  | .sep _ separator (some source) => s!"{Export.renderSyntaxOp source}.*sep({Export.quote separator})"
  | .zip left right => s!"*zip({left}, {right})"
  | .map source params body =>
      let renderedParams := String.intercalate ", " params
      let renderedBody := String.intercalate " " (body.map Export.renderSyntaxItem)
      s!"{Export.renderSyntaxOp source}.*map(|{renderedParams}| {renderedBody})"
  | .opt inner =>
      let renderedInner := String.intercalate " " (inner.map Export.renderSyntaxItem)
      s!"*opt({renderedInner})"

protected def renderSyntaxItem : SyntaxItem → String
  | .terminal t => Export.quote t
  | .nonTerminal n => n
  | .separator s => Export.quote s
  | .delimiter l r => String.intercalate " " [Export.quote l, Export.quote r]
  | .op op => Export.renderSyntaxOp op

end

protected def renderUserSyntax (rule : GrammarRule) : String :=
  let tokens := rule.syntaxPattern.map Export.renderSyntaxItem
  if tokens.isEmpty then
    Export.renderCtorSyntax rule.label rule.params
  else
    String.intercalate " " tokens

protected def renderEvalPolicySuffix (policy? : Option TermEvalPolicy) : String :=
  match policy? with
  | none => ""
  | some .rewrite => " ![rewrite]"
  | some .fold => " ![fold]"
  | some .oracle => " ![oracle]"

private theorem args_elem_lt_apply (c : String) (args : List Pattern) (a : Pattern)
    (h : a ∈ args) : sizeOf a < sizeOf (Pattern.apply c args) := by
  have := List.sizeOf_lt_of_mem h
  simp [Pattern.apply.sizeOf_spec]
  omega

def renderPattern : Pattern → String
  | .bvar n => s!"#{n}"
  | .fvar x => x
  | .apply c [] => Export.ctorName c
  | .apply c [arg] => s!"({Export.ctorName c} {renderPattern arg})"
  -- map: more specific binary pattern (second arg is multiLambda)
  | .apply c [source, .multiLambda _ params body] =>
      if c == Pattern.mapHead then
        let renderedParams := String.intercalate ", " params
        s!"{renderPattern source}.*map(|{renderedParams}| {renderPattern body})"
      else
        s!"({Export.ctorName c} {renderPattern source} {renderPattern (.multiLambda 0 params body)})"
  -- zip/eval/generic binary
  | .apply c [first, second] =>
      if c == Pattern.zipHead then
        s!"*zip({renderPattern first}, {renderPattern second})"
      else if c == Pattern.evalHead then
        s!"(eval {renderPattern first} {renderPattern second})"
      else
        s!"({Export.ctorName c} {renderPattern first} {renderPattern second})"
  -- n-ary (3+)
  | .apply c args =>
      let renderedArgs := args.map renderPattern
      s!"({Export.ctorName c} {String.intercalate " " renderedArgs})"
  | .lambda (some nm) body => s!"^{nm}.{renderPattern body}"
  | .lambda none body => s!"^x.{renderPattern body}"
  | .multiLambda _ nms body =>
      let renderedBinders := if nms.isEmpty then "xs" else String.intercalate "," nms
      s!"^[{renderedBinders}].{renderPattern body}"
  | .subst body repl => s!"(eval {renderPattern body} {renderPattern repl})"
  | .collection .hashBag elems rest =>
      let rendered := elems.map renderPattern
      let core := String.intercalate ", " rendered
      match rest with
      | none => "{" ++ core ++ "}"
      | some r =>
          if core.isEmpty then
            "{..." ++ r ++ "}"
          else
            "{" ++ core ++ ", ..." ++ r ++ "}"
  | .collection .vec elems rest =>
      let rendered := elems.map renderPattern
      let core := String.intercalate ", " rendered
      match rest with
      | none => "[" ++ core ++ "]"
      | some r =>
          if core.isEmpty then
            "[..." ++ r ++ "]"
          else
            "[" ++ core ++ ", ..." ++ r ++ "]"
  | .collection .hashSet elems rest =>
      let rendered := elems.map renderPattern
      let core := String.intercalate ", " rendered
      match rest with
      | none => "#{" ++ core ++ "}"
      | some r =>
          if core.isEmpty then
            "#{..." ++ r ++ "}"
          else
            "#{" ++ core ++ ", ..." ++ r ++ "}"
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | (exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by omega))

protected def renderFreshnessTarget (pat : Pattern) : String :=
  match pat.collectionRestName? with
  | some rest => s!"...{rest}"
  | none => renderPattern pat

protected def renderScopedStep (step : ScopedStepPremise) : String :=
  s!"scopedStep([{String.intercalate ", " (step.binders.map renderTypeExpr)}], {renderTypeExpr step.resultType}, {renderPattern step.source}, {renderPattern step.target})"

/-- Render a premise, disambiguating overloaded relation names by arity.
    `overloaded` is the set of relation names that appear with multiple arities. -/
protected def renderPremise (overloaded : List String) : Premise → String
  | .freshness fc => s!"{fc.varName} # {Export.renderFreshnessTarget fc.term}"
  | .congruence src tgt => s!"{renderPattern src} ~> {renderPattern tgt}"
  | .scopedStep step => Export.renderScopedStep step
  | .relationQuery rel args =>
      let name := if overloaded.contains rel then s!"{rel}{args.length}" else rel
      s!"{name}({String.intercalate ", " (args.map renderPattern)})"
  | .forAll collection param body =>
      s!"forAll({collection}, {param}, {Export.renderPremise overloaded body})"

protected def renderPremises (overloaded : List String) (premises : List Premise) : String :=
  if premises.isEmpty then
    "|-"
  else
    s!"| {String.intercalate ", " (premises.map (Export.renderPremise overloaded))} |-"

protected def renderGrammarRule (authoredSyntax : Bool) (rule : GrammarRule) : String :=
  let renderedParams := (Export.indexed rule.params).map fun (idx, p) => Export.renderTermParam idx p
  let paramBlock :=
    if renderedParams.isEmpty then
      ""
    else
      String.intercalate ", " renderedParams ++ " "
  let syntaxText := if authoredSyntax then Export.renderUserSyntax rule
    else Export.renderCtorSyntax rule.label rule.params
  s!"        {Export.ctorName rule.label} . {paramBlock}|- {syntaxText} : {rule.category}{Export.renderEvalPolicySuffix rule.evalPolicy?};"

protected def renderEquation (overloaded : List String) (_idx : Nat) (eqn : Equation) : String :=
  let gate := Export.renderPremises overloaded eqn.premises
  s!"        {eqn.name} . {gate} {renderPattern eqn.left} = {renderPattern eqn.right};"

protected def renderRewrite (overloaded : List String) (_idx : Nat) (rw : RewriteRule) : String :=
  let gate := Export.renderPremises overloaded rw.premises
  s!"        {rw.name} . {gate} {renderPattern rw.left} ~> {renderPattern rw.right};"

protected def renderSection (title : String) (lines : List String) : String :=
  let body :=
    if lines.isEmpty then
      ""
    else
      "\n" ++ String.intercalate "\n" lines ++ "\n"
  "    " ++ title ++ " {" ++ body ++ "    }"

/-- Collect (relation-name, arity) pairs from all premises in a language. -/
protected def collectRelationArities (lang : LanguageDef.Source) : List (String × Nat) :=
  let rec fromPremise : Premise → List (String × Nat)
    | .relationQuery rel args => [(rel, args.length)]
    | .forAll _ _ body => fromPremise body
    | _ => []
  let fromPremises (ps : List Premise) : List (String × Nat) :=
    (ps.map fromPremise).flatten
  let fromEqs := (lang.equations.map (fun e => fromPremises e.premises)).flatten
  let fromRws := (lang.rewrites.map (fun r => fromPremises r.premises)).flatten
  fromEqs ++ fromRws

/-- Find relation names that appear with multiple distinct arities. -/
protected def overloadedRelations (lang : LanguageDef.Source) : List String :=
  let pairs := Export.collectRelationArities lang
  let names := pairs.map Prod.fst |>.eraseDups
  names.filter fun name =>
    let arities := (pairs.filter (fun p => p.1 == name)).map Prod.snd |>.eraseDups
    arities.length > 1

/-- Render a DatalogTerm to Ascent-compatible syntax. -/
protected def renderDatalogTerm : DatalogTerm → String
  | .var v => v
  | .const c => c

/-- Render a DatalogAtom to Ascent-compatible syntax. -/
protected def renderDatalogAtom (a : DatalogAtom) : String :=
  s!"{a.rel}({String.intercalate ", " (a.args.map Export.renderDatalogTerm)})"

/-- Render a DatalogClause to Ascent-compatible syntax. -/
protected def renderDatalogClause (dc : DatalogClause) : String :=
  let head := Export.renderDatalogAtom dc.head
  if dc.body.isEmpty then
    s!"        {head}."
  else
    let body := String.intercalate ", " (dc.body.map Export.renderDatalogAtom)
    s!"        {head} :- {body}."

/-- Render one typed logic-extension declaration. -/
protected def renderLogicDeclaration : LogicDeclaration → String
  | .relation sig =>
    let types := String.intercalate ", " (sig.argTypes.map renderTypeExpr)
    s!"        relation {sig.name}({types});"
  | .clause dc => Export.renderDatalogClause dc

/-- Render a typed logic extension independently of its base language. -/
def renderLogicProgram (program : LogicProgram) : String :=
  Export.renderSection "logic" (program.map Export.renderLogicDeclaration)

protected def renderLanguageParts (name : String)
    (typeLines termLines eqLines rwLines : List String) : String :=
  let sections :=
    [ "language! {"
    , s!"    name: {name},"
    , ""
    , Export.renderSection "types" typeLines ++ ","
    , ""
    , Export.renderSection "terms" termLines ++ ","
    , ""
    , Export.renderSection "equations" eqLines ++ ","
    , ""
    , Export.renderSection "rewrites" rwLines ++ ","
    , "}" ]
  String.intercalate "\n" sections

def renderLanguage (lang : LanguageDef.Source) : String :=
  let overloaded := Export.overloadedRelations lang
  let typeLines := lang.types.map (fun t => s!"        {Export.renderTypeDecl t}")
  let termLines := lang.terms.map (Export.renderGrammarRule false)
  let eqLines := (Export.indexed lang.equations).map (fun (idx, eqn) => Export.renderEquation overloaded idx eqn)
  let rwLines := (Export.indexed lang.rewrites).map (fun (idx, rw) => Export.renderRewrite overloaded idx rw)
  Export.renderLanguageParts lang.name typeLines termLines eqLines rwLines

/-- Render a Lean `LanguageDef.Source` into Rust `language! { ... }` macro text,
using `syntaxPattern` for concrete term parsing when provided. -/
def renderLanguageWithUserSyntax (lang : LanguageDef.Source) : String :=
  let overloaded := Export.overloadedRelations lang
  let typeLines := lang.types.map (fun t => s!"        {Export.renderTypeDecl t}")
  let termLines := lang.terms.map (Export.renderGrammarRule true)
  let eqLines := (Export.indexed lang.equations).map (fun (idx, eqn) => Export.renderEquation overloaded idx eqn)
  let rwLines := (Export.indexed lang.rewrites).map (fun (idx, rw) => Export.renderRewrite overloaded idx rw)
  Export.renderLanguageParts lang.name typeLines termLines eqLines rwLines

/-- Write rendered macro text to a file. -/
def writeLanguage (path : System.FilePath) (lang : LanguageDef.Source) : IO Unit := do
  IO.FS.writeFile path (renderLanguage lang ++ "\n")

end Mettapedia.OSLF.MeTTaIL.Export
