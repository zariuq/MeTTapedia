module

public import Mettapedia.OSLF.MeTTaIL.Syntax
public meta import Mettapedia.OSLF.MeTTaIL.Syntax
public import Mettapedia.OSLF.MeTTaIL.BinderApplications

/-!
# Generic `language!`-Style DSL for Any `LanguageDef.Source`

This module provides reusable notation and builders for authoring
`Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source` values.

Positive example:
- a language module can use `T!`, `N!`, `P!`, `App!`, `Rel!` and `mkLang`
  without defining local one-off syntax helpers.

Negative example:
- this is only authoring sugar and does not make semantics stronger by itself;
  semantic completeness still depends on explicit rewrites/premises/equations.
-/

public section

namespace Mettapedia.OSLF.MeTTaIL.LanguageDefDSL

open Lean
open Mettapedia.OSLF.MeTTaIL.Syntax

/-! ## Token / Parameter / Pattern Macros -/

scoped syntax "T!" str : term
scoped syntax "N!" str : term
scoped syntax "Sep!" str : term
scoped syntax "Delim!" str str : term
scoped syntax "P!" str ":" str : term
scoped syntax "AParam!" str ":" str : term
scoped syntax "MParam!" str ":" str : term
scoped syntax "Var!" str : term
scoped syntax "App!" str "[" term,* "]" : term
scoped syntax "Rel!" str "[" term,* "]" : term
scoped syntax "languageDef!" "{"
  "name" ":" term ","
  "types" ":" term ","
  "terms" ":" term ","
  "equations" ":" term ","
  "rewrites" ":" term
  "}" : term

/-! ## Parsed `language!`-Style Syntax -/

declare_syntax_cat langDefTypeExpr
declare_syntax_cat langDefTypeAtom
declare_syntax_cat langDefTypeDecl
declare_syntax_cat langDefTermParam
declare_syntax_cat langDefSyntaxAtom
declare_syntax_cat langDefSyntaxOp
declare_syntax_cat langDefSyntaxOpSource
declare_syntax_cat langDefPattern
declare_syntax_cat langDefPatternOp
declare_syntax_cat langDefPatternOpSource
declare_syntax_cat langDefRestVar
declare_syntax_cat langDefTypeBinding
declare_syntax_cat langDefPremise
declare_syntax_cat langDefEvalPolicy
declare_syntax_cat langDefTermDecl
declare_syntax_cat langDefRuleItem
declare_syntax_cat langDefEquationDecl
declare_syntax_cat langDefRewriteDecl

scoped syntax ident : langDefTypeAtom
scoped syntax ident "(" langDefTypeExpr ")" : langDefTypeAtom
scoped syntax "(" langDefTypeExpr ")" : langDefTypeAtom
scoped syntax langDefTypeAtom : langDefTypeExpr
scoped syntax langDefTypeAtom "->" langDefTypeExpr : langDefTypeExpr
scoped syntax ident "*" "->" langDefTypeExpr : langDefTypeExpr

scoped syntax ident : langDefTypeDecl
scoped syntax "![" ident "]" "as" ident : langDefTypeDecl

scoped syntax ident ":" langDefTypeExpr : langDefTermParam
scoped syntax "^" ident "." ident ":" "[" langDefTypeExpr "]" : langDefTermParam
scoped syntax "^" ident ":" "[" langDefTypeExpr "]" : langDefTermParam
scoped syntax "^[" ident,* "]" "." ident ":" "[" langDefTypeExpr "]" : langDefTermParam

scoped syntax str : langDefSyntaxAtom
scoped syntax ident : langDefSyntaxAtom
scoped syntax ident ".*sep(" str ")" : langDefSyntaxAtom
scoped syntax ident ".*delim(" str "," str ")" : langDefSyntaxAtom
scoped syntax langDefSyntaxOp : langDefSyntaxAtom
/-- A separator item on its own, `sep("|")`, as a constructor's syntax may list one between its parts. -/
scoped syntax "sep(" str ")" : langDefSyntaxAtom

scoped syntax ident : langDefSyntaxOpSource
scoped syntax langDefSyntaxOp : langDefSyntaxOpSource
scoped syntax "*" "sep(" ident "," str ")" : langDefSyntaxOp
scoped syntax "*" "zip(" ident "," ident ")" : langDefSyntaxOp
scoped syntax "*" "map(" langDefSyntaxOpSource "," "|" ident,* "|" langDefSyntaxAtom* ")" : langDefSyntaxOp
scoped syntax "*" "opt(" langDefSyntaxAtom* ")" : langDefSyntaxOp
scoped syntax ident ".*sep(" str ")" : langDefSyntaxOp
scoped syntax langDefSyntaxOp ".*sep(" str ")" : langDefSyntaxOp
scoped syntax ident ".*map(" "|" ident,* "|" langDefSyntaxAtom* ")" : langDefSyntaxOp
scoped syntax langDefSyntaxOp ".*map(" "|" ident,* "|" langDefSyntaxAtom* ")" : langDefSyntaxOp

scoped syntax ident : langDefPatternOpSource
scoped syntax langDefPatternOp : langDefPatternOpSource
scoped syntax "*" "zip(" langDefPatternOpSource "," langDefPatternOpSource ")" : langDefPatternOp
scoped syntax "*" "map(" langDefPatternOpSource "," "|" ident,* "|" langDefPattern ")" : langDefPatternOp
scoped syntax ident ".*map(" "|" ident,* "|" langDefPattern ")" : langDefPatternOp
scoped syntax langDefPatternOp ".*map(" "|" ident,* "|" langDefPattern ")" : langDefPatternOp

scoped syntax "#" num : langDefPattern
scoped syntax str : langDefPattern
scoped syntax "?" str : langDefPattern
scoped syntax "?" ident "[" langDefPattern,* "]" : langDefPattern
scoped syntax ident : langDefPattern
scoped syntax langDefPatternOp : langDefPattern
scoped syntax "..." ident : langDefPattern
scoped syntax num : langDefPattern
scoped syntax "-" num : langDefPattern
scoped syntax "eval(" langDefPattern "," langDefPattern ")" : langDefPattern
scoped syntax "(" "eval" ident langDefPattern ")" : langDefPattern
scoped syntax "(" "eval" langDefPattern langDefPattern ")" : langDefPattern
scoped syntax (priority := high) "subst" ident langDefPattern : langDefPattern
scoped syntax "subst" langDefPattern langDefPattern : langDefPattern
scoped syntax str "(" langDefPattern,* ")" : langDefPattern
/-- A call `C(a, b)`. `C(a)` also reads as the juxtaposition `C (a)`, with the same meaning; the call is
preferred, so the text has one parse. -/
scoped syntax (priority := high) ident "(" langDefPattern,* ")" : langDefPattern
scoped syntax ident langDefPattern+ : langDefPattern
/-- A pattern in parentheses. `(C a b)` reads as the application `C a b` and `(subst b r)` as `subst b r`;
neither has a second, parenthesized form, so a text has one parse. -/
scoped syntax "(" langDefPattern ")" : langDefPattern
/-- Parentheses around a pair of sides denote the object constructor of the same name. -/
scoped syntax "(" langDefPattern "~>" langDefPattern ")" : langDefPattern
scoped syntax "^" ident "." langDefPattern : langDefPattern
scoped syntax "^" ident ".(" langDefPattern ")" : langDefPattern
scoped syntax "^" ident "." "(" langDefPattern ")" : langDefPattern
scoped syntax "^" ident : langDefPattern
/-- An anonymous binder, `^.p`, whose body refers to its bound variable by index, `#0`. -/
scoped syntax "^" "." langDefPattern : langDefPattern
scoped syntax "^" ".(" langDefPattern ")" : langDefPattern
/-- The substitution of `r` for the bound variable `#0` of the open body `b`, `[r/#0]b`. -/
scoped syntax "[" langDefPattern "/" "#" num "]" langDefPattern : langDefPattern
/-- A simultaneous anonymous binder of the indicated arity. -/
scoped syntax "^[" num "]" "." langDefPattern : langDefPattern
scoped syntax "^[" num "]" ".(" langDefPattern ")" : langDefPattern
scoped syntax "^[" ident,* "]" "." langDefPattern : langDefPattern
scoped syntax "^[" ident,* "]" ".(" langDefPattern ")" : langDefPattern
scoped syntax "^[" ident,* "]" "." "(" langDefPattern ")" : langDefPattern
scoped syntax "..." ident : langDefRestVar
scoped syntax "{" langDefRestVar "}" : langDefPattern
scoped syntax "{" langDefPattern,+ "," langDefRestVar "}" : langDefPattern
scoped syntax "{" langDefPattern,* "}" : langDefPattern
scoped syntax "[" langDefPattern,* "]" : langDefPattern
scoped syntax "#{" langDefPattern,* "}" : langDefPattern

scoped syntax ident ":" langDefTypeExpr : langDefTypeBinding

scoped syntax ident "#" "..." ident : langDefPremise
scoped syntax ident "#" langDefRestVar : langDefPremise
scoped syntax ident "#" langDefPattern : langDefPremise
scoped syntax langDefPattern "~>" langDefPattern : langDefPremise
scoped syntax "scopedStep(" "[" langDefTypeExpr,* "]" "," langDefTypeExpr "," langDefPattern "," langDefPattern ")" : langDefPremise
scoped syntax ident "(" langDefPattern,* ")" : langDefPremise
scoped syntax str "(" langDefPattern,* ")" : langDefPremise
scoped syntax ident ".*map(" "|" ident "|" langDefPremise ")" : langDefPremise
scoped syntax "forAll(" ident "," ident "," langDefPremise ")" : langDefPremise

scoped syntax "rewrite" : langDefEvalPolicy
scoped syntax "fold" : langDefEvalPolicy
scoped syntax "oracle" : langDefEvalPolicy

scoped syntax ident "." langDefTermParam,* "|-" langDefSyntaxAtom* ":" ident ";" : langDefTermDecl
scoped syntax str "." langDefTermParam,* "|-" langDefSyntaxAtom* ":" ident ";" : langDefTermDecl
scoped syntax ident "." langDefTermParam,* "|-" langDefSyntaxAtom* ":" ident "![" langDefEvalPolicy "]" ";" : langDefTermDecl
scoped syntax str "." langDefTermParam,* "|-" langDefSyntaxAtom* ":" ident "![" langDefEvalPolicy "]" ";" : langDefTermDecl
scoped syntax ident "." langDefTermParam,* "|-" langDefSyntaxAtom* ":" ident "![" "wrapped" "]" ";" : langDefTermDecl
scoped syntax str "." langDefTermParam,* "|-" langDefSyntaxAtom* ":" ident "![" "wrapped" "]" ";" : langDefTermDecl
scoped syntax ident "." langDefTermParam,* "|-" langDefSyntaxAtom* ":" ident "![" langDefEvalPolicy "]" "![" "wrapped" "]" ";" : langDefTermDecl
scoped syntax str "." langDefTermParam,* "|-" langDefSyntaxAtom* ":" ident "![" langDefEvalPolicy "]" "![" "wrapped" "]" ";" : langDefTermDecl
/-- A collection constructor's algebra: `![flatten]`, `![flatten, unit "Nil"]`, `![unit "Nil"]`, or `![]` for neither
law; and its representation declared bare, `![bare]` or `![bare, flatten, unit "Nil"]`. -/
scoped syntax ident "." langDefTermParam,* "|-" langDefSyntaxAtom* ":" ident "![" ident,* (str)? "]" ";" : langDefTermDecl
scoped syntax str "." langDefTermParam,* "|-" langDefSyntaxAtom* ":" ident "![" ident,* (str)? "]" ";" : langDefTermDecl

/-- An item of a rule row: a terminal, or a category. -/
scoped syntax str : langDefRuleItem
scoped syntax ident : langDefRuleItem

/-- **A rule row**, as in labelled BNF: `Label . Category ::= item*;`. Its categories become positional
parameters `argument:0`, `argument:1`, …, in order. -/
scoped syntax ident "." ident "::=" langDefRuleItem* ";" : langDefTermDecl
scoped syntax ident "." langDefTypeBinding,* "|-" langDefPattern "=" langDefPattern ";" : langDefEquationDecl
scoped syntax ident "." langDefPremise,* "|-" langDefPattern "=" langDefPattern ";" : langDefEquationDecl
scoped syntax ident "." langDefTypeBinding,* "|" langDefPremise,* "|-" langDefPattern "=" langDefPattern ";" : langDefEquationDecl
scoped syntax ident "." langDefTypeBinding,* "|-" langDefPattern "~>" langDefPattern ";" : langDefRewriteDecl
scoped syntax ident "." langDefPremise,* "|-" langDefPattern "~>" langDefPattern ";" : langDefRewriteDecl
scoped syntax ident "." langDefTypeBinding,* "|" langDefPremise,* "|-" langDefPattern "~>" langDefPattern ";" : langDefRewriteDecl
scoped syntax str "." langDefTypeBinding,* "|-" langDefPattern "=" langDefPattern ";" : langDefEquationDecl
scoped syntax str "." langDefTypeBinding,* "|" langDefPremise,* "|-" langDefPattern "=" langDefPattern ";" : langDefEquationDecl
scoped syntax str "." langDefTypeBinding,* "|-" langDefPattern "~>" langDefPattern ";" : langDefRewriteDecl
scoped syntax str "." langDefTypeBinding,* "|" langDefPremise,* "|-" langDefPattern "~>" langDefPattern ";" : langDefRewriteDecl

public meta section

private def mkStrTerm (s : String) : TSyntax `term :=
  ⟨Syntax.mkStrLit s⟩

/-- Core identifiers carry name contents, not Lean's diagnostic quoting. -/
private def coreName (value : Lean.Name) : String := value.toString (escape := false)

private def splitCompactBinderIdent (ident : Lean.Name) : MacroM (String × String) := do
  match ident with
  | .str (.str .anonymous binderName) bodyName =>
      pure (binderName, bodyName)
  | _ =>
      Macro.throwError s!"unsupported compact binder form `{ident}`; expected `^x.p`"

private def carrierTerm (carrier : CarrierKind) : TSyntax `term :=
  ⟨mkIdent <|
    match carrier with
    | .ast => ``CarrierKind.ast
    | .tokenLabel => ``CarrierKind.tokenLabel
    | .tokenRaw => ``CarrierKind.tokenRaw
    | .tokenProof => ``CarrierKind.tokenProof
    | .tokenPath => ``CarrierKind.tokenPath
    | .builtinInt => ``CarrierKind.builtinInt
    | .builtinString => ``CarrierKind.builtinString
    | .builtinBool => ``CarrierKind.builtinBool
  ⟩

private def collTerm (ct : CollType) : TSyntax `term :=
  ⟨mkIdent <|
    match ct with
    | .vec => ``CollType.vec
    | .hashBag => ``CollType.hashBag
    | .hashSet => ``CollType.hashSet
  ⟩

private def evalPolicyTerm (policy : TermEvalPolicy) : TSyntax `term :=
  ⟨mkIdent <|
    match policy with
    | .rewrite => ``TermEvalPolicy.rewrite
    | .fold => ``TermEvalPolicy.fold
    | .oracle => ``TermEvalPolicy.oracle
  ⟩

private def resolveCarrierName (stx : Syntax) : MacroM CarrierKind := do
  let carrierName := stx.getId.toString
  match carrierName with
  | "label" => pure .tokenLabel
  | "raw" => pure .tokenRaw
  | "proofTok" => pure .tokenProof
  | "path" => pure .tokenPath
  | "i64" => pure .builtinInt
  | "str" => pure .builtinString
  | "bool" => pure .builtinBool
  | other =>
      Macro.throwErrorAt stx s!"unsupported carrier `{other}`"

private def resolveCollName (stx : Syntax) : MacroM CollType := do
  let collName := stx.getId.toString
  match collName with
  | "vec" => pure .vec
  | "Vec" => pure .vec
  | "hashBag" => pure .hashBag
  | "HashBag" => pure .hashBag
  | "hashSet" => pure .hashSet
  | "HashSet" => pure .hashSet
  | other =>
      Macro.throwErrorAt stx s!"unsupported congruence collection `{other}`"

private def resolveEvalPolicyName : TSyntax `langDefEvalPolicy → MacroM TermEvalPolicy
  | `(langDefEvalPolicy| rewrite) => pure .rewrite
  | `(langDefEvalPolicy| fold) => pure .fold
  | `(langDefEvalPolicy| oracle) => pure .oracle
  | stx => Macro.throwErrorAt stx "unsupported term eval policy"

private structure ExpandedPattern where
  term : TSyntax `term
  sourceText : String
  restName? : Option String := none
deriving Inhabited

private structure ExpandedPremise where
  term : TSyntax `term
  sourceText : String
deriving Inhabited

private def mkExpandedPattern (term : TSyntax `term) (sourceText : String)
    (restName? : Option String := none) : ExpandedPattern :=
  { term := term, sourceText := sourceText, restName? := restName? }

private def renderSourceStringLit (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

private def restVarName (stx : TSyntax `langDefRestVar) : MacroM String := do
  match stx with
  | `(langDefRestVar| ... $rest:ident) => pure (coreName rest.getId)
  | _ => Macro.throwErrorAt stx "unsupported collection rest variable"

private def sepSyntaxToList (node : Syntax) : List Syntax :=
  node.getSepArgs.toList

private partial def normalizeChoiceSyntax (stx : Syntax) : Syntax :=
  if stx.isOfKind choiceKind && stx.getNumArgs > 0 then
    normalizeChoiceSyntax stx[0]
  else
    stx

private def flattenLists (xs : List (List α)) : List α :=
  xs.foldr List.append []

/-- The list of the given terms, written as a list literal rather than as nested `::`, so that a long
block of rows elaborates without deep recursion. -/
private def mkTermList (items : List (TSyntax `term)) : MacroM (TSyntax `term) :=
  `([$(items.toArray),*])

/-- Expand the shared type syntax for declaration quotations. -/
partial def expandTypeExpr : TSyntax `langDefTypeExpr → MacroM (TSyntax `term)
  | `(langDefTypeExpr| $atom:langDefTypeAtom) => expandTypeAtom atom
  | `(langDefTypeExpr| $dom:langDefTypeAtom -> $cod:langDefTypeExpr) => do
      let dom' ← expandTypeAtom dom
      let cod' ← expandTypeExpr cod
      `(TypeExpr.arrow $dom' $cod')
  | `(langDefTypeExpr| $base:ident * -> $cod:langDefTypeExpr) => do
      let cod' ← expandTypeExpr cod
      `(TypeExpr.arrow (TypeExpr.multiBinder (TypeExpr.base $(mkStrTerm (coreName base.getId)))) $cod')
  | stx => Macro.throwErrorAt stx "unsupported type expression"
where
  expandTypeAtom : TSyntax `langDefTypeAtom → MacroM (TSyntax `term)
    | `(langDefTypeAtom| $nm:ident) =>
        `(TypeExpr.base $(mkStrTerm (coreName nm.getId)))
    | `(langDefTypeAtom| $coll:ident($inner:langDefTypeExpr)) => do
        let inner' ← expandTypeExpr inner
        let collType ← resolveCollName coll
        `(TypeExpr.collection $(collTerm collType) $inner')
    | `(langDefTypeAtom| ($inner:langDefTypeExpr)) =>
        expandTypeExpr inner
    | stx => Macro.throwErrorAt stx "unsupported type atom"

private def expandTypeDecl : TSyntax `langDefTypeDecl → MacroM (TSyntax `term)
  | `(langDefTypeDecl| $nm:ident) =>
      `(TypeDecl.mk $(mkStrTerm (coreName nm.getId)) CarrierKind.ast)
  | `(langDefTypeDecl| ![$carrier:ident] as $nm:ident) => do
      let carrierKind ← resolveCarrierName carrier
      `(TypeDecl.mk $(mkStrTerm (coreName nm.getId)) $(carrierTerm carrierKind))
  | stx => Macro.throwErrorAt stx "unsupported type declaration"

private def expandTermParam : TSyntax `langDefTermParam → MacroM (TSyntax `term)
  | `(langDefTermParam| $nm:ident:$ty:langDefTypeExpr) => do
      let ty' ← expandTypeExpr ty
      `(TermParam.simple $(mkStrTerm (coreName nm.getId)) $ty')
  | `(langDefTermParam| ^ $binder:ident . $body:ident : [ $ty:langDefTypeExpr ]) => do
      let ty' ← expandTypeExpr ty
      `(TermParam.abstractionWithBinder
          $(mkStrTerm (coreName binder.getId))
          $(mkStrTerm (coreName body.getId))
          $ty')
  | `(langDefTermParam| ^ $binderAndBody:ident : [ $ty:langDefTypeExpr ]) => do
      let ty' ← expandTypeExpr ty
      match binderAndBody.getId with
      | .str .anonymous bodyName =>
          -- `^body:[T]`: an abstraction whose binder has no name.
          `(TermParam.abstraction $(mkStrTerm bodyName) $ty')
      | _ =>
          let (binderName, bodyName) ← splitCompactBinderIdent binderAndBody.getId
          `(TermParam.abstractionWithBinder
              $(mkStrTerm binderName)
              $(mkStrTerm bodyName)
              $ty')
  | `(langDefTermParam| ^[ $binders:ident,* ] . $body:ident : [ $ty:langDefTypeExpr ]) => do
      let binderTerms ← binders.getElems.toList.mapM (fun binder =>
        pure (mkStrTerm (coreName binder.getId)))
      let binderList ← mkTermList binderTerms
      let ty' ← expandTypeExpr ty
      `(TermParam.multiAbstractionWithBinders
          $binderList
          $(mkStrTerm (coreName body.getId))
          $ty')
  | stx => Macro.throwErrorAt stx "unsupported term parameter"

mutual

private partial def expandSyntaxOpSource : TSyntax `langDefSyntaxOpSource → MacroM (TSyntax `term)
  | `(langDefSyntaxOpSource| $nm:ident) =>
      `(SyntaxPatternOp.var $(mkStrTerm (coreName nm.getId)))
  | `(langDefSyntaxOpSource| $op:langDefSyntaxOp) =>
      expandSyntaxOp op
  | stx => Macro.throwErrorAt stx "unsupported syntax op source"

private partial def expandSyntaxOp : TSyntax `langDefSyntaxOp → MacroM (TSyntax `term)
  | `(langDefSyntaxOp| *sep($nm:ident, $sep:str)) =>
      `(SyntaxPatternOp.sep $(mkStrTerm (coreName nm.getId)) $sep none)
  | `(langDefSyntaxOp| $nm:ident.*sep($sep:str)) =>
      `(SyntaxPatternOp.sep $(mkStrTerm (coreName nm.getId)) $sep none)
  | `(langDefSyntaxOp| $src:langDefSyntaxOp.*sep($sep:str)) => do
      let src' ← expandSyntaxOp src
      `(SyntaxPatternOp.sep "__chain__" $sep (some $src'))
  | `(langDefSyntaxOp| *zip($left:ident, $right:ident)) =>
      `(SyntaxPatternOp.zip $(mkStrTerm (coreName left.getId)) $(mkStrTerm (coreName right.getId)))
  | `(langDefSyntaxOp| *map($src:langDefSyntaxOpSource, | $params:ident,* | $body:langDefSyntaxAtom*)) => do
      let src' ← expandSyntaxOpSource src
      let paramTerms ← params.getElems.toList.mapM (fun p => pure (mkStrTerm (coreName p.getId)))
      let bodyItems ← body.toList.mapM expandSyntaxAtomAsItem
      let paramsTerm ← mkTermList paramTerms
      let bodyTerm ← mkTermList bodyItems
      `(SyntaxPatternOp.map $src' $paramsTerm $bodyTerm)
  | `(langDefSyntaxOp| $src:ident.*map(| $params:ident,* | $body:langDefSyntaxAtom*)) => do
      let src' : TSyntax `term := ← `(SyntaxPatternOp.var $(mkStrTerm (coreName src.getId)))
      let paramTerms ← params.getElems.toList.mapM (fun p => pure (mkStrTerm (coreName p.getId)))
      let bodyItems ← body.toList.mapM expandSyntaxAtomAsItem
      let paramsTerm ← mkTermList paramTerms
      let bodyTerm ← mkTermList bodyItems
      `(SyntaxPatternOp.map $src' $paramsTerm $bodyTerm)
  | `(langDefSyntaxOp| $src:langDefSyntaxOp.*map(| $params:ident,* | $body:langDefSyntaxAtom*)) => do
      let src' ← expandSyntaxOp src
      let paramTerms ← params.getElems.toList.mapM (fun p => pure (mkStrTerm (coreName p.getId)))
      let bodyItems ← body.toList.mapM expandSyntaxAtomAsItem
      let paramsTerm ← mkTermList paramTerms
      let bodyTerm ← mkTermList bodyItems
      `(SyntaxPatternOp.map $src' $paramsTerm $bodyTerm)
  | `(langDefSyntaxOp| *opt($body:langDefSyntaxAtom*)) => do
      let bodyItems ← body.toList.mapM expandSyntaxAtomAsItem
      let bodyTerm ← mkTermList bodyItems
      `(SyntaxPatternOp.opt $bodyTerm)
  | stx => Macro.throwErrorAt stx "unsupported syntax operator"

private partial def expandSyntaxAtomAsItem (atom : TSyntax `langDefSyntaxAtom) : MacroM (TSyntax `term) := do
  match atom with
  | `(langDefSyntaxAtom| $op:langDefSyntaxOp) => do
      let op' ← expandSyntaxOp op
      `(SyntaxItem.op $op')
  | _ =>
      let arr ← expandSyntaxAtom atom
      match Array.size arr with
      | 1 => pure arr[0]!
      | _ => Macro.throwErrorAt atom "metasyntax bodies require single syntax items"

private partial def expandSyntaxAtom : TSyntax `langDefSyntaxAtom → MacroM (Array (TSyntax `term))
  | `(langDefSyntaxAtom| $tok:str) => do
      let item ← `(SyntaxItem.terminal $tok)
      pure #[item]
  | `(langDefSyntaxAtom| $nm:ident) => do
      let item ← `(SyntaxItem.nonTerminal $(mkStrTerm (coreName nm.getId)))
      pure #[item]
  | `(langDefSyntaxAtom| $nm:ident.*sep($sep:str)) => do
      let op ← `(SyntaxItem.op
        (SyntaxPatternOp.sep $(mkStrTerm (coreName nm.getId)) $sep none))
      pure #[op]
  | `(langDefSyntaxAtom| $nm:ident.*delim($l:str, $r:str)) =>
      do
        let nt ← `(SyntaxItem.nonTerminal $(mkStrTerm (coreName nm.getId)))
        let delim ← `(SyntaxItem.delimiter $l $r)
        pure #[nt, delim]
  | `(langDefSyntaxAtom| $op:langDefSyntaxOp) => do
      let op' ← expandSyntaxOp op
      let item ← `(SyntaxItem.op $op')
      pure #[item]
  | `(langDefSyntaxAtom| sep($separator:str)) => do
      pure #[← `(SyntaxItem.separator $separator)]
  | stx => Macro.throwErrorAt stx "unsupported syntax atom"

end

mutual

private partial def expandPatternOpSourceInfo
    : TSyntax `langDefPatternOpSource → MacroM ExpandedPattern
  | `(langDefPatternOpSource| $nm:ident) => do
      let raw := coreName nm.getId
      let term ← `(Pattern.fvar $(mkStrTerm raw))
      pure (mkExpandedPattern term nm.getId.toString)
  | `(langDefPatternOpSource| $op:langDefPatternOp) =>
      expandPatternOpInfo op
  | stx => Macro.throwErrorAt stx "unsupported pattern op source"

private partial def expandPatternOpInfo
    : TSyntax `langDefPatternOp → MacroM ExpandedPattern
  | `(langDefPatternOp| *zip($left:langDefPatternOpSource, $right:langDefPatternOpSource)) => do
      let left' ← expandPatternOpSourceInfo left
      let right' ← expandPatternOpSourceInfo right
      let leftTerm := left'.term
      let rightTerm := right'.term
      let term ← `(Pattern.zip $leftTerm $rightTerm)
      pure (mkExpandedPattern term s!"*zip({left'.sourceText}, {right'.sourceText})")
  | `(langDefPatternOp| *map($src:langDefPatternOpSource, | $params:ident,* | $body:langDefPattern)) => do
      let src' ← expandPatternOpSourceInfo src
      let body' ← expandPatternInfo body
      let paramNames := params.getElems.toList.map (fun p => p.getId.toString)
      let paramTerms ← params.getElems.toList.mapM (fun p => pure (mkStrTerm (coreName p.getId)))
      let paramList ← mkTermList paramTerms
      let srcTerm := src'.term
      let bodyTerm := body'.term
      let term ← `(Pattern.map $srcTerm $paramList $bodyTerm)
      let renderedParams := String.intercalate ", " paramNames
      pure (mkExpandedPattern term s!"*map({src'.sourceText}, |{renderedParams}| {body'.sourceText})")
  | `(langDefPatternOp| $src:ident.*map(| $params:ident,* | $body:langDefPattern)) => do
      let src' : ExpandedPattern :=
        { term := ← `(Pattern.fvar $(mkStrTerm (coreName src.getId))), sourceText := src.getId.toString }
      let body' ← expandPatternInfo body
      let paramNames := params.getElems.toList.map (fun p => p.getId.toString)
      let paramTerms ← params.getElems.toList.mapM (fun p => pure (mkStrTerm (coreName p.getId)))
      let paramList ← mkTermList paramTerms
      let srcTerm := src'.term
      let bodyTerm := body'.term
      let term ← `(Pattern.map $srcTerm $paramList $bodyTerm)
      let renderedParams := String.intercalate ", " paramNames
      pure (mkExpandedPattern term s!"{src'.sourceText}.*map(|{renderedParams}| {body'.sourceText})")
  | `(langDefPatternOp| $src:langDefPatternOp.*map(| $params:ident,* | $body:langDefPattern)) => do
      let src' ← expandPatternOpInfo src
      let body' ← expandPatternInfo body
      let paramNames := params.getElems.toList.map (fun p => p.getId.toString)
      let paramTerms ← params.getElems.toList.mapM (fun p => pure (mkStrTerm (coreName p.getId)))
      let paramList ← mkTermList paramTerms
      let srcTerm := src'.term
      let bodyTerm := body'.term
      let term ← `(Pattern.map $srcTerm $paramList $bodyTerm)
      let renderedParams := String.intercalate ", " paramNames
      pure (mkExpandedPattern term s!"{src'.sourceText}.*map(|{renderedParams}| {body'.sourceText})")
  | stx => Macro.throwErrorAt stx "unsupported pattern operator"

private partial def splitPrefixPatternArgs (stx : TSyntax `langDefPattern) :
    MacroM (List (TSyntax `langDefPattern)) := do
  let stx : TSyntax `langDefPattern := ⟨normalizeChoiceSyntax stx.raw⟩
  match stx with
  | `(langDefPattern| $head:ident $args*) => do
      let headPat ← `(langDefPattern| $head:ident)
      let tailArgs ← args.toList.mapM (fun arg => splitPrefixPatternArgs ⟨arg⟩)
      pure (headPat :: flattenLists tailArgs)
  | `(langDefPattern| $head:ident($args:langDefPattern,*)) => do
      let headPat ← `(langDefPattern| $head:ident)
      let argPats := args.getElems.toList.map (fun arg => ⟨normalizeChoiceSyntax arg⟩)
      pure (headPat :: argPats)
  | _ =>
      pure [stx]

private partial def expandCollectionInfo (kind : CollType) (opening closing : String)
    (elements : List (TSyntax `langDefPattern)) : MacroM ExpandedPattern := do
  let expanded ← elements.mapM expandPatternInfo
  let rest := expanded.getLast?.bind (·.restName?)
  let concrete := if rest.isSome then expanded.dropLast else expanded
  if concrete.any (fun element => element.restName?.isSome) then
    Macro.throwError "collection rest `...rest` may only appear once at the end of a collection pattern"
  let elementsTerm ← mkTermList (concrete.map (·.term))
  let restTerm : TSyntax `term ← match rest with
    | some restName => `(term| some $(mkStrTerm restName))
    | none => `(term| none)
  let term ← `(Pattern.collection $(collTerm kind) $elementsTerm $restTerm)
  let items := concrete.map (·.sourceText) ++ (rest.map ("..." ++ ·)).toList
  pure (mkExpandedPattern term (opening ++ String.intercalate ", " items ++ closing))

private partial def expandPatternInfo (stx0 : TSyntax `langDefPattern) : MacroM ExpandedPattern := do
  let stx : TSyntax `langDefPattern := ⟨normalizeChoiceSyntax stx0.raw⟩
  match stx with
  | `(langDefPattern| #$n:num) => do
      let term ← `(Pattern.bvar $(quote n.getNat))
      pure (mkExpandedPattern term s!"#{n.getNat}")
  | `(langDefPattern| $nm:str) => do
      let term ← `(Pattern.apply (Pattern.literalHead $nm) [])
      pure (mkExpandedPattern term (renderSourceStringLit nm.getString))
  | `(langDefPattern| ? $nm:str) => do
      let term ← `(Pattern.fvar $nm)
      pure (mkExpandedPattern term ("? " ++ renderSourceStringLit nm.getString))
  | `(langDefPattern| ? $fn:ident [ $args:langDefPattern,* ]) => do
      let xs ← args.getElems.toList.mapM expandPatternInfo
      let x ← `(Pattern.fvar $(mkStrTerm (coreName fn.getId)))
      let operands ← mkTermList (x :: xs.map (·.term))
      let term ← `(Pattern.apply Pattern.evalHead $operands)
      let fields := String.intercalate ", " (xs.map (·.sourceText))
      pure (mkExpandedPattern term s!"?{fn.getId.toString}[{fields}]")
  | `(langDefPattern| $ctor:ident $args*) => do
      let argSyntax ← args.toList.mapM (fun arg => splitPrefixPatternArgs ⟨arg⟩)
      let args' ← (flattenLists argSyntax).mapM expandPatternInfo
      let argsTerm ← mkTermList (args'.map (·.term))
      let ctorName := coreName ctor.getId
      let sourceArgs := String.intercalate " " (args'.map (·.sourceText))
      let term ← `(Pattern.apply (Pattern.literalHead $(mkStrTerm ctorName)) $argsTerm)
      pure (mkExpandedPattern term s!"{ctor.getId.toString} {sourceArgs}")
  | `(langDefPattern| $nm:ident) => do
      let raw := coreName nm.getId
      let term ← `(Pattern.fvar $(mkStrTerm raw))
      pure (mkExpandedPattern term nm.getId.toString)
  | `(langDefPattern| $op:langDefPatternOp) =>
      expandPatternOpInfo op
  | `(langDefPattern| ... $rest:ident) => do
      let restName := coreName rest.getId
      let term ← `(Pattern.collection CollType.hashBag [] (some $(mkStrTerm restName)))
      pure (mkExpandedPattern term ("..." ++ rest.getId.toString) (some restName))
  | `(langDefPattern| $n:num) => do
      let raw := toString n.getNat
      let term ← `(Pattern.apply $(mkStrTerm raw) [])
      pure (mkExpandedPattern term raw)
  | `(langDefPattern| -$n:num) => do
      let raw := s!"-{n.getNat}"
      let term ← `(Pattern.apply $(mkStrTerm raw) [])
      pure (mkExpandedPattern term raw)
  | `(langDefPattern| $ctor:str($args:langDefPattern,*)) => do
      let args' ← args.getElems.toList.mapM expandPatternInfo
      let argsTerm ← mkTermList (args'.map (·.term))
      let ctorName := renderSourceStringLit ctor.getString
      let sourceArgs := String.intercalate ", " (args'.map (·.sourceText))
      let term ← `(Pattern.apply (Pattern.literalHead $ctor) $argsTerm)
      pure (mkExpandedPattern term s!"{ctorName}({sourceArgs})")
  | `(langDefPattern| $ctor:ident($args:langDefPattern,*)) => do
      let args' ← args.getElems.toList.mapM expandPatternInfo
      let argsTerm ← mkTermList (args'.map (·.term))
      let ctorName := coreName ctor.getId
      let sourceArgs := String.intercalate ", " (args'.map (·.sourceText))
      let term ← `(Pattern.apply (Pattern.literalHead $(mkStrTerm ctorName)) $argsTerm)
      pure (mkExpandedPattern term s!"{ctor.getId.toString}({sourceArgs})")
  | `(langDefPattern| ($left:langDefPattern ~> $right:langDefPattern)) => do
      expandPatternInfo (← `(langDefPattern| "~>"($left:langDefPattern, $right:langDefPattern)))
  | `(langDefPattern| ($inner:langDefPattern)) => do
      let inner' ← expandPatternInfo inner
      pure (mkExpandedPattern inner'.term s!"({inner'.sourceText})")
  | `(langDefPattern| subst $body:ident $repl:langDefPattern) => do
      let repl' ← expandPatternInfo repl
      let scopeTerm ← `(Pattern.fvar $(mkStrTerm (coreName body.getId)))
      let term ← `(Pattern.eval $scopeTerm $(repl'.term))
      pure (mkExpandedPattern term s!"(subst {body.getId.toString} {repl'.sourceText})")
  | `(langDefPattern| subst $body:langDefPattern $repl:langDefPattern) => do
      let body' ← expandPatternInfo body
      let repl' ← expandPatternInfo repl
      let bodyTerm := body'.term
      let replTerm := repl'.term
      -- Upstream applies an authored abstraction. The older `.subst` node
      -- eliminates an implicit de Bruijn level and has a different scope.
      let term ← `(Pattern.eval $bodyTerm $replTerm)
      pure (mkExpandedPattern term s!"(subst {body'.sourceText} {repl'.sourceText})")
  | `(langDefPattern| eval($scope:langDefPattern, $repl:langDefPattern)) => do
      let scope' ← expandPatternInfo scope
      let repl' ← expandPatternInfo repl
      let scopeTerm := scope'.term
      let replTerm := repl'.term
      let term ← `(Pattern.eval $scopeTerm $replTerm)
      pure (mkExpandedPattern term s!"eval({scope'.sourceText}, {repl'.sourceText})")
  | `(langDefPattern| (eval $scope:ident $repl:langDefPattern)) => do
      let repl' ← expandPatternInfo repl
      let scopeName := coreName scope.getId
      let scopeTerm ← `(Pattern.fvar $(mkStrTerm scopeName))
      let replTerm := repl'.term
      let term ← `(Pattern.eval $scopeTerm $replTerm)
      pure (mkExpandedPattern term s!"(eval {scope.getId.toString} {repl'.sourceText})")
  | `(langDefPattern| (eval $scope:langDefPattern $repl:langDefPattern)) => do
      let scope' ← expandPatternInfo scope
      let repl' ← expandPatternInfo repl
      let scopeTerm := scope'.term
      let replTerm := repl'.term
      let term ← `(Pattern.eval $scopeTerm $replTerm)
      pure (mkExpandedPattern term s!"(eval {scope'.sourceText} {repl'.sourceText})")
  | `(langDefPattern| ^ $binder:ident . $body:langDefPattern) => do
      let body' ← expandPatternInfo body
      let bodyTerm := body'.term
      let binderName := mkStrTerm (coreName binder.getId)
      let term ← `(Pattern.lambda (some $binderName) $bodyTerm)
      pure (mkExpandedPattern term s!"^{binder.getId.toString}.{body'.sourceText}")
  | `(langDefPattern| ^ $binder:ident .( $body:langDefPattern )) => do
      let body' ← expandPatternInfo body
      let bodyTerm := body'.term
      let binderName := mkStrTerm (coreName binder.getId)
      let term ← `(Pattern.lambda (some $binderName) $bodyTerm)
      pure (mkExpandedPattern term s!"^{binder.getId.toString}.({body'.sourceText})")
  | `(langDefPattern| ^ $binder:ident . ($body:langDefPattern)) => do
      let body' ← expandPatternInfo body
      let bodyTerm := body'.term
      let binderName := mkStrTerm (coreName binder.getId)
      let term ← `(Pattern.lambda (some $binderName) $bodyTerm)
      pure (mkExpandedPattern term s!"^{binder.getId.toString}.({body'.sourceText})")
  | `(langDefPattern| ^ . $body:langDefPattern)
  | `(langDefPattern| ^ .( $body:langDefPattern )) => do
      let body' ← expandPatternInfo body
      let term ← `(Pattern.lambda none $(body'.term))
      pure (mkExpandedPattern term s!"^.({body'.sourceText})")
  | `(langDefPattern| [ $replacement:langDefPattern / # $index:num ] $body:langDefPattern) => do
      unless index.getNat == 0 do
        Macro.throwErrorAt index "a substitution replaces the bound variable #0 of its body"
      let body' ← expandPatternInfo body
      let replacement' ← expandPatternInfo replacement
      let term ← `(Pattern.subst $(body'.term) $(replacement'.term))
      pure (mkExpandedPattern term s!"[{replacement'.sourceText}/#0]{body'.sourceText}")
  | `(langDefPattern| ^ $binderAndBody:ident) => do
      let (binderName, bodyName) ← splitCompactBinderIdent binderAndBody.getId
      let bodyTerm ← `(Pattern.fvar $(mkStrTerm bodyName))
      let binderTerm := mkStrTerm binderName
      let term ← `(Pattern.lambda (some $binderTerm) $bodyTerm)
      pure (mkExpandedPattern term s!"^{binderAndBody.getId.toString}")
  | `(langDefPattern| ^[ $n:num ] . $body:langDefPattern)
  | `(langDefPattern| ^[ $n:num ] .( $body:langDefPattern )) => do
      let info ← expandPatternInfo body
      let term ← `(Pattern.multiLambda $(quote n.getNat) [] $(info.term))
      pure (mkExpandedPattern term s!"^[{n.getNat}].({info.sourceText})")
  | `(langDefPattern| ^[ $binders:ident,* ] . $body:langDefPattern) => do
      let body' ← expandPatternInfo body
      let binderNames := binders.getElems.toList.map (fun b => coreName b.getId)
      let renderedBinders := String.intercalate ", " binderNames
      let bodyTerm := body'.term
      let binderTerms ← binders.getElems.toList.mapM (fun b =>
        pure (mkStrTerm (coreName b.getId)))
      let binderList ← mkTermList binderTerms
      let term ← `(Pattern.multiLambda $(quote binders.getElems.size) $binderList $bodyTerm)
      pure (mkExpandedPattern term s!"^[{renderedBinders}].{body'.sourceText}")
  | `(langDefPattern| ^[ $binders:ident,* ] .( $body:langDefPattern )) => do
      let body' ← expandPatternInfo body
      let binderNames := binders.getElems.toList.map (fun b => coreName b.getId)
      let renderedBinders := String.intercalate ", " binderNames
      let bodyTerm := body'.term
      let binderTerms ← binders.getElems.toList.mapM (fun b =>
        pure (mkStrTerm (coreName b.getId)))
      let binderList ← mkTermList binderTerms
      let term ← `(Pattern.multiLambda $(quote binders.getElems.size) $binderList $bodyTerm)
      pure (mkExpandedPattern term s!"^[{renderedBinders}].({body'.sourceText})")
  | `(langDefPattern| ^[ $binders:ident,* ] . ($body:langDefPattern)) => do
      let body' ← expandPatternInfo body
      let binderNames := binders.getElems.toList.map (fun b => coreName b.getId)
      let renderedBinders := String.intercalate ", " binderNames
      let bodyTerm := body'.term
      let binderTerms ← binders.getElems.toList.mapM (fun b =>
        pure (mkStrTerm (coreName b.getId)))
      let binderList ← mkTermList binderTerms
      let term ← `(Pattern.multiLambda $(quote binders.getElems.size) $binderList $bodyTerm)
      pure (mkExpandedPattern term s!"^[{renderedBinders}].({body'.sourceText})")
  | `(langDefPattern| { $elems:langDefPattern,* }) => do
      expandCollectionInfo .hashBag "{" "}" elems.getElems.toList
  | `(langDefPattern| [ $elems:langDefPattern,* ]) =>
      expandCollectionInfo .vec "[" "]" elems.getElems.toList
  | `(langDefPattern| #{ $elems:langDefPattern,* }) =>
      expandCollectionInfo .hashSet "#{" "}" elems.getElems.toList
  | stx => do
      let args := stx.raw.getArgs
      match args.size with
      | 3 =>
          try
            let restName ← restVarName ⟨args[1]!⟩
            let term ← `(Pattern.collection CollType.hashBag [] (some $(mkStrTerm restName)))
            pure (mkExpandedPattern term ("{..." ++ restName ++ "}"))
          catch _ =>
            Macro.throwErrorAt stx "unsupported pattern syntax"
      | 5 =>
          try
            let elems' ← (sepSyntaxToList args[1]!).mapM (fun s => expandPatternInfo ⟨s⟩)
            let elemsTerm ← mkTermList (elems'.map (·.term))
            let restName ← restVarName ⟨args[3]!⟩
            let sourceElements := String.intercalate ", " (elems'.map (·.sourceText))
            let term ← `(Pattern.collection CollType.hashBag $elemsTerm (some $(mkStrTerm restName)))
            pure (mkExpandedPattern term ("{" ++ sourceElements ++ ", ..." ++ restName ++ "}"))
          catch _ =>
            Macro.throwErrorAt stx "unsupported pattern syntax"
      | 6 =>
          if args[0]!.getAtomVal == "^" && args[1]!.isIdent && args[2]!.getAtomVal == "." &&
              args[3]!.getAtomVal == "(" && args[5]!.getAtomVal == ")" then do
            let body' ← expandPatternInfo ⟨args[4]!⟩
            let binderName := mkStrTerm (coreName args[1]!.getId)
            let term ← `(Pattern.lambda (some $binderName) $(body'.term))
            pure (mkExpandedPattern term s!"^{args[1]!.getId.toString}.({body'.sourceText})")
          else
            Macro.throwErrorAt stx "unsupported pattern syntax"
      | _ =>
          Macro.throwErrorAt stx "unsupported pattern syntax"

end

/-- Expand the shared pattern syntax without resolving declaration scope. -/
partial def expandPattern (stx : TSyntax `langDefPattern) : MacroM (TSyntax `term) := do
  return (← expandPatternInfo stx).term

/-- Expand one named type binding through the shared type grammar. -/
def expandTypeBinding : TSyntax `langDefTypeBinding → MacroM (TSyntax `term)
  | `(langDefTypeBinding| $nm:ident:$ty:langDefTypeExpr) => do
      let ty' ← expandTypeExpr ty
      `(($(mkStrTerm (coreName nm.getId)), $ty'))
  | stx => Macro.throwErrorAt stx "unsupported type binding"

private partial def expandPremiseInfo (stx0 : TSyntax `langDefPremise) : MacroM ExpandedPremise := do
  let stx : TSyntax `langDefPremise := ⟨normalizeChoiceSyntax stx0.raw⟩
  match stx with
  | `(langDefPremise| $nm:ident # ... $rest:ident) => do
      let varName := coreName nm.getId
      let restName := coreName rest.getId
      let term ← `(Premise.freshness
          (FreshnessCondition.mk
            $(mkStrTerm varName)
            (Pattern.collection CollType.hashBag [] (some $(mkStrTerm restName)))))
      pure ⟨term, nm.getId.toString ++ " # ..." ++ rest.getId.toString⟩
  | `(langDefPremise| $nm:ident # $rest:langDefRestVar) => do
      let varName := coreName nm.getId
      let restName ← restVarName rest
      let term ← `(Premise.freshness
          (FreshnessCondition.mk
            $(mkStrTerm varName)
            (Pattern.collection CollType.hashBag [] (some $(mkStrTerm restName)))))
      pure ⟨term, nm.getId.toString ++ " # " ++ rest.raw.reprint.getD ("..." ++ restName)⟩
  | `(langDefPremise| $nm:ident # $pat:langDefPattern) => do
      let pat' ← expandPatternInfo pat
      let varName := coreName nm.getId
      let patTerm := pat'.term
      let term ← `(Premise.freshness (FreshnessCondition.mk $(mkStrTerm varName) $patTerm))
      pure ⟨term, s!"{nm.getId.toString} # {pat'.sourceText}"⟩
  | `(langDefPremise| $lhs:langDefPattern ~> $rhs:langDefPattern) => do
      let lhs' ← expandPatternInfo lhs
      let rhs' ← expandPatternInfo rhs
      let lhsTerm := lhs'.term
      let rhsTerm := rhs'.term
      let term ← `(Premise.congruence $lhsTerm $rhsTerm)
      pure ⟨term, s!"{lhs'.sourceText} ~> {rhs'.sourceText}"⟩
  | `(langDefPremise| scopedStep([$binders:langDefTypeExpr,*], $resultType:langDefTypeExpr, $lhs:langDefPattern, $rhs:langDefPattern)) => do
      let binders' ← binders.getElems.toList.mapM fun binder => expandTypeExpr ⟨binder⟩
      let binderTerms ← mkTermList binders'
      let resultType' ← expandTypeExpr resultType
      let lhs' ← expandPatternInfo lhs
      let rhs' ← expandPatternInfo rhs
      let term ← `(Premise.scopedStep {
        binders := $binderTerms
        resultType := $resultType'
        source := CoreReduction.bindNames [] $(lhs'.term)
        target := CoreReduction.bindNames [] $(rhs'.term) })
      pure ⟨term, s!"scopedStep([{String.intercalate ", " (binders.getElems.toList.map (·.raw.reprint.getD ""))}], {resultType.raw.reprint.getD ""}, {lhs'.sourceText}, {rhs'.sourceText})"⟩
  | `(langDefPremise| $rel:ident($args:langDefPattern,*)) => do
      let args' ← args.getElems.toList.mapM expandPatternInfo
      let argsTerm ← mkTermList (args'.map (·.term))
      let relName := coreName rel.getId
      let sourceArgs := String.intercalate ", " (args'.map (·.sourceText))
      let term ← `(Premise.relationQuery $(mkStrTerm relName) $argsTerm)
      pure ⟨term, s!"{rel.getId.toString}({sourceArgs})"⟩
  | `(langDefPremise| $rel:str($args:langDefPattern,*)) => do
      let args' ← args.getElems.toList.mapM expandPatternInfo
      let argsTerm ← mkTermList (args'.map (·.term))
      let sourceArgs := String.intercalate ", " (args'.map (·.sourceText))
      let term ← `(Premise.relationQuery $(mkStrTerm rel.getString) $argsTerm)
      pure ⟨term, s!"{rel.raw.reprint.getD rel.getString}({sourceArgs})"⟩
  | `(langDefPremise| $collection:ident.*map(| $param:ident | $body:langDefPremise)) => do
      let body' ← expandPremiseInfo body
      let collectionName := coreName collection.getId
      let paramName := coreName param.getId
      let bodyTerm := body'.term
      let term ← `(Premise.forAll $(mkStrTerm collectionName) $(mkStrTerm paramName) $bodyTerm)
      pure ⟨term, s!"{collection.getId.toString}.*map(|{param.getId.toString}| {body'.sourceText})"⟩
  | `(langDefPremise| forAll($collection:ident, $param:ident, $body:langDefPremise)) => do
      let body' ← expandPremiseInfo body
      let collectionName := coreName collection.getId
      let paramName := coreName param.getId
      let bodyTerm := body'.term
      let term ← `(Premise.forAll $(mkStrTerm collectionName) $(mkStrTerm paramName) $bodyTerm)
      pure ⟨term, s!"forAll({collection.getId.toString}, {param.getId.toString}, {body'.sourceText})"⟩
  | stx => Macro.throwErrorAt stx "unsupported premise syntax"

private partial def expandPremise (stx : TSyntax `langDefPremise) : MacroM (TSyntax `term) := do
  return (← expandPremiseInfo stx).term

private def expandTypeBindings (ctx : List (TSyntax `langDefTypeBinding)) : MacroM (TSyntax `term) := do
  let ctx' ← ctx.mapM expandTypeBinding
  mkTermList ctx'

private def expandPremisesInfo (premises : List (TSyntax `langDefPremise)) :
    MacroM (List ExpandedPremise) :=
  premises.mapM expandPremiseInfo

private def expandPremises (premises : List (TSyntax `langDefPremise)) : MacroM (TSyntax `term) := do
  let premises' ← expandPremisesInfo premises
  mkTermList (premises'.map (·.term))

private def expandTypeBindingsNode (node : Syntax) : MacroM (TSyntax `term) :=
  expandTypeBindings ((sepSyntaxToList node).map (fun stx => ⟨stx⟩))

private def expandPremisesNode (node : Syntax) : MacroM (TSyntax `term) :=
  expandPremises ((sepSyntaxToList node).map (fun stx => ⟨stx⟩))

private def expandPremisesNodeInfo (node : Syntax) : MacroM (List ExpandedPremise) :=
  expandPremisesInfo ((sepSyntaxToList node).map (fun stx => ⟨stx⟩))

private def tryExpandTypeBindingsNode? (node : Syntax) : MacroM (Option (TSyntax `term)) := do
  try
    return some (← expandTypeBindingsNode node)
  catch _ =>
    return none

private partial def unwrapChoiceSyntax (stx : Syntax) : Syntax :=
  match stx with
  | .node _ `choice args =>
      match args[0]? with
      | some inner => unwrapChoiceSyntax inner
      | none => stx
  | _ => stx

private def expandNamedTermDecl (label : String) (category : TSyntax `ident)
    (params : Array (TSyntax `langDefTermParam)) (syns : Array (TSyntax `langDefSyntaxAtom))
    (policy : Option (TSyntax `langDefEvalPolicy)) : MacroM (TSyntax `term) := do
  let params' ← params.toList.mapM expandTermParam
  let synArrays ← syns.toList.mapM expandSyntaxAtom
  let syns' := synArrays.foldl (init := #[]) (fun acc arr => acc ++ arr)
  let paramsTerm ← mkTermList params'
  let synsTerm ← mkTermList syns'.toList
  let policyTerm ← match policy with
    | none => `(none)
    | some value => do
      let resolved ← resolveEvalPolicyName value
      `(some $(evalPolicyTerm resolved))
  `(({ label := Pattern.literalHead $(mkStrTerm label), category := $(mkStrTerm (coreName category.getId)),
       params := $paramsTerm, syntaxPattern := $synsTerm, evalPolicy? := $policyTerm,
       algebra? := none, collectionRepresentation := .bare } : GrammarRule))

/-- A rule row: each category becomes the next positional parameter, `argument:0`, `argument:1`, …, and stands
for it in the syntax. -/
private def expandRuleDecl (label : String) (category : TSyntax `ident) (items : Array (TSyntax `langDefRuleItem)) :
    MacroM (TSyntax `term) := do
  let mut params : Array (TSyntax `term) := #[]
  let mut syns : Array (TSyntax `term) := #[]
  for item in items do
    match item with
    | `(langDefRuleItem| $text:str) => syns := syns.push (← `(SyntaxItem.terminal $text))
    | `(langDefRuleItem| $sort:ident) =>
        let parameter := mkStrTerm s!"argument:{params.size}"
        params := params.push (← `(TermParam.simple $parameter (TypeExpr.base $(mkStrTerm (coreName sort.getId)))))
        syns := syns.push (← `(SyntaxItem.nonTerminal $parameter))
    | other => Macro.throwErrorAt other "unsupported rule item"
  let paramsTerm ← mkTermList params.toList
  let synsTerm ← mkTermList syns.toList
  `(({ label := Pattern.literalHead $(mkStrTerm label), category := $(mkStrTerm (coreName category.getId)),
       params := $paramsTerm, syntaxPattern := $synsTerm, evalPolicy? := none,
       algebra? := none, collectionRepresentation := .bare } : GrammarRule))

/-- A collection constructor's algebra from its words: `flatten`, and `unit` with the unit's label. The word `bare`
declares the constructor's representation (`ModuleSource.Block.terms`); with no law word it states no algebra. -/
private def expandAlgebra (words : Array (TSyntax `ident)) (unit : Option (TSyntax `str)) :
    MacroM (TSyntax `term) := do
  let names := words.toList.map (·.getId.toString)
  for word in words do
    unless ["flatten", "unit", "bare"].contains word.getId.toString do
      Macro.throwErrorAt word "a collection constructor's words are `bare`, `flatten` and `unit \"label\"`"
  if names.contains "bare" && !names.contains "flatten" && !names.contains "unit" && unit.isNone then
    return ← `(none)
  let flatten := names.contains "flatten"
  match names.contains "unit", unit with
  | true, some label => `(some ({ flatten := $(quote flatten), unit := some (Pattern.literalHead $label) } : CollectionAlgebra))
  | false, none => `(some ({ flatten := $(quote flatten), unit := none } : CollectionAlgebra))
  | true, none => Macro.throwError "`unit` names the unit's label: `unit \"label\"`"
  | false, some label => Macro.throwErrorAt label "a label follows `unit`"

private def expandTermDecl : TSyntax `langDefTermDecl → MacroM (TSyntax `term)
  | `(langDefTermDecl| $label:str . $params:langDefTermParam,* |- $syns:langDefSyntaxAtom* : $category:ident
      ![ $words:ident,* $[$unit:str]? ] ; ) => do
      let row ← expandNamedTermDecl label.getString category params.getElems syns none
      `(({ $row with algebra? := $(← expandAlgebra words.getElems unit) } : GrammarRule))
  | `(langDefTermDecl| $label:ident . $params:langDefTermParam,* |- $syns:langDefSyntaxAtom* : $category:ident
      ![ $words:ident,* $[$unit:str]? ] ; ) => do
      let row ← expandNamedTermDecl (coreName label.getId) category params.getElems syns none
      `(({ $row with algebra? := $(← expandAlgebra words.getElems unit) } : GrammarRule))
  | `(langDefTermDecl| $label:str . $params:langDefTermParam,* |- $syns:langDefSyntaxAtom* : $category:ident ![ wrapped ] ; ) => do
      let row ← expandNamedTermDecl label.getString category params.getElems syns none
      `(({ $row with collectionRepresentation := .wrapped } : GrammarRule))
  | `(langDefTermDecl| $label:ident . $params:langDefTermParam,* |- $syns:langDefSyntaxAtom* : $category:ident ![ wrapped ] ; ) => do
      let row ← expandNamedTermDecl (coreName label.getId) category params.getElems syns none
      `(({ $row with collectionRepresentation := .wrapped } : GrammarRule))
  | `(langDefTermDecl| $label:str . $params:langDefTermParam,* |- $syns:langDefSyntaxAtom* : $category:ident ![ $policy:langDefEvalPolicy ] ![ wrapped ] ; ) => do
      let row ← expandNamedTermDecl label.getString category params.getElems syns (some policy)
      `(({ $row with collectionRepresentation := .wrapped } : GrammarRule))
  | `(langDefTermDecl| $label:ident . $params:langDefTermParam,* |- $syns:langDefSyntaxAtom* : $category:ident ![ $policy:langDefEvalPolicy ] ![ wrapped ] ; ) => do
      let row ← expandNamedTermDecl (coreName label.getId) category params.getElems syns (some policy)
      `(({ $row with collectionRepresentation := .wrapped } : GrammarRule))
  | `(langDefTermDecl| $label:str . $params:langDefTermParam,* |- $syns:langDefSyntaxAtom* : $category:ident ; ) => do
      expandNamedTermDecl label.getString category params.getElems syns none
  | `(langDefTermDecl| $label:str . $params:langDefTermParam,* |- $syns:langDefSyntaxAtom* : $category:ident ![ $policy:langDefEvalPolicy ] ; ) => do
      expandNamedTermDecl label.getString category params.getElems syns (some policy)
  | `(langDefTermDecl| $label:ident . $params:langDefTermParam,* |- $syns:langDefSyntaxAtom* : $category:ident ; ) => do
      expandNamedTermDecl (coreName label.getId) category params.getElems syns none
  | `(langDefTermDecl| $label:ident . $params:langDefTermParam,* |- $syns:langDefSyntaxAtom* : $category:ident ![ $policy:langDefEvalPolicy ] ; ) => do
      expandNamedTermDecl (coreName label.getId) category params.getElems syns (some policy)
  | `(langDefTermDecl| $label:ident . $category:ident ::= $items:langDefRuleItem* ; ) => do
      expandRuleDecl (coreName label.getId) category items
  | stx => Macro.throwErrorAt stx "unsupported term declaration"

/-- A row's label: an identifier, or a string as in the core rows of CeTTa's module format. -/
private def rowLabel (nm : Syntax) : String :=
  match nm.isStrLit? with
  | some text => text
  | none => coreName nm.getId

private def bodiesOf (context : TSyntax `term) : List String :=
  match context with
  | `([$pairs,*]) =>
      pairs.getElems.toList.filterMap fun p =>
        match p with
        | `(($_:str,TypeExpr.arrow $_ $_)) => none
        | `(($nm:str, $_)) => some nm.getString
        | _ => none
  | _ => []

/-- Recurse over the terms just generated from the pattern grammar.
`subst` retains its role as a body application, while a constructor and
a formal with the same spelling retain their own heads. -/
private partial def atApplications (φ : TSyntax `term) (bodies : List String) (raw : Syntax) : MacroM Syntax := do
  let t : TSyntax `term := ⟨raw⟩
  let visit (env child : TSyntax `term) (scope : List String := bodies) := do
    return (⟨← atApplications env scope child.raw⟩ : TSyntax `term)
  match t with
  | `(Pattern.apply Pattern.evalHead [$args,*]) => do
    if let some op := args.getElems.toList.head? then
      if let `(Pattern.fvar $x:str) := op.raw then
        if x.getString ∈ bodies && args.getElems.size > 1 then
          Macro.throwErrorAt op s!"{x.getString} requires an arrow sort for explicit application"
    let fields ← args.getElems.mapM fun term => visit φ term
    return (← `(Pattern.apply Pattern.evalHead [$fields,*])).raw
  | `(Pattern.eval $fn $arg) => do
    let x ← visit φ fn
    let y ← visit φ arg
    return (← `(Mettapedia.OSLF.MeTTaIL.CoreReduction.Applications.apply $φ $x $y)).raw
  | `(Pattern.lambda $n $body) => do
    let inner ← `(Mettapedia.OSLF.MeTTaIL.CoreReduction.Applications.under $φ 1 (Option.toList $n))
    let scope := match n with
      | `((some $x:str)) => bodies.erase x.getString
      | _ => bodies
    return (← `(Pattern.lambda $n $(← visit inner body scope))).raw
  | `(Pattern.multiLambda $k $names $body) => do
    let inner ← `(Mettapedia.OSLF.MeTTaIL.CoreReduction.Applications.under $φ $k $names)
    let scope := match names with
      | `([$labels,*]) =>
        labels.getElems.foldl (fun ds x => match x.raw.isStrLit? with
          | some binder => ds.erase binder
          | none => ds) bodies
      | _ => bodies
    return (← `(Pattern.multiLambda $k $names $(← visit inner body scope))).raw
  | `(Pattern.subst $body $repl) => do
    let inner ← `(Mettapedia.OSLF.MeTTaIL.CoreReduction.Applications.under $φ 1)
    return (← `(Pattern.subst $(← visit inner body) $(← visit φ repl))).raw
  | `(Premise.forAll $c $x $body) => do
    let inner ← `(Mettapedia.OSLF.MeTTaIL.CoreReduction.Applications.shadow $φ $x)
    let scope := x.raw.isStrLit?.elim bodies bodies.erase
    return (← `(Premise.forAll $c $x $(← visit inner body scope))).raw
  | _ =>
    match raw with
    | .node i k fields => return .node i k (← fields.mapM (atApplications φ bodies))
    | _ => return raw

private def place (φ context body : TSyntax `term) : MacroM (TSyntax `term) := do
  return ⟨← atApplications φ (bodiesOf context) body.raw⟩

private def mkEquationTerm
    (nm : Syntax)
    (ctxTerm premisesTerm lhsTerm rhsTerm : TSyntax `term) :
    MacroM (TSyntax `term) :=
  do
    let env ← `(Mettapedia.OSLF.MeTTaIL.CoreReduction.Applications.ofPatterns $ctxTerm [$lhsTerm,$rhsTerm])
    `(Equation.mk (bindings := none) $(mkStrTerm (rowLabel nm))
        $ctxTerm $(← place env ctxTerm premisesTerm) $(← place env ctxTerm lhsTerm) $(← place env ctxTerm rhsTerm))

private def mkRewriteTerm
    (nm : Syntax)
    (ctxTerm premisesTerm lhsTerm rhsTerm : TSyntax `term) :
    MacroM (TSyntax `term) :=
  do
    let env ← `(Mettapedia.OSLF.MeTTaIL.CoreReduction.Applications.ofPatterns $ctxTerm [$lhsTerm])
    `(RewriteRule.mk (bindings := none) $(mkStrTerm (rowLabel nm))
        $ctxTerm $(← place env ctxTerm premisesTerm) $(← place env ctxTerm lhsTerm) $(← place env ctxTerm rhsTerm))

private def expandEquationDecl (stx : TSyntax `langDefEquationDecl) : MacroM (TSyntax `term) := do
  let raw := unwrapChoiceSyntax stx.raw
  let args := raw.getArgs
  match args.size with
  | 8 =>
      let ctxOrPremisesNode := args[2]!
      let ctxTerm? ← tryExpandTypeBindingsNode? ctxOrPremisesNode
      let premisesInfo ←
        match ctxTerm? with
        | some _ => pure []
        | none => expandPremisesNodeInfo ctxOrPremisesNode
      let premisesTerm ← mkTermList (premisesInfo.map (·.term))
      let ctxTerm ←
        match ctxTerm? with
        | some term => pure term
        | none => `([])
      let lhs' ← expandPatternInfo ⟨args[4]!⟩
      let rhs' ← expandPatternInfo ⟨args[6]!⟩
      mkEquationTerm args[0]! ctxTerm premisesTerm lhs'.term rhs'.term
  | 10 =>
      let ctxTerm ← expandTypeBindingsNode args[2]!
      let premisesInfo ← expandPremisesNodeInfo args[4]!
      let premisesTerm ← mkTermList (premisesInfo.map (·.term))
      let lhs' ← expandPatternInfo ⟨args[6]!⟩
      let rhs' ← expandPatternInfo ⟨args[8]!⟩
      mkEquationTerm args[0]! ctxTerm premisesTerm lhs'.term rhs'.term
  | _ =>
      Macro.throwErrorAt raw "unsupported equation declaration"

private def expandRewriteDecl (stx : TSyntax `langDefRewriteDecl) : MacroM (TSyntax `term) := do
  let raw := unwrapChoiceSyntax stx.raw
  let args := raw.getArgs
  match args.size with
  | 8 =>
      let ctxOrPremisesNode := args[2]!
      let ctxTerm? ← tryExpandTypeBindingsNode? ctxOrPremisesNode
      let premisesInfo ←
        match ctxTerm? with
        | some _ => pure []
        | none => expandPremisesNodeInfo ctxOrPremisesNode
      let premisesTerm ← mkTermList (premisesInfo.map (·.term))
      let ctxTerm ←
        match ctxTerm? with
        | some term => pure term
        | none => `([])
      let lhs' ← expandPatternInfo ⟨args[4]!⟩
      let rhs' ← expandPatternInfo ⟨args[6]!⟩
      mkRewriteTerm args[0]! ctxTerm premisesTerm lhs'.term rhs'.term
  | 10 =>
      let ctxTerm ← expandTypeBindingsNode args[2]!
      let premisesInfo ← expandPremisesNodeInfo args[4]!
      let premisesTerm ← mkTermList (premisesInfo.map (·.term))
      let lhs' ← expandPatternInfo ⟨args[6]!⟩
      let rhs' ← expandPatternInfo ⟨args[8]!⟩
      mkRewriteTerm args[0]! ctxTerm premisesTerm lhs'.term rhs'.term
  | _ =>
      Macro.throwErrorAt raw "unsupported rewrite declaration"

scoped macro
  "languageDef!" "{"
  "name" ":" langName:term
  "types" "{" typeDecls:langDefTypeDecl* "}"
  "terms" "{" termDecls:langDefTermDecl* "}"
  "equations" "{" eqs:langDefEquationDecl* "}"
  "rewrites" "{" rws:langDefRewriteDecl* "}"
  "}" : term => do
    let typeDecls' ← typeDecls.toList.mapM expandTypeDecl
    let termDecls' ← termDecls.toList.mapM expandTermDecl
    let eqDecls' ← eqs.toList.mapM expandEquationDecl
    let rwDecls' ← rws.toList.mapM expandRewriteDecl
    let typeDeclsTerm ← mkTermList typeDecls'
    let termDeclsTerm ← mkTermList termDecls'
    let eqDeclsTerm ← mkTermList eqDecls'
    let rwDeclsTerm ← mkTermList rwDecls'
    `(LanguageDef.Source.resolveNullaryPatterns
      (LanguageDef.Source.ofRows
        $langName
        $typeDeclsTerm
        $termDeclsTerm
        $eqDeclsTerm
        $rwDeclsTerm))

end

macro_rules
  | `(T! $s:str) => `(SyntaxItem.terminal $s)
  | `(N! $s:str) => `(SyntaxItem.nonTerminal $s)
  | `(Sep! $s:str) => `(SyntaxItem.separator $s)
  | `(Delim! $l:str $r:str) => `(SyntaxItem.delimiter $l $r)
  | `(P! $nm:str : $ty:str) => `(TermParam.simple $nm (TypeExpr.base $ty))
  | `(AParam! $nm:str : $ty:str) => `(TermParam.abstraction $nm (TypeExpr.base $ty))
  | `(MParam! $nm:str : $ty:str) => `(TermParam.multiAbstraction $nm (TypeExpr.base $ty))
  | `(Var! $nm:str) => `(Pattern.fvar $nm)
  | `(App! $ctor:str [ $args,* ]) => `(Pattern.apply (Pattern.literalHead $ctor) [ $args,* ])
  | `(Rel! $rel:str [ $args,* ]) => `(Premise.relationQuery $rel [ $args,* ])
  | `(languageDef! {
      name : $langName,
      types : $tys,
      terms : $tmRules,
      equations : $eqns,
      rewrites : $rws
    }) =>
      `(LanguageDef.Source.resolveNullaryPatterns
        (LanguageDef.Source.ofRows $langName $tys $tmRules $eqns $rws))

/-! ## Generic Builders -/

public section

def gRule (label category : String) (params : List TermParam) (syntaxPattern : List SyntaxItem)
    (evalPolicy? : Option TermEvalPolicy := none) :
    GrammarRule :=
  { label := Pattern.literalHead label
    category := category
    params := params
    syntaxPattern := syntaxPattern
    evalPolicy? := evalPolicy? }

def rwRule
    (ruleName : String)
    (typeContext : List (String × TypeExpr))
    (premises : List Premise)
    (left right : Pattern) : RewriteRule :=
  RewriteRule.mk (bindings := none) ruleName typeContext premises left right

def mkLang
    (langName : String)
    (typeDecls : List TypeDecl)
    (termRules : List GrammarRule)
    (rewriteRules : List RewriteRule)
    (eqRules : List Equation := []) : LanguageDef.Source :=
  LanguageDef.Source.ofRows langName typeDecls termRules eqRules rewriteRules

end

end Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
