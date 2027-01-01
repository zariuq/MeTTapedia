module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentNotation

/-!
# Hypothetical judgments in module files

The module command reads the language and the judgment declarations in one parse.
Each theory keeps its own ordered declarations, formation annotations and inferences.
This frontend supports ordinary and directed judgments, equation, step and path
observations, calls, local assumptions and scoped computational premises.
The ordinary module elaborator reads the other blocks. An unsupported judgment form fails elaboration.

Like `#module_file`, the file read, tokenization and syntax expansion take place at
elaboration. The resulting data can be compared in the kernel.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments

open Lean Elab Command
open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
open scoped Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

public section

declare_syntax_cat judgmentDecl
declare_syntax_cat judgmentSign
declare_syntax_cat judgmentCall
declare_syntax_cat judgmentPremise (behavior := both)
declare_syntax_cat deniedJudgment
declare_syntax_cat judgmentInference
declare_syntax_cat judgmentFormation
scoped syntax ident "(" langDefTypeExpr,* ")" ";" : judgmentDecl
scoped syntax ident "(" langDefTypeExpr,* ")" "->" "(" langDefTypeExpr,* ")" ";" : judgmentDecl
scoped syntax ident "(" langDefTypeExpr,* ")" "~>" "(" langDefTypeExpr,* ")" ";" : judgmentDecl
scoped syntax ident "(" langDefTypeExpr,* ")" "~>*" "(" langDefTypeExpr,* ")" ";" : judgmentDecl
scoped syntax ident "(" langDefTypeExpr,* ")" "==" "(" langDefTypeExpr,* ")" ";" : judgmentDecl
scoped syntax ident ":" ident ";" : judgmentFormation
scoped syntax ident "(" langDefPattern,* ")" : judgmentCall
scoped syntax "≡" : judgmentSign
scoped syntax "≈" : judgmentSign
scoped syntax "∈" : judgmentSign
scoped syntax str : judgmentSign
scoped syntax langDefPattern judgmentSign langDefPattern : judgmentCall
scoped syntax langDefPattern judgmentSign langDefPattern ":" langDefPattern : judgmentCall
-- A pattern can also start as x "sign" y, an application of x to two arguments.
scoped syntax ident str langDefPattern : judgmentCall
scoped syntax ident str langDefPattern ":" langDefPattern : judgmentCall
scoped syntax judgmentCall : judgmentPremise
scoped syntax judgmentCall : deniedJudgment
scoped syntax langDefPattern judgmentSign "_" : deniedJudgment
scoped syntax langDefPattern judgmentSign langDefPattern ":" "_" : deniedJudgment
scoped syntax langDefPattern judgmentSign "_" ":" "_" : deniedJudgment
scoped syntax (priority := high) &"not" deniedJudgment : judgmentPremise
scoped syntax "[" langDefTypeExpr "]" langDefPattern "==" langDefPattern : judgmentPremise
scoped syntax "[" langDefTypeExpr "]" langDefPattern "/=" langDefPattern : judgmentPremise
scoped syntax "[" langDefTypeExpr ("," langDefTypeExpr)? "]" langDefPattern "~>" langDefPattern : judgmentPremise
scoped syntax "[" langDefTypeExpr ("," langDefTypeExpr)? "]" langDefPattern "~>*" langDefPattern : judgmentPremise
scoped syntax ident ident ":" langDefTypeExpr "in" "{" judgmentPremise,* "}" : judgmentPremise
scoped syntax ident ident ":" langDefTypeExpr ident judgmentCall "in" "{" judgmentPremise,* "}" : judgmentPremise
scoped syntax ident "::=" "_" judgmentSign "_" ";" : judgmentInference
scoped syntax ident "::=" "_" judgmentSign "_" ":" "_" ";" : judgmentInference
scoped syntax ident judgmentCall "in" "{" judgmentPremise,* "}" : judgmentPremise
scoped syntax ident "." langDefTypeBinding,* ("|" judgmentPremise,*)? "|-" judgmentCall ";" : judgmentInference
scoped syntax "Judgments" "{" judgmentDecl* "}" : moduleBlock
scoped syntax "Formation" "{" judgmentFormation* "}" : moduleBlock
scoped syntax "Inferences" "{" judgmentInference* "}" : moduleBlock
scoped syntax (name := judgmentFile) "#judgment_module_file " str : command

end

public meta section

private def word (id : Ident) : Term := quote (id.getId.toString (escape := false))

private def signText : TSyntax `judgmentSign → MacroM String
  | `(judgmentSign| ≡) => return "≡"
  | `(judgmentSign| ≈) => return "≈"
  | `(judgmentSign| ∈) => return "∈"
  | `(judgmentSign| $s:str) => return s.getString
  | other => Macro.throwErrorAt other "expected a judgment infix sign"

private def signedHead (forms : Notation.Table String) (op : TSyntax `judgmentSign)
    (ascribed : Bool) : MacroM String := do
  let symbol ← signText op
  let form := if ascribed then Notation.Form.ascribed symbol else .binary symbol
  match Notation.resolve forms form with
  | .error msg => Macro.throwErrorAt op msg
  | .ok head => pure head

private abbrev CallParts := String × Array (TSyntax `langDefPattern)

private def callParts (forms : Notation.Table String) : TSyntax `judgmentCall → MacroM CallParts
  | `(judgmentCall| $j:ident ( $args:langDefPattern,* )) =>
    return (j.getId.toString (escape := false), args.getElems)
  | `(judgmentCall| $l:langDefPattern $op:judgmentSign $r:langDefPattern : $ty:langDefPattern) => do
    return (← signedHead forms op true, #[l,r,ty])
  | `(judgmentCall| $l:langDefPattern $op:judgmentSign $r:langDefPattern) => do
    return (← signedHead forms op false, #[l,r])
  | `(judgmentCall| $x:ident $s:str $r:langDefPattern : $ty:langDefPattern) => do
    return (← signedHead forms (← `(judgmentSign| $s:str)) true, #[← `(langDefPattern| $x:ident),r,ty])
  | `(judgmentCall| $x:ident $s:str $r:langDefPattern) => do
    return (← signedHead forms (← `(judgmentSign| $s:str)) false, #[← `(langDefPattern| $x:ident),r])
  | other => Macro.throwErrorAt other "expected a judgment call"

private def callTerm (forms : Notation.Table String) (j : TSyntax `judgmentCall) : MacroM Term := do
  let (head,args) ← callParts forms j
  let ps ← args.mapM expandPattern
  `(Call.mk $(quote head) [$ps,*])

/-- Read the input positions of a negative question. A trailing blank
in infix notation omits an output. The caller still owes evidence for
the denial, independently of any search bound. -/
private def denialTerm (forms : Notation.Table String) (j : TSyntax `deniedJudgment) : MacroM Term := do
  let (head,args) ← match j with
    | `(deniedJudgment| $call:judgmentCall) => callParts forms call
    | `(deniedJudgment| $l:langDefPattern $op:judgmentSign _) => do
      pure (← signedHead forms op false, #[l])
    | `(deniedJudgment| $l:langDefPattern $op:judgmentSign $r:langDefPattern : _) => do
      pure (← signedHead forms op true, #[l,r])
    | `(deniedJudgment| $l:langDefPattern $op:judgmentSign _ : _) => do
      pure (← signedHead forms op true, #[l])
    | other => Macro.throwErrorAt other "expected a judgment after not"
  let mut ps := #[]
  let mut output := false
  for arg in args do
    let blank := match arg with
      | `(langDefPattern| ? $x:str) => x.getString == "_"
      | `(langDefPattern| $x:ident) => x.getId.toString (escape := false) == "_"
      | _ => false
    if blank then output := true
    else
      if output then Macro.throwErrorAt arg "a blank in a negative judgment must be an output"
      ps := ps.push (← expandPattern arg)
  `(Call.mk $(quote (Notation.denialName head)) [$ps,*])

private def comparison (kind : Term) (a b : TSyntax `langDefTypeExpr)
    (l r : TSyntax `langDefPattern) : MacroM Term := do
  let input ← expandTypeExpr a
  let output ← expandTypeExpr b
  let left ← expandPattern l
  let right ← expandPattern r
  `(Premise.proving $kind $input $output $left $right)

private partial def premiseTerm (forms : Notation.Table String) : TSyntax `judgmentPremise → MacroM Term
  | `(judgmentPremise| $j:judgmentCall) => do `(Premise.call $(← callTerm forms j))
  | `(judgmentPremise| not $j:deniedJudgment) => do
    `(Premise.call $(← denialTerm forms j))
  | `(judgmentPremise| $kw:ident $x:ident : $ty:langDefTypeExpr $assumeKw:ident $j:judgmentCall in { $body:judgmentPremise,* }) => do
    let long ← `(judgmentPremise| $kw:ident $x:ident : $ty:langDefTypeExpr in {
      $assumeKw:ident $j:judgmentCall in { $body:judgmentPremise,* } })
    premiseTerm forms long
  | `(judgmentPremise| $kw:ident $x:ident : $ty:langDefTypeExpr in { $body:judgmentPremise,* }) => do
    unless kw.getId == `fresh do Macro.throwErrorAt kw "expected fresh"
    let ps ← body.getElems.mapM (premiseTerm forms)
    `(Premise.fresh $(word x) $(← expandTypeExpr ty) [$ps,*])
  | `(judgmentPremise| $kw:ident $j:judgmentCall in { $body:judgmentPremise,* }) => do
    unless kw.getId == `with do Macro.throwErrorAt kw "expected with"
    let ps ← body.getElems.mapM (premiseTerm forms)
    `(Premise.assuming $(← callTerm forms j) [$ps,*])
  | `(judgmentPremise| [$a:langDefTypeExpr] $l:langDefPattern == $r:langDefPattern) => do
    comparison (← `(Claim.holds .equation)) a a l r
  | `(judgmentPremise| [$a:langDefTypeExpr] $l:langDefPattern /= $r:langDefPattern) => do
    comparison (← `(Claim.apart)) a a l r
  | `(judgmentPremise| [$a:langDefTypeExpr $[, $b:langDefTypeExpr]?] $l:langDefPattern ~> $r:langDefPattern) => do
    comparison (← `(Claim.holds .step)) a (b.getD a) l r
  | `(judgmentPremise| [$a:langDefTypeExpr $[, $b:langDefTypeExpr]?] $l:langDefPattern ~>* $r:langDefPattern) => do
    comparison (← `(Claim.path)) a (b.getD a) l r
  | other => Macro.throwErrorAt other "expected a judgment premise"

private def inferenceTerm (forms : Notation.Table String) : TSyntax `judgmentInference → MacroM Term
  | `(judgmentInference| $n:ident . $ctx:langDefTypeBinding,* $[| $ps:judgmentPremise,*]? |- $j:judgmentCall ;) => do
    let xs ← ctx.getElems.mapM expandTypeBinding
    let prems ← (ps.map (·.getElems) |>.getD #[]).mapM (premiseTerm forms)
    `(Inference.mk $(word n) [$xs,*] [$prems,*] $(← callTerm forms j))
  | other => Macro.throwErrorAt other "expected an inference"

private def formDecl? : TSyntax `judgmentInference → MacroM (Option (Ident × Notation.Form))
  | `(judgmentInference| $head:ident ::= _ $op:judgmentSign _ ;) => do
    return some (head, .binary (← signText op))
  | `(judgmentInference| $head:ident ::= _ $op:judgmentSign _ : _ ;) => do
    return some (head, .ascribed (← signText op))
  | _ => return none

private def inferenceTerms
    (expand : Notation.Table String → TSyntax `judgmentInference → MacroM Term)
    (items : Array (TSyntax `judgmentInference)) :
    MacroM (Array Term) := do
  let mut forms := []
  let mut rules := #[]
  for item in items do
    match ← formDecl? item with
    | none => rules := rules.push (← expand forms item)
    | some (head, shape) =>
      unless rules.isEmpty do Macro.throwErrorAt item "judgment notation must precede its inferences"
      match Notation.register forms shape (head.getId.toString (escape := false)) with
      | .error msg => Macro.throwErrorAt item msg
      | .ok next => forms := next
  return rules

private def declarationTerm (item : TSyntax `judgmentDecl) : MacroM Term := do
  let (j, ins, outs, obs) ← match item with
    | `(judgmentDecl| $j:ident ($xs:langDefTypeExpr,*) ;) =>
      pure (j, xs.getElems, #[], ← `(Observation.ordinary))
    | `(judgmentDecl| $j:ident ($xs:langDefTypeExpr,*) -> ($ys:langDefTypeExpr,*) ;) =>
      pure (j, xs.getElems, ys.getElems, ← `(Observation.ordinary))
    | `(judgmentDecl| $j:ident ($xs:langDefTypeExpr,*) ~> ($ys:langDefTypeExpr,*) ;) =>
      pure (j, xs.getElems, ys.getElems, ← `(Observation.step))
    | `(judgmentDecl| $j:ident ($xs:langDefTypeExpr,*) ~>* ($ys:langDefTypeExpr,*) ;) =>
      pure (j, xs.getElems, ys.getElems, ← `(Observation.path))
    | `(judgmentDecl| $j:ident ($xs:langDefTypeExpr,*) == ($ys:langDefTypeExpr,*) ;) =>
      pure (j, xs.getElems, ys.getElems, ← `(Observation.equation))
    | other => Macro.throwErrorAt other "expected a declaration"
  let inputs ← ins.mapM expandTypeExpr
  let outputs ← outs.mapM expandTypeExpr
  `(Declaration.mk $(word j) [$inputs,*] [$outputs,*] $obs)

private def splitTheory (s : TSyntax `moduleTheory) : MacroM (TSyntax `moduleTheory × Term) := do
  let `(moduleTheory| Theory $n:ident ($params:moduleParam,*) { $e:moduleExpr }) := s
    | Macro.throwErrorAt s "expected a theory"
  let (parent, bs) := match e with
    | `(moduleExpr| $base:moduleExpr $bs:moduleBlock*) => (some base, bs)
    | `(moduleExpr| $bs:moduleBlock*) => (none, bs)
    | _ => (some e, #[])
  let mut ds := #[]
  let mut fs := #[]
  let mut rs := #[]
  let mut syntaxBlocks := #[]
  for b in bs do
    match b with
    | `(moduleBlock| Judgments { $items:judgmentDecl* }) =>
      ds := ds ++ (← items.mapM declarationTerm)
    | `(moduleBlock| Formation { $items:judgmentFormation* }) =>
      for item in items do
        let `(judgmentFormation| $t:ident : $j:ident ;) := item
          | Macro.throwErrorAt item "expected a formation annotation"
        fs := fs.push (← `(($(word t), $(word j))))
    | `(moduleBlock| Inferences { $items:judgmentInference* }) =>
      rs := rs ++ (← inferenceTerms inferenceTerm items)
    | _ => syntaxBlocks := syntaxBlocks.push b
  let rest ← match parent, syntaxBlocks.isEmpty with
    | some base, true => pure base
    | some base, false => `(moduleExpr| $base:moduleExpr $syntaxBlocks:moduleBlock*)
    | none, false => `(moduleExpr| $syntaxBlocks:moduleBlock*)
    | none, true => Macro.throwErrorAt s "a theory of judgments needs a language"
  let lang ← `(moduleTheory| Theory $n:ident ($params:moduleParam,*) { $rest:moduleExpr })
  return (lang, ← `(($(word n), Blocks.mk [$ds,*] [$fs,*] [$rs,*])))

/-- Parse once for both the file command and text inspection. -/
def splitFile (text source : String) : CommandElabM (TSyntax `moduleFile × Ident × Term) := do
  activateScoped `Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
  let parsed ← Commands.readModuleSyntax text source
  let `(moduleFile| $im:moduleImport* Module $n:ident {
      $ts:moduleTheory* $ss:moduleStrategy* $[$entry:moduleEntry]? }) := parsed
    | throwUnsupportedSyntax
  let (langs, blocks) := (← liftMacroM (ts.mapM splitTheory)).unzip
  let lang ← `(moduleFile| $im:moduleImport* Module $n:ident {
    $langs:moduleTheory* $ss:moduleStrategy* $[$entry:moduleEntry]? })
  return (lang, n, ← `([$blocks,*]))

@[command_elab judgmentFile] def elabJudgmentFile : CommandElab := fun stx => do
  let `(#judgment_module_file $file:str) := stx | throwUnsupportedSyntax
  let target := ((System.FilePath.mk (← getFileName)).parent.getD ".") / file.getString
  let (lang, n, blocks) ← splitFile (← IO.FS.readFile target) target.toString
  Commands.elabModuleFile (target.fileName.getD file.getString) lang
  let blockId := mkIdent (n.getId ++ `judgments)
  elabCommand (← `(def $blockId : List (String × Blocks) := $blocks))

end
end Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Commands
open Lean Elab Command Elab.Term
open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands (readDocumentData withNestingOf)

public meta section

/-- Inspection counterpart of `#judgment_module_file`, for source comparisons.
As in `readModuleText`, evaluate the elaborated data only in the metaprogram.
The file command above defines ordinary terms without using this evaluator. -/
unsafe def readJudgmentDocument (src : String) (source : String := "<judgment module>") :
    CommandElabM (Document × List (String × Judgments.Blocks)) := do
  let (lang, _, blocks) ← Judgments.splitFile src source
  let data ← readDocumentData lang
  let result ← withNestingOf lang <| liftTermElabM do
    let expr ← elabTerm (← `(($blocks : List (String × Judgments.Blocks)))) none
    synthesizeSyntheticMVarsNoPostponing
    let expr ← instantiateMVars expr
    Lean.Meta.evalExpr (List (String × Judgments.Blocks)) (← Lean.Meta.inferType expr) expr
  return (data, result)

/-- A judgment theory alone determines what is derivable. Callers studying
search order use `readJudgmentDocument` to retain the separate strategy. -/
unsafe def readJudgmentText (src : String) :
    CommandElabM (ModuleData × List (String × Judgments.Blocks)) := do
  let (doc, blocks) ← readJudgmentDocument src
  return (doc.presentation, blocks)

end
end Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Commands
