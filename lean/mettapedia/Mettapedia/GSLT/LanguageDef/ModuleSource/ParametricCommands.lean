module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands
meta import all Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
meta import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands
meta import all Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
meta import Batteries.Tactic.OpenPrivate

/-!
# Sort parameters in the module command

The additional productions belong to the same module, term, sort, pattern
and judgment categories as ordinary declarations. A file is parsed once.
Ordinary presentations keep the usual module elaboration. A presentation
with sort parameters uses the family of signatures indexed by its local
sort declarations. The resulting data retain constructor applications in
result positions, where the ordinary grammar's category is a single name.
A presentation that declares judgments is read the same way, also when none
of its sorts has a parameter: its judgments and inferences are part of the
result, and the ordinary grammar has no place for them.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands

open Lean Elab Command
open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
open Mettapedia.OSLF.MeTTaIL.Syntax (SyntaxItem CarrierKind)
open Mettapedia.GSLT.LanguageDef.Parametric
open scoped Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments

public section

scoped syntax (name := familySort) ident "(" ident,+ ")" ";" : moduleSortRow
scoped syntax (name := familyApp)
  ident "(" langDefTypeExpr "," langDefTypeExpr,+ ")" : langDefTypeAtom

scoped syntax (name := explicitApplication)
  str "[" langDefTypeExpr,* "]" "(" langDefPattern,* ")" : langDefPattern

scoped syntax (name := polyTerm)
  ident "[" ident,+ "]" "." langDefTermParam,* "|-" langDefSyntaxAtom* ":" langDefTypeExpr ";" : moduleTermRow
scoped syntax (name := polyTermCore)
  str "[" ident,+ "]" "." langDefTermParam,* "|-" langDefSyntaxAtom* ":" langDefTypeExpr ";" : moduleTermRow
scoped syntax (name := appliedTerm)
  ident "." langDefTermParam,* "|-" langDefSyntaxAtom* ":" ident "(" langDefTypeExpr,+ ")" ";" : moduleTermRow
scoped syntax (name := appliedTermCore)
  str "." langDefTermParam,* "|-" langDefSyntaxAtom* ":" ident "(" langDefTypeExpr,+ ")" ";" : moduleTermRow

scoped syntax (name := pathPremise)
  langDefPattern "~>*" langDefPattern : langDefPremise
scoped syntax (name := localPath)
  "scopedPath(" "[" langDefTypeExpr,* "]" "," langDefTypeExpr ","
    langDefPattern "," langDefPattern ")" : langDefPremise
scoped syntax (name := localPathBetween)
  "scopedPath(" "[" langDefTypeExpr,* "]" "," "[" langDefTypeExpr "," langDefTypeExpr "]" ","
    langDefPattern "," langDefPattern ")" : langDefPremise

scoped syntax (name := polyRewrite)
  ident "[" ident,+ "]" "." langDefTypeBinding,* ("|" langDefPremise,*)?
    "|-" langDefPattern "~>" langDefPattern ";" : moduleRewrite
scoped syntax (name := polyRewriteCore)
  str "[" ident,+ "]" "." langDefTypeBinding,* ("|" langDefPremise,*)?
    "|-" langDefPattern "~>" langDefPattern ";" : moduleRewrite
scoped syntax (name := polyEquation)
  ident "[" ident,+ "]" "." langDefTypeBinding,* ("|" langDefPremise,*)?
    "|-" langDefPattern "=" langDefPattern ";" : moduleEquation
scoped syntax (name := polyEquationCore)
  str "[" ident,+ "]" "." langDefTypeBinding,* ("|" langDefPremise,*)?
    "|-" langDefPattern "=" langDefPattern ";" : moduleEquation

scoped syntax (name := polyInputs)
  ident "[" ident,+ "]" "(" langDefTypeExpr,* ")" ";" : judgmentDecl
scoped syntax (name := polyOutputs)
  ident "[" ident,+ "]" "(" langDefTypeExpr,* ")" "->" "(" langDefTypeExpr,* ")" ";" : judgmentDecl
scoped syntax (name := polyStep)
  ident "[" ident,+ "]" "(" langDefTypeExpr,* ")" "~>" "(" langDefTypeExpr,* ")" ";" : judgmentDecl
scoped syntax (name := polyPathJudgment)
  ident "[" ident,+ "]" "(" langDefTypeExpr,* ")" "~>*" "(" langDefTypeExpr,* ")" ";" : judgmentDecl
scoped syntax (name := polyEquationJudgment)
  ident "[" ident,+ "]" "(" langDefTypeExpr,* ")" "==" "(" langDefTypeExpr,* ")" ";" : judgmentDecl
scoped syntax (name := polyInference)
  ident "[" ident,+ "]" "." langDefTypeBinding,* ("|" judgmentPremise,*)?
    "|-" judgmentCall ";" : judgmentInference

end

public meta section

open private rowLabel unwrapChoiceSyntax sepSyntaxToList expandSyntaxAtom splitCompactBinderIdent from Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
open private callTerm denialTerm inferenceTerms from Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands
open private replacementRow declaredBareLabel inductiveFamily regexTerm priorities? from Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

private def spelling (id : Ident) := id.getId.toString (escape := false)
private def word (id : Ident) : Term := quote (spelling id)

private def namesOf (xs : Array Ident) : MacroM (List String) := do
  let ns := xs.toList.map spelling
  unless ns.Nodup do Macro.throwError "repeated sort parameter"
  return ns

private def sortRow : TSyntax `moduleSortRow → MacroM (String × Term)
  | `(moduleSortRow| $s:ident ;) =>
     return (spelling s, ← `(ParametricDecode.Family.mk (.plain $(word s)) []))
  | `(moduleSortRow| $s:ident ( $vs:ident,* ) ;) => do
    if (ParametricDecode.collection? (spelling s)).isSome then
      Macro.throwErrorAt s "the sort is already a collection constructor"
    let names ← namesOf vs.getElems
    return (spelling s, ← `(ParametricDecode.Family.mk (.plain $(word s)) $(quote names)))
  | `(moduleSortRow| $s:ident = $c:ident ;) => do
    let k ← match spelling c with
      | "String" => `(CarrierKind.builtinString)
      | "Int" => `(CarrierKind.builtinInt)
      | "Bool" => `(CarrierKind.builtinBool)
      | "label" => `(CarrierKind.tokenLabel)
      | "raw" => `(CarrierKind.tokenRaw)
      | "proofTok" => `(CarrierKind.tokenProof)
      | "path" => `(CarrierKind.tokenPath)
      | _ => Macro.throwErrorAt c "unknown carrier"
    return (spelling s, ← `(ParametricDecode.Family.mk ⟨$(word s),$k⟩ []))
  | other => Macro.throwErrorAt other "expected a sort declaration"

/-- Quote parameter membership immediately. The linked environment
supplies the known arities of the constructor heads. -/
private def applyHead (names : List String) (id : Ident) (args : Array Term) : MacroM Term := do
  let sp := spelling id
  if sp ∈ names then
    unless args.isEmpty do Macro.throwErrorAt id "a sort variable cannot take arguments"
    return ← `(SortExpr.param ⟨$(word id),by decide⟩)
  if args.size = 1 then
    let t := args[0]!
    match sp with
    | "Vec" => return ← `(SortExpr.collection .vec $t)
    | "HashSet" => return ← `(SortExpr.collection .hashSet $t)
    | "HashBag" => return ← `(SortExpr.collection .hashBag $t)
    | _ => pure ()
  `(SortExpr.con $(word id) [$args,*])

private partial def sort (vars : List String) : TSyntax `langDefTypeExpr → MacroM Term
  | `(langDefTypeExpr| $t:langDefTypeAtom) => atom t
  | `(langDefTypeExpr| $a:langDefTypeAtom -> $b:langDefTypeExpr) => do
    `(SortExpr.arrow $(← atom a) $(← sort vars b))
  | other => Macro.throwErrorAt other "expected a sort expression"
where
  atom : TSyntax `langDefTypeAtom → MacroM Term
    | `(langDefTypeAtom| $c:ident) => applyHead vars c #[]
    | `(langDefTypeAtom| $c:ident ( $a:langDefTypeExpr )) => do
      applyHead vars c #[← sort vars a]
    | `(langDefTypeAtom| $c:ident ( $a:langDefTypeExpr, $rest:langDefTypeExpr,* )) => do
      applyHead vars c (#[← sort vars a] ++ (← rest.getElems.mapM (sort vars)))
    | `(langDefTypeAtom| ($a:langDefTypeExpr)) => sort vars a
    | other => Macro.throwErrorAt other "expected a sort head"

private def field (vars : List String) : TSyntax `langDefTermParam → MacroM (String × Term)
  | `(langDefTermParam| $x:ident : $t:langDefTypeExpr) => do
    return (spelling x, ← `(Field.mk $(word x) [] $(← sort vars t)))
  | `(langDefTermParam| ^ $x:ident . $y:ident : [ $t:langDefTypeExpr ]) =>
    bindAt (some (spelling x)) (spelling y) t
  | `(langDefTermParam| ^ $x:ident : [ $t:langDefTypeExpr ]) =>
    match x.getId with
    | .str .anonymous sp => bindAt none sp t
    | _ => do
      let (x,y) ← splitCompactBinderIdent x.getId
      bindAt (some x) y t
  | other => Macro.throwErrorAt other "expected a term parameter"
where
  bindAt (x : Option String) (y : String) (ty : TSyntax `langDefTypeExpr) :
      MacroM (String × Term) := do
    let (a,b) ← match ty with
      | `(langDefTypeExpr| $a:langDefTypeAtom -> $b:langDefTypeExpr) => do
        pure (← sort.atom vars a, ← sort vars b)
      | _ => do
        if let `(langDefTypeExpr| $head:langDefTypeAtom) := ty then
          if let `(langDefTypeAtom| $c:ident ( $_:langDefTypeExpr )) := head then
            if (ParametricDecode.collection? (spelling c)).isSome then
              Macro.throwErrorAt ty "a collection binder needs an arrow sort"
        let t ← sort vars ty
        pure (t,t)
    return (y, ← `(Field.mk $(quote y) [($(quote x),$a)] $b))

private def pattern (p : TSyntax `langDefPattern) : MacroM Term := expandPattern p

private def fields (vars : List String) (ps : Array (TSyntax `langDefTermParam)) :
    MacroM (Array Term) := do
  let (ns,args) := (← ps.mapM (field vars)).unzip
  unless ns.toList.Nodup do Macro.throwError "duplicate term parameter"
  return args

private def termDecl (tree : TSyntax `moduleTermRow) : MacroM Term := do
  let (label,vars,params,items,ty) ← match tree with
    | `(moduleTermRow| $x:ident [$vs:ident,*] . $ps:langDefTermParam,*
         |- $is:langDefSyntaxAtom* : $r:langDefTypeExpr ;) => do
      let ns ← namesOf vs.getElems
      pure (word x, ns, ps.getElems, is, ← sort ns r)
    | `(moduleTermRow| $x:str [$vs:ident,*] . $ps:langDefTermParam,*
         |- $is:langDefSyntaxAtom* : $r:langDefTypeExpr ;) => do
      let ns ← namesOf vs.getElems
      pure (quote x.getString, ns, ps.getElems, is, ← sort ns r)
    | `(moduleTermRow| $x:ident . $ps:langDefTermParam,*
         |- $is:langDefSyntaxAtom* : $c:ident ( $args:langDefTypeExpr,* ) ;) => do
      pure (word x, [], ps.getElems, is, ← applyHead [] c (← args.getElems.mapM (sort [])))
    | `(moduleTermRow| $x:str . $ps:langDefTermParam,*
         |- $is:langDefSyntaxAtom* : $c:ident ( $args:langDefTypeExpr,* ) ;) => do
      pure (quote x.getString, [], ps.getElems, is, ← applyHead [] c (← args.getElems.mapM (sort [])))
    | `(moduleTermRow| $decl:langDefTermDecl) =>
      match decl with
      | `(langDefTermDecl| $x:ident . $ps:langDefTermParam,* |- $is:langDefSyntaxAtom* : $r:ident ;) =>
        pure (word x, [], ps.getElems, is, ← applyHead [] r #[])
      | `(langDefTermDecl| $x:str . $ps:langDefTermParam,* |- $is:langDefSyntaxAtom* : $r:ident ;) =>
        pure (quote x.getString, [], ps.getElems, is, ← applyHead [] r #[])
      | `(langDefTermDecl| $x:ident . $ps:langDefTermParam,* |- $is:langDefSyntaxAtom* : $r:ident
           ![ $words:ident,* ] ;) => do
        unless words.getElems.toList.map spelling == ["bare"] do
          Macro.throwErrorAt decl "expected a bare collection declaration"
        pure (word x, [], ps.getElems, is, ← applyHead [] r #[])
      | `(langDefTermDecl| $x:str . $ps:langDefTermParam,* |- $is:langDefSyntaxAtom* : $r:ident
           ![ $words:ident,* ] ;) => do
        unless words.getElems.toList.map spelling == ["bare"] do
          Macro.throwErrorAt decl "expected a bare collection declaration"
        pure (quote x.getString, [], ps.getElems, is, ← applyHead [] r #[])
      | _ => Macro.throwErrorAt decl "expected a constructor signature"
    | _ => Macro.throwErrorAt tree "expected a constructor"
  let args ← fields vars params
  let notationItems := (← items.mapM expandSyntaxAtom).flatten
  `(ParametricDeclarations.Written.mk $(quote vars) (by decide)
      (Constructor.mk (Mettapedia.OSLF.MeTTaIL.Syntax.Pattern.literalHead $label) [$args,*] $ty [$notationItems,*]))

private def context (vars : List String) (xs : Array (TSyntax `langDefTypeBinding)) : MacroM Term := do
  let mut ns := []
  let mut ctx := #[]
  for x in xs do
    let `(langDefTypeBinding| $id:ident : $ty:langDefTypeExpr) := x
      | Macro.throwErrorAt x "expected a typed variable"
    if spelling id ∈ ns then Macro.throwErrorAt id "duplicate term variable"
    ns := spelling id :: ns
    ctx := ctx.push (← `(($(word id), $(← sort vars ty))))
  `([$ctx,*])

private def query (id : Term) (xs : Array (TSyntax `langDefPattern)) : MacroM Term := do
  let args ← xs.mapM pattern
  `(ParametricDecode.Hypothesis.call (Judgments.Call.mk $id [$args,*]))

private partial def premise (vars : List String) : TSyntax `langDefPremise → MacroM Term
  | `(langDefPremise| $x:ident # $p:langDefPattern) => do
    `(ParametricDecode.Hypothesis.absent $(word x) $(← pattern p))
  | `(langDefPremise| $l:langDefPattern ~> $r:langDefPattern) => do
    `(ParametricDecode.Hypothesis.proving (.holds .step) [] none $(← pattern l) $(← pattern r))
  | `(langDefPremise| $l:langDefPattern ~>* $r:langDefPattern) => do
    `(ParametricDecode.Hypothesis.proving .path [] none $(← pattern l) $(← pattern r))
  | `(langDefPremise| $j:ident ( $args:langDefPattern,* )) => query (word j) args.getElems
  | `(langDefPremise| $j:str ( $args:langDefPattern,* )) => query (quote j.getString) args.getElems
  | `(langDefPremise| forAll($c:ident, $x:ident, $p:langDefPremise)) => do
    `(ParametricDecode.Hypothesis.each $(word c) $(word x) $(← premise vars p))
  | `(langDefPremise| scopedStep([$bs:langDefTypeExpr,*], $s:langDefTypeExpr,
      $l:langDefPattern, $r:langDefPattern)) => do
    let tys ← bs.getElems.mapM (sort vars)
    let t ← sort vars s
    `(ParametricDecode.Hypothesis.proving (.holds .step) [$tys,*] (some ($t,$t))
      $(← pattern l) $(← pattern r))
  | `(langDefPremise| scopedPath([$bs:langDefTypeExpr,*], $s:langDefTypeExpr,
      $l:langDefPattern, $r:langDefPattern)) => path bs.getElems s s l r
  | `(langDefPremise| scopedPath([$bs:langDefTypeExpr,*], [$a:langDefTypeExpr,$b:langDefTypeExpr],
      $l:langDefPattern, $r:langDefPattern)) => path bs.getElems a b l r
  | other => Macro.throwErrorAt other "expected a rule premise"
where
  path (bs : Array (TSyntax `langDefTypeExpr)) (a b : TSyntax `langDefTypeExpr)
      (l r : TSyntax `langDefPattern) : MacroM Term := do
    let tys ← bs.mapM (sort vars)
    `(ParametricDecode.Hypothesis.proving .path [$tys,*] (some ($(← sort vars a),$(← sort vars b)))
      $(← pattern l) $(← pattern r))

private def judgmentTerm (item : TSyntax `judgmentDecl) : MacroM Term := do
  let (j,ns,ins,outs,obs) ← match item with
    | `(judgmentDecl| $j:ident [$vs:ident,*] ($xs:langDefTypeExpr,*) ;) =>
      pure (j,vs.getElems,xs.getElems,#[],← `(Judgments.Observation.ordinary))
    | `(judgmentDecl| $j:ident [$vs:ident,*] ($xs:langDefTypeExpr,*) -> ($ys:langDefTypeExpr,*) ;) =>
      pure (j,vs.getElems,xs.getElems,ys.getElems,← `(Judgments.Observation.ordinary))
    | `(judgmentDecl| $j:ident [$vs:ident,*] ($xs:langDefTypeExpr,*) ~> ($ys:langDefTypeExpr,*) ;) =>
      pure (j,vs.getElems,xs.getElems,ys.getElems,← `(Judgments.Observation.step))
    | `(judgmentDecl| $j:ident [$vs:ident,*] ($xs:langDefTypeExpr,*) ~>* ($ys:langDefTypeExpr,*) ;) =>
      pure (j,vs.getElems,xs.getElems,ys.getElems,← `(Judgments.Observation.path))
    | `(judgmentDecl| $j:ident [$vs:ident,*] ($xs:langDefTypeExpr,*) == ($ys:langDefTypeExpr,*) ;) =>
      pure (j,vs.getElems,xs.getElems,ys.getElems,← `(Judgments.Observation.equation))
    | `(judgmentDecl| $j:ident ($xs:langDefTypeExpr,*) ;) =>
      pure (j,#[],xs.getElems,#[],← `(Judgments.Observation.ordinary))
    | `(judgmentDecl| $j:ident ($xs:langDefTypeExpr,*) -> ($ys:langDefTypeExpr,*) ;) =>
      pure (j,#[],xs.getElems,ys.getElems,← `(Judgments.Observation.ordinary))
    | `(judgmentDecl| $j:ident ($xs:langDefTypeExpr,*) ~> ($ys:langDefTypeExpr,*) ;) =>
      pure (j,#[],xs.getElems,ys.getElems,← `(Judgments.Observation.step))
    | `(judgmentDecl| $j:ident ($xs:langDefTypeExpr,*) ~>* ($ys:langDefTypeExpr,*) ;) =>
      pure (j,#[],xs.getElems,ys.getElems,← `(Judgments.Observation.path))
    | `(judgmentDecl| $j:ident ($xs:langDefTypeExpr,*) == ($ys:langDefTypeExpr,*) ;) =>
      pure (j,#[],xs.getElems,ys.getElems,← `(Judgments.Observation.equation))
    | other => Macro.throwErrorAt other "expected a judgment signature"
  let vars ← namesOf ns
  let inputs ← ins.mapM (sort vars)
  let outputs ← outs.mapM (sort vars)
  `(ParametricDeclarations.Written.mk $(quote vars) (by decide)
     (ParametricDecode.Judgment.mk (Relation.mk $(word j)
        (ParametricDecode.judgment.slots 0 [$inputs,*])
        (ParametricDecode.judgment.slots $(quote inputs.size) [$outputs,*])) $obs))

private partial def assumption (forms : Judgments.Notation.Table String) (vars : List String) : TSyntax `judgmentPremise → MacroM Term
  | `(judgmentPremise| $j:judgmentCall) => do
    `(ParametricDecode.Hypothesis.call $(← callTerm forms j))
  | `(judgmentPremise| not $j:deniedJudgment) => do
    `(ParametricDecode.Hypothesis.call $(← denialTerm forms j))
  | `(judgmentPremise| $kw:ident $x:ident : $ty:langDefTypeExpr $assumeKw:ident $j:judgmentCall in { $body:judgmentPremise,* }) => do
    let long ← `(judgmentPremise| $kw:ident $x:ident : $ty:langDefTypeExpr in {
      $assumeKw:ident $j:judgmentCall in { $body:judgmentPremise,* } })
    assumption forms vars long
  | `(judgmentPremise| $kw:ident $x:ident : $ty:langDefTypeExpr in { $body:judgmentPremise,* }) => do
    unless spelling kw = "fresh" do Macro.throwErrorAt kw "expected fresh"
    let ps ← body.getElems.mapM (assumption forms vars)
    `(ParametricDecode.Hypothesis.fresh $(word x) $(← sort vars ty) [$ps,*])
  | `(judgmentPremise| $kw:ident $j:judgmentCall in { $body:judgmentPremise,* }) => do
    unless spelling kw = "with" do Macro.throwErrorAt kw "expected with"
    let ps ← body.getElems.mapM (assumption forms vars)
    `(ParametricDecode.Hypothesis.assuming $(← callTerm forms j) [$ps,*])
  | `(judgmentPremise| [$a:langDefTypeExpr] $l:langDefPattern == $r:langDefPattern) => do
    claim (← `(Judgments.Claim.holds .equation)) a a l r
  | `(judgmentPremise| [$a:langDefTypeExpr] $l:langDefPattern /= $r:langDefPattern) => do
    claim (← `(Judgments.Claim.apart)) a a l r
  | `(judgmentPremise| [$a:langDefTypeExpr $[, $b:langDefTypeExpr]?] $l:langDefPattern ~> $r:langDefPattern) => do
    claim (← `(Judgments.Claim.holds .step)) a (b.getD a) l r
  | `(judgmentPremise| [$a:langDefTypeExpr $[, $b:langDefTypeExpr]?] $l:langDefPattern ~>* $r:langDefPattern) => do
    claim (← `(Judgments.Claim.path)) a (b.getD a) l r
  | other => Macro.throwErrorAt other "expected a hypothetical premise"
where
  claim (mode : Term) (a b : TSyntax `langDefTypeExpr) (l r : TSyntax `langDefPattern) : MacroM Term := do
    `(ParametricDecode.Hypothesis.proving $mode [] (some ($(← sort vars a),$(← sort vars b)))
        $(← pattern l) $(← pattern r))

abbrev Marks := ParametricDecode.Applications (TSyntax `langDefTypeExpr)

/-- Read the operation arguments in the same order as the object terms.
For substitution the body comes first, independent of concrete notation. -/
private partial def operations (tree : Syntax) : StateT Marks MacroM Syntax := do
  let stx := unwrapChoiceSyntax tree
  let pat : TSyntax `langDefPattern := ⟨stx⟩
  match pat with
  | `(langDefPattern| $h:str [$ts:langDefTypeExpr,*] ($args:langDefPattern,*)) =>
    modify (·.add h.getString (some ts.getElems.toList))
    let fields ← args.getElems.mapM fun x => do
      return (⟨← operations x.raw⟩ : TSyntax `langDefPattern)
    let out ← (`(langDefPattern| $h:str ($fields:langDefPattern,*)) : MacroM _)
    return out.raw
  | `(langDefPattern| [$v:langDefPattern / # $i:num] $b:langDefPattern) =>
    let body : TSyntax `langDefPattern := ⟨← operations b.raw⟩
    let value : TSyntax `langDefPattern := ⟨← operations v.raw⟩
    let out ← (`(langDefPattern| [$value:langDefPattern / # $i:num] $body:langDefPattern) : MacroM _)
    return out.raw
  | _ =>
    match pat with
    | `(langDefPattern| $h:str ($_:langDefPattern,*)) | `(langDefPattern| $h:str) =>
      modify (·.add h.getString none)
    | `(langDefPattern| $h:ident ($_:langDefPattern,*)) | `(langDefPattern| $h:ident $_*) =>
      modify (·.add (spelling h) none)
    | `(langDefPattern| $n:num) => modify (·.add (toString n.getNat) none)
    | `(langDefPattern| - $n:num) => modify (·.add s!"-{n.getNat}" none)
    | _ => pure ()
    match stx with
    | .node info kind args => return .node info kind (← args.mapM operations)
    | _ => return stx

private partial def explicitUse (s : Syntax) : Bool :=
  s.isOfKind ``explicitApplication || s.getArgs.any explicitUse

private def prepared {k : SyntaxNodeKind} (src : TSyntax k) : MacroM (TSyntax k × Marks) := do
  if !explicitUse src.raw then return (src,{})
  let (s,m) ← (operations src.raw).run {}
  return (⟨s⟩,m)

private def instances (ns : List String) (m : Marks) : MacroM Term := do
  let args ← m.written.reverse.toArray.mapM fun i => do
    let ts ← i.arguments.toArray.mapM (sort ns)
    `(ParametricDecode.InstanceAt.mk (Mettapedia.OSLF.MeTTaIL.Syntax.Pattern.literalHead $(quote i.head)) $(quote i.occurrence) [$ts,*])
  `([$args,*])

/-- A written application consumes a declared arrow. It cannot be
read as the implicit opening of a body that happens to lie under a
higher-order constructor field. -/
private partial def checkApplications (bodies : List String) (tree : Syntax) : MacroM Unit := do
  let node := unwrapChoiceSyntax tree
  let pattern : TSyntax `langDefPattern := ⟨node⟩
  match pattern with
  | `(langDefPattern| ? $x:ident [$args:langDefPattern,*]) =>
    if spelling x ∈ bodies && !args.getElems.isEmpty then
      Macro.throwErrorAt x s!"{spelling x} requires an arrow sort for explicit application"
    args.getElems.forM fun p => checkApplications bodies p.raw
  | `(langDefPattern| ^ $x:ident . $p:langDefPattern)
  | `(langDefPattern| ^ $x:ident .( $p:langDefPattern ))
  | `(langDefPattern| ^ $x:ident . ($p:langDefPattern)) =>
    checkApplications (bodies.erase (spelling x)) p.raw
  | `(langDefPattern| ^[$xs:ident,*] . $p:langDefPattern) =>
    checkApplications (xs.getElems.foldl (fun bs x => bs.erase (spelling x)) bodies) p.raw
  | _ =>
    let premise : TSyntax `langDefPremise := ⟨node⟩
    match premise with
    | `(langDefPremise| forAll($_:ident, $x:ident, $p:langDefPremise)) =>
      checkApplications (bodies.erase (spelling x)) p.raw
    | _ =>
      let guard : TSyntax `judgmentPremise := ⟨node⟩
      match guard with
      | `(judgmentPremise| $_:ident $x:ident : $_:langDefTypeExpr $_:ident $j:judgmentCall in { $ps:judgmentPremise,* }) => do
        let inside := bodies.erase (spelling x)
        checkApplications inside j.raw
        ps.getElems.forM fun p => checkApplications inside p.raw
      | `(judgmentPremise| $_:ident $x:ident : $_:langDefTypeExpr in { $ps:judgmentPremise,* }) =>
        ps.getElems.forM fun p => checkApplications (bodies.erase (spelling x)) p.raw
      | _ => node.getArgs.forM (checkApplications bodies)

private def bodyNames (ctx : Term) : List String :=
  match ctx with
  | `([$pairs,*]) =>
      pairs.getElems.toList.filterMap fun p =>
        match p with
        | `(($_:str,SortExpr.arrow $_ $_)) => none
        | `(($nm:str, $_)) => some nm.getString
        | _ => none
  | _ => []

private def conditional (marks : Marks) (label : Term) (vs : Array Ident) (ctx : Array (TSyntax `langDefTypeBinding))
    (ps : Array (TSyntax `langDefPremise)) (kind : Term)
    (l r : TSyntax `langDefPattern) : MacroM Term := do
  let ns ← namesOf vs
  let args ← context ns ctx
  let bodies := bodyNames args
  ps.forM fun p => checkApplications bodies p.raw
  checkApplications bodies l.raw
  checkApplications bodies r.raw
  let tests ← ps.mapM (premise ns)
  let goal ← `($kind $(← pattern l) $(← pattern r))
  `(ParametricDeclarations.Written.mk $(quote ns) (by decide)
    (ParametricDecode.Rule.mk $label $args [$tests,*] $goal $(← instances ns marks) none []))

/-- The ordinary productions admit two parses of an empty context, as
type bindings or premises. They denote the same empty pair of lists. -/
private def ordinaryRule (marks : Marks) (kind : Term) (item : Syntax) : MacroM Term := do
  let fields := (unwrapChoiceSyntax item).getArgs
  let n := fields.size
  unless n = 8 || n = 10 do Macro.throwErrorAt item "expected a rule under a context"
  let ctx := (sepSyntaxToList fields[2]!).toArray.map (fun x => (⟨x⟩ : TSyntax `langDefTypeBinding))
  let ps := if n = 8 then #[] else
    (sepSyntaxToList fields[4]!).toArray.map (fun x => (⟨x⟩ : TSyntax `langDefPremise))
  conditional marks (quote (rowLabel fields[0]!)) #[] ctx ps kind ⟨fields[n-4]!⟩ ⟨fields[n-2]!⟩

private def rewriteTerm (tree : TSyntax `moduleRewrite) : MacroM Term := do
  let (tree,marks) ← prepared tree
  let kind ← `(ParametricDecode.Goal.rewriting)
  match tree with
  | `(moduleRewrite| $id:ident [$vs:ident,*] . $ctx:langDefTypeBinding,* $[| $ps:langDefPremise,*]?
        |- $l:langDefPattern ~> $r:langDefPattern ;) =>
    conditional marks (word id) vs.getElems ctx.getElems (ps.map (·.getElems) |>.getD #[]) kind l r
  | `(moduleRewrite| $id:str [$vs:ident,*] . $ctx:langDefTypeBinding,* $[| $ps:langDefPremise,*]?
        |- $l:langDefPattern ~> $r:langDefPattern ;) =>
    conditional marks (quote id.getString) vs.getElems ctx.getElems (ps.map (·.getElems) |>.getD #[]) kind l r
  | `(moduleRewrite| $id:ident : $l:langDefPattern ~> $r:langDefPattern ;) =>
    conditional marks (word id) #[] #[] #[] kind l r
  | `(moduleRewrite| $id:ident : if $ps:langDefPremise,* then $l:langDefPattern ~> $r:langDefPattern ;) =>
    conditional marks (word id) #[] #[] ps.getElems kind l r
  | `(moduleRewrite| $id:ident : let $a:langDefPattern ~> $b:langDefPattern in
      $l:langDefPattern ~> $r:langDefPattern ;) =>
    let p ← `(langDefPremise| $a:langDefPattern ~> $b:langDefPattern)
    conditional marks (word id) #[] #[] #[p] kind l r
  | `(moduleRewrite| $item:langDefRewriteDecl) => ordinaryRule marks kind item
  | _ => Macro.throwErrorAt tree "expected a rewrite"

private def equation (tree : TSyntax `moduleEquation) : MacroM Term := do
  let (tree,marks) ← prepared tree
  let kind ← `(ParametricDecode.Goal.equation)
  match tree with
  | `(moduleEquation| $id:ident [$vs:ident,*] . $ctx:langDefTypeBinding,* $[| $ps:langDefPremise,*]?
        |- $l:langDefPattern = $r:langDefPattern ;) =>
    conditional marks (word id) vs.getElems ctx.getElems (ps.map (·.getElems) |>.getD #[]) kind l r
  | `(moduleEquation| $id:str [$vs:ident,*] . $ctx:langDefTypeBinding,* $[| $ps:langDefPremise,*]?
        |- $l:langDefPattern = $r:langDefPattern ;) =>
    conditional marks (quote id.getString) vs.getElems ctx.getElems (ps.map (·.getElems) |>.getD #[]) kind l r
  | `(moduleEquation| $item:langDefEquationDecl) => ordinaryRule marks kind item
  | _ => Macro.throwErrorAt tree "expected an equation"

private def inference (forms : Judgments.Notation.Table String) (tree : TSyntax `judgmentInference) : MacroM Term := do
  let (tree,marks) ← prepared tree
  let (label,vs,ctx,ps,j) ← match tree with
    | `(judgmentInference| $id:ident [$vs:ident,*] . $ctx:langDefTypeBinding,* $[| $ps:judgmentPremise,*]?
         |- $j:judgmentCall ;) =>
      pure (id,vs.getElems,ctx.getElems,ps.map (·.getElems) |>.getD #[],j)
    | `(judgmentInference| $id:ident . $ctx:langDefTypeBinding,* $[| $ps:judgmentPremise,*]?
         |- $j:judgmentCall ;) =>
      pure (id,#[],ctx.getElems,ps.map (·.getElems) |>.getD #[],j)
    | _ => Macro.throwErrorAt tree "expected an inference"
  let ns ← namesOf vs
  let args ← context ns ctx
  let bodies := bodyNames args
  ps.forM fun p => checkApplications bodies p.raw
  checkApplications bodies j.raw
  let tests ← ps.mapM (assumption forms ns)
  `(ParametricDeclarations.Written.mk $(quote ns) (by decide)
    (ParametricDecode.Rule.mk $(word label) $args [$tests,*]
      (ParametricDecode.Goal.judgment $(← callTerm forms j)) $(← instances ns marks) none []))

/-- Keep each lexical block intact. Large lists are elaborated in
parts, using the ordinary command's naming and order. -/
private partial def ordered (ty : Term) (entries : Array Term) (inside := false) :
    Commands.Expand Term := do
  if entries.size ≤ Commands.rowsPerPart / 4 then
    let s ← get
    if !inside || !s.split then return ← `([$entries,*])
    let part ← `(([$entries,*] : List $ty))
    set {s with parts := s.parts.push part}
    return mkIdent (Commands.partName s.base s.parts.size)
  let m := entries.size / 2
  `($(← ordered ty (entries.extract 0 m) true) ++ $(← ordered ty (entries.extract m entries.size) true))

private def sectionTerm : TSyntax `moduleBlock → Commands.Expand Term
  | `(moduleBlock| Types { $xs:moduleSortRow* }) => do
    let (ns,sorts) := (← (xs.mapM sortRow : MacroM _)).unzip
    unless ns.toList.Nodup do Macro.throwError "duplicate sort declaration"
    `(ParametricDeclarations.Section.types $(← ordered (← `(ParametricDecode.Family)) sorts))
  | `(moduleBlock| Exports { $rows:moduleExport* }) => do
    let fields ← (rows.mapM Commands.exportSyntax : MacroM _)
    `(ParametricDeclarations.Section.exports [$fields,*])
  | `(moduleBlock| Replacements { $rows:moduleReplacement* }) => do
    let fields ← (rows.mapM replacementRow : MacroM _)
    `(ParametricDeclarations.Section.replacements [$fields,*])
  | `(moduleBlock| Terms { $xs:moduleTermRow* }) => do
    let ty ← `(ParametricDeclarations.Written Constructor)
    let marked := xs.toList.filterMap fun x => match x with
      | `(moduleTermRow| $decl:langDefTermDecl) => declaredBareLabel decl
      | _ => none
    let mut tokens : Array Term := #[]
    let mut lines : Array Term := #[]
    let mut ctors : Array Term := #[]
    for x in xs do
      if let some line := priorities? x then
        lines := lines.push (← (line : MacroM _))
        continue
      match x with
      | `(moduleTermRow| token $c:ident $items:moduleRegexItem* ;) =>
        let regex ← (items.mapM regexTerm : MacroM _)
        tokens := tokens.push (← `(($(word c),[$regex,*])))
      | _ => ctors := ctors.push (← (termDecl x : MacroM _))
    `(ParametricDeclarations.Section.terms $(← ordered ty ctors) $(quote marked) [$tokens,*] [$lines,*])
  | `(moduleBlock| Judgments { $xs:judgmentDecl* }) => do
    let ty ← `(ParametricDeclarations.Written ParametricDecode.Judgment)
    `(ParametricDeclarations.Section.judgments $(← ordered ty (← (xs.mapM judgmentTerm : MacroM _))))
  | `(moduleBlock| Equations { $xs:moduleEquation* }) => do
    let ty ← `(ParametricDeclarations.Written ParametricDecode.Rule)
    `(ParametricDeclarations.Section.equations $(← ordered ty (← (xs.mapM equation : MacroM _))))
  | `(moduleBlock| Rewrites { $xs:moduleRewrite* }) => do
    let ty ← `(ParametricDeclarations.Written ParametricDecode.Rule)
    `(ParametricDeclarations.Section.rewrites $(← ordered ty (← (xs.mapM rewriteTerm : MacroM _))))
  | `(moduleBlock| Inferences { $xs:judgmentInference* }) => do
    let ty ← `(ParametricDeclarations.Written ParametricDecode.Rule)
    `(ParametricDeclarations.Section.inferences $(← ordered ty (← (inferenceTerms inference xs : MacroM _))))
  | b => Macro.throwErrorAt b "expected a declaration block"

/-- The declarations of an isolated signature. Replacements need the
parent fields available in the theory application. -/
def signatureTerm (blocks : Array (TSyntax `moduleBlock)) : MacroM Term := do
  for block in blocks do
    match block with
    | `(moduleBlock| Replacements { $_:moduleReplacement* }) =>
      Macro.throwErrorAt block "a replacement needs the parent constructor declarations"
    | _ => pure ()
  let sections ← (blocks.mapM sectionTerm).run' {base := .anonymous,split := false,owner := ""}
  `(ParametricDeclarations.collect [$sections,*])

private def path (id : Ident) : Path :=
  id.getId.components.map (·.toString (escape := false))

local instance : Inhabited ModuleSource.Expr := ⟨.extend none []⟩

private partial def base : TSyntax `moduleExpr → MacroM ModuleSource.Expr
  | `(moduleExpr| $x:ident) =>
    return if x.getId == `Empty then .extend none [] else .ref (spelling x)
  | `(moduleExpr| $t:ident ($args:moduleExpr,*)) => do
    return .apply (path t) (← args.getElems.toList.mapM base)
  | `(moduleExpr| ($t:moduleExpr)) | `(moduleExpr| { $t:moduleExpr }) => base t
  | `(moduleExpr| $l:moduleExpr \/ $r:moduleExpr) => do return .join (← base l) (← base r)
  | `(moduleExpr| let $x:ident = $v:moduleExpr in $e:moduleExpr) => do
    return .letIn (spelling x) (← base v) (← base e)
  | other => Macro.throwErrorAt other "expected a theory expression"

private def splitTheory (t : TSyntax `moduleTheory) :
    MacroM (ModuleSource.Theory × List (TSyntax `moduleBlock)) := do
  let `(moduleTheory| Theory $n:ident ($ps:moduleParam,*) { $e:moduleExpr }) := t
    | Macro.throwErrorAt t "expected a theory"
  let params ← ps.getElems.toList.mapM fun p => do
    let `(moduleParam| $x:ident : $k:ident) := p | Macro.throwErrorAt p "expected a parameter"
    return Param.mk (spelling x) (path k)
  let (spine,bs) ← match e with
    | `(moduleExpr| $b:moduleExpr $blocks:moduleBlock*) => pure (← base b,blocks.toList)
    | `(moduleExpr| $blocks:moduleBlock*) => pure (ModuleSource.Expr.extend none [],blocks.toList)
    | _ => pure (← base e,[])
  return (ModuleSource.Theory.mk (spelling n) params spine,bs)

/-- Resolve the same nominal applications, joins and shared parameters
as the grammar reader. The declarations remain syntax until their imports
have supplied the sort environment. -/
private def selected (file : TSyntax `moduleFile) :
    MacroM (Ident × ParametricAssembly.Source (TSyntax `moduleBlock) ×
      ParametricAssembly.Entry (TSyntax `moduleBlock)) := do
  let `(moduleFile| $imports:moduleImport* Module $m:ident {
      $ts:moduleTheory* $_:moduleStrategy* $entry:moduleEntry }) := file
    | Macro.throwErrorAt file "expected a typed module with its selected entry"
  let deps ← imports.toList.mapM fun i => do
    let `(moduleImport| import $f:str as $q:ident) := i | Macro.throwErrorAt i "expected an import"
    return Import.mk f.getString (spelling q)
  let rows ← ts.toList.mapM splitTheory
  let `(moduleEntry| theory $target:ident ( $args:moduleExpr,* )) := entry
    | Macro.throwErrorAt entry "expected an entry"
  let request := (path target,← args.getElems.toList.mapM base)
  let src := ModuleSource.Module.mk deps (spelling m) (rows.map Prod.fst) (some request)
  let full := ParametricAssembly.Source.mk src (rows.map (fun p => (p.1.name,p.2)))
  let (path,p) ← match ParametricAssembly.applications src with
    | .error msg => Macro.throwErrorAt file msg
    | .ok pair => pure pair
  let chosen := full.restrict p
  match p.parts.mapM chosen.component with
  | .error msg => Macro.throwErrorAt file msg
  | .ok nodes => return (m,chosen,⟨path,nodes,p.checks⟩)

private def dependency (f : String) : CommandElabM Term := do
  let supplier ← Commands.importedModule f
  let view := supplier ++ `typedEntry
  let dep ← if (← getEnv).contains view then
    `(Except.map ParametricAssembly.Dependency.typed $(mkCIdent view))
  else
    `(Except.ok (ParametricAssembly.Dependency.ordinary $(mkCIdent (supplier ++ `module))
      $(mkCIdent (supplier ++ `library))))
  `(($(quote f),$dep))

private partial def expression : ModuleSource.Expr → MacroM Term
  | .ref n => `(ModuleSource.Expr.ref $(quote n))
  | .extend none [] => `(ModuleSource.Expr.extend none [])
  | .apply f xs => do
    let args ← xs.toArray.mapM expression
    `(ModuleSource.Expr.apply $(quote f) [$args,*])
  | .join p q => do `(ModuleSource.Expr.join $(← expression p) $(← expression q))
  | .letIn x v e => do `(ModuleSource.Expr.letIn $(quote x) $(← expression v) $(← expression e))
  | .extend .. => Macro.throwError "a nested declaration block needs a theory"

private def sourceTerm (s : ParametricAssembly.Source (TSyntax `moduleBlock))
    (expand : TSyntax `moduleBlock → Commands.Expand Term := sectionTerm) : Commands.Expand Term := do
  let deps ← s.spine.imports.toArray.mapM fun i =>
    `(ModuleSource.Import.mk $(quote i.file) $(quote i.qualifier))
  let theories ← s.spine.theories.toArray.mapM fun t => do
    let ps ← t.params.toArray.mapM fun p =>
      `(ModuleSource.Param.mk $(quote p.name) $(quote p.theory))
    `(ModuleSource.Theory.mk $(quote t.name) [$ps,*] $(← expression t.body))
  let some (entry,arguments) := s.spine.entry | Macro.throwError "missing entry"
  let args ← (arguments.toArray.mapM expression : MacroM _)
  let blocks ← s.blocks.toArray.mapM fun (owner,bs) => do
    let sections ← bs.toArray.mapM expand
    `(($(quote owner),[$sections,*]))
  `(ParametricAssembly.Source.mk
     (ModuleSource.Module.mk [$deps,*] $(quote s.spine.name) [$theories,*]
       (some ($(quote entry),[$args,*]))) [$blocks,*])

private def projectSource (file : TSyntax `moduleFile) (split : Bool) :
    CommandElabM (Ident × Term × Term × Array Term) := do
  let (m,source,entry) ← liftMacroM (selected file)
  let mut inputs := #[]
  let mut seen := []
  for part in entry.inputs do
    if let .imported f _ := part then
      unless f ∈ seen do
        seen := f :: seen
        inputs := inputs.push (← dependency f)
  let (body,state) ← liftMacroM ((sourceTerm source).run {base := m.getId,split,owner := ""})
  return (m,body,← `([$inputs,*]),state.parts)

def project (file : TSyntax `moduleFile) : CommandElabM (Ident × Term × Term) := do
  let (m,src,lib,_) ← projectSource file false
  return (m,← `(ParametricDeclarations.selected $src (by decide +kernel)),lib)

/-- Syntactic productions identify the projection. No type-error fallback
or test of a file name participates in this choice. -/
partial def hasParameters (s : Syntax) : Bool :=
  [``familySort,``familyApp,``explicitApplication,``pathPremise,``localPath,``localPathBetween,
   ``polyTerm,``polyTermCore,``appliedTerm,``appliedTermCore,
   ``polyRewrite,``polyRewriteCore,``polyEquation,``polyEquationCore,``polyInputs,``polyOutputs,
   ``polyStep,``polyEquationJudgment,``polyInference].contains s.getKind ||
    s.getArgs.any hasParameters

/-- Whether a file declares judgments. Only this reading keeps them. -/
partial def hasJudgments (s : Syntax) : Bool :=
  (match s with
    | `(moduleBlock| Judgments { $_* }) | `(moduleBlock| Inferences { $_* }) => true
    | _ => false) || s.getArgs.any hasJudgments

def readSyntax (text source : String) : CommandElabM (TSyntax `moduleFile) := do
  activateScoped `Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
  activateScoped `Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
  Commands.readModuleSyntax text source

/-- Inspect the declaration syntax with unresolved imports. A file loader
can then locate each dependency relative to its own file. -/
unsafe def readSource (parsed : TSyntax `moduleFile) :
    CommandElabM ParametricDeclarations.Source := do
  let (_,source,_) ← liftMacroM (selected parsed)
  let data ← liftMacroM ((sourceTerm source).run' {base := .anonymous, split := false, owner := ""})
  Commands.withNestingOf parsed <| liftTermElabM do
    let ty := Lean.mkConst ``ParametricDeclarations.Source
    let term ← Elab.Term.elabTermEnsuringType data (some ty)
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    Meta.evalExpr ParametricDeclarations.Source ty (← instantiateMVars term)

private def indexedSection : TSyntax `moduleBlock → Commands.Expand Term
  | `(moduleBlock| Inductives { $xs:moduleInductiveFamily* }) => do
    let fields ← (xs.mapM inductiveFamily : MacroM _)
    `(Sum.inl [$fields,*])
  | block => do `(Sum.inr $(← sectionTerm block))

/-- Preserve the dependent families at their own block positions while
using the ordinary scheme reader for fields, binders and rules. -/
unsafe def readIndexed (parsed : TSyntax `moduleFile) :
    CommandElabM ParametricDeclarations.IndexedSource := do
  let (_,source,_) ← liftMacroM (selected parsed)
  let data ← liftMacroM ((sourceTerm source indexedSection).run'
    {base := .anonymous, split := false, owner := ""})
  Commands.withNestingOf parsed <| liftTermElabM do
    let ty := Lean.mkConst ``ParametricDeclarations.IndexedSource
    let term ← Elab.Term.elabTermEnsuringType data (some ty)
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    Meta.evalExpr ParametricDeclarations.IndexedSource ty (← instantiateMVars term)

/-- Inspection of the exact term that the file command would introduce. -/
unsafe def readText (text : String) (source : String := "<module>") :
    CommandElabM ParametricDecode.Context := do
  let parsed ← readSyntax text source
  let (_,data,library) ← project parsed
  let declaration ← `(ParametricDeclarations.read $library $data)
  Commands.withNestingOf parsed <| liftTermElabM do
    let ty := Lean.mkApp2 (Lean.mkConst ``Except [0,0]) (Lean.mkConst ``String)
      (Lean.mkConst ``ParametricAssembly.Export)
    let term ← Elab.Term.elabTermEnsuringType declaration (some ty)
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let decoded ← Meta.evalExpr (Except String ParametricAssembly.Export) ty (← instantiateMVars term)
    return (← ofExcept decoded).declarations

/-- An extension of an imported family may mention no parameters of its
own. Keep the supplying theory's sort language in that case as well. -/
private def importsFamilies (parsed : TSyntax `moduleFile) : CommandElabM Bool := do
  let `(moduleFile| $imports:moduleImport* Module $_:ident {
      $_:moduleTheory* $_:moduleStrategy* $[$_:moduleEntry]? }) := parsed
    | throwUnsupportedSyntax
  for i in imports do
    let `(moduleImport| import $f:str as $_:ident) := i | throwUnsupportedSyntax
    let supplier ← Commands.importedModule f.getString
    if (← getEnv).contains (supplier ++ `typedEntry) then return true
  return false

/-- Extend the ordinary `#module_file` command, using its parser and
its existing expansion for ordinary modules. -/
@[command_elab Commands.moduleFileCommand]
def elabFile : CommandElab := fun stx => do
  let `(#module_file $file:str) := stx | throwUnsupportedSyntax
  let path := ((System.FilePath.mk (← getFileName)).parent.getD ".") / file.getString
  let parsed ← readSyntax (← IO.FS.readFile path) path.toString
  if hasParameters parsed || hasJudgments parsed || (← importsFamilies parsed) then
    let (m,body,library,parts) ← projectSource parsed true
    let src := mkIdent (m.getId ++ `source)
    let id := mkIdent (m.getId ++ `module)
    Commands.withNestingOf parsed do
      for (part,i) in parts.toList.zipIdx do
        let `(($value : List $ty)) := part | throwError "expected a typed declaration list"
        elabCommand (← `(def $(mkIdent (Commands.partName m.getId i)) : List $ty := $value))
      elabCommand (← `(def $src : ParametricDeclarations.Source := $body))
    elabCommand (← `(def $id : ParametricAssembly.Entry ParametricDeclarations.Batch :=
       ParametricDeclarations.selected $src (by decide +kernel)))
    Commands.elabStrategies m.getId parsed
    let view := mkIdent (m.getId ++ `typedEntry)
    let language := mkIdent (m.getId ++ `language)
    elabCommand (← `(def $view : Except String ParametricAssembly.Export :=
      ParametricDeclarations.read $library $id))
    elabCommand (← `(def $language : Except String ParametricDecode.Context :=
      Except.map ParametricAssembly.Export.declarations $view))
    let defined := (← getCurrNamespace) ++ m.getId
    let basename := (System.FilePath.mk file.getString).fileName.getD file.getString
    modifyEnv (Commands.moduleFiles.addEntry · (basename,defined))
  else
    Commands.elabModuleFile ((System.FilePath.mk file.getString).fileName.getD file.getString) parsed

end

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
