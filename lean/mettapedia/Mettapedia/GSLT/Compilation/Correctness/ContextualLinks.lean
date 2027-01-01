module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualIndexed
public import Mettapedia.GSLT.Compilation.Correctness.ContextualBlocks
public import Mettapedia.GSLT.Compilation.Correctness.ContextualFormation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.VariadicSelection

/-!
# Resolving ordinary module applications before opening their rules

Selected theories may take arguments across import boundaries. Resolve
their closures, exports, joins and replacements with the source
evaluator. Each resulting equation or rewrite keeps its issuing
instance and position. Only syntax understood by the ordinary decoder
can take this route. In particular a judgment or a formation block
cannot be discarded to obtain a grammar-only reading.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Links

open Mettapedia.GSLT.LanguageDef
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleSource
open LbnfDecode (Decode)
open MovementTelescopes (Site Selection Statement)
open DependentJudgments

def premise : Premise → ParametricDecode.Hypothesis TypeExpr
  | .relationQuery label args => .call ⟨label,args⟩
  | .congruence x y => .proving (.holds .step) [] none x y
  | .freshness c => .absent c.varName c.term
  | .scopedStep p => .proving (.holds .step) p.binders (some (p.resultType,p.resultType)) p.source p.target
  | .forAll xs x p => .each xs x (premise p)

theorem projection (h : Premise) : Ordinary.projection (premise h) = some h := by
  induction h with
  | forAll xs x p ih => simp [premise,Ordinary.projection,ih]
  | scopedStep p => cases p; simp [premise,Ordinary.projection]
  | _ => rfl

def site (n : Nat) (x : Item × Nat) : Decode (Option Site) := do
  let (eq,r) ← match x.1.body with
    | .equation e => pure (true, RewriteRule.mk e.name e.typeContext e.premises e.left e.right e.bindings)
    | .rewrite r => pure (false,r)
    | _ => return none
  let ready ← DeclaredApplications.prepare r
  let q := ready.rule
  let origin : MovementTelescopes.Origin := {
    imports := [], instanceIndex := x.1.origin.inst, owner := x.1.origin.name
    block := if eq then 0 else 1, position := x.2 }
  let m : Movements.Movement := ⟨x.1.origin.name,q.typeContext,q.premises.map premise,eq,q.left,q.right⟩
  return some ⟨origin,.movement (.ofSyntax m),n⟩

/-- The application still has each constructor label. A second
operator accepting the same collection kind does not change a
declared bare collection into an ordinary wrapped argument. -/
def writtenGrammar (name : String) (value : Value) : LanguageDef.Source :=
  let l := declareAlgebras (presentationGrammar name value) (binaryCollectionLabels value)
  {l with types := l.types ++ implicitSorts l}

def selected (path : ModuleSource.Path) (name : String) (value : Value) : Decode Selection := do
  let l := writtenGrammar name value
  let parts : List JudgmentTelescopes.Section :=
    [.objects (.types l.types),.objects (.terms l.terms value.declaredBare),.objects (.operations value.operations)]
  let sites := (← value.entries.zipIdx.mapM (site parts.length)).filterMap id
  if unique : (sites.map Site.origin).Nodup then return ⟨⟨parts,sites⟩,path,unique⟩
  else throw "duplicated occurrence after resolving applications"

def resolve (src : Selection) (advice : Motion.Advice) : Decode Selection := do
  let l := Ordinary.grammar src src.parts.length
  if !(Motion.collections src).isEmpty && l.terms.any (fun op => (CollectionViews.kind op).isSome) then
    return ← Formation.assembleSites src [] advice
  Ordinary.resolve (← Ordinary.enumerate src) advice

/-- Resolve all attached judgments at the same application as an
arity-changing constructor replacement. The ownership pass transports
arguments and judgment uses through each replacement, once. -/
def owned (library : JudgmentTelescopes.Library) (root : Atom) (pick : Option String)
    (target : ModuleSource.Path) (args : List Expr) (advice : Motion.Advice) :
    Decode Selection := do
  let source ← Movements.read root target args
  let lib ← library.mapM fun (key,file) => do
    let m ← ParametricAssembly.decompose file
    let some (entry,params) := m.spine.entry | throw "missing dependency entry"
    return (key,← Movements.read file entry params)
  let files : ModuleGrammar.Files ModuleGrammar.Movements.Authored := ⟨lib,source⟩
  let some chosen := ModuleGrammar.Entry.choose (ModuleGrammar.Movements.modules files) .nominal
    | throw "unavailable application of the object declarations"
  let family ← Owned.select lib source chosen.value
  let grammar := writtenGrammar chosen.name chosen.value
  let parts : List JudgmentTelescopes.Section :=
    [.objects (.types grammar.types),.objects (.terms grammar.terms chosen.value.declaredBare),
     .objects (.operations chosen.value.operations)]
  let after := MovementTelescopes.objects parts
  let mut declared : List JudgmentTelescopes.Header := []
  let mut sites : Array Site := #[]
  for item in family.items do
    let origin : MovementTelescopes.Origin := {
      imports := [], instanceIndex := item.origin.1, owner := item.body.owner
      block := item.origin.2, position := 0 }
    match item.body.current with
    | .movement m =>
      sites := sites.push ⟨origin,.movement (.ofSyntax m),after⟩
    | .judgments claims =>
      unless claims.formation.isEmpty do throw "a formation needs its annotated indices"
      for j in claims.declarations do
        let header ← JudgmentTelescopes.observed j.name j.observation []
          (← j.inputs.mapM (JudgmentTelescopes.ordinary "")) (← j.outputs.mapM (JudgmentTelescopes.ordinary ""))
        declared := header :: declared
      for (r,i) in claims.inferences.zipIdx do
        let fields ← r.context.mapM fun (x,t) => JudgmentTelescopes.ordinary x t
        let rule : JudgmentTelescopes.Rule := ⟨r.name,fields,r.premises,r.conclusion,none,[]⟩
        sites := sites.push ⟨{origin with position := i},.inference rule,after⟩
  let plan ← MovementTelescopes.selected root pick
  let selected ← MovementTelescopes.qualifiedSites library plan sites.toList
  let objects := JudgmentTelescopes.locate 0 (parts ++ [.judgments declared.reverse])
  if unique : (selected.map Site.origin).Nodup then
    resolve ⟨⟨objects,selected⟩,target,unique⟩ advice
  else throw "duplicated occurrence after applying a replacement"

def select (library : JudgmentTelescopes.Library) (root : Atom) (pick : Option String)
    (advice : Motion.Advice) : Decode Selection := do
  unless (library.map Prod.fst).Nodup do throw "duplicate dependency key"
  if let .ok v := Variadic.select library root pick [] then
    let indexed := (v.syntaxParts.flatMap Variadic.Part.names).any fun
      | .indexed _ => true
      | .fixed _ => false
    if indexed then
      let plan ← MovementTelescopes.selected root pick
      let sites ← MovementTelescopes.qualifiedSites library plan v.selection.sites
      if unique : (sites.map Site.origin).Nodup then
        return ← resolve ⟨⟨v.selection.parts,sites⟩,v.selection.target,unique⟩ advice
      throw "a variadic declaration position was repeated"
  if let .ok typed := Indexed.mixed library root pick then return typed
  let top ← ParametricAssembly.decompose root
  let (target,args) ← match pick,top.spine.entry,top.spine.theories with
    | some name,_,_ => pure ([name],[])
    | none,some entry,_ => pure entry
    | none,none,[t] => pure ([t.name],[])
    | _,_,_ => throw "a module with several theories needs an entry"
  let retained ← TheorySelection.retain root target args
  let m ← match LbnfDecode.decode retained with
    | .ok m => pure m
    | .error msg =>
      let .ok linked := owned library root pick target args advice | throw msg
      return linked
  let lib ← library.mapM fun (key,file) => do return (key,← LbnfDecode.decode file)
  -- Primitive interfaces can include rewrite rules. Static inclusion
  -- cannot establish these. Recheck the generic instance and every
  -- required positive row before admitting the supplying application.
  let checked := match applyTheory lib m target args .staticInclusion with
    | .error (.notInstance ..) => applyTheory lib m target args .positiveInclusion
    | result => result
  let (name,value) ← checked.mapError reprStr
  resolve (← selected target name value) advice

/-- Declarations requiring replacement resolution have the same direct
reading whenever all parameter profiles are unchanged. A change of
arity or a presentation row is interpreted at its original application. -/
def ordinary (library : JudgmentTelescopes.Library) (root : Atom) (pick : Option String)
    (src : Selection) (advice : Motion.Advice) : Decode Selection := do
  let src ← Ordinary.protect (← Blocks.prepare src)
  if src.parts.any (fun | .objects (.inductives _) => true | _ => false) then
    -- The supplied operations can belong to a sibling of the clauses
    -- that mention them. Recover their telescope from the whole join.
    if let .ok linked := Indexed.select library root pick {} then return linked
    if !(Motion.collections src).isEmpty then
      return ← resolve (← Indexed.collections src) advice
  if src.parts.any (fun | .objects (.presentation _) => true | _ => false) then
    return ← select library root pick advice
  if src.parts.any (fun | .objects (.exports _) => true | _ => false) &&
      (Ordinary.grammar src src.parts.length).terms.isEmpty then
    if let .ok linked := select library root pick advice then return linked
  match resolve src advice with
  | .ok s => pure s
  | .error msg =>
    let structural := src.parts.any fun
      | .objects (.presentation _) | .objects (.replacements _) | .objects (.exports _) => true
      | _ => false
    let missing := implicitSorts (Ordinary.grammar src src.parts.length)
    unless structural || !missing.isEmpty do throw msg
    let .ok s := select library root pick advice | throw msg
    pure s

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Links
