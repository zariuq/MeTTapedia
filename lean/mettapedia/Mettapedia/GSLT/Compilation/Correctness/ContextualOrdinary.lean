module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementPrograms
public import Mettapedia.GSLT.Compilation.Correctness.ContextualCaptures
public import Mettapedia.GSLT.Compilation.Correctness.DependentGrammar
public import Mettapedia.GSLT.Control.DeclaredFrames
public import Mettapedia.GSLT.Compilation.Correctness.MovementReading
public import Mettapedia.GSLT.LanguageDef.LanguageSortInference
public import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedBindingRead
public import Mettapedia.GSLT.LanguageDef.ModuleSource.DeclaredApplications

/-!
# Resolving implicit premises of ordinary movement declarations

A premise may ask a relation whose signature follows from its uses.
Derive the missing ports and clause variables together. Their sorts
are proposals for the dependent reader, never facts of the relation.
A literal may need the constructor of its surrounding carrier. Keep
the original scope and require a unique well-formed reading at each site.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual

open Mettapedia.GSLT.Control
open Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RewriteRule)

structure Port where
  head : String
  arity : Nat
  slot : Nat
  width : Nat
  deriving DecidableEq, Repr

/-- Only the single-premise, unrestricted congruence spelling grants
a port. Side conditions and explicit pattern restrictions stay rules. -/
def position (s : Site) : Option Port := do
  let .movement m := s.statement | none
  guard (!m.producesEquation && m.context.isEmpty)
  let [.proving (.holds .step) [] none x y] := m.premises | none
  let .apply head xs := m.left | none
  let r : RewriteRule := ⟨m.label,[],[.congruence x y],m.left,m.right,none⟩
  let i ← (List.range xs.length).find? fun j =>
    FrameSet.argumentRule r head xs.length j || FrameSet.portRule r head xs.length j
  let width ← match xs[i]? with
    | some (.fvar _) => some 0
    | some (.lambda ..) => some 1
    | some (.multiLambda k ..) => if k > 0 then some k else none
    | _ => none
  return ⟨head,xs.length,i,width⟩

namespace Ordinary

open Mettapedia.GSLT.LanguageDef
open Mettapedia.OSLF.MeTTaIL.Syntax
open ModuleSource
open MovementTelescopes (Site Statement Selection)
open LbnfDecode (Decode)
open DependentJudgments
open SchemaSortInference (Schema)

/-- The type projection discards the length of a proof. Its original
claim, scope and endpoints are retained in the actual clause. -/
def projection : ParametricDecode.Hypothesis TypeExpr → Option Premise
  | .call c => some (.relationQuery c.head c.args)
  | .each xs x p => return .forAll xs x (← projection p)
  | .absent x t => some (.freshness ⟨x,t⟩)
  | .proving _ [] none a b => some (.congruence a b)
  | .proving _ bs (some (s,t)) a b =>
    if s = t then some (.scopedStep ⟨bs,s,a,b⟩) else none
  | _ => none

def schema (m : Movements.Movement) : Schema :=
  ⟨m.context,m.premises.filterMap projection,m.left,m.right⟩

def candidates (l : LanguageDef) (m : Movements.Movement) : List TypeExpr :=
  if m.producesEquation then
    EquationSortInference.candidates l ⟨m.label,m.context,[],m.left,m.right,none⟩
  else SchemaSortInference.ruleCandidates l ⟨m.label,m.context,[],m.left,m.right,none⟩

def ordinary (s : Site) : Option Movements.Movement := do
  guard (position s).isNone
  let .movement m := s.statement | none
  m.ordinary?

/-- A position counts object blocks only. Restrict the available
constructors before resolving a literal introduced in that interval. -/
def grammar (src : Selection) (n : Nat) : LanguageDef :=
  let blocks := (src.parts.filterMap fun
    | .objects b => some b
    | _ => none).take n
  let types := blocks.flatMap (fun | .types ts => ts | _ => [])
  let terms := blocks.flatMap (fun | .terms fs _ => fs | _ => [])
  LanguageDef.mk (String.intercalate "." src.target) types terms [] []

def lexical (l : LanguageDef) (m : Movements.Movement) : Movements.Movement :=
  let names := (l.terms.filter (fun f => f.params.isEmpty)).map GrammarRule.label
  match Movements.resolve names (.movement m) with
  | .movement v =>
    let bodies := (Mettapedia.OSLF.MeTTaIL.CoreReduction.bodyNames v.context).filterMap fun x => do
      let k ← (Mettapedia.OSLF.MeTTaIL.CoreReduction.applicationDepths x v.left).min?
      guard (0 < k)
      return (x,k)
    let expanded := Mettapedia.OSLF.MeTTaIL.CoreReduction.slotDepths l 0 v.left ++ bodies
    let atRoot := fun p => CollectionLiteralKinds.rekind l none
      (Mettapedia.OSLF.MeTTaIL.CoreReduction.etaLong l expanded 0 p)
    {v with left := atRoot v.left, right := atRoot v.right}
  | _ => m

def header (d : LogicRelationDecl) : Decode JudgmentTelescopes.Header := do
  return {name := d.name, inputs := ← d.argTypes.mapM (JudgmentTelescopes.ordinary ""), outputs := [],
          externalRelation := true}

theorem header_ordinary (d : LogicRelationDecl) {h : JudgmentTelescopes.Header}
    (made : header d = .ok h) :
    h.name = d.name ∧ h.observation = .ordinary ∧ h.outputs = [] := by
  obtain ⟨_,_,eq⟩ := SortReadback.bind_ok made
  cases eq
  exact ⟨rfl,rfl,rfl⟩

open Mettapedia.OSLF.MeTTaIL.CoreReduction
  (Direction guardAnchors boundFreshness)

def direction (m : Movements.Movement) :=
  if m.producesEquation then Direction.equation else .rewrite

def asRule (m : Movements.Movement) : RewriteRule :=
  ⟨m.label,m.context,(schema m).premises,m.left,m.right,none⟩

/-- The type projection cannot express local assumptions or fresh names.
Inspect the original premise tree, masking names bound inside it. -/
def scopeConflicts (anchors : Mettapedia.OSLF.MeTTaIL.CoreReduction.Anchors) :
    ParametricDecode.Hypothesis TypeExpr → List String
  | .absent x t => (Mettapedia.OSLF.MeTTaIL.CoreReduction.conflict anchors (.freshness ⟨x,t⟩)).toList
  | .fresh x _ ps => ps.flatMap (scopeConflicts (anchors.filter (fun a => a.1 != x && a.2.1 != x)))
  | .each _ x q => scopeConflicts (anchors.filter (fun a => a.1 != x && a.2.1 != x)) q
  | .assuming _ ps => ps.flatMap (scopeConflicts anchors)
  | _ => []

/-- A binder named in a local exclusion may shadow a global constructor
with the same spelling. Check the original spelling before resolving
nullary heads. -/
def checkNames (m : Movements.Movement) : Decode Unit := do
  let r := asRule m
  let anchors := guardAnchors (direction m) r.typeContext r.premises r.left r.right
  if let some x := (m.premises.flatMap (scopeConflicts anchors)).head? then
    throw s!"a local freshness subject contains the excluded name {x} in {m.label}"

/-- Only movement queries may introduce an open relation. A declaration
of the same name remains authoritative, including its input/output split. -/
def signatureHints (src : Selection) (l : LanguageDef) : Decode (List LogicRelationDecl) := do
  for m in src.sites.filterMap ordinary do
    unless m.premises.isEmpty do checkNames m
  let known := (JudgmentTelescopes.headers src.parts).map (·.name)
  let problems := src.sites.filterMap fun site => do
    let m := lexical (grammar src site.afterObjects) (← ordinary site)
    return (schema m, candidates l m)
  let wanted := LanguageSortInference.queriedRelations problems
  if wanted.all fun p => known.contains p.1 then return []
  let inferred ← (LanguageSortInference.inferSignatures l [] problems).mapError reprStr
  return inferred.filter fun h => !(known.contains h.name)

def fill (l : LanguageDef) (js : List LogicRelationDecl) (m : Movements.Movement) :
    Decode Movements.Movement := do
  let needed := ModuleGrammar.Movements.missing m
  if needed.isEmpty then return m
  -- At the root, a bare collection has no enclosing field. Its
  -- constructor elements can still determine a unique rest sort.
  let hinted := match m.left with
    | .collection k xs (some tail) => Id.run do
      if !(needed.contains tail) then return m
      let types := (xs.flatMap (fun x =>
        (EquationSortInference.rootSorts l m.context x).getD [])).eraseDups
      let [t] := types | return m
      return {m with context := m.context ++ [(tail,.collection k t)]}
    | _ => m
  let found ← (SchemaSortInference.inferTypeContext l (SchemaSortInference.signatureSorts js)
    (schema hinted) (candidates l hinted)).mapError fun e => s!"{m.label}: {reprStr e}"
  let extra ← needed.mapM fun x => do
    let some a := found.lookup x | throw s!"undetermined variable {x} in {m.label}"
    return (x,a)
  return {m with context := m.context ++ extra}

def spellings (l : LanguageDef) (m : Movements.Movement) : List Movements.Movement := do
  let w := JudgmentViews.views l
  let ps ← m.premises.mapM (ModuleGrammar.Movements.conditions l)
  let left ← CollectionViews.term w m.left
  let right ← CollectionViews.term w m.right
  return {m with premises := ps, left, right}

def checks (e : Entry) (js : Signature) (advice : Motion.Advice) (site : Site) : Bool := Id.run do
  let some r := Motion.lower e js (advice e site) site | return false
  let some h := propose e (Motion.allowance e) r.formation | return false
  return replay e _ h

/-- The receiving pattern must bind each received formal at distinct
argument positions. An equation can be used in either admissible direction. -/
def linearAt (site : RulePatternSite) (s : RuleBindingSpec) : Bool :=
  s.occurrences.all fun o => o.site != site || decide o.arguments.Nodup

theorem linearAt_iff (site : RulePatternSite) (s : RuleBindingSpec) :
    linearAt site s ↔ ∀ o ∈ s.occurrences, o.site = site → o.arguments.Nodup := by
  simp [linearAt, or_iff_not_imp_left]

/-- A formal explicitly applied to a list of operands already has
its function sort. Implicit dependencies are reconstructed only for a
bare variable inside a declared binder. -/
def implicitBody (inside : Bool) : Pattern → Bool
  | .fvar _ => inside
  | .bvar _ => false
  | .apply f xs => f != Pattern.evalHead && xs.any (implicitBody inside)
  | .collection _ xs tail => (inside && tail.isSome) || xs.any (implicitBody inside)
  | .lambda _ b | .multiLambda _ _ b => implicitBody true b
  | .subst b x => implicitBody inside b || implicitBody inside x

/-- Lexical binders and quantified members are not literal free names. -/
def literalNames (bound : List String) : ParametricDecode.Hypothesis TypeExpr → List String
  | .absent x _ => if bound.contains x then [] else [x]
  | .each _ x q => literalNames (x :: bound) q
  | .fresh x _ ps => ps.flatMap (literalNames (x :: bound))
  | .assuming _ ps => ps.flatMap (literalNames bound)
  | _ => []

/-- A relation call and both ends of a movement premise can assign
formals. A support test asks a question. The private assignments of a
member test do not leave their quantifier. -/
def assignments : ParametricDecode.Hypothesis TypeExpr → List String
  | .call c => c.args.flatMap ModuleGrammar.Movements.names
  | .proving _ _ _ a b => ModuleGrammar.Movements.names a ++ ModuleGrammar.Movements.names b
  | _ => []

def supplied (m : Movements.Movement) :=
  ModuleGrammar.Movements.names m.left ++ m.premises.flatMap assignments

def unassigned (m : Movements.Movement) : List String :=
  if m.producesEquation then [] else
    (ModuleGrammar.Movements.names m.right).eraseDups.filter (fun x => !(supplied m).contains x)

theorem unassigned_iff (m : Movements.Movement) (x : String) :
    x ∈ unassigned m ↔ m.producesEquation = false ∧
      x ∈ ModuleGrammar.Movements.names m.right ∧ x ∉ supplied m := by
  by_cases eq : m.producesEquation <;> simp [unassigned,eq]

/-- At result formation only, replace open names by their own nominal
leaves. Resolving lexical binders first prevents a shadowed name from
being replaced. A written substitution and its two operands remain
available to the formation checker. -/
def instantiate (env : List (String × String)) : Pattern → Pattern
  | .fvar x => match env.lookup x with
    | some label => .apply label []
    | none => .fvar x
  | .apply f xs => .apply f (xs.map (instantiate env))
  | .lambda x b => .lambda x (instantiate env b)
  | .multiLambda n xs b => .multiLambda n xs (instantiate env b)
  | .subst b x => .subst (instantiate env b) (instantiate env x)
  | .collection k xs r => .collection k (xs.map (instantiate env)) r
  | .bvar i => .bvar i

def freeze (l : LanguageDef) (m : Movements.Movement) : Decode Movements.Movement := do
  let keys := unassigned m
  if keys.isEmpty then return m
  let env ← keys.mapM fun x => do
    let some (.base ty) := m.context.lookup x | throw s!"unassigned operand {x} in {m.label}"
    let label := Motion.nominalHead ty x
    unless l.terms.any (fun f => f.label == label && f.category == ty && f.params.isEmpty) do
      throw s!"missing nominal declaration for {x} in {m.label}"
    return (x,label)
  let needed := m.premises.flatMap ModuleGrammar.Movements.inPremise
  let keep := fun (x : String × TypeExpr) => !keys.contains x.1 || needed.contains x.1
  let body := Mettapedia.OSLF.MeTTaIL.CoreReduction.bindNames [] m.right
  return {m with context := m.context.filter keep, right := instantiate env body}

theorem equation_unchanged (l : LanguageDef) (m : Movements.Movement)
    (law : m.producesEquation) : freeze l m = .ok m := by
  simp [freeze,unassigned,law,pure,Except.pure]

def registrations (src : Selection) (s : Site) : List (Option String × String) := Id.run do
  let some m := ordinary s | return []
  let m := lexical (grammar src s.afterObjects) m
  let names := m.premises.flatMap (literalNames (m.context.map Prod.fst))
  let outputs := (unassigned m).filterMap fun x => match m.context.lookup x with
    | some (.base a) => some (some a,x)
    | none => some (none,x)
    | _ => none
  return names.map (none,·) ++ outputs

def nominals (words : List (Option String × String)) (added pending : List String) :
    List JudgmentTelescopes.Section → List JudgmentTelescopes.Section
  | [] => []
  | .objects (.types ss) :: xs =>
    .objects (.types ss) :: nominals words added (pending ++ ss.map (·.name)) xs
  | .objects (.terms fs bare) :: xs =>
    let sorts := (pending ++ fs.map (·.category)).eraseDups.filter (!added.contains ·)
    let more : List GrammarRule := sorts.flatMap fun sort =>
      let labels := ((words.filter (fun p => p.1.all (· == sort))).map Prod.snd).eraseDups
      labels.map fun value =>
        {label := Motion.nominalHead sort value, category := sort, params := [], syntaxPattern := []}
    .objects (.terms (fs ++ more) bare) :: nominals words (sorts ++ added) [] xs
  | head :: xs => head :: nominals words added pending xs

/-- There need not be a constructor declaration between a type and
its first use. Make room for a nominal in that lexical scope, moving
just the object cutoffs of the subsequent declarations. -/
def nominalSlots (src : Selection) (words : List (Option String × String)) : Selection :=
  let needs : Block → Bool
    | .types ts => ts.any fun t => words.any fun p => p.1.all (· == t.name)
    | _ => false
  let parts := src.parts.flatMap fun
    | .objects b => if needs b then [.objects b,.objects (.terms [])] else [.objects b]
    | row => [row]
  let objects := src.parts.filterMap fun | .objects b => some b | _ => none
  let placed := src.sites.map fun row =>
    MovementTelescopes.shift ((objects.take row.afterObjects).countP needs) row
  show Selection from ⟨⟨JudgmentTelescopes.locate 0 parts,placed⟩,src.target,by
    simp only [placed,List.map_map]
    exact src.distinct⟩

/-- Local declarations and a family's finite vocabulary introduce names
in the same lexical scopes. Neither changes the address of a rule. -/
def register (src : Selection) (names : List (Option String × String)) : Selection :=
  if names.isEmpty then src else
    let out := nominalSlots src names
    {out with parts := nominals names [] [] out.parts}

theorem registered_sites (src : Selection) (names : List (Option String × String)) :
    (register src names).sites.map Site.origin = src.sites.map Site.origin := by
  unfold register
  split
  · rfl
  · simp only [nominalSlots,List.map_map]; rfl

/-- Only names mentioned by the source receive distinguished leaves.
Terms of the same spelling at different sorts keep different types. -/
def withNominals (src : Selection) : Selection :=
  register src (src.sites.flatMap (registrations src)).eraseDups

theorem nominal_sites (src : Selection) :
    (withNominals src).sites.map Site.origin = src.sites.map Site.origin :=
  registered_sites src _

/-- Extend an already selected presentation without redeclaring a
name supplied by an earlier rule. Only declared sorts have slots. -/
def withObjects (names : List (String × String)) (src : Selection) : Selection :=
  let declared := (grammar src src.parts.length).terms
  register src <| names.eraseDups.filterMap fun (s,x) =>
    if declared.any (·.label == Motion.nominalHead s x) then none else some (some s,x)

theorem object_sites (names : List (String × String)) (src : Selection) :
    (withObjects names src).sites.map Site.origin = src.sites.map Site.origin :=
  registered_sites src _

def mark (l : LanguageDef) (bound : List String) :
    ParametricDecode.Hypothesis TypeExpr → Decode (ParametricDecode.Hypothesis TypeExpr)
  | .absent x t => do
    if bound.contains x then return .absent x t
    let some r := l.terms.find? fun r => Motion.nominalName? r.label == some x
      | throw s!"no sort is available for literal {x}"
    return .absent r.label t
  | .each v x q => return .each v x (← mark l (x :: bound) q)
  | .fresh x a ps => return .fresh x a (← ps.mapM (mark l (x :: bound)))
  | .assuming c ps => return .assuming c (← ps.mapM (mark l bound))
  | p => pure p

/-- Put the original observation back after resolving its binder sites.
A path remains a path even when its endpoints share the type projection
of an ordinary step. Local exclusions have already been discharged. -/
def restore : ParametricDecode.Hypothesis TypeExpr → Premise →
    Decode (ParametricDecode.Hypothesis TypeExpr)
  | .call c, .relationQuery f xs => do
    unless f == c.head && xs.length == c.args.length do throw "changed relation signature"
    return .call {c with args := xs}
  | .each xs x p, .forAll ys y q => do
    unless x == y && xs == ys do throw "changed member binder"
    return .each xs x (← restore p q)
  | .absent x _, .freshness c => do
    unless x == c.varName do throw "changed freshness name"
    return .absent x c.term
  | .proving k [] none .., .congruence a b => return .proving k [] none a b
  | .proving k bs ends .., .scopedStep q => do
    unless (bs.isEmpty && ends.isNone) ||
        (bs == q.binders && ends == some (q.resultType,q.resultType)) do
      throw "changed observation telescope"
    return .proving k q.binders (some (q.resultType,q.resultType)) q.source q.target
  | _,_ => throw "a guard changed its form while resolving the binders"

/-- At implicit binder occurrences reconstruct the declared application
before reading the term. The order and sorts of the dependencies matter. -/
def captured (l : LanguageDef) (js : List LogicRelationDecl) (m : Movements.Movement) :
    Decode Movements.Movement := do
  unless m.producesEquation do
    let captures := supplied m
    for x in SortedRewriting.restNames m.right do
      unless captures.contains x do throw s!"unbound result collection {x} in {m.label}"
  let m ← freeze l m
  let row := asRule m
  let kind := direction m
  let localGuard := boundFreshness (guardAnchors kind row.typeContext row.premises row.left row.right)
  let hasExclusion := row.premises.any localGuard
  let canonical := Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammar l
  unless hasExclusion do
    unless implicitBody false m.left || implicitBody false m.right do return m
    return ← Captures.read canonical m
  let normalized ← (CheckedBindingRead.namedRow kind js canonical row).mapError reprStr
  unless CheckedBindingRead.valid canonical normalized normalized.bindings do
    throw s!"invalid binder dependencies in {m.label}"
  if let some v := normalized.bindings then
    unless linearAt .left v || (m.producesEquation && linearAt .right v) do
      throw s!"repeated binder arguments in {m.label}"
  let opened ← DeclaredApplications.prepare normalized
  unless m.premises.length == row.premises.length do
    throw s!"a local exclusion cannot be checked in the premise scope of {m.label}"
  let remaining := (m.premises.zip row.premises).filterMap fun (p,q) =>
    if localGuard q then none else some p
  unless remaining.length == opened.rule.premises.length do
    throw s!"the number of movement guards changed at {m.label}"
  let premises ← (remaining.zip opened.rule.premises).mapM fun (p,q) => restore p q
  let context := opened.rule.typeContext.filter (fun x => (m.context.map Prod.fst).contains x.1)
  return {m with context, premises, left := opened.rule.left, right := opened.rule.right}

def dependencies (l : LanguageDef) (js : List LogicRelationDecl) (m : Movements.Movement) :
    Decode Movements.Movement := do
  let v ← captured l js m
  let ps ← v.premises.mapM (mark l (v.context.map Prod.fst))
  return {v with premises := ps}

def resolveAt (src : Selection) (e : Entry) (ds : Signature) (advice : Motion.Advice)
    (js : List LogicRelationDecl) (site : Site) : Decode Site := do
  let some m := ordinary site | return site
  let l := grammar src site.afterObjects
  let m ← fill l js (lexical l m)
  let m ← dependencies l js m
  let choices := spellings l m
  let atSite := fun v => {site with statement := .movement (.ofSyntax v)}
  match choices with
  | [v] => return atSite v
  | _ =>
    let viable := (choices.map atSite).filter (checks e ds advice)
    match viable with
    | [s] => return s
    | [] => throw s!"no well-formed collection reading in {m.label}"
    | _ => throw s!"ambiguous collection literal in {m.label}"

def resolve (src : Selection) (advice : Motion.Advice) : Decode Selection := do
  let g := grammar src src.parts.length
  if g.terms.isEmpty && (src.sites.flatMap (registrations src)).isEmpty then return src
  let js ← signatureHints src g
  let hs ← js.mapM header
  let out := if hs.isEmpty then src else {src with parts := src.parts ++ [.judgments hs]}
  let out := withNominals out
  let e ← assemble out.parts (Motion.collections out)
  let some ds := signature e (JudgmentTelescopes.headers out.parts)
    | throw "ill-scoped dependent judgment signature"
  let sites ← out.sites.mapM (resolveAt out e ds advice js)
  if same : sites.map Site.origin = src.sites.map Site.origin then
    return ⟨⟨out.parts,sites⟩,src.target,by rw [same]; exact src.distinct⟩
  else throw "movement declaration positions changed"

theorem origins {src response : Selection} {advice}
    (made : resolve src advice = .ok response) :
    response.sites.map Site.origin = src.sites.map Site.origin ∧ response.target = src.target := by
  unfold resolve at made
  dsimp only at made
  split at made
  · cases made; exact ⟨rfl,rfl⟩
  obtain ⟨_,_,made⟩ := SortReadback.bind_ok made
  obtain ⟨_,_,made⟩ := SortReadback.bind_ok made
  obtain ⟨_,_,made⟩ := SortReadback.bind_ok made
  split at made
  · obtain ⟨_,_,made⟩ := SortReadback.bind_ok made
    split at made
    · rename_i same
      cases made
      exact ⟨same,rfl⟩
    · contradiction
  · contradiction

/-- The declarations admit several readings of an unannotated
projection. A binder group shares one domain. Each slot still occupies
its own de Bruijn position. -/
def projectionTypes (sorts : List TypeExpr) : Pattern → List TypeExpr := fun p => Id.run do
  let rec choices (domains : List TypeExpr) : Pattern → List TypeExpr
    | .bvar i => domains[i]?.toList
    | .lambda _ t => sorts.flatMap fun a => (choices (a :: domains) t).map (.arrow a)
    | .multiLambda k _ t => sorts.flatMap fun a =>
      let block := List.replicate k a
      (choices (block ++ domains) t).map (fun b => block.foldr .arrow b)
    | _ => []
  return (choices [] (Mettapedia.OSLF.MeTTaIL.CoreReduction.bindNames [] p)).eraseDups

def alternatives (sorts : List TypeExpr) (m : Movements.Movement) : List TypeExpr :=
  let left := projectionTypes sorts m.left
  if left.isEmpty then [] else
    let right := projectionTypes sorts m.right
    left.filter right.contains

theorem at_both {sorts : List TypeExpr} {m : Movements.Movement} {t : TypeExpr}
    (member : t ∈ alternatives sorts m) :
    t ∈ projectionTypes sorts m.left ∧ t ∈ projectionTypes sorts m.right := by
  unfold alternatives at member
  dsimp only at member
  split at member
  · contradiction
  · simpa using member

/-- Distinguish typed readings at one occurrence without creating
an additional source rule. Every reading still passes the ordinary
dependent formation check. -/
def choices (src : Selection) (s : Site) : List Site := Id.run do
  let some m := ordinary s | return [s]
  unless m.context.isEmpty && m.premises.isEmpty do return [s]
  let l := grammar src s.afterObjects
  let vars := l.types.map fun t => TypeExpr.base t.name
  if vars.isEmpty then return [s]
  let v := lexical l m
  let variants := match v.left,v.right with
    | .fvar x,.fvar y => if x = y then vars.map fun t => {v with context := [(x,t)]} else []
    | _,_ => (alternatives vars v).map fun _ => v
  if variants.isEmpty then return [s]
  return variants.zipIdx.map fun (q,i) =>
    {s with origin := {s.origin with reading := i}, statement := .movement (.ofSyntax q)}

def enumerate (src : Selection) : Decode Selection := do
  let sites := src.sites.flatMap (choices src)
  if h : (sites.map Site.origin).Nodup then
    return ⟨⟨src.parts,sites⟩,src.target,h⟩
  else throw "duplicated occurrence among the possible endpoint types"

/-- The dependency domains recovered by the grammar extend the original
parameter. Keep the actual codomain of an indexed field, including its
indices. Formation checks each resulting dependent argument. -/
def extendDomain (original : InductiveSyntax.Term) (prior : TypeExpr) :
    TypeExpr → Decode InductiveSyntax.Term
  | .arrow a b => do
    if prior == .arrow a b then return original
    return .arrow (← JudgmentTelescopes.simple a) (← extendDomain original prior b)
  | t => do
    unless prior == t do throw "the original result of a captured slot changed"
    return original

def indexedTest (site : Site) : Bool := Id.run do
  let .movement m := site.statement | return false
  unless m.context.any (·.2.isRight) do return false
  -- A declared name in a member test is already an indexed operand.
  -- Only an external spelling may refer to a lexical binder.
  let names := m.context.map Prod.fst
  if m.premises.any (fun p => !(literalNames names p).isEmpty) then return true
  let concrete := m.context.all (fun (_,ty) => match ty with
    | .inr (.name x) => x != "Type"
    | .inl (.base x) => x != "Type"
    | _ => false)
  return concrete && (implicitBody false m.left || implicitBody false m.right)

/-- A joined or parameterized rule may be represented entirely by
operation telescopes. Use the same lexical freshness test at its
declaration. The grammatical shape proposes only dependency domains. -/
def protect (src : Selection) : Decode Selection := do
  if !src.sites.any indexedTest then return src
  let e ← assemble src.parts (Motion.collections src)
  let sites ← src.sites.mapM fun site => do
    if !indexedTest site then return site
    let .movement m := site.statement | throw "expected a movement"
    let some active := e.atPosition (some site.afterObjects) | throw "missing declaration scope"
    let some c := Motion.clause site.statement | throw "missing dependent statement"
    let some env := parameters active c.arguments | throw "malformed movement parameters"
    let some sorts := Objects.parameters active env.context | throw "unknown local dependency sorts"
    let names := m.context.map Prod.fst
    unless sorts.length = names.length do throw "wrong number of dependency sorts"
    let raw : Movements.Movement :=
      ⟨m.label,names.zip sorts,m.premises,m.producesEquation,m.left,m.right⟩
    checkNames raw
    let visible := grammar src site.afterObjects
    let ops := (active.view.filter Objects.fields).filterMap (Objects.production active)
    let l := {visible with terms := ops, types := visible.types ++ Objects.families active visible}
    let checked ← dependencies l [] (lexical l raw)
    let context ← (m.context.zip sorts).mapM fun ((x,domain),ty) => do
      let some result := checked.context.lookup x | throw "lost a rule parameter"
      let original ← match domain with
        | .inl a => JudgmentTelescopes.simple a
        | .inr a => pure a
      return (x,(Sum.inr (← extendDomain original ty result) : TypeExpr ⊕ InductiveSyntax.Term))
    let out := {m with context, premises := checked.premises, left := checked.left, right := checked.right}
    return {site with statement := .movement out}
  if same : sites.map Site.origin = src.sites.map Site.origin then
    return ⟨⟨src.parts,sites⟩,src.target,by rw [same]; exact src.distinct⟩
  else throw "a guard changed its declaration position"

end Ordinary

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
