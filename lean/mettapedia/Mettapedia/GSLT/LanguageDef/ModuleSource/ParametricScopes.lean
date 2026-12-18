module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.DeclarationAgreement

/-!
# Collection notation in a family of signatures

A type may be supplied by a sibling theory. A shorthand for a constructor
belongs to the scope in which the rule was written. Resolve the notation
at that position and carry its origins through subsequent renamings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricScopes

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list)
open ParametricDeclarations (Written Section)
open ParametricAssembly (Entry Layer Dependency)
open Lexical.Collections (Carrier)

/-- Names at each rule ordinal of the exported signature. Imports rebase them onto
the actual application, even at two occurrences of the same file. -/
structure Notation where
  marked : List String
  allowed : Array (List String)
  deriving DecidableEq

/-- Batches alone forget section boundaries. In particular two
consecutive term blocks can be separated by a rule block. -/
def sectionOf (b : Atom) : Decode Section := do
  match ← node b with
  | ("BExports",[rows]) => return .exports (← ParametricExports.exports rows)
  | ("BReplacements",[_]) =>
    let .replacements rows ← (LbnfDecode.block b).run' ("",0)
      | throw "expected a constructor replacement"
    return .replacements rows
  | ("BTypes",[_]) => return .types (← ParametricDecode.extend [] [b])
  | ("BTerms",[xs]) =>
    let rows ← list xs
    let mut marked := []
    let mut tokens := []
    let mut terms := []
    for row in rows do
      if let some tok ← ParametricDecode.tokenRow row then
        tokens := tok :: tokens
        continue
      terms := (← ParametricDecode.constructor row) :: terms
      let (tag,_) ← node row
      if tag == "TDeclMod" || tag == "TDeclCoreMod" then
        let (op,bare) ← LbnfDecode.termDeclWithBare row
        if bare then marked := op.label :: marked
    return .terms terms.reverse marked.reverse tokens.reverse
  | ("BJudgments",[_]) => return .judgments (← ParametricDecode.spell [b]).judgments
  | ("BInferences",[_]) => return .inferences (← ParametricDecode.spell [b]).rules
  | ("BRewrites",[_]) => return .rewrites (← ParametricDecode.spell [b]).rules
  | ("BEquations",[_]) => return .equations (← ParametricDecode.spell [b]).rules
  | (tag,_) => throw s!"unexpected declaration block {tag}"

deriving instance DecidableEq for ParametricDeclarations.Section

def sections (source : ParametricAssembly.Source Atom) : Decode (Entry Section) := do
  let e ← ParametricAssembly.plan source
  let nodes ← e.nodes.mapM fun pair => do
    let part ← match pair.2 with
      | .imported f t => pure (.imported f t : Layer Section)
      | .own bs => do pure (.own (← bs.mapM sectionOf))
    return (pair.1,part)
  return ⟨e.target,nodes,e.checks⟩

structure History where
  marked : List ParametricJoins.Origin := []
  rules : List (ParametricJoins.Origin × List ParametricJoins.Origin) := []

def carriers (s : ParametricJoins.Scope) (h : History) : List (ParametricJoins.Origin × Carrier) :=
  s.constructors.filterMap fun c => do
    let op ← ParametricReplacements.profile c.body
    let [.simple _ (.collection k t)] := op.bareParams | none
    return (c.origin,⟨⟨c.origin.application,.term,op.label⟩,op.category,k,t,h.marked.contains c.origin⟩)

/-- Only endpoint syntax enters the ordinary visibility test. -/
def endpoints (row : Written ParametricDecode.Rule) : Option Decl :=
  match row.body.goal with
  | .rewriting l r => some (.rewrite ⟨row.body.label,[],[],l,r,none⟩)
  | .equation l r => some (.equation ⟨row.body.label,[],[],l,r,none⟩)
  | .judgment _ => none

def permitted (cs : List (ParametricJoins.Origin × Carrier)) (row : Written ParametricDecode.Rule) : List ParametricJoins.Origin :=
  let ops := cs.map Prod.snd
  cs.filterMap fun (id,c) => do
    let keep : Bool := match endpoints row with
      | some r => Lexical.Collections.visible ops r c
      | none => c.marked || !(ops.any fun d =>
          d.id != c.id && d.kind == c.kind && d.category == c.category)
    guard keep
    return id

def localScopes (h : History) (i : Nat) (base : ParametricJoins.Scope) (blocks : List Section) :
    Decode History := do
  let mut history := h
  let mut current := base.spelling
  for b in blocks do
    match b with
    | .exports es => current ← es.foldlM ParametricJoins.publish current
    | .replacements rs => current ← rs.foldlM ParametricReplacements.apply current
    | .terms terms marked _ =>
      let offset := current.constructors.length - base.constructors.length
      for (t,j) in terms.zipIdx do
        if t.body.label ∈ marked then
          let some op := ParametricReplacements.profile t | throw "a literal needs a collection field"
          let [.simple _ (.collection ..)] := op.bareParams | throw s!"{op.label} is not a collection"
          history := {history with marked := ⟨i,offset+j,false⟩ :: history.marked}
      current := ParametricJoins.append current (ParametricDeclarations.collect [b])
    | _ =>
      if !b.rules.isEmpty then
        let cs := carriers (ParametricJoins.issue i false base current) history
        let offset := current.rules.length - base.rules.length
        for (r,j) in b.rules.zipIdx do
          history := {history with rules := (⟨i,offset+j,false⟩,permitted cs r) :: history.rules}
      current := ParametricJoins.append current (ParametricDeclarations.collect [b])
  return history

def imported (h : History) (s : ParametricJoins.Scope) (view : Notation) : Decode History := do
  unless view.allowed.size = s.rules.length do throw "imported literal scopes differ in length"
  let ids (labels : List String) := s.constructors.filterMap fun c =>
    if c.label ∈ labels then some c.origin else none
  let rows := (s.rules.zip view.allowed.toList).map fun (r,xs) => (r.origin,ids xs)
  return ⟨ids view.marked ++ h.marked,rows ++ h.rules⟩

def names (s : ParametricJoins.Scope) (owners : List ParametricJoins.Origin) : List String :=
  s.constructors.filterMap fun c => if c.origin ∈ owners then some c.label else none

theorem names_iff (s : ParametricJoins.Scope) (owners : List ParametricJoins.Origin) (name : String) :
    name ∈ names s owners ↔ ∃ c ∈ s.constructors, c.origin ∈ owners ∧ c.label = name := by
  simp only [names,List.mem_filterMap]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  split <;> simp_all

def expose (s : ParametricJoins.Scope) (h : History) : Decode Notation := do
  let rows ← s.rules.mapM fun r => do
    let some owners := h.rules.lookup r.origin | throw "a declaration lacks its literal scope"
    return names s owners
  return ⟨names s h.marked,rows.toArray⟩

/-- Follow the same application links as signature assembly. A sibling
receives exactly its parents, even when another arm was read first. -/
def read (deps : List (String × Dependency)) (views : List (String × Notation))
    (e : Entry Section) : Decode Notation := do
  let mut seen := []
  let mut h : History := {}
  for (link,part) in e.nodes do
    let base ← ParametricAssembly.visible seen link.parents
    let supplied ← ParametricAssembly.provide (fun f => (deps.lookup f).map Except.ok)
      Except.ok (ParametricDeclarations.group part)
    let next ← ParametricAssembly.receive link.id base supplied
    match part with
    | .own bs => h ← localScopes h link.id base bs
    | .imported f _ =>
      match views.lookup f with
      | some view => h ← imported h next view
      | none =>
        let some (.ordinary ..) := deps.lookup f | throw s!"missing literal scopes for {f}"
        h ← imported h next ⟨[],Array.replicate next.rules.length []⟩
    seen := (link.id,next) :: seen
  let (_,out) :: _ := seen | throw "empty application"
  expose out h

#print axioms names_iff

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricScopes
