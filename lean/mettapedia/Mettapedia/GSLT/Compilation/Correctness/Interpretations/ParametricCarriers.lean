module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ParametricInputs
public import Mettapedia.GSLT.Compilation.Correctness.CollectionFormations
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricScopes
public import Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes

/-!
# Collection notation at the declaration of a sort scheme

The sort solver sees every declared family. A literal sees just the
carriers available at its own position in the application diagram.
An additional operation in an extension cannot reinterpret an earlier
literal. A pair of bare endpoints of the same kind shares one carrier.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ParametricCarriers

open Mettapedia.GSLT.LanguageDef
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source)
open ModuleSource hiding Origin
open LbnfDecode (Decode)
open ParametricAssembly (Entry Layer Dependency)
open ParametricDeclarations (Written Section)
open MovementTelescopes (Origin BlockAt)

abbrev Addresses := List (Origin × String)

def positions (o : Origin) (b : Atom) : Decode Addresses := do
  match ← LbnfDecode.node b with
  | (tag,[items]) =>
    unless ["BRewrites","BEquations","BInferences"].contains tag do return []
    let rows ← if tag == "BInferences" then Judgments.Notation.inferences items
               else LbnfDecode.list items
    rows.zipIdx.mapM fun (row,i) => do
      return ({o with position := i}, (← ParametricDecode.rule row).body.label)
  | _ => return []

/-- A file can be imported under several distinct selections. Key each
local dependency by the application that supplied it. Both traversals
use the original parent links, including shared parents. -/
def read (library : JudgmentTelescopes.Library) :
    Nat → Entry BlockAt → Decode (ParametricAssembly.Export × ParametricScopes.Notation)
  | 0,_ => throw "cyclic dependency between theories"
  | n+1,entry => do
    let mut deps : List (String × Dependency) := []
    let mut views := []
    let mut nodes : List (ParametricAssembly.Link × Layer Section) := []
    for (link,part) in entry.nodes do
      match part with
      | .own blocks =>
        let sections ← blocks.mapM fun b => ParametricScopes.sectionOf b.syntaxTree
        nodes := (link,.own sections) :: nodes
      | .imported file name =>
        let some tree := library.lookup file | throw s!"missing dependency {file}"
        let (parent,view) ← read library n (← MovementTelescopes.selected tree (some name))
        let key := toString link.id
        views := (key,view) :: views
        deps := (key,.typed parent) :: deps
        nodes := (link,.imported key name) :: nodes
    let sections : Entry Section := ⟨entry.target,nodes.reverse,entry.checks⟩
    let batches : Entry ParametricDeclarations.Batch :=
      ⟨entry.target,sections.nodes.map (fun p => (p.1,ParametricDeclarations.group p.2)),entry.checks⟩
    let out ← ParametricAssembly.assembleWith (fun f => (deps.lookup f).map Except.ok)
      Except.ok batches
    return (out,← ParametricScopes.read deps views sections)

structure Scope where
  grammar : LanguageDef.Source
  marked : List String
  allowed : List (Origin × List String)

/-- The origin order is the issuing order of the declaration reader.
Guard the zip by both its lengths and its labels. -/
def prepare (d : ParametricDecode.Context) (library : JudgmentTelescopes.Library)
    (plan : Entry BlockAt) : Decode Scope := do
  let l := ParametricInputs.grammar d
  unless l.terms.any (fun c => (CollectionViews.kind c).isSome) do return ⟨l,[],[]⟩
  let (page,view) ← read library (library.length + 1) plan
  let rows ← MovementTelescopes.foldLayers positions List.flatten library (library.length + 1) [] plan
  unless rows.length == view.allowed.size &&
      rows.map Prod.snd == (ParametricJoins.contents page.declarations).rules.map (·.body.label) do
    throw "collection scopes disagree with the declaration order"
  return ⟨l,view.marked,(rows.map Prod.fst).zip view.allowed.toList⟩

def Scope.atSite (s : Scope) (o : Origin) : LanguageDef.Source :=
  let names := (s.allowed.lookup o.written).getD []
  {s.grammar with terms := s.grammar.terms.filter fun c =>
    (CollectionViews.kind c).isNone || names.contains c.label}

theorem visible {s : Scope} {o : Origin} {op} (h : op ∈ (s.atSite o).terms)
    (isCarrier : (CollectionViews.kind op).isSome) :
    op ∈ s.grammar.terms ∧ ∃ names, s.allowed.lookup o.written = some names ∧ op.label ∈ names := by
  obtain ⟨present,ok⟩ := List.mem_filter.mp h
  refine ⟨present,?_⟩
  cases eq : s.allowed.lookup o.written with
  | none => simp [eq,Option.isSome_iff_ne_none.mp isCarrier] at ok
  | some names =>
    exact ⟨names,rfl,by simpa [eq,Option.isSome_iff_ne_none.mp isCarrier] using ok⟩

def compatible (l : LanguageDef.Source) (marks : List String)
    (x y : Written ParametricDecode.Rule) : Bool :=
  match x.body.goal,y.body.goal with
  | .equation a b,.equation u v | .rewriting a b,.rewriting u v =>
    ResolvedCollections.paired l none marks a b u v
  | .judgment _,.judgment _ => true
  | _,_ => false

variable {α : Type} (s : Scope) (o : Origin)
  (test : Written ParametricDecode.Rule → Decode α)

def formed (w : Written ParametricDecode.Rule) : Decode (List α) :=
  let l := s.atSite o
  ParametricInputs.formed l (fun v =>
    if compatible l s.marked w v then test v
    else .error "the two literal endpoints require the same carrier") w

theorem formed_iff {w xs} (ok : formed s o test w = .ok xs) (a : α) :
    a ∈ xs ↔ ∃ v ∈ ParametricInputs.readings (s.atSite o) w,
      compatible (s.atSite o) s.marked w v = true ∧ test v = .ok a := by
  unfold formed at ok
  rw [ParametricInputs.formed_iff _ _ ok]
  apply exists_congr
  intro v
  by_cases h : compatible (s.atSite o) s.marked w v = true <;> simp [h]

#print axioms visible
#print axioms formed_iff

end Mettapedia.GSLT.Compilation.Correctness.ParametricCarriers
