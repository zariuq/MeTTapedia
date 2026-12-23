module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualOrdinary
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricRelations

/-!
# Opening a joined declaration telescope

Assemble parameterized declarations at the application that owns each
row. The joining algebra checks common ancestors before any renamings
are reflected back into the dependent telescope. Repeated rule names
still denote distinct occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Joined

open Mettapedia.GSLT.LanguageDef
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleSource
open LbnfDecode (Decode)
open ParametricDeclarations (Written)
open MovementTelescopes (Site BlockAt Selection)
open JudgmentTelescopes (Header Section)
open DependentJudgments

/-- An imported layer carries one selected vocabulary. Recursion follows
the imported occurrence in the chosen graph, never a global name search. -/
def context (library : JudgmentTelescopes.Library) :
    Nat → ParametricAssembly.Entry BlockAt → Decode ParametricDecode.Context
  | 0,_ => throw "cyclic dependency between theories"
  | n+1,entry => do
    let contributions ← entry.inputs.mapM fun layer => do
      match layer with
      | .own blocks =>
        return ParametricAssembly.Contribution.own
          (← ParametricAssembly.syntaxBlocks (blocks.map BlockAt.syntaxTree))
      | .imported file name =>
        let some tree := library.lookup file | throw s!"missing dependency {file}"
        let parent ← context library n (← MovementTelescopes.selected tree (some name))
        return .closed (ParametricJoins.contents parent)
    let resolved ← ParametricAssembly.assemble entry.checks [] entry.links contributions
    ParametricDeclarations.extend ⟨[],{}⟩ resolved.reading

def header (w : Written ParametricDecode.Judgment) : Decode Header := do
  let fields := fun (fs : List (Parametric.Field (ParametricDecode.Scoped w.names))) =>
    fs.map fun f => {IndexedSchemes.argument Subtype.val f with name := ""}
  JudgmentTelescopes.observed w.body.form.label w.body.observation w.names
    (fields w.body.form.inputs) (fields w.body.form.outputs)

def declarations (d : ParametricDecode.Context) : Decode (List Section) := do
  let b := ParametricJoins.contents d
  let sorts := b.sorts.map fun f =>
    if f.names.isEmpty then Section.objects (.types [f.head])
    else .objects (.operations [IndexedSchemes.sortOperation f])
  return sorts ++ [.objects (.operations (b.constructors.map IndexedSchemes.operation)),
    .judgments (← b.judgments.mapM header)]

def positions (o : MovementTelescopes.Origin) (b : Atom) : Decode (List (MovementTelescopes.Origin × String)) := do
  match ← LbnfDecode.node b with
  | (tag,[items]) =>
    unless ["BRewrites","BEquations","BInferences"].contains tag do return []
    let rows ← if tag == "BInferences" then Judgments.Notation.inferences items
               else LbnfDecode.list items
    rows.zipIdx.mapM fun (row,i) => do
      return ({o with position := i}, (← ParametricDecode.rule row).body.label)
  | _ => return []

def pair (d : ParametricDecode.Context) (after : Nat) (o : MovementTelescopes.Origin × String)
    (w : Written ParametricDecode.Rule) : Decode Site := do
  unless w.body.label = o.2 do throw "unexpected declaration order in a joined theory"
  return ⟨o.1, ← Motion.specialize d w, after⟩

def select (library : JudgmentTelescopes.Library) (tree : Atom) (name : Option String) :
    Decode Selection := do
  unless (library.map Prod.fst).Nodup do throw "duplicate dependency key"
  let plan ← MovementTelescopes.selected tree name
  let raw ← context library (library.length + 1) plan
  let d ← ParametricRelations.supply raw
  let parts ← declarations d
  let labels ← MovementTelescopes.foldLayers positions List.flatten library (library.length + 1) [] plan
  let rows := (ParametricJoins.contents d).rules
  unless labels.length = rows.length do throw "unexpected number of rules in a joined theory"
  let sites ← (labels.zip rows).mapM fun (o,w) => pair d (MovementTelescopes.objects parts) o w
  let sites ← MovementTelescopes.qualifiedSites library plan sites
  if unique : (sites.map Site.origin).Nodup then
    Ordinary.protect ⟨⟨JudgmentTelescopes.locate 0 parts,sites⟩,plan.target,unique⟩
  else throw "repeated declaration position"

theorem occurrence {d n o w s} (ok : pair d n o w = .ok s) :
    s.origin = o.1 ∧ w.body.label = o.2 ∧ s.afterObjects = n := by
  unfold pair at ok
  split at ok
  · rename_i h
    obtain ⟨_,_,eq⟩ := SortReadback.bind_ok ok
    cases eq
    exact ⟨rfl,h,rfl⟩
  · contradiction

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Joined
