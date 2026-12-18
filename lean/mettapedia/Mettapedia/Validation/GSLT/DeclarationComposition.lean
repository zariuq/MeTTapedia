module

public import Mettapedia.GSLT.Compilation.Correctness.DeclarationSupport
public import Mettapedia.Validation.GSLT.GuardedFamilies
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
meta import Mettapedia.GSLT.Compilation.Correctness.DeclarationSupport
meta import Mettapedia.Validation.GSLT.GuardedFamilies

/-!
# An ordinary import and a family import in a single declaration list

The client extends both inputs with three rewrites and one inference.
The interval occupied by each input is visible in the selected order.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace Mettapedia.Validation.GSLT.DeclarationComposition

open Mettapedia.GSLT.LanguageDef.ModuleSource
open ParametricJoins (contents)
open Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
#module_file "../../../../../metta/gslt/module/KernelPrim.module"
#module_file "../../../../../metta/gslt/examples/SortParameters.module"
#module_file "../../../../../metta/gslt/examples/ImportedSortParameters.module"
#module_file "../../../../../metta/gslt/examples/JoinedSortParameters.module"
#module_file "../../../../../metta/gslt/examples/ExplicitSortArguments.module"
end

def sources : Sources :=
  [("../module/KernelPrim.module", .ok (.ordinary KernelPrim.module KernelPrim.library)),
    ("SortParameters.module",SortParameters.typedEntry.map .typed)]

def read := ParametricDeclarations.read sources ImportedSortParameters.module
def visible := (read.toOption.map fun e => (contents e.declarations).rules.map (·.body.label))

def arguments := ExplicitSortArguments.language.toOption.map fun c =>
  (contents c).rules.map fun r => (r.body.label, r.body.instances.map fun i =>
    (i.head,i.occurrence,i.arguments.length))

#guard visible.map (fun names => (names.length,names.drop 27)) ==
  some (36,["First","Mirror","Absent","Open","PairSeen","Unbox","Start","ReadFirst","PackSeen"])

#guard arguments == some [
  ("Failed",[("res.isOk",0,1)]),
  ("Change",[("res.outOrNo",0,2)]),
  ("Both",[("res.no",0,1),("res.isOk",1,1)]),
  ("Under",[("res.no",0,1)]),
  ("Again",[("res.no",0,1),("res.no",1,1)])]

#guard availableAt sources ImportedSortParameters.module 0
#guard availableAt [] ExplicitSortArguments.module 0

/-- The projections have the same display label and distinct origins.
An inherited occurrence retains its own position on both routes. -/
def selectedSources (e : ParametricAssembly.Entry ParametricDeclarations.Batch) := do
  let parts ← e.inputs.mapM (supplied sources)
  ParametricAssembly.assemble e.checks [] e.links parts

def provenance := (selectedSources JoinedSortParameters.module).toOption.map fun s =>
  s.rules.map fun row => (row.body.body.label,row.origin.application,row.origin.position)

#guard provenance == some [("First",1,0),("Mirror",1,1),("Absent",1,2),("Open",1,3),
  ("PairSeen",1,4),("Extract",2,0),("Extract",3,0)]
#guard availableAt sources JoinedSortParameters.module 0

/-- Use a second order for application and projection. Distinct formal
calls retain their actual ordinals even when the join selects the
opposite order. An unused value is checked but contributes no rules. -/
def variant (body : Expr) : Except String (ParametricAssembly.Entry ParametricDeclarations.Batch) :=
  let source := JoinedSortParameters.source
  let ts := source.spine.theories.map fun t =>
    if t.name = "Both" then {t with body} else t
  ParametricDeclarations.assemble {source with spine := {source.spine with theories := ts}}

def family : Expr := .apply ["fam","Families"] []

def projections : Expr :=
  .letIn "x" family (.letIn "r" (.apply ["Right"] [.ref "x"])
    (.letIn "l" (.apply ["Left"] [.ref "x"]) (.join (.ref "l") (.ref "r"))))

def addresses (body : Expr) : Except String (Nat × Nat × List Nat) := do
  let e ← variant body
  let selected ← selectedSources e
  return (e.inputs.length,e.layers.length,selected.rules.map (fun row => row.origin.application))

#guard (addresses projections).toOption == some (4,4,[1,1,1,1,1,3,2])
#guard (addresses (.letIn "unused" family projections)).toOption == some (5,4,[2,2,2,2,2,4,3])
#guard (addresses (.letIn "unused" (.join family family) projections)).toOption.isNone

/-- Repeating an equal declaration within a single origin keeps
the first occurrence. The next rule retains its written ordinal.
A different right side at that same origin is an ambiguity. -/
def repeated (different : Bool) : ParametricAssembly.Entry ParametricDeclarations.Batch :=
  let copy (b : ParametricDeclarations.Block) :=
    match b.rules with
    | [r] =>
      let goal := match r.body.goal with
        | .rewriting l _ => ParametricDecode.Goal.rewriting l (.apply "Atom" [])
        | g => g
      let changed := {r with body := {r.body with goal}}
      let other := {r with body := {r.body with label := "Copy"}}
      {b with rules := [r,if different then changed else r,other]}
    | _ => b
  let entry := JoinedSortParameters.module
  {entry with nodes := entry.nodes.map fun (site,layer) =>
    (site,if site.id = 2 then match layer with
      | .own actions => .own (actions.map fun
        | .extend b => .extend (copy b)
        | other => other)
      | value => value
    else layer)}

def retained (e : ParametricAssembly.Entry ParametricDeclarations.Batch) :=
  (selectedSources e).toOption.map fun s =>
    (s.rules.drop 5).map fun x => (x.body.body.label,x.origin.position)

#guard retained (repeated false) == some [("Extract",0),("Copy",2),("Extract",0)]
#guard (retained (repeated true)).isNone
#guard availableAt sources (repeated false) 0

def duplicate : ParametricAssembly.Entry ParametricDeclarations.Batch :=
  ⟨["Client"], [(⟨1,[]⟩,.imported "SortParameters.module" "Families"),
    (⟨2,[]⟩,.imported "SortParameters.module" "Families"),(⟨0,[1,2]⟩,.own [])],[]⟩

def wrongTheory : ParametricAssembly.Entry ParametricDeclarations.Batch :=
  ⟨["Client"],[(⟨0,[]⟩,.imported "SortParameters.module" "Client")],[]⟩

def disagree : ParametricAssembly.Entry ParametricDeclarations.Batch :=
  let entry := JoinedSortParameters.module
  {entry with nodes := entry.nodes.map fun (site,layer) =>
    (site, if site.id = 3 then .own [.expose ⟨"Expr",some "Alternative"⟩] else layer)}

def isolated (parents : List Nat) (usesLeft : Bool) : ParametricAssembly.Entry ParametricDeclarations.Batch :=
  let base : ParametricDeclarations.Block := ⟨[⟨.plain "A",[]⟩],[],[],[]⟩
  {target := ["Both"]
   nodes := [(⟨1,[]⟩,.own [.extend base]),
      (⟨2,if usesLeft then [1] else []⟩,.own [.expose ⟨"A",some "C"⟩]),
      (⟨0,parents⟩,.own [])]
   checks := []}

#guard (ParametricDeclarations.read sources duplicate).toOption.isNone
#guard (ParametricDeclarations.read sources wrongTheory).toOption.isNone
#guard (ParametricDeclarations.read sources disagree).toOption.isNone
#guard (ParametricDeclarations.read [] (isolated [1,2] false)).toOption.isNone
#guard (ParametricDeclarations.read [] (isolated [2,1] false)).toOption.isNone
#guard (ParametricDeclarations.read [] (isolated [2] true)).toOption.isSome

/-- A typed export cannot silently implement another selected theory. -/
theorem wrong_target {c : ParametricDecode.Context} :
    ¬ Supplies "Client" c (.typed ⟨["Families"],c⟩) := by
  simp [Supplies]

/- The projections exposed by the ordinary-value interface have
no clause for a judgment inference. -/
#guard (read.toOption.bind fun s => bodies s.declarations).isNone

section

open Mettapedia.GSLT.Compilation.Correctness
open GuardedFamilies (Call issue replay certificate world guards)
open FamilyFormation.Replay (Instruction)

def atPosition (c : ParametricDecode.Context) (i : Nat) : Option (Call c.signature) := do
  if h : i < c.signature.rules.length then
    let [s] := SortEnumeration.sites c.families c.signature ⟨i,h⟩ 0 | none
    return issue c.signature s [] {}
  else none

/-- Two projections happen to be named Extract. Replacing one by the
other changes the inference. The inherited PairSeen rule asks for the
same hypothesis twice when both operands are the same. -/
def cited : Option (List (String × Bool)) := do
  let c ← JoinedSortParameters.language.toOption
  let d := c.signature
  let scope ← (selectedSources JoinedSortParameters.module).toOption
  let left ← atPosition c 5
  let right ← atPosition c 6
  let pair ← atPosition c 4
  let seen (moves : List (Instruction d (world d))) :=
    Citations.collect (c := c) (B := world d) scope moves
  let l := certificate d left []
  let r := certificate d right []
  let _ : DecidableEq (world d).Names := GuardedFamilies.names d
  let run (root : Call d) (keep : ParametricJoins.Origin → Bool) :=
    Citations.replayAt c (world d) (guards d) scope keep root.request
  let reader := FamilyFormation.Replay.reader d (world d) (guards d) (fun _ _ => True)
  let entered ← reader.clause pair.request pair.citation
  let .invoke first _ := entered.2 | none
  if same : first.context = pair.request.context then
    let root : Call d := {pair with request := {pair.request with hypotheses := [same ▸ first.conclusion]}}
    let child : Call d := ⟨{first with hypotheses := [first.conclusion]},.hypothesis 0⟩
    let evidence := certificate d root [child,child]
    let wrong := {child with citation := .hypothesis 1}
    return [
      ("left",replay d left l && seen l == some [.rule ⟨2,0,false⟩]),
      ("right",replay d right r && seen r == some [.rule ⟨3,0,false⟩]),
      ("other projection",!replay d left r && !replay d right l),
      ("left owner only",run left (·.application == 2) l && !run right (·.application == 2) r),
      ("right owner only",run right (·.application == 3) r && !run left (·.application == 3) l),
      ("imported pair",replay d root evidence),
      ("only the imported rule",run root (· == ⟨1,4,true⟩) evidence),
      ("shifted import",!run root (· == ⟨1,3,true⟩) evidence),
      ("both occurrences",seen evidence == some [.rule ⟨1,4,true⟩,.hypothesis 0,.hypothesis 0]),
      ("missing premise",!replay d root (certificate d root [child])),
      ("changed hypothesis",!replay d root (certificate d root [child,wrong]))]
  else none

#guard (cited.map fun checks => checks.length == 11 && checks.all Prod.snd) == some true

/-- A proof that genuinely uses both branches of the shared import. -/
def bothDefinition : ParametricDeclarations.Source :=
  let source := JoinedSortParameters.source
  let pair := Mettapedia.OSLF.MeTTaIL.Syntax.Pattern.apply "pr.mk" [.fvar "x",.fvar "y"]
  let clause : ParametricDeclarations.Written ParametricDecode.Rule :=
    ⟨[],.nil,⟨"Assemble",[("x",.con "Value" []),("y",.con "Exprs" [])],
      [.proving (.holds .step) [] (some (.con "Value" [],.con "Value" []))
        (.apply "TakeL" [pair]) (.fvar "x"),
       .proving (.holds .step) [] (some (.con "Exprs" [],.con "Exprs" []))
        (.apply "TakeR" [pair]) (.fvar "y")],
      .judgment ⟨"Seen",[pair]⟩,[],none,[]⟩⟩
  {source with blocks := source.blocks.map fun (name,bs) =>
    (name,if name == "Both" then bs ++ [.inferences [clause]] else bs)}

def twoBranches : Option (List (String × Bool)) := do
  let e ← (ParametricDeclarations.assemble bothDefinition).toOption
  let out ← (ParametricDeclarations.read sources e).toOption
  let c := out.declarations
  let d := c.signature
  let scope ← (selectedSources e).toOption
  let left ← atPosition c 5
  let right ← atPosition c 6
  let pair ← atPosition c 7
  let evidence := certificate d pair [left,right]
  let _ : DecidableEq (world d).Names := GuardedFamilies.names d
  let visible (keep : ParametricJoins.Origin → Bool) :=
    Citations.replayAt c (world d) (guards d) scope keep pair.request evidence
  let refs ← Citations.collect (c := c) (B := world d) scope evidence
  return [
    ("cross-branch replay",replay d pair evidence),
    ("ordered sources",refs == [.rule ⟨0,0,false⟩,.rule ⟨2,0,false⟩,.rule ⟨3,0,false⟩]),
    ("swapped child",!replay d pair (certificate d pair [right,left])),
    ("missing first",!visible (·.application != 2)),
    ("missing second",!visible (·.application != 3)),
    ("unused inference",visible (·.application != 1))]

#guard (twoBranches.map fun xs => xs.length == 6 && xs.all Prod.snd) == some true

end

end Mettapedia.Validation.GSLT.DeclarationComposition
