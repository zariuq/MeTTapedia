module

public import Mettapedia.GSLT.Compilation.Correctness.MovementSelections
public import Mettapedia.Validation.GSLT.TypedPaths
public import Mettapedia.Validation.GSLT.SelectedFamilies

/-!
# Replaying equations, steps and judgments at linked source sites

A guarded equation and a scoped rewrite both require the same pair of
steps. One relation is explicitly assumed at the root and must remain
visible through the scoped request. A second example tests transport
of a path-bearing rule through an export and a constructor replacement.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.MovementProofs

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open GuardedFamilies (world names guards Call basic)
open TypedPaths (Goal Evidence source call onlyChild check ordinal)
open LbnfDecode (Decode)
open ParametricDecode (Declarations Context)

variable {H : Sorts} (d : Declarations H)

def pair (c : Call d) : Option (Goal d × Goal d) := do
  let _ : DecidableEq (world d).Names := names d
  let r := FamilyFormation.Replay.reader d (world d) (guards d) (fun _ _ => True)
  let (_, .invoke q first) ← r.clause c.request c.citation | none
  let .invoke p rest := first () | none
  let .yield () := rest () | none
  return (q,p)

def assume (goal : Goal d) (fact : Goal d) : Option (Goal d) := do
  if e : fact.context = goal.context then
    return {goal with hypotheses := [e ▸ fact.conclusion]}
  none

def under (r : Call d) (frame : Goal d) : Option (Call d) := do
  if e : frame.context = r.request.context then
    return {r with request := {r.request with hypotheses := e ▸ frame.hypotheses}}
  none

def route (d : Declarations H) (goal : Goal d) (left right : Call d) : Option (Evidence d) := do
  let a ← under d left goal
  let b ← under d right goal
  return .enter (.inr [a.request,b.request]) :: call d a.request (source d a) ++
    call d b.request (source d b) ++ [.yield ()]

def guarded (ctx : Context) : Option (List (String × Bool)) := do
  let d := ctx.signature
  if valid : ParametricDecode.heads ctx.families "Expr" = some 0 then
    let expr : Ty _ Unit := .con "Expr" [] valid
    let eq ← GuardedFamilies.find ctx "Expose" []
    let release ← GuardedFamilies.find ctx "Release" []
    let left ← GuardedFamilies.find ctx "Validate" []
    let right ← GuardedFamilies.find ctx "Confirm" []
    let opened ← GuardedFamilies.find ctx "Validate" [expr]
    let finish ← GuardedFamilies.find ctx "Confirm" [expr]
    let (allowed,_) ← pair d eq
    let underEq := {eq with request := ← assume d eq.request allowed}
    let underRule := {release with request := ← assume d release.request allowed}
    let (first,path) ← pair d underEq
    let (next,branch) ← pair d underRule
    let fixed ← route d path left right
    let localRun ← route d branch opened finish
    let leaf (i : Nat) : Evidence d := [.enter (.inl (.inl (.hypothesis i))),.yield ()]
    let run (root : Call d) (h goal : Goal d) (evidence : Evidence d) (slot : Nat) :=
      source d root (call d h (leaf slot) ++ call d goal evidence)
    let eqProof := run underEq first path fixed 0
    let stepProof := run underRule next branch localRun 0
    return [
      ("positions",[eq,left,right,release].map (fun c => ordinal d c.citation) ==
        [some 0,some 1,some 2,some 3]),
      ("a conditional equation",check d underEq.request eqProof),
      ("an unscoped path",path.context.isEmpty),
      ("a rewrite requiring a scoped path",check d underRule.request stepProof),
      ("scoped path under a hypothesis",branch.context.length == 1 && branch.hypotheses.length == 1),
      ("no hypothesis",!check d eq.request eqProof),
      ("wrong assumption",!check d underEq.request (run underEq first path fixed 1)),
      ("lost binder",!check d underRule.request (run underRule next branch fixed 0)),
      ("unproved intermediate",!check d path
        [.enter (.inr [left.request,right.request]),.yield ()])]
  else none

def filled (ctx : Context) (label : String) (data : Selected.Bindings ctx.signature []) :
    Option (Call ctx.signature) := do
  let d := ctx.signature
  let i ← ParametricSource.position (fun c => c.body.label == label) d.rules
  let [site] := SortEnumeration.sites ctx.families d i 0 | none
  Selected.instantiate d site [] data

def graph (ctx : Context) (targetSort targetName : String) : Option (List (String × Bool)) := do
  let d := ctx.signature
  if valid : ParametricDecode.heads ctx.families "Level" = some 0 then
    let level : Ty _ Unit := .con "Level" [] valid
    let zero ← GuardedFamilies.nullary d (Γ := []) level "Zero"
    let inputs : Selected.Bindings d [] := [("n",⟨level,zero⟩)]
    let prime ← filled ctx "Prime" []
    let complete ← filled ctx "Complete" inputs
    let observe ← filled ctx "Observe" inputs
    let child ← onlyChild d complete
    let underlying ← onlyChild d observe
    let proof : Evidence d := .enter (.inr [prime.request]) ::
      call d prime.request (source d prime) ++ [.yield ()]
    let callProof := source d complete (call d child proof)
    let (a,b) ← TypedPaths.endpoints d prime.request
    if existsType : ParametricDecode.heads ctx.families targetSort = some 0 then
      let t : Ty _ Unit := .con targetSort [] existsType
      let expected ← Selected.construct d targetName t [] (Γ := []) zero
      let _ : DecidableEq (world d).Names := names d
      let _ : DecidableEq (Goal d) := PremiseValues.sourceRequestEq d (world d)
      let endpoint := FamilyFormation.Paths.claim d (world d) [] (.holds .step)
        ⟨t,expected⟩ ⟨t,expected⟩
      let desired := (TypedPaths.endpoints d endpoint).map Prod.snd
      return [
        ("source positions",[observe,prime,complete].map (fun c => ordinal d c.citation) ==
          [some 0,some 1,some 4]),
        ("tagged endpoints",a.scope.isEmpty && b.scope.isEmpty),
        ("transported constructor",desired.any fun p =>
          FamilyFormation.Paths.identity d (world d) p == FamilyFormation.Paths.identity d (world d) b),
        ("ordinary path",check d complete.request callProof),
        ("judgment depending on the path",check d observe.request
          (source d observe (call d underlying proof))),
        ("reflexivity cannot invent a step",!check d complete.request
          (source d complete (call d child [.enter (.inr []),.yield ()]))),
        ("wrong rule occurrence",!check d complete.request
          (source d observe (call d underlying proof)))]
    else none
  else none

def select (tree : Atom) (name : String) : Decode ModuleGrammar.Movements.Assembly := do
  let src ← Movements.read tree [name]
  ModuleGrammar.Movements.select ⟨[],src⟩ 0

def verify (tree : Atom) (name : String)
    (test : Context → Option (List (String × Bool))) : Decode Nat := do
  let assembled ← select tree name
  let some results := test assembled.typed | throw s!"an instance of {name} did not form"
  let wrong := results.filter (!·.2)
  unless wrong.isEmpty do throw s!"{name} failed {wrong.map Prod.fst}"
  return results.length

def both (images graphTree : Atom) : Decode Nat := do
  let a ← verify images "TypedPaths" TypedPaths.controls
  let b ← verify images "PathTarget" guarded
  let c ← verify graphTree "Target" (fun ctx => graph ctx "Term" "Done")
  let d ← verify graphTree "Extended" (fun ctx => graph ctx "Value" "Ready")
  return a + b + c + d

end Mettapedia.Validation.GSLT.MovementProofs
