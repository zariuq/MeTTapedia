module

public import Mettapedia.GSLT.Compilation.Correctness.PathRestrictions
public import Mettapedia.Validation.GSLT.GuardedFamilies

/-!
# A heterogeneous path in a selected theory

One equation exposes a source for the first step. The first step
itself has a reflexive path under another binder. The intermediate
type differs from both endpoint types. The very same path is cited
in a rewrite and an inference.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.TypedPaths

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open GuardedFamilies (world names guards Call)
open FamilyFormation (Request)
open FamilyFormation
open FamilyFormation.Paths (Point)
open LbnfDecode (Decode)
open ParametricDecode (Declarations)

variable {H : Sorts} (d : Declarations H)

abbrev Goal := Request d (world d)
abbrev Evidence := Paths.Record d (world d)
abbrev Position := Point d (world d)

def endpoints (q : Goal d) : Option (Position d × Position d) :=
  match Paths.observe d (world d) q with
  | .step x y | .equation x y | .path x y => some (x,y)
  | .ordinary => none

def connect (x y : Position d) : Option (Goal d) :=
  if same : y.scope = x.scope then
    some (Paths.claim d (world d) x.assumptions (.holds .step)
      x.endpoint (same ▸ y.endpoint))
  else none

def onlyChild (c : Call d) : Option (Goal d) := do
  let _ : DecidableEq (world d).Names := names d
  let r := FamilyFormation.Replay.reader d (world d) (guards d) (fun _ _ => True)
  let (_, .invoke q rest) ← r.clause c.request c.citation | none
  let .yield () := rest () | none
  return q

def call (q : Goal d) (proof : Evidence d) : Evidence d :=
  .push q :: proof ++ [.pop ()]

def source (c : Call d) (proof : Evidence d := []) : Evidence d :=
  .enter (.inl (.inl c.citation)) :: proof ++ [.yield ()]

def check (q : Goal d) (proof : Evidence d) : Bool :=
  letI : DecidableEq (world d).Names := names d
  Paths.replay d (world d) (guards d) q proof

def ordinal : FamilyFormation.Replay.Ticket d (world d) → Option Nat
  | .hypothesis _ => none
  | .rule s .. => some s.position.val

structure Trial (d : Declarations H) where
  results : List (String × Bool)
  rewriteClaim : Goal d
  inferenceClaim : Goal d
  rewrite : Evidence d
  inference : Evidence d

def exercise (ctx : ParametricDecode.Context) : Option (Trial ctx.signature) := do
  let d := ctx.signature
  if sort : ParametricDecode.heads ctx.families "Index" = some 0 then
    let index : Ty _ Unit := .con "Index" [] sort
    let visible := [index]
    let eq ← GuardedFamilies.find ctx "Represent" visible
    let kick ← GuardedFamilies.find ctx "Kick" visible
    let ret ← GuardedFamilies.find ctx "Return" visible
    let outer ← GuardedFamilies.find ctx "Release" []
    let circle ← GuardedFamilies.find ctx "Circular" []
    let observe ← GuardedFamilies.find ctx "Observe" visible
    let foreign ← GuardedFamilies.find ctx "Return" visible {useBinder := false}
    let closed ← GuardedFamilies.find ctx "Return" []
    let reflex ← onlyChild d kick
    let request ← onlyChild d outer
    let observed ← onlyChild d observe
    let self ← onlyChild d circle
    let (beginning,finish) ← endpoints d request
    let (middle,_) ← endpoints d ret.request
    let (invented,_) ← endpoints d foreign.request
    let first ← connect d beginning middle
    let falseFirst ← connect d beginning invented
    let falseLast ← connect d invented finish
    let zero : Evidence d := [.enter (.inr []),.yield ()]
    let entering := fun (reverse : Bool) => PathConversion.Use.mk
      [(eq.request,reverse)] kick.request []
    let pass (reverse : Bool) : Evidence d :=
      .enter (.inl (.inr (entering reverse,kick.citation))) ::
      call d eq.request (source d eq) ++ call d reflex zero ++ [.yield ()]
    let via (a b : Goal d) (step : Evidence d) : Evidence d :=
      .enter (.inr [a,b]) :: call d a step ++ call d b (source d ret) ++ [.yield ()]
    let route := via first ret.request (pass false)
    let top (run : Evidence d) := source d outer (call d request run)
    let repeated := source d circle (call d self
      [.enter (.inr [circle.request]),.push circle.request,.yield (),.pop (),.yield ()])
    let rewritten := top route
    let inferred := source d observe (call d observed route)
    return ⟨[
      ("source order",[eq,kick,ret,outer,circle,observe].map (fun c => ordinal d c.citation) ==
        [some 0,some 1,some 2,some 3,some 4,some 5]),
      ("a reflexive path",check d reflex zero),
      ("under two binders",reflex.context.length == 2),
      ("the guarded first rule",check d kick.request (source d kick (call d reflex zero))),
      ("conversion at a step",check d first (pass false)),
      ("wrong equation direction",!check d first (pass true)),
      ("typed route",check d request route),
      ("rewrite with scoped path",check d outer.request rewritten),
      ("inference with typed path",check d observe.request inferred),
      ("invented middle",!check d outer.request (top (via falseFirst falseLast (pass false)))),
      ("missing step",!check d request [.enter (.inr [first]),.yield ()]),
      ("wrong context",!check d request (via first closed.request (pass false))),
      ("changing sorts is not reflexive",!check d request zero),
      ("no circular justification",!check d circle.request repeated)],outer.request,observe.request,rewritten,inferred⟩
  else none

def controls (ctx : ParametricDecode.Context) : Option (List (String × Bool)) :=
  (exercise ctx).map Trial.results

def select (tree : Atom) (name : String) : Decode ParametricDecode.Context := do
  let some ctx := ModuleGrammar.PathSources.read (fun _ => true) (some ([name],[])) ⟨[],tree⟩
    | throw s!"cannot read the declaration family {name}"
  return ctx

def confirm (tree : Atom) : Decode Nat := do
  let ctx ← select tree "TypedPaths"
  let some trial := exercise ctx | throw "missing typed path arguments"
  let failures := trial.results.filter (!·.2)
  unless failures.isEmpty do throw s!"failed {failures.map Prod.fst}"
  let target := some (["TypedPaths"],[])
  let some (_,_,scope) := DeclarationComposition.Citations.layout (fun _ => true) ⟨[],tree⟩
      (fun src => ModuleGrammar.PathSources.choose src target) | throw "missing path declarations"
  let origins := ModuleGrammar.PathSources.citations (c := ctx) (B := world ctx.signature) scope
  let references (indices : List Nat) := indices.map fun i =>
    DeclarationComposition.Reference.rule ⟨0,i,false⟩
  unless origins trial.rewrite == some (references [3,1,0,2]) &&
      origins trial.inference == some (references [5,1,0,2]) do
    throw "the converted path changed a source occurrence"
  if origins trial.rewrite == some (references [3,1,2]) ||
      origins trial.inference == some (references [5,0,1,2]) then
    throw "the route omitted or reordered a supporting equation"
  let d := ctx.signature
  let _ : DecidableEq (world d).Names := names d
  let omitRule (i : Nat) := ModuleGrammar.PathSources.replayAt
    ctx (world d) (guards d) scope (fun o => o.position != i)
  for i in [0,1,2,3] do
    if omitRule i trial.rewriteClaim trial.rewrite then
      throw s!"a path used removed declaration {i}"
  unless omitRule 4 trial.rewriteClaim trial.rewrite &&
      omitRule 5 trial.rewriteClaim trial.rewrite &&
      omitRule 3 trial.inferenceClaim trial.inference do
    throw "removing an unrelated declaration changed this proof"
  return trial.results.length + 11

end Mettapedia.Validation.GSLT.TypedPaths
