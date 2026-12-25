module

public import Mettapedia.GSLT.Compilation.Correctness.DeclarationFamilies

/-! # Typed visits under local and quantified premises -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ScopedInstantiations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open ModuleGrammar (Entry)
open AuthoredCompilation (Family)

def atom (name : String) : Pattern := .apply name []
def app (name : String) (p : Pattern) := Pattern.apply name [p]
def term := TypeExpr.base "Term"
def boundary := ContextualReduction.Judgment.mk .empty [] term term

/-- The receiving term has two binders with the same label. The
argument in the reply is the older of the two, never the newer one. -/
def weaken (a : Family) : Decode Nat := do
  let input := atom "Ready"
  let [⟨w,t,visits⟩] := a.search .empty boundary input 2
    | throw "expected a single weakening"
  let result := fun i =>
    app "Answer" (.lambda (some "a") (app "Lam" (.lambda (some "a") (.bvar i))))
  let replay := fun u vs => (a.replay .empty boundary input w u vs).run 2
  unless t == result 1 && (visits.map (·.position.val)) == [3,0] &&
    replay t visits && !replay (result 0) visits && !replay t visits.reverse do
    throw "the reply changed its binding position or citation"
  return visits.length

/-- There are two independent local answers. Exchanging their
derivations changes which occurrence justified the caller. -/
def members (a : Family) : Decode Nat := do
  let under := fun ys =>
    app "Under" (.lambda none (app "Bag" (.collection .hashBag ys none)))
  let first := app "Pass" (.bvar 0)
  let second := app "Pass" (atom "A")
  let input := under [first,second]
  let [⟨w,t,visits⟩] := a.search .empty boundary input 2
    | throw "expected a single quantified derivation"
  let .rule k cs [.forAll [x,y]] := w | throw "expected two member derivations"
  let replay := fun proof => (a.replay .empty boundary input proof t visits).run 2
  unless t == atom "Ok" && (visits.map (·.position.val)) == [2,0,0] &&
    replay w && !replay (.rule k cs [.forAll [y,x]]) && !replay (.rule k cs [.forAll [x,x]]) &&
    !replay (.rule k cs [.forAll [x]]) do throw "the member replies lost their positions"
  unless (a.search .empty boundary (under [first,atom "B"]) 2).isEmpty do
    throw "a member with no step obtained a reply"
  return visits.length

/-- A bare bag is eligible by result sort. A declaration marked
wrapped stays explicit even in the same signature. Both endpoints of the
root step are written as literals, so they share their operation: both
are plain bags, or both are compositions. -/
def carriers (a : Family) : Decode Nat := do
  let offered := a.source.literals.terms.filterMap fun op =>
    if CollectionViews.kind op == some .hashBag then some op.label else none
  unless offered.length == 2 && offered.contains "Par" && offered.contains "Join" do
    throw s!"unexpected bag notations {offered}"
  let roles := ResolvedCollections.table a.source.literals a.reading 0
  let sorts := [TypeExpr.base "Proc", .collection .hashBag (.base "Proc")]
  let pairs := roles.map fun v => (v.result.formation.input,v.result.formation.output)
  unless pairs.length == 2 && sorts.all (fun s => pairs.contains (s,s)) do
    throw s!"incorrect endpoint choices {reprStr pairs}"
  let names := roles.map fun v => v.offer.annotations.collections.map fun x =>
    x.map fun i => (a.source.literals.terms.get i).label
  unless names.all (fun labels => labels.all (fun x => x.isNone || x == some "Par")) do
    throw "a guard or wrapped choice was treated as process composition"
  return roles.length

/-- An unknown supplied in a request is chosen by the caller. Even if
its sole occurrence is inside a named lambda, lifting an ambient #0
must give #1 there. A local #0 would reverse the two quantifiers. -/
def caller (a : Family) : Decode Nat := do
  let cases := [("BadScopeDirect", "Same", true),("BadScopeIndirect", "IndirectInner", false)]
  let visits := ResolvedCollections.table a.source.literals a.reading 0
  for (label,head,direct) in cases do
    let [v] := visits.filter (·.result.source.left == atom label)
      | throw s!"expected a unique reading for {label}"
    let r := v.result.source
    let [.congruence source _] := r.premises | throw s!"expected a step at {label}"
    let some ([],.base "Node") := v.result.formation.locals.lookup "x"
      | throw s!"{label} captured an input below the caller"
    let sent := fun x => Inputs.schematic.send (Inputs.schematic.start r) [("x",x)] 0 source
    let target := fun x => app "Forall" (.lambda (some "a") (.apply head
      (if direct then [.bvar 0,x] else [x,.bvar 0])))
    unless sent (atom "C") == some (target (atom "C")) &&
        sent (.bvar 0) == some (target (.bvar 1)) && sent (.bvar 0) != some (target (.bvar 0)) do
      throw s!"{label} changed the binding site of the input"
  return cases.length

/-- The scope is ambiguous on the binding side. Neither end supplies
an injective use from which to recover the implicit body. -/
def shadowed (a : Family) : Decode Nat := do
  let [i] := List.finRange a.signature.equations.length | throw "expected one equation"
  let q := a.signature.equations.get i
  let origins := a.source.value.entries.filterMap fun item =>
    match item.body with
    | .equation _ => some item.origin.name
    | _ => none
  unless origins == ["Shadowed"] do throw s!"incorrect equation {origins}"
  let none := q.bindings | throw "this equation should have implicit arguments"
  let .ok named := CoreReduction.presentEquation a.signature q
    | throw "the implicit occurrence check did not run"
  unless !ResolvedEquations.recoverable q named &&
    (ResolvedEquations.atLevel a.source.literals a.reading i 0).isEmpty do
    throw "an implicit application was inverted on repeated arguments"
  return 1

end Mettapedia.Validation.GSLT.ScopedInstantiations
