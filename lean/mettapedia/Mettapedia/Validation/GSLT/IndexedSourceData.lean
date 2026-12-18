module

public import Mettapedia.Validation.GSLT.IndexedSource

/-!
# Open and closed controls for indexed data

Check a changing vector index, branching replies, an equation before a
step, and substitutions under dependent binders. Corrupted evidence
retains the original source declarations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.IndexedSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.Compilation.Correctness.IndexedSource
open Mettapedia.GSLT.Compilation.Correctness.IndexedSource.Execution
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RewriteRule)
open ModuleSource (ModuleData)

def nat : Expr 0 := lit "Nat"
def zero : Expr 0 := lit "Zero"
def one : Expr 0 := app "Succ" [zero]
def empty := app "Nil" [nat]
def vector (n : Expr 0) := app "Vector" [nat,n]
def cons (n x xs : Expr 0) := app "Cons" [nat,n,x,xs]
def tagged (n : Expr 0) := app "TaggedValue" [n]
def tag (n : Expr 0) := app "Tag" [n]

def declarations := ["Nat","Zero","Succ","ZeroAlias","Vector","Nil","Cons","Pad",
  "TaggedValue","Tag","SourceTag","Marker","Mark"]
def rules := ["AddZero","Next","Payload"]

def ignored (p : Program) (arg : Pattern) : Bool :=
  let zero := Pattern.apply "Zero" []
  let rhs := Pattern.apply Pattern.evalHead [.lambda (some "unused") zero,arg]
  let rule : RewriteRule := ⟨"Ignore",[],[],zero,rhs,none⟩
  (issue p.entry .step p.forms p.fuel rule).toOption.isSome

def families (p : Program) : Result Unit := do
  inventory p declarations rules ["Alias@0"]
  unless ignored p (.apply "Zero" []) do throw "a well-typed unused argument was refused"
  if ignored p (.apply "Succ" [.apply "Nil" [.apply "Nat" []]]) then
    throw "an ill-typed operand disappeared before checking"
  let single := cons zero zero empty
  let changed := cons zero one empty
  let first ← closed p "AddZero" []
  run .nil first ⟨empty,vector zero⟩ ⟨single,vector one⟩
  noStep .nil first ⟨empty,vector zero⟩ ⟨single,vector zero⟩
  let next ← closed p "Next" []
  let payload ← closed p "Payload" [nat,zero,zero,empty,one]
  let child := (next.citation.result,record next [])
  run .nil payload ⟨single,vector one⟩ ⟨changed,vector one⟩ [child]
  let altered := record payload [(first.citation.result,record first [])]
  if check p .nil payload.citation.result altered then throw "changed payload child replayed"
  let path : Query 0 := .path ⟨empty,vector zero⟩ ⟨changed,vector one⟩
  let a := first.citation.result
  let b := payload.citation.result
  let history : Record p (n := 0) := [.enter (.inr [a,b]),.push a] ++ record first [] ++
    [.pop (),.push b] ++ record payload [child] ++ [.pop (),.yield ()]
  let some proof := path.suggest p.entry .nil p.fuel | throw "path endpoints did not check"
  unless accept p .nil path proof history do throw "the heterogeneous path failed"
  let equality ← closed p "Alias@0" [] .equation
  let law := equality.citation.result
  let via : Record p (n := 0) :=
    [.enter (.inl (.inr (⟨[(law,false)],next.citation.result,[]⟩,next))),.push law] ++
      record equality [] ++ [.pop (),.test,.yield ()]
  let displayed : Query 0 := .step ⟨lit "ZeroAlias",nat⟩ ⟨one,nat⟩
  unless check p .nil displayed via do throw "equation at the input did not replay"
  if check p .nil next.citation.result via then throw "the changed equation boundary replayed"
  let some level := p.entry.read (.name "Higher") | throw "missing universe"
  unless (p.entry.prove p.fuel .nil (lit "Marker") level).isSome do
    throw "the declared universe did not type the family"
  if (p.entry.prove p.fuel .nil (lit "Marker") (.head (.sort Tower.zero))).isSome then
    throw "the declared universe collapsed to Type"

def branches (p : Program) : Result Unit := do
  inventory p (declarations ++ ["Request","Seed","Choice","Probe","Lookup"])
    (rules ++ ["ChooseZero","ChooseOne","TagChoice","Relay","AdvanceTagged","LookupTag"]) ["Alias@1"]
  let request : Expr 0 := lit "Request"
  let seed : Point 0 := ⟨lit "Seed",request⟩
  let target := fun i => Point.mk (tag i) (tagged i)
  let pickZero ← closed p "ChooseZero" []
  let pickOne ← closed p "ChooseOne" []
  let replyZero ← closed p "TagChoice" [zero]
  let replyOne ← closed p "TagChoice" [one]
  let first := (pickZero.citation.result,record pickZero [])
  let second := (pickOne.citation.result,record pickOne [])
  run .nil replyZero seed (target zero) [first]
  run .nil replyOne seed (target one) [second]
  if check p .nil replyOne.citation.result (record replyOne [first]) then
    throw "a guard returned the other index"
  let relay ← closed p "Relay" [one]
  run .nil relay ⟨lit "Probe",request⟩ (target one)
    [(replyOne.citation.result,record replyOne [second])]
  let lookup ← closed p "LookupTag" [one,one]
  let advance ← closed p "AdvanceTagged" [one]
  run .nil lookup ⟨app "Lookup" [one],request⟩ (target one)
    [(advance.citation.result,record advance [])]
  let wrong ← closed p "LookupTag" [one,zero]
  if check p .nil wrong.citation.result (record wrong [(advance.citation.result,record advance [])]) then
    throw "an off-index premise was used for lookup"

def operations (p : Program) : Result Unit := do
  inventory p (declarations ++ ["Pick","PickNested","Retain","Close"])
    (rules ++ ["Read","ReadNested","RetainBody"]) ["Alias@1"]
  let identity : Expr 0 := .lam (.lam (.var 0))
  let indexed : Expr 0 := .lam (.lam (app "Tag" [.var 1]))
  let constant : Expr 0 := .lam (.lam (app "Tag" [lit "Zero"]))
  let sectionAt : Expr 0 := .lam (app "Tag" [.var 0])
  let result := Point.mk (tag zero) (tagged zero)
  let direct ← closed p "Read" [zero,sectionAt]
  run .nil direct ⟨app "Pick" [zero,sectionAt],tagged zero⟩ result
  for f in [identity,indexed] do
    let nested ← closed p "ReadNested" [zero,f,tag zero]
    run .nil nested ⟨app "PickNested" [zero,f,tag zero],tagged zero⟩ result
  unless (named p .nil p.fuel .step "ReadNested" [zero,constant,tag zero]).isEmpty do
    throw "a constant in the outer fibre passed as a section"
  unless (named p .nil p.fuel .step "ReadNested" [zero,identity,tag one]).isEmpty do
    throw "a term at a different index passed as an argument"
  let retain ← closed p "RetainBody" [one,identity]
  let input := Point.mk (app "Retain" [one,identity]) (tagged one)
  run .nil retain input ⟨app "Close" [one,.lam (.var 0)],tagged one⟩
  noStep .nil retain input ⟨app "Close" [one,.lam (app "Tag" [lit "Zero"])],tagged one⟩

def data (lib : Library) (m : ModuleData) : Result Unit := do
  families (← prepare lib m)
  let growth ← prepareAt lib m "Growing"
  inventory growth declarations (rules ++ ["Grow"]) ["Alias@1"]
  let first := cons zero zero empty
  let grow ← closed growth "Grow" [nat,zero,zero,empty]
  run .nil grow ⟨first,vector one⟩ ⟨cons one zero first,vector (app "Succ" [one])⟩
  branches (← prepareAt lib m "Branches")
  let equality ← prepareAt lib m "WithEquality"
  inventory equality declarations rules ["Alias@1","Forget@2"]
  let forget ← closed equality "Forget@2" [nat,one] .equation
  unless check equality .nil (.law ⟨app "Pad" [nat,one],vector zero⟩ ⟨empty,vector zero⟩)
      (record forget []) do throw "the forgetful equation did not replay"
  operations (← prepareAt lib m "Operations")

end Mettapedia.Validation.GSLT.IndexedSource
