module

public import Mettapedia.GSLT.Compilation.Correctness.SetAddresses
public meta import Mettapedia.GSLT.Compilation.Correctness.SetAddresses
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredFormationSites
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepWitnessEquality

/-! # Repeated choices, open arguments and set addresses -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.CollectionAlternatives

open Mettapedia.OSLF.MeTTaIL Syntax
open ReferenceStep (Witness witnessEq)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open ModuleGrammar (Entry)
open ResolvedCollections

local instance : DecidableEq Witness := witnessEq

def atom (name : String) : Pattern := .apply name []
def under (name : String) (p : Pattern) := Pattern.apply name [.lambda none p]
def bag (xs : List Pattern) : Pattern := .collection .hashBag xs none
def item := TypeExpr.base "Item"
def seed := atom "Seed"
def output := atom "Chosen"

def inspect (e : Entry) : Decode Nat := do
  let a ← AuthoredCompilation.Family.read e []
  let j := ContextualReduction.Judgment.mk .empty [] item item
  let heads := ["Select","Mark","UseBoth","WrongHead","Under","Remainder"]
  unless a.signature.rewrites.map (·.name) == heads do throw "different source ordinals"
  let roles := table a.source.literals a.reading 0
  let counts := heads.map fun head => (roles.filter (fun v => v.result.source.name == head)).length
  -- The other side of Select has the sort Item. So its literal is read with an
  -- operation of this sort, not as a plain collection.
  unless counts == [2,1,1,1,2,2] do throw s!"unexpected formation counts {counts}"
  let run := a.search .empty j
  let [⟨w,t,visits⟩] := run (atom "Both") 2 | throw "expected one proof of Both"
  let child := Witness.premiseStep (.rule 0 [] []) output [] []
  unless t == output && decide (w = .rule 2 [] [child,child]) do
    throw "the two selections must both cite Select"
  let [root,first,second] := visits | throw "expected three visits"
  let names (o : a.Offer) := o.annotations.collections.map fun x =>
    x.map fun k => (a.source.literals.terms.get k).label
  unless (visits.map fun v => v.position.val) == [2,0,0] &&
    names first == [some "Group"] && names second == [some "More"] do
    throw "the calls did not retain their separate operations"
  let replay := fun vs => (a.replay .empty j (atom "Both") w t vs).run 2
  unless replay visits && !(replay [root,first,first]) && !(replay [root,second,second]) &&
    !(replay [root,second,first]) && !(replay [root,first]) do
    throw "a child could be omitted, exchanged or borrowed from another site"
  unless (run (atom "Cross") 2).isEmpty do throw "a Group-only rule fired on More"
  for name in ["Group","More"] do
    let atOp := fun xs => Pattern.apply name [bag xs]
    let letter := Pattern.bvar 0
    let openTerm := under "Keep" (.bvar 1)
    -- The outer abstraction belongs to the rule. The interior
    -- abstraction comes from the matched argument, with its own label.
    let keep := fun t => Pattern.apply "Keep" [.lambda (some "x") t]
    let selected := keep openTerm
    let leftover := keep (.apply "Pack" [bag [letter]])
    for reverseOrder in [false,true] do
      let place := fun a b => if reverseOrder then atOp [b,a] else atOp [a,b]
      for (src,want,wrong) in [
          (under "Box" (place letter openTerm),selected,keep (under "Keep" letter)),
          (under "Wrap" (place seed letter),leftover,keep (.apply "Pack" [bag [seed]]))] do
        let [⟨proof,out,data⟩] := run src 1 | throw s!"expected one scoped result for {reprStr src}"
        let agrees := fun y => (a.replay .empty j src proof y data).run 1
        unless out == want && agrees want && !(agrees wrong) do
          throw s!"changed scope in {name} at {reprStr src}"
  return roles.length

open SetAddresses

-- An isolated member can be kept by restoring the erased singleton.
-- In a larger set the same selection has a direct member position.
#guard (addresses {0} [0,0]).card == 4
#guard (leaving {0} [0,0] {0}).card == 3
#guard (leaving {0} [0,0] ∅).card == 1
#guard (addresses {0,1} [0,0]).card == 12
#guard (decode {0} 2 ⟨.singleton,[1,0]⟩).isSome
#guard (decode {0} 2 ⟨.member 0 true,[1,0]⟩).isNone
#guard (decode {0,1} 2 ⟨.member 0 true,[1,0]⟩).isSome
#guard (decode {0,1} 2 ⟨.group [(0,true)],[1,0]⟩).isNone
#guard (decode {0,1} 2 ⟨.singleton,[1,0]⟩).isNone

-- A repeated read keeps the first occurrence available.
#guard consume 2 {0,1} [1,0] == some ([0,0],{1},[])
#guard consume 2 {0,1} [0,0] == some ([0,1],∅,[])
#guard consume 2 {0,1} [0] == none
#guard (addresses {0,1,2} [0,1]).card == 48
#guard (addresses {0,1,2} [0,1,0]).card == 48
#guard (leaving {0,1,2} [0,1] {2}).card == 3
#guard (leaving {0,1,2} [0,1] {0,2}).card == 9
#guard (leaving {0,1,2} [0,1] {0,1,2}).card == 27
#guard (leaving {0,1,2} [0,1] {0,1}).card == 0
#guard (decode {0,1} 2 ⟨.group [(0,false),(1,false)],[0,0]⟩).isNone
#guard (decode {0,1} 2 ⟨.group [(1,true),(0,false)],[0,0]⟩).isNone
#guard (decode {0,1} 2 ⟨.group [(0,true),(1,false)],[0,0]⟩).isSome

end Mettapedia.Validation.GSLT.CollectionAlternatives
