module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSplitOpen
public import Mettapedia.GSLT.LanguageDef.TypingInversion
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop

/-!
# The sort data at the installed SplitRequests sites

The open assignment is used as the second field of Pair inside
the lambda in Box. Read the actual constructor interface and all
the selected rule formations from the installation. The binder
of Body contributes exactly one additional T at both local slots.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob.Verified

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open AuthoredCompilation (Declaration)
open TypedOccurrences (Formation Demand)

def T := TypeExpr.base "T"

def one := [TermParam.simple "x" T]
def two := one ++ [.simple "y" T]
def three := TermParam.simple "v" T :: two
def binder := [TermParam.abstractionNamed (some "v") "p" (.arrow T T)]

def schema (d : Declaration) :=
  d.language.terms.map (fun r => (r.label,r.category,r.params))

def constructors : List (String × String × List TermParam) :=
  [("A","T",[]),("B","T",[]),("Seal","T",one),("Done","T",[]),("Box","T",binder),
   ("Check","T",[.simple "v" T,.simple "y" T]),("Step","T",one),("Return","T",one),
   ("Pair","T",two),("Mid","T",one),("Result","T",one),
   ("Run","T",three),("Out","T",three),("Start","T",three),("Pending","T",three),("End","T",three)]

def ticket (d : Declaration) (i : Nat) : ModuleReplay.Offer d.installation.receiver :=
  let u := (ParametricImports.ordinarySort (ParametricDecode.heads
    d.installation.receiver.source.families) T).toOption.toList
  {position := i,supplied := if i=0 then u++u else []}

def description (d : Declaration) (i : Nat) : Option Formation :=
  (ModuleReplay.accept _ (ticket d i)).map (fun x => x.result.formation)

def bindingSite : Formation := ⟨T,T,[("S",[T],T),("U",[T],T)],[.call [T] T T]⟩
def apartSite : Formation := ⟨T,T,[("v",[],T),("y",[],T)],[.fresh]⟩
def leaf : Formation := ⟨T,T,[("x",[],T)],[]⟩

def row (l : Leg) : Formation :=
  let call := Demand.call [] T T
  let query := Demand.relation [T]
  let ds := match l with
    | .source => [call,call,query,query]
    | .early => [call,call,query]
    | .late => [call,query]
  Formation.mk T T [("v",[],T),("x",[],T),("y",[],T)] ds

def formations := [bindingSite,apartSite,leaf,row .source,leaf,leaf,row .early,row .late]

set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem terms : schema entry = constructors := by
  apply Option.some.inj
  rw [← Option.map_some (f := schema),← installed_eq]
  kernel_reflexivity

theorem selected : (List.range 8).map (description entry) = formations.map some := by
  apply Option.some.inj
  rw [← Option.map_some (f := fun d => (List.range 8).map (description d)),← installed_eq]
  kernel_reflexivity

theorem retained : ModuleReplay.retains entry.source entry.installation.receiver
    ((List.range 8).map (ticket entry)) := by
  apply Option.some.inj
  rw [← Option.map_some (f := fun d : Declaration => ModuleReplay.retains d.source
    d.installation.receiver ((List.range 8).map (ticket d))),← installed_eq]
  kernel_reflexivity

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob.Verified
