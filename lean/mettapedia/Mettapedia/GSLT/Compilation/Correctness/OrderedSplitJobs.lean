module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSplitStage
public import Mettapedia.GSLT.Compilation.Correctness.OrderedBatchTyped

/-!
# Separate receiving paths under one shared binder

Step copies its argument and moves through Mid. Apart takes one
commitment. Two equal guard occurrences are assigned to different
phases by their positions. The duplicated guard can also be routed
in the opposite order without changing a receiving witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native (Image Layout Schedule)

open Batch (b)
open Batch.Phase (direct front back)

def v := Pattern.fvar "external"
def x := Pattern.bvar 0
def y := b
def bindings : Bindings := [("x",x),("y",y),("v",v)]
def args (op : String) := Pattern.apply op [v,x,y]

def slow : Call := ⟨0,.apply "Step" [x],.rule 2 [("x",x)] [],.apply "Return" [x]⟩

def quick : Call :=
  let bs : Bindings := [("y",y),("v",v)]
  Call.mk 0 (.apply "Check" [v,y]) (.rule 1 bs [.base bs]) Batch.done

def joint : Call :=
  let ws := [Witness.premiseStep slow.proof slow.finish [("x",x)] bindings,
    Witness.premiseStep quick.proof quick.finish [] bindings,
    .base bindings,.base bindings]
  Call.mk 1 (args "Run") (.rule 3 bindings ws) (args "Out")

def original := Batch.enclosed joint

def images (leg : Batch.Phase) : Control.OperatorTemplates.Action :=
  [⟨"Run",3,.apply (if leg = back then "Pending" else "Start") [.bvar 0,.bvar 1,.bvar 2],
      by cases leg <;> decide⟩,
   ⟨"Out",3,.apply (if leg = front then "Pending" else "End") [.bvar 0,.bvar 1,.bvar 2],
      by cases leg <;> decide⟩,
   ⟨"B",0,Batch.sealedA,by decide⟩,
   ⟨"Step",1,if leg = back then .apply "Mid" [.bvar 0]
       else .apply "Pair" [.bvar 0,.bvar 0], by cases leg <;> decide⟩,
   ⟨"Return",1,.apply (if leg = front then "Mid" else "Result") [.bvar 0],
      by cases leg <;> decide⟩]

def site (leg : Batch.Phase) (i : Nat) :=
  if i = 3 then (if leg = front then 6 else 7)
  else if i = 2 then (if leg = front then 4 else 5) else i

def image (leg : Batch.Phase) : Image :=
  ⟨Plan.templates (images leg) (site leg),Batch.rename⟩

def use (leg : Batch.Phase) (guardAt : Nat) : Layout :=
  ⟨image leg,fun i n => i != 3 || n == 0 || (decide (leg = front) && n == 1) || n == guardAt⟩

def route (i j : Nat) : Schedule :=
  ⟨(image direct).plan.term,(image direct).plan.natural,[use front i,use back j]⟩

def chosen := route 2 3
def swapped := route 3 2
def reused := route 2 2

def wrongImages : Control.OperatorTemplates.Action :=
  ⟨"Step",1,.apply "Return" [.bvar 0],by decide⟩ :: (images back).filter (·.symbol != "Step")

def wrong : Schedule :=
  let bad := Plan.templates wrongImages (site back)
  { chosen with phases := [use front 2,{use back 3 with image := ⟨bad,Batch.rename⟩}] }

def exteriorImages : Control.OperatorTemplates.Action :=
  ⟨"Step",1,.apply "Pair" [Batch.a,.bvar 0],by decide⟩ ::
    (images direct).filter (·.symbol != "Step")

def exterior : Schedule :=
  let d := Plan.templates exteriorImages id
  {chosen with term := d.term,natural := d.natural}

def first := (use front 2).send original
def last := (use back 3).send original

def split (l : LanguageDef.Source) (r : Schedule) (env : RelationEnv := Batch.target) :=
  Schedule.accepts .rows r Batch.source l env l original

def visit (env : RelationEnv) (c : Call) : (stage env).Visit :=
  ⟨⟨.ofList [("external",.base "T")],[],.base "T",.base "T"⟩,c.start,c.proof,c.finish,
    Batch.tickets entry c⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split
