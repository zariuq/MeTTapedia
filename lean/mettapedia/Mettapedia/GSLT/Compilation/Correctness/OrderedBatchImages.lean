module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedBatchInstallation
public import Mettapedia.GSLT.Compilation.Correctness.OrderedNativeTyped

/-! # The three interpretations of the batch rules -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)
open Native (Image)
open Control.OperatorTemplates (term)
open Control.OperatorTemplates.Typing (signature)

def a := Pattern.apply "A" []
def b := Pattern.apply "B" []
def sealedA := Pattern.apply "Seal" [a]
def done := Pattern.apply "Done" []
def vec (xs : List Pattern) := Pattern.collection .vec xs none
def ret (x : Pattern) := Pattern.apply "Return" [x]
def sweep (xs : List Pattern) := Pattern.apply "Sweep" [vec xs]
def finished (xs : List Pattern) := Pattern.apply "Finished" [vec xs]
def grouped (c : String) (x : Pattern) := Pattern.apply c [.lambda none x]

def declare (key : String) (allowed : List Pattern) (copies : Nat) : RelationEnv where
  tuples name request :=
    if name = key ∧ request ∈ allowed.map (fun x => [x]) then List.replicate copies request else []

def source := declare "marked" [a,b] 1
def target := declare "approved" [a,sealedA] 1
def doubled := declare "approved" [a,sealedA] 2
def missing := declare "approved" [a] 1

inductive Phase where
  | direct
  | front
  | back
  deriving DecidableEq

def index (leg : Phase) (i : Nat) :=
  if i = 3 then match leg with | .direct => 2 | .front => 4 | .back => 6
  else if i = 2 then match leg with | .direct => 3 | .front => 5 | .back => 7
  else i

def templates (leg : Phase) : Control.OperatorTemplates.Action :=
  [⟨"B",0,sealedA,by decide⟩,
   ⟨"Step",1,if leg = .back then .apply "Middle" [.bvar 0]
       else .apply "Pair" [.bvar 0,.bvar 0], by cases leg <;> decide⟩,
   ⟨"Return",1,.apply (if leg = .front then "Middle" else "Result") [.bvar 0],
     by cases leg <;> decide⟩,
   ⟨"Sweep",1,if leg = .back then .apply "Pending" [.bvar 0]
       else .apply "Inspect" [a,.bvar 0],by cases leg <;> decide⟩,
   ⟨"Finished",1,.apply (if leg = .front then "Pending" else "Good") [.bvar 0],
     by cases leg <;> decide⟩]

def rename (r : String) := if r = "marked" then "approved" else r
def image (leg : Phase) : Image := ⟨Plan.templates (templates leg) (index leg),rename⟩

def initial (xs : List Pattern) : Bindings := [("xs",vec xs)]
def atX (xs : List Pattern) (x : Pattern) := bindParameter (initial xs) "x" x

def tested (xs : List Pattern) : Witness :=
  .forAll (xs.map fun x => .base (atX xs x))

def nestedTests (xs : List Pattern) : Witness :=
  .forAll (xs.map fun x =>
    .forAll (xs.map fun y => .base (bindParameter (atX xs x) "y" y)))

def leaf (x : Pattern) := Witness.rule 2 [("x",x)] []
def performed (xs : List Pattern) : Witness :=
  .forAll (xs.map fun x => .premiseStep (leaf x) (ret x) [("x",x)] (atX xs x))

def sweepProof (xs : List Pattern) :=
  Witness.rule 3 (initial xs) [tested xs,nestedTests xs,performed xs]

def sample (xs : List Pattern) : Call := ⟨0,sweep xs,sweepProof xs,finished xs⟩

def enclosed (p : Call) : Call :=
  ⟨0,grouped "Box" p.start,
    .rule 0 [("S",p.start)] [.premiseStep p.proof p.finish [("U",p.finish)]
      [("U",p.finish),("S",p.start)]],grouped "Box" p.finish⟩

def apart (x y : Pattern) : Call :=
  let bs : Bindings := [("x",y),("v",x)]
  Call.mk 0 (.apply "Check" [x,y]) (.rule 1 bs [.base bs]) done

def compare (leg : Phase) (p : Call) :=
  letsAt input.definition output.definition
where
  letsAt (l k : LanguageDef.Source) := (
    checkStep source l p.start p.proof == some p.finish,
    Native.accepts .rows (image leg) source l target k p,
    Native.accepts .native (image leg) source l doubled k p,
    Native.accepts .rows (image leg) source l doubled k p,
    Native.accepts .native (image leg) source l missing k p,
    signature l k (templates leg))

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch
