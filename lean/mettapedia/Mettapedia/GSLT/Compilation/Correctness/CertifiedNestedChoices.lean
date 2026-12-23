module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedNestedPrograms
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveRanks
import all Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveChoices
import all Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveRecords

/-!
# Eight records of one higher-order judgment

Two independent path proofs are available in each of three child
slots. The middle slot uses the freshly bound variable. A condition
in the parent tests apartness under that same binder. Steps and
equations have distinct menus.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Transfers

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Paths (Mode Lines Chain)
open AuthoredStages.Derived.Ordered (Call)

def leaf (i : Nat) (x : Pattern) := Receipt.rule i [("x",0,x)] []

def proof (i j : Nat) (formal : String) (x : Pattern) :=
  Receipt.rule i [(formal,0,x)] [leaf j x,leaf j (.bvar 0),leaf j x]

def raw := proof 1 0 "z" A
def target := proof 0 1 "w" C
def out : Answer := ⟨"valid",[A]⟩
def reply : Answer := ⟨"accepted",[C]⟩

def appearance := Phase.early.menu
def receiving := Phase.late.menu

def paths (pos selected : Nat) : Item .presentation :=
  (([pos],0,0,.path,0,(T,A),(T,B)),.path selected (chain A selected))

def localApart : Item .presentation :=
  (([],1,0,.apart,1,(T,.bvar 0),(T,A)),.apart)

def equation : Item .presentation :=
  (([],1,1,.holds .equation,0,(T,A),(T,A)),.equation 0 (reflexive A))

def step : Item .presentation :=
  (([],1,2,.holds .step,0,(T,A),(T,B)),.step 0 (witness 0))

def record (i j k : Nat) : Record .presentation :=
  ⟨raw,[localApart,equation,step,paths 0 i,paths 1 j,paths 2 k]⟩

def batch : List (Record .presentation) :=
  [0,1].flatMap fun i => [0,1].flatMap fun j => [0,1].map (record i j)

def candidates : Family.Offers
  | 0 => [[("x",0,A)],[("x",0,.bvar 0)]]
  | _ => [[("z",0,A)]]

def operation : Call :=
  let args := [("x",A)]
  Call.mk 0 (.apply "Ask" [A]) (.rule 2 args [.base args]) (constant "Done")

set_option maxHeartbeats 1500000

theorem single_receipt : appearance.family.query candidates 2 out = [raw] := by
  kernel_reflexivity

theorem all_choices : appearance.expand raw = batch := by kernel_reflexivity

theorem from_search : appearance.all (appearance.family.query candidates 2 out) = batch := by
  rw [single_receipt,Catalog.all,List.flatMap_singleton,all_choices]

theorem eight : batch.length = 8 ∧ batch.Nodup ∧
    batch.map Record.receipt = List.replicate 8 raw := by
  constructor
  · kernel_reflexivity
  constructor
  · decide +kernel
  · kernel_reflexivity

theorem requests_read :
    requests (Numeric.table appearance.family) raw = some ((record 0 0 0).trace.map Prod.fst) := by
  kernel_reflexivity

theorem active : appearance.Active batch := by
  intro p mem
  rw [← all_choices] at mem
  exact ((appearance.expand_iff ..).mp mem).2

theorem same_tuple :
    (appearance.provider batch).tuples "valid" [A] = List.replicate 8 [A] ∧
    (appearance.family.provider [raw]).tuples "valid" [A] = [[A]] := by
  constructor <;> kernel_reflexivity

theorem raw_rank :
    appearance.positions batch (out,record 1 0 1) = [5] ∧
    appearance.family.positions (batch.map Record.receipt) (out,raw) = List.range 8 := by
  constructor <;> kernel_reflexivity

def bad : List (Record .presentation) :=
  [⟨raw,[equation,step,paths 0 0,paths 1 0,paths 2 0]⟩,
   ⟨raw,[localApart,equation,step,paths 0 0,paths 0 0,paths 2 0]⟩,
   ⟨raw,[localApart,equation,step,paths 0 0,paths 2 0,paths 1 0]⟩,
   ⟨raw,[(([],1,0,.apart,0,(T,.bvar 0),(T,A)),.apart),
      equation,step,paths 0 0,paths 1 0,paths 2 0]⟩,
   ⟨raw,[localApart,equation,step,paths 0 0,
      ((paths 1 0).1,.path 0 (chain A 1)),paths 2 0]⟩,
   ⟨raw,[localApart,equation,step,paths 0 0,
      ((paths 1 0).1,.path 1 (chain A 0)),paths 2 0]⟩,
   ⟨raw,[localApart,(equation.1,.equation 0 []),step,paths 0 0,paths 1 0,paths 2 0]⟩,
   ⟨raw,[localApart,equation,(step.1,.step 0 (witness 1)),paths 0 0,paths 1 0,paths 2 0]⟩]

theorem refused :
    bad.map Record.receipt = List.replicate 8 raw ∧
    bad.map appearance.issue = List.replicate 8 none := by
  constructor <;> kernel_reflexivity

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Transfers
