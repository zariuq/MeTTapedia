module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedFibrePrograms
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedReplySlots
import all Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveChoices
import all Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveRecords

/-!
# A bag collision that moves the support of a firing

In each comparison there are two visible replies, both with empty
extension. Matching the literal doubleton returns the first proof
twice. Matching the mixed bag returns each proof once. The receiver
checks a held argument and returns each proof once in either case.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Bags

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open AuthoredStages.Derived.Ordered (Call)
open Paths (Mode)

def change : Change where
  image := ⟨.templates [⟨"A",0,C,by decide +kernel⟩,⟨"B",0,C,by decide +kernel⟩] id,id⟩
  inference := id

def merge := Image.along .presentation change

def record (slot path : Nat) (x : Pattern) : Record .presentation :=
  ⟨.rule slot [] [],
   [(([],slot,0,.path,0,(T,x),(T,done)),.path path (chain x path))]⟩

def selected (mixed : Bool) : List (Record .presentation) :=
  if mixed then [record 2 0 A,record 3 1 B] else [record 0 0 A,record 1 1 B]

def source := Phase.source.menu
def target := Phase.receiver.menu

def question (i : Phase) (mixed : Bool) : Query :=
  let v := bag (i.value 0) (i.value (if mixed then 1 else 0))
  let bs := [("box",v)]
  Query.mk (Inputs.schematic.start (i.query mixed)) bs "mark" [i.argument mixed] bs

def operation (mixed : Bool) : Call :=
  let b := if mixed then bag A B else bag A A
  let bs := [("box",b)]
  Call.mk 0 (.apply "Ask" [b]) (.rule (if mixed then 3 else 2) bs [.base bs]) done

def before (mixed : Bool) := source.replies (selected mixed) (question .source mixed)
def after (mixed : Bool) := target.replies ((selected mixed).map merge.send) (question .receiver mixed)

def widths (a : Catalog) (ps : List (Record a.mode)) (q : Query) :=
  (a.candidates ps q).map fun x => (q.block x.2).length

set_option maxHeartbeats 1500000

theorem issued (mixed : Bool) :
    transport .rows source target merge (selected mixed) (operation mixed) := by
  cases mixed <;> kernel_reflexivity

theorem carried (mixed : Bool) :
    Acts .rows source target merge (selected mixed) (operation mixed) :=
  transport_iff.mp (issued mixed)

theorem aligned (mixed : Bool) :
    Aligned source target merge (selected mixed) (question .source mixed)
      (question .receiver mixed) := by
  unfold Aligned
  cases mixed <;> kernel_reflexivity

theorem ordinary (mixed : Bool) :
    Ordinary source target merge (selected mixed) (question .source mixed)
      (question .receiver mixed) := by
  unfold Ordinary
  cases mixed <;> kernel_reflexivity

theorem counts :
    widths source (selected false) (question .source false) = [2,0] ∧
    widths source (selected true) (question .source true) = [1,1] ∧
    widths target ((selected false).map merge.send) (question .receiver false) = [1,1] ∧
    widths target ((selected true).map merge.send) (question .receiver true) = [1,1] := by
  constructor
  · kernel_reflexivity
  constructor
  · kernel_reflexivity
  constructor <;> kernel_reflexivity

theorem observations (mixed : Bool) :
    (after mixed).map (·.2.2) = List.replicate 2 ⟨[bag C C],[]⟩ ∧
    (before mixed).map (fun x => merge.change.image.reply x.2.2) = List.replicate 2 ⟨[bag C C],[]⟩ ∧
    (before mixed).map Prod.fst = (if mixed then [0,1] else [0,0]) ∧
    (after mixed).map Prod.fst = [0,1] := by
  cases mixed <;> repeat' first | constructor | kernel_reflexivity

theorem agreement :
    Preserved source target merge (selected true) (question .source true)
      (question .receiver true) := by
  unfold Preserved
  kernel_reflexivity

theorem loss :
    ¬ Preserved source target merge (selected false) (question .source false)
      (question .receiver false) := by
  intro eq
  have wrong : (before false).map Prod.fst = (after false).map Prod.fst := by
    have same := congrArg (List.map Prod.fst) eq
    rw [List.map_map] at same
    exact same
  rw [(observations false).2.2.1,(observations false).2.2.2] at wrong
  contradiction

theorem exact :
    Uniform source target merge (selected true) (question .source true) ∧
    ¬ Uniform source target merge (selected false) (question .source false) :=
  ⟨((aligned true).exact.mp agreement).2,
    fun good => loss ((aligned false).exact.mpr ⟨ordinary false,good⟩)⟩

theorem collision :
    [bag A B] ≠ [bag B A] ∧ merge.tuple [bag A B] = merge.tuple [bag B A] ∧
    (before true).map (·.2.2.tuple) = [[bag A B],[bag B A]] := by
  constructor
  · decide +kernel
  constructor <;> kernel_reflexivity

theorem visits :
    (before false).map (·.2.1) = [some (record 0 0 A,0),some (record 0 0 A,0)] ∧
    (after false).map (·.2.1) = [some (record 0 0 C,0),some (record 1 1 C,1)] := by
  constructor <;> kernel_reflexivity

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Bags
