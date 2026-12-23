module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPathControls
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveRanks
import all Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveChoices
import all Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveRecords

/-!
# Equal paths with different primitive proofs

Two first-step declarations have the same endpoints. The second
link still needs the declared conversion. Inserting a rival before
the selected proof leaves the inference receipt and every path vertex
unchanged. Only the original proof at its new position can replay
the saved choice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Crossing

open Paths (Mode Lines Chain Link)
open Paths.Example

def alternative := {beginRule with name := "Alternative"}
def program := {language with rewrites := [beginRule,endRule,alternative]}
def later := {inquiry with language := program}

def other : Link Lines :=
  ((input,A),[(.conv A A,.refl),
   (.premises (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Inputs.schematic.start alternative) [] [] [] [],.nil),
   (.step A (endpoint 2) B,.rule []),(.conv B B,.refl),(.modulo A B,.modulo A (endpoint 2) B)],(middle,B))

def rival : Chain Lines := [other,last middle law]
def catalog (supply : List (Chain Lines)) : Catalog := ⟨later,[],[],supply⟩
def old := catalog [full]
def both := catalog [rival,full]
def another := catalog [rival,rival,full]
def gone := catalog [rival]

def raw := Receipt.rule 0 [] []
def out := Answer.mk "arrived" []
def path : Request := ([],0,0,.path,0,(input,A),(output,C))
def record (i : Nat) (p : Chain Lines) : Record .modulo := ⟨raw,[(path,.path i p)]⟩
def original := record 0 full
def competitor := record 0 rival
def retained := record 1 full
def copied := record 1 rival
def found := record 2 full

def advance : Image .modulo .modulo := {Image.identity with position := fun _ i => i + 1}

theorem vertices : rival.map (fun x => (x.1,x.2.2)) = full.map (fun x => (x.1,x.2.2)) := rfl

theorem different : rival ≠ full := by
  intro same
  have firstProof := congrArg (fun p : Chain Lines => p[0]?.map (·.2.1)) same
  cases firstProof

set_option maxHeartbeats 1500000

theorem enumerate :
    old.expand raw = [original] ∧
    both.expand raw = [competitor,retained] ∧
    another.expand raw = [competitor,copied,found] ∧
    gone.expand raw = [competitor] := by
  constructor
  · kernel_reflexivity
  constructor
  · kernel_reflexivity
  constructor <;> kernel_reflexivity

theorem selected :
    old.issue original = some out ∧
    both.issue original = none ∧ both.issue retained = some out ∧
    gone.issue competitor = some out ∧ gone.issue original = none ∧
    gone.family.check raw = some out := by
  constructor
  · kernel_reflexivity
  constructor
  · kernel_reflexivity
  constructor
  · kernel_reflexivity
  constructor
  · kernel_reflexivity
  constructor <;> kernel_reflexivity

theorem stale :
    Related .identity old.family gone.family raw ∧
    ¬ Linked old gone .identity original := by
  constructor
  · apply accepts_iff.mp
    kernel_reflexivity
  · intro h
    obtain ⟨_,_,yes⟩ := h.output
    erw [Image.send_id original,selected.2.2.2.2.1] at yes
    contradiction

theorem selected_map : Linked old both advance original ∧ Linked both another advance retained := by
  constructor <;> apply linked_iff.mp <;> kernel_reflexivity

theorem after_two :
    (advance.comp advance).send original = found ∧ Linked old another (advance.comp advance) original := by
  refine ⟨?_,selected_map.1.compose ?_⟩
  · rw [Image.send_comp]
    rfl
  · exact selected_map.2

theorem indices :
    both.positions [competitor,retained] (out,competitor) = [0] ∧
    both.positions [competitor,retained] (out,retained) = [1] ∧
    both.family.positions [raw,raw] (out,raw) = [0,1] ∧
    another.positions [competitor,copied,found] (out,copied) = [1] ∧
    another.positions [competitor,copied,found] (out,found) = [2] := by
  constructor
  · kernel_reflexivity
  constructor
  · kernel_reflexivity
  constructor
  · kernel_reflexivity
  constructor <;> kernel_reflexivity

theorem erase_not_reflecting :
    ¬ both.Reflects [competitor,retained] (out,retained) forget := by
  have active : both.Active [competitor,retained] := by
    intro p hp
    have listed : p ∈ both.expand raw := enumerate.2.1.symm ▸ hp
    exact ((both.expand_iff ..).mp listed).2
  intro reflection
  have eq := (both.erased_iff _ _ active).mpr reflection
  change both.family.positions [raw,raw] (out,raw) = _ at eq
  rw [indices.2.1,indices.2.2.1] at eq
  contradiction

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Crossing
