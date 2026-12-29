module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameEditorial
public import Mettapedia.GSLT.Compilation.Correctness.DerivedFramePrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# Complete receipts under declared authority

The reader is rerun with the imported declarations and their checked
frame set. Forgetting the stage tag, the two runs agree at every
address on all displayed fields of every proof event.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Editorial

open Prefixes Independent
open Origin (Position Request)
open Ordered.Split (original)
open Panel (templates translate natural)

def outer : Context earlier := [.arg "Seal" [] [],.scope (Editors.under guideA)]

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem submitted :
    checkStep earlier.provider earlier.definition
      Ordered.Split.original.start Ordered.Split.original.proof = some Ordered.Split.original.finish := by
  kernel_reflexivity

theorem allowed : accepts outer Ordered.Split.original.event := by kernel_reflexivity

end

def inputProof : Firing earlier :=
  ⟨_,root_program ((checkStep_eq_some_iff ..).mp submitted)⟩

def job : Firing earlier := ⟨_,checked outer inputProof allowed⟩

theorem same_source : job.val = Panel.job.val := rfl

def rules : Menu (A := earlier) (B := later) translate :=
  Declarations.book earlier later .rows translate natural Split.proposed

def program := Origin.program guideA guideB (Origin.direct _) rules
def output := Origin.issue guideA guideB (Origin.direct _) rules job

def display {A B : Stage} {f : State A → State B} {e : Firing A}
    (pairs : List (Request × Online.Output f e)) :=
  pairs.map fun p => (p.1,word p.2.val)

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem identical : display output = display Panel.output := by kernel_reflexivity

theorem schedules : output.map Prod.fst = Panel.expected := by
  have eq := congrArg (List.map Prod.fst) identical
  simp only [display,List.map_map,Function.comp_def] at eq
  exact eq.trans Panel.reached

theorem accepted (k : Request) :
    (∃ q, (k,q) ∈ output) ↔ (k.choice = 0 ∨ k.choice = 2) ∧ k.order ∈ Panel.schedules := by
  refine Iff.trans ?_ (Panel.answers k)
  have read {A B : Stage} {f : State A → State B} {e : Firing A}
      (pairs : List (Request × Online.Output f e)) :
      (∃ q, (k,q) ∈ pairs) ↔ k ∈ pairs.map Prod.fst := by
    refine ⟨fun ⟨q,h⟩ => List.mem_map.mpr ⟨_,h,rfl⟩,?_⟩
    rintro h
    obtain ⟨⟨j,q⟩,hit,same⟩ := List.mem_map.mp h
    change j = k at same
    exact ⟨q,same ▸ hit⟩
  exact (read output).trans
    ((show k ∈ output.map Prod.fst ↔ k ∈ Panel.output.map Prod.fst by
      rw [schedules,Panel.reached]).trans (read Panel.output).symm)

end Editorial

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
