module

import all Init.Prelude
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

public import Mettapedia.GSLT.Compilation.Correctness.DependentData
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
meta import Mettapedia.GSLT.Compilation.Correctness.DependentData

/-!
# An imported, two-index family and its dependent operation

The entry applies a parameterized theory to its imported colours and
joins the result with the same colours. The declarations of the import
occur once. The endpoint of a walk is a constructor index.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 2000000

namespace Mettapedia.Validation.GSLT.DependentData

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness.DependentFormation
open InductiveSyntax (Term)

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/examples/IndexedColours.module"
#module_file "../../../../../metta/gslt/examples/IndexedWalk.module"
#module_roundtrip IndexedWalk
end

def read := review IndexedWalk.library IndexedWalk.module .nominal

def app (x : String) (values : List Term) : Term :=
  values.foldl Term.app (.name x)

def red := Term.name "Red"
def blue := Term.name "Blue"
def colour := Term.name "Colour"
def walk (start finish : Term) := app "Walk" [colour,start,finish]
def stay := app "Wait" [colour,blue]
def go := app "Go" [colour,red,blue,blue,red,stay]

def observe : Review → Option (List String × Option Bool × Option Bool × Option Bool)
  | .checked d =>
    some (d.entry.value.operations.map (·.name),d.answer? go (walk red blue),
      d.answer? go (walk blue red),d.answer? go (walk red blue) 0)
  | _ => none

def expected : Option (List String × Option Bool × Option Bool × Option Bool) :=
  some (["Colour","Red","Blue","Walk","Wait","Go","Loop"],some true,some false,none)

theorem observations : observe read = expected := by decide +kernel

theorem endpoints : ∃ d, read = .checked d ∧
    Standard.Holds d.entry go (walk red blue) ∧ ¬ Standard.Holds d.entry go (walk blue red) := by
  have h := observations
  cases selected : read with
  | unavailable | unresolved => rw [selected] at h; contradiction
  | checked d =>
    rw [selected] at h
    obtain ⟨_,yes,no,_⟩ := by
      simpa only [observe,expected,Option.some.injEq,Prod.mk.injEq] using h
    exact ⟨d,rfl,(d.answer_sound _ _ _).1 yes,(d.answer_sound _ _ _).2 no⟩


end Mettapedia.Validation.GSLT.DependentData

#print axioms Mettapedia.Validation.GSLT.DependentData.endpoints
