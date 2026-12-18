module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementSlices
public import Mettapedia.Validation.GSLT.ReplacementAlgebras

/-!
# An exact boundary for cuts at a renamed unit

A source unit called Seed is renamed Zero. A foreign occurrence of
Zero would be a member at the source and a unit in the target. At
every typed output the two ways of splicing agree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ReplacedUnits

open Mettapedia.OSLF.MeTTaIL Syntax CollectionLaws
open Mettapedia.GSLT.LanguageDef WellSorted ModuleSource
open Mettapedia.GSLT.Control.OperatorTemplates (term)
open Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
open ReplacementAlgebras (elt palette combined seed)
open ReplacementMaps (a)

def old := flattenRaw "original" (palette combined)
def next := {elt with label := "Zero"}
def rename : Image elt next :=
  (SignatureInterpretation.buildReplacementPlan elt next).get (by decide +kernel)
def foreign := Pattern.apply "Zero" []
def original : Laws := ⟨.vec, some "Seed"⟩
def renamed : Laws := ⟨.vec, some "Zero"⟩

theorem collision :
    (splice original foreign).map (term rename.action) ≠ splice renamed (term rename.action foreign) := by
  decide +kernel

theorem same {F Γ y t} (ok : HasType old F Γ y t) :
    (splice original y).map (term rename.action) = splice renamed (term rename.action y) := by
  apply (rename.splice_iff (by decide +kernel) .vec (some "Seed") y).mpr
  apply Image.distinct (l := old) _ (Image.known ok)
  · intro equality
    contradiction
  · intro g mem
    change g ∈ [elt,combined] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl <;> decide +kernel

theorem outside (F Γ t) : ¬HasType old F Γ foreign t := fun h => collision (same h)

theorem authorized :
    HasType old FreeTypeContext.empty [] seed a ∧
      (splice original seed).map (term rename.action) = [] ∧
      splice renamed (term rename.action seed) = [] := by
  exact ⟨checkHasType_sound (by decide +kernel),by decide +kernel,by decide +kernel⟩

#print axioms collision
#print axioms same
#print axioms outside
#print axioms authorized

end Mettapedia.Validation.GSLT.ReplacedUnits
