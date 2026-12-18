module

public import Mettapedia.GSLT.Compilation.Correctness.FormationIndAction
public import Mettapedia.Validation.GSLT.FormationIndControls

/-!
# The formation proof action on ind-objects
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationInd.Inventory

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Transport
open _root_.CategoryTheory hiding Arrow
open _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)

open Mettapedia.Validation.GSLT.FormationActions.Inventory (Inputs stage word)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files)
open Controls (Shift shift)

/-- Both source paths retain the supplied heterogeneous guard and
diagonal citations after their declaration ordinals move. -/
def entries (files : Inputs) : Except String (Shift × Shift) := do
  let base ← stage files "Base"
  let extra ← stage files "Extended"
  let joined ← stage files "Joined"
  return (← shift base extra 11,← shift base joined 12)

def fromGrammar (files : Files Atom) : Except String (Shift × Shift) := do
  let some docs := ModuleGrammar.Proofs.decode files | throw "missing judgment declarations"
  entries docs

def report (data : Shift × Shift) :=
  [word data.1.old.proof,word data.1.new.proof,word data.2.new.proof]

/-- At the source checkpoint the term and both proofs are still
available. Only the tested proof is erased by the induced map. -/
theorem parallel (d : Parallel.Data) :
    let early := d.second
    let x := d.tested
    let y := d.alternative
    x.goal = y.goal ∧ x.move early = none ∧ (y.move early).isSome ∧
    Transport.Limit.action.map (Ind.yoneda.map (show d.P ⟶ d.M from early))
      (Transport.Limit.submit (𝟙 _) (some x)) = Transport.Limit.loss _ ∧
    Transport.Limit.action.map (Ind.yoneda.map (show d.P ⟶ d.M from early))
      (Transport.Limit.submit (𝟙 _) (some y)) ≠ Transport.Limit.loss _ := by
  have someValue : (d.alternative.move d.second).isSome := by
    rw [Transport.Limit.moved_iff,d.clear]
    simp
  exact ⟨d.common,d.different.2,someValue,
    (Transport.Limit.on_generators_iff d.second d.tested).mpr d.different.2,
    fun gone => (Option.isSome_iff_ne_none.mp someValue)
      ((Transport.Limit.on_generators_iff d.second d.alternative).mp gone)⟩

#print axioms parallel

end Mettapedia.Validation.GSLT.FormationInd.Inventory
