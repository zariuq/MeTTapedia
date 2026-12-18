module

public import Mettapedia.GSLT.Compilation.Correctness.IndFiringExit
public import Mettapedia.Validation.GSLT.IndFiringCoverageControls

/-!
# A dependent set acquires a forced exit

The observation asks whether execution leaves the initial equation class.
The universal successor test holds at both stages. At the earlier one
there is no enabled move. After the new equation, every move leaves.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.S7ThreeStage

open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.LanguageDef (mapPattern_id)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open ModuleGrammar (Files)
open SharedStage

variable {f₀ f₁ f₂ : Files Atom}

def readExit (f₀ f₁ f₂ : Files Atom) :
    Decode {c : Change f₀ f₁ f₂ // c.stages.S2.exits (· == "CheckSet")} := do
  let c ← readChange f₀ f₁ f₂
  let ⟨ok⟩ ← checkProp (c.stages.S2.exits (· == "CheckSet") = true)
    "an output might return to CheckSet"
  return ⟨c,ok⟩

theorem Change.forced (c : Change f₀ f₁ f₂) (ok : c.stages.S2.exits (· == "CheckSet")) :
    let m := indCarry c.transfer
    let y := m.mapTerm c.origin
    let P := elsewhere (indAmbient c.after) y
    let Q := m.equationMap.pullback P
    allNext P y ∧ allNext Q c.origin ∧
    semanticReach (indAmbient c.after) P y ∧ ¬ semanticReach (indAmbient c.before) Q c.origin ∧
    mustReach P y ∧ ¬ mustReach Q c.origin := by
  apply forced_exit (indCarry c.transfer) c.blocked c.enabled
  have point : (indCarry c.transfer).mapTerm c.origin =
      Movement.point c.after 0 (c.next.mapState c.start) :=
    OperationalColimits.transport_inject (sharedOperational 0) ((legs c.next).rep 0) c.start
  rw [point]
  apply no_return_at
  intro j a
  refine ⟨_,ok,?_⟩
  change HeadSeparation.observes (· == "CheckSet")
    ((Hom.id c.stages.S2).mapState (c.next.mapState c.start)).term = true
  rw [Hom.mapState_id]
  change HeadSeparation.observes (· == "CheckSet")
    (Mettapedia.GSLT.LanguageDef.mapPattern c.next.symbols c.start.term) = true
  rw [c.unchanged,mapPattern_id,c.pair]
  rfl

/-- The same test cannot rule out the observed result head. -/
theorem Change.cannot_exclude_done (c : Change f₀ f₁ f₂) :
    ¬ c.stages.S2.exits (· == "Done") := by
  intro ok
  have hit := exit_step ok c.step
  rw [c.result] at hit
  contradiction

#print axioms readExit
#print axioms Change.forced
#print axioms Change.cannot_exclude_done

end Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.S7ThreeStage
