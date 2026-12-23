module

public import Mettapedia.Languages.Lean.Spec.Versions.RecursorObservation
public import Mettapedia.Languages.Lean.Spec.Versions.MajorControls
public import Mettapedia.Languages.Lean.Spec.AdmissionControls
import all Init.Meta.Defs
import all Init.Data.Repr

/-!
# Three recursor observations

The old declaration scheme admits the same recursor in both releases.
One can force a proof of accessibility. The other can rebuild a neutral
conjunction from its fields. Neither observation follows from the file
format. A nested example tests the two different universe counts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Release.Controls

open Revision Revision.Controls Revision.ContainerControls Revision.MajorControls
open Recursors CheckControls Revision.Theory Revision.Core

def conjunction := Features.inferred andDecl (andDecl.types[0]'(by decide))

theorem same_declarations :
    Release.v436.revision = Release.v437.revision ∧
    Recursors.generate accessible .v436 none false =
      some ((List.range accessible.ntypes).map (Block.recInfo accessible false)) := by
  exact ⟨rfl, generate_legacy _ (by intro h; cases h) false⟩

theorem proof_major :
    Release.v436.demand accessible.resultLevel = true ∧
    Release.v437.demand accessible.resultLevel = false ∧
    Release.v437.erasedDemand accessible.resultLevel = false ∧
    (inferred accessible).computes = true ∧
    (declared propOnly).computes = false := by
  decide +kernel

theorem neutral_conjunction :
    record .v436 andDecl (inferred andDecl) andDecl.resultLevel conjunction = false ∧
    record .v437 andDecl (inferred andDecl) andDecl.resultLevel conjunction = true ∧
    Release.v437.erasedDemand andDecl.resultLevel = false := by
  decide +kernel

/-- The wrapper and its *auxiliary* recursor have equally many
universe parameters. Using this equality to withhold reconstruction
would miss a large elimination of the tree. -/
theorem distinguish_container :
    majorName nested 1 = `Wrap ∧
    (inferred nested).arity nested = wrapDecl.uvars ∧
    nested.uvars < (inferred nested).arity nested ∧
    record .v437 nested (inferred nested) nested.resultLevel dataRecord = true := by
  decide +kernel

set_option maxHeartbeats 2500000 in
/-- The auxiliary family gets its computation permission from the
actual container in the earlier environment. The block alone is
identical in the two histories. -/
theorem earlier_permission :
    usable (result Theory.empty large) nested (declared head) 1 = true ∧
    usable (result Theory.empty mixed) nested (declared head) 1 = false ∧
    (result Theory.empty large).equations auxRule ∧
    ¬ (result Theory.empty mixed).equations auxRule := by
  exact ⟨by decide +kernel,by decide +kernel,activated⟩

end Mettapedia.Languages.Lean.Spec.Release.Controls
