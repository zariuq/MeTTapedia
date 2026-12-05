import Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraphImports
import Mettapedia.Logic.TierZero.Adequacy.HOLLightTransportControls

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraph.Controls
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLLightTransport.Controls
open MetagraphReplay (Port)
open DefinitionAdapters

private def key := "HOL.core"
private def alternatives (o : ProofExecution.Origin) := if o.2 = 0 then [1] else [0]
def searchCycle := embed key alternatives certificate

theorem search_cycle_checked : check key hol searchCycle certificate.2 assumption = true := by
  unfold searchCycle
  rw [embedded_verdict]; decide +kernel

theorem wrong_world_refused : check "other" hol searchCycle certificate.2 assumption = false := by decide +kernel

/-- Both EQ_MP rows claim the correct sequent and have correctly typed
premise lists. Each needs the other in order to become justified. -/
def proofCycle := embed key alternatives ([
  ProofExecution.Controls.reflexivity (origin 0),
  {eqMp with parents := [0,2]}, {eqMp with parents := [0,1]}],2)

theorem proof_cycle_refused : check key hol proofCycle 2 assumption = false := by decide +kernel

def falseSuffix : Graph := searchCycle ++
  [{MetagraphReplay.decorate key marks alternatives assumeP with ports := [.alternative 0]}]

theorem unused_bad_row_refused : check key hol falseSuffix certificate.2 assumption = false := by decide +kernel

private def lib : List Grant := [⟨"local proof of p from p",assumption,certificate⟩]
private def imported : LibraryGraph hol := [
  ⟨key,HOLLightTransport.closed hol assumption,.citation 0,origin 4,
    [.alternative 0,.evidence (.grant 0 (some "local proof of p from p"))]⟩]

theorem imported_checked : checkLibrary key hol ContextControls.coreContext lib imported 0 assumption = true := by
  decide +kernel

theorem absent_import_refused : checkLibrary key hol ContextControls.coreContext [] imported 0 assumption = false := by
  decide +kernel

theorem forged_named_import_refused :
    checkLibrary key hol ContextControls.coreContext
      [⟨"local proof of p from p",assumption,ProofSystem.Controls.reflexivityCertificate⟩]
      imported 0 assumption = false := by decide +kernel

theorem backward_search_checked : (search? key hol searchCycle 0 3 assumption).isSome := by decide +kernel

theorem shallow_search_misses : search? key hol searchCycle 0 2 assumption = none := by decide +kernel

theorem cycle_cannot_discharge_itself : search? key hol proofCycle 0 10 assumption = none := by decide +kernel

end Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraph.Controls
