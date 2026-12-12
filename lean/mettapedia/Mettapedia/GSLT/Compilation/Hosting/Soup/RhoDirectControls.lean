module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoDirectInventory
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.DirectBagControls

/-! # Boundaries between literal and equational channel matching
A quotation of a drop is an alias, not a negative-channel example.
Selecting occurrences is independent of which equality the redex uses.
A parallel frame can also introduce a communication not possible inside
either single-member component. -/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.RhoDirectInventory.Controls
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Canonical (canonicalize)
open CanonicalBag (ordered ordered_multiset fromProcess)
open DirectBagControls
open LanguageDefRewriteSystem (closedCommSource closedCommTarget closedCommSource_reduces_closedCommTarget)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation (State Represents every_process_represented)

theorem alias_not_foreign :
    aliasChan ≠ chan ∧ canonicalize aliasChan = canonicalize chan ∧
      canonicalize other ≠ canonicalize chan := by decide_cbv

theorem crossing_frame :
    BagMemberCommunication.outcomes [send_] = [] ∧ BagMemberCommunication.outcomes [receive] = [] ∧
      BagMemberCommunication.outcomes [receive,send_] = [[payload]] := by decide +kernel

/-- Here the direct reader and the actual heated compiler are inhabited;
there is no premise postulating an admissible soup presentation. -/
theorem authored_example :
    direct (ordered (fromProcess closedCommSource).1) (fromProcess closedCommTarget) ∧
      ∀ (s : State), Represents s closedCommSource → compiled s closedCommTarget := by
  have yes := (source_exact closedCommSource closedCommTarget (ordered_multiset _)).mpr
    ⟨_,_,rfl,closedCommSource_reduces_closedCommTarget,rfl⟩
  exact ⟨yes,fun _ reads => (compiled_exact reads (ordered_multiset _)).mpr yes⟩

theorem inhabited_compiled_example :
    ∃ s, Represents s closedCommSource ∧ compiled s closedCommTarget := by
  obtain ⟨s,h⟩ := every_process_represented closedCommSource
  exact ⟨s,h,authored_example.2 s h⟩

end Mettapedia.GSLT.Compilation.Hosting.Soup.RhoDirectInventory.Controls
