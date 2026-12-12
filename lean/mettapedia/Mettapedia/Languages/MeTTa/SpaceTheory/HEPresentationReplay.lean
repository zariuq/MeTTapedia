module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusPresentationSupport
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECoherentEquationReplay

/-! A local freshening on either presentation fixes all the same retained
names. Composing it with the prior correspondence cannot change the
names used by the already published trace. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEPresentationReplay

open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Result)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)
open HEFocused (Focus)
open HEFocusPresentations (FocusAgrees)
open HECoherentTraceNames (Batches)
open HECoherentEquationReplay (nameFence keeps_interface postcompose_history)
open HEWorldStepRenaming (renameFocus renameFocus_fixed)

variable {Context World : Type}

theorem keeps {worlds : World → World → Prop} {first second : Focus Context World} {adjust prior : Equiv.Perm String}
    {past earlier : Trace Result} {visible : List String}
    (same : FocusAgrees worlds first second) (fixed : Fixes (nameFence second past visible) adjust)
    (linked : Batches prior earlier past) : renameFocus adjust (Equiv.refl World) first = first ∧
      Batches (adjust * prior) earlier past := by
  have oldFence : Fixes (nameFence first past visible) adjust := by
    intro name reserved
    exact fixed name (by simpa only [nameFence, List.mem_append, same.support name] using reserved)
  obtain ⟨_, kept, history⟩ := keeps_interface first past visible oldFence
  exact ⟨renameFocus_fixed kept, history ▸ postcompose_history adjust prior linked⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HEPresentationReplay
