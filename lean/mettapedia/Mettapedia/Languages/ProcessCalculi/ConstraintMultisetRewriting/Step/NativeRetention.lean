module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.NativeCommit
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.RetainedEvidence

/-!
# When the final native store suffices for checking old supports

If all cited names have already been born and the protocol never reuses a
birth, a live endpoint certifies continuous presence. The store need not
contain only observations and the run is free to allocate other names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.NativeRun

open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (mem_fire)
open Mettapedia.GSLT.Dynamics.SupportProfiles

variable {S : Signature} {O : Type} [LinearOrder O] {Γ : Ctx S} {sort : S.Srt}
  [DecidableEq S.Srt] [∀ result, DecidableEq (S.Op result)]
  {s : NativeState S O Γ sort}

theorem at_end (r : Step.Run (native (S := S) (O := O) (Γ := Γ) (sort := sort)).toStep s) {born need : Finset O}
    (fresh : FreshFrom r born) (old : need ⊆ born) :
    need ⊆ r.last.state.present ↔ Step.Run.continuous need r := by
  induction r generalizing born with
  | nil => exact Iff.rfl
  | @cons s f ok rest ih =>
    obtain ⟨avoid, later⟩ := fresh
    have stay : need ⊆ rest.last.state.present → need ⊆ s.state.present := by
      intro ends
      have mid := ((Step.Run.continuous_iff rest need).mp
        ((ih later (old.trans Finset.subset_union_left)).mp ends)).1
      rw [Step.present_result] at mid
      intro o h
      rcases mem_fire.mp (mid h) with e | e
      · exact e.1
      · exact (Finset.disjoint_left.mp avoid e (old h)).elim
    exact ⟨fun endOk => ⟨stay endOk, (ih later (old.trans Finset.subset_union_left)).mp endOk⟩,
      fun h => (ih later (old.trans Finset.subset_union_left)).mpr h.2⟩

theorem old_witnesses {D : Type*} (uses : D → Finset O) (ds : List D)
    (r : Step.Run (native (S := S) (O := O) (Γ := Γ) (sort := sort)).toStep s) {born : Finset O} (fresh : FreshFrom r born) (logged : s.state.present ⊆ born)
    (valid : ∀ d ∈ ds, uses d ⊆ s.state.present) (d : D) :
    d ∈ Step.Run.replay uses r ds ↔ d ∈ ds ∧ uses d ⊆ r.last.state.present := by
  rw [Step.Run.replay_iff uses r valid]
  exact and_congr_right (fun h => (at_end r fresh ((valid d h).trans logged)).symm)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.NativeRun
