module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionCatalog
public import Mettapedia.Languages.Lean.Spec.Versions.HistoryControls

/-!
# An active projection whose receiver can become a proof

The parameter of `Wrap` is an arbitrary universe. At zero its
projection returns a proof. The constructor has one field and
requires no assumption about earlier fields. A two-field telescope
using its first field illustrates the boundary of this argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.HistoryControls
open LeanDeclarations.Revised (Admits family_iff)
open ProjectionUniverses
open Lean4Lean (VLevel)

namespace ProjectionChoices

abbrev theory := admitted (wrap projecting)

theorem legal : Admits .standard .empty (.family (wrap projecting)) := by
  have all := opt_in
  simp only [Revision.HistoryControls.initial,Revision.Core.checkBlock,Bool.and_eq_true] at all
  have yes := all.1
  have formed := Revision.Core.family_sound (eqL := []) (fun _ m => nomatch m) yes
  exact family_iff.mpr ⟨formed,RecursorEquations.revised Theory.init formed⟩

theorem catalog : Catalog theory :=
  Catalog.initial.extend Theory.init legal (by
    have read : (wrap projecting).records.any (byFields `Wrap.mk) = true :=
      (byFields_iff ..).mpr ⟨1,ctor,`Wrap,0,1,1,false,.tail _ List.mem_cons_self,.short _ _ (by decide)⟩
    change ((false || (wrap projecting).records.any (byFields `Wrap.mk)) && true) = true
    rw [read]; rfl)

theorem lacks_blanket : ¬ LevelRenaming.Permitted theory 1 [.zero] := by
  intro allowed
  have seen : theory.visible.lookup `Wrap = some
      (.inductInfo `Wrap 1 (.forallE (.sort poly) (.sort poly)) 1 0 0 [`Wrap] [`Wrap.mk] false false false) := by
    change ((wrap projecting).after Env.empty).hideProofs.lookup _ = _
    rw [Revision.Layout.Request.after,← Check.extendN_eq]
    rfl
  exact LevelRenaming.collapse (allowed seen projection_permission.1)

theorem at_zero :
    Revision.Derives theory 0 .safe
      [.cdecl (.app (.const `Wrap [.zero]) (.bvar 0)),.cdecl (.sort .zero)]
      project project (.bvar 1) := by
  have wf : ∀ l ∈ [VLevel.zero], l.WF 0 := by simp [VLevel.WF]
  exact catalog.stable.specialize rfl wf (project_typed projecting rfl)

theorem stable_types : TypeFormation.Signature theory .safe :=
  TypeFormation.safe_projected (first opt_in) catalog.stable rfl

theorem open_sort : ¬ Fixed poly := by
  rw [← fixed_iff]
  nofun

def pairBody : Expr := .forallE (.sort poly) (.forallE (.bvar 0) (.const `Pair [poly]))

theorem uses_first : ¬ Independent 0 2 pairBody := by
  intro h
  cases h 0 (Nat.zero_le _) Nat.one_lt_two

theorem retained_parameter : Independent 1 1 pairBody :=
  .short _ _ (Nat.le_refl _)

end ProjectionChoices
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
