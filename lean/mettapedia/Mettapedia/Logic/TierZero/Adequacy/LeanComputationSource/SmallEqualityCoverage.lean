module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SmallEqualityReduction
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalHeaders

/-!
# Inversion before quotient installation in the alternative article

At this cut small equality can coexist with both natural
eliminators, equivalence, nonemptiness and choice in any
interleaving. The reduction and the header ranking discharge
inversion for the whole theory and every ordinary continuation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision.Core (Event)
open IndependentFamilies (Sequence)
open _root_.Lean (Name)

namespace SmallEquality

open Mettapedia.GSLT.Dynamics.EffectTraceInterleaving (Shuffle)
open MixedArticleAgreement (publications)
open Revision.Core (result)
open BranchSchedule
open HeadAction (RankedHistory)
open TypeGeneration (ShapeLaws SortsApart)

noncomputable section

namespace Stage

variable {xs : List Command} {zs : List Event} {large : Bool}

variable (good : ordered [] xs = true)
    (order : Shuffle Stage.equality.events (publications (actions large xs)) zs)
    (support : published xs ⊆ fourTopics)
include good order support

theorem before_quotient : RankedHistory .standard (result .empty zs) := by
  obtain ⟨u,φ,h,valid,_,model,_,natural,laws⟩ := reduction good order support
  refine ⟨verified good order (no_original support),u,φ,h,valid,
    IndependentSignatures.optional_naturals valid model natural ?_⟩
  intro df
  rw [laws]
  simp only [ne_eq,not_true_eq_false,false_and,false_or,and_assoc]

theorem continuation {ds : List Event} (later : Sequence .standard (result .empty zs) ds)
    (ordinary : ∀ d ∈ ds, ∃ ci, d = .constant ci) (U : Nat) (P : Name → Prop) :
    let t := result (result .empty zs) ds
    ShapeLaws t U .safe P ∧ SortsApart t U ∧ SpineConditions large xs U t := by
  have earlier := before_quotient good order support
  have reached := earlier.sequence later ordinary
  have growth := (combined good order (no_original support)).right.trans (later.grows earlier.history.valid).1
  obtain ⟨laws,apart⟩ := reached.inversion U P
  exact ⟨laws,apart,.after_shape_laws good growth reached.generation reached.proofs laws⟩

end Stage
end

end SmallEquality
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
