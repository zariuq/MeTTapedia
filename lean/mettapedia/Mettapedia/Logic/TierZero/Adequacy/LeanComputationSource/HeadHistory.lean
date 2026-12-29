module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadSourceHistory

/-!
# Preservation of type inversion by an ordinary suffix

The two ranked models are preserved under all later type-only
additions. Reducing the ordinary declarations first therefore
settles inversion even for arbitrarily many transparent entries.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)

namespace HeadAction

open LeanDeclarations.Revised (Admits)
open TypeGeneration (ShapeLaws SortsApart)
open IndependentFamilies (Sequence)
open Revision.Core (Event result)

structure RankedHistory (p : AxiomPolicy) (t : Theory) : Prop extends SourceHistory p t where
  image : RankedImage t

namespace RankedHistory

variable {t : Theory} {p : AxiomPolicy} {ci : ConstInfo} {es : List Event}
    (prior : RankedHistory p t)
include prior

theorem inversion (U : Nat) (P : Name → Prop) : ShapeLaws t U .safe P ∧ SortsApart t U :=
  prior.image.inversion prior.generation prior.proofs U P

theorem sequence (run : Sequence p t es) (direct : ∀ e ∈ es, ∃ item, e = .constant item) :
    RankedHistory p (result t es) := by
  obtain ⟨u,φ,h,valid,model⟩ := prior.image
  obtain ⟨v,ψ,tail,reduce⟩ := prior.toSourceHistory.reduction h valid run direct
  exact ⟨prior.toSourceHistory.sequence run direct,v,ψ,reduce,tail.valid valid,tail.ranked valid model⟩

theorem add (step : Admits p t (.constant ci)) : RankedHistory p (t.append [ci]) := by
  have reached := prior.sequence (es := [.constant ci]) (.next step .empty)
    (fun _ m => ⟨_,List.mem_singleton.mp m⟩)
  rw [result,List.foldl_cons,Event.next_eq] at reached
  exact reached

end RankedHistory

end HeadAction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
