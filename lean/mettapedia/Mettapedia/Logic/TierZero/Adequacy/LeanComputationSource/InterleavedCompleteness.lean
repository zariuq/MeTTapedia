module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedConstruction

/-!
# Reference acceptance entails source acceptance for every schedule

No restriction on the scheduled topics or the placement of
ordinary lines and public questions is needed in this direction.
The induction follows reference verification one event at a time.
It yields a source derivation under any interpretation of the
pure premises, with the original scopes and names.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Facts)
open CodedDerivations (Places)
open Articles (Judged)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)
open SelectedSpine (Host)
open FieldIndices (Scope)
open Files (Names)
open DeclarationOrder (after)

namespace BranchSchedule

noncomputable section

open MixedArticleAgreement (Action)
open Execution (Checks)
open OriginalArticle (Steps)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {all xs : List Command} {ss : Steps N .open} {acts : List Action}
    {F : Host N}

namespace Input

variable {tests : List (Theory × PublicArticle.Test)}

theorem forward (input : Input M D f large all xs ss acts tests)
    (planned : Prepared D f large all) (cut : List.IsPrefix xs all)
    (accepted : Satisfies acts tests) (F : Host N) : Checks F .open [] ss := by
  induction input with
  | start => exact .empty
  | scheduled item prior ih =>
    obtain ⟨first,step⟩ := Satisfies.append.mp accepted
    have before := prior.state planned (earlier cut) first.1
    have good := (before.reference_step cut).mp step
    exact (split_checks M _ _).mpr ⟨ih (earlier cut) first,(before.source_step cut F).mpr good⟩
  | publish prior binding policy free ih =>
    obtain ⟨first,step⟩ := Satisfies.publish.mp accepted
    have before := prior.state planned cut first.1
    exact (split_checks M _ _).mpr ⟨ih cut first,before.publish_forward binding policy step F⟩
  | ask prior raw policy ih =>
    obtain ⟨first,step⟩ := (Satisfies.ask policy).mp accepted
    have before := prior.state planned cut first.1
    obtain ⟨inside,issued⟩ := before.single_forward raw policy step F
    exact (split_checks M _ _).mpr ⟨ih cut first,.require inside issued .empty⟩
  | family prior written fmt vacant ih =>
    obtain ⟨first,held⟩ := (Satisfies.family M D fmt).mp accepted
    have before := prior.state planned cut first.1
    obtain ⟨inside,issued⟩ := before.public_forward (printed_family written) fmt vacant held F
    exact (split_checks M _ _).mpr ⟨ih cut first,.require inside issued .empty⟩

variable (input : Input M (directory f large all D) f large all all ss acts tests)
    (labels : Labels D f all) (accepted : Satisfies acts tests)
include input labels accepted

theorem complete (C : GuardedPremises.Interpretation (Names N)) : Presented C .open ss := by
  obtain ⟨F⟩ := JudgmentsWithProofs.exists_interpretation (JudgmentsWithProofs.movedFrame logic.withSplices (Names N))
  exact (presented_iff M C _ _ F).mpr
    (input.forward (prepare labels large) ⟨[],List.append_nil _⟩ accepted F)

open OpenContributions (Extension)
open ReadbackTerms (Entered)

variable {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {x y T : Expr} {P : Name → Prop}

theorem complete_conversion
    (path : Extension ((directory f large all D).book.scope M U) env hs Γ)
    (ctx : Entered .introduced U P (current acts) .safe Γ)
    (typed : Revision.Derives (current acts) U .safe Γ x y T)
    (C : GuardedPremises.Interpretation (Names N)) (F : Host N) :
    Presented C .open ss ∧ Comparison F (after [] ss) (current acts) U env hs x y T :=
  ⟨input.complete labels accepted C,input.terms (prepare labels large)
    ⟨[],List.append_nil _⟩ accepted.1 path ctx typed F⟩

end Input

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
