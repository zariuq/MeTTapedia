module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorFormation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Introductions
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Simultaneous induction across different authored judgments

An introduction may require a judgment which returns to the first
through another part of the presentation. Reason about the whole
least derivation while using a separate exhaustive reading at each
of the selected judgments.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace MutualReadings
open Introductions (Predicate ReadingOf)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  [DecidableEq V] {D E : Predicate B}

/-- At any site one can already establish the result, or invoke the
reading of that site's judgment with all induction hypotheses. -/
def Case (D E : Predicate B) (q : Query Judged B) : Prop :=
  E q ∨ ∃ (j : Fin LogicRange.judgmentCount) (sites : List Nat) (P : Predicate B → Predicate B),
    q.conclusion.head.index = .inl j ∧ ReadingOf j sites P ∧
      ∀ ⦃u⦄, P (fun z => D z ∧ E z) u → E u

theorem together (closed : (pageOf logicText).Closed B D)
    (hyp : ∀ {Γ} {hs : Facts Judged B Γ} {a}, a ∈ hs → E ⟨Γ,hs,a⟩)
    (step : ∀ q, Case D E q) :
    (pageOf logicText).Closed B (fun q => D q ∧ E q) := by
  obtain ⟨I⟩ := exists_interpretation B
  have old := (closedOf_split _ I (ofClaims_of_fits fits_logic) _).mp
    (((pageOf logicText).closed_logic B I _).mpr closed)
  refine ((pageOf logicText).closed_logic _ I _).mp
    ((closedOf_split _ I (ofClaims_of_fits fits_logic) _).mpr
      ⟨fun mem => ⟨old.hypothesis mem,hyp mem⟩,?_⟩)
  intro s Γ _ σ θ hs premises
  refine ⟨old.rule s Γ trivial σ θ hs (fun a mem => ?_),?_⟩
  · obtain ⟨q,rfl⟩ := ofClaims_of_fits fits_logic s a mem
    exact (premises _ mem).1
  let goal : Query Judged B := ⟨Γ,hs,
    GuardedPremises.supply θ (unit B) (empty B) (SortInstantiation.atContext σ s.reading.body.2)⟩
  rcases step goal with yes | ⟨j,sites,P,same,r,prove⟩
  · exact yes
  have target : ((pageOf logicText).conclusion s).head.index = .inl j := same
  rcases r.cover.cases s target with chosen | impossible
  · have all := (r.exactRead I (fun z => D z ∧ E z)).mpr (by
      intro q need
      exact ⟨r.generate closed (r.weaken (fun _ z => z.1) need),prove need⟩)
    exact (all _ chosen Γ σ θ hs premises).2
  · contradiction

theorem invariant {A : ClosedJudgment Judged B → Prop}
    (hyp : ∀ {Γ} {hs : Facts Judged B Γ} {a}, a ∈ hs → E ⟨Γ,hs,a⟩)
    (extra : ∀ ps u, (equality.instances (declared logicText.judgments) ⊔ Lines A : Instances LogicRange.Judged B) ps u → E u)
    (step : ∀ q, Case (From A) E q)
    {q : Query Judged B} (shown : From A q) : E q := by
  refine (shown _ (together (pageOf logicText).derivesBy_closed hyp step) ?_).2
  intro ps u rule all
  exact ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1),extra _ _ rule⟩

end MutualReadings
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
