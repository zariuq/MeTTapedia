module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeaderActions
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionRanking
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleIffReduction

/-!
# Reading the signatures of an arbitrary scheduled library

The order check agrees with a separate reading that discards
each publication's new equations. Its signatures have a rank
and all projecting constructor fields are proposition-valued
below the rank of their own constructor. Consequently a retraction
to these signatures needs no further model hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open _root_.Lean (Name)

namespace BranchSchedule

open Mettapedia.GSLT.Compilation.Correctness.CodedDerivations (Places)
open IndependentSignatures (HeaderEvent HeaderAction HeaderScan headers Ranked)
open InertShapeInversion (PropStructTheory)
open InversionTransfer (ConservativeRetraction)
open SelectedSpine (Host)
open Execution (Checks)

noncomputable section

variable {xs : List Command} {u : Theory} {large : Bool} {U : Nat} {N : Type} [DecidableEq N]
    {f : Key → N} {τ : Expr → Expr}

theorem header_event (large : Bool) (e : Entry) : HeaderEvent (event large e) := by
  cases kind : subject large e with
  | some g =>
    rw [(described kind id).1]
    exact .family (FamilyBasis.of_family (LeanDeclarations.Revised.family_iff.mp g.issued).1)
  | none =>
    cases e with
    | family => cases kind
    | standard i =>
      cases i with
      | quotient => exact .quotient
      | propositions | choice | classes => exact .assumption
      | _ => cases kind

theorem header_actions (large : Bool) (xs : List Command) :
    ∀ a ∈ actions large xs, HeaderAction a := by
  induction xs with
  | nil => exact by nofun
  | cons c xs ih =>
    cases c with
    | publish e => exact List.forall_mem_cons.mpr ⟨header_event large e,ih⟩
    | ask i _ => exact List.forall_mem_cons.mpr ⟨header_event large (.standard i),ih⟩

theorem header_scan (large : Bool) (xs : List Command) (u : Theory) :
    HeaderScan .empty (actions large xs) u ↔ ordered [] xs = true ∧ u = headers (finalTheory large xs) := by
  have reading := HeaderScan.exact (u := u) .empty (header_actions large xs)
  exact reading.trans (and_congr_left fun _ => reference large)

theorem header_agreement (M : Places N) (one : Distinct f xs) (large : Bool) (F : Host N) :
    Checks F .open [] (article f large xs) ↔
      HeaderScan .empty (actions large xs) (headers (finalTheory large xs)) := by
  rw [criterion M one,header_scan,and_iff_left rfl]

theorem header_rank (large : Bool) (good : ordered [] xs = true) :
    Ranked (headers (finalTheory large xs)) := by
  refine IndependentSignatures.header_ranks ?_ ((reference large).mpr good).1 (stable large good)
  rw [issued]
  intro e member
  obtain ⟨item,_,rfl⟩ := List.mem_map.mp member
  exact header_event large item

theorem header_model (large : Bool) (good : ordered [] xs = true) :
    PropStructTheory (headers (finalTheory large xs)) := by
  have rank := header_rank large good
  have valid := IndependentSignatures.headers_valid (library large good).2.1.valid
  have quiet := IndependentSignatures.no_laws (finalTheory large xs)
  by_cases used : Entry.standard .equivalence ∈ published xs
  · have prior : Grows (finalTheory large equivalence) (finalTheory large xs) := by
      rw [equivalence_theory]
      exact growth Theory.init (Subject.standard .iff).issued ((reference large).mpr good).1
        (posted large used)
    refine rank.proof_fields valid (fun ⦃_ _⦄ hit => no_value large good hit) quiet
      (equivalence_headers large) (IndependentSignatures.headers_valid
        (library large (xs := equivalence) rfl).2.1.valid) (IndependentSignatures.header_growth prior) ?_
    intro n grant
    obtain ⟨_,rfl⟩ := fields large good (n := n) (.inl grant)
    exact (equivalence_reduction large).iff_proj
  exact rank.quiet valid (projection_free large good used)
    (fun ⦃_ _⦄ hit => no_value large good hit) quiet

theorem header_inversion (large : Bool) (good : ordered [] xs = true) (U : Nat) (P : Name → Prop) :
    TypeGeneration.ShapeLaws (headers (finalTheory large xs)) U .safe P :=
  .records (header_model large good) (header_records large good) U P

theorem SpineConditions.of_signature (good : ordered [] xs = true)
    (ret : ConservativeRetraction (finalTheory large xs) (headers (finalTheory large xs)) U τ) :
    SpineConditions large xs U :=
  .of_headers good ret (header_model large good)

end

end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
