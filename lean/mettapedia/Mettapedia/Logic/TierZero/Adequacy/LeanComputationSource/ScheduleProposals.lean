module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypedSubmission
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduledSupport
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleJoin
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicLabelling

/-!
# Declaration proposals over the scheduled vocabulary

The input names are computed from the publication list before
any typing question is answered. Definitions, opaque values,
theorems, ordinary assumptions and public groups use the same
source operation. Its scope test follows from the reference terms.
The public group format includes a static reservation of its names.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event)
open Revision.Layout (Request)
open _root_.Lean (Name)
open SelectedSpine (Host)
open Execution (Checks)
open DeclarationOrder (after)
open PublicArticle (Test)
open PublicationOrder (Vacant)
open FinalGroup (last)

namespace BranchSchedule

noncomputable section

variable {xs : List Command} {large : Bool} {n : Name} {r : Request}

theorem unused_name (large : Bool) (good : ordered [] xs = true) :
    ¬ exportedNames xs n ↔ (finalTheory large xs).env.lookup n = none := by
  have valid := (library large good).2.1.valid
  rw [exported_names large good]
  constructor
  · intro unused
    cases hit : (finalTheory large xs).env.lookup n with
    | none => rfl
    | some ci =>
      have seen : (finalTheory large xs).visible.lookup n = some ci.hideProof := by
        rw [Theory.visible,valid.revision]
        exact Env.lookup_hideProofs hit
      exact (unused ⟨_,seen,all_allowed large good seen⟩).elim
  · rintro vacant ⟨ci,seen,_⟩
    rw [Theory.visible,valid.revision] at seen
    change ((finalTheory large xs).env.lookup n).map ConstInfo.hideProof = some ci at seen
    rw [vacant] at seen
    cases seen

theorem unused_family (large : Bool) (good : ordered [] xs = true) :
    (∀ ci ∈ r.records, ¬ exportedNames xs ci.name) ↔ Vacant (finalTheory large xs) (.family r) :=
  ⟨fun names => ⟨fun ci hit => (unused_name large good).mp (names ci hit),by nofun⟩,
    fun vacant ci hit => (unused_name large good).mpr (vacant.1 ci hit)⟩

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {f : Key → N}
    {α : AxiomPolicy} {U : Nat} {S : Files.Says N} {j : N} {e : Event} {qs : List Test}

/-- The input directory is available even for a rejected prefix. -/
def opening (M : Places N) (D : Index N) (f : Key → N) (large : Bool)
    (xs : List Command) (U : Nat) : CoreReadback.Book N U :=
  { account M D f large xs U with names := exportedNames xs }

theorem opening_eq (large : Bool) (good : ordered [] xs = true) :
    opening M D f large xs U = account M D f large xs U := by
  rw [opening,exported_names large good]
  rfl

inductive Proposal (M : Places N) (D : Index N) (f : Key → N)
    (large : Bool) (xs : List Command) (α : AxiomPolicy) :
    Nat → Files.Says N → Event → List Test → Prop where
  | ordinary {U ci S} :
      MixedFormation.Printed (exportedNames xs) ((directory f large xs D).book.scope M U) ci S →
      MixedFormation.PolicyFor α .open ci →
      Proposal M D f large xs α U S (.constant ci) (PublicArticle.ordinary α (.constant ci))
  | family {r : Request} {S a flags} :
      FamilyReading.Printed r (opening M D f large xs r.d.uvars) a S →
      FamilyReading.Format r a flags → (∀ ci ∈ r.records, ¬ exportedNames xs ci.name) →
      Proposal M D f large xs α r.d.uvars S (.family r) (PublicArticle.family r a)

theorem Labels.unused (assigned : Labels D f xs) (large : Bool)
    (clear : ¬ exportedNames xs (D.refer j)) :
    j ∉ (after [] (article f large xs)).map Prod.fst := by
  intro used
  obtain ⟨⟨a,line⟩,atSlot,rfl⟩ := List.mem_map.mp used
  obtain ⟨entry,member,rfl,_⟩ := line_at atSlot
  apply clear
  rw [assigned.1 _ (List.mem_append_left _ (List.mem_map_of_mem member))]
  exact List.mem_flatMap.mpr ⟨entry,member,included entry⟩

variable (input : Proposal M D f large xs α U S e qs) (assigned : Labels D f xs)
include input assigned

theorem Proposal.last_iff (good : ordered [] xs = true) (coherent : SpineConditions large xs U)
    (i : Option N) (F : Host N) :
    Checks F .open (after [] (article f large xs)) (last .open i S) ↔
      (∀ j, i = some j → j ∉ (after [] (article f large xs)).map Prod.fst) ∧
        ∀ q ∈ qs, q.holds (finalTheory large xs) := by
  have prior := prior large good
  have ok := generation large good
  cases input with
  | @ordinary U ci S raw authority =>
    have root := supported M D assigned.distinct good large U
    have read := correspondence M D assigned good large coherent 0
    rw [exported_names large good] at raw
    have single := MixedFormation.selected read rfl F prior.valid raw authority
    rw [FinalGroup.last_checked,PublicArticle.at_ordinary,← RawArticle.printed_terms prior.valid raw authority]
    exact and_congr_right fun _ => ⟨fun h => single.mp h.2,fun yes =>
      ⟨PrintedNames.in_scope (fun _ m => root.single ok raw yes m) _,single.mpr yes⟩⟩
  | @family r S a flags written fmt fresh =>
    rw [opening_eq large good] at written
    obtain ⟨_,_,_,display,rfl⟩ := written
    exact FinalGroup.last_iff display (correspondence M D assigned good large coherent 0)
      rfl prior.valid prior.names fmt ((unused_family large good).mp fresh)
      (.generated (supported M D assigned.distinct good large r.d.uvars) ok
        (P := NameCoverage.Active (finalTheory large xs)) .initial) F

theorem Proposal.checks (coherent : ordered [] xs = true → SpineConditions large xs U)
    (i : Option N) (F : Host N) :
    Checks F .open [] (article f large xs ++ last .open i S) ↔
      Accepted .empty large xs ∧
        (∀ j, i = some j → j ∉ (after [] (article f large xs)).map Prod.fst) ∧
        ∀ q ∈ qs, q.holds (finalTheory large xs) := by
  constructor
  · intro run
    obtain ⟨prefixRun,tail⟩ := RelativeSelection.split M (old := []) List.nodup_nil run
    have good := (criterion M assigned.distinct large F).mp prefixRun
    exact ⟨(reference large).mpr good,(input.last_iff assigned good (coherent good) i F).mp tail⟩
  · rintro ⟨earlier,rest⟩
    have good := (reference large).mp earlier
    exact RelativeSelection.splice M (old := []) List.nodup_nil
      ((agreement M assigned.distinct large F).mpr earlier)
      ((input.last_iff assigned good (coherent good) i F).mpr rest)

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
