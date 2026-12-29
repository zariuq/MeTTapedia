module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityComputation

/-!
# The active equations of any scheduled library

The displayed list is computed from the topics and the natural
elimination policy. It also accounts for all equations contributed
by graph families. A comparison in an ordinary continuation sees
exactly this set. In particular the quotient installation never
removes the equality computation that preceded it.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)

namespace BranchSchedule

open Mettapedia.GSLT.Compilation.Correctness.CodedDerivations (Places)
open NatWeakHead (natRecZeroEq natRecSuccEq)
open PropStructInversion (iffIotaEqn)
open SmallEquality (originalRule)
open MutualBranches (canonical)
open Lean4Lean (VLevel)

noncomputable section

def activeRows (large : Bool) : Entry → List Equation
  | .standard .equality => [originalRule]
  | .standard .equivalence => [iffIotaEqn]
  | .standard .quotient => [quotEqn]
  | .standard .natural => if large then [natRecZeroEq,natRecSuccEq] else []
  | .family g => (MutualBranches.request g canonical).computations
  | _ => []

variable {xs : List Command} {e : Entry} {g : Subject} {large : Bool} {df : Equation}

theorem family_rows (kind : subject large e = some g) :
    activeRows large e = g.request.computations := by
  cases e with
  | family => cases kind; rfl
  | standard i =>
    cases i <;> cases kind <;> first | rfl | cases large <;> rfl

theorem row_origin (large : Bool) (good : ordered [] xs = true)
    (active : (finalTheory large xs).equations df) : df ∈ (published xs).flatMap (activeRows large) := by
  rcases laws Theory.init ((reference large).mpr good).1 active with prior | ⟨there,rfl⟩ | ⟨r,there,member⟩
  · obtain ⟨_,bad,_⟩ := prior
    cases bad
  · rw [issued] at there
    obtain ⟨entry,hit,atEntry⟩ := List.mem_map.mp there
    refine List.mem_flatMap.mpr ⟨entry,hit,?_⟩
    cases entry with
    | family => cases atEntry
    | standard i => cases i <;> cases atEntry; exact List.mem_cons_self
  · rw [issued] at there
    obtain ⟨entry,hit,atEntry⟩ := List.mem_map.mp there
    obtain ⟨_,kind,rfl⟩ := family_iff.mp atEntry
    exact List.mem_flatMap.mpr ⟨entry,hit,(family_rows kind).symm ▸ member⟩

theorem row_active (large : Bool) (good : ordered [] xs = true)
    (present : e ∈ published xs) (member : df ∈ activeRows large e) :
    (finalTheory large xs).equations df := by
  cases kind : subject large e with
  | some g =>
    rw [family_rows kind] at member
    have issued := posted large present
    rw [(described kind id).1] at issued
    have reception := receives (Places.fin ((vocabulary xs).length + 1))
      (alphabet_index xs) (labels xs).distinct good large issued
    have wf : HeadDirectory.Good 0 (List.replicate df.uvars VLevel.zero) := by
      intro u hit
      rw [(List.mem_replicate.mp hit).2]
      trivial
    exact (reception.equations member wf (List.length_replicate ..)).registered
  | none =>
    cases e with
    | family => cases kind
    | standard i =>
      cases i with
      | quotient =>
        obtain rfl := List.mem_singleton.mp member
        exact (authorized_quotient large good present).2.2
      | propositions | choice | classes => cases member
      | _ => cases kind

theorem equation_set (large : Bool) (good : ordered [] xs = true) (df : Equation) :
    (finalTheory large xs).equations df ↔ df ∈ (published xs).flatMap (activeRows large) := by
  refine ⟨row_origin large good,?_⟩
  intro hit
  obtain ⟨_,present,member⟩ := List.mem_flatMap.mp hit
  exact row_active large good present member

theorem Interleaving.State.equation_set {N : Type} [DecidableEq N] {D : Index N} {M : Places N}
    {f : Key → N} {all : List Command} {old : DeclarationOrder.Library N} {t : Theory}
    (cut : Interleaving.State M D f large all xs old t) (df : Equation) :
    t.equations df ↔ df ∈ (published xs).flatMap (activeRows large) := by
  rw [← BranchSchedule.equation_set large cut.good]
  exact ⟨fun h => cut.continued.laws h,fun h => cut.continued.grows.laws h⟩

end

end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
