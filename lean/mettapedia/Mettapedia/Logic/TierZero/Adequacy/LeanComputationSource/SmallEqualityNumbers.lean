module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SmallEqualityJoin
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleEquationSet
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleNaturalDistinct

/-!
# The precise quotient and natural equations after interleaving

An equality prefix with small elimination can be interleaved with
Nonempty, choice and either natural recursor. Quotient installation
is independent of the order in which the two components occur.
The two natural equations appear exactly when the large recursor
has been published. The original equality equation never appears.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Grows)
open Revision.Core (Event)

namespace SmallEquality

open Mettapedia.GSLT.Dynamics.EffectTraceInterleaving (Shuffle)
open Revision.Core (result)
open BranchSchedule
open PropStructInversion (iffIotaEqn)
open NatWeakHead (natTheory natRecZeroEq natRecSuccEq)
open MixedArticleAgreement (publications)
open HeadAction (SourceHistory)
open IndependentSignatures (Ranked)

noncomputable section

variable {xs : List Command} {zs : List Event} {s : Stage} {large : Bool}
    (good : ordered [] xs = true) (support : published xs ⊆ fourTopics)

include support in
theorem no_original : Entry.standard .equality ∉ published xs := by
  intro hit
  have wrong := support hit
  simp [fourTopics] at wrong

include good support in
theorem four_laws (large : Bool) (df : Equation) :
    (finalTheory large xs).equations df ↔
      (Entry.standard .equivalence ∈ published xs ∧ df = iffIotaEqn) ∨
      (large = true ∧ Entry.standard .natural ∈ published xs ∧
        (df = natRecZeroEq ∨ df = natRecSuccEq)) := by
  rw [equation_set large good,List.mem_flatMap]
  constructor
  · rintro ⟨entry,used,member⟩
    have includes := support used
    simp only [fourTopics,List.mem_cons,List.not_mem_nil,or_false] at includes
    rcases includes with rfl | rfl | rfl | rfl
    · exact .inl ⟨used,List.mem_singleton.mp member⟩
    · cases member
    · cases member
    · cases large with
      | false => cases member
      | true =>
        refine .inr ⟨rfl,used,?_⟩
        simpa only [activeRows,ite_true,List.mem_cons,List.not_mem_nil,or_false] using member
  · rintro (⟨used,rfl⟩ | ⟨rfl,used,choice⟩)
    · exact ⟨_,used,List.mem_cons_self⟩
    · refine ⟨_,used,?_⟩
      rcases choice with rfl | rfl
      · exact List.mem_cons_self
      · exact .tail _ List.mem_cons_self

namespace Stage

variable (order : Shuffle s.events (publications (actions large xs)) zs)
include good support order

theorem numbers (active : large = true ∧ Entry.standard .natural ∈ published xs) :
    Grows natTheory (result .empty zs) := by
  rcases active with ⟨rfl,used⟩
  exact (large_extension good used).trans (combined good order (no_original support)).right

theorem signature_laws (df : Equation) :
    (result .empty zs).equations df ↔
      (s ≠ .equality ∧ df = quotEqn) ∨
      (Entry.standard .equivalence ∈ published xs ∧ df = iffIotaEqn) ∨
      (large = true ∧ Entry.standard .natural ∈ published xs ∧
        (df = natRecZeroEq ∨ df = natRecSuccEq)) := by
  rw [full_laws good order (no_original support),four_laws good support]

theorem quotient_conditions (hasQuot : s ≠ .equality)
    (plain : Entry.standard .equivalence ∉ published xs) :
    let t := result .empty zs
    SourceHistory .standard t ∧ Revision.v438.Installed t.env ∧
      ProjectionFree.Inactive t ∧ Ranked t ∧
      (∀ ⦃n c⦄, t.visible.lookup n = some c → c.deltaValue? = none) ∧
      (∀ df, t.equations df ↔ df = quotEqn ∨
        (large = true ∧ Entry.standard .natural ∈ published xs ∧
          (df = natRecZeroEq ∨ df = natRecSuccEq))) ∧
      (large = true ∧ Entry.standard .natural ∈ published xs → Grows natTheory t) := by
  have absent := no_original support
  exact ⟨verified good order absent,installed_in good order absent hasQuot,
    (combined good order absent).inactive s.no_projections (projection_free large good plain),
    rank good order absent,fun ⦃_ _⦄ hit => fixed good order absent hit,fun df => by
      rw [signature_laws good support order,and_iff_right hasQuot]
      simp only [plain,false_and,false_or],
    numbers good support order⟩

theorem no_equality_rule (plain : Entry.standard .equivalence ∉ published xs) :
    ¬ (result .empty zs).equations originalRule := by
  intro active
  rcases (signature_laws good support order _).mp active with earlier | pair | nums
  · exact different_rule earlier.2
  · exact plain pair.1
  · exact beyond_naturals (.inr nums.2.2)

end Stage

end

end SmallEquality
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
