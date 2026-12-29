module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SmallEqualityHeaders

/-!
# Separating equivalence from an interleaved quotient article

Every command order over the four independent topics can place
its equivalence group first for reasoning about the final theory.
The two histories used in the join are verified separately. The
disjointness proof comes from the actual admissible permutation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event)
open IndependentFamilies (Sequence)

namespace SmallEquality

open Mettapedia.GSLT.Dynamics.EffectTraceInterleaving (Shuffle)
open IndependentSignatures (Join)
open MixedArticleAgreement (publications)
open Revision.Core (result)
open BranchSchedule

noncomputable section

namespace Stage

variable {xs ys : List Command} {zs : List Event} {s : Stage} {large : Bool}

theorem extract (good : ordered [] xs = true) (support : published xs ⊆ fourTopics)
    (used : Entry.standard .equivalence ∈ published xs) :
    ∃ ys, ordered [] ys = true ∧ published ys ⊆ fourTopics ∧
      Entry.standard .equivalence ∉ published ys ∧
      (published xs).Perm (published equivalence ++ published ys) := by
  obtain ⟨left,base,right,parts⟩ := partition good support
  have goodRest := parts.orders.2.2.2.2
  have missing : Entry.standard .equivalence ∉ published (base ++ right) := by
    rcases parts.middle with rfl | rfl | rfl <;> rcases parts.numbers with rfl | rfl <;>
      simp [existence,natural,published]
  have permutation := parts.order
  rw [List.append_assoc,← published_append] at permutation
  rcases parts.proof with rfl | rfl
  · exact (missing (permutation.mem_iff.mp used)).elim
  exact ⟨_,goodRest,fun _ h => support (permutation.mem_iff.mpr (List.mem_append_right _ h)),
    missing,permutation⟩

theorem numbers_without_iff (split : (published xs).Perm (published equivalence ++ published ys)) :
    Entry.standard .natural ∈ published xs ↔ Entry.standard .natural ∈ published ys := by
  rw [split.mem_iff,List.mem_append]
  exact or_iff_right (fun h => nomatch List.mem_singleton.mp h)

def rest (s : Stage) (large : Bool) (ys : List Command) :=
  result .empty (s.events ++ publications (actions large ys))

theorem division (good : ordered [] xs = true)
    (order : Shuffle s.events (publications (actions large xs)) zs)
    (support : published xs ⊆ fourTopics)
    (other : ordered [] ys = true)
    (split : (published xs).Perm (published equivalence ++ published ys)) :
    Join (finalTheory large equivalence) (s.rest large ys) (result .empty zs) := by
  have first : Sequence .standard .empty (publications (actions large equivalence)) :=
    ((reference large).mpr rfl).1
  have remaining : published ys ⊆ fourTopics :=
    fun _ m => support (split.mem_iff.mpr (List.mem_append_right _ m))
  have second : Sequence .standard .empty (s.events ++ publications (actions large ys)) :=
    (criterion other (.append _ _)).mpr (no_original remaining)
  have both := (criterion good order).mpr (no_original support)
  have events : (publications (actions large xs)).Perm
      (publications (actions large equivalence) ++ publications (actions large ys)) := by
    rw [issued,issued,issued,← List.map_append]
    exact split.map _
  have merged := order.perm_append.trans ((events.append_left _).trans (List.perm_append_comm_assoc ..))
  refine IndependentSignatures.joined_order first second ?_ both merged
  have permutation := (merged.flatMap_right (LeanDeclarations.Revised.records .empty)).map ConstInfo.name
  have distinct := permutation.nodup_iff.mp (both.distinct Theory.init).1
  change (IndependentFamilies.names .empty (publications (actions large equivalence) ++
    (s.events ++ publications (actions large ys)))).Nodup at distinct
  rw [IndependentArticles.emissions,List.nodup_append] at distinct
  exact fun n l r => distinct.2.2 n l n r rfl

end Stage
end

end SmallEquality
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
