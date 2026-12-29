module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleProducts
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ClosedRowSupport

/-!
# Independent components of a scheduled library

The commands may be arbitrarily interleaved. When both components
and the combined schedule pass the order test, the visible entries,
permissions and computational laws form a join. There is no need to
supply any accepted history or a separate proof of name disjointness.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

open FamilySchedules (Holds Fact)
open IndependentSignatures (Join ClosedRows)
open IndependentFamilies (Sequence)
open Revision (Grows)

variable {xs ys zs : List Command} {n : Name} {ci : ConstInfo}

theorem all_allowed (large : Bool) (good : ordered [] xs = true)
    (hit : (finalTheory large xs).visible.lookup n = some ci) : constAllowed .safe ci := by
  obtain ⟨e,_,member,_⟩ := lookup_source good large hit
  exact allowed large e member

theorem visible_name (large : Bool) (good : ordered [] xs = true)
    (hit : (finalTheory large xs).visible.lookup n = some ci) :
    n ∈ (published xs).flatMap exports :=
  mentioned large good ⟨ci,hit,all_allowed large good hit⟩

theorem row_in_part (large : Bool) (good : ordered [] xs = true) (whole : ordered [] zs = true)
    (more : Grows (finalTheory large xs) (finalTheory large zs)) :
    ClosedRows (finalTheory large xs) (finalTheory large zs) := by
  intro n _ _ _ _ _ _ _ _ _ _ head grant
  obtain ⟨_,rfl⟩ := fields large whole (.inl grant)
  have mentioned : owner (.inl .equivalence) ∈ (published xs).flatMap exports :=
    visible_name large good head
  obtain ⟨e,used,known⟩ := List.mem_flatMap.mp mentioned
  have flag := exclusive known
  have usedIff : Entry.standard .equivalence ∈ published xs := by
    cases e with
    | standard => cases flag; exact used
    | family => cases flag
  have installed := iff_installed large good usedIff
  cases Option.some.inj (installed.1.symm.trans head)
  refine ⟨(grants large good usedIff).1,?_⟩
  intro ci hit
  cases Option.some.inj ((more.visible.lookup installed.2).symm.trans hit)
  exact installed.2

variable (left : ordered [] xs = true) (right : ordered [] ys = true) (whole : ordered [] zs = true)
    (order : (published zs).Perm (published xs ++ published ys))

include whole order in
theorem separate_parts : List.Disjoint ((published xs).flatMap exports) ((published ys).flatMap exports) := by
  have orderedNames := (order.flatMap_right exports).nodup_iff.mp (distinct_records whole)
  rw [List.flatMap_append,List.nodup_append] at orderedNames
  exact fun n a b => orderedNames.2.2 n a n b rfl

include left right whole order

theorem union_facts (large : Bool) (f : Fact) :
    Holds (finalTheory large zs) f ↔ Holds (finalTheory large xs) f ∨ Holds (finalTheory large ys) f := by
  have first := ((reference large).mpr left).1
  have second := ((reference large).mpr right).1
  have issuedTogether := ((reference large).mpr whole).1
  have combined := IndependentArticles.join Theory.init first second
    (by rw [records,records]; exact separate_parts whole order)
  have perm := order.map (event large)
  rw [List.map_append,← issued,← issued,← issued] at perm
  obtain ⟨more,next⟩ := first.grows Theory.init
  have agreement := (PublicationPermutation.reorder Theory.init issuedTogether combined perm).1
  rw [finalTheory,agreement,IndependentArticles.concat]
  exact IndependentArticles.together Theory.init next more second (Sequence.split.mp combined).2 f

theorem signature_join (large : Bool) :
    Join (finalTheory large xs) (finalTheory large ys) (finalTheory large zs) := by
  have facts := union_facts left right whole order large
  obtain ⟨first,one⟩ := ((reference large).mpr left).1.grows Theory.init
  obtain ⟨second,two⟩ := ((reference large).mpr right).1.grows Theory.init
  obtain ⟨total,all⟩ := ((reference large).mpr whole).1.grows Theory.init
  have l := IndependentSignatures.grows first total (fun f h => (facts f).mpr (.inl h))
  have r := IndependentSignatures.grows second total (fun f h => (facts f).mpr (.inr h))
  exact IndependentSignatures.join_of_facts one two all l r
    (fun _ _ _ a b => separate_parts whole order (visible_name large left a) (visible_name large right b))
    (fun f => (facts f).mp)

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
