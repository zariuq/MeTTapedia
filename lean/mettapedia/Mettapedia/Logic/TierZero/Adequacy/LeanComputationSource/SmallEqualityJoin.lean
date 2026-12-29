module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SmallEqualityStages
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArticleJoinHistory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedModels

/-!
# The alternative equality article in a scheduled library

A scheduled component lacking equality is disjoint from all
three prefixes of the alternative article. Its commands can
be interleaved freely with those publications, preserving all
facts on both sides. A canonical equality on either side would
create a name conflict before any issue about inversion.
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
open _root_.Lean (Name)

namespace SmallEquality

open Mettapedia.GSLT.Dynamics.EffectTraceInterleaving (Shuffle)
open Revision.Core (result)
open BranchSchedule
open MixedArticleAgreement (publications)

noncomputable section

open HeadAction (SourceHistory)
open IndependentSignatures (Join Ranked)

namespace Stage

variable {xs : List Command} {zs : List Event} {s : Stage} {large : Bool}

theorem source_history (s : Stage) : SourceHistory .standard s.theory := by
  refine ⟨s.history,rfl,.inactive s.no_projections,?_⟩
  intro hit
  have seen := IndependentSignatures.visible_in_names s.sequence hit
  rw [s.names] at seen
  obtain ⟨e,member,hit⟩ := List.mem_flatMap.mp seen
  have wrong := exclusive (k := .inl .natural) hit
  cases s <;> simp only [sources,List.mem_cons,List.not_mem_nil,or_false] at member
  · subst e; cases wrong
  · rcases member with rfl | rfl <;> cases wrong
  · rcases member with rfl | rfl | rfl <;> cases wrong

theorem separate (s : Stage) (large : Bool) (good : ordered [] xs = true)
    (absent : Entry.standard .equality ∉ published xs) :
    List.Disjoint (IndependentFamilies.names .empty s.events)
      (IndependentFamilies.names .empty (publications (actions large xs))) := by
  rw [s.names,BranchSchedule.records]
  have noQ : Entry.standard .quotient ∉ published xs :=
    fun h => absent (required good h List.mem_cons_self)
  have noS : Entry.standard .classes ∉ published xs :=
    fun h => absent (required good h List.mem_cons_self)
  have pieces (e) (member : e ∈ s.sources) :
      List.Disjoint (exports e) ((published xs).flatMap exports) := by
    cases s <;> simp only [sources,List.mem_cons,List.not_mem_nil,or_false] at member
    · subst e; exact separate_exports absent
    · rcases member with rfl | rfl
      · exact separate_exports absent
      · exact separate_exports noQ
    · rcases member with rfl | rfl | rfl
      · exact separate_exports absent
      · exact separate_exports noQ
      · exact separate_exports noS
  intro n left
  obtain ⟨e,member,hit⟩ := List.mem_flatMap.mp left
  exact pieces e member hit

theorem collision (s : Stage) (large : Bool) (present : Entry.standard .equality ∈ published xs)
    (order : Shuffle s.events (publications (actions large xs)) zs) :
    ¬ Sequence .standard .empty zs := by
  intro issued
  have unique := (issued.distinct Theory.init).1
  have perm := (order.perm_append.flatMap_right (LeanDeclarations.Revised.records .empty)).map ConstInfo.name
  have separate := perm.nodup_iff.mp unique
  change (IndependentFamilies.names .empty (s.events ++ publications (actions large xs))).Nodup at separate
  rw [IndependentArticles.emissions,s.names,BranchSchedule.records,List.nodup_append] at separate
  have left : eqName ∈ s.sources.flatMap exports := by cases s <;> exact List.mem_cons_self
  have right : eqName ∈ (published xs).flatMap exports := List.mem_flatMap.mpr
    ⟨_,present,List.mem_cons_self⟩
  exact separate.2.2 _ left _ right rfl

variable (good : ordered [] xs = true)
    (order : Shuffle s.events (publications (actions large xs)) zs)
include good order

theorem criterion : Sequence .standard .empty zs ↔ Entry.standard .equality ∉ published xs :=
  ⟨fun issued seen => collision s large seen order issued,fun absent =>
    IndependentArticles.shuffle Theory.init s.sequence ((reference large).mpr good).1
      (s.separate large good absent) order⟩

variable (absent : Entry.standard .equality ∉ published xs)
include absent

theorem combined : Join s.theory (finalTheory large xs) (result .empty zs) :=
  IndependentSignatures.joined_shuffle s.sequence ((reference large).mpr good).1
    (s.separate large good absent) order

theorem verified : SourceHistory .standard (result .empty zs) :=
  (combined good order absent).history s.source_history (Interleaving.scheduled_history large good)
    (((criterion good order).mpr absent).builds .empty).exact_library.1

theorem full_laws (df : Equation) :
    (result .empty zs).equations df ↔
      s ≠ .equality ∧ df = quotEqn ∨ (finalTheory large xs).equations df := by
  rw [(combined good order absent).laws_iff, s.laws]

theorem fixed {n : Name} {ci : ConstInfo} (hit : (result .empty zs).visible.lookup n = some ci) :
    ci.deltaValue? = none :=
  (combined good order absent).no_delta (fun ⦃_ _⦄ seen => s.no_bodies seen)
    (fun ⦃_ _⦄ seen => no_value large good seen) hit

theorem installed_in (hasQuot : s ≠ .equality) : Revision.v438.Installed (result .empty zs).env :=
  (s.installed hasQuot).mono (combined good order absent).left.names

theorem rank : Ranked (result .empty zs) := by
  have checked := verified good order absent
  exact .history checked.history checked.pinned checked.stable

end Stage

end

end SmallEquality
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
