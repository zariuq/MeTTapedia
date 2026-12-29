module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SmallEqualityPublication
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedActions

/-!
# Interference between the two equality declarations

The source and reference articles can choose separate interleavings
of the alternative equality prefix with the scheduled component.
When the component is ordered, the sole conflict is a second
equality declaration. Repeated provisional questions are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)

namespace SmallEquality

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Dynamics.EffectTraceInterleaving (Shuffle)
open JudgmentsWithProofs (exists_interpretation movedFrame)
open CodedDerivations (Places)
open OriginalArticle (Steps)
open Execution (Checks)
open SelectedSpine (Host)
open Independent (writes)
open BranchSchedule
open MixedArticleAgreement (Action publications)
open IndependentArticles (OrdinaryQuestions)
open Files (Names)

noncomputable section

namespace Stage

variable {N : Type} [DecidableEq N] {f : Key → N} {xs : List Command} {s : Stage} {large : Bool}
    {ss : Steps N .open} {acts : List Action}

def steps (s : Stage) := s.events.map Action.publish

theorem publications_eq (s : Stage) : publications s.steps = s.events := by cases s <;> rfl

theorem verified_steps (s : Stage) : Verified .empty s.steps := by
  refine ⟨by rw [publications_eq]; exact s.sequence,?_⟩
  cases s <;> exact by nofun

theorem no_requests (s : Stage) : OrdinaryQuestions s.steps := by
  intro e member
  obtain ⟨_,_,wrong⟩ := List.mem_map.mp member
  cases wrong

theorem requests (large : Bool) (xs : List Command) : OrdinaryQuestions (actions large xs) := by
  induction xs with
  | nil => exact by nofun
  | cons c xs ih =>
    intro e used
    cases c with
    | publish =>
      rcases List.mem_cons.mp used with eq | tail
      · cases eq
      exact ih _ tail
    | ask i role =>
      rcases List.mem_cons.mp used with eq | tail
      · cases eq
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at role
        rcases role with rfl | rfl | rfl <;> exact ⟨_,rfl⟩
      exact ih _ tail

theorem readings (order : Shuffle s.steps (actions large xs) acts) :
    Shuffle s.events (publications (actions large xs)) (publications acts) := by
  have observed := IndependentArticles.project order
  rwa [publications_eq] at observed

theorem reference_iff (good : ordered [] xs = true)
    (order : Shuffle s.steps (actions large xs) acts) :
    Verified .empty acts ↔ Entry.standard .equality ∉ published xs := by
  refine ⟨fun accepted => (criterion good (readings order)).mp accepted.1,?_⟩
  intro absent
  exact IndependentArticles.actions Theory.init (s.verified_steps) ((reference large).mpr good)
    s.no_requests (requests large xs) (by rw [publications_eq]; exact s.separate large good absent) order

theorem writes_article (f : Key → N) (large : Bool) (xs : List Command) :
    writes (BranchSchedule.article f large xs) = (published xs).map (f ∘ key) := by
  induction xs with
  | nil => rfl
  | cons cmd xs ih =>
    cases cmd with
    | publish e => exact congrArg (List.cons (f (key e))) ih
    | ask => exact ih

theorem key_in {entry : Entry} (member : entry ∈ s.sources) : key entry ∈ keys xs := by
  cases s <;> simp only [sources,List.mem_cons,List.not_mem_nil,or_false] at member
  · subst entry; exact standard_key _ _
  · rcases member with rfl | rfl <;> exact standard_key _ _
  · rcases member with rfl | rfl | rfl <;> exact standard_key _ _

theorem distinct_iff (s : Stage) (one : Distinct f xs) (large : Bool)
    (good : ordered [] xs = true) :
    List.Disjoint (writes (s.component (alphabet f))) (writes (BranchSchedule.article f large xs)) ↔
      Entry.standard .equality ∉ published xs := by
  rw [labels,writes_article]
  constructor
  · intro disjoint used
    have eq : Entry.standard .equality ∈ s.sources := by cases s <;> exact List.mem_cons_self
    exact disjoint (List.mem_map_of_mem eq) (List.mem_map_of_mem used)
  · intro absent n left right
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp left
    obtain ⟨b,mb,same⟩ := List.mem_map.mp right
    have common := one (key b) (List.mem_append_left _ (List.mem_map_of_mem mb))
      (key a) (key_in ma) same
    have different := s.separate large good absent
    rw [s.names,BranchSchedule.records] at different
    exact different (List.mem_flatMap.mpr ⟨a,ma,BranchSchedule.included a⟩)
      (List.mem_flatMap.mpr ⟨b,mb,common ▸ BranchSchedule.included b⟩)

theorem selected_iff (M : Places N) (one : Distinct f xs) (F : Host N)
    (good : ordered [] xs = true)
    (order : Shuffle (s.component (alphabet f)) (BranchSchedule.article f large xs) ss) :
    Checks F .open [] ss ↔ Entry.standard .equality ∉ published xs :=
  (Independent.shuffle_iff (s.source M one F) ((BranchSchedule.criterion M one large F).mpr good)
    order).trans (distinct_iff s one large good)

theorem article_agreement (M : Places N) (one : Distinct f xs)
    (C : GuardedPremises.Interpretation (Names N)) (good : ordered [] xs = true)
    (sourceOrder : Shuffle (s.component (alphabet f)) (BranchSchedule.article f large xs) ss)
    (referenceOrder : Shuffle s.steps (actions large xs) acts) :
    Presented C .open ss ↔ Verified .empty acts := by
  obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices (Names N))
  rw [presented_iff M _ _ _ F,selected_iff M one F good sourceOrder,reference_iff good referenceOrder]

end Stage
end

end SmallEquality
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
