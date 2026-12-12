module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReportSupport

/-!
# Sequential replay preserves pending jobs and earlier readout

Local replay may extend the map and report a sufficient validation
depth. The agenda runs those local steps in their actual order. A
later map must still rename the earlier public presentations exactly,
and the larger validation depth serves both completed parts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReports

open Mettapedia.Languages.MeTTa.HE
open HELiveRawBodies (Answer)
open HECanonicalReports (renameReport renameReport_agrees)
open IndexedSpaceQuery (NameExtension OutputCoordinates)
open Spec.Eval.Completed (Policy)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ScheduledAlternatives
  (Instruction EvalWork EvalAgenda)

theorem RawWordSupported.extend {p q : Equiv.Perm String} {live reached : List String} {reports : List Answer}
    (known : RawWordSupported live reports) (growth : NameExtension p live q reached) : RawWordSupported reached reports := by
  intro answer found
  cases answer with
  | ordinary _ => exact known _ found
  | raw raw =>
    obtain ⟨value,frame⟩ := raw
    obtain ⟨valueKnown,frameKnown⟩ := known _ found
    exact ⟨fun _ member => growth.keeps (valueKnown member),fun _ member => growth.keeps (frameKnown member)⟩

theorem raw_report_word_agrees (policy : Policy) (keys : List String) (reports : List Answer)
    {p q : Equiv.Perm String} {live : List String} (keyKnown : keys ⊆ live) (known : RawWordSupported live reports)
    (same : ∀ name ∈ live, p name = q name) :
    (word policy keys reports).map (renameReport p) = (word policy keys reports).map (renameReport q) := by
  apply List.map_congr_left
  intro displayed present
  obtain ⟨answer,uttered,rfl⟩ := List.mem_map.mp present
  cases answer with
  | ordinary _ => exact (known _ uttered).elim
  | raw raw =>
    obtain ⟨value,frame⟩ := raw
    obtain ⟨valueKnown,frameKnown⟩ := known _ uttered
    exact renameReport_agrees (presentRaw keys (value,frame)) p q live
      (raw_presentation_supported keys keyKnown valueKnown frameKnown) same

/-- Compose replay of single completed jobs without discarding
occurrences or changing the earlier observations. `move` concerns
one of the actual waiting jobs, not the agenda or its canonical report. -/
theorem supported_raw_agenda_replay {State Job Token : Type} (policy : Policy) (keys : List String)
    (coordinates : OutputCoordinates Token) (leftJob rightJob : Token → Job)
    (relate : Equiv.Perm String → List String → State → State → Prop)
    (leftMachine : Instruction State Job Answer) (rightMachine : Nat → Instruction State Job Answer)
    (items : List Token)
    (move : ∀ (map : Equiv.Perm String) (live : List String) {first second last : State} {item : Token} {reports : List Answer},
      item ∈ items → relate map live first second → coordinates.support item ⊆ live →
      EvalWork leftMachine first (leftJob item) reports last →
      ∃ (next : Equiv.Perm String) (reached : List String) (required : Nat) (otherLast : State),
        NameExtension map live next reached ∧ relate next reached last otherLast ∧ RawWordSupported reached reports ∧
        ∀ depth, required ≤ depth → ∃ replies,
          EvalWork (rightMachine depth) second (rightJob (coordinates.rename map item)) replies otherLast ∧
          List.Forall₂ (RenamedAnswer next) reports replies)
    (p : Equiv.Perm String) (live : List String) {first second last : State} {reports : List Answer}
    (keyKnown : keys ⊆ live) (waiting : items.flatMap coordinates.support ⊆ live)
    (initial : relate p live first second) (ran : EvalAgenda leftMachine first (items.map leftJob) reports last) :
    ∃ (q : Equiv.Perm String) (reached : List String) (required : Nat) (otherLast : State),
      NameExtension p live q reached ∧ relate q reached last otherLast ∧ RawWordSupported reached reports ∧
      ∀ depth, required ≤ depth → ∃ replies, EvalAgenda (rightMachine depth) second
        ((items.map (coordinates.rename p)).map rightJob) replies otherLast ∧
        word policy (keys.map p) replies = (word policy keys reports).map (renameReport q) := by
  induction items generalizing p live first second last reports with
  | nil =>
    cases ran
    exact ⟨p,live,0,second,.refl _ _,initial,(fun _ absent => by cases absent),fun _ _ => ⟨[],.empty _,rfl⟩⟩
  | cons item rest ih =>
    cases ran with
    | cons occurrence remaining =>
      have here : coordinates.support item ⊆ live := fun _ name => waiting (List.mem_append_left _ name)
      obtain ⟨mid,seen,headBound,otherMid,headGrowth,relatedMid,headSupport,replayHead⟩ :=
        move p live List.mem_cons_self initial here occurrence
      have keysSeen : keys ⊆ seen := fun _ name => headGrowth.keeps (keyKnown name)
      have tailSeen : rest.flatMap coordinates.support ⊆ seen := fun _ name =>
        headGrowth.keeps (waiting (List.mem_append_right _ name))
      obtain ⟨q,reached,tailBound,otherLast,tailGrowth,relatedLast,tailSupport,replayTail⟩ :=
        ih (fun map names {_ _ _ _ _} present => move map names (List.mem_cons_of_mem _ present))
          mid seen keysSeen tailSeen relatedMid remaining
      have allHead := headSupport.extend tailGrowth
      refine ⟨q,reached,max headBound tailBound,otherLast,headGrowth.trans tailGrowth,relatedLast,?_,?_⟩
      · intro answer issued
        exact (List.mem_append.mp issued).elim (allHead answer) (tailSupport answer)
      · intro depth enough
        obtain ⟨headReplies,firstWork,headRelated⟩ := replayHead depth ((Nat.le_max_left _ _).trans enough)
        obtain ⟨tailReplies,later,tailPresented⟩ := replayTail depth ((Nat.le_max_right _ _).trans enough)
        have sameKeys : keys.map mid = keys.map p :=
          List.map_congr_left (fun name member => headGrowth.agrees name (keyKnown member))
        have savedTasks : rest.map (coordinates.rename mid) = rest.map (coordinates.rename p) := by
          apply List.map_congr_left
          intro job listed
          apply coordinates.agrees mid p live job
          · intro name used
            exact waiting (List.mem_append_right _ (List.mem_flatMap.mpr ⟨job,listed,used⟩))
          · exact headGrowth.agrees
        rw [savedTasks] at later
        rw [sameKeys] at tailPresented
        refine ⟨headReplies ++ tailReplies,.cons firstWork later,?_⟩
        have headPresented := word_renames policy mid keys headRelated
        rw [sameKeys] at headPresented
        have headStable := raw_report_word_agrees policy keys _ keysSeen headSupport
          (fun name member => (tailGrowth.agrees name member).symm)
        rw [headStable] at headPresented
        simp only [word,List.map_append] at headPresented tailPresented ⊢
        rw [headPresented,tailPresented]

#print axioms raw_report_word_agrees
#print axioms supported_raw_agenda_replay

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReports
