module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleProposals

/-!
# Checking arbitrary provisional declarations between scheduled entries

Each proposal sees exactly the preceding declarations. A successful
test contributes no binding to any later question. The equivalence
allows an arbitrary suffix, which can publish new declarations or
make further demands in the resulting environment.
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
open Revision.Core (Event)
open SelectedSpine (Host)
open Execution (Checks)
open OriginalArticle (Steps)
open DeclarationOrder (after)
open PublicArticle (Test)
open FinalGroup (last)

namespace BranchSchedule

noncomputable section

structure Trial where
  before : List Command
  universes : Nat
  tests : List Test

def Trial.holds (large : Bool) (attempt : Trial) :=
  ∀ q ∈ attempt.tests, q.holds (finalTheory large attempt.before)

def Trial.ready (large : Bool) (attempt : Trial) :=
  ordered [] attempt.before = true → SpineConditions large attempt.before attempt.universes

variable {xs ys : List Command} {large : Bool}

theorem published_append (xs ys : List Command) :
    published (xs ++ ys) = published xs ++ published ys := by
  induction xs with
  | nil => rfl
  | cons step _ ih =>
    cases step with
    | publish e => exact congrArg (List.cons e) ih
    | ask => exact ih

variable {N : Type} {D : Index N} {M : Places N} {f : Key → N}

theorem Labels.restrict (assigned : Labels D f (xs ++ ys)) : Labels D f xs := by
  rw [Labels,keys,published_append,List.map_append,List.flatMap_append,List.append_assoc] at assigned
  constructor
  · intro k used
    apply assigned.1
    rcases List.mem_append.mp used with old | reserved
    · exact List.mem_append_left _ old
    exact List.mem_append_right _ (List.mem_append_right _ reserved)
  · exact fun _ used => assigned.2 _ (List.mem_append_left _ used)

variable [DecidableEq N]

theorem article_append (f : Key → N) (large : Bool) (xs ys : List Command) :
    article f large (xs ++ ys) = article f large xs ++ article f large ys := by
  induction xs with
  | nil => rfl
  | cons step _ ih =>
    cases step with
    | publish e => exact congrArg (List.cons (.publish (f (key e)) (line f large e))) ih
    | ask i => exact congrArg (List.cons (.require (line f large (.standard i)))) ih

inductive Trials (M : Places N) (D : Index N) (f : Key → N) (large : Bool) :
    List Command → Steps N .open → List Trial → Prop where
  | start : Trials M D f large [] [] []
  | extend {xs ss attempts} (ys : List Command) :
      Trials M D f large xs ss attempts →
      Trials M D f large (xs ++ ys) (ss ++ article f large ys) attempts
  | ask {xs ss attempts α U S e qs} :
      Trials M D f large xs ss attempts → Proposal M D f large xs α U S e qs →
      Trials M D f large xs (ss ++ [.require S]) (attempts ++ [⟨xs,U,qs⟩])

variable {ss : Steps N .open} {attempts : List Trial} {F : Host N}

theorem split_checks (M : Places N) (ss tail : Steps N .open) :
    Checks F .open [] (ss ++ tail) ↔ Checks F .open [] ss ∧ Checks F .open (after [] ss) tail :=
  ⟨RelativeSelection.split M (old := []) List.nodup_nil,
    fun h => RelativeSelection.splice M (old := []) List.nodup_nil h.1 h.2⟩

theorem Proposal.between {α : AxiomPolicy} {U : Nat} {S : Files.Says N} {e : Event}
    {qs : List Test} (input : Proposal M D f large xs α U S e qs) (assigned : Labels D f xs)
    (ready : ordered [] xs = true → SpineConditions large xs U) (tail : Steps N .open) :
    Checks F .open [] (article f large xs ++ (.require S :: tail)) ↔
      Checks F .open [] (article f large xs ++ tail) ∧ ∀ q ∈ qs, q.holds (finalTheory large xs) := by
  rw [split_checks M,split_checks M (article f large xs) tail,and_assoc]
  refine and_congr_right fun head => ?_
  have good := (criterion M assigned.distinct large F).mp head
  have item := input.last_iff assigned good (ready good) none F
  constructor
  · intro run
    cases run with
    | require visible used more => exact ⟨more,(item.mp (.require visible used .empty)).2⟩
  · rintro ⟨more,tests⟩
    have only := item.mpr ⟨by nofun,tests⟩
    cases only with | require visible used _ => exact .require visible used more

variable (input : Trials M D f large xs ss attempts) (assigned : Labels D f xs)
    (ready : ∀ a ∈ attempts, Trial.ready large a)
include input assigned ready

theorem Trials.suffix (F : Host N) (tail : Steps N .open) :
    Checks F .open [] (ss ++ tail) ↔
      Checks F .open [] (article f large xs ++ tail) ∧ ∀ a ∈ attempts, Trial.holds large a := by
  induction input generalizing tail with
  | start => simp [article]
  | extend ys _ ih =>
    rw [List.append_assoc,article_append,List.append_assoc]
    exact ih assigned.restrict ready _
  | ask _ request ih =>
    rw [List.forall_mem_append,List.forall_mem_singleton] at ready
    rw [List.append_assoc,ih assigned ready.1,List.singleton_append,request.between assigned ready.2,
      List.forall_mem_append,List.forall_mem_singleton,and_assoc]
    exact and_congr_right fun _ => and_comm

theorem Trials.agreement (F : Host N) :
    Checks F .open [] ss ↔ Accepted .empty large xs ∧ ∀ a ∈ attempts, Trial.holds large a := by
  have complete := input.suffix assigned ready F []
  rwa [List.append_nil,List.append_nil,BranchSchedule.agreement M assigned.distinct large F] at complete

theorem Trials.final {α : AxiomPolicy} {U : Nat} {S : Files.Says N} {e : Event}
    {qs : List Test} (request : Proposal M D f large xs α U S e qs)
    (coherent : ordered [] xs = true → SpineConditions large xs U)
    (i : Option N) (F : Host N) :
    Checks F .open [] (ss ++ last .open i S) ↔
      Accepted .empty large xs ∧ (∀ a ∈ attempts, Trial.holds large a) ∧
        (∀ j, i = some j → j ∉ (after [] (article f large xs)).map Prod.fst) ∧
        ∀ q ∈ qs, q.holds (finalTheory large xs) := by
  rw [input.suffix assigned ready,request.checks assigned coherent,and_assoc]
  exact and_congr_right fun _ => and_comm

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
