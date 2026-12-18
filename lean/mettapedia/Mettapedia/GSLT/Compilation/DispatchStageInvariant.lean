module

public import Mettapedia.GSLT.Compilation.DispatchStageAdmission

/-! # The worlds carried by reachable dispatch states

Every active service and store is an object built from the original guest's
constructors. This invariant excludes injected dispatch controls even when
the guest has infinitely many well-formed stores.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchStageMachine
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step)
open Control.AuthoredEvaluation (Machine)
open DispatchSourceResolution (Result Source)
open EvaluationMachineLowering.RootExecution (Alphabet Ground ranked rankedList)

def Invariant (a : Alphabet) (arms : List String) : State → Prop
  | .scan i w => i ≤ arms.length ∧ Ground a w
  | .guard_ i w t | .trial i w t => i < arms.length ∧ Ground a w ∧ Ground a t
  | .done_ (.pending name,w) => name ∈ arms ∧ Ground a w
  | .done_ (.exhausted,w) => Ground a w
  | .done_ (.commit name answer,w) => name ∈ arms ∧ Ground a answer ∧ Ground a w

private theorem call_ranked {a : Alphabet} {w : Pattern} {head arm : String}
    (h : (head,2) ∈ a) (arg : (arm,0) ∈ a) (world : Ground a w) :
    Ground a (.apply head [.apply arm [],w]) := by
  simp [Ground,ranked,rankedList,h,arg] at world ⊢
  exact world

private theorem failure_ground {a : Alphabet} (s : Source) {w v : Pattern} (saved : Ground a w) (written : Ground a v) :
    Ground a (s.mode.isolation.afterFailure w v) := by
  cases h : s.mode <;> first | exact saved | exact written

private theorem success_ground {a : Alphabet} (s : Source) {w v : Pattern} (saved : Ground a w) (written : Ground a v) :
    Ground a (s.mode.afterSuccess w v) := by cases h : s.mode <;> first | exact saved | exact written

theorem preserves {p s arms m} (q : Qualified p s arms m) {x y : State}
    (active : Invariant (alphabet s.language) arms x) (event : Move s arms x y) :
    Invariant (alphabet s.language) arms y := by
  cases x with
  | done_ r => exact event.elim
  | scan i w =>
    obtain ⟨le,ground⟩ := active
    unfold Move at event
    cases h : arms[i]? with
    | none => obtain ⟨_,rfl⟩ := (by simpa [h] using event : i = arms.length ∧ y = .done_ (.exhausted,w)); exact ground
    | some arm =>
      obtain rfl : y = .guard_ i w (s.guardTerm arm w) := by simpa [h] using event
      exact ⟨(List.getElem?_eq_some_iff.mp h).choose,ground,
        call_ranked q.calls.1 (q.calls.2.2 arm (List.mem_of_getElem? h)) ground⟩
  | guard_ i w t =>
    obtain ⟨lt,ground,operand⟩ := active
    obtain ⟨arm,atArm,go⟩ := event
    have arm_ := List.mem_of_getElem? atArm
    cases h : s.guardReply t with
    | none =>
      obtain ⟨u,move,rfl⟩ := (by simpa [h] using go : ∃ u, Step s.env s.language t u ∧ y = .guard_ i w u)
      exact ⟨lt,ground,RecursiveGuestLowering.Isolation.preserves q.guest _ operand ((guest_step q operand).mpr move)⟩
    | some verdict =>
      obtain rfl : y = guardReturn s i arm w verdict := by simpa [h] using go
      cases verdict with
      | yes =>
        have op : ((if s.mode == .immediate then s.interface.liveOp else s.interface.privateOp),2) ∈ alphabet s.language := by
          cases mode : s.mode <;> simpa [mode] using q.calls.2.1
        exact ⟨lt,ground,call_ranked op (q.calls.2.2 arm arm_) ground⟩
      | no => exact ⟨lt,ground⟩
      | pending => exact ⟨arm_,ground⟩
  | trial i w t =>
    obtain ⟨lt,ground,operand⟩ := active
    obtain ⟨arm,atArm,go⟩ := event
    cases h : s.trialReply t with
    | none =>
      obtain ⟨u,move,rfl⟩ := (by simpa [h] using go : ∃ u, Step s.env s.language t u ∧ y = .trial i w u)
      exact ⟨lt,ground,RecursiveGuestLowering.Isolation.preserves q.guest _ operand ((guest_step q operand).mpr move)⟩
    | some outcome =>
      obtain rfl := (read_trial s t outcome).mp h
      obtain rfl : y = trialReturn s i arm w outcome := by simpa [h] using go
      obtain ⟨value,v⟩ := outcome
      cases value with
      | none =>
        have parts := (Bool.and_eq_true_iff.mp operand).2
        exact ⟨lt,failure_ground s ground (Bool.and_eq_true_iff.mp parts).1⟩
      | some a =>
        have parts := (Bool.and_eq_true_iff.mp operand).2
        obtain ⟨answer,tail⟩ := Bool.and_eq_true_iff.mp parts
        exact ⟨List.mem_of_getElem? atArm,answer,success_ground s ground (Bool.and_eq_true_iff.mp tail).1⟩

theorem head_active {a arms x} (ok : Invariant a arms x) : x.parts.1 ∈ directory arms.length := by
  cases x with
  | scan i w => simpa [State.parts,directory] using (show i < arms.length + 1 from Nat.lt_succ_of_le ok.1)
  | guard_ i w t => simpa [State.parts,directory] using (show i < arms.length from ok.1)
  | trial i w t => simpa [State.parts,directory] using (show i < arms.length from ok.1)
  | done_ r => obtain ⟨o,w⟩ := r; cases o <;> simp [State.parts,directory]
end Mettapedia.GSLT.Compilation.DispatchStageMachine
