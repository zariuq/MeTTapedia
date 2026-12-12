module

public import Mettapedia.GSLT.Core.PrefixVerdicts
public import Mathlib.Data.List.Forall2

/-! # Ordered resolution with pending guards and effects

A guard observes its input world. An attempted arm returns its first answer,
if any, and a resulting world. Isolation determines which effects of an
answerless arm are visible to later arms. Pending guards suspend resolution
at their position. Invalid plans are outside this typed interface.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.GuardedResolution
open PrefixVerdicts (Verdict)
variable {W A N : Type*}

inductive Isolation where
  | speculative | immediate
  deriving DecidableEq, Repr

def Isolation.afterFailure (i : Isolation) (before after : W) : W :=
  match i with
  | .speculative => before
  | .immediate => after

structure Arm (N W A : Type*) where
  name : N
  guard : W → Verdict
  attempt : Isolation → W → Option A × W

inductive Outcome (N A : Type*) where
  | exhausted | pending (name : N) | commit (name : N) (answer : A)
  deriving DecidableEq, Repr

/-- An empty tail reports exhaustion. Arm names label a pending or committed
choice. Only the world and these observations are retained. -/
def resolve (i : Isolation) : List (Arm N W A) → W → Outcome N A × W
  | [], w => (.exhausted,w)
  | arm :: rest, w => match arm.guard w with
    | .pending => (.pending arm.name,w)
    | .no => resolve i rest w
    | .yes => match arm.attempt i w with
      | (some a,v) => (.commit arm.name a,v)
      | (none,v) => resolve i rest (i.afterFailure w v)

/-- Resolving a concatenation resumes on the second list exactly at normal
exhaustion of the first, in the world that the first list returned. -/
theorem resolve_append (i : Isolation) (xs ys : List (Arm N W A)) (w : W) :
    resolve i (xs ++ ys) w = match resolve i xs w with
      | (.exhausted,v) => resolve i ys v
      | result => result := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    cases h : x.guard w with
    | pending => simp [resolve,h]
    | no => simpa [resolve,h] using ih w
    | yes =>
      obtain ⟨answer,v,hit⟩ : ∃ a v, x.attempt i w = (a,v) := ⟨_,_,rfl⟩
      cases answer with
      | none => simpa [resolve,h,hit] using ih (i.afterFailure w v)
      | some a => simp [resolve,h,hit]

/-- Every published arm belongs to the declaration and its guard passed
in a world in which the arm actually produced the returned answer. -/
theorem commit_authorized (i : Isolation) (xs : List (Arm N W A)) (w v : W) (name : N) (a : A)
    (committed : resolve i xs w = (.commit name a,v)) :
    ∃ arm ∈ xs, ∃ before, arm.name = name ∧ arm.guard before = .yes ∧
      arm.attempt i before = (some a,v) := by
  induction xs generalizing w with
  | nil => simp [resolve] at committed
  | cons arm rest ih =>
    have later (u : W) (h : resolve i rest u = (.commit name a,v)) :
        ∃ x ∈ arm :: rest, ∃ before, x.name = name ∧ x.guard before = .yes ∧
          x.attempt i before = (some a,v) := by
      obtain ⟨x,member,hit⟩ := ih u h
      exact ⟨x,List.mem_cons_of_mem _ member,hit⟩
    cases g : arm.guard w with
    | pending => simp [resolve,g] at committed
    | no => exact later w (by simpa [resolve,g] using committed)
    | yes =>
      obtain ⟨answer,v',hit⟩ : ∃ a v, arm.attempt i w = (a,v) := ⟨_,_,rfl⟩
      cases answer with
      | none => exact later _ (by simpa [resolve,g,hit] using committed)
      | some b =>
        simp only [resolve,g,hit,Prod.mk.injEq,Outcome.commit.injEq] at committed
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := committed
        exact ⟨arm,List.mem_cons_self,w,rfl,g,hit⟩

/-- Two arms implement the same declared action through a view of the
world. The obligation concerns a single guard and a single attempt. -/
structure Agrees {V : Type*} (view : W → V) (i : Isolation)
    (source : Arm N W A) (target : Arm N V A) : Prop where
  name : source.name = target.name
  guard : ∀ w, source.guard w = target.guard (view w)
  attempt : ∀ w, Prod.map id view (source.attempt i w) = target.attempt i (view w)

/-- An inherited host profile is exact on its observable outcomes and
final worlds if corresponding arms agree on every guard and attempt. -/
theorem resolve_through_view {V : Type*} (view : W → V) (i : Isolation)
    {xs : List (Arm N W A)} {ys : List (Arm N V A)}
    (aligned : List.Forall₂ (Agrees view i) xs ys) (w : W) :
    Prod.map id view (resolve i xs w) = resolve i ys (view w) := by
  induction aligned generalizing w with
  | nil => rfl
  | @cons arm other xs ys agree _ ih =>
    cases guardValue : arm.guard w with
    | pending => simp [resolve, ← agree.guard, guardValue, agree.name]
    | no => simpa [resolve, ← agree.guard, guardValue] using ih w
    | yes =>
      obtain ⟨answer,v,hit⟩ : ∃ a v, arm.attempt i w = (a,v) := ⟨_,_,rfl⟩
      have transfer := agree.attempt w
      rw [hit] at transfer
      cases answer with
      | some a => simp [resolve, ← agree.guard, guardValue, hit, ← transfer, agree.name]
      | none =>
        have effects : view (i.afterFailure w v) = i.afterFailure (view w) (view v) := by cases i <;> rfl
        simpa [resolve, ← agree.guard, guardValue, hit, ← transfer, effects] using ih (i.afterFailure w v)

namespace Controls
structure World where
  ticket : Bool
  log : List Nat
  deriving DecidableEq

def attempt : Arm Nat World Unit :=
  ⟨0,fun _ => .yes,fun _ w => (none, ⟨false, 0 :: w.log⟩)⟩
def waitFor (g : Verdict) : Arm Nat World Unit :=
  ⟨1,fun _ => g,fun _ w => (some (), ⟨false,1 :: w.log⟩)⟩
def fallback : Arm Nat World Unit :=
  ⟨2,fun _ => .yes,fun _ w => (some (), ⟨false,2 :: w.log⟩)⟩

theorem pending_after_failed_transaction :
    resolve .speculative [attempt, waitFor .pending, fallback] ⟨true,[]⟩ =
      (.pending 1, ⟨true,[]⟩) := rfl
theorem pending_after_failed_immediate :
    resolve .immediate [attempt, waitFor .pending, fallback] ⟨true,[]⟩ =
      (.pending 1, ⟨false,[0]⟩) := rfl
theorem definite_no_reaches_fallback :
    resolve .speculative [attempt, waitFor .no, fallback] ⟨true,[]⟩ =
      (.commit 2 (), ⟨false,[2]⟩) := rfl
theorem definite_yes_commits_earlier :
    resolve .speculative [attempt, waitFor .yes, fallback] ⟨true,[]⟩ =
      (.commit 1 (), ⟨false,[1]⟩) := rfl
end Controls
end Mettapedia.GSLT.GuardedResolution
