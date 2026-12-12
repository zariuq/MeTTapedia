module

public import Mettapedia.GSLT.Dynamics.GuardedResolution

/-! # Which arms allow effect isolation to be changed?

The preview reads guard verdicts and the answers of private trials against
the original snapshot. It publishes no store changes. A transactional run
additionally publishes the winning arm's store. Immediate mode also lets
failed attempts affect the next arm. We characterize exactly the libraries
on which these three readings agree on both result and full final store for
all finite ordered programs, including singleton programs.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.GuardedResolution
namespace EffectIsolation
variable {W A N : Type*}

def preview : List (Arm N W A) → W → Outcome N A
  | [], _ => .exhausted
  | arm :: rest, w => match arm.guard w with
    | .pending => .pending arm.name
    | .no => preview rest w
    | .yes => match (arm.attempt .speculative w).1 with
      | none => preview rest w
      | some a => .commit arm.name a

theorem speculative_preview (xs : List (Arm N W A)) (w : W) :
    (resolve .speculative xs w).1 = preview xs w := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hg : x.guard w <;> simp only [resolve,preview,hg]
    case yes =>
      generalize ht : x.attempt .speculative w = t
      obtain ⟨answer,v⟩ := t
      cases answer
      · exact ih
      · rfl
    case no => exact ih

theorem rollback {xs : List (Arm N W A)} {w : W}
    (noCommit : ∀ name a, preview xs w ≠ .commit name a) :
    (resolve .speculative xs w).2 = w := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hg : x.guard w with
      | pending => simp [resolve,hg]
      | no => simpa only [resolve,hg] using ih (by simpa only [preview,hg] using noCommit)
      | yes =>
        obtain ⟨answer,v,ht⟩ : ∃ a v, x.attempt .speculative w = (a,v) := ⟨_,_,rfl⟩
        cases answer with
        | none =>
          simpa only [resolve,hg,ht,Isolation.afterFailure] using
            ih (by simpa only [preview,hg,ht] using noCommit)
        | some a => exact (noCommit x.name a (by simp [preview,hg,ht])).elim

/-- Only executed arms matter. A failed private trial is allowed to write
arbitrarily. An immediate write is exposed even when the arm finds no answer. -/
def Transparent (arm : Arm N W A) : Prop :=
  ∀ w, arm.guard w = .yes →
    (arm.attempt .immediate w).1 = (arm.attempt .speculative w).1 ∧
    (arm.attempt .immediate w).2 = w ∧
    (∀ a, (arm.attempt .speculative w).1 = some a → (arm.attempt .speculative w).2 = w)

private theorem local_iff (arm : Arm N W A) :
    Transparent arm ↔ ∀ i w, resolve i [arm] w = (preview [arm] w,w) := by
  constructor
  · intro trans i w
    cases hg : arm.guard w with
    | pending => simp [resolve,preview,hg]
    | no => simp [resolve,preview,hg]
    | yes =>
      obtain ⟨answer,liveStore,published⟩ := trans w hg
      obtain ⟨a,v,hs⟩ : ∃ a v, arm.attempt .speculative w = (a,v) := ⟨_,_,rfl⟩
      obtain ⟨b,u,hi⟩ : ∃ b u, arm.attempt .immediate w = (b,u) := ⟨_,_,rfl⟩
      simp only [hi,hs] at answer liveStore published
      subst b; subst u
      cases a with
      | none => cases i <;> simp [resolve,preview,hg,hs,hi,Isolation.afterFailure]
      | some a =>
        obtain rfl := published a rfl
        cases i <;> simp [resolve,preview,hg,hs,hi]
  · intro one w hg
    have fast := one .immediate w
    have txn := one .speculative w
    obtain ⟨a,v,hs⟩ : ∃ a v, arm.attempt .speculative w = (a,v) := ⟨_,_,rfl⟩
    obtain ⟨b,u,hi⟩ : ∃ b u, arm.attempt .immediate w = (b,u) := ⟨_,_,rfl⟩
    cases a <;> cases b <;>
      simp_all [resolve,preview,Isolation.afterFailure]

private theorem preview_cons (arm : Arm N W A) (rest : List (Arm N W A)) (w : W) :
    preview (arm :: rest) w = match preview [arm] w with
      | .exhausted => preview rest w
      | other => other := by
  cases hg : arm.guard w <;> simp [preview,hg]
  cases (arm.attempt .speculative w).1 <;> rfl

theorem all_programs_iff (library : Set (Arm N W A)) :
    (∀ (xs : List (Arm N W A)), (∀ a ∈ xs, a ∈ library) →
      ∀ i w, resolve i xs w = (preview xs w,w)) ↔ ∀ a ∈ library, Transparent a := by
  constructor
  · intro programs a member
    exact (local_iff a).mpr (programs [a] (by simpa using member))
  · intro locals xs
    induction xs with
    | nil => intros; rfl
    | cons a xs ih =>
      intro inside i w
      have head := (local_iff a).mp (locals a (inside a List.mem_cons_self)) i w
      have tail := ih (fun b hb => inside b (List.mem_cons_of_mem _ hb)) i w
      rw [show a :: xs = [a] ++ xs from rfl,resolve_append,head]
      change _ = (preview (a :: xs) w,w)
      conv_rhs => rw [preview_cons a xs w]
      cases preview [a] w <;> first | exact tail | rfl

/-- For an observation that hides part of the store, single-arm checks are
still complete when quantified over indistinguishable initial states. In
particular, hidden writes must not change a later visible decision. -/
theorem observed_programs_iff {V : Type*} (view : W → V) (library : Set (Arm N W A)) :
    (∀ (xs : List (Arm N W A)), (∀ a ∈ xs, a ∈ library) → ∀ i w v, view v = view w →
      Prod.map id view (resolve i xs v) = (preview xs w,view w)) ↔
    ∀ a ∈ library, ∀ i w v, view v = view w →
      Prod.map id view (resolve i [a] v) = (preview [a] w,view w) := by
  constructor
  · intro programs a member
    exact programs [a] (by simpa using member)
  · intro localLaw xs
    induction xs with
    | nil => intro _ _ w v same; exact Prod.ext rfl same
    | cons a xs ih =>
      intro inside i w v same
      have head := localLaw a (inside a List.mem_cons_self) i w v same
      obtain ⟨out,next,h⟩ : ∃ out next, resolve i [a] v = (out,next) := ⟨_,_,rfl⟩
      rw [h] at head
      have result := congrArg Prod.fst head
      have after := congrArg Prod.snd head
      change out = preview [a] w at result
      change view next = view w at after
      rw [show a :: xs = [a] ++ xs from rfl,resolve_append,h,result]
      conv_rhs => rw [show [a] ++ xs = a :: xs from rfl,preview_cons a xs w]
      cases preview [a] w with
      | exhausted => exact ih (fun b hb => inside b (List.mem_cons_of_mem _ hb)) i w next after
      | pending _ => exact Prod.ext rfl after
      | commit _ _ => exact Prod.ext rfl after

namespace Controls
def failed : Arm Bool Bool Bool := ⟨false,fun _ => .yes,fun _ _ => (none,true)⟩
def readFlag : Arm Bool Bool Bool := ⟨true,fun _ => .yes,fun _ w => (some w,w)⟩

theorem later_answer_changes :
    resolve .immediate [failed,readFlag] false = (.commit true true,true) ∧
    resolve .speculative [failed,readFlag] false = (.commit true false,false) := ⟨rfl,rfl⟩

def privateScratch : Arm Bool Bool Bool :=
  ⟨false,fun _ => .yes,fun i w => (none, i.afterFailure (!w) w)⟩

theorem failed_private_write_is_transparent : Transparent privateScratch := by
  intro w _
  exact ⟨rfl,rfl,fun _ h => by cases h⟩
end Controls
end EffectIsolation
end Mettapedia.GSLT.GuardedResolution
