module

public import Mettapedia.Machines.Cursor.PollingOccurrences

/-!
# Liveness of counted cursors and payload projection

A zero-count key can be skipped even when the underlying cursor needs
credits from its items to pay for later progress. Charge the potential
of the inner cursor *and* its remaining item credits to the search for
the next non-empty bucket. The copies subsequently cost one poll each.
Neither measure participates in the transition.

Projection forgets details only at the consuming boundary. A producer
may retain absolute positions or snapshot-local ordinals in its state.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.Polling

variable {S A B : Type} {p : Pull S A} {view : S → List A}
    {potential : S → Nat} {credit : Nat}

def project (f : A → B) (p : Pull S A) : Pull S B := fun s =>
  match p s with
  | (.progress,t) => (.progress,t)
  | (.failed e,t) => (.failed e,t)
  | (.exhausted,t) => (.exhausted,t)
  | (.item x,t) => (.item (f x),t)

theorem Reads.projected (f : A → B) {d s n xs r t} (h : Reads p d s n xs r t) :
    Reads (project f p) d s n (xs.map f) r t := by
  induction h with
  | empty e => exact .empty (by simp [project,e])
  | fault e => exact .fault (by simp [project,e])
  | first e => exact .first (by simp [project,e])
  | progress e _ ih => exact .progress (by simp [project,e]) ih
  | item e _ ih => exact .item (by simp [project,e]) ih

theorem Live.projected (f : A → B) (laws : Live p view potential credit) :
    Live (project f p) (fun s => (view s).map f) potential credit where
  progress := by
    intro s t e
    unfold project at e
    split at e <;> cases e
    rw [laws.progress (by assumption)]
  item := by
    intro s t x e
    unfold project at e
    split at e <;> cases e
    rw [laws.item (by assumption), List.map_cons]
  exhausted := by
    intro s t e
    unfold project at e
    split at e <;> cases e
    rw [laws.exhausted (by assumption),List.map_nil]
  pay := by
    intro s t e
    unfold project at e
    split at e <;> cases e
    exact laws.pay (by assumption)
  release := by
    intro s t x e
    unfold project at e
    split at e <;> cases e
    exact laws.release (by assumption)
  reliable := by
    intro s t r e
    unfold project at e
    split at e <;> cases e
    exact laws.reliable (by assumption)

namespace Occurrences

variable (count : A → Nat)

def inner : State S A → S
  | .seek s | .send s _ _ => s

def remaining (view : S → List A) : State S A → List (A × Nat)
  | .seek s => expand count (view s)
  | .send s x n => block x (n+1) ++ expand count (view s)

@[simp] theorem inner_enter (s : S) (x : A) (n : Nat) :
    inner (enter s x n) = s := by cases n <;> rfl

theorem remaining_enter (s : S) (x : A) (n : Nat) :
    remaining count view (enter s x n) = block x n ++ expand count (view s) := by
  cases n <;> rfl

theorem sound (laws : Sound p view) :
    Sound (pull p count) (remaining count view) where
  progress := by
    rintro (s|⟨s,x,n⟩) t h
    · simp only [pull] at h
      split at h <;> cases h
      · rename_i e
        simp only [remaining,laws.progress e]
      · rename_i x t e
        rw [remaining,remaining_enter,laws.item e]
        rfl
    · cases h
  item := by
    rintro (s|⟨s,x,n⟩) t y h
    · simp only [pull] at h
      split at h <;> cases h
    · cases h
      rw [remaining,remaining_enter]
      rfl
  exhausted := by
    rintro (s|⟨s,x,n⟩) t h
    · simp only [pull] at h
      split at h <;> cases h
      rename_i e
      rw [remaining,laws.exhausted e]
      rfl
    · cases h

theorem live (laws : Live p view potential credit) :
    Live (pull p count) (remaining count view) (budget view potential credit ∘ inner) 0 where
  toSound := sound count laws.toSound
  pay := by
    rintro (s|⟨s,x,n⟩) t h
    · simp only [pull] at h
      split at h <;> cases h
      · rename_i e
        simp only [Function.comp_apply,inner,budget,laws.progress e]
        exact Nat.add_lt_add_right (laws.pay e) _
      · rename_i x t e
        have cost := laws.release e
        rw [Function.comp_apply,inner_enter]
        simp only [Function.comp_apply,inner,budget,laws.item e,
          List.length_cons,Nat.mul_succ]
        omega
    · cases h
  release := by
    rintro (s|⟨s,x,n⟩) t y h
    · simp only [pull] at h
      split at h <;> cases h
    · cases h
      rw [Function.comp_apply,inner_enter]
      exact le_rfl
  reliable := by
    rintro (s|⟨s,x,n⟩) t r h
    · simp only [pull] at h
      split at h <;> cases h
      rename_i e
      exact laws.reliable e
    · cases h

end Occurrences

end Mettapedia.Machines.Cursor.Polling
