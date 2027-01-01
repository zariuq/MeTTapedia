module

public import Mettapedia.Machines.Cursor.PollingProduct

/-!
# Closure of finite polling views under ordered products

The potential reserves one whole traversal of the right cursor for
each remaining left poll. It also accounts for the two changes of
focus. This conservative measure proves liveness under composition.
The sharper exact charge on exhaustion is computed in Product.drain.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.Polling

variable {S T A B : Type} {p : Pull S A} {q : Pull T B}
    {left : S → List A} {right : T → List B} {φ : S → Nat} {ψ : T → Nat} {k l : Nat}

theorem Live.progress_budget (h : Live p left φ k) {s t : S} (e : p s = (.progress,t)) :
    budget left φ k t < budget left φ k s := by
  unfold budget
  rw [h.progress e]
  exact Nat.add_lt_add_right (h.pay e) _

theorem Live.item_budget (h : Live p left φ k) {s t : S} {x : A} (e : p s = (.item x,t)) :
    budget left φ k t < budget left φ k s := by
  have rel := h.release e
  unfold budget
  rw [h.item e,List.length_cons,Nat.mul_succ]
  omega

namespace Product

variable (root : T)

def view (left : S → List A) (right : T → List B) : State S T A → List (A × B)
  | .outer s => left s ×ˢ right root
  | .inner s x t => (right t).map (x,·) ++ (left s ×ˢ right root)

def room (a : S → Nat) (b : T → Nat) : State S T A → Nat
  | .outer s => a s * (b root + 2)
  | .inner s _ t => a s * (b root + 2) + b t + 1

theorem sound (a : Sound p left) (b : Sound q right) :
    Sound (pull p q root) (view root left right) where
  progress := by
    rintro (s|⟨s,x,t⟩) u e
    · simp only [pull] at e
      split at e <;> cases e
      · rename_i h
        rw [view,a.progress h]; rfl
      · rename_i h
        rw [view,a.item h]; rfl
    · simp only [pull] at e
      split at e <;> cases e
      · rename_i h
        rw [view,b.progress h]; rfl
      · rename_i h
        rw [view,view,b.exhausted h]; rfl
  item := by
    rintro (s|⟨s,x,t⟩) u y e <;> simp only [pull] at e <;> split at e <;> cases e
    rename_i h
    rw [view,b.item h]; rfl
  exhausted := by
    rintro (s|⟨s,x,t⟩) u e <;> simp only [pull] at e <;> split at e <;> cases e
    rename_i h
    rw [view,a.exhausted h]; rfl

private theorem reserve {a b : Nat} (lt : a < b) (n : Nat) :
    a * (n + 2) + n + 1 < b * (n + 2) := by
  have h := Nat.mul_le_mul_right (n+2) lt
  rw [Nat.succ_mul] at h
  omega

theorem live (a : Live p left φ k) (b : Live q right ψ l) :
    Live (pull p q root) (view root left right)
      (room root (budget left φ k) (budget right ψ l)) 0 where
  toSound := sound root a.toSound b.toSound
  pay := by
    rintro (s|⟨s,x,t⟩) u e
    · simp only [pull] at e
      split at e <;> cases e
      · rename_i h
        exact Nat.mul_lt_mul_of_pos_right (a.progress_budget h) (Nat.succ_pos _)
      · rename_i h
        exact reserve (a.item_budget h) _
    · simp only [pull] at e
      split at e <;> cases e
      · rename_i h
        exact Nat.succ_lt_succ (Nat.add_lt_add_left (b.progress_budget h) _)
      · simp only [room]
        omega
  release := by
    rintro (s|⟨s,x,t⟩) u y e <;> simp only [pull] at e <;> split at e <;> cases e
    rename_i h
    exact (Nat.succ_lt_succ (Nat.add_lt_add_left (b.item_budget h) _)).le
  reliable := by
    rintro (s|⟨s,x,t⟩) u reason e <;> simp only [pull] at e <;> split at e <;> cases e
    · exact a.reliable (by assumption)
    · exact b.reliable (by assumption)

end Product

end Mettapedia.Machines.Cursor.Polling
