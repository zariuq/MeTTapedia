module

public import Mettapedia.Machines.AdaptiveSlice

/-!
# Backward propagation of usable residuals

A bad read can enter a state from which no usable answer is possible.
Posing the local implication backwards lets the final state certify
the entire prefix. The same proof applies to a suspension that has not
yet entered a failure state.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AdaptiveSlice.Machine

open ReadOnlyQuery

variable {Input State Key Value : Type} (M : Machine Input State Key Value)

theorem dependencies (store : Key → Value) (usable : State → Prop) (good : Key × Value → Prop)
    (one : ∀ s,
      let seen := run store (M.advance s)
      usable (seen.answer.getD s) → usable s ∧ ∀ p ∈ seen.reads, good p)
    (n : Nat) (s : State) (keep : usable (M.observe store n s).answer.1) :
    usable s ∧ ∀ p ∈ (M.observe store n s).reads, good p := by
  induction n generalizing s with
  | zero =>
    exact ⟨keep,by intro p h; cases h⟩
  | succ n ih =>
    have step := one s
    rw [observe,slice,run_bind] at keep ⊢
    dsimp only at step keep ⊢
    cases moved : (run store (M.advance s)).answer with
    | none =>
      rw [moved] at step keep
      simpa only [run,List.append_nil] using step keep
    | some t =>
      rw [moved] at step keep
      simp only [run_map] at keep ⊢
      obtain ⟨present,ok⟩ := ih t keep
      obtain ⟨earlier,initial⟩ := step present
      exact ⟨earlier,fun p mem => (List.mem_append.mp mem).elim (initial p) (ok p)⟩

end Mettapedia.Machines.AdaptiveSlice.Machine
