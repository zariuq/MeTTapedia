module

public import Mettapedia.Machines.ForeignCall.Session

/-!
# Resuming and starting over

Restart reinstalls the original work list in the *current* world with
the committed transcript retained. If the world is the same, replaying
the old contraction count recovers the full cut exactly when no item
was delivered. This checks answers as well as effects. In particular
a private nondeterministic search with a published answer cannot be
silently restarted. This is a semantic test separate from the cost of
having to repeat the computation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ForeignCall.Session

variable {V W E Task : Type}

def prepend (items : List (Item V E)) (s : Session V W E Task) : Session V W E Task :=
  {s with history := items ++ s.history}

def restart (origin cut : Session V W E Task) : Session V W E Task :=
  {cut with work := origin.work}

variable (next : W → Task → Pulse V W E Task)

theorem prepend_step (s : Session V W E Task) (items : List (Item V E)) :
    step next (prepend items s) = prepend items (step next s) := by
  obtain ⟨w,queue,h⟩ := s
  cases queue with
  | nil => rfl
  | cons a rest =>
    simp only [step,prepend]
    cases next w a <;> simp [takeStep]

theorem prepend_run (n : ℕ) (s : Session V W E Task) (items : List (Item V E)) :
    run next n (prepend items s) = prepend items (run next n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [run,run,prepend_step,ih]

theorem restart_iff (n : ℕ) (s : Session V W E Task)
    (same : (run next n s).world = s.world) :
    run next n (restart s (run next n s)) = run next n s ↔
      (run next n s).history = s.history := by
  obtain ⟨w,qs,h⟩ := s
  let src : Session V W E Task := ⟨w,qs,[]⟩
  have cut : run next n ⟨w,qs,h⟩ = prepend h (run next n src) := by
    simpa [src,prepend] using prepend_run next n src h
  rw [cut] at same ⊢
  let added := (run next n src).history
  have again : restart ⟨w,qs,h⟩ (prepend h (run next n src)) =
      prepend (h ++ added) src := by
    change (run next n src).world = w at same
    simp [restart,prepend,src,added] at same ⊢
    exact same
  rw [again,prepend_run]
  constructor
  · intro eq
    have length := congrArg (fun t => t.history.length) eq
    change ((h ++ added) ++ added).length = (h ++ added).length at length
    simp only [List.length_append] at length
    have none : added = [] := List.length_eq_zero_iff.mp (by omega)
    change h ++ added = h
    simp [none]
  · intro eq
    change h ++ added = h at eq
    rw [eq]

theorem restart_continue (n k : ℕ) (s : Session V W E Task)
    (same : (run next n s).world = s.world)
    (quiet : (run next n s).history = s.history) :
    run next (n+k) (restart s (run next n s)) = run next k (run next n s) := by
  rw [run_add,(restart_iff next n s same).mpr quiet]

/-- Every intervening portion of a silent run was silent. -/
theorem first_quiet {n : ℕ} {s : Session V W E Task}
    (quiet : (run next (n+1) s).history = s.history) : (step next s).history = s.history := by
  have h := prefix_run next n (step next s)
  rw [run] at quiet
  rw [quiet] at h
  exact h.eq_of_length_le (prefix_step next s).length_le

end Mettapedia.Machines.ForeignCall.Session
