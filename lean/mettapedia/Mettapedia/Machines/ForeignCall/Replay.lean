module

public import Mettapedia.Machines.ForeignCall.Questions

/-!
# Restart after an edit outside the executed prefix

Follow the actual register control state. In each step only the
question under the active binders can inspect the world. The union of
the resulting dynamic read sets is sufficient to replay a silent prefix
in an updated world. No evidence is required for an untaken branch.

Restarting pays for the prefix again. The theorem relates an extra
prefix of execution to direct continuation in the same updated world.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ForeignCall.Questions

open Session

variable {V Q K D E : Type} [DecidableEq K]

abbrev FastState (K D E V Q : Type) := Fast V Q (Store K D) (Effect K D E)

variable (lib : Library K D E V Q)

def probing (w : Store K D) : Code V Q → Finset K
  | .foreign q _ => (lib q).reads w
  | .store p _ _ _ => probing w p
  | _ => ∅

def touched (s : FastState K D E V Q) :=
  match s.work with
  | [] => ∅
  | j :: _ => probing lib s.world j.code

def footprint : ℕ → FastState K D E V Q → Finset K
  | 0, _ => ∅
  | n+1, s => touched lib s ∪ footprint n (step (machine (host lib)) s)

def inWorld (s : FastState K D E V Q) (w : Store K D) : FastState K D E V Q :=
  {s with world := w}

private theorem under (s : FastState K D E V Q) (t : List (Job V Q))
    (p : Code V Q) (fs : List (Frame V Q)) (w : Store K D)
    (quiet : (takeStep s t (dispatch (host lib) s.world p fs)).history = s.history)
    (same : Script.Agree s.world w (probing lib s.world p)) :
    takeStep (inWorld s w) t (dispatch (host lib) w p fs) =
      inWorld (takeStep s t (dispatch (host lib) s.world p fs)) w := by
  induction p generalizing fs with
  | returned v => cases fs <;> rfl
  | stop | split => rfl
  | store _ dst file resume ih _ => exact ih (⟨dst,file,resume⟩ :: fs) quiet same
  | foreign q miss _ =>
    rw [probing] at same
    have unchanged := ((lib q).depends _ _ same).1
    simp only [dispatch,host,← unchanged] at quiet ⊢
    generalize (lib q).play s.world = result at quiet ⊢
    obtain ⟨es,r⟩ := result
    cases r with
    | failure e =>
      have bound := congrArg List.length quiet
      simp [receive,takeStep] at bound
    | page vs next =>
      have empty : es = [] := by
        have bound := congrArg List.length quiet
        simpa [receive,takeStep] using bound
      subst es
      rfl

theorem one_edit (s : FastState K D E V Q) (w : Store K D)
    (quiet : (step (machine (host lib)) s).history = s.history)
    (same : Script.Agree s.world w (touched lib s)) :
    step (machine (host lib)) (inWorld s w) =
      inWorld (step (machine (host lib)) s) w := by
  obtain ⟨old,work,log⟩ := s
  cases work with
  | nil => rfl
  | cons j rest => exact under lib ⟨old,j :: rest,log⟩ rest j.code j.frames w quiet same

theorem repeat_prefix (n : ℕ) (s : FastState K D E V Q) (w : Store K D)
    (quiet : (run (machine (host lib)) n s).history = s.history)
    (same : Script.Agree s.world w (footprint lib n s)) :
    run (machine (host lib)) n (inWorld s w) =
      inWorld (run (machine (host lib)) n s) w := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let next := machine (host lib)
    have first := first_quiet next quiet
    rw [footprint] at same
    have stable := one_edit lib s s.world first (fun _ _ => rfl)
    have eq := congrArg Session.world stable
    have noWrite : (step next s).world = s.world := eq
    have unchanged := one_edit lib s w first (fun k h => same k (Finset.mem_union_left _ h))
    rw [run,run,unchanged]
    apply ih
    · exact quiet.trans first.symm
    · intro k hk
      rw [noWrite]
      exact same k (Finset.mem_union_right _ hk)

/-- Any budget *after* rebuilding the prefix produces the same answers,
residual, effects and world as continuing without restarting. -/
theorem checked_restart (n later : ℕ) (s : FastState K D E V Q) (w : Store K D)
    (quiet : (run (machine (host lib)) n s).history = s.history)
    (same : Script.Agree s.world w (footprint lib n s)) :
    let cut := inWorld (run (machine (host lib)) n s) w
    resume (run (machine (host lib)) (n+later) (restart s cut)) =
      run (Term.reduce (host lib)) later (resume cut) := by
  intro cut
  have start : restart s cut = inWorld s w := by
    simp [cut,restart,inWorld,quiet]
  rw [start,run_add,repeat_prefix lib n s w quiet same,handoff]

end Mettapedia.Machines.ForeignCall.Questions
