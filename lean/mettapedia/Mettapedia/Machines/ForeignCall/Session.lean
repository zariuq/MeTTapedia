module

public import Mettapedia.Machines.ForeignCall.Refocus
public import Mettapedia.Machines.PreparedFrontierTransfer

/-!
# Changing engines at any cut

The observable transcript interleaves effects, answer occurrences and
failure. The owner has one ordered list of outstanding alternatives. A
returned value is published only when its stack of callers is empty.

Fuel counts semantic contractions. No equation between this count and
the number of instructions run by a host is needed or asserted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ForeignCall

variable {V Q W E A B : Type}

inductive Item (V E : Type) where
  | answer (value : V)
  | effect (event : E)
  | failure (error : E)
  deriving DecidableEq

structure Session (V W E Task : Type) where
  world : W
  work : List Task
  history : List (Item V E)

abbrev General (V Q W E : Type) := Session V W E (Term V Q)
abbrev Fast (V Q W E : Type) := Session V W E (Job V Q)

namespace Session

def map (f : A → B) (s : Session V W E A) : Session V W E B :=
  ⟨s.world,s.work.map f,s.history⟩

def takeStep (s : Session V W E A) (tail : List A) : Pulse V W E A → Session V W E A
  | .answer v => ⟨s.world,tail,s.history ++ [.answer v]⟩
  | .next w es ts => ⟨w,ts ++ tail,s.history ++ es.map .effect⟩
  | .failed w es e => ⟨w,[],s.history ++ (es.map .effect ++ [.failure e])⟩

def step (next : W → A → Pulse V W E A) (s : Session V W E A) :=
  match s.work with
  | [] => s
  | a :: tail => s.takeStep tail (next s.world a)

def run (next : W → A → Pulse V W E A) : ℕ → Session V W E A → Session V W E A
  | 0, s => s
  | n+1, s => run next n (step next s)

theorem run_add (next : W → A → Pulse V W E A) (n k : ℕ) (s : Session V W E A) :
    run next (n+k) s = run next k (run next n s) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add,run,run,ih]

theorem prefix_step (next : W → A → Pulse V W E A) (s : Session V W E A) :
    s.history.IsPrefix (step next s).history := by
  unfold step
  split
  · exact List.prefix_refl _
  · unfold takeStep
    split <;> exact List.prefix_append _ _

theorem prefix_run (next : W → A → Pulse V W E A) (n : ℕ) (s : Session V W E A) :
    s.history.IsPrefix (run next n s).history := by
  induction n generalizing s with
  | zero => exact List.prefix_refl _
  | succ n ih => exact (prefix_step next s).trans (ih _)

/-- The existing single-use ticket protocol can deliver each committed
suffix exactly once, independently of the size of the next slice. -/
def retained (next : W → A → Pulse V W E A) :
    OwnedPullDriver.Owned.Retained (Session V W E A) ℕ (Item V E) where
  apply := run next
  committed := history
  grows := prefix_run next

def answers (s : Session V W E A) : Multiset V :=
  ↑(s.history.filterMap fun x => match x with | .answer v => some v | _ => none)

def events (s : Session V W E A) : List E :=
  s.history.filterMap fun x => match x with | .effect e => some e | _ => none

end Session

variable (host : Host V Q W E)

def machine (w : W) (job : Job V Q) := dispatch host w job.code job.frames

def resume (s : Fast V Q W E) : General V Q W E := s.map Job.readback

theorem handoff_step (s : Fast V Q W E) :
    resume (Session.step (machine host) s) =
      Session.step (Term.reduce host) (resume s) := by
  obtain ⟨w,queue,h⟩ := s
  cases queue with
  | nil => rfl
  | cons j rest =>
    obtain ⟨b,fs⟩ := j
    simp only [resume,Session.map,Session.step,List.map_cons,machine,one]
    cases dispatch host w b fs <;> simp [Session.takeStep,unpack]

theorem handoff (n : ℕ) (s : Fast V Q W E) :
    resume (Session.run (machine host) n s) =
      Session.run (Term.reduce host) n (resume s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Session.run,Session.run,ih,handoff_step]

/-- Every residual question, caller and remaining choice is interpreted
from the actual cut. No earlier call is asked again. -/
theorem switch (first later : ℕ) (s : Fast V Q W E) :
    Session.run (Term.reduce host) later (resume (Session.run (machine host) first s)) =
      resume (Session.run (machine host) (first + later) s) := by
  rw [Session.run_add,handoff host later]

theorem preserves (first later : ℕ) (s : Fast V Q W E) :
    let a := Session.run (Term.reduce host) later (resume (Session.run (machine host) first s))
    let b := Session.run (machine host) (first + later) s
    a.history = b.history ∧ a.events = b.events ∧ a.answers = b.answers ∧
      a.world = b.world ∧ (a.work = [] ↔ b.work = []) := by
  dsimp only
  rw [switch]
  exact ⟨rfl,rfl,rfl,rfl,List.map_eq_nil_iff⟩

def enter (s : General V Q W E) : Fast V Q W E :=
  s.map (fun t => ⟨lower 0 (fun _ => none) t,[]⟩)

theorem enter_resume (s : General V Q W E) : resume (enter s) = s := by
  cases s
  simp [resume,enter,Session.map,Job.readback,plug,Function.comp_def,lower_decode]

/-- After any number of steps with the language evaluator, recompiling
only the pending jobs and resuming the fast path is sound. -/
theorem back (first middle last : ℕ) (s : Fast V Q W E) :
    resume (Session.run (machine host) last
      (enter (Session.run (Term.reduce host) middle
        (resume (Session.run (machine host) first s))))) =
      resume (Session.run (machine host) (first + middle + last) s) := by
  rw [handoff,enter_resume,switch,← handoff,← Session.run_add]

/-- Installing an entered job and the as yet untried clauses of its callers
is the same handoff. The source takes alternatives from the innermost
frame first. -/
theorem installed (w : W) (events : List (Item V E)) (job : Job V Q)
    (frames : List (PreparedFrontierTransfer.Frame (Job V Q))) (fuel : ℕ) :
    resume (Session.run (machine host) fuel
      ⟨w,PreparedFrontierTransfer.install job frames,events⟩) =
    Session.run (Term.reduce host) fuel
      ⟨w,(PreparedFrontierTransfer.reference job frames).map Job.readback,events⟩ := by
  rw [handoff,PreparedFrontierTransfer.installation_refines]
  rfl

end Mettapedia.Machines.ForeignCall
