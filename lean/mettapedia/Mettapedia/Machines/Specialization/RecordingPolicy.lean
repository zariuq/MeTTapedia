module

public import Mettapedia.Machines.Specialization.FreshResultReuse

/-!
# Recording decisions for a single hash line

The stream is the projection onto one fingerprint. Inputs may collide.
Eviction or changed authority starts another interval. A declined recording
suppresses further attempts for that interval. Only successful recording
retains a full key and the observation made for that key. The origin of a
saved observation is ghost state, used to establish its construction.

The policy can only offer an observation to the checked dispatcher. The
ordinary segment still runs on a refused line, including on suspension.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.RecordingPolicy

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (Subst empty)
open FreshResultReuse (Segment dispatch drive dispatch_exact guarded)
open ReadOnlyQuery (run)

variable {K V Input Exit Answer : Type}

inductive Line (K V Input : Type) where
  | cold
  | seen
  | refused
  | saved (key : Input) (origin : K → V)

structure Visit (K V Input : Type) where
  key : Input
  world : K → V
  reset : Bool
  recorded : Bool

/-- An outcome hint influences future preparation. It cannot deliver an
answer. A collision with an existing success attempts to record the new key. -/
def advance [DecidableEq Input] (l : Line K V Input) (v : Visit K V Input) :
    Line K V Input × Nat :=
  let attempt : Line K V Input × Nat :=
    if v.recorded then (.saved v.key v.world, 0) else (.refused, 1)
  match if v.reset then .cold else l with
  | .cold => (.seen, 0)
  | .seen => attempt
  | .refused => (.refused, 0)
  | .saved key old => if key = v.key then (.saved key old, 0) else attempt

def room : Line K V Input → Nat
  | .refused => 0
  | _ => 1

variable [DecidableEq Input]

theorem charge (l : Line K V Input) (v : Visit K V Input) :
    (advance l v).2 + room (advance l v).1 ≤ room l + v.reset.toNat := by
  obtain ⟨k, w, reset, recorded⟩ := v
  cases reset <;> cases l <;> cases recorded <;>
    simp [advance, room] <;> split <;> simp

def failures : Line K V Input → List (Visit K V Input) → Nat
  | _, [] => 0
  | l, v :: vs => (advance l v).2 + failures (advance l v).1 vs

theorem once_per_interval (l : Line K V Input) (vs : List (Visit K V Input)) :
    failures l vs ≤ room l + (vs.map fun v => v.reset.toNat).sum := by
  induction vs generalizing l with
  | nil => simp [failures]
  | cons v vs ih =>
    have budget := charge l v
    have tail := ih (advance l v).1
    rw [failures, List.map_cons, List.sum_cons]
    omega

structure Request (K V Input : Type) extends Visit K V Input where
  env : Subst
  epoch : Nat
  credit : Nat

variable [DecidableEq V]
  (code : Input → Segment K V Exit)
  (pause : Segment K V Exit → Answer) (enter : Exit → List Atom → Nat → Answer)

def serve (l : Line K V Input) (q : Request K V Input) :=
  match if q.reset then .cold else l with
  | .saved key old =>
    dispatch code q.world key (run old (code key)) q.key q.env q.epoch q.credit pause enter
  | _ => drive q.world q.env q.epoch pause enter (code q.key) q.credit

theorem serve_exact (l : Line K V Input) (q : Request K V Input) :
    serve code pause enter l q =
      drive q.world q.env q.epoch pause enter (code q.key) q.credit := by
  unfold serve
  split
  · exact dispatch_exact ..
  · rfl

/-- Later requests can depend on previous answers, writes and pauses. -/
inductive Client (K V Input Answer : Type) where
  | stop
  | ask (q : Request K V Input) (next : Answer → Client K V Input Answer)

def withLine : Line K V Input → Client K V Input Answer → List Answer
  | _, .stop => []
  | l, .ask q next =>
    let a := serve code pause enter l q
    a :: withLine (advance l q.toVisit).1 (next a)

def direct : Client K V Input Answer → List Answer
  | .stop => []
  | .ask q next =>
    let a := drive q.world q.env q.epoch pause enter (code q.key) q.credit
    a :: direct (next a)

theorem history (l : Line K V Input) (client : Client K V Input Answer) :
    withLine code pause enter l client = direct code pause enter client := by
  induction client generalizing l with
  | stop => rfl
  | ask q next ih =>
    simp only [withLine, direct, serve_exact, ih]

theorem collision_can_change_exit :
    let w := fun n : Nat => n == 1
    let q : Request Nat Bool Nat := ⟨⟨1, w, false, true⟩, empty, 3, 2⟩
    (run w (guarded 0)).answer.1 = false ∧
      serve guarded (fun _ => false) (fun fired _ _ => fired) (.saved 0 w) q = true := by
  decide

theorem reset_allows_retry :
    let v : Visit Nat Bool Nat := ⟨0, fun _ => true, false, false⟩
    failures .cold [v, v, v, v, v] = 1 ∧
      failures .cold [v, v, {v with reset := true}, v, v] = 2 := by decide

end Mettapedia.Machines.Specialization.RecordingPolicy
