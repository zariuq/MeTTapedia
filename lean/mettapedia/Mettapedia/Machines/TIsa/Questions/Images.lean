module

public import Mettapedia.Machines.TIsa.Questions.Private

/-!
# Two private images of one evaluation

A local simulation suffices for arbitrarily many returns to the
host. Each question must agree with the snapshot, and successfully
installing an answer must establish the next state's representation.
The host can decline either at lookup or when converting an answer.

Both images start with the original input. The first is free to
reject values that the second can represent. Only an explicit decline
permits switching. An interruption, a completed empty result and an
unfinished run bypass the other images.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Questions

open Mettapedia.Machines.ReadOnlyQuery


variable {S T U Q V A : Type}

/-- Local relation at a single return from the target. -/
inductive Represents (R : S → T → Prop) : Turn S Q V A → Issue T Q V A → Prop
  | answer (a) : Represents R (.answer a) (.answer a)
  | next {s t} (ok : R s t) : Represents R (.next s) (.next t)
  | ask {q k f} (install : ∀ v t, f v = some t → R (k v) t) :
      Represents R (.ask q k) (.ask q f)
  | decline (source) : Represents R source .decline
  | interrupt (source) : Represents R source .interrupt

/-- Only successful lookups assert anything about the source reply. -/
def Answers (world : Q → V) (service : Q → Option V) : Prop :=
  ∀ q v, service q = some v → v = world q

inductive Trial (A : Type) where
  | observed (answer : Option A)
  | declined
  | interrupted
  deriving DecidableEq, Repr

def Phase.trial : Phase T Q V A → Trial A
  | .answered a => .observed (some a)
  | .executing _ | .waiting .. => .observed none
  | .declined => .declined
  | .interrupted => .interrupted

/-- A refusal licenses a fresh attempt. No other outcome does. -/
def Trial.otherwise (first second : Trial A) : Trial A :=
  match first with
  | .declined => second
  | other => other

inductive Allowed (ordinary : Option A) : Trial A → Prop
  | observed : Allowed ordinary (.observed ordinary)
  | declined : Allowed ordinary .declined
  | interrupted : Allowed ordinary .interrupted

variable {source : S → Turn S Q V A} {issue : T → Issue T Q V A}
  {world : Q → V} {service : Q → Option V} {R : S → T → Prop}

theorem correct (step : ∀ s t, R s t → Represents R (source s) (issue t))
    (ok : Answers world service) (n : ℕ) {s t} (entry : R s t) :
    Allowed (run world (cut source n s)).answer (drive issue service n t).atCut.trial := by
  induction n generalizing s t with
  | zero => exact .observed
  | succ n ih =>
    have localStep := step s t entry
    rw [cut,drive]
    generalize source s = e at localStep ⊢
    generalize issue t = f at localStep ⊢
    cases localStep with
    | answer => exact .observed
    | next ready => exact ih ready
    | decline => exact .declined
    | interrupt => exact .interrupted
    | @ask q k fill install =>
      simp only [run]
      cases response : service q with
      | none => exact .declined
      | some v =>
        have same := ok q v response
        subst v
        simp only [Option.bind_some]
        cases set : fill (world q) with
        | none => exact .declined
        | some u => exact ih (install _ u set)

theorem Allowed.otherwise {ordinary : Option A} {left right : Trial A}
    (i : Allowed ordinary left) (j : Allowed ordinary right) :
    Allowed ordinary (left.otherwise right) := by
  cases i with
  | observed => exact .observed
  | interrupted => exact .interrupted
  | declined => exact j

/-- A private image need not be total on inputs, questions or replies. -/
structure Image (source : S → Turn S Q V A) (world : Q → V) (T : Type) where
  enter : S → Option T
  issue : T → Issue T Q V A
  service : Q → Option V
  represents : S → T → Prop
  inputs : ∀ s t, enter s = some t → represents s t
  step : ∀ s t, represents s t → Represents represents (source s) (issue t)
  replies : Answers world service

namespace Image

def tryAt (im : Image source world T) (n : ℕ) (s : S) : Trial A :=
  match im.enter s with
  | none => .declined
  | some t => (drive im.issue im.service n t).atCut.trial

theorem allowed (im : Image source world T) (n : ℕ) (s : S) :
    Allowed (run world (cut source n s)).answer (im.tryAt n s) := by
  rw [tryAt]
  cases entry : im.enter s with
  | none => exact .declined
  | some t => exact correct im.step im.replies n (im.inputs s t entry)

/-- Semantic dispatch. The ordinary route may consult the current
view only where it agrees with the snapshot's actual reads. -/
def route (first : Image source world T) (second : Image source world U)
    (current : Q → V) (n : ℕ) (s : S) : Trial A :=
  ((first.tryAt n s).otherwise (second.tryAt n s)).otherwise
    (.observed (run current (cut source n s)).answer)

theorem dispatch (first : Image source world T) (second : Image source world U)
    (current : Q → V) (n : ℕ) (s : S)
    (same : Agrees current (run world (cut source n s)).reads) :
    let answer := route first second current n s
    (answer = .interrupted ↔ first.tryAt n s = .interrupted ∨
      (first.tryAt n s = .declined ∧ second.tryAt n s = .interrupted)) ∧
    (answer ≠ .interrupted → answer = .observed (run current (cut source n s)).answer) := by
  have one := first.allowed n s
  have two := second.allowed n s
  rw [run_eq_of_agrees world current _ same]
  unfold route
  rw [run_eq_of_agrees world current _ same]
  generalize first.tryAt n s = a at one ⊢
  generalize second.tryAt n s = b at two ⊢
  cases one <;> cases two <;> simp [Trial.otherwise]

theorem same_world (first : Image source world T) (second : Image source world U)
    (n : ℕ) (s : S) (live : route first second world n s ≠ .interrupted) :
    route first second world n s = .observed (run world (cut source n s)).answer :=
  (dispatch first second world n s (run_agrees _ _)).2 live

end Image

end Mettapedia.Machines.TIsa.Questions
