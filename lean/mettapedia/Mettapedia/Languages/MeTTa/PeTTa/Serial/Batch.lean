module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Completion

/-!
# Completed observations in either direction

A batch computation may leave an arbitrary caller suspended. A bound on
the number of remaining transitions, plus one for an already returned
value, is also a bound for the depth of the functional certificate. No
termination hypothesis is needed beyond the observation being transferred.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (World Control Frame Branch pending closed controlImage LocalTransition)

namespace BatchRun

variable {p : Program} {n : Nat} {s t : State} {m : Use} {c d : Control}
  {cs : List Control} {f : Frame} {fs : List Eval.Frame} {xs : List Atom}
  {x y : Eval.Configuration}

def Live (p : Program) (n : Nat) (x : Eval.Configuration) :=
  ∃ k < n, ∃ t xs input output, Eval.run p k x = .complete t xs input output

theorem Live.more (h : Live p n x) : Live p (n+1) x := by
  obtain ⟨k, lt, done⟩ := h
  exact ⟨k, Nat.lt_succ_of_lt lt, done⟩

theorem Live.consume (h : Live p (n+1) x) (t : DeclarativeSpec.Transition p x y) :
    Live p n y := by
  obtain ⟨k, lt, after, values, input, output, done⟩ := h
  have move := Eval.transition_step t
  cases k with
  | zero =>
    cases x with
    | mk state c fs lines printed =>
      cases c <;> cases fs <;> contradiction
  | succ k =>
    rw [Eval.run_succ_of_step _ _ _ _ move] at done
    exact ⟨k, Nat.lt_of_succ_lt_succ lt, after, values, input, output, done⟩

theorem Live.move (h : Live p n x) (t : DeclarativeSpec.Transition p x y) :
    Live p n y := h.more.consume t

theorem Live.path : ∀ {x y : Eval.Configuration}, (Eval.theory p).MultiStep x y →
    Live p n x → Live p n y
  | _, _, .refl _, h => h
  | _, _, .step first tail, h => Live.path tail (h.move first)

theorem noFault (reason : Effects.Fault) :
    ¬ Live p n {state := s, control := .fault reason, frames := fs} := by
  rintro ⟨k, _, _, _, _, _, done⟩
  cases k <;> cases fs <;> contradiction

theorem extend (fs : List Eval.Frame) (h : DeclarativeSpec.Transition p x y) :
    DeclarativeSpec.Transition p (Eval.withFrames x fs) (Eval.withFrames y fs) :=
  Eval.step_transition (Eval.step_with_caller_frames p x y fs (Eval.transition_step h))

inductive Visit (p : Program) (n : Nat) (m : Use) (s : State) : List Control → Prop where
  | nil : Visit p n m s []
  | one {c : Control} {fs : List Eval.Frame} :
      Live p n {state := s, control := controlImage c, frames := fs} → Visit p n m s [c]
  | queue {cs : List Control} {old : List Atom} {fs : List Eval.Frame} :
      Live p n {state := s, control := .sequence (cs.map controlImage) old, frames := fs} →
      Visit p n m s cs

theorem Visit.head (v : Visit p n m s (c :: cs)) :
    ∃ fs, Live p n {state := s, control := controlImage c, frames := fs} := by
  cases v with
  | one h => exact ⟨_, h⟩
  | queue h => exact ⟨_, h.move (.sequence_enter rfl)⟩

theorem Visit.tail (v : Visit p n .collect s (c :: cs)) (h : Agrees p .collect s c t xs) :
    Visit p n .collect t cs := by
  cases v with
  | one => exact .nil
  | @queue _ old fs live =>
    have active := live.move (.sequence_enter rfl)
    have continuation := Eval.path_with_caller_frames p
      (.sequence (cs.map controlImage) old :: fs) h.batch
    exact .queue ((Live.path continuation active).move (.sequence_return rfl rfl))

theorem resume_exists {u : State}
    (live : Live p n {state := u, control := .returned xs, frames := frameImage f :: fs})
    (small : Fits .argument xs) : ∃ cs, resume u f xs = some cs := by
  match xs with
  | [] => exact ⟨[], rfl⟩
  | [x] =>
    cases f with
    | bind | branch | argument | select => exact ⟨_, rfl⟩
    | query b pat body =>
      cases space : Effects.readHandle x >>= u.read with
      | some rows =>
        exact ⟨query b rows pat body, by rw [resume, resumeOne, space]; rfl⟩
      | none =>
        have bad : Live p n {state := u, control := .sequence [.fault .invalidSpace] [], frames := fs} := by
          apply live.move
          apply Eval.step_transition
          change (Effects.readHandle x).bind u.read = none at space
          simp [frameImage, Eval.step, Eval.queryAlternatives, space]
        exact (noFault .invalidSpace (bad.move (.sequence_enter rfl))).elim
  | a :: b :: more =>
    have := small rfl
    simp at this

theorem schedule (p : Program) : Schedule p (Visit p) where
  positive := by
    intro m s c visiting
    obtain ⟨_, _, lt, _⟩ := visiting.head
    exact Nat.not_lt_zero _ lt
  normal := by
    intro n m s c fails visiting
    obtain ⟨fs, live⟩ := visiting.head
    obtain ⟨reason, bad⟩ := fails.batch
    exact noFault reason (live.move (extend fs bad))
  jump := by
    intro n m s c d visiting step
    obtain ⟨fs, live⟩ := visiting.head
    exact .one (live.consume (extend fs step.batch))
  select := by
    intro n m s c cs visiting step
    obtain ⟨fs, live⟩ := visiting.head
    exact .queue (live.consume (extend fs step.batch))
  collect := by
    intro n m s b e visiting
    obtain ⟨fs, live⟩ := visiting.head
    exact .one (live.consume (.collapse_enter rfl))
  first := by
    intro n s c cs visiting
    obtain ⟨_, live⟩ := visiting.head
    exact .one live
  rest := Visit.tail
  child := by
    intro n m s c d f visiting push
    obtain ⟨fs, live⟩ := visiting.head
    exact .one (live.consume (extend fs push.batch))
  hand := by
    intro n m s c d f u xs visiting push early small
    obtain ⟨fs, live⟩ := visiting.head
    have beginChild := live.consume (extend fs push.batch)
    have complete := Live.path (Eval.path_with_caller_frames p (frameImage f :: fs) early.batch)
      beginChild
    obtain ⟨cs, hand⟩ := resume_exists (f := f) (fs := fs) complete small
    exact ⟨cs, hand, .queue (complete.move (extend fs (resume_batch p hand)))⟩

end BatchRun

variable {p : Program} {R : Region} {s t : State} {xs : List Atom} {e : Atom}

/-- A completed batch run yields a functional certificate. -/
theorem batch_complete (stable : Stable p R) (inside : R .collect (.evaluate [] e))
    {n : Nat} {input output : List Atom}
    (done : Eval.evaluate p n s e = .complete t xs input output) :
    evaluate p (n+1) s e = .ok (t, xs) ∧ input = [] ∧ output = [] := by
  have visit : BatchRun.Visit p (n+1) .collect s [.evaluate [] e] :=
    .one (fs := []) ⟨n, Nat.lt_succ_self _, t, xs, input, output, done⟩
  obtain ⟨u, ys, ok, _⟩ := covers (BatchRun.schedule p) stable _ inside visit
  obtain ⟨rfl, rfl, inputEq, outputEq⟩ := ((evaluate_exact ok).1 _ _ _ _).mp
    ((Eval.completed_run_iff_derivation _ _ _ _ _ _).mp ⟨n, done⟩)
  exact ⟨ok, inputEq, outputEq⟩

theorem agreement_iff (stable : Stable p R) (inside : R .collect (.evaluate [] e)) :
    DeclarativeSpec.Runs p (Eval.start s e) (.complete t xs [] []) ↔
      ∃ n, EagerDFS.run p n (EagerDFS.start s e) = .complete (closed (world t) xs) := by
  constructor
  · intro run
    obtain ⟨n, done⟩ := Eval.derivation_has_run run
    have ok := (batch_complete stable inside done).1
    exact ((evaluate_exact ok).2 _).mpr rfl
  · rintro ⟨n, done⟩
    exact completed_agreement stable inside done

end Mettapedia.Languages.MeTTa.PeTTa.Serial
