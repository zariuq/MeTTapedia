module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Isolation

/-!
# Serial and collected calls in PeTTa

A serial argument hands control back at most once. A collected call may do
arbitrary ordered search, including writes between branches. This distinction
is local to an invocation. The same equation can be called in either mode.
The two machines need not have the same number of transitions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (World Control Frame Branch pending closed controlImage LocalTransition)

inductive Use where
  | argument
  | collect
  deriving DecidableEq

def world (s : State) : World := ⟨s, [], []⟩

def Use.finish : Use → State → List Atom → List Frame → EagerDFS.Configuration
  | .argument, s, xs, fs => pending (world s) (EagerDFS.returnedBranches xs fs)
  | .collect, s, xs, _ => closed (world s) xs

def calls (cs : List Control) (fs : List Frame) : List Branch :=
  cs.map fun c => ⟨c, fs⟩

abbrev Batch (p : Program) (s : State) (c : Eval.Control) (t : State) (xs : List Atom) :=
  (Eval.theory p).MultiStep {state := s, control := c} (Eval.finished t xs [] [])

def Scalar (p : Program) (m : Use) (s : State) (cs : List Control) (t : State)
    (xs : List Atom) : Prop :=
  ∀ fs, (m = .collect → fs = []) →
    EagerDFS.Path p (pending (world s) (calls cs fs)) (m.finish t xs fs)

/-- A successful computation gives a result on both machines. For an argument
we require the stronger, contextual result of the scalar machine. -/
structure Agrees (p : Program) (m : Use) (s : State) (c : Control) (t : State)
    (xs : List Atom) : Prop where
  batch : Batch p s (controlImage c) t xs
  scalar : Scalar p m s [c] t xs

structure Sequence (p : Program) (m : Use) (s : State) (cs : List Control) (t : State)
    (xs : List Atom) : Prop where
  batch : ∀ old : List Atom, Batch p s (.sequence (cs.map controlImage) old) t (old ++ xs)
  scalar : Scalar p m s cs t xs

variable {p : Program} {s t u : State} {m : Use} {c d : Control}
  {cs : List Control} {xs ys : List Atom} {a e : Atom} {b : Subst}

theorem Scalar.search (h : Scalar p m s cs t xs) :
    EagerDFS.Search p (world s) (calls cs []) (world t) xs := by
  cases m with
  | collect => exact h [] (fun _ => rfl)
  | argument => exact EagerDFS.Path.trans (h [] (fun _ => rfl)) (EagerDFS.Search.all _ _ _)

theorem Agrees.delivers (h : Agrees p .argument s c t xs) :
    EagerDFS.Delivers p (world s) c (world t) xs :=
  fun fs => h.scalar fs (by intro impossible; contradiction)

theorem Agrees.top (h : Agrees p m s c t xs) : Agrees p .collect s c t xs := by
  refine ⟨h.batch, ?_⟩
  intro fs cond
  rw [cond rfl]
  exact h.scalar.search

/-- All complete observations are forced. In particular a larger budget
cannot produce another answer, change the store or consume an input. -/
theorem Agrees.exact (h : Agrees p m s c t xs) :
    (∀ state values input output, DeclarativeSpec.Runs p { state := s, control := controlImage c }
      (.complete state values input output) ↔
        state = t ∧ values = xs ∧ input = [] ∧ output = []) ∧
    (∀ target, (∃ n, EagerDFS.run p n (pending (world s) [⟨c, []⟩]) = .complete target) ↔
        target = closed (world t) xs) := by
  constructor
  · intro state values input output
    rw [← Eval.completed_run_iff_derivation]
    exact Eval.path_completed_iff p _ _ _ _ _ h.batch state values input output
  · exact EagerDFS.Path.complete_iff h.scalar.search

theorem Sequence.nil (p : Program) (m : Use) (s : State) : Sequence p m s [] s [] := by
  constructor
  · intro old
    rw [List.append_nil]
    exact .step (Eval.step_transition rfl) (.refl _)
  · intro fs _
    cases m <;> exact .refl _

theorem Sequence.one (h : Agrees p m s c t xs) : Sequence p m s [c] t xs := by
  refine ⟨?_, h.scalar⟩
  intro old
  exact Eval.sequence_cons_answers _ _ _ _ _ [] _ _ _ h.batch
    (.step (Eval.step_transition rfl) (.refl _))

theorem Sequence.cons (head : Agrees p .collect s c u xs)
    (tail : Sequence p .collect u cs t ys) :
    Sequence p .collect s (c :: cs) t (xs ++ ys) := by
  constructor
  · intro old
    rw [← List.append_assoc]
    exact Eval.sequence_cons_answers _ _ _ _ _ _ _ _ _ head.batch (tail.batch _)
  · intro fs cond
    rw [cond rfl]
    exact EagerDFS.Search.append head.scalar.search tail.scalar.search

theorem Agrees.collapse (h : Agrees p .collect s (.evaluate b e) t xs) :
    Agrees p .argument s (.evaluate b (.expression [.symbol "collapse", e])) t
      [.expression xs] :=
  ⟨Eval.collapse_returns _ _ _ _ _ _ h.batch, fun fs _ =>
    EagerDFS.Search.collapse h.scalar.search fs⟩

theorem Agrees.forUse (m : Use) (h : Agrees p .argument s c t xs) : Agrees p m s c t xs := by
  cases m
  · exact h
  · exact h.top

/-! ## Passing values to callers -/

def frameImage : Frame → Eval.Frame
  | .argument b target rest values i => .argument b target rest values i
  | .bind b pat body => .bind b pat body
  | .select b rows => .select b rows
  | .branch b yes no => .branch b yes no
  | .query b pat body => .query b pat body

def query (b : Subst) (rows : List Atom) (pat body : Atom) : List Control :=
  rows.filterMap fun row =>
    (SpaceSemantics.matchValue b pat row).map fun bound => .evaluate bound body

theorem query_image (b : Subst) (rows : List Atom) (pat body : Atom) :
    (query b rows pat body).map controlImage = Eval.queryBodies b rows pat body := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    cases matched : SpaceSemantics.matchValue b pat a <;>
      simp only [query, Eval.queryBodies, List.filterMap_cons, matched, Option.map_none,
        Option.map_some, List.map_cons, controlImage] at * <;> rw [ih]

theorem query_calls (b : Subst) (rows : List Atom) (pat body : Atom) (fs : List Frame) :
    calls (query b rows pat body) fs = EagerDFS.queryBranches b rows pat body fs := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    cases matched : SpaceSemantics.matchValue b pat a <;>
      simp only [query, calls, EagerDFS.queryBranches, List.filterMap_cons, matched, Option.map_none,
        Option.map_some, List.map_cons] at * <;> rw [ih]

/-- A missing match gives an empty search. An invalid space or a demand for
more than one uncollected answer lies outside this calling convention. -/
def resumeOne (s : State) (a : Atom) : Frame → Option (List Control)
  | .argument b target rest values i =>
      some [.arguments b target rest (values ++ [a]) (i+1)]
  | .bind b pat body =>
      some ((SpaceSemantics.matchBinding b pat a).map (fun bound => .evaluate bound body)).toList
  | .select b rows =>
      some ((SpaceSemantics.selectCase b a rows).map (fun pair => .evaluate pair.1 pair.2)).toList
  | .branch b yes no =>
      some [.evaluate b (if a == Effects.boolean true then yes else no)]
  | .query b pat body =>
      (Effects.readHandle a >>= s.read).map fun rows => query b rows pat body

def resume (s : State) (f : Frame) : List Atom → Option (List Control)
  | [] => some []
  | [a] => resumeOne s a f
  | _ => none

variable {f : Frame}

theorem resume_batch (p : Program) (h : resume s f xs = some cs) :
    DeclarativeSpec.Transition p
      {state := s, control := .returned xs, frames := [frameImage f]}
      {state := s, control := .sequence (cs.map controlImage) []} := by
  apply Eval.step_transition
  match xs with
  | [] =>
    cases h
    cases f <;> rfl
  | [a] =>
    change resumeOne s a f = some cs at h
    cases f with
    | argument | branch => cases h; rfl
    | bind b pat body =>
      cases eq : SpaceSemantics.matchBinding b pat a <;>
        simp only [resumeOne, eq, Option.some.injEq] at h <;> subst cs <;>
        simp [Eval.step, frameImage, eq, controlImage]
    | select b rows =>
      cases eq : SpaceSemantics.selectCase b a rows with
      | none =>
        simp only [resumeOne, eq, Option.some.injEq] at h
        subst cs
        simp [Eval.step, frameImage, eq]
      | some pair =>
        obtain ⟨env, body⟩ := pair
        simp only [resumeOne, eq, Option.some.injEq] at h
        subst cs
        simp [Eval.step, frameImage, eq, controlImage]
    | query b pat body =>
      simp only [resumeOne, Option.map_eq_some_iff] at h
      obtain ⟨rows, space, rfl⟩ := h
      change (Effects.readHandle a).bind s.read = some rows at space
      simp [Eval.step, frameImage, Eval.queryAlternatives, space, query_image]
  | _ :: _ :: _ => contradiction

theorem resume_scalar (p : Program) (fs : List Frame) (h : resume s f xs = some cs) :
    EagerDFS.Path p (pending (world s) (EagerDFS.returnedBranches xs (f :: fs)))
      (pending (world s) (calls cs fs)) := by
  match xs with
  | [] => cases h; exact .refl _
  | [a] =>
    change resumeOne s a f = some cs at h
    cases f with
    | argument => cases h; exact .next .argument_return
    | branch => cases h; exact .next .if_return
    | bind b pat body =>
      cases eq : SpaceSemantics.matchBinding b pat a <;>
        simp only [resumeOne, eq, Option.some.injEq] at h <;> subst cs
      · exact .alternatives (.bind_failure eq)
      · exact .next (.bind_return eq)
    | select b rows =>
      cases eq : SpaceSemantics.selectCase b a rows <;>
        simp only [resumeOne, eq, Option.some.injEq] at h <;> subst cs
      · exact .alternatives (.case_failure eq)
      · exact .next (.case_return eq)
    | query b pat body =>
      simp only [resumeOne, Option.map_eq_some_iff] at h
      obtain ⟨rows, space, rfl⟩ := h
      rw [query_calls]
      exact .alternatives (.query_return space)
  | _ :: _ :: _ => contradiction

private theorem joinPaths {sys : Mettapedia.GSLT.GSLT} {x y z : sys.Term}
    (a : sys.MultiStep x y) (b : sys.MultiStep y z) : sys.MultiStep x z := by
  induction a with
  | refl _ => exact b
  | step t _ ih => exact .step t (ih b)

/-- Entry into a subexpression with one suspended caller. -/
structure Push (p : Program) (s : State) (c d : Control) (f : Frame) : Prop where
  batch : DeclarativeSpec.Transition p {state := s, control := controlImage c}
    {state := s, control := controlImage d, frames := [frameImage f]}
  scalar : ∀ fs, LocalTransition p (world s) ⟨c, fs⟩ (world s) (.next ⟨d, f :: fs⟩)

theorem Push.agrees (enter : Push p s c d f) (early : Agrees p .argument s d u xs)
    (hand : resume u f xs = some cs) (late : Sequence p m u cs t ys) :
    Agrees p m s c t ys := by
  constructor
  · exact .step enter.batch
      (joinPaths (Eval.path_with_caller_frames p [frameImage f] early.batch)
        (.step (resume_batch p hand) (late.batch [])))
  · intro fs allowed
    exact EagerDFS.Path.trans (.next (enter.scalar fs))
      (EagerDFS.Path.trans (early.delivers (f :: fs))
        (EagerDFS.Path.trans (resume_scalar p fs hand) (late.scalar fs allowed)))

end Mettapedia.Languages.MeTTa.PeTTa.Serial
