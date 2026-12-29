module

public import Mettapedia.Machines.ConstraintPropagation.RecursiveObservations

/-!
# Suspending a test of a conditional answer

A straight-line observer can keep bindings between tests. A state
includes the input and all local slots. A second state belongs to the
outside world, for example a stream of random choices. A successful
translation leaves that state untouched, including on failure.

The translation keeps the order of every guarded occurrence. When
observations feed either polarity of a recursive rule, the conclusion
holds for both bounds of the well-founded model of a fixed family.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.ObserverContinuation

open OrderedAnswers RecursiveObservations

variable {S E W A : Type}

abbrev Step (S : Type) := S → Option S

inductive Test (S E : Type) where
  | localStep (step : Step S)
  | external (act : S → E → Option S × E)
  | both (first second : Test S E)

def evaluate : Test S E → S → E → Option S × E
  | .localStep step, s, env => (step s, env)
  | .external act, s, env => act s env
  | .both p q, s, env =>
    match evaluate p s env with
    | (none, next) => (none, next)
    | (some t, next) => evaluate q t next

def save : Test S E → Option (List (Step S))
  | .localStep step => some [step]
  | .external _ => none
  | .both p q => do
    let l ← save p
    let r ← save q
    return l ++ r

def steps : List (Step S) → S → Option S
  | [], s => some s
  | f :: fs, s => (f s).bind (steps fs)

theorem steps_append (l r : List (Step S)) (s : S) :
    steps (l ++ r) s = (steps l s).bind (steps r) := by
  induction l generalizing s with
  | nil => rfl
  | cons f fs ih => simp [steps, ih, Option.bind_assoc]

theorem no_effect {p : Test S E} {code : List (Step S)} (ok : save p = some code)
    (s : S) (env : E) : evaluate p s env = (steps code s, env) := by
  induction p generalizing s code with
  | localStep f =>
    simp [save] at ok
    subst code
    cases h : f s <;> simp [evaluate, steps, h]
  | external => cases ok
  | both p q ip iq =>
    cases a : save p with
    | none => simp [save, a] at ok
    | some l =>
      cases b : save q with
      | none => simp [save, a, b] at ok
      | some r =>
        simp [save, a, b] at ok
        subst code
        rw [evaluate, ip a, steps_append]
        cases h : steps l s with
        | none => rfl
        | some t => exact iq b t

/-- Each private state is resumed at the next step. Failure drops only
this occurrence. Other states, including equal payloads, keep their places. -/
def observe (code : List (Step S)) (xs : Rows W S) : Rows W S :=
  xs.filterMap fun row => (steps code row.1).map (fun t => (t, row.2))

theorem observe_exact (code : List (Step S)) (xs : Rows W S) (w : W) :
    resolve w (observe code xs) = (resolve w xs).filterMap (steps code) := by
  classical
  induction xs with
  | nil => simp [observe]
  | cons x xs ih =>
    have next : observe code (x :: xs) =
        match steps code x.1 with
        | none => observe code xs
        | some t => (t, x.2) :: observe code xs := by
      cases h : steps code x.1 <;> simp [observe, h]
    rw [next, resolve_cons w x]
    cases h : steps code x.1 <;> by_cases live : w ∈ x.2 <;>
      simp [resolve_cons, live, ih, h]

theorem after_resolution {p : Test S E} {code : List (Step S)} (ok : save p = some code)
    (xs : Rows W S) (w : W) (env : E) :
    resolve w (observe code xs) = (resolve w xs).filterMap (fun x => (evaluate p x env).1) := by
  rw [observe_exact]
  simp [no_effect ok]

theorem fold_then_observe {p : Test S E} {code : List (Step S)} (ok : save p = some code)
    (step : S → A → S) (s : S) (xs : Rows W A) (w : W) (env : E) :
    resolve w (observe code (retain step s xs)) =
      (evaluate p ((resolve w xs).foldl step s) env).1.toList := by
  rw [after_resolution ok _ _ env, resolve_fold]
  simp only [List.filterMap_cons, List.filterMap_nil]
  cases (evaluate p ((resolve w xs).foldl step s) env).1 <;> rfl

/-- One candidate gives a rule for the output chosen by the test,
under the candidate's original condition. Its head can be mentioned
by a question of that very condition. -/
def selected (run : Step S) (head : S → A) (rows : List (S × Decision A)) :
    Specification A :=
  rows.filterMap fun row => (run row.1).map fun t => (head t, row.2)

theorem recursive_bounds {p : Test S E} {code : List (Step S)} (ok : save p = some code)
    (env : E) (head : S → A) (rows : List (S × Decision A)) :
    let resumed := shared (selected (steps code) head rows)
    let ordinary := expanded (selected (fun x => (evaluate p x env).1) head rows)
    project resumed.wellFoundedModel.lower = ordinary.wellFoundedModel.lower ∧
    project resumed.wellFoundedModel.upper = ordinary.wellFoundedModel.upper := by
  have same : (fun x => (evaluate p x env).1) = steps code := by
    funext x
    rw [no_effect ok]
  rw [same]
  exact wellFounded_shared _

def increase : Test Nat Nat := .localStep fun x => some (x + 1)
def three : Test Nat Nat := .localStep fun x => if x = 3 then some x else none
def sample : Test Nat Nat := .external fun x n => (some (x + n), n + 1)

theorem chain :
    (save (.both increase three)).bind (fun c => steps c 2) = some 3 ∧
    (save (.both three increase)).bind (fun c => steps c 2) = none := by decide

theorem effect_rejected : save (.both increase sample) = none := by rfl

theorem cannot_replay :
    evaluate sample 2 0 = (some 2, 1) ∧
    evaluate sample 2 (evaluate sample 1 0).2 = (some 3, 2) := by decide

end Mettapedia.Machines.ConstraintPropagation.ObserverContinuation
