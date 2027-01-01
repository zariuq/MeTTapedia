module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Quiet

/-!
# Where a dynamic call's recovery delimiter belongs

Silencing the fault of one alternative can resume its siblings. Silencing
a whole call at its first fault cannot. Their difference is the exact
trace of the subsequently visited alternatives, including effects and
suspensions. A preflight error belongs to the caller. A body can raise the
identical error after the delimiter opens, so its label alone cannot
determine which handler should see it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Quiet

open Mettapedia.Logic.ConstraintTypes (Trace)

variable {A B C F E : Type}

theorem append_assoc (x y z : Run A F E) :
    (x.append y).append z = x.append (y.append z) := by
  induction x with
  | done | fault => rfl
  | answer x _ ih => exact congrArg (Trace.answer x) ih
  | effect x _ ih => exact congrArg (Trace.effect x) ih

theorem append_ended {x : Run A F E} (y : Run A F E) (endX : x.terminalFault = none) :
    (x.append y).answers = x.answers ++ y.answers ∧
    (x.append y).effects = x.effects ++ y.effects ∧
    (x.append y).terminalFault = y.terminalFault ∧
    (x.append y = x ↔ y = .done) := by
  induction x with
  | done => exact ⟨rfl, rfl, rfl, Iff.rfl⟩
  | fault => cases endX
  | answer x _ ih =>
    obtain ⟨answers, effects, ended, cancel⟩ := ih endX
    exact ⟨congrArg (List.cons x) answers, effects, ended, by simpa [Trace.append] using cancel⟩
  | effect x _ ih =>
    obtain ⟨answers, effects, ended, cancel⟩ := ih endX
    exact ⟨answers, congrArg (List.cons x) effects, ended, by simpa [Trace.append] using cancel⟩

theorem append_stopped {x : Run A F E} (y : Run A F E) {f : Stop F}
    (raised : x.terminalFault = some f) : x.append y = x := by
  induction x with
  | done => cases raised
  | fault => rfl
  | answer x _ ih => exact congrArg (Trace.answer x) (ih raised)
  | effect x _ ih => exact congrArg (Trace.effect x) (ih raised)

theorem handle_append {x : Run A F E} (y : Run A F E) (f : F → Run A F E)
    (endX : x.terminalFault = none) :
    handle f (x.append y) = x.append (handle f y) := by
  induction x with
  | done => rfl
  | fault => cases endX
  | answer x _ ih => exact congrArg (Trace.answer x) (ih endX)
  | effect x _ ih => exact congrArg (Trace.effect x) (ih endX)

/-- The uninterrupted order is the list order. A pause blocks every
later branch in all three policies. -/
def chain : List (Run A F E) → Run A F E
  | [] => .done
  | t :: ts => t.append (chain ts)

def perBranch (paths : List (Run A F E)) : Run A F E :=
  chain (paths.map quiet)

def cutoff (paths : List (Run A F E)) : Run A F E :=
  quiet (chain paths)

/-- The portion that a per-branch handler reaches after the first
uncaught raise in an ordered traversal. -/
def remaining : List (Run A F E) → Run A F E
  | [] => .done
  | t :: ts =>
    match t.terminalFault with
    | none => remaining ts
    | some .pending => .done
    | some (.raised _) => perBranch ts

theorem perBranch_append (xs ys : List (Run A F E)) :
    perBranch (xs ++ ys) = (perBranch xs).append (perBranch ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (quiet x).append (perBranch (xs ++ ys)) =
      ((quiet x).append (perBranch xs)).append (perBranch ys)
    rw [ih, append_assoc]

/-- Equality of traces includes the interleaving of answers and effects. -/
theorem split_recovery (paths : List (Run A F E)) :
    perBranch paths = (cutoff paths).append (remaining paths) ∧
    ((cutoff paths).terminalFault = none ∨ remaining paths = .done) := by
  induction paths with
  | nil => exact ⟨rfl, .inl rfl⟩
  | cons x xs ih =>
    have here : perBranch (x :: xs) = (quiet x).append (perBranch xs) := rfl
    cases last : x.terminalFault with
    | none =>
      have front : cutoff (x :: xs) = x.append (cutoff xs) :=
        handle_append (chain xs) _ last
      have unchanged := (quiet_iff x).mpr (by simp [raised?, last])
      rw [front, here, unchanged, remaining, last, (append_ended _ last).2.2.1]
      exact ⟨by rw [ih.1, append_assoc], ih.2⟩
    | some why =>
      have front : cutoff (x :: xs) = quiet x := congrArg quiet (append_stopped _ last)
      rw [front, here, remaining, last]
      cases why with
      | pending =>
        have waiting : (quiet x).terminalFault = some .pending := by
          rw [quiet_terminal, pending?, last]
          rfl
        exact ⟨by rw [append_stopped _ waiting, append_stopped _ waiting], .inr rfl⟩
      | raised f =>
        exact ⟨rfl, .inl (by rw [quiet_terminal, pending?, last]; rfl)⟩

theorem policies_iff (paths : List (Run A F E)) :
    perBranch paths = cutoff paths ↔ remaining paths = .done := by
  obtain ⟨split, done | none⟩ := split_recovery paths
  · rw [split, (append_ended _ done).2.2.2]
  · rw [split, none, Trace.append_done]
    simp

theorem extra_events (paths : List (Run A F E)) :
    (perBranch paths).answers = (cutoff paths).answers ++ (remaining paths).answers ∧
    (perBranch paths).effects = (cutoff paths).effects ++ (remaining paths).effects := by
  obtain ⟨split, done | none⟩ := split_recovery paths
  · rw [split]
    exact ⟨(append_ended _ done).1, (append_ended _ done).2.1⟩
  · simp [split, none, Trace.append_done, Trace.answers, Trace.effects]

theorem same_packets_iff (paths : List (Run A F E)) :
    (perBranch paths).answers = (cutoff paths).answers ↔ (remaining paths).answers = [] := by
  rw [(extra_events paths).1]
  simp

theorem same_first (paths : List (Run A F E)) (earlier : (cutoff paths).answers ≠ []) :
    first (perBranch paths) = first (cutoff paths) := by
  rw [(split_recovery paths).1, first_ignores_suffix _ _ earlier]

/-- A handler that rethrows selected labels, regardless of origin. -/
def keepWhen (escape : F → Bool) (t : Run A F E) : Run A F E :=
  handle (fun f => if escape f then .fault (.raised f) else .done) t

theorem keepWhen_iff (escape : F → Bool) (t : Run A F E) :
    keepWhen escape t = quiet t ↔
      ∀ f, t.terminalFault = some (.raised f) → escape f = false := by
  rw [keepWhen, quiet, handle_exact]
  apply forall_congr'
  intro f
  apply forall_congr'
  intro _
  cases escape f <;> simp

inductive Policy where
  | direct
  | oneScope
  | eachScope
  deriving DecidableEq, Repr

def invoke : Policy → List (Run A F E) → Run A F E
  | .direct => chain
  | .oneScope => cutoff
  | .eachScope => perBranch

/-- Preflight includes computing and checking the supplied arguments.
Only a successful dispatch can enter a recoverable body. -/
def call (mode : Policy) (preflight : Run A F E) (body : A → List (Run B F E)) : Run B F E :=
  preflight.bind fun x => invoke mode (body x)

theorem call_preflight (mode : Policy) (body : A → List (Run B F E)) (reason : Stop F) :
    call mode (.fault reason) body = .fault reason := rfl

theorem call_entered (mode : Policy) (body : A → List (Run B F E)) (x : A) :
    call mode (yields x) body = invoke mode (body x) := Trace.bind_answer _ _

theorem call_single (x : A) (body : A → Run B F E) :
    call .oneScope (yields x) (fun a => [body a]) = quiet (body x) ∧
    call .eachScope (yields x) (fun a => [body a]) = quiet (body x) := by
  simp [call_entered, invoke, cutoff, perBranch, chain, Trace.append_done]

/-- No function of a completed error trace can recover the location of
the dynamic delimiter. The same label may arise before or after entry. -/
theorem no_postprocessor (x : A) (e : F) (E B : Type) :
    ¬ ∃ decode : Run B F E → Run B F E, ∀ preflight : Run A F E,
      ∀ body : A → Run B F E,
        decode (preflight.bind body) = call .oneScope preflight (fun a => [body a]) := by
  rintro ⟨decode, ok⟩
  let body : A → Run B F E := fun _ => .fault (.raised e)
  have before := ok (.fault (.raised e)) body
  have within := ok (yields x) body
  rw [(call_single x body).1, yields, Trace.bind_answer] at within
  change decode (.fault (.raised e)) = .fault (.raised e) at before
  change decode (.fault (.raised e)) = .done at within
  rw [before] at within
  cases within

namespace Controls

def early : Run Nat String String := .answer 7 (.effect "inside" (.fault (.raised "bad")))
def later : Run Nat String String := .effect "later" (.answer 7 .done)

theorem keeps_sibling :
    perBranch [early, later] = .answer 7 (.effect "inside" (.effect "later" (.answer 7 .done))) ∧
    cutoff [early, later] = .answer 7 (.effect "inside" .done) ∧
    first (perBranch [early, later]) = first (cutoff [early, later]) := by
  exact ⟨rfl, rfl, same_first _ (by decide)⟩

theorem effect_only :
    let paths : List (Run Nat String String) := [early, .effect "later" .done]
    (perBranch paths).answers = (cutoff paths).answers ∧ perBranch paths ≠ cutoff paths := by
  exact ⟨rfl, by decide⟩

theorem pending_never_closes :
    let t : Run Nat String String := .answer 8 (.effect "written" (.fault .pending))
    report (quiet t) = .more [8] ∧ report (first t) = .done [8] ∧
      report (collect t) = .more [] ∧ (collect t).effects = ["written"] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem caller_outside :
    let source : Run Nat String String := .answer 1 .done
    let body : Nat → Run Nat String String := fun _ => .fault (.raised "caller")
    (quiet source).bind body ≠ quiet (source.bind body) := by decide

end Controls

end Mettapedia.GSLT.Compilation.AnswerSearch.Quiet
