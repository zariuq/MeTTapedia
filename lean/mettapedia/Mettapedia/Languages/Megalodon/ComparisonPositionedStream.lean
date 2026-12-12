module

public import Mettapedia.Languages.Megalodon.ComparisonStrategyProjection

/-! # Consume a positioned receipt during projection

The ordered tasks can feed a receiver directly. A receiver may record a
refusal in its state. Projection still determines whether the complete
receipt fits the allowance before the caller can use that state.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.PositionedReceipt.Projection

open RuleModuleBindings (Tm)
open RuleModuleLazyConv (TermTrie)

def consume {State : Type} (accept : State → Instruction → State) (allowance : Nat)
    (state : State) : List Task → Option State
  | [] => some state
  | task :: rest =>
    let result := advance task
    let cost := 1 + result.1.length
    if _h : cost ≤ allowance then
      consume accept (allowance - cost) (result.1.foldl accept state) (result.2 ++ rest)
    else none
termination_by allowance
decreasing_by omega

theorem consume_eq_run {State : Type} (accept : State → Instruction → State) (allowance : Nat)
    (state : State) (tasks : List Task) :
    consume accept allowance state tasks = (run allowance tasks).map (fun steps => steps.foldl accept state) := by
  induction allowance using Nat.strong_induction_on generalizing state tasks with
  | ind allowance ih =>
    cases tasks with
    | nil => simp [consume, run]
    | cons task rest =>
      let out := advance task
      let cost := 1 + out.1.length
      rw [consume, run]
      change (if _h : cost ≤ allowance then
        consume accept (allowance - cost) (out.1.foldl accept state) (out.2 ++ rest) else none) =
        (if _h : cost ≤ allowance then (run (allowance - cost) (out.2 ++ rest)).map (out.1 ++ ·)
          else none).map (fun steps => steps.foldl accept state)
      by_cases admitted : cost ≤ allowance
      · rw [dite_eq_left admitted, dite_eq_left admitted, ih _ (by dsimp [cost]; omega)]
        cases run (allowance - cost) (out.2 ++ rest) <;> simp [List.foldl_append]
      · simp [admitted]

theorem consume_exact {State : Type} (accept : State → Instruction → State) (allowance : Nat)
    (state : State) (tasks : List Task) :
    consume accept allowance state tasks =
      if tasksCost tasks ≤ allowance then some ((tasksInstructions tasks).foldl accept state) else none := by
  rw [consume_eq_run, run_exact]
  split <;> rfl

inductive StreamResult (Result : Type) where
  | exhausted
  | refused
  | ready (value : Result)

def stream {State Result : Type} (accept : State → Instruction → Option State)
    (finish : State → Option Result) (allowance : Nat) (state : Option State) (proof : Tape) : StreamResult Result :=
  match consume (fun known instruction => known.bind (accept · instruction)) allowance state proof.rootTasks with
  | none => .exhausted
  | some cursor =>
    match cursor.bind finish with
    | none => .refused
    | some value => .ready value

private theorem foldl_bind {State : Type} (accept : State → Instruction → Option State)
    (state : Option State) (steps : List Instruction) :
    steps.foldl (fun known instruction => known.bind (accept · instruction)) state =
      state.bind (steps.foldlM accept) := by
  induction steps generalizing state with
  | nil => cases state <;> rfl
  | cons step rest ih =>
    rw [List.foldl_cons, ih]
    cases state <;> simp [List.foldlM_cons]

theorem stream_eq_project {State Result : Type} (accept : State → Instruction → Option State)
    (finish : State → Option Result) (allowance : Nat) (state : Option State) (proof : Tape) :
    stream accept finish allowance state proof =
      match project allowance proof with
      | none => .exhausted
      | some steps =>
        match (state.bind (steps.foldlM accept)).bind finish with
        | none => .refused
        | some value => .ready value := by
  simp only [stream, project, consume_eq_run]
  cases run allowance proof.rootTasks <;> simp [foldl_bind]

def certifyStream (tt : TermTrie) (source target : Tm) (allowance : Nat) (proof : Tape) :
    StreamResult (Certified tt source target) :=
  stream (execute tt) (fun cursor => cursor.finish.bind (certifyMoves tt source target))
    allowance (Cursor.start source target) proof

theorem certifyStream_eq_certify (tt : TermTrie) (source target : Tm) (allowance : Nat) (proof : Tape) :
    certifyStream tt source target allowance proof =
      match project allowance proof with
      | none => .exhausted
      | some steps =>
        match certify tt source target steps with
        | none => .refused
        | some receipt => .ready receipt := by
  unfold certifyStream
  rw [stream_eq_project]
  cases project allowance proof with
  | none => rfl
  | some steps =>
    unfold certify moves
    cases Cursor.start source target with
    | none => simp
    | some first =>
      cases run : steps.foldlM (execute tt) first with
      | none => simp [run]
      | some last =>
        cases finished : last.finish with
        | none => simp [run, finished]
        | some trace =>
          cases checked : certifyMoves tt source target trace <;> simp [run, finished, checked]

private def firstRefuses (_state : Nat) (_step : Instruction) : Option Nat := none

example : stream firstRefuses some 1 (some 0) (.head (.beta 0)) = .exhausted := by
  simp [stream, consume, Tape.rootTasks, advance]

example : stream firstRefuses some 2 (some 0) (.head (.beta 0)) = .refused := by
  simp [stream, consume, Tape.rootTasks, advance, firstRefuses]

example : stream (fun n _ => some (n + 1)) some 2 (some 0) (.head (.beta 0)) = .ready 1 := by
  simp [stream, consume, Tape.rootTasks, advance]

#print axioms consume_eq_run
#print axioms stream_eq_project
#print axioms certifyStream_eq_certify

end Mettapedia.Languages.Megalodon.PositionedReceipt.Projection
