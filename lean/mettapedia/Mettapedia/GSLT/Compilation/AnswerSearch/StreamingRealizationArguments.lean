module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealizationObservation

/-!
# Supplying quoted operands to real PeTTa calls

The call's argument frame receives one packet per operand and appends
its value to the held list. A literal raw formal receives the quote form
itself. An ordinary formal evaluates the quotation and receives the
quoted term. Both use the caller's saved lexical environment. The
argument loop has no observable packet of its own.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Machines
open Unifying (Answer)
open SpaceSemantics (Program)
open Streaming Streaming.CallerExtension
open PeTTaFirst (report packets producer)
open Mettapedia.Machines.StoreAndDemand.FirstAnswer (Progress)

universe u
variable {Q : Type u} {L : Layout Q} {p : Program} {base w : World} {P : Equations Q Atom}
  {q : Q} {K : List Frame} {key : Nat} {env : Subst} {post offered : Allowed} {n i : Nat}
  {s t : State} {a : Answer} {k : Context} {r : Report Atom} {ρ : Replies Q Atom}
  {c : Code Q Atom} {e : Atom} {S T : SearchAtoms}

/-- A sequence of actual silent steps through single pending jobs,
with no external alternatives, world mutation or answer history. -/
inductive Internal (p : Program) (w : World) : State → State → Prop where
  | here (s : State) : Internal p w s s
  | next {ctrl : Unifying.Control} {key : Nat} {K : List Frame} {t u : State}
      (move : step p (beginWith w key ctrl K) = some t)
      (rest : Internal p w t u) : Internal p w (beginWith w key ctrl K) u

theorem Internal.trans {z : State} (h : Internal p w s t) (later : Internal p w t z) :
    Internal p w s z := by
  induction h with
  | here => exact later
  | next move _ ih => exact .next move (ih later)

theorem Internal.before (h : Internal p w s t) (out : Reaches p base post t r) :
    Reaches p base post s r := by
  induction h with
  | here => exact out
  | next move _ ih => exact (ih out).before move

theorem Internal.checked (h : Internal p w s t) (good : Preserved base w) (wait : S (.more []))
    (endPhase : ∀ i ≤ n, Checked base post S (advance p i t)) :
    Checked base post S (advance p n s) := by
  induction h generalizing n with
  | here => exact endPhase _ le_rfl
  | next move _ ih =>
    cases n with
    | zero => exact Checked.start good wait ..
    | succ n =>
      rw [advanced_one move]
      exact ih (fun i le => endPhase i (by omega))

def arguments (head : String) (env : Subst) (i : Nat) (xs acc : List Atom) : Unifying.Control :=
  .arguments env (.function head) (xs.map quoted) acc i

def save (head : String) (i : Nat) (xs acc : List Atom) : Frame :=
  .source (.argument (.function head) (xs.map quoted) acc i)

variable {head : String} {x : Atom} {xs acc : List Atom}

private theorem raw_step (raw : Eval.argumentIsRaw p head i = true) :
    step p (beginWith w key (arguments head env i (x :: xs) acc) K) =
      some (giveBack w key ⟨Unifying.resolve env (quoted x), env⟩ (save head i xs acc :: K)) := by
  simp [beginWith, arguments, step, World.configuration, bind, Unifying.step, raw,
    enqueuePhase, World.fromConfiguration, giveBack, save]

private theorem eager_step (eager : Eval.argumentIsRaw p head i = false) :
    step p (beginWith w key (arguments head env i (x :: xs) acc) K) =
      some (evaluate w key env (quoted x) (save head i xs acc :: K)) := by
  simp [beginWith, arguments, step, World.configuration, bind, Unifying.step, eager,
    enqueuePhase, World.fromConfiguration, evaluate, save]

private theorem one_value (p : Program) (w : World) (key : Nat) (env : Subst) (K : List Frame)
    (head : String) (i : Nat) (xs acc : List Atom) (x : Atom) :
    Internal p w (giveBack w key ⟨x, env⟩ (save head i xs acc :: K))
      (beginWith w key (arguments head env (i+1) xs (acc ++ [x])) K) := by
  let next := arguments head env (i+1) xs (acc ++ [x])
  exact .next (t := beginWith w key (.sequence [next] []) K) rfl
    (.next (t := beginWith w key next K) rfl (.here _))

private theorem consume (p : Program) (w : World) (key : Nat) (env : Subst) (K : List Frame)
    (head : String) (i : Nat) (xs acc : List Atom) (x : Atom) :
    Internal p w (beginWith w key (arguments head env i (x :: xs) acc) K)
      (beginWith w key (arguments head env (i+1) xs
        (acc ++ [Unifying.resolve env (if Eval.argumentIsRaw p head i then quoted x else x)])) K) := by
  cases raw : Eval.argumentIsRaw p head i with
  | true =>
    exact .next (raw_step raw) (one_value ..)
  | false =>
    exact .next (eager_step raw)
      (.next (quote_step (x := Unifying.resolve env x) rfl) (one_value ..))

theorem prepare (p : Program) (w : World) (key : Nat) (env : Subst) (K : List Frame)
    (head : String) (i : Nat) (xs acc : List Atom) :
    Internal p w (beginWith w key (arguments head env i xs acc) K)
      (beginWith w key (arguments head env (i+xs.length) [] (acc ++ held p head env i xs)) K) := by
  induction xs generalizing i acc with
  | nil =>
    simp only [held, List.append_nil, List.length_nil, Nat.add_zero]
    exact .here _
  | cons x xs ih =>
    apply (consume p w key env K head i xs acc x).trans
    simp only [held, List.length_cons, show i+(xs.length+1) = i+1+xs.length by omega]
    simpa only [List.append_assoc, List.singleton_append] using
      ih (i+1) (acc ++ [Unifying.resolve env (if Eval.argumentIsRaw p head i then quoted x else x)])

theorem prepare_call (L : Layout Q) (p : Program) (q : Q) (w : World)
    (key : Nat) (K : List Frame) :
    Internal p w (beginWith w key (callArgs L q) K) (beginWith w key (readyArgs L p q) K) := by
  have h := prepare p w key (L.env q) K (L.head q) 0 (L.inputs q) []
  rw [Nat.zero_add] at h
  exact h

end Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization
