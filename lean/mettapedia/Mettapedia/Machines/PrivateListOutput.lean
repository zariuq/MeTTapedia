module

public import Mettapedia.Machines.TermBlocks

/-!
# Moving a private output prefix during construction

A final recursive call has one unobserved hole, in the tail. Each step
can extend the output, and a collector may transfer all cells above the
hole to a separate block writer. A failed transfer leaves the ordinary
cells in place. Readers can observe the result only at an answer.

The result type and the supplied tail are arbitrary. A suffix can be
the original object retained by the caller. A decline, an exception or
an empty answer exposes none of the private cells.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PrivateListOutput

open TermBlocks

variable {A Word Result Error : Type*}

structure Buffer (A Word : Type*) where
  saved : Writer Word
  pending : List A

inductive Step (A : Type*) where
  | add (x : A)
  | collect (capacity : Nat)

def pack (encode : A → Option Word) : List A → Option (List Word)
  | [] => some []
  | x :: xs => do
    let w ← encode x
    let rest ← pack encode xs
    pure (w :: rest)

def Faithful (encode : A → Option Word) (decode : Word → A) : Prop :=
  ∀ x w, encode x = some w → decode w = x

variable {encode : A → Option Word} {decode : Word → A}

theorem pack_preserves (faithful : Faithful encode decode) {xs : List A} {ws : List Word}
    (packed : pack encode xs = some ws) : ws.map decode = xs := by
  induction xs generalizing ws with
  | nil => simp [pack] at packed; simp [← packed]
  | cons x xs ih =>
    cases hx : encode x with
    | none => simp [pack, hx] at packed
    | some w =>
      cases rest : pack encode xs with
      | none => simp [pack, hx, rest] at packed
      | some words =>
        simp [pack, hx, rest] at packed
        rw [← packed, List.map_cons, faithful x w hx, ih rest]

def read (decode : Word → A) (b : Buffer A Word) : List A :=
  (contents (b.saved.finish [])).map decode ++ b.pending

def transfer (encode : A → Option Word) (capacity : Nat) (b : Buffer A Word) : Buffer A Word :=
  match pack encode b.pending with
  | none => b
  | some ws => ⟨write b.saved (ws.map fun w => (capacity, w)), []⟩

theorem transfer_preserves (faithful : Faithful encode decode)
    (b : Buffer A Word) (capacity : Nat) :
    read decode (transfer encode capacity b) = read decode b := by
  unfold transfer
  cases h : pack encode b.pending with
  | none => rfl
  | some ws =>
    simp [read, write_contents, Function.comp_def, pack_preserves faithful h]

theorem unsupported_stays (b : Buffer A Word) (capacity : Nat)
    (failed : pack encode b.pending = none) : transfer encode capacity b = b := by
  simp [transfer, failed]

def run (encode : A → Option Word) (b : Buffer A Word) : List (Step A) → Buffer A Word
  | [] => b
  | .add x :: more => run encode { b with pending := b.pending ++ [x] } more
  | .collect capacity :: more => run encode (transfer encode capacity b) more

def output : List (Step A) → List A
  | [] => []
  | .add x :: more => x :: output more
  | .collect _ :: more => output more

theorem run_preserves (faithful : Faithful encode decode)
    (b : Buffer A Word) (steps : List (Step A)) :
    read decode (run encode b steps) = read decode b ++ output steps := by
  induction steps generalizing b with
  | nil => simp [run, output]
  | cons step steps ih =>
    cases step with
    | add x =>
      rw [run, ih, output]
      simp [read]
    | collect n => rw [run, ih, transfer_preserves faithful, output]

def deliver (decode : Word → A) (cons : A → Result → Result) (b : Buffer A Word) :
    Except Error (Option Result) → Except Error (Option Result)
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some tail) => .ok (some ((materialize decode (b.saved.finish []) b.pending).foldr cons tail))

def empty : Buffer A Word := ⟨⟨[], []⟩, []⟩

theorem answer (faithful : Faithful encode decode)
    (cons : A → Result → Result) (tail : Result) (steps : List (Step A)) :
    deliver (Error := Error) decode cons (run encode empty steps) (.ok (some tail)) =
      .ok (some ((output steps).foldr cons tail)) := by
  have eq := run_preserves faithful empty steps
  have start : read decode (empty : Buffer A Word) = [] := by rfl
  rw [start, List.nil_append] at eq
  rw [deliver, materialize_exact]
  unfold read at eq
  rw [eq]

theorem no_answer (decode : Word → A) (cons : A → Result → Result)
    (b : Buffer A Word) (e : Error) :
    deliver decode cons b (.error e) = .error e ∧
    deliver (Error := Error) decode cons b (.ok none) = .ok none := ⟨rfl, rfl⟩

def narrow (n : Nat) : Option Nat := if n ≤ 7 then some n else none

theorem narrow_exact : Faithful narrow id := by
  intro x w h
  unfold narrow at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem mixed :
    read id (run narrow empty [.add 2, .collect 1, .add 2, .add 9, .collect 2, .add 1]) =
      [2,2,9,1] := by decide

/-- Keeping just the representable entries of a failed transfer changes a
result, even if the unrepresentable payload occurs only once. -/
theorem dropping_one :
    [2,2,9,1].filterMap narrow ≠
      read id (run narrow empty [.add 2, .collect 1, .add 2, .add 9, .collect 2, .add 1]) := by
  decide

end Mettapedia.Machines.PrivateListOutput
