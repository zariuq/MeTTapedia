module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Induction

/-!
# Locating a collection boundary on a call stack

The innermost accepted collection governs the reply. Its host continuation
starts at the oldest host frame still inside that collection. Ordinary calls
between either pair of frames do not change the boundary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CollectionFrameLookup

inductive Frame (Collection Host : Type) where
  | ordinary
  | collect (id : Collection)
  | host (id : Host)

variable {Collection Host : Type}

abbrev Boundary (Collection Host : Type) := Option (Collection × Option Host)

/-- The reference reads from the top of the stack. Each host seen before
the selected collection supersedes the younger host. -/
def scan (accept : Collection → Bool) (host : Option Host) :
    List (Frame Collection Host) → Boundary Collection Host
  | [] => none
  | .ordinary :: older => scan accept host older
  | .host id :: older => scan accept (some id) older
  | .collect id :: older =>
    if accept id then some (id, host) else scan accept host older

private theorem scan_pending (accept : Collection → Bool) (pending : Option Host)
    (frames : List (Frame Collection Host)) :
    scan accept pending frames =
      (scan accept none frames).map (fun (id, first) => (id, first.or pending)) := by
  induction frames generalizing pending with
  | nil => rfl
  | cons frame older ih =>
    cases frame with
    | ordinary => exact ih pending
    | collect id =>
      by_cases allowed : accept id = true
      · simp only [scan, ite_eq_left allowed]
        rfl
      · simpa only [scan, ite_eq_right allowed] using ih pending
    | host id =>
      simp only [scan]
      rw [ih (some id)]
      cases previous : scan accept none older with
      | none => rfl
      | some boundary =>
        obtain ⟨collection, first⟩ := boundary
        cases first <;> rfl

/-- The boundary stored at a new frame when the older prefix is unchanged. -/
def push (accept : Collection → Bool) (older : Boundary Collection Host)
    (frame : Frame Collection Host) : Boundary Collection Host :=
  match frame with
  | .ordinary => older
  | .collect id => if accept id then some (id, none) else older
  | .host id => older.map (fun (collection, first) => (collection, first.or (some id)))

def current (accept : Collection → Bool) (stack : List (Frame Collection Host)) :
    Boundary Collection Host :=
  stack.foldl (push accept) none

theorem push_exact (accept : Collection → Bool) (older : List (Frame Collection Host))
    (frame : Frame Collection Host) :
    push accept (scan accept none older.reverse) frame =
      scan accept none (older ++ [frame]).reverse := by
  rw [List.reverse_append]
  cases frame with
  | ordinary => rfl
  | collect id => rfl
  | host id => exact (scan_pending accept (some id) older.reverse).symm

theorem current_exact (accept : Collection → Bool) (stack : List (Frame Collection Host)) :
    current accept stack = scan accept none stack.reverse := by
  induction stack using List.reverseRecOn with
  | nil => rfl
  | append_singleton older frame ih =>
    simp only [current, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih, push_exact]

/-- A pop to a retained prefix exposes its old boundary even when the
discarded suffix contained both a nested collection and a host. -/
theorem prefix_exact (accept : Collection → Bool) (retained suffix : List (Frame Collection Host)) :
    current accept ((retained ++ suffix).take retained.length) =
      scan accept none retained.reverse := by
  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, current_exact]

private def stack : List (Frame Nat Nat) :=
  [.host 9, .collect 1, .ordinary, .host 3, .collect 2, .ordinary, .host 4, .host 5]

example : current (fun _ => true) stack = some (2, some 4) := rfl
example : current (· == 1) stack = some (1, some 3) := rfl
example : current (· == 2) (stack.take 4) = none := rfl
example : current (fun _ => true) (stack.take 4) = some (1, some 3) := rfl

end Mettapedia.Machines.CollectionFrameLookup
